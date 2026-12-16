#!/usr/bin/env python3
"""Preview or remove generated SQLean build intermediates after a completed pass.

Run after Lake, tests and the compiled trust audit have stopped. Executables and
replay reports remain usable. A later Lean build will regenerate its inputs.
"""
import argparse
import os
from pathlib import Path
import re
import stat
import subprocess


ROOT = Path(__file__).resolve().parents[1]
OVERLAY = Path(".lake/pl-stage-overlay")
OUTPUTS = {OVERLAY: "lean"}
for cache in (".lake", ".lake/pg16-next/pl/.lake", ".lake/pg16-next/sig/.lake",
              ".lake/pg16-next/sql/.lake"):
    for subdir, kind in (("build/ir", "ir"), ("build/lib/lean", "lean"),
                         ("build/bin", "bin"), ("config", "config")):
        OUTPUTS[Path(cache) / subdir] = kind
ANCESTORS = {parent for path in OUTPUTS for parent in path.parents}

# Module and executable roots in lakefile.toml. Keep unknown artifacts even in
# ignored directories, including handwritten sources and unrelated traces.
MODULE = re.compile(r"(?:(?:SQLean|Tests)(?:/[a-zA-Z_][a-zA-Z_0-9]*)*"
                    r"|Main|TestMain|ScopeContractMain|PostgresGrammarMain)")
LEAN = re.compile(r"(?:olean(?:\.private|\.server)?|ilean|ir)(?:\.hash|\.trace|\.tmp\.\d+)?")
IR = re.compile(r"(?:c(?:\.o(?:\.export)?)?|bc|setup\.json)(?:\.hash|\.trace)?"
                r"|c\.o-[a-f0-9]{8}\.export\.tmp")
BIN = re.compile(r"sqlean(?:_tests|_pg_grammar|_scope_tests)?\.(?:hash|trace|rsp)")


def artifact(kind, relative, siblings):
    if kind == "bin":
        return BIN.fullmatch(relative.as_posix())
    stem, _, suffix = relative.name.partition(".")
    if kind == "config":
        return stem == "lakefile" and (LEAN.fullmatch(suffix) or suffix == "trace")
    if not MODULE.fullmatch((relative.parent / stem).as_posix()):
        return False
    if kind == "ir":
        return IR.fullmatch(suffix)
    if suffix == "trace":
        return any(stem + ext in siblings for ext in (".olean", ".ilean", ".olean.hash", ".ilean.hash"))
    return LEAN.fullmatch(suffix)


def generated_c(fd, name):
    with os.fdopen(os.open(name, os.O_RDONLY | os.O_NOFOLLOW, dir_fd=fd), "rb") as stream:
        return stream.readline(64) == b"// Lean compiler output\n"


def scan(root):
    """Start at the repository so even a symlink replacing .lake is skipped."""
    def fail(error):
        raise error

    for directory, children, files, fd in os.fwalk(root, follow_symlinks=False, onerror=fail):
        subdir = Path(directory).relative_to(root)
        if subdir in ANCESTORS:
            children[:] = [d for d in children if subdir / d in OUTPUTS or subdir / d in ANCESTORS]
            continue
        base = next(p for p in OUTPUTS if subdir.is_relative_to(p))
        if OUTPUTS[base] == "bin":
            children.clear()
        siblings = set(files)
        for name in files:
            path = subdir / name
            if not artifact(OUTPUTS[base], path.relative_to(base), siblings):
                continue
            info = os.stat(name, dir_fd=fd, follow_symlinks=False)
            # The PL staging tree mirrors generated modules with absolute
            # symlinks. Unlink just these entries, never follow their targets.
            if stat.S_ISLNK(info.st_mode) and base == OVERLAY:
                target = root / ".lake/build/lib/lean" / path.relative_to(OVERLAY)
                if Path(os.readlink(name, dir_fd=fd)) != target:
                    continue
            elif not stat.S_ISREG(info.st_mode) or info.st_mode & 0o111:
                continue
            if name.endswith(".c") and not generated_c(fd, name):
                continue
            yield path, fd, (info.st_dev, info.st_ino, info.st_mtime_ns, info.st_size)


def ignored(root, paths):
    # Default check-ignore consults the index, preserving even force-added files.
    command = ["git", "-C", str(root), "check-ignore", "-z", "--stdin"]
    result = subprocess.run(command, input=b"".join(os.fsencode(p) + b"\0" for p in paths),
                            stdout=subprocess.PIPE, check=False)
    if result.returncode not in (0, 1):
        result.check_returncode()
    return {Path(os.fsdecode(p)) for p in result.stdout.split(b"\0") if p}


def clean(root, *, apply=False):
    root = root.resolve()
    top = subprocess.check_output(["git", "-C", str(root), "rev-parse", "--show-toplevel"], text=True)
    if Path(top.rstrip("\n")).resolve() != root:
        raise ValueError("Expected the Git checkout root")
    snapshot = {path: identity for path, _, identity in scan(root)}
    selected = {p: snapshot[p] for p in ignored(root, snapshot)}
    if apply and selected:
        pending = selected.copy()
        for path, fd, identity in scan(root):
            if path not in pending:
                continue
            if pending.pop(path) != identity:
                raise RuntimeError(f"Build output changed during cleanup: {path}")
            os.unlink(path.name, dir_fd=fd)
        if pending:
            raise RuntimeError(f"Build outputs changed during cleanup: {len(pending)} missing or replaced")
    return {path: data[-1] for path, data in selected.items()}


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--apply", action="store_true", help="remove the eligible files after the build pass")
    parser.add_argument("--list", action="store_true", help="print each eligible relative path")
    args = parser.parse_args()
    files = clean(ROOT, apply=args.apply)
    if args.list:
        for path in sorted(files):
            print(path)
    action = "Removed" if args.apply else "Dry run, would remove"
    print(f"{action} {len(files):,} ignored Lean intermediates ({sum(files.values()):,} bytes)")


if __name__ == "__main__":
    main()
