"""Exercise cleanup only in disposable Git checkouts."""
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import clean_lean_intermediates as cleanup


class CleanupTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "repo with spaces"
        self.root.mkdir()
        self.git("init", "--quiet")
        self.write(".gitignore", b".lake/\n")

    def git(self, *args):
        subprocess.run(["git", "-C", str(self.root), *args], check=True)

    def write(self, path, data=b"payload"):
        dest = self.root / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
        return dest

    def test_preview_apply_verify(self):
        paths = [".lake/pl-stage-overlay/SQLean/PostgresScript/PLDefinition.olean"]
        for prefix in (".lake", ".lake/pg16-next/pl/.lake", ".lake/pg16-next/sig/.lake",
                       ".lake/pg16-next/sql/.lake"):
            paths.extend(f"{prefix}/build/lib/lean/SQLean/Foo.{ext}" for ext in (
                "olean", "olean.private", "olean.server", "ilean", "ilean.hash",
                "olean.hash", "trace", "olean.tmp.2027773"))
            paths.extend(f"{prefix}/build/ir/Tests/Test.{ext}" for ext in (
                "c", "c.hash", "c.o.export", "c.o.export.hash", "c.o.export.trace",
                "c.o-3edc845c.export.tmp", "setup.json"))
            paths.extend(f"{prefix}/build/bin/sqlean_tests.{ext}" for ext in ("trace", "hash", "rsp"))
            paths.extend(f"{prefix}/config/123/lakefile.{ext}" for ext in ("olean", "olean.trace"))
        files = [self.write(p, b"// Lean compiler output\n" if p.endswith(".c") else b"test") for p in paths]
        before = {p.relative_to(self.root): p.stat().st_size for p in files}
        self.assertEqual(cleanup.clean(self.root), before)
        self.assertTrue(all(p.is_file() for p in files))
        self.assertEqual(cleanup.clean(self.root, apply=True), before)
        self.assertTrue(all(not p.exists() for p in files))
        self.assertEqual(cleanup.clean(self.root, apply=True), {})

    def test_cli_requires_explicit_apply(self):
        script = self.write("scripts/clean_lean_intermediates.py", Path(cleanup.__file__).read_bytes())
        target = self.write(".lake/build/lib/lean/Main.olean")
        cmd = [sys.executable, "-B", str(script)]
        result = subprocess.run([*cmd, "--list"], capture_output=True, text=True, check=True)
        self.assertIn(".lake/build/lib/lean/Main.olean", result.stdout)
        self.assertIn("Dry run", result.stdout)
        self.assertTrue(target.exists())
        self.assertEqual(subprocess.run([*cmd, "--app"], capture_output=True).returncode, 2)
        self.assertTrue(target.exists())
        subprocess.run([*cmd, "--apply"], capture_output=True, check=True)
        self.assertFalse(target.exists())

    def test_preserve_sources_executables_evidence_and_tracked_files(self):
        keep = [
            ".lake/build/bin/sqlean", ".lake/build/bin/sqlean_tests",
            ".lake/build/bin/report.trace", ".lake/build/bin/nested/sqlean.hash",
            ".lake/build/lib/lean/SQLean/Journal.trace", ".lake/build/lib/lean/Main.lean",
            ".lake/build/lib/lean/unknown.olean", ".lake/build/ir/Main.c",
            ".lake/config/notes.json", ".lake/config/456/lakefile.olean.lock",
            ".lake/pl-stage-overlay/SQLean/PostgresScript.lean", ".lake/pg16-next/other/.lake/build/ir/Main.c.o",
            ".lake/pg16-next/sql/Main.lean", ".lake/pg16-next/pl/.lake/build/bin/sqlean",
            ".lake/pg16-resume/runtime/lib/lean/Main.olean", ".lake/postgresql-vendored-statements.json",
            ".lake/packages/dep/.lake/build/lib/lean/Main.olean", "SQLean/Syntax.olean",
        ]
        files = [self.write(p) for p in keep]
        tracked = self.write(".lake/build/lib/lean/Main.olean")
        self.git("add", "-f", "--", str(tracked))
        executable = self.write(".lake/build/ir/Main.c.o.export")
        executable.chmod(0o755)
        disposable = self.write(".lake/build/lib/lean/Tests.ilean")
        self.assertEqual(set(cleanup.clean(self.root, apply=True)), {disposable.relative_to(self.root)})
        self.assertTrue(all(p.read_bytes() == b"payload" for p in files + [tracked, executable]))

    def test_require_git_ignore(self):
        self.write(".gitignore", b".lake/build/lib/lean/Main.ilean\n")
        kept = self.write(".lake/build/lib/lean/Main.olean")
        deleted = self.write(".lake/build/lib/lean/Main.ilean")
        cleanup.clean(self.root, apply=True)
        self.assertTrue(kept.exists())
        self.assertFalse(deleted.exists())
        with self.assertRaises(ValueError):
            cleanup.clean(self.root / ".lake", apply=True)

    def test_never_follow_links(self):
        outside = self.write("../external/Main.olean")
        for link, target in [
            (".lake/build/lib/lean/Main.olean", outside),
            (".lake/build/lib/lean/TestMain.olean", self.root / "absent"),
            (".lake/pl-stage-overlay", outside.parent),
            (".lake/pg16-next/sql/.lake/build/lib", outside.parent),
        ]:
            path = self.root / link
            path.parent.mkdir(parents=True, exist_ok=True)
            path.symlink_to(target)
        self.assertEqual(cleanup.clean(self.root, apply=True), {})
        self.assertEqual(outside.read_bytes(), b"payload")
        self.assertTrue((self.root / ".lake/build/lib/lean/TestMain.olean").is_symlink())
        (self.root / ".lake").rename(self.root / "retained")
        external_build = self.write("../external/build/lib/lean/Main.olean")
        (self.root / ".lake").symlink_to(outside.parent)
        self.assertEqual(cleanup.clean(self.root, apply=True), {})
        self.assertTrue(external_build.exists())

    def test_only_exact_generated_overlay_links(self):
        base = self.root / ".lake/pl-stage-overlay/SQLean"
        base.mkdir(parents=True)
        output = self.root / ".lake/build/lib/lean/SQLean"
        mirror = base / "A.olean"
        mirror.symlink_to(str(output) + "/./A.olean")
        foreign = self.write("saved/B.olean")
        (base / "B.olean").symlink_to(foreign)
        (base / "C.olean").symlink_to(output / "Other.olean")
        (base / "A.lean").symlink_to(output / "A.lean")
        self.assertEqual(set(cleanup.clean(self.root, apply=True)), {mirror.relative_to(self.root)})
        self.assertFalse(mirror.is_symlink())
        self.assertEqual(foreign.read_bytes(), b"payload")
        self.assertTrue(all((base / n).is_symlink() for n in ("B.olean", "C.olean", "A.lean")))

    def test_replacement_during_scan(self):
        path = self.write(".lake/build/lib/lean/Main.olean")
        actual_ignore = cleanup.ignored

        def replace(root, paths):
            result = actual_ignore(root, paths)
            path.rename(path.with_suffix(".retained"))
            path.write_bytes(b"replacement")
            return result

        with patch.object(cleanup, "ignored", side_effect=replace), self.assertRaises(RuntimeError):
            cleanup.clean(self.root, apply=True)
        self.assertEqual(path.read_bytes(), b"replacement")


if __name__ == "__main__":
    unittest.main()
