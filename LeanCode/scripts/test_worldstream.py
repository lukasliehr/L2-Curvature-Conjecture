"""Local wrapper regression tests. No network, Lean builds or project cache writes."""

from contextlib import nullcontext, redirect_stdout
import io
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import worldstream as ws


class WorldstreamTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory(dir=ws.LEAN / ".lake")
        self.addCleanup(directory.cleanup)
        self.base = Path(directory.name)
        self.root = self.base / "src"
        self.mirror = self.base / "mirror"
        self.lean = self.root / "LeanCode"
        self.lean.mkdir(parents=True)
        self.mirror.mkdir()
        changes = patch.multiple(ws, ROOT=self.root, LEAN=self.lean, QUEUE=self.base / "queue",
                                 TIMINGS=self.base / "timings", REPORT=self.lean / "verified.tsv")
        changes.start()
        self.addCleanup(changes.stop)

    def test_rsync_inputs_and_cache_protection(self):
        run = subprocess.run

        def local_rsync(args, **kw):
            self.assertEqual(args[0], "rsync")
            run([*args[:-1], str(self.mirror) + "/"], **kw)

        source = "LeanCode/Curvature/Sub/Active.lean"
        scratch = "LeanCode/.lake/scratch/Probe.lean"
        removed = "LeanCode/Curvature/Gone.lean"
        cache = "LeanCode/.lake/build/lib/lean/Active.olean"
        for root, files in [(self.root, [*ws.INPUTS, source, scratch]),
                            (self.mirror, [source, scratch, removed, cache, "LeanCode/verified.tsv"])]:
            for name in files:
                p = root / name
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text("new" if root == self.root else "old")
                os.utime(p, (1000000000, 1000000000))  # equal size and timestamp

        with patch.object(ws.subprocess, "run", side_effect=local_rsync):
            ws.upload(modules_only=True)
            for name in [source, *ws.BUILD_INPUTS]:
                self.assertEqual((self.mirror / name).read_text(), "new")
            self.assertFalse((self.mirror / removed).exists())
            for name in [cache, scratch, "LeanCode/verified.tsv"]:
                self.assertEqual((self.mirror / name).read_text(), "old")
            ws.upload()
            for name in [*ws.INPUTS, source, scratch]:
                self.assertEqual((self.mirror / name).read_text(), "new")
            self.assertEqual((self.mirror / cache).read_text(), "old")

    def test_mixed_failure_requires_real_exit(self):
        failure = subprocess.CalledProcessError(1, "lake", b"- Curvature.Bad\n")
        success = subprocess.CompletedProcess("lake", 0, stdout=b"ok")
        jobs = {"bad": ["Curvature.Bad"], "good": ["Curvature.Good"]}
        with patch.object(ws, "remote", side_effect=[failure, success]) as remote:
            results = ws.build_group(jobs)
            self.assertEqual(remote.call_count, 2)
            self.assertEqual(remote.call_args.args[0], "lake build Curvature.Good")
        self.assertEqual(results["bad"][0], 1)
        self.assertEqual(results["good"][0], 0)

    def test_concurrent_checkpoint_rejected_then_released(self):
        with ws.checkpoint_slot():
            with self.assertRaisesRegex(SystemExit, "already in progress"):
                with ws.checkpoint_slot():
                    self.fail("duplicate acquired exclusive slot")
        with ws.checkpoint_slot():
            pass

    def test_checkpoint_always_syncs_and_rejects_changed_inputs(self):
        role = subprocess.CompletedProcess("git", 0, stdout="true")
        with patch.object(ws.sys, "argv", ["worldstream.py", "check", "--checkpoint"]), \
             patch.object(ws.subprocess, "run", return_value=role), \
             patch.object(ws, "locked", return_value=nullcontext()), \
             patch.object(ws, "snapshot", side_effect=[{}, {"changed": 1}]), \
             patch.object(ws, "upload") as upload, patch.object(ws, "remote") as remote, \
             patch.object(ws, "record") as record, redirect_stdout(io.StringIO()):
            with self.assertRaisesRegex(SystemExit, "Inputs changed"):
                ws.main()
            upload.assert_called_once_with()
            self.assertEqual(remote.call_args_list[0].args[0], "python3 -u scripts/check.py --checkpoint")
            record.assert_not_called()

    def test_timings_count_batch_once(self):
        out = b"Built Curvature.Example (0.25s)\nBuilding Curvature.Other (800ms)\n"
        ws.log_batch([1, 2], {1: (1, out), 2: (0, out)}, 1, 2, 3, 5)
        with redirect_stdout(io.StringIO()) as report:
            ws.timings()
        self.assertIn("1 batches, 2 requests, 1 failed", report.getvalue())
        self.assertIn("0.8s  Curvature.Other", report.getvalue())

    def test_private_socket_only(self):
        with patch.dict(os.environ, {"L2C_SSH_REUSE": "0"}):
            self.assertEqual(ws.ssh_options(), ws.SSH)
        d = self.lean / ".lake/ws-ssh"
        d.mkdir(parents=True, exist_ok=True)
        d.chmod(0o755)
        self.assertEqual(ws.ssh_options(), ws.SSH)


if __name__ == "__main__":
    unittest.main()
