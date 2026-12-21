"""Validate the parallel checker without needing an installation of AnTT."""

import io
import json
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Barrier
from unittest.mock import patch

if __package__:
    from . import check, kernel_pair
else:
    import check
    import kernel_pair


def example(kernel):
    return (
        f"kernel: {kernel}\n"
        "3 modules checked; not checked: 0 files with statements alone, "
        "0 second files with the same items; not read: 2 other files\n"
        "checked: 24 items\npassed\n"
    )


class KernelTests(unittest.TestCase):
    def test_bad_reports(self):
        clean = example("new")
        self.assertEqual(kernel_pair.accepted(clean, "new", "passed"), {"items": 24, "modules": 3})
        for text in (
            clean * 2,
            example("proved"),
            clean.replace("0 files", "1 file"),
            clean.replace("0 second", "2 second"),
            clean.replace("24 items", "0 items"),
            clean.replace("3 modules", "0 modules"),
            clean.replace("passed", "not passed"),
        ):
            with self.subTest(text=text), self.assertRaises(ValueError):
                kernel_pair.accepted(text, "new", text.strip().splitlines()[-1])
        with self.assertRaises(ValueError):
            kernel_pair.accepted(clean, "new", "passed", 3)

    def test_parallel_default_and_cpu_budget(self):
        with patch.object(check, "cpu_count", return_value=8):
            args = check.arguments(["--all"])
            self.assertTrue(args.parallel)
            self.assertEqual(args.workers, 3)
            self.assertEqual(check.arguments(["--all", "--jobs", "2"]).workers, 2)
            self.assertFalse(check.arguments(["--all", "--serial-kernels"]).parallel)

    def test_heavy_batches_keep_both_kernels_and_reclaim_idle_workers(self):
        with patch.object(check, "cpu_count", return_value=8):
            many = check.arguments(["--all", "--jobs", "4"])
            self.assertEqual(many.workers, 1)
            self.assertEqual(check.workers_for(many, 1), 3)
            chosen = check.arguments(["--all", "--jobs", "4", "--workers", "2"])
            self.assertEqual(check.workers_for(chosen, 1), 2)
            single = check.arguments(["Bible.Nile.frogs", "--jobs", "4"])
            self.assertEqual(single.workers, 3)
            self.assertTrue(many.parallel and chosen.parallel and single.parallel)
        files = [103572, 69999, 168228, 5432, 70000]
        with patch.object(check, "manifest", side_effect=lambda n: ({}, {"each": n})):
            self.assertEqual(list(check.groups(files, 4)),
                             [[69999, 5432], [103572], [168228], [70000]])
        self.assertEqual(list(check.groups(files, 1)), [files])

    def test_immutable_shared_cache(self):
        barrier = Barrier(2, timeout=4)
        with TemporaryDirectory() as tmp:
            cache = Path(tmp)
            f = cache / "module.oantt"
            f.write_text("contents")
            original = f.stat().st_mode

            def run(k):
                barrier.wait()
                self.assertEqual(f.stat().st_mode & 0o222, 0)
                self.assertEqual(cache.stat().st_mode & 0o222, 0)
                return dict(items=24, modules=3)

            result = kernel_pair.pair(cache, run, expected=24)
            self.assertEqual(set(result["kernels"]), {"new", "proved"})
            self.assertEqual(f.stat().st_mode, original)
            with self.assertRaisesRegex(ValueError, "changed"):
                with kernel_pair.frozen(cache):
                    f.chmod(0o600)
                    f.write_text("different")

    def test_either_kernel_can_veto(self):
        with TemporaryDirectory() as tmp:
            cache = Path(tmp)
            (cache / "module.oantt").write_text("contents")
            for failed in ("new", "proved"):

                def run(k):
                    if k == failed:
                        raise ValueError("kernel failed")
                    return dict(items=24, modules=3)

                with self.assertRaisesRegex(ValueError, "kernel failed"):
                    kernel_pair.pair(cache, run, expected=24)
            with self.assertRaisesRegex(ValueError, "Different"):
                kernel_pair.pair(cache, lambda k: dict(items=23 if k == "proved" else 24, modules=3))
            with self.assertRaisesRegex(ValueError, "Unexpected"):
                kernel_pair.pair(cache, lambda k: dict(items=24, modules=3), expected=23)

    def test_receipts(self):
        with TemporaryDirectory() as tmp:
            p = Path(tmp) / "sample.json"
            p.write_text(
                json.dumps(
                    {
                        "targets": ["n"],
                        "verdict": "PASSED: 7 of 7 declarations; each kernel checked 24 items",
                    }
                )
            )
            line = json.dumps(check.manifest(p)[1]) + "\n"
            check.compare([p], io.StringIO(line))
            for data in ("", line * 2, line.replace("passed", "failed"), line.replace("24", "23")):
                with self.assertRaises(ValueError):
                    check.compare([p], io.StringIO(data))
            p.write_text(p.read_text().replace("7 of 7", "6 of 7"))
            with self.assertRaises(ValueError):
                check.manifest(p)


if __name__ == "__main__":
    unittest.main()
