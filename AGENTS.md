# Working with Verified Bible

## AnTT verification

Run both AnTT kernels in parallel whenever the machine can accommodate them. Build the cache once, freeze it read-only and start separate `antt-core --kernel new` and `antt-core --kernel proved` processes on that same cache. The pinned checker runs `--kernel both` sequentially. Increasing `-j` alone does not overlap the kernels.

Reserve at least two CPU workers per active pair and use the available cores across independent batches. Budget for both processes, concurrent elaboration and peak memory. Reduce simultaneous batches first if memory is tight. Use a serial fallback only when necessary and record why. Measure elapsed time before claiming a speedup.

Use identical proof limits, native extensions and axiom policy for both kernels. Require both to exit successfully, report the expected item count and zero omissions, and leave the cache unchanged. A missing, interrupted or failed kernel leaves the batch unverified.

Use `python3 -B AnTT/check.py Bible.Nile.frogs --parallel-kernels --timing` for a small replay. Parallel kernels are the default. Use `--workers` for threads per kernel and `--jobs` for simultaneous batches. Allow room for twice the per-kernel worker count in each active batch. Check the timing records on stderr for actual overlap.

Keep the corresponding Lean source revision and any changes to translated helper proofs identifiable.
