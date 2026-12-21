# AnTT proofs for Verified Bible

All **19,225** targets passed both AnTT kernels in 259 batches. The [theorem index](theorems.json) maps each Lean name to its batch, AnTT source location, translated symbol and reported axioms. The [summary](summary.json) groups the results by axiom use.

## Read a proof in its original language

[Follow Aaron’s ascent in both languages](https://bible.yachts/#proofs?q=Bible.Quotations.shared_AaronAscent_words_17&show=Bible.Quotations.shared_AaronAscent_words_17&view=both). On [Bible.yachts](https://bible.yachts/#about), **Reading** shows Hebrew, word lists and familiar operators. **Copy** takes the text on screen. Select **Source** first to copy the exact checked declaration.

The [reading guide](reading/README.md) explains the editable `.antt.in` files and the [complete stock AnTT projects](https://github.com/firstpair/verifiedbible/releases/download/readable-antt-1/verified-bible-stock-antt-1.tar.zst). The bridge converts quoted Hebrew to Unicode escapes for the stock lexer. You can look up a declaration from the repository root with Python 3.11 or later.

```sh
python3 -B AnTT/quoted.py Bible.Quotations.shared_AaronAscent_words_17
```

Each [stock project check](reading/run.json) covers the same targets and axiom policy as its original batch. Both stock kernels ran in parallel on one read-only cache per batch. The [original archive](sources/src) and its receipts stay available for the commands below.

## Find and replay a proof

Run these commands from the repository root with Python 3.11 or later and zstd on PATH. Choose a fresh extraction directory.

```sh
python3 AnTT/replay.py --audit
python3 AnTT/replay.py Bible.ActsAgreements.beholding --extract /tmp/verified-bible --antt-root "$HOME/src/rattle/antt"
```

The audit checks input and translated file hashes, batch membership, totals, source declarations and axiom counts.

For a web reader, run `python3 AnTT/replay.py --links /tmp/antt-links.json` to export each Lean name and its repository-relative AnTT path with a line anchor. Prefix each path with the GitHub blob URL for the same commit.

## Check both kernels in parallel

Use Linux with the `antt` and `antt-core` binaries from [Rattle revision 3237c14](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56) on your PATH. The [runner](check.py) follows [Verified Talmud’s procedure](https://github.com/firstpair/verifiedtalmud/blob/main/AnTT/check.py). It builds one cache per batch, makes the cache read-only and starts `new` and `proved` together. Each process must finish successfully with the expected item count and zero omissions. The runner checks the cache again afterwards.

```sh
python3 AnTT/check.py Bible.ActsAgreements.beholding --antt-root "$HOME/src/rattle/antt" --timing
```

The runner selects up to three threads per kernel based on the CPU quota. `--workers` sets that count explicitly. `--jobs` sets the number of concurrent batches. Two batches can occupy four kernel processes. Allow for their combined memory and the front end. For this collection the scheduler sets aside batches with 70,000 or more items and runs each on its own. The two kernels still run together and can use the freed CPU slots. The threshold is a scheduling choice based on the larger exports in this run. Reduce `--jobs` first if memory is tight. Use `--serial-kernels` only if one pair still cannot fit. A single `antt-core --kernel both` command runs the kernels in sequence in this revision.

For a full replay, allow several hours and ample temporary disk space. The first command writes one JSON line per successful batch. The second checks the receipts against all manifests without rerunning proofs.

```sh
python3 AnTT/check.py --all --parallel-kernels --antt-root "$HOME/src/rattle/antt" > replay.jsonl &&
python3 AnTT/check.py --compare replay.jsonl
```

Omit `--antt-root` if the library is in `/opt/antt`. The axiom allowlist is common to all batches. The theorem index records each target’s own axiom report.

## What the checks cover

The translator exported Lean 4.35.0 declarations and their dependencies. Each batch passed with an empty omission report. Kernel acceptance establishes the translated propositions under their premises, axioms and native natural-number extension. Correspondence to the original Lean statements depends on the translator. Interpretation of the underlying texts remains an editorial question.

The base identifier is `56f80f11d901674e55538594695637db2ef06aa7`. The snapshot identifier is the first 40 hex digits of the SHA-256 digest of the sorted input hash map serialized by Python json.dumps with sort_keys=True.

The [Lean revision](https://github.com/firstpair/verifiedbible/tree/47c31b014bdcd31ff7e5e8c7efe84ee8a9f590a5) includes 13,539 arguments, 3,472 quotations, 363 canon and register results, and 1,851 results across the editions, versions, variants, Psalter, maritime, citation and concordance modules. The [summary](summary.json) gives counts by module group.

Two batches required work on generated helper proofs. The [80-target Versions batch](batches/supplement-Variants.Books.BZep.json) needed 16 comparisons between two representations of a volume. The [27-target maritime and Psalter batch](batches/supplement-Editions.he.BZep.json) needed 18. Fourteen of the comparisons were identical. We [rebuilt them](https://github.com/firstpair/behind-the-scriptures/blob/main/scripts/volume_paths.py) from equalities for the translation function and the other chapters.

We also [rewrote seven list comparisons](https://github.com/firstpair/behind-the-scriptures/blob/main/scripts/citation_paths.py) in each export. Each entry now uses its own comparison at one common path coordinate. In the maritime export the 97th entry in Numbers uses the two positions of a repeated question in Chullin. [The correction for `hits`](https://github.com/firstpair/behind-the-scriptures/blob/main/scripts/numbers_path.py) carries the list along its equality when taking its length and reading its first and last entries. The 2,312 entries in each export, their order and the equality statements stayed fixed.

All Lean files, AnTT types and requested proof terms are unchanged. Each complete batch started from an empty cache and went through both kernels at 6 GiB per task. See `proof_repairs` and `citation_proofs` for the names and SHA-256 digests. Run the replay on the checked sources. The ordinary translator alone can reproduce the original refusals.

These proofs use the [Verified Talmud revision pinned by Lake](https://github.com/firstpair/verifiedtalmud/tree/448b26fac52a38d5c1605f9d49daa2af772ae5df). The imported Talmud modules count as dependencies. With the pinned checkout available, run `python3 AnTT/replay.py --audit --talmud-root .lake/packages/VerifiedTalmud` to check its 2,517 files against [imports.json](imports.json). See [inputs.json](inputs.json) for individual SHA-256 digests.

Browse [sources](sources/src) directly. Different batches can generate different contents for the same module. Each batch manifest records its exact files and hashes, project configuration, original archive digest, targets and verdict. Alternate files are stored in zstd blocks, with byte offsets and lengths in packs.json. Extract a single batch before compiling to restore its imports.
