# Verified Bible

Lean 4 models for [Bible.yachts](https://bible.yachts). A checked theorem establishes a consequence of its premises. The choice of premises, interpretation, names and passage references still require editorial judgment.

## Check from source

Install the toolchain in `lean-toolchain` and Python 3.11 or later. Run

```sh
lake update
python3 verify.py
python3 quotations.py
```

With an existing checkout of [VerifiedTalmud](https://github.com/firstpair/verifiedtalmud), skip the update and pass `--talmud /path/to/verifiedtalmud` to both scripts. They check the revision in `lakefile.toml` and build the necessary imports in isolation. Their cache depends on the Lean version, sources, imported modules and compiled object hashes. Set `LEAN_JOBS` to control the number of workers. Both checks query Lean for the axioms of each result and reject dependencies outside `propext`, `Classical.choice` and `Quot.sound`.

The default Lake target covers the arguments. The quotation module is a separate target because it imports thousands of modules. The Python checks also validate the exported registers.

## Arguments

The five files in Bible cover 93 arguments from all 73 books, including 15 shared models in Agreements. The source notes state each question, its Douay–Rheims passages and assumptions. For example, the comparison of Jordan heights takes its numbers from the commentary. Joshua 3:16 itself describes a heap. Each shared model imports the corresponding Talmud proofs and proves a biconditional under its stated assumptions.

The website reads `statements.json`. Editorial name associations are separate from constants that occur in the theorem type. Many further arguments and connections remain to be formalized.

## Hebrew quotations

`Quotations.lean` checks 3,410 quotations in 2,498 imported modules against 2,370 Hebrew verses. `quotations.json` records the Hebrew reference, words, zero-based verse offset, Talmud reference and linked declarations. The Hebrew text comes from the Westminster Leningrad Codex via [Bible Databases](https://github.com/scrollmapper/bible_databases). Numbers follow the Hebrew edition here. The site adds a separate Douay reference.

The generator parses explicit book, chapter and verse references in Talmud word lists. It splits the Hebrew verse at spaces and maqaf, retains Hebrew letters, and takes the longest exact run of at least three words immediately after the reference. It leaves paraphrases, shorter matches and implicit citations unclassified. To regenerate, pass `--generate path/to/he.json` to the quotation script. The JSON maps three-letter book codes to chapter arrays of verse strings. The committed sources suffice to check the existing proofs.

Each biconditional accepts an arbitrary word list on the Bible side exactly when the Talmud excerpt matches it and the linked results hold. The forward direction supplies the actual imported proofs. The reverse direction projects the matching text. This establishes agreement on the quoted words. It does **not** derive the commentary from scripture or establish equivalence of interpretations. The shared arguments have their own proofs for that purpose.
