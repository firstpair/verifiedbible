# Reading AnTT in Verified Bible

Open [Aaron’s profile](sources/src/Concordance/Names/A.antt.in#L12628) and read the four fields together.

```text
english = "Aaron";
hebrew = "אַהֲרֹן";
greek = "Ἀαρών";
strong = "H0175";
```

Seven Unicode scalars spell this Hebrew name, including three vowel marks. They stay in the same order. In [the Exodus spelling proof](sources/src/Bible/ExodusSanctuaryAgreements.antt.in#L1041), the character under discussion is a single samekh, `charLit "ס"`. See [Aaron’s ascent beside the Lean proof](https://bible.yachts/#proofs?q=Bible.Quotations.shared_AaronAscent_words_17&show=Bible.Quotations.shared_AaronAscent_words_17&view=both) for a longer quotation.

[Download the single-file reader](https://github.com/firstpair/verifiedbible/releases/download/readable-antt-1/verified-bible-reader-1.html) for offline use. Open the saved file in a current browser. It embeds the six reading languages and both proof texts. External references need a connection. The [reader source](https://github.com/firstpair/bibleyachts#quoted-proof-links-and-the-offline-reader) includes the build instructions and credits.

## Which text am I seeing?

| Where | What you can do |
| --- | --- |
| [Bible.yachts](https://bible.yachts/#about) | Use **Reading** for Hebrew, word lists and common mathematical operators. **Copy** takes the text in view. Select **Source** first to copy the exact archived declaration. |
| [Editable inputs](sources/src) | Read or edit `.antt.in` files with Hebrew between quotes. The bridge accepts these files. |
| [Stock projects](https://github.com/firstpair/verifiedbible/releases/download/readable-antt-1/verified-bible-stock-antt-1.tar.zst) | Open a complete `.antt` project per batch. Run it on unmodified AnTT. The [checksums](https://github.com/firstpair/verifiedbible/releases/download/readable-antt-1/SHA256SUMS) cover the download. |
| [Original archive](https://github.com/firstpair/verifiedbible/tree/871e5ff16cc5a01081caace9b12b58c1e5f4f412/AnTT) | Inspect the original constructor spellings, manifests and their line references. |

The pinned AnTT lexer rejects raw Hebrew letters even between quotes. The stock files encode them with scalar escapes. Native AnTT text and Lean’s translated `String` have different types. The transparent `LeanText` definitions convert between them. They use the stock `nat`, `char` and `string` extensions. The axiom allowlist stays the same. Literal word lists use brackets. A shared tail stays visible in an expression such as `("one" ∷ "two" ∷ s3)`. Computed values keep their computations.

## Match the reader’s line links

In the web reader, **Quoted input** leads to the editable declaration. For long modules, **Quoted proof** goes to a smaller page. [Aaron’s ascent](excerpts/0092.txt#L538) is one example. The number above it points back to [the full input](sources/src/Quotations.antt.in#L169815). The 242 pages contain 3,573 complete declarations from 31 modules. The audit rebuilds each page from the corresponding input and checks every byte. Edit the full input when changing a proof.

Quoting changes line numbers. [The line mapper](tools/map_lines.py) checks the names and order of all 54,759 public declarations in the edited files against the archive. It writes 64 small compressed maps for [the site](https://github.com/firstpair/bibleyachts). The site fetches one map at a time. The offline reader includes them in the download.

```sh
python3 -B AnTT/reading/tools/map_lines.py --shards quoted-lines
python3 -B AnTT/reading/tools/map_lines.py --shards quoted-lines --check
python3 -B AnTT/quoted.py --links by-name.json
```

The last command locates every registered result by its Lean name, translated symbol and source file. Use fresh output paths when writing maps or links. The check accepts an existing directory.

## Find a theorem

From the repository root, use Python 3.11 or later. The first command prints the declaration and its location. The other two show the matching stock and archived spellings. Some modules exceed GitHub’s preview limit.

```sh
python3 -B AnTT/quoted.py Bible.Quotations.shared_AaronAscent_words_17
python3 -B AnTT/quoted.py Bible.ExodusSanctuaryAgreements.spelling --spelling stock
python3 -B AnTT/quoted.py Bible.ExodusSanctuaryAgreements.spelling --spelling original
```

The [index](../theorems.json) contains all 19,225 Lean names. `--links locations.json` produces a new table of reading paths, line numbers and symbols. A module without a changed literal keeps its original file. Line numbers can differ between forms.

## Rebuild, edit and check

Use Linux, `zstd` and the [pinned stock AnTT tools](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt) with `antt` and `antt-core` on `PATH`. Adjust the library path and choose new output directories. The layout tools are included here.

```sh
python3 -B AnTT/quoted.py Bible.ExodusSanctuaryAgreements.spelling \
  --extract /tmp/bible-spelling --antt-root "$HOME/src/rattle/antt" --check -j 4
cp -R /tmp/bible-spelling/reading /tmp/bible-spelling-edits
# Edit a .antt.in file under /tmp/bible-spelling-edits/src
python3 -B AnTT/quoted.py Bible.ExodusSanctuaryAgreements.spelling \
  --edits /tmp/bible-spelling-edits --extract /tmp/bible-spelling-new \
  --antt-root "$HOME/src/rattle/antt" --check -j 4
```

A batch can use a different version of a dependency from the one in another batch. Extraction follows its original manifest and checks the assembled stock files against the published digest. A run with `--edits` is a new experiment. Read the changed statement before interpreting the result. Changing both a claim and its proof can produce a different valid theorem.

Look for `charLit "ס"` in `src/Bible/ExodusSanctuaryAgreements.antt.in`. The equivalent spelling `charLit "\u{5e1}"` still denotes one samekh. A word inside `charLit` is invalid.

## Open the stock download

Download the stock archive and `SHA256SUMS` from [the release](https://github.com/firstpair/verifiedbible/releases/tag/readable-antt-1). In a fresh directory with `zstd`, `tar` and Python, verify the download and open one proof.

```sh
grep '  verified-bible-stock-antt-1\.tar\.zst$' SHA256SUMS | shasum -a 256 -c -
zstd -qdc verified-bible-stock-antt-1.tar.zst | tar xf -
cd verified-bible-stock
python3 -B stock.py Bible.Quotations.shared_AaronAscent_words_17
python3 -B stock.py --audit
```

The lookup reports the translated symbol and the line where it starts. The audit checks the stock project files and locates every indexed declaration. Use `--check --antt-root "$HOME/src/rattle/antt"` with a theorem name on Linux to run both kernels. Files in different batches can share storage through hard links. Use a fresh copy for experiments.

## Check the text

The [term comparison](tools/compare_terms.py) walks corresponding declarations in order. It expands recognized abbreviations for characters, strings and lists, then compares the resulting tokens. It checked 693,079 changed signatures and bodies. This gives a separate way to catch a change to a claim that might still have a valid proof.

The [literal comparison](tools/collection.py) decodes both spellings and checks the order of every Unicode scalar. Across 16,369 distinct changed module versions, it matched 9,798,612 quoted values containing 230,683,766 scalars. Of these values, 5,355,843 contain a Hebrew letter and 111,863 contain a Hebrew combining mark.

These counts include individual characters, character lists and alternate versions of the same module. A repeated word counts each time it occurs in the source. A dependency used in several batches counts once per distinct source digest. The `comparison` fields in [run.json](run.json) give the expected totals for `--audit`.

## Check the collection

The [run summary](run.json) and [paired reports](checks.jsonl) cover 259 batches with 19,225 registered targets. Both kernels ran concurrently on the same frozen cache for every batch. Each checked 3,344,732 items across the collection. Shared dependencies are counted once per batch. Each project includes six items from `LeanText`. In seven projects the number of internal definitions also changed. See [how we checked the citation directory](CITATIONS.md) for the counts and a worked example. The original receipts still describe the archived sources.

The [file table](digests.tsv) connects each changed primary or context module with its original, editable and stock SHA-256 digests. These 3,330 files contain 955,624 folded string occurrences, 77,581 closed word lists and 11,807 prefixes with a shared tail. They include 12,229 registered declarations. Alternate versions are rebuilt from the packed archive. The full audit processes 24,334 distinct module versions, including those variants.

```sh
python3 -B -m unittest discover -s AnTT/reading/tools
python3 -B AnTT/reading/tools/compare_names.py
python3 -B AnTT/quoted.py --inventory
python3 -B AnTT/quoted.py --audit -j 4
python3 -B AnTT/quoted.py --audit --bundle verified-bible-stock-antt-1.tar.zst -j 4
python3 -B AnTT/quoted.py --audit --check -j 2 --workers 1 --batches 2 \
  --antt-root "$HOME/src/rattle/antt" > fresh-pairs.jsonl
```

The name check matches the readable profiles to their Lean records by key. It compares English, Hebrew, Greek, Strong’s number, aliases, kind, era, summary, detail and relationship labels in order. It covers all 7,486 profiles, including 3,837 with Hebrew text, 600 with Greek text, 7,863 aliases and 11,039 relationship labels. The profile text comes from [the attributed concordance](../../README.md).

`--inventory` validates the recorded counts, manifest digests and overlap. `--audit` also rebuilds every distinct module, compares the editable inputs byte for byte, independently decodes the quoted text in both forms and checks each batch’s stock source digest. The digest covers the sorted pairs of relative source path and SHA-256, serialized as compact JSON. `--bundle` exports the stock projects. Only `--check` runs the proof tools. Reserve several gigabytes of temporary storage for the last two commands. A full kernel replay can take hours. Budget for both kernels per batch. The largest batches run one at a time.

The layout digest in each report identifies the bridge used for that run. The final bridge additionally folds characters whose types were implicit in the export, such as the yod in [the plant name `גרגיר`](sources/src/VerifiedTalmud/YomaPlantWord.antt.in#L239). We reran both kernels on every batch whose source bytes changed. Regeneration uses the final bridge for the whole collection. Every result must still match the digest of the source checked for that batch.

The [quoted-string tools](tools/lean_strings.py) are included from [the bridge revision](https://github.com/alexy/rattle/tree/7d34e981a43bdce01a84eb2415d0bfcce16b210b/antt/mathlib/tools). They change how the translated terms are written. The original human choices of premises, transcription and interpretation still require review.
