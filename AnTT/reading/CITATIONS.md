# Why did the Bible item count change?

The 19,225 registered results stayed the same. Both kernels also check the definitions used in their proofs. A long term can become several internal definitions. Their number depends on how the term is written.

In the Judith tables, AnTT checked 93,834 items in the archive and 93,141 in the quoted edition. To see where the difference went, start with the Leviticus entries in the citation directory. The original `citations_lev` needed 607 numbered helpers. The quoted form needed 532. Both still had the same name and place in the directory.

Here is the arithmetic for the whole batch.

| Part | Archived | Quoted |
| --- | ---: | ---: |
| Shared items, including the 144 ordinary directory entries | 89,792 | 89,792 |
| Numbered definitions inside the citation directory | 4,042 | 3,343 |
| The `LeanText` module | 0 | 6 |
| Items checked by each kernel | 93,834 | 93,141 |

## Seven manifests import the citation directory

The path `src/Citations/Directory.antt` appears in all seven manifests. It refers to 7 distinct versions of the file. Compare each project with its own archive. In `Variants.Books.BZep` the directory had 39,587 entries that matched across the two runs. Here `citations_lev` went from 601 numbered helpers to 532. The helper count for the entire directory went from 8,413 to 6,993.

The directory column counts matched entries inside that one module. They are already included in the shared items for the full project. Add the old helpers to the shared items for the archived total. For the quoted total, add the new helpers and the six items from `LeanText`.

| Batch | Directory | Shared items | Old helpers | New helpers | Archived total | Quoted total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [Citations](../batches/supplement-Citations.json) | 198 | 80,299 | 4,042 | 3,343 | 84,341 | 83,648 |
| [Concordance.Names.Y](../batches/supplement-Concordance.Names.Y.json) | 198 | 82,594 | 4,042 | 3,343 | 86,636 | 85,943 |
| [Editions.he.BZep](../batches/supplement-Editions.he.BZep.json) | 39,590 | 162,695 | 8,412 | 6,992 | 171,107 | 169,693 |
| [Variants.Books.BZep](../batches/supplement-Variants.Books.BZep.json) | 39,587 | 159,815 | 8,413 | 6,993 | 168,228 | 166,814 |
| [Variants.Search](../batches/supplement-Variants.Search.json) | 198 | 83,948 | 4,042 | 3,343 | 87,990 | 87,297 |
| [Versions.Tables.BJdt](../batches/supplement-Versions.Tables.BJdt.json) | 144 | 89,792 | 4,042 | 3,343 | 93,834 | 93,141 |
| [Versions.ru.BZec](../batches/supplement-Versions.ru.BZec.json) | 263 | 99,530 | 4,042 | 3,343 | 103,572 | 102,879 |

Across the 259 projects, each kernel checked 3,349,513 archived items. Each quoted project gained six items from the transparent text definitions, or 1,554 in all. The seven directories together used 6,335 fewer numbered helpers. The resulting total is **3,344,732 items per kernel**. Dependencies recur across batches.

## How to check the difference

The pinned AnTT [elaborator rules, F5](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/docs/elaborator/s5-metavariables.md#59-the-comparison-and-the-spelling-of-a-solution) describe when the compiler names a shared part of a large expression `f.@k`. The suffix is a number assigned during elaboration.

[The comparison program](tools/compare_items.py) reads each artifact’s item directory and matches its source digest to the corresponding local file. It requires a one-to-one mapping of modules apart from `ml.LeanText`. It compares the declaration count in every shared module, the item names, their kinds and the lists of axioms recorded for sealed statements. It checks the six expected names in `ml.LeanText` separately.

The sole variable counts belong to numbered definitions under `ml.Citations.Directory`. Each of their owners must still be present. Their numbers must run from zero without gaps. The script counts them by owner and checks both totals against both kernel reports. A changed theorem name, missing owner, changed item kind or changed statement axiom list fails the comparison.

Each of these seven rows in [the reports](checks.jsonl) has a `citation_check` object with the original kernel reports, the shared item index digest and the old and new helper counts for each owner. For a fresh comparison of the Judith batch, install the [pinned tools](README.md#rebuild-edit-and-check) on Linux. Run the following from the repository root.

```sh
python3 -B AnTT/reading/tools/compare_items.py supplement-Versions.Tables.BJdt \
  --antt-root "$HOME/src/rattle/antt" -j 4 --workers 2
```

This rebuilds both projects, using a new cache for each. The two kernels run together on each frozen cache. Other manifests in the table can be checked by substituting the corresponding file name without `.json`. Keep the `supplement-` prefix.

An item inventory cannot establish that two statements mean the same thing. The [full source audit](README.md#check-the-collection) also compares the changed signatures and proof bodies, including literal order and Unicode scalars. The historical and interpretive decisions behind each statement are still open to review.
