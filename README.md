# putnam-proofs-lean

[![Lean build](https://github.com/efekamak/putnam-proofs-lean/actions/workflows/build.yml/badge.svg)](https://github.com/efekamak/putnam-proofs-lean/actions/workflows/build.yml)

Machine-checked Lean 4 + Mathlib proofs of **46 of 50** Putnam problems from
[PutnamBench](https://github.com/trishullab/PutnamBench) (commit `5fb50bb`), written by an
AI proving tool (Claude Opus plans the proof, Claude Sonnet proves the lemmas). The tool itself is not public;
the proofs are here so anyone can check them.

## Check them yourself

```
lake exe cache get
lake build
```

The CI on every push builds all files, rejects `sorry`, `native_decide` and new `axiom` declarations, and checks
that each main theorem depends only on `propext`, `Classical.choice` and `Quot.sound`
(each file ends with `#print axioms`).

Each theorem statement is PutnamBench's, unchanged except as noted below. The originals are in
[`statements/`](statements) for comparison.

## Results

| | solved |
|---|---|
| all | 46/50 (92%) |
| easy (A1-2, B1-2) | 19/20 |
| medium (A3-4, B3-4) | 16/18 |
| hard (A5-6, B5-6) | 11/12 |
| Putnam 2025 | 11/12 |

Median cost per problem was $0.41 (API prices), $0.68 per solved problem, and the median time was 4.5 minutes.

## Notes

- **Answers were given.** 31 problems ask for an answer. PutnamBench leaves it as `..._solution := sorry`; here
  PutnamBench's own reference answer was filled in, so the tool proved the answer but did not find it
  (27/31 solved). Proof-only problems: 19/19.
- **`decide +kernel`.** Three proofs (2021 A1, 2023 A1, 2024 A1) use `decide +kernel`, a computation checked by
  Lean's kernel with no extra axioms. `native_decide` is not used anywhere.
- **Adapted to current Mathlib (4 files).** `putnam_2021_a1` and `putnam_2025_a3` use `List.IsChain` where
  PutnamBench has the removed `List.Chain'` / `List.Chain`, with the same meaning. `putnam_2022_a4` and
  `putnam_2023_a2` mark the answer definition `noncomputable`.
- **Training data.** Solutions to older Putnam problems are online and may be in the models' training data.
  The 2025 problems are the least exposed.
- Not proved: 2020 A1, 2021 A4, 2022 A4, 2025 A5.

## All problems

| problem | topic | difficulty | proof | note |
|---|---|---|---|---|
| 1968 A1 | analysis | easy | [proof](PutnamProofs/putnam_1968_a1.lean) |  |
| 1969 A2 | linear algebra | easy | [proof](PutnamProofs/putnam_1969_a2.lean) |  |
| 1971 A3 | geometry | medium | [proof](PutnamProofs/putnam_1971_a3.lean) |  |
| 1973 A6 | combinatorics | hard | [proof](PutnamProofs/putnam_1973_a6.lean) |  |
| 1985 A3 | analysis | medium | [proof](PutnamProofs/putnam_1985_a3.lean) | answer given |
| 2004 B1 | algebra | easy | [proof](PutnamProofs/putnam_2004_b1.lean) |  |
| 2007 A3 | probability | medium | [proof](PutnamProofs/putnam_2007_a3.lean) | answer given |
| 2007 A4 | algebra | medium | [proof](PutnamProofs/putnam_2007_a4.lean) | answer given |
| 2007 B2 | analysis | easy | [proof](PutnamProofs/putnam_2007_b2.lean) |  |
| 2011 B5 | analysis | hard | [proof](PutnamProofs/putnam_2011_b5.lean) |  |
| 2017 B1 | geometry | easy | [proof](PutnamProofs/putnam_2017_b1.lean) |  |
| 2018 A3 | algebra | medium | [proof](PutnamProofs/putnam_2018_a3.lean) | answer given |
| 2018 A6 | geometry | hard | [proof](PutnamProofs/putnam_2018_a6.lean) |  |
| 2018 B3 | number theory | medium | [proof](PutnamProofs/putnam_2018_b3.lean) | answer given |
| 2019 B1 | combinatorics | easy | [proof](PutnamProofs/putnam_2019_b1.lean) | answer given |
| 2020 A1 | number theory | easy | not proved | answer given |
| 2020 B4 | combinatorics | medium | [proof](PutnamProofs/putnam_2020_b4.lean) | answer given |
| 2020 B6 | number theory | hard | [proof](PutnamProofs/putnam_2020_b6.lean) |  |
| 2021 A1 | combinatorics | easy | [proof](PutnamProofs/putnam_2021_a1.lean) | answer given, `decide +kernel` |
| 2021 A4 | analysis | medium | not proved | answer given |
| 2021 A6 | algebra | hard | [proof](PutnamProofs/putnam_2021_a6.lean) | answer given |
| 2021 B2 | analysis | easy | [proof](PutnamProofs/putnam_2021_b2.lean) | answer given |
| 2022 A2 | algebra | easy | [proof](PutnamProofs/putnam_2022_a2.lean) | answer given |
| 2022 A4 | probability | medium | not proved | answer given |
| 2022 A6 | algebra | hard | [proof](PutnamProofs/putnam_2022_a6.lean) | answer given |
| 2022 B1 | analysis | easy | [proof](PutnamProofs/putnam_2022_b1.lean) |  |
| 2022 B3 | combinatorics | medium | [proof](PutnamProofs/putnam_2022_b3.lean) | answer given |
| 2023 A1 | analysis | easy | [proof](PutnamProofs/putnam_2023_a1.lean) | answer given, `decide +kernel` |
| 2023 A2 | algebra | easy | [proof](PutnamProofs/putnam_2023_a2.lean) | answer given |
| 2023 A4 | geometry | medium | [proof](PutnamProofs/putnam_2023_a4.lean) |  |
| 2023 B3 | probability | medium | [proof](PutnamProofs/putnam_2023_b3.lean) | answer given |
| 2023 B6 | linear algebra | hard | [proof](PutnamProofs/putnam_2023_b6.lean) | answer given |
| 2024 A1 | number theory | easy | [proof](PutnamProofs/putnam_2024_a1.lean) | answer given, `decide +kernel` |
| 2024 A2 | algebra | easy | [proof](PutnamProofs/putnam_2024_a2.lean) | answer given |
| 2024 A4 | number theory | medium | [proof](PutnamProofs/putnam_2024_a4.lean) | answer given |
| 2024 A5 | probability | hard | [proof](PutnamProofs/putnam_2024_a5.lean) | answer given |
| 2024 B1 | combinatorics | easy | [proof](PutnamProofs/putnam_2024_b1.lean) | answer given |
| 2024 B3 | analysis | medium | [proof](PutnamProofs/putnam_2024_b3.lean) |  |
| 2025 A1 | number theory | easy | [proof](PutnamProofs/putnam_2025_a1.lean) |  |
| 2025 A2 | analysis | easy | [proof](PutnamProofs/putnam_2025_a2.lean) | answer given |
| 2025 A3 | combinatorics | medium | [proof](PutnamProofs/putnam_2025_a3.lean) | answer given |
| 2025 A4 | linear algebra | medium | [proof](PutnamProofs/putnam_2025_a4.lean) | answer given |
| 2025 A5 | combinatorics | hard | not proved | answer given |
| 2025 A6 | number theory | hard | [proof](PutnamProofs/putnam_2025_a6.lean) |  |
| 2025 B1 | geometry | easy | [proof](PutnamProofs/putnam_2025_b1.lean) |  |
| 2025 B2 | analysis | easy | [proof](PutnamProofs/putnam_2025_b2.lean) |  |
| 2025 B3 | number theory | medium | [proof](PutnamProofs/putnam_2025_b3.lean) | answer given |
| 2025 B4 | combinatorics | medium | [proof](PutnamProofs/putnam_2025_b4.lean) |  |
| 2025 B5 | number theory | hard | [proof](PutnamProofs/putnam_2025_b5.lean) |  |
| 2025 B6 | analysis | hard | [proof](PutnamProofs/putnam_2025_b6.lean) | answer given |

Theorem statements are from PutnamBench; see its repository for its license and citation.
