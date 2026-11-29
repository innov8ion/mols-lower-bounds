# New lower bounds for mutually orthogonal Latin squares, in Lean 4

A machine-checked Lean 4 proof of all 33 new lower bounds on **N(n)**, the maximum number of mutually orthogonal Latin squares (MOLS) of order n, that Christopher D. Rosin gives in [*Improved Lower Bounds for Mutually Orthogonal Latin Squares (MOLS) at 33 Orders*](https://arxiv.org/abs/2611.16299) (arXiv:2611.16299, 2026). This is the paper's Theorem 2.1.

**Registered on Palomar** as [PALOMAR-2026-11-29-000033](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-29-000033&version=1): version 1 is release v1.1.0 (commit `abb3451`, all 33 bounds). It was registered after Palomar's mechanical verification with `lake comparator` and its automated review of the statements.

| n | 2024 | New | | n | 2024 | New | | n | 2024 | New |
|---:|---:|---:|---|---:|---:|---:|---|---:|---:|---:|
| 22 | 3 | **4** | | 92 | 6 | **7** | | 324 | 8 | **11** |
| 45 | 6 | **7** | | 96 | 10 | **11** | | 328 | 7 | **9** |
| 50 | 6 | **7** | | 98 | 6 | **7** | | 335 | 6 | **9** |
| 54 | 8 | **9** | | 144 | 10 | **14** | | 427 | 7 | **12** |
| 60 | 5 | **6** | | 162 | 6 | **9** | | 430 | 6 | **11** |
| 72 | 7 | **8** | | 175 | 6 | **7** | | 442 | 7 | **11** |
| 74 | 5 | **6** | | 183 | 6 | **7** | | 456 | 7 | **11** |
| 78 | 6 | **7** | | 192 | 7 | **9** | | 469 | 8 | **11** |
| 80 | 9 | **10** | | 207 | 8 | **9** | | 482 | 6 | **7** |
| 85 | 6 | **7** | | 225 | 8 | **9** | | 486 | 8 | **9** |
| 90 | 6 | **8** | | 288 | 15 | **17** | | 494 | 6 | **11** |

"2024" is the bound in the compilation of Miller, Abel, Valkov and Fraser, as listed in Rosin's Table 1; "New" is the number of squares constructed and proved here.

```lean
theorem MolsBounds.le_maxMOLS_22 : 4 ≤ Erdos724.maxMOLS 22
theorem MolsBounds.le_maxMOLS_494 : 11 ≤ Erdos724.maxMOLS 494
-- … and likewise for the other 31 orders
```

`Erdos724.maxMOLS` is the definition of N(n) in [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/724.lean) (Erdős Problem #724). It is copied verbatim, with `LatinSquare` and `Erdos724.IsOrthogonal`, into `MolsBounds/Defs.lean` (Apache-2.0).

## What is new, and what is not

- **The constructions are Rosin's,** found by GPT-6 Astra. The paper reports that each set was verified with Python code written by the author, and that Claude Opus 5.5 independently reproduced the constructions from their descriptions.
- **This is an independent formal verification.** The Lean kernel re-checks every one of the explicit squares and every pair. As far as we can find, these bounds had no formal proof before.
- **The order-22 result** completes N(n) ≥ 4 for all n > 10, together with earlier results for the other orders (Rosin, Introduction). That corollary is not formalized here; only the 33 bounds are.
- **Version 1.0.0** proved the 14 bounds for orders below 100. Version 1.1.0 adds the 19 orders from 144 to 494 and replaces the checker with a faster one.

## How the proof works

1. **Encoding.** Each square is a list of n numbers, one per row, with entry j of row i in the 9-bit field at position j (`MolsBounds.fld`).
2. **Rows.** The n fields of a row must set exactly the n lowest bits of a mask. By the pigeonhole principle they are then distinct and below n (`nodup_of_covers`, `lt_of_covers`).
3. **Columns.** One n-bit mask per column collects that column's fields, row by row; every mask must end up full.
4. **Orthogonality of A and B.** For each row i the checker builds the row Rᵢ that has Bᵢⱼ at position Aᵢⱼ. `fld_place` proves that it does, given that row i of A has distinct fields. The rows Rᵢ must then have distinct fields in every column, which is the column check again. If two cells carried the same pair of symbols (x, y), two rows Rᵢ would both have y at position x.
5. **Soundness.** `le_maxMOLS` turns a passing list of squares into `k ≤ maxMOLS n`. It holds for any list that passes, so neither the data nor the generator is trusted.
6. **Speed and memory.** The loops that run once per entry call `Nat.shiftRight`, `Nat.mod`, `Nat.lor` and the recursors directly, which the kernel evaluates several times faster than notation and compiled recursion; each loop is proved equal to a plain list version. The rows of each square, its columns and each pair are checked by `decide +kernel` in separate theorems, and `simp` combines them.

A tampering test (two entries of one row swapped) makes the kernel evaluate the column and orthogonality checks to `false`.

## Files

| Path | Contents |
| --- | --- |
| `Challenge.lean` | The statements to audit: the definitions and the 33 theorems, Mathlib imports only |
| `Solution.lean` | Re-exports the proved theorems; `comparator.json` checks them against `Challenge.lean` |
| `MolsBounds/Defs.lean` | `LatinSquare`, `Erdos724.IsOrthogonal` and `Erdos724.maxMOLS`, copied from formal-conjectures |
| `MolsBounds/Core.lean` | The checker and its soundness proof |
| `MolsBounds/Data/Nnnn.lean` | Generated: the squares of order nnn and the kernel checks (about 56 MB in all) |
| `data/rosin2026/` | Rosin's squares (MIT), with their source commit; the 19 largest are stored compressed, as published |
| `gen/emit.py`, `gen/table.py` | The generator, and Rosin's Table 1 |
| `formalization.yaml` | Sources, authorship and AI use, in the [formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) format |
| `scripts/`, `.github/` | The [Palomar](https://palomar-registry.org/) template's source, metadata and Comparator checks, run in CI |

## Building

Pinned to Lean v4.36.0 and Mathlib `fc4f59e`. Every Lean file is a module, as the Palomar registry requires.

```sh
lake exe cache get               # fetch prebuilt Mathlib
lake build                       # all 33 orders
./scripts/verify-comparator.sh   # Linux with bubblewrap: check Solution against Challenge
```

On an Apple M4 a full build of the 33 data modules takes about 57 minutes. Built separately, the 14 orders below 100 take under 2 minutes and the other 19 take 49 minutes. The largest, order 494, takes about 6 minutes and 4.6 GB of memory. Each data module imports the one for the previous order, so Lake builds them one at a time; built in parallel, the largest orders need more memory than a 16 GB machine has.

To regenerate the data modules: `python3 gen/emit.py data/rosin2026 MolsBounds/Data $(ls data/rosin2026 | grep '^mols_')`.

## How to cite

Goldstick, D. I. (2026). *Lean 4 Verification of Rosin's New Lower Bounds for Mutually Orthogonal Latin Squares at 33 Orders*. Zenodo. https://doi.org/10.5281/zenodo.24619948 (all versions; v1.1.0 is https://doi.org/10.5281/zenodo.24637743, and v1.0.0, with the 14 orders below 100 only, is https://doi.org/10.5281/zenodo.24619949). See also [`CITATION.cff`](CITATION.cff).

## Credits and AI use

- **Constructions:** Christopher D. Rosin (arXiv:2611.16299), found with GPT-6 Astra; data at [Constructive-Codes/MOLS](https://github.com/Constructive-Codes/MOLS).
- **Definitions:** the formal-conjectures project (Apache-2.0).
- **Formalization:** David I. Goldstick ([ORCID 0009-0000-3722-2887](https://orcid.org/0009-0000-3722-2887)), 2026.

The formalization was produced with Claude (Anthropic) in Claude Code, using the models Claude Opus 5.5 and Claude Fable 5.2, under the direction of David I. Goldstick, who is responsible for this work.

## References

- C. D. Rosin, *Improved Lower Bounds for Mutually Orthogonal Latin Squares (MOLS) at 33 Orders*, arXiv:2611.16299 (2026). https://arxiv.org/abs/2611.16299
- A. Miller, R. J. R. Abel, I. Valkov and D. Fraser, *Implementing the MOLS table for n up to 500*, Symmetry 16 (2024) 1678. https://doi.org/10.3390/sym16121678
- R. J. R. Abel, C. J. Colbourn and J. H. Dinitz, *Mutually orthogonal Latin squares (MOLS)*, in C. J. Colbourn and J. H. Dinitz (eds.), *Handbook of Combinatorial Designs*, 2nd ed., Chapman & Hall/CRC (2007) 160–193.

## License

The Lean code and generator are Apache-2.0 (see [`LICENSE`](LICENSE)). Rosin's data in `data/rosin2026/` is MIT (see [`data/rosin2026/LICENSE`](data/rosin2026/LICENSE)).
