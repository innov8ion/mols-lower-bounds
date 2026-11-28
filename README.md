# New lower bounds for mutually orthogonal Latin squares, in Lean 4

A machine-checked Lean 4 proof of the 14 new lower bounds on **N(n)**, the maximum number of mutually orthogonal Latin squares (MOLS) of order n, that Christopher D. Rosin gives for orders below 100 in [*Improved Lower Bounds for Mutually Orthogonal Latin Squares (MOLS) at 33 Orders*](https://arxiv.org/abs/2611.16299) (arXiv:2611.16299, 2026).

| n | 2024 bound | New bound | | n | 2024 bound | New bound |
|---:|---:|---:|---|---:|---:|---:|
| **22** | 3 | **4** | | 78 | 6 | 7 |
| 45 | 6 | 7 | | 80 | 9 | 10 |
| 50 | 6 | 7 | | 85 | 6 | 7 |
| 54 | 8 | 9 | | 90 | 6 | 8 |
| 60 | 5 | 6 | | 92 | 6 | 7 |
| 72 | 7 | 8 | | 96 | 10 | 11 |
| 74 | 5 | 6 | | 98 | 6 | 7 |

The 2024 bounds are from the compilation of Miller, Abel, Valkov and Fraser, as listed in Rosin's Table 1. These are all of Rosin's improvements below 120.

```lean
theorem MolsBounds.le_maxMOLS_22 : 4 ≤ Erdos724.maxMOLS 22
-- … and likewise for the other 13 orders
```

`Erdos724.maxMOLS` is the definition of N(n) in [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/724.lean) (Erdős Problem #724). It is copied verbatim, with `LatinSquare` and `Erdos724.IsOrthogonal`, into `MolsBounds/Defs.lean` (Apache-2.0).

## What is new, and what is not

- **The constructions are Rosin's,** found by GPT-6 Astra. The paper reports that each set was verified with Python code written by the author, and that Claude Opus 5.5 independently reproduced the constructions from their descriptions.
- **This is an independent formal verification.** The Lean kernel re-checks every one of the explicit squares and every pair. As far as we can find, these bounds had no formal proof before.
- **The order-22 result** completes N(n) ≥ 4 for all n > 10, together with earlier results for the other orders (Rosin, Introduction). That corollary is not formalized here; only the 14 bounds are.
- **Not included:** Rosin's 19 bounds for 120 ≤ n < 500.

## How the proof works

1. **Encoding.** Each square is a list of n numbers, one per row, with entry j of row i in the 9-bit field at position j (`MolsBounds.ent`).
2. **One condition.** Row-Latin, column-Latin and orthogonality each say that a map from the n² cells to n² keys is injective: the keys are i·n + Lᵢⱼ, j·n + Lᵢⱼ and Aᵢⱼ·n + Bᵢⱼ.
3. **One check, proved once.** `covers` sets one bit per key and asks for the full mask 2^(n²) − 1 from exactly n² keys. `nodup_of_covers` proves, by the pigeonhole principle, that the keys are then distinct. `le_maxMOLS` turns a passing list of squares into `k ≤ maxMOLS n`; it holds for any list that passes, so neither the data nor the generator is trusted.
4. **Bounded memory.** Each square and each pair is checked by `decide +kernel` in its own theorem, and `simp` combines them. Every order builds in under 100 seconds and 4 GB.

A tampering test (two entries of one row swapped) makes the kernel evaluate the check to `false`.

## Files

| Path | Contents |
| --- | --- |
| `Challenge.lean` | The statements to audit: the definitions and the 14 theorems, Mathlib imports only |
| `Solution.lean` | Re-exports the proved theorems; `comparator.json` checks them against `Challenge.lean` |
| `MolsBounds/Defs.lean` | `LatinSquare`, `Erdos724.IsOrthogonal` and `Erdos724.maxMOLS`, copied from formal-conjectures |
| `MolsBounds/Core.lean` | The checker and its soundness proof |
| `MolsBounds/Data/N0nn.lean` | Generated: the squares of order nn and the kernel checks |
| `data/rosin2026/` | Rosin's squares, unchanged (MIT), with their source commit |
| `gen/emit.py` | The generator |
| `formalization.yaml` | Sources, authorship and AI use, in the [formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) format |
| `scripts/`, `.github/` | The [Palomar](https://palomar-registry.org/) template's source, metadata and Comparator checks, run in CI |

## Building

Pinned to Lean v4.36.0 and Mathlib `fc4f59e`. Every Lean file is a module, as the Palomar registry requires.

```sh
lake exe cache get               # fetch prebuilt Mathlib
lake build                       # about 15 minutes, up to 4 GB per module
./scripts/verify-comparator.sh   # Linux with bubblewrap: check Solution against Challenge
```

To regenerate the data modules: `python3 gen/emit.py data/rosin2026 MolsBounds/Data $(ls data/rosin2026/mols_*.txt | xargs -n1 basename)`.

## How to cite

Goldstick, D. I. (2026). *Lean 4 Verification of Rosin's New Lower Bounds for Mutually Orthogonal Latin Squares (Orders Below 100)*. Zenodo. https://doi.org/10.5281/zenodo.24619948 (all versions; v1.0.0 is https://doi.org/10.5281/zenodo.24619949). See also [`CITATION.cff`](CITATION.cff).

## Credits and AI use

- **Constructions:** Christopher D. Rosin (arXiv:2611.16299), found with GPT-6 Astra; data at [Constructive-Codes/MOLS](https://github.com/Constructive-Codes/MOLS).
- **Definitions:** the formal-conjectures project (Apache-2.0).
- **Formalization:** David I. Goldstick ([ORCID 0009-0000-3722-2887](https://orcid.org/0009-0000-3722-2887)), 2026.

The formalization was produced with Claude (Anthropic) in Claude Code, using the model Claude Opus 5.5, under the direction of David I. Goldstick, who is responsible for this work.

## References

- C. D. Rosin, *Improved Lower Bounds for Mutually Orthogonal Latin Squares (MOLS) at 33 Orders*, arXiv:2611.16299 (2026). https://arxiv.org/abs/2611.16299
- A. Miller, R. J. R. Abel, I. Valkov and D. Fraser, *Implementing the MOLS table for n up to 500*, Symmetry 16 (2024) 1678. https://doi.org/10.3390/sym16121678
- R. J. R. Abel, C. J. Colbourn and J. H. Dinitz, *Mutually orthogonal Latin squares (MOLS)*, in C. J. Colbourn and J. H. Dinitz (eds.), *Handbook of Combinatorial Designs*, 2nd ed., Chapman & Hall/CRC (2007) 160–193.

## License

The Lean code and generator are Apache-2.0 (see [`LICENSE`](LICENSE)). Rosin's data in `data/rosin2026/` is MIT (see [`data/rosin2026/LICENSE`](data/rosin2026/LICENSE)).
