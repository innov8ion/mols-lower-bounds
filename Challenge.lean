/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Challenge: Rosin's lower bounds on N(n) for n < 100

The definitions `LatinSquare` (with its `Fintype` instance), `Erdos724.IsOrthogonal` and
`Erdos724.maxMOLS` are copied verbatim from google-deepmind/formal-conjectures at commit
`f606af160664c5a10952e9a957b100a1cd45bbeb`
(`FormalConjecturesForMathlib/Combinatorics/LatinSquare.lean` and
`FormalConjectures/ErdosProblems/724.lean`), Apache-2.0. Only the definitions used here are copied.

`Erdos724.maxMOLS n` is `N(n)`, the maximum number of mutually orthogonal Latin squares of order
`n` (OEIS A001438, with `N(n) = 1` for `n ≤ 1`).

C. D. Rosin, *Improved Lower Bounds for Mutually Orthogonal Latin Squares (MOLS) at 33 Orders*,
arXiv:2611.16299 (2026), constructs new sets of MOLS, found by GPT-6 Astra, improving the best known
lower bounds on `N(n)` for 33 orders. The statements below are the 14 orders below 100.
-/

@[expose] public section

variable {n : ℕ}

open Finset

/--
A latin square of order `n` is an `n × n` matrix with entries in `Fin n` such that each symbol
appears exactly once in every row and exactly once in every column.
-/
structure LatinSquare (n : ℕ) where
  mat : Matrix (Fin n) (Fin n) (Fin n)
  /-- Each row is a permutation of `Fin n`. -/
  row_injective : ∀ i, Function.Injective (mat i)
  /-- Each column is a permutation of `Fin n`. -/
  col_injective : ∀ j, Function.Injective (mat.transpose j)

set_option backward.isDefEq.respectTransparency false in
/--
There are finitely many latin squares of order `n`, since each is determined by a matrix in
the finite type `Matrix (Fin n) (Fin n) (Fin n)`. This is useful for defining the maximum number of
transversals over all latin squares of order `n`.
-/
instance : Fintype (LatinSquare n) :=
  Fintype.ofEquiv
    {mat : Matrix (Fin n) (Fin n) (Fin n) //
      (∀ i, Function.Injective (mat i)) ∧ (∀ j, Function.Injective (mat.transpose j))}
    { toFun     := fun ⟨mat, h⟩ => ⟨mat, h.1, h.2⟩
      invFun    := fun L => ⟨L.mat, L.row_injective, L.col_injective⟩
      left_inv  := fun _ => rfl
      right_inv := fun _ => rfl }

namespace Erdos724

/--
Two Latin squares $L, M$ of order $n$ are orthogonal if superimposing them gives each ordered
pair of symbols at most once, i.e. the map $(i, j) \mapsto (L_{ij}, M_{ij})$ is injective
(hence bijective).
-/
def IsOrthogonal {n : ℕ} (L M : LatinSquare n) : Prop :=
  Function.Injective fun p : Fin n × Fin n => (L.mat p.1 p.2, M.mat p.1 p.2)

/--
`maxMOLS n` is $f(n)$, the maximum number of mutually orthogonal Latin squares of order $n$:
the largest size of a set of Latin squares of order $n$ that are pairwise orthogonal. For
$n \leq 1$ this gives $f(n) = 1$, while OEIS A001438 uses $\infty$.
-/
noncomputable def maxMOLS (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset (LatinSquare n), #S = k ∧
    (S : Set (LatinSquare n)).Pairwise IsOrthogonal}

end Erdos724


namespace MolsBounds

/-- **Rosin (2026).** There are 4 mutually orthogonal Latin squares of order 22. This gives $N(22) \geq 4$; with earlier results, $N(n) \geq 4$ for all $n > 10$. -/
theorem le_maxMOLS_22 : 4 ≤ Erdos724.maxMOLS 22 := by
  sorry

/-- **Rosin (2026).** There are 7 mutually orthogonal Latin squares of order 45. -/
theorem le_maxMOLS_45 : 7 ≤ Erdos724.maxMOLS 45 := by
  sorry

/-- **Rosin (2026).** There are 7 mutually orthogonal Latin squares of order 50. -/
theorem le_maxMOLS_50 : 7 ≤ Erdos724.maxMOLS 50 := by
  sorry

/-- **Rosin (2026).** There are 9 mutually orthogonal Latin squares of order 54. -/
theorem le_maxMOLS_54 : 9 ≤ Erdos724.maxMOLS 54 := by
  sorry

/-- **Rosin (2026).** There are 6 mutually orthogonal Latin squares of order 60. -/
theorem le_maxMOLS_60 : 6 ≤ Erdos724.maxMOLS 60 := by
  sorry

/-- **Rosin (2026).** There are 8 mutually orthogonal Latin squares of order 72. -/
theorem le_maxMOLS_72 : 8 ≤ Erdos724.maxMOLS 72 := by
  sorry

/-- **Rosin (2026).** There are 6 mutually orthogonal Latin squares of order 74. -/
theorem le_maxMOLS_74 : 6 ≤ Erdos724.maxMOLS 74 := by
  sorry

/-- **Rosin (2026).** There are 7 mutually orthogonal Latin squares of order 78. -/
theorem le_maxMOLS_78 : 7 ≤ Erdos724.maxMOLS 78 := by
  sorry

/-- **Rosin (2026).** There are 10 mutually orthogonal Latin squares of order 80. -/
theorem le_maxMOLS_80 : 10 ≤ Erdos724.maxMOLS 80 := by
  sorry

/-- **Rosin (2026).** There are 7 mutually orthogonal Latin squares of order 85. -/
theorem le_maxMOLS_85 : 7 ≤ Erdos724.maxMOLS 85 := by
  sorry

/-- **Rosin (2026).** There are 8 mutually orthogonal Latin squares of order 90. -/
theorem le_maxMOLS_90 : 8 ≤ Erdos724.maxMOLS 90 := by
  sorry

/-- **Rosin (2026).** There are 7 mutually orthogonal Latin squares of order 92. -/
theorem le_maxMOLS_92 : 7 ≤ Erdos724.maxMOLS 92 := by
  sorry

/-- **Rosin (2026).** There are 11 mutually orthogonal Latin squares of order 96. -/
theorem le_maxMOLS_96 : 11 ≤ Erdos724.maxMOLS 96 := by
  sorry

/-- **Rosin (2026).** There are 7 mutually orthogonal Latin squares of order 98. -/
theorem le_maxMOLS_98 : 7 ≤ Erdos724.maxMOLS 98 := by
  sorry

end MolsBounds

end
