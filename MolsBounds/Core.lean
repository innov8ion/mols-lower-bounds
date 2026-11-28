module

public import MolsBounds.Defs

/-!
# A kernel-checkable certificate for sets of MOLS

A Latin square of order `n` is encoded as a list `S` of `n` natural numbers, one per row: the entry
in row `i` and column `j` is the `9`-bit field at position `j` of `S[i]`, reduced modulo `n`
(`ent`). Rows are small, so reading an entry is cheap for the kernel.

Row-Latin, column-Latin and orthogonality each say that a map from the `n²` cells to `n²` keys is
injective: the keys are `i * n + Lᵢⱼ`, `j * n + Lᵢⱼ` and `Aᵢⱼ * n + Bᵢⱼ`. The checker `covers`
sets one bit per key and asks for the full mask `2^(n²) - 1` from exactly `n²` keys; by the
pigeonhole principle the keys are then distinct (`nodup_of_covers`).

`le_maxMOLS` turns a successful check of a list of squares into a lower bound on `maxMOLS n`.
Nothing about the encoding is trusted: the theorem holds for every list of rows that passes.
-/

@[expose] public section

namespace MolsBounds

open Finset Erdos724

/-- Bits per entry; every order considered here is below `2^9 = 512`. -/
def FW : ℕ := 9

/-- The entry in row `i`, column `j` of the square encoded by `S`, reduced modulo `n`. Row `i` is
the number `S[i]`, and entry `j` is its `9`-bit field at position `j`. -/
def ent (n : ℕ) (S : List ℕ) (i j : ℕ) : ℕ := (S.getD i 0 >>> (FW * j)) % 2 ^ FW % n

/-- The cells `(i, j)` with `i, j < n`. -/
def cells (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i => (List.range n).map fun j => (i, j)

theorem mem_cells {n i j : ℕ} : (i, j) ∈ cells n ↔ i < n ∧ j < n := by
  simp [cells, List.mem_flatMap, List.mem_map, List.mem_range]

/-- The bit mask with one bit set for each element of `l`, on top of `m₀`. -/
def maskFrom (m₀ : ℕ) (l : List ℕ) : ℕ := l.foldl (fun m x => m ||| 1 <<< x) m₀

theorem testBit_maskFrom (m₀ : ℕ) (l : List ℕ) (k : ℕ) :
    (maskFrom m₀ l).testBit k = (m₀.testBit k || decide (k ∈ l)) := by
  induction l generalizing m₀ with
  | nil => simp [maskFrom]
  | cons x l ih =>
    simp only [maskFrom, List.foldl_cons] at ih ⊢
    rw [ih, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases h : k = x
    · subst h; simp
    · simp [h, Ne.symm h]

/-- `l` has length `N` and sets every bit below `N`. -/
def covers (N : ℕ) (l : List ℕ) : Bool := l.length == N && maskFrom 0 l == 2 ^ N - 1

theorem mem_of_covers {N : ℕ} {l : List ℕ} (h : covers N l = true) {k : ℕ} (hk : k < N) :
    k ∈ l := by
  simp only [covers, Bool.and_eq_true, beq_iff_eq] at h
  have := testBit_maskFrom 0 l k
  rw [h.2, Nat.testBit_two_pow_sub_one] at this
  simpa [hk] using this.symm

/-- **Pigeonhole.** A list of `N` numbers that sets every bit below `N` has no repeats. -/
theorem nodup_of_covers {N : ℕ} {l : List ℕ} (h : covers N l = true) : l.Nodup := by
  have hlen : l.length = N := by
    simp only [covers, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1
  have hsub : Finset.range N ⊆ l.toFinset := fun k hk =>
    List.mem_toFinset.2 (mem_of_covers h (Finset.mem_range.1 hk))
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range, List.card_toFinset] at hcard
  have hle : l.dedup.length ≤ l.length := (List.dedup_sublist l).length_le
  have heq : l.dedup = l := (List.dedup_sublist l).eq_of_length (by omega)
  exact List.dedup_eq_self.1 heq

/-- If the keys of the cells cover `[0, n²)`, the key map is injective on cells. -/
theorem key_inj {n : ℕ} {key : ℕ × ℕ → ℕ} (h : covers (n * n) ((cells n).map key) = true)
    {i j i' j' : ℕ} (hi : i < n) (hj : j < n) (hi' : i' < n) (hj' : j' < n)
    (he : key (i, j) = key (i', j')) : i = i' ∧ j = j' := by
  have := List.inj_on_of_nodup_map (nodup_of_covers h) (mem_cells.2 ⟨hi, hj⟩)
    (mem_cells.2 ⟨hi', hj'⟩) he
  simpa using this

/-- The square encoded by `S` is Latin: its row keys and its column keys both cover `[0, n²)`. -/
def latinOK (n : ℕ) (S : List ℕ) : Bool :=
  covers (n * n) ((cells n).map fun c => c.1 * n + ent n S c.1 c.2) &&
  covers (n * n) ((cells n).map fun c => c.2 * n + ent n S c.1 c.2)

/-- The squares encoded by `A` and `B` are orthogonal. -/
def orthOK (n : ℕ) (A B : List ℕ) : Bool :=
  covers (n * n) ((cells n).map fun c => ent n A c.1 c.2 * n + ent n B c.1 c.2)

/-- Every pair of squares in the list, in order, is orthogonal. -/
def pairsOK (n : ℕ) : List (List ℕ) → Bool
  | [] => true
  | S :: rest => rest.all (orthOK n S) && pairsOK n rest

/-- The list encodes a set of mutually orthogonal Latin squares of order `n`. -/
def molsOK (n : ℕ) (Ss : List (List ℕ)) : Bool := Ss.all (latinOK n) && pairsOK n Ss

theorem key_eq {n a b a' b' : ℕ} (hb : b < n) (hb' : b' < n) (h : a * n + b = a' * n + b') :
    a = a' ∧ b = b' := by
  have h1 : (a * n + b) % n = (a' * n + b') % n := by rw [h]
  have h2 : (a * n + b) / n = (a' * n + b') / n := by rw [h]
  have hn : 0 < n := by omega
  rw [Nat.mul_comm a, Nat.mul_comm a', Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hb'] at h1
  rw [Nat.mul_comm a, Nat.mul_comm a', Nat.mul_add_div hn, Nat.mul_add_div hn,
    Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hb'] at h2
  omega

theorem ent_lt {n : ℕ} (S : List ℕ) (i j : ℕ) (hn : 0 < n) : ent n S i j < n := Nat.mod_lt _ hn

/-- The Latin square encoded by `S`, given a successful check. -/
def toSquare (n : ℕ) (S : List ℕ) (h : latinOK n S = true) : LatinSquare n where
  mat i j := ⟨ent n S i j, ent_lt S i j i.pos⟩
  row_injective i j₁ j₂ he := by
    simp only [latinOK, Bool.and_eq_true] at h
    have h1 : ent n S i j₁ = ent n S i j₂ := congrArg Fin.val he
    have he' : i.val * n + ent n S i j₁ = i.val * n + ent n S i j₂ := by rw [h1]
    exact Fin.ext (key_inj (key := fun c => c.1 * n + ent n S c.1 c.2) h.1 i.2 j₁.2 i.2 j₂.2
      he').2
  col_injective j i₁ i₂ he := by
    simp only [latinOK, Bool.and_eq_true] at h
    have h1 : ent n S i₁ j = ent n S i₂ j := congrArg Fin.val he
    have he' : j.val * n + ent n S i₁ j = j.val * n + ent n S i₂ j := by rw [h1]
    exact Fin.ext (key_inj (key := fun c => c.2 * n + ent n S c.1 c.2) h.2 i₁.2 j.2 i₂.2 j.2
      he').1

theorem isOrthogonal_toSquare {n : ℕ} {A B : List ℕ} (hA : latinOK n A = true) (hB : latinOK n B = true)
    (h : orthOK n A B = true) : IsOrthogonal (toSquare n A hA) (toSquare n B hB) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ he
  simp only [toSquare, Prod.mk.injEq, Fin.mk.injEq] at he
  have hn : 0 < n := i.pos
  have hk : ent n A i j * n + ent n B i j = ent n A i' j' * n + ent n B i' j' := by
    rw [he.1, he.2]
  have := key_inj (key := fun c => ent n A c.1 c.2 * n + ent n B c.1 c.2) h i.2 j.2 i'.2 j'.2 hk
  exact Prod.ext (Fin.ext this.1) (Fin.ext this.2)

theorem isOrthogonal_symm {n : ℕ} {L M : LatinSquare n} (h : IsOrthogonal L M) :
    IsOrthogonal M L := fun _ _ hpq => h (congrArg Prod.swap hpq)

/-- For `n ≥ 2` no Latin square is orthogonal to itself: rows `0` and `1` both contain the
symbol `0`. -/
theorem not_isOrthogonal_self {n : ℕ} (hn : 2 ≤ n) (L : LatinSquare n) : ¬ IsOrthogonal L L := by
  intro h
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  obtain ⟨j₀, hj₀⟩ := (Finite.injective_iff_surjective.1 (L.row_injective i₀)) i₀
  obtain ⟨j₁, hj₁⟩ := (Finite.injective_iff_surjective.1 (L.row_injective i₁)) i₀
  have := @h (i₀, j₀) (i₁, j₁) (by simp only; rw [hj₀, hj₁])
  have h01 := congrArg (fun p : Fin n × Fin n => p.1.val) this
  simp [i₀, i₁] at h01

theorem pairwise_of_pairsOK {n : ℕ} : ∀ {Ss : List (List ℕ)}, pairsOK n Ss = true →
    Ss.Pairwise fun A B => orthOK n A B = true
  | [], _ => List.Pairwise.nil
  | S :: rest, h => by
    simp only [pairsOK, Bool.and_eq_true, List.all_eq_true] at h
    exact List.Pairwise.cons h.1 (pairwise_of_pairsOK h.2)

/-- **Soundness.** A list of `k` numbers that passes `molsOK n` gives `k ≤ maxMOLS n`. -/
theorem le_maxMOLS (n : ℕ) (hn : 2 ≤ n) (Ss : List (List ℕ)) (h : molsOK n Ss = true) :
    Ss.length ≤ maxMOLS n := by
  classical
  simp only [molsOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hL, hP⟩ := h
  let Ls : List (LatinSquare n) := Ss.pmap (fun S hS => toSquare n S hS) hL
  have hpair : Ls.Pairwise IsOrthogonal :=
    (pairwise_of_pairsOK hP).pmap hL fun _ hA _ hB h => isOrthogonal_toSquare hA hB h
  have hnodup : Ls.Nodup := hpair.imp fun {L M} (hLM : IsOrthogonal L M) (hEq : L = M) => by
    subst hEq
    exact not_isOrthogonal_self hn L hLM
  have hcard : #Ls.toFinset = Ss.length := by
    rw [List.toFinset_card_of_nodup hnodup, List.length_pmap]
  have : Std.Symm (IsOrthogonal (n := n)) := ⟨fun _ _ h => isOrthogonal_symm h⟩
  have hset : (Ls.toFinset : Set (LatinSquare n)).Pairwise IsOrthogonal := by
    intro L hL M hM hne
    exact hpair.forall (List.mem_toFinset.1 hL) (List.mem_toFinset.1 hM) hne
  refine le_csSup ⟨Fintype.card (LatinSquare n), ?_⟩ ⟨Ls.toFinset, hcard, hset⟩
  rintro k ⟨S, rfl, -⟩
  exact card_le_univ S

end MolsBounds

end
