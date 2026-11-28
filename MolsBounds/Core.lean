module

public import MolsBounds.Defs

/-!
# A kernel-checkable certificate for sets of MOLS

A Latin square of order `n` is encoded as a list `S` of `n` natural numbers, one per row: the entry
in row `i` and column `j` is the `9`-bit field at position `j` of `S[i]` (`fld`), reduced modulo
`n` (`ent`). A square that passes the check has every field below `n` already.

The checker does a fixed, small number of arithmetic steps per entry, on numbers of at most `n`
fields:

* **Rows.** Each row's `n` fields set every bit below `n` (`rowMask`, `covers`); by the pigeonhole
  principle they are distinct and below `n` (`nodup_of_covers`, `lt_of_covers`).
* **Columns.** One `n`-bit mask per column collects that column's fields, row by row (`colStep`);
  every mask must end up full.
* **Orthogonality of `A` and `B`.** For each row `i`, `place` builds the row `Rᵢ` that has `Bᵢⱼ` at
  position `Aᵢⱼ` (`fld_place`, which needs the fields of row `i` of `A` to be distinct). The rows
  `Rᵢ` must have distinct fields in every column. If `Aᵢⱼ = Aᵢ'ⱼ' = x` and `Bᵢⱼ = Bᵢ'ⱼ'`, then `Rᵢ`
  and `Rᵢ'` agree at position `x`, so `i = i'`, and then `j = j'` because row `i` of `A` is Latin.

The loops that run once per entry (`rowMask`, `colStep`, `place`) are written with `Nat.rec`,
`List.rec` and the functions `Nat.shiftRight`, `Nat.mod`, `Nat.lor`, … applied directly. The
kernel evaluates these several times faster than compiled recursion and notation that goes through
type-class instances. Each loop is proved equal to a plain list version (`fields`, `maskFrom`,
`setBits`, `placeL`) that the proofs work with.

`le_maxMOLS` turns a successful check of a list of squares into a lower bound on `maxMOLS n`.
Nothing about the encoding is trusted: the theorem holds for every list of rows that passes.
-/

@[expose] public section

namespace MolsBounds

open Finset Erdos724

/-- Field `x` (9 bits wide) of the packed row `r`. Every order considered here is below
`2^9 = 512`. -/
def fld (r x : ℕ) : ℕ := (r >>> (9 * x)) % 512

/-- The entry in row `i`, column `j` of the square encoded by `S`. -/
def ent (n : ℕ) (S : List ℕ) (i j : ℕ) : ℕ := fld (S.getD i 0) j % n

/-- The first `k` fields of the packed row `r`, read by repeated shifts. -/
def fields : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, r => r % 512 :: fields k (r >>> 9)

theorem length_fields (k r : ℕ) : (fields k r).length = k := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih => simp [fields, ih]

theorem getD_fields : ∀ (k r x : ℕ), x < k → (fields k r).getD x 0 = fld r x
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, r, 0, _ => by simp [fields, fld]
  | k + 1, r, x + 1, h => by
    simp only [fields, List.getD_cons_succ]
    rw [getD_fields k (r >>> 9) x (by omega), fld, fld, ← Nat.shiftRight_add,
      show 9 * (x + 1) = 9 + 9 * x by ring]

theorem lt_of_mem_fields : ∀ (k r : ℕ) {y : ℕ}, y ∈ fields k r → y < 512
  | 0, _, _, h => by simp [fields] at h
  | k + 1, r, y, h => by
    simp only [fields, List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.mod_lt _ (by norm_num)
    · exact lt_of_mem_fields k _ h

theorem getD_mem_of_lt {α : Type*} {l : List α} {d : α} {i : ℕ} (h : i < l.length) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

theorem getD_map_of_lt {α β : Type*} (f : α → β) {l : List α} {d : α} {e : β} {i : ℕ}
    (h : i < l.length) : (l.map f).getD i e = f (l.getD i d) := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h, List.getElem_map]

theorem fld_mem_fields {k r x : ℕ} (hx : x < k) : fld r x ∈ fields k r := by
  rw [← getD_fields k r x hx]
  exact getD_mem_of_lt (by rw [length_fields]; exact hx)

/-! ### Bit masks and the pigeonhole principle -/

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

/-- `l` has length `N` and its mask is exactly the `N` lowest bits. -/
def covers (N : ℕ) (l : List ℕ) : Bool := l.length == N && maskFrom 0 l == 2 ^ N - 1

theorem mem_of_covers {N : ℕ} {l : List ℕ} (h : covers N l = true) {k : ℕ} (hk : k < N) :
    k ∈ l := by
  simp only [covers, Bool.and_eq_true, beq_iff_eq] at h
  have := testBit_maskFrom 0 l k
  rw [h.2, Nat.testBit_two_pow_sub_one] at this
  simpa [hk] using this.symm

theorem lt_of_covers {N : ℕ} {l : List ℕ} (h : covers N l = true) {v : ℕ} (hv : v ∈ l) :
    v < N := by
  simp only [covers, Bool.and_eq_true, beq_iff_eq] at h
  have := testBit_maskFrom 0 l v
  rw [h.2, Nat.testBit_two_pow_sub_one] at this
  simpa [hv] using this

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

theorem length_of_covers {N : ℕ} {l : List ℕ} (h : covers N l = true) : l.length = N := by
  simp only [covers, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

/-- Positions in a list that passes `covers` hold distinct values. -/
theorem getD_inj_of_covers {N : ℕ} {l : List ℕ} (h : covers N l = true) {i i' : ℕ} (hi : i < N)
    (hi' : i' < N) (he : l.getD i 0 = l.getD i' 0) : i = i' := by
  have hlen := length_of_covers h
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at he
  exact (nodup_of_covers h).getElem_inj_iff.1 he

/-! ### Rows -/

/-- `maskFrom m (fields k r)`, computed without building the list. -/
def rowMask : ℕ → ℕ → ℕ → ℕ :=
  fun k => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ m => m)
    (fun _ ih r m => ih (Nat.shiftRight r 9) (Nat.lor m (Nat.shiftLeft 1 (Nat.mod r 512)))) k

theorem rowMask_eq : ∀ k r m, rowMask k r m = maskFrom m (fields k r)
  | 0, _, _ => rfl
  | k + 1, r, m => by
    rw [show rowMask (k + 1) r m = rowMask k (r >>> 9) (m ||| 1 <<< (r % 512)) from rfl,
      rowMask_eq k]
    rfl

/-- Every row of `S` is Latin: its `n` fields set exactly the `n` lowest bits. -/
def rowsOK (n : ℕ) (S : List ℕ) : Bool := S.all fun r => rowMask n r 0 == 2 ^ n - 1

theorem covers_of_rowsOK {n : ℕ} {S : List ℕ} (h : rowsOK n S = true) {i : ℕ}
    (hi : i < S.length) : covers n (fields n (S.getD i 0)) = true := by
  simp only [rowsOK, List.all_eq_true] at h
  have := h _ (getD_mem_of_lt (d := 0) hi)
  rw [rowMask_eq] at this
  simpa [covers, length_fields] using this

theorem fld_lt_of_rowsOK {n : ℕ} {S : List ℕ} (h : rowsOK n S = true) {i j : ℕ}
    (hi : i < S.length) (hj : j < n) : fld (S.getD i 0) j < n :=
  lt_of_covers (covers_of_rowsOK h hi) (fld_mem_fields hj)

theorem row_inj {n : ℕ} {S : List ℕ} (h : rowsOK n S = true) {i j j' : ℕ} (hi : i < S.length)
    (hj : j < n) (hj' : j' < n) (he : fld (S.getD i 0) j = fld (S.getD i 0) j') : j = j' := by
  refine getD_inj_of_covers (covers_of_rowsOK h hi) hj hj' ?_
  rw [getD_fields n _ j hj, getD_fields n _ j' hj']
  exact he

/-! ### Columns -/

/-- Add one row: set bit `r[j]` in mask `j`. -/
def setBits (ms r : List ℕ) : List ℕ := List.zipWith (fun m v => m ||| 1 <<< v) ms r

/-- The column masks after adding each row of `rs` in turn. -/
def colMasks (ms : List ℕ) (rs : List (List ℕ)) : List ℕ := rs.foldl setBits ms

/-- There are `n` rows, and every column's mask ends up full. -/
def colsOK (n : ℕ) (rs : List (List ℕ)) : Bool :=
  rs.length == n && (colMasks (List.replicate n 0) rs).all (· == 2 ^ n - 1)

theorem length_setBits {ms r : List ℕ} (h : r.length = ms.length) :
    (setBits ms r).length = ms.length := by
  simp [setBits, List.length_zipWith, h]

theorem getD_setBits {ms r : List ℕ} (h : r.length = ms.length) {j : ℕ} (hj : j < ms.length) :
    (setBits ms r).getD j 0 = ms.getD j 0 ||| 1 <<< r.getD j 0 := by
  rw [List.getD_eq_getElem _ _ (by rw [length_setBits h]; exact hj),
    List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by omega)]
  simp [setBits]

theorem colMasks_spec : ∀ (rs : List (List ℕ)) (ms : List ℕ), (∀ r ∈ rs, r.length = ms.length) →
    (colMasks ms rs).length = ms.length ∧
    ∀ j < ms.length, (colMasks ms rs).getD j 0 = maskFrom (ms.getD j 0) (rs.map (·.getD j 0))
  | [], ms, _ => ⟨rfl, fun j _ => rfl⟩
  | r :: rs, ms, h => by
    have hr : r.length = ms.length := h r (List.mem_cons_self ..)
    have hlen := length_setBits hr
    have ih := colMasks_spec rs (setBits ms r) (fun r' hr' => by
      rw [hlen]; exact h r' (List.mem_cons_of_mem _ hr'))
    refine ⟨by simpa [colMasks, hlen] using ih.1, fun j hj => ?_⟩
    have := ih.2 j (by rw [hlen]; exact hj)
    simp only [colMasks, List.foldl_cons] at this ⊢
    rw [this, getD_setBits hr hj]
    simp [maskFrom, List.foldl_cons]

/-- If `colsOK` passes and every row has length `n`, the rows have distinct entries in every
column. -/
theorem col_inj {n : ℕ} {rs : List (List ℕ)} (h : colsOK n rs = true)
    (hrs : ∀ r ∈ rs, r.length = n) {i i' j : ℕ} (hi : i < n) (hi' : i' < n) (hj : j < n)
    (he : (rs.getD i []).getD j 0 = (rs.getD i' []).getD j 0) : i = i' := by
  simp only [colsOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  have spec := colMasks_spec rs (List.replicate n 0) (by simpa using hrs)
  have hj' : j < (List.replicate n 0).length := by simpa using hj
  have hmem : (colMasks (List.replicate n 0) rs).getD j 0 ∈ colMasks (List.replicate n 0) rs :=
    getD_mem_of_lt (by rw [spec.1]; exact hj')
  have hfull := hall _ hmem
  rw [spec.2 j hj'] at hfull
  have hc : covers n (rs.map (·.getD j 0)) = true := by
    simp only [covers, Bool.and_eq_true, beq_iff_eq, List.length_map, hlen, true_and]
    simpa using hfull
  refine getD_inj_of_covers hc hi hi' ?_
  rw [getD_map_of_lt _ (d := []) (by omega), getD_map_of_lt _ (d := []) (by omega)]
  exact he

/-- The rows of the square encoded by `S`, unpacked. -/
def rows (n : ℕ) (S : List ℕ) : List (List ℕ) := S.map (fields n)

theorem getD_rows {n : ℕ} {S : List ℕ} {i j : ℕ} (hi : i < S.length) (hj : j < n) :
    ((rows n S).getD i []).getD j 0 = fld (S.getD i 0) j := by
  rw [rows, getD_map_of_lt _ (d := 0) hi, getD_fields n _ j hj]

theorem length_rows {n : ℕ} {S : List ℕ} : ∀ r ∈ rows n S, r.length = n := by
  intro r hr
  simp only [rows, List.mem_map] at hr
  obtain ⟨_, _, rfl⟩ := hr
  exact length_fields ..

/-- `setBits ms (fields ms.length r)`, computed without building the list of fields. -/
def colStep (ms : List ℕ) (r : ℕ) : List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun m _ ih r =>
      List.cons (Nat.lor m (Nat.shiftLeft 1 (Nat.mod r 512))) (ih (Nat.shiftRight r 9))) ms r

theorem colStep_eq : ∀ (ms : List ℕ) (r : ℕ), colStep ms r = setBits ms (fields ms.length r)
  | [], _ => rfl
  | m :: ms, r => by
    rw [show colStep (m :: ms) r = (m ||| 1 <<< (r % 512)) :: colStep ms (r >>> 9) from rfl,
      colStep_eq ms]
    rfl

theorem foldl_colStep (n : ℕ) : ∀ (S ms : List ℕ), ms.length = n →
    S.foldl colStep ms = colMasks ms (rows n S)
  | [], _, _ => rfl
  | r :: S, ms, h => by
    rw [List.foldl_cons, colStep_eq, h]
    have hl : (setBits ms (fields n r)).length = n := by
      rw [length_setBits (by rw [length_fields, h]), h]
    rw [foldl_colStep n S _ hl]
    rfl

/-- `colsOK n (rows n S)` on the packed rows. -/
def colsP (n : ℕ) (S : List ℕ) : Bool :=
  S.length == n && (S.foldl colStep (List.replicate n 0)).all (· == 2 ^ n - 1)

theorem colsP_eq (n : ℕ) (S : List ℕ) : colsP n S = colsOK n (rows n S) := by
  unfold colsP colsOK
  rw [foldl_colStep n S _ (by simp)]
  simp [rows]

theorem length_of_colsP {n : ℕ} {S : List ℕ} (h : colsP n S = true) : S.length = n := by
  simp only [colsP, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

/-- If the columns check out, the fields in a column are distinct. -/
theorem fld_col_inj {n : ℕ} {S : List ℕ} (h : colsP n S = true) {i i' j : ℕ}
    (hi : i < n) (hi' : i' < n) (hj : j < n) (he : fld (S.getD i 0) j = fld (S.getD i' 0) j) :
    i = i' := by
  have hlen := length_of_colsP h
  rw [colsP_eq] at h
  refine col_inj h length_rows hi hi' hj ?_
  rw [getD_rows (by omega) hj, getD_rows (by omega) hj]
  exact he

/-! ### Latin squares -/

/-- The square encoded by `S` is Latin. -/
def latinOK (n : ℕ) (S : List ℕ) : Bool := rowsOK n S && colsP n S

theorem length_of_latinOK {n : ℕ} {S : List ℕ} (h : latinOK n S = true) : S.length = n := by
  simp only [latinOK, Bool.and_eq_true] at h
  exact length_of_colsP h.2

/-- In a square that passes the check, every field is already below `n`. -/
theorem ent_eq_fld {n : ℕ} {S : List ℕ} (h : latinOK n S = true) {i j : ℕ} (hi : i < n)
    (hj : j < n) : ent n S i j = fld (S.getD i 0) j := by
  have hlen := length_of_latinOK h
  simp only [latinOK, Bool.and_eq_true] at h
  exact Nat.mod_eq_of_lt (fld_lt_of_rowsOK h.1 (by omega) hj)

/-- The Latin square encoded by `S`, given a successful check. -/
def toSquare (n : ℕ) (S : List ℕ) (h : latinOK n S = true) : LatinSquare n where
  mat i j := ⟨ent n S i j, Nat.mod_lt _ i.pos⟩
  row_injective i j₁ j₂ he := by
    have he' : ent n S i j₁ = ent n S i j₂ := congrArg Fin.val he
    rw [ent_eq_fld h i.2 j₁.2, ent_eq_fld h i.2 j₂.2] at he'
    have hlen := length_of_latinOK h
    simp only [latinOK, Bool.and_eq_true] at h
    exact Fin.ext (row_inj h.1 (by rw [hlen]; exact i.2) j₁.2 j₂.2 he')
  col_injective j i₁ i₂ he := by
    have he' : ent n S i₁ j = ent n S i₂ j := congrArg Fin.val he
    rw [ent_eq_fld h i₁.2 j.2, ent_eq_fld h i₂.2 j.2] at he'
    simp only [latinOK, Bool.and_eq_true] at h
    exact Fin.ext (fld_col_inj h.2 i₁.2 i₂.2 j.2 he')

/-! ### Placing one row's fields at the positions given by another -/

theorem testBit_fld (r x t : ℕ) :
    (fld r x).testBit t = (decide (t < 9) && r.testBit (9 * x + t)) := by
  rw [fld, show (512 : ℕ) = 2 ^ 9 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem testBit_eq_false_of_lt {y t : ℕ} (hy : y < 512) (ht : 9 ≤ t) : y.testBit t = false := by
  have h512 : (512 : ℕ) ≤ 2 ^ t :=
    calc (512 : ℕ) = 2 ^ 9 := rfl
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hy h512)

/-- Writing `y` at position `x` ORs it into field `x`. -/
theorem fld_or_shift_self {acc y x : ℕ} (hy : y < 512) :
    fld (acc ||| y <<< (9 * x)) x = fld acc x ||| y := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [testBit_fld, Nat.testBit_or, Nat.testBit_or, testBit_fld, Nat.testBit_shiftLeft]
  by_cases ht : t < 9
  · simp [ht]
  · have := testBit_eq_false_of_lt hy (by omega : 9 ≤ t)
    simp [ht, this]

/-- Writing `y` at position `x` leaves every other field alone. -/
theorem fld_or_shift_ne {acc y x x' : ℕ} (hy : y < 512) (hx : x' ≠ x) :
    fld (acc ||| y <<< (9 * x)) x' = fld acc x' := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [testBit_fld, testBit_fld, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases ht : t < 9
  · have hz : (decide (9 * x' + t ≥ 9 * x) && y.testBit (9 * x' + t - 9 * x)) = false := by
      by_cases hle : 9 * x ≤ 9 * x' + t
      · have := testBit_eq_false_of_lt hy (by omega : 9 ≤ 9 * x' + t - 9 * x)
        simp [this]
      · simp [hle]
    simp [ht, hz]
  · simp [ht]

/-- Write `b[j]` at position `a[j]`, for every `j`, on top of `acc`. -/
def placeL (acc : ℕ) : List ℕ → List ℕ → ℕ
  | [], _ => acc
  | _ :: _, [] => acc
  | x :: a, y :: b => placeL (acc ||| y <<< (9 * x)) a b

theorem fld_placeL_of_not_mem : ∀ (a b : List ℕ) (acc p : ℕ), (∀ y ∈ b, y < 512) → p ∉ a →
    fld (placeL acc a b) p = fld acc p
  | [], _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _ => rfl
  | x :: a, y :: b, acc, p, hb, hp => by
    rw [placeL, fld_placeL_of_not_mem a b _ p (fun y' hy' => hb y' (List.mem_cons_of_mem _ hy'))
      (fun h => hp (List.mem_cons_of_mem _ h)),
      fld_or_shift_ne (hb y (List.mem_cons_self ..)) (fun h => hp (by rw [h]; exact List.mem_cons_self ..))]

/-- If the positions `a` are distinct and start out empty, position `a[j]` ends up holding
`b[j]`. -/
theorem fld_placeL : ∀ (a b : List ℕ) (acc : ℕ), a.Nodup → (∀ y ∈ b, y < 512) →
    ∀ j, j < a.length → j < b.length → fld acc (a.getD j 0) = 0 →
    fld (placeL acc a b) (a.getD j 0) = b.getD j 0
  | [], _, _, _, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | _ :: _, [], _, _, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | x :: a, y :: b, acc, hnd, hb, j, hja, hjb, h0 => by
    have hy : y < 512 := hb y (List.mem_cons_self ..)
    have hb' : ∀ y' ∈ b, y' < 512 := fun y' hy' => hb y' (List.mem_cons_of_mem _ hy')
    rw [List.nodup_cons] at hnd
    rw [placeL]
    cases j with
    | zero =>
      simp only [List.getD_cons_zero] at h0 ⊢
      rw [fld_placeL_of_not_mem a b _ x hb' hnd.1, fld_or_shift_self hy, h0, Nat.zero_or]
    | succ j =>
      simp only [List.getD_cons_succ] at h0 ⊢
      have hja' : j < a.length := by simpa using hja
      have hne : a.getD j 0 ≠ x := fun h => hnd.1 (h ▸ getD_mem_of_lt hja')
      exact fld_placeL a b _ hnd.2 hb' j hja' (by simpa using hjb)
        (by rw [fld_or_shift_ne hy hne]; exact h0)

/-- `placeL acc (fields k a) (fields k b)`, computed without building the lists. -/
def place : ℕ → ℕ → ℕ → ℕ → ℕ :=
  fun k => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ acc => acc)
    (fun _ ih a b acc => ih (Nat.shiftRight a 9) (Nat.shiftRight b 9)
      (Nat.lor acc (Nat.shiftLeft (Nat.mod b 512) (Nat.mul 9 (Nat.mod a 512))))) k

theorem place_eq : ∀ k a b acc, place k a b acc = placeL acc (fields k a) (fields k b)
  | 0, _, _, _ => rfl
  | k + 1, a, b, acc => by
    rw [show place (k + 1) a b acc =
      place k (a >>> 9) (b >>> 9) (acc ||| (b % 512) <<< (9 * (a % 512))) from rfl, place_eq k]
    rfl

/-- If the first `n` fields of `a` are distinct, `place n a b 0` has field `j` of `b` at the
position given by field `j` of `a`. -/
theorem fld_place {n a b j : ℕ} (ha : (fields n a).Nodup) (hj : j < n) :
    fld (place n a b 0) (fld a j) = fld b j := by
  have := fld_placeL (fields n a) (fields n b) 0 ha (fun y hy => lt_of_mem_fields n b hy) j
    (by rw [length_fields]; exact hj) (by rw [length_fields]; exact hj) (by simp [fld])
  rw [getD_fields n a j hj, getD_fields n b j hj] at this
  rw [place_eq]
  exact this

/-! ### Orthogonality -/

/-- The rows `Rᵢ`: row `i` has `B[i][j]` at position `A[i][j]`. -/
def rrows (n : ℕ) (A B : List ℕ) : List ℕ := List.zipWith (fun a b => place n a b 0) A B

/-- The squares encoded by `A` and `B` are orthogonal (given that both are Latin). -/
def orthOK (n : ℕ) (A B : List ℕ) : Bool := colsP n (rrows n A B)

theorem isOrthogonal_toSquare {n : ℕ} {A B : List ℕ} (hA : latinOK n A = true)
    (hB : latinOK n B = true) (h : orthOK n A B = true) :
    IsOrthogonal (toSquare n A hA) (toSquare n B hB) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ he
  simp only [toSquare, Prod.mk.injEq] at he
  have heA : ent n A i j = ent n A i' j' := congrArg Fin.val he.1
  have heB : ent n B i j = ent n B i' j' := congrArg Fin.val he.2
  rw [ent_eq_fld hA i.2 j.2, ent_eq_fld hA i'.2 j'.2] at heA
  rw [ent_eq_fld hB i.2 j.2, ent_eq_fld hB i'.2 j'.2] at heB
  have hlA := length_of_latinOK hA
  have hlB := length_of_latinOK hB
  have hrA : rowsOK n A = true := by
    simp only [latinOK, Bool.and_eq_true] at hA
    exact hA.1
  have key : ∀ {i j : ℕ}, i < n → j < n →
      fld ((rrows n A B).getD i 0) (fld (A.getD i 0) j) = fld (B.getD i 0) j := by
    intro i j hi hj
    have hR : (rrows n A B).getD i 0 = place n (A.getD i 0) (B.getD i 0) 0 := by
      rw [List.getD_eq_getElem _ _ (by simp [rrows, List.length_zipWith, hlA, hlB, hi]),
        List.getD_eq_getElem _ _ (by rw [hlA]; exact hi),
        List.getD_eq_getElem _ _ (by rw [hlB]; exact hi)]
      simp [rrows]
    rw [hR]
    exact fld_place (nodup_of_covers (covers_of_rowsOK hrA (by rw [hlA]; exact hi))) hj
  have hx : fld (A.getD i 0) j < n := fld_lt_of_rowsOK hrA (by rw [hlA]; exact i.2) j.2
  have hR : fld ((rrows n A B).getD i 0) (fld (A.getD i 0) j) =
      fld ((rrows n A B).getD i' 0) (fld (A.getD i 0) j) := by
    rw [key i.2 j.2, heA, key i'.2 j'.2, heB]
  have hii : (i : ℕ) = i' := fld_col_inj h i.2 i'.2 hx hR
  have hjj : (j : ℕ) = j' := by
    refine row_inj hrA (by rw [hlA]; exact i.2) j.2 j'.2 ?_
    rw [heA, hii]
  exact Prod.ext (Fin.ext hii) (Fin.ext hjj)

/-! ### Sets of MOLS -/

/-- Every pair of squares in the list, in order, is orthogonal. -/
def pairsOK (n : ℕ) : List (List ℕ) → Bool
  | [] => true
  | S :: rest => rest.all (orthOK n S) && pairsOK n rest

/-- The list encodes a set of mutually orthogonal Latin squares of order `n`. -/
def molsOK (n : ℕ) (Ss : List (List ℕ)) : Bool := Ss.all (latinOK n) && pairsOK n Ss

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
