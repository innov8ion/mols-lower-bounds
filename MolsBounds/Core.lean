module

public import MolsBounds.Defs

/-!
# A kernel-checkable certificate for sets of MOLS

A Latin square of order `n` is encoded as a list `S` of `n` natural numbers, one per row: the entry
in row `i` and column `j` is the `9`-bit field at position `j` of `S[i]`, reduced modulo `n`
(`ent`).

The checker reads each packed row field by field and only ever builds numbers of at most `n`
fields, so it does about `n²` small steps per square or pair of squares. The loops that run once
per entry (`rowMask`, `colStep`, `consR`, `place`) are written with `Nat.rec` and `List.rec`, which
the kernel evaluates much faster than compiled structural recursion; each is proved equal to a
plain list version (`fields`, `maskFrom`, `setBits`, `consRow`) that the proofs work with.

* **Rows.** Each row's `n` entries set every bit below `n` (`covers`); by the pigeonhole principle
  they are distinct (`nodup_of_covers`).
* **Columns.** One `n`-bit mask per column collects that column's entries, row by row
  (`colMasks`); every mask must end up full.
* **Orthogonality of `A` and `B`.** For each row `i` the checker builds a row `Rᵢ` and checks that
  `Rᵢ` has `Bᵢⱼ` at position `Aᵢⱼ` for every `j` (`consAll`), and that the rows `Rᵢ` have
  distinct entries in every column (`colsOK`). If `Aᵢⱼ = Aᵢ'ⱼ' = x` and `Bᵢⱼ = Bᵢ'ⱼ'`, then `Rᵢ`
  and `Rᵢ'` agree at position `x`, so `i = i'`, and then `j = j'` because row `i` of `A` is Latin.
  How `Rᵢ` is built (`place`) plays no part in the proof.

`le_maxMOLS` turns a successful check of a list of squares into a lower bound on `maxMOLS n`.
Nothing about the encoding is trusted: the theorem holds for every list of rows that passes.
-/

@[expose] public section

namespace MolsBounds

open Finset Erdos724

/-- Field `x` (9 bits wide) of the packed row `r`, reduced modulo `n`. Every order considered here
is below `2^9 = 512`. -/
def fld (n r x : ℕ) : ℕ := (r >>> (9 * x)) % 512 % n

/-- The entry in row `i`, column `j` of the square encoded by `S`. -/
def ent (n : ℕ) (S : List ℕ) (i j : ℕ) : ℕ := fld n (S.getD i 0) j

/-- The first `k` fields of the packed row `r`, reduced modulo `n`, read by repeated shifts. -/
def fields (n : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, r => r % 512 % n :: fields n k (r >>> 9)

theorem length_fields (n k r : ℕ) : (fields n k r).length = k := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih => simp [fields, ih]

theorem getD_fields (n : ℕ) : ∀ (k r x : ℕ), x < k → (fields n k r).getD x 0 = fld n r x
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, r, 0, _ => by simp [fields, fld]
  | k + 1, r, x + 1, h => by
    simp only [fields, List.getD_cons_succ]
    rw [getD_fields n k (r >>> 9) x (by omega), fld, fld, ← Nat.shiftRight_add]
    congr 3
    ring

theorem fld_lt {n : ℕ} (hn : 0 < n) (r x : ℕ) : fld n r x < n := Nat.mod_lt _ hn

theorem getD_mem_of_lt {α : Type*} {l : List α} {d : α} {i : ℕ} (h : i < l.length) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

theorem getD_map_of_lt {α β : Type*} (f : α → β) {l : List α} {d : α} {e : β} {i : ℕ}
    (h : i < l.length) : (l.map f).getD i e = f (l.getD i d) := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h, List.getElem_map]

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

/-- `maskFrom m (fields n k r)`, computed without building the list. The kernel evaluates `Nat.rec`
directly, much faster than the compiled recursion of `fields` and `List.foldl`. -/
def rowMask (n : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  fun k => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ m => m)
    (fun _ ih r m => ih (r >>> 9) (m ||| 1 <<< (r % 512 % n))) k

theorem rowMask_eq (n : ℕ) : ∀ k r m, rowMask n k r m = maskFrom m (fields n k r)
  | 0, _, _ => rfl
  | k + 1, r, m => by
    rw [show rowMask n (k + 1) r m = rowMask n k (r >>> 9) (m ||| 1 <<< (r % 512 % n)) from rfl,
      rowMask_eq n k]
    rfl

/-- Every row of `S` is Latin: its `n` fields set every bit below `n`. -/
def rowsOK (n : ℕ) (S : List ℕ) : Bool := S.all fun r => rowMask n n r 0 == 2 ^ n - 1

theorem row_inj {n : ℕ} {S : List ℕ} (h : rowsOK n S = true) {i j j' : ℕ} (hi : i < S.length)
    (hj : j < n) (hj' : j' < n) (he : ent n S i j = ent n S i j') : j = j' := by
  simp only [rowsOK, List.all_eq_true] at h
  have hc : covers n (fields n n (S.getD i 0)) = true := by
    have := h _ (getD_mem_of_lt (d := 0) hi)
    rw [rowMask_eq] at this
    simpa [covers, length_fields] using this
  refine getD_inj_of_covers hc hj hj' ?_
  rw [getD_fields n n _ j hj, getD_fields n n _ j' hj']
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
def rows (n : ℕ) (S : List ℕ) : List (List ℕ) := S.map (fields n n)

theorem getD_rows {n : ℕ} {S : List ℕ} {i j : ℕ} (hi : i < S.length) (hj : j < n) :
    ((rows n S).getD i []).getD j 0 = ent n S i j := by
  rw [rows, getD_map_of_lt _ (d := 0) hi, getD_fields n n _ j hj]
  rfl

theorem length_rows {n : ℕ} {S : List ℕ} : ∀ r ∈ rows n S, r.length = n := by
  intro r hr
  simp only [rows, List.mem_map] at hr
  obtain ⟨_, _, rfl⟩ := hr
  exact length_fields ..

/-- If the columns of the unpacked rows check out, entries in a column are distinct. -/
theorem ent_col_inj {n : ℕ} {S : List ℕ} (h : colsOK n (rows n S) = true) {i i' j : ℕ}
    (hi : i < n) (hi' : i' < n) (hj : j < n) (he : ent n S i j = ent n S i' j) : i = i' := by
  have hlen : S.length = n := by
    simp only [colsOK, Bool.and_eq_true, beq_iff_eq] at h
    simpa [rows] using h.1
  refine col_inj h length_rows hi hi' hj ?_
  rw [getD_rows (by omega) hj, getD_rows (by omega) hj]
  exact he

/-- `setBits ms (fields n ms.length r)`, computed without building the list. -/
def colStep (n : ℕ) (ms : List ℕ) (r : ℕ) : List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun m _ ih r => (m ||| 1 <<< (r % 512 % n)) :: ih (r >>> 9)) ms r

theorem colStep_eq (n : ℕ) : ∀ (ms : List ℕ) (r : ℕ),
    colStep n ms r = setBits ms (fields n ms.length r)
  | [], _ => rfl
  | m :: ms, r => by
    rw [show colStep n (m :: ms) r = (m ||| 1 <<< (r % 512 % n)) :: colStep n ms (r >>> 9) from rfl,
      colStep_eq n ms]
    rfl

theorem foldl_colStep (n : ℕ) : ∀ (S ms : List ℕ), ms.length = n →
    S.foldl (colStep n) ms = colMasks ms (rows n S)
  | [], _, _ => rfl
  | r :: S, ms, h => by
    rw [List.foldl_cons, colStep_eq, h]
    have hl : (setBits ms (fields n n r)).length = n := by
      rw [length_setBits (by rw [length_fields, h]), h]
    rw [foldl_colStep n S _ hl]
    rfl

/-- `colsOK n (rows n S)` on the packed rows. -/
def colsP (n : ℕ) (S : List ℕ) : Bool :=
  S.length == n && (S.foldl (colStep n) (List.replicate n 0)).all (· == 2 ^ n - 1)

theorem colsP_eq (n : ℕ) (S : List ℕ) : colsP n S = colsOK n (rows n S) := by
  unfold colsP colsOK
  rw [foldl_colStep n S _ (by simp)]
  simp [rows]

/-! ### Latin squares -/

/-- The square encoded by `S` is Latin. -/
def latinOK (n : ℕ) (S : List ℕ) : Bool := rowsOK n S && colsP n S

theorem length_of_latinOK {n : ℕ} {S : List ℕ} (h : latinOK n S = true) : S.length = n := by
  simp only [latinOK, colsP, Bool.and_eq_true, beq_iff_eq] at h
  exact h.2.1

/-- The Latin square encoded by `S`, given a successful check. -/
def toSquare (n : ℕ) (S : List ℕ) (h : latinOK n S = true) : LatinSquare n where
  mat i j := ⟨ent n S i j, fld_lt i.pos _ _⟩
  row_injective i j₁ j₂ he := by
    have hS : latinOK n S = true := h
    simp only [latinOK, Bool.and_eq_true] at h
    exact Fin.ext (row_inj h.1 (by rw [length_of_latinOK hS]; exact i.2) j₁.2 j₂.2
      (congrArg Fin.val he))
  col_injective j i₁ i₂ he := by
    simp only [latinOK, Bool.and_eq_true] at h
    exact Fin.ext (ent_col_inj (by rw [← colsP_eq]; exact h.2) i₁.2 i₂.2 j.2 (congrArg Fin.val he))

/-! ### Orthogonality -/

/-- Field `x` of `r` holds `b[j]` wherever `a[j] = x`. -/
def consRow (n r : ℕ) : List ℕ → List ℕ → Bool
  | x :: a, y :: b => fld n r x == y && consRow n r a b
  | _, _ => true

theorem consRow_spec {n r : ℕ} : ∀ {a b : List ℕ}, consRow n r a b = true → ∀ {j : ℕ},
    j < a.length → j < b.length → fld n r (a.getD j 0) = b.getD j 0
  | [], _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ :: _, [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | x :: a, y :: b, h, j, ha, hb => by
    simp only [consRow, Bool.and_eq_true, beq_iff_eq] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      simp only [List.getD_cons_succ]
      exact consRow_spec h.2 (by simpa using ha) (by simpa using hb)

/-- `consRow n R (fields n k a) (fields n k b)`, computed without building the lists. -/
def consR (n R : ℕ) : ℕ → ℕ → ℕ → Bool :=
  fun k => Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun _ ih a b =>
      ((R >>> (9 * (a % 512 % n))) % 512 % n == b % 512 % n) && ih (a >>> 9) (b >>> 9)) k

theorem consR_eq (n R : ℕ) : ∀ k a b, consR n R k a b = consRow n R (fields n k a) (fields n k b)
  | 0, _, _ => rfl
  | k + 1, a, b => by
    rw [show consR n R (k + 1) a b = (((R >>> (9 * (a % 512 % n))) % 512 % n == b % 512 % n) &&
      consR n R k (a >>> 9) (b >>> 9)) from rfl, consR_eq n R k]
    rfl

/-- Row `i` of `R` is consistent with rows `i` of `A` and `B`, for every `i`. -/
def consAll (n : ℕ) : List ℕ → List ℕ → List ℕ → Bool
  | r :: R, a :: A, b :: B => consR n r n a b && consAll n R A B
  | _, _, _ => true

theorem consAll_spec {n : ℕ} : ∀ {R A B : List ℕ}, consAll n R A B = true → ∀ {i : ℕ},
    i < R.length → i < A.length → i < B.length →
    consRow n (R.getD i 0) (fields n n (A.getD i 0)) (fields n n (B.getD i 0)) = true
  | [], _, _, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | _ :: _, [], _, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ :: _, _ :: _, [], _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | r :: R, a :: A, b :: B, h, i, hR, hA, hB => by
    simp only [consAll, Bool.and_eq_true] at h
    cases i with
    | zero => simpa [consR_eq] using h.1
    | succ i =>
      simp only [List.getD_cons_succ]
      exact consAll_spec h.2 (by simpa using hR) (by simpa using hA) (by simpa using hB)

/-- Put field `j` of `b` at position (field `j` of `a`), for the first `k` fields. The result is
only a guess for `Rᵢ`: `orthOK` checks it with `consAll`. -/
def place (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ :=
  fun k => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ acc => acc)
    (fun _ ih a b acc => ih (a >>> 9) (b >>> 9) (acc ||| (b % 512 % n) <<< (9 * (a % 512 % n)))) k

/-- The rows `Rᵢ` built from `A` and `B`. -/
def rrows (n : ℕ) (A B : List ℕ) : List ℕ := List.zipWith (fun a b => place n n a b 0) A B

/-- The squares encoded by `A` and `B` are orthogonal (given that `A` is Latin). -/
def orthOK (n : ℕ) (A B : List ℕ) : Bool := colsP n (rrows n A B) && consAll n (rrows n A B) A B

theorem isOrthogonal_toSquare {n : ℕ} {A B : List ℕ} (hA : latinOK n A = true)
    (hB : latinOK n B = true) (h : orthOK n A B = true) :
    IsOrthogonal (toSquare n A hA) (toSquare n B hB) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ he
  simp only [toSquare, Prod.mk.injEq] at he
  have heA : ent n A i j = ent n A i' j' := congrArg Fin.val he.1
  have heB : ent n B i j = ent n B i' j' := congrArg Fin.val he.2
  have hn : 0 < n := i.pos
  have hlA := length_of_latinOK hA
  have hlB := length_of_latinOK hB
  simp only [orthOK, Bool.and_eq_true] at h
  obtain ⟨hcol, hcons⟩ := h
  rw [colsP_eq] at hcol
  have hlR : (rrows n A B).length = n := by simp [rrows, List.length_zipWith, hlA, hlB]
  -- position `x` of `R` holds `B[i][j]` and `B[i'][j']`
  have key : ∀ {i j : ℕ}, i < n → j < n →
      ent n (rrows n A B) i (ent n A i j) = ent n B i j := by
    intro i j hi hj
    have hc := consAll_spec hcons (by rw [hlR]; exact hi) (by rw [hlA]; exact hi)
      (by rw [hlB]; exact hi)
    have := consRow_spec hc (by rw [length_fields]; exact hj) (by rw [length_fields]; exact hj)
    rw [getD_fields n n _ j hj, getD_fields n n _ j hj] at this
    exact this
  have hx : ent n A i j < n := fld_lt hn _ _
  have hR : ent n (rrows n A B) i (ent n A i j) = ent n (rrows n A B) i' (ent n A i j) := by
    rw [key i.2 j.2, heA, key i'.2 j'.2, heB]
  have hii : (i : ℕ) = i' := ent_col_inj hcol i.2 i'.2 hx hR
  have hjj : (j : ℕ) = j' := by
    simp only [latinOK, Bool.and_eq_true] at hA
    refine row_inj hA.1 (by rw [hlA]; exact i.2) j.2 j'.2 ?_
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
