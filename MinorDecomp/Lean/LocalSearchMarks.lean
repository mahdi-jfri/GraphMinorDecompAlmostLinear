module

public import MinorDecomp.Lean.LocalSearchPrimal
public import MinorDecomp.Flow.Spec
import MinorDecomp.Wram.FastArithHook

/-!
# Marking one 3-way split of the boundary (for Korhonen, Lemma 7.1)

Korhonen's proof of Lemma 7.1 (`lem:algffwlpre`) tries every way to put
each vertex of `bd(A)` on side 1, on side 2, or on both sides, and runs a flow for each. Here the
`β = λ(A)` vertices of `bd(A)` are given by their numbers `I[0..β)` in `G*`, and a split by digits
`D[0..β)` in `{0, 1, 2}`: digit `0` puts the vertex in `Y₁`, digit `1` in `Y₂`, digit `2` in `Y₀`
(both sides). The program `lsSetMarks` writes the mark arrays of `Y₁`, `Y₂` and of the allowed
vertices `V(G*) \ Y₀` that `Flow.disjointPaths` reads. It returns the path count `k` to ask the
flow for:

* `0` if `|Y₁| + |Y₀| > b₁` or `|Y₂| + |Y₀| > b₂`, since then no split with these sides fits;
* `min(b₁ - |Y₁| - |Y₀|, b₂ - |Y₂| - |Y₀|, β) + 1` otherwise.

The cost is `O(n + β)` for `n` vertices of `G*`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The vertices with digit `c` among the first `j` boundary vertices. -/
def lsPartSet (I D : List ℕ) (c j : ℕ) : Finset ℕ :=
  ((Finset.range j).filter fun t => D.getD t 0 = c).image fun t => I.getD t 0

/-- The number of the first `j` digits equal to `c`. -/
def lsPartCount (D : List ℕ) (c j : ℕ) : ℕ :=
  ((Finset.range j).filter fun t => D.getD t 0 = c).card

lemma mem_lsPartSet {I D : List ℕ} {c j v : ℕ} :
    v ∈ lsPartSet I D c j ↔ ∃ t < j, D.getD t 0 = c ∧ I.getD t 0 = v := by
  simp [lsPartSet, and_assoc]

lemma lsPartSet_succ (I D : List ℕ) (c j : ℕ) :
    lsPartSet I D c (j + 1) =
      if D.getD j 0 = c then insert (I.getD j 0) (lsPartSet I D c j) else lsPartSet I D c j := by
  ext v
  rw [mem_lsPartSet]
  split_ifs with h
  · simp only [Finset.mem_insert, mem_lsPartSet]
    constructor
    · rintro ⟨t, ht, hd, hv⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
      · exact Or.inr ⟨t, ht, hd, hv⟩
      · exact Or.inl hv.symm
    · rintro (rfl | ⟨t, ht, hd, hv⟩)
      · exact ⟨j, by wr_omega, h, rfl⟩
      · exact ⟨t, by wr_omega, hd, hv⟩
  · constructor
    · rintro ⟨t, ht, hd, hv⟩
      rw [mem_lsPartSet]
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
      · exact ⟨t, ht, hd, hv⟩
      · exact absurd hd h
    · rw [mem_lsPartSet]
      rintro ⟨t, ht, hd, hv⟩
      exact ⟨t, by wr_omega, hd, hv⟩

lemma lsPartCount_succ (D : List ℕ) (c j : ℕ) :
    lsPartCount D c (j + 1) = if D.getD j 0 = c then lsPartCount D c j + 1 else lsPartCount D c j := by
  unfold lsPartCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

lemma lsPartCount_le (D : List ℕ) (c j : ℕ) : lsPartCount D c j ≤ j := by
  unfold lsPartCount
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- When the first `β` numbers are distinct, `lsPartSet` has `lsPartCount` elements. -/
lemma card_lsPartSet {I D : List ℕ} {β : ℕ} (hI : (I.take β).Nodup) (hβ : β ≤ I.length)
    (c : ℕ) : (lsPartSet I D c β).card = lsPartCount D c β := by
  unfold lsPartSet lsPartCount
  refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
  have hab' : (I.take β)[a]'(by simp; wr_omega) = (I.take β)[b]'(by simp; wr_omega) := by
    simp only [List.getElem_take]
    rwa [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at hab
  exact (List.Nodup.getElem_inj_iff hI).mp hab'

/-- The path count asked of the flow for side bounds `b₁, b₂`, cap `β` and counts
`c₀ = |Y₀|, c₁ = |Y₁|, c₂ = |Y₂|`. -/
def lsFlowK (b₁ b₂ β c₀ c₁ c₂ : ℕ) : ℕ :=
  if c₁ + c₀ ≤ b₁ ∧ c₂ + c₀ ≤ b₂ then min (min (b₁ - (c₁ + c₀)) (b₂ - (c₂ + c₀))) β + 1 else 0

/-- The mark array of length `n` with value `a` on `Y` and `b` elsewhere. -/
def lsMarkArr (n : ℕ) (Y : Finset ℕ) (a b : ℕ) : List ℕ :=
  (List.range n).map fun v => if v ∈ Y then a else b

lemma length_lsMarkArr (n : ℕ) (Y : Finset ℕ) (a b : ℕ) : (lsMarkArr n Y a b).length = n := by
  simp [lsMarkArr]

lemma lsMarkArr_empty (n a b : ℕ) : lsMarkArr n ∅ a b = List.replicate n b := by
  simp [lsMarkArr, List.map_const']

lemma getD_lsMarkArr {n : ℕ} {Y : Finset ℕ} {a b v : ℕ} (hv : v < n) :
    (lsMarkArr n Y a b).getD v 0 = if v ∈ Y then a else b := by
  simp [lsMarkArr, List.getD_eq_getElem?_getD, hv]

lemma lsMarkArr_set {n : ℕ} {Y : Finset ℕ} {a b i : ℕ} :
    (lsMarkArr n Y a b).set i a = lsMarkArr n (insert i Y) a b := by
  apply List.ext_getElem (by simp [length_lsMarkArr])
  intro v h1 h2
  simp only [List.getElem_set, lsMarkArr, List.getElem_map, List.getElem_range,
    Finset.mem_insert]
  split_ifs <;> simp_all

lemma markSet_lsMarkArr_one {n : ℕ} {Y : Finset ℕ} (hY : ∀ v ∈ Y, v < n) :
    Flow.markSet (lsMarkArr n Y 1 0) = (Y : Set ℕ) := by
  ext v
  simp only [Flow.markSet, length_lsMarkArr, Set.mem_ofPred_eq, Finset.mem_coe]
  constructor
  · rintro ⟨hv, h⟩
    rw [getD_lsMarkArr hv] at h
    by_contra hn; simp [hn] at h
  · intro hv
    exact ⟨hY v hv, by rw [getD_lsMarkArr (hY v hv)]; simp [hv]⟩

lemma markSet_lsMarkArr_zero (n : ℕ) (Y : Finset ℕ) :
    Flow.markSet (lsMarkArr n Y 0 1) = ((Finset.range n \ Y : Finset ℕ) : Set ℕ) := by
  ext v
  simp only [Flow.markSet, length_lsMarkArr, Set.mem_ofPred_eq, Finset.coe_sdiff,
    Finset.coe_range, Set.mem_sdiff, Set.mem_Iio, Finset.mem_coe]
  constructor
  · rintro ⟨hv, h⟩
    rw [getD_lsMarkArr hv] at h
    exact ⟨hv, fun hY => by simp [hY] at h⟩
  · rintro ⟨hv, hY⟩
    exact ⟨hv, by rw [getD_lsMarkArr hv]; simp [hY]⟩

/-- Mark `Y₁`, `Y₂` and `V(G*) \ Y₀` for the split given by the digits at `digP`, and return the
path count `lsFlowK b₁ b₂ β |Y₀| |Y₁| |Y₂|`. -/
wram_def lsSetMarks (fillP : ℕ) (idxP, digP, beta, mA, mB, mV, n, b1, b2) {
  x := fillP(mA, n, 0)
  x := fillP(mB, n, 0)
  x := fillP(mV, n, 1)
  c0 := 0
  c1 := 0
  c2 := 0
  for j in 0 .. beta {
    i := mem[idxP + j]
    d := mem[digP + j]
    if d == 0 {
      mem[mA + i] := 1
      c1 := c1 + 1
    } else {
      if d == 1 {
        mem[mB + i] := 1
        c2 := c2 + 1
      } else {
        mem[mV + i] := 0
        c0 := c0 + 1
      }
    }
  }
  s1 := c1 + c0
  s2 := c2 + c0
  r := 0
  if b1 < s1 {
    r := 0
  } else {
    if b2 < s2 {
      r := 0
    } else {
      r := b1 - s1
      t := b2 - s2
      if t < r {
        r := t
      }
      if beta < r {
        r := beta
      }
      r := r + 1
    }
  }
  return r
}

def lsSetMarksSpec (w : ℕ) :
    Spec (ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (n, I, D, mA, mB, mV, b₁, b₂) args =>
    ⨆ (idxP : ℕ) (digP : ℕ) (mAP : ℕ) (mBP : ℕ) (mVP : ℕ),
      ⌜args = [idxP, digP, I.length, mAP, mBP, mVP, n, b₁, b₂] ∧ D.length = I.length ∧
        (∀ t < I.length, I.getD t 0 < n) ∧ (∀ t < I.length, D.getD t 0 < 3) ∧
        mA.length = n ∧ mB.length = n ∧ mV.length = n ∧ I.length + 1 < 2 ^ w⌝ *
      Assn.list idxP I * Assn.list digP D *
      Assn.list mAP mA * Assn.list mBP mB * Assn.list mVP mV
  post := fun (n, I, D, _mA, _mB, _mV, b₁, b₂) args r =>
    ⨆ (idxP : ℕ) (digP : ℕ) (mAP : ℕ) (mBP : ℕ) (mVP : ℕ),
      ⌜args = [idxP, digP, I.length, mAP, mBP, mVP, n, b₁, b₂] ∧
        r = lsFlowK b₁ b₂ I.length (lsPartCount D 2 I.length) (lsPartCount D 0 I.length)
          (lsPartCount D 1 I.length)⌝ *
      Assn.list idxP I * Assn.list digP D *
      Assn.list mAP (lsMarkArr n (lsPartSet I D 0 I.length) 1 0) *
      Assn.list mBP (lsMarkArr n (lsPartSet I D 1 I.length) 1 0) *
      Assn.list mVP (lsMarkArr n (lsPartSet I D 2 I.length) 0 1)

lemma lsPartSet_zero (I D : List ℕ) (c : ℕ) : lsPartSet I D c 0 = ∅ := by
  simp [lsPartSet]

lemma lsPartCount_zero (D : List ℕ) (c : ℕ) : lsPartCount D c 0 = 0 := by
  simp [lsPartCount]

lemma lsPartSet_succ_of_eq {I D : List ℕ} {c j : ℕ} (h : D.getD j 0 = c) :
    lsPartSet I D c (j + 1) = insert (I.getD j 0) (lsPartSet I D c j) := by
  rw [lsPartSet_succ, ite_eq_left h]

lemma lsPartSet_succ_of_ne {I D : List ℕ} {c j : ℕ} (h : D.getD j 0 ≠ c) :
    lsPartSet I D c (j + 1) = lsPartSet I D c j := by
  rw [lsPartSet_succ, ite_eq_right h]

lemma lsPartCount_succ_of_eq {D : List ℕ} {c j : ℕ} (h : D.getD j 0 = c) :
    lsPartCount D c (j + 1) = lsPartCount D c j + 1 := by
  rw [lsPartCount_succ, ite_eq_left h]

lemma lsPartCount_succ_of_ne {D : List ℕ} {c j : ℕ} (h : D.getD j 0 ≠ c) :
    lsPartCount D c (j + 1) = lsPartCount D c j := by
  rw [lsPartCount_succ, ite_eq_right h]

lemma lsPartCount_sum_le (D : List ℕ) (j : ℕ) :
    lsPartCount D 0 j + lsPartCount D 1 j + lsPartCount D 2 j ≤ j := by
  induction j with
  | zero => simp [lsPartCount_zero]
  | succ j ih =>
    rw [lsPartCount_succ, lsPartCount_succ, lsPartCount_succ]
    split_ifs <;> wr_omega

theorem lsSetMarks_meets {w : ℕ} {p : Program} {f fillP : ℕ}
    (hp : p.procs[f]? = some (lsSetMarks fillP))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w p f ((lsSetMarksSpec w).withCost fun x _ => 42 * x.1 + 40 * x.2.1.length + 140) := by
  sep_enter ⟨n, I, D, mA, mB, mV, b₁, b₂⟩ with hDI hIn hD3 hlA hlB hlV hw
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_step from (mA, 0)
  sep_step from (mB, 0)
  sep_step from (mV, 1)
  sep_step; sep_step; sep_step
  rw [hlA, hlB, hlV]
  have e0 : List.replicate n 0 = lsMarkArr n (lsPartSet I D 0 0) 1 0 := by
    rw [lsPartSet_zero, lsMarkArr_empty]
  have e1 : lsMarkArr n (lsPartSet I D 0 0) 1 0 = lsMarkArr n (lsPartSet I D 1 0) 1 0 := by
    rw [lsPartSet_zero, lsPartSet_zero]
  have e2 : List.replicate n 1 = lsMarkArr n (lsPartSet I D 2 0) 0 1 := by
    rw [lsPartSet_zero, lsMarkArr_empty]
  have e3 : (0 : ℕ) = lsPartCount D 2 0 := (lsPartCount_zero D 2).symm
  rw [e0, e2]
  sep_apply (show Assn.list mBP (lsMarkArr n (lsPartSet I D 0 0) 1 0) =
    Assn.list mBP (lsMarkArr n (lsPartSet I D 1 0) 1 0) by rw [e1])
  sep_for (fun j (s : ℕ × ℕ) => ⟨[idxP, digP, I.length, mAP, mBP, mVP, n, b₁, b₂, 0,
      lsPartCount D 2 j, lsPartCount D 0 j, lsPartCount D 1 j, j, s.1, s.2, 0, 0, 0, 0],
      j ≤ I.length, 30 * (I.length - j) + 60,
      [Assn.list idxP I, Assn.list digP D,
        Assn.list mAP (lsMarkArr n (lsPartSet I D 0 j) 1 0),
        Assn.list mBP (lsMarkArr n (lsPartSet I D 1 j) 1 0),
        Assn.list mVP (lsMarkArr n (lsPartSet I D 2 j) 0 1)]⟩) with ⟨i0, d0⟩
  · have hIj : I[j]'hhi = I.getD j 0 := (List.getD_eq_getElem _ _ _).symm
    have hDj : D[j]'(by wr_omega) = D.getD j 0 := (List.getD_eq_getElem _ _ _).symm
    have hi_lt : I.getD j 0 < n := hIn j hhi
    have hd3 : D.getD j 0 < 3 := hD3 j hhi
    have hlenA := length_lsMarkArr n (lsPartSet I D 0 j) 1 0
    have hlenB := length_lsMarkArr n (lsPartSet I D 1 j) 1 0
    have hlenV := length_lsMarkArr n (lsPartSet I D 2 j) 0 1
    have hsum := lsPartCount_sum_le D j
    sep_step
    sep_step
    rw [hIj] at *
    rw [hDj] at *
    sep_step
    · have h0 : D.getD j 0 = 0 := by assumption
      rw [lsPartSet_succ_of_eq h0, lsPartSet_succ_of_ne (by wr_omega : D.getD j 0 ≠ 1),
        lsPartSet_succ_of_ne (by wr_omega : D.getD j 0 ≠ 2), lsPartCount_succ_of_eq h0,
        lsPartCount_succ_of_ne (by wr_omega : D.getD j 0 ≠ 1),
        lsPartCount_succ_of_ne (by wr_omega : D.getD j 0 ≠ 2)]
      sep_step
      rw [lsMarkArr_set]
      sep_run
    · have h0 : D.getD j 0 ≠ 0 := by assumption
      sep_step
      · have h1 : D.getD j 0 = 1 := by assumption
        rw [lsPartSet_succ_of_ne h0, lsPartSet_succ_of_eq h1,
          lsPartSet_succ_of_ne (by wr_omega : D.getD j 0 ≠ 2), lsPartCount_succ_of_ne h0,
          lsPartCount_succ_of_eq h1, lsPartCount_succ_of_ne (by wr_omega : D.getD j 0 ≠ 2)]
        sep_step
        rw [lsMarkArr_set]
        sep_run
      · have h1 : D.getD j 0 ≠ 1 := by assumption
        have h2 : D.getD j 0 = 2 := by wr_omega
        rw [lsPartSet_succ_of_ne h0, lsPartSet_succ_of_ne h1, lsPartSet_succ_of_eq h2,
          lsPartCount_succ_of_ne h0, lsPartCount_succ_of_ne h1, lsPartCount_succ_of_eq h2]
        sep_step
        rw [lsMarkArr_set]
        sep_run
  · have hsum := lsPartCount_sum_le D I.length
    sep_run
    all_goals first
      | wr_omega
      | (simp only [lsFlowK]; split_ifs <;> wr_omega)

/-- The numbers in `lsPartSet` are vertices of `G*`. -/
lemma lsPartSet_lt {I D : List ℕ} {n β c : ℕ} (hβ : β ≤ I.length)
    (hIn : ∀ t < I.length, I.getD t 0 < n) : ∀ v ∈ lsPartSet I D c β, v < n := by
  intro v hv
  obtain ⟨t, ht, _, rfl⟩ := mem_lsPartSet.mp hv
  exact hIn t (by wr_omega)

end MinorDecomp
