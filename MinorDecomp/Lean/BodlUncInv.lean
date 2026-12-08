module

public import MinorDecomp.Lean.BodlUncMath
public import WordRAM.Std.Array
import MinorDecomp.Wram.FastArithHook

/-!
# The preimages of the contraction map (Lemma 5.7)

The program of Lemma 5.7 replaces each vertex `y` of `G / M` in a bag by
its preimages under `π`. For a matching each vertex has at most two preimages. `ucInv` reads `π`
once and stores, for each `y`, the number of its preimages (`ucCnt`), the first one (`ucF1`) and
the second one (`ucF2`). It takes `O(|V(G)|)` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

lemma uncFib_zero (pl : List ℕ) (y : ℕ) : uncFib pl 0 y = [] := by simp [uncFib]

lemma uncFib_succ (pl : List ℕ) (j y : ℕ) :
    uncFib pl (j + 1) y = uncFib pl j y ++ if pl.getD j 0 = y then [j] else [] := by
  simp only [uncFib, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
  split_ifs <;> simp_all

lemma length_uncFib_le (pl : List ℕ) (j y : ℕ) : (uncFib pl j y).length ≤ j := by
  have := List.length_filter_le (fun v => decide (pl.getD v 0 = y)) (List.range j)
  simpa [uncFib] using this

/-- The number of preimages below `j` of each `y < n'`. -/
def ucCnt (pl : List ℕ) (n' j : ℕ) : List ℕ := (List.range n').map fun y => (uncFib pl j y).length

/-- The first preimage below `j` of each `y < n'` (or `0`). -/
def ucF1 (pl : List ℕ) (n' j : ℕ) : List ℕ := (List.range n').map fun y => (uncFib pl j y).getD 0 0

/-- The second preimage below `j` of each `y < n'` (or `0`). -/
def ucF2 (pl : List ℕ) (n' j : ℕ) : List ℕ := (List.range n').map fun y => (uncFib pl j y).getD 1 0

lemma length_ucCnt (pl : List ℕ) (n' j : ℕ) : (ucCnt pl n' j).length = n' := by simp [ucCnt]
lemma length_ucF1 (pl : List ℕ) (n' j : ℕ) : (ucF1 pl n' j).length = n' := by simp [ucF1]
lemma length_ucF2 (pl : List ℕ) (n' j : ℕ) : (ucF2 pl n' j).length = n' := by simp [ucF2]

lemma getElem_ucCnt {pl : List ℕ} {n' j y : ℕ} (h : y < (ucCnt pl n' j).length) :
    (ucCnt pl n' j)[y] = (uncFib pl j y).length := by simp [ucCnt]

lemma getElem_ucF1 {pl : List ℕ} {n' j y : ℕ} (h : y < (ucF1 pl n' j).length) :
    (ucF1 pl n' j)[y] = (uncFib pl j y).getD 0 0 := by simp [ucF1]

lemma getElem_ucF2 {pl : List ℕ} {n' j y : ℕ} (h : y < (ucF2 pl n' j).length) :
    (ucF2 pl n' j)[y] = (uncFib pl j y).getD 1 0 := by simp [ucF2]

lemma ucCnt_zero (pl : List ℕ) (n' : ℕ) : ucCnt pl n' 0 = List.replicate n' 0 := by
  simp [ucCnt, uncFib_zero, List.map_const']

lemma ucF1_zero (pl : List ℕ) (n' : ℕ) : ucF1 pl n' 0 = List.replicate n' 0 := by
  simp [ucF1, uncFib_zero, List.map_const']

lemma ucF2_zero (pl : List ℕ) (n' : ℕ) : ucF2 pl n' 0 = List.replicate n' 0 := by
  simp [ucF2, uncFib_zero, List.map_const']

/-- One step of the count: vertex `j` adds one to its image. -/
lemma ucCnt_succ (pl : List ℕ) (n' j : ℕ) :
    ucCnt pl n' (j + 1) =
      (ucCnt pl n' j).set (pl.getD j 0) ((uncFib pl j (pl.getD j 0)).length + 1) := by
  apply List.ext_getElem (by simp [ucCnt])
  intro z h1 h2
  simp only [ucCnt, List.getElem_map, List.getElem_range, List.getElem_set, uncFib_succ,
    List.length_append]
  split_ifs <;> simp_all

/-- One step of the first preimages: vertex `j` is the first preimage of its image when that has
none yet. -/
lemma ucF1_succ (pl : List ℕ) (n' j : ℕ) :
    ucF1 pl n' (j + 1) = if (uncFib pl j (pl.getD j 0)).length = 0 then
      (ucF1 pl n' j).set (pl.getD j 0) j else ucF1 pl n' j := by
  split_ifs with h0
  · apply List.ext_getElem (by simp [ucF1])
    intro z h1 h2
    simp only [ucF1, List.getElem_map, List.getElem_range, List.getElem_set, uncFib_succ]
    generalize pl.getD j 0 = y at h0 ⊢
    by_cases h3 : y = z
    · subst h3; simp [List.length_eq_zero_iff.mp h0]
    · simp [h3]
  · apply List.ext_getElem (by simp [ucF1])
    intro z h1 h2
    simp only [ucF1, List.getElem_map, List.getElem_range, uncFib_succ]
    split_ifs with h3
    · subst h3
      rw [List.getD_append _ _ _ _ (by wr_omega)]
    · simp

/-- One step of the second preimages: vertex `j` is the second preimage of its image when that has
one so far. -/
lemma ucF2_succ (pl : List ℕ) (n' j : ℕ) :
    ucF2 pl n' (j + 1) = if (uncFib pl j (pl.getD j 0)).length = 1 then
      (ucF2 pl n' j).set (pl.getD j 0) j else ucF2 pl n' j := by
  split_ifs with h0
  · apply List.ext_getElem (by simp [ucF2])
    intro z h1 h2
    simp only [ucF2, List.getElem_map, List.getElem_range, List.getElem_set, uncFib_succ]
    generalize pl.getD j 0 = y at h0 ⊢
    by_cases h3 : y = z
    · subst h3
      simp only [ite_true]
      rw [List.getD_append_right _ _ _ _ (by wr_omega), h0]
      simp
    · simp [h3]
  · apply List.ext_getElem (by simp [ucF2])
    intro z h1 h2
    simp only [ucF2, List.getElem_map, List.getElem_range, uncFib_succ]
    split_ifs with h3
    · subst h3
      rcases Nat.lt_or_ge 1 (uncFib pl j (pl.getD j 0)).length with h5 | h5
      · rw [List.getD_append _ _ _ _ h5]
      · have h6 : (uncFib pl j (pl.getD j 0)).length = 0 := by wr_omega
        rw [List.length_eq_zero_iff.mp h6]
        simp
    · simp

/-- `π` read once: the counts, the first and the second preimages. -/
wram_def ucInv (pm, n, c, f1, f2) {
  for v in 0 .. n {
    y := mem[pm + v]
    q := mem[c + y]
    if q == 0 {
      mem[f1 + y] := v
    }
    if q == 1 {
      mem[f2 + y] := v
    }
    mem[c + y] := q + 1
    y := 0
    q := 0
  }
  return 0
}

/-- The spec of `ucInv` on `(π, n')`: the map `π = pl` has values below `n'`. -/
def ucInvSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (pl, n') args => ⨆ (pm : ℕ) (c : ℕ) (f1 : ℕ) (f2 : ℕ),
    ⌜args = [pm, pl.length, c, f1, f2] ∧ (∀ v ∈ pl, v < n') ∧ pl.length + 1 < 2 ^ w ∧
      pm + pl.length < 2 ^ w ∧ c + n' < 2 ^ w ∧ f1 + n' < 2 ^ w ∧ f2 + n' < 2 ^ w⌝ *
    Assn.list pm pl * Assn.list c (List.replicate n' 0) * Assn.list f1 (List.replicate n' 0) *
      Assn.list f2 (List.replicate n' 0)
  post := fun (pl, n') args r => ⨆ (pm : ℕ) (c : ℕ) (f1 : ℕ) (f2 : ℕ),
    ⌜args = [pm, pl.length, c, f1, f2] ∧ r = 0⌝ *
    Assn.list pm pl * Assn.list c (ucCnt pl n' pl.length) *
      Assn.list f1 (ucF1 pl n' pl.length) * Assn.list f2 (ucF2 pl n' pl.length)

set_option maxHeartbeats 1000000 in
theorem ucInv_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some ucInv) :
    Meets w p f ((ucInvSpec w).withCost fun x _ => 60 * x.1.length + 20) := by
  sep_enter ⟨pl, n'⟩ with hvl hn hpm hc hf1 hf2
  rw [show Assn.list f1 (List.replicate n' 0) = Assn.list f1 (ucF1 pl n' 0) by rw [ucF1_zero],
    show Assn.list f2 (List.replicate n' 0) = Assn.list f2 (ucF2 pl n' 0) by rw [ucF2_zero],
    show Assn.list c (List.replicate n' 0) = Assn.list c (ucCnt pl n' 0) by rw [ucCnt_zero]]
  sep_for fun v => ⟨[pm, pl.length, c, f1, f2, v, 0, 0], v ≤ pl.length,
    45 * (pl.length - v) + 10,
    [Assn.list pm pl, Assn.list c (ucCnt pl n' v), Assn.list f1 (ucF1 pl n' v),
      Assn.list f2 (ucF2 pl n' v)]⟩
  · have hj : v < pl.length := by wr_omega
    have hgd : pl.getD v 0 = pl[v] := List.getD_eq_getElem pl 0 hj
    have hy : pl[v] < n' := hvl _ (List.getElem_mem hj)
    have hcl : pl[v] < (ucCnt pl n' v).length := by rw [length_ucCnt]; exact hy
    have hl1 : pl[v] < (ucF1 pl n' v).length := by rw [length_ucF1]; exact hy
    have hl2 : pl[v] < (ucF2 pl n' v).length := by rw [length_ucF2]; exact hy
    have eq_q : (ucCnt pl n' v)[pl[v]] = (uncFib pl v (pl.getD v 0)).length := by
      rw [getElem_ucCnt, hgd]
    have hqj : (uncFib pl v (pl.getD v 0)).length ≤ v := length_uncFib_le pl v _
    have hs1 := ucCnt_succ pl n' v
    have hs2 := ucF1_succ pl n' v
    have hs3 := ucF2_succ pl n' v
    rw [hgd] at hs1 hs2 hs3 hqj eq_q
    rw [hs1, hs2, hs3]
    sep_step
    sep_step
    subst hq
    rw [eq_q]
    by_cases h0 : (uncFib pl v pl[v]).length = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h0), ite_eq_right (by wr_omega)]
      sep_run
    · rw [ite_eq_right h0]
      by_cases h1 : (uncFib pl v pl[v]).length = 1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
        sep_run
      · rw [ite_eq_right h1]
        sep_run
  · sep_run

end MinorDecomp
