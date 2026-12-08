module

public import MinorDecomp.Surface.PasteScan
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The maps of the paste as tables

The paste of Lemma 10.1 (M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026)) draws a boundary cycle in the face of the
cell and around the outer face of the rendition to paste, and glues the two maps along the new faces
(`cellPasteWords`). This file gives the word-RAM programs that prepare one map for the gluing. A map
with `F` flags and `m` terminals is kept as four tables of size `F + 4m`: `τ₀`, `τ₁`, `τ₂` and the
labels.

* `pcAddEdge`, `pcRimFold`: the chords of the boundary cycle, added in place (`NodeMap.rimFold`).
* `pcMark`: the code of each flag of the boundary cycle face (`faceCode`) and the flag of each code
  (`faceAt`).
* `pcRank`: the number of flags off the boundary cycle face below each flag (`surfCount`).
* `pcPrep`: load the map, find the corners (`pcCorners`), and run the three steps above, in time
  `O(F + m)`.
-/

@[expose] public section

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Adding one chord in place -/

theorem surf_addEdge_t0N (M : Map) (x y : Fin M.F) (z : ℕ) :
    (M.addEdge x y).t0N z =
      if z < M.F then M.t0N z else if z = M.F then M.F + 1 else if z = M.F + 1 then M.F
      else if z = M.F + 2 then M.F + 3 else if z = M.F + 3 then M.F + 2 else 0 := by
  unfold Map.t0N
  by_cases hz : z < M.F
  · simp [hz, show z < M.F + 4 by wr_omega, Map.extT0, Map.oldFlag]
  · by_cases h4 : z < M.F + 4
    · simp only [hz, h4, Map.extT0, Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3,
        dite_true, dite_false, ite_false]
      split_ifs <;> simp_all <;> wr_omega
    · simp only [hz, h4, dite_false, ite_false]
      split_ifs <;> wr_omega

theorem surf_addEdge_t2N (M : Map) (x y : Fin M.F) (z : ℕ) :
    (M.addEdge x y).t2N z =
      if z < M.F then M.t2N z else if z = M.F then M.F + 2 else if z = M.F + 1 then M.F + 3
      else if z = M.F + 2 then M.F else if z = M.F + 3 then M.F + 1 else 0 := by
  unfold Map.t2N
  by_cases hz : z < M.F
  · simp [hz, show z < M.F + 4 by wr_omega, Map.extT2, Map.oldFlag]
  · by_cases h4 : z < M.F + 4
    · simp only [hz, h4, Map.extT2, Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3,
        dite_true, dite_false, ite_false]
      split_ifs <;> simp_all <;> wr_omega
    · simp only [hz, h4, dite_false, ite_false]
      split_ifs <;> wr_omega

theorem surf_addEdge_t1N (M : Map) (x y : Fin M.F) (z : ℕ) :
    (M.addEdge x y).t1N z =
      if z < M.F then
        (if z = x.1 then M.F else if z = (M.t1 x).1 then M.F + 2 else if z = y.1 then M.F + 3
        else if z = (M.t1 y).1 then M.F + 1 else M.t1N z)
      else if z = M.F then x.1 else if z = M.F + 1 then (M.t1 y).1
      else if z = M.F + 2 then (M.t1 x).1 else if z = M.F + 3 then y.1 else 0 := by
  unfold Map.t1N
  by_cases hz : z < M.F
  · simp only [hz, show z < M.F + 4 by wr_omega, dite_true, ite_true]
    simp only [Fin.ext_iff, Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3, Map.oldFlag]
    split_ifs <;> simp_all
  · by_cases h4 : z < M.F + 4
    · simp only [hz, h4, dite_true, dite_false, ite_false, Map.oldFlag]
      split_ifs <;> simp_all <;> wr_omega
    · simp only [hz, h4, dite_false, ite_false]
      split_ifs <;> wr_omega

theorem surf_addEdge_labN (M : NodeMap) (x y : Fin M.F) (z : ℕ) :
    (M.addEdge x y).labN z =
      if z < M.F then M.labN z else if z = M.F then M.labN x.1 else if z = M.F + 1 then M.labN y.1
      else if z = M.F + 2 then M.labN x.1 else if z = M.F + 3 then M.labN y.1 else 0 := by
  unfold NodeMap.labN
  by_cases hz : z < M.F
  · simp [hz, show z < M.F + 4 by wr_omega]
  · by_cases h4 : z < M.F + 4
    · simp only [hz, h4, dite_true, dite_false, ite_false, x.2, y.2]
      split_ifs <;> simp_all <;> wr_omega
    · simp only [hz, h4, dite_false, ite_false]
      split_ifs <;> wr_omega


theorem surf_t0N_of_le (M : Map) {z : ℕ} (h : M.F ≤ z) : M.t0N z = 0 := by
  simp only [Map.t0N]; rw [dite_eq_right_iff]; intro h'; wr_omega

theorem surf_t1N_of_le (M : Map) {z : ℕ} (h : M.F ≤ z) : M.t1N z = 0 := by
  simp only [Map.t1N]; rw [dite_eq_right_iff]; intro h'; wr_omega

theorem surf_t2N_of_le (M : Map) {z : ℕ} (h : M.F ≤ z) : M.t2N z = 0 := by
  simp only [Map.t2N]; rw [dite_eq_right_iff]; intro h'; wr_omega

theorem surf_labN_of_le (M : NodeMap) {z : ℕ} (h : M.F ≤ z) : M.labN z = 0 := by
  simp only [NodeMap.labN]; rw [dite_eq_right_iff]; intro h'; wr_omega

theorem surf_tab_addEdge_t0 (M : Map) (x y : Fin M.F) (cap : ℕ) :
    ((((tab cap M.t0N).set M.F (M.F + 1)).set (M.F + 1) M.F).set (M.F + 2) (M.F + 3)).set
      (M.F + 3) (M.F + 2) = tab cap (M.addEdge x y).t0N := by
  simp only [surf_tab_set]
  apply surf_tab_congr
  intro z _
  rw [surf_addEdge_t0N]
  simp only [Function.update_apply]
  split_ifs <;> first | rfl | wr_omega | (rw [surf_t0N_of_le _ (by wr_omega)])

theorem surf_tab_addEdge_t2 (M : Map) (x y : Fin M.F) (cap : ℕ) :
    ((((tab cap M.t2N).set M.F (M.F + 2)).set (M.F + 1) (M.F + 3)).set (M.F + 2) M.F).set
      (M.F + 3) (M.F + 1) = tab cap (M.addEdge x y).t2N := by
  simp only [surf_tab_set]
  apply surf_tab_congr
  intro z _
  rw [surf_addEdge_t2N]
  simp only [Function.update_apply]
  split_ifs <;> first | rfl | wr_omega | (rw [surf_t2N_of_le _ (by wr_omega)])

theorem surf_tab_addEdge_lab (M : NodeMap) (x y : Fin M.F) (cap : ℕ) :
    ((((tab cap M.labN).set M.F (M.labN x.1)).set (M.F + 1) (M.labN y.1)).set (M.F + 2)
      (M.labN x.1)).set (M.F + 3) (M.labN y.1) = tab cap (M.addEdge x y).labN := by
  simp only [surf_tab_set]
  apply surf_tab_congr
  intro z _
  rw [surf_addEdge_labN]
  simp only [Function.update_apply]
  split_ifs <;> first | rfl | wr_omega | (rw [surf_labN_of_le _ (by wr_omega)])

theorem surf_tab_addEdge_t1 (M : Map) (x y : Fin M.F) (cap : ℕ) :
    ((((((((tab cap M.t1N).set (M.t1 y).1 (M.F + 1)).set y.1 (M.F + 3)).set (M.t1 x).1
      (M.F + 2)).set x.1 M.F).set M.F x.1).set (M.F + 1) (M.t1 y).1).set (M.F + 2)
      (M.t1 x).1).set (M.F + 3) y.1 = tab cap (M.addEdge x y).t1N := by
  simp only [surf_tab_set]
  apply surf_tab_congr
  intro z _
  have hx := x.2
  have hy := y.2
  have ha := (M.t1 x).2
  have hb := (M.t1 y).2
  rw [surf_addEdge_t1N]
  simp only [Function.update_apply]
  by_cases h : z < M.F
  · rw [ite_eq_left h]
    simp only [show z ≠ M.F + 3 by wr_omega, show z ≠ M.F + 2 by wr_omega, show z ≠ M.F + 1 by wr_omega,
      show z ≠ M.F by wr_omega, ite_false]
  · rw [ite_eq_right h]
    simp only [show z ≠ x.1 by wr_omega, show z ≠ y.1 by wr_omega, show z ≠ (M.t1 x).1 by wr_omega,
      show z ≠ (M.t1 y).1 by wr_omega, ite_false]
    split_ifs <;> first | rfl | wr_omega | (rw [surf_t1N_of_le _ (by wr_omega)])

/-- Add the edge of `Map.addEdge` between the corners `x` and `y` to the tables of a map with
`fc` flags, in place. -/
wram_def pcAddEdge (t0, t1, t2, lb, x, y, fc) {
  a := mem[t1 + x]
  b := mem[t1 + y]
  lx := mem[lb + x]
  ly := mem[lb + y]
  mem[t1 + b] := fc + 1
  mem[t1 + y] := fc + 3
  mem[t1 + a] := fc + 2
  mem[t1 + x] := fc
  mem[t1 + fc] := x
  mem[t1 + fc + 1] := b
  mem[t1 + fc + 2] := a
  mem[t1 + fc + 3] := y
  mem[t0 + fc] := fc + 1
  mem[t0 + fc + 1] := fc
  mem[t0 + fc + 2] := fc + 3
  mem[t0 + fc + 3] := fc + 2
  mem[t2 + fc] := fc + 2
  mem[t2 + fc + 1] := fc + 3
  mem[t2 + fc + 2] := fc
  mem[t2 + fc + 3] := fc + 1
  mem[lb + fc] := lx
  mem[lb + fc + 1] := ly
  mem[lb + fc + 2] := lx
  mem[lb + fc + 3] := ly
  return 0
}

/-- `pcAddEdge` turns the tables of `M` into the tables of `M.addEdge x y`. -/
def pcAddEdgeSpec (w : ℕ) : Spec ((M : NodeMap) × ℕ × Fin M.F × Fin M.F) where
  pre := fun ⟨M, cap, x, y⟩ args => ⨆ (t0 : ℕ) (t1 : ℕ) (t2 : ℕ) (lb : ℕ),
    ⌜args = [t0, t1, t2, lb, x.1, y.1, M.F] ∧ M.F + 4 ≤ cap ∧ M.F + 4 < 2 ^ w⌝ *
    Assn.list t0 (tab cap M.t0N) * Assn.list t1 (tab cap M.t1N) * Assn.list t2 (tab cap M.t2N) *
    Assn.list lb (tab cap M.labN)
  post := fun ⟨M, cap, x, y⟩ args v => ⨆ (t0 : ℕ) (t1 : ℕ) (t2 : ℕ) (lb : ℕ),
    ⌜args = [t0, t1, t2, lb, x.1, y.1, M.F] ∧ v = 0⌝ *
    Assn.list t0 (tab cap (M.addEdge x y).t0N) * Assn.list t1 (tab cap (M.addEdge x y).t1N) *
    Assn.list t2 (tab cap (M.addEdge x y).t2N) * Assn.list lb (tab cap (M.addEdge x y).labN)

theorem pcAddEdge_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some pcAddEdge) :
    Meets w p f ((pcAddEdgeSpec w).withCost fun _ _ => 200) := by
  sep_enter ⟨M, cap, x, y⟩ with hcap hw
  have hx' := x.2
  have hy' := y.2
  have ha' := (M.t1 x).2
  have hb' := (M.t1 y).2
  sep_step
  sep_step
  sep_step
  sep_step
  obtain rfl : a = (M.t1 x).1 := by rw [ha]; simp [Map.t1N_val]
  obtain rfl : b = (M.t1 y).1 := by rw [hb]; simp [Map.t1N_val]
  obtain rfl : lx = M.labN x.1 := by rw [hlx]; simp
  obtain rfl : ly = M.labN y.1 := by rw [hly]; simp
  sep_run
  · exact surf_tab_addEdge_t0 M.toMap x y cap
  · exact surf_tab_addEdge_t1 M.toMap x y cap
  · exact surf_tab_addEdge_t2 M.toMap x y cap
  · exact surf_tab_addEdge_lab M x y cap

/-! ## The boundary cycle chords in place -/

/-- The map after the first `k` chords of the boundary cycle through `cs`. -/
def surfRimAt (M : NodeMap) (cs : List ℕ) (k : ℕ) : NodeMap :=
  ((rimChords M.F cs).take k).foldl NodeMap.addEdgeN M

theorem surfRimAt_length (M : NodeMap) (cs : List ℕ) : surfRimAt M cs cs.length = M.rimFold cs := by
  unfold surfRimAt NodeMap.rimFold
  rw [List.take_of_length_le (by rw [rimChords_length])]

theorem surfRimAt_succ (M : NodeMap) (cs : List ℕ) {k : ℕ} (hk : k < cs.length) :
    surfRimAt M cs (k + 1) = (surfRimAt M cs k).addEdgeN
      (cs[k], if k + 1 < cs.length then cs.getD (k + 1) 0 else M.F + 2) := by
  unfold surfRimAt
  rw [NodeMap.foldl_rimChords_take_succ M cs hk, List.getD_eq_getElem _ _ hk]

theorem surf_addEdgeN_of_not (M : NodeMap) {a b : ℕ} (h : ¬ (a < M.F ∧ b < M.F)) :
    M.addEdgeN (a, b) = M := by
  unfold NodeMap.addEdgeN
  rw [dite_eq_right h]

theorem surf_addEdgeN_F_le (M : NodeMap) (xy : ℕ × ℕ) : (M.addEdgeN xy).F ≤ M.F + 4 := by
  unfold NodeMap.addEdgeN
  split_ifs
  · exact le_rfl
  · wr_omega

theorem surfRimAt_F_le (M : NodeMap) (cs : List ℕ) (k : ℕ) :
    (surfRimAt M cs k).F ≤ M.F + 4 * k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rcases Nat.lt_or_ge k cs.length with hk | hk
    · rw [surfRimAt_succ M cs hk]
      have := surf_addEdgeN_F_le (surfRimAt M cs k)
        (cs[k], if k + 1 < cs.length then cs.getD (k + 1) 0 else M.F + 2)
      wr_omega
    · have : surfRimAt M cs (k + 1) = surfRimAt M cs k := by
        unfold surfRimAt
        rw [List.take_of_length_le (by rw [rimChords_length]; wr_omega),
          List.take_of_length_le (by rw [rimChords_length]; wr_omega)]
      rw [this]
      wr_omega

/-- Add the chords of the boundary cycle through the corners at `cs` (`rimChords`), one at a time
(`NodeMap.addEdgeN`), and return the number of flags. -/
wram_def pcRimFold (addEdge : ℕ) (t0, t1, t2, lb, n, cs, m) {
  fc := n
  for k in 0 .. m {
    x := mem[cs + k]
    y := n + 2
    if k + 1 < m {
      y := mem[cs + k + 1]
    }
    if x < fc {
      if y < fc {
        r := addEdge(t0, t1, t2, lb, x, y, fc)
        fc := fc + 4
      }
    }
  }
  return fc
}

/-- `pcRimFold` turns the tables of `M` into the tables of `M.rimFold csL`. -/
def pcRimFoldSpec (w : ℕ) : Spec (NodeMap × ℕ × List ℕ) where
  pre := fun (M, cap, csL) args => ⨆ (t0 : ℕ) (t1 : ℕ) (t2 : ℕ) (lb : ℕ) (cs : ℕ),
    ⌜args = [t0, t1, t2, lb, M.F, cs, csL.length] ∧ M.F + 4 * csL.length ≤ cap ∧
      cap + 4 < 2 ^ w⌝ *
    Assn.list t0 (tab cap M.t0N) * Assn.list t1 (tab cap M.t1N) * Assn.list t2 (tab cap M.t2N) *
    Assn.list lb (tab cap M.labN) * Assn.list cs csL
  post := fun (M, cap, csL) args v => ⨆ (t0 : ℕ) (t1 : ℕ) (t2 : ℕ) (lb : ℕ) (cs : ℕ),
    ⌜args = [t0, t1, t2, lb, M.F, cs, csL.length] ∧ v = (M.rimFold csL).F ∧
      (M.rimFold csL).F ≤ M.F + 4 * csL.length⌝ *
    Assn.list t0 (tab cap (M.rimFold csL).t0N) * Assn.list t1 (tab cap (M.rimFold csL).t1N) *
    Assn.list t2 (tab cap (M.rimFold csL).t2N) * Assn.list lb (tab cap (M.rimFold csL).labN) *
    Assn.list cs csL

theorem pcRimFold_meets {w : ℕ} {p : Program} {f addEdge : ℕ}
    (hp : p.procs[f]? = some (pcRimFold addEdge))
    (hadd : Meets w p addEdge ((pcAddEdgeSpec w).withCost fun _ _ => 200)) :
    Meets w p f ((pcRimFoldSpec w).withCost fun x _ => 260 * x.2.2.length + 20) := by
  sep_enter ⟨M, cap, csL⟩ with hcap hw
  wr_set m := csL.length with hm
  have hF0 : (surfRimAt M csL 0).F = M.F := rfl
  sep_step
  sep_for (fun k (st : ℕ × ℕ × ℕ) => ⟨[t0, t1, t2, lb, M.F, cs, m, (surfRimAt M csL k).F, k,
      st.1, st.2.1, st.2.2], k ≤ m ∧ (surfRimAt M csL k).F ≤ M.F + 4 * k, 250 * (m - k) + 2,
    [Assn.list t0 (tab cap (surfRimAt M csL k).t0N), Assn.list t1 (tab cap (surfRimAt M csL k).t1N),
      Assn.list t2 (tab cap (surfRimAt M csL k).t2N),
      Assn.list lb (tab cap (surfRimAt M csL k).labN), Assn.list cs csL]⟩) with ⟨x0, y0, r0⟩
  · have hstep := surfRimAt_succ M csL (show k < csL.length by wr_omega)
    have hmF := surfRimAt_F_le M csL (k + 1)
    sep_step
    sep_step
    sep_step
    · sep_step
      subst hy
      have hyv : (if k + 1 < csL.length then csL.getD (k + 1) 0 else M.F + 2) = csL[k + 1] := by
        rw [ite_eq_left (by wr_omega), List.getD_eq_getElem]
      rw [hyv] at hstep
      sep_step
      · sep_step
        · sep_step from ⟨surfRimAt M csL k, cap, ⟨csL[k], ‹_›⟩, ⟨csL[k + 1], ‹_›⟩⟩
          sep_run
          all_goals rw [hstep, NodeMap.addEdgeN_eq _ ⟨csL[k], ‹_›⟩ ⟨csL[k + 1], ‹_›⟩ rfl rfl]
        · sep_run
          all_goals rw [hstep, surf_addEdgeN_of_not _ (by wr_omega)]
      · sep_run
        all_goals rw [hstep, surf_addEdgeN_of_not _ (by wr_omega)]
    · sep_step
      subst hy
      have hyv : (if k + 1 < csL.length then csL.getD (k + 1) 0 else M.F + 2) = M.F + 2 :=
        ite_eq_right (by wr_omega)
      rw [hyv] at hstep
      sep_step
      · sep_step
        · sep_step from ⟨surfRimAt M csL k, cap, ⟨csL[k], ‹_›⟩, ⟨M.F + 2, ‹_›⟩⟩
          sep_run
          all_goals rw [hstep, NodeMap.addEdgeN_eq _ ⟨csL[k], ‹_›⟩ ⟨M.F + 2, ‹_›⟩ rfl rfl]
        · sep_run
          all_goals rw [hstep, surf_addEdgeN_of_not _ (by wr_omega)]
      · sep_run
        all_goals rw [hstep, surf_addEdgeN_of_not _ (by wr_omega)]
  · have hfin : surfRimAt M csL m = M.rimFold csL := surfRimAt_length M csL
    have hle := surfRimAt_F_le M csL m
    rw [hfin] at hle
    sep_run
    all_goals rw [hfin]

/-! ## Marking the boundary cycle face -/

theorem surf_two_mul_faceLength_le {M : Map} (hM : M.IsClosed) (x : Fin M.F) :
    2 * M.faceLength x ≤ M.F := by
  have := Fintype.card_le_of_injective (fun c : Fin (2 * M.faceLength x) => M.faceAt x c.1)
    (fun a b h => Fin.ext (Map.faceAt_injective hM x a.2 b.2 h))
  simpa using this

theorem surf_faceAt_even (M : Map) (x : Fin M.F) (i : ℕ) :
    M.faceAt x (2 * i) = M.faceStep^[i] x := by
  simp [Map.faceAt]

theorem surf_faceAt_odd (M : Map) (x : Fin M.F) (i : ℕ) :
    M.faceAt x (2 * i + 1) = M.t0 (M.faceStep^[i] x) := by
  simp only [Map.faceAt]
  rw [ite_eq_right (by wr_omega)]
  congr 3
  wr_omega

/-- The mark of `z` after `i` turns around the face of `x`: one more than its code (`faceCode`)
when `z` is among the first `2 i` flags of the face (`faceAt`), and `0` otherwise. -/
noncomputable def surfMarkUpTo (M : Map) (x : Fin M.F) (i z : ℕ) : ℕ :=
  if ∃ c < 2 * i, (M.faceAt x c).1 = z then M.faceCode x z + 1 else 0

/-- The flags of the face of `x` by code, after `i` turns: `faceAt x c` for `c < 2 i`. -/
def surfWalkUpTo (M : Map) (x : Fin M.F) (i c : ℕ) : ℕ :=
  if c < 2 * i then (M.faceAt x c).1 else 0

theorem surfMarkUpTo_step {M : Map} (hM : M.IsClosed) (x : Fin M.F) {i : ℕ}
    (hi : i < M.faceLength x) (cap : ℕ) :
    ((tab cap (surfMarkUpTo M x i)).set (M.faceStep^[i] x).1 (i + i + 1)).set
      (M.t0 (M.faceStep^[i] x)).1 (i + i + 2) = tab cap (surfMarkUpTo M x (i + 1)) := by
  rw [surf_tab_set, surf_tab_set]
  refine surf_tab_congr fun u _ => ?_
  have e0 := surf_faceAt_even M x i
  have e1 := surf_faceAt_odd M x i
  have c0 := Map.faceCode_faceAt hM x (c := 2 * i) (by wr_omega)
  have c1 := Map.faceCode_faceAt hM x (c := 2 * i + 1) (by wr_omega)
  rw [e0] at c0
  rw [e1] at c1
  simp only [Function.update_apply, surfMarkUpTo]
  by_cases hz : u = (M.t0 (M.faceStep^[i] x)).1
  · rw [ite_eq_left hz, ite_eq_left ⟨2 * i + 1, by wr_omega, by rw [e1, hz]⟩, hz, c1]
    wr_omega
  · rw [ite_eq_right hz]
    by_cases hy : u = (M.faceStep^[i] x).1
    · rw [ite_eq_left hy, ite_eq_left ⟨2 * i, by wr_omega, by rw [e0, hy]⟩, hy, c0]
      wr_omega
    · rw [ite_eq_right hy]
      have hiff : (∃ c < 2 * i, (M.faceAt x c).1 = u) ↔
          ∃ c < 2 * (i + 1), (M.faceAt x c).1 = u := by
        constructor
        · rintro ⟨c, hc, h⟩
          exact ⟨c, by wr_omega, h⟩
        · rintro ⟨c, hc, h⟩
          refine ⟨c, ?_, h⟩
          by_contra hc'
          rcases (show c = 2 * i ∨ c = 2 * i + 1 by wr_omega) with rfl | rfl
          · exact hy (by rw [← h, e0])
          · exact hz (by rw [← h, e1])
      by_cases hex : ∃ c < 2 * i, (M.faceAt x c).1 = u
      · rw [ite_eq_left hex, ite_eq_left (hiff.mp hex)]
      · rw [ite_eq_right hex, ite_eq_right (fun h => hex (hiff.mpr h))]

theorem surfWalkUpTo_step (M : Map) (x : Fin M.F) (i cap : ℕ) :
    ((tab cap (surfWalkUpTo M x i)).set (i + i) (M.faceStep^[i] x).1).set (i + i + 1)
      (M.t0 (M.faceStep^[i] x)).1 = tab cap (surfWalkUpTo M x (i + 1)) := by
  rw [surf_tab_set, surf_tab_set]
  refine surf_tab_congr fun c _ => ?_
  simp only [Function.update_apply, surfWalkUpTo]
  by_cases h1 : c = i + i + 1
  · rw [ite_eq_left h1, ite_eq_left (by wr_omega), h1, show i + i + 1 = 2 * i + 1 by wr_omega,
      surf_faceAt_odd]
  · rw [ite_eq_right h1]
    by_cases h0 : c = i + i
    · rw [ite_eq_left h0, ite_eq_left (by wr_omega), h0, show i + i = 2 * i by wr_omega,
        surf_faceAt_even]
    · rw [ite_eq_right h0]
      by_cases h : c < 2 * i
      · rw [ite_eq_left h, ite_eq_left (by wr_omega)]
      · rw [ite_eq_right h, ite_eq_right (by wr_omega)]

/-- Walk `L` times around the face of `x`, writing the mark of each flag (`surfMarkUpTo`) and the
flag of each code (`surfWalkUpTo`). -/
wram_def pcMark (t0, t1, x, L, mk, wl) {
  y := x
  for i in 0 .. L {
    z := mem[t0 + y]
    mem[mk + y] := i + i + 1
    mem[mk + z] := i + i + 2
    mem[wl + i + i] := y
    mem[wl + i + i + 1] := z
    y := mem[t1 + z]
  }
  return 0
}

/-- `pcMark` writes the marks and the walk of the whole face of `x`. -/
def pcMarkSpec (w : ℕ) : Spec ((M : Map) × ℕ × Fin M.F) where
  pre := fun ⟨M, cap, x⟩ args => ⨆ (t0 : ℕ) (t1 : ℕ) (mk : ℕ) (wl : ℕ),
    ⌜args = [t0, t1, x.1, M.faceLength x, mk, wl] ∧ M.IsClosed ∧ M.F ≤ cap ∧ cap + 2 < 2 ^ w⌝ *
    Assn.list t0 (tab cap M.t0N) * Assn.list t1 (tab cap M.t1N) * Assn.free mk cap *
    Assn.free wl cap
  post := fun ⟨M, cap, x⟩ args v => ⨆ (t0 : ℕ) (t1 : ℕ) (mk : ℕ) (wl : ℕ),
    ⌜args = [t0, t1, x.1, M.faceLength x, mk, wl] ∧ v = 0⌝ *
    Assn.list t0 (tab cap M.t0N) * Assn.list t1 (tab cap M.t1N) *
    Assn.list mk (tab cap (surfMarkUpTo M x (M.faceLength x))) *
    Assn.list wl (tab cap (surfWalkUpTo M x (M.faceLength x)))

theorem pcMark_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some pcMark) :
    Meets w p f ((pcMarkSpec w).withCost fun x _ => 60 * x.1.faceLength x.2.2 + 20) := by
  sep_enter ⟨M, cap, x⟩ with hM hcap hw
  wr_set L := M.faceLength x with hL
  have h2L := surf_two_mul_faceLength_le hM x
  sep_apply (show Assn.free mk cap * Assn.free wl cap =
      Assn.list mk (tab cap (surfMarkUpTo M x 0)) * Assn.list wl (tab cap (surfWalkUpTo M x 0)) by
    simp only [Assn.free, surf_replicate_eq_tab]
    congr 2)
  sep_step
  sep_for (fun i (st : ℕ) => ⟨[t0, t1, x.1, L, mk, wl, (M.faceStep^[i] x).1, i, st], i ≤ L,
    50 * (L - i) + 2,
    [Assn.list t0 (tab cap M.t0N), Assn.list t1 (tab cap M.t1N),
      Assn.list mk (tab cap (surfMarkUpTo M x i)), Assn.list wl (tab cap (surfWalkUpTo M x i))]⟩)
    with z0
  · wr_set y := M.faceStep^[i] x with hy
    have hyF := y.2
    have hy0 := (M.t0 y).2
    have gt0 : (tab cap M.t0N)[y.1]'(by simp; wr_omega) = (M.t0 y).1 := by simp [Map.t0N_val]
    have gt1 : (tab cap M.t1N)[(M.t0 y).1]'(by simp; wr_omega) = (M.faceStep^[i + 1] x).1 := by
      simp only [surf_getElem_tab, Map.t1N_val, Function.iterate_succ_apply', hy]; rfl
    have hmk := surfMarkUpTo_step hM x (i := i) (by wr_omega) cap
    have hwl := surfWalkUpTo_step M x i cap
    sep_step
    obtain rfl : z = (M.t0 y).1 := hz.trans gt0
    sep_run
  · sep_run

/-! ## Ranking the flags off the boundary cycle face -/

/-- Count, for each `z ≤ n`, the flags below `z` whose mark is `0`. -/
wram_def pcRank (mk, n, rk) {
  cnt := 0
  for z in 0 .. n {
    mem[rk + z] := cnt
    v := mem[mk + z]
    if v == 0 {
      cnt := cnt + 1
    }
  }
  mem[rk + n] := cnt
  return cnt
}

/-- `pcRank` writes at `rk` the number of `u < z` with `mk[u] = 0`, for each `z ≤ n`
(`surfCount`), and returns the number for `z = n`. -/
def pcRankSpec (w : ℕ) : Spec ((ℕ → ℕ) × ℕ × ℕ) where
  pre := fun (g, cap, n) args => ⨆ (mk : ℕ) (rk : ℕ),
    ⌜args = [mk, n, rk] ∧ n ≤ cap ∧ cap + 1 < 2 ^ w⌝ *
    Assn.list mk (tab cap g) * Assn.free rk (cap + 1)
  post := fun (g, cap, n) args v => ⨆ (mk : ℕ) (rk : ℕ),
    ⌜args = [mk, n, rk] ∧ v = surfCount (fun u => g u == 0) n⌝ *
    Assn.list mk (tab cap g) *
    Assn.list rk (tab (cap + 1) fun z => if z ≤ n then surfCount (fun u => g u == 0) z else 0)

theorem pcRank_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some pcRank) :
    Meets w p f ((pcRankSpec w).withCost fun x _ => 40 * x.2.2 + 30) := by
  sep_enter ⟨g, cap, n⟩ with hn hw
  wr_set c := surfCount (fun u => g u == 0) with hc
  have hcle : ∀ z, c z ≤ z := by
    intro z
    induction z with
    | zero => exact le_rfl
    | succ z ih => rw [hc, surfCount_succ]; rw [← hc]; split_ifs <;> wr_omega
  sep_apply (show Assn.free rk (cap + 1) = Assn.list rk (tab (cap + 1) fun z =>
      if z < 0 then c z else 0) by
    simp only [Assn.free, surf_replicate_eq_tab]
    congr 1)
  sep_step
  sep_for (fun z (st : ℕ) => ⟨[mk, n, rk, c z, z, st], z ≤ n, 30 * (n - z) + 10,
    [Assn.list mk (tab cap g), Assn.list rk (tab (cap + 1) fun u => if u < z then c u else 0)]⟩)
    with v0
  · have hz1 := hcle (z + 1)
    have hset : (tab (cap + 1) fun u => if u < z then c u else 0).set z (c z) =
        tab (cap + 1) fun u => if u < z + 1 then c u else 0 := by
      rw [surf_tab_set]
      refine surf_tab_congr fun u _ => ?_
      rw [Function.update_apply]
      by_cases h : u = z
      · subst h; simp
      · rw [ite_eq_right h]
        by_cases h' : u < z
        · rw [ite_eq_left h', ite_eq_left (by wr_omega)]
        · rw [ite_eq_right h', ite_eq_right (by wr_omega)]
    sep_step
    sep_step
    sep_step
    sep_step
    all_goals sep_run
    all_goals first
      | (have := hcle z; wr_omega)
      | (rw [hc, surfCount_succ, ite_eq_left (by rw [hv] at hcond; simpa using hcond)])
      | (rw [hc, surfCount_succ, ite_eq_right (by rw [hv] at hcond; simpa using hcond)]; rfl)
  · sep_run
    rw [surf_tab_set]
    refine surf_tab_congr fun u _ => ?_
    rw [Function.update_apply]
    by_cases h : u = n
    · subst h
      simp [hc]
    · rw [ite_eq_right h]
      by_cases h' : u < n
      · rw [ite_eq_left h', ite_eq_left (by wr_omega)]
      · rw [ite_eq_right h', ite_eq_right (by wr_omega)]

/-! ## Loading a map into tables -/

/-- A label word as the child map has it: unchanged for `mode = 0`, and moved into `G` along
`vE` (`Rendition.relabel`) otherwise. -/
def surfLab (mode : ℕ) (vE : List ℕ) (c : ℕ) : ℕ :=
  if mode = 0 then c else if c = 0 then 0 else vE.getD (c - 1) 0 + 1

/-- Copy `n` words into a table, through `surfLab mode`. -/
wram_def pcLoad (src, n, mode, vt, vlen, dst) {
  for i in 0 .. n {
    c := mem[src + i]
    if mode == 0 {
      mem[dst + i] := c
    } else {
      if c == 0 {
        mem[dst + i] := 0
      } else {
        u := c - 1
        if u < vlen {
          e := mem[vt + u]
          mem[dst + i] := e + 1
        } else {
          mem[dst + i] := 1
        }
      }
    }
  }
  return 0
}

/-- `pcLoad` writes the `n` words of `W` from position `off` on into a table of size `cap`,
through `surfLab mode vE`. -/
def pcLoadSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (W, off, n, cap, mode, vE) args => ⨆ (base : ℕ) (vt : ℕ) (dst : ℕ),
    ⌜args = [base + off, n, mode, vt, vE.length, dst] ∧ off + n ≤ W.length ∧ n ≤ cap ∧
      (∀ x ∈ vE, x + 1 < 2 ^ w) ∧ dst + cap < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list base W * Assn.list vt vE * Assn.free dst cap
  post := fun (W, off, n, cap, mode, vE) args v => ⨆ (base : ℕ) (vt : ℕ) (dst : ℕ),
    ⌜args = [base + off, n, mode, vt, vE.length, dst] ∧ v = 0⌝ *
    Assn.list base W * Assn.list vt vE *
    Assn.list dst (tab cap fun i => if i < n then surfLab mode vE (W.getD (off + i) 0) else 0)

theorem pcLoad_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some pcLoad) :
    Meets w p f ((pcLoadSpec w).withCost fun x _ => 60 * x.2.2.1 + 20) := by
  sep_enter ⟨W, off, n, cap, mode, vE⟩ with hoff hn hvE hdw hw1
  sep_apply (show Assn.free dst cap = Assn.list dst (tab cap fun i =>
      if i < 0 then surfLab mode vE (W.getD (off + i) 0) else 0) by
    simp only [Assn.free, surf_replicate_eq_tab]
    congr 1)
  sep_for (fun i (st : ℕ × ℕ × ℕ) => ⟨[base + off, n, mode, vt, vE.length, dst, i, st.1, st.2.1,
      st.2.2], i ≤ n, 50 * (n - i) + 2,
    [Assn.list base W, Assn.list vt vE, Assn.list dst (tab cap fun j =>
      if j < i then surfLab mode vE (W.getD (off + j) 0) else 0)]⟩) with ⟨c0, u0, e0⟩
  · have hset : ∀ v, v = surfLab mode vE (W.getD (off + i) 0) →
        (tab cap fun j => if j < i then surfLab mode vE (W.getD (off + j) 0) else 0).set i v =
        tab cap fun j => if j < i + 1 then surfLab mode vE (W.getD (off + j) 0) else 0 := by
      intro v hv
      rw [surf_tab_set]
      refine surf_tab_congr fun j _ => ?_
      rw [Function.update_apply]
      by_cases h : j = i
      · subst h; simp [hv]
      · rw [ite_eq_right h]
        by_cases h' : j < i
        · rw [ite_eq_left h', ite_eq_left (by wr_omega)]
        · rw [ite_eq_right h', ite_eq_right (by wr_omega)]
    have hW : W[off + i]'(by wr_omega) = W.getD (off + i) 0 := (List.getD_eq_getElem _ _ _).symm
    sep_run
    all_goals first
      | (rw [he]; exact hvE _ (List.getElem_mem _))
      | (apply hset; rw [← hW, ← hc]; simp [surfLab, hcond]; done)
      | (apply hset; rw [← hW, ← hc]; simp [surfLab, hcond, hcond_1]; done)
      | (apply hset; rw [← hW, ← hc]
         simp [surfLab, hcond, hcond_1, he, List.getElem?_eq_getElem hcond_2]; done)
      | (apply hset; rw [← hW, ← hc]
         simp [surfLab, hcond, hcond_1, List.getElem?_eq_none (show vE.length ≤ c - 1 by wr_omega)]
         done)
  · sep_run

/-! ## One map, ready to paste -/

/-- `surfMarkUpTo` for a face given by the number `x` of one of its flags. -/
noncomputable def surfMarkAt (M : Map) (x i z : ℕ) : ℕ :=
  if h : x < M.F then surfMarkUpTo M ⟨x, h⟩ i z else 0

/-- `surfWalkUpTo` for a face given by the number `x` of one of its flags. -/
def surfWalkAt (M : Map) (x i c : ℕ) : ℕ :=
  if h : x < M.F then surfWalkUpTo M ⟨x, h⟩ i c else 0

theorem surf_load_tab {W vE : List ℕ} {cap F off mode : ℕ} {g : ℕ → ℕ}
    (hg : ∀ i < F, surfLab mode vE (W.getD (off + i) 0) = g i) (hg0 : ∀ i, F ≤ i → g i = 0) :
    (tab cap fun i => if i < F then surfLab mode vE (W.getD (off + i) 0) else 0) = tab cap g :=
  surf_tab_congr fun i _ => by
    by_cases h : i < F
    · rw [ite_eq_left h, hg i h]
    · rw [ite_eq_right h, hg0 i (by wr_omega)]

theorem NodeMap.IsRimCorners.length_eq {M : NodeMap} {f₀ : Fin M.F} {ω cs : List ℕ}
    (h : M.IsRimCorners f₀ ω cs) : cs.length = ω.length := by
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := h
  simp

/-- The words of the map of `M` at the start of `W`, with the labels through `surfLab mode vE`. -/
def SurfMapWords (M : NodeMap) (W vE : List ℕ) (mode : ℕ) : Prop :=
  W.getD 0 0 = M.F ∧ 1 + 4 * M.F ≤ W.length ∧ ∀ i < M.F,
    W.getD (1 + i) 0 = M.t0N i ∧ W.getD (1 + M.F + i) 0 = M.t1N i ∧
    W.getD (1 + M.F + M.F + i) 0 = M.t2N i ∧
    surfLab mode vE (W.getD (1 + M.F + M.F + M.F + i) 0) = M.labN i

/-- Prepare one map for the paste: load it, find the corners, draw the boundary cycle, mark the
boundary cycle face and rank the other flags. -/
wram_def pcPrep (load corners rimfold mark rank : ℕ)
    (src, mode, vt, vlen, f0, dict, dsz, m, a, wk, cs, mk, wl, rk) {
  n := mem[src]
  cap := n + 4 * m
  r := load(src + 1, n, 0, vt, vlen, a)
  r := load(src + 1 + n, n, 0, vt, vlen, a + cap)
  r := load(src + 1 + n + n, n, 0, vt, vlen, a + cap + cap)
  r := load(src + 1 + n + n + n, n, mode, vt, vlen, a + cap + cap + cap)
  r := corners(a, a + cap, a + cap + cap + cap, f0, n, dict, dsz, m, wk, cs)
  fc := rimfold(a, a + cap, a + cap + cap, a + cap + cap + cap, n, cs, m)
  r := mark(a, a + cap, n + 2, m, mk, wl)
  r := rank(mk, fc, rk)
  return r
}

/-- `pcPrep` loads the map `M` from the words `W`, finds corners `csL` of the face of `f0` at
which the terminals `ω` appear, draws the boundary cycle (`NodeMap.rimFold`), marks the boundary
cycle face (the face of the flag `M.F + 2`) and ranks the flags off it. It returns the number of
these flags. -/
def pcPrepSpec (w : ℕ) :
    Spec ((M : NodeMap) × List ℕ × List ℕ × ℕ × Fin M.F × List ℕ × ℕ) where
  pre := fun ⟨M, W, vE, mode, f0, ω, dsz⟩ args => ⨆ (src : ℕ) (vt : ℕ) (dict : ℕ) (a : ℕ)
      (wk : ℕ) (cs : ℕ) (mk : ℕ) (wl : ℕ) (rk : ℕ),
    ⌜args = [src, mode, vt, vE.length, f0.1, dict, dsz, ω.length, a, wk, cs, mk, wl, rk] ∧
      SurfMapWords M W vE mode ∧ M.IsValid ∧ 4 ≤ ω.length ∧ ω.Nodup ∧ (∀ v ∈ ω, v + 2 ≤ dsz) ∧
      M.AppearsAround f0 ω ∧ (∀ x ∈ vE, x + 1 < 2 ^ w) ∧
      a + 4 * (M.F + 4 * ω.length) < 2 ^ w ∧ wk + 4 * ω.length + 8 * M.F < 2 ^ w ∧
      cs + ω.length < 2 ^ w ∧ mk + (M.F + 4 * ω.length) < 2 ^ w ∧
      wl + (M.F + 4 * ω.length) < 2 ^ w ∧ rk + (M.F + 4 * ω.length) + 1 < 2 ^ w ∧
      M.F + 4 * ω.length + 4 < 2 ^ w⌝ *
    Assn.list src W * Assn.list vt vE * Assn.list dict (tab dsz (surfDictKey ω)) *
    Assn.free a (4 * (M.F + 4 * ω.length)) * Assn.free wk (4 * ω.length + 8 * M.F) *
    Assn.free cs ω.length * Assn.free mk (M.F + 4 * ω.length) *
    Assn.free wl (M.F + 4 * ω.length) * Assn.free rk (M.F + 4 * ω.length + 1)
  post := fun ⟨M, W, vE, mode, f0, ω, dsz⟩ args v => ⨆ (src : ℕ) (vt : ℕ) (dict : ℕ) (a : ℕ)
      (wk : ℕ) (cs : ℕ) (mk : ℕ) (wl : ℕ) (rk : ℕ) (csL : List ℕ),
    ⌜args = [src, mode, vt, vE.length, f0.1, dict, dsz, ω.length, a, wk, cs, mk, wl, rk] ∧
      M.IsRimCorners f0 ω csL ∧ (M.rimFold csL).F = M.F + 4 * ω.length ∧
      v = surfCount (fun u => surfMarkAt (M.rimFold csL).toMap (M.F + 2) ω.length u == 0)
        (M.F + 4 * ω.length)⌝ *
    Assn.list src W * Assn.list vt vE * Assn.list dict (tab dsz (surfDictKey ω)) *
    Assn.list a (tab (M.F + 4 * ω.length) (M.rimFold csL).t0N) *
    Assn.list (a + (M.F + 4 * ω.length)) (tab (M.F + 4 * ω.length) (M.rimFold csL).t1N) *
    Assn.list (a + (M.F + 4 * ω.length) + (M.F + 4 * ω.length))
      (tab (M.F + 4 * ω.length) (M.rimFold csL).t2N) *
    Assn.list (a + (M.F + 4 * ω.length) + (M.F + 4 * ω.length) + (M.F + 4 * ω.length))
      (tab (M.F + 4 * ω.length) (M.rimFold csL).labN) *
    Assn.block wk (4 * ω.length + 8 * M.F) * Assn.list cs csL *
    Assn.list mk (tab (M.F + 4 * ω.length) (surfMarkAt (M.rimFold csL).toMap (M.F + 2) ω.length)) *
    Assn.list wl (tab (M.F + 4 * ω.length) (surfWalkAt (M.rimFold csL).toMap (M.F + 2) ω.length)) *
    Assn.list rk (tab (M.F + 4 * ω.length + 1) fun z => if z ≤ M.F + 4 * ω.length then
      surfCount (fun u => surfMarkAt (M.rimFold csL).toMap (M.F + 2) ω.length u == 0) z else 0)

/-- The cost of `pcPrep` on a map with `F` flags and `m` terminals. -/
def pcPrepCost (F m : ℕ) : ℕ := 2000 * F + 2000 * m + 2000

set_option maxHeartbeats 2000000 in
theorem pcPrep_meets {w : ℕ} {p : Program} {f load corners rimfold mark rank : ℕ}
    (hp : p.procs[f]? = some (pcPrep load corners rimfold mark rank))
    (hload : Meets w p load ((pcLoadSpec w).withCost fun x _ => 60 * x.2.2.1 + 20))
    (hcorners : Meets w p corners ((pcCornersSpec w).withCost fun x _ =>
      pcCornersCost x.2.2.2.1.length x.1.F))
    (hrim : Meets w p rimfold ((pcRimFoldSpec w).withCost fun x _ => 260 * x.2.2.length + 20))
    (hmark : Meets w p mark ((pcMarkSpec w).withCost fun x _ => 60 * x.1.faceLength x.2.2 + 20))
    (hrank : Meets w p rank ((pcRankSpec w).withCost fun x _ => 40 * x.2.2 + 30)) :
    Meets w p f ((pcPrepSpec w).withCost fun x _ => pcPrepCost x.1.F x.2.2.2.2.2.1.length) := by
  sep_enter ⟨M, W, vE, mode, f0, ω, dsz⟩ with hWM hMv h4 hnd hsz happ hvE haw hwkw hcsw hmkw
    hwlw hrkw hcapw
  obtain ⟨hW0, hWlen, hW⟩ := hWM
  wr_set K := M.F + 4 * ω.length with hK
  sep_step
  have hn : W[0]'(by wr_omega) = M.F := by rw [← hW0, List.getD_eq_getElem]
  sep_apply (show Assn.free a (4 * K) = Assn.free a K * Assn.free (a + K) K *
      Assn.free (a + K + K) K * Assn.free (a + K + K + K) K by
    rw [show 4 * K = K + (K + (K + K)) by wr_omega, Assn.free_add' a K,
      Assn.free_add' (a + K) K, Assn.free_add' (a + K + K) K]
    simp only [mul_assoc])
  simp only [hn]
  sep_step
  obtain rfl : cap = K := by rw [hcap, hK]
  sep_step from ⟨W, 1, M.F, K, 0, vE⟩
  obtain rfl : src = base := by wr_omega
  sep_step from ⟨W, 1 + M.F, M.F, K, 0, vE⟩
  obtain rfl : src = base := by wr_omega
  sep_step from ⟨W, 1 + M.F + M.F, M.F, K, 0, vE⟩
  obtain rfl : src = base := by wr_omega
  sep_step from ⟨W, 1 + M.F + M.F + M.F, M.F, K, mode, vE⟩
  obtain rfl : src = base := by wr_omega
  sep_apply (show Assn.list a (tab K fun i => if i < M.F then surfLab 0 vE (W.getD (1 + i) 0)
      else 0) = Assn.list a (tab K M.t0N) by
    rw [surf_load_tab (fun i hi => by rw [surfLab, ite_eq_left rfl]; exact (hW i hi).1)
      fun i hi => surf_t0N_of_le _ hi])
  sep_apply (show Assn.list (a + K) (tab K fun i => if i < M.F then
      surfLab 0 vE (W.getD (1 + M.F + i) 0) else 0) = Assn.list (a + K) (tab K M.t1N) by
    rw [surf_load_tab (fun i hi => by rw [surfLab, ite_eq_left rfl]; exact (hW i hi).2.1)
      fun i hi => surf_t1N_of_le _ hi])
  sep_apply (show Assn.list (a + K + K) (tab K fun i => if i < M.F then
      surfLab 0 vE (W.getD (1 + M.F + M.F + i) 0) else 0) = Assn.list (a + K + K) (tab K M.t2N) by
    rw [surf_load_tab (fun i hi => by rw [surfLab, ite_eq_left rfl]; exact (hW i hi).2.2.1)
      fun i hi => surf_t2N_of_le _ hi])
  sep_apply (show Assn.list (a + K + K + K) (tab K fun i => if i < M.F then
      surfLab mode vE (W.getD (1 + M.F + M.F + M.F + i) 0) else 0) =
      Assn.list (a + K + K + K) (tab K M.labN) by
    rw [surf_load_tab (fun i hi => (hW i hi).2.2.2) fun i hi => surf_labN_of_le _ hi])
  have hMc : M.IsClosed := hMv.1
  sep_step from ⟨M, K, f0, ω, dsz⟩
  have hrc := h_5
  have hcsl := hrc.length_eq
  obtain ⟨f₂, idx, hsf, hidx0, hmono, hlt, hlab, hcs⟩ := id hrc
  obtain ⟨hNF, emb, f', -, hf', hNv, -, -, -, -, -, -, hLf', -, -⟩ :=
    NodeMap.rimFold_spec hMv h4 hnd hsf (hidx0 _) hmono hlt hlab hcs
  have hx : M.F + 2 < (M.rimFold csL).F := by wr_omega
  have hf'x : f' = ⟨M.F + 2, hx⟩ := Fin.ext hf'
  rw [hf'x] at hLf'
  have hmkfun : surfMarkAt (M.rimFold csL).toMap (M.F + 2) ω.length =
      surfMarkUpTo (M.rimFold csL).toMap ⟨M.F + 2, hx⟩
        ((M.rimFold csL).faceLength ⟨M.F + 2, hx⟩) := by
    funext z
    rw [surfMarkAt, dite_eq_left hx, hLf']
  have hwlfun : surfWalkAt (M.rimFold csL).toMap (M.F + 2) ω.length =
      surfWalkUpTo (M.rimFold csL).toMap ⟨M.F + 2, hx⟩
        ((M.rimFold csL).faceLength ⟨M.F + 2, hx⟩) := by
    funext z
    rw [surfWalkAt, dite_eq_left hx, hLf']
  sep_step from (M, K, csL)
  have hNc : (M.rimFold csL).IsClosed := hNv.1
  sep_step from ⟨(M.rimFold csL).toMap, K, ⟨M.F + 2, hx⟩⟩
  obtain rfl : fc = K := by rw [hfc, hNF]
  sep_step from (surfMarkUpTo (M.rimFold csL).toMap ⟨M.F + 2, hx⟩
    ((M.rimFold csL).faceLength ⟨M.F + 2, hx⟩), K, K)
  sep_run
  all_goals first
    | (rw [hmkfun]; done)
    | (rw [hwlfun]; done)
    | (rw [hmkfun]; assumption)
    | (simp only [pcPrepCost, pcCornersCost]; push_cast; wr_omega)

end MinorDecomp
