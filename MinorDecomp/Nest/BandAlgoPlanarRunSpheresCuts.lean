/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresCutStep
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The Cuts and Joins of One Opening (`lpRunSpheresCuts`)

`lpRunSpheresCuts` runs `lpRunSpheresCutStep` for every gap radial path `k` of opening `o`. After
step `k` the first `k + 1` words of the tables of cuts and joins hold their final values and the
other words are still `0`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- The data of the cuts of one opening: the input, the opening and the three masks. -/
structure LpRunCutsIn where
  I : Lemma107PlanarInput
  o : ℕ
  portsM : List ℕ
  dM : List ℕ
  nodeM : List ℕ

namespace LpRunCutsIn

variable (y : LpRunCutsIn)

/-- The number of gap radial paths of the opening, as the length of its part of the input. -/
noncomputable def nG : ℕ := (y.I.parts.getD (5 + y.o) []).length

/-- The data of step `k`. -/
def step (k : ℕ) (cuts joins : List ℕ) : LpRunCutIn :=
  ⟨y.I, y.o, k, y.portsM, y.dM, y.nodeM, cuts, joins⟩

/-- The cut of gap radial path `k`. -/
noncomputable def cutAt (k : ℕ) : ℕ := (y.step k [] []).cut

/-- The join of gap radial path `k`. -/
noncomputable def joinAt (k : ℕ) : ℕ := (y.step k [] []).join

/-- The length of gap radial path `k`. -/
noncomputable def lenAt (k : ℕ) : ℕ := (y.step k [] []).ray.verts.length

/-- The facts that the cuts of one opening need. -/
structure Ok : Prop where
  ho : y.o < 2
  hg : ∀ k < y.nG, (y.step k [] []).gIdx < y.I.K
  hV : ∀ k < y.nG, ∀ v ∈ (y.step k [] []).ray.verts,
    v < y.portsM.length ∧ v < y.dM.length ∧ v < y.nodeM.length

end LpRunCutsIn

/-- Store the cuts and the joins of all gap radial paths of opening `o`. -/
wram_def lpRunSpheresCuts (stepP : ℕ) (pIn, s, o, nG, pPM, pDM, pNM, pCut, pJoin) {
  for k in 0 .. nG {
    r := stepP(pIn, s, o, k, pPM, pDM, pNM, pCut, pJoin)
  }
  return 0
}

/-- Spec of `lpRunSpheresCuts`. -/
noncomputable def lpRunSpheresCutsSpec (w : ℕ) : Spec LpRunCutsIn where
  pre := fun y args =>
    ⨆ (pIn : ℕ) (pPM : ℕ) (pDM : ℕ) (pNM : ℕ) (pCut : ℕ) (pJoin : ℕ),
      ⌜args = [pIn, y.I.s, y.o, y.nG, pPM, pDM, pNM, pCut, pJoin] ∧ y.Ok ∧
        pIn + y.I.enc.length < 2 ^ w ∧ pPM + y.portsM.length < 2 ^ w ∧
        pDM + y.dM.length < 2 ^ w ∧ pNM + y.nodeM.length < 2 ^ w ∧
        pCut + y.nG < 2 ^ w ∧ pJoin + y.nG < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pIn y.I.enc * Assn.list pPM y.portsM * Assn.list pDM y.dM *
      Assn.list pNM y.nodeM * Assn.free pCut y.nG * Assn.free pJoin y.nG
  post := fun y args ret =>
    ⨆ (pIn : ℕ) (pPM : ℕ) (pDM : ℕ) (pNM : ℕ) (pCut : ℕ) (pJoin : ℕ),
      ⌜args = [pIn, y.I.s, y.o, y.nG, pPM, pDM, pNM, pCut, pJoin] ∧ ret = 0⌝ *
      Assn.list pIn y.I.enc * Assn.list pPM y.portsM * Assn.list pDM y.dM *
      Assn.list pNM y.nodeM * Assn.list pCut ((List.range y.nG).map y.cutAt) *
      Assn.list pJoin ((List.range y.nG).map y.joinAt)

/-- Time of `lpRunSpheresCuts`. -/
noncomputable def lpRunSpheresCutsCost (y : LpRunCutsIn) : ℕ :=
  ((List.range y.nG).map fun k => 160 * y.lenAt k + 275).sum + 30

end

/-- The time of the steps from `j` on. -/
private noncomputable def lpRunCutsRem (y : LpRunCutsIn) (j : ℕ) : ℕ :=
  ((List.range' j (y.nG - j)).map fun k => 160 * y.lenAt k + 265).sum

private theorem lpRunCutsRem_step (y : LpRunCutsIn) {j : ℕ} (hj : j < y.nG) :
    lpRunCutsRem y j = 160 * y.lenAt j + 265 + lpRunCutsRem y (j + 1) := by
  unfold lpRunCutsRem
  rw [show y.nG - j = (y.nG - (j + 1)) + 1 by wr_omega, List.range'_succ]
  simp

private theorem lpRunCutsRem_zero (y : LpRunCutsIn) :
    lpRunCutsRem y 0 = ((List.range y.nG).map fun k => 160 * y.lenAt k + 265).sum := by
  unfold lpRunCutsRem
  rw [Nat.sub_zero, List.range_eq_range']

/-- Step `j` of the table: the first `j` values, then zeros. -/
private theorem lpRunCuts_set (f : ℕ → ℕ) {j N : ℕ} (hj : j < N) :
    ((List.range j).map f ++ List.replicate (N - j) 0).set j (f j) =
      (List.range (j + 1)).map f ++ List.replicate (N - (j + 1)) 0 := by
  rw [show N - j = (N - (j + 1)) + 1 by wr_omega, List.replicate_succ,
    List.set_append_right _ _ (by simp), List.length_map, List.length_range, Nat.sub_self,
    List.set_cons_zero, List.range_succ, List.map_append, List.map_singleton, List.append_assoc,
    List.singleton_append]

private theorem lpRunCuts_len (f : ℕ → ℕ) (j N : ℕ) (hj : j ≤ N) :
    ((List.range j).map f ++ List.replicate (N - j) 0).length = N := by
  simp only [List.length_append, List.length_map, List.length_range, List.length_replicate]
  wr_omega

set_option maxHeartbeats 1000000 in
public theorem lpRunSpheresCuts_meets {w : ℕ} {p : Program} {fn stepP : ℕ}
    (hp : p.procs[fn]? = some (lpRunSpheresCuts stepP))
    (hst : Meets w p stepP ((lpRunSpheresCutStepSpec w).withCost fun x _ =>
      lpRunSpheresCutStepCost x.ray.verts.length)) :
    Meets w p fn ((lpRunSpheresCutsSpec w).withCost fun y _ => lpRunSpheresCutsCost y) := by
  sep_enter y with hok hpI hpP hpD hpN hpC hpJ hw
  obtain ⟨ho, hg, hV⟩ := hok
  dsimp only [lpRunSpheresCutsCost, lpRunSpheresCutStepCost] at *
  have hsum : ((List.range y.nG).map fun k => 160 * y.lenAt k + 275).sum =
      lpRunCutsRem y 0 + 10 * y.nG := by
    rw [lpRunCutsRem_zero]
    induction y.nG with
    | zero => simp
    | succ n ih => simp only [List.range_succ, List.map_append, List.sum_append, ih]; simp; ring
  rw [hsum]
  sep_apply (show Assn.free pCut y.nG = Assn.list pCut
    ((List.range 0).map y.cutAt ++ List.replicate (y.nG - 0) 0) by simp [Assn.free])
  sep_apply (show Assn.free pJoin y.nG = Assn.list pJoin
    ((List.range 0).map y.joinAt ++ List.replicate (y.nG - 0) 0) by simp [Assn.free])
  sep_for (fun k (st : ℕ) =>
    ⟨[pIn, y.I.s, y.o, y.nG, pPM, pDM, pNM, pCut, pJoin, k, st],
     k ≤ y.nG, lpRunCutsRem y k + 20,
     [Assn.list pIn y.I.enc, Assn.list pPM y.portsM, Assn.list pDM y.dM, Assn.list pNM y.nodeM,
      Assn.list pCut ((List.range k).map y.cutAt ++ List.replicate (y.nG - k) 0),
      Assn.list pJoin ((List.range k).map y.joinAt ++ List.replicate (y.nG - k) 0)]⟩) with z0
  · have hk : k < y.nG := by wr_omega
    have hrem := lpRunCutsRem_step y hk
    have hcl := lpRunCuts_len y.cutAt k y.nG (by wr_omega)
    have hjl := lpRunCuts_len y.joinAt k y.nG (by wr_omega)
    have hgi := hg k hk
    have hVi := hV k hk
    have hoki : LpRunCutIn.Ok ⟨y.I, y.o, k, y.portsM, y.dM, y.nodeM,
        (List.range k).map y.cutAt ++ List.replicate (y.nG - k) 0,
        (List.range k).map y.joinAt ++ List.replicate (y.nG - k) 0⟩ :=
      ⟨ho, hk, hgi, hVi, by dsimp only; wr_omega, by dsimp only; wr_omega⟩
    have hlen : LpRunCutIn.ray ⟨y.I, y.o, k, y.portsM, y.dM, y.nodeM,
        (List.range k).map y.cutAt ++ List.replicate (y.nG - k) 0,
        (List.range k).map y.joinAt ++ List.replicate (y.nG - k) 0⟩ = (y.step k [] []).ray := rfl
    sep_step from (⟨y.I, y.o, k, y.portsM, y.dM, y.nodeM,
      (List.range k).map y.cutAt ++ List.replicate (y.nG - k) 0,
      (List.range k).map y.joinAt ++ List.replicate (y.nG - k) 0⟩ : LpRunCutIn)
    all_goals first
      | (rw [← lpRunCuts_set y.cutAt hk]; rfl)
      | (rw [← lpRunCuts_set y.joinAt hk]; rfl)
      | (rw [hlen]; simp only [LpRunCutsIn.lenAt] at hrem; wr_omega)
  · sep_run

end MinorDecomp
