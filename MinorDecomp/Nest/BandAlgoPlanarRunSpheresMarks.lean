/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresFetch
public import MinorDecomp.Nest.BandAlgoLayersMain
public import MinorDecomp.Nest.BandAlgoGlueRefineFilter
public import MinorDecomp.Nest.L107ChildPeelLabN
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The Three Masks of One Opening (`lpRunSpheresMarks`)

The cuts and joins of opening `o` read three vertex masks: the terminals of the opening, the
vertices of the top cycle `D o (3n + 1)`, and the nodes of the opening sphere. `lpRunSpheresMarks`
writes the first two with `layerMarkSlice` on free (zero) words, which gives `markListMask`
(`lcSetFold_markListMask`), and the third with `lcNodeMask`, which gives the same mask of the list
of nodes (`lcNodeMaskDet_eq_markListMask`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- The data of the three masks: the terminals, the vertex lists of the cycles, the top level, the
sphere map and the number of vertices. -/
structure LpRunMarksIn where
  ports : List ℕ
  Dv : List (List ℕ)
  top : ℕ
  M : NodeMap
  n : ℕ

/-- Write the three masks of one opening. -/
wram_def lpRunSpheresMarks (markP nodeP : ℕ)
    (pPorts, nPorts, pDVF, pDVO, top, pLb, F, n, pPM, pDM, pNM) {
  r := markP(pPorts, 0, nPorts, pPM, n)
  st := mem[pDVO + top]
  en := mem[pDVO + top + 1]
  r := markP(pDVF, st, en - st, pDM, n)
  r := nodeP(pLb, F, n, pNM)
  return 0
}

/-- Spec of `lpRunSpheresMarks`. -/
def lpRunSpheresMarksSpec (w : ℕ) : Spec LpRunMarksIn where
  pre := fun x args =>
    ⨆ (pPorts : ℕ) (pDVF : ℕ) (pDVO : ℕ) (pLb : ℕ) (pPM : ℕ) (pDM : ℕ) (pNM : ℕ),
      ⌜args = [pPorts, x.ports.length, pDVF, pDVO, x.top, pLb, x.M.F, x.n, pPM, pDM, pNM] ∧
        x.top < x.Dv.length ∧ pPorts + x.ports.length < 2 ^ w ∧
        pDVF + x.Dv.flatten.length < 2 ^ w ∧ pDVO + x.Dv.length + 1 < 2 ^ w ∧
        pLb + x.M.F < 2 ^ w ∧ pPM + x.n < 2 ^ w ∧ pDM + x.n < 2 ^ w ∧ pNM + x.n < 2 ^ w ∧
        2 < 2 ^ w⌝ *
      Assn.list pPorts x.ports * Assn.list pDVF x.Dv.flatten *
      Assn.list pDVO (csrListOffs x.Dv) * Assn.list pLb (nodeMapLabEnc x.M) *
      Assn.free pPM x.n * Assn.free pDM x.n * Assn.free pNM x.n
  post := fun x args ret =>
    ⨆ (pPorts : ℕ) (pDVF : ℕ) (pDVO : ℕ) (pLb : ℕ) (pPM : ℕ) (pDM : ℕ) (pNM : ℕ),
      ⌜args = [pPorts, x.ports.length, pDVF, pDVO, x.top, pLb, x.M.F, x.n, pPM, pDM, pNM] ∧
        ret = 0⌝ *
      Assn.list pPorts x.ports * Assn.list pDVF x.Dv.flatten *
      Assn.list pDVO (csrListOffs x.Dv) * Assn.list pLb (nodeMapLabEnc x.M) *
      Assn.list pPM (markListMask x.n x.ports) *
      Assn.list pDM (markListMask x.n (x.Dv.getD x.top [])) *
      Assn.list pNM (markListMask x.n (lcNodeList x.M))

/-- Time of `lpRunSpheresMarks`. -/
def lpRunSpheresMarksCost (x : LpRunMarksIn) : ℕ :=
  55 * (x.ports.length + (x.Dv.getD x.top []).length) + 60 * x.M.F + 150

end

/-- Marking a list into zeros gives its mask. -/
private theorem lpRunMk_mark (n : ℕ) (xs : List ℕ) :
    xs.foldl (fun a v => if v < a.length then a.set v 1 else a) (List.replicate n 0) =
      markListMask n xs :=
  lcSetFold_markListMask n xs

set_option maxHeartbeats 1000000 in
public theorem lpRunSpheresMarks_meets {w : ℕ} {p : Program} {fn markP nodeP : ℕ}
    (hp : p.procs[fn]? = some (lpRunSpheresMarks markP nodeP))
    (hmk : Meets w p markP ((layerMarkSliceSpec w).withCost fun x _ => 55 * x.2.2.1 + 30))
    (hno : Meets w p nodeP ((lcNodeMaskSpec w).withCost fun x _ => lcNodeMaskCost x.1.F)) :
    Meets w p fn ((lpRunSpheresMarksSpec w).withCost fun x _ => lpRunSpheresMarksCost x) := by
  sep_enter x with htop hpP hpF hpO hpL hpM hpD hpN hw
  dsimp only [lpRunSpheresMarksCost, lcNodeMaskCost] at *
  have hoL : (csrListOffs x.Dv).length = x.Dv.length + 1 := by simp [csrListOffs]
  have hlt1 : x.top < (csrListOffs x.Dv).length := by wr_omega
  have hlt2 : x.top + 1 < (csrListOffs x.Dv).length := by wr_omega
  have hs : (csrListOffs x.Dv)[x.top]'hlt1 = (x.Dv.take x.top).flatten.length := by
    rw [← List.getD_eq_getElem _ 0 hlt1]
    exact lpCsr_offs_getD x.Dv (Nat.le_of_lt htop)
  have he : (csrListOffs x.Dv)[x.top + 1]'hlt2 =
      (x.Dv.take x.top).flatten.length + (x.Dv.getD x.top []).length := by
    rw [← List.getD_eq_getElem _ 0 hlt2, lpCsr_offs_getD x.Dv (Nat.succ_le_of_lt htop)]
    exact lpCsr_take_succ_length x.Dv htop
  have hle := lpCsr_take_succ_le x.Dv htop
  have hsl := lpCsr_flat_slice x.Dv htop
  have hlb : nodeMapLabEnc x.M = tab x.M.F x.M.labN := rfl
  sep_apply (show Assn.free pPM x.n = Assn.list pPM (List.replicate x.n 0) by simp [Assn.free])
  sep_apply (show Assn.free pDM x.n = Assn.list pDM (List.replicate x.n 0) by simp [Assn.free])
  sep_step from (x.ports, 0, x.ports.length, List.replicate x.n 0)
  rw [List.drop_zero, List.take_length, lpRunMk_mark]
  sep_step; (try subst st); rw [hs]
  sep_step; (try subst en); rw [he]
  sep_step from (x.Dv.flatten, (x.Dv.take x.top).flatten.length, (x.Dv.getD x.top []).length,
    List.replicate x.n 0)
  rw [hsl, lpRunMk_mark]
  sep_apply (show Assn.list pLb (nodeMapLabEnc x.M) = Assn.list pLb (tab x.M.F x.M.labN) from rfl)
  sep_step from (x.M, x.M.F, x.n)
  rw [lcNodeMaskDet_eq_markListMask]
  sep_apply (show Assn.list pLb (tab x.M.F x.M.labN) = Assn.list pLb (nodeMapLabEnc x.M) from rfl)
  sep_run

end MinorDecomp
