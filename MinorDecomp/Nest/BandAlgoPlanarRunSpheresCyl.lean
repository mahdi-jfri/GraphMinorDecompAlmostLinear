/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLayersCycleProcs
public import MinorDecomp.Nest.BandAlgoPlanarRunBase
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# A Part of the Input Cylinder (`lpRunSpheresCylPart`)

Stage (e) reads two kinds of data straight from the input words `I.enc`: the graph words
`G.encode` (part `1` of the cylinder) for the out masks, and the vertices of the gap radial paths
(part `9 + 2 s + k` of the cylinder for radial path `k`) for the cuts and joins. The input is
`encParts` of the parts of `I`, and its part `0` is the cylinder, which is again `encParts` of the
parts `cylParts`. So word `1` of the input is the start `9` of the cylinder, and the word `1 + j` of
the cylinder is the start of its part `j`. `lpRunSpheresCylPart` reads the two ends of part `j` and
copies the part out with `layerCopyOff`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- The parts of the cylinder of a planar input. -/
noncomputable def lpRunCylParts (I : Lemma107PlanarInput) : List (List ℕ) :=
  cylParts I.T I.hR I.arcChoice I.hN I.P

/-- Copy part `j` of the cylinder of the input at `pIn` to `pDst`; return its length. -/
wram_def lpRunSpheresCylPart (copyP : ℕ) (pIn, j, pDst) {
  pc := mem[pIn + 1]
  st := mem[pIn + pc + 1 + j]
  en := mem[pIn + pc + 2 + j]
  r := copyP(pIn, pc + st, pDst, 0, en - st)
  return en - st
}

/-- Spec of `lpRunSpheresCylPart`. -/
noncomputable def lpRunSpheresCylPartSpec (w : ℕ) : Spec (Lemma107PlanarInput × ℕ) where
  pre := fun (I, j) args =>
    ⨆ (pIn : ℕ) (pDst : ℕ),
      ⌜args = [pIn, j, pDst] ∧ j < (lpRunCylParts I).length ∧ pIn + I.enc.length < 2 ^ w ∧
        pDst + ((lpRunCylParts I).getD j []).length < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pIn I.enc * Assn.free pDst ((lpRunCylParts I).getD j []).length
  post := fun (I, j) args ret =>
    ⨆ (pIn : ℕ) (pDst : ℕ),
      ⌜args = [pIn, j, pDst] ∧ ret = ((lpRunCylParts I).getD j []).length⌝ *
      Assn.list pIn I.enc * Assn.list pDst ((lpRunCylParts I).getD j [])

/-- Time of `lpRunSpheresCylPart`. -/
def lpRunSpheresCylPartCost (len : ℕ) : ℕ := 45 * len + 70

end

/-- The parts of a planar input: seven of them, the cylinder first. -/
public theorem lpRunCyl_parts_length (I : Lemma107PlanarInput) : I.parts.length = 7 := by
  simp [Lemma107PlanarInput.parts, BandKind.openings]

public theorem lpRunCyl_parts_zero (I : Lemma107PlanarInput) :
    I.parts.getD 0 [] = encParts (lpRunCylParts I) := rfl

/-- The cylinder starts at word `9` of the input. -/
public theorem lpRunCyl_start (I : Lemma107PlanarInput) : partStart I.parts 0 = 9 := by
  simp [partStart, lpRunCyl_parts_length]

/-- Word `9 + a` of the input is word `a` of the cylinder. -/
public theorem lpRunCyl_getD (I : Lemma107PlanarInput) {a : ℕ}
    (ha : a < (encParts (lpRunCylParts I)).length) :
    I.enc.getD (9 + a) 0 = (encParts (lpRunCylParts I)).getD a 0 := by
  have h := encParts_getD_part I.parts (i := 0) (j := a) (by simp [lpRunCyl_parts_length])
    (by rw [lpRunCyl_parts_zero]; exact ha)
  rw [lpRunCyl_start, lpRunCyl_parts_zero] at h
  exact h

/-- The words `9 + p, …` of the input that hold part `j` of the cylinder. -/
public theorem lpRunCyl_slice (I : Lemma107PlanarInput) {j : ℕ}
    (hj : j < (lpRunCylParts I).length) :
    (I.enc.drop (9 + partStart (lpRunCylParts I) j)).take ((lpRunCylParts I).getD j []).length =
      (lpRunCylParts I).getD j [] := by
  have hle := partStart_add_le (lpRunCylParts I) hj
  have hlt : (encParts (lpRunCylParts I)).length + 9 ≤ I.enc.length := by
    have h := partStart_add_le I.parts (i := 0) (by simp [lpRunCyl_parts_length])
    rw [lpRunCyl_start, lpRunCyl_parts_zero] at h
    change 9 + _ ≤ (encParts I.parts).length at h
    change _ ≤ (encParts I.parts).length
    wr_omega
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop]
    wr_omega
  · intro i h1 h2
    rw [List.getElem_take, List.getElem_drop, ← List.getD_eq_getElem _ 0,
      ← List.getD_eq_getElem _ 0 h2, ← encParts_getD_part _ hj h2, Nat.add_assoc,
      lpRunCyl_getD I (by wr_omega)]

/-- The copy of part `j` of the cylinder into free words. -/
private theorem lpRunCyl_copy (I : Lemma107PlanarInput) {j : ℕ}
    (hj : j < (lpRunCylParts I).length) :
    (List.replicate ((lpRunCylParts I).getD j []).length 0).take 0 ++
      (I.enc.drop (9 + partStart (lpRunCylParts I) j)).take ((lpRunCylParts I).getD j []).length ++
      (List.replicate ((lpRunCylParts I).getD j []).length 0).drop
        (0 + ((lpRunCylParts I).getD j []).length) = (lpRunCylParts I).getD j [] := by
  rw [lpRunCyl_slice I hj]
  simp

set_option maxHeartbeats 1000000 in
public theorem lpRunSpheresCylPart_meets {w : ℕ} {p : Program} {fn copyP : ℕ}
    (hp : p.procs[fn]? = some (lpRunSpheresCylPart copyP))
    (hcp : Meets w p copyP ((layerCopyOffSpec w).withCost fun x _ => 45 * x.2.2.1 + 20)) :
    Meets w p fn ((lpRunSpheresCylPartSpec w).withCost fun x _ =>
      lpRunSpheresCylPartCost ((lpRunCylParts x.1).getD x.2 []).length) := by
  sep_enter ⟨I, j⟩ with hj hpI hpD hw
  dsimp only [lpRunSpheresCylPartCost]
  have hlen := encParts_length (lpRunCylParts I)
  have hle := partStart_add_le (lpRunCylParts I) hj
  have hsucc := partStart_succ (lpRunCylParts I) hj
  have hstart := encParts_getD_start (lpRunCylParts I) (i := j) (by wr_omega)
  have hend := encParts_getD_start (lpRunCylParts I) (i := j + 1) (by wr_omega)
  have hEL : (encParts (lpRunCylParts I)).length + 9 ≤ I.enc.length := by
    have h := partStart_add_le I.parts (i := 0) (by simp [lpRunCyl_parts_length])
    rw [lpRunCyl_start, lpRunCyl_parts_zero] at h
    change 9 + _ ≤ (encParts I.parts).length at h
    change _ ≤ (encParts I.parts).length
    wr_omega
  have h1 : I.enc.getD 1 0 = 9 := by
    have h := encParts_getD_start I.parts (i := 0) (by simp [lpRunCyl_parts_length])
    rw [lpRunCyl_start] at h
    exact h
  sep_step
  have hpc' : pc = 9 := by rw [hpc, ← List.getD_eq_getElem _ 0]; exact h1
  subst hpc'
  sep_step
  have hst' : st = partStart (lpRunCylParts I) j := by
    rw [hst, ← List.getD_eq_getElem _ 0, show j + 10 = 9 + (j + 1) by wr_omega,
      lpRunCyl_getD I (by wr_omega)]
    exact hstart
  subst hst'
  sep_step
  have hen' : en = partStart (lpRunCylParts I) (j + 1) := by
    rw [hen, ← List.getD_eq_getElem _ 0, show j + 11 = 9 + (j + 1 + 1) by wr_omega,
      lpRunCyl_getD I (by wr_omega)]
    exact hend
  subst hen'
  sep_apply (show Assn.free pDst ((lpRunCylParts I).getD j []).length = Assn.list pDst
    (List.replicate ((lpRunCylParts I).getD j []).length 0) from rfl)
  sep_step from (I.enc, 9 + partStart (lpRunCylParts I) j, ((lpRunCylParts I).getD j []).length,
    List.replicate ((lpRunCylParts I).getD j []).length 0, 0)
  rw [lpRunCyl_copy I hj]
  sep_run

end MinorDecomp
