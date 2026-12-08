/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresFacts
public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresCyl
public import MinorDecomp.Nest.BandAlgoPlanarRunMainSpecs
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) in the Form the Run Calls It (`lpRunSpheresHostMain`)

The run calls stage (e) with the arguments `p, n, c, r`, the input, its length, the four
descriptors and `hp`, with a free block of `planarPictureCost C_sh I + rem` words and the six
facts of `LpRunSpheresRunPre C_strip I st surfCh` (`BandAlgoPlanarRunSpheresFacts.lean`), and it
wants back the first word after the words it used: `lpRunMainSpheresHostSpec w C_sh C_strip`
(`BandAlgoPlanarRunMainSpecs.lean`; the run uses `C_strip = lpStripFactor`).

The wrapper `lpRunSpheresHostMain` reads the three numbers that stage (e) needs and the run does
not pass (the number of cycles and the sizes of the graph) from the cylinder words of the input,
calls stage (e), and returns what stage (e) returns: the first word after the words it used.
The words of the budget that stage (e) does not use are dropped.

`lpRunSpheresHostMain_meets_of` proves this for any budget `C_sh`, given the facts that stage (e)
needs and the size bounds as one pure hypothesis on `LpRunSpheresRunPre`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Stage (e) as the run calls it: read the number of cycles and the sizes of the graph from the
cylinder words of the input (the cylinder starts at word `9`), call stage (e), and return the
first word after the words stage (e) used. -/
wram_def lpRunSpheresHostMain (stageP : ℕ) (p, n, c, r, inPtr, inLen, pCD, pRD, pFD, pYD, hp) {
  b := mem[inPtr + 10]
  s := mem[inPtr + 9 + b]
  d := mem[inPtr + 11]
  gn := mem[inPtr + 9 + d]
  gm := mem[inPtr + 9 + d + 1]
  newHp := stageP(n, s, gn, gm, inPtr, pCD, pRD, pFD, pYD, hp)
  return newHp
}

end

/-- The words of the input that the wrapper reads: the start of part `0` of the cylinder (the
counts), the number of cycles, the start of part `1` (the graph) and the sizes of the graph. -/
public theorem lpRunMain_words (I : Lemma107PlanarInput) :
    I.enc.getD 10 0 = partStart (lpRunCylParts I) 0 ∧
      I.enc.getD (9 + partStart (lpRunCylParts I) 0) 0 = I.s ∧
      I.enc.getD 11 0 = partStart (lpRunCylParts I) 1 ∧
      I.enc.getD (9 + partStart (lpRunCylParts I) 1) 0 = I.S.graph.n ∧
      I.enc.getD (9 + (partStart (lpRunCylParts I) 1 + 1)) 0 = I.S.graph.m ∧
      9 + partStart (lpRunCylParts I) 0 < I.enc.length ∧
      9 + (partStart (lpRunCylParts I) 1 + 1) < I.enc.length ∧ 11 < I.enc.length := by
  have hL : 9 ≤ (lpRunCylParts I).length := by
    rw [lpRunCylParts, cylParts_length]
    wr_omega
  have hc0 : (lpRunCylParts I).getD 0 [] = [I.s, I.K, I.R.cells.length] :=
    cylParts_getD_counts I.T I.hR I.arcChoice I.hN I.P
  have hc1 : (lpRunCylParts I).getD 1 [] = I.S.graph.encode := lpRunOut_part1 I
  have hG : 2 ≤ I.S.graph.encode.length := by
    simp [Graph.encode, encPairs]
  have hle0 := partStart_add_le (lpRunCylParts I) (i := 0) (by wr_omega)
  have hle1 := partStart_add_le (lpRunCylParts I) (i := 1) (by wr_omega)
  rw [hc0] at hle0
  rw [hc1] at hle1
  simp only [List.length_cons, List.length_nil] at hle0
  have hlt : (encParts (lpRunCylParts I)).length + 9 ≤ I.enc.length := by
    have h := partStart_add_le I.parts (i := 0) (by simp [lpRunCyl_parts_length])
    rw [lpRunCyl_start, lpRunCyl_parts_zero] at h
    change 9 + _ ≤ (encParts I.parts).length at h
    change _ ≤ (encParts I.parts).length
    wr_omega
  have hEL := encParts_length (lpRunCylParts I)
  have hs0 := encParts_getD_start (lpRunCylParts I) (i := 0) (by wr_omega)
  have hs1 := encParts_getD_start (lpRunCylParts I) (i := 1) (by wr_omega)
  have hp00 := encParts_getD_part (lpRunCylParts I) (i := 0) (j := 0) (by wr_omega)
    (by rw [hc0]; simp)
  have hp10 := encParts_getD_part (lpRunCylParts I) (i := 1) (j := 0) (by wr_omega)
    (by rw [hc1]; wr_omega)
  have hp11 := encParts_getD_part (lpRunCylParts I) (i := 1) (j := 1) (by wr_omega)
    (by rw [hc1]; wr_omega)
  rw [hc0] at hp00
  rw [hc1] at hp10 hp11
  refine ⟨?_, ?_, ?_, ?_, ?_, by wr_omega, by wr_omega, by wr_omega⟩
  · show I.enc.getD (9 + 1) 0 = _
    rw [lpRunCyl_getD I (by wr_omega), hs0]
  · rw [lpRunCyl_getD I (by wr_omega), ← Nat.add_zero (partStart _ 0), hp00]
    rfl
  · show I.enc.getD (9 + 2) 0 = _
    rw [lpRunCyl_getD I (by wr_omega), hs1]
  · rw [lpRunCyl_getD I (by wr_omega), ← Nat.add_zero (partStart _ 1), hp10]
    simp [Graph.encode]
  · rw [lpRunCyl_getD I (by wr_omega), hp11]
    simp [Graph.encode, encPairs, Graph.m]

/-- A word of a list read with `getElem`, from its value read with `getD`. -/
theorem lpRunMain_getElem {l : List ℕ} {i j v : ℕ} (h : i < l.length) (hij : i = j)
    (hv : l.getD j 0 = v) : l[i] = v := by
  subst hij
  rw [← List.getD_eq_getElem _ 0]
  exact hv

/-- The free block of the run, cut into the words of stage (e), the words that the run keeps
after it, and the rest of the budget. -/
theorem lpRunMain_free (hp a b rem : ℕ) (h : a ≤ b) :
    Assn.free hp (b + rem) =
      Assn.free hp a * Assn.free (hp + a) rem * Assn.free (hp + a + rem) (b - a) := by
  rw [show b + rem = a + rem + (b - a) by wr_omega, Assn.free_add', Assn.free_add']
  simp only [Nat.add_assoc]

/-- The input has more than eight words: the count and the eight part starts. -/
public theorem lpRunMain_enc_length (I : Lemma107PlanarInput) : 8 < I.enc.length := by
  have h7 : I.parts.length = 7 := lpRunCyl_parts_length I
  unfold Lemma107PlanarInput.enc
  rw [encParts_length]
  wr_omega

set_option maxHeartbeats 2000000 in
/-- The wrapper meets the form of stage (e) that the run calls, for any budget `C_sh` that holds
the words and the time of stage (e), given the facts that stage (e) needs from the facts that
the run gives (`hfacts`), and stage (e) itself. -/
public theorem lpRunSpheresHostMain_meets_of {w : ℕ} {p : Program} {fn stageP : ℕ}
    {C_sh : ℕ × ℕ → ℕ} {C_strip : ℕ → ℕ}
    (hfacts : ∀ (I : Lemma107PlanarInput) (st : PlanarStripOut) (surfCh : List ℕ),
      LpRunSpheresRunPre C_strip I st surfCh →
        LpRunSpheresFacts I st surfCh ∧ lpRunSpheresSpace I st ≤ planarPictureCost C_sh I ∧
          lpRunSpheresHostCost I st + 500 ≤ planarPictureCost C_sh I)
    (hproc : p.procs[fn]? = some (lpRunSpheresHostMain stageP))
    (hst : 2 < 2 ^ w → Meets w p stageP ((lpRunSpheresHostSpec w).withCost fun x _ =>
      lpRunSpheresHostCost x.1 x.2.1)) :
    Meets w p fn ((lpRunMainSpheresHostSpec w C_sh C_strip).withCost fun x _ =>
      planarPictureCost C_sh x.1) := by
  sep_enter ⟨I, st, inPtr, ptCrop, ptRect, ptRef, ptCyc, surfCh, rem⟩ with hpre hstrip hRle hsc
    hRect hRef hpI hfC hfR hfF hfY hrem
  obtain ⟨hF, hsp, hco⟩ := hfacts I st surfCh ⟨hpre, hstrip, hRle, hsc, hRect, hRef⟩
  have hlen : surfCh.length = 10 * (lpRunRB I st).surfCells.length := hsc.hlen
  clear hpre hstrip hRle hsc hRect hRef
  have hE8 := lpRunMain_enc_length I
  have hw2 : 2 < 2 ^ w := by wr_omega
  have hstage := hst hw2
  clear hst
  obtain ⟨v10, vs, v11, vgn, vgm, hlb, hld, hE11⟩ := lpRunMain_words I
  sep_step
  have hb' : b = partStart (lpRunCylParts I) 0 := by
    rw [hb]
    exact lpRunMain_getElem _ rfl v10
  subst hb'
  sep_step
  have hs' : s = I.s := by
    rw [hs]
    exact lpRunMain_getElem _ (by wr_omega) vs
  subst hs'
  sep_step
  have hd' : d = partStart (lpRunCylParts I) 1 := by
    rw [hd]
    exact lpRunMain_getElem _ rfl v11
  subst hd'
  sep_step
  have hgn' : gn = I.S.graph.n := by
    rw [hgn]
    exact lpRunMain_getElem _ (by wr_omega) vgn
  subst hgn'
  sep_step
  have hgm' : gm = I.S.graph.m := by
    rw [hgm]
    exact lpRunMain_getElem _ (by wr_omega) vgm
  subst hgm'
  sep_apply (lpRunMain_free hp (lpRunSpheresSpace I st) (planarPictureCost C_sh I) rem hsp)
  sep_step from (I, st, inPtr, ptCrop, ptRect, ptRef, ptCyc, surfCh)
  sep_step

end MinorDecomp
