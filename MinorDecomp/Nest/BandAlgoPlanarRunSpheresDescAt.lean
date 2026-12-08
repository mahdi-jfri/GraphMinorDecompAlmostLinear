/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresSphDesc
public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresDescTail
public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresCap
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The Descriptor of Stage (e) (`lpRunSpheresDescAt`)

`lpRunSpheresDescAt` writes the `67` words of the descriptor of stage (e) at `hp`: the slice of
each opening sphere (`lpRunSpheresSphDesc`), then the last `17` words (`lpRunSpheresDescTail`).
The number of terminals of a sphere is `2` plus the lengths of its two lists of the opening, read
from the descriptors of stages (b) and (c). The length of the traces of a sphere is read from the
descriptor of stage (d). The number of gap radial paths of each opening is the length of its part of
the input, read from the part starts of the input words.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Write the descriptor of stage (e) at `hp`, and return the end of the band block that starts at
`q`: its size `2 + 5 m + 8 n + 3 g0 + 3 g1 + nI` needs the numbers of gap radial paths `g0`, `g1`,
which are the lengths of parts `5` and `6` of the input. -/
wram_def lpRunSpheresDescAt (sdP tailP : ℕ)
    (pIn, nI, gn, gm, S, pRD, pFD, pYD, hp, b0, b1, bh, q, hl) {
  nR := mem[pRD + 35]
  nL := mem[pRD + 37]
  i1 := mem[pFD + 25]
  i2 := mem[pFD + 26]
  t1 := mem[pYD + 16]
  t2 := mem[pYD + 17]
  e6 := mem[pIn + 6]
  e7 := mem[pIn + 7]
  e8 := mem[pIn + 8]
  r := sdP(b0, S, nI, gn, gm, 2 + nR + i1, t1, hp)
  r := sdP(b1, S, nI, gn, gm, 2 + nL + i2, t2, hp + 25)
  r := tailP(hp + 50, bh, S, q, gn, gm, nI, e7 - e6, e8 - e7, hl)
  return q + (2 + 5 * gm + 8 * gn + 3 * (e7 - e6) + 3 * (e8 - e7) + nI)
}

/-- The words of the descriptor of stage (e), as `lpRunSpheresDescAt` writes them. -/
noncomputable def lpRunSpheresDescWords (z : LpRunSphStIn) (b0 b1 bh q hl h0 h1 : ℕ) :
    List ℕ :=
  lpRunSphDesc (z.sph 0).pl.sp ((z.sph 0).ptrsAt b0) ++
    lpRunSphDesc (z.sph 1).pl.sp ((z.sph 1).ptrsAt b1) ++
    lpRunSphTailWords bh z.S q z.I.S.graph.n z.I.S.graph.m z.I.n (z.I.nG ⟨0, by decide⟩)
      (z.I.nG ⟨1, by decide⟩) hl h0 h1

/-- The facts that `lpRunSpheresDescAt` needs: the bounds of the two slices and of the last
words, and the bounds of the numbers it adds. -/
def LpRunSpheresDescAtFits (z : LpRunSphStIn) (w pIn hp b0 b1 bh q : ℕ)
    (ptRect : LpRunRectPtrs) (ptRef : LpRunRefBandPtrs) (ptCyc : LpRunCyclesPtrs) : Prop :=
  b0 + lpRunSphSpace z.S z.I.n z.I.S.graph.n z.I.S.graph.m < 2 ^ w ∧
    b1 + lpRunSphSpace z.S z.I.n z.I.S.graph.n z.I.S.graph.m < 2 ^ w ∧
    1 + 4 * (z.sph 0).pl.sp.M.F < 2 ^ w ∧ 1 + 4 * (z.sph 1).pl.sp.M.F < 2 ^ w ∧
    3 * z.I.n + 2 < 2 ^ w ∧ bh + 29 * z.S < 2 ^ w ∧
    q + lpRunBandSpace z.I.S.graph.n z.I.S.graph.m z.I.n (z.I.nG ⟨0, by decide⟩)
      (z.I.nG ⟨1, by decide⟩) < 2 ^ w ∧
    2 + z.rc2.inR.length + z.rb.inG1.length < 2 ^ w ∧
    2 + z.rc2.inL.length + z.rb.inG2.length < 2 ^ w ∧
    LpRunSphStFits z w ptRect ptRef ptCyc ∧ pIn + z.I.enc.length < 2 ^ w ∧ hp + 67 < 2 ^ w ∧
    40 < 2 ^ w

/-- Spec of `lpRunSpheresDescAt`. -/
noncomputable def lpRunSpheresDescAtSpec (w : ℕ) :
    Spec (LpRunSphStIn × LpRunRectPtrs × LpRunRefBandPtrs × LpRunCyclesPtrs × ℕ × ℕ) where
  pre := fun (z, ptRect, ptRef, ptCyc, h0, h1) args =>
    ⨆ (pIn : ℕ) (pd : ℕ) (b0 : ℕ) (b1 : ℕ) (bh : ℕ) (q : ℕ) (hl : ℕ),
      ⌜args = [pIn, z.I.n, z.I.S.graph.n, z.I.S.graph.m, z.S, ptRect.pDesc, ptRef.pDesc,
          ptCyc.pDesc, pd, b0, b1, bh, q, hl] ∧
        LpRunSpheresDescAtFits z w pIn pd b0 b1 bh q ptRect ptRef ptCyc⌝ *
      Assn.list pIn z.I.enc * lpRunSphStTabs z ptRect ptRef ptCyc *
      Assn.list (b0 + 14 * z.S) (lpRunSphNums (z.sph 0)) *
      Assn.list (b1 + 14 * z.S) (lpRunSphNums (z.sph 1)) *
      Assn.list (bh + 27 * z.S) [h0, h1] * Assn.free pd 67
  post := fun (z, ptRect, ptRef, ptCyc, h0, h1) args ret =>
    ⨆ (pIn : ℕ) (pd : ℕ) (b0 : ℕ) (b1 : ℕ) (bh : ℕ) (q : ℕ) (hl : ℕ),
      ⌜args = [pIn, z.I.n, z.I.S.graph.n, z.I.S.graph.m, z.S, ptRect.pDesc, ptRef.pDesc,
          ptCyc.pDesc, pd, b0, b1, bh, q, hl] ∧
        ret = q + lpRunBandSpace z.I.S.graph.n z.I.S.graph.m z.I.n (z.I.nG ⟨0, by decide⟩)
          (z.I.nG ⟨1, by decide⟩)⌝ *
      Assn.list pIn z.I.enc * lpRunSphStTabs z ptRect ptRef ptCyc *
      Assn.list (b0 + 14 * z.S) (lpRunSphNums (z.sph 0)) *
      Assn.list (b1 + 14 * z.S) (lpRunSphNums (z.sph 1)) *
      Assn.list (bh + 27 * z.S) [h0, h1] *
      Assn.list pd (lpRunSpheresDescWords z b0 b1 bh q hl h0 h1)

/-- Time of `lpRunSpheresDescAt`. -/
def lpRunSpheresDescAtCost : ℕ := 1200

end

/-- The number of gap radial paths of each opening is the difference of two part starts of the
input. -/
public theorem lpRunIn_nG (I : Lemma107PlanarInput) :
    I.enc.getD 7 0 - I.enc.getD 6 0 = I.nG ⟨0, by decide⟩ ∧
      I.enc.getD 8 0 - I.enc.getD 7 0 = I.nG ⟨1, by decide⟩ := by
  have h7 : I.parts.length = 7 := by simp [Lemma107PlanarInput.parts, BandKind.openings]
  have g0 : (I.parts.getD 5 []).length = I.nG ⟨0, by decide⟩ := by
    simp [Lemma107PlanarInput.parts, BandKind.openings]
  have g1 : (I.parts.getD 6 []).length = I.nG ⟨1, by decide⟩ := by
    simp [Lemma107PlanarInput.parts, BandKind.openings]
  unfold Lemma107PlanarInput.enc
  rw [encParts_getD_start _ (i := 6) (by wr_omega), encParts_getD_start _ (i := 5) (by wr_omega),
    encParts_getD_start _ (i := 7) (by wr_omega), partStart_succ _ (i := 6) (by wr_omega),
    partStart_succ _ (i := 5) (by wr_omega), g0, g1]
  wr_omega

/-- The input words have more than `8` words. -/
public theorem lpRunIn_enc_length (I : Lemma107PlanarInput) : 8 < I.enc.length := by
  have h7 : I.parts.length = 7 := by simp [Lemma107PlanarInput.parts, BandKind.openings]
  unfold Lemma107PlanarInput.enc
  rw [encParts_length]
  wr_omega

private theorem lpRunDA_one_ne : ((1 : ℕ) = 0) = False := propext ⟨by wr_omega, False.elim⟩

private theorem lpRunDA_free67 (p : ℕ) :
    Assn.free p 67 = Assn.free p 25 * Assn.free (p + 25) 25 * Assn.free (p + 50) 17 := by
  rw [show (67 : ℕ) = 25 + (25 + 17) by rfl, Assn.free_add', Assn.free_add',
    show p + 25 + 25 = p + 50 by wr_omega, mul_assoc]

private theorem lpRunDA_join (p : ℕ) (a b c : List ℕ) (ha : a.length = 25)
    (hb : b.length = 25) :
    Assn.list p a * Assn.list (p + 25) b * Assn.list (p + 50) c =
      Assn.list p (a ++ b ++ c) := by
  rw [show p + 25 = p + a.length by wr_omega, ← Assn.list_append,
    show p + 50 = p + (a ++ b).length by simp [ha, hb], ← Assn.list_append]

/-- The numbers of terminals and the lengths of the traces of the two spheres. -/
public theorem lpRunSphSt_desc_nums (z : LpRunSphStIn) :
    (z.sph 0).pl.sp.ports.length = 2 + z.rc2.inR.length + z.rb.inG1.length ∧
      (z.sph 1).pl.sp.ports.length = 2 + z.rc2.inL.length + z.rb.inG2.length ∧
      (z.sph 0).pl.sp.Γ.flatten.length = z.cyc.Γ1.flatten.length ∧
      (z.sph 1).pl.sp.Γ.flatten.length = z.cyc.Γ2.flatten.length := by
  simp only [LpRunSphStIn.sph, LpRunSphPeelIn.sp, lpRunSph_ports_eq, lpRunSph_Γ_flatten_length,
    bandOpeningDet, ite_true, lpRunDA_one_ne, ite_false, List.length_append, List.length_cons,
    List.length_nil, List.length_reverse]
  exact ⟨by wr_omega, by wr_omega, trivial, trivial⟩


set_option maxHeartbeats 2000000 in
public theorem lpRunSpheresDescAt_meets {w : ℕ} {p : Program} {fn sdF tailF : ℕ}
    (hp : p.procs[fn]? = some (lpRunSpheresDescAt sdF tailF))
    (hsd : Meets w p sdF ((lpRunSpheresSphDescSpec w).withCost
      fun _ _ => lpRunSpheresSphDescCost))
    (htail : Meets w p tailF ((lpRunSpheresDescTailSpec w).withCost
      fun _ _ => lpRunSpheresDescTailCost)) :
    Meets w p fn ((lpRunSpheresDescAtSpec w).withCost fun _ _ => lpRunSpheresDescAtCost) := by
  sep_enter ⟨z, ptRect, ptRef, ptCyc, h0, h1⟩ with hf
  obtain ⟨hb0, hb1, hF0, hF1, hn, hbh, hq, hP0, hP1, hfit, hpI, hhp, hw⟩ := hf
  have hpR : ptRect.pDesc + 38 < 2 ^ w := hfit.1.1
  have hpF : ptRef.pDesc + 28 < 2 ^ w := hfit.2.1.1
  have hpY : ptCyc.pDesc + 18 < 2 ^ w := hfit.2.2.1.1
  clear hfit
  obtain ⟨v35, v37, -, -, -, -, -, v25, v26, y16, y17⟩ :=
    lpRunSpheresCap_vals z ptRect ptRef ptCyc
  obtain ⟨hnP0, hnP1, hnG0, hnG1⟩ := lpRunSphSt_desc_nums z
  obtain ⟨e0, e1⟩ := lpRunIn_nG z.I
  have hEL := lpRunIn_enc_length z.I
  have hRL : (lpRunRectDesc z.I z.st ptRect).length = 38 := by simp [lpRunRectDesc]
  have hFL : (lpRunRefBandDesc z.I z.st ptRef).length = 28 := by simp [lpRunRefBandDesc]
  have hYL : (lpRunCyclesDesc z.I z.st ptCyc).length = 18 := by simp [lpRunCyclesDesc]
  dsimp only [lpRunSpheresDescAtCost]
  sep_apply (lpRunSphSt_split z 0 (by wr_omega) ptRect ptRef ptCyc)
  generalize hRD : lpRunRectDesc z.I z.st ptRect = RD at *
  generalize hFD : lpRunRefBandDesc z.I z.st ptRef = FD at *
  generalize hYD : lpRunCyclesDesc z.I z.st ptCyc = YD at *
  generalize hE : z.I.enc = E at *
  sep_step; rw [← List.getD_eq_getElem _ 0, v35]
  sep_step; rw [← List.getD_eq_getElem _ 0, v37]
  sep_step; rw [← List.getD_eq_getElem _ 0, v25]
  sep_step; rw [← List.getD_eq_getElem _ 0, v26]
  sep_step; rw [← List.getD_eq_getElem _ 0, y16]
  sep_step; rw [← List.getD_eq_getElem _ 0, y17]
  sep_step; rw [← List.getD_eq_getElem _ 0]
  sep_step; rw [← List.getD_eq_getElem _ 0]
  sep_step; rw [← List.getD_eq_getElem _ 0]
  sep_apply (lpRunDA_free67 pd)
  obtain ⟨hn0, hgn0, hgm0, hS0⟩ := z.sph_dims 0
  obtain ⟨hn1, hgn1, hgm1, hS1⟩ := z.sph_dims 1
  with_reducible generalize hx0 : z.sph 0 = x0 at *
  with_reducible generalize hx1 : z.sph 1 = x1 at *
  with_reducible generalize z.rc2.inR.length = nR at *
  with_reducible generalize z.rc2.inL.length = nL at *
  with_reducible generalize z.rb.inG1.length = i1 at *
  with_reducible generalize z.rb.inG2.length = i2 at *
  with_reducible generalize z.cyc.Γ1.flatten.length = t1 at *
  with_reducible generalize z.cyc.Γ2.flatten.length = t2 at *
  sep_step from x0
  sep_step from x1
  rw [← e0, ← e1] at hq
  -- keep folded bound for return postcondition
  have hq_fold := hq
  unfold lpRunBandSpace at hq
  sep_step from (h0, h1)
  sep_apply (lpRunDA_join pd _ _ _ (by simp [lpRunSphDesc]) (by simp [lpRunSphDesc]))
  sep_step
  · unfold lpRunSpheresDescWords
    rw [hx0, hx1, e0, e1]
  · subst hRD hFD hYD hE
    rw [lpRunSphSt_split z 0 (by wr_omega)]
    sep_entail
    norm_num [lpRunSpheresSphDescCost, lpRunSpheresDescTailCost]
  · rw [lpRunBandSpace, e0, e1]

end MinorDecomp
