/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostDefs
public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostPeelFar
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Step 3: Rectangle Far-Side Peel Wrapper (`lcRunHostDoPeelR`)

Compact descriptor-reading wrapper around `lcRunHostPeelFar` on `rf.M_R` (1 callee call). Reads the
Stage (b), Stage (c), and Stage (d) descriptor slots, runs `lcRunHostPeelFar` into the fixed
`130 * S` slice at `hp + 38 + 1627 * S`, stores `farR.2.2.2` at `hp + 25`, and bundles all
remaining scratch into an existential `junkR` bounded by `Assn.block (hp + 38 + 1627 * S) (130 * S)`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Linear cost of `lcRunHostDoPeelR`. -/
noncomputable def lcRunHostDoPeelRCost (idx : Lemma107Idx) (st : LetterCrossStripOut) : ℕ :=
  20000 * lcRunHostSize idx st

/-- Descriptor-reading wrapper around `lcRunHostPeelFar` on `rf.M_R` (1 callee call). -/
wram_def lcRunHostDoPeelR (peelFarP : ℕ) (pRcDesc, pRfDesc, pSpDesc, S, hp) {
  pBuf := hp + 38
  a0 := mem[pRfDesc + 7]
  a1 := mem[pRfDesc + 8]
  a2 := mem[pRfDesc + 9]
  a3 := mem[pRfDesc + 10]
  a4 := mem[pRfDesc + 15]
  a5 := mem[pRcDesc + 25]
  a6 := mem[pSpDesc + 50]
  a7 := mem[pSpDesc + 63]
  a8 := mem[pSpDesc + 64]
  a9 := mem[pSpDesc + 55]
  b0 := mem[pSpDesc + 56]
  b1 := mem[pSpDesc + 12]
  b2 := mem[pSpDesc + 65]
  b3 := mem[pSpDesc + 8]
  b4 := mem[pSpDesc + 57]
  fRF := peelFarP(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, b0, b1, b2, b3, b4,
    pBuf + 1627 * S, pBuf + 1629 * S, pBuf + 1630 * S, pBuf + 1631 * S,
    hp + 25, pBuf + 1632 * S, pBuf + 1637 * S)
  return fRF
}

/-- Specification of `lcRunHostDoPeelR`. -/
noncomputable def lcRunHostDoPeelRSpec (w : ℕ) :
    Spec (Lemma107Idx × LetterCrossStripOut × LcRunRectPtrs × LcRunRefinePtrs × LcRunSpherePtrs) where
  pre := fun (idx, st, ptRc, ptRf, ptSp) args =>
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let S := lcRunHostSize idx st
    ⨆ (hp : ℕ),
      ⌜args = [ptRc.pDesc, ptRf.pDesc, ptSp.pDesc, S, hp] ∧
        LcRunHostFacts idx st ∧
        ptRc.Fits idx st w ∧ ptRf.Fits idx st w ∧ ptSp.Fits idx st w ∧
        hp + 38 + 1757 * S < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list ptRc.pDesc (lcRunRectDesc idx st ptRc) *
      Assn.list ptRf.pDesc (lcRunRefineDesc idx st ptRf) *
      Assn.list ptRf.pRT0 (mapT0Table rf.M_R.toMap) *
      Assn.list ptRf.pRT1 (mapT1Table rf.M_R.toMap) *
      Assn.list ptRf.pRT2 (mapT2Table rf.M_R.toMap) *
      Assn.list ptRf.pRLb (nodeMapLabEnc rf.M_R) *
      Assn.list ptSp.pDesc (lcRunSphereDesc idx st ptSp) *
      Assn.list ptSp.pS1Phi sp.S1.Φ * Assn.list ptSp.pS2Phi sp.S2.Φ *
      Assn.free (hp + 25) 1 *
      Assn.free (hp + 38 + 1627 * S) (130 * S)
  post := fun (idx, st, ptRc, ptRf, ptSp) args ret =>
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let S := lcRunHostSize idx st
    let farR := lcRunHostFarR idx st
    ⨆ (hp : ℕ) (junkR : Assn),
      ⌜args = [ptRc.pDesc, ptRf.pDesc, ptSp.pDesc, S, hp] ∧
        ret = farR.1.F ∧
        Assn.list (hp + 38 + 1627 * S) farR.2.1 *
        Assn.list (hp + 38 + 1629 * S) farR.2.2.1 *
        Assn.list (hp + 38 + 1630 * S) (tab farR.1.F farR.1.t0N) *
        Assn.list (hp + 38 + 1631 * S) (tab farR.1.F farR.1.t1N) *
        Assn.list (hp + 38 + 1632 * S) farR.1.encode * junkR ≤
          Assn.block (hp + 38 + 1627 * S) (130 * S)⌝ *
      Assn.list ptRc.pDesc (lcRunRectDesc idx st ptRc) *
      Assn.list ptRf.pDesc (lcRunRefineDesc idx st ptRf) *
      Assn.list ptRf.pRT0 (mapT0Table rf.M_R.toMap) *
      Assn.list ptRf.pRT1 (mapT1Table rf.M_R.toMap) *
      Assn.list ptRf.pRT2 (mapT2Table rf.M_R.toMap) *
      Assn.list ptRf.pRLb (nodeMapLabEnc rf.M_R) *
      Assn.list ptSp.pDesc (lcRunSphereDesc idx st ptSp) *
      Assn.list ptSp.pS1Phi sp.S1.Φ * Assn.list ptSp.pS2Phi sp.S2.Φ *
      Assn.list (hp + 25) [farR.2.2.2] *
      Assn.list (hp + 38 + 1627 * S) farR.2.1 *
      Assn.list (hp + 38 + 1629 * S) farR.2.2.1 *
      Assn.list (hp + 38 + 1630 * S) (tab farR.1.F farR.1.t0N) *
      Assn.list (hp + 38 + 1631 * S) (tab farR.1.F farR.1.t1N) *
      Assn.list (hp + 38 + 1632 * S) farR.1.encode *
      junkR

end

/-! ## Private Helpers & Proof -/

attribute [local irreducible] letterCrossCropDet letterCrossRectDet letterCrossRefineDet
  letterCrossSphereDet letterCrossHostDet

private theorem free_split_le_pr (p a b : ℕ) (h : a ≤ b) :
    Assn.free p b = Assn.free p a * Assn.free (p + a) (b - a) := by
  conv_lhs => rw [show b = a + (b - a) by wr_omega]
  exact Assn.free_add p a (b - a)

private theorem free_le_block_pr (p n : ℕ) : Assn.free p n ≤ Assn.block p n :=
  Assn.list_le_block (a := p) (l := List.replicate n 0) List.length_replicate

private theorem block_merge_pr (p a b : ℕ) {q : ℕ} (hq : q = p + a) :
    Assn.block p a * Assn.block q b = Assn.block p (a + b) := by
  subst hq; exact (Assn.block_add p a b).symm

private theorem interleave5_1_pr (a1 b1 c1 d1 e1 a2 b2 c2 d2 e2 f : Assn) :
    a1 * b1 * c1 * d1 * e1 * (a2 * b2 * c2 * d2 * e2 * f) =
    (a1 * a2) * (b1 * b2) * (c1 * c2) * (d1 * d2) * (e1 * e2) * f := by
  ac_rfl

private theorem mul_le_mul5_pr {a1 b1 c1 d1 e1 a2 b2 c2 d2 e2 f : Assn}
    (ha : a1 ≤ a2) (hb : b1 ≤ b2) (hc : c1 ≤ c2) (hd : d1 ≤ d2) (he : e1 ≤ e2) :
    a1 * b1 * c1 * d1 * e1 * f ≤ a2 * b2 * c2 * d2 * e2 * f := by
  gcongr

private theorem peelR_pack_block (p S F fF encL : ℕ) (l1 l2 l3 l4 l5 : List ℕ)
    (h1 : l1.length = F) (h2 : l2.length = F) (h3 : l3.length = fF) (h4 : l4.length = fF)
    (h5 : l5.length = encL) (hFS : F ≤ S) (hfF : fF ≤ F) (hEnc : encL ≤ 5 * S) :
    Assn.list p l1 * Assn.list (p + 2 * S) l2 * Assn.list (p + 3 * S) l3 *
    Assn.list (p + 4 * S) l4 * Assn.list (p + 5 * S) l5 *
    (Assn.block (p + F) (2 * S - F) * Assn.block (p + 2 * S + F) (S - F) *
     Assn.block (p + 3 * S + fF) (S - fF) * Assn.block (p + 4 * S + fF) (S - fF) *
     Assn.block (p + 5 * S + encL) (5 * S - encL) * Assn.block (p + 10 * S) (120 * S)) ≤
    Assn.block p (130 * S) := by
  calc _ ≤ Assn.block p F * Assn.block (p + 2 * S) F * Assn.block (p + 3 * S) fF *
        Assn.block (p + 4 * S) fF * Assn.block (p + 5 * S) encL * _ :=
        mul_le_mul5_pr (Assn.list_le_block h1) (Assn.list_le_block h2) (Assn.list_le_block h3)
          (Assn.list_le_block h4) (Assn.list_le_block h5)
    _ = (Assn.block p F * Assn.block (p + F) (2 * S - F)) *
        (Assn.block (p + 2 * S) F * Assn.block (p + 2 * S + F) (S - F)) *
        (Assn.block (p + 3 * S) fF * Assn.block (p + 3 * S + fF) (S - fF)) *
        (Assn.block (p + 4 * S) fF * Assn.block (p + 4 * S + fF) (S - fF)) *
        (Assn.block (p + 5 * S) encL * Assn.block (p + 5 * S + encL) (5 * S - encL)) *
        Assn.block (p + 10 * S) (120 * S) := interleave5_1_pr ..
    _ = Assn.block p (130 * S) := by
        rw [block_merge_pr p F (2 * S - F) rfl, show F + (2 * S - F) = 2 * S by wr_omega,
          block_merge_pr (p + 2 * S) F (S - F) rfl, show F + (S - F) = S by wr_omega,
          block_merge_pr (p + 3 * S) fF (S - fF) rfl, show fF + (S - fF) = S by wr_omega,
          block_merge_pr (p + 4 * S) fF (S - fF) rfl, show fF + (S - fF) = S by wr_omega,
          block_merge_pr (p + 5 * S) encL (5 * S - encL) rfl, show encL + (5 * S - encL) = 5 * S by wr_omega,
          block_merge_pr p (2 * S) S rfl,
          block_merge_pr p (2 * S + S) S (by wr_omega),
          block_merge_pr p (2 * S + S + S) S (by wr_omega),
          block_merge_pr p (2 * S + S + S + S) (5 * S) (by wr_omega),
          block_merge_pr p (2 * S + S + S + S + 5 * S) (120 * S) (by wr_omega)]
        congr 1; wr_omega

private theorem list38_pr_slots
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22
     a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 : ℕ) :
    let L := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
      a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35,
      a36, a37]
    ∃ (_ : L.length = 38), L[25]'(by wr_omega) = a25 :=
  ⟨rfl, rfl⟩

private theorem lcRunRectDesc_pr_slots (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunRectPtrs) :
    let rc2 := letterCrossRectDet idx (letterCrossCropDet idx) st
    ∃ (D : List ℕ) (_ : D.length = 38),
      D = lcRunRectDesc idx st pt ∧ D[25]'(by wr_omega) = rc2.f_rect := by
  dsimp only [lcRunRectDesc]
  obtain ⟨hL, h25⟩ := list38_pr_slots ..
  exact ⟨_, hL, rfl, h25⟩

private theorem list16_pr_slots
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : ℕ) :
    let L := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15]
    ∃ (_ : L.length = 16),
      L[7]'(by wr_omega) = a7 ∧ L[8]'(by wr_omega) = a8 ∧ L[9]'(by wr_omega) = a9 ∧
      L[10]'(by wr_omega) = a10 ∧ L[15]'(by wr_omega) = a15 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem lcRunRefineDesc_pr_slots (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunRefinePtrs) :
    let rf := letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
    ∃ (D : List ℕ) (_ : D.length = 16),
      D = lcRunRefineDesc idx st pt ∧
      D[7]'(by wr_omega) = pt.pRT0 ∧ D[8]'(by wr_omega) = pt.pRT1 ∧
      D[9]'(by wr_omega) = pt.pRT2 ∧ D[10]'(by wr_omega) = pt.pRLb ∧
      D[15]'(by wr_omega) = rf.M_R.F := by
  dsimp only [lcRunRefineDesc]
  obtain ⟨hL, h7, h8, h9, h10, h15⟩ := list16_pr_slots ..
  exact ⟨_, hL, rfl, h7, h8, h9, h10, h15⟩

private theorem list75_pr_slots
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24
     a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47
     a48 a49 a50 a51 a52 a53 a54 a55 a56 a57 a58 a59 a60 a61 a62 a63 a64 a65 a66 a67 a68 a69 a70
     a71 a72 a73 a74 : ℕ) :
    let L := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
      a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37,
      a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52, a53, a54, a55, a56,
      a57, a58, a59, a60, a61, a62, a63, a64, a65, a66, a67, a68, a69, a70, a71, a72, a73, a74]
    ∃ (_ : L.length = 75),
      L[8]'(by wr_omega) = a8 ∧ L[12]'(by wr_omega) = a12 ∧ L[50]'(by wr_omega) = a50 ∧
      L[55]'(by wr_omega) = a55 ∧ L[56]'(by wr_omega) = a56 ∧ L[57]'(by wr_omega) = a57 ∧
      L[63]'(by wr_omega) = a63 ∧ L[64]'(by wr_omega) = a64 ∧ L[65]'(by wr_omega) = a65 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem lcRunSphereDesc_pr_slots (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunSpherePtrs) :
    let sp := letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))
    ∃ (D : List ℕ) (_ : D.length = 75),
      D = lcRunSphereDesc idx st pt ∧
      D[8]'(by wr_omega) = pt.pS1Phi ∧ D[12]'(by wr_omega) = pt.pS2Phi ∧
      D[50]'(by wr_omega) = sp.Λ.length ∧ D[55]'(by wr_omega) = sp.S1.i1 ∧
      D[56]'(by wr_omega) = sp.S1.i2 ∧ D[57]'(by wr_omega) = sp.S1.Φ.length ∧
      D[63]'(by wr_omega) = sp.S2.i1 ∧ D[64]'(by wr_omega) = sp.S2.i2 ∧
      D[65]'(by wr_omega) = sp.S2.Φ.length := by
  dsimp only [lcRunSphereDesc]
  obtain ⟨hL, h8, h12, h50, h55, h56, h57, h63, h64, h65⟩ := list75_pr_slots ..
  exact ⟨_, hL, rfl, h8, h12, h50, h55, h56, h57, h63, h64, h65⟩

private theorem free_split_peelR_pr (p S : ℕ) :
    Assn.free p (130 * S) =
      Assn.free p (2 * S) * Assn.free (p + 2 * S) S *
      Assn.free (p + 3 * S) S * Assn.free (p + 4 * S) S *
      Assn.free (p + 5 * S) (5 * S) * Assn.free (p + 10 * S) (120 * S) := by
  have h1 : 130 * S = 2 * S + (S + (S + (S + (5 * S + 120 * S)))) := by wr_omega
  conv_lhs => rw [h1]
  repeat rw [Assn.free_add]
  have e1 : p + 2 * S + S = p + 3 * S := by wr_omega
  have e2 : p + 3 * S + S = p + 4 * S := by wr_omega
  have e3 : p + 4 * S + S = p + 5 * S := by wr_omega
  have e4 : p + 5 * S + 5 * S = p + 10 * S := by wr_omega
  rw [e1, e2, e3, e4]; simp only [Assn.free]; ac_rfl

private theorem lcFlagsFin_len_pr (M : NodeMap) (Φ : List ℕ) (hΦ : ∀ z ∈ Φ, z < M.F) :
    (lcFlagsFin M Φ).length = Φ.length := by
  induction Φ with
  | nil => simp [lcFlagsFin]
  | cons a tl _ =>
    have ha : a < M.F := hΦ a (by simp)
    simp [lcFlagsFin, ha]
    exact fun z hz => hΦ z (by simp [hz])

private theorem lcRunHostSize_pos_pr (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    1 ≤ lcRunHostSize idx st := by
  unfold lcRunHostSize; dsimp only; wr_omega

private theorem lcRunHostSize_MR_le_pr (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_R.F ≤ lcRunHostSize idx st := by
  unfold lcRunHostSize; dsimp only; wr_omega

private theorem pfR_peel_eq_pr (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (hfr : (letterCrossRectDet idx (letterCrossCropDet idx) st).f_rect <
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_R.F) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    ({ M := rf.M_R, f := rc2.f_rect, hf := hfr, len := sp.Λ.length,
       s1 := sp.S2.i1, e1 := sp.S2.i2, s2 := sp.S1.i1, e2 := sp.S1.i2,
       Φ1 := sp.S2.Φ, Φ2 := sp.S1.Φ } : LcRunHostTwoChordIn).peel = lcRunHostFarR idx st := by
  unfold LcRunHostTwoChordIn.peel lcRunHostFarR
  simp only [hfr, ↓reduceDIte]

private theorem pfR_cycLen_eq_pr (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (hfr : (letterCrossRectDet idx (letterCrossCropDet idx) st).f_rect <
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_R.F)
    (hS2 : ∀ z ∈ (letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))).S2.Φ,
      z < (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_R.F)
    (hS1 : ∀ z ∈ (letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))).S1.Φ,
      z < (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_R.F) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    ({ M := rf.M_R, f := rc2.f_rect, hf := hfr, len := sp.Λ.length,
       s1 := sp.S2.i1, e1 := sp.S2.i2, s2 := sp.S1.i1, e2 := sp.S1.i2,
       Φ1 := sp.S2.Φ, Φ2 := sp.S1.Φ } : LcRunHostTwoChordIn).cycLen =
      (lcRunHostTcR idx st hfr).1.length := by
  dsimp only [lcRunHostTcR, lcTwoChordCycleDet, LcRunHostTwoChordIn.cycLen]
  simp only [List.length_append, List.length_map, List.length_range, List.length_reverse,
    lcFlagsFin_len_pr _ _ hS2, lcFlagsFin_len_pr _ _ hS1]

private theorem pfR_scr_le_pr (x : LcRunHostTwoChordIn) (S : ℕ)
    (hF : x.M.F ≤ S) (hL : x.len ≤ 8 * S) (hC : x.cycLen ≤ 18 * S) :
    lcRunHostPeelFarScrSize x ≤ 120 * S := by
  dsimp only [lcRunHostPeelFarScrSize]; wr_omega

private theorem pfR_cost_le_pr (x : LcRunHostTwoChordIn) (S : ℕ)
    (hS : 1 ≤ S) (hF : x.M.F ≤ S) (hL : x.len ≤ 8 * S)
    (h1 : x.Φ1.length ≤ S) (h2 : x.Φ2.length ≤ S) (hC : x.cycLen ≤ 18 * S) :
    lcRunHostPeelFarCost x + 300 ≤ 20000 * S := by
  dsimp only [lcRunHostPeelFarCost, lcRunHostTwoChordCycleCost, lcPeelCycleCost,
    peelMapSideCost, peelMapScanCost, peelMapBuildCost, markCycleFlagsCost,
    traceSideScanCost, alignCycleBySideCost, collectKeptFlagsCost,
    copyPeeledTablesCost, rewirePeelT1Cost]; wr_omega

private theorem pfR_tc_eq_pr (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (hfr : (letterCrossRectDet idx (letterCrossCropDet idx) st).f_rect <
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_R.F) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    lcTwoChordCycleDet rf.M_R ⟨rc2.f_rect, hfr⟩ sp.Λ.length
      sp.S2.i1 sp.S2.i2 sp.S1.i1 sp.S1.i2 sp.S2.Φ sp.S1.Φ = lcRunHostTcR idx st hfr := rfl

attribute [local irreducible] lcRunRectDesc lcRunRefineDesc lcRunSphereDesc
  lcRunHostSize lcRunHostFarR lcRunHostTcR lcTwoChordCycleDet lcPeelDet
  LcRunHostTwoChordIn.peel LcRunHostTwoChordIn.cycLen lcRunHostPeelFarScrSize
  lcRunHostPeelFarCost

set_option maxHeartbeats 400000 in
/-- Correctness and linear cost of `lcRunHostDoPeelR`. -/
public theorem lcRunHostDoPeelR_meets {w : ℕ} {p : Program} {fn peelFarP : ℕ}
    (hproc : p.procs[fn]? = some (lcRunHostDoPeelR peelFarP))
    (hPF : Meets w p peelFarP ((lcRunHostPeelFarSpec w).withCost fun x _ =>
      lcRunHostPeelFarCost x)) :
    Meets w p fn ((lcRunHostDoPeelRSpec w).withCost fun x _ => lcRunHostDoPeelRCost x.1 x.2.1) := by
  sep_enter ⟨idx, st, ptRc, ptRf, ptSp⟩ with hFacts hRcF hRfF hSpF hhpW hw4
  dsimp only [lcRunHostDoPeelRCost] at *
  wr_set cr := letterCrossCropDet idx
  wr_set rc2 := letterCrossRectDet idx cr st
  wr_set rf := letterCrossRefineDet cr rc2
  wr_set sp := letterCrossSphereDet idx cr rc2 rf
  wr_set S := lcRunHostSize idx st
  have hS_pos : 1 ≤ S := lcRunHostSize_pos_pr idx st
  obtain ⟨DRc, hDRcL, hDRcEq, hRc25⟩ := lcRunRectDesc_pr_slots idx st ptRc
  obtain ⟨DRf, hDRfL, hDRfEq, hRf7, hRf8, hRf9, hRf10, hRf15⟩ :=
    lcRunRefineDesc_pr_slots idx st ptRf
  obtain ⟨DSp, hDSpL, hDSpEq, hSp8, hSp12, hSp50, hSp55, hSp56, hSp57, hSp63, hSp64, hSp65⟩ :=
    lcRunSphereDesc_pr_slots idx st ptSp
  have hRcD : ptRc.pDesc + 38 < 2 ^ w := hRcF.1
  have hRfD : ptRf.pDesc + 16 < 2 ^ w := hRfF.1
  have hSpD : ptSp.pDesc + 75 < 2 ^ w := hSpF.1
  have hRT0W : ptRf.pRT0 + rf.M_R.F < 2 ^ w := hRfF.2.2.2.2.2.2.2.2.1
  have hRT1W : ptRf.pRT1 + rf.M_R.F < 2 ^ w := hRfF.2.2.2.2.2.2.2.2.2.1
  have hRT2W : ptRf.pRT2 + rf.M_R.F < 2 ^ w := hRfF.2.2.2.2.2.2.2.2.2.2.1
  have hRLbW : ptRf.pRLb + rf.M_R.F < 2 ^ w := hRfF.2.2.2.2.2.2.2.2.2.2.2.1
  have hS1PW : ptSp.pS1Phi + sp.S1.Φ.length < 2 ^ w := hSpF.2.2.2.2.2.2.2.2.2.1
  have hS2PW : ptSp.pS2Phi + sp.S2.Φ.length < 2 ^ w := hSpF.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMR_le : rf.M_R.F ≤ S := lcRunHostSize_MR_le_pr idx st
  have hLam_le : sp.Λ.length ≤ 8 * S := hFacts.hSizes.2.2.2.1
  have hS1Φ_le : sp.S1.Φ.length ≤ S := hFacts.hSizes.2.2.2.2.2.2.1
  have hS2Φ_le : sp.S2.Φ.length ≤ S := hFacts.hSizes.2.2.2.2.2.2.2.1
  obtain ⟨hfr, hFR⟩ := hFacts.hFarR
  have hMRv : rf.M_R.IsValid := hFR.1
  have hMRchi : rf.M_R.eulerChar = 2 := hFR.2.1
  have hLamPos : 0 < sp.Λ.length := hFR.2.2.1
  have hS2i1 : sp.S2.i1 < sp.Λ.length := hFR.2.2.2.1
  have hS2i2 : sp.S2.i2 < sp.Λ.length := hFR.2.2.2.2.1
  have hS1i1 : sp.S1.i1 < sp.Λ.length := hFR.2.2.2.2.2.1
  have hS1i2 : sp.S1.i2 < sp.Λ.length := hFR.2.2.2.2.2.2.1
  have hS2Φ : ∀ z ∈ sp.S2.Φ, z < rf.M_R.F := hFR.2.2.2.2.2.2.2.1
  have hS1Φ : ∀ z ∈ sp.S1.Φ, z < rf.M_R.F := hFR.2.2.2.2.2.2.2.2.1
  have hTcRCyc : rf.M_R.toMap.IsCycle (lcRunHostTcR idx st hfr).1 := hFR.2.2.2.2.2.2.2.2.2.1
  have hTcRL : (lcRunHostTcR idx st hfr).1.length ≤ 18 * S := hFR.2.2.2.2.2.2.2.2.2.2.1
  have hFarRFle : (lcRunHostFarR idx st).1.F ≤ rf.M_R.F := hFR.2.2.2.2.2.2.2.2.2.2.2.1
  have hFarRSideL : (lcRunHostFarR idx st).2.1.length = rf.M_R.F :=
    hFR.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hFarROtnL : (lcRunHostFarR idx st).2.2.1.length = rf.M_R.F :=
    hFR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hFR hFacts hRcF hRfF hSpF
  sep_apply (show Assn.list ptRc.pDesc (lcRunRectDesc idx st ptRc) = Assn.list ptRc.pDesc DRc by
    rw [hDRcEq])
  sep_apply (show Assn.list ptRf.pDesc (lcRunRefineDesc idx st ptRf) = Assn.list ptRf.pDesc DRf by
    rw [hDRfEq])
  sep_apply (show Assn.list ptSp.pDesc (lcRunSphereDesc idx st ptSp) = Assn.list ptSp.pDesc DSp by
    rw [hDSpEq])
  sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [hRf7, hRf8, hRf9, hRf10, hRf15, hRc25, hSp50, hSp63, hSp64, hSp55, hSp56,
    hSp12, hSp65, hSp8, hSp57]
  clear hRcD hRfD hSpD hRc25 hRf7 hRf8 hRf9 hRf10 hRf15 hSp8 hSp12 hSp50 hSp55 hSp56 hSp57
    hSp63 hSp64 hSp65
  let pfR : LcRunHostTwoChordIn :=
    { M := rf.M_R, f := rc2.f_rect, hf := hfr, len := sp.Λ.length,
      s1 := sp.S2.i1, e1 := sp.S2.i2, s2 := sp.S1.i1, e2 := sp.S1.i2,
      Φ1 := sp.S2.Φ, Φ2 := sp.S1.Φ }
  have hpfR_peel : pfR.peel = lcRunHostFarR idx st := pfR_peel_eq_pr idx st hfr
  have hpfR_cycL : pfR.cycLen ≤ 18 * S := by
    rw [pfR_cycLen_eq_pr idx st hfr hS2Φ hS1Φ]; exact hTcRL
  have hpfR_scrLe : lcRunHostPeelFarScrSize pfR ≤ 120 * S :=
    pfR_scr_le_pr pfR S hMR_le hLam_le hpfR_cycL
  sep_apply (free_split_peelR_pr (hp + 38 + 1627 * S) S)
  have eR1 : hp + 38 + 1627 * S + 2 * S = hp + 38 + 1629 * S := by wr_omega
  have eR2 : hp + 38 + 1627 * S + 3 * S = hp + 38 + 1630 * S := by wr_omega
  have eR3 : hp + 38 + 1627 * S + 4 * S = hp + 38 + 1631 * S := by wr_omega
  have eR4 : hp + 38 + 1627 * S + 5 * S = hp + 38 + 1632 * S := by wr_omega
  have eR5 : hp + 38 + 1627 * S + 10 * S = hp + 38 + 1637 * S := by wr_omega
  rw [eR1, eR2, eR3, eR4, eR5]
  sep_apply (free_split_le_pr (hp + 38 + 1627 * S) (rf.M_R.F + rf.M_R.F) (2 * S) (by wr_omega))
  sep_apply (free_split_le_pr (hp + 38 + 1629 * S) rf.M_R.F S hMR_le)
  sep_apply (free_split_le_pr (hp + 38 + 1630 * S) rf.M_R.F S hMR_le)
  sep_apply (free_split_le_pr (hp + 38 + 1631 * S) rf.M_R.F S hMR_le)
  sep_apply (free_split_le_pr (hp + 38 + 1632 * S) (1 + 4 * rf.M_R.F) (5 * S) (by wr_omega))
  sep_apply (free_split_le_pr (hp + 38 + 1637 * S) (lcRunHostPeelFarScrSize pfR) (120 * S) hpfR_scrLe)
  have hpe1 : pfR.e1 + pfR.len < 2 ^ w := by dsimp only [pfR]; wr_omega
  have hpe2 : pfR.e2 + pfR.len < 2 ^ w := by dsimp only [pfR]; wr_omega
  have hps1 : pfR.s1 + pfR.len < 2 ^ w := by dsimp only [pfR]; wr_omega
  have hps2 : pfR.s2 + pfR.len < 2 ^ w := by dsimp only [pfR]; wr_omega
  have hpF4 : pfR.M.F + 4 < 2 ^ w := by dsimp only [pfR]; wr_omega
  have hpSideW : hp + 38 + 1627 * S + pfR.M.F + pfR.M.F < 2 ^ w := by dsimp only [pfR]; wr_omega
  have hpOtnW : hp + 38 + 1629 * S + pfR.M.F < 2 ^ w := by dsimp only [pfR]; wr_omega
  have hpNT0W : hp + 38 + 1630 * S + pfR.M.F < 2 ^ w := by dsimp only [pfR]; wr_omega
  have hpNT1W : hp + 38 + 1631 * S + pfR.M.F < 2 ^ w := by dsimp only [pfR]; wr_omega
  have hpBdryW : hp + 25 + 1 < 2 ^ w := by wr_omega
  have hpEncW : hp + 38 + 1632 * S + (1 + 4 * pfR.M.F) < 2 ^ w := by dsimp only [pfR]; wr_omega
  have hpScrRW : hp + 38 + 1637 * S + lcRunHostPeelFarScrSize pfR < 2 ^ w := by wr_omega
  have hpfR_cyc : pfR.M.toMap.IsCycle
      (lcTwoChordCycleDet pfR.M ⟨pfR.f, pfR.hf⟩ pfR.len pfR.s1 pfR.e1 pfR.s2 pfR.e2 pfR.Φ1 pfR.Φ2).1 := by
    change rf.M_R.toMap.IsCycle
      (lcTwoChordCycleDet rf.M_R ⟨rc2.f_rect, hfr⟩ sp.Λ.length sp.S2.i1 sp.S2.i2 sp.S1.i1 sp.S1.i2 sp.S2.Φ sp.S1.Φ).1
    rw [pfR_tc_eq_pr idx st hfr]; exact hTcRCyc
  clear hTcRCyc
  sep_step from pfR
  clear hRT0W hRT1W hRT2W hRLbW hS1PW hS2PW hLamPos hS2i1 hS2i2 hS1i1 hS1i2 hS2Φ hS1Φ
    hMRv hMRchi hpfR_cyc hpe1 hpe2 hps1 hps2 hpF4 hpSideW hpOtnW hpNT0W hpNT1W hpBdryW
    hpEncW hpScrRW hhpW hw4
  subst fRF
  sep_apply (show Assn.list ptRc.pDesc DRc = Assn.list ptRc.pDesc (lcRunRectDesc idx st ptRc) by
    rw [hDRcEq])
  sep_apply (show Assn.list ptRf.pDesc DRf = Assn.list ptRf.pDesc (lcRunRefineDesc idx st ptRf) by
    rw [hDRfEq])
  sep_apply (show Assn.list ptSp.pDesc DSp = Assn.list ptSp.pDesc (lcRunSphereDesc idx st ptSp) by
    rw [hDSpEq])
  rw [hpfR_peel]
  wr_set farR := lcRunHostFarR idx st
  sep_apply (free_le_block_pr (hp + 38 + 1627 * S + (rf.M_R.F + rf.M_R.F)) (2 * S - (rf.M_R.F + rf.M_R.F)))
  sep_apply (free_le_block_pr (hp + 38 + 1629 * S + rf.M_R.F) (S - rf.M_R.F))
  sep_apply (free_le_block_pr (hp + 38 + 1630 * S + rf.M_R.F) (S - rf.M_R.F))
  sep_apply (free_le_block_pr (hp + 38 + 1631 * S + rf.M_R.F) (S - rf.M_R.F))
  sep_apply (free_le_block_pr (hp + 38 + 1632 * S + (1 + 4 * rf.M_R.F)) (5 * S - (1 + 4 * rf.M_R.F)))
  sep_apply (free_le_block_pr (hp + 38 + 1637 * S + lcRunHostPeelFarScrSize pfR)
    (120 * S - lcRunHostPeelFarScrSize pfR))
  have hEL : farR.1.encode.length ≤ 1 + 4 * rf.M_R.F := by
    rw [glueNodeMap_encode_length]; wr_omega
  sep_apply (show Assn.block (hp + 38 + 1627 * S + rf.M_R.F) rf.M_R.F *
      Assn.block (hp + 38 + 1627 * S + (rf.M_R.F + rf.M_R.F)) (2 * S - (rf.M_R.F + rf.M_R.F)) =
      Assn.block (hp + 38 + 1627 * S + rf.M_R.F) (2 * S - rf.M_R.F) by
    rw [block_merge_pr _ _ _ (by wr_omega)]; congr 1; wr_omega)
  sep_apply (show Assn.block (hp + 38 + 1630 * S + farR.1.F) (rf.M_R.F - farR.1.F) *
      Assn.block (hp + 38 + 1630 * S + rf.M_R.F) (S - rf.M_R.F) =
      Assn.block (hp + 38 + 1630 * S + farR.1.F) (S - farR.1.F) by
    rw [block_merge_pr _ _ _ (by wr_omega)]; congr 1; wr_omega)
  sep_apply (show Assn.block (hp + 38 + 1631 * S + farR.1.F) (rf.M_R.F - farR.1.F) *
      Assn.block (hp + 38 + 1631 * S + rf.M_R.F) (S - rf.M_R.F) =
      Assn.block (hp + 38 + 1631 * S + farR.1.F) (S - farR.1.F) by
    rw [block_merge_pr _ _ _ (by wr_omega)]; congr 1; wr_omega)
  sep_apply (show Assn.block (hp + 38 + 1632 * S + farR.1.encode.length)
        (1 + 4 * rf.M_R.F - farR.1.encode.length) *
      Assn.block (hp + 38 + 1632 * S + (1 + 4 * rf.M_R.F)) (5 * S - (1 + 4 * rf.M_R.F)) =
      Assn.block (hp + 38 + 1632 * S + farR.1.encode.length) (5 * S - farR.1.encode.length) by
    rw [block_merge_pr _ _ _ (by wr_omega)]; congr 1; wr_omega)
  sep_apply (show Assn.block (hp + 38 + 1637 * S) (lcRunHostPeelFarScrSize pfR) *
      Assn.block (hp + 38 + 1637 * S + lcRunHostPeelFarScrSize pfR)
        (120 * S - lcRunHostPeelFarScrSize pfR) =
      Assn.block (hp + 38 + 1637 * S) (120 * S) by
    rw [block_merge_pr _ _ _ rfl]; congr 1; wr_omega)
  obtain ⟨junkR, hjEq, hjLe⟩ : ∃ J : Assn,
      (Assn.block (hp + 38 + 1627 * S + rf.M_R.F) (2 * S - rf.M_R.F) *
       Assn.block (hp + 38 + 1629 * S + rf.M_R.F) (S - rf.M_R.F) *
       Assn.block (hp + 38 + 1630 * S + farR.1.F) (S - farR.1.F) *
       Assn.block (hp + 38 + 1631 * S + farR.1.F) (S - farR.1.F) *
       Assn.block (hp + 38 + 1632 * S + farR.1.encode.length) (5 * S - farR.1.encode.length) *
       Assn.block (hp + 38 + 1637 * S) (120 * S)) = J ∧
      Assn.list (hp + 38 + 1627 * S) farR.2.1 *
      Assn.list (hp + 38 + 1629 * S) farR.2.2.1 *
      Assn.list (hp + 38 + 1630 * S) (tab farR.1.F farR.1.t0N) *
      Assn.list (hp + 38 + 1631 * S) (tab farR.1.F farR.1.t1N) *
      Assn.list (hp + 38 + 1632 * S) farR.1.encode * J ≤
        Assn.block (hp + 38 + 1627 * S) (130 * S) := by
    refine ⟨_, rfl, ?_⟩
    have hPack := peelR_pack_block (hp + 38 + 1627 * S) S rf.M_R.F farR.1.F farR.1.encode.length
      farR.2.1 farR.2.2.1 (tab farR.1.F farR.1.t0N) (tab farR.1.F farR.1.t1N) farR.1.encode
      hFarRSideL hFarROtnL (by simp) (by simp) rfl hMR_le hFarRFle (by wr_omega)
    rw [eR1, eR2, eR3, eR4, eR5] at hPack
    exact hPack
  sep_apply hjEq
  have hCost : lcRunHostPeelFarCost pfR + 300 ≤ 20000 * S :=
    pfR_cost_le_pr pfR S hS_pos hMR_le hLam_le hS2Φ_le hS1Φ_le hpfR_cycL
  dsimp only [lcRunHostDoPeelRSpec, lcRunHostDoPeelRCost]
  sep_run
