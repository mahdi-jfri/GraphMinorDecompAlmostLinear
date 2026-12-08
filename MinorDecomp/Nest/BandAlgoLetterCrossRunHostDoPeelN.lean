/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostDefs
public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostPeelNear
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Step 4: Near-Side Sphere Peel Wrapper (`lcRunHostDoPeelN`)

Compact descriptor-reading wrapper around `lcRunHostPeelNear` on `sp.A_sph` (1 callee call). Reads
the Stage (d) descriptor slots, runs `lcRunHostPeelNear` at `topIdx = 3 * n + 1` into the fixed
`4511 * S` slice at `hp + 38 + 1757 * S`, stores `[near.2.2.2, Γ_top.length]` at `hp + 26`, and
bundles all remaining scratch into an existential `junkN` bounded by
`Assn.block (hp + 38 + 1757 * S) (4511 * S)`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Linear cost of `lcRunHostDoPeelN`. -/
noncomputable def lcRunHostDoPeelNCost (idx : Lemma107Idx) (st : LetterCrossStripOut) : ℕ :=
  350000 * lcRunHostSize idx st

/-- Descriptor-reading wrapper around `lcRunHostPeelNear` on `sp.A_sph` (1 callee call). -/
wram_def lcRunHostDoPeelN (peelNearP : ℕ) (n, pSpDesc, S, hp) {
  pBuf := hp + 38
  a0 := mem[pSpDesc + 14]
  a1 := mem[pSpDesc + 15]
  a2 := mem[pSpDesc + 16]
  a3 := mem[pSpDesc + 17]
  a4 := mem[pSpDesc + 67]
  a5 := mem[pSpDesc + 44]
  a6 := mem[pSpDesc + 35]
  a7 := mem[pSpDesc + 36]
  topIdx := 3 * n + 1
  fNF := peelNearP(a0, a1, a2, a3, a4, a5, a6, a7, topIdx,
    pBuf + 1757 * S, 250 * S, pBuf + 2007 * S, pBuf + 2507 * S,
    pBuf + 2757 * S, pBuf + 3007 * S, pBuf + 3257 * S,
    hp + 26, pBuf + 3507 * S, pBuf + 4508 * S)
  return fNF
}

/-- Specification of `lcRunHostDoPeelN`. -/
noncomputable def lcRunHostDoPeelNSpec (w : ℕ) :
    Spec (Lemma107Idx × LetterCrossStripOut × LcRunSpherePtrs) where
  pre := fun (idx, st, ptSp) args =>
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let S := lcRunHostSize idx st
    ⨆ (hp : ℕ),
      ⌜args = [idx.n, ptSp.pDesc, S, hp] ∧
        LcRunHostFacts idx st ∧
        ptSp.Fits idx st w ∧
        hp + 38 + 6268 * S < 2 ^ w ∧
        3 * idx.n + 2 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list ptSp.pDesc (lcRunSphereDesc idx st ptSp) *
      Assn.list ptSp.pSphT0 (mapT0Table sp.A_sph.toMap) *
      Assn.list ptSp.pSphT1 (mapT1Table sp.A_sph.toMap) *
      Assn.list ptSp.pSphT2 (mapT2Table sp.A_sph.toMap) *
      Assn.list ptSp.pSphLb (nodeMapLabEnc sp.A_sph) *
      Assn.list ptSp.pGamFlat sp.Γ.flatten *
      Assn.list ptSp.pGamOffs (csrListOffs sp.Γ) *
      Assn.free (hp + 26) 2 *
      Assn.free (hp + 38 + 1757 * S) (4511 * S)
  post := fun (idx, st, ptSp) args ret =>
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let S := lcRunHostSize idx st
    let gt := sp.Γ.getD (3 * idx.n + 1) []
    let near := lcRunHostNear idx st
    ⨆ (hp : ℕ) (junkN : Assn),
      ⌜args = [idx.n, ptSp.pDesc, S, hp] ∧
        ret = near.1.F ∧
        Assn.list (hp + 38 + 1757 * S) gt *
        Assn.list (hp + 38 + 2007 * S) near.2.1 *
        Assn.list (hp + 38 + 2507 * S) near.2.2.1 *
        Assn.list (hp + 38 + 2757 * S) (tab near.1.F near.1.t0N) *
        Assn.list (hp + 38 + 3007 * S) (tab near.1.F near.1.t1N) *
        Assn.list (hp + 38 + 3257 * S) (tab near.1.F near.1.labN) *
        Assn.list (hp + 38 + 3507 * S) near.1.encode * junkN ≤
          Assn.block (hp + 38 + 1757 * S) (4511 * S)⌝ *
      Assn.list ptSp.pDesc (lcRunSphereDesc idx st ptSp) *
      Assn.list ptSp.pSphT0 (mapT0Table sp.A_sph.toMap) *
      Assn.list ptSp.pSphT1 (mapT1Table sp.A_sph.toMap) *
      Assn.list ptSp.pSphT2 (mapT2Table sp.A_sph.toMap) *
      Assn.list ptSp.pSphLb (nodeMapLabEnc sp.A_sph) *
      Assn.list ptSp.pGamFlat sp.Γ.flatten *
      Assn.list ptSp.pGamOffs (csrListOffs sp.Γ) *
      Assn.list (hp + 26) [near.2.2.2, gt.length] *
      Assn.list (hp + 38 + 1757 * S) gt *
      Assn.list (hp + 38 + 2007 * S) near.2.1 *
      Assn.list (hp + 38 + 2507 * S) near.2.2.1 *
      Assn.list (hp + 38 + 2757 * S) (tab near.1.F near.1.t0N) *
      Assn.list (hp + 38 + 3007 * S) (tab near.1.F near.1.t1N) *
      Assn.list (hp + 38 + 3257 * S) (tab near.1.F near.1.labN) *
      Assn.list (hp + 38 + 3507 * S) near.1.encode *
      junkN

end

/-! ## Private Kernel-Opaque Abstract Proof -/

private structure DoPeelNAuxIn where
  pn : LcRunHostPeelNearIn
  n : ℕ
  S : ℕ
  DSp : List ℕ
  pSpDesc : ℕ
  pSphT0 : ℕ
  pSphT1 : ℕ
  pSphT2 : ℕ
  pSphLb : ℕ
  pGamFlat : ℕ
  pGamOffs : ℕ
  hp : ℕ

private def DoPeelNAuxIn.Ok (x : DoPeelNAuxIn) (w : ℕ) : Prop :=
  1 ≤ x.S ∧
  x.pn.topIdx = 3 * x.n + 1 ∧ x.pn.capGam = 250 * x.S ∧
  x.pn.A_sph.IsValid ∧ x.pn.A_sph.eulerChar = 2 ∧
  x.pn.A_sph.F ≤ 250 * x.S ∧
  x.pn.Γ.length = 3 * x.n + 2 ∧
  (∀ z ∈ x.pn.Γ_top, z < x.pn.A_sph.F) ∧
  x.pn.A_sph.toMap.IsCycle (lcFlagsFin x.pn.A_sph x.pn.Γ_top) ∧
  x.pn.Γ_top.length ≤ 250 * x.S ∧
  x.pn.peel.1.F ≤ x.pn.A_sph.F ∧
  x.pn.peel.2.1.length = x.pn.A_sph.F ∧
  x.pn.peel.2.2.1.length = x.pn.A_sph.F ∧
  x.DSp.length = 75 ∧
  x.DSp.getD 14 0 = x.pSphT0 ∧ x.DSp.getD 15 0 = x.pSphT1 ∧
  x.DSp.getD 16 0 = x.pSphT2 ∧ x.DSp.getD 17 0 = x.pSphLb ∧
  x.DSp.getD 35 0 = x.pGamFlat ∧ x.DSp.getD 36 0 = x.pGamOffs ∧
  x.DSp.getD 44 0 = x.pn.fOut ∧ x.DSp.getD 67 0 = x.pn.A_sph.F ∧
  x.pSpDesc + 75 < 2 ^ w ∧
  x.pSphT0 + x.pn.A_sph.F < 2 ^ w ∧ x.pSphT1 + x.pn.A_sph.F < 2 ^ w ∧
  x.pSphT2 + x.pn.A_sph.F < 2 ^ w ∧ x.pSphLb + x.pn.A_sph.F < 2 ^ w ∧
  x.pGamFlat + x.pn.Γ.flatten.length < 2 ^ w ∧
  x.pGamOffs + (3 * x.n + 2) + 1 < 2 ^ w ∧
  x.hp + 38 + 6268 * x.S < 2 ^ w ∧
  3 * x.n + 2 < 2 ^ w ∧ 4 < 2 ^ w

private noncomputable def doPeelNAuxSpec (w : ℕ) : Spec DoPeelNAuxIn where
  pre := fun x args =>
    ⌜args = [x.n, x.pSpDesc, x.S, x.hp] ∧ x.Ok w⌝ *
    Assn.list x.pSpDesc x.DSp *
    Assn.list x.pSphT0 (mapT0Table x.pn.A_sph.toMap) *
    Assn.list x.pSphT1 (mapT1Table x.pn.A_sph.toMap) *
    Assn.list x.pSphT2 (mapT2Table x.pn.A_sph.toMap) *
    Assn.list x.pSphLb (nodeMapLabEnc x.pn.A_sph) *
    Assn.list x.pGamFlat x.pn.Γ.flatten *
    Assn.list x.pGamOffs (csrListOffs x.pn.Γ) *
    Assn.free (x.hp + 26) 2 *
    Assn.free (x.hp + 38 + 1757 * x.S) (4511 * x.S)
  post := fun x args ret =>
    let gt := x.pn.Γ_top
    let near := x.pn.peel
    ⨆ (junkN : Assn),
      ⌜args = [x.n, x.pSpDesc, x.S, x.hp] ∧
        ret = near.1.F ∧
        Assn.list (x.hp + 38 + 1757 * x.S) gt *
        Assn.list (x.hp + 38 + 2007 * x.S) near.2.1 *
        Assn.list (x.hp + 38 + 2507 * x.S) near.2.2.1 *
        Assn.list (x.hp + 38 + 2757 * x.S) (tab near.1.F near.1.t0N) *
        Assn.list (x.hp + 38 + 3007 * x.S) (tab near.1.F near.1.t1N) *
        Assn.list (x.hp + 38 + 3257 * x.S) (tab near.1.F near.1.labN) *
        Assn.list (x.hp + 38 + 3507 * x.S) near.1.encode * junkN ≤
          Assn.block (x.hp + 38 + 1757 * x.S) (4511 * x.S)⌝ *
      Assn.list x.pSpDesc x.DSp *
      Assn.list x.pSphT0 (mapT0Table x.pn.A_sph.toMap) *
      Assn.list x.pSphT1 (mapT1Table x.pn.A_sph.toMap) *
      Assn.list x.pSphT2 (mapT2Table x.pn.A_sph.toMap) *
      Assn.list x.pSphLb (nodeMapLabEnc x.pn.A_sph) *
      Assn.list x.pGamFlat x.pn.Γ.flatten *
      Assn.list x.pGamOffs (csrListOffs x.pn.Γ) *
      Assn.list (x.hp + 26) [near.2.2.2, gt.length] *
      Assn.list (x.hp + 38 + 1757 * x.S) gt *
      Assn.list (x.hp + 38 + 2007 * x.S) near.2.1 *
      Assn.list (x.hp + 38 + 2507 * x.S) near.2.2.1 *
      Assn.list (x.hp + 38 + 2757 * x.S) (tab near.1.F near.1.t0N) *
      Assn.list (x.hp + 38 + 3007 * x.S) (tab near.1.F near.1.t1N) *
      Assn.list (x.hp + 38 + 3257 * x.S) (tab near.1.F near.1.labN) *
      Assn.list (x.hp + 38 + 3507 * x.S) near.1.encode *
      junkN

private theorem free_split_le_pn (p a b : ℕ) (h : a ≤ b) :
    Assn.free p b = Assn.free p a * Assn.free (p + a) (b - a) := by
  conv_lhs => rw [show b = a + (b - a) by wr_omega]
  exact Assn.free_add p a (b - a)

private theorem free_le_block_pn (p n : ℕ) : Assn.free p n ≤ Assn.block p n :=
  Assn.list_le_block (a := p) (l := List.replicate n 0) List.length_replicate

private theorem block_merge_pn (p a b : ℕ) {q : ℕ} (hq : q = p + a) :
    Assn.block p a * Assn.block q b = Assn.block p (a + b) := by
  subst hq; exact (Assn.block_add p a b).symm

private theorem getElem_eq_getD_pn {l : List ℕ} {i v : ℕ} (hi : i < l.length)
    (h : l.getD i 0 = v) : l[i]'hi = v := by
  rwa [List.getD_eq_getElem _ _ hi] at h

private theorem interleave7_1_pn (a1 b1 c1 d1 e1 f1 g1 a2 b2 c2 d2 e2 f2 g2 h : Assn) :
    a1 * b1 * c1 * d1 * e1 * f1 * g1 * (a2 * b2 * c2 * d2 * e2 * f2 * g2 * h) =
    (a1 * a2) * (b1 * b2) * (c1 * c2) * (d1 * d2) * (e1 * e2) * (f1 * f2) * (g1 * g2) * h := by
  ac_rfl

private theorem mul_le_mul7_pn {a1 b1 c1 d1 e1 f1 g1 a2 b2 c2 d2 e2 f2 g2 h : Assn}
    (ha : a1 ≤ a2) (hb : b1 ≤ b2) (hc : c1 ≤ c2) (hd : d1 ≤ d2) (he : e1 ≤ e2)
    (hf : f1 ≤ f2) (hg : g1 ≤ g2) :
    a1 * b1 * c1 * d1 * e1 * f1 * g1 * h ≤ a2 * b2 * c2 * d2 * e2 * f2 * g2 * h := by
  gcongr

private theorem peelN_pack_block (p S gL F nF encL : ℕ) (l0 l1 l2 l3 l4 l5 l6 : List ℕ)
    (h0 : l0.length = gL) (h1 : l1.length = F) (h2 : l2.length = F)
    (h3 : l3.length = nF) (h4 : l4.length = nF) (h5 : l5.length = nF) (h6 : l6.length = encL)
    (hgS : gL ≤ 250 * S) (hFS : F ≤ 250 * S) (hnF : nF ≤ F) (hEnc : encL ≤ 1001 * S) :
    Assn.list p l0 * Assn.list (p + 250 * S) l1 * Assn.list (p + 750 * S) l2 *
    Assn.list (p + 1000 * S) l3 * Assn.list (p + 1250 * S) l4 *
    Assn.list (p + 1500 * S) l5 * Assn.list (p + 1750 * S) l6 *
    (Assn.block (p + gL) (250 * S - gL) * Assn.block (p + 250 * S + F) (500 * S - F) *
     Assn.block (p + 750 * S + F) (250 * S - F) * Assn.block (p + 1000 * S + nF) (250 * S - nF) *
     Assn.block (p + 1250 * S + nF) (250 * S - nF) * Assn.block (p + 1500 * S + nF) (250 * S - nF) *
     Assn.block (p + 1750 * S + encL) (1001 * S - encL) * Assn.block (p + 2751 * S) (1760 * S)) ≤
    Assn.block p (4511 * S) := by
  calc _ ≤ Assn.block p gL * Assn.block (p + 250 * S) F * Assn.block (p + 750 * S) F *
        Assn.block (p + 1000 * S) nF * Assn.block (p + 1250 * S) nF *
        Assn.block (p + 1500 * S) nF * Assn.block (p + 1750 * S) encL * _ :=
        mul_le_mul7_pn (Assn.list_le_block h0) (Assn.list_le_block h1) (Assn.list_le_block h2)
          (Assn.list_le_block h3) (Assn.list_le_block h4) (Assn.list_le_block h5)
          (Assn.list_le_block h6)
    _ = (Assn.block p gL * Assn.block (p + gL) (250 * S - gL)) *
        (Assn.block (p + 250 * S) F * Assn.block (p + 250 * S + F) (500 * S - F)) *
        (Assn.block (p + 750 * S) F * Assn.block (p + 750 * S + F) (250 * S - F)) *
        (Assn.block (p + 1000 * S) nF * Assn.block (p + 1000 * S + nF) (250 * S - nF)) *
        (Assn.block (p + 1250 * S) nF * Assn.block (p + 1250 * S + nF) (250 * S - nF)) *
        (Assn.block (p + 1500 * S) nF * Assn.block (p + 1500 * S + nF) (250 * S - nF)) *
        (Assn.block (p + 1750 * S) encL * Assn.block (p + 1750 * S + encL) (1001 * S - encL)) *
        Assn.block (p + 2751 * S) (1760 * S) := interleave7_1_pn ..
    _ = Assn.block p (4511 * S) := by
        rw [block_merge_pn p gL (250 * S - gL) rfl, show gL + (250 * S - gL) = 250 * S by wr_omega,
          block_merge_pn (p + 250 * S) F (500 * S - F) rfl, show F + (500 * S - F) = 500 * S by wr_omega,
          block_merge_pn (p + 750 * S) F (250 * S - F) rfl, show F + (250 * S - F) = 250 * S by wr_omega,
          block_merge_pn (p + 1000 * S) nF (250 * S - nF) rfl, show nF + (250 * S - nF) = 250 * S by wr_omega,
          block_merge_pn (p + 1250 * S) nF (250 * S - nF) rfl, show nF + (250 * S - nF) = 250 * S by wr_omega,
          block_merge_pn (p + 1500 * S) nF (250 * S - nF) rfl, show nF + (250 * S - nF) = 250 * S by wr_omega,
          block_merge_pn (p + 1750 * S) encL (1001 * S - encL) rfl,
          show encL + (1001 * S - encL) = 1001 * S by wr_omega,
          block_merge_pn p (250 * S) (500 * S) rfl,
          block_merge_pn p (250 * S + 500 * S) (250 * S) (by wr_omega),
          block_merge_pn p (250 * S + 500 * S + 250 * S) (250 * S) (by wr_omega),
          block_merge_pn p (250 * S + 500 * S + 250 * S + 250 * S) (250 * S) (by wr_omega),
          block_merge_pn p (250 * S + 500 * S + 250 * S + 250 * S + 250 * S) (250 * S) (by wr_omega),
          block_merge_pn p (250 * S + 500 * S + 250 * S + 250 * S + 250 * S + 250 * S) (1001 * S) (by wr_omega),
          block_merge_pn p (250 * S + 500 * S + 250 * S + 250 * S + 250 * S + 250 * S + 1001 * S)
            (1760 * S) (by wr_omega)]
        congr 1; wr_omega

private theorem free_split_peelN_pn (p S : ℕ) :
    Assn.free p (4511 * S) =
      Assn.free p (250 * S) * Assn.free (p + 250 * S) (500 * S) *
      Assn.free (p + 750 * S) (250 * S) * Assn.free (p + 1000 * S) (250 * S) *
      Assn.free (p + 1250 * S) (250 * S) * Assn.free (p + 1500 * S) (250 * S) *
      Assn.free (p + 1750 * S) (1001 * S) * Assn.free (p + 2751 * S) (1760 * S) := by
  have h1 : 4511 * S = 250 * S + (500 * S + (250 * S + (250 * S +
      (250 * S + (250 * S + (1001 * S + 1760 * S)))))) := by wr_omega
  conv_lhs => rw [h1]
  repeat rw [Assn.free_add]
  have e1 : p + 250 * S + 500 * S = p + 750 * S := by wr_omega
  have e2 : p + 750 * S + 250 * S = p + 1000 * S := by wr_omega
  have e3 : p + 1000 * S + 250 * S = p + 1250 * S := by wr_omega
  have e4 : p + 1250 * S + 250 * S = p + 1500 * S := by wr_omega
  have e5 : p + 1500 * S + 250 * S = p + 1750 * S := by wr_omega
  have e6 : p + 1750 * S + 1001 * S = p + 2751 * S := by wr_omega
  rw [e1, e2, e3, e4, e5, e6]; simp only [Assn.free]; ac_rfl

private theorem pn_scr_le_pn (x : LcRunHostPeelNearIn) (S : ℕ)
    (hF : x.A_sph.F ≤ 250 * S) (hCap : x.capGam = 250 * S) :
    lcRunHostPeelNearScrSize x ≤ 1760 * S := by
  dsimp only [lcRunHostPeelNearScrSize]; wr_omega

private theorem pn_cost_le_pn (x : LcRunHostPeelNearIn) (S : ℕ)
    (hS : 1 ≤ S) (hF : x.A_sph.F ≤ 250 * S) (hG : x.Γ_top.length ≤ 250 * S) :
    lcRunHostPeelNearCost x + 300 ≤ 350000 * S := by
  dsimp only [lcRunHostPeelNearCost, lcPeelNearMapCost, peelMapSideCost, peelMapScanCost,
    peelMapBuildCost, markCycleFlagsCost, traceSideScanCost, alignCycleBySideCost,
    collectKeptFlagsCost, copyPeeledTablesCost, rewirePeelT1Cost]; wr_omega

private theorem doPeelNAux_meets {w : ℕ} {p : Program} {fn peelNearP : ℕ}
    (hproc : p.procs[fn]? = some (lcRunHostDoPeelN peelNearP))
    (hPN : Meets w p peelNearP ((lcRunHostPeelNearSpec w).withCost fun x _ =>
      lcRunHostPeelNearCost x)) :
    Meets w p fn ((doPeelNAuxSpec w).withCost fun x _ => 350000 * x.S) := by
  sep_enter x with hOk
  obtain ⟨hS_pos, hTopEq, hCapEq, hSphV, hSphChi, hSphFLe, hGamLen, hGtLt, hGtCyc, hGtLen,
    hNearFLe, hNearSideL, hNearOtnL, hDSpL,
    hSp14, hSp15, hSp16, hSp17, hSp35, hSp36, hSp44, hSp67,
    hSpD, hT0W, hT1W, hT2W, hLbW, hGFlW, hGOfW, hhpW, hnW, hw4⟩ := hOk
  have hSp14' : x.DSp[14]'(by wr_omega) = x.pSphT0 := getElem_eq_getD_pn (by wr_omega) hSp14
  have hSp15' : x.DSp[15]'(by wr_omega) = x.pSphT1 := getElem_eq_getD_pn (by wr_omega) hSp15
  have hSp16' : x.DSp[16]'(by wr_omega) = x.pSphT2 := getElem_eq_getD_pn (by wr_omega) hSp16
  have hSp17' : x.DSp[17]'(by wr_omega) = x.pSphLb := getElem_eq_getD_pn (by wr_omega) hSp17
  have hSp35' : x.DSp[35]'(by wr_omega) = x.pGamFlat := getElem_eq_getD_pn (by wr_omega) hSp35
  have hSp36' : x.DSp[36]'(by wr_omega) = x.pGamOffs := getElem_eq_getD_pn (by wr_omega) hSp36
  have hSp44' : x.DSp[44]'(by wr_omega) = x.pn.fOut := getElem_eq_getD_pn (by wr_omega) hSp44
  have hSp67' : x.DSp[67]'(by wr_omega) = x.pn.A_sph.F := getElem_eq_getD_pn (by wr_omega) hSp67
  clear hSp14 hSp15 hSp16 hSp17 hSp35 hSp36 hSp44 hSp67
  sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step
  subst hpBuf ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 htopIdx
  simp only [hSp14', hSp15', hSp16', hSp17', hSp67', hSp44', hSp35', hSp36']
  clear hSpD hDSpL hSp14' hSp15' hSp16' hSp17' hSp35' hSp36' hSp44' hSp67'
  have hpn_scrLe : lcRunHostPeelNearScrSize x.pn ≤ 1760 * x.S :=
    pn_scr_le_pn x.pn x.S hSphFLe hCapEq
  sep_apply (free_split_peelN_pn (x.hp + 38 + 1757 * x.S) x.S)
  have eN1 : x.hp + 38 + 1757 * x.S + 250 * x.S = x.hp + 38 + 2007 * x.S := by wr_omega
  have eN2 : x.hp + 38 + 1757 * x.S + 750 * x.S = x.hp + 38 + 2507 * x.S := by wr_omega
  have eN3 : x.hp + 38 + 1757 * x.S + 1000 * x.S = x.hp + 38 + 2757 * x.S := by wr_omega
  have eN4 : x.hp + 38 + 1757 * x.S + 1250 * x.S = x.hp + 38 + 3007 * x.S := by wr_omega
  have eN5 : x.hp + 38 + 1757 * x.S + 1500 * x.S = x.hp + 38 + 3257 * x.S := by wr_omega
  have eN6 : x.hp + 38 + 1757 * x.S + 1750 * x.S = x.hp + 38 + 3507 * x.S := by wr_omega
  have eN7 : x.hp + 38 + 1757 * x.S + 2751 * x.S = x.hp + 38 + 4508 * x.S := by wr_omega
  rw [eN1, eN2, eN3, eN4, eN5, eN6, eN7]
  sep_apply (free_split_le_pn (x.hp + 38 + 2007 * x.S)
    (x.pn.A_sph.F + x.pn.A_sph.F) (500 * x.S) (by wr_omega))
  sep_apply (free_split_le_pn (x.hp + 38 + 2507 * x.S) x.pn.A_sph.F (250 * x.S) hSphFLe)
  sep_apply (free_split_le_pn (x.hp + 38 + 2757 * x.S) x.pn.A_sph.F (250 * x.S) hSphFLe)
  sep_apply (free_split_le_pn (x.hp + 38 + 3007 * x.S) x.pn.A_sph.F (250 * x.S) hSphFLe)
  sep_apply (free_split_le_pn (x.hp + 38 + 3257 * x.S) x.pn.A_sph.F (250 * x.S) hSphFLe)
  sep_apply (free_split_le_pn (x.hp + 38 + 3507 * x.S) (1 + 4 * x.pn.A_sph.F) (1001 * x.S) (by wr_omega))
  sep_apply (free_split_le_pn (x.hp + 38 + 4508 * x.S)
    (lcRunHostPeelNearScrSize x.pn) (1760 * x.S) hpn_scrLe)
  sep_apply (show Assn.free (x.hp + 38 + 1757 * x.S) (250 * x.S) =
      Assn.free (x.hp + 38 + 1757 * x.S) x.pn.capGam by rw [hCapEq])
  have hTopLt : x.pn.topIdx < x.pn.Γ.length := by wr_omega
  have hGtCap : x.pn.Γ_top.length ≤ x.pn.capGam := by wr_omega
  have hGOfW' : x.pGamOffs + (x.pn.Γ.length + 1) < 2 ^ w := by wr_omega
  have hpF4 : x.pn.A_sph.F + 4 < 2 ^ w := by wr_omega
  have hpGamW : x.hp + 38 + 1757 * x.S + x.pn.capGam < 2 ^ w := by wr_omega
  have hpSideW : x.hp + 38 + 2007 * x.S + x.pn.A_sph.F + x.pn.A_sph.F < 2 ^ w := by wr_omega
  have hpOtnW : x.hp + 38 + 2507 * x.S + x.pn.A_sph.F < 2 ^ w := by wr_omega
  have hpNT0W : x.hp + 38 + 2757 * x.S + x.pn.A_sph.F < 2 ^ w := by wr_omega
  have hpNT1W : x.hp + 38 + 3007 * x.S + x.pn.A_sph.F < 2 ^ w := by wr_omega
  have hpNLbW : x.hp + 38 + 3257 * x.S + x.pn.A_sph.F < 2 ^ w := by wr_omega
  have hpMetaW : x.hp + 26 + 2 < 2 ^ w := by wr_omega
  have hpEncW : x.hp + 38 + 3507 * x.S + (1 + 4 * x.pn.A_sph.F) < 2 ^ w := by wr_omega
  have hpScrW : x.hp + 38 + 4508 * x.S + lcRunHostPeelNearScrSize x.pn < 2 ^ w := by wr_omega
  have hw2 : 2 < 2 ^ w := by wr_omega
  have h3n : 3 * x.n + 1 = x.pn.topIdx := hTopEq.symm
  have h250 : 250 * x.S = x.pn.capGam := hCapEq.symm
  rw [h3n, h250]
  sep_step from x.pn
  clear hT0W hT1W hT2W hLbW hGFlW hGOfW hGOfW' hSphV hSphChi hGtLt hGtCyc hTopLt hGtCap
    hpF4 hpGamW hpSideW hpOtnW hpNT0W hpNT1W hpNLbW hpMetaW hpEncW hpScrW hw2 hw4 hhpW hnW h3n h250
  subst fNF
  rw [hCapEq]
  sep_apply (free_le_block_pn (x.hp + 38 + 2007 * x.S + (x.pn.A_sph.F + x.pn.A_sph.F))
    (500 * x.S - (x.pn.A_sph.F + x.pn.A_sph.F)))
  sep_apply (free_le_block_pn (x.hp + 38 + 2507 * x.S + x.pn.A_sph.F) (250 * x.S - x.pn.A_sph.F))
  sep_apply (free_le_block_pn (x.hp + 38 + 2757 * x.S + x.pn.A_sph.F) (250 * x.S - x.pn.A_sph.F))
  sep_apply (free_le_block_pn (x.hp + 38 + 3007 * x.S + x.pn.A_sph.F) (250 * x.S - x.pn.A_sph.F))
  sep_apply (free_le_block_pn (x.hp + 38 + 3257 * x.S + x.pn.A_sph.F) (250 * x.S - x.pn.A_sph.F))
  sep_apply (free_le_block_pn (x.hp + 38 + 3507 * x.S + (1 + 4 * x.pn.A_sph.F))
    (1001 * x.S - (1 + 4 * x.pn.A_sph.F)))
  sep_apply (free_le_block_pn (x.hp + 38 + 4508 * x.S + lcRunHostPeelNearScrSize x.pn)
    (1760 * x.S - lcRunHostPeelNearScrSize x.pn))
  have hEL : x.pn.peel.1.encode.length ≤ 1 + 4 * x.pn.A_sph.F := by
    rw [glueNodeMap_encode_length]; wr_omega
  sep_apply (show Assn.block (x.hp + 38 + 2007 * x.S + x.pn.A_sph.F) x.pn.A_sph.F *
      Assn.block (x.hp + 38 + 2007 * x.S + (x.pn.A_sph.F + x.pn.A_sph.F))
        (500 * x.S - (x.pn.A_sph.F + x.pn.A_sph.F)) =
      Assn.block (x.hp + 38 + 2007 * x.S + x.pn.A_sph.F) (500 * x.S - x.pn.A_sph.F) by
    rw [block_merge_pn _ _ _ (by wr_omega)]; congr 1; wr_omega)
  sep_apply (show Assn.block (x.hp + 38 + 2757 * x.S + x.pn.peel.1.F)
        (x.pn.A_sph.F - x.pn.peel.1.F) *
      Assn.block (x.hp + 38 + 2757 * x.S + x.pn.A_sph.F) (250 * x.S - x.pn.A_sph.F) =
      Assn.block (x.hp + 38 + 2757 * x.S + x.pn.peel.1.F) (250 * x.S - x.pn.peel.1.F) by
    rw [block_merge_pn _ _ _ (by wr_omega)]; congr 1; wr_omega)
  sep_apply (show Assn.block (x.hp + 38 + 3007 * x.S + x.pn.peel.1.F)
        (x.pn.A_sph.F - x.pn.peel.1.F) *
      Assn.block (x.hp + 38 + 3007 * x.S + x.pn.A_sph.F) (250 * x.S - x.pn.A_sph.F) =
      Assn.block (x.hp + 38 + 3007 * x.S + x.pn.peel.1.F) (250 * x.S - x.pn.peel.1.F) by
    rw [block_merge_pn _ _ _ (by wr_omega)]; congr 1; wr_omega)
  sep_apply (show Assn.block (x.hp + 38 + 3257 * x.S + x.pn.peel.1.F)
        (x.pn.A_sph.F - x.pn.peel.1.F) *
      Assn.block (x.hp + 38 + 3257 * x.S + x.pn.A_sph.F) (250 * x.S - x.pn.A_sph.F) =
      Assn.block (x.hp + 38 + 3257 * x.S + x.pn.peel.1.F) (250 * x.S - x.pn.peel.1.F) by
    rw [block_merge_pn _ _ _ (by wr_omega)]; congr 1; wr_omega)
  sep_apply (show Assn.block (x.hp + 38 + 3507 * x.S + x.pn.peel.1.encode.length)
        (1 + 4 * x.pn.A_sph.F - x.pn.peel.1.encode.length) *
      Assn.block (x.hp + 38 + 3507 * x.S + (1 + 4 * x.pn.A_sph.F))
        (1001 * x.S - (1 + 4 * x.pn.A_sph.F)) =
      Assn.block (x.hp + 38 + 3507 * x.S + x.pn.peel.1.encode.length)
        (1001 * x.S - x.pn.peel.1.encode.length) by
    rw [block_merge_pn _ _ _ (by wr_omega)]; congr 1; wr_omega)
  sep_apply (show Assn.block (x.hp + 38 + 4508 * x.S) (lcRunHostPeelNearScrSize x.pn) *
      Assn.block (x.hp + 38 + 4508 * x.S + lcRunHostPeelNearScrSize x.pn)
        (1760 * x.S - lcRunHostPeelNearScrSize x.pn) =
      Assn.block (x.hp + 38 + 4508 * x.S) (1760 * x.S) by
    rw [block_merge_pn _ _ _ rfl]; congr 1; wr_omega)
  obtain ⟨junkN, hjEq, hjLe⟩ : ∃ J : Assn,
      (Assn.block (x.hp + 38 + 1757 * x.S + x.pn.Γ_top.length) (250 * x.S - x.pn.Γ_top.length) *
       Assn.block (x.hp + 38 + 2007 * x.S + x.pn.A_sph.F) (500 * x.S - x.pn.A_sph.F) *
       Assn.block (x.hp + 38 + 2507 * x.S + x.pn.A_sph.F) (250 * x.S - x.pn.A_sph.F) *
       Assn.block (x.hp + 38 + 2757 * x.S + x.pn.peel.1.F) (250 * x.S - x.pn.peel.1.F) *
       Assn.block (x.hp + 38 + 3007 * x.S + x.pn.peel.1.F) (250 * x.S - x.pn.peel.1.F) *
       Assn.block (x.hp + 38 + 3257 * x.S + x.pn.peel.1.F) (250 * x.S - x.pn.peel.1.F) *
       Assn.block (x.hp + 38 + 3507 * x.S + x.pn.peel.1.encode.length)
         (1001 * x.S - x.pn.peel.1.encode.length) *
       Assn.block (x.hp + 38 + 4508 * x.S) (1760 * x.S)) = J ∧
      Assn.list (x.hp + 38 + 1757 * x.S) x.pn.Γ_top *
      Assn.list (x.hp + 38 + 2007 * x.S) x.pn.peel.2.1 *
      Assn.list (x.hp + 38 + 2507 * x.S) x.pn.peel.2.2.1 *
      Assn.list (x.hp + 38 + 2757 * x.S) (tab x.pn.peel.1.F x.pn.peel.1.t0N) *
      Assn.list (x.hp + 38 + 3007 * x.S) (tab x.pn.peel.1.F x.pn.peel.1.t1N) *
      Assn.list (x.hp + 38 + 3257 * x.S) (tab x.pn.peel.1.F x.pn.peel.1.labN) *
      Assn.list (x.hp + 38 + 3507 * x.S) x.pn.peel.1.encode * J ≤
        Assn.block (x.hp + 38 + 1757 * x.S) (4511 * x.S) := by
    refine ⟨_, rfl, ?_⟩
    have hPack := peelN_pack_block (x.hp + 38 + 1757 * x.S) x.S x.pn.Γ_top.length x.pn.A_sph.F
      x.pn.peel.1.F x.pn.peel.1.encode.length x.pn.Γ_top x.pn.peel.2.1 x.pn.peel.2.2.1
      (tab x.pn.peel.1.F x.pn.peel.1.t0N) (tab x.pn.peel.1.F x.pn.peel.1.t1N)
      (tab x.pn.peel.1.F x.pn.peel.1.labN) x.pn.peel.1.encode
      rfl hNearSideL hNearOtnL (by simp) (by simp) (by simp) rfl
      hGtLen hSphFLe hNearFLe (by wr_omega)
    rw [eN1, eN2, eN3, eN4, eN5, eN6, eN7] at hPack
    exact hPack
  sep_apply hjEq
  have hCost : lcRunHostPeelNearCost x.pn + 300 ≤ 350000 * x.S :=
    pn_cost_le_pn x.pn x.S hS_pos hSphFLe hGtLen
  dsimp only [doPeelNAuxSpec]
  sep_run

/-! ## Bridge to `lcRunHostDoPeelNSpec` -/

attribute [local irreducible] letterCrossCropDet letterCrossRectDet letterCrossRefineDet
  letterCrossSphereDet letterCrossHostDet

private theorem meets_adapt_pn {α β : Type} {w : ℕ} {p : Program} {fn : ℕ} {S : Spec α} {S' : Spec β}
    (hS : Meets w p fn S)
    (H : ∀ y args h c, S'.pre y args h c →
      ∃ x, S.pre x args h c ∧ ∀ v, S.post x args v ≤ S'.post y args v) :
    Meets w p fn S' := by
  obtain ⟨body, hproc, ht⟩ := hS
  refine ⟨body, hproc, fun y args st ω h hf c hp hd hin hok hw => ?_⟩
  obtain ⟨hρ, hp⟩ := Assn.pure_mul_apply.mp hp
  obtain ⟨x, hx, hpost⟩ := H y args h c hp
  obtain ⟨o, st', k, h', c', hrun, hq, rest⟩ :=
    ht x args st ω h hf c (Assn.pure_mul_apply.mpr ⟨hρ, hx⟩) hd hin hok hw
  exact ⟨o, st', k, h', c', hrun, Assn.mul_le_mul_of_le (hpost _) le_rfl _ _ hq, rest⟩

private theorem list75_pn_getD
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24
     a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47
     a48 a49 a50 a51 a52 a53 a54 a55 a56 a57 a58 a59 a60 a61 a62 a63 a64 a65 a66 a67 a68 a69 a70
     a71 a72 a73 a74 : ℕ) :
    let L := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
      a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37,
      a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52, a53, a54, a55, a56,
      a57, a58, a59, a60, a61, a62, a63, a64, a65, a66, a67, a68, a69, a70, a71, a72, a73, a74]
    L.length = 75 ∧ L.getD 14 0 = a14 ∧ L.getD 15 0 = a15 ∧ L.getD 16 0 = a16 ∧
      L.getD 17 0 = a17 ∧ L.getD 35 0 = a35 ∧ L.getD 36 0 = a36 ∧
      L.getD 44 0 = a44 ∧ L.getD 67 0 = a67 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem lcRunHostSize_pos_pn (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    1 ≤ lcRunHostSize idx st := by
  unfold lcRunHostSize; dsimp only; wr_omega

private theorem pn_peel_eq_aux (sp : LetterCrossSphereDet) (n capGam : ℕ)
    (hft : sp.fOut < sp.A_sph.F) (hGamL : sp.Γ.length = 3 * n + 2) :
    ({ A_sph := sp.A_sph, Γ := sp.Γ, topIdx := 3 * n + 1,
       fOut := sp.fOut, hfOut := hft, capGam := capGam } : LcRunHostPeelNearIn).peel =
      if h : sp.fOut < sp.A_sph.F then
        lcPeelDet sp.A_sph (lcFlagsFin sp.A_sph (sp.Γ.getD (sp.Γ.length - 1) [])) ⟨sp.fOut, h⟩
      else (sp.A_sph, [], [], 0) := by
  have hsub : sp.Γ.length - 1 = 3 * n + 1 := by wr_omega
  simp only [LcRunHostPeelNearIn.peel, LcRunHostPeelNearIn.Γ_top, hft, ↓reduceDIte, hsub]

/-- Correctness and linear cost of `lcRunHostDoPeelN`. -/
public theorem lcRunHostDoPeelN_meets {w : ℕ} {p : Program} {fn peelNearP : ℕ}
    (hproc : p.procs[fn]? = some (lcRunHostDoPeelN peelNearP))
    (hPN : Meets w p peelNearP ((lcRunHostPeelNearSpec w).withCost fun x _ =>
      lcRunHostPeelNearCost x)) :
    Meets w p fn ((lcRunHostDoPeelNSpec w).withCost fun x _ => lcRunHostDoPeelNCost x.1 x.2.1) := by
  refine meets_adapt_pn (doPeelNAux_meets hproc hPN) fun ⟨idx, st, ptSp⟩ args h c hpre => ?_
  dsimp only [Spec.withCost, lcRunHostDoPeelNSpec, lcRunHostDoPeelNCost] at hpre ⊢
  obtain ⟨h1, h2, c1, c2, hdisj, hunion, hc, hsp, hcost⟩ := hpre
  simp only [Assn.iSup_apply] at hsp
  obtain ⟨hp, hpre'⟩ := hsp
  simp only [mul_assoc] at hpre'
  obtain ⟨⟨hargs, hFacts, hSpF, hhpW, hnW, hw4⟩, hmem⟩ := Assn.pure_mul_apply.mp hpre'
  wr_set cr := letterCrossCropDet idx
  wr_set rc2 := letterCrossRectDet idx cr st
  wr_set rf := letterCrossRefineDet cr rc2
  wr_set sp := letterCrossSphereDet idx cr rc2 rf
  wr_set S := lcRunHostSize idx st
  have hN := hFacts.hNear
  have hfOutLt : sp.fOut < sp.A_sph.F := hN.1
  have hGamLen : sp.Γ.length = 3 * idx.n + 2 := hN.2.2.2.2.1
  let pn : LcRunHostPeelNearIn :=
    { A_sph := sp.A_sph, Γ := sp.Γ, topIdx := 3 * idx.n + 1,
      fOut := sp.fOut, hfOut := hfOutLt, capGam := 250 * S }
  have hpnEq : pn.peel = lcRunHostNear idx st := by
    unfold lcRunHostNear
    exact pn_peel_eq_aux sp idx.n (250 * S) hfOutLt hGamLen
  let x : DoPeelNAuxIn :=
    { pn := pn, n := idx.n, S := S, DSp := lcRunSphereDesc idx st ptSp,
      pSpDesc := ptSp.pDesc, pSphT0 := ptSp.pSphT0, pSphT1 := ptSp.pSphT1,
      pSphT2 := ptSp.pSphT2, pSphLb := ptSp.pSphLb,
      pGamFlat := ptSp.pGamFlat, pGamOffs := ptSp.pGamOffs, hp := hp }
  refine ⟨x, ?_, fun v => ?_⟩
  · refine ⟨h1, h2, c1, c2, hdisj, hunion, hc, ?_, hcost⟩
    dsimp only [doPeelNAuxSpec]
    simp only [mul_assoc]
    refine Assn.pure_mul_apply.mpr ⟨⟨hargs, ?_⟩, hmem⟩
    have hDSp := list75_pn_getD (ptSp.pXb) (ptSp.pYb) (ptSp.pInG1) (ptSp.pInG2)
      (ptSp.pOmC) (ptSp.pLam) (ptSp.pW1Phi) (ptSp.pW1Nds) (ptSp.pS1Phi) (ptSp.pS1Nds)
      (ptSp.pW2Phi) (ptSp.pW2Nds) (ptSp.pS2Phi) (ptSp.pS2Nds)
      (ptSp.pSphT0) (ptSp.pSphT1) (ptSp.pSphT2) (ptSp.pSphLb)
      (ptSp.pSphNodeMask) (ptSp.pSphEdgeCell) (ptSp.pSphFace) (ptSp.pSphNp)
      (ptSp.pSphPF) (ptSp.pSphPO) (ptSp.pSphVF) (ptSp.pSphVO) (ptSp.pSphEF) (ptSp.pSphEO)
      (ptSp.pSphFA) (ptSp.pSphFB) (ptSp.pSphChord)
      (ptSp.pDVFlat) (ptSp.pDVOffs) (ptSp.pDEFlat) (ptSp.pDEOffs)
      (ptSp.pGamFlat) (ptSp.pGamOffs) (ptSp.pInVAll) (ptSp.pInEAll) (ptSp.pCoreEAll)
      (ptSp.pCoreVTop) (ptSp.pCoreETop) (sp.fa) (sp.fOpen) (sp.fOut)
      (sp.Xb.length) (sp.Yb.length) (sp.inG1.length) (sp.inG2.length) (sp.Ωc.length) (sp.Λ.length)
      (sp.W1.i1) (sp.W1.i2) (sp.W1.Φ.length) (sp.W1.nds.length)
      (sp.S1.i1) (sp.S1.i2) (sp.S1.Φ.length) (sp.S1.nds.length)
      (sp.W2.i1) (sp.W2.i2) (sp.W2.Φ.length) (sp.W2.nds.length)
      (sp.S2.i1) (sp.S2.i2) (sp.S2.Φ.length) (sp.S2.nds.length)
      (sp.A_sph.F) (sp.sphCells.length) ((sp.sphCells.map Cell.ports).flatten.length)
      ((sp.sphCells.map Cell.verts).flatten.length) ((sp.sphCells.map Cell.edges).flatten.length)
      ((sp.D.map Cycle.verts).flatten.length) ((sp.D.map Cycle.edges).flatten.length)
      (sp.Γ.flatten.length)
    refine ⟨lcRunHostSize_pos_pn idx st, rfl, rfl, hN.2.1, hN.2.2.1, hN.2.2.2.1, hGamLen,
      hN.2.2.2.2.2.1, hN.2.2.2.2.2.2.1, hN.2.2.2.2.2.2.2.1,
      hpnEq.symm ▸ hN.2.2.2.2.2.2.2.2.1,
      hpnEq.symm ▸ hN.2.2.2.2.2.2.2.2.2.2.2.1,
      hpnEq.symm ▸ hN.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hDSp.1, hDSp.2.1, hDSp.2.2.1, hDSp.2.2.2.1, hDSp.2.2.2.2.1,
      hDSp.2.2.2.2.2.1, hDSp.2.2.2.2.2.2.1, hDSp.2.2.2.2.2.2.2.1, hDSp.2.2.2.2.2.2.2.2,
      hSpF.1,
      hSpF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hSpF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hSpF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hSpF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hSpF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hSpF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hhpW, hnW, hw4⟩
  · intro h' c' hq
    simp only [doPeelNAuxSpec, Assn.iSup_apply] at hq ⊢
    obtain ⟨junkN, hq⟩ := hq
    refine ⟨hp, junkN, ?_⟩
    dsimp only [x, pn] at hq
    rw [hpnEq] at hq
    exact hq
