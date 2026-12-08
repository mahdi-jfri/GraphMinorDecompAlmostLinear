module

public import MinorDecomp.Nest.L107ChildPeelAlgoTwo
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Combined 1-Cut / 2-Cut Sphere Peeling Driver (`L107ChildPeelAlgoMain`)

Composes `l107PeelTwoP1` and `l107PeelTwoP2` into `l107PeelTwoCut`, and dispatches between 1-cut
(`m = 0`) and 2-cut (`m > 0`) sphere peeling in `l107ChildPeel1Or2`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wall

@[expose] public section

/-- 2-cut sphere peeling (`m > 0`) composing `l107PeelTwoP1` and `l107PeelTwoP2`. -/
wram_def l107PeelTwoCut (p1P p2P : ℕ)
    (t0, t1, t2, lb, F, topCyc, topLen, fOpen, fOut, mCyc, mLen,
     outM, inTop, otn, nt0, nt1, nt2, nlab, res, scratch) {
  side1 := scratch
  otn1 := side1 + F + F
  t01 := otn1 + F
  t11 := t01 + F
  t21 := t11 + F
  lab1 := t21 + F
  liftTop := lab1 + F
  scr1 := liftTop + topLen
  scr2 := scr1 + F + F + mLen
  F1 := p1P(t0, t1, t2, lb, F, topCyc, topLen, fOut, mCyc, mLen,
    side1, otn1, t01, t11, t21, lab1, liftTop, res, scr1)
  tmp := p2P(t0, t1, t2, F, topCyc, topLen, fOpen,
    t01, t11, t21, lab1, F1, liftTop, side1, otn1,
    outM, inTop, otn, nt0, nt1, nt2, nlab, res, scr2)
  return 0
}

def l107PeelTwoCutCost (F topLen mLen : ℕ) : ℕ :=
  l107PeelTwoP1Cost F topLen mLen + l107PeelTwoP2Cost F topLen + 120

def l107PeelTwoCutSpec (w : ℕ) : Spec L107PeelInput where
  pre := fun s args =>
    let F := s.B.M.F
    let topCyc := s.B.Γ (BandSphere.top s.n)
    let mW := s.mCycWords
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pTop : ℕ) (pMCyc : ℕ)
      (pOutM : ℕ) (pInTop : ℕ) (pOTN : ℕ)
      (pNT0 : ℕ) (pNT1 : ℕ) (pNT2 : ℕ) (pNLab : ℕ) (pRes : ℕ) (pScr : ℕ),
      ⌜args = [pT0, pT1, pT2, pLab, F, pTop, topCyc.length, s.B.fOpen.1, s.B.fOut.1,
               pMCyc, mW.length, pOutM, pInTop, pOTN, pNT0, pNT1, pNT2, pNLab, pRes, pScr] ∧
        s.m ≠ 0 ∧ 2 < 2 ^ w ∧
        pT0 + F < 2 ^ w ∧ pT1 + F < 2 ^ w ∧ pT2 + F < 2 ^ w ∧ pLab + F < 2 ^ w ∧
        pTop + topCyc.length < 2 ^ w ∧ pMCyc + mW.length < 2 ^ w ∧
        pOutM + F < 2 ^ w ∧ pInTop + F < 2 ^ w ∧ pOTN + F < 2 ^ w ∧
        pNT0 + F < 2 ^ w ∧ pNT1 + F < 2 ^ w ∧ pNT2 + F < 2 ^ w ∧ pNLab + F < 2 ^ w ∧
        pRes + 3 < 2 ^ w ∧ pScr + l107PeelTwoScratch F topCyc.length mW.length < 2 ^ w⌝ *
      Assn.list pT0 (mapT0Table s.B.M.toMap) * Assn.list pT1 (mapT1Table s.B.M.toMap) *
      Assn.list pT2 (mapT2Table s.B.M.toMap) * Assn.list pLab (nodeMapLabEnc s.B.M) *
      Assn.list pTop (topCyc.map Fin.val) * Assn.list pMCyc mW *
      Assn.free pOutM F * Assn.free pInTop F * Assn.free pOTN F *
      Assn.free pNT0 F * Assn.free pNT1 F * Assn.free pNT2 F * Assn.free pNLab F *
      Assn.free pRes 3 * Assn.free pScr (l107PeelTwoScratch F topCyc.length mW.length)
  post := fun s args ret =>
    let F := s.B.M.F
    let topCyc := s.B.Γ (BandSphere.top s.n)
    let mW := s.mCycWords
    let M_c := s.B.l107PeelMap s.m s.hm
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pTop : ℕ) (pMCyc : ℕ)
      (pOutM : ℕ) (pInTop : ℕ) (pOTN : ℕ)
      (pNT0 : ℕ) (pNT1 : ℕ) (pNT2 : ℕ) (pNLab : ℕ) (pRes : ℕ) (pScr : ℕ)
      (outM : List ℕ) (inTop : List ℕ) (otn : List ℕ),
      ⌜args = [pT0, pT1, pT2, pLab, F, pTop, topCyc.length, s.B.fOpen.1, s.B.fOut.1,
               pMCyc, mW.length, pOutM, pInTop, pOTN, pNT0, pNT1, pNT2, pNLab, pRes, pScr] ∧
        ret = 0 ∧
        outM.length = F ∧ (∀ z : Fin F, outM.getD z.1 0 = 1 ↔ s.B.outM s.m z) ∧
        (∀ z < F, outM.getD z 0 = 0 ∨ outM.getD z 0 = 1) ∧
        inTop.length = F ∧ (∀ z : Fin F, inTop.getD z.1 0 = 1 ↔ s.B.inTop z) ∧
        (∀ z < F, inTop.getD z 0 = 0 ∨ inTop.getD z 0 = 1) ∧
        L107PeelOtnValid s otn⌝ *
      Assn.list pT0 (mapT0Table s.B.M.toMap) * Assn.list pT1 (mapT1Table s.B.M.toMap) *
      Assn.list pT2 (mapT2Table s.B.M.toMap) * Assn.list pLab (nodeMapLabEnc s.B.M) *
      Assn.list pTop (topCyc.map Fin.val) * Assn.list pMCyc mW *
      Assn.list pOutM outM * Assn.list pInTop inTop * Assn.list pOTN otn *
      Assn.list pNT0 (mapT0Table M_c.toMap) * Assn.free (pNT0 + M_c.F) (F - M_c.F) *
      Assn.list pNT1 (mapT1Table M_c.toMap) * Assn.free (pNT1 + M_c.F) (F - M_c.F) *
      Assn.list pNT2 (mapT2Table M_c.toMap) * Assn.free (pNT2 + M_c.F) (F - M_c.F) *
      Assn.list pNLab (nodeMapLabEnc M_c) * Assn.free (pNLab + M_c.F) (F - M_c.F) *
      Assn.list pRes [M_c.F, (s.B.l107PeelOuterF s.m s.hm).1, (s.B.l107PeelCenterF s.m s.hm).1] *
      Assn.block pScr (l107PeelTwoScratch F topCyc.length mW.length)

end

private lemma l107_free_split_two (p F topLen mLen : ℕ) :
    Assn.free p (l107PeelTwoScratch F topLen mLen) =
      Assn.free p (F + F) * Assn.free (p + F + F) F * Assn.free (p + F + F + F) F *
      Assn.free (p + F + F + F + F) F * Assn.free (p + F + F + F + F + F) F *
      Assn.free (p + F + F + F + F + F + F) F *
      Assn.free (p + F + F + F + F + F + F + F) topLen *
      Assn.free (p + F + F + F + F + F + F + F + topLen) (2 * F + mLen) *
      Assn.free (p + F + F + F + F + F + F + F + topLen + F + F + mLen) (8 * F + topLen) := by
  have h1 : l107PeelTwoScratch F topLen mLen =
      (F + F) + (F + (F + (F + (F + (F + (topLen + ((2 * F + mLen) + (8 * F + topLen)))))))) := by
    unfold l107PeelTwoScratch; wr_omega
  rw [h1, l107_free_split p (F + F), l107_free_split (p + (F + F)) F,
      l107_free_split (p + (F + F) + F) F, l107_free_split (p + (F + F) + F + F) F,
      l107_free_split (p + (F + F) + F + F + F) F, l107_free_split (p + (F + F) + F + F + F + F) F,
      l107_free_split (p + (F + F) + F + F + F + F + F) topLen,
      l107_free_split (p + (F + F) + F + F + F + F + F + topLen) (2 * F + mLen)]
  have h2 : p + F + F + F + F + F + F + F + topLen + 2 * F + mLen =
      p + F + F + F + F + F + F + F + topLen + F + F + mLen := by wr_omega
  simp only [← Nat.add_assoc, mul_assoc]
  rw [h2]

private lemma l107_two_blk_F {F F1 : ℕ} (hF1 : F1 ≤ F) (a : ℕ) (L : List ℕ) (hL : L.length = F1) :
    Assn.list a L * Assn.free (a + F1) (F - F1) ≤ Assn.block a F := by
  calc _ ≤ Assn.block a F1 * Assn.block (a + F1) (F - F1) :=
        Assn.mul_le_mul_of_le (Assn.list_le_block hL) (Assn.free_le_block _ _)
    _ = Assn.block a F := by rw [l107_block_merge, show F1 + (F - F1) = F by wr_omega]

private lemma l107_two_blk_merge_10 (pScr F topLen mLen : ℕ) :
    Assn.block pScr F * Assn.block (pScr + F) F * Assn.block (pScr + F + F) F *
    Assn.block (pScr + F + F + F) F * Assn.block (pScr + F + F + F + F) F *
    Assn.block (pScr + F + F + F + F + F) F * Assn.block (pScr + F + F + F + F + F + F) F *
    Assn.block (pScr + F + F + F + F + F + F + F) topLen *
    Assn.block (pScr + F + F + F + F + F + F + F + topLen) (2 * F + mLen) *
    Assn.block (pScr + F + F + F + F + F + F + F + topLen + F + F + mLen) (8 * F + topLen) =
    Assn.block pScr (l107PeelTwoScratch F topLen mLen) := by
  rw [l107_block_merge,
      show pScr + F + F = pScr + (F + F) by wr_omega, l107_block_merge,
      show pScr + (F + F) + F = pScr + (F + F + F) by wr_omega, l107_block_merge,
      show pScr + (F + F + F) + F = pScr + (F + F + F + F) by wr_omega, l107_block_merge,
      show pScr + (F + F + F + F) + F = pScr + (F + F + F + F + F) by wr_omega, l107_block_merge,
      show pScr + (F + F + F + F + F) + F = pScr + (F + F + F + F + F + F) by wr_omega, l107_block_merge,
      show pScr + (F + F + F + F + F + F) + F = pScr + (F + F + F + F + F + F + F) by wr_omega, l107_block_merge,
      show pScr + (F + F + F + F + F + F + F) + topLen =
        pScr + (F + F + F + F + F + F + F + topLen) by wr_omega, l107_block_merge,
      show pScr + (F + F + F + F + F + F + F + topLen) + F + F + mLen =
        pScr + (F + F + F + F + F + F + F + topLen + (2 * F + mLen)) by wr_omega, l107_block_merge]
  congr 1; unfold l107PeelTwoScratch; wr_omega

public theorem l107PeelTwoCut_meets {w : ℕ} {p : Program} {f p1P p2P : ℕ}
    (hp : p.procs[f]? = some (l107PeelTwoCut p1P p2P))
    (hP1 : Meets w p p1P ((l107PeelTwoP1Spec w).withCost fun s _ =>
      l107PeelTwoP1Cost s.B.M.F (s.B.Γ (BandSphere.top s.n)).length s.mCycWords.length))
    (hP2 : Meets w p p2P ((l107PeelTwoP2Spec w).withCost fun x _ =>
      l107PeelTwoP2Cost x.base.B.M.F (x.base.B.Γ (BandSphere.top x.base.n)).length)) :
    Meets w p f ((l107PeelTwoCutSpec w).withCost fun s _ =>
      l107PeelTwoCutCost s.B.M.F (s.B.Γ (BandSphere.top s.n)).length s.mCycWords.length) := by
  sep_enter s with hm0 hw2 hpT0 hpT1 hpT2 hpLab hpTop hpMCyc hpOutM hpInTop hpOTN hpNT0 hpNT1 hpNT2 hpNLab hpRes hpScr
  dsimp only [l107PeelTwoCutCost] at *
  dsimp only [l107PeelTwoScratch] at hpScr
  let F := s.B.M.F
  let topCyc := s.B.Γ (BandSphere.top s.n)
  let mLen := s.mCycWords.length
  sep_apply (l107_free_split_two pScr F topCyc.length mLen)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  subst otn1 t01 t11 t21 lab1 liftTop scr1 scr2
  let hm1 := s.hm1
  sep_step from s
  have hs1L : side1.length = F := by assumption
  have hs1Iff : ∀ z : Fin F, side1.getD z.1 0 = 1 ↔ s.B.outM s.m z := by assumption
  have hs1B : ∀ z < F, side1.getD z 0 = 0 ∨ side1.getD z 0 = 1 := by assumption
  have ho1L : otn1.length = F := by assumption
  try subst F1
  have hF1_le : (s.B.l107Peel1Map s.m hm1).F ≤ F :=
    keptFlagsBySide_length_le s.B.M.toMap (s.B.l107Peel1Side s.m hm1)
  sep_step from (⟨s, hm0, side1, otn1⟩ : L107PeelP2Input)
  have hlen_lift : ((s.B.l107Peel1Top s.m hm1).map Fin.val).length = topCyc.length := by
    rw [List.length_map]; exact List.length_map _
  have ht01L := mapT0Table_length (s.B.l107Peel1Map s.m hm1).toMap
  have ht11L := mapT1Table_length (s.B.l107Peel1Map s.m hm1).toMap
  have ht21L := mapT2Table_length (s.B.l107Peel1Map s.m hm1).toMap
  have hlb1L := nodeMapLabEnc_length (s.B.l107Peel1Map s.m hm1)
  sep_apply (Assn.list_le_block (a := pScr) hs1L)
  sep_apply (Assn.list_le_block (a := pScr + F + F) ho1L)
  sep_apply (l107_two_blk_F hF1_le (pScr + F + F + F) (mapT0Table (s.B.l107Peel1Map s.m hm1).toMap) ht01L)
  sep_apply (l107_two_blk_F hF1_le (pScr + F + F + F + F) (mapT1Table (s.B.l107Peel1Map s.m hm1).toMap) ht11L)
  sep_apply (l107_two_blk_F hF1_le (pScr + F + F + F + F + F) (mapT2Table (s.B.l107Peel1Map s.m hm1).toMap) ht21L)
  sep_apply (l107_two_blk_F hF1_le (pScr + F + F + F + F + F + F) (nodeMapLabEnc (s.B.l107Peel1Map s.m hm1)) hlb1L)
  sep_apply (Assn.list_le_block (a := pScr + F + F + F + F + F + F + F) hlen_lift)
  sep_apply (l107_two_blk_merge_10 pScr F topCyc.length mLen)
  sep_run

@[expose] public section

/-- Combined 1-cut (`m = 0`) / 2-cut (`m > 0`) sphere peeling driver. -/
wram_def l107ChildPeel1Or2 (oneP twoP : ℕ)
    (t0, t1, t2, lb, F, topCyc, topLen, fOpen, fOut, m, mCyc, mLen,
     outM, inTop, otn, nt0, nt1, nt2, nlab, res, scratch) {
  if m == 0 {
    tmp := oneP(t0, t1, t2, lb, F, topCyc, topLen, fOpen,
      outM, inTop, otn, nt0, nt1, nt2, nlab, res, scratch)
  } else {
    tmp := twoP(t0, t1, t2, lb, F, topCyc, topLen, fOpen, fOut, mCyc, mLen,
      outM, inTop, otn, nt0, nt1, nt2, nlab, res, scratch)
  }
  return 0
}

def l107ChildPeel1Or2Cost (F topLen mLen : ℕ) : ℕ :=
  l107PeelTwoCutCost F topLen mLen + 40

def l107ChildPeel1Or2Spec (w : ℕ) : Spec L107PeelInput where
  pre := fun s args =>
    let F := s.B.M.F
    let topCyc := s.B.Γ (BandSphere.top s.n)
    let mW := s.mCycWords
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pTop : ℕ) (pMCyc : ℕ)
      (pOutM : ℕ) (pInTop : ℕ) (pOTN : ℕ)
      (pNT0 : ℕ) (pNT1 : ℕ) (pNT2 : ℕ) (pNLab : ℕ) (pRes : ℕ) (pScr : ℕ),
      ⌜args = [pT0, pT1, pT2, pLab, F, pTop, topCyc.length, s.B.fOpen.1, s.B.fOut.1,
               s.m, pMCyc, mW.length, pOutM, pInTop, pOTN, pNT0, pNT1, pNT2, pNLab, pRes, pScr] ∧
        2 < 2 ^ w ∧
        pT0 + F < 2 ^ w ∧ pT1 + F < 2 ^ w ∧ pT2 + F < 2 ^ w ∧ pLab + F < 2 ^ w ∧
        pTop + topCyc.length < 2 ^ w ∧ pMCyc + mW.length < 2 ^ w ∧
        pOutM + F < 2 ^ w ∧ pInTop + F < 2 ^ w ∧ pOTN + F < 2 ^ w ∧
        pNT0 + F < 2 ^ w ∧ pNT1 + F < 2 ^ w ∧ pNT2 + F < 2 ^ w ∧ pNLab + F < 2 ^ w ∧
        pRes + 3 < 2 ^ w ∧ pScr + l107PeelTwoScratch F topCyc.length mW.length < 2 ^ w⌝ *
      Assn.list pT0 (mapT0Table s.B.M.toMap) * Assn.list pT1 (mapT1Table s.B.M.toMap) *
      Assn.list pT2 (mapT2Table s.B.M.toMap) * Assn.list pLab (nodeMapLabEnc s.B.M) *
      Assn.list pTop (topCyc.map Fin.val) * Assn.list pMCyc mW *
      Assn.free pOutM F * Assn.free pInTop F * Assn.free pOTN F *
      Assn.free pNT0 F * Assn.free pNT1 F * Assn.free pNT2 F * Assn.free pNLab F *
      Assn.free pRes 3 * Assn.free pScr (l107PeelTwoScratch F topCyc.length mW.length)
  post := fun s args ret =>
    let F := s.B.M.F
    let topCyc := s.B.Γ (BandSphere.top s.n)
    let mW := s.mCycWords
    let M_c := s.B.l107PeelMap s.m s.hm
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pTop : ℕ) (pMCyc : ℕ)
      (pOutM : ℕ) (pInTop : ℕ) (pOTN : ℕ)
      (pNT0 : ℕ) (pNT1 : ℕ) (pNT2 : ℕ) (pNLab : ℕ) (pRes : ℕ) (pScr : ℕ)
      (outM : List ℕ) (inTop : List ℕ) (otn : List ℕ),
      ⌜args = [pT0, pT1, pT2, pLab, F, pTop, topCyc.length, s.B.fOpen.1, s.B.fOut.1,
               s.m, pMCyc, mW.length, pOutM, pInTop, pOTN, pNT0, pNT1, pNT2, pNLab, pRes, pScr] ∧
        ret = 0 ∧
        outM.length = F ∧ (∀ z : Fin F, outM.getD z.1 0 = 1 ↔ s.B.outM s.m z) ∧
        (∀ z < F, outM.getD z 0 = 0 ∨ outM.getD z 0 = 1) ∧
        inTop.length = F ∧ (∀ z : Fin F, inTop.getD z.1 0 = 1 ↔ s.B.inTop z) ∧
        (∀ z < F, inTop.getD z 0 = 0 ∨ inTop.getD z 0 = 1) ∧
        L107PeelOtnValid s otn⌝ *
      Assn.list pT0 (mapT0Table s.B.M.toMap) * Assn.list pT1 (mapT1Table s.B.M.toMap) *
      Assn.list pT2 (mapT2Table s.B.M.toMap) * Assn.list pLab (nodeMapLabEnc s.B.M) *
      Assn.list pTop (topCyc.map Fin.val) * Assn.list pMCyc mW *
      Assn.list pOutM outM * Assn.list pInTop inTop * Assn.list pOTN otn *
      Assn.list pNT0 (mapT0Table M_c.toMap) * Assn.free (pNT0 + M_c.F) (F - M_c.F) *
      Assn.list pNT1 (mapT1Table M_c.toMap) * Assn.free (pNT1 + M_c.F) (F - M_c.F) *
      Assn.list pNT2 (mapT2Table M_c.toMap) * Assn.free (pNT2 + M_c.F) (F - M_c.F) *
      Assn.list pNLab (nodeMapLabEnc M_c) * Assn.free (pNLab + M_c.F) (F - M_c.F) *
      Assn.list pRes [M_c.F, (s.B.l107PeelOuterF s.m s.hm).1, (s.B.l107PeelCenterF s.m s.hm).1] *
      Assn.block pScr (l107PeelTwoScratch F topCyc.length mW.length)

end

public theorem l107ChildPeel1Or2_meets {w : ℕ} {p : Program} {f oneP twoP : ℕ}
    (hp : p.procs[f]? = some (l107ChildPeel1Or2 oneP twoP))
    (hOne : Meets w p oneP ((l107PeelOneCutSpec w).withCost fun s _ =>
      l107PeelOneCutCost s.B.M.F (s.B.Γ (BandSphere.top s.n)).length))
    (hTwo : Meets w p twoP ((l107PeelTwoCutSpec w).withCost fun s _ =>
      l107PeelTwoCutCost s.B.M.F (s.B.Γ (BandSphere.top s.n)).length s.mCycWords.length)) :
    Meets w p f ((l107ChildPeel1Or2Spec w).withCost fun s _ =>
      l107ChildPeel1Or2Cost s.B.M.F (s.B.Γ (BandSphere.top s.n)).length s.mCycWords.length) := by
  sep_enter s with hw2 hpT0 hpT1 hpT2 hpLab hpTop hpMCyc hpOutM hpInTop hpOTN hpNT0 hpNT1 hpNT2 hpNLab hpRes hpScr
  have hle_scr : l107PeelOneScratch s.B.M.F (s.B.Γ (BandSphere.top s.n)).length ≤
      l107PeelTwoScratch s.B.M.F (s.B.Γ (BandSphere.top s.n)).length s.mCycWords.length := by
    unfold l107PeelOneScratch l107PeelTwoScratch; wr_omega
  have hle_cost : l107PeelOneCutCost s.B.M.F (s.B.Γ (BandSphere.top s.n)).length + 30 ≤
      l107ChildPeel1Or2Cost s.B.M.F (s.B.Γ (BandSphere.top s.n)).length s.mCycWords.length := by
    unfold l107ChildPeel1Or2Cost l107PeelTwoCutCost l107PeelTwoP1Cost l107PeelTwoP2Cost
      l107PeelOneCutCost l107FillAndCopyCost l107CopyComposeCost
    wr_omega
  sep_step
  · have hsp : Assn.free pScr (l107PeelTwoScratch s.B.M.F (s.B.Γ (BandSphere.top s.n)).length s.mCycWords.length) =
        Assn.free pScr (l107PeelOneScratch s.B.M.F (s.B.Γ (BandSphere.top s.n)).length) *
        Assn.free (pScr + l107PeelOneScratch s.B.M.F (s.B.Γ (BandSphere.top s.n)).length)
          (l107PeelTwoScratch s.B.M.F (s.B.Γ (BandSphere.top s.n)).length s.mCycWords.length -
            l107PeelOneScratch s.B.M.F (s.B.Γ (BandSphere.top s.n)).length) := by
      rw [← l107_free_split]; congr 1; wr_omega
    sep_apply hsp
    sep_step from s
    have hmg : Assn.block pScr (l107PeelOneScratch s.B.M.F (s.B.Γ (BandSphere.top s.n)).length) *
        Assn.free (pScr + l107PeelOneScratch s.B.M.F (s.B.Γ (BandSphere.top s.n)).length)
          (l107PeelTwoScratch s.B.M.F (s.B.Γ (BandSphere.top s.n)).length s.mCycWords.length -
            l107PeelOneScratch s.B.M.F (s.B.Γ (BandSphere.top s.n)).length) ≤
        Assn.block pScr (l107PeelTwoScratch s.B.M.F (s.B.Γ (BandSphere.top s.n)).length s.mCycWords.length) := by
      calc _ ≤ Assn.block pScr (l107PeelOneScratch s.B.M.F (s.B.Γ (BandSphere.top s.n)).length) *
            Assn.block (pScr + l107PeelOneScratch s.B.M.F (s.B.Γ (BandSphere.top s.n)).length)
              (l107PeelTwoScratch s.B.M.F (s.B.Γ (BandSphere.top s.n)).length s.mCycWords.length -
                l107PeelOneScratch s.B.M.F (s.B.Γ (BandSphere.top s.n)).length) :=
            Assn.mul_le_mul_of_le le_rfl (Assn.free_le_block _ _)
        _ = _ := by rw [l107_block_merge]; congr 1; wr_omega
    sep_apply hmg
    sep_run
  · dsimp only [l107ChildPeel1Or2Cost]
    sep_step from s
    sep_run

end MinorDecomp
