module

public import MinorDecomp.Dyn.WramShallowRakePass

/-!
# Compress Application Pass (`[BH98, Lemma 2.2]`)

Verifies the Compress sweep (`rcApplyCompStep`, `rcApplyCompPass`) in `O(alive · (B0 + 1) + 1)`
time, split from `WramShallowRakePass.lean` so each file compiles in under 30 seconds.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std

section WramCompPass

/-- Checks `role[u] == 3` and, if so, executes `compOneP` at `(u, partner[u], nextOut)`, returning
`nextOut + 1`; otherwise returns `nextOut` (`O(B0 + 1)`). -/
wram_def rcApplyCompStep (compOneP : ℕ)
    (pRole, pPartner, pCPar, pCLeft, pCRight, pOutNode, pTopBL, pBotBL, pTopBag, pBotBag,
     pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, pTmp, m, capOut, B0, u, nextOut) {
  ru := mem[pRole + u]
  if ru == 3 {
    v := mem[pPartner + u]
    _r := compOneP(pCPar, pCLeft, pCRight, pOutNode, pTopBL, pBotBL, pTopBag, pBotBag,
                   pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, pTmp, m, capOut, B0, u, v, nextOut)
    return nextOut + 1
  }
  return nextOut
}

def rcApplyCompStepSpec (ws : ℕ) : Spec RcRakeStepIn where
  pre := fun d args =>
    ⨆ (pRole : ℕ) (pPartner : ℕ) (pCPar : ℕ) (pCLeft : ℕ) (pCRight : ℕ) (pOutNode : ℕ)
      (pTopBL : ℕ) (pBotBL : ℕ) (pTopBag : ℕ) (pBotBag : ℕ)
      (pOutPar : ℕ) (pOutLeft : ℕ) (pOutRight : ℕ) (pOutBL : ℕ) (pOutBag : ℕ) (pTmp : ℕ),
      ⌜args = [pRole, pPartner, pCPar, pCLeft, pCRight, pOutNode, pTopBL, pBotBL, pTopBag, pBotBag,
               pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, pTmp, d.m, d.capOut, d.B0, d.p, d.st.nextOut] ∧
        d.p < d.m ∧ d.role.length = d.m ∧ d.partner.length = d.m ∧
        d.topBL.length = d.m ∧ d.topBag.length = d.m * d.B0 ∧
        (∀ x < d.m, d.topBL.getD x 0 ≤ d.B0 ∧
          ((flatRow d.topBag d.B0 x).take (d.topBL.getD x 0)).Pairwise (· < ·)) ∧
        RcPassStateOk d.m d.capOut d.B0 d.st ∧
        (d.role.getD d.p 0 = 3 → d.partner.getD d.p d.m < d.m ∧ d.p ≠ d.partner.getD d.p d.m ∧ d.st.nextOut < d.capOut) ∧
        2 * d.B0 ≤ d.capTmp ∧
        d.m * d.B0 + d.capOut * (3 * d.B0) + d.capTmp + 3 * d.B0 + 64 < 2 ^ ws⌝ *
      Assn.list pRole d.role * Assn.list pPartner d.partner * Assn.list pCPar d.st.cPar *
      Assn.list pCLeft d.st.cLeft * Assn.list pCRight d.st.cRight * Assn.list pOutNode d.st.outNode *
      Assn.list pTopBL d.topBL * Assn.list pBotBL d.st.botBL *
      Assn.list pTopBag d.topBag * Assn.list pBotBag d.st.botBag *
      Assn.list pOutPar d.st.out.outPar * Assn.list pOutLeft d.st.out.outLeft *
      Assn.list pOutRight d.st.out.outRight * Assn.list pOutBL d.st.out.outBL *
      Assn.list pOutBag d.st.out.outBag * Assn.block pTmp d.capTmp
  post := fun d args nxt =>
    ⨆ (pRole : ℕ) (pPartner : ℕ) (pCPar : ℕ) (pCLeft : ℕ) (pCRight : ℕ) (pOutNode : ℕ)
      (pTopBL : ℕ) (pBotBL : ℕ) (pTopBag : ℕ) (pBotBag : ℕ)
      (pOutPar : ℕ) (pOutLeft : ℕ) (pOutRight : ℕ) (pOutBL : ℕ) (pOutBag : ℕ) (pTmp : ℕ),
      let st' := rcCompApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st
      ⌜args = [pRole, pPartner, pCPar, pCLeft, pCRight, pOutNode, pTopBL, pBotBL, pTopBag, pBotBag,
               pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, pTmp, d.m, d.capOut, d.B0, d.p, d.st.nextOut] ∧
        nxt = st'.nextOut⌝ *
      Assn.list pRole d.role * Assn.list pPartner d.partner * Assn.list pCPar st'.cPar *
      Assn.list pCLeft st'.cLeft * Assn.list pCRight st'.cRight * Assn.list pOutNode st'.outNode *
      Assn.list pTopBL d.topBL * Assn.list pBotBL st'.botBL *
      Assn.list pTopBag d.topBag * Assn.list pBotBag st'.botBag *
      Assn.list pOutPar st'.out.outPar * Assn.list pOutLeft st'.out.outLeft *
      Assn.list pOutRight st'.out.outRight * Assn.list pOutBL st'.out.outBL *
      Assn.list pOutBag st'.out.outBag * Assn.block pTmp d.capTmp

set_option maxHeartbeats 500000 in
theorem rcApplyCompStep_meets {ws : ℕ} {prog : Program} {f compOneP : ℕ} {Tcmp : ℕ → ℕ}
    (hp : prog.procs[f]? = some (rcApplyCompStep compOneP))
    (hcmp : Meets ws prog compOneP ((rcApplyCompOneSpec ws).withCost fun d _ => Tcmp d.B0)) :
    Meets ws prog f ((rcApplyCompStepSpec ws).withCost fun d _ => Tcmp d.B0 + 60) := by
  sep_enter d with hu_m hrl hpl htbl htbag htop_ok hst_ok hpart htmp hws
  sep_words
  have hru_get : d.role[d.p]'(by wr_omega) = d.role.getD d.p 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hpr_u : pRole + d.p < 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_step -- ru := mem[pRole + u]
  have hru1 : ru = d.role.getD d.p 0 := by rw [hru, hru_get]
  subst hru1
  sep_step -- if ru == 3
  · have hr3 : d.role.getD d.p 0 = 3 := hcond
    obtain ⟨hv_m, hne, hnxt⟩ := hpart hr3
    wr_set v := d.partner.getD d.p d.m
    have hv_get : d.partner[d.p]'(by wr_omega) = v := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hpp_u : pPartner + d.p < 2 ^ ws := by have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hnxt1_ws : d.st.nextOut + 1 < 2 ^ ws := by
      have : d.st.out.outPar.length = d.capOut := hst_ok.2.2.2.2.2.2.1
      have hcap_ws : d.capOut < 2 ^ ws := by
        have := hwords_11 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
      wr_omega
    sep_step -- seq_assoc
    sep_step -- v := mem[pPartner + u]
    have hv1 : v_1 = v := by rw [hv_1, hv_get]
    subst hv1
    sep_step -- seq_assoc
    rcases hst_ok with ⟨hcp, hcl, hcr, hon, hbbl, hbbag, hop, hol, hor, hobl, hobag, _, hon_lt, hbot_ok⟩
    obtain ⟨htu1, htu2⟩ := htop_ok d.p hu_m
    obtain ⟨htv1, htv2⟩ := htop_ok v hv_m
    obtain ⟨hbv1, hbv2⟩ := hbot_ok v hv_m
    have hon_u := hon_lt d.p hu_m
    have hon_v := hon_lt v hv_m
    sep_step from (RcCompOneIn.mk d.m d.capOut d.B0 d.p v d.st.nextOut
      d.st.cPar d.st.cLeft d.st.cRight d.st.outNode d.topBL d.st.botBL d.topBag d.st.botBag d.st.out d.capTmp)
    sep_apply (show Assn.list pCPar (rcApplyCompOneModel d.m d.capOut d.B0 (3 * d.B0) d.p v d.st.nextOut
          d.st.cPar d.st.cLeft d.st.cRight d.st.outNode d.topBL d.st.botBL d.topBag d.st.botBag d.st.out).1 =
        Assn.list pCPar (rcCompApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).cPar from by
      simp only [rcCompApplyStepModel, hr3, ↓reduceIte]; rfl)
    sep_apply (show Assn.list pCLeft (rcApplyCompOneModel d.m d.capOut d.B0 (3 * d.B0) d.p v d.st.nextOut
          d.st.cPar d.st.cLeft d.st.cRight d.st.outNode d.topBL d.st.botBL d.topBag d.st.botBag d.st.out).2.1 =
        Assn.list pCLeft (rcCompApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).cLeft from by
      simp only [rcCompApplyStepModel, hr3, ↓reduceIte]; rfl)
    sep_apply (show Assn.list pCRight (rcApplyCompOneModel d.m d.capOut d.B0 (3 * d.B0) d.p v d.st.nextOut
          d.st.cPar d.st.cLeft d.st.cRight d.st.outNode d.topBL d.st.botBL d.topBag d.st.botBag d.st.out).2.2.1 =
        Assn.list pCRight (rcCompApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).cRight from by
      simp only [rcCompApplyStepModel, hr3, ↓reduceIte]; rfl)
    sep_apply (show Assn.list pOutNode (rcApplyCompOneModel d.m d.capOut d.B0 (3 * d.B0) d.p v d.st.nextOut
          d.st.cPar d.st.cLeft d.st.cRight d.st.outNode d.topBL d.st.botBL d.topBag d.st.botBag d.st.out).2.2.2.1 =
        Assn.list pOutNode (rcCompApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).outNode from by
      simp only [rcCompApplyStepModel, hr3, ↓reduceIte]; rfl)
    sep_apply (show Assn.list pBotBL (rcApplyCompOneModel d.m d.capOut d.B0 (3 * d.B0) d.p v d.st.nextOut
          d.st.cPar d.st.cLeft d.st.cRight d.st.outNode d.topBL d.st.botBL d.topBag d.st.botBag d.st.out).2.2.2.2.1 =
        Assn.list pBotBL (rcCompApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).botBL from by
      simp only [rcCompApplyStepModel, hr3, ↓reduceIte]; rfl)
    sep_apply (show Assn.list pBotBag (rcApplyCompOneModel d.m d.capOut d.B0 (3 * d.B0) d.p v d.st.nextOut
          d.st.cPar d.st.cLeft d.st.cRight d.st.outNode d.topBL d.st.botBL d.topBag d.st.botBag d.st.out).2.2.2.2.2.1 =
        Assn.list pBotBag (rcCompApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).botBag from by
      simp only [rcCompApplyStepModel, hr3, ↓reduceIte]; rfl)
    sep_apply (show Assn.list pOutPar (rcApplyCompOneModel d.m d.capOut d.B0 (3 * d.B0) d.p v d.st.nextOut
          d.st.cPar d.st.cLeft d.st.cRight d.st.outNode d.topBL d.st.botBL d.topBag d.st.botBag d.st.out).2.2.2.2.2.2.outPar =
        Assn.list pOutPar (rcCompApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).out.outPar from by
      simp only [rcCompApplyStepModel, hr3, ↓reduceIte]; rfl)
    sep_apply (show Assn.list pOutLeft (rcApplyCompOneModel d.m d.capOut d.B0 (3 * d.B0) d.p v d.st.nextOut
          d.st.cPar d.st.cLeft d.st.cRight d.st.outNode d.topBL d.st.botBL d.topBag d.st.botBag d.st.out).2.2.2.2.2.2.outLeft =
        Assn.list pOutLeft (rcCompApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).out.outLeft from by
      simp only [rcCompApplyStepModel, hr3, ↓reduceIte]; rfl)
    sep_apply (show Assn.list pOutRight (rcApplyCompOneModel d.m d.capOut d.B0 (3 * d.B0) d.p v d.st.nextOut
          d.st.cPar d.st.cLeft d.st.cRight d.st.outNode d.topBL d.st.botBL d.topBag d.st.botBag d.st.out).2.2.2.2.2.2.outRight =
        Assn.list pOutRight (rcCompApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).out.outRight from by
      simp only [rcCompApplyStepModel, hr3, ↓reduceIte]; rfl)
    sep_apply (show Assn.list pOutBL (rcApplyCompOneModel d.m d.capOut d.B0 (3 * d.B0) d.p v d.st.nextOut
          d.st.cPar d.st.cLeft d.st.cRight d.st.outNode d.topBL d.st.botBL d.topBag d.st.botBag d.st.out).2.2.2.2.2.2.outBL =
        Assn.list pOutBL (rcCompApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).out.outBL from by
      simp only [rcCompApplyStepModel, hr3, ↓reduceIte]; rfl)
    sep_apply (show Assn.list pOutBag (rcApplyCompOneModel d.m d.capOut d.B0 (3 * d.B0) d.p v d.st.nextOut
          d.st.cPar d.st.cLeft d.st.cRight d.st.outNode d.topBL d.st.botBL d.topBag d.st.botBag d.st.out).2.2.2.2.2.2.outBag =
        Assn.list pOutBag (rcCompApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).out.outBag from by
      simp only [rcCompApplyStepModel, hr3, ↓reduceIte]; rfl)
    have hret : d.st.nextOut + 1 =
        (rcCompApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).nextOut := by
      simp only [rcCompApplyStepModel, hr3, ↓reduceIte]
    sep_step -- return nextOut + 1
  · have hr_ne : d.role.getD d.p 0 ≠ 3 := hcond
    sep_step -- skip
    have hstep_eq : rcCompApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st = d.st := by
      simp only [rcCompApplyStepModel, hr_ne, ↓reduceIte]
    sep_apply (show Assn.list pCPar d.st.cPar =
      Assn.list pCPar (rcCompApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).cPar from by rw [hstep_eq])
    sep_apply (show Assn.list pCLeft d.st.cLeft =
      Assn.list pCLeft (rcCompApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).cLeft from by rw [hstep_eq])
    sep_apply (show Assn.list pCRight d.st.cRight =
      Assn.list pCRight (rcCompApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).cRight from by rw [hstep_eq])
    sep_apply (show Assn.list pOutNode d.st.outNode =
      Assn.list pOutNode (rcCompApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).outNode from by rw [hstep_eq])
    sep_apply (show Assn.list pBotBL d.st.botBL =
      Assn.list pBotBL (rcCompApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).botBL from by rw [hstep_eq])
    sep_apply (show Assn.list pBotBag d.st.botBag =
      Assn.list pBotBag (rcCompApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).botBag from by rw [hstep_eq])
    sep_apply (show Assn.list pOutPar d.st.out.outPar =
      Assn.list pOutPar (rcCompApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).out.outPar from by rw [hstep_eq])
    sep_apply (show Assn.list pOutLeft d.st.out.outLeft =
      Assn.list pOutLeft (rcCompApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).out.outLeft from by rw [hstep_eq])
    sep_apply (show Assn.list pOutRight d.st.out.outRight =
      Assn.list pOutRight (rcCompApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).out.outRight from by rw [hstep_eq])
    sep_apply (show Assn.list pOutBL d.st.out.outBL =
      Assn.list pOutBL (rcCompApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).out.outBL from by rw [hstep_eq])
    sep_apply (show Assn.list pOutBag d.st.out.outBag =
      Assn.list pOutBag (rcCompApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).out.outBag from by rw [hstep_eq])
    have hret : d.st.nextOut =
        (rcCompApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).nextOut := by
      rw [hstep_eq]
    sep_step -- return nextOut

/-- Sweeps `active[0..alive)` executing every marked Compress merge (`O(alive · (B0 + 1) + 1)`). -/
wram_def rcApplyCompPass (compStepP : ℕ)
    (pAct, alive, pRole, pPartner, pCPar, pCLeft, pCRight, pOutNode, pTopBL, pBotBL, pTopBag, pBotBag,
     pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, pTmp, m, capOut, B0, nextOut0) {
  nextOut := nextOut0
  i := 0
  while i < alive {
    u := mem[pAct + i]
    nextOut := compStepP(pRole, pPartner, pCPar, pCLeft, pCRight, pOutNode, pTopBL, pBotBL, pTopBag, pBotBag,
                         pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, pTmp, m, capOut, B0, u, nextOut)
    i := i + 1
  }
  return nextOut
}

def rcApplyCompPassSpec (ws : ℕ) : Spec RcPassIn where
  pre := fun d args =>
    ⨆ (pAct : ℕ) (pRole : ℕ) (pPartner : ℕ) (pCPar : ℕ) (pCLeft : ℕ) (pCRight : ℕ) (pOutNode : ℕ)
      (pTopBL : ℕ) (pBotBL : ℕ) (pTopBag : ℕ) (pBotBag : ℕ)
      (pOutPar : ℕ) (pOutLeft : ℕ) (pOutRight : ℕ) (pOutBL : ℕ) (pOutBag : ℕ) (pTmp : ℕ),
      ⌜args = [pAct, d.alive, pRole, pPartner, pCPar, pCLeft, pCRight, pOutNode, pTopBL, pBotBL, pTopBag, pBotBag,
               pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, pTmp, d.m, d.capOut, d.B0, d.st0.nextOut] ∧
        d.alive ≤ d.active.length ∧
        d.role.length = d.m ∧ d.partner.length = d.m ∧
        d.topBL.length = d.m ∧ d.topBag.length = d.m * d.B0 ∧
        (∀ x < d.m, d.topBL.getD x 0 ≤ d.B0 ∧
          ((flatRow d.topBag d.B0 x).take (d.topBL.getD x 0)).Pairwise (· < ·)) ∧
        RcPassStateOk d.m d.capOut d.B0 d.st0 ∧
        (∀ i < d.alive, d.active.getD i d.m < d.m ∧
          (d.role.getD (d.active.getD i d.m) 0 = 3 →
            d.partner.getD (d.active.getD i d.m) d.m < d.m ∧
            d.active.getD i d.m ≠ d.partner.getD (d.active.getD i d.m) d.m ∧
            (rcCompApplyLoopModel d.m d.capOut d.B0 d.active d.role d.partner d.topBL d.topBag d.st0 i).nextOut < d.capOut)) ∧
        2 * d.B0 ≤ d.capTmp ∧
        d.m * d.B0 + d.capOut * (3 * d.B0) + d.capTmp + 3 * d.B0 + d.alive + 64 < 2 ^ ws⌝ *
      Assn.list pAct d.active * Assn.list pRole d.role * Assn.list pPartner d.partner *
      Assn.list pCPar d.st0.cPar *
      Assn.list pCLeft d.st0.cLeft * Assn.list pCRight d.st0.cRight * Assn.list pOutNode d.st0.outNode *
      Assn.list pTopBL d.topBL * Assn.list pBotBL d.st0.botBL *
      Assn.list pTopBag d.topBag * Assn.list pBotBag d.st0.botBag *
      Assn.list pOutPar d.st0.out.outPar * Assn.list pOutLeft d.st0.out.outLeft *
      Assn.list pOutRight d.st0.out.outRight * Assn.list pOutBL d.st0.out.outBL *
      Assn.list pOutBag d.st0.out.outBag * Assn.block pTmp d.capTmp
  post := fun d args nxt =>
    ⨆ (pAct : ℕ) (pRole : ℕ) (pPartner : ℕ) (pCPar : ℕ) (pCLeft : ℕ) (pCRight : ℕ) (pOutNode : ℕ)
      (pTopBL : ℕ) (pBotBL : ℕ) (pTopBag : ℕ) (pBotBag : ℕ)
      (pOutPar : ℕ) (pOutLeft : ℕ) (pOutRight : ℕ) (pOutBL : ℕ) (pOutBag : ℕ) (pTmp : ℕ),
      let st' := rcCompApplyLoopModel d.m d.capOut d.B0 d.active d.role d.partner d.topBL d.topBag d.st0 d.alive
      ⌜args = [pAct, d.alive, pRole, pPartner, pCPar, pCLeft, pCRight, pOutNode, pTopBL, pBotBL, pTopBag, pBotBag,
               pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, pTmp, d.m, d.capOut, d.B0, d.st0.nextOut] ∧
        nxt = st'.nextOut⌝ *
      Assn.list pAct d.active * Assn.list pRole d.role * Assn.list pPartner d.partner *
      Assn.list pCPar st'.cPar *
      Assn.list pCLeft st'.cLeft * Assn.list pCRight st'.cRight * Assn.list pOutNode st'.outNode *
      Assn.list pTopBL d.topBL * Assn.list pBotBL st'.botBL *
      Assn.list pTopBag d.topBag * Assn.list pBotBag st'.botBag *
      Assn.list pOutPar st'.out.outPar * Assn.list pOutLeft st'.out.outLeft *
      Assn.list pOutRight st'.out.outRight * Assn.list pOutBL st'.out.outBL *
      Assn.list pOutBag st'.out.outBag * Assn.block pTmp d.capTmp

private irreducible_def RcCompPassInv (d : RcPassIn) (i : ℕ) (cur : RcPassState) : Prop :=
  i ≤ d.alive ∧
  cur = rcCompApplyLoopModel d.m d.capOut d.B0 d.active d.role d.partner d.topBL d.topBag d.st0 i ∧
  RcPassStateOk d.m d.capOut d.B0 cur

set_option maxHeartbeats 500000 in
theorem rcApplyCompPass_meets {ws : ℕ} {prog : Program} {f compStepP : ℕ} {Tstep : ℕ → ℕ}
    (hp : prog.procs[f]? = some (rcApplyCompPass compStepP))
    (hstep : Meets ws prog compStepP ((rcApplyCompStepSpec ws).withCost fun d _ => Tstep d.B0)) :
    Meets ws prog f ((rcApplyCompPassSpec ws).withCost fun d _ => d.alive * (Tstep d.B0 + 40) + 30) := by
  sep_enter d with halive hrl hpl htbl htbag htop_ok hst0_ok hact htmp hws
  sep_words
  wr_set stepC := Tstep d.B0 + 40 with hsc_def
  sep_step -- nextOut := nextOut0
  sep_step -- i := 0
  sep_while (fun st : ℕ × RcPassState × ℕ =>
    (⟨[pAct, d.alive, pRole, pPartner, pCPar, pCLeft, pCRight, pOutNode, pTopBL, pBotBL, pTopBag, pBotBag,
        pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, pTmp, d.m, d.capOut, d.B0, d.st0.nextOut,
        st.2.1.nextOut, st.1, st.2.2],
      RcCompPassInv d st.1 st.2.1,
      (d.alive - st.1) * stepC + 12,
      [Assn.list pAct d.active, Assn.list pRole d.role, Assn.list pPartner d.partner,
       Assn.list pCPar st.2.1.cPar,
       Assn.list pCLeft st.2.1.cLeft, Assn.list pCRight st.2.1.cRight, Assn.list pOutNode st.2.1.outNode,
       Assn.list pTopBL d.topBL, Assn.list pBotBL st.2.1.botBL,
       Assn.list pTopBag d.topBag, Assn.list pBotBag st.2.1.botBag,
       Assn.list pOutPar st.2.1.out.outPar, Assn.list pOutLeft st.2.1.out.outLeft,
       Assn.list pOutRight st.2.1.out.outRight, Assn.list pOutBL st.2.1.out.outBL,
       Assn.list pOutBag st.2.1.out.outBag, Assn.block pTmp d.capTmp]⟩ : SInv))
    (fun st => d.alive - st.1)
    from (0, d.st0, 0)
    with ⟨i, cur, u0⟩
  · rw [RcCompPassInv_def] at hinv
    rcases hinv with ⟨hi_le, hcur_eq, hcur_ok⟩
    have hi_lt : i < d.alive := by wr_omega
    have hi_act : i < d.active.length := by wr_omega
    wr_set u := d.active.getD i d.m
    have hu_get : d.active[i]'hi_act = u := (List.getD_eq_getElem _ _ hi_act).symm
    obtain ⟨hu_m, hpart⟩ := hact i hi_lt
    have hpart' : d.role.getD u 0 = 3 → d.partner.getD u d.m < d.m ∧ u ≠ d.partner.getD u d.m ∧ cur.nextOut < d.capOut := by
      rw [hcur_eq]; exact hpart
    have hpA_i : pAct + i < 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hi1_ws : i + 1 < 2 ^ ws := by wr_omega
    have hws_sub : d.m * d.B0 + d.capOut * (3 * d.B0) + d.capTmp + 3 * d.B0 + 64 < 2 ^ ws := by wr_omega
    have hstep_split : ((d.alive : ℤ) - (i : ℤ)) * (stepC : ℤ) =
        ((d.alive : ℤ) - ((i + 1 : ℕ) : ℤ)) * (stepC : ℤ) + (stepC : ℤ) := by
      push_cast; ring
    sep_step -- u := mem[pAct + i]
    have hu1 : u_1 = u := by rw [hu_1, hu_get]
    subst hu1
    sep_step from (RcRakeStepIn.mk d.m d.capOut d.B0 u d.role d.partner d.topBL d.topBag cur d.capTmp)
    have hok' := rcCompApplyStepModel_ok (topBL := d.topBL) (topBag := d.topBag) hcur_ok hu_m hpart'
    have hloop' : rcCompApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag u cur =
        rcCompApplyLoopModel d.m d.capOut d.B0 d.active d.role d.partner d.topBL d.topBag d.st0 (i + 1) := by
      rw [hcur_eq]; rfl
    have hinv' : RcCompPassInv d (i + 1)
        (rcCompApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag u cur) := by
      rw [RcCompPassInv_def]; exact ⟨by wr_omega, hloop', hok'⟩
    sep_step -- i := i + 1
  · rw [RcCompPassInv_def] at hinv
    rcases hinv with ⟨hi_le, hcur_eq, _⟩
    have hi_eq : i = d.alive := by wr_omega
    subst hi_eq; subst hcur_eq
    sep_step -- return nextOut
  · rw [RcCompPassInv_def]; exact ⟨Nat.zero_le _, rfl, hst0_ok⟩

end WramCompPass

end MinorDecomp.Dyn
