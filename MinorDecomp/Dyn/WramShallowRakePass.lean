module

public import MinorDecomp.Dyn.WramShallowBuild

/-!
# Rake Application Pass (`[BH98, Lemma 2.2]`)

Defines the shared pass state `RcPassState` and models (`rcRakeApplyLoopModel`,
`rcCompApplyLoopModel`) and verifies the Rake sweep (`rcApplyRakeStep`, `rcApplyRakePass`) in
`O(alive · (B0 + 1) + 1)` time.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Pure Rake-Pass and Compress-Pass Models -/

section RcPassModels

/-- Mutable cluster & output state threaded through a Rake or Compress application pass. -/
structure RcPassState where
  cPar : List ℕ
  cLeft : List ℕ
  cRight : List ℕ
  outNode : List ℕ
  botBL : List ℕ
  botBag : List ℕ
  out : RcOutTD
  nextOut : ℕ

/-- One step of the Rake application pass at `p = active[i]`. -/
def rcRakeApplyStepModel (m capOut B0 : ℕ) (role partner topBL topBag : List ℕ)
    (p : ℕ) (st : RcPassState) : RcPassState :=
  if role.getD p 0 = 2 then
    let u := partner.getD p m
    let res := rcApplyRakeOneModel m capOut B0 (3 * B0) p u st.nextOut
      st.cLeft st.cRight st.outNode topBL st.botBL topBag st.botBag st.out
    { st with
      cLeft := res.1
      cRight := res.2.1
      outNode := res.2.2.1
      out := res.2.2.2
      nextOut := st.nextOut + 1 }
  else st

/-- Iterate `rcRakeApplyStepModel` over `active[0..k)`. -/
def rcRakeApplyLoopModel (m capOut B0 : ℕ) (active role partner topBL topBag : List ℕ)
    (st0 : RcPassState) : ℕ → RcPassState
  | 0 => st0
  | k + 1 =>
    rcRakeApplyStepModel m capOut B0 role partner topBL topBag (active.getD k m)
      (rcRakeApplyLoopModel m capOut B0 active role partner topBL topBag st0 k)

/-- One step of the Compress application pass at `u = active[i]`. -/
def rcCompApplyStepModel (m capOut B0 : ℕ) (role partner topBL topBag : List ℕ)
    (u : ℕ) (st : RcPassState) : RcPassState :=
  if role.getD u 0 = 3 then
    let v := partner.getD u m
    let res := rcApplyCompOneModel m capOut B0 (3 * B0) u v st.nextOut
      st.cPar st.cLeft st.cRight st.outNode topBL st.botBL topBag st.botBag st.out
    { cPar := res.1
      cLeft := res.2.1
      cRight := res.2.2.1
      outNode := res.2.2.2.1
      botBL := res.2.2.2.2.1
      botBag := res.2.2.2.2.2.1
      out := res.2.2.2.2.2.2
      nextOut := st.nextOut + 1 }
  else st

/-- Iterate `rcCompApplyStepModel` over `active[0..k)`. -/
def rcCompApplyLoopModel (m capOut B0 : ℕ) (active role partner topBL topBag : List ℕ)
    (st0 : RcPassState) : ℕ → RcPassState
  | 0 => st0
  | k + 1 =>
    rcCompApplyStepModel m capOut B0 role partner topBL topBag (active.getD k m)
      (rcCompApplyLoopModel m capOut B0 active role partner topBL topBag st0 k)

/-- Length & validity invariant preserved by `rcRakeApplyStepModel` and `rcCompApplyStepModel`. -/
def RcPassStateOk (m capOut B0 : ℕ) (st : RcPassState) : Prop :=
  st.cPar.length = m ∧ st.cLeft.length = m ∧ st.cRight.length = m ∧
  st.outNode.length = m ∧ st.botBL.length = m ∧ st.botBag.length = m * B0 ∧
  st.out.outPar.length = capOut ∧ st.out.outLeft.length = capOut ∧
  st.out.outRight.length = capOut ∧ st.out.outBL.length = capOut ∧
  st.out.outBag.length = capOut * (3 * B0) ∧
  st.nextOut ≤ capOut ∧
  (∀ x < m, st.outNode.getD x 0 < capOut) ∧
  (∀ x < m, st.botBL.getD x 0 ≤ B0 ∧
    ((flatRow st.botBag B0 x).take (st.botBL.getD x 0)).Pairwise (· < ·))

lemma rcRakeApplyStepModel_ok {m capOut B0 p : ℕ} {role partner topBL topBag : List ℕ}
    {st : RcPassState} (hok : RcPassStateOk m capOut B0 st)
    (hp : p < m) (hpart : role.getD p 0 = 2 → partner.getD p m < m ∧ p ≠ partner.getD p m ∧ st.nextOut < capOut) :
    RcPassStateOk m capOut B0 (rcRakeApplyStepModel m capOut B0 role partner topBL topBag p st) := by
  unfold rcRakeApplyStepModel
  split_ifs with hr
  · obtain ⟨hu_m, hne, hnxt⟩ := hpart hr
    rcases hok with ⟨hcp, hcl, hcr, hon, hbbl, hbbag, hop, hol, hor, hobl, hobag, _, hon_lt, hbot_ok⟩
    wr_set B3 := 3 * B0
    wr_set bagZ := sortedUnion (sortedUnion ((flatRow topBag B0 p).take (topBL.getD p 0))
      ((flatRow st.botBag B0 p).take (st.botBL.getD p 0)))
      ((flatRow topBag B0 (partner.getD p m)).take (topBL.getD (partner.getD p m) 0))
    have hbagZ_le : bagZ.length ≤ B3 := by
      have h1 : ((flatRow topBag B0 p).take (topBL.getD p 0)).length ≤ B0 := by
        rw [List.length_take]; exact le_trans (Nat.min_le_right _ _) (by unfold flatRow; exact List.length_take_le _ _)
      have h2 : ((flatRow st.botBag B0 p).take (st.botBL.getD p 0)).length ≤ B0 := by
        rw [List.length_take]; exact le_trans (Nat.min_le_right _ _) (by unfold flatRow; exact List.length_take_le _ _)
      have h3 : ((flatRow topBag B0 (partner.getD p m)).take (topBL.getD (partner.getD p m) 0)).length ≤ B0 := by
        rw [List.length_take]; exact le_trans (Nat.min_le_right _ _) (by unfold flatRow; exact List.length_take_le _ _)
      exact sortedUnion3_length_le_three_mul h1 h2 h3
    have hrow_len : (bagZ ++ List.replicate (B3 - bagZ.length) 0).length = B3 := by
      simp only [List.length_append, List.length_replicate]; wr_omega
    refine ⟨hcp, ?_, ?_, by simp [rcApplyRakeOneModel, hon], hbbl, hbbag,
      by simp [rcApplyRakeOneModel, hop], by simp [rcApplyRakeOneModel, hol],
      by simp [rcApplyRakeOneModel, hor], by simp [rcApplyRakeOneModel, hobl],
      flatSetRow_length hobag hrow_len hnxt, by dsimp only; wr_omega, ?_, hbot_ok⟩
    · dsimp only [rcApplyRakeOneModel]; split_ifs <;> simp [hcl]
    · dsimp only [rcApplyRakeOneModel]; split_ifs <;> simp [hcr]
    · intro x hx
      dsimp only [rcApplyRakeOneModel]
      by_cases hxp : p = x
      · subst hxp; rw [List.getD_eq_getElem _ _ (by simp [hon, hp]), List.getElem_set_self]; exact hnxt
      · rw [List.getD_eq_getElem _ _ (by simp [hon, hx]), List.getElem_set_ne hxp,
          ← List.getD_eq_getElem _ _ (by wr_omega)]; exact hon_lt x hx
  · exact hok

lemma rcCompApplyStepModel_ok {m capOut B0 u : ℕ} {role partner topBL topBag : List ℕ}
    {st : RcPassState} (hok : RcPassStateOk m capOut B0 st)
    (hu : u < m) (hpart : role.getD u 0 = 3 → partner.getD u m < m ∧ u ≠ partner.getD u m ∧ st.nextOut < capOut) :
    RcPassStateOk m capOut B0 (rcCompApplyStepModel m capOut B0 role partner topBL topBag u st) := by
  unfold rcCompApplyStepModel
  split_ifs with hr
  · obtain ⟨hv_m, hne, hnxt⟩ := hpart hr
    rcases hok with ⟨hcp, hcl, hcr, hon, hbbl, hbbag, hop, hol, hor, hobl, hobag, _, hon_lt, hbot_ok⟩
    wr_set v := partner.getD u m
    wr_set B3 := 3 * B0
    wr_set bagZ := sortedUnion (sortedUnion ((flatRow topBag B0 u).take (topBL.getD u 0))
      ((flatRow topBag B0 v).take (topBL.getD v 0)))
      ((flatRow st.botBag B0 v).take (st.botBL.getD v 0))
    have hbagZ_le : bagZ.length ≤ B3 := by
      have h1 : ((flatRow topBag B0 u).take (topBL.getD u 0)).length ≤ B0 := by
        rw [List.length_take]; exact le_trans (Nat.min_le_right _ _) (by unfold flatRow; exact List.length_take_le _ _)
      have h2 : ((flatRow topBag B0 v).take (topBL.getD v 0)).length ≤ B0 := by
        rw [List.length_take]; exact le_trans (Nat.min_le_right _ _) (by unfold flatRow; exact List.length_take_le _ _)
      have h3 : ((flatRow st.botBag B0 v).take (st.botBL.getD v 0)).length ≤ B0 := by
        rw [List.length_take]; exact le_trans (Nat.min_le_right _ _) (by unfold flatRow; exact List.length_take_le _ _)
      exact sortedUnion3_length_le_three_mul h1 h2 h3
    have hrow_len : (bagZ ++ List.replicate (B3 - bagZ.length) 0).length = B3 := by
      simp only [List.length_append, List.length_replicate]; wr_omega
    have hbv_len : (flatRow st.botBag B0 v).length = B0 := flatRow_length hbbag hv_m
    refine ⟨?_, by simp [rcApplyCompOneModel, hcl], by simp [rcApplyCompOneModel, hcr],
      by simp [rcApplyCompOneModel, hon], by simp [rcApplyCompOneModel, hbbl],
      flatSetRow_length hbbag hbv_len hu,
      by simp [rcApplyCompOneModel, hop], by simp [rcApplyCompOneModel, hol],
      by simp [rcApplyCompOneModel, hor], by simp [rcApplyCompOneModel, hobl],
      flatSetRow_length hobag hrow_len hnxt, by dsimp only; wr_omega, ?_, ?_⟩
    · dsimp only [rcApplyCompOneModel]; split_ifs <;> simp [hcp]
    · intro x hx
      dsimp only [rcApplyCompOneModel]
      by_cases hxu : u = x
      · subst hxu; rw [List.getD_eq_getElem _ _ (by simp [hon, hu]), List.getElem_set_self]; exact hnxt
      · rw [List.getD_eq_getElem _ _ (by simp [hon, hx]), List.getElem_set_ne hxu,
          ← List.getD_eq_getElem _ _ (by wr_omega)]; exact hon_lt x hx
    · intro x hx
      dsimp only [rcApplyCompOneModel]
      by_cases hxu : u = x
      · subst hxu
        rw [List.getD_eq_getElem _ _ (by simp [hbbl, hu]), List.getElem_set_self,
          flatRow_flatSetRow_self hbbag hbv_len hu]
        exact hbot_ok v hv_m
      · rw [List.getD_eq_getElem _ _ (by simp [hbbl, hx]), List.getElem_set_ne hxu,
          ← List.getD_eq_getElem _ _ (by wr_omega),
          flatRow_flatSetRow_ne hbbag hbv_len hu hx (Ne.symm hxu)]
        exact hbot_ok x hx
  · exact hok

/-- Input bundle for `rcApplyRakeStepSpec` and `rcApplyCompStepSpec`. -/
structure RcRakeStepIn where
  m : ℕ
  capOut : ℕ
  B0 : ℕ
  p : ℕ
  role : List ℕ
  partner : List ℕ
  topBL : List ℕ
  topBag : List ℕ
  st : RcPassState
  capTmp : ℕ

/-- Input bundle for `rcApplyRakePassSpec` and `rcApplyCompPassSpec`. -/
structure RcPassIn where
  m : ℕ
  alive : ℕ
  capOut : ℕ
  B0 : ℕ
  active : List ℕ
  role : List ℕ
  partner : List ℕ
  topBL : List ℕ
  topBag : List ℕ
  st0 : RcPassState
  capTmp : ℕ

end RcPassModels

/-! ## Section 2: `rcApplyRakeStep` & `rcApplyRakePass` (`O(alive · (B0 + 1) + 1)`) -/

section WramRakePass

/-- Checks `role[p] == 2` and, if so, executes `rakeOneP` at `(p, partner[p], nextOut)`, returning
`nextOut + 1`; otherwise returns `nextOut` (`O(B0 + 1)`). -/
wram_def rcApplyRakeStep (rakeOneP : ℕ)
    (pRole, pPartner, pCLeft, pCRight, pOutNode, pTopBL, pBotBL, pTopBag, pBotBag,
     pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, pTmp, m, capOut, B0, p, nextOut) {
  rp := mem[pRole + p]
  if rp == 2 {
    u := mem[pPartner + p]
    _r := rakeOneP(pCLeft, pCRight, pOutNode, pTopBL, pBotBL, pTopBag, pBotBag,
                   pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, pTmp, m, capOut, B0, p, u, nextOut)
    return nextOut + 1
  }
  return nextOut
}

def rcApplyRakeStepSpec (ws : ℕ) : Spec RcRakeStepIn where
  pre := fun d args =>
    ⨆ (pRole : ℕ) (pPartner : ℕ) (pCLeft : ℕ) (pCRight : ℕ) (pOutNode : ℕ)
      (pTopBL : ℕ) (pBotBL : ℕ) (pTopBag : ℕ) (pBotBag : ℕ)
      (pOutPar : ℕ) (pOutLeft : ℕ) (pOutRight : ℕ) (pOutBL : ℕ) (pOutBag : ℕ) (pTmp : ℕ),
      ⌜args = [pRole, pPartner, pCLeft, pCRight, pOutNode, pTopBL, pBotBL, pTopBag, pBotBag,
               pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, pTmp, d.m, d.capOut, d.B0, d.p, d.st.nextOut] ∧
        d.p < d.m ∧ d.role.length = d.m ∧ d.partner.length = d.m ∧
        d.topBL.length = d.m ∧ d.topBag.length = d.m * d.B0 ∧
        (∀ x < d.m, d.topBL.getD x 0 ≤ d.B0 ∧
          ((flatRow d.topBag d.B0 x).take (d.topBL.getD x 0)).Pairwise (· < ·)) ∧
        RcPassStateOk d.m d.capOut d.B0 d.st ∧
        (d.role.getD d.p 0 = 2 → d.partner.getD d.p d.m < d.m ∧ d.p ≠ d.partner.getD d.p d.m ∧ d.st.nextOut < d.capOut) ∧
        2 * d.B0 ≤ d.capTmp ∧
        d.m * d.B0 + d.capOut * (3 * d.B0) + d.capTmp + 3 * d.B0 + 64 < 2 ^ ws⌝ *
      Assn.list pRole d.role * Assn.list pPartner d.partner *
      Assn.list pCLeft d.st.cLeft * Assn.list pCRight d.st.cRight * Assn.list pOutNode d.st.outNode *
      Assn.list pTopBL d.topBL * Assn.list pBotBL d.st.botBL *
      Assn.list pTopBag d.topBag * Assn.list pBotBag d.st.botBag *
      Assn.list pOutPar d.st.out.outPar * Assn.list pOutLeft d.st.out.outLeft *
      Assn.list pOutRight d.st.out.outRight * Assn.list pOutBL d.st.out.outBL *
      Assn.list pOutBag d.st.out.outBag * Assn.block pTmp d.capTmp
  post := fun d args nxt =>
    ⨆ (pRole : ℕ) (pPartner : ℕ) (pCLeft : ℕ) (pCRight : ℕ) (pOutNode : ℕ)
      (pTopBL : ℕ) (pBotBL : ℕ) (pTopBag : ℕ) (pBotBag : ℕ)
      (pOutPar : ℕ) (pOutLeft : ℕ) (pOutRight : ℕ) (pOutBL : ℕ) (pOutBag : ℕ) (pTmp : ℕ),
      let st' := rcRakeApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st
      ⌜args = [pRole, pPartner, pCLeft, pCRight, pOutNode, pTopBL, pBotBL, pTopBag, pBotBag,
               pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, pTmp, d.m, d.capOut, d.B0, d.p, d.st.nextOut] ∧
        nxt = st'.nextOut⌝ *
      Assn.list pRole d.role * Assn.list pPartner d.partner *
      Assn.list pCLeft st'.cLeft * Assn.list pCRight st'.cRight * Assn.list pOutNode st'.outNode *
      Assn.list pTopBL d.topBL * Assn.list pBotBL st'.botBL *
      Assn.list pTopBag d.topBag * Assn.list pBotBag st'.botBag *
      Assn.list pOutPar st'.out.outPar * Assn.list pOutLeft st'.out.outLeft *
      Assn.list pOutRight st'.out.outRight * Assn.list pOutBL st'.out.outBL *
      Assn.list pOutBag st'.out.outBag * Assn.block pTmp d.capTmp

set_option maxHeartbeats 400000 in
theorem rcApplyRakeStep_meets {ws : ℕ} {prog : Program} {f rakeOneP : ℕ} {Trk : ℕ → ℕ}
    (hp : prog.procs[f]? = some (rcApplyRakeStep rakeOneP))
    (hrk : Meets ws prog rakeOneP ((rcApplyRakeOneSpec ws).withCost fun d _ => Trk d.B0)) :
    Meets ws prog f ((rcApplyRakeStepSpec ws).withCost fun d _ => Trk d.B0 + 60) := by
  sep_enter d with hp_m hrl hpl htbl htbag htop_ok hst_ok hpart htmp hws
  sep_words
  have hrp_get : d.role[d.p]'(by wr_omega) = d.role.getD d.p 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hpr_p : pRole + d.p < 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_step -- rp := mem[pRole + p]
  have hrp1 : rp = d.role.getD d.p 0 := by rw [hrp, hrp_get]
  subst hrp1
  sep_step -- if rp == 2
  · have hr2 : d.role.getD d.p 0 = 2 := hcond
    obtain ⟨hu_m, hne, hnxt⟩ := hpart hr2
    wr_set u := d.partner.getD d.p d.m
    have hu_get : d.partner[d.p]'(by wr_omega) = u := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hpp_p : pPartner + d.p < 2 ^ ws := by have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hnxt1_ws : d.st.nextOut + 1 < 2 ^ ws := by
      have : d.st.out.outPar.length = d.capOut := hst_ok.2.2.2.2.2.2.1
      have hcap_ws : d.capOut < 2 ^ ws := by
        have := hwords_10 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
      wr_omega
    sep_step -- seq_assoc
    sep_step -- u := mem[pPartner + p]
    have hu1 : u_1 = u := by rw [hu_1, hu_get]
    subst hu1
    sep_step -- seq_assoc
    rcases hst_ok with ⟨_, hcl, hcr, hon, hbbl, hbbag, hop, hol, hor, hobl, hobag, _, hon_lt, hbot_ok⟩
    obtain ⟨htb_p1, htb_p2⟩ := htop_ok d.p hp_m
    obtain ⟨hbb_p1, hbb_p2⟩ := hbot_ok d.p hp_m
    obtain ⟨htb_u1, htb_u2⟩ := htop_ok u hu_m
    have hon_p := hon_lt d.p hp_m
    have hon_u := hon_lt u hu_m
    sep_step from (RcRakeOneIn.mk d.m d.capOut d.B0 d.p u d.st.nextOut
      d.st.cLeft d.st.cRight d.st.outNode d.topBL d.st.botBL d.topBag d.st.botBag d.st.out d.capTmp)
    sep_apply (show Assn.list pCLeft (rcApplyRakeOneModel d.m d.capOut d.B0 (3 * d.B0) d.p u d.st.nextOut
          d.st.cLeft d.st.cRight d.st.outNode d.topBL d.st.botBL d.topBag d.st.botBag d.st.out).1 =
        Assn.list pCLeft (rcRakeApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).cLeft from by
      simp only [rcRakeApplyStepModel, hr2, ↓reduceIte]; rfl)
    sep_apply (show Assn.list pCRight (rcApplyRakeOneModel d.m d.capOut d.B0 (3 * d.B0) d.p u d.st.nextOut
          d.st.cLeft d.st.cRight d.st.outNode d.topBL d.st.botBL d.topBag d.st.botBag d.st.out).2.1 =
        Assn.list pCRight (rcRakeApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).cRight from by
      simp only [rcRakeApplyStepModel, hr2, ↓reduceIte]; rfl)
    sep_apply (show Assn.list pOutNode (rcApplyRakeOneModel d.m d.capOut d.B0 (3 * d.B0) d.p u d.st.nextOut
          d.st.cLeft d.st.cRight d.st.outNode d.topBL d.st.botBL d.topBag d.st.botBag d.st.out).2.2.1 =
        Assn.list pOutNode (rcRakeApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).outNode from by
      simp only [rcRakeApplyStepModel, hr2, ↓reduceIte]; rfl)
    sep_apply (show Assn.list pOutPar (rcApplyRakeOneModel d.m d.capOut d.B0 (3 * d.B0) d.p u d.st.nextOut
          d.st.cLeft d.st.cRight d.st.outNode d.topBL d.st.botBL d.topBag d.st.botBag d.st.out).2.2.2.outPar =
        Assn.list pOutPar (rcRakeApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).out.outPar from by
      simp only [rcRakeApplyStepModel, hr2, ↓reduceIte]; rfl)
    sep_apply (show Assn.list pOutLeft (rcApplyRakeOneModel d.m d.capOut d.B0 (3 * d.B0) d.p u d.st.nextOut
          d.st.cLeft d.st.cRight d.st.outNode d.topBL d.st.botBL d.topBag d.st.botBag d.st.out).2.2.2.outLeft =
        Assn.list pOutLeft (rcRakeApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).out.outLeft from by
      simp only [rcRakeApplyStepModel, hr2, ↓reduceIte]; rfl)
    sep_apply (show Assn.list pOutRight (rcApplyRakeOneModel d.m d.capOut d.B0 (3 * d.B0) d.p u d.st.nextOut
          d.st.cLeft d.st.cRight d.st.outNode d.topBL d.st.botBL d.topBag d.st.botBag d.st.out).2.2.2.outRight =
        Assn.list pOutRight (rcRakeApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).out.outRight from by
      simp only [rcRakeApplyStepModel, hr2, ↓reduceIte]; rfl)
    sep_apply (show Assn.list pOutBL (rcApplyRakeOneModel d.m d.capOut d.B0 (3 * d.B0) d.p u d.st.nextOut
          d.st.cLeft d.st.cRight d.st.outNode d.topBL d.st.botBL d.topBag d.st.botBag d.st.out).2.2.2.outBL =
        Assn.list pOutBL (rcRakeApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).out.outBL from by
      simp only [rcRakeApplyStepModel, hr2, ↓reduceIte]; rfl)
    sep_apply (show Assn.list pOutBag (rcApplyRakeOneModel d.m d.capOut d.B0 (3 * d.B0) d.p u d.st.nextOut
          d.st.cLeft d.st.cRight d.st.outNode d.topBL d.st.botBL d.topBag d.st.botBag d.st.out).2.2.2.outBag =
        Assn.list pOutBag (rcRakeApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).out.outBag from by
      simp only [rcRakeApplyStepModel, hr2, ↓reduceIte]; rfl)
    sep_apply (show Assn.list pBotBL d.st.botBL =
        Assn.list pBotBL (rcRakeApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).botBL from by
      simp only [rcRakeApplyStepModel, hr2, ↓reduceIte])
    sep_apply (show Assn.list pBotBag d.st.botBag =
        Assn.list pBotBag (rcRakeApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).botBag from by
      simp only [rcRakeApplyStepModel, hr2, ↓reduceIte])
    have hret : d.st.nextOut + 1 =
        (rcRakeApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).nextOut := by
      simp only [rcRakeApplyStepModel, hr2, ↓reduceIte]
    sep_step -- return nextOut + 1
  · have hr_ne : d.role.getD d.p 0 ≠ 2 := hcond
    sep_step -- skip
    have hstep_eq : rcRakeApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st = d.st := by
      simp only [rcRakeApplyStepModel, hr_ne, ↓reduceIte]
    sep_apply (show Assn.list pCLeft d.st.cLeft =
      Assn.list pCLeft (rcRakeApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).cLeft from by rw [hstep_eq])
    sep_apply (show Assn.list pCRight d.st.cRight =
      Assn.list pCRight (rcRakeApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).cRight from by rw [hstep_eq])
    sep_apply (show Assn.list pOutNode d.st.outNode =
      Assn.list pOutNode (rcRakeApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).outNode from by rw [hstep_eq])
    sep_apply (show Assn.list pBotBL d.st.botBL =
      Assn.list pBotBL (rcRakeApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).botBL from by rw [hstep_eq])
    sep_apply (show Assn.list pBotBag d.st.botBag =
      Assn.list pBotBag (rcRakeApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).botBag from by rw [hstep_eq])
    sep_apply (show Assn.list pOutPar d.st.out.outPar =
      Assn.list pOutPar (rcRakeApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).out.outPar from by rw [hstep_eq])
    sep_apply (show Assn.list pOutLeft d.st.out.outLeft =
      Assn.list pOutLeft (rcRakeApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).out.outLeft from by rw [hstep_eq])
    sep_apply (show Assn.list pOutRight d.st.out.outRight =
      Assn.list pOutRight (rcRakeApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).out.outRight from by rw [hstep_eq])
    sep_apply (show Assn.list pOutBL d.st.out.outBL =
      Assn.list pOutBL (rcRakeApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).out.outBL from by rw [hstep_eq])
    sep_apply (show Assn.list pOutBag d.st.out.outBag =
      Assn.list pOutBag (rcRakeApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).out.outBag from by rw [hstep_eq])
    have hret : d.st.nextOut =
        (rcRakeApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).nextOut := by
      rw [hstep_eq]
    sep_step -- return nextOut

/-- Sweeps `active[0..alive)` executing every marked Rake merge (`O(alive · (B0 + 1) + 1)`). -/
wram_def rcApplyRakePass (rakeStepP : ℕ)
    (pAct, alive, pRole, pPartner, pCLeft, pCRight, pOutNode, pTopBL, pBotBL, pTopBag, pBotBag,
     pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, pTmp, m, capOut, B0, nextOut0) {
  nextOut := nextOut0
  i := 0
  while i < alive {
    p := mem[pAct + i]
    nextOut := rakeStepP(pRole, pPartner, pCLeft, pCRight, pOutNode, pTopBL, pBotBL, pTopBag, pBotBag,
                         pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, pTmp, m, capOut, B0, p, nextOut)
    i := i + 1
  }
  return nextOut
}

def rcApplyRakePassSpec (ws : ℕ) : Spec RcPassIn where
  pre := fun d args =>
    ⨆ (pAct : ℕ) (pRole : ℕ) (pPartner : ℕ) (pCLeft : ℕ) (pCRight : ℕ) (pOutNode : ℕ)
      (pTopBL : ℕ) (pBotBL : ℕ) (pTopBag : ℕ) (pBotBag : ℕ)
      (pOutPar : ℕ) (pOutLeft : ℕ) (pOutRight : ℕ) (pOutBL : ℕ) (pOutBag : ℕ) (pTmp : ℕ),
      ⌜args = [pAct, d.alive, pRole, pPartner, pCLeft, pCRight, pOutNode, pTopBL, pBotBL, pTopBag, pBotBag,
               pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, pTmp, d.m, d.capOut, d.B0, d.st0.nextOut] ∧
        d.alive ≤ d.active.length ∧
        d.role.length = d.m ∧ d.partner.length = d.m ∧
        d.topBL.length = d.m ∧ d.topBag.length = d.m * d.B0 ∧
        (∀ x < d.m, d.topBL.getD x 0 ≤ d.B0 ∧
          ((flatRow d.topBag d.B0 x).take (d.topBL.getD x 0)).Pairwise (· < ·)) ∧
        RcPassStateOk d.m d.capOut d.B0 d.st0 ∧
        (∀ i < d.alive, d.active.getD i d.m < d.m ∧
          (d.role.getD (d.active.getD i d.m) 0 = 2 →
            d.partner.getD (d.active.getD i d.m) d.m < d.m ∧
            d.active.getD i d.m ≠ d.partner.getD (d.active.getD i d.m) d.m ∧
            (rcRakeApplyLoopModel d.m d.capOut d.B0 d.active d.role d.partner d.topBL d.topBag d.st0 i).nextOut < d.capOut)) ∧
        2 * d.B0 ≤ d.capTmp ∧
        d.m * d.B0 + d.capOut * (3 * d.B0) + d.capTmp + 3 * d.B0 + d.alive + 64 < 2 ^ ws⌝ *
      Assn.list pAct d.active * Assn.list pRole d.role * Assn.list pPartner d.partner *
      Assn.list pCLeft d.st0.cLeft * Assn.list pCRight d.st0.cRight * Assn.list pOutNode d.st0.outNode *
      Assn.list pTopBL d.topBL * Assn.list pBotBL d.st0.botBL *
      Assn.list pTopBag d.topBag * Assn.list pBotBag d.st0.botBag *
      Assn.list pOutPar d.st0.out.outPar * Assn.list pOutLeft d.st0.out.outLeft *
      Assn.list pOutRight d.st0.out.outRight * Assn.list pOutBL d.st0.out.outBL *
      Assn.list pOutBag d.st0.out.outBag * Assn.block pTmp d.capTmp
  post := fun d args nxt =>
    ⨆ (pAct : ℕ) (pRole : ℕ) (pPartner : ℕ) (pCLeft : ℕ) (pCRight : ℕ) (pOutNode : ℕ)
      (pTopBL : ℕ) (pBotBL : ℕ) (pTopBag : ℕ) (pBotBag : ℕ)
      (pOutPar : ℕ) (pOutLeft : ℕ) (pOutRight : ℕ) (pOutBL : ℕ) (pOutBag : ℕ) (pTmp : ℕ),
      let st' := rcRakeApplyLoopModel d.m d.capOut d.B0 d.active d.role d.partner d.topBL d.topBag d.st0 d.alive
      ⌜args = [pAct, d.alive, pRole, pPartner, pCLeft, pCRight, pOutNode, pTopBL, pBotBL, pTopBag, pBotBag,
               pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, pTmp, d.m, d.capOut, d.B0, d.st0.nextOut] ∧
        nxt = st'.nextOut⌝ *
      Assn.list pAct d.active * Assn.list pRole d.role * Assn.list pPartner d.partner *
      Assn.list pCLeft st'.cLeft * Assn.list pCRight st'.cRight * Assn.list pOutNode st'.outNode *
      Assn.list pTopBL d.topBL * Assn.list pBotBL st'.botBL *
      Assn.list pTopBag d.topBag * Assn.list pBotBag st'.botBag *
      Assn.list pOutPar st'.out.outPar * Assn.list pOutLeft st'.out.outLeft *
      Assn.list pOutRight st'.out.outRight * Assn.list pOutBL st'.out.outBL *
      Assn.list pOutBag st'.out.outBag * Assn.block pTmp d.capTmp

private irreducible_def RcRakePassInv (d : RcPassIn) (i : ℕ) (cur : RcPassState) : Prop :=
  i ≤ d.alive ∧
  cur = rcRakeApplyLoopModel d.m d.capOut d.B0 d.active d.role d.partner d.topBL d.topBag d.st0 i ∧
  RcPassStateOk d.m d.capOut d.B0 cur

set_option maxHeartbeats 400000 in
theorem rcApplyRakePass_meets {ws : ℕ} {prog : Program} {f rakeStepP : ℕ} {Tstep : ℕ → ℕ}
    (hp : prog.procs[f]? = some (rcApplyRakePass rakeStepP))
    (hstep : Meets ws prog rakeStepP ((rcApplyRakeStepSpec ws).withCost fun d _ => Tstep d.B0)) :
    Meets ws prog f ((rcApplyRakePassSpec ws).withCost fun d _ => d.alive * (Tstep d.B0 + 40) + 30) := by
  sep_enter d with halive hrl hpl htbl htbag htop_ok hst0_ok hact htmp hws
  sep_words
  wr_set stepC := Tstep d.B0 + 40 with hsc_def
  sep_step -- nextOut := nextOut0
  sep_step -- i := 0
  sep_while (fun st : ℕ × RcPassState × ℕ =>
    (⟨[pAct, d.alive, pRole, pPartner, pCLeft, pCRight, pOutNode, pTopBL, pBotBL, pTopBag, pBotBag,
        pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, pTmp, d.m, d.capOut, d.B0, d.st0.nextOut,
        st.2.1.nextOut, st.1, st.2.2],
      RcRakePassInv d st.1 st.2.1,
      (d.alive - st.1) * stepC + 12,
      [Assn.list pAct d.active, Assn.list pRole d.role, Assn.list pPartner d.partner,
       Assn.list pCLeft st.2.1.cLeft, Assn.list pCRight st.2.1.cRight, Assn.list pOutNode st.2.1.outNode,
       Assn.list pTopBL d.topBL, Assn.list pBotBL st.2.1.botBL,
       Assn.list pTopBag d.topBag, Assn.list pBotBag st.2.1.botBag,
       Assn.list pOutPar st.2.1.out.outPar, Assn.list pOutLeft st.2.1.out.outLeft,
       Assn.list pOutRight st.2.1.out.outRight, Assn.list pOutBL st.2.1.out.outBL,
       Assn.list pOutBag st.2.1.out.outBag, Assn.block pTmp d.capTmp]⟩ : SInv))
    (fun st => d.alive - st.1)
    from (0, d.st0, 0)
    with ⟨i, cur, p0⟩
  · rw [RcRakePassInv_def] at hinv
    rcases hinv with ⟨hi_le, hcur_eq, hcur_ok⟩
    have hi_lt : i < d.alive := by wr_omega
    have hi_act : i < d.active.length := by wr_omega
    wr_set p := d.active.getD i d.m
    have hp_get : d.active[i]'hi_act = p := (List.getD_eq_getElem _ _ hi_act).symm
    obtain ⟨hp_m, hpart⟩ := hact i hi_lt
    have hpart' : d.role.getD p 0 = 2 → d.partner.getD p d.m < d.m ∧ p ≠ d.partner.getD p d.m ∧ cur.nextOut < d.capOut := by
      rw [hcur_eq]; exact hpart
    have hpA_i : pAct + i < 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hi1_ws : i + 1 < 2 ^ ws := by wr_omega
    have hws_sub : d.m * d.B0 + d.capOut * (3 * d.B0) + d.capTmp + 3 * d.B0 + 64 < 2 ^ ws := by wr_omega
    have hstep_split : ((d.alive : ℤ) - (i : ℤ)) * (stepC : ℤ) =
        ((d.alive : ℤ) - ((i + 1 : ℕ) : ℤ)) * (stepC : ℤ) + (stepC : ℤ) := by
      push_cast; ring
    sep_step -- p := mem[pAct + i]
    have hp1 : p_1 = p := by rw [hp_1, hp_get]
    subst hp1
    sep_step from (RcRakeStepIn.mk d.m d.capOut d.B0 p d.role d.partner d.topBL d.topBag cur d.capTmp)
    have hok' := rcRakeApplyStepModel_ok (topBL := d.topBL) (topBag := d.topBag) hcur_ok hp_m hpart'
    have hloop' : rcRakeApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag p cur =
        rcRakeApplyLoopModel d.m d.capOut d.B0 d.active d.role d.partner d.topBL d.topBag d.st0 (i + 1) := by
      rw [hcur_eq]; rfl
    have hinv' : RcRakePassInv d (i + 1)
        (rcRakeApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag p cur) := by
      rw [RcRakePassInv_def]; exact ⟨by wr_omega, hloop', hok'⟩
    sep_step -- i := i + 1
  · rw [RcRakePassInv_def] at hinv
    rcases hinv with ⟨hi_le, hcur_eq, _⟩
    have hi_eq : i = d.alive := by wr_omega
    subst hi_eq; subst hcur_eq
    sep_step -- return nextOut
  · rw [RcRakePassInv_def]; exact ⟨Nat.zero_le _, rfl, hst0_ok⟩

end WramRakePass

end MinorDecomp.Dyn
