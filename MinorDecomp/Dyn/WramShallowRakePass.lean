module

public import MinorDecomp.Dyn.WramShallowBuild
import MinorDecomp.Wram.FastArithHook

/-!
# Rake and Compress Application Passes (`[BH98, Lemma 2.2]`)

Defines the shared pass state `RcPassState` and models (`rcRakeApplyLoopModel`,
`rcCompApplyLoopModel`) and verifies both the Rake and Compress sweeps (`rcApplyRakeStep`,
`rcApplyCompStep`, and shared `rcApplyPass` for `rcApplyRakePass` / `rcApplyCompPass`) in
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

private lemma rcFlatBagRow_len_le (bag : List ℕ) (B0 x len : ℕ) :
    ((flatRow bag B0 x).take len).length ≤ B0 := by
  rw [List.length_take]; exact le_trans (Nat.min_le_right _ _) (by unfold flatRow; exact List.length_take_le _ _)

private lemma rcOutNode_set_lt {m capOut p nxt : ℕ} {outNode : List ℕ}
    (hon : outNode.length = m) (hp : p < m) (hnxt : nxt < capOut)
    (hon_lt : ∀ x < m, outNode.getD x 0 < capOut) :
    ∀ x < m, (outNode.set p nxt).getD x 0 < capOut := by
  intro x hx
  by_cases hxp : p = x
  · subst hxp; rw [List.getD_eq_getElem _ _ (by simp [hon, hp]), List.getElem_set_self]; exact hnxt
  · rw [List.getD_eq_getElem _ _ (by simp [hon, hx]), List.getElem_set_ne hxp,
      ← List.getD_eq_getElem _ _ (by wr_omega)]; exact hon_lt x hx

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
    have hbagZ_le : bagZ.length ≤ B3 :=
      sortedUnion3_length_le_three_mul (rcFlatBagRow_len_le ..) (rcFlatBagRow_len_le ..) (rcFlatBagRow_len_le ..)
    have hrow_len : (bagZ ++ List.replicate (B3 - bagZ.length) 0).length = B3 := by
      simp only [List.length_append, List.length_replicate]; wr_omega
    refine ⟨hcp, ?_, ?_, by simp [rcApplyRakeOneModel, hon], hbbl, hbbag,
      by simp [rcApplyRakeOneModel, hop], by simp [rcApplyRakeOneModel, hol],
      by simp [rcApplyRakeOneModel, hor], by simp [rcApplyRakeOneModel, hobl],
      flatSetRow_length hobag hrow_len hnxt, by dsimp only; wr_omega,
      rcOutNode_set_lt hon hp hnxt hon_lt, hbot_ok⟩
    · dsimp only [rcApplyRakeOneModel]; split_ifs <;> simp [hcl]
    · dsimp only [rcApplyRakeOneModel]; split_ifs <;> simp [hcr]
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
    have hbagZ_le : bagZ.length ≤ B3 :=
      sortedUnion3_length_le_three_mul (rcFlatBagRow_len_le ..) (rcFlatBagRow_len_le ..) (rcFlatBagRow_len_le ..)
    have hrow_len : (bagZ ++ List.replicate (B3 - bagZ.length) 0).length = B3 := by
      simp only [List.length_append, List.length_replicate]; wr_omega
    have hbv_len : (flatRow st.botBag B0 v).length = B0 := flatRow_length hbbag hv_m
    refine ⟨?_, by simp [rcApplyCompOneModel, hcl], by simp [rcApplyCompOneModel, hcr],
      by simp [rcApplyCompOneModel, hon], by simp [rcApplyCompOneModel, hbbl],
      flatSetRow_length hbbag hbv_len hu,
      by simp [rcApplyCompOneModel, hop], by simp [rcApplyCompOneModel, hol],
      by simp [rcApplyCompOneModel, hor], by simp [rcApplyCompOneModel, hobl],
      flatSetRow_length hobag hrow_len hnxt, by dsimp only; wr_omega,
      rcOutNode_set_lt hon hu hnxt hon_lt, ?_⟩
    · dsimp only [rcApplyCompOneModel]; split_ifs <;> simp [hcp]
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

/-- Unified mode-indexed step model (`false` = Rake, `true` = Compress). -/
abbrev rcPassStepModel : Bool → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → List ℕ → ℕ → RcPassState → RcPassState
  | false => rcRakeApplyStepModel
  | true => rcCompApplyStepModel

/-- Unified mode-indexed loop model (`false` = Rake, `true` = Compress). -/
abbrev rcPassLoopModel : Bool → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → List ℕ → List ℕ → RcPassState → ℕ → RcPassState
  | false => rcRakeApplyLoopModel
  | true => rcCompApplyLoopModel

/-- Role tag checked by each pass (`2` for Rake, `3` for Compress). -/
abbrev rcPassRoleTag : Bool → ℕ
  | false => 2
  | true => 3

private lemma rcPassStepModel_ok (isComp : Bool) {m capOut B0 p : ℕ} {role partner topBL topBag : List ℕ}
    {st : RcPassState} (hok : RcPassStateOk m capOut B0 st) (hp : p < m)
    (hpart : role.getD p 0 = rcPassRoleTag isComp →
      partner.getD p m < m ∧ p ≠ partner.getD p m ∧ st.nextOut < capOut) :
    RcPassStateOk m capOut B0 (rcPassStepModel isComp m capOut B0 role partner topBL topBag p st) := by
  cases isComp
  · exact rcRakeApplyStepModel_ok hok hp hpart
  · exact rcCompApplyStepModel_ok hok hp hpart

private lemma rcPassState_assn_eq (pCPar pCLeft pCRight pOutNode pBotBL pBotBag
    pOutPar pOutLeft pOutRight pOutBL pOutBag : ℕ) {st1 st2 : RcPassState} (h : st1 = st2) :
    Assn.list pCPar st1.cPar * Assn.list pCLeft st1.cLeft * Assn.list pCRight st1.cRight *
    Assn.list pOutNode st1.outNode * Assn.list pBotBL st1.botBL * Assn.list pBotBag st1.botBag *
    Assn.list pOutPar st1.out.outPar * Assn.list pOutLeft st1.out.outLeft *
    Assn.list pOutRight st1.out.outRight * Assn.list pOutBL st1.out.outBL *
    Assn.list pOutBag st1.out.outBag =
    Assn.list pCPar st2.cPar * Assn.list pCLeft st2.cLeft * Assn.list pCRight st2.cRight *
    Assn.list pOutNode st2.outNode * Assn.list pBotBL st2.botBL * Assn.list pBotBag st2.botBag *
    Assn.list pOutPar st2.out.outPar * Assn.list pOutLeft st2.out.outLeft *
    Assn.list pOutRight st2.out.outRight * Assn.list pOutBL st2.out.outBL *
    Assn.list pOutBag st2.out.outBag := by
  subst h; rfl

end RcPassModels

/-! ## Section 2: `rcApplyRakeStep`, `rcApplyCompStep` & Unified `rcApplyPass` -/

section WramShallowPasses

/-- Checks `role[p] == 2` and, if so, executes `rakeOneP` at `(p, partner[p], nextOut)`, returning
`nextOut + 1`; otherwise returns `nextOut` (`O(B0 + 1)`). Takes `pCPar` uniformly with
`rcApplyCompStep` so both passes share `rcApplyPass`. -/
wram_def rcApplyRakeStep (rakeOneP : ℕ)
    (pRole, pPartner, _pCPar, pCLeft, pCRight, pOutNode, pTopBL, pBotBL, pTopBag, pBotBag,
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

/-- Shared specification for `rcApplyRakeStep` (`isComp = false`) and `rcApplyCompStep` (`true`). -/
def rcApplyStepSpec (ws : ℕ) (isComp : Bool) : Spec RcRakeStepIn where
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
        (d.role.getD d.p 0 = rcPassRoleTag isComp →
          d.partner.getD d.p d.m < d.m ∧ d.p ≠ d.partner.getD d.p d.m ∧ d.st.nextOut < d.capOut) ∧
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
      let st' := rcPassStepModel isComp d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st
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

abbrev rcApplyRakeStepSpec (ws : ℕ) : Spec RcRakeStepIn := rcApplyStepSpec ws false
abbrev rcApplyCompStepSpec (ws : ℕ) : Spec RcRakeStepIn := rcApplyStepSpec ws true

set_option maxHeartbeats 500000 in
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
        have := hwords_11 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
      wr_omega
    sep_step; sep_step -- seq_assoc, u := mem[pPartner + p]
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
    let res := rcApplyRakeOneModel d.m d.capOut d.B0 (3 * d.B0) d.p u d.st.nextOut
      d.st.cLeft d.st.cRight d.st.outNode d.topBL d.st.botBL d.topBag d.st.botBag d.st.out
    let stRes : RcPassState :=
      { d.st with cLeft := res.1, cRight := res.2.1, outNode := res.2.2.1, out := res.2.2.2, nextOut := d.st.nextOut + 1 }
    have hst_eq : stRes = rcRakeApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st := by
      simp only [rcRakeApplyStepModel, hr2, ↓reduceIte]; rfl
    sep_apply (rcPassState_assn_eq pCPar pCLeft pCRight pOutNode pBotBL pBotBag
      pOutPar pOutLeft pOutRight pOutBL pOutBag hst_eq)
    have hret : d.st.nextOut + 1 =
        (rcPassStepModel false d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).nextOut := by
      dsimp only [rcPassStepModel]; rw [← hst_eq]
    sep_step -- return nextOut + 1
  · have hr_ne : d.role.getD d.p 0 ≠ 2 := hcond
    sep_step -- skip
    have hstep_eq : d.st = rcRakeApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st := by
      simp only [rcRakeApplyStepModel, hr_ne, ↓reduceIte]
    sep_apply (rcPassState_assn_eq pCPar pCLeft pCRight pOutNode pBotBL pBotBag
      pOutPar pOutLeft pOutRight pOutBL pOutBag hstep_eq)
    have hret : d.st.nextOut =
        (rcPassStepModel false d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).nextOut := by
      dsimp only [rcPassStepModel]; rw [← hstep_eq]
    sep_step -- return nextOut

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
    sep_step; sep_step -- seq_assoc, v := mem[pPartner + u]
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
    let res := rcApplyCompOneModel d.m d.capOut d.B0 (3 * d.B0) d.p v d.st.nextOut
      d.st.cPar d.st.cLeft d.st.cRight d.st.outNode d.topBL d.st.botBL d.topBag d.st.botBag d.st.out
    let stRes : RcPassState :=
      { cPar := res.1, cLeft := res.2.1, cRight := res.2.2.1, outNode := res.2.2.2.1,
        botBL := res.2.2.2.2.1, botBag := res.2.2.2.2.2.1, out := res.2.2.2.2.2.2, nextOut := d.st.nextOut + 1 }
    have hst_eq : stRes = rcCompApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st := by
      simp only [rcCompApplyStepModel, hr3, ↓reduceIte]; rfl
    sep_apply (rcPassState_assn_eq pCPar pCLeft pCRight pOutNode pBotBL pBotBag
      pOutPar pOutLeft pOutRight pOutBL pOutBag hst_eq)
    have hret : d.st.nextOut + 1 =
        (rcPassStepModel true d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).nextOut := by
      dsimp only [rcPassStepModel]; rw [← hst_eq]
    sep_step -- return nextOut + 1
  · have hr_ne : d.role.getD d.p 0 ≠ 3 := hcond
    sep_step -- skip
    have hstep_eq : d.st = rcCompApplyStepModel d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st := by
      simp only [rcCompApplyStepModel, hr_ne, ↓reduceIte]
    sep_apply (rcPassState_assn_eq pCPar pCLeft pCRight pOutNode pBotBL pBotBag
      pOutPar pOutLeft pOutRight pOutBL pOutBag hstep_eq)
    have hret : d.st.nextOut =
        (rcPassStepModel true d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag d.p d.st).nextOut := by
      dsimp only [rcPassStepModel]; rw [← hstep_eq]
    sep_step -- return nextOut

/-- Sweeps `active[0..alive)` executing every marked Rake or Compress merge (`O(alive · (B0 + 1) + 1)`). -/
wram_def rcApplyPass (stepP : ℕ)
    (pAct, alive, pRole, pPartner, pCPar, pCLeft, pCRight, pOutNode, pTopBL, pBotBL, pTopBag, pBotBag,
     pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, pTmp, m, capOut, B0, nextOut0) {
  nextOut := nextOut0
  i := 0
  while i < alive {
    u := mem[pAct + i]
    nextOut := stepP(pRole, pPartner, pCPar, pCLeft, pCRight, pOutNode, pTopBL, pBotBL, pTopBag, pBotBag,
                     pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, pTmp, m, capOut, B0, u, nextOut)
    i := i + 1
  }
  return nextOut
}

abbrev rcApplyRakePass := rcApplyPass
abbrev rcApplyCompPass := rcApplyPass

/-- Shared specification for `rcApplyRakePass` (`isComp = false`) and `rcApplyCompPass` (`true`). -/
def rcApplyPassSpec (ws : ℕ) (isComp : Bool) : Spec RcPassIn where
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
          (d.role.getD (d.active.getD i d.m) 0 = rcPassRoleTag isComp →
            d.partner.getD (d.active.getD i d.m) d.m < d.m ∧
            d.active.getD i d.m ≠ d.partner.getD (d.active.getD i d.m) d.m ∧
            (rcPassLoopModel isComp d.m d.capOut d.B0 d.active d.role d.partner d.topBL d.topBag d.st0 i).nextOut < d.capOut)) ∧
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
      let st' := rcPassLoopModel isComp d.m d.capOut d.B0 d.active d.role d.partner d.topBL d.topBag d.st0 d.alive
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

abbrev rcApplyRakePassSpec (ws : ℕ) : Spec RcPassIn := rcApplyPassSpec ws false
abbrev rcApplyCompPassSpec (ws : ℕ) : Spec RcPassIn := rcApplyPassSpec ws true

private irreducible_def RcPassInv (isComp : Bool) (d : RcPassIn) (i : ℕ) (cur : RcPassState) : Prop :=
  i ≤ d.alive ∧
  cur = rcPassLoopModel isComp d.m d.capOut d.B0 d.active d.role d.partner d.topBL d.topBag d.st0 i ∧
  RcPassStateOk d.m d.capOut d.B0 cur

set_option maxHeartbeats 500000 in
theorem rcApplyPass_meets {ws : ℕ} (isComp : Bool) {prog : Program} {f stepP : ℕ} {Tstep : ℕ → ℕ}
    (hp : prog.procs[f]? = some (rcApplyPass stepP))
    (hstep : Meets ws prog stepP ((rcApplyStepSpec ws isComp).withCost fun d _ => Tstep d.B0)) :
    Meets ws prog f ((rcApplyPassSpec ws isComp).withCost fun d _ => d.alive * (Tstep d.B0 + 40) + 30) := by
  sep_enter d with halive hrl hpl htbl htbag htop_ok hst0_ok hact htmp hws
  sep_words
  wr_set stepC := Tstep d.B0 + 40 with hsc_def
  sep_step -- nextOut := nextOut0
  sep_step -- i := 0
  sep_while (fun st : ℕ × RcPassState × ℕ =>
    (⟨[pAct, d.alive, pRole, pPartner, pCPar, pCLeft, pCRight, pOutNode, pTopBL, pBotBL, pTopBag, pBotBag,
        pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, pTmp, d.m, d.capOut, d.B0, d.st0.nextOut,
        st.2.1.nextOut, st.1, st.2.2],
      RcPassInv isComp d st.1 st.2.1,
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
  · rw [RcPassInv_def] at hinv
    rcases hinv with ⟨hi_le, hcur_eq, hcur_ok⟩
    have hi_lt : i < d.alive := by wr_omega
    have hi_act : i < d.active.length := by wr_omega
    wr_set u := d.active.getD i d.m
    have hu_get : d.active[i]'hi_act = u := (List.getD_eq_getElem _ _ hi_act).symm
    obtain ⟨hu_m, hpart⟩ := hact i hi_lt
    have hpart' : d.role.getD u 0 = rcPassRoleTag isComp →
        d.partner.getD u d.m < d.m ∧ u ≠ d.partner.getD u d.m ∧ cur.nextOut < d.capOut := by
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
    have hok' := rcPassStepModel_ok isComp (topBL := d.topBL) (topBag := d.topBag) hcur_ok hu_m hpart'
    have hloop' : rcPassStepModel isComp d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag u cur =
        rcPassLoopModel isComp d.m d.capOut d.B0 d.active d.role d.partner d.topBL d.topBag d.st0 (i + 1) := by
      rw [hcur_eq]; cases isComp <;> rfl
    have hinv' : RcPassInv isComp d (i + 1)
        (rcPassStepModel isComp d.m d.capOut d.B0 d.role d.partner d.topBL d.topBag u cur) := by
      rw [RcPassInv_def]; exact ⟨by wr_omega, hloop', hok'⟩
    sep_step -- i := i + 1
  · rw [RcPassInv_def] at hinv
    rcases hinv with ⟨hi_le, hcur_eq, _⟩
    have hi_eq : i = d.alive := by wr_omega
    subst hi_eq; subst hcur_eq
    sep_step -- return nextOut
  · rw [RcPassInv_def]; exact ⟨Nat.zero_le _, by cases isComp <;> rfl, hst0_ok⟩

theorem rcApplyRakePass_meets {ws : ℕ} {prog : Program} {f rakeStepP : ℕ} {Tstep : ℕ → ℕ}
    (hp : prog.procs[f]? = some (rcApplyRakePass rakeStepP))
    (hstep : Meets ws prog rakeStepP ((rcApplyRakeStepSpec ws).withCost fun d _ => Tstep d.B0)) :
    Meets ws prog f ((rcApplyRakePassSpec ws).withCost fun d _ => d.alive * (Tstep d.B0 + 40) + 30) :=
  rcApplyPass_meets false hp hstep

theorem rcApplyCompPass_meets {ws : ℕ} {prog : Program} {f compStepP : ℕ} {Tstep : ℕ → ℕ}
    (hp : prog.procs[f]? = some (rcApplyCompPass compStepP))
    (hstep : Meets ws prog compStepP ((rcApplyCompStepSpec ws).withCost fun d _ => Tstep d.B0)) :
    Meets ws prog f ((rcApplyCompPassSpec ws).withCost fun d _ => d.alive * (Tstep d.B0 + 40) + 30) :=
  rcApplyPass_meets true hp hstep

end WramShallowPasses

end MinorDecomp.Dyn
