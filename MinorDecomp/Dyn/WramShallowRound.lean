module

public import MinorDecomp.Dyn.WramShallowCompPass

/-!
# One Full 2-Portal Rake-and-Compress Round (`[BH98, Lemma 2.2]`)

Implements and verifies `rcShallowRound` (`O(alive · (B0 + 1) + 1)`), split from
`WramShallowDriver.lean` so each file compiles in well under 40 seconds.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std

section WramShallowRound

/-- Pure model of one full rake-and-compress round starting from `(active, alive, st0)`. -/
def rcRoundModel (m capOut B0 : ℕ) (topBL topBag active : List ℕ) (alive : ℕ)
    (st0 : RcPassState) : List ℕ × ℕ × RcPassState :=
  let (role1, part1) := rcRakeStep m st0.cPar st0.cLeft st0.cRight active alive
  let (role2, part2) := rcCompressStep m st0.cLeft st0.cRight active role1 part1 alive
  let st1 := rcRakeApplyLoopModel m capOut B0 active role2 part2 topBL topBag st0 alive
  let st2 := rcCompApplyLoopModel m capOut B0 active role2 part2 topBL topBag st1 alive
  let comp := rcCompactStep m active role2 part2 alive
  (comp.1, comp.1.length, st2)

/-- One full 2-portal rake-and-compress round (`O(alive · (B0 + 1) + 1)`). -/
wram_def rcShallowRound (passRakeP passCompP applyRakeP applyCompP compactP copyP : ℕ)
    (pAct, pActNext, alive, pRole, pPartner,
     pCPar, pCLeft, pCRight, pOutNode, pTopBL, pBotBL, pTopBag, pBotBag,
     pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, pTmp, pRes, m, capOut, B0, nextOut0) {
  _r1 := passRakeP(pCPar, pCLeft, pCRight, pAct, alive, m, pRole, pPartner)
  _r2 := passCompP(pCLeft, pCRight, pAct, alive, m, pRole, pPartner)
  nxt1 := applyRakeP(pAct, alive, pRole, pPartner, pCLeft, pCRight, pOutNode, pTopBL, pBotBL, pTopBag, pBotBag,
                     pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, pTmp, m, capOut, B0, nextOut0)
  nxt2 := applyCompP(pAct, alive, pRole, pPartner, pCPar, pCLeft, pCRight, pOutNode, pTopBL, pBotBL, pTopBag, pBotBag,
                     pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, pTmp, m, capOut, B0, nxt1)
  newAlive := compactP(pAct, alive, m, pRole, pPartner, pActNext)
  _r3 := copyP(pActNext, pAct, newAlive)
  mem[pRes] := newAlive
  mem[pRes + 1] := nxt2
  return 0
}

/-- Preconditions for `rcShallowRoundSpec`. -/
def RcRoundPre (ws : ℕ) (m alive capOut B0 capTmp : ℕ) (active topBL topBag : List ℕ) (st0 : RcPassState) : Prop :=
  let (role1, part1) := rcRakeStep m st0.cPar st0.cLeft st0.cRight active alive
  let (role2, part2) := rcCompressStep m st0.cLeft st0.cRight active role1 part1 alive
  let st1 := rcRakeApplyLoopModel m capOut B0 active role2 part2 topBL topBag st0 alive
  alive ≤ active.length ∧ active.length = m ∧
  topBL.length = m ∧ topBag.length = m * B0 ∧
  (∀ x < m, topBL.getD x 0 ≤ B0 ∧
    ((flatRow topBag B0 x).take (topBL.getD x 0)).Pairwise (· < ·)) ∧
  RcPassStateOk m capOut B0 st0 ∧
  (∀ u < m, st0.cPar.getD u m ≤ m ∧ st0.cLeft.getD u m ≤ m ∧ st0.cRight.getD u m ≤ m) ∧
  (∀ i < alive, active.getD i m < m) ∧
  (∀ i < alive, role2.getD (active.getD i m) 0 = 2 →
    part2.getD (active.getD i m) m < m ∧ active.getD i m ≠ part2.getD (active.getD i m) m ∧
    (rcRakeApplyLoopModel m capOut B0 active role2 part2 topBL topBag st0 i).nextOut < capOut) ∧
  (∀ i < alive, role2.getD (active.getD i m) 0 = 3 →
    part2.getD (active.getD i m) m < m ∧ active.getD i m ≠ part2.getD (active.getD i m) m ∧
    (rcCompApplyLoopModel m capOut B0 active role2 part2 topBL topBag st1 i).nextOut < capOut) ∧
  (rcCompactStep m active role2 part2 alive).2.1 = List.replicate m 0 ∧
  (rcCompactStep m active role2 part2 alive).2.2 = List.replicate m m ∧
  2 * B0 ≤ capTmp ∧
  m * B0 + capOut * (3 * B0) + capTmp + 3 * B0 + 2 * m + 64 < 2 ^ ws

structure RcRoundIn where
  m : ℕ
  alive : ℕ
  capOut : ℕ
  B0 : ℕ
  active : List ℕ
  topBL : List ℕ
  topBag : List ℕ
  st0 : RcPassState
  capTmp : ℕ

def rcShallowRoundSpec (ws : ℕ) : Spec RcRoundIn where
  pre := fun d args =>
    ⨆ (pAct : ℕ) (pActNext : ℕ) (pRole : ℕ) (pPartner : ℕ)
      (pCPar : ℕ) (pCLeft : ℕ) (pCRight : ℕ) (pOutNode : ℕ)
      (pTopBL : ℕ) (pBotBL : ℕ) (pTopBag : ℕ) (pBotBag : ℕ)
      (pOutPar : ℕ) (pOutLeft : ℕ) (pOutRight : ℕ) (pOutBL : ℕ) (pOutBag : ℕ) (pTmp : ℕ) (pRes : ℕ),
      ⌜args = [pAct, pActNext, d.alive, pRole, pPartner,
               pCPar, pCLeft, pCRight, pOutNode, pTopBL, pBotBL, pTopBag, pBotBag,
               pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, pTmp, pRes,
               d.m, d.capOut, d.B0, d.st0.nextOut] ∧
        pRes + 2 < 2 ^ ws ∧
        RcRoundPre ws d.m d.alive d.capOut d.B0 d.capTmp d.active d.topBL d.topBag d.st0⌝ *
      Assn.list pAct d.active * Assn.block pActNext d.m *
      Assn.list pRole (List.replicate d.m 0) * Assn.list pPartner (List.replicate d.m d.m) *
      Assn.list pCPar d.st0.cPar * Assn.list pCLeft d.st0.cLeft * Assn.list pCRight d.st0.cRight *
      Assn.list pOutNode d.st0.outNode * Assn.list pTopBL d.topBL * Assn.list pBotBL d.st0.botBL *
      Assn.list pTopBag d.topBag * Assn.list pBotBag d.st0.botBag *
      Assn.list pOutPar d.st0.out.outPar * Assn.list pOutLeft d.st0.out.outLeft *
      Assn.list pOutRight d.st0.out.outRight * Assn.list pOutBL d.st0.out.outBL *
      Assn.list pOutBag d.st0.out.outBag * Assn.block pTmp d.capTmp * Assn.block pRes 2
  post := fun d args r =>
    ⨆ (pAct : ℕ) (pActNext : ℕ) (pRole : ℕ) (pPartner : ℕ)
      (pCPar : ℕ) (pCLeft : ℕ) (pCRight : ℕ) (pOutNode : ℕ)
      (pTopBL : ℕ) (pBotBL : ℕ) (pTopBag : ℕ) (pBotBag : ℕ)
      (pOutPar : ℕ) (pOutLeft : ℕ) (pOutRight : ℕ) (pOutBL : ℕ) (pOutBag : ℕ) (pTmp : ℕ) (pRes : ℕ),
      let res := rcRoundModel d.m d.capOut d.B0 d.topBL d.topBag d.active d.alive d.st0
      let active' := res.1 ++ d.active.drop res.2.1
      ⌜args = [pAct, pActNext, d.alive, pRole, pPartner,
               pCPar, pCLeft, pCRight, pOutNode, pTopBL, pBotBL, pTopBag, pBotBag,
               pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, pTmp, pRes,
               d.m, d.capOut, d.B0, d.st0.nextOut] ∧ r = 0⌝ *
      Assn.list pAct active' * Assn.block pActNext d.m *
      Assn.list pRole (List.replicate d.m 0) * Assn.list pPartner (List.replicate d.m d.m) *
      Assn.list pCPar res.2.2.cPar * Assn.list pCLeft res.2.2.cLeft * Assn.list pCRight res.2.2.cRight *
      Assn.list pOutNode res.2.2.outNode * Assn.list pTopBL d.topBL * Assn.list pBotBL res.2.2.botBL *
      Assn.list pTopBag d.topBag * Assn.list pBotBag res.2.2.botBag *
      Assn.list pOutPar res.2.2.out.outPar * Assn.list pOutLeft res.2.2.out.outLeft *
      Assn.list pOutRight res.2.2.out.outRight * Assn.list pOutBL res.2.2.out.outBL *
      Assn.list pOutBag res.2.2.out.outBag * Assn.block pTmp d.capTmp *
      Assn.list pRes [res.2.1, res.2.2.nextOut]

lemma list_block_merge_sd {p k cap : ℕ} {l : List ℕ}
    (hlen : l.length = k) (hk : k ≤ cap) :
    Assn.list p l * Assn.block (p + k) (cap - k) ≤ Assn.block p cap := by
  conv_rhs => rw [show cap = k + (cap - k) by wr_omega, Assn.block_add]
  rw [Assn.le_def]
  rintro s c ⟨s1, s2, c1, c2, hdisj, hunion, hsum, h1, h2⟩
  exact ⟨s1, s2, c1, c2, hdisj, hunion, hsum, Assn.list_le_block hlen s1 c1 h1, h2⟩

lemma block_two_split_sd (p : ℕ) :
    Assn.block p 2 = (⨆ a : ℕ, ⨆ b : ℕ, Assn.list p [a, b]) := by
  simp only [Assn.block]
  apply le_antisymm
  · rw [iSup_le_iff]; intro l
    by_cases hl : l.length = 2
    · cases l with
      | nil => simp at hl
      | cons a l1 =>
        cases l1 with
        | nil => simp at hl
        | cons b l2 =>
          cases l2 with
          | nil =>
            simp only [hl, Assn.pure_true, one_mul]
            exact le_trans (le_iSup (fun b' => Assn.list p [a, b']) b)
              (le_iSup (fun a' => ⨆ b', Assn.list p [a', b']) a)
          | cons _ _ => simp at hl
    · simp only [hl, Assn.pure_false_mul]; exact bot_le
  · rw [iSup_le_iff]; intro a; rw [iSup_le_iff]; intro b
    exact le_trans (by simp) (le_iSup (fun l : List ℕ => ⌜l.length = 2⌝ * Assn.list p l) [a, b])

private lemma rcRakeApplyLoopModel_cPar (m capOut B0 : ℕ) (active role part topBL topBag : List ℕ)
    (st0 : RcPassState) : ∀ k, (rcRakeApplyLoopModel m capOut B0 active role part topBL topBag st0 k).cPar = st0.cPar
  | 0 => rfl
  | k + 1 => by
    dsimp only [rcRakeApplyLoopModel, rcRakeApplyStepModel]
    split_ifs <;> exact rcRakeApplyLoopModel_cPar m capOut B0 active role part topBL topBag st0 k

set_option maxHeartbeats 800000 in
theorem rcShallowRound_meets {ws : ℕ} {prog : Program}
    {f passRakeP passCompP applyRakeP applyCompP compactP copyP : ℕ}
    {Tpr Tpc Tcm Tcopy : ℕ → ℕ} {Tar Tac : ℕ → ℕ → ℕ}
    (hp : prog.procs[f]? = some (rcShallowRound passRakeP passCompP applyRakeP applyCompP compactP copyP))
    (hpr : Meets ws prog passRakeP ((rcPassRakeSpec ws).withCost fun d _ => Tpr d.alive))
    (hpc : Meets ws prog passCompP ((rcPassCompressSpec ws).withCost fun d _ => Tpc d.alive))
    (har : Meets ws prog applyRakeP ((rcApplyRakePassSpec ws).withCost fun d _ => Tar d.alive d.B0))
    (hac : Meets ws prog applyCompP ((rcApplyCompPassSpec ws).withCost fun d _ => Tac d.alive d.B0))
    (hcm : Meets ws prog compactP ((rcCompactActiveSpec ws).withCost fun d _ => Tcm d.alive))
    (hcopy : Meets ws prog copyP ((copySpec ws).withCost fun x _ => Tcopy x.1.length))
    (hcopy_mono : ∀ a b, a ≤ b → Tcopy a ≤ Tcopy b) :
    Meets ws prog f ((rcShallowRoundSpec ws).withCost fun d _ =>
      Tpr d.alive + Tpc d.alive + Tar d.alive d.B0 + Tac d.alive d.B0 + Tcm d.alive + Tcopy d.alive + 120) := by
  sep_enter d with hpRes_ws hpre
  rcases hpre with ⟨halive, hact_len, htbl, htbag, htop_ok, hst0_ok, hch_le, hact_lt, hrk_ok, hcp_ok, hres_r, hres_p, htmp, hws⟩
  sep_apply (block_two_split_sd pRes)
  sep_words
  have hst0_cPar := hst0_ok.1
  have hst0_cLeft := hst0_ok.2.1
  have hst0_cRight := hst0_ok.2.2.1
  have hpar_le : ∀ u < d.m, d.st0.cPar.getD u d.m ≤ d.m := fun u hu => (hch_le u hu).1
  have hch2_le : ∀ u < d.m, d.st0.cLeft.getD u d.m ≤ d.m ∧ d.st0.cRight.getD u d.m ≤ d.m :=
    fun u hu => (hch_le u hu).2
  sep_step from (RcRakeIn.mk d.m d.alive d.st0.cPar d.st0.cLeft d.st0.cRight d.active)
  wr_set r1 := (rcRakeStep d.m d.st0.cPar d.st0.cLeft d.st0.cRight d.active d.alive).1
  wr_set p1 := (rcRakeStep d.m d.st0.cPar d.st0.cLeft d.st0.cRight d.active d.alive).2
  have hr1_len : r1.length = d.m := (rcRakeStep_length ..).1
  have hp1_len : p1.length = d.m := (rcRakeStep_length ..).2
  sep_step from (RcCompressIn.mk d.m d.alive d.st0.cLeft d.st0.cRight d.active r1 p1)
  wr_set r2 := (rcCompressStep d.m d.st0.cLeft d.st0.cRight d.active r1 p1 d.alive).1
  wr_set p2 := (rcCompressStep d.m d.st0.cLeft d.st0.cRight d.active r1 p1 d.alive).2
  have hr2_len : r2.length = d.m := (rcCompressStep_length _ _ _ _ _ _ hr1_len hp1_len _).1
  have hp2_len : p2.length = d.m := (rcCompressStep_length _ _ _ _ _ _ hr1_len hp1_len _).2
  have hrk_all : ∀ i < d.alive, d.active.getD i d.m < d.m ∧
      (r2.getD (d.active.getD i d.m) 0 = 2 →
        p2.getD (d.active.getD i d.m) d.m < d.m ∧ d.active.getD i d.m ≠ p2.getD (d.active.getD i d.m) d.m ∧
        (rcRakeApplyLoopModel d.m d.capOut d.B0 d.active r2 p2 d.topBL d.topBag d.st0 i).nextOut < d.capOut) :=
    fun i hi => ⟨hact_lt i hi, hrk_ok i hi⟩
  sep_step from (RcPassIn.mk d.m d.alive d.capOut d.B0 d.active r2 p2 d.topBL d.topBag d.st0 d.capTmp)
  wr_set st1 := rcRakeApplyLoopModel d.m d.capOut d.B0 d.active r2 p2 d.topBL d.topBag d.st0 d.alive
  have hst1_ok : RcPassStateOk d.m d.capOut d.B0 st1 := by
    have hloop_ok : ∀ k ≤ d.alive, RcPassStateOk d.m d.capOut d.B0
        (rcRakeApplyLoopModel d.m d.capOut d.B0 d.active r2 p2 d.topBL d.topBag d.st0 k) := by
      intro k hk
      induction k with
      | zero => exact hst0_ok
      | succ k ih =>
        exact rcRakeApplyStepModel_ok (topBL := d.topBL) (topBag := d.topBag) (ih (by wr_omega))
          (hact_lt k (by wr_omega)) (hrk_ok k (by wr_omega))
    exact hloop_ok d.alive le_rfl
  have hcp_all : ∀ i < d.alive, d.active.getD i d.m < d.m ∧
      (r2.getD (d.active.getD i d.m) 0 = 3 →
        p2.getD (d.active.getD i d.m) d.m < d.m ∧ d.active.getD i d.m ≠ p2.getD (d.active.getD i d.m) d.m ∧
        (rcCompApplyLoopModel d.m d.capOut d.B0 d.active r2 p2 d.topBL d.topBag st1 i).nextOut < d.capOut) :=
    fun i hi => ⟨hact_lt i hi, hcp_ok i hi⟩
  have hst1_cPar : d.st0.cPar = st1.cPar := (rcRakeApplyLoopModel_cPar ..).symm
  sep_apply (show Assn.list pCPar d.st0.cPar = Assn.list pCPar st1.cPar from congrArg _ hst1_cPar)
  sep_step from (RcPassIn.mk d.m d.alive d.capOut d.B0 d.active r2 p2 d.topBL d.topBag st1 d.capTmp)
  wr_set st2 := rcCompApplyLoopModel d.m d.capOut d.B0 d.active r2 p2 d.topBL d.topBag st1 d.alive
  sep_step from (RcCompactIn.mk d.m d.alive d.active r2 p2 d.m)
  wr_set comp := rcCompactStep d.m d.active r2 p2 d.alive
  have hcomp_le : comp.1.length ≤ d.alive := (rcCompactStep_lengths _ _ _ _ hr2_len hp2_len _).1
  have hact_split : Assn.list pAct d.active =
      Assn.list pAct (d.active.take comp.1.length) *
      Assn.list (pAct + comp.1.length) (d.active.drop comp.1.length) := by
    conv_lhs => rw [← List.take_append_drop comp.1.length d.active]
    rw [Assn.list_append, List.length_take, Nat.min_eq_left (by wr_omega)]
  sep_apply hact_split
  have htake_len : (d.active.take comp.1.length).length = comp.1.length := by
    rw [List.length_take]; wr_omega
  have hTcopy_le : (Tcopy comp.1.length : ℤ) ≤ Tcopy d.alive := Nat.cast_le.mpr (hcopy_mono _ _ hcomp_le)
  sep_step from (comp.1, d.active.take comp.1.length)
  sep_apply (show Assn.list pAct comp.1 * Assn.list (pAct + comp.1.length) (d.active.drop comp.1.length) =
    Assn.list pAct (comp.1 ++ d.active.drop comp.1.length) from (Assn.list_append _ _ _).symm)
  sep_apply (list_block_merge_sd (p := pActNext) (k := comp.1.length) (cap := d.m) rfl (by wr_omega))
  sep_apply (show Assn.list pRole comp.2.1 = Assn.list pRole (List.replicate d.m 0) from congrArg _ hres_r)
  sep_apply (show Assn.list pPartner comp.2.2 = Assn.list pPartner (List.replicate d.m d.m) from congrArg _ hres_p)
  have hpRes_1 : pRes + 1 < 2 ^ ws := by wr_omega
  sep_step -- mem[pRes] := newAlive
  sep_step -- mem[pRes + 1] := nxt2
  have hres_eq : (([a, b].set 0 newAlive).set 1 nxt2) =
      [(rcRoundModel d.m d.capOut d.B0 d.topBL d.topBag d.active d.alive d.st0).2.1,
       (rcRoundModel d.m d.capOut d.B0 d.topBL d.topBag d.active d.alive d.st0).2.2.nextOut] := by
    simp [hnewAlive, hnxt2, rcRoundModel, comp, st2, st1, r2, p2, r1, p1]
  sep_apply (show Assn.list pRes (([a, b].set 0 newAlive).set 1 nxt2) =
    Assn.list pRes [(rcRoundModel d.m d.capOut d.B0 d.topBL d.topBag d.active d.alive d.st0).2.1,
      (rcRoundModel d.m d.capOut d.B0 d.topBL d.topBag d.active d.alive d.st0).2.2.nextOut] from congrArg _ hres_eq)
  sep_step -- return 0

end WramShallowRound

end MinorDecomp.Dyn
