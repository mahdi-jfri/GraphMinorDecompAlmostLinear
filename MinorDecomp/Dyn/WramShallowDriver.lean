module

public import MinorDecomp.Dyn.WramShallowRound
import MinorDecomp.Wram.FastArithHook

/-!
# Outer Shallow Binary TD Driver (`[BH98, Lemma 2.2]`)

Verifies the outer `O(log m)`-round loop `rcShallowLoop` in true linear time
`O(m · (B0 + 1) + 1)` (`rcShallowLoop_meets`), and assembles `shallowDriverMod`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std

section WramShallowLoop

/-- Outer `O(log m)`-round loop of `[BH98, Lemma 2.2]` (`O(m · (B0 + 1) + 1)` total work):
repeatedly calls `roundP` while `1 < alive`, returning the final `nextOut`. -/
wram_def rcShallowLoop (roundP : ℕ)
    (pAct, pActNext, alive0, pRole, pPartner,
     pCPar, pCLeft, pCRight, pOutNode, pTopBL, pBotBL, pTopBag, pBotBag,
     pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, pTmp, pRes, m, capOut, B0, nextOut0) {
  alive := alive0
  nextOut := nextOut0
  while 1 < alive {
    _r := roundP(pAct, pActNext, alive, pRole, pPartner,
                 pCPar, pCLeft, pCRight, pOutNode, pTopBL, pBotBL, pTopBag, pBotBag,
                 pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, pTmp, pRes, m, capOut, B0, nextOut)
    alive := mem[pRes]
    nextOut := mem[pRes + 1]
  }
  return nextOut
}

/-- Abstract per-round contract for `rcShallowLoop`. -/
structure RcLoopIn where
  m : ℕ
  alive0 : ℕ
  capOut : ℕ
  B0 : ℕ
  active0 : List ℕ
  topBL : List ℕ
  topBag : List ℕ
  st0 : RcPassState
  capTmp : ℕ
  Inv : ℕ → List ℕ → RcPassState → Prop

def rcShallowLoopSpec (ws : ℕ) : Spec RcLoopIn where
  pre := fun d args =>
    ⨆ (pAct : ℕ) (pActNext : ℕ) (pRole : ℕ) (pPartner : ℕ)
      (pCPar : ℕ) (pCLeft : ℕ) (pCRight : ℕ) (pOutNode : ℕ)
      (pTopBL : ℕ) (pBotBL : ℕ) (pTopBag : ℕ) (pBotBag : ℕ)
      (pOutPar : ℕ) (pOutLeft : ℕ) (pOutRight : ℕ) (pOutBL : ℕ) (pOutBag : ℕ) (pTmp : ℕ) (pRes : ℕ),
      ⌜args = [pAct, pActNext, d.alive0, pRole, pPartner,
               pCPar, pCLeft, pCRight, pOutNode, pTopBL, pBotBL, pTopBag, pBotBag,
               pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, pTmp, pRes,
               d.m, d.capOut, d.B0, d.st0.nextOut] ∧
        1 < 2 ^ ws ∧ pRes + 2 < 2 ^ ws ∧
        d.Inv d.alive0 d.active0 d.st0 ∧
        (∀ alive active st, 1 < alive → d.Inv alive active st →
          let res := rcRoundModel d.m d.capOut d.B0 d.topBL d.topBag active alive st
          RcRoundPre ws d.m alive d.capOut d.B0 d.capTmp active d.topBL d.topBag st ∧
          res.2.1 ≤ alive ∧ alive + 1 ≤ 6 * (alive - res.2.1) ∧
          d.Inv res.2.1 (res.1 ++ active.drop res.2.1) res.2.2)⌝ *
      Assn.list pAct d.active0 * Assn.block pActNext d.m *
      Assn.list pRole (List.replicate d.m 0) * Assn.list pPartner (List.replicate d.m d.m) *
      Assn.list pCPar d.st0.cPar * Assn.list pCLeft d.st0.cLeft * Assn.list pCRight d.st0.cRight *
      Assn.list pOutNode d.st0.outNode * Assn.list pTopBL d.topBL * Assn.list pBotBL d.st0.botBL *
      Assn.list pTopBag d.topBag * Assn.list pBotBag d.st0.botBag *
      Assn.list pOutPar d.st0.out.outPar * Assn.list pOutLeft d.st0.out.outLeft *
      Assn.list pOutRight d.st0.out.outRight * Assn.list pOutBL d.st0.out.outBL *
      Assn.list pOutBag d.st0.out.outBag * Assn.block pTmp d.capTmp * Assn.block pRes 2
  post := fun d args nxt =>
    ⨆ (pAct : ℕ) (pActNext : ℕ) (pRole : ℕ) (pPartner : ℕ)
      (pCPar : ℕ) (pCLeft : ℕ) (pCRight : ℕ) (pOutNode : ℕ)
      (pTopBL : ℕ) (pBotBL : ℕ) (pTopBag : ℕ) (pBotBag : ℕ)
      (pOutPar : ℕ) (pOutLeft : ℕ) (pOutRight : ℕ) (pOutBL : ℕ) (pOutBag : ℕ) (pTmp : ℕ) (pRes : ℕ)
      (actF : List ℕ) (stF : RcPassState),
      ⌜args = [pAct, pActNext, d.alive0, pRole, pPartner,
               pCPar, pCLeft, pCRight, pOutNode, pTopBL, pBotBL, pTopBag, pBotBag,
               pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, pTmp, pRes,
               d.m, d.capOut, d.B0, d.st0.nextOut] ∧
        (∃ aliveF ≤ 1, d.Inv aliveF actF stF) ∧ nxt = stF.nextOut⌝ *
      Assn.list pAct actF * Assn.block pActNext d.m *
      Assn.list pRole (List.replicate d.m 0) * Assn.list pPartner (List.replicate d.m d.m) *
      Assn.list pCPar stF.cPar * Assn.list pCLeft stF.cLeft * Assn.list pCRight stF.cRight *
      Assn.list pOutNode stF.outNode * Assn.list pTopBL d.topBL * Assn.list pBotBL stF.botBL *
      Assn.list pTopBag d.topBag * Assn.list pBotBag stF.botBag *
      Assn.list pOutPar stF.out.outPar * Assn.list pOutLeft stF.out.outLeft *
      Assn.list pOutRight stF.out.outRight * Assn.list pOutBL stF.out.outBL *
      Assn.list pOutBag stF.out.outBag * Assn.block pTmp d.capTmp * Assn.block pRes 2

set_option maxHeartbeats 500000 in
theorem rcShallowLoop_meets {ws : ℕ} {prog : Program} {f roundP : ℕ} {K : ℕ}
    (hp : prog.procs[f]? = some (rcShallowLoop roundP))
    (hround : Meets ws prog roundP ((rcShallowRoundSpec ws).withCost fun d _ =>
      K * (d.alive * (d.B0 + 1) + 1))) :
    Meets ws prog f ((rcShallowLoopSpec ws).withCost fun d _ =>
      6 * (2 * K + 40) * (d.B0 + 1) * d.alive0 + 40) := by
  sep_enter d with h1_ws hpRes_ws hinv0 hstep
  sep_apply (block_two_split_sd pRes)
  sep_words
  wr_set cB := (2 * K + 40) * (d.B0 + 1) with hcB_def
  sep_step -- alive := alive0
  sep_step -- nextOut := nextOut0
  sep_while (fun st : ℕ × List ℕ × RcPassState × ℕ × ℕ × ℕ =>
    (⟨[pAct, pActNext, d.alive0, pRole, pPartner,
        pCPar, pCLeft, pCRight, pOutNode, pTopBL, pBotBL, pTopBag, pBotBag,
        pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, pTmp, pRes,
        d.m, d.capOut, d.B0, d.st0.nextOut,
        st.1, st.2.2.1.nextOut, st.2.2.2.1],
      d.Inv st.1 st.2.1 st.2.2.1,
      6 * cB * st.1 + 12,
      [Assn.list pAct st.2.1, Assn.block pActNext d.m,
       Assn.list pRole (List.replicate d.m 0), Assn.list pPartner (List.replicate d.m d.m),
       Assn.list pCPar st.2.2.1.cPar, Assn.list pCLeft st.2.2.1.cLeft, Assn.list pCRight st.2.2.1.cRight,
       Assn.list pOutNode st.2.2.1.outNode, Assn.list pTopBL d.topBL, Assn.list pBotBL st.2.2.1.botBL,
       Assn.list pTopBag d.topBag, Assn.list pBotBag st.2.2.1.botBag,
       Assn.list pOutPar st.2.2.1.out.outPar, Assn.list pOutLeft st.2.2.1.out.outLeft,
       Assn.list pOutRight st.2.2.1.out.outRight, Assn.list pOutBL st.2.2.1.out.outBL,
       Assn.list pOutBag st.2.2.1.out.outBag, Assn.block pTmp d.capTmp,
       Assn.list pRes [st.2.2.2.2.1, st.2.2.2.2.2]]⟩ : SInv))
    (fun st => st.1)
    from (d.alive0, d.active0, d.st0, 0, a, b)
    with ⟨alive, active, st, r0, ra, rb⟩
  · have hal2 : 2 ≤ alive := by wr_omega
    obtain ⟨hrpre, hle, h6, hinv'⟩ := hstep alive active st hcond hinv
    wr_set res := rcRoundModel d.m d.capOut d.B0 d.topBL d.topBag active alive st
    have hgeom : res.2.1 < alive := by wr_omega
    have hgeom_sum : 6 * res.2.1 + alive ≤ 6 * alive := by wr_omega
    have hpRes_1 : pRes + 1 < 2 ^ ws := by wr_omega
    sep_apply (Assn.list_le_block (a := pRes) (l := [ra, rb]) (n := 2) rfl)
    sep_step from (RcRoundIn.mk d.m alive d.capOut d.B0 active d.topBL d.topBag st d.capTmp)
    sep_step -- alive := mem[pRes]
    sep_step -- nextOut := mem[pRes + 1]
    have halive_eq : alive_1 = res.2.1 := by simpa [res] using halive_1
    have hcost_round : K * (alive * (d.B0 + 1) + 1) + 40 ≤ cB * alive := by
      have h1 : alive * (d.B0 + 1) + 1 ≤ 2 * (alive * (d.B0 + 1)) := by
        have : 1 ≤ alive * (d.B0 + 1) := Nat.mul_pos (by wr_omega) (Nat.succ_pos _)
        wr_omega
      have h2 : K * (alive * (d.B0 + 1) + 1) ≤ 2 * K * (d.B0 + 1) * alive := by
        calc K * (alive * (d.B0 + 1) + 1) ≤ K * (2 * (alive * (d.B0 + 1))) := Nat.mul_le_mul_left K h1
          _ = 2 * K * (d.B0 + 1) * alive := by ring
      have h3 : 40 ≤ 40 * (d.B0 + 1) * alive := by
        have : 1 ≤ (d.B0 + 1) * alive := Nat.mul_pos (Nat.succ_pos _) (by wr_omega)
        calc 40 ≤ 40 * ((d.B0 + 1) * alive) := Nat.le_mul_of_pos_right 40 this
          _ = 40 * (d.B0 + 1) * alive := by ring
      have h4 : cB * alive = 2 * K * (d.B0 + 1) * alive + 40 * (d.B0 + 1) * alive := by rw [hcB_def]; ring
      wr_omega
    have hgeom_mul : 6 * cB * res.2.1 + cB * alive ≤ 6 * cB * alive := by
      calc 6 * cB * res.2.1 + cB * alive = cB * (6 * res.2.1 + alive) := by ring
        _ ≤ cB * (6 * alive) := Nat.mul_le_mul_left cB hgeom_sum
        _ = 6 * cB * alive := by ring
    have htot_nat : 6 * cB * alive_1 + K * (alive * (d.B0 + 1) + 1) + 40 ≤ 6 * cB * alive := by
      rw [halive_eq]; wr_omega
    have htot_int : ((6 * cB * alive_1 + K * (alive * (d.B0 + 1) + 1) + 40 : ℕ) : ℤ) ≤
        ((6 * cB * alive : ℕ) : ℤ) := Nat.cast_le.mpr htot_nat
    push_cast at htot_int ⊢
    wr_linarith
    -- the count of live nodes decreases
    simp at halive_1; simp only [res] at hgeom; wr_omega
  · have hex_inv : ∃ aliveF ≤ 1, d.Inv aliveF active st := ⟨alive, by wr_omega, hinv⟩
    sep_apply (Assn.list_le_block (a := pRes) (l := [ra, rb]) (n := 2) rfl)
    sep_step -- return nextOut
  · rw [hcB_def]; push_cast; ring_nf; wr_linarith

/-- Complete outer driver module for `[BH98, Lemma 2.2]`. -/
def shallowDriverMod : Module String :=
  ⟨[
    ("rcApplyRakeStep", fun i => rcApplyRakeStep (i "rcApplyRakeOne")),
    ("rcApplyRakePass", fun i => rcApplyRakePass (i "rcApplyRakeStep")),
    ("rcApplyCompStep", fun i => rcApplyCompStep (i "rcApplyCompOne")),
    ("rcApplyCompPass", fun i => rcApplyCompPass (i "rcApplyCompStep")),
    ("rcShallowRound", fun i => rcShallowRound (i "rcPassRake") (i "rcPassCompress")
      (i "rcApplyRakePass") (i "rcApplyCompPass") (i "rcCompactActive") (i "copy")),
    ("rcShallowLoop", fun i => rcShallowLoop (i "rcShallowRound"))
  ]⟩

theorem shallowDriverMod_noRand : shallowDriverMod.NoRand := by
  wram_no_rand

end WramShallowLoop

end MinorDecomp.Dyn
