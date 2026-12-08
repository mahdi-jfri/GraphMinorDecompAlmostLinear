module

public import MinorDecomp.Society.LiftAlgoSpec
public import MinorDecomp.Society.LiftAlgoMath1
public import MinorDecomp.Society.LiftAlgoBridge
public import MinorDecomp.Society.LiftAlgoDrivers
public import MinorDecomp.Society.LiftAlgoFrame
public import MinorDecomp.Society.LiftAlgoEmit
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 4 Word-RAM drivers for Lemma 8.7 (`Lift`)

This file implements and verifies Phase 4 of the linear-time word-RAM algorithm for **Lemma 8.7
(Lifting through terminal partitions)** (Section 8) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026), split into three compact modular procedures:
* `lift_phase4a`: build `cdT1`/`onCD`, run BFS 4 (`SideOut`), and compact kept flags into
  `ksArr`/`newFlag`.
* `lift_phase4b1`: emit the peeled map `M_out_G`, write its outer face slot, and initialize the
  non-vortex cell output state `[0, off + 2]`.
* `lift_phase4b2`: emit all non-vortex cells `ordCells_G`, patch the cell count, emit the new vortex
  cell `c_new_G`, patch `center`, and write `[outBuf, R_G.encode.length]` at `out2`.
* `lift_phase4`: top-level Phase 4 wrapper invoking `lift_phase4a`, `lift_phase4b1`, and
  `lift_phase4b2`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep

@[expose] public section

/-- Bundled parameters for `lift_phase4Spec` and `lift_phase4aSpec`. -/
structure Phase4Input where
  D : LiftInputData
  B_cap : Finset ℕ
  R_cap : Rendition
  f_in : Fin R_cap.map.F
  C_D : List (Fin R_cap.map.F)
  D_algo : List ℕ
  out2_0 : List ℕ

/-! ## Phase 4a: `cdT1`, `onCD`, BFS 4 (`SideOut`), and kept-flag compaction -/

/-- Phase 4a: build `cdT1`/`onCD`, run BFS 4 (`SideOut`), and compact kept flags into
`ksArr`/`newFlag`, returning `FOut = ks.length`. -/
wram_def lift_phase4a (buildCdP bfsMap3P buildKeptP : ℕ) (pRcap, stkF, lenD, hp) {
  F := mem[pRcap]
  pT0 := pRcap + 1
  pT1 := pT0 + F
  pT2 := pT1 + F
  outer := mem[pT2 + F + F]
  cdT1 := hp
  onCD := cdT1 + F
  isSideOut := onCD + F
  q4 := isSideOut + F
  ksArr := q4 + F
  newFlag := ksArr + F
  tmp := buildCdP(pT0, pT1, pT2, F, stkF, lenD, cdT1, onCD)
  tmp := bfsMap3P(pT0, pT1, pT2, onCD, outer, F, isSideOut, q4)
  FOut := buildKeptP(pT2, F, isSideOut, ksArr, newFlag)
  return FOut
}

def lift_phase4aSpec (w : ℕ) : Spec Phase4Input where
  pre := fun x args =>
    let D := x.D; let B_cap := x.B_cap; let R_cap := x.R_cap
    let F := R_cap.map.F
    ⨆ (pRcap : ℕ) (pStkF : ℕ) (hp : ℕ),
      ⌜args = [pRcap, pStkF, x.C_D.length, hp] ∧
        D.IsValid ∧ R_cap.IsRendition D.S_cap_algo ∧
        IsDiskMap D.S_cap_algo B_cap R_cap ∧
        D.AlgoCycleValid R_cap x.f_in x.C_D x.D_algo ∧
        x.C_D.length ≤ F ∧
        pRcap + R_cap.encode.length < 2 ^ w ∧
        pStkF + x.C_D.length < 2 ^ w ∧
        hp + 6 * F < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      (pRcap ↦ F) *
      Assn.list (pRcap + 1) (rendT0 R_cap) *
      Assn.list (pRcap + 1 + F) (rendT1 R_cap) *
      Assn.list (pRcap + 1 + 2 * F) (rendT2 R_cap) *
      (pRcap + 1 + 4 * F ↦ R_cap.outer) *
      Assn.list pStkF (x.C_D.map Fin.val) *
      Assn.free hp (6 * F)
  post := fun x args ret =>
    let R_cap := x.R_cap
    let F := R_cap.map.F
    ⨆ (pRcap : ℕ) (pStkF : ℕ) (hp : ℕ) (cdT1 : List ℕ) (vis : List ℕ)
      (ks : List ℕ) (newFlag : List ℕ),
      ⌜args = [pRcap, pStkF, x.C_D.length, hp] ∧
        ret = ks.length ∧
        cdT1.length = F ∧
        (∀ z : Fin F, cdT1.getD z.1 0 = (LiftInputData.cdT1Aux R_cap.map.toMap x.C_D z).1) ∧
        vis.length = F ∧
        (∀ z : Fin F, vis.getD z.1 0 ≠ 0 ↔ LiftInputData.sideOutProp R_cap x.C_D z) ∧
        ks = keptOutPrefix (rendT2 R_cap) vis F ∧
        newFlag = newFlagPrefix (rendT2 R_cap) vis (List.replicate F 0) F⌝ *
      (pRcap ↦ F) *
      Assn.list (pRcap + 1) (rendT0 R_cap) *
      Assn.list (pRcap + 1 + F) (rendT1 R_cap) *
      Assn.list (pRcap + 1 + 2 * F) (rendT2 R_cap) *
      (pRcap + 1 + 4 * F ↦ R_cap.outer) *
      Assn.list pStkF (x.C_D.map Fin.val) *
      Assn.list hp cdT1 *
      Assn.block (hp + F) F *
      Assn.list (hp + 2 * F) vis *
      Assn.block (hp + 3 * F) F *
      Assn.list (hp + 4 * F) (ks ++ (List.replicate F 0).drop ks.length) *
      Assn.list (hp + 5 * F) newFlag

private lemma phase4a_free_split (hp F : ℕ) :
    Assn.free hp (6 * F) =
    Assn.list hp (List.replicate F 0) *
    Assn.list (hp + F) (List.replicate F 0) *
    Assn.list (hp + (F + F)) (List.replicate F 0) *
    Assn.list (hp + (F + F + F)) (List.replicate F 0) *
    Assn.list (hp + (F + F + F + F)) (List.replicate F 0) *
    Assn.list (hp + (F + F + F + F + F)) (List.replicate F 0) := by
  have hsum : 6 * F = F + F + F + F + F + F := by wr_omega
  rw [hsum,
    lift_free_split hp (F + F + F + F + F) F,
    lift_free_split hp (F + F + F + F) F,
    lift_free_split hp (F + F + F) F,
    lift_free_split hp (F + F) F,
    lift_free_split hp F F]
  rfl

set_option maxHeartbeats 1200000 in
theorem lift_phase4a_meets {w : ℕ} {prog : Program}
    {f buildCdP bfsMap3P buildKeptP : ℕ}
    (hproc : prog.procs[f]? = some (lift_phase4a buildCdP bfsMap3P buildKeptP))
    (hBuildCd : Meets w prog buildCdP ((lift_buildCdT1AndOnCDSpec w).withCost fun x _ =>
      45 * x.1 + 135 * x.2.2.2.2.1.length + 80))
    (hBfs : Meets w prog bfsMap3P ((lift_bfsMap3Spec w).withCost fun x _ => 170 * x.1 + 50))
    (hKept : Meets w prog buildKeptP ((lift_buildKeptFlagsSpec w).withCost fun x _ => 95 * x.1 + 35)) :
    Meets w prog f ((lift_phase4aSpec w).withCost fun x _ => 445 * x.R_cap.map.F + 280) := by
  sep_enter x with hD hR hDM hACV hCD_le_F hfitRc hfitStkF hfithp hw1
  rcases x with ⟨D, B_cap, R_cap, f_in, C_D, D_algo, out2_0⟩
  dsimp only at *
  let F := R_cap.map.F
  have hRlen := rendition_encode_length_eq R_cap
  have houter : R_cap.outer < F := hDM.2.1.choose
  have hCD_pos : 0 < C_D.length := by have := hACV.hCD_len; wr_omega
  have ht012 : ∀ u < F, (rendT0 R_cap).getD u 0 < F ∧ (rendT1 R_cap).getD u 0 < F ∧ (rendT2 R_cap).getD u 0 < F := by
    intro u hu
    rw [rendT0_getD R_cap ⟨u, hu⟩, rendT1_getD R_cap ⟨u, hu⟩, rendT2_getD R_cap ⟨u, hu⟩]
    exact ⟨(R_cap.map.t0 ⟨u, hu⟩).2, (R_cap.map.t1 ⟨u, hu⟩).2, (R_cap.map.t2 ⟨u, hu⟩).2⟩
  sep_step; subst hF_1
  sep_step -- pT0 := pRcap + 1
  sep_step; subst hpT1
  sep_step; subst hpT2
  sep_step -- outer := mem[pT2 + F + F]
  sep_step -- cdT1 := hp
  sep_step; subst honCD
  sep_step; subst hisSideOut
  sep_step; subst hq4
  sep_step; subst hksArr
  sep_step; subst hnewFlag
  sep_apply (phase4a_free_split hp F)
  have hcd_map_len : (C_D.map Fin.val).length = C_D.length := List.length_map _
  have hcd_lt : ∀ i < (C_D.map Fin.val).length, (C_D.map Fin.val).getD i 0 < F := by
    intro i hi; rw [List.getD_eq_getElem _ _ hi, List.getElem_map]; exact (C_D[i]'(by wr_omega)).2
  sep_step from (F, rendT0 R_cap, rendT1 R_cap, rendT2 R_cap, C_D.map Fin.val,
    List.replicate F 0, List.replicate F 0)
  focus
    obtain ⟨cdT1, hcdT1_def⟩ : ∃ cdT1,
      cdT1PatchPrefix (rendT0 R_cap) (C_D.map Fin.val) (rendT1 R_cap) (C_D.map Fin.val).length = cdT1 := ⟨_, rfl⟩
    obtain ⟨onCD, honCD_def⟩ : ∃ onCD,
      onCDMarkPrefix (rendT0 R_cap) (rendT2 R_cap) (C_D.map Fin.val) (List.replicate F 0) (C_D.map Fin.val).length = onCD := ⟨_, rfl⟩
    rw [hcdT1_def, honCD_def]
    obtain ⟨hcdT1l, honCDl, hcdT1_eq, honCD_iff⟩ := phase4_cdT1_onCD_spec hR C_D hACV.hCD_cyc hCD_pos
    rw [hcdT1_def] at hcdT1l hcdT1_eq
    rw [honCD_def] at honCDl honCD_iff
    sep_step from (F, rendT0 R_cap, rendT1 R_cap, rendT2 R_cap, onCD, R_cap.outer, List.replicate F 0)
      with hvisLen hqLen _ hvis01 hvisIff
    focus
      have hSO_iff := phase4_bfs4_iff hR hDM C_D onCD vis honCD_iff hvis01 hvisIff
      sep_step from (F, rendT2 R_cap, vis, List.replicate F 0, List.replicate F 0)
      focus
        subst hFOut
        obtain ⟨ks, hks_def⟩ : ∃ ks, keptOutPrefix (rendT2 R_cap) vis F = ks := ⟨_, rfl⟩
        obtain ⟨newFlag, hnf_def⟩ : ∃ newFlag, newFlagPrefix (rendT2 R_cap) vis (List.replicate F 0) F = newFlag := ⟨_, rfl⟩
        rw [hks_def, hnf_def]
        sep_apply lift_list_le_block_eq (a := hp + F) (l := onCD) (n := F) honCDl
        sep_apply lift_list_le_block_eq (a := hp + (F + F + F)) (l := qOut) (n := F) hqLen
        sep_run
        all_goals
          first
          | exact hks_def.symm | exact hnf_def.symm
      all_goals
        try simp only [rendT2_length]
        first | done | rfl | wr_omega | exact fun z hz => (ht012 z hz).2.2
    all_goals
      try simp only [rendT0_length, rendT1_length, rendT2_length]
      first | done | rfl
  all_goals
    try simp only [rendT0_length, rendT1_length, rendT2_length]
    first | done | rfl | wr_omega | exact fun z hz => ⟨(ht012 z hz).1, (ht012 z hz).2.2⟩

/-! ## Phase 4b1: emit `M_out_G`, write `outer`, and initialize `st2` -/

/-- Bundled parameters for `lift_phase4b1Spec`. -/
structure Phase4b1Input where
  D : LiftInputData
  B_cap : Finset ℕ
  R_cap : Rendition
  f_in : Fin R_cap.map.F
  C_D : List (Fin R_cap.map.F)
  D_algo : List ℕ
  cdT1 : List ℕ
  vis : List ℕ
  ks : List ℕ
  newFlag : List ℕ

/-- Phase 4b1: emit `M_out_G` into `outBuf`, write `outer` at `outBuf + off`, initialize
`st2 := [0, off + 2]`, and return `numOrdSlot = off + 1`. -/
wram_def lift_phase4b1 (emitMapP : ℕ) (pRcap, rCapLen, nJ, baseG, nG, mG, hp, FOut) {
  F := mem[pRcap]
  pT0 := pRcap + 1
  pT2 := pT0 + F + F
  pLab := pT2 + F
  outer := mem[pLab + F]
  cdT1 := hp
  ksArr := hp + F + F + F + F
  newFlag := ksArr + F
  inOutV := newFlag + F
  st2 := inOutV + nG + mG
  outBuf := st2 + 2
  off := emitMapP(pT0, pT2, pLab, cdT1, ksArr, newFlag, FOut, nJ, baseG, inOutV, outBuf)
  mem[outBuf + off] := mem[newFlag + outer]
  mem[st2] := 0
  mem[st2 + 1] := off + 2
  return off + 1
}

def lift_phase4b1Spec (w : ℕ) : Spec Phase4b1Input where
  pre := fun x args =>
    let D := x.D; let B_cap := x.B_cap; let R_cap := x.R_cap
    let F := R_cap.map.F
    let outCap := 2 * R_cap.encode.length + D.G.n + D.G.m + 10
    ⨆ (pRcap : ℕ) (hp : ℕ),
      ⌜args = [pRcap, R_cap.encode.length, D.J.n, D.baseG, D.G.n, D.G.m, hp, x.ks.length] ∧
        D.IsValid ∧ DiskBagGuarantees D.S_cap_algo B_cap ∧
        R_cap.IsRendition D.S_cap_algo ∧ DiskCellStructure D.S_cap_algo B_cap R_cap ∧
        IsDiskMap D.S_cap_algo B_cap R_cap ∧
        D.AlgoCycleValid R_cap x.f_in x.C_D x.D_algo ∧
        x.cdT1.length = F ∧
        (∀ z : Fin F, x.cdT1.getD z.1 0 = (LiftInputData.cdT1Aux R_cap.map.toMap x.C_D z).1) ∧
        x.vis.length = F ∧
        (∀ z : Fin F, x.vis.getD z.1 0 ≠ 0 ↔ LiftInputData.sideOutProp R_cap x.C_D z) ∧
        x.ks = keptOutPrefix (rendT2 R_cap) x.vis F ∧
        x.newFlag = newFlagPrefix (rendT2 R_cap) x.vis (List.replicate F 0) F ∧
        pRcap + R_cap.encode.length < 2 ^ w ∧
        hp + (6 * F + D.G.n + D.G.m + 2 + outCap) < 2 ^ w ∧
        D.J.n < 2 ^ w ∧ D.baseG < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      (pRcap ↦ F) *
      Assn.list (pRcap + 1) (rendT0 R_cap) *
      Assn.list (pRcap + 1 + 2 * F) (rendT2 R_cap) *
      Assn.list (pRcap + 1 + 3 * F) (rendLab R_cap) *
      (pRcap + 1 + 4 * F ↦ R_cap.outer) *
      Assn.list hp x.cdT1 *
      Assn.list (hp + 4 * F) (x.ks ++ (List.replicate F 0).drop x.ks.length) *
      Assn.list (hp + 5 * F) x.newFlag *
      Assn.list (hp + 6 * F) (List.replicate D.G.n 0) *
      Assn.list (hp + 6 * F + D.G.n + D.G.m) (List.replicate 2 0) *
      Assn.list (hp + 6 * F + D.G.n + D.G.m + 2) (List.replicate outCap 0)
  post := fun x args ret =>
    let D := x.D; let R_cap := x.R_cap
    let F := R_cap.map.F
    let outCap := 2 * R_cap.encode.length + D.G.n + D.G.m + 10
    let mapWords := [x.ks.length] ++
      ((List.range x.ks.length).map fun i => x.newFlag.getD ((rendT0 R_cap).getD (x.ks.getD i 0) 0) 0) ++
      ((List.range x.ks.length).map fun i => x.newFlag.getD (x.cdT1.getD (x.ks.getD i 0) 0) 0) ++
      ((List.range x.ks.length).map fun i => x.newFlag.getD ((rendT2 R_cap).getD (x.ks.getD i 0) 0) 0) ++
      ((List.range x.ks.length).map fun i => toGNum D.J.n D.baseG ((rendLab R_cap).getD (x.ks.getD i 0) 0 - 1) + 1)
    let inV1 := markMapVertsPrefix (rendLab R_cap) x.ks D.J.n D.baseG (List.replicate D.G.n 0) x.ks.length
    let outPref1 := mapWords ++ [x.newFlag.getD R_cap.outer 0, 0]
    let outTail1 := (List.replicate outCap 0).drop (1 + 4 * x.ks.length + 2)
    ⨆ (pRcap : ℕ) (hp : ℕ),
      ⌜args = [pRcap, R_cap.encode.length, D.J.n, D.baseG, D.G.n, D.G.m, hp, x.ks.length] ∧
        ret = 1 + 4 * x.ks.length + 1⌝ *
      (pRcap ↦ F) *
      Assn.list (pRcap + 1) (rendT0 R_cap) *
      Assn.list (pRcap + 1 + 2 * F) (rendT2 R_cap) *
      Assn.list (pRcap + 1 + 3 * F) (rendLab R_cap) *
      (pRcap + 1 + 4 * F ↦ R_cap.outer) *
      Assn.list hp x.cdT1 *
      Assn.list (hp + 4 * F) (x.ks ++ (List.replicate F 0).drop x.ks.length) *
      Assn.list (hp + 5 * F) x.newFlag *
      Assn.list (hp + 6 * F) inV1 *
      Assn.list (hp + 6 * F + D.G.n + D.G.m) [0, outPref1.length] *
      Assn.list (hp + 6 * F + D.G.n + D.G.m + 2) (outPref1 ++ outTail1)

set_option maxHeartbeats 1200000 in
theorem lift_phase4b1_meets {w : ℕ} {prog : Program} {f emitMapP : ℕ}
    (hproc : prog.procs[f]? = some (lift_phase4b1 emitMapP))
    (hEmitMap : Meets w prog emitMapP ((lift_emitOutMapSpec w).withCost fun x _ => 115 * x.2.1 + 50)) :
    Meets w prog f ((lift_phase4b1Spec w).withCost fun x _ => 115 * x.R_cap.map.F + 180) := by
  sep_enter x with hD hBG hR hDCS hDM hACV hcdT1l hcdT1_eq hvisLen hSO_iff hks_def hnf_def
    hfitRc hfithp hnJfit hbaseFit hw1
  rcases x with ⟨D, B_cap, R_cap, f_in, C_D, D_algo, cdT1, vis, ks, newFlag⟩
  dsimp only at *
  let F := R_cap.map.F
  let outCap := 2 * R_cap.encode.length + D.G.n + D.G.m + 10
  have hDMp := diskMap_encode_props hR hDM
  have hRlen := rendition_encode_length_eq R_cap
  have houter : R_cap.outer < F := hDM.2.1.choose
  have ht012 : ∀ u < F, (rendT0 R_cap).getD u 0 < F ∧ (rendT1 R_cap).getD u 0 < F ∧ (rendT2 R_cap).getD u 0 < F := by
    intro u hu
    rw [rendT0_getD R_cap ⟨u, hu⟩, rendT1_getD R_cap ⟨u, hu⟩, rendT2_getD R_cap ⟨u, hu⟩]
    exact ⟨(R_cap.map.t0 ⟨u, hu⟩).2, (R_cap.map.t1 ⟨u, hu⟩).2, (R_cap.map.t2 ⟨u, hu⟩).2⟩
  have hlab_pos : ∀ z < F, 0 < (rendLab R_cap).getD z 0 := fun z hz => by
    rw [(hDMp.2 ⟨z, hz⟩).2.1]; wr_omega
  have hks_sp := phase4_kept_newFlag_spec (R_cap := R_cap) vis
  dsimp only at hks_sp
  rw [← hks_def, ← hnf_def] at hks_sp
  have hnf_len : newFlag.length = F := hks_sp.2.2.1
  have hks_le_F : ks.length ≤ F := hks_def.symm ▸ keptOutPrefix_length_le (rendT2 R_cap) vis F
  have hks_lt : ∀ i < ks.length, (ks ++ (List.replicate F 0).drop ks.length).getD i 0 < F := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_left hi]
    have h1 : ks[i]'hi = ((LiftInputData.keptOutFlags R_cap.map.toMap
        (fun z => decide (vis.getD z.1 0 ≠ 0))).map Fin.val)[i]'(by rw [← hks_sp.1]; exact hi) := by
      congr 1; exact hks_sp.1
    rw [h1, List.getElem_map]; exact (_ : Fin F).2
  have hks_getD_eq : ∀ i < ks.length, (ks ++ (List.replicate F 0).drop ks.length).getD i 0 = ks.getD i 0 := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_left hi, ← List.getD_eq_getElem _ _ hi]
  obtain ⟨_, hkept_b, _, _⟩ := phase4_emit_bounds D hD hBG hR hDCS hDM hACV vis hSO_iff
  dsimp only at hkept_b
  rw [← hks_def] at hkept_b
  have hmapB : ∀ z < F, (rendT0 R_cap).getD z 0 < F ∧ cdT1.getD z 0 < F ∧
      (rendT2 R_cap).getD z 0 < F ∧ 0 < (rendLab R_cap).getD z 0 := fun z hz =>
    ⟨(ht012 z hz).1, by rw [hcdT1_eq ⟨z, hz⟩]; exact (LiftInputData.cdT1Aux R_cap.map.toMap C_D ⟨z, hz⟩).2,
     (ht012 z hz).2.2, hlab_pos z hz⟩
  sep_step; subst hF_1
  sep_step -- pT0 := pRcap + 1
  sep_step; subst hpT2
  sep_step; subst hpLab
  sep_step -- outer := mem[pLab + F]
  sep_step -- cdT1 := hp
  sep_step; subst hksArr
  sep_step; subst hnewFlag_1
  sep_step; subst hinOutV
  sep_step; subst hst2
  sep_step; subst houtBuf
  sep_step from (F, ks.length, rendT0 R_cap, rendT2 R_cap, rendLab R_cap, cdT1,
    ks ++ (List.replicate F 0).drop ks.length, newFlag, D.J.n, D.baseG,
    List.replicate D.G.n 0, List.replicate outCap 0)
  focus
    subst hoff
    have hmapW_eq :
        let encT0 := (List.range ks.length).map fun i =>
          newFlag.getD ((rendT0 R_cap).getD ((ks ++ (List.replicate F 0).drop ks.length).getD i 0) 0) 0
        let encT1 := (List.range ks.length).map fun i =>
          newFlag.getD (cdT1.getD ((ks ++ (List.replicate F 0).drop ks.length).getD i 0) 0) 0
        let encT2 := (List.range ks.length).map fun i =>
          newFlag.getD ((rendT2 R_cap).getD ((ks ++ (List.replicate F 0).drop ks.length).getD i 0) 0) 0
        let encLab := (List.range ks.length).map fun i =>
          toGNum D.J.n D.baseG ((rendLab R_cap).getD ((ks ++ (List.replicate F 0).drop ks.length).getD i 0) 0 - 1) + 1
        [ks.length] ++ encT0 ++ encT1 ++ encT2 ++ encLab =
        [ks.length] ++
          ((List.range ks.length).map fun i => newFlag.getD ((rendT0 R_cap).getD (ks.getD i 0) 0) 0) ++
          ((List.range ks.length).map fun i => newFlag.getD (cdT1.getD (ks.getD i 0) 0) 0) ++
          ((List.range ks.length).map fun i => newFlag.getD ((rendT2 R_cap).getD (ks.getD i 0) 0) 0) ++
          ((List.range ks.length).map fun i => toGNum D.J.n D.baseG ((rendLab R_cap).getD (ks.getD i 0) 0 - 1) + 1) := by
      dsimp only
      have hm0 := List.map_congr_left (f := fun i => newFlag.getD ((rendT0 R_cap).getD ((ks ++ (List.replicate F 0).drop ks.length).getD i 0) 0) 0)
        (g := fun i => newFlag.getD ((rendT0 R_cap).getD (ks.getD i 0) 0) 0) (l := List.range ks.length)
        (fun i hi => by rw [hks_getD_eq i (List.mem_range.mp hi)])
      have hm1 := List.map_congr_left (f := fun i => newFlag.getD (cdT1.getD ((ks ++ (List.replicate F 0).drop ks.length).getD i 0) 0) 0)
        (g := fun i => newFlag.getD (cdT1.getD (ks.getD i 0) 0) 0) (l := List.range ks.length)
        (fun i hi => by rw [hks_getD_eq i (List.mem_range.mp hi)])
      have hm2 := List.map_congr_left (f := fun i => newFlag.getD ((rendT2 R_cap).getD ((ks ++ (List.replicate F 0).drop ks.length).getD i 0) 0) 0)
        (g := fun i => newFlag.getD ((rendT2 R_cap).getD (ks.getD i 0) 0) 0) (l := List.range ks.length)
        (fun i hi => by rw [hks_getD_eq i (List.mem_range.mp hi)])
      have hm3 := List.map_congr_left (f := fun i => toGNum D.J.n D.baseG ((rendLab R_cap).getD ((ks ++ (List.replicate F 0).drop ks.length).getD i 0) 0 - 1) + 1)
        (g := fun i => toGNum D.J.n D.baseG ((rendLab R_cap).getD (ks.getD i 0) 0 - 1) + 1) (l := List.range ks.length)
        (fun i hi => by rw [hks_getD_eq i (List.mem_range.mp hi)])
      rw [hm0, hm1, hm2, hm3]
    have hinV1_eq : markMapVertsPrefix (rendLab R_cap) (ks ++ (List.replicate F 0).drop ks.length)
        D.J.n D.baseG (List.replicate D.G.n 0) ks.length =
        markMapVertsPrefix (rendLab R_cap) ks D.J.n D.baseG (List.replicate D.G.n 0) ks.length := by
      have hgen : ∀ k ≤ ks.length,
          markMapVertsPrefix (rendLab R_cap) (ks ++ (List.replicate F 0).drop ks.length)
            D.J.n D.baseG (List.replicate D.G.n 0) k =
          markMapVertsPrefix (rendLab R_cap) ks D.J.n D.baseG (List.replicate D.G.n 0) k := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k ih => intro hk; unfold markMapVertsPrefix; rw [ih (by wr_omega), hks_getD_eq k (by wr_omega)]
      exact hgen ks.length (le_refl _)
    sep_apply (congrArg (Assn.list (hp + 6 * F)) hinV1_eq)
    obtain ⟨mapWords, hmw_def⟩ : ∃ mapWords,
      [ks.length] ++
        ((List.range ks.length).map fun i => newFlag.getD ((rendT0 R_cap).getD (ks.getD i 0) 0) 0) ++
        ((List.range ks.length).map fun i => newFlag.getD (cdT1.getD (ks.getD i 0) 0) 0) ++
        ((List.range ks.length).map fun i => newFlag.getD ((rendT2 R_cap).getD (ks.getD i 0) 0) 0) ++
        ((List.range ks.length).map fun i => toGNum D.J.n D.baseG ((rendLab R_cap).getD (ks.getD i 0) 0 - 1) + 1) =
      mapWords := ⟨_, rfl⟩
    have hmw_len : mapWords.length = 1 + 4 * ks.length := by rw [← hmw_def]; simp; wr_omega
    sep_apply (congrArg (fun xs => Assn.list (hp + 6 * F + D.G.n + D.G.m + 2)
      (xs ++ (List.replicate outCap 0).drop (1 + 4 * ks.length))) (hmapW_eq.trans hmw_def))
    have houtBuf_addr : hp + 6 * F + D.G.n + D.G.m + 2 =
        hp + F + F + F + F + F + F + D.G.n + D.G.m + 2 := by wr_omega
    have hst2_addr : hp + 6 * F + D.G.n + D.G.m =
        hp + F + F + F + F + F + F + D.G.n + D.G.m := by wr_omega
    rw [houtBuf_addr, hst2_addr]
    have hnf_outer : newFlag[R_cap.outer]'(by rw [hnf_len]; exact houter) =
        newFlag.getD R_cap.outer 0 := (List.getD_eq_getElem newFlag 0 (by rw [hnf_len]; exact houter)).symm
    have hset_outer :
        (mapWords ++ (List.replicate outCap 0).drop (1 + 4 * ks.length)).set (1 + 4 * ks.length)
          (newFlag.getD R_cap.outer 0) =
        (mapWords ++ [newFlag.getD R_cap.outer 0, 0]) ++
          (List.replicate outCap 0).drop (1 + 4 * ks.length + 2) := by
      rw [lift_set_append_drop (by simp [outCap, hRlen]; wr_omega) hmw_len]
      have hdrop1 : (List.replicate outCap 0).drop (1 + 4 * ks.length + 1) =
          0 :: (List.replicate outCap 0).drop (1 + 4 * ks.length + 2) := by
        rw [List.drop_replicate, List.drop_replicate,
          show outCap - (1 + 4 * ks.length + 1) = (outCap - (1 + 4 * ks.length + 2)) + 1 by
            simp [outCap, hRlen]; wr_omega, List.replicate_succ]
      rw [hdrop1]; simp [List.append_assoc]
    sep_step -- mem[outBuf + off] := mem[newFlag + outer]
    rw [hnf_outer, hset_outer]
    sep_step -- mem[st2] := 0
    sep_step -- mem[st2 + 1] := off + 2
    have hst2_eq : ((List.replicate 2 0).set 0 0).set 1 (1 + 4 * ks.length + 2) =
        [0, (mapWords ++ [newFlag.getD R_cap.outer 0, 0]).length] := by
      simp [hmw_len]
    rw [hst2_eq, ← hmw_def]
    sep_run
  all_goals
    try simp only [rendT0_length, rendT2_length, rendLab_length, List.length_replicate]
    first
    | done | wr_omega
    | exact fun i hi => by rw [hks_getD_eq i hi]; exact hkept_b i hi

/-! ## Phase 4b2: emit `ordCells_G`, `c_new_G`, patch counts, write `out2` -/

/-- Bundled parameters for `lift_phase4b2Spec`. -/
structure Phase4b2Input where
  D : LiftInputData
  B_cap : Finset ℕ
  R_cap : Rendition
  f_in : Fin R_cap.map.F
  C_D : List (Fin R_cap.map.F)
  D_algo : List ℕ
  cdT1 : List ℕ
  vis : List ℕ
  ks : List ℕ
  newFlag : List ℕ
  out2_0 : List ℕ

/-- Phase 4b2: emit all non-vortex cells `ordCells_G`, patch `numOrd + 1`, emit the vortex cell
`c_new_G`, patch `center := numOrd`, write `[outBuf, R_G.encode.length]` at `out2`, and return
`hpEnd = outBuf + outCap`. -/
wram_def lift_phase4b2 (emitOrdP emitVortexP : ℕ)
    (pRcap, rCapLen, capKind, capOrig, nJ, baseG, nG, mG, stkF, stkV, lenD, hp, numOrdSlot, out2) {
  F := mem[pRcap]
  numCells := mem[pRcap + 2 + F + F + F + F]
  pCells := pRcap + 3 + F + F + F + F
  isSideOut := hp + F + F
  newFlag := isSideOut + F + F + F
  inOutV := newFlag + F
  inOutE := inOutV + nG
  st2 := inOutE + mG
  outBuf := st2 + 2
  outCap := rCapLen + rCapLen + nG + mG + 10
  hpEnd := outBuf + outCap
  tmp := emitOrdP(pCells, numCells, isSideOut, newFlag, capKind, capOrig, nJ, baseG, inOutV, inOutE, outBuf, st2)
  numOrd := mem[st2]
  curOut := mem[st2 + 1]
  mem[outBuf + numOrdSlot] := numOrd + 1
  faceV := mem[newFlag + mem[stkF]]
  endPos := emitVortexP(stkV, lenD, nJ, baseG, nG, mG, inOutV, inOutE, faceV, outBuf, curOut)
  mem[outBuf + endPos] := numOrd
  mem[out2] := outBuf
  mem[out2 + 1] := endPos + 1
  return hpEnd
}

def lift_phase4b2Spec (w : ℕ) : Spec Phase4b2Input where
  pre := fun x args =>
    let D := x.D; let B_cap := x.B_cap; let R_cap := x.R_cap
    let F := R_cap.map.F
    let outCap := 2 * R_cap.encode.length + D.G.n + D.G.m + 10
    let mapWords := [x.ks.length] ++
      ((List.range x.ks.length).map fun i => x.newFlag.getD ((rendT0 R_cap).getD (x.ks.getD i 0) 0) 0) ++
      ((List.range x.ks.length).map fun i => x.newFlag.getD (x.cdT1.getD (x.ks.getD i 0) 0) 0) ++
      ((List.range x.ks.length).map fun i => x.newFlag.getD ((rendT2 R_cap).getD (x.ks.getD i 0) 0) 0) ++
      ((List.range x.ks.length).map fun i => toGNum D.J.n D.baseG ((rendLab R_cap).getD (x.ks.getD i 0) 0 - 1) + 1)
    let inV1 := markMapVertsPrefix (rendLab R_cap) x.ks D.J.n D.baseG (List.replicate D.G.n 0) x.ks.length
    let outPref1 := mapWords ++ [x.newFlag.getD R_cap.outer 0, 0]
    let outTail1 := (List.replicate outCap 0).drop (1 + 4 * x.ks.length + 2)
    ⨆ (pRcap : ℕ) (pCK : ℕ) (pCO : ℕ) (pStkF : ℕ) (pStkV : ℕ) (hp : ℕ) (out2 : ℕ),
      ⌜args = [pRcap, R_cap.encode.length, pCK, pCO, D.J.n, D.baseG, D.G.n, D.G.m,
          pStkF, pStkV, x.C_D.length, hp, 1 + 4 * x.ks.length + 1, out2] ∧
        D.IsValid ∧ DiskBagGuarantees D.S_cap_algo B_cap ∧
        R_cap.IsRendition D.S_cap_algo ∧ DiskCellStructure D.S_cap_algo B_cap R_cap ∧
        IsDiskMap D.S_cap_algo B_cap R_cap ∧
        D.AlgoCycleValid R_cap x.f_in x.C_D x.D_algo ∧
        x.C_D.length = x.D_algo.length ∧ x.C_D.length ≤ F ∧ x.out2_0.length = 2 ∧
        x.cdT1.length = F ∧
        (∀ z : Fin F, x.cdT1.getD z.1 0 = (LiftInputData.cdT1Aux R_cap.map.toMap x.C_D z).1) ∧
        x.vis.length = F ∧
        (∀ z : Fin F, x.vis.getD z.1 0 ≠ 0 ↔ LiftInputData.sideOutProp R_cap x.C_D z) ∧
        x.ks = keptOutPrefix (rendT2 R_cap) x.vis F ∧
        x.newFlag = newFlagPrefix (rendT2 R_cap) x.vis (List.replicate F 0) F ∧
        pRcap + R_cap.encode.length < 2 ^ w ∧
        pCK + D.capKind.length < 2 ^ w ∧ pCO + D.capOrig.length < 2 ^ w ∧
        pStkF + x.C_D.length < 2 ^ w ∧ pStkV + x.D_algo.length < 2 ^ w ∧
        hp + (6 * F + D.G.n + D.G.m + 2 + outCap) < 2 ^ w ∧
        out2 + 2 < 2 ^ w ∧ D.J.n < 2 ^ w ∧ D.baseG < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      (pRcap ↦ F) *
      (pRcap + 2 + 4 * F ↦ R_cap.cells.length) *
      Assn.list (pRcap + 3 + 4 * F) (R_cap.cells.flatMap Cell.encode) *
      Assn.list pCK D.capKind * Assn.list pCO D.capOrig *
      Assn.list pStkF (x.C_D.map Fin.val) * Assn.list pStkV x.D_algo *
      Assn.list (hp + 2 * F) x.vis *
      Assn.list (hp + 5 * F) x.newFlag *
      Assn.list (hp + 6 * F) inV1 *
      Assn.list (hp + 6 * F + D.G.n) (List.replicate D.G.m 0) *
      Assn.list (hp + 6 * F + D.G.n + D.G.m) [0, outPref1.length] *
      Assn.list (hp + 6 * F + D.G.n + D.G.m + 2) (outPref1 ++ outTail1) *
      Assn.list out2 x.out2_0
  post := fun x args ret =>
    let D := x.D; let R_cap := x.R_cap
    let F := R_cap.map.F
    let outCap := 2 * R_cap.encode.length + D.G.n + D.G.m + 10
    ⨆ (pRcap : ℕ) (pCK : ℕ) (pCO : ℕ) (pStkF : ℕ) (pStkV : ℕ) (hp : ℕ) (out2 : ℕ)
      (R_G : Rendition),
      let outBuf := hp + (6 * F + D.G.n + D.G.m + 2)
      ⌜args = [pRcap, R_cap.encode.length, pCK, pCO, D.J.n, D.baseG, D.G.n, D.G.m,
          pStkF, pStkV, x.C_D.length, hp, 1 + 4 * x.ks.length + 1, out2] ∧
        ret = outBuf + outCap ∧
        R_G.encode.length ≤ outCap ∧
        R_G.IsRendition ⟨D.G, D.Ω⟩ ∧ R_G.IsCylindrical ∧
        R_G.DepthAtMost ⟨D.G, D.Ω⟩ (D.d + 2 * (D.s / 2) + 6)⌝ *
      (pRcap ↦ F) *
      (pRcap + 2 + 4 * F ↦ R_cap.cells.length) *
      Assn.list (pRcap + 3 + 4 * F) (R_cap.cells.flatMap Cell.encode) *
      Assn.list pCK D.capKind * Assn.list pCO D.capOrig *
      Assn.list pStkF (x.C_D.map Fin.val) * Assn.list pStkV x.D_algo *
      Assn.list (hp + 2 * F) x.vis *
      Assn.list (hp + 5 * F) x.newFlag *
      Assn.block (hp + 6 * F) (D.G.n + D.G.m + 2) *
      Assn.list outBuf R_G.encode *
      Assn.block (outBuf + R_G.encode.length) (outCap - R_G.encode.length) *
      Assn.list out2 [outBuf, R_G.encode.length]

private lemma phase4b_scratch_le_block {a nG mG : ℕ} {lV lE lSt : List ℕ}
    (hV : lV.length = nG) (hE : lE.length = mG) (hSt : lSt.length = 2) :
    Assn.list a lV * Assn.list (a + nG) lE * Assn.list (a + nG + mG) lSt ≤
    Assn.block a (nG + mG + 2) := by
  have b0 := lift_list_le_block_eq (a := a) hV
  have b1 := lift_list_le_block_eq (a := a + nG) hE
  have b2 := lift_list_le_block_eq (a := a + nG + mG) hSt
  calc _ ≤ Assn.block a nG * Assn.block (a + nG) mG * Assn.block (a + nG + mG) 2 :=
        mul_le_mul' (mul_le_mul' b0 b1) b2
    _ = Assn.block a (nG + mG + 2) := by
        rw [lift_block_merge rfl, lift_block_merge (by wr_omega)]

set_option maxHeartbeats 1600000 in
theorem lift_phase4b2_meets {w : ℕ} {prog : Program} {f emitOrdP emitVortexP : ℕ}
    (hproc : prog.procs[f]? = some (lift_phase4b2 emitOrdP emitVortexP))
    (hEmitOrd : Meets w prog emitOrdP ((lift_emitOrdCellsSpec w).withCost fun x _ =>
      185 * (x.1.flatMap Cell.encode).length + 40))
    (hEmitVortex : Meets w prog emitVortexP ((lift_emitVortexCellSpec w).withCost fun x _ =>
      160 * x.1.length + 70 * x.2.2.2.1 + 70 * x.2.2.2.2.1 + 180)) :
    Meets w prog f ((lift_phase4b2Spec w).withCost fun x _ =>
      160 * x.R_cap.map.F + 185 * (x.R_cap.cells.flatMap Cell.encode).length +
      70 * x.D.G.n + 70 * x.D.G.m + 420) := by
  sep_enter x with hD hBG hR hDCS hDM hACV hCD_len_eq hCD_le_F hout2l
    hcdT1l hcdT1_eq hvisLen hSO_iff hks_def hnf_def
    hfitRc hfitCK hfitCO hfitStkF hfitStkV hfithp hfitOut2 hnJfit hbaseFit hw1
  rcases x with ⟨D, B_cap, R_cap, f_in, C_D, D_algo, cdT1, vis, ks, newFlag, out2_0⟩
  dsimp only at *
  let F := R_cap.map.F
  let outCap := 2 * R_cap.encode.length + D.G.n + D.G.m + 10
  have hRlen := rendition_encode_length_eq R_cap
  have hCD_pos : 0 < C_D.length := by have := hACV.hCD_len; wr_omega
  have hcells_4 := four_mul_length_le_flatMap_encode R_cap.cells
  have hCK_CO_len : D.capKind.length = D.capOrig.length := by
    simp [LiftInputData.capKind, LiftInputData.capOrig]
  have hks_sp := phase4_kept_newFlag_spec (R_cap := R_cap) vis
  dsimp only at hks_sp
  rw [← hks_def, ← hnf_def] at hks_sp
  have hnf_len : newFlag.length = F := hks_sp.2.2.1
  have hks_le_F : ks.length ≤ F := hks_def.symm ▸ keptOutPrefix_length_le (rendT2 R_cap) vis F
  obtain ⟨hRG_corr, _, hcell_b, hD_b⟩ :=
    phase4_emit_bounds D hD hBG hR hDCS hDM hACV vis hSO_iff
  obtain ⟨mapWords, hmw_def⟩ : ∃ mapWords,
    [ks.length] ++
      ((List.range ks.length).map fun i => newFlag.getD ((rendT0 R_cap).getD (ks.getD i 0) 0) 0) ++
      ((List.range ks.length).map fun i => newFlag.getD (cdT1.getD (ks.getD i 0) 0) 0) ++
      ((List.range ks.length).map fun i => newFlag.getD ((rendT2 R_cap).getD (ks.getD i 0) 0) 0) ++
      ((List.range ks.length).map fun i => toGNum D.J.n D.baseG ((rendLab R_cap).getD (ks.getD i 0) 0 - 1) + 1) =
    mapWords := ⟨_, rfl⟩
  obtain ⟨inV1, hinV1_def⟩ : ∃ inV1,
    markMapVertsPrefix (rendLab R_cap) ks D.J.n D.baseG (List.replicate D.G.n 0) ks.length = inV1 := ⟨_, rfl⟩
  rw [hmw_def, hinV1_def]
  have hmw_len : mapWords.length = 1 + 4 * ks.length := by rw [← hmw_def]; simp; wr_omega
  have hinV1_len : inV1.length = D.G.n := by rw [← hinV1_def, markMapVertsPrefix_length, List.length_replicate]
  wr_set outPref1 := mapWords ++ [newFlag.getD R_cap.outer 0, 0]
  wr_set outTail1 := (List.replicate outCap 0).drop (1 + 4 * ks.length + 2)
  have houtP1_len : outPref1.length = 1 + 4 * ks.length + 2 := by simp [outPref1, hmw_len]
  have houtT1_len : outTail1.length = outCap - (1 + 4 * ks.length + 2) := by simp [outTail1]
  sep_step; subst hF_1
  sep_step; subst hnumCells
  sep_step; subst hpCells
  sep_step; subst hisSideOut
  sep_step; subst hnewFlag_1
  sep_step; subst hinOutV
  sep_step; subst hinOutE
  sep_step; subst hst2
  sep_step; subst houtBuf
  sep_step; subst houtCap_1
  sep_step; subst hhpEnd
  -- Call 1: `emitOrdCells`
  sep_step from (R_cap.cells, vis, newFlag, D.capKind, D.capOrig, D.J.n, D.baseG,
    inV1, List.replicate D.G.m 0, outPref1, outTail1, F)
  focus
    obtain ⟨stOrd, hstOrd_def⟩ : ∃ stOrd, emitOrdCellsState vis newFlag D.capKind D.capOrig D.J.n D.baseG
      R_cap.cells inV1 (List.replicate D.G.m 0) = stOrd := ⟨_, rfl⟩
    rw [hstOrd_def]
    wr_set encOrd := stOrd.1.flatMap Cell.encode
    have hstOrd_b := hstOrd_def ▸ emitOrdCellsState_len_le vis newFlag D.capKind D.capOrig D.J.n D.baseG
      R_cap.cells inV1 (List.replicate D.G.m 0)
    have hencOrd_le : encOrd.length ≤ (R_cap.cells.flatMap Cell.encode).length := hstOrd_b.2.1
    have hstOrd_len_le : stOrd.1.length ≤ encOrd.length := by
      have h1 : ∀ cs : List Cell, cs.length ≤ (cs.flatMap Cell.encode).length := by
        intro cs; induction cs with
        | nil => simp
        | cons c cs ih =>
          simp only [List.length_cons, List.flatMap_cons, List.length_append]
          have : 1 ≤ c.encode.length := by
            unfold Cell.encode encList; simp only [List.length_append, List.length_cons]; wr_omega
          wr_omega
      exact h1 stOrd.1
    have hstOrd_Vlen : stOrd.2.1.length = D.G.n := hstOrd_b.2.2.1.trans hinV1_len
    have hstOrd_Elen : stOrd.2.2.length = D.G.m := hstOrd_b.2.2.2.trans List.length_replicate
    have hst2_addr : hp + 6 * F + D.G.n + D.G.m =
        hp + R_cap.map.F + R_cap.map.F + R_cap.map.F + R_cap.map.F + R_cap.map.F + R_cap.map.F + D.G.n + D.G.m := by wr_omega
    sep_step; subst hnumOrd
    sep_step; subst hcurOut
    have hpatch_numOrd :
        (outPref1 ++ encOrd ++ outTail1.drop encOrd.length).set (1 + 4 * ks.length + 1) (stOrd.1.length + 1) =
        (mapWords ++ [newFlag.getD R_cap.outer 0, stOrd.1.length + 1] ++ encOrd) ++
          outTail1.drop encOrd.length := by
      rw [List.append_assoc, List.set_append_left _ _ (by simp [outPref1, hmw_len])]
      dsimp only [outPref1]
      rw [List.set_append_right _ _ (by wr_omega), show 1 + 4 * ks.length + 1 - mapWords.length = 1 by wr_omega]
      simp [List.append_assoc]
    sep_step -- mem[outBuf + numOrdSlot] := numOrd + 1
    rw [hpatch_numOrd]
    have hhead0 : ∀ (l : List ℕ) (h : 0 < l.length), l[0]'h = l.head! := fun | _ :: _, _ => rfl
    have hstkF0_eq : (C_D.map Fin.val)[0]'(by simp; wr_omega) = (C_D.map Fin.val).head! := hhead0 _ (by simp; wr_omega)
    have hstkF0_lt : (C_D.map Fin.val).head! < F := by
      rw [← hstkF0_eq, List.getElem_map]; exact (C_D[0]'hCD_pos).2
    have hnf_faceV : newFlag[(C_D.map Fin.val)[0]'(by simp; wr_omega)]'(by rw [hnf_len, hstkF0_eq]; exact hstkF0_lt) =
        newFlag.getD (C_D.map Fin.val).head! 0 := by
      simp only [hstkF0_eq]
      exact (List.getD_eq_getElem newFlag 0 (by rw [hnf_len]; exact hstkF0_lt)).symm
    sep_step; rw [hnf_faceV] at hfaceV; subst hfaceV
    have hfaceV_lt : newFlag.getD (C_D.map Fin.val).head! 0 < F := by
      cases hC : C_D with
      | nil => rw [hC] at hCD_pos; simp at hCD_pos
      | cons c0 cs =>
        simp only [List.map_cons, List.head!_cons]
        have hso_t2 : decide (vis.getD (R_cap.map.t2 c0).1 0 ≠ 0) = true := by
          rw [decide_eq_true_eq, hSO_iff]
          obtain ⟨houter', hout⟩ := hACV.hCD_out
          exact ⟨houter', hout c0 (by rw [hC]; exact List.mem_cons_self)⟩
        have hnf_c0 := hks_sp.2.2.2 c0 (by rw [hso_t2]; simp)
        rw [hnf_c0]
        unfold LiftInputData.newFlagOf
        have hmem : c0 ∈ LiftInputData.keptOutFlags R_cap.map.toMap (fun z => decide (vis.getD z.1 0 ≠ 0)) := by
          unfold LiftInputData.keptOutFlags; rw [List.mem_filter]
          exact ⟨List.mem_finRange c0, by dsimp only; rw [hso_t2]; simp⟩
        have hlt1 := List.idxOf_lt_length_of_mem hmem
        have hks_l : ks.length = (LiftInputData.keptOutFlags R_cap.map.toMap (fun z => decide (vis.getD z.1 0 ≠ 0))).length :=
          hks_sp.2.1
        wr_omega
    -- Call 2: `emitVortexCell`
    wr_set outPref2 := mapWords ++ [newFlag.getD R_cap.outer 0, stOrd.1.length + 1] ++ encOrd
    wr_set outTail2 := outTail1.drop encOrd.length
    have houtP2_len : outPref2.length = outPref1.length + encOrd.length := by
      simp [outPref2, outPref1, hmw_len]; wr_omega
    have houtT2_len : outTail2.length = outCap - (outPref1.length + encOrd.length) := by
      simp [outTail2, houtT1_len, houtP1_len]; wr_omega
    sep_step from (D_algo, D.J.n, D.baseG, D.G.n, D.G.m, stOrd.2.1, stOrd.2.2,
      newFlag.getD (C_D.map Fin.val).head! 0, outPref2, outTail2)
    focus
      subst hendPos
      obtain ⟨cV, hcV_def⟩ : ∃ cV : Cell,
        { ports := D_algo.map (toGNum D.J.n D.baseG)
          verts := D_algo.map (toGNum D.J.n D.baseG) ++
            (List.range D.G.n).filter fun v => decide (stOrd.2.1.getD v 0 = 0)
          edges := (List.range D.G.m).filter fun e => decide (stOrd.2.2.getD e 0 = 0)
          face := newFlag.getD (C_D.map Fin.val).head! 0 } = cV := ⟨_, rfl⟩
      rw [hcV_def]
      have hcV_len_le : cV.encode.length ≤ 4 + 2 * D_algo.length + D.G.n + D.G.m := by
        have hf1 : ((List.range D.G.n).filter fun v => decide (stOrd.2.1.getD v 0 = 0)).length ≤ D.G.n :=
          le_trans (List.length_filter_le _ _) (by simp)
        have hf2 : ((List.range D.G.m).filter fun e => decide (stOrd.2.2.getD e 0 = 0)).length ≤ D.G.m :=
          le_trans (List.length_filter_le _ _) (by simp)
        rw [← hcV_def]
        simp only [Cell.encode, encList, List.length_append, List.length_cons,
          List.length_nil, List.length_map]; wr_omega
      have hdrop_pos : 0 < (outTail2.drop cV.encode.length).length := by
        rw [List.length_drop, houtT2_len, houtP1_len]; wr_omega
      have hset_center :
          (outPref2 ++ cV.encode ++ outTail2.drop cV.encode.length).set
            (outPref2.length + cV.encode.length) stOrd.1.length =
          (outPref2 ++ cV.encode ++ [stOrd.1.length]) ++
            outTail2.drop (cV.encode.length + 1) := by
        rw [lift_set_append_drop (by wr_omega) (List.length_append ..), List.drop_drop]
      sep_step -- mem[outBuf + endPos] := numOrd
      rw [hset_center]
      obtain ⟨R_G, hRG_def⟩ : ∃ R_G, D.R_G_algo R_cap C_D D_algo (fun z => decide (vis.getD z.1 0 ≠ 0)) = R_G := ⟨_, rfl⟩
      have hRG_corr' : R_G.IsRendition ⟨D.G, D.Ω⟩ ∧ R_G.IsCylindrical ∧
          R_G.DepthAtMost ⟨D.G, D.Ω⟩ (D.d + 2 * (D.s / 2) + 6) := hRG_def ▸ hRG_corr
      have hout_eq_RG : outPref2 ++ cV.encode ++ [stOrd.1.length] = R_G.encode := by
        rw [← hRG_def, ← hcV_def]
        dsimp only [outPref2, encOrd]
        rw [← hmw_def, ← hstOrd_def, ← hinV1_def, hks_def, hnf_def]
        exact phase4_output_eq_R_G_algo D hR hDM hACV cdT1 vis hcdT1_eq hSO_iff
      have hRG_len_eq : R_G.encode.length = outPref2.length + cV.encode.length + 1 := by
        rw [← hout_eq_RG]; simp [List.length_append]; wr_omega
      have hRG_len_le : R_G.encode.length ≤ outCap := by
        rw [hRG_len_eq, houtP2_len, houtP1_len]; wr_omega
      sep_apply (congrArg (fun xs => Assn.list (hp + F + F + F + F + F + F + D.G.n + D.G.m + 2)
        (xs ++ outTail2.drop (cV.encode.length + 1))) hout_eq_RG)
      sep_apply Assn.list_append (hp + F + F + F + F + F + F + D.G.n + D.G.m + 2)
        R_G.encode (outTail2.drop (cV.encode.length + 1))
      have htail_len : (outTail2.drop (cV.encode.length + 1)).length = outCap - R_G.encode.length := by
        rw [List.length_drop, houtT2_len, hRG_len_eq, houtP2_len]; wr_omega
      sep_apply lift_list_le_block_eq
        (a := hp + F + F + F + F + F + F + D.G.n + D.G.m + 2 + R_G.encode.length)
        (l := outTail2.drop (cV.encode.length + 1)) (n := outCap - R_G.encode.length) htail_len
      rw [← hst2_addr]
      sep_apply phase4b_scratch_le_block (a := hp + 6 * F) (nG := D.G.n) (mG := D.G.m)
        hstOrd_Vlen hstOrd_Elen rfl
      sep_step -- mem[out2] := outBuf
      sep_step -- mem[out2 + 1] := endPos + 1
      have hout2_set : ((out2_0.set 0 (hp + 6 * F + D.G.n + D.G.m + 2)).set 1
          (outPref2.length + cV.encode.length + 1)) =
          [hp + (6 * F + D.G.n + D.G.m + 2), R_G.encode.length] := by
        rcases List.length_eq_two.mp hout2l with ⟨a0, b0, rfl⟩
        simp only [List.set_cons_zero, List.set_cons_succ, List.cons.injEq, and_true]
        exact ⟨by wr_omega, hRG_len_eq.symm⟩
      rw [hout2_set]
      sep_run
      all_goals
        first
        | exact hRG_corr'.1 | exact hRG_corr'.2.1 | exact hRG_corr'.2.2
    all_goals
      try simp only [houtP2_len, houtT2_len, houtP1_len, List.length_append]
      first | done | wr_omega
  all_goals
    try simp only [hinV1_len, houtP1_len, houtT1_len, List.length_append, List.length_replicate]
    first | done | wr_omega | exact fun c hc => (hR.2.2.2.2.1 c hc).2.2.2.choose

/-! ## Top-level Phase 4 wrapper `lift_phase4` -/

/-- Phase 4 wrapper: runs `lift_phase4a`, `lift_phase4b1`, and `lift_phase4b2`. -/
wram_def lift_phase4 (p4a p4b1 p4b2 : ℕ)
    (pRcap, rCapLen, capKind, capOrig, nJ, baseG, nG, mG, stkF, stkV, lenD, hp, out2) {
  FOut := p4a(pRcap, stkF, lenD, hp)
  numOrdSlot := p4b1(pRcap, rCapLen, nJ, baseG, nG, mG, hp, FOut)
  hpEnd := p4b2(pRcap, rCapLen, capKind, capOrig, nJ, baseG, nG, mG, stkF, stkV, lenD, hp, numOrdSlot, out2)
  return hpEnd
}

def lift_phase4Spec (w : ℕ) : Spec Phase4Input where
  pre := fun x args =>
    let D := x.D; let B_cap := x.B_cap; let R_cap := x.R_cap
    let F := R_cap.map.F
    let outCap := 2 * R_cap.encode.length + D.G.n + D.G.m + 10
    ⨆ (pRcap : ℕ) (pCK : ℕ) (pCO : ℕ) (pStkF : ℕ) (pStkV : ℕ) (hp : ℕ) (out2 : ℕ),
      ⌜args = [pRcap, R_cap.encode.length, pCK, pCO, D.J.n, D.baseG, D.G.n, D.G.m,
          pStkF, pStkV, x.C_D.length, hp, out2] ∧
        D.IsValid ∧ DiskBagGuarantees D.S_cap_algo B_cap ∧
        R_cap.IsRendition D.S_cap_algo ∧ DiskCellStructure D.S_cap_algo B_cap R_cap ∧
        IsDiskMap D.S_cap_algo B_cap R_cap ∧
        D.AlgoCycleValid R_cap x.f_in x.C_D x.D_algo ∧
        x.C_D.length = x.D_algo.length ∧ x.C_D.length ≤ F ∧ x.out2_0.length = 2 ∧
        pRcap + R_cap.encode.length < 2 ^ w ∧
        pCK + D.capKind.length < 2 ^ w ∧ pCO + D.capOrig.length < 2 ^ w ∧
        pStkF + x.C_D.length < 2 ^ w ∧ pStkV + x.D_algo.length < 2 ^ w ∧
        hp + (6 * F + D.G.n + D.G.m + 2 + outCap) < 2 ^ w ∧
        out2 + 2 < 2 ^ w ∧ D.J.n < 2 ^ w ∧ D.baseG < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      (pRcap ↦ F) *
      Assn.list (pRcap + 1) (rendT0 R_cap) *
      Assn.list (pRcap + 1 + F) (rendT1 R_cap) *
      Assn.list (pRcap + 1 + 2 * F) (rendT2 R_cap) *
      Assn.list (pRcap + 1 + 3 * F) (rendLab R_cap) *
      (pRcap + 1 + 4 * F ↦ R_cap.outer) *
      (pRcap + 2 + 4 * F ↦ R_cap.cells.length) *
      Assn.list (pRcap + 3 + 4 * F) (R_cap.cells.flatMap Cell.encode) *
      Assn.list pCK D.capKind * Assn.list pCO D.capOrig *
      Assn.list pStkF (x.C_D.map Fin.val) * Assn.list pStkV x.D_algo *
      Assn.free hp (6 * F + D.G.n + D.G.m + 2 + outCap) *
      Assn.list out2 x.out2_0
  post := fun x args ret =>
    let D := x.D; let R_cap := x.R_cap
    let F := R_cap.map.F
    let outCap := 2 * R_cap.encode.length + D.G.n + D.G.m + 10
    ⨆ (pRcap : ℕ) (pCK : ℕ) (pCO : ℕ) (pStkF : ℕ) (pStkV : ℕ) (hp : ℕ) (out2 : ℕ)
      (R_G : Rendition),
      let outBuf := hp + (6 * F + D.G.n + D.G.m + 2)
      ⌜args = [pRcap, R_cap.encode.length, pCK, pCO, D.J.n, D.baseG, D.G.n, D.G.m,
          pStkF, pStkV, x.C_D.length, hp, out2] ∧
        ret = outBuf + outCap ∧
        R_G.encode.length ≤ outCap ∧
        R_G.IsRendition ⟨D.G, D.Ω⟩ ∧ R_G.IsCylindrical ∧
        R_G.DepthAtMost ⟨D.G, D.Ω⟩ (D.d + 2 * (D.s / 2) + 6)⌝ *
      (pRcap ↦ F) *
      Assn.list (pRcap + 1) (rendT0 R_cap) *
      Assn.list (pRcap + 1 + F) (rendT1 R_cap) *
      Assn.list (pRcap + 1 + 2 * F) (rendT2 R_cap) *
      Assn.list (pRcap + 1 + 3 * F) (rendLab R_cap) *
      (pRcap + 1 + 4 * F ↦ R_cap.outer) *
      (pRcap + 2 + 4 * F ↦ R_cap.cells.length) *
      Assn.list (pRcap + 3 + 4 * F) (R_cap.cells.flatMap Cell.encode) *
      Assn.list pCK D.capKind * Assn.list pCO D.capOrig *
      Assn.list pStkF (x.C_D.map Fin.val) * Assn.list pStkV x.D_algo *
      Assn.block hp (6 * F + D.G.n + D.G.m + 2) *
      Assn.list outBuf R_G.encode *
      Assn.block (outBuf + R_G.encode.length) (outCap - R_G.encode.length) *
      Assn.list out2 [outBuf, R_G.encode.length]

private lemma phase4_tail_free_split (hp F nG mG outCap : ℕ) :
    Assn.free (hp + 6 * F) (nG + mG + 2 + outCap) =
    Assn.list (hp + 6 * F) (List.replicate nG 0) *
    Assn.list (hp + 6 * F + nG) (List.replicate mG 0) *
    Assn.list (hp + 6 * F + nG + mG) (List.replicate 2 0) *
    Assn.list (hp + 6 * F + nG + mG + 2) (List.replicate outCap 0) := by
  rw [lift_free_split (hp + 6 * F) (nG + mG + 2) outCap,
    lift_free_split (hp + 6 * F) (nG + mG) 2,
    lift_free_split (hp + 6 * F) nG mG]
  have h1 : hp + 6 * F + (nG + mG) = hp + 6 * F + nG + mG := by wr_omega
  have h2 : hp + 6 * F + (nG + mG + 2) = hp + 6 * F + nG + mG + 2 := by wr_omega
  rw [h1, h2]; rfl

private lemma phase4_merge_blocks {hp F nG mG : ℕ} {l0 l2 l4 l5 : List ℕ}
    (h0 : l0.length = F) (h2 : l2.length = F) (h4 : l4.length = F) (h5 : l5.length = F) :
    Assn.list hp l0 * Assn.block (hp + F) F * Assn.list (hp + 2 * F) l2 *
    Assn.block (hp + 3 * F) F * Assn.list (hp + 4 * F) l4 * Assn.list (hp + 5 * F) l5 *
    Assn.block (hp + 6 * F) (nG + mG + 2) ≤
    Assn.block hp (6 * F + nG + mG + 2) := by
  have b0 := lift_list_le_block_eq (a := hp) h0
  have b2 := lift_list_le_block_eq (a := hp + 2 * F) h2
  have b4 := lift_list_le_block_eq (a := hp + 4 * F) h4
  have b5 := lift_list_le_block_eq (a := hp + 5 * F) h5
  calc _ ≤ Assn.block hp F * Assn.block (hp + F) F * Assn.block (hp + 2 * F) F *
        Assn.block (hp + 3 * F) F * Assn.block (hp + 4 * F) F * Assn.block (hp + 5 * F) F *
        Assn.block (hp + 6 * F) (nG + mG + 2) := by
        exact mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul'
          (mul_le_mul' b0 (le_refl _)) b2) (le_refl _)) b4) b5) (le_refl _)
    _ = Assn.block hp (6 * F + nG + mG + 2) := by
        rw [lift_block_merge (by wr_omega), lift_block_merge (by wr_omega), lift_block_merge (by wr_omega),
          lift_block_merge (by wr_omega), lift_block_merge (by wr_omega), lift_block_merge (by wr_omega)]
        congr 1; wr_omega

theorem lift_phase4_meets {w : ℕ} {prog : Program} {f p4a p4b1 p4b2 : ℕ}
    (hproc : prog.procs[f]? = some (lift_phase4 p4a p4b1 p4b2))
    (h4a : Meets w prog p4a ((lift_phase4aSpec w).withCost fun x _ => 445 * x.R_cap.map.F + 280))
    (h4b1 : Meets w prog p4b1 ((lift_phase4b1Spec w).withCost fun x _ => 115 * x.R_cap.map.F + 180))
    (h4b2 : Meets w prog p4b2 ((lift_phase4b2Spec w).withCost fun x _ =>
      160 * x.R_cap.map.F + 185 * (x.R_cap.cells.flatMap Cell.encode).length +
      70 * x.D.G.n + 70 * x.D.G.m + 420)) :
    Meets w prog f ((lift_phase4Spec w).withCost fun x _ =>
      720 * x.R_cap.map.F + 185 * (x.R_cap.cells.flatMap Cell.encode).length +
      70 * x.D.G.n + 70 * x.D.G.m + 950) := by
  sep_enter x with hD hBG hR hDCS hDM hACV hCD_len_eq hCD_le_F hout2l
    hfitRc hfitCK hfitCO hfitStkF hfitStkV hfithp hfitOut2 hnJfit hbaseFit hw1
  rcases x with ⟨D, B_cap, R_cap, f_in, C_D, D_algo, out2_0⟩
  dsimp only at *
  let F := R_cap.map.F
  let outCap := 2 * R_cap.encode.length + D.G.n + D.G.m + 10
  have hfree : 6 * F + D.G.n + D.G.m + 2 + outCap = 6 * F + (D.G.n + D.G.m + 2 + outCap) := by wr_omega
  sep_apply (congrArg (Assn.free hp) hfree)
  sep_apply lift_free_split hp (6 * F) (D.G.n + D.G.m + 2 + outCap)
  sep_apply (phase4_tail_free_split hp F D.G.n D.G.m outCap)
  sep_step from (⟨D, B_cap, R_cap, f_in, C_D, D_algo, out2_0⟩ : Phase4Input)
    with hcdT1l hcdT1_eq hvisLen hSO_iff hks_def hnf_def
  focus
    sep_step from (⟨D, B_cap, R_cap, f_in, C_D, D_algo, cdT1, vis, ks, newFlag⟩ : Phase4b1Input)
    focus
      subst hnumOrdSlot
      sep_step from (⟨D, B_cap, R_cap, f_in, C_D, D_algo, cdT1, vis, ks, newFlag, out2_0⟩ : Phase4b2Input)
        with hRG_le hRG_rend hRG_cyl hRG_depth
      focus
        subst hhpEnd
        have hks_le : ks.length ≤ F := hks_def ▸ keptOutPrefix_length_le (rendT2 R_cap) vis F
        have hnf_l : newFlag.length = F := by
          have hsp := phase4_kept_newFlag_spec (R_cap := R_cap) vis
          dsimp only at hsp; rw [← hnf_def] at hsp; exact hsp.2.2.1
        sep_apply phase4_merge_blocks (hp := hp) (F := F) (nG := D.G.n) (mG := D.G.m)
          hcdT1l hvisLen (by simp; wr_omega) hnf_l
        sep_run

end

end MinorDecomp
