module

public import MinorDecomp.Folio.GenericFolioDriver
import MinorDecomp.Wram.FastArithHook

/-!
# Verification of `gfRunBuild` for `[KPS, Lemma 8.1]`

This file verifies `gfRunBuild_meets`, connecting `gfBranchForest` and `gfAssembleClique`
and packing the Phase 2 scratch prefix into `Assn.block work2 (4 * n + 4 * K + k + 2)`.
-/

namespace MinorDecomp

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

/-- Specification of `gfRunBuild`. -/
def gfRunBuildSpec (w k δ : ℕ) :
    Spec (Graph × MinorModel × ℕ × List ℕ × List ℕ × List ℕ × List Path × ℕ × ℕ) where
  pre := fun (G, M, h, X, avail, S, ps, incG, work2) args =>
    let W := S.map (avail.getD · 0)
    ⨆ (brOff : ℕ) (brVerts : ℕ) (clEdges : ℕ) (availA : ℕ) (wBuf : ℕ) (winFlow : ℕ),
    ⌜args = [k, δ, G.n, G.m, brOff, brVerts, clEdges, h, availA, wBuf, winFlow, incG, work2] ∧
      G.IsValid ∧ M.IsModel (completeGraph h) G ∧
      (∀ i < h, (M.branch.getD i []).Nodup) ∧
      (∀ idx ∈ S, idx < avail.length) ∧ (∀ bi ∈ avail, bi < h) ∧ W.Nodup ∧
      (∀ bi ∈ W, Disjoint (M.branch.getD bi []).toFinset X.toFinset) ∧
      ps.length = k ∧ X.toFinset.card = k ∧ S.length = k + δ ∧
      Flow.IsDisjointABPaths (contractOnBranches G M W) (Finset.range G.n : Set ℕ)
        (X.toFinset : Set ℕ) (branchRepSet M W : Set ℕ) ps ∧
      (0 :: ps.length :: ps.flatMap Path.encode).length < 2 ^ w ∧
      incG + G.n + 1 + (G.m + G.m) + (G.m + G.m) < 2 ^ w ∧
      work2 + gfPhase3Space k δ G.n < 2 ^ w ∧
      M.edge.length < 2 ^ w ∧
      (k + δ) * (k + δ) + 4 * (k + δ) + 10 < 2 ^ w⌝ *
      minorModelAssn brOff brVerts clEdges h M *
      Assn.list availA avail *
      Assn.list wBuf S *
      Assn.list winFlow (0 :: ps.length :: ps.flatMap Path.encode) *
      Wram.incAssn incG (incG + G.n + 1) (incG + G.n + 1 + (G.m + G.m)) G *
      Assn.free work2 (gfPhase3Space k δ G.n)
  post := fun (G, M, h, X, avail, S, ps, incG, work2) args v =>
    let K := k + δ
    let q := work2 + 4 * G.n + 4 * K + k + 2
    ⨆ (brOff : ℕ) (brVerts : ℕ) (clEdges : ℕ) (availA : ℕ) (wBuf : ℕ) (winFlow : ℕ)
      (C : CliqueData G X.toFinset k δ)
      (cVTailOut : List ℕ) (cTTailOut : List ℕ) (om1 : List ℕ),
    ⌜args = [k, δ, G.n, G.m, brOff, brVerts, clEdges, h, availA, wBuf, winFlow, incG, work2] ∧
      v = 0 ∧
      cVTailOut.length = G.n - start C.cV K ∧
      cTTailOut.length = G.n - start C.cT K ∧
      start C.cV K ≤ G.n ∧ start C.cT K ≤ G.n ∧
      om1.length = 2⌝ *
      minorModelAssn brOff brVerts clEdges h M *
      Assn.list availA avail *
      Assn.list wBuf S *
      Assn.list winFlow (0 :: ps.length :: ps.flatMap Path.encode) *
      Wram.incAssn incG (incG + G.n + 1) (incG + G.n + 1 + (G.m + G.m)) G *
      Assn.block work2 (4 * G.n + 4 * K + k + 2) *
      Assn.list q (offsets K C.cV) *
      Assn.list (q + (K + 1)) (targets K C.cV ++ cVTailOut) *
      Assn.list (q + (K + 1) + G.n) (offsets K C.cT) *
      Assn.list (q + (K + 1) + G.n + (K + 1)) (targets K C.cT ++ cTTailOut) *
      Assn.list (q + (K + 1) + G.n + (K + 1) + G.n) C.joinMat *
      Assn.list (q + (K + 1) + G.n + (K + 1) + G.n + K * K) (List.replicate K 0) *
      Assn.list (q + (K + 1) + G.n + (K + 1) + G.n + K * K + K) om1

/-- Step cost of `gfRunBuild`. -/
def gfRunBuildCost (k δ n m h : ℕ) : ℕ :=
  let K := k + δ
  gfBranchForestCost n m K + gfAssembleCliqueCost n h K + 155

private lemma free_split_runBuild (k δ n sK pk p2 : ℕ)
    (hsK : sK = k + δ) (hpk : pk = k) :
    let K := k + δ
    let p3 := p2 + n
    let p4 := p3 + n
    let p5 := p4 + (K + 1)
    let p6 := p5 + n
    let p7 := p6 + (K + 1)
    let p8 := p7 + n
    let p9 := p8 + K
    let p10 := p9 + K
    let p11 := p10 + k
    let p12 := p11 + (K + 1)
    let p13 := p12 + n
    let p14 := p13 + (K + 1)
    let p15 := p14 + n
    let p16 := p15 + K * K
    let p17 := p16 + K
    Assn.free p2 (gfPhase3Space k δ n) =
      Assn.list p2 (List.replicate n 0) * Assn.list p3 (List.replicate n 0) *
      Assn.list p4 (List.replicate (sK + 1) 0) * Assn.list p5 (List.replicate n 0) *
      Assn.list p6 (List.replicate (sK + 1) 0) * Assn.list p7 (List.replicate n 0) *
      Assn.list p8 (List.replicate sK 0) * Assn.list p9 (List.replicate sK 0) *
      Assn.list p10 (List.replicate pk 0) * Assn.list p11 (List.replicate (sK + 1) 0) *
      Assn.list p12 (List.replicate n 0) * Assn.list p13 (List.replicate (sK + 1) 0) *
      Assn.list p14 (List.replicate n 0) * Assn.list p15 (List.replicate (sK * sK) 0) *
      Assn.list p16 (List.replicate K 0) * Assn.list p17 (List.replicate 2 0) := by
  subst hsK; subst hpk
  dsimp only [gfPhase3Space]
  wr_set K := pk + δ
  have hsum : 6 * n + 7 * K + pk + K * K + 6 =
      n + (n + ((K + 1) + (n + ((K + 1) + (n + (K + (K + (pk + ((K + 1) + (n + ((K + 1) + (n + (K * K + (K + 2)))))))))))))) := by
    wr_omega
  rw [hsum]
  rw [Assn.free_add, Assn.free_add, Assn.free_add, Assn.free_add, Assn.free_add, Assn.free_add,
      Assn.free_add, Assn.free_add, Assn.free_add, Assn.free_add, Assn.free_add, Assn.free_add,
      Assn.free_add, Assn.free_add, Assn.free_add]
  simp only [Assn.free, Nat.add_assoc]
  ac_rfl

private lemma runBuild_repack_prefix (k δ n p2 : ℕ)
    {brIdL visL vOffL vBufL teOffL teBufL matchedL slotL namesL : List ℕ}
    (h1 : brIdL.length = n) (h2 : visL.length = n) (h3 : vOffL.length = k + δ + 1)
    (h4 : vBufL.length = n) (h5 : teOffL.length = k + δ + 1) (h6 : teBufL.length = n)
    (h7 : matchedL.length = k + δ) (h8 : slotL.length = k + δ) (h9 : namesL.length = k) :
    let K := k + δ
    Assn.list p2 brIdL * Assn.list (p2 + n) visL * Assn.list (p2 + n + n) vOffL *
      Assn.list (p2 + n + n + (K + 1)) vBufL *
      Assn.list (p2 + n + n + (K + 1) + n) teOffL *
      Assn.list (p2 + n + n + (K + 1) + n + (K + 1)) teBufL *
      Assn.list (p2 + n + n + (K + 1) + n + (K + 1) + n) matchedL *
      Assn.list (p2 + n + n + (K + 1) + n + (K + 1) + n + K) slotL *
      Assn.list (p2 + n + n + (K + 1) + n + (K + 1) + n + K + K) namesL ≤
    Assn.block p2 (4 * n + 4 * K + k + 2) := by
  dsimp only; wr_set K := k + δ
  have hb1 := Assn.list_le_block (a := p2) h1
  have hb2 := Assn.list_le_block (a := p2 + n) h2
  have hb3 := Assn.list_le_block (a := p2 + n + n) h3
  have hb4 := Assn.list_le_block (a := p2 + n + n + (K + 1)) h4
  have hb5 := Assn.list_le_block (a := p2 + n + n + (K + 1) + n) h5
  have hb6 := Assn.list_le_block (a := p2 + n + n + (K + 1) + n + (K + 1)) h6
  have hb7 := Assn.list_le_block (a := p2 + n + n + (K + 1) + n + (K + 1) + n) h7
  have hb8 := Assn.list_le_block (a := p2 + n + n + (K + 1) + n + (K + 1) + n + K) h8
  have hb9 := Assn.list_le_block (a := p2 + n + n + (K + 1) + n + (K + 1) + n + K + K) h9
  calc _ ≤ Assn.block p2 n * Assn.block (p2 + n) n * Assn.block (p2 + n + n) (K + 1) *
        Assn.block (p2 + n + n + (K + 1)) n * Assn.block (p2 + n + n + (K + 1) + n) (K + 1) *
        Assn.block (p2 + n + n + (K + 1) + n + (K + 1)) n *
        Assn.block (p2 + n + n + (K + 1) + n + (K + 1) + n) K *
        Assn.block (p2 + n + n + (K + 1) + n + (K + 1) + n + K) K *
        Assn.block (p2 + n + n + (K + 1) + n + (K + 1) + n + K + K) k := by gcongr
    _ = Assn.block p2 (4 * n + 4 * K + k + 2) := by
        repeat rw [block_mul_block (by wr_omega)]
        congr 1; wr_omega

private lemma runBuild_shift_suffix (k δ n sK p2 : ℕ) (hsK : sK = k + δ)
    (cV cT : ℕ → List ℕ) (cVTail cTTail jm om1 : List ℕ) :
    let K := k + δ
    let q0 := p2 + n + n + (K + 1) + n + (K + 1) + n + K + K + k
    let q := p2 + 4 * n + 4 * K + k + 2
    Assn.list q0 (offsets sK cV) *
    Assn.list (q0 + (K + 1)) (targets sK cV ++ cVTail) *
    Assn.list (q0 + (K + 1) + n) (offsets sK cT) *
    Assn.list (q0 + (K + 1) + n + (K + 1)) (targets sK cT ++ cTTail) *
    Assn.list (q0 + (K + 1) + n + (K + 1) + n) jm *
    Assn.list (q0 + (K + 1) + n + (K + 1) + n + K * K) (List.replicate K 0) *
    Assn.list (q0 + (K + 1) + n + (K + 1) + n + K * K + K) om1 =
    Assn.list q (offsets K cV) *
    Assn.list (q + (K + 1)) (targets K cV ++ cVTail) *
    Assn.list (q + (K + 1) + n) (offsets K cT) *
    Assn.list (q + (K + 1) + n + (K + 1)) (targets K cT ++ cTTail) *
    Assn.list (q + (K + 1) + n + (K + 1) + n) jm *
    Assn.list (q + (K + 1) + n + (K + 1) + n + K * K) (List.replicate K 0) *
    Assn.list (q + (K + 1) + n + (K + 1) + n + K * K + K) om1 := by
  subst hsK
  have hq : p2 + n + n + (k + δ + 1) + n + (k + δ + 1) + n + (k + δ) + (k + δ) + k =
      p2 + 4 * n + 4 * (k + δ) + k + 2 := by wr_omega
  dsimp only; rw [hq]

set_option maxHeartbeats 900000 in
theorem gfRunBuild_meets {w k δ : ℕ} {p : Program} {f forestP assembleP : ℕ}
    (hp : p.procs[f]? = some (gfRunBuild forestP assembleP))
    (hfor : Meets w p forestP ((gfBranchForestSpec w).withCost fun x _ =>
      gfBranchForestCost x.1.n x.1.m x.2.2.2.2.length))
    (hassm : Meets w p assembleP ((gfAssembleCliqueSpec w).withCost fun x _ =>
      gfAssembleCliqueCost x.1.n x.2.2.1 x.2.2.2.2.2.2.1.length)) :
    Meets w p f ((gfRunBuildSpec w k δ).withCost fun x _ =>
      gfRunBuildCost k δ x.1.n x.1.m x.2.2.1) := by
  sep_enter ⟨G, M, h, X, avail, S, ps, incG, work2⟩
    with hG hMod hMnd hSlt havail hWnd hWdisjX hps_len hXcard hS_len hps
      hwin_w hincG_fit hwork2_fit hMe_w hKK_w
  wr_set K := k + δ
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hKK_w_raw : (k + δ) * (k + δ) + 4 * (k + δ) + 10 < 2 ^ w := hKK_w
  have hwork2_fit' : work2 + (6 * G.n + 7 * K + k + K * K + 6) < 2 ^ w := hwork2_fit
  have hwork2_fit_raw : work2 + (6 * G.n + 7 * (k + δ) + k + (k + δ) * (k + δ) + 6) < 2 ^ w := hwork2_fit
  generalize hPost : (fun (o : Outcome) (_ : Regs) =>
      ((gfRunBuildSpec w k δ).withCost fun x _ => gfRunBuildCost k δ x.1.n x.1.m x.2.2.1).post
        (G, M, h, X, avail, S, ps, incG, work2)
        [k, δ, G.n, G.m, brOff, brVerts, clEdges, h, availA, wBuf, winFlow, incG, work2] o.value) = postFn
  sep_step -- K := k + δ
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  try subst bG; try subst eG; try subst vis; try subst vOff; try subst vBuf
  try subst teOff; try subst teBuf; try subst matched; try subst slotToT; try subst namesA
  try subst joinMat; try subst headBuf; try subst om2
  sep_apply free_split_runBuild k δ G.n S.length ps.length work2 hS_len hps_len
  have hMM_unfold : minorModelAssn brOff brVerts clEdges h M =
      Assn.list brOff (offsets h fun i => M.branch.getD i []) *
      Assn.list brVerts (targets h fun i => M.branch.getD i []) *
      Assn.list clEdges M.edge := rfl
  sep_apply hMM_unfold
  sep_step from (G, M, h, avail, S)
  clear hfor
  have hW_len : S.length = (S.map (avail.getD · 0)).length := (List.length_map _).symm
  sep_apply (congrArg (fun x => Assn.list work2 (brIdArray M (S.map (avail.getD · 0)) x G.n)) hW_len)
  sep_apply (congrArg (fun x => Assn.list (work2 + G.n + G.n) (offsets x vLists)) hW_len)
  sep_apply (congrArg (fun x => Assn.list (work2 + G.n + G.n + (K + 1)) (targets x vLists ++ vTail)) hW_len)
  sep_apply (congrArg (fun x => Assn.list (work2 + G.n + G.n + (K + 1) + G.n) (offsets x teLists)) hW_len)
  sep_apply (congrArg (fun x => Assn.list (work2 + G.n + G.n + (K + 1) + G.n + (K + 1)) (targets x teLists ++ teTail)) hW_len)
  have hbr_W : ∀ t < (S.map (avail.getD · 0)).length,
      (vLists t).Nodup ∧ (vLists t).toFinset = (M.branch.getD ((S.map (avail.getD · 0)).getD t 0) []).toFinset ∧
      IsBranchTree G (M.branch.getD ((S.map (avail.getD · 0)).getD t 0) []).toFinset (teLists t) := by
    rw [List.length_map]; assumption
  have hps_card : ps.length = X.toFinset.card := by wr_omega
  have hS_ps : S.length = ps.length + δ := by wr_omega
  have hjm_w_S : work2 + G.n + G.n + (K + 1) + G.n + (K + 1) + G.n + K + K + k + (K + 1) + G.n + (K + 1) + G.n +
      S.length * S.length < 2 ^ w := by rw [hS_len]; dsimp only [K] at hwork2_fit' ⊢; wr_omega
  have hom_w : work2 + G.n + G.n + (K + 1) + G.n + (K + 1) + G.n + K + K + k + (K + 1) + G.n + (K + 1) + G.n +
      K * K + K + 2 < 2 ^ w := by dsimp only [K] at hwork2_fit' ⊢; wr_omega
  sep_step from (G, M, h, X.toFinset, δ, avail, S, ps, vLists, teLists, vTail, teTail, om1)
  clear hassm
  sep_apply hMM_unfold.symm
  subst hps_len
  have hS_K : S.length = ps.length + δ := hS_len
  sep_apply (runBuild_repack_prefix ps.length δ G.n work2
    (length_brIdArray M (S.map (avail.getD · 0)) (S.map (avail.getD · 0)).length G.n)
    (by assumption : vis1.length = G.n)
    (by rw [length_offsets, List.length_map, hS_len] : (offsets (S.map (avail.getD · 0)).length vLists).length = ps.length + δ + 1)
    (by rw [List.length_append, length_targets, List.length_map]; wr_omega : (targets (S.map (avail.getD · 0)).length vLists ++ vTail).length = G.n)
    (by rw [length_offsets, List.length_map, hS_len] : (offsets (S.map (avail.getD · 0)).length teLists).length = ps.length + δ + 1)
    (by rw [List.length_append, length_targets, List.length_map]; wr_omega : (targets (S.map (avail.getD · 0)).length teLists ++ teTail).length = G.n)
    (by wr_omega : matched1.length = ps.length + δ)
    (by wr_omega : slot1.length = ps.length + δ)
    C.names_len)
  sep_apply (runBuild_shift_suffix ps.length δ G.n S.length work2 hS_K C.cV C.cT cVTailOut cTTailOut C.joinMat om1_1)
  subst hPost
  refine SE.ret (EvalsTo.const (by wr_omega)) (by rfl : (((Expr.const 0).size + 1 : ℕ) : ℤ) = 2) (c' := _) rfl ?_
  unfold gfRunBuildSpec; dsimp only [Spec.withCost]
  sep_exists brOff, brVerts, clEdges, availA, wBuf, winFlow, C, cVTailOut, cTTailOut, om1_1
  · unfold gfRunBuildCost; dsimp only; rw [hS_len]; dsimp only [K]; push_cast; wr_omega
  · rw [← hS_K]; wr_omega
  · rw [← hS_K]; wr_omega
  · rw [← hS_K]; wr_omega
  · rw [← hS_K]; wr_omega

end

end MinorDecomp
