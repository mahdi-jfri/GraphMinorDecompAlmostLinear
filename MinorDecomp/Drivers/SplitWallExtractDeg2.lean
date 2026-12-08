module

public import MinorDecomp.Drivers.SplitWallExtractArmStore
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Degree-2 branch arm extraction (`SplitWallExtractDeg2`)

Verifies `weBranchDeg2_meets` (degree-2 branch handler after BFS from `r0 = locId[c0]`) for
wall-subdivision extraction in Lemma 5.1.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

/-- Reversing a valid path in `J` inside `B` reverses its endpoints and preserves validity. -/
private lemma we_reverse_path_ok {J : Graph} {B : List ℕ} {P : Path} {c0 c1 : ℕ}
    (hP : P.IsPathIn J {x | x < J.n} {e | e < J.m})
    (hPf : P.first = c1) (hPl : P.last = c0) (hPB : ∀ v ∈ P.verts, v ∈ B.toFinset) :
    (reversePath P).IsPathIn J {x | x < J.n} {e | e < J.m} ∧
      (reversePath P).first = c0 ∧ (reversePath P).last = c1 ∧
      ∀ v ∈ (reversePath P).verts, v ∈ B.toFinset := by
  have hhd : ∀ {l : List ℕ} (hl : l ≠ []), l.headD 0 = l.head hl := by
    intro l hl; cases l with | nil => exact absurd rfl hl | cons _ _ => rfl
  have hgl : ∀ {l : List ℕ} (hl : l ≠ []), l.getLastD 0 = l.getLast hl := by
    intro l hl; cases l with | nil => exact absurd rfl hl | cons a xs =>
      induction xs generalizing a with | nil => rfl | cons b ys ih => exact ih b (by simp)
  have hneR : P.verts.reverse ≠ [] := by simp [hP.1]
  have hlen : P.edges.length + 1 = P.verts.length := hP.2.2.1
  refine ⟨⟨by simp [reversePath, hP.1], List.nodup_reverse.mpr hP.2.1,
      by simp [reversePath, hlen], fun v hv => hP.2.2.2.1 v (List.mem_reverse.mp hv), ?_⟩,
    ?_, ?_, fun v hv => hPB v (List.mem_reverse.mp hv)⟩
  · intro i
    have hi : i.1 < P.edges.length := by simpa [reversePath] using i.2
    let k := P.edges.length - 1 - i.1
    have hk : k < P.edges.length := by wr_omega
    obtain ⟨hlt, heE, hj⟩ := hP.2.2.2.2 ⟨k, hk⟩
    have hedge_eq : (reversePath P).edges[i] = P.edges[k]'hk := by
      change (reversePath P).edges[i.1]'i.2 = P.edges[k]'hk
      simp only [reversePath, List.getElem_reverse]; congr 1
    refine ⟨hedge_eq.symm ▸ hlt, hedge_eq.symm ▸ heE, ?_⟩
    have h1 : (reversePath P).verts.getD i.1 0 = P.verts.getD (k + 1) 0 := by
      rw [we_getD_lt (by simp [reversePath]; wr_omega), we_getD_lt (by wr_omega)]
      simp only [reversePath, List.getElem_reverse]; congr 1; wr_omega
    have h2 : (reversePath P).verts.getD (i.1 + 1) 0 = P.verts.getD k 0 := by
      rw [we_getD_lt (by simp [reversePath]; wr_omega), we_getD_lt (by wr_omega)]
      simp only [reversePath, List.getElem_reverse]; congr 1; wr_omega
    rw [h1, h2]
    have hjeq : J.edge ⟨(reversePath P).edges[i], hedge_eq.symm ▸ hlt⟩ = J.edge ⟨P.edges[k]'hk, hlt⟩ := by
      congr 1; exact Fin.ext hedge_eq
    rw [hjeq]; exact Or.symm hj
  · simp only [Path.first, reversePath]
    rw [hhd hneR, List.head_reverse, ← hgl hP.1]; exact hPl
  · simp only [Path.last, reversePath]
    rw [hgl hneR, List.getLast_reverse, ← hhd hP.1]; exact hPf

/-- Pure mathematical postcondition proof for `weBranchDeg2`. -/
private lemma we_deg2_post {s : WeBranchDegInput}
    {buf vBuf' eBuf' pool' pool'_1 : List ℕ}
    (hu : s.u < 2 * s.Q * s.Q)
    (hinv : WallEdgeRecInv s.J s.W_row s.Q (elemWallEdgePairs s.Q).length s.st s.joinIds s.c1Of s.c2Of)
    (hdeg : (weIncList s.Q (elemWallEdgePairs s.Q).length s.u).length = 2)
    (hloc : IsBranchLocId s.J.n (s.W_row.branches.getD s.u []) s.locId)
    (hr0_eq : s.r0 = s.locId.getD (s.st.incC.getD (3 * s.u) 0) 0)
    (hT : IsBranchBfsTree s.J (s.W_row.branches.getD s.u []) s.r0 s.vis s.dist s.parV s.parE)
    (_hmedL : s.meds.length = 2 * s.Q * s.Q)
    (ha1O : s.arms.a1Off.length = 3 * s.Q * s.Q) (ha1L : s.arms.a1Len.length = 3 * s.Q * s.Q)
    (ha2O : s.arms.a2Off.length = 3 * s.Q * s.Q) (ha2L : s.arms.a2Len.length = 3 * s.Q * s.Q)
    (hv0L : buf.length = (s.W_row.branches.getD s.u []).length)
    (hp1L : pool'.length = s.arms.pool.length)
    (hp1Take : pool'.take s.poolPos = s.arms.pool.take s.poolPos)
    (harm0_eq : decodePoolArm pool' s.poolPos 1 =
      ⟨(buf.set 0 (s.st.incC.getD (3 * s.u) 0)).take 1, []⟩)
    (hp2L : pool'_1.length = pool'.length)
    (hp2Take : pool'_1.take (s.poolPos + 1 + (1 - 1)) = pool'.take (s.poolPos + 1 + (1 - 1)))
    (hvTake1 : vBuf'.take (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
      (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1.length =
      (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
        (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1.map
        ((s.W_row.branches.getD s.u []).getD · 0))
    (heTake1 : eBuf'.take (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
      (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).2.1.length =
      (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
        (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).2.1)
    (harm1_eq : decodePoolArm pool'_1 (s.poolPos + 1 + (1 - 1))
      (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
        (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1.length =
      reversePath ⟨vBuf'.take (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1.length,
        eBuf'.take ((bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1.length - 1)⟩) :
    let B := s.W_row.branches.getD s.u []
    let numE := (elemWallEdgePairs s.Q).length
    let e0 := (weIncList s.Q numE s.u)[0]'(by dsimp [numE]; wr_omega)
    let e1 := (weIncList s.Q numE s.u)[1]'(by dsimp [numE]; wr_omega)
    let c0 := s.st.incC.getD (3 * s.u) 0
    let c1 := s.st.incC.getD (3 * s.u + 1) 0
    let sd0 := s.st.incSide.getD (3 * s.u) 0
    let sd1 := s.st.incSide.getD (3 * s.u + 1) 0
    let wk1 := bfsWalkUp s.parV s.parE (· == s.r0) B.length (s.locId.getD c1 0)
    let a1O1 := if sd0 = 0 then s.arms.a1Off.set e0 s.poolPos else s.arms.a1Off
    let a1L1 := if sd0 = 0 then s.arms.a1Len.set e0 1 else s.arms.a1Len
    let a2O1 := if sd0 = 0 then s.arms.a2Off else s.arms.a2Off.set e0 s.poolPos
    let a2L1 := if sd0 = 0 then s.arms.a2Len else s.arms.a2Len.set e0 1
    let a1O2 := if sd1 = 0 then a1O1.set e1 (s.poolPos + 1 + (1 - 1)) else a1O1
    let a1L2 := if sd1 = 0 then a1L1.set e1 wk1.1.length else a1L1
    let a2O2 := if sd1 = 0 then a2O1 else a2O1.set e1 (s.poolPos + 1 + (1 - 1))
    let a2L2 := if sd1 = 0 then a2L1 else a2L1.set e1 wk1.1.length
    let pPos2 := s.poolPos + 1 + (1 - 1) + wk1.1.length + (wk1.1.length - 1)
    pPos2 ≤ s.poolPos + 6 * B.length ∧
    a1O2.length = 3 * s.Q * s.Q ∧ a1L2.length = 3 * s.Q * s.Q ∧
    a2O2.length = 3 * s.Q * s.Q ∧ a2L2.length = 3 * s.Q * s.Q ∧
    pool'_1.length = s.arms.pool.length ∧
    pool'_1.take s.poolPos = s.arms.pool.take s.poolPos ∧
    (∀ eIdx < numE, ((elemWallEdgePairs s.Q).getD eIdx (0, 0)).1 ≠ s.u →
      a1O2.getD eIdx 0 = s.arms.a1Off.getD eIdx 0 ∧ a1L2.getD eIdx 0 = s.arms.a1Len.getD eIdx 0) ∧
    (∀ eIdx < numE, ((elemWallEdgePairs s.Q).getD eIdx (0, 0)).2 ≠ s.u →
      a2O2.getD eIdx 0 = s.arms.a2Off.getD eIdx 0 ∧ a2L2.getD eIdx 0 = s.arms.a2Len.getD eIdx 0) ∧
    BranchSlotOk s.J s.W_row s.Q s.u s.st s.c1Of s.c2Of
      c0 ⟨a1O2, a1L2, a2O2, a2L2, pool'_1⟩ pPos2 := by
  intro B numE e0 e1 c0 c1 sd0 sd1 wk1 a1O1 a1L1 a2O1 a2L1 a1O2 a1L2 a2O2 a2L2 pPos2
  have hBpos : 0 < B.length := by have := hT.2.2.1; dsimp [B]; wr_omega
  have hs0 := we_slot_info hinv hu (r := 0) (by wr_omega)
  have hs1 := we_slot_info hinv hu (r := 1) (by wr_omega)
  have he01_ne : e0 ≠ e1 := fun h => by
    have := (List.Nodup.getElem_inj_iff (weIncList_nodup s.Q numE s.u)).mp h; wr_omega
  have hloc0 := we_locId_of_mem hloc hs0.2.2.2.2.2.2.2.2
  have hloc1 := we_locId_of_mem hloc hs1.2.2.2.2.2.2.2.2
  have hd1_lt : s.dist.getD (s.locId.getD c1 0) 0 < B.length := isBranchBfsTree_dist_lt hT hloc1.1
  have hwk1 := bfsWalkUp_spec hT (· == s.r0) (by simp) B.length (s.locId.getD c1 0) hloc1.1 (by wr_omega)
  have hwk1_vlen_pos : 1 ≤ wk1.1.length := List.length_pos_of_ne_nil hwk1.2.2.2.1
  have hwk1_vlen_le : wk1.1.length ≤ B.length := by
    have := hwk1.2.2.2.2.2.2.2.1; dsimp only [wk1] at *; wr_omega
  have hwk1_elen : wk1.2.1.length = wk1.1.length - 1 := by
    have := hwk1.2.2.2.2.2.2.1; dsimp only [wk1] at *; wr_omega
  have hs0Sd : sd0 = if ((elemWallEdgePairs s.Q).getD e0 (0, 0)).1 = s.u then 0 else 1 := hs0.2.2.2.2.2.1
  have hs1Sd : sd1 = if ((elemWallEdgePairs s.Q).getD e1 (0, 0)).1 = s.u then 0 else 1 := hs1.2.2.2.2.2.1
  have hsd0_iff : sd0 = 0 ↔ ((elemWallEdgePairs s.Q).getD e0 (0, 0)).1 = s.u := by
    rw [hs0Sd]; by_cases h : ((elemWallEdgePairs s.Q).getD e0 (0, 0)).1 = s.u <;> simp
  have hsd1_iff : sd1 = 0 ↔ ((elemWallEdgePairs s.Q).getD e1 (0, 0)).1 = s.u := by
    rw [hs1Sd]; by_cases h : ((elemWallEdgePairs s.Q).getD e1 (0, 0)).1 = s.u <;> simp
  have hupd := we_arm2_update (N := 3 * s.Q * s.Q)
    (e0 := e0) (e1 := e1) (sd0 := sd0) (sd1 := sd1)
    (p0 := s.poolPos) (l0 := 1) (p1 := s.poolPos + 1 + (1 - 1)) (l1 := wk1.1.length)
    ha1O ha1L ha2O ha2L hs0.2.1 hs1.2.1 he01_ne hsd0_iff hsd1_iff
  have hget0 := hupd.2.2.2.2.1
  have hget1 := hupd.2.2.2.2.2.1
  have harm0_dec : decodePoolArm pool'_1 s.poolPos 1 = ⟨[c0], []⟩ := by
    rw [decodePoolArm_eq_of_take_eq hp2Take (by wr_omega), harm0_eq]
    have hbuf0 : (buf.set 0 c0).take 1 = [c0] := by
      cases buf with | nil => exact absurd hv0L.symm (Nat.ne_of_gt hBpos) | cons _ _ => simp
    change (⟨(buf.set 0 c0).take 1, []⟩ : Path) = ⟨[c0], []⟩
    rw [hbuf0]
  have harm1_dec : decodePoolArm pool'_1 (s.poolPos + 1 + (1 - 1)) wk1.1.length =
      reversePath ⟨wk1.1.map (B.getD · 0), wk1.2.1⟩ := by
    dsimp only [wk1, B, c1] at hwk1_elen ⊢
    rw [harm1_eq, hvTake1, ← hwk1_elen, heTake1]
  have hwk1_last : B.getD wk1.2.2 0 = c0 := by
    rw [beq_iff_eq.mp hwk1.2.1, hr0_eq]; exact hloc0.2
  have hrev1 := we_reverse_path_ok hwk1.2.2.2.2.2.2.2.2.2.2.2.1
    (hwk1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hloc1.2)
    (hwk1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hwk1_last)
    hwk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have htake02 : pool'_1.take s.poolPos = s.arms.pool.take s.poolPos := by
    have h1 : pool'_1.take s.poolPos = (pool'_1.take (s.poolPos + 1 + (1 - 1))).take s.poolPos := by
      rw [List.take_take, Nat.min_eq_left (by wr_omega)]
    rw [h1, hp2Take, List.take_take, Nat.min_eq_left (by wr_omega), hp1Take]
  refine ⟨by wr_omega, hupd.1, hupd.2.1, hupd.2.2.1, hupd.2.2.2.1, hp2L.trans hp1L, htake02, ?_, ?_, ?_⟩
  · intro eIdx heIdx hne1
    have he_lt : eIdx < 3 * s.Q * s.Q := lt_of_lt_of_le heIdx (elemWallEdgePairs_length_le_3QQ s.Q)
    exact hupd.2.2.2.2.2.2.1 eIdx he_lt (fun ⟨h1, h2⟩ => hne1 (h2 ▸ hsd0_iff.mp h1))
      (fun ⟨h1, h2⟩ => hne1 (h2 ▸ hsd1_iff.mp h1))
  · intro eIdx heIdx hne2
    have he_lt : eIdx < 3 * s.Q * s.Q := lt_of_lt_of_le heIdx (elemWallEdgePairs_length_le_3QQ s.Q)
    exact hupd.2.2.2.2.2.2.2 eIdx he_lt
      (fun ⟨h1, h2⟩ => hne2 (h2 ▸ hs0.2.2.1.resolve_left (fun h => h1 (hsd0_iff.mpr h))))
      (fun ⟨h1, h2⟩ => hne2 (h2 ▸ hs1.2.2.1.resolve_left (fun h => h1 (hsd1_iff.mpr h))))
  · refine ⟨List.mem_toFinset.mpr hs0.2.2.2.2.2.2.2.2,
      fun r hr => ?_, fun r₁ hr₁ r₂ hr₂ hne v hv1 hv2 => ?_⟩
    · have hr01 : r = 0 ∨ r = 1 := by wr_omega
      rcases hr01 with rfl | rfl
      · dsimp only; rw [show (weIncList s.Q numE s.u)[0]'hr = e0 from rfl, hget0.1, hget0.2, harm0_dec]
        refine ⟨le_rfl, by wr_omega, trivial_path_ok hs0.2.2.2.2.2.2.2.1, rfl, hs0.2.2.2.2.2.2.1, fun v hv => by
          simp at hv; rw [hv]; exact List.mem_toFinset.mpr hs0.2.2.2.2.2.2.2.2⟩
      · dsimp only; rw [show (weIncList s.Q numE s.u)[1]'hr = e1 from rfl, hget1.1, hget1.2, harm1_dec]
        refine ⟨hwk1_vlen_pos, by wr_omega, hrev1.1, hrev1.2.1, hrev1.2.2.1.trans hs1.2.2.2.2.2.2.1, hrev1.2.2.2⟩
    · have hr1_01 : r₁ = 0 ∨ r₁ = 1 := by wr_omega
      have hr2_01 : r₂ = 0 ∨ r₂ = 1 := by wr_omega
      rcases hr1_01 with rfl | rfl <;> rcases hr2_01 with rfl | rfl
      · exact absurd rfl hne
      · dsimp only at hv1
        rw [show (weIncList s.Q numE s.u)[0]'hr₁ = e0 from rfl, hget0.1, hget0.2, harm0_dec] at hv1
        simp at hv1; exact hv1
      · dsimp only at hv2
        rw [show (weIncList s.Q numE s.u)[0]'hr₂ = e0 from rfl, hget0.1, hget0.2, harm0_dec] at hv2
        simp at hv2; exact hv2
      · exact absurd rfl hne

private lemma we_walk_reaches_r0 {J : Graph} {B vis dist parV parE : List ℕ} {r0 start : ℕ}
    (hT : IsBranchBfsTree J B r0 vis dist parV parE) (hstart : start < B.length) :
    r0 ∈ (bfsWalkUp parV parE (· == r0) B.length start).1 ∧
    1 ≤ (bfsWalkUp parV parE (· == r0) B.length start).1.length ∧
    (bfsWalkUp parV parE (· == r0) B.length start).1.length ≤ B.length := by
  have hd := isBranchBfsTree_dist_lt hT hstart
  have hwk := bfsWalkUp_spec hT (· == r0) (by simp) B.length start hstart (by wr_omega)
  have hne := hwk.2.2.2.1
  have hlast : (bfsWalkUp parV parE (· == r0) B.length start).2.2 = r0 := beq_iff_eq.mp hwk.2.1
  have hgl : ∀ {l : List ℕ} (hl : l ≠ []), l.getLastD 0 = l.getLast hl := by
    intro l hl; cases l with | nil => exact absurd rfl hl | cons a xs =>
      induction xs generalizing a with | nil => rfl | cons b ys ih => exact ih b (by simp)
  have hmem := List.getLast_mem hne
  rw [← hgl hne, hwk.2.2.2.2.2.1, hlast] at hmem
  exact ⟨hmem, List.length_pos_of_ne_nil hne, by have := hwk.2.2.2.2.2.2.2.1; wr_omega⟩

private lemma weBranchDeg2_ret {w : ℕ} {p : Program}
    {s : WeBranchDegInput}
    {bPtr locIdP parVP parEP vBufP eBufP incEP incSdP incCP medP a1OffP a1LenP a2OffP a2LenP poolP : ℕ}
    {e0 e1 : ℕ} {budget : ℤ} {buf buf_1 vBuf' eBuf' pool' pool'_1 a1O1 a1L1 a2O1 a2L1 a1O2 a1L2 a2O2 a2L2 : List ℕ}
    (hu : s.u < 2 * s.Q * s.Q)
    (hinv : WallEdgeRecInv s.J s.W_row s.Q (elemWallEdgePairs s.Q).length s.st s.joinIds s.c1Of s.c2Of)
    (hdeg : (weIncList s.Q (elemWallEdgePairs s.Q).length s.u).length = 2)
    (he0_eq : e0 = (weIncList s.Q (elemWallEdgePairs s.Q).length s.u)[0]'(by rw [hdeg]; decide))
    (he1_eq : e1 = (weIncList s.Q (elemWallEdgePairs s.Q).length s.u)[1]'(by rw [hdeg]; decide))
    (hloc : IsBranchLocId s.J.n (s.W_row.branches.getD s.u []) s.locId)
    (hr0_eq : s.r0 = s.locId.getD (s.st.incC.getD (3 * s.u) 0) 0)
    (hT : IsBranchBfsTree s.J (s.W_row.branches.getD s.u []) s.r0 s.vis s.dist s.parV s.parE)
    (hmedL : s.meds.length = 2 * s.Q * s.Q)
    (ha1O : s.arms.a1Off.length = 3 * s.Q * s.Q) (ha1L : s.arms.a1Len.length = 3 * s.Q * s.Q)
    (ha2O : s.arms.a2Off.length = 3 * s.Q * s.Q) (ha2L : s.arms.a2Len.length = 3 * s.Q * s.Q)
    (hv0L : buf.length = (s.W_row.branches.getD s.u []).length)
    (hp1L : pool'.length = s.arms.pool.length)
    (hp1Take : pool'.take s.poolPos = s.arms.pool.take s.poolPos)
    (harm0_eq : decodePoolArm pool' s.poolPos 1 =
      if 0 = 0 then ⟨(buf.set 0 (s.st.incC.getD (3 * s.u) 0)).take 1, buf_1.take (1 - 1)⟩
      else reversePath ⟨(buf.set 0 (s.st.incC.getD (3 * s.u) 0)).take 1, buf_1.take (1 - 1)⟩)
    (ha1O1_eq : (if s.st.incSide.getD (3 * s.u) 0 = 0 then s.arms.a1Off.set e0 s.poolPos else s.arms.a1Off) = a1O1)
    (ha1L1_eq : (if s.st.incSide.getD (3 * s.u) 0 = 0 then s.arms.a1Len.set e0 1 else s.arms.a1Len) = a1L1)
    (ha2O1_eq : (if s.st.incSide.getD (3 * s.u) 0 = 0 then s.arms.a2Off else s.arms.a2Off.set e0 s.poolPos) = a2O1)
    (ha2L1_eq : (if s.st.incSide.getD (3 * s.u) 0 = 0 then s.arms.a2Len else s.arms.a2Len.set e0 1) = a2L1)
    (hvB1L : vBuf'.length = (s.W_row.branches.getD s.u []).length)
    (heB1L : eBuf'.length = (s.W_row.branches.getD s.u []).length)
    (hvTake1 : vBuf'.take (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
      (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1.length =
      (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
        (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1.map ((s.W_row.branches.getD s.u []).getD · 0))
    (heTake1 : eBuf'.take (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
      (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).2.1.length =
      (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
        (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).2.1)
    (hwk1_vlen_le : (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
      (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1.length ≤ (s.W_row.branches.getD s.u []).length)
    (hp2L : pool'_1.length = pool'.length)
    (hp2Take : pool'_1.take (s.poolPos + 1 + (1 - 1)) = pool'.take (s.poolPos + 1 + (1 - 1)))
    (harm1_eq : decodePoolArm pool'_1 (s.poolPos + 1 + (1 - 1))
      (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
        (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1.length =
      if 1 = 0 then
        ⟨vBuf'.take (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1.length,
         eBuf'.take ((bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1.length - 1)⟩
      else reversePath
        ⟨vBuf'.take (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1.length,
         eBuf'.take ((bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1.length - 1)⟩)
    (ha1O2_eq : (if s.st.incSide.getD (3 * s.u + 1) 0 = 0 then a1O1.set e1 (s.poolPos + 1 + (1 - 1)) else a1O1) = a1O2)
    (ha1L2_eq : (if s.st.incSide.getD (3 * s.u + 1) 0 = 0 then a1L1.set e1 (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1.length else a1L1) = a1L2)
    (ha2O2_eq : (if s.st.incSide.getD (3 * s.u + 1) 0 = 0 then a2O1 else a2O1.set e1 (s.poolPos + 1 + (1 - 1))) = a2O2)
    (ha2L2_eq : (if s.st.incSide.getD (3 * s.u + 1) 0 = 0 then a2L1 else a2L1.set e1 (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1.length) = a2L2)
    (hbud : (5 : ℤ) ≤ budget) :
    let wk1Len := (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
      (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1.length
    SE w p
      ["u", "bPtr", "locIdP", "parVP", "parEP", "vBufP", "eBufP",
       "incEP", "incSdP", "incCP", "medP", "a1OffP", "a1LenP", "a2OffP", "a2LenP", "poolP", "poolPos",
       "s", "c0", "e0", "sd0", "c1", "e1", "sd1", "r0", "r1", "vLen"]
      [s.u, bPtr, locIdP, parVP, parEP, vBufP, eBufP,
       incEP, incSdP, incCP, medP, a1OffP, a1LenP, a2OffP, a2LenP, poolP,
       s.poolPos + 1 + (1 - 1) + wk1Len + (wk1Len - 1),
       3 * s.u, s.st.incC.getD (3 * s.u) 0, e0, s.st.incSide.getD (3 * s.u) 0,
       s.st.incC.getD (3 * s.u + 1) 0, e1, s.st.incSide.getD (3 * s.u + 1) 0,
       s.r0, s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0, wk1Len]
      budget
      [Assn.list locIdP s.locId, Assn.list incEP s.st.incE, Assn.list incSdP s.st.incSide,
       Assn.list incCP s.st.incC, Assn.list medP (s.meds.set s.u (s.st.incC.getD (3 * s.u) 0)),
       Assn.list bPtr (encList (s.W_row.branches.getD s.u [])),
       Assn.list parVP s.parV, Assn.list parEP s.parE,
       Assn.list vBufP vBuf', Assn.list eBufP eBuf',
       Assn.list poolP pool'_1, Assn.list a1OffP a1O2, Assn.list a1LenP a1L2,
       Assn.list a2OffP a2O2, Assn.list a2LenP a2L2]
      (Stmt.ret (Expr.reg 16))
      (fun o _ =>
        ((weBranchDeg2Spec w).withCost fun s _ => 360 * (s.W_row.branches.getD s.u []).length + 450).post s
          [s.u, bPtr, locIdP, parVP, parEP, vBufP, eBufP, incEP, incSdP, incCP, medP, a1OffP, a1LenP, a2OffP, a2LenP, poolP,
           s.poolPos] o.value) := by
  intro wk1Len
  have hBpos : 0 < (s.W_row.branches.getD s.u []).length := Nat.zero_lt_of_lt hT.2.2.1
  sep_apply Assn.list_le_block (a := vBufP) hvB1L
  sep_apply Assn.list_le_block (a := eBufP) heB1L
  sep_run
  · rw [← ha1O2_eq]; split_ifs <;> simp [← ha1O1_eq] <;> split_ifs <;> simp [ha1O]
  · rw [← ha1L2_eq]; split_ifs <;> simp [← ha1L1_eq] <;> split_ifs <;> simp [ha1L]
  · rw [← ha2O2_eq]; split_ifs <;> simp [← ha2O1_eq] <;> split_ifs <;> simp [ha2O]
  · rw [← ha2L2_eq]; split_ifs <;> simp [← ha2L1_eq] <;> split_ifs <;> simp [ha2L]
  · have h1 : pool'_1.take s.poolPos = (pool'_1.take (s.poolPos + 1 + (1 - 1))).take s.poolPos := by
      rw [List.take_take, Nat.min_eq_left (by wr_omega)]
    rw [h1, hp2Take, List.take_take, Nat.min_eq_left (by wr_omega), hp1Take]
  · subst ha1O2_eq ha1L2_eq ha1O1_eq ha1L1_eq he0_eq he1_eq
    exact (we_deg2_post hu hinv hdeg hloc hr0_eq hT hmedL ha1O ha1L ha2O ha2L hv0L
      hp1L hp1Take harm0_eq hp2L hp2Take hvTake1 heTake1 harm1_eq).2.2.2.2.2.2.2.1
  · subst ha2O2_eq ha2L2_eq ha2O1_eq ha2L1_eq he0_eq he1_eq
    exact (we_deg2_post hu hinv hdeg hloc hr0_eq hT hmedL ha1O ha1L ha2O ha2L hv0L
      hp1L hp1Take harm0_eq hp2L hp2Take hvTake1 heTake1 harm1_eq).2.2.2.2.2.2.2.2.1
  · subst ha1O2_eq ha1L2_eq ha2O2_eq ha2L2_eq ha1O1_eq ha1L1_eq ha2O1_eq ha2L1_eq he0_eq he1_eq
    exact (we_deg2_post hu hinv hdeg hloc hr0_eq hT hmedL ha1O ha1L ha2O ha2L hv0L
      hp1L hp1Take harm0_eq hp2L hp2Take hvTake1 heTake1 harm1_eq).2.2.2.2.2.2.2.2.2

private lemma weBranchDeg2_tail2 {w : ℕ} {p : Program} {storeP : ℕ}
    (hst : Meets w p storeP ((weStoreArmSpec w).withCost fun s _ => 135 * s.vLen + 110))
    {u bPtr locIdP parVP parEP vBufP eBufP incEP incSdP incCP medP a1OffP a1LenP a2OffP a2LenP poolP : ℕ}
    {poolPos1 s3u c0 e0 sd0 c1 e1 sd1 r0 r1 wk1Len : ℕ} {budget : ℤ}
    {B locId incE incSide incC meds1 parV parE vBuf' eBuf' pool' a1O1 a1L1 a2O1 a2L1 : List ℕ}
    {Q : Outcome → Regs → Assn}
    (hw1 : 1 < 2 ^ w)
    (he1_a1O : e1 < a1O1.length)
    (ha1L_eq : a1L1.length = a1O1.length)
    (ha2O_eq : a2O1.length = a1O1.length)
    (ha2L_eq : a2L1.length = a1O1.length)
    (hwk1_pos : 1 ≤ wk1Len)
    (hvB1L : wk1Len ≤ vBuf'.length)
    (heB1L : wk1Len - 1 ≤ eBuf'.length)
    (hpoolB : poolPos1 + wk1Len + (wk1Len - 1) ≤ pool'.length)
    (hpoolF : pool'.length < 2 ^ w)
    (hret : ∀ (pool'_1 : List ℕ) (a1O2 a1L2 a2O2 a2L2 : List ℕ) (budget' : ℤ),
      pool'_1.length = pool'.length →
      pool'_1.take poolPos1 = pool'.take poolPos1 →
      decodePoolArm pool'_1 poolPos1 wk1Len =
        (if 1 = 0 then ⟨vBuf'.take wk1Len, eBuf'.take (wk1Len - 1)⟩
         else reversePath ⟨vBuf'.take wk1Len, eBuf'.take (wk1Len - 1)⟩) →
      (if sd1 = 0 then a1O1.set e1 poolPos1 else a1O1) = a1O2 →
      (if sd1 = 0 then a1L1.set e1 wk1Len else a1L1) = a1L2 →
      (if sd1 = 0 then a2O1 else a2O1.set e1 poolPos1) = a2O2 →
      (if sd1 = 0 then a2L1 else a2L1.set e1 wk1Len) = a2L2 →
      budget - (135 * wk1Len + 110 : ℤ) - 20 ≤ budget' →
      SE w p
        ["u", "bPtr", "locIdP", "parVP", "parEP", "vBufP", "eBufP",
         "incEP", "incSdP", "incCP", "medP", "a1OffP", "a1LenP", "a2OffP", "a2LenP", "poolP", "poolPos",
         "s", "c0", "e0", "sd0", "c1", "e1", "sd1", "r0", "r1", "vLen"]
        [u, bPtr, locIdP, parVP, parEP, vBufP, eBufP,
         incEP, incSdP, incCP, medP, a1OffP, a1LenP, a2OffP, a2LenP, poolP,
         poolPos1 + wk1Len + (wk1Len - 1),
         s3u, c0, e0, sd0, c1, e1, sd1, r0, r1, wk1Len]
        budget'
        [Assn.list locIdP locId, Assn.list incEP incE, Assn.list incSdP incSide,
         Assn.list incCP incC, Assn.list medP meds1,
         Assn.list bPtr (encList B), Assn.list parVP parV, Assn.list parEP parE,
         Assn.list vBufP vBuf', Assn.list eBufP eBuf',
         Assn.list poolP pool'_1, Assn.list a1OffP a1O2, Assn.list a1LenP a1L2,
         Assn.list a2OffP a2O2, Assn.list a2LenP a2L2]
        (Stmt.ret (Expr.reg 16)) Q) :
    SE w p
      ["u", "bPtr", "locIdP", "parVP", "parEP", "vBufP", "eBufP",
       "incEP", "incSdP", "incCP", "medP", "a1OffP", "a1LenP", "a2OffP", "a2LenP", "poolP", "poolPos",
       "s", "c0", "e0", "sd0", "c1", "e1", "sd1", "r0", "r1", "vLen"]
      [u, bPtr, locIdP, parVP, parEP, vBufP, eBufP,
       incEP, incSdP, incCP, medP, a1OffP, a1LenP, a2OffP, a2LenP, poolP, poolPos1,
       s3u, c0, e0, sd0, c1, e1, sd1, r0, r1, wk1Len]
      budget
      [Assn.list locIdP locId, Assn.list incEP incE, Assn.list incSdP incSide,
       Assn.list incCP incC, Assn.list medP meds1,
       Assn.list poolP pool', Assn.list a1OffP a1O1, Assn.list a1LenP a1L1,
       Assn.list a2OffP a2O1, Assn.list a2LenP a2L1,
       Assn.list bPtr (encList B), Assn.list parVP parV, Assn.list parEP parE,
       Assn.list vBufP vBuf', Assn.list eBufP eBuf']
      (Stmt.call 16 storeP
         [Expr.reg 22, Expr.reg 23, Expr.reg 5, Expr.reg 6, Expr.reg 26, Expr.const 1, Expr.reg 15, Expr.reg 16,
          Expr.reg 11, Expr.reg 12, Expr.reg 13, Expr.reg 14] ;;
       Stmt.ret (Expr.reg 16)) Q := by
  sep_step from (⟨e1, sd1, vBuf', eBuf', wk1Len, 1, poolPos1, ⟨a1O1, a1L1, a2O1, a2L1, pool'⟩⟩ : WeStoreArmInput)
    with hp2L hp2Take harm1_eq
  subst hpoolPos
  exact hret pool'_1 _ _ _ _ _ hp2L hp2Take harm1_eq rfl rfl rfl rfl (by wr_omega)

private lemma weBranchDeg2_tail {w : ℕ} {p : Program} {traceVertP storeP : ℕ}
    (htv : Meets w p traceVertP ((weTraceToVertSpec w).withCost fun s _ => 80 * s.B.length + 55))
    (hst : Meets w p storeP ((weStoreArmSpec w).withCost fun s _ => 135 * s.vLen + 110))
    {s : WeBranchDegInput}
    {bPtr locIdP parVP parEP vBufP eBufP incEP incSdP incCP medP a1OffP a1LenP a2OffP a2LenP poolP : ℕ}
    {e0 : ℕ} {budget : ℤ} {buf buf_1 pool' a1O1 a1L1 a2O1 a2L1 : List ℕ}
    (hQ : 2 ≤ s.Q) (hu : s.u < 2 * s.Q * s.Q)
    (hinv : WallEdgeRecInv s.J s.W_row s.Q (elemWallEdgePairs s.Q).length s.st s.joinIds s.c1Of s.c2Of)
    (hdeg : (weIncList s.Q (elemWallEdgePairs s.Q).length s.u).length = 2)
    (he0_eq : e0 = (weIncList s.Q (elemWallEdgePairs s.Q).length s.u)[0]'(by rw [hdeg]; decide))
    (hloc : IsBranchLocId s.J.n (s.W_row.branches.getD s.u []) s.locId)
    (hr0_eq : s.r0 = s.locId.getD (s.st.incC.getD (3 * s.u) 0) 0)
    (hT : IsBranchBfsTree s.J (s.W_row.branches.getD s.u []) s.r0 s.vis s.dist s.parV s.parE)
    (hmedL : s.meds.length = 2 * s.Q * s.Q)
    (ha1O : s.arms.a1Off.length = 3 * s.Q * s.Q) (ha1L : s.arms.a1Len.length = 3 * s.Q * s.Q)
    (ha2O : s.arms.a2Off.length = 3 * s.Q * s.Q) (ha2L : s.arms.a2Len.length = 3 * s.Q * s.Q)
    (hpoolB : s.poolPos + 6 * (s.W_row.branches.getD s.u []).length ≤ s.arms.pool.length)
    (hpoolF : s.arms.pool.length < 2 ^ w) (h8Q : 8 * s.Q * s.Q < 2 ^ w)
    (hBfit : (s.W_row.branches.getD s.u []).length + 1 < 2 ^ w)
    (hv0L : buf.length = (s.W_row.branches.getD s.u []).length)
    (he0L : buf_1.length = (s.W_row.branches.getD s.u []).length)
    (hp1L : pool'.length = s.arms.pool.length)
    (hp1Take : pool'.take s.poolPos = s.arms.pool.take s.poolPos)
    (harm0_eq : decodePoolArm pool' s.poolPos 1 =
      if 0 = 0 then ⟨(buf.set 0 (s.st.incC.getD (3 * s.u) 0)).take 1, buf_1.take (1 - 1)⟩
      else reversePath ⟨(buf.set 0 (s.st.incC.getD (3 * s.u) 0)).take 1, buf_1.take (1 - 1)⟩)
    (ha1O1_eq : (if s.st.incSide.getD (3 * s.u) 0 = 0 then s.arms.a1Off.set e0 s.poolPos else s.arms.a1Off) = a1O1)
    (ha1L1_eq : (if s.st.incSide.getD (3 * s.u) 0 = 0 then s.arms.a1Len.set e0 1 else s.arms.a1Len) = a1L1)
    (ha2O1_eq : (if s.st.incSide.getD (3 * s.u) 0 = 0 then s.arms.a2Off else s.arms.a2Off.set e0 s.poolPos) = a2O1)
    (ha2L1_eq : (if s.st.incSide.getD (3 * s.u) 0 = 0 then s.arms.a2Len else s.arms.a2Len.set e0 1) = a2L1)
    (hbud : (360 * (s.W_row.branches.getD s.u []).length + 150 : ℤ) ≤ budget) :
    SE w p
      ["u", "bPtr", "locIdP", "parVP", "parEP", "vBufP", "eBufP",
       "incEP", "incSdP", "incCP", "medP", "a1OffP", "a1LenP", "a2OffP", "a2LenP", "poolP", "poolPos",
       "s", "c0", "e0", "sd0", "c1", "e1", "sd1", "r0", "r1", "vLen"]
      [s.u, bPtr, locIdP, parVP, parEP, vBufP, eBufP,
       incEP, incSdP, incCP, medP, a1OffP, a1LenP, a2OffP, a2LenP, poolP, s.poolPos + 1 + (1 - 1),
       3 * s.u, s.st.incC.getD (3 * s.u) 0, e0, s.st.incSide.getD (3 * s.u) 0, 0, 0, 0, 0, 0, 0]
      budget
      [Assn.list bPtr (encList (s.W_row.branches.getD s.u [])), Assn.list locIdP s.locId,
       Assn.list parVP s.parV, Assn.list parEP s.parE, Assn.list incEP s.st.incE,
       Assn.list incSdP s.st.incSide, Assn.list incCP s.st.incC,
       Assn.list medP (s.meds.set s.u (s.st.incC.getD (3 * s.u) 0)),
       Assn.list vBufP (buf.set 0 (s.st.incC.getD (3 * s.u) 0)), Assn.list eBufP buf_1,
       Assn.list poolP pool', Assn.list a1OffP a1O1, Assn.list a1LenP a1L1,
       Assn.list a2OffP a2O1, Assn.list a2LenP a2L1]
      (Stmt.assign 21 (Expr.bin BinOp.add (Expr.bin BinOp.add (Expr.reg 9) (Expr.reg 17)) (Expr.const 1)).load ;;
       Stmt.assign 22 (Expr.bin BinOp.add (Expr.bin BinOp.add (Expr.reg 7) (Expr.reg 17)) (Expr.const 1)).load ;;
       Stmt.assign 23 (Expr.bin BinOp.add (Expr.bin BinOp.add (Expr.reg 8) (Expr.reg 17)) (Expr.const 1)).load ;;
       Stmt.assign 24 (Expr.bin BinOp.add (Expr.reg 2) (Expr.reg 18)).load ;;
       Stmt.assign 25 (Expr.bin BinOp.add (Expr.reg 2) (Expr.reg 21)).load ;;
       Stmt.call 26 traceVertP
         [Expr.reg 25, Expr.reg 24, Expr.reg 1, Expr.reg 3, Expr.reg 4, Expr.reg 5, Expr.reg 6] ;;
       Stmt.call 16 storeP
         [Expr.reg 22, Expr.reg 23, Expr.reg 5, Expr.reg 6, Expr.reg 26, Expr.const 1, Expr.reg 15, Expr.reg 16,
          Expr.reg 11, Expr.reg 12, Expr.reg 13, Expr.reg 14] ;;
       Stmt.ret (Expr.reg 16))
      (fun o _ =>
        ((weBranchDeg2Spec w).withCost fun s _ => 360 * (s.W_row.branches.getD s.u []).length + 450).post s
          [s.u, bPtr, locIdP, parVP, parEP, vBufP, eBufP, incEP, incSdP, incCP, medP, a1OffP, a1LenP, a2OffP, a2LenP, poolP,
           s.poolPos] o.value) := by
  have hw1 : 1 < 2 ^ w := by wr_nlinarith only [hQ, h8Q]
  wr_set B := s.W_row.branches.getD s.u []
  wr_set numE := (elemWallEdgePairs s.Q).length
  have hBpos : 0 < B.length := Nat.zero_lt_of_lt hT.2.2.1
  wr_set e1 := (weIncList s.Q numE s.u)[1]'(by dsimp [numE]; rw [hdeg]; decide)
  wr_set c0 := s.st.incC.getD (3 * s.u) 0
  wr_set c1 := s.st.incC.getD (3 * s.u + 1) 0
  have he1_3Q : e1 < 3 * s.Q * s.Q := (we_slot_info hinv hu (r := 1) (by rw [hdeg]; decide)).2.1
  have hs1E : s.st.incE.getD (3 * s.u + 1) 0 = e1 :=
    (we_slot_info hinv hu (r := 1) (by rw [hdeg]; decide)).2.2.2.2.1
  have hc0_loc : c0 < s.locId.length := by
    rw [hloc.1]; exact (we_slot_info hinv hu (r := 0) (by rw [hdeg]; decide)).2.2.2.2.2.2.2.1
  have hc1_loc : c1 < s.locId.length := by
    rw [hloc.1]; exact (we_slot_info hinv hu (r := 1) (by rw [hdeg]; decide)).2.2.2.2.2.2.2.1
  have hr1_lt : s.locId.getD c1 0 < B.length :=
    (we_locId_of_mem hloc (we_slot_info hinv hu (r := 1) (by rw [hdeg]; decide)).2.2.2.2.2.2.2.2).1
  have hr0_lt : s.r0 < B.length := hT.2.2.1
  have h3u_lt : 3 * s.u + 1 < 3 * (2 * s.Q * s.Q) := by clear * - hu; wr_omega
  have h3u_incC : 3 * s.u + 1 < s.st.incC.length := by rw [hinv.2.2.2.2.1]; exact h3u_lt
  have h3u_incE : 3 * s.u + 1 < s.st.incE.length := by rw [hinv.2.2.1]; exact h3u_lt
  have h3u_incSd : 3 * s.u + 1 < s.st.incSide.length := by rw [hinv.2.2.2.1]; exact h3u_lt
  have hbuf0L : (buf.set 0 c0).length = B.length := by rw [List.length_set]; exact hv0L
  sep_step with hc1_s; rw [← we_getD_lt (d := 0) (by rw [hinv.2.2.2.2.1]; wr_omega)] at hc1_s; subst hc1_s
  sep_step with he1_s; rw [← we_getD_lt (d := 0) (by rw [hinv.2.2.1]; wr_omega), hs1E] at he1_s; subst he1_s
  sep_step with hsd1_s; rw [← we_getD_lt (d := 0) (by rw [hinv.2.2.2.1]; wr_omega)] at hsd1_s; subst hsd1_s
  sep_step with hr0_s; rw [← we_getD_lt (d := 0) hc0_loc, ← hr0_eq] at hr0_s; subst hr0_s
  sep_step with hr1_s; rw [← we_getD_lt (d := 0) hc1_loc] at hr1_s; subst hr1_s
  obtain ⟨hr0_on_wk1, hwk1_vlen_pos, hwk1_vlen_le⟩ := we_walk_reaches_r0 hT hr1_lt
  sep_step from (⟨s.J, B, s.r0, s.locId.getD c1 0, s.r0, s.vis, s.dist, s.parV, s.parE,
    buf.set 0 c0, buf_1⟩ : WeTraceToVertInput) with hvB1L heB1L hvTake1 heTake1
  subst hvLen
  have ha1O1L : a1O1.length = 3 * s.Q * s.Q := by rw [← ha1O1_eq]; split_ifs <;> simp [ha1O]
  have ha1L1L : a1L1.length = 3 * s.Q * s.Q := by rw [← ha1L1_eq]; split_ifs <;> simp [ha1L]
  have ha2O1L : a2O1.length = 3 * s.Q * s.Q := by rw [← ha2O1_eq]; split_ifs <;> simp [ha2O]
  have ha2L1L : a2L1.length = 3 * s.Q * s.Q := by rw [← ha2L1_eq]; split_ifs <;> simp [ha2L]
  exact weBranchDeg2_tail2 hst hw1 (by rw [ha1O1L]; exact he1_3Q) (by wr_omega) (by wr_omega) (by wr_omega) hwk1_vlen_pos
    (by wr_omega) (by wr_omega) (by clear * - hpoolB hp1L hBpos hwk1_vlen_le; dsimp only [B] at *; wr_omega)
    (by wr_omega) fun pool'_1 a1O2 a1L2 a2O2 a2L2 budget' hp2L hp2Take harm1_eq ha1O2_eq ha1L2_eq ha2O2_eq ha2L2_eq hbud' =>
      weBranchDeg2_ret hu hinv hdeg he0_eq rfl hloc hr0_eq hT hmedL ha1O ha1L ha2O ha2L hv0L
        hp1L hp1Take harm0_eq ha1O1_eq ha1L1_eq ha2O1_eq ha2L1_eq hvB1L heB1L hvTake1 heTake1
        hwk1_vlen_le hp2L hp2Take harm1_eq ha1O2_eq ha1L2_eq ha2O2_eq ha2L2_eq
        (by clear * - hbud hbud' hBpos hwk1_vlen_le; dsimp only [B] at *; wr_omega)

theorem weBranchDeg2_meets {w : ℕ} {p : Program} {f traceVertP storeP : ℕ}
    (hp : p.procs[f]? = some (weBranchDeg2 traceVertP storeP))
    (htv : Meets w p traceVertP ((weTraceToVertSpec w).withCost fun s _ => 80 * s.B.length + 55))
    (hst : Meets w p storeP ((weStoreArmSpec w).withCost fun s _ => 135 * s.vLen + 110)) :
    Meets w p f ((weBranchDeg2Spec w).withCost fun s _ =>
      360 * (s.W_row.branches.getD s.u []).length + 450) := by
  sep_enter s with hQ hu hinv hdeg hloc hr0_eq hT hmedL ha1O ha1L ha2O ha2L hpoolB hpoolF h8Q hBfit
  have hw1 : 1 < 2 ^ w := by wr_nlinarith only [hQ, h8Q]
  wr_set B := s.W_row.branches.getD s.u []
  wr_set numE := (elemWallEdgePairs s.Q).length
  have hBpos : 0 < B.length := Nat.zero_lt_of_lt hT.2.2.1
  wr_set e0 := (weIncList s.Q numE s.u)[0]'(by dsimp [numE]; rw [hdeg]; decide)
  wr_set c0 := s.st.incC.getD (3 * s.u) 0
  wr_set sd0 := s.st.incSide.getD (3 * s.u) 0
  have he0_3Q : e0 < 3 * s.Q * s.Q := (we_slot_info hinv hu (r := 0) (by rw [hdeg]; decide)).2.1
  have hs0E : s.st.incE.getD (3 * s.u) 0 = e0 :=
    (we_slot_info hinv hu (r := 0) (by rw [hdeg]; decide)).2.2.2.2.1
  sep_apply we_list_of_block vBufP B.length
  sep_apply we_list_of_block eBufP B.length
  have hv0L : buf.length = B.length := by assumption
  have he0L : buf_1.length = B.length := by assumption
  have h3u_lt : 3 * s.u + 1 < 3 * (2 * s.Q * s.Q) := by clear * - hu; wr_omega
  have h3u_incC : 3 * s.u + 1 < s.st.incC.length := by rw [hinv.2.2.2.2.1]; exact h3u_lt
  have h3u_incE : 3 * s.u + 1 < s.st.incE.length := by rw [hinv.2.2.1]; exact h3u_lt
  have h3u_incSd : 3 * s.u + 1 < s.st.incSide.length := by rw [hinv.2.2.2.1]; exact h3u_lt
  sep_step with hs_s; rw [show s.u + s.u + s.u = 3 * s.u by wr_omega] at hs_s; subst hs_s
  sep_step with hc0_s; rw [← we_getD_lt (d := 0) (by rw [hinv.2.2.2.2.1]; wr_omega)] at hc0_s; subst hc0_s
  sep_step with he0_s; rw [← we_getD_lt (d := 0) (by rw [hinv.2.2.1]; wr_omega), hs0E] at he0_s; subst he0_s
  sep_step with hsd0_s; rw [← we_getD_lt (d := 0) (by rw [hinv.2.2.2.1]; wr_omega)] at hsd0_s; subst hsd0_s
  sep_step -- mem[medP + u] := c0
  sep_step -- mem[vBufP] := c0
  have hbuf0L : (buf.set 0 c0).length = B.length := by rw [List.length_set]; exact hv0L
  sep_step from (⟨e0, sd0, buf.set 0 c0, buf_1, 1, 0, s.poolPos, s.arms⟩ : WeStoreArmInput)
    with hp1L hp1Take harm0_eq
  subst hpoolPos
  generalize ha1O1_eq : (if sd0 = 0 then s.arms.a1Off.set e0 s.poolPos else s.arms.a1Off) = a1O1
  generalize ha1L1_eq : (if sd0 = 0 then s.arms.a1Len.set e0 1 else s.arms.a1Len) = a1L1
  generalize ha2O1_eq : (if sd0 = 0 then s.arms.a2Off else s.arms.a2Off.set e0 s.poolPos) = a2O1
  generalize ha2L1_eq : (if sd0 = 0 then s.arms.a2Len else s.arms.a2Len.set e0 1) = a2L1
  exact weBranchDeg2_tail htv hst hQ hu hinv hdeg rfl hloc hr0_eq hT hmedL ha1O ha1L ha2O ha2L
    hpoolB hpoolF h8Q hBfit hv0L he0L hp1L hp1Take harm0_eq
    ha1O1_eq ha1L1_eq ha2O1_eq ha2L1_eq (by clear * -; dsimp only [B]; wr_omega)

end MinorDecomp
