module

public import MinorDecomp.Drivers.SplitWallExtractDeg2
import MinorDecomp.Wram.FastArithHook

/-!
# Pure lemmas for degree-3 wall branch extraction

Pure graph/path/table lemmas used by `weBranchDeg3_meets` in `SplitWallExtractBranches.lean`:
connecting the marked-vertex walk to the median walk, arm length/membership bounds, and the
postcondition proof (`untouched1`, `untouched2`, `BranchSlotOk`) via `bfs_deg3_arms_ok`.
-/

public section

namespace MinorDecomp

open WordRAM

/-- Connect the `mark'`-stopping walk from `r2` to the `onP01`-stopping walk from `r2`, and
    derive median bounds and `w2m` length properties. -/
lemma we_deg3_mark_walk_facts {J : Graph} {B vis dist parV parE mark' : List ℕ}
    {r0 r1 r2 : ℕ}
    (hT : IsBranchBfsTree J B r0 vis dist parV parE)
    (hr1_lt : r1 < B.length) (hr2_lt : r2 < B.length)
    (hmkIff : ∀ x < B.length, mark'.getD x 0 = 1 ↔
      x ∈ (bfsWalkUp parV parE (· == r0) B.length r1).1) :
    let w10 := bfsWalkUp parV parE (· == r0) B.length r1
    let onP01 : ℕ → Bool := fun x => decide (x ∈ w10.1)
    let w2m := bfsWalkUp parV parE onP01 B.length r2
    let m := w2m.2.2
    mark'.getD r0 0 = 1 ∧
    bfsWalkUp parV parE (fun x => decide (mark'.getD x 0 = 1)) B.length r2 = w2m ∧
    m < B.length ∧
    m ∈ w10.1 ∧
    dist.getD m 0 ≤ dist.getD r2 0 ∧
    w2m.1.length = dist.getD r2 0 - dist.getD m 0 + 1 ∧
    w2m.2.1.length = w2m.1.length - 1 ∧
    1 ≤ w2m.1.length ∧
    w2m.1.length ≤ B.length := by
  intro w10 onP01 w2m m
  have hd1_lt : dist.getD r1 0 < B.length := isBranchBfsTree_dist_lt hT hr1_lt
  have hd2_lt : dist.getD r2 0 < B.length := isBranchBfsTree_dist_lt hT hr2_lt
  have hs10 := bfsWalkUp_spec hT (· == r0) (by simp) B.length r1 hr1_lt (by wr_omega)
  have hr0_in_w10 : r0 ∈ w10.1 := by
    have hlast : w10.2.2 = r0 := beq_iff_eq.mp hs10.2.1
    rw [← hlast, ← hs10.2.2.2.2.2.1]
    have hne := hs10.2.2.2.1
    have hgl : ∀ {l : List ℕ} (hl : l ≠ []), l.getLastD 0 = l.getLast hl := by
      intro l hl; cases l with | nil => exact absurd rfl hl | cons a xs =>
        induction xs generalizing a with | nil => rfl | cons b ys ih => exact ih b (by simp)
    rw [hgl hne]; exact List.getLast_mem hne
  have hmr0 : mark'.getD r0 0 = 1 := (hmkIff r0 hT.2.2.1).mpr hr0_in_w10
  have hstop_eq : ∀ fuel cur, cur < B.length → dist.getD cur 0 ≤ fuel →
      bfsWalkUp parV parE (fun x => decide (mark'.getD x 0 = 1)) fuel cur =
      bfsWalkUp parV parE onP01 fuel cur := by
    intro fuel
    induction fuel with
    | zero => intro cur _ _; rfl
    | succ fuel ih =>
      intro cur hcur hd
      have hdec : decide (mark'.getD cur 0 = 1) = onP01 cur := by
        dsimp only [onP01]
        by_cases h : cur ∈ w10.1
        · simp only [h, (hmkIff cur hcur).mpr h, decide_true]
        · have hm0 : mark'.getD cur 0 ≠ 1 := fun h1 => h ((hmkIff cur hcur).mp h1)
          simp only [h, hm0, decide_false]
      simp only [bfsWalkUp, hdec]
      by_cases hon : onP01 cur = true
      · simp [hon]
      · have hne : cur ≠ r0 := fun heq => hon (by simp [onP01, heq, hr0_in_w10])
        obtain ⟨hp_lt, hp_d, _, _⟩ := hT.2.2.2.2.2.2.2.2.2.2 cur hcur hne
        simp only [hon]
        rw [ih (parV.getD cur 0) hp_lt (by wr_omega)]
  have hw2m_eq := hstop_eq B.length r2 hr2_lt (Nat.le_of_lt hd2_lt)
  have hon_r0 : onP01 r0 = true := by simp [onP01, hr0_in_w10]
  have hs2m := bfsWalkUp_spec hT onP01 hon_r0 B.length r2 hr2_lt (Nat.le_of_lt hd2_lt)
  have hw2m_vlen : w2m.1.length = dist.getD r2 0 - dist.getD m 0 + 1 := hs2m.2.2.2.2.2.2.2.1
  have hw2m_elen : w2m.2.1.length = w2m.1.length - 1 := by
    have : w2m.2.1.length + 1 = w2m.1.length := hs2m.2.2.2.2.2.2.1; wr_omega
  exact ⟨hmr0, hw2m_eq, hs2m.1, of_decide_eq_true hs2m.2.1, hs2m.2.2.1,
    hw2m_vlen, hw2m_elen, by wr_omega, by wr_omega⟩

/-- Length and membership facts for the arm from `r1` to the median `m` and from `m` to `r0`. -/
lemma we_deg3_arms_len_facts {J : Graph} {B vis dist parV parE : List ℕ} {r0 r1 r2 : ℕ}
    (hT : IsBranchBfsTree J B r0 vis dist parV parE)
    (hr1_lt : r1 < B.length) (hr2_lt : r2 < B.length) :
    let w10 := bfsWalkUp parV parE (· == r0) B.length r1
    let onP01 : ℕ → Bool := fun x => decide (x ∈ w10.1)
    let m := (bfsWalkUp parV parE onP01 B.length r2).2.2
    let w1m := bfsWalkUp parV parE (· == m) B.length r1
    let wm0 := bfsWalkUp parV parE (· == r0) B.length m
    1 ≤ w1m.1.length ∧ w1m.1.length ≤ B.length ∧ w1m.2.1.length = w1m.1.length - 1 ∧
    r0 ∈ wm0.1 ∧ 1 ≤ wm0.1.length ∧ wm0.1.length ≤ B.length ∧ wm0.2.1.length = wm0.1.length - 1 := by
  intro w10 onP01 m w1m wm0
  have hd1_lt := isBranchBfsTree_dist_lt hT hr1_lt
  have hd2_lt := isBranchBfsTree_dist_lt hT hr2_lt
  have hdeg3 := bfs_deg3_arms_ok hT hr1_lt hr2_lt (by wr_omega) (by wr_omega)
  have hw1m_vlen_pos : 1 ≤ w1m.1.length := by
    have h1 := hdeg3.2.2.2.1.1.1
    dsimp only [reversePath] at h1
    simp only [ne_eq, List.reverse_eq_nil_iff, List.map_eq_nil_iff] at h1
    exact List.length_pos_of_ne_nil h1
  have hw1m_elen : w1m.2.1.length = w1m.1.length - 1 := by
    have h1 := hdeg3.2.2.2.1.1.2.2.1
    dsimp only [reversePath] at h1
    rw [List.length_reverse, List.length_reverse, List.length_map] at h1
    change w1m.2.1.length + 1 = w1m.1.length at h1; wr_omega
  have hw1m_vlen_le : w1m.1.length ≤ B.length := by
    have hnd := hdeg3.2.2.2.1.1.2.1
    have hsub : (reversePath ⟨w1m.1.map (B.getD · 0), w1m.2.1⟩).verts.toFinset ⊆ B.toFinset :=
      fun v hv => hdeg3.2.2.2.1.2.2.2 v (List.mem_toFinset.mp hv)
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup hT.1] at hcard
    simpa [reversePath] using hcard
  have hm_lt : m < B.length := hdeg3.1
  have hdm_lt := isBranchBfsTree_dist_lt hT hm_lt
  have hsm0 := bfsWalkUp_spec hT (· == r0) (by simp) B.length m hm_lt (by wr_omega)
  have hr0_on_wm0 : r0 ∈ wm0.1 := by
    have hlast : wm0.2.2 = r0 := beq_iff_eq.mp hsm0.2.1
    have hne := hsm0.2.2.2.1
    have hgl : ∀ {l : List ℕ} (hl : l ≠ []), l.getLastD 0 = l.getLast hl := by
      intro l hl; cases l with | nil => exact absurd rfl hl | cons a xs =>
        induction xs generalizing a with | nil => rfl | cons b ys ih => exact ih b (by simp)
    have hmem := List.getLast_mem hne
    rw [← hgl hne, hsm0.2.2.2.2.2.1, hlast] at hmem
    exact hmem
  have hwm0_vlen_pos : 1 ≤ wm0.1.length := List.length_pos_of_ne_nil hsm0.2.2.2.1
  have hwm0_vlen_le : wm0.1.length ≤ B.length := by
    have := hsm0.2.2.2.2.2.2.2.1; dsimp only [wm0] at *; wr_omega
  have hwm0_elen : wm0.2.1.length = wm0.1.length - 1 := by
    have := hsm0.2.2.2.2.2.2.1; dsimp only [wm0] at *; wr_omega
  exact ⟨hw1m_vlen_pos, hw1m_vlen_le, hw1m_elen, hr0_on_wm0, hwm0_vlen_pos, hwm0_vlen_le, hwm0_elen⟩

/-- Pure postcondition lemma for `weBranchDeg3_meets`: proves the two untouched-edge invariants
    and `BranchSlotOk` from the outputs of the three `storeP` calls. -/
lemma we_deg3_post {s : WeBranchDegInput}
    {vBuf1 eBuf1 vBuf2 eBuf2 vBuf3 eBuf3 pool1 pool2 pool3 : List ℕ}
    (hu : s.u < 2 * s.Q * s.Q)
    (hinv : WallEdgeRecInv s.J s.W_row s.Q (elemWallEdgePairs s.Q).length s.st s.joinIds s.c1Of s.c2Of)
    (hdeg : (weIncList s.Q (elemWallEdgePairs s.Q).length s.u).length = 3)
    (hloc : IsBranchLocId s.J.n (s.W_row.branches.getD s.u []) s.locId)
    (hr0_eq : s.r0 = s.locId.getD (s.st.incC.getD (3 * s.u) 0) 0)
    (hT : IsBranchBfsTree s.J (s.W_row.branches.getD s.u []) s.r0 s.vis s.dist s.parV s.parE)
    (ha1O : s.arms.a1Off.length = 3 * s.Q * s.Q) (ha1L : s.arms.a1Len.length = 3 * s.Q * s.Q)
    (ha2O : s.arms.a2Off.length = 3 * s.Q * s.Q) (ha2L : s.arms.a2Len.length = 3 * s.Q * s.Q)
    (hvTake2 : vBuf1.take (bfsWalkUp s.parV s.parE
      (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
        (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
      (s.W_row.branches.getD s.u []).length
      (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).1.length =
      (bfsWalkUp s.parV s.parE
        (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
        (s.W_row.branches.getD s.u []).length
        (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).1.map ((s.W_row.branches.getD s.u []).getD · 0))
    (heTake2 : eBuf1.take (bfsWalkUp s.parV s.parE
      (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
        (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
      (s.W_row.branches.getD s.u []).length
      (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).2.1.length =
      (bfsWalkUp s.parV s.parE
        (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
        (s.W_row.branches.getD s.u []).length
        (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).2.1)
    (harm2_eq : decodePoolArm pool1 s.poolPos
      (bfsWalkUp s.parV s.parE
        (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
        (s.W_row.branches.getD s.u []).length
        (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).1.length =
      if 1 = 0 then
        ⟨vBuf1.take (bfsWalkUp s.parV s.parE
          (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
            (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
          (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).1.length,
         eBuf1.take ((bfsWalkUp s.parV s.parE
          (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
            (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
          (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).1.length - 1)⟩
      else reversePath
        ⟨vBuf1.take (bfsWalkUp s.parV s.parE
          (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
            (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
          (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).1.length,
         eBuf1.take ((bfsWalkUp s.parV s.parE
          (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
            (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
          (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).1.length - 1)⟩)
    (hp2Take : pool2.take (s.poolPos +
      (bfsWalkUp s.parV s.parE
        (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
        (s.W_row.branches.getD s.u []).length
        (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).1.length +
      ((bfsWalkUp s.parV s.parE
        (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
        (s.W_row.branches.getD s.u []).length
        (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).1.length - 1)) =
      pool1.take (s.poolPos +
      (bfsWalkUp s.parV s.parE
        (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
        (s.W_row.branches.getD s.u []).length
        (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).1.length +
      ((bfsWalkUp s.parV s.parE
        (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
        (s.W_row.branches.getD s.u []).length
        (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).1.length - 1)))
    (hvTake1 : vBuf2.take (bfsWalkUp s.parV s.parE
      (· == (bfsWalkUp s.parV s.parE
        (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
        (s.W_row.branches.getD s.u []).length
        (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).2.2)
      (s.W_row.branches.getD s.u []).length
      (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1.length =
      (bfsWalkUp s.parV s.parE
        (· == (bfsWalkUp s.parV s.parE
          (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
            (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
          (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).2.2)
        (s.W_row.branches.getD s.u []).length
        (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1.map ((s.W_row.branches.getD s.u []).getD · 0))
    (heTake1 : eBuf2.take (bfsWalkUp s.parV s.parE
      (· == (bfsWalkUp s.parV s.parE
        (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
        (s.W_row.branches.getD s.u []).length
        (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).2.2)
      (s.W_row.branches.getD s.u []).length
      (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).2.1.length =
      (bfsWalkUp s.parV s.parE
        (· == (bfsWalkUp s.parV s.parE
          (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
            (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
          (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).2.2)
        (s.W_row.branches.getD s.u []).length
        (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).2.1)
    (harm1_eq : decodePoolArm pool2 (s.poolPos +
      (bfsWalkUp s.parV s.parE
        (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
        (s.W_row.branches.getD s.u []).length
        (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).1.length +
      ((bfsWalkUp s.parV s.parE
        (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
        (s.W_row.branches.getD s.u []).length
        (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).1.length - 1))
      (bfsWalkUp s.parV s.parE
        (· == (bfsWalkUp s.parV s.parE
          (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
            (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
          (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).2.2)
        (s.W_row.branches.getD s.u []).length
        (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1.length =
      if 1 = 0 then
        ⟨vBuf2.take (bfsWalkUp s.parV s.parE
          (· == (bfsWalkUp s.parV s.parE
            (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
              (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
            (s.W_row.branches.getD s.u []).length
            (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).2.2)
          (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1.length,
         eBuf2.take ((bfsWalkUp s.parV s.parE
          (· == (bfsWalkUp s.parV s.parE
            (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
              (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
            (s.W_row.branches.getD s.u []).length
            (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).2.2)
          (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1.length - 1)⟩
      else reversePath
        ⟨vBuf2.take (bfsWalkUp s.parV s.parE
          (· == (bfsWalkUp s.parV s.parE
            (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
              (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
            (s.W_row.branches.getD s.u []).length
            (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).2.2)
          (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1.length,
         eBuf2.take ((bfsWalkUp s.parV s.parE
          (· == (bfsWalkUp s.parV s.parE
            (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
              (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
            (s.W_row.branches.getD s.u []).length
            (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).2.2)
          (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1.length - 1)⟩)
    (hp3Take : pool3.take (s.poolPos +
      (bfsWalkUp s.parV s.parE
        (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
        (s.W_row.branches.getD s.u []).length
        (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).1.length +
      ((bfsWalkUp s.parV s.parE
        (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
        (s.W_row.branches.getD s.u []).length
        (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).1.length - 1) +
      (bfsWalkUp s.parV s.parE
        (· == (bfsWalkUp s.parV s.parE
          (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
            (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
          (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).2.2)
        (s.W_row.branches.getD s.u []).length
        (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1.length +
      ((bfsWalkUp s.parV s.parE
        (· == (bfsWalkUp s.parV s.parE
          (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
            (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
          (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).2.2)
        (s.W_row.branches.getD s.u []).length
        (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1.length - 1)) =
      pool2.take (s.poolPos +
      (bfsWalkUp s.parV s.parE
        (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
        (s.W_row.branches.getD s.u []).length
        (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).1.length +
      ((bfsWalkUp s.parV s.parE
        (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
        (s.W_row.branches.getD s.u []).length
        (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).1.length - 1) +
      (bfsWalkUp s.parV s.parE
        (· == (bfsWalkUp s.parV s.parE
          (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
            (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
          (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).2.2)
        (s.W_row.branches.getD s.u []).length
        (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1.length +
      ((bfsWalkUp s.parV s.parE
        (· == (bfsWalkUp s.parV s.parE
          (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
            (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
          (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).2.2)
        (s.W_row.branches.getD s.u []).length
        (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1.length - 1)))
    (hvTake0 : vBuf3.take (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
      (bfsWalkUp s.parV s.parE
        (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
        (s.W_row.branches.getD s.u []).length
        (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).2.2).1.length =
      (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
        (bfsWalkUp s.parV s.parE
          (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
            (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
          (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).2.2).1.map ((s.W_row.branches.getD s.u []).getD · 0))
    (heTake0 : eBuf3.take (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
      (bfsWalkUp s.parV s.parE
        (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
        (s.W_row.branches.getD s.u []).length
        (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).2.2).2.1.length =
      (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
        (bfsWalkUp s.parV s.parE
          (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
            (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
          (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).2.2).2.1)
    (harm0_eq : decodePoolArm pool3 (s.poolPos +
      (bfsWalkUp s.parV s.parE
        (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
        (s.W_row.branches.getD s.u []).length
        (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).1.length +
      ((bfsWalkUp s.parV s.parE
        (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
        (s.W_row.branches.getD s.u []).length
        (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).1.length - 1) +
      (bfsWalkUp s.parV s.parE
        (· == (bfsWalkUp s.parV s.parE
          (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
            (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
          (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).2.2)
        (s.W_row.branches.getD s.u []).length
        (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1.length +
      ((bfsWalkUp s.parV s.parE
        (· == (bfsWalkUp s.parV s.parE
          (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
            (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
          (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).2.2)
        (s.W_row.branches.getD s.u []).length
        (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1.length - 1))
      (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
        (bfsWalkUp s.parV s.parE
          (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
            (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
          (s.W_row.branches.getD s.u []).length
          (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).2.2).1.length =
      if 0 = 0 then
        ⟨vBuf3.take (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
          (bfsWalkUp s.parV s.parE
            (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
              (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
            (s.W_row.branches.getD s.u []).length
            (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).2.2).1.length,
         eBuf3.take ((bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
          (bfsWalkUp s.parV s.parE
            (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
              (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
            (s.W_row.branches.getD s.u []).length
            (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).2.2).1.length - 1)⟩
      else reversePath
        ⟨vBuf3.take (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
          (bfsWalkUp s.parV s.parE
            (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
              (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
            (s.W_row.branches.getD s.u []).length
            (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).2.2).1.length,
         eBuf3.take ((bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
          (bfsWalkUp s.parV s.parE
            (fun x => decide (x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
              (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)).1))
            (s.W_row.branches.getD s.u []).length
            (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)).2.2).1.length - 1)⟩) :
    let B := s.W_row.branches.getD s.u []
    let numE := (elemWallEdgePairs s.Q).length
    let e0 := (weIncList s.Q numE s.u)[0]'(by dsimp [numE]; rw [hdeg]; decide)
    let e1 := (weIncList s.Q numE s.u)[1]'(by dsimp [numE]; rw [hdeg]; decide)
    let e2 := (weIncList s.Q numE s.u)[2]'(by dsimp [numE]; rw [hdeg]; decide)
    let c1 := s.st.incC.getD (3 * s.u + 1) 0
    let c2 := s.st.incC.getD (3 * s.u + 2) 0
    let sd0 := s.st.incSide.getD (3 * s.u) 0
    let sd1 := s.st.incSide.getD (3 * s.u + 1) 0
    let sd2 := s.st.incSide.getD (3 * s.u + 2) 0
    let w10 := bfsWalkUp s.parV s.parE (· == s.r0) B.length (s.locId.getD c1 0)
    let w2m := bfsWalkUp s.parV s.parE (fun x => decide (x ∈ w10.1)) B.length (s.locId.getD c2 0)
    let m := w2m.2.2
    let w1m := bfsWalkUp s.parV s.parE (· == m) B.length (s.locId.getD c1 0)
    let wm0 := bfsWalkUp s.parV s.parE (· == s.r0) B.length m
    let pPos1 := s.poolPos + w2m.1.length + (w2m.1.length - 1)
    let pPos2 := pPos1 + w1m.1.length + (w1m.1.length - 1)
    let pPos3 := pPos2 + wm0.1.length + (wm0.1.length - 1)
    let a1O1 := if sd2 = 0 then s.arms.a1Off.set e2 s.poolPos else s.arms.a1Off
    let a1L1 := if sd2 = 0 then s.arms.a1Len.set e2 w2m.1.length else s.arms.a1Len
    let a2O1 := if sd2 = 0 then s.arms.a2Off else s.arms.a2Off.set e2 s.poolPos
    let a2L1 := if sd2 = 0 then s.arms.a2Len else s.arms.a2Len.set e2 w2m.1.length
    let a1O2 := if sd1 = 0 then a1O1.set e1 pPos1 else a1O1
    let a1L2 := if sd1 = 0 then a1L1.set e1 w1m.1.length else a1L1
    let a2O2 := if sd1 = 0 then a2O1 else a2O1.set e1 pPos1
    let a2L2 := if sd1 = 0 then a2L1 else a2L1.set e1 w1m.1.length
    let a1O3 := if sd0 = 0 then a1O2.set e0 pPos2 else a1O2
    let a1L3 := if sd0 = 0 then a1L2.set e0 wm0.1.length else a1L2
    let a2O3 := if sd0 = 0 then a2O2 else a2O2.set e0 pPos2
    let a2L3 := if sd0 = 0 then a2L2 else a2L2.set e0 wm0.1.length
    (∀ eIdx < numE, ((elemWallEdgePairs s.Q).getD eIdx (0, 0)).1 ≠ s.u →
      a1O3.getD eIdx 0 = s.arms.a1Off.getD eIdx 0 ∧ a1L3.getD eIdx 0 = s.arms.a1Len.getD eIdx 0) ∧
    (∀ eIdx < numE, ((elemWallEdgePairs s.Q).getD eIdx (0, 0)).2 ≠ s.u →
      a2O3.getD eIdx 0 = s.arms.a2Off.getD eIdx 0 ∧ a2L3.getD eIdx 0 = s.arms.a2Len.getD eIdx 0) ∧
    BranchSlotOk s.J s.W_row s.Q s.u s.st s.c1Of s.c2Of
      (B.getD m 0) ⟨a1O3, a1L3, a2O3, a2L3, pool3⟩ pPos3 := by
  intro B numE e0 e1 e2 c1 c2 sd0 sd1 sd2 w10 w2m m w1m wm0 pPos1 pPos2 pPos3
    a1O1 a1L1 a2O1 a2L1 a1O2 a1L2 a2O2 a2L2 a1O3 a1L3 a2O3 a2L3
  have hs0 := we_slot_info hinv hu (r := 0) (by rw [hdeg]; decide)
  have hs1 := we_slot_info hinv hu (r := 1) (by rw [hdeg]; decide)
  have hs2 := we_slot_info hinv hu (r := 2) (by rw [hdeg]; decide)
  have hnd_inc := weIncList_nodup s.Q numE s.u
  have he01_ne : e0 ≠ e1 := fun h => by have := (List.Nodup.getElem_inj_iff hnd_inc).mp h; wr_omega
  have he02_ne : e0 ≠ e2 := fun h => by have := (List.Nodup.getElem_inj_iff hnd_inc).mp h; wr_omega
  have he12_ne : e1 ≠ e2 := fun h => by have := (List.Nodup.getElem_inj_iff hnd_inc).mp h; wr_omega
  have hloc0 := we_locId_of_mem hloc hs0.2.2.2.2.2.2.2.2
  have hloc1 := we_locId_of_mem hloc hs1.2.2.2.2.2.2.2.2
  have hloc2 := we_locId_of_mem hloc hs2.2.2.2.2.2.2.2.2
  have hr1_lt : s.locId.getD c1 0 < B.length := hloc1.1
  have hr2_lt : s.locId.getD c2 0 < B.length := hloc2.1
  have hd1_lt := isBranchBfsTree_dist_lt hT hr1_lt
  have hd2_lt := isBranchBfsTree_dist_lt hT hr2_lt
  have hdeg3 := bfs_deg3_arms_ok hT hr1_lt hr2_lt (by wr_omega) (by wr_omega)
  obtain ⟨hw1m_vlen_pos, _, hw1m_elen, _, hwm0_vlen_pos, _, hwm0_elen⟩ :=
    we_deg3_arms_len_facts hT hr1_lt hr2_lt
  have hw2m_vlen_pos : 1 ≤ w2m.1.length := by
    have h1 := hdeg3.2.2.2.2.1.1.1
    dsimp only [reversePath] at h1
    simp only [ne_eq, List.reverse_eq_nil_iff, List.map_eq_nil_iff] at h1
    exact List.length_pos_of_ne_nil h1
  have hw2m_elen : w2m.2.1.length = w2m.1.length - 1 := by
    have h1 := hdeg3.2.2.2.2.1.1.2.2.1
    dsimp only [reversePath] at h1
    rw [List.length_reverse, List.length_reverse, List.length_map] at h1
    change w2m.2.1.length + 1 = w2m.1.length at h1; wr_omega
  have hs0Sd : sd0 = if ((elemWallEdgePairs s.Q).getD e0 (0, 0)).1 = s.u then 0 else 1 := hs0.2.2.2.2.2.1
  have hs1Sd : sd1 = if ((elemWallEdgePairs s.Q).getD e1 (0, 0)).1 = s.u then 0 else 1 := hs1.2.2.2.2.2.1
  have hs2Sd : sd2 = if ((elemWallEdgePairs s.Q).getD e2 (0, 0)).1 = s.u then 0 else 1 := hs2.2.2.2.2.2.1
  have hsd0_iff : sd0 = 0 ↔ ((elemWallEdgePairs s.Q).getD e0 (0, 0)).1 = s.u := by
    rw [hs0Sd]; by_cases h : ((elemWallEdgePairs s.Q).getD e0 (0, 0)).1 = s.u <;> simp
  have hsd1_iff : sd1 = 0 ↔ ((elemWallEdgePairs s.Q).getD e1 (0, 0)).1 = s.u := by
    rw [hs1Sd]; by_cases h : ((elemWallEdgePairs s.Q).getD e1 (0, 0)).1 = s.u <;> simp
  have hsd2_iff : sd2 = 0 ↔ ((elemWallEdgePairs s.Q).getD e2 (0, 0)).1 = s.u := by
    rw [hs2Sd]; by_cases h : ((elemWallEdgePairs s.Q).getD e2 (0, 0)).1 = s.u <;> simp
  have hupd := we_arm3_update (N := 3 * s.Q * s.Q)
    (e0 := e0) (e1 := e1) (e2 := e2) (sd0 := sd0) (sd1 := sd1) (sd2 := sd2)
    (p0 := pPos2) (l0 := wm0.1.length) (p1 := pPos1) (l1 := w1m.1.length)
    (p2 := s.poolPos) (l2 := w2m.1.length)
    ha1O ha1L ha2O ha2L hs0.2.1 hs1.2.1 hs2.2.1 he01_ne he02_ne he12_ne
    hsd0_iff hsd1_iff hsd2_iff
  have hget0 := hupd.2.2.2.2.1
  have hget1 := hupd.2.2.2.2.2.1
  have hget2 := hupd.2.2.2.2.2.2.1
  have harm2_dec : decodePoolArm pool3 s.poolPos w2m.1.length =
      reversePath ⟨w2m.1.map (B.getD · 0), w2m.2.1⟩ := by
    have htp : pool3.take pPos1 = pool1.take pPos1 := by
      have h1 : pool3.take pPos1 = (pool3.take pPos2).take pPos1 := by
        rw [List.take_take, Nat.min_eq_left (by dsimp only [pPos2, pPos1]; wr_omega)]
      rw [h1, hp3Take, List.take_take,
        Nat.min_eq_left (by dsimp only [pPos2, pPos1, w2m, w1m, m, w10, B, c1, c2]; wr_omega), hp2Take]
    rw [decodePoolArm_eq_of_take_eq htp (by dsimp only [pPos1]; wr_omega), harm2_eq]
    dsimp only [w2m, w10, B, c1, c2] at hw2m_elen ⊢
    simp only [Nat.one_ne_zero, ↓reduceIte, hvTake2, ← hw2m_elen, heTake2]
  have harm1_dec : decodePoolArm pool3 pPos1 w1m.1.length =
      reversePath ⟨w1m.1.map (B.getD · 0), w1m.2.1⟩ := by
    rw [decodePoolArm_eq_of_take_eq hp3Take
      (by dsimp only [pPos2, pPos1, w2m, w1m, m, w10, B, c1, c2]; wr_omega), harm1_eq]
    dsimp only [w1m, m, w2m, w10, B, c1, c2] at hw1m_elen ⊢
    simp only [Nat.one_ne_zero, ↓reduceIte, hvTake1, ← hw1m_elen, heTake1]
  have harm0_dec : decodePoolArm pool3 pPos2 wm0.1.length =
      ⟨wm0.1.map (B.getD · 0), wm0.2.1⟩ := by
    rw [harm0_eq]
    dsimp only [wm0, m, w2m, w10, B, c1, c2] at hwm0_elen ⊢
    simp only [↓reduceIte, hvTake0, ← hwm0_elen, heTake0]
  have hBr0 : B.getD s.r0 0 = s.st.incC.getD (3 * s.u) 0 := by rw [hr0_eq]; exact hloc0.2
  refine ⟨?_, ?_, ?_⟩
  · intro eIdx heIdx hne1
    have he_lt : eIdx < 3 * s.Q * s.Q := lt_of_lt_of_le heIdx (elemWallEdgePairs_length_le_3QQ s.Q)
    exact hupd.2.2.2.2.2.2.2.1 eIdx he_lt
      (fun ⟨h1, h2⟩ => hne1 (h2 ▸ hsd0_iff.mp h1))
      (fun ⟨h1, h2⟩ => hne1 (h2 ▸ hsd1_iff.mp h1))
      (fun ⟨h1, h2⟩ => hne1 (h2 ▸ hsd2_iff.mp h1))
  · intro eIdx heIdx hne2
    have he_lt : eIdx < 3 * s.Q * s.Q := lt_of_lt_of_le heIdx (elemWallEdgePairs_length_le_3QQ s.Q)
    exact hupd.2.2.2.2.2.2.2.2 eIdx he_lt
      (fun ⟨h1, h2⟩ => hne2 (h2 ▸ hs0.2.2.1.resolve_left (fun h => h1 (hsd0_iff.mpr h))))
      (fun ⟨h1, h2⟩ => hne2 (h2 ▸ hs1.2.2.1.resolve_left (fun h => h1 (hsd1_iff.mpr h))))
      (fun ⟨h1, h2⟩ => hne2 (h2 ▸ hs2.2.2.1.resolve_left (fun h => h1 (hsd2_iff.mpr h))))
  · refine ⟨hdeg3.2.1, fun r hr => ?_, fun r₁ hr₁ r₂ hr₂ hne v hv1 hv2 => ?_⟩
    · have hr012 : r = 0 ∨ r = 1 ∨ r = 2 := by wr_omega
      rcases hr012 with rfl | rfl | rfl
      · dsimp only; change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
        rw [show (weIncList s.Q numE s.u)[0]'hr = e0 from rfl, hget0.1, hget0.2, harm0_dec]
        refine ⟨hwm0_vlen_pos, by clear * -; dsimp only [pPos3, pPos2, pPos1]; wr_omega,
          hdeg3.2.2.1.1, hdeg3.2.2.1.2.1,
          hdeg3.2.2.1.2.2.1.trans (hBr0.trans hs0.2.2.2.2.2.2.1), hdeg3.2.2.1.2.2.2⟩
      · dsimp only; change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
        rw [show (weIncList s.Q numE s.u)[1]'hr = e1 from rfl, hget1.1, hget1.2, harm1_dec]
        refine ⟨hw1m_vlen_pos, by clear * -; dsimp only [pPos3, pPos2, pPos1]; wr_omega,
          hdeg3.2.2.2.1.1, hdeg3.2.2.2.1.2.1,
          hdeg3.2.2.2.1.2.2.1.trans (hloc1.2.trans hs1.2.2.2.2.2.2.1), hdeg3.2.2.2.1.2.2.2⟩
      · dsimp only; change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
        rw [show (weIncList s.Q numE s.u)[2]'hr = e2 from rfl, hget2.1, hget2.2, harm2_dec]
        refine ⟨hw2m_vlen_pos, by clear * -; dsimp only [pPos3, pPos2, pPos1]; wr_omega,
          hdeg3.2.2.2.2.1.1, hdeg3.2.2.2.2.1.2.1,
          hdeg3.2.2.2.2.1.2.2.1.trans (hloc2.2.trans hs2.2.2.2.2.2.2.1), hdeg3.2.2.2.2.1.2.2.2⟩
    · have hr1_012 : r₁ = 0 ∨ r₁ = 1 ∨ r₁ = 2 := by wr_omega
      have hr2_012 : r₂ = 0 ∨ r₂ = 1 ∨ r₂ = 2 := by wr_omega
      rcases hr1_012 with rfl | rfl | rfl <;> rcases hr2_012 with rfl | rfl | rfl
      · exact absurd rfl hne
      · dsimp only at hv1 hv2
        rw [show (weIncList s.Q numE s.u)[0]'hr₁ = e0 from rfl, hget0.1, hget0.2, harm0_dec] at hv1
        rw [show (weIncList s.Q numE s.u)[1]'hr₂ = e1 from rfl, hget1.1, hget1.2, harm1_dec] at hv2
        exact hdeg3.2.2.2.2.2.1 v hv1 hv2
      · dsimp only at hv1 hv2
        rw [show (weIncList s.Q numE s.u)[0]'hr₁ = e0 from rfl, hget0.1, hget0.2, harm0_dec] at hv1
        rw [show (weIncList s.Q numE s.u)[2]'hr₂ = e2 from rfl, hget2.1, hget2.2, harm2_dec] at hv2
        exact hdeg3.2.2.2.2.2.2.1 v hv1 hv2
      · dsimp only at hv1 hv2
        rw [show (weIncList s.Q numE s.u)[1]'hr₁ = e1 from rfl, hget1.1, hget1.2, harm1_dec] at hv1
        rw [show (weIncList s.Q numE s.u)[0]'hr₂ = e0 from rfl, hget0.1, hget0.2, harm0_dec] at hv2
        exact hdeg3.2.2.2.2.2.1 v hv2 hv1
      · exact absurd rfl hne
      · dsimp only at hv1 hv2
        rw [show (weIncList s.Q numE s.u)[1]'hr₁ = e1 from rfl, hget1.1, hget1.2, harm1_dec] at hv1
        rw [show (weIncList s.Q numE s.u)[2]'hr₂ = e2 from rfl, hget2.1, hget2.2, harm2_dec] at hv2
        exact hdeg3.2.2.2.2.2.2.2 v hv1 hv2
      · dsimp only at hv1 hv2
        rw [show (weIncList s.Q numE s.u)[2]'hr₁ = e2 from rfl, hget2.1, hget2.2, harm2_dec] at hv1
        rw [show (weIncList s.Q numE s.u)[0]'hr₂ = e0 from rfl, hget0.1, hget0.2, harm0_dec] at hv2
        exact hdeg3.2.2.2.2.2.2.1 v hv2 hv1
      · dsimp only at hv1 hv2
        rw [show (weIncList s.Q numE s.u)[2]'hr₁ = e2 from rfl, hget2.1, hget2.2, harm2_dec] at hv1
        rw [show (weIncList s.Q numE s.u)[1]'hr₂ = e1 from rfl, hget1.1, hget1.2, harm1_dec] at hv2
        exact hdeg3.2.2.2.2.2.2.2 v hv2 hv1
      · exact absurd rfl hne

end MinorDecomp
