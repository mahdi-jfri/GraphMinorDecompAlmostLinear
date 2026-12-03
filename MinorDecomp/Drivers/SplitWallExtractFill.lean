module

public import MinorDecomp.Drivers.SplitWallExtractFillMath
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import Mathlib.Tactic.Ring

/-!
# Horizontal and vertical wall-edge recording loops (`SplitWallExtractFill`)

Implements and verifies `weFillHorizRow`, `weFillHoriz`, `weFillVertRow`, and `weFillVert`, which
record every horizontal and vertical edge of the elementary `Q × Q`-wall into the branch incidence
tables (`WallEdgeRecInv`) in `O(Q^2)` time.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

/-- Record all horizontal wall edges in row `i < Q`. Returns updated edge count `k'`. -/
wram_def weFillHorizRow (cornerP recP : ℕ)
    (Q, i, k, jPtr, joinPtr, boP, cntP, eP, sdP, cP, joinIdsP) {
  g := Q + Q
  g1 := g - 1
  for j in 0 .. g1 {
    c1 := cornerP(Q, i, j)
    if c1 == 0 {
      c2 := cornerP(Q, i, j + 1)
      if c2 == 0 {
        u := i * g + j
        v := u + 1
        gIdx := i * g1 + j
        jEid := mem[joinPtr + gIdx]
        mem[joinIdsP + k] := jEid
        tmp := recP(jPtr, joinPtr, boP, cntP, eP, sdP, cP, k, u, v, gIdx)
        k := k + 1
        u := 0; v := 0; gIdx := 0; jEid := 0; tmp := 0
      }
      c2 := 0
    }
    c1 := 0
  }
  return k
}

/-- Input bundle for `weFillHorizRow` / `weFillVertRow`. -/
structure WeFillRowInput where
  base : WeFillBase
  i : ℕ
  k : ℕ
  st : WeIncState
  joinIds : List ℕ
  c1Of : ℕ → ℕ
  c2Of : ℕ → ℕ

/-- Specification of `weFillHorizRow`. -/
def weFillHorizRowSpec (w : ℕ) : Spec WeFillRowInput where
  pre := fun s args =>
    ⨆ (jPtr : ℕ) (joinPtr : ℕ) (boP : ℕ) (cntP : ℕ) (eP : ℕ) (sdP : ℕ) (cP : ℕ) (joinIdsP : ℕ),
      ⌜args = [s.base.Q, s.i, s.k, jPtr, joinPtr, boP, cntP, eP, sdP, cP, joinIdsP] ∧
        s.base.Valid w ∧ s.i < s.base.Q ∧
        s.k = (weHorizPrefix s.base.Q s.i).length ∧
        WallEdgeRecInv s.base.J s.base.W_row s.base.Q s.k s.st s.joinIds s.c1Of s.c2Of ∧
        jPtr + s.base.J.encode.length < 2 ^ w⌝ *
      Assn.list jPtr s.base.J.encode *
      Assn.list joinPtr s.base.W_row.joinEdges *
      Assn.list boP s.base.bo *
      Assn.list cntP s.st.incCnt *
      Assn.list eP s.st.incE *
      Assn.list sdP s.st.incSide *
      Assn.list cP s.st.incC *
      Assn.list joinIdsP s.joinIds
  post := fun s args k' =>
    ⨆ (jPtr : ℕ) (joinPtr : ℕ) (boP : ℕ) (cntP : ℕ) (eP : ℕ) (sdP : ℕ) (cP : ℕ) (joinIdsP : ℕ)
      (incCnt' : List ℕ) (incE' : List ℕ) (incSide' : List ℕ) (incC' : List ℕ)
      (joinIds' : List ℕ),
      ⌜args = [s.base.Q, s.i, s.k, jPtr, joinPtr, boP, cntP, eP, sdP, cP, joinIdsP] ∧
        k' = (weHorizPrefix s.base.Q (s.i + 1)).length ∧
        ∃ c1Of' c2Of', WallEdgeRecInv s.base.J s.base.W_row s.base.Q k' ⟨incCnt', incE', incSide', incC'⟩ joinIds' c1Of' c2Of'⌝ *
      Assn.list jPtr s.base.J.encode *
      Assn.list joinPtr s.base.W_row.joinEdges *
      Assn.list boP s.base.bo *
      Assn.list cntP incCnt' *
      Assn.list eP incE' *
      Assn.list sdP incSide' *
      Assn.list cP incC' *
      Assn.list joinIdsP joinIds'

theorem weFillHorizRow_meets {w : ℕ} {p : Program} {f cornerP recP : ℕ}
    (hp : p.procs[f]? = some (weFillHorizRow cornerP recP))
    (hcor : Meets w p cornerP ((weIsCornerSpec w).withCost fun _ _ => 70))
    (hrec : Meets w p recP ((weRecordEdgeSpec w).withCost fun _ _ => 180)) :
    Meets w p f ((weFillHorizRowSpec w).withCost fun s _ => 900 * s.base.Q + 80) := by
  sep_enter s with hb hi hk0 hinv0 hjFit
  have hQ : 2 ≤ s.base.Q := hb.2.1
  have h8Q : 8 * s.base.Q * s.base.Q < 2 ^ w := hb.2.2.2.2.2.2.2
  have h2QQ : 2 * s.base.Q * s.base.Q < 2 ^ w := by wr_nlinarith only [h8Q]
  have h2Q : 2 * s.base.Q < 2 ^ w := by wr_nlinarith only [hQ, h8Q]
  have hw4 : 4 < 2 ^ w := by wr_nlinarith only [hQ, h8Q]
  have hw1 : 1 < 2 ^ w := by wr_omega
  wr_set Q := s.base.Q
  wr_set g := 2 * Q
  wr_set g1 := 2 * Q - 1
  sep_step; rw [show Q + Q = g by wr_omega] -- g := Q + Q
  sep_step -- g1 := g - 1
  have hk0' : s.k = (weHorizPrefix Q s.i).length + (weHorizRow Q s.i 0).length := by
    simp [weHorizRow, hk0]
  sep_for (fun j (st : ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) =>
      ⟨[Q, s.i, st.1, jPtr, joinPtr, boP, cntP, eP, sdP, cP, joinIdsP,
        g, g1, j, 0, 0, 0, 0, 0, 0, 0],
        j ≤ g1 ∧ st.1 = (weHorizPrefix Q s.i).length + (weHorizRow Q s.i j).length ∧
          ∃ c1Of c2Of, WallEdgeRecInv s.base.J s.base.W_row Q st.1
            ⟨st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1⟩ st.2.2.2.2.2 c1Of c2Of,
        435 * (g1 - j) + 25,
        [Assn.list jPtr s.base.J.encode, Assn.list joinPtr s.base.W_row.joinEdges,
         Assn.list boP s.base.bo, Assn.list cntP st.2.1, Assn.list eP st.2.2.1,
         Assn.list sdP st.2.2.2.1, Assn.list cP st.2.2.2.2.1,
         Assn.list joinIdsP st.2.2.2.2.2]⟩)
    with ⟨k1, ic1, ie1, isd1, icc1, jIds1⟩
  · have hk1 := hinv_1; rcases hinv_2 with ⟨c1_1, c2_1, hw1_inv⟩
    wr_set st1 : WeIncState := ⟨ic1, ie1, isd1, icc1⟩
    sep_step from (Q, s.i, j) -- c1 := cornerP(Q, i, j)
    sep_step -- if c1 == 0
    · have hc1f : isElemWallCorner Q Q s.i j = false := by
        cases h : isElemWallCorner Q Q s.i j <;> simp_all
      have hj1_fit : j + 1 < 2 ^ w := by wr_omega
      sep_step; sep_step from (Q, s.i, j + 1) -- seq_assoc; c2 := cornerP(Q, i, j + 1)
      sep_step; sep_step -- seq_assoc; if c2 == 0
      · have hc2f : isElemWallCorner Q Q s.i (j + 1) = false := by
          cases h : isElemWallCorner Q Q s.i (j + 1) <;> simp_all
        obtain ⟨hk_lt, hk_eq⟩ := weHorizRow_getElem hi hhi hc1f hc2f
        have hk1_lt : k1 < (elemWallEdgePairs Q).length := by wr_omega
        have hk1_eq : (elemWallEdgePairs Q)[k1]'hk1_lt =
            (gridVertex g s.i j, gridVertex g s.i (j + 1)) := by
          simpa [hk1, g] using hk_eq
        have huv2 := elemWallEdgePairs_lt_2QQ ⟨k1, hk1_lt⟩
        simp only [Fin.getElem_fin] at huv2
        rw [hk1_eq] at huv2
        have hgIdx_lt : weGridHorizIdx g s.i j < (grid g g).m := weGridHorizIdx_lt (by wr_omega) (by wr_omega)
        have hgIdx_eq : (grid g g).edges.getD (weGridHorizIdx g s.i j) (0, 0) =
            (gridVertex g s.i j, gridVertex g s.i (j + 1)) :=
          grid_edges_getD_horiz (by wr_omega) (by wr_omega)
        obtain ⟨hg_join, hjEid_m, hbo_uv⟩ := we_join_edge_valid hb hgIdx_lt hgIdx_eq huv2.1 huv2.2
        have hk1_3QQ : k1 < 3 * Q * Q := lt_of_lt_of_le hk1_lt (elemWallEdgePairs_length_le_3QQ Q)
        have huv_ne : gridVertex g s.i j ≠ gridVertex g s.i (j + 1) := by unfold gridVertex; wr_omega
        have hinc_u : weIncList Q (k1 + 1) (gridVertex g s.i j) =
            weIncList Q k1 (gridVertex g s.i j) ++ [k1] := by
          rw [weIncList_succ, we_getD_lt hk1_lt, hk1_eq]; simp
        have hinc_v : weIncList Q (k1 + 1) (gridVertex g s.i (j + 1)) =
            weIncList Q k1 (gridVertex g s.i (j + 1)) ++ [k1] := by
          rw [weIncList_succ, we_getD_lt hk1_lt, hk1_eq]; simp
        have hcu_lt : st1.incCnt.getD (gridVertex g s.i j) 0 < 3 := by
          rw [hw1_inv.2.2.2.2.2.2.1 _ huv2.1]
          have h3 := weIncList_length_le_three hQ (by wr_omega : k1 + 1 ≤ (elemWallEdgePairs Q).length)
            (gridVertex g s.i j)
          rw [hinc_u, List.length_append] at h3; simp at h3; wr_omega
        have hcv_lt : st1.incCnt.getD (gridVertex g s.i (j + 1)) 0 < 3 := by
          rw [hw1_inv.2.2.2.2.2.2.1 _ huv2.2]
          have h3 := weIncList_length_le_three hQ (by wr_omega : k1 + 1 ≤ (elemWallEdgePairs Q).length)
            (gridVertex g s.i (j + 1))
          rw [hinc_v, List.length_append] at h3; simp at h3; wr_omega
        have hu_fit : s.i * g + j < 2 ^ w := lt_trans huv2.1 h2QQ
        have hg_fit : s.i * g1 + j < 2 ^ w := by
          have : s.i * g1 + j ≤ gridVertex g s.i j := by
            unfold gridVertex; exact Nat.add_le_add_right (Nat.mul_le_mul_left s.i (by wr_omega)) j
          exact lt_of_le_of_lt this (lt_trans huv2.1 h2QQ)
        have hv_fit : gridVertex g s.i j + 1 < 2 ^ w := by
          have : gridVertex g s.i j + 1 = gridVertex g s.i (j + 1) := by unfold gridVertex; wr_omega
          rw [this]; exact lt_trans huv2.2 h2QQ
        sep_step; sep_step with hu_s
        rw [show s.i * g + j = gridVertex g s.i j from rfl] at hu_s; subst hu_s
        sep_step; sep_step with hv_s -- v := u + 1
        rw [show gridVertex g s.i j + 1 = gridVertex g s.i (j + 1) by unfold gridVertex; wr_omega] at hv_s; subst hv_s
        sep_step; sep_step with hgIdx_s -- gIdx := i * g1 + j
        rw [show s.i * g1 + j = weGridHorizIdx g s.i j from rfl] at hgIdx_s; subst hgIdx_s
        sep_step; sep_step with hjE_s; rw [← we_getD_lt (d := 0) hg_join] at hjE_s; subst hjE_s
        have hk1_jIds : k1 < jIds1.length := by rw [hw1_inv.2.2.2.2.2.1]; exact hk1_3QQ
        sep_step; sep_step -- mem[joinIdsP + k] := jEid
        wr_set recIn : WeRecordEdgeInput :=
          ⟨s.base.J, s.base.W_row.joinEdges, s.base.bo, st1, k1,
           gridVertex g s.i j, gridVertex g s.i (j + 1), weGridHorizIdx g s.i j⟩
        have hrec_J : recIn.J.IsValid := hb.1.1
        have hrec_bo : recIn.bo.length = recIn.J.n := hb.2.2.2.2.1
        have hrec_u : recIn.u < recIn.st.incCnt.length := by rw [hw1_inv.2.1]; exact huv2.1
        have hrec_v : recIn.v < recIn.st.incCnt.length := by rw [hw1_inv.2.1]; exact huv2.2
        have hrec_e : recIn.st.incE.length = 3 * recIn.st.incCnt.length := by
          dsimp [recIn]; rw [hw1_inv.2.2.1, hw1_inv.2.1]
        have hrec_sd : recIn.st.incSide.length = 3 * recIn.st.incCnt.length := by
          dsimp [recIn]; rw [hw1_inv.2.2.2.1, hw1_inv.2.1]
        have hrec_c : recIn.st.incC.length = 3 * recIn.st.incCnt.length := by
          dsimp [recIn]; rw [hw1_inv.2.2.2.2.1, hw1_inv.2.1]
        have hrec_pre_3 : 3 * st1.incCnt.length < 2 ^ w := by
          rw [hw1_inv.2.1]; have : 3 * (2 * Q * Q) ≤ 8 * Q * Q := by wr_nlinarith only
          wr_omega
        sep_step; sep_step from recIn with hc1_lt hc2_lt hbo_c1 hbo_c2 hjo_rec
        have hstep := wallEdgeRecInv_step hQ hw1_inv hk1_lt hk1_eq hjEid_m hc1_lt hc2_lt
          (we_mem_branch_of_bo hb hc1_lt huv2.1 hbo_c1)
          (we_mem_branch_of_bo hb hc2_lt huv2.2 hbo_c2) hjo_rec
        have hk1_fit : k1 + 1 < 2 ^ w := by
          have : 3 * Q * Q ≤ 8 * Q * Q := by wr_nlinarith only
          wr_omega
        sep_run
        · rw [weHorizRow_succ, hc1f, hc2f]; simp [hk1]; wr_omega
        · exact ⟨_, _, hstep.2.2.2.2.2⟩
      · have hc2t : isElemWallCorner Q Q s.i (j + 1) = true := by
          cases h : isElemWallCorner Q Q s.i (j + 1) <;> simp_all
        sep_run
        · rw [weHorizRow_succ, hc1f, hc2t]; simp [hk1]
        · exact ⟨c1_1, c2_1, hw1_inv⟩
    · have hc1t : isElemWallCorner Q Q s.i j = true := by
        cases h : isElemWallCorner Q Q s.i j <;> simp_all
      sep_run
      · rw [weHorizRow_succ, hc1t]; simp [hk1]
      · exact ⟨c1_1, c2_1, hw1_inv⟩
  · have hk1 := hinv_1; rcases hinv_2 with ⟨c1_1, c2_1, hw1_inv⟩
    have hnext : (weHorizPrefix Q (s.i + 1)).length =
        (weHorizPrefix Q s.i).length + (weHorizRow Q s.i g1).length := by
      rw [weHorizPrefix_succ, List.length_append]
    sep_run
    · dsimp only [g1, g, Q] at hk1 hnext ⊢; wr_omega
    · exact ⟨c1_1, c2_1, hw1_inv⟩
  · exact ⟨s.c1Of, s.c2Of, hinv0⟩

/-- Record all horizontal wall edges across rows `0 .. Q - 1`. -/
wram_def weFillHoriz (rowP : ℕ) (Q, jPtr, joinPtr, boP, cntP, eP, sdP, cP, joinIdsP) {
  k := 0
  for i in 0 .. Q {
    k := rowP(Q, i, k, jPtr, joinPtr, boP, cntP, eP, sdP, cP, joinIdsP)
  }
  return k
}

/-- Input bundle for `weFillHoriz` / `weFillVert`. -/
structure WeFillAllInput where
  base : WeFillBase
  k : ℕ
  st : WeIncState
  joinIds : List ℕ
  c1Of : ℕ → ℕ
  c2Of : ℕ → ℕ

/-- Specification of `weFillHoriz`. -/
def weFillHorizSpec (w : ℕ) : Spec WeFillAllInput where
  pre := fun s args =>
    ⨆ (jPtr : ℕ) (joinPtr : ℕ) (boP : ℕ) (cntP : ℕ) (eP : ℕ) (sdP : ℕ) (cP : ℕ) (joinIdsP : ℕ),
      ⌜args = [s.base.Q, jPtr, joinPtr, boP, cntP, eP, sdP, cP, joinIdsP] ∧
        s.base.Valid w ∧ s.k = 0 ∧
        WallEdgeRecInv s.base.J s.base.W_row s.base.Q 0 s.st s.joinIds s.c1Of s.c2Of ∧
        jPtr + s.base.J.encode.length < 2 ^ w⌝ *
      Assn.list jPtr s.base.J.encode *
      Assn.list joinPtr s.base.W_row.joinEdges *
      Assn.list boP s.base.bo *
      Assn.list cntP s.st.incCnt *
      Assn.list eP s.st.incE *
      Assn.list sdP s.st.incSide *
      Assn.list cP s.st.incC *
      Assn.list joinIdsP s.joinIds
  post := fun s args k' =>
    ⨆ (jPtr : ℕ) (joinPtr : ℕ) (boP : ℕ) (cntP : ℕ) (eP : ℕ) (sdP : ℕ) (cP : ℕ) (joinIdsP : ℕ)
      (incCnt' : List ℕ) (incE' : List ℕ) (incSide' : List ℕ) (incC' : List ℕ)
      (joinIds' : List ℕ),
      ⌜args = [s.base.Q, jPtr, joinPtr, boP, cntP, eP, sdP, cP, joinIdsP] ∧
        k' = (elemWallHorizEdges s.base.Q).length ∧
        ∃ c1Of' c2Of', WallEdgeRecInv s.base.J s.base.W_row s.base.Q k' ⟨incCnt', incE', incSide', incC'⟩ joinIds' c1Of' c2Of'⌝ *
      Assn.list jPtr s.base.J.encode *
      Assn.list joinPtr s.base.W_row.joinEdges *
      Assn.list boP s.base.bo *
      Assn.list cntP incCnt' *
      Assn.list eP incE' *
      Assn.list sdP incSide' *
      Assn.list cP incC' *
      Assn.list joinIdsP joinIds'

theorem weFillHoriz_meets {w : ℕ} {p : Program} {f rowP : ℕ}
    (hp : p.procs[f]? = some (weFillHoriz rowP))
    (hrow : Meets w p rowP ((weFillHorizRowSpec w).withCost fun s _ => 900 * s.base.Q + 80)) :
    Meets w p f ((weFillHorizSpec w).withCost fun s _ => 1100 * (s.base.Q * s.base.Q) + 120) := by
  sep_enter s with hb hk0 hinv0 hjFit
  have hQ : 2 ≤ s.base.Q := hb.2.1
  have hw1 : 1 < 2 ^ w := by have := hb.2.2.2.2.2.2.2; wr_nlinarith
  wr_set Q := s.base.Q
  sep_step -- k := 0
  sep_for (fun i (st : ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) =>
      ⟨[Q, jPtr, joinPtr, boP, cntP, eP, sdP, cP, joinIdsP, st.1, i],
        i ≤ Q ∧ st.1 = (weHorizPrefix Q i).length ∧
          ∃ c1Of c2Of, WallEdgeRecInv s.base.J s.base.W_row Q st.1
            ⟨st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1⟩ st.2.2.2.2.2 c1Of c2Of,
        (900 * Q + 110) * (Q - i) + 25,
        [Assn.list jPtr s.base.J.encode, Assn.list joinPtr s.base.W_row.joinEdges,
         Assn.list boP s.base.bo, Assn.list cntP st.2.1, Assn.list eP st.2.2.1,
         Assn.list sdP st.2.2.2.1, Assn.list cP st.2.2.2.2.1,
         Assn.list joinIdsP st.2.2.2.2.2]⟩)
    with ⟨k1, ic1, ie1, isd1, icc1, jIds1⟩
  · have hk1 := hinv_1; rcases hinv_2 with ⟨c1_1, c2_1, hw1_inv⟩
    wr_set rIn : WeFillRowInput := ⟨s.base, i, k1, ⟨ic1, ie1, isd1, icc1⟩, jIds1, c1_1, c2_1⟩
    sep_step from rIn with hex'
    dsimp only [rIn]
    have hmulZ : (900 * (Q : ℤ) + 110) * ((Q : ℤ) - (i : ℤ)) =
        (900 * (Q : ℤ) + 110) * ((Q : ℤ) - ((i + 1 : ℕ) : ℤ)) + (900 * (Q : ℤ) + 110) := by
      push_cast; ring
    wr_omega
  · have hk1 := hinv_1; rcases hinv_2 with ⟨c1_1, c2_1, hw1_inv⟩
    rw [weHorizPrefix_full] at hk1
    sep_run
    exact ⟨c1_1, c2_1, hw1_inv⟩
  · simp only [Nat.sub_zero, Int.ofNat_zero, sub_zero]
    have h1 : (900 * Q + 110) * Q = 900 * (Q * Q) + 110 * Q := by ring
    have h2 : 119 * Q ≤ 200 * (Q * Q) := by wr_nlinarith
    have h3 : (900 * (Q : ℤ) + 110) * (Q : ℤ) = 900 * ((Q * Q : ℕ) : ℤ) + 110 * (Q : ℤ) := by
      push_cast; ring
    wr_omega
  · exact ⟨s.c1Of, s.c2Of, hinv0⟩

/-- Record all vertical wall edges in row `i < Q - 1`. Returns updated edge count `k'`. -/
wram_def weFillVertRow (cornerP recP : ℕ)
    (Q, i, k, jPtr, joinPtr, boP, cntP, eP, sdP, cP, joinIdsP) {
  g := Q + Q
  g1 := g - 1
  ip := i - ((i / 2) + (i / 2))
  for j in 0 .. g {
    jp := j - ((j / 2) + (j / 2))
    if ip == jp {
      c1 := cornerP(Q, i, j)
      if c1 == 0 {
        c2 := cornerP(Q, i + 1, j)
        if c2 == 0 {
          u := i * g + j
          v := u + g
          gIdx := g * g1 + u
          jEid := mem[joinPtr + gIdx]
          mem[joinIdsP + k] := jEid
          tmp := recP(jPtr, joinPtr, boP, cntP, eP, sdP, cP, k, u, v, gIdx)
          k := k + 1
          u := 0; v := 0; gIdx := 0; jEid := 0; tmp := 0
        }
        c2 := 0
      }
      c1 := 0
    }
    jp := 0
  }
  return k
}

/-- Specification of `weFillVertRow`. -/
def weFillVertRowSpec (w : ℕ) : Spec WeFillRowInput where
  pre := fun s args =>
    ⨆ (jPtr : ℕ) (joinPtr : ℕ) (boP : ℕ) (cntP : ℕ) (eP : ℕ) (sdP : ℕ) (cP : ℕ) (joinIdsP : ℕ),
      ⌜args = [s.base.Q, s.i, s.k, jPtr, joinPtr, boP, cntP, eP, sdP, cP, joinIdsP] ∧
        s.base.Valid w ∧ s.i < s.base.Q - 1 ∧
        s.k = (elemWallHorizEdges s.base.Q).length + (weVertPrefix s.base.Q s.i).length ∧
        WallEdgeRecInv s.base.J s.base.W_row s.base.Q s.k s.st s.joinIds s.c1Of s.c2Of ∧
        jPtr + s.base.J.encode.length < 2 ^ w⌝ *
      Assn.list jPtr s.base.J.encode *
      Assn.list joinPtr s.base.W_row.joinEdges *
      Assn.list boP s.base.bo *
      Assn.list cntP s.st.incCnt *
      Assn.list eP s.st.incE *
      Assn.list sdP s.st.incSide *
      Assn.list cP s.st.incC *
      Assn.list joinIdsP s.joinIds
  post := fun s args k' =>
    ⨆ (jPtr : ℕ) (joinPtr : ℕ) (boP : ℕ) (cntP : ℕ) (eP : ℕ) (sdP : ℕ) (cP : ℕ) (joinIdsP : ℕ)
      (incCnt' : List ℕ) (incE' : List ℕ) (incSide' : List ℕ) (incC' : List ℕ)
      (joinIds' : List ℕ),
      ⌜args = [s.base.Q, s.i, s.k, jPtr, joinPtr, boP, cntP, eP, sdP, cP, joinIdsP] ∧
        k' = (elemWallHorizEdges s.base.Q).length + (weVertPrefix s.base.Q (s.i + 1)).length ∧
        ∃ c1Of' c2Of', WallEdgeRecInv s.base.J s.base.W_row s.base.Q k' ⟨incCnt', incE', incSide', incC'⟩ joinIds' c1Of' c2Of'⌝ *
      Assn.list jPtr s.base.J.encode *
      Assn.list joinPtr s.base.W_row.joinEdges *
      Assn.list boP s.base.bo *
      Assn.list cntP incCnt' *
      Assn.list eP incE' *
      Assn.list sdP incSide' *
      Assn.list cP incC' *
      Assn.list joinIdsP joinIds'

theorem weFillVertRow_meets {w : ℕ} {p : Program} {f cornerP recP : ℕ}
    (hp : p.procs[f]? = some (weFillVertRow cornerP recP))
    (hcor : Meets w p cornerP ((weIsCornerSpec w).withCost fun _ _ => 70))
    (hrec : Meets w p recP ((weRecordEdgeSpec w).withCost fun _ _ => 180)) :
    Meets w p f ((weFillVertRowSpec w).withCost fun s _ => 960 * s.base.Q + 90) := by
  sep_enter s with hb hi hk0 hinv0 hjFit
  have hQ : 2 ≤ s.base.Q := hb.2.1
  have h8Q : 8 * s.base.Q * s.base.Q < 2 ^ w := hb.2.2.2.2.2.2.2
  have h2QQ : 2 * s.base.Q * s.base.Q < 2 ^ w := by wr_nlinarith only [h8Q]
  have h2Q : 2 * s.base.Q < 2 ^ w := by wr_nlinarith only [hQ, h8Q]
  have hw4 : 4 < 2 ^ w := by wr_nlinarith only [hQ, h8Q]
  have hw1 : 1 < 2 ^ w := by wr_omega
  wr_set Q := s.base.Q
  wr_set g := 2 * Q
  wr_set g1 := 2 * Q - 1
  sep_step; rw [show Q + Q = g by wr_omega] -- g := Q + Q
  sep_step -- g1 := g - 1
  sep_step with hip_s; rw [show s.i - (s.i / 2 + s.i / 2) = s.i % 2 by wr_omega] at hip_s; subst hip_s
  have hk0' : s.k = (elemWallHorizEdges Q).length + (weVertPrefix Q s.i).length + (weVertRow Q s.i 0).length := by
    simp [weVertRow, hk0]
  sep_for (fun j (st : ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) =>
      ⟨[Q, s.i, st.1, jPtr, joinPtr, boP, cntP, eP, sdP, cP, joinIdsP,
        g, g1, s.i % 2, j, 0, 0, 0, 0, 0, 0, 0, 0],
        j ≤ g ∧
          st.1 = (elemWallHorizEdges Q).length + (weVertPrefix Q s.i).length + (weVertRow Q s.i j).length ∧
          ∃ c1Of c2Of, WallEdgeRecInv s.base.J s.base.W_row Q st.1
            ⟨st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1⟩ st.2.2.2.2.2 c1Of c2Of,
        460 * (g - j) + 25,
        [Assn.list jPtr s.base.J.encode, Assn.list joinPtr s.base.W_row.joinEdges,
         Assn.list boP s.base.bo, Assn.list cntP st.2.1, Assn.list eP st.2.2.1,
         Assn.list sdP st.2.2.2.1, Assn.list cP st.2.2.2.2.1,
         Assn.list joinIdsP st.2.2.2.2.2]⟩)
    with ⟨k1, ic1, ie1, isd1, icc1, jIds1⟩
  · have hk1 := hinv_1; rcases hinv_2 with ⟨c1_1, c2_1, hw1_inv⟩
    wr_set st1 : WeIncState := ⟨ic1, ie1, isd1, icc1⟩
    sep_step with hjp_s; rw [show j - (j / 2 + j / 2) = j % 2 by wr_omega] at hjp_s; subst hjp_s
    sep_step -- if ip == jp
    · have hpar : s.i % 2 = j % 2 := hcond
      sep_step; sep_step from (Q, s.i, j) -- seq_assoc; c1 := cornerP(Q, i, j)
      sep_step; sep_step -- seq_assoc; if c1 == 0
      · have hc1f : isElemWallCorner Q Q s.i j = false := by
          cases h : isElemWallCorner Q Q s.i j <;> simp_all
        have hi1_fit : s.i + 1 < 2 ^ w := by wr_omega
        sep_step; sep_step from (Q, s.i + 1, j) -- seq_assoc; c2 := cornerP(Q, i + 1, j)
        sep_step; sep_step -- seq_assoc; if c2 == 0
        · have hc2f : isElemWallCorner Q Q (s.i + 1) j = false := by
            cases h : isElemWallCorner Q Q (s.i + 1) j <;> simp_all
          obtain ⟨hk_lt, hk_eq⟩ := weVertRow_getElem hi hhi hpar hc1f hc2f
          have hk1_lt : k1 < (elemWallEdgePairs Q).length := by wr_omega
          have hk1_eq : (elemWallEdgePairs Q)[k1]'hk1_lt =
              (gridVertex g s.i j, gridVertex g (s.i + 1) j) := by
            simpa [hk1, g] using hk_eq
          have huv2 := elemWallEdgePairs_lt_2QQ ⟨k1, hk1_lt⟩
          simp only [Fin.getElem_fin] at huv2
          rw [hk1_eq] at huv2
          have hgIdx_lt : weGridVertIdx g s.i j < (grid g g).m := weGridVertIdx_lt (by wr_omega) hhi
          have hgIdx_eq : (grid g g).edges.getD (weGridVertIdx g s.i j) (0, 0) =
              (gridVertex g s.i j, gridVertex g (s.i + 1) j) :=
            grid_edges_getD_vert (by wr_omega) hhi
          obtain ⟨hg_join, hjEid_m, hbo_uv⟩ := we_join_edge_valid hb hgIdx_lt hgIdx_eq huv2.1 huv2.2
          have hk1_3QQ : k1 < 3 * Q * Q := lt_of_lt_of_le hk1_lt (elemWallEdgePairs_length_le_3QQ Q)
          have huv_ne : gridVertex g s.i j ≠ gridVertex g (s.i + 1) j := by
            unfold gridVertex; rw [Nat.add_mul, one_mul]; wr_omega
          have hinc_u : weIncList Q (k1 + 1) (gridVertex g s.i j) =
              weIncList Q k1 (gridVertex g s.i j) ++ [k1] := by
            rw [weIncList_succ, we_getD_lt hk1_lt, hk1_eq]; simp
          have hinc_v : weIncList Q (k1 + 1) (gridVertex g (s.i + 1) j) =
              weIncList Q k1 (gridVertex g (s.i + 1) j) ++ [k1] := by
            rw [weIncList_succ, we_getD_lt hk1_lt, hk1_eq]; simp
          have hcu_lt : st1.incCnt.getD (gridVertex g s.i j) 0 < 3 := by
            rw [hw1_inv.2.2.2.2.2.2.1 _ huv2.1]
            have h3 := weIncList_length_le_three hQ (by wr_omega : k1 + 1 ≤ (elemWallEdgePairs Q).length)
              (gridVertex g s.i j)
            rw [hinc_u, List.length_append] at h3; simp at h3; wr_omega
          have hcv_lt : st1.incCnt.getD (gridVertex g (s.i + 1) j) 0 < 3 := by
            rw [hw1_inv.2.2.2.2.2.2.1 _ huv2.2]
            have h3 := weIncList_length_le_three hQ (by wr_omega : k1 + 1 ≤ (elemWallEdgePairs Q).length)
              (gridVertex g (s.i + 1) j)
            rw [hinc_v, List.length_append] at h3; simp at h3; wr_omega
          have hu_eq : s.i * g + j = gridVertex g s.i j := rfl
          have hv_eq : gridVertex g s.i j + g = gridVertex g (s.i + 1) j := by
            unfold gridVertex; rw [Nat.add_mul, one_mul]; wr_omega
          have hg_eq : g * g1 + gridVertex g s.i j = weGridVertIdx g s.i j := by
            unfold weGridVertIdx gridVertex; exact (Nat.add_assoc (g * g1) (s.i * g) j).symm
          have hu_fit : s.i * g + j < 2 ^ w := by rw [hu_eq]; exact lt_trans huv2.1 h2QQ
          have hv_fit : gridVertex g s.i j + g < 2 ^ w := by rw [hv_eq]; exact lt_trans huv2.2 h2QQ
          have hg_fit : g * g1 + gridVertex g s.i j < 2 ^ w := by
            rw [hg_eq]
            have hgm := weGrid_m_eq g
            have : weGridVertIdx g s.i j < 2 * g * (g - 1) := by rw [← hgm]; exact hgIdx_lt
            have : 2 * g * (g - 1) ≤ 8 * Q * Q := by
              have : g - 1 ≤ g := Nat.sub_le _ _
              have : 2 * g * (g - 1) ≤ 2 * g * g := Nat.mul_le_mul_left (2 * g) this
              have : 2 * g * g = 8 * Q * Q := by dsimp [g]; ring
              wr_omega
            wr_omega
          sep_step; sep_step with hu_s; rw [hu_eq] at hu_s; subst hu_s
          sep_step; sep_step with hv_s; rw [hv_eq] at hv_s; subst hv_s
          sep_step; sep_step with hg_s; rw [hg_eq] at hg_s; subst hg_s
          sep_step; sep_step with hjE_s; rw [← we_getD_lt (d := 0) hg_join] at hjE_s; subst hjE_s
          have hk1_jIds : k1 < jIds1.length := by rw [hw1_inv.2.2.2.2.2.1]; exact hk1_3QQ
          sep_step; sep_step -- mem[joinIdsP + k] := jEid
          wr_set recIn : WeRecordEdgeInput :=
            ⟨s.base.J, s.base.W_row.joinEdges, s.base.bo, st1, k1,
             gridVertex g s.i j, gridVertex g (s.i + 1) j, weGridVertIdx g s.i j⟩
          have hrec_J : recIn.J.IsValid := hb.1.1
          have hrec_bo : recIn.bo.length = recIn.J.n := hb.2.2.2.2.1
          have hrec_u : recIn.u < recIn.st.incCnt.length := by rw [hw1_inv.2.1]; exact huv2.1
          have hrec_v : recIn.v < recIn.st.incCnt.length := by rw [hw1_inv.2.1]; exact huv2.2
          have hrec_e : recIn.st.incE.length = 3 * recIn.st.incCnt.length := by
            dsimp [recIn]; rw [hw1_inv.2.2.1, hw1_inv.2.1]
          have hrec_sd : recIn.st.incSide.length = 3 * recIn.st.incCnt.length := by
            dsimp [recIn]; rw [hw1_inv.2.2.2.1, hw1_inv.2.1]
          have hrec_c : recIn.st.incC.length = 3 * recIn.st.incCnt.length := by
            dsimp [recIn]; rw [hw1_inv.2.2.2.2.1, hw1_inv.2.1]
          have hrec_pre_3 : 3 * st1.incCnt.length < 2 ^ w := by
            rw [hw1_inv.2.1]; have : 3 * (2 * Q * Q) ≤ 8 * Q * Q := by wr_nlinarith only
            wr_omega
          sep_step; sep_step from recIn with hc1_lt hc2_lt hbo_c1 hbo_c2 hjo_rec
          have hstep := wallEdgeRecInv_step hQ hw1_inv hk1_lt hk1_eq hjEid_m hc1_lt hc2_lt
            (we_mem_branch_of_bo hb hc1_lt huv2.1 hbo_c1)
            (we_mem_branch_of_bo hb hc2_lt huv2.2 hbo_c2) hjo_rec
          have hk1_fit : k1 + 1 < 2 ^ w := by
            have : 3 * Q * Q ≤ 8 * Q * Q := by wr_nlinarith only
            wr_omega
          sep_run
          · rw [weVertRow_succ, show (s.i % 2 == j % 2) = true from beq_iff_eq.mpr hpar, hc1f, hc2f]
            simp [hk1]; wr_omega
          · exact ⟨_, _, hstep.2.2.2.2.2⟩
        · have hc2t : isElemWallCorner Q Q (s.i + 1) j = true := by
            cases h : isElemWallCorner Q Q (s.i + 1) j <;> simp_all
          sep_run
          · rw [weVertRow_succ, show (s.i % 2 == j % 2) = true from beq_iff_eq.mpr hpar, hc1f, hc2t]
            simp [hk1]
          · exact ⟨c1_1, c2_1, hw1_inv⟩
      · have hc1t : isElemWallCorner Q Q s.i j = true := by
          cases h : isElemWallCorner Q Q s.i j <;> simp_all
        sep_run
        · rw [weVertRow_succ, show (s.i % 2 == j % 2) = true from beq_iff_eq.mpr hpar, hc1t]
          simp [hk1]
        · exact ⟨c1_1, c2_1, hw1_inv⟩
    · have hparf : (s.i % 2 == j % 2) = false := beq_eq_false_iff_ne.mpr hcond
      sep_run
      · rw [weVertRow_succ, hparf]; simp [hk1]
      · exact ⟨c1_1, c2_1, hw1_inv⟩
  · have hk1 := hinv_1; rcases hinv_2 with ⟨c1_1, c2_1, hw1_inv⟩
    have hnext : (weVertPrefix Q (s.i + 1)).length =
        (weVertPrefix Q s.i).length + (weVertRow Q s.i g).length := by
      rw [weVertPrefix_succ, List.length_append]
    sep_run
    · dsimp only [g, Q] at hk1 hnext ⊢; wr_omega
    · exact ⟨c1_1, c2_1, hw1_inv⟩
  · exact ⟨s.c1Of, s.c2Of, hinv0⟩

/-- Record all vertical wall edges across rows `0 .. Q - 2`. Returns `(elemWallEdgePairs Q).length`. -/
wram_def weFillVert (rowP : ℕ) (Q, k, jPtr, joinPtr, boP, cntP, eP, sdP, cP, joinIdsP) {
  q1 := Q - 1
  for i in 0 .. q1 {
    k := rowP(Q, i, k, jPtr, joinPtr, boP, cntP, eP, sdP, cP, joinIdsP)
  }
  return k
}

/-- Specification of `weFillVert`. -/
def weFillVertSpec (w : ℕ) : Spec WeFillAllInput where
  pre := fun s args =>
    ⨆ (jPtr : ℕ) (joinPtr : ℕ) (boP : ℕ) (cntP : ℕ) (eP : ℕ) (sdP : ℕ) (cP : ℕ) (joinIdsP : ℕ),
      ⌜args = [s.base.Q, s.k, jPtr, joinPtr, boP, cntP, eP, sdP, cP, joinIdsP] ∧
        s.base.Valid w ∧ s.k = (elemWallHorizEdges s.base.Q).length ∧
        WallEdgeRecInv s.base.J s.base.W_row s.base.Q s.k s.st s.joinIds s.c1Of s.c2Of ∧
        jPtr + s.base.J.encode.length < 2 ^ w⌝ *
      Assn.list jPtr s.base.J.encode *
      Assn.list joinPtr s.base.W_row.joinEdges *
      Assn.list boP s.base.bo *
      Assn.list cntP s.st.incCnt *
      Assn.list eP s.st.incE *
      Assn.list sdP s.st.incSide *
      Assn.list cP s.st.incC *
      Assn.list joinIdsP s.joinIds
  post := fun s args k' =>
    ⨆ (jPtr : ℕ) (joinPtr : ℕ) (boP : ℕ) (cntP : ℕ) (eP : ℕ) (sdP : ℕ) (cP : ℕ) (joinIdsP : ℕ)
      (incCnt' : List ℕ) (incE' : List ℕ) (incSide' : List ℕ) (incC' : List ℕ)
      (joinIds' : List ℕ),
      ⌜args = [s.base.Q, s.k, jPtr, joinPtr, boP, cntP, eP, sdP, cP, joinIdsP] ∧
        k' = (elemWallEdgePairs s.base.Q).length ∧
        ∃ c1Of' c2Of', WallEdgeRecInv s.base.J s.base.W_row s.base.Q k' ⟨incCnt', incE', incSide', incC'⟩ joinIds' c1Of' c2Of'⌝ *
      Assn.list jPtr s.base.J.encode *
      Assn.list joinPtr s.base.W_row.joinEdges *
      Assn.list boP s.base.bo *
      Assn.list cntP incCnt' *
      Assn.list eP incE' *
      Assn.list sdP incSide' *
      Assn.list cP incC' *
      Assn.list joinIdsP joinIds'

theorem weFillVert_meets {w : ℕ} {p : Program} {f rowP : ℕ}
    (hp : p.procs[f]? = some (weFillVert rowP))
    (hrow : Meets w p rowP ((weFillVertRowSpec w).withCost fun s _ => 960 * s.base.Q + 90)) :
    Meets w p f ((weFillVertSpec w).withCost fun s _ => 1100 * (s.base.Q * s.base.Q) + 120) := by
  sep_enter s with hb hk0 hinv0 hjFit
  have hQ : 2 ≤ s.base.Q := hb.2.1
  have hw1 : 1 < 2 ^ w := by have := hb.2.2.2.2.2.2.2; wr_nlinarith
  wr_set Q := s.base.Q
  wr_set q1 := Q - 1
  sep_step -- q1 := Q - 1
  have hk0' : s.k = (elemWallHorizEdges Q).length + (weVertPrefix Q 0).length := by
    simp [weVertPrefix, hk0]
  sep_for (fun i (st : ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) =>
      ⟨[Q, st.1, jPtr, joinPtr, boP, cntP, eP, sdP, cP, joinIdsP, q1, i],
        i ≤ q1 ∧ st.1 = (elemWallHorizEdges Q).length + (weVertPrefix Q i).length ∧
          ∃ c1Of c2Of, WallEdgeRecInv s.base.J s.base.W_row Q st.1
            ⟨st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1⟩ st.2.2.2.2.2 c1Of c2Of,
        (960 * Q + 120) * (q1 - i) + 25,
        [Assn.list jPtr s.base.J.encode, Assn.list joinPtr s.base.W_row.joinEdges,
         Assn.list boP s.base.bo, Assn.list cntP st.2.1, Assn.list eP st.2.2.1,
         Assn.list sdP st.2.2.2.1, Assn.list cP st.2.2.2.2.1,
         Assn.list joinIdsP st.2.2.2.2.2]⟩)
    with ⟨k1, ic1, ie1, isd1, icc1, jIds1⟩
  · have hk1 := hinv_1; rcases hinv_2 with ⟨c1_1, c2_1, hw1_inv⟩
    wr_set rIn : WeFillRowInput := ⟨s.base, i, k1, ⟨ic1, ie1, isd1, icc1⟩, jIds1, c1_1, c2_1⟩
    sep_step from rIn with hex'
    dsimp only [rIn]
    have hmulZ : (960 * (Q : ℤ) + 120) * ((q1 : ℤ) - (i : ℤ)) =
        (960 * (Q : ℤ) + 120) * ((q1 : ℤ) - ((i + 1 : ℕ) : ℤ)) + (960 * (Q : ℤ) + 120) := by
      push_cast; ring
    wr_omega
  · have hk1 := hinv_1; rcases hinv_2 with ⟨c1_1, c2_1, hw1_inv⟩
    have htot : (elemWallEdgePairs Q).length =
        (elemWallHorizEdges Q).length + (weVertPrefix Q q1).length := by
      rw [elemWallEdgePairs_eq_append, List.length_append, weVertPrefix_full]
    sep_run
    · dsimp only [q1, Q] at hk1 htot ⊢; wr_omega
    · exact ⟨c1_1, c2_1, hw1_inv⟩
  · simp only [Nat.sub_zero, Int.ofNat_zero, sub_zero]
    have hq1_le : q1 ≤ Q := Nat.sub_le Q 1
    have h1 : (960 * Q + 120) * q1 ≤ (960 * Q + 120) * Q := Nat.mul_le_mul_left _ hq1_le
    have h2 : (960 * (Q : ℤ) + 120) * (q1 : ℤ) ≤ (960 * (Q : ℤ) + 120) * (Q : ℤ) := by exact_mod_cast h1
    have h3 : (960 * (Q : ℤ) + 120) * (Q : ℤ) = 960 * ((Q * Q : ℕ) : ℤ) + 120 * (Q : ℤ) := by
      push_cast; ring
    have h4 : 129 * Q ≤ 140 * (Q * Q) := by wr_nlinarith
    wr_omega
  · exact ⟨s.c1Of, s.c2Of, hinv0⟩


end MinorDecomp
