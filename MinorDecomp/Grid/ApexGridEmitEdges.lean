module

public import MinorDecomp.Grid.ApexGridEmitBranch
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 2c emission procedures for `[KPS, Lemma 5.7]`

This file builds on `MinorDecomp.Grid.ApexGridEmitBranch` to implement and verify `agEmitEdges`,
`agEmitTopApex`, and the Phase 2 emission module `agEmitMod`.
-/

namespace MinorDecomp

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

/-! ### Procedure 2.7: `agEmitEdges` -/

/-- Emit `encList ((explicitGridModel q p c1 c2 tr selRows).edge.map fun e => M.edge.getD e 0)`
into `outAddr[pos ..]` and return `pos'`. -/
wram_def agEmitEdges (clEdges, selRows, p, q, c1, c2, tr, outAddr, pos) {
  pm1 := p - 1
  qm1 := q - 1
  qOff := q * qm1
  totE := 2 * (p * pm1)
  mem[outAddr + pos] := totE
  pos := pos + 1
  i := 0
  parI := 0
  j := 0
  row := 0
  eIdx := 0
  while i < p {
    j := 0
    while j < pm1 {
      if parI == 0 {
        row := mem[selRows + i * p + j + 1]
      } else {
        row := mem[selRows + i * p + (p - 1 - j)]
      }
      if tr == 0 {
        eIdx := qOff + (row - 1) * q + c1
      } else {
        eIdx := c1 * qm1 + (row - 1)
      }
      mem[outAddr + pos] := mem[clEdges + eIdx]
      pos := pos + 1
      j := j + 1
    }
    i := i + 1
    parI := 1 - parI
  }
  i := 0
  parI := 0
  while i < pm1 {
    j := 0
    while j < p {
      if parI == 0 {
        row := mem[selRows + (i + 1) * p + (p - 1 - j)]
        if tr == 0 {
          eIdx := row * qm1 + c2
        } else {
          eIdx := qOff + c2 * q + row
        }
      } else {
        row := mem[selRows + (i + 1) * p + j]
        if tr == 0 {
          eIdx := row * qm1 + (c1 - 1)
        } else {
          eIdx := qOff + (c1 - 1) * q + row
        }
      }
      mem[outAddr + pos] := mem[clEdges + eIdx]
      pos := pos + 1
      j := j + 1
    }
    i := i + 1
    parI := 1 - parI
  }
  return pos
}

def agEmitEdgesSpec (w : ℕ) :
    Spec (MinorModel × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (M, p, q, c1, c2, tr, selRows, outBase, pref) args =>
    let emEdges := ((explicitGridModel q p c1 c2 tr selRows).edge.map fun e => M.edge.getD e 0)
    ⨆ (clEdges : ℕ) (srA : ℕ) (outAddr : ℕ),
    ⌜args = [clEdges, srA, p, q, c1, c2, tr, outAddr, pref.length] ∧
      (tr = 0 ∨ tr = 1) ∧ ValidMarkedRows q p c1 c2 selRows ∧
      M.edge.length = (apexGrid q).m ∧
      pref.length + (encList emEdges).length ≤ outBase.length ∧
      (apexGrid q).m + q * q + 10 < 2 ^ w ∧ outBase.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list clEdges M.edge *
      Assn.list srA selRows *
      Assn.list outAddr (pref ++ outBase.drop pref.length)
  post := fun (M, p, q, c1, c2, tr, selRows, outBase, pref) args res =>
    let emEdges := ((explicitGridModel q p c1 c2 tr selRows).edge.map fun e => M.edge.getD e 0)
    ⨆ (clEdges : ℕ) (srA : ℕ) (outAddr : ℕ),
    ⌜args = [clEdges, srA, p, q, c1, c2, tr, outAddr, pref.length] ∧
      res = pref.length + (encList emEdges).length⌝ *
      Assn.list clEdges M.edge *
      Assn.list srA selRows *
      Assn.list outAddr ((pref ++ encList emEdges) ++ outBase.drop (pref.length + (encList emEdges).length))

def agEmitEdgesCost (p : ℕ) : ℕ := 160 * (p * p) + 80 * p + 120

private lemma ag_horiz_row_pos {q p c1 c2 : ℕ} {R : List ℕ} (hR : ValidMarkedRows q p c1 c2 R)
    {i j : ℕ} (hi : i < p) (hj : j < p - 1) :
    let row' := if i % 2 = 0 then R.getD (i * p + j + 1) 0 else R.getD (i * p + (p - 1 - j)) 0
    1 ≤ row' ∧ row' < q := by
  dsimp only
  split_ifs
  · have hsl1 : i * p + j + 1 < p * p := by
      have := gridVertex_lt hi (by wr_omega : j + 1 < p); unfold gridVertex at this; wr_omega
    have hlt := validMarkedRows_lt hR (show i * p + j < i * p + j + 1 by wr_omega) hsl1
    exact ⟨by wr_omega, validMarkedRows_getD_lt hR hsl1⟩
  · have hsl1 : i * p + (p - 1 - j) < p * p := gridVertex_lt hi (by wr_omega : p - 1 - j < p)
    have hlt := validMarkedRows_lt hR (show i * p + (p - 1 - (j + 1)) < i * p + (p - 1 - j) by wr_omega) hsl1
    exact ⟨by wr_omega, validMarkedRows_getD_lt hR hsl1⟩

private lemma ag_horiz_idx_lt {q p c1 c2 tr : ℕ} {R : List ℕ} (hR : ValidMarkedRows q p c1 c2 R)
    {i j : ℕ} (hi : i < p) (hj : j < p - 1) :
    explicitHorizJoinIdx q p c1 tr R i j < (grid q q).m := by
  have ⟨_, _, _, _, _, _, _⟩ := hR
  have ⟨hr1, hrq⟩ := ag_horiz_row_pos hR hi hj
  unfold explicitHorizJoinIdx; dsimp only
  by_cases hev : i % 2 = 0
  · simp only [hev, ↓reduceIte] at hr1 hrq ⊢
    split_ifs
    · exact (grid_edges_vert (q := q) (r := R.getD (i * p + j + 1) 0 - 1) (c := c1) (by wr_omega) (by wr_omega)).1
    · exact (grid_edges_horiz (q := q) (r := c1) (c := R.getD (i * p + j + 1) 0 - 1) (by wr_omega) (by wr_omega)).1
  · simp only [hev, ↓reduceIte] at hr1 hrq ⊢
    split_ifs
    · exact (grid_edges_vert (q := q) (r := R.getD (i * p + (p - 1 - j)) 0 - 1) (c := c1) (by wr_omega) (by wr_omega)).1
    · exact (grid_edges_horiz (q := q) (r := c1) (c := R.getD (i * p + (p - 1 - j)) 0 - 1) (by wr_omega) (by wr_omega)).1

private lemma ag_vert_idx_lt {q p c1 c2 tr : ℕ} {R : List ℕ} (hR : ValidMarkedRows q p c1 c2 R)
    {i j : ℕ} (hi : i < p - 1) (hj : j < p) :
    explicitVertJoinIdx q p c1 c2 tr R i j < (grid q q).m := by
  have ⟨_, _, _, _, _, _, _⟩ := hR
  have hk := agPos_lt (i := i) hj
  have hslB : (i + 1) * p + (p - 1 - agPos p i j) < p * p := gridVertex_lt (by wr_omega) (by wr_omega)
  have hb := validMarkedRows_getD_lt hR hslB
  unfold explicitVertJoinIdx; dsimp only
  split_ifs
  · exact (grid_edges_horiz (q := q) (r := _) (c := c2) hb (by wr_omega)).1
  · exact (grid_edges_vert (q := q) (r := c2) (c := _) (by wr_omega) hb).1
  · exact (grid_edges_horiz (q := q) (r := _) (c := c1 - 1) hb (by wr_omega)).1
  · exact (grid_edges_vert (q := q) (r := c1 - 1) (c := _) (by wr_omega) hb).1

set_option maxHeartbeats 1200000 in
theorem agEmitEdges_meets {w : ℕ} {prog : Program} {f : ℕ} (hp : prog.procs[f]? = some agEmitEdges) :
    Meets w prog f ((agEmitEdgesSpec w).withCost fun x _ => agEmitEdgesCost x.2.1) := by
  sep_enter ⟨M, p, q, c1, c2, tr, selRows, outBase, pref⟩ with htr hR hmEdgeL hfit hqW houtW hw1
  have ⟨hp1, hpc1, hc12, hc2p, hsrL, _, _⟩ := hR
  have hgm_eq : (grid q q).m = 2 * (q * (q - 1)) := grid_m_eq q
  have hap_m : (apexGrid q).m = (grid q q).m + q * q := apexGrid_m_eq q
  have hqOff_le : q * (q - 1) ≤ (grid q q).m := by wr_omega
  have hp_le_q : p ≤ q := by wr_omega
  have hpp_le_qq : p * p ≤ q * q := Nat.mul_le_mul hp_le_q hp_le_q
  have hpm1_le : p * (p - 1) ≤ p * p := Nat.mul_le_mul_left p (Nat.sub_le p 1)
  have htotE_lt : 2 * (p * (p - 1)) < 2 ^ w := by wr_omega
  let hRow : ℕ → List ℕ := fun i =>
    (List.range (p - 1)).map fun j => M.edge.getD (explicitHorizJoinIdx q p c1 tr selRows i j) 0
  let vRow : ℕ → List ℕ := fun i =>
    (List.range p).map fun j => M.edge.getD (explicitVertJoinIdx q p c1 c2 tr selRows i j) 0
  let hPref : ℕ → ℕ → List ℕ := fun i j =>
    ((List.range i).flatMap hRow) ++ (hRow i).take j
  let vPref : ℕ → ℕ → List ℕ := fun i j =>
    ((List.range i).flatMap vRow) ++ (vRow i).take j
  have hhRow_len : ∀ i, (hRow i).length = p - 1 := fun i => by simp [hRow]
  have hvRow_len : ∀ i, (vRow i).length = p := fun i => by simp [vRow]
  have hhFlat_len : ∀ i, ((List.range i).flatMap hRow).length = i * (p - 1) := fun i => by
    induction i with
    | zero => simp
    | succ k ih => rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton, ih, hhRow_len]; ring
  have hvFlat_len : ∀ i, ((List.range i).flatMap vRow).length = i * p := fun i => by
    induction i with
    | zero => simp
    | succ k ih => rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton, ih, hvRow_len]; ring
  have hem_eq : ((explicitGridModel q p c1 c2 tr selRows).edge.map fun e => M.edge.getD e 0) =
      (List.range p).flatMap hRow ++ (List.range (p - 1)).flatMap vRow := by
    unfold explicitGridModel
    simp only [List.map_append, List.map_flatMap, List.map_map, Function.comp_def, hRow, vRow]
  have hem_len : ((explicitGridModel q p c1 c2 tr selRows).edge.map fun e => M.edge.getD e 0).length =
      2 * (p * (p - 1)) := by
    rw [hem_eq, List.length_append, hhFlat_len, hvFlat_len]; ring
  have hfit_tot : pref.length + 1 + 2 * (p * (p - 1)) ≤ outBase.length := by
    rw [encList, List.length_cons, hem_len] at hfit; wr_omega
  have hout_len0 : (pref ++ outBase.drop pref.length).length = outBase.length := by
    rw [List.length_append, List.length_drop]; wr_omega
  sep_step; sep_step; sep_step; sep_step -- pm1, qm1, qOff, totE
  sep_step -- mem[outAddr + pos] := totE
  sep_apply (congrArg (Assn.list outAddr) (ag_list_set_at_prefix_end (base := outBase) (pref := pref) (val := 2 * (p * (p - 1))) (by wr_omega)))
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step -- pos, i, parI, j, row, eIdx
  wr_set pref1 := pref ++ [2 * (p * (p - 1))]
  have hpref1_len : pref1.length = pref.length + 1 := by simp [pref1]
  have hentry1 : pref1 ++ outBase.drop (pref.length + 1) =
      (pref1 ++ (List.range 0).flatMap hRow) ++ outBase.drop (pref1 ++ (List.range 0).flatMap hRow).length := by
    simp [hpref1_len]
  sep_apply (congrArg (Assn.list outAddr) hentry1)
  -- Loop 1: horizontal edges (`i = 0 .. p - 1`)
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ) =>
      let i := st.1; let j_ := st.2.1; let row_ := st.2.2.1; let e_ := st.2.2.2
      ⟨[clEdges, srA, p, q, c1, c2, tr, outAddr, (pref1 ++ (List.range i).flatMap hRow).length,
        p - 1, q - 1, q * (q - 1), 2 * (p * (p - 1)), i, i % 2, j_, row_, e_],
       i ≤ p,
       (70 * (p - 1) + 30) * (p - i) + (75 * p + 30) * (p - 1) + 45,
       [Assn.list clEdges M.edge,
        Assn.list srA selRows,
        Assn.list outAddr ((pref1 ++ (List.range i).flatMap hRow) ++
          outBase.drop (pref1 ++ (List.range i).flatMap hRow).length)]⟩)
    (fun st => p - st.1)
    from (0, 0, 0, 0)
    with ⟨i, j_, row_, e_⟩
  · have hi_lt : i < p := by wr_omega
    sep_step -- j := 0
    have hentry1i : (pref1 ++ (List.range i).flatMap hRow) ++ outBase.drop (pref1 ++ (List.range i).flatMap hRow).length =
        (pref1 ++ hPref i 0) ++ outBase.drop (pref1 ++ hPref i 0).length := by simp [hPref]
    sep_apply (congrArg (Assn.list outAddr) hentry1i)
    sep_while
      (fun (ist : ℕ × ℕ × ℕ) =>
        let j := ist.1; let row_i := ist.2.1; let e_i := ist.2.2
        ⟨[clEdges, srA, p, q, c1, c2, tr, outAddr, (pref1 ++ hPref i j).length,
          p - 1, q - 1, q * (q - 1), 2 * (p * (p - 1)), i, i % 2, j, row_i, e_i],
         j ≤ p - 1,
         70 * (p - 1 - j) + (70 * (p - 1) + 30) * (p - (i + 1)) + (75 * p + 30) * (p - 1) + 60,
         [Assn.list clEdges M.edge,
          Assn.list srA selRows,
          Assn.list outAddr ((pref1 ++ hPref i j) ++ outBase.drop (pref1 ++ hPref i j).length)]⟩)
      (fun ist => p - 1 - ist.1)
      from (0, row_, e_)
      with ⟨j, row_i, e_i⟩
    · have hj_lt : j < p - 1 := by wr_omega
      have ⟨hr1, hrq⟩ := ag_horiz_row_pos hR hi_lt hj_lt
      have hidx_lt := ag_horiz_idx_lt (tr := tr) hR hi_lt hj_lt
      have hpref_len_j : (pref1 ++ hPref i j).length = pref.length + 1 + i * (p - 1) + j := by
        rw [List.length_append, hpref1_len]; dsimp only [hPref]
        rw [List.length_append, hhFlat_len, List.length_take_of_le (by rw [hhRow_len]; wr_omega)]; wr_omega
      have hfit_j : (pref1 ++ hPref i j).length < outBase.length := by
        have hmul := Nat.mul_le_mul_right (p - 1) hi_lt; rw [Nat.succ_mul] at hmul; wr_omega
      have hnext_pref : (pref1 ++ hPref i j) ++ [M.edge.getD (explicitHorizJoinIdx q p c1 tr selRows i j) 0] =
          pref1 ++ hPref i (j + 1) := by
        have htake : (hRow i).take (j + 1) = (hRow i).take j ++ [M.edge.getD (explicitHorizJoinIdx q p c1 tr selRows i j) 0] := by
          rw [List.take_succ_eq_append_getElem (by rw [hhRow_len]; exact hj_lt)]; simp [hRow]
        dsimp only [hPref]; rw [htake]; simp only [List.append_assoc]
      have hnext_len : (pref1 ++ hPref i j).length + 1 = (pref1 ++ hPref i (j + 1)).length := by
        rw [← hnext_pref]; simp only [List.length_append, List.length_singleton]
      have hout_l : ((pref1 ++ hPref i j) ++ outBase.drop (pref1 ++ hPref i j).length).length = outBase.length := by
        rw [List.length_append, List.length_drop]; wr_omega
      have hme_get : M.edge[explicitHorizJoinIdx q p c1 tr selRows i j]'(by wr_omega) =
          M.edge.getD (explicitHorizJoinIdx q p c1 tr selRows i j) 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
      have hout_set_j : ((pref1 ++ hPref i j) ++ outBase.drop (pref1 ++ hPref i j).length).set
          (pref1 ++ hPref i j).length (M.edge[explicitHorizJoinIdx q p c1 tr selRows i j]'(by wr_omega)) =
          (pref1 ++ hPref i (j + 1)) ++ outBase.drop (pref1 ++ hPref i (j + 1)).length := by
        rw [ag_list_set_at_prefix_end hfit_j, hme_get, hnext_pref, hnext_len]
      have hmul_ip : i * p ≤ i * p + j := Nat.le_add_right _ _
      sep_step -- if parI == 0
      · have hev : i % 2 = 0 := by wr_omega
        have hsl : i * p + j + 1 < p * p := by
          have := gridVertex_lt hi_lt (by wr_omega : j + 1 < p); unfold gridVertex at this; wr_omega
        wr_set r0 := selRows.getD (i * p + j + 1) 0
        have hr0_1 : 1 ≤ r0 := by simpa [hev, r0] using hr1
        have hr0_q : r0 < q := by simpa [hev, r0] using hrq
        have hr0_get : selRows[i * p + j + 1]'(by wr_omega) = r0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
        sep_step -- row
        have hr_v : row = r0 := by rw [hrow, hr0_get]
        clear hrow; subst row
        sep_step -- if tr == 0
        · have htr0 : tr = 0 := by wr_omega
          have he_eq : q * (q - 1) + (r0 - 1) * q + c1 = explicitHorizJoinIdx q p c1 tr selRows i j := by
            simp [explicitHorizJoinIdx, gridVertIdx, hev, htr0, r0]
          have hmul_q : (r0 - 1) * q < q * (q - 1) := by
            have := Nat.mul_le_mul_right q (show r0 - 1 + 1 ≤ q - 1 by wr_omega); rw [Nat.succ_mul] at this
            have hc : (q - 1) * q = q * (q - 1) := Nat.mul_comm _ _; wr_omega
          sep_step -- eIdx
          have he_v : eIdx = explicitHorizJoinIdx q p c1 tr selRows i j := by rw [heIdx, he_eq]
          clear heIdx; subst eIdx
          sep_step -- store
          sep_apply (congrArg (Assn.list outAddr) hout_set_j)
          sep_run
        · have htr1 : tr = 1 := by wr_omega
          have he_eq : c1 * (q - 1) + (r0 - 1) = explicitHorizJoinIdx q p c1 tr selRows i j := by
            simp [explicitHorizJoinIdx, gridHorizIdx, hev, htr1, r0]
          have hmul_c1 : c1 * (q - 1) < q * (q - 1) := by
            have := Nat.mul_le_mul_right (q - 1) (show c1 + 1 ≤ q by wr_omega); rw [Nat.succ_mul] at this; wr_omega
          sep_step
          have he_v : eIdx = explicitHorizJoinIdx q p c1 tr selRows i j := by rw [heIdx, he_eq]
          clear heIdx; subst eIdx
          sep_step
          sep_apply (congrArg (Assn.list outAddr) hout_set_j)
          sep_run
      · have hnev : ¬ i % 2 = 0 := by wr_omega
        have hsl : i * p + (p - 1 - j) < p * p := gridVertex_lt hi_lt (by wr_omega)
        wr_set r0 := selRows.getD (i * p + (p - 1 - j)) 0
        have hr0_1 : 1 ≤ r0 := by simpa [hnev, r0] using hr1
        have hr0_q : r0 < q := by simpa [hnev, r0] using hrq
        have hr0_get : selRows[i * p + (p - 1 - j)]'(by wr_omega) = r0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
        sep_step
        have hr_v : row = r0 := by rw [hrow, hr0_get]
        clear hrow; subst row
        sep_step
        · have htr0 : tr = 0 := by wr_omega
          have he_eq : q * (q - 1) + (r0 - 1) * q + c1 = explicitHorizJoinIdx q p c1 tr selRows i j := by
            simp [explicitHorizJoinIdx, gridVertIdx, hnev, htr0, r0]
          have hmul_q : (r0 - 1) * q < q * (q - 1) := by
            have := Nat.mul_le_mul_right q (show r0 - 1 + 1 ≤ q - 1 by wr_omega); rw [Nat.succ_mul] at this
            have hc : (q - 1) * q = q * (q - 1) := Nat.mul_comm _ _; wr_omega
          sep_step
          have he_v : eIdx = explicitHorizJoinIdx q p c1 tr selRows i j := by rw [heIdx, he_eq]
          clear heIdx; subst eIdx
          sep_step
          sep_apply (congrArg (Assn.list outAddr) hout_set_j)
          sep_run
        · have htr1 : tr = 1 := by wr_omega
          have he_eq : c1 * (q - 1) + (r0 - 1) = explicitHorizJoinIdx q p c1 tr selRows i j := by
            simp [explicitHorizJoinIdx, gridHorizIdx, hnev, htr1, r0]
          have hmul_c1 : c1 * (q - 1) < q * (q - 1) := by
            have := Nat.mul_le_mul_right (q - 1) (show c1 + 1 ≤ q by wr_omega); rw [Nat.succ_mul] at this; wr_omega
          sep_step
          have he_v : eIdx = explicitHorizJoinIdx q p c1 tr selRows i j := by rw [heIdx, he_eq]
          clear heIdx; subst eIdx
          sep_step
          sep_apply (congrArg (Assn.list outAddr) hout_set_j)
          sep_run
    · -- Exit inner horizontal loop (`j = p - 1`)
      have hj_eq : j = p - 1 := by wr_omega
      subst j
      have hrow_done : hPref i (p - 1) = (List.range (i + 1)).flatMap hRow := by
        dsimp only [hPref]; rw [List.take_of_length_le (le_of_eq (hhRow_len i)),
          List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hout_done : (pref1 ++ hPref i (p - 1)) ++ outBase.drop (pref1 ++ hPref i (p - 1)).length =
          (pref1 ++ (List.range (i + 1)).flatMap hRow) ++ outBase.drop (pref1 ++ (List.range (i + 1)).flatMap hRow).length := by
        rw [hrow_done]
      have hpos_done : (pref1 ++ hPref i (p - 1)).length = (pref1 ++ (List.range (i + 1)).flatMap hRow).length := by
        rw [hrow_done]
      have hpar_flip : 1 - i % 2 = (i + 1) % 2 := by wr_omega
      sep_apply (congrArg (Assn.list outAddr) hout_done)
      sep_run
    · simp [hPref]
  · -- Exit outer horizontal loop (`i = p`); start Loop 2 (vertical edges, `i = 0 .. p - 2`)
    have hi_eq : i = p := by wr_omega
    subst i
    wr_set pref2 := pref1 ++ (List.range p).flatMap hRow
    have hpref2_len : pref2.length = pref.length + 1 + p * (p - 1) := by
      simp [pref2, hpref1_len, hhFlat_len]
    sep_step; sep_step -- i := 0, parI := 0
    have hentry2 : pref2 ++ outBase.drop pref2.length =
        (pref2 ++ (List.range 0).flatMap vRow) ++ outBase.drop (pref2 ++ (List.range 0).flatMap vRow).length := by
      simp
    sep_apply (congrArg (Assn.list outAddr) hentry2)
    sep_while
      (fun (st : ℕ × ℕ × ℕ × ℕ) =>
        let i := st.1; let j_ := st.2.1; let row_ := st.2.2.1; let e_ := st.2.2.2
        ⟨[clEdges, srA, p, q, c1, c2, tr, outAddr, (pref2 ++ (List.range i).flatMap vRow).length,
          p - 1, q - 1, q * (q - 1), 2 * (p * (p - 1)), i, i % 2, j_, row_, e_],
         i ≤ p - 1,
         (75 * p + 30) * (p - 1 - i) + 25,
         [Assn.list clEdges M.edge,
          Assn.list srA selRows,
          Assn.list outAddr ((pref2 ++ (List.range i).flatMap vRow) ++
            outBase.drop (pref2 ++ (List.range i).flatMap vRow).length)]⟩)
      (fun st => p - 1 - st.1)
      from (0, j_, row_, e_)
      with ⟨i, j2_, row2_, e2_⟩
    · have hi_lt : i < p - 1 := by wr_omega
      sep_step -- j := 0
      have hentry2i : (pref2 ++ (List.range i).flatMap vRow) ++ outBase.drop (pref2 ++ (List.range i).flatMap vRow).length =
          (pref2 ++ vPref i 0) ++ outBase.drop (pref2 ++ vPref i 0).length := by simp [vPref]
      sep_apply (congrArg (Assn.list outAddr) hentry2i)
      sep_while
        (fun (ist : ℕ × ℕ × ℕ) =>
          let j := ist.1; let row_i := ist.2.1; let e_i := ist.2.2
          ⟨[clEdges, srA, p, q, c1, c2, tr, outAddr, (pref2 ++ vPref i j).length,
            p - 1, q - 1, q * (q - 1), 2 * (p * (p - 1)), i, i % 2, j, row_i, e_i],
           j ≤ p,
           75 * (p - j) + (75 * p + 30) * (p - 1 - (i + 1)) + 40,
           [Assn.list clEdges M.edge,
            Assn.list srA selRows,
            Assn.list outAddr ((pref2 ++ vPref i j) ++ outBase.drop (pref2 ++ vPref i j).length)]⟩)
        (fun ist => p - ist.1)
        from (0, row2_, e2_)
        with ⟨j, row_i, e_i⟩
      · have hj_lt : j < p := by wr_omega
        have hidx_lt := ag_vert_idx_lt (tr := tr) hR hi_lt hj_lt
        have hpref_len_j : (pref2 ++ vPref i j).length = pref.length + 1 + p * (p - 1) + i * p + j := by
          rw [List.length_append, hpref2_len]; dsimp only [vPref]
          rw [List.length_append, hvFlat_len, List.length_take_of_le (by rw [hvRow_len]; wr_omega)]; wr_omega
        have hfit_j : (pref2 ++ vPref i j).length < outBase.length := by
          have hmul := Nat.mul_le_mul_right p hi_lt; rw [Nat.succ_mul] at hmul
          have hc : (p - 1) * p = p * (p - 1) := Nat.mul_comm _ _; wr_omega
        have hnext_pref : (pref2 ++ vPref i j) ++ [M.edge.getD (explicitVertJoinIdx q p c1 c2 tr selRows i j) 0] =
            pref2 ++ vPref i (j + 1) := by
          have htake : (vRow i).take (j + 1) = (vRow i).take j ++ [M.edge.getD (explicitVertJoinIdx q p c1 c2 tr selRows i j) 0] := by
            rw [List.take_succ_eq_append_getElem (by rw [hvRow_len]; exact hj_lt)]; simp [vRow]
          dsimp only [vPref]; rw [htake]; simp only [List.append_assoc]
        have hnext_len : (pref2 ++ vPref i j).length + 1 = (pref2 ++ vPref i (j + 1)).length := by
          rw [← hnext_pref]; simp only [List.length_append, List.length_singleton]
        have hout_l : ((pref2 ++ vPref i j) ++ outBase.drop (pref2 ++ vPref i j).length).length = outBase.length := by
          rw [List.length_append, List.length_drop]; wr_omega
        have hme_get : M.edge[explicitVertJoinIdx q p c1 c2 tr selRows i j]'(by wr_omega) =
            M.edge.getD (explicitVertJoinIdx q p c1 c2 tr selRows i j) 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
        have hout_set_j : ((pref2 ++ vPref i j) ++ outBase.drop (pref2 ++ vPref i j).length).set
            (pref2 ++ vPref i j).length (M.edge[explicitVertJoinIdx q p c1 c2 tr selRows i j]'(by wr_omega)) =
            (pref2 ++ vPref i (j + 1)) ++ outBase.drop (pref2 ++ vPref i (j + 1)).length := by
          rw [ag_list_set_at_prefix_end hfit_j, hme_get, hnext_pref, hnext_len]
        have hmul_i1 : (i + 1) * p ≤ p * p := Nat.mul_le_mul_right p (by wr_omega)
        sep_step -- if parI == 0
        · have hev : i % 2 = 0 := by wr_omega
          have hslB : (i + 1) * p + (p - 1 - j) < p * p := gridVertex_lt (by wr_omega) (by wr_omega)
          wr_set b0 := selRows.getD ((i + 1) * p + (p - 1 - j)) 0
          have hb0_lt : b0 < q := validMarkedRows_getD_lt hR hslB
          have hb0_get : selRows[(i + 1) * p + (p - 1 - j)]'(by wr_omega) = b0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
          sep_step -- seq_assoc
          sep_step -- row
          have hr_v : row = b0 := by rw [hrow, hb0_get]
          clear hrow; subst row
          sep_step -- if tr == 0
          · have htr0 : tr = 0 := by wr_omega
            have he_eq : b0 * (q - 1) + c2 = explicitVertJoinIdx q p c1 c2 tr selRows i j := by
              simp [explicitVertJoinIdx, agPos, gridHorizIdx, hev, htr0, b0]
            have hmul_b : b0 * (q - 1) < q * (q - 1) := by
              have := Nat.mul_le_mul_right (q - 1) hb0_lt; rw [Nat.succ_mul] at this; wr_omega
            sep_step
            have he_v : eIdx = explicitVertJoinIdx q p c1 c2 tr selRows i j := by rw [heIdx, he_eq]
            clear heIdx; subst eIdx
            sep_step
            sep_apply (congrArg (Assn.list outAddr) hout_set_j)
            sep_run
          · have htr1 : tr = 1 := by wr_omega
            have he_eq : q * (q - 1) + c2 * q + b0 = explicitVertJoinIdx q p c1 c2 tr selRows i j := by
              simp [explicitVertJoinIdx, agPos, gridVertIdx, hev, htr1, b0]
            have hmul_c2 : c2 * q < q * (q - 1) := by
              have := Nat.mul_le_mul_right q (show c2 + 1 ≤ q - 1 by wr_omega); rw [Nat.succ_mul] at this
              have hc : (q - 1) * q = q * (q - 1) := Nat.mul_comm _ _; wr_omega
            sep_step
            have he_v : eIdx = explicitVertJoinIdx q p c1 c2 tr selRows i j := by rw [heIdx, he_eq]
            clear heIdx; subst eIdx
            sep_step
            sep_apply (congrArg (Assn.list outAddr) hout_set_j)
            sep_run
        · have hnev : ¬ i % 2 = 0 := by wr_omega
          have hslB : (i + 1) * p + j < p * p := gridVertex_lt (by wr_omega) hj_lt
          wr_set b0 := selRows.getD ((i + 1) * p + j) 0
          have hb0_lt : b0 < q := validMarkedRows_getD_lt hR hslB
          have hb0_get : selRows[(i + 1) * p + j]'(by wr_omega) = b0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
          have hpos_id : p - 1 - (p - 1 - j) = j := by wr_omega
          sep_step -- seq_assoc
          sep_step -- row
          have hr_v : row = b0 := by rw [hrow, hb0_get]
          clear hrow; subst row
          sep_step -- if tr == 0
          · have htr0 : tr = 0 := by wr_omega
            have he_eq : b0 * (q - 1) + (c1 - 1) = explicitVertJoinIdx q p c1 c2 tr selRows i j := by
              simp [explicitVertJoinIdx, agPos, gridHorizIdx, hnev, htr0, hpos_id, b0]
            have hmul_b : b0 * (q - 1) < q * (q - 1) := by
              have := Nat.mul_le_mul_right (q - 1) hb0_lt; rw [Nat.succ_mul] at this; wr_omega
            sep_step
            have he_v : eIdx = explicitVertJoinIdx q p c1 c2 tr selRows i j := by rw [heIdx, he_eq]
            clear heIdx; subst eIdx
            sep_step
            sep_apply (congrArg (Assn.list outAddr) hout_set_j)
            sep_run
          · have htr1 : tr = 1 := by wr_omega
            have he_eq : q * (q - 1) + (c1 - 1) * q + b0 = explicitVertJoinIdx q p c1 c2 tr selRows i j := by
              simp [explicitVertJoinIdx, agPos, gridVertIdx, hnev, htr1, hpos_id, b0]
            have hmul_c1 : (c1 - 1) * q < q * (q - 1) := by
              have := Nat.mul_le_mul_right q (show c1 - 1 + 1 ≤ q - 1 by wr_omega); rw [Nat.succ_mul] at this
              have hc : (q - 1) * q = q * (q - 1) := Nat.mul_comm _ _; wr_omega
            sep_step
            have he_v : eIdx = explicitVertJoinIdx q p c1 c2 tr selRows i j := by rw [heIdx, he_eq]
            clear heIdx; subst eIdx
            sep_step
            sep_apply (congrArg (Assn.list outAddr) hout_set_j)
            sep_run
      · have hj_eq : j = p := by wr_omega
        subst j
        have hrow_done : vPref i p = (List.range (i + 1)).flatMap vRow := by
          dsimp only [vPref]; rw [List.take_of_length_le (le_of_eq (hvRow_len i)),
            List.range_succ, List.flatMap_append, List.flatMap_singleton]
        have hout_done : (pref2 ++ vPref i p) ++ outBase.drop (pref2 ++ vPref i p).length =
            (pref2 ++ (List.range (i + 1)).flatMap vRow) ++ outBase.drop (pref2 ++ (List.range (i + 1)).flatMap vRow).length := by
          rw [hrow_done]
        have hpos_done : (pref2 ++ vPref i p).length = (pref2 ++ (List.range (i + 1)).flatMap vRow).length := by
          rw [hrow_done]
        have hpar_flip : 1 - i % 2 = (i + 1) % 2 := by wr_omega
        sep_apply (congrArg (Assn.list outAddr) hout_done)
        sep_run
      · simp [vPref]
    · have hi_eq : i = p - 1 := by wr_omega
      subst i
      have hfin_eq : pref2 ++ (List.range (p - 1)).flatMap vRow =
          pref ++ encList ((explicitGridModel q p c1 c2 tr selRows).edge.map fun e => M.edge.getD e 0) := by
        dsimp only [pref2, pref1]; rw [encList, hem_len, hem_eq]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hfin_out : (pref2 ++ (List.range (p - 1)).flatMap vRow) ++
          outBase.drop (pref2 ++ (List.range (p - 1)).flatMap vRow).length =
          (pref ++ encList ((explicitGridModel q p c1 c2 tr selRows).edge.map fun e => M.edge.getD e 0)) ++
          outBase.drop (pref.length + (encList ((explicitGridModel q p c1 c2 tr selRows).edge.map fun e => M.edge.getD e 0)).length) := by
        rw [hfin_eq, List.length_append]
      have hpos_fin : (pref2 ++ (List.range (p - 1)).flatMap vRow).length =
          pref.length + (encList ((explicitGridModel q p c1 c2 tr selRows).edge.map fun e => M.edge.getD e 0)).length := by
        rw [hfin_eq, List.length_append]
      sep_apply (congrArg (Assn.list outAddr) hfin_out)
      sep_step -- return pos
  · unfold agEmitEdgesCost
    have h1 : (p - 1 : ℕ) ≤ p := Nat.sub_le p 1
    have h2 : p * (p - 1) ≤ p * p := Nat.mul_le_mul_left p h1
    push_cast
    have h3 : (p * (p - 1) : ℤ) ≤ (p * p : ℤ) := by exact_mod_cast h2
    have h4 : ((p - 1 : ℕ) : ℤ) ≤ (p : ℤ) := by exact_mod_cast h1
    wr_nlinarith


end

end MinorDecomp
