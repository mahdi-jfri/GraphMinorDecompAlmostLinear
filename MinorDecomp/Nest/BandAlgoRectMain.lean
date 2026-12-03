module

public import MinorDecomp.Nest.BandAlgoRectProcs
public import MinorDecomp.Wall.Lemma131PeelAlgo
import WordRAM.Sep.Tactic

/-!
# Self-Contained Deterministic Word-RAM Module for Cell Refinement and Rectangle Cut (P2)

This file completes Piece 2 of the word-RAM program of Lemma 10.7 (`lem:band-step`):

1. `rectLookupChord` / `rectLookupChord_meets`: `O(1)` 10-word-per-cell chord lookup.
2. `rectTraceRail` / `rectTraceRail_meets`: `O(|P|)` Word-RAM implementation of `tracePathDet`.
3. `rectWalkRimArc` / `rectWalkRimArc_meets`: `O(start + len)` boundary cycle-arc walker.
4. `rectUnpackPeelTables` / `rectUnpackPeelTables_meets`: `O(F)` conversion from `tab cap`
   tables to peel tables `(mapT0Table, mapT1Table, mapT2Table, nodeMapLabTable)`.
5. `rectRelabelLab` / `rectRelabelLab_meets`: `O(F')` relabeling matching `relabelNodeMap`.
6. `bandRectCutMain` / `bandRectCutMain_meets`: carves the boundary cycle (`pcCorners` +
   `pcRimFold`), assembles `Γ_rect = rectBoundaryCycleDet`, seeds `f_side = rectInteriorSeedDet`,
   unpacks tables, peels via `Wall.peelMapSide`, and relabels back to `rectPeelMapDet`, in linear
   time and space.
7. `bandRectMod : Module String`: self-contained deterministic module with entries
   `"bandRefineCells"`, `"bandTraceRail"`, and `"bandCutRect"`.
-/

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wall

/-! ## 1. Constant-Time Chord Lookup and Linear-Time Path Tracer (`rectTraceRail`) -/

@[expose] public section

/-- Flat 10-word chord lookup entry for one non-vortex cell:
`[np, p0, p1, p2, ch01, ch10, ch12, ch21, ch20, ch02]`. -/
def chordLookup10 (tbl : List ℕ) (cell u v : ℕ) : ℕ :=
  let base := 10 * cell
  let p0 := tbl.getD (base + 1) 0
  let p1 := tbl.getD (base + 2) 0
  let p2 := tbl.getD (base + 3) 0
  if u = p0 ∧ v = p1 then tbl.getD (base + 4) 0
  else if u = p1 ∧ v = p0 then tbl.getD (base + 5) 0
  else if u = p1 ∧ v = p2 then tbl.getD (base + 6) 0
  else if u = p2 ∧ v = p1 then tbl.getD (base + 7) 0
  else if u = p2 ∧ v = p0 then tbl.getD (base + 8) 0
  else tbl.getD (base + 9) 0

/-- Constant-time chord lookup matching `chordLookup10`. -/
wram_def rectLookupChord (pChords, cell, u, v) {
  base := 10 * cell
  p0 := mem[pChords + base + 1]
  p1 := mem[pChords + base + 2]
  p2 := mem[pChords + base + 3]
  if u == p0 {
    if v == p1 {
      ch := mem[pChords + base + 4]
      return ch
    }
  }
  if u == p1 {
    if v == p0 {
      ch := mem[pChords + base + 5]
      return ch
    }
  }
  if u == p1 {
    if v == p2 {
      ch := mem[pChords + base + 6]
      return ch
    }
  }
  if u == p2 {
    if v == p1 {
      ch := mem[pChords + base + 7]
      return ch
    }
  }
  if u == p2 {
    if v == p0 {
      ch := mem[pChords + base + 8]
      return ch
    }
  }
  ch := mem[pChords + base + 9]
  return ch
}

/-- Specification of `rectLookupChord`. -/
def rectLookupChordSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (tbl, cell, u, v) args =>
    ⨆ pChords : ℕ,
      ⌜args = [pChords, cell, u, v] ∧ 10 * cell + 10 ≤ tbl.length ∧
        pChords + tbl.length < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      Assn.list pChords tbl
  post := fun (tbl, cell, u, v) args ret =>
    ⨆ pChords : ℕ,
      ⌜args = [pChords, cell, u, v] ∧ ret = chordLookup10 tbl cell u v⌝ *
      Assn.list pChords tbl

/-- Single-pass linear-time Word-RAM path tracer: computes `tracePathDet P isNode edgeCell
(chordLookup10 chordTab)` in `O(|P.verts|)` time. -/
wram_def rectTraceRail (lookupChord : ℕ)
    (pVerts, nVerts, pEdges, pIsNode, pEdgeCell, pChords, pOutPhi, pOutNds) {
  cnt := 0
  prevIdx := 0
  for idx in 0 .. nVerts {
    v := mem[pVerts + idx]
    flag := mem[pIsNode + v]
    if flag == 0 {
      nop := 0
    } else {
      mem[pOutNds + cnt] := v
      if cnt == 0 {
        nop := 0
      } else {
        u := mem[pVerts + prevIdx]
        e := mem[pEdges + prevIdx]
        c := mem[pEdgeCell + e]
        ch := lookupChord(pChords, c, u, v)
        mem[pOutPhi + cnt - 1] := ch
      }
      prevIdx := idx
      cnt := cnt + 1
    }
  }
  return cnt
}

/-- Input for `rectTraceRail`. -/
structure RectTraceRailInput where
  P : Path
  isNodeTab : List ℕ
  edgeCellTab : List ℕ
  chordTab : List ℕ

/-- Cost of `rectTraceRail`: strictly linear `O(|P.verts|)`. -/
def rectTraceRailCost (nVerts : ℕ) : ℕ := 240 * nVerts + 40

/-- Specification of `rectTraceRail`. -/
def rectTraceRailSpec (w : ℕ) : Spec RectTraceRailInput where
  pre := fun x args =>
    ⨆ (pVerts : ℕ) (pEdges : ℕ) (pIsNode : ℕ) (pEdgeCell : ℕ) (pChords : ℕ)
      (pOutPhi : ℕ) (pOutNds : ℕ),
      ⌜args = [pVerts, x.P.verts.length, pEdges, pIsNode, pEdgeCell, pChords, pOutPhi, pOutNds] ∧
        x.P.edges.length + 1 = x.P.verts.length ∧
        (∀ v ∈ x.P.verts, v < x.isNodeTab.length) ∧
        (∀ e ∈ x.P.edges, e < x.edgeCellTab.length ∧
          10 * x.edgeCellTab.getD e 0 + 10 ≤ x.chordTab.length) ∧
        pVerts + x.P.verts.length < 2 ^ w ∧ pEdges + x.P.edges.length < 2 ^ w ∧
        pIsNode + x.isNodeTab.length < 2 ^ w ∧ pEdgeCell + x.edgeCellTab.length < 2 ^ w ∧
        pChords + x.chordTab.length < 2 ^ w ∧
        pOutPhi + x.P.verts.length < 2 ^ w ∧ pOutNds + x.P.verts.length < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      Assn.list pVerts x.P.verts * Assn.list pEdges x.P.edges *
      Assn.list pIsNode x.isNodeTab * Assn.list pEdgeCell x.edgeCellTab *
      Assn.list pChords x.chordTab *
      Assn.free pOutPhi x.P.verts.length * Assn.free pOutNds x.P.verts.length
  post := fun x args ret =>
    let res := tracePathDet x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
      (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)
    let Φ := res.1
    let nds := res.2
    ⨆ (pVerts : ℕ) (pEdges : ℕ) (pIsNode : ℕ) (pEdgeCell : ℕ) (pChords : ℕ)
      (pOutPhi : ℕ) (pOutNds : ℕ),
      ⌜args = [pVerts, x.P.verts.length, pEdges, pIsNode, pEdgeCell, pChords, pOutPhi, pOutNds] ∧
        ret = nds.length ∧ nds.length ≤ x.P.verts.length ∧ Φ.length ≤ x.P.verts.length⌝ *
      Assn.list pVerts x.P.verts * Assn.list pEdges x.P.edges *
      Assn.list pIsNode x.isNodeTab * Assn.list pEdgeCell x.edgeCellTab *
      Assn.list pChords x.chordTab *
      Assn.list pOutPhi Φ * Assn.free (pOutPhi + Φ.length) (x.P.verts.length - Φ.length) *
      Assn.list pOutNds nds * Assn.free (pOutNds + nds.length) (x.P.verts.length - nds.length)

end

set_option maxHeartbeats 400000 in
public theorem rectLookupChord_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some rectLookupChord) :
    Meets w p fn ((rectLookupChordSpec w).withCost fun _ _ => 100) := by
  sep_enter ⟨tbl, cell, u, v⟩ with hlen hpCh hw10
  have hget : ∀ k (hk : k < 10), tbl.getD (10 * cell + k) 0 = tbl[10 * cell + k]'(by wr_omega) :=
    fun k hk => List.getD_eq_getElem tbl 0 (by wr_omega)
  sep_run
  all_goals first
    | wr_omega
    | (unfold chordLookup10
       simp only [hget 1 (by wr_omega), hget 2 (by wr_omega), hget 3 (by wr_omega), hget 4 (by wr_omega),
         hget 5 (by wr_omega), hget 6 (by wr_omega), hget 7 (by wr_omega), hget 8 (by wr_omega), hget 9 (by wr_omega)]
       split_ifs <;> simp_all)

set_option maxHeartbeats 800000 in
public theorem rectTraceRail_meets {w : ℕ} {p : Program} {fn lookupChord : ℕ}
    (hp : p.procs[fn]? = some (rectTraceRail lookupChord))
    (hlookup : Meets w p lookupChord ((rectLookupChordSpec w).withCost fun _ _ => 100)) :
    Meets w p fn ((rectTraceRailSpec w).withCost fun x _ => rectTraceRailCost x.P.verts.length) := by
  sep_enter x with hlen hv_lt he_lt hpV hpE hpN hpEC hpCh hpPhi hpNds hw10
  let isNode : ℕ → Bool := fun v => decide (x.isNodeTab.getD v 0 ≠ 0)
  let edgeCell : ℕ → ℕ := fun e => x.edgeCellTab.getD e 0
  let chordOf : ℕ → ℕ → ℕ → ℕ := chordLookup10 x.chordTab
  let idxsPref (k : ℕ) : List ℕ :=
    (List.range k).filter fun idx => isNode (x.P.verts.getD idx 0)
  let ndsPref (k : ℕ) : List ℕ := (idxsPref k).map fun idx => x.P.verts.getD idx 0
  let phiPref (k : ℕ) : List ℕ :=
    (List.range ((idxsPref k).length - 1)).map fun j =>
      let a := (idxsPref k).getD j 0
      let b := (idxsPref k).getD (j + 1) 0
      chordOf (edgeCell (x.P.edges.getD a 0)) (x.P.verts.getD a 0) (x.P.verts.getD b 0)
  have hlen_le : ∀ k ≤ x.P.verts.length, (idxsPref k).length ≤ k := fun k _ => by
    dsimp only [idxsPref]; exact le_trans (List.length_filter_le _ _) (by simp)
  sep_step; sep_step
  have hphi0 : Assn.free pOutPhi x.P.verts.length =
      Assn.list pOutPhi (phiPref 0) * Assn.free (pOutPhi + (phiPref 0).length) (x.P.verts.length - (phiPref 0).length) := by
    simp [phiPref, idxsPref]
  have hnds0 : Assn.free pOutNds x.P.verts.length =
      Assn.list pOutNds (ndsPref 0) * Assn.free (pOutNds + (ndsPref 0).length) (x.P.verts.length - (ndsPref 0).length) := by
    simp [ndsPref, idxsPref]
  sep_apply hphi0; sep_apply hnds0
  sep_for (fun idx (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let ip := idxsPref idx
    let np := ndsPref idx
    let pp := phiPref idx
    let prev := if h : 0 < ip.length then ip[ip.length - 1]'(by wr_omega) else 0
    ⟨[pVerts, x.P.verts.length, pEdges, pIsNode, pEdgeCell, pChords, pOutPhi, pOutNds,
      ip.length, prev, idx,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2],
     idx ≤ x.P.verts.length ∧ (0 < ip.length → prev < idx),
     220 * (x.P.verts.length - idx) + 4,
     [Assn.list pVerts x.P.verts, Assn.list pEdges x.P.edges,
      Assn.list pIsNode x.isNodeTab, Assn.list pEdgeCell x.edgeCellTab,
      Assn.list pChords x.chordTab,
      Assn.list pOutPhi pp, Assn.free (pOutPhi + pp.length) (x.P.verts.length - pp.length),
      Assn.list pOutNds np, Assn.free (pOutNds + np.length) (x.P.verts.length - np.length)]⟩) with
    ⟨v0, f0, n0, u0, e0, c0, ch0⟩
  · have hk_lt : idx < x.P.verts.length := by wr_omega
    have hvk_lt : x.P.verts[idx] < x.isNodeTab.length := hv_lt _ (List.getElem_mem hk_lt)
    have hlen_ip : (idxsPref idx).length ≤ idx := hlen_le idx (by wr_omega)
    have hstep_ip : idxsPref (idx + 1) =
        if x.isNodeTab[x.P.verts[idx]] = 0 then idxsPref idx else idxsPref idx ++ [idx] := by
      dsimp only [idxsPref, isNode]
      rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil,
          List.getD_eq_getElem _ _ hk_lt, List.getD_eq_getElem _ _ hvk_lt]
      by_cases h0 : x.isNodeTab[x.P.verts[idx]] = 0
      · simp [h0]
      · simp [h0]
    sep_step; sep_step
    sep_step
    · have hflag0 : x.isNodeTab[x.P.verts[idx]] = 0 := by simpa [hv, hflag] using hcond
      have hip_eq : idxsPref (idx + 1) = idxsPref idx := by rw [hstep_ip, ite_eq_left hflag0]
      have hnds_eq0 : ndsPref (idx + 1) = ndsPref idx := by simp only [ndsPref, hip_eq]
      have hphi_eq0 : phiPref (idx + 1) = phiPref idx := by simp only [phiPref, hip_eq]
      have hprev_eq0 : (if h : 0 < (idxsPref (idx + 1)).length then (idxsPref (idx + 1))[(idxsPref (idx + 1)).length - 1]'(by wr_omega) else 0) =
          (if h : 0 < (idxsPref idx).length then (idxsPref idx)[(idxsPref idx).length - 1]'(by wr_omega) else 0) := by
        simp only [hip_eq]
      have hprev_next : 0 < (idxsPref (idx + 1)).length →
          (if h : 0 < (idxsPref (idx + 1)).length then (idxsPref (idx + 1))[(idxsPref (idx + 1)).length - 1]'(by wr_omega) else 0) < idx + 1 := by
        intro hpos; simp only [hip_eq] at hpos ⊢; have := hinv_1 hpos; wr_omega
      sep_apply (show Assn.list pOutPhi (phiPref idx) *
          Assn.free (pOutPhi + (phiPref idx).length) (x.P.verts.length - (phiPref idx).length) =
          Assn.list pOutPhi (phiPref (idx + 1)) *
          Assn.free (pOutPhi + (phiPref (idx + 1)).length) (x.P.verts.length - (phiPref (idx + 1)).length) by rw [hphi_eq0])
      sep_apply (show Assn.list pOutNds (ndsPref idx) *
          Assn.free (pOutNds + (ndsPref idx).length) (x.P.verts.length - (ndsPref idx).length) =
          Assn.list pOutNds (ndsPref (idx + 1)) *
          Assn.free (pOutNds + (ndsPref (idx + 1)).length) (x.P.verts.length - (ndsPref (idx + 1)).length) by rw [hnds_eq0])
      sep_run
    · have hflag1 : x.isNodeTab[x.P.verts[idx]] ≠ 0 := by simpa [hv, hflag] using hcond
      have hip_eq : idxsPref (idx + 1) = idxsPref idx ++ [idx] := by rw [hstep_ip, ite_eq_right hflag1]
      have hnds_len : (ndsPref idx).length = (idxsPref idx).length := by simp [ndsPref]
      have hnds_eq : ndsPref (idx + 1) = ndsPref idx ++ [x.P.verts[idx]] := by
        dsimp only [ndsPref]; rw [hip_eq, List.map_append, List.map_singleton, List.getD_eq_getElem _ _ hk_lt]
      have hnds_len1 : (ndsPref (idx + 1)).length = (ndsPref idx).length + 1 := by rw [hnds_eq]; simp
      have hprev_eq_idx : (if h : 0 < (idxsPref (idx + 1)).length then
          (idxsPref (idx + 1))[(idxsPref (idx + 1)).length - 1]'(by wr_omega) else 0) = idx := by
        have hpos1 : 0 < (idxsPref (idx + 1)).length := by rw [hip_eq]; simp
        rw [dite_eq_left hpos1]
        simp only [hip_eq, List.length_append, List.length_singleton, Nat.add_sub_cancel,
          List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
      have hfree_nds : Assn.free (pOutNds + (ndsPref idx).length) (x.P.verts.length - (ndsPref idx).length) =
          Assn.list (pOutNds + (idxsPref idx).length) [0] *
          Assn.free (pOutNds + ((ndsPref idx).length + 1)) (x.P.verts.length - ((ndsPref idx).length + 1)) := by
        have hlt : (ndsPref idx).length < x.P.verts.length := by wr_omega
        rw [hnds_len, show x.P.verts.length - (idxsPref idx).length = 1 + (x.P.verts.length - ((idxsPref idx).length + 1)) by wr_omega,
            Assn.free_add']; simp [Assn.free, Nat.add_assoc]
      sep_apply hfree_nds
      sep_step
      have hnds_merge : Assn.list pOutNds (ndsPref idx) * Assn.list (pOutNds + (idxsPref idx).length) [x.P.verts[idx]] =
          Assn.list pOutNds (ndsPref (idx + 1)) := by
        rw [← hnds_len, hnds_eq, Assn.list_append]
      sep_apply hnds_merge
      sep_step
      · have hphi_eq : phiPref (idx + 1) = phiPref idx := by
          dsimp only [phiPref]; rw [hip_eq, List.length_append, hcond_1]; simp
        sep_apply (show Assn.list pOutPhi (phiPref idx) *
            Assn.free (pOutPhi + (phiPref idx).length) (x.P.verts.length - (phiPref idx).length) =
            Assn.list pOutPhi (phiPref (idx + 1)) *
            Assn.free (pOutPhi + (phiPref (idx + 1)).length) (x.P.verts.length - (phiPref (idx + 1)).length) by rw [hphi_eq])
        sep_run
      · have hpos_ip : 0 < (idxsPref idx).length := by wr_omega
        have hprev_lt : (if h : 0 < (idxsPref idx).length then (idxsPref idx)[(idxsPref idx).length - 1]'(by wr_omega) else 0) < idx :=
          hinv_1 hpos_ip
        wr_set prev := (idxsPref idx)[(idxsPref idx).length - 1]'(by wr_omega)
        have hprev_eq : (if h : 0 < (idxsPref idx).length then (idxsPref idx)[(idxsPref idx).length - 1]'(by wr_omega) else 0) = prev :=
          dite_eq_left hpos_ip
        have hp_lt_k : prev < idx := hprev_eq ▸ hprev_lt
        have hp_lt_e : prev < x.P.edges.length := by wr_omega
        obtain ⟨he_lt', hch_lt⟩ := he_lt _ (List.getElem_mem hp_lt_e)
        have hbase_lt : 10 * x.edgeCellTab[x.P.edges[prev]] + 10 ≤ x.chordTab.length := by
          rwa [List.getD_eq_getElem _ _ he_lt'] at hch_lt
        rw [hprev_eq]
        sep_step; sep_step; sep_step; sep_step
        have he_lt2 : e < x.edgeCellTab.length := by rw [he]; exact he_lt'
        sep_step; sep_step; sep_step
        sep_step from (x.chordTab, x.edgeCellTab[x.P.edges[prev]], x.P.verts[prev], x.P.verts[idx])
        have hfree_phi : Assn.free (pOutPhi + (phiPref idx).length) (x.P.verts.length - (phiPref idx).length) =
            Assn.list (pOutPhi + (phiPref idx).length) [0] *
            Assn.free (pOutPhi + ((phiPref idx).length + 1)) (x.P.verts.length - ((phiPref idx).length + 1)) := by
          have hlt : (phiPref idx).length < x.P.verts.length := by simp [phiPref]; wr_omega
          rw [show x.P.verts.length - (phiPref idx).length = 1 + (x.P.verts.length - ((phiPref idx).length + 1)) by wr_omega,
              Assn.free_add']; simp [Assn.free, Nat.add_assoc]
        sep_apply hfree_phi
        have hphi_len : (phiPref idx).length = (idxsPref idx).length - 1 := by simp [phiPref]
        have hphi_eq : phiPref (idx + 1) =
            phiPref idx ++ [chordLookup10 x.chordTab x.edgeCellTab[x.P.edges[prev]] x.P.verts[prev] x.P.verts[idx]] := by
          dsimp only [phiPref]
          have hlen1 : (idxsPref (idx + 1)).length - 1 = ((idxsPref idx).length - 1) + 1 := by
            rw [hip_eq, List.length_append]; simp; wr_omega
          rw [hlen1, List.range_succ, List.map_append, List.map_singleton]
          congr 1
          · apply List.map_congr_left
            intro j hj
            rw [List.mem_range] at hj
            have hgj : (idxsPref (idx + 1)).getD j 0 = (idxsPref idx).getD j 0 := by
              rw [hip_eq, List.getD_eq_getElem _ 0 (by simp; wr_omega), List.getElem_append_left (by wr_omega),
                  ← List.getD_eq_getElem _ 0 (by wr_omega)]
            have hgj1 : (idxsPref (idx + 1)).getD (j + 1) 0 = (idxsPref idx).getD (j + 1) 0 := by
              rw [hip_eq, List.getD_eq_getElem _ 0 (by simp; wr_omega), List.getElem_append_left (by wr_omega),
                  ← List.getD_eq_getElem _ 0 (by wr_omega)]
            rw [hgj, hgj1]
          · congr 1
            have hga : (idxsPref (idx + 1)).getD ((idxsPref idx).length - 1) 0 = prev := by
              rw [hip_eq, List.getD_eq_getElem _ 0 (by simp), List.getElem_append_left (by wr_omega)]
            have hgb : (idxsPref (idx + 1)).getD ((idxsPref idx).length - 1 + 1) 0 = idx := by
              rw [hip_eq, List.getD_eq_getElem _ 0 (by simp; wr_omega), List.getElem_append_right (by wr_omega)]
              simp [show (idxsPref idx).length - 1 + 1 - (idxsPref idx).length = 0 by wr_omega]
            rw [hga, hgb]
            change chordOf (edgeCell (x.P.edges.getD prev 0)) (x.P.verts.getD prev 0) (x.P.verts.getD idx 0) = _
            rw [List.getD_eq_getElem _ 0 hp_lt_e, List.getD_eq_getElem _ 0 (by wr_omega : prev < x.P.verts.length),
                List.getD_eq_getElem _ 0 hk_lt]
            dsimp only [chordOf, edgeCell]
            rw [List.getD_eq_getElem _ 0 he_lt']
        have hphi_len1 : (phiPref (idx + 1)).length = (phiPref idx).length + 1 := by rw [hphi_eq]; simp
        sep_step
        have hphi_merge : Assn.list pOutPhi (phiPref idx) * Assn.list (pOutPhi + (phiPref idx).length) [ch] =
            Assn.list pOutPhi (phiPref (idx + 1)) := by
          rw [hch, hphi_eq, Assn.list_append]
        sep_apply hphi_merge
        sep_run
  · sep_run
    all_goals first
      | (simp only [tracePathDet, ndsPref, phiPref, idxsPref, isNode, edgeCell, chordOf, List.length_map, List.length_range]; done)
      | (have := hlen_le x.P.verts.length le_rfl
         simp only [tracePathDet, ndsPref, phiPref, idxsPref, isNode, edgeCell, chordOf, List.length_map, List.length_range] at *
         wr_omega)
      | (dsimp only [tracePathDet, ndsPref, phiPref, idxsPref, isNode, edgeCell, chordOf]; sep_entail)
  · dsimp only [rectTraceRailCost]; wr_omega
  · simp [idxsPref]

/-! ## 2. Boundary Cycle Arc Walk, Peel Table Conversion, and Relabeling (`O(F + len)`) -/

@[expose] public section

/-- Walk `start` steps of `M.faceStep` from `rRim`, then write the next `len` flags into `out`. -/
wram_def rectWalkRimArc (t0, t1, rRim, start, len, out) {
  cur := rRim
  for i in 0 .. start {
    y := mem[t0 + cur]
    cur := mem[t1 + y]
  }
  for j in 0 .. len {
    mem[out + j] := cur
    y := mem[t0 + cur]
    cur := mem[t1 + y]
  }
  return 0
}

/-- Input for `rectWalkRimArc`. -/
structure RectWalkRimArcInput where
  M : Map
  cap : ℕ
  rRim : Fin M.F
  start : ℕ
  len : ℕ

/-- Cost of `rectWalkRimArc`: `O(start + len + 1)`. -/
def rectWalkRimArcCost (start len : ℕ) : ℕ := 35 * start + 40 * len + 40

/-- Specification of `rectWalkRimArc`. -/
def rectWalkRimArcSpec (w : ℕ) : Spec RectWalkRimArcInput where
  pre := fun x args =>
    ⨆ (t0 : ℕ) (t1 : ℕ) (out : ℕ),
      ⌜args = [t0, t1, x.rRim.1, x.start, x.len, out] ∧
        x.M.F ≤ x.cap ∧ out + x.len < 2 ^ w ∧ x.start < 2 ^ w ∧ x.len < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list t0 (tab x.cap x.M.t0N) * Assn.list t1 (tab x.cap x.M.t1N) *
      Assn.free out x.len
  post := fun x args ret =>
    ⨆ (t0 : ℕ) (t1 : ℕ) (out : ℕ),
      ⌜args = [t0, t1, x.rRim.1, x.start, x.len, out] ∧ ret = 0⌝ *
      Assn.list t0 (tab x.cap x.M.t0N) * Assn.list t1 (tab x.cap x.M.t1N) *
      Assn.list out ((List.range x.len).map fun d => (x.M.faceStep^[x.start + d] x.rRim).1)

/-- Convert `tab cap` tables `(t0, t1, t2, lb)` (with `labCode`) to peel tables
`(mapT0Table, mapT1Table, mapT2Table, nodeMapLabTable)` of length `F`. -/
wram_def rectUnpackPeelTables (t0, t1, t2, lb, F, pT0, pT1, pT2, pLab) {
  for z in 0 .. F {
    v0 := mem[t0 + z]
    mem[pT0 + z] := v0
    v1 := mem[t1 + z]
    mem[pT1 + z] := v1
    v2 := mem[t2 + z]
    mem[pT2 + z] := v2
    c := mem[lb + z]
    if c == 0 {
      mem[pLab + z] := 0
    } else {
      mem[pLab + z] := c - 1
    }
  }
  return 0
}

/-- Cost of `rectUnpackPeelTables`: `O(F + 1)`. -/
def rectUnpackPeelTablesCost (F : ℕ) : ℕ := 80 * F + 30

/-- Specification of `rectUnpackPeelTables`. -/
def rectUnpackPeelTablesSpec (w : ℕ) : Spec (NodeMap × ℕ) where
  pre := fun (M, cap) args =>
    ⨆ (t0 : ℕ) (t1 : ℕ) (t2 : ℕ) (lb : ℕ) (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ),
      ⌜args = [t0, t1, t2, lb, M.F, pT0, pT1, pT2, pLab] ∧
        M.F ≤ cap ∧ pT0 + M.F < 2 ^ w ∧ pT1 + M.F < 2 ^ w ∧
        pT2 + M.F < 2 ^ w ∧ pLab + M.F < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list t0 (tab cap M.t0N) * Assn.list t1 (tab cap M.t1N) *
      Assn.list t2 (tab cap M.t2N) * Assn.list lb (tab cap M.labN) *
      Assn.free pT0 M.F * Assn.free pT1 M.F * Assn.free pT2 M.F * Assn.free pLab M.F
  post := fun (M, cap) args ret =>
    ⨆ (t0 : ℕ) (t1 : ℕ) (t2 : ℕ) (lb : ℕ) (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ),
      ⌜args = [t0, t1, t2, lb, M.F, pT0, pT1, pT2, pLab] ∧ ret = 0⌝ *
      Assn.list t0 (tab cap M.t0N) * Assn.list t1 (tab cap M.t1N) *
      Assn.list t2 (tab cap M.t2N) * Assn.list lb (tab cap M.labN) *
      Assn.list pT0 (mapT0Table M.toMap) * Assn.list pT1 (mapT1Table M.toMap) *
      Assn.list pT2 (mapT2Table M.toMap) * Assn.list pLab (nodeMapLabTable M)

/-- Relabel `nodeMapLabTable M` via `embV` (`embVTab[u]`) in `O(M.F + 1)` time. -/
wram_def rectRelabelLab (pLab, F, pEmbV, pOut) {
  for z in 0 .. F {
    u := mem[pLab + z]
    v := mem[pEmbV + u]
    mem[pOut + z] := v
  }
  return 0
}

/-- Cost of `rectRelabelLab`: `O(F + 1)`. -/
def rectRelabelLabCost (F : ℕ) : ℕ := 40 * F + 30

/-- Specification of `rectRelabelLab`. -/
def rectRelabelLabSpec (w : ℕ) : Spec (NodeMap × List ℕ) where
  pre := fun (M, embV) args =>
    ⨆ (pLab : ℕ) (pEmbV : ℕ) (pOut : ℕ),
      ⌜args = [pLab, M.F, pEmbV, pOut] ∧
        (∀ z : Fin M.F, (M.lab z).getD 0 < embV.length) ∧
        (∀ z : Fin M.F, M.lab z = none → embV.getD 0 0 = 0) ∧
        pLab + M.F < 2 ^ w ∧ pEmbV + embV.length < 2 ^ w ∧ pOut + M.F < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pLab (nodeMapLabTable M) * Assn.list pEmbV embV * Assn.free pOut M.F
  post := fun (M, embV) args ret =>
    ⨆ (pLab : ℕ) (pEmbV : ℕ) (pOut : ℕ),
      ⌜args = [pLab, M.F, pEmbV, pOut] ∧ ret = 0⌝ *
      Assn.list pLab (nodeMapLabTable M) * Assn.list pEmbV embV *
      Assn.list pOut (nodeMapLabTable (relabelNodeMap M fun u => embV.getD u 0))

end

public theorem rectWalkRimArc_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some rectWalkRimArc) :
    Meets w p fn ((rectWalkRimArcSpec w).withCost fun x _ => rectWalkRimArcCost x.start x.len) := by
  sep_enter x with hcap hout hst hlen hw2
  sep_step
  sep_for (fun i (y0 : ℕ) =>
    ⟨[t0, t1, x.rRim.1, x.start, x.len, out, (x.M.faceStep^[i] x.rRim).1, i, y0, 0],
     i ≤ x.start, 20 * (x.start - i) + 36 * x.len + 20,
     [Assn.list t0 (tab x.cap x.M.t0N), Assn.list t1 (tab x.cap x.M.t1N), Assn.free out x.len]⟩) with y0
  · have hz := (x.M.faceStep^[i] x.rRim).2
    have hz0 := (x.M.t0 (x.M.faceStep^[i] x.rRim)).2
    have gt0 : (tab x.cap x.M.t0N)[(x.M.faceStep^[i] x.rRim).1]'(by simp; wr_omega) =
        (x.M.t0 (x.M.faceStep^[i] x.rRim)).1 := by simp [Map.t0N_val]
    have gt1 : (tab x.cap x.M.t1N)[(x.M.t0 (x.M.faceStep^[i] x.rRim)).1]'(by simp; wr_omega) =
        (x.M.faceStep^[i + 1] x.rRim).1 := by
      simp only [surf_getElem_tab, Map.t1N_val, Function.iterate_succ_apply']; rfl
    sep_step; rw [gt0] at hy
    sep_step
  · have hfree0 : Assn.free out x.len =
        Assn.list out (((List.range 0).map fun d => (x.M.faceStep^[x.start + d] x.rRim).1) ++
          List.replicate (x.len - 0) 0) := by simp [Assn.free]
    sep_apply hfree0
    sep_for (fun j (y1 : ℕ) =>
      let acc := (List.range j).map fun d => (x.M.faceStep^[x.start + d] x.rRim).1
      ⟨[t0, t1, x.rRim.1, x.start, x.len, out, (x.M.faceStep^[x.start + j] x.rRim).1,
        x.start, y1, j],
       j ≤ x.len, 25 * (x.len - j) + 2,
       [Assn.list t0 (tab x.cap x.M.t0N), Assn.list t1 (tab x.cap x.M.t1N),
        Assn.list out (acc ++ List.replicate (x.len - j) 0)]⟩) with y1
    · have hz := (x.M.faceStep^[x.start + j] x.rRim).2
      have hz0 := (x.M.t0 (x.M.faceStep^[x.start + j] x.rRim)).2
      have gt0 : (tab x.cap x.M.t0N)[(x.M.faceStep^[x.start + j] x.rRim).1]'(by simp; wr_omega) =
          (x.M.t0 (x.M.faceStep^[x.start + j] x.rRim)).1 := by simp [Map.t0N_val]
      have gt1 : (tab x.cap x.M.t1N)[(x.M.t0 (x.M.faceStep^[x.start + j] x.rRim)).1]'(by simp; wr_omega) =
          (x.M.faceStep^[x.start + (j + 1)] x.rRim).1 := by
        simp only [surf_getElem_tab, Map.t1N_val, show x.start + (j + 1) = (x.start + j) + 1 by wr_omega,
          Function.iterate_succ_apply']; rfl
      have hset : (((List.range j).map fun d => (x.M.faceStep^[x.start + d] x.rRim).1) ++
          List.replicate (x.len - j) 0).set j (x.M.faceStep^[x.start + j] x.rRim).1 =
          ((List.range (j + 1)).map fun d => (x.M.faceStep^[x.start + d] x.rRim).1) ++
            List.replicate (x.len - (j + 1)) 0 := by
        have hs := surf_set_acc ((List.range j).map fun d => (x.M.faceStep^[x.start + d] x.rRim).1)
          (r := x.len - j) (by wr_omega) (x.M.faceStep^[x.start + j] x.rRim).1
        simpa [List.range_succ, List.map_append, List.map_singleton, Nat.sub_sub] using hs
      sep_step; rw [hset]
      sep_step; rw [gt0] at hy
      sep_step
    · sep_run
  · dsimp only [rectWalkRimArcCost]; wr_omega

public theorem rectUnpackPeelTables_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some rectUnpackPeelTables) :
    Meets w p fn ((rectUnpackPeelTablesSpec w).withCost fun x _ => rectUnpackPeelTablesCost x.1.F) := by
  sep_enter ⟨M, cap⟩ with hcap hp0 hp1 hp2 hpL hw2
  let pref (k : ℕ) (f : Fin M.F → ℕ) : List ℕ :=
    ((List.range k).map fun z => if h : z < M.F then f ⟨z, h⟩ else 0) ++ List.replicate (M.F - k) 0
  have hpref0 : ∀ f, pref 0 f = List.replicate M.F 0 := fun _ => by simp [pref]
  have hprefF_t0 : pref M.F (fun z => (M.t0 z).1) = mapT0Table M.toMap := by
    apply List.ext_getElem (by simp [pref, mapT0Table])
    intro i h1 h2
    have hi : i < M.F := by simpa [pref] using h1
    simp [pref, mapT0Table, hi]
  have hprefF_t1 : pref M.F (fun z => (M.t1 z).1) = mapT1Table M.toMap := by
    apply List.ext_getElem (by simp [pref, mapT1Table])
    intro i h1 h2
    have hi : i < M.F := by simpa [pref] using h1
    simp [pref, mapT1Table, hi]
  have hprefF_t2 : pref M.F (fun z => (M.t2 z).1) = mapT2Table M.toMap := by
    apply List.ext_getElem (by simp [pref, mapT2Table])
    intro i h1 h2
    have hi : i < M.F := by simpa [pref] using h1
    simp [pref, mapT2Table, hi]
  have hprefF_lb : pref M.F (fun z => (M.lab z).getD 0) = nodeMapLabTable M := by
    apply List.ext_getElem (by simp [pref, nodeMapLabTable])
    intro i h1 h2
    have hi : i < M.F := by simpa [pref] using h1
    simp [pref, nodeMapLabTable, hi]
  have hset_pref : ∀ (k : ℕ) (hk : k < M.F) (f : Fin M.F → ℕ),
      (pref k f).set k (f ⟨k, hk⟩) = pref (k + 1) f := fun k hk f => by
    have hs := surf_set_acc ((List.range k).map fun z => if h : z < M.F then f ⟨z, h⟩ else 0)
      (r := M.F - k) (by wr_omega) (f ⟨k, hk⟩)
    simpa [pref, List.range_succ, List.map_append, List.map_singleton, dite_eq_left hk, Nat.sub_sub] using hs
  sep_apply (show Assn.free pT0 M.F = Assn.list pT0 (pref 0 fun z => (M.t0 z).1) by simp [pref, Assn.free])
  sep_apply (show Assn.free pT1 M.F = Assn.list pT1 (pref 0 fun z => (M.t1 z).1) by simp [pref, Assn.free])
  sep_apply (show Assn.free pT2 M.F = Assn.list pT2 (pref 0 fun z => (M.t2 z).1) by simp [pref, Assn.free])
  sep_apply (show Assn.free pLab M.F = Assn.list pLab (pref 0 fun z => (M.lab z).getD 0) by simp [pref, Assn.free])
  sep_for (fun z (st : ℕ × ℕ × ℕ × ℕ) =>
    ⟨[t0, t1, t2, lb, M.F, pT0, pT1, pT2, pLab, z, st.1, st.2.1, st.2.2.1, st.2.2.2],
     z ≤ M.F, 60 * (M.F - z) + 2,
     [Assn.list t0 (tab cap M.t0N), Assn.list t1 (tab cap M.t1N),
      Assn.list t2 (tab cap M.t2N), Assn.list lb (tab cap M.labN),
      Assn.list pT0 (pref z fun x => (M.t0 x).1),
      Assn.list pT1 (pref z fun x => (M.t1 x).1),
      Assn.list pT2 (pref z fun x => (M.t2 x).1),
      Assn.list pLab (pref z fun x => (M.lab x).getD 0)]⟩) with ⟨w0, w1, w2, cw⟩
  · have hz_lt : z < M.F := by wr_omega
    have hpref_len : ∀ f, (pref z f).length = M.F := fun _ => by simp [pref]; wr_omega
    have hpt0 : (pref z fun x => (M.t0 x).1).length = M.F := hpref_len (fun x => (M.t0 x).1)
    have hpt1 : (pref z fun x => (M.t1 x).1).length = M.F := hpref_len (fun x => (M.t1 x).1)
    have hpt2 : (pref z fun x => (M.t2 x).1).length = M.F := hpref_len (fun x => (M.t2 x).1)
    have hplb : (pref z fun x => (M.lab x).getD 0).length = M.F := hpref_len (fun x => (M.lab x).getD 0)
    have gt0 : (tab cap M.t0N)[z]'(by simp; wr_omega) = (M.t0 ⟨z, hz_lt⟩).1 := by
      simp [Map.t0N_val M.toMap ⟨z, hz_lt⟩]
    have gt1 : (tab cap M.t1N)[z]'(by simp; wr_omega) = (M.t1 ⟨z, hz_lt⟩).1 := by
      simp [Map.t1N_val M.toMap ⟨z, hz_lt⟩]
    have gt2 : (tab cap M.t2N)[z]'(by simp; wr_omega) = (M.t2 ⟨z, hz_lt⟩).1 := by
      simp [Map.t2N_val M.toMap ⟨z, hz_lt⟩]
    have glb : (tab cap M.labN)[z]'(by simp; wr_omega) = labCode (M.lab ⟨z, hz_lt⟩) := by
      simp [NodeMap.labN, hz_lt]
    sep_step; rw [gt0] at hv0
    sep_step; rw [hv0, hset_pref z hz_lt (fun x => (M.t0 x).1)]
    sep_step; rw [gt1] at hv1
    sep_step; rw [hv1, hset_pref z hz_lt (fun x => (M.t1 x).1)]
    sep_step; rw [gt2] at hv2
    sep_step; rw [hv2, hset_pref z hz_lt (fun x => (M.t2 x).1)]
    sep_step; rw [glb] at hc
    sep_step
    · have hget0 : (M.lab ⟨z, hz_lt⟩).getD 0 = 0 := by
        cases h : M.lab ⟨z, hz_lt⟩ with
        | none => rfl
        | some u => simp [h, labCode] at hc; wr_omega
      have hset0 : (pref z fun x => (M.lab x).getD 0).set z 0 = pref (z + 1) (fun x => (M.lab x).getD 0) := by
        have := hset_pref z hz_lt (fun x => (M.lab x).getD 0); rwa [hget0] at this
      sep_step
    · have hget1 : c - 1 = (M.lab ⟨z, hz_lt⟩).getD 0 := by
        cases h : M.lab ⟨z, hz_lt⟩ with
        | none => simp [h, labCode] at hc; exact absurd hc hcond
        | some u => simp [h, labCode] at hc ⊢; wr_omega
      have hset1 : (pref z fun x => (M.lab x).getD 0).set z (c - 1) = pref (z + 1) (fun x => (M.lab x).getD 0) := by
        have := hset_pref z hz_lt (fun x => (M.lab x).getD 0); rwa [← hget1] at this
      sep_step
  · rw [hprefF_t0, hprefF_t1, hprefF_t2, hprefF_lb]
    sep_run
  · dsimp only [rectUnpackPeelTablesCost]; wr_omega

public theorem rectRelabelLab_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some rectRelabelLab) :
    Meets w p fn ((rectRelabelLabSpec w).withCost fun x _ => rectRelabelLabCost x.1.F) := by
  sep_enter ⟨M, embV⟩ with hlt hnone hpL hpE hpO hw2
  let pref (k : ℕ) : List ℕ :=
    ((List.range k).map fun z =>
      if h : z < M.F then embV.getD ((M.lab ⟨z, h⟩).getD 0) 0 else 0) ++
    List.replicate (M.F - k) 0
  have hpref0 : pref 0 = List.replicate M.F 0 := by simp [pref]
  have hprefF : pref M.F = nodeMapLabTable (relabelNodeMap M fun u => embV.getD u 0) := by
    apply List.ext_getElem (by simp [pref, nodeMapLabTable, relabelNodeMap])
    intro i h1 h2
    have hi : i < M.F := by simpa [pref] using h1
    have hlhs : (pref M.F)[i]'h1 = embV.getD ((M.lab ⟨i, hi⟩).getD 0) 0 := by
      simp [pref, hi]
    have hrhs : (nodeMapLabTable (relabelNodeMap M fun u => embV.getD u 0))[i]'h2 =
        ((M.lab ⟨i, hi⟩).map fun u => embV.getD u 0).getD 0 := by
      simp [nodeMapLabTable, relabelNodeMap]
    rw [hlhs, hrhs]
    cases h : M.lab ⟨i, hi⟩ with
    | none => simpa using hnone ⟨i, hi⟩ h
    | some u => rfl
  sep_apply (show Assn.free pOut M.F = Assn.list pOut (pref 0) by rw [hpref0]; rfl)
  sep_for (fun z (st : ℕ × ℕ) =>
    ⟨[pLab, M.F, pEmbV, pOut, z, st.1, st.2],
     z ≤ M.F, 20 * (M.F - z) + 2,
     [Assn.list pLab (nodeMapLabTable M), Assn.list pEmbV embV, Assn.list pOut (pref z)]⟩) with ⟨u0, v0⟩
  · have hz_lt : z < M.F := by wr_omega
    have hlen_lab : (nodeMapLabTable M).length = M.F := by simp [nodeMapLabTable]
    have hpref_len : (pref z).length = M.F := by simp [pref]; wr_omega
    have gu : (nodeMapLabTable M)[z]'(by wr_omega) = (M.lab ⟨z, hz_lt⟩).getD 0 := by
      simp [nodeMapLabTable]
    have hult : (M.lab ⟨z, hz_lt⟩).getD 0 < embV.length := hlt ⟨z, hz_lt⟩
    sep_step; rw [gu] at hu
    have hu_lt : u < embV.length := by rw [hu]; exact hult
    have hset : (pref z).set z (embV[u]'hu_lt) = pref (z + 1) := by
      have hv_eq : embV[u]'hu_lt = embV.getD ((M.lab ⟨z, hz_lt⟩).getD 0) 0 := by
        rw [List.getD_eq_getElem embV 0 hult]; simp [hu]
      rw [hv_eq]
      have hs := surf_set_acc
        ((List.range z).map fun i => if h : i < M.F then embV.getD ((M.lab ⟨i, h⟩).getD 0) 0 else 0)
        (r := M.F - z) (by wr_omega) (embV.getD ((M.lab ⟨z, hz_lt⟩).getD 0) 0)
      simpa [pref, List.range_succ, List.map_append, List.map_singleton, dite_eq_left hz_lt, Nat.sub_sub] using hs
    sep_run
  · rw [hprefF]
    sep_run
  · dsimp only [rectRelabelLabCost]; wr_omega

/-! ## 3. Full Rectangle Cut Orchestrator (`bandRectCutMain`) and `bandRectMod` -/

@[expose] public section

/-- Full P2 rectangle cut: carves the outer boundary cycle via `pcCorners` + `pcRimFold`, walks the
two boundary boundary cycle arcs `rimX` (`i1 .. iR`) and `rimY` (`lenX + jR .. lenX + j1`) around
`ΦR` and `ΦL` to assemble `Γ_rect = rectBoundaryCycleDet`, seeds
`f_side = M_rim.t2 (faceStep^[i1] r_rim)`, unpacks tables, peels `M_rim` along `Γ_rect` via
`Wall.peelMapSide`, and relabels back via `embV`. Returns the flag count `M_rect.F`. -/
wram_def bandRectCutMain
    (corners rimFold walkArc unpackPeel peelSide relabelLab : ℕ)
    (t0, t1, t2, lb, fOut, Ftr, dict, dsz, mSites, work, csBuf,
     lenX, i1, iR, jR, j1, lenPhiR, lenPhiL, pGamma,
     pT0, pT1, pT2, pLab, pOnC, pTank, pCycA, pKept, pOTN,
     pNT0, pNT1, pNT2, pNLab, pEmbV, pRectLab) {
  r := corners(t0, t1, lb, fOut, Ftr, dict, dsz, mSites, work, csBuf)
  Frim := rimFold(t0, t1, t2, lb, Ftr, csBuf, mSites)
  rRim := Ftr + 2
  lenRimX := iR - i1
  lenRimY := j1 - jR
  r := walkArc(t0, t1, rRim, i1, lenRimX, pGamma)
  r := walkArc(t0, t1, rRim, lenX + jR, lenRimY, pGamma + lenRimX + lenPhiR)
  z0 := mem[pGamma + 0]
  fSide := mem[t2 + z0]
  lenGamma := lenRimX + lenPhiR + lenRimY + lenPhiL
  r := unpackPeel(t0, t1, t2, lb, Frim, pT0, pT1, pT2, pLab)
  Frect := peelSide(pT0, pT1, pT2, pLab, Frim, pGamma, lenGamma, fSide,
    pOnC, pTank, pCycA, pKept, pOTN, pNT0, pNT1, pNT2, pNLab)
  r := relabelLab(pNLab, Frect, pEmbV, pRectLab)
  return Frect
}

/-- Input for `bandRectCutMain`. -/
structure BandRectCutInput where
  M_tr : NodeMap
  cap : ℕ
  fOut : Fin M_tr.F
  ω : List ℕ
  dsz : ℕ
  lenX : ℕ
  i1 : ℕ
  iR : ℕ
  jR : ℕ
  j1 : ℕ
  ΦR : List (Fin M_tr.F)
  ΦL : List (Fin M_tr.F)
  rTank : ℕ
  embV : List ℕ

/-- Total cost of `bandRectCutMain`: strictly linear in `M_tr.F + |ω| + |ΦR| + |ΦL|`. -/
def bandRectCutCost (x : BandRectCutInput) : ℕ :=
  let F := x.M_tr.F
  let m := x.ω.length
  let Frim := F + 4 * m
  let lenΓ := (x.iR - x.i1) + x.ΦR.length + (x.j1 - x.jR) + x.ΦL.length
  pcCornersCost m F + (260 * m + 20) +
  rectWalkRimArcCost x.i1 (x.iR - x.i1) +
  rectWalkRimArcCost (x.lenX + x.jR) (x.j1 - x.jR) +
  rectUnpackPeelTablesCost Frim +
  peelMapSideCost Frim lenΓ +
  rectRelabelLabCost Frim + 200

/-- Specification of `bandRectCutMain`: carves the boundary cycle `M_rim = M_tr.rimFold csL`, builds
`Γ_rect = rectBoundaryCycleDet`, peels `M_rim` along `Γ_rect` toward `rectInteriorSeedDet`, and
relabels to `rectPeelMapDet`, in linear time and space. The corners `csL` are the first match
(`findRimCornersDet`), so the pre asks for the cycle only at these corners. -/
def bandRectCutSpec (w : ℕ) : Spec BandRectCutInput where
  pre := fun x args =>
    let F := x.M_tr.F
    let m := x.ω.length
    let Frim := F + 4 * m
    let lenRX := x.iR - x.i1
    let lenRY := x.j1 - x.jR
    let lenΓ := lenRX + x.ΦR.length + lenRY + x.ΦL.length
    ⨆ (t0 : ℕ) (t1 : ℕ) (t2 : ℕ) (lb : ℕ) (dict : ℕ) (work : ℕ) (csBuf : ℕ) (pGamma : ℕ)
      (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pOnC : ℕ) (pTank : ℕ) (pCycA : ℕ)
      (pKept : ℕ) (pOTN : ℕ) (pNT0 : ℕ) (pNT1 : ℕ) (pNT2 : ℕ) (pNLab : ℕ)
      (pEmbV : ℕ) (pRectLab : ℕ),
      ⌜args = [t0, t1, t2, lb, x.fOut.1, F, dict, x.dsz, m, work, csBuf,
               x.lenX, x.i1, x.iR, x.jR, x.j1, x.ΦR.length, x.ΦL.length, pGamma,
               pT0, pT1, pT2, pLab, pOnC, pTank, pCycA, pKept, pOTN,
               pNT0, pNT1, pNT2, pNLab, pEmbV, pRectLab] ∧
        x.M_tr.IsValid ∧ x.M_tr.eulerChar = 2 ∧
        4 ≤ m ∧ x.ω.Nodup ∧ (∀ v ∈ x.ω, v + 2 ≤ x.dsz) ∧ x.M_tr.AppearsAround x.fOut x.ω ∧
        x.i1 < x.iR ∧ x.jR < x.j1 ∧
        (∀ csL, x.M_tr.IsRimCorners x.fOut x.ω csL →
          csL = findRimCornersDet x.M_tr x.fOut x.ω →
          let M_rim := x.M_tr.rimFold csL
          ∀ (hF : M_rim.F = Frim) (hm4' : 4 ≤ m),
            let r_rim : Fin M_rim.F := ⟨F + 2, by dsimp only [Frim] at hF; wr_omega⟩
            let lift : Fin F → Fin M_rim.F := fun z => ⟨z.1, by dsimp only [Frim] at hF; wr_omega⟩
            M_rim.toMap.IsCycle (rectBoundaryCycleDet M_rim r_rim x.lenX x.i1 x.iR x.jR x.j1
              (x.ΦR.map lift) (x.ΦL.map lift))) ∧
        (∀ z : Fin F, (x.M_tr.lab z).getD 0 < x.embV.length) ∧
        (∀ z : Fin F, x.M_tr.lab z = none → x.embV.getD 0 0 = 0) ∧
        Frim ≤ x.cap ∧ x.cap + 4 < 2 ^ w ∧
        work + 4 * m + 8 * F < 2 ^ w ∧ csBuf + m < 2 ^ w ∧
        pGamma + lenΓ < 2 ^ w ∧ x.lenX + x.jR < 2 ^ w ∧
        pT0 + Frim < 2 ^ w ∧ pT1 + Frim < 2 ^ w ∧ pT2 + Frim < 2 ^ w ∧ pLab + Frim < 2 ^ w ∧
        pOnC + Frim < 2 ^ w ∧ pTank + Frim + Frim < 2 ^ w ∧ pCycA + lenΓ < 2 ^ w ∧
        pKept + Frim < 2 ^ w ∧ pOTN + Frim < 2 ^ w ∧
        pNT0 + Frim < 2 ^ w ∧ pNT1 + Frim < 2 ^ w ∧ pNT2 + Frim < 2 ^ w ∧ pNLab + Frim < 2 ^ w ∧
        pEmbV + x.embV.length < 2 ^ w ∧ pRectLab + Frim < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list t0 (tab x.cap x.M_tr.t0N) * Assn.list t1 (tab x.cap x.M_tr.t1N) *
      Assn.list t2 (tab x.cap x.M_tr.t2N) * Assn.list lb (tab x.cap x.M_tr.labN) *
      Assn.list dict (tab x.dsz (surfDictKey x.ω)) *
      Assn.free work (4 * m + 8 * F) * Assn.free csBuf m *
      Assn.free pGamma lenRX *
      Assn.list (pGamma + lenRX) (x.ΦR.map Fin.val) *
      Assn.free (pGamma + lenRX + x.ΦR.length) lenRY *
      Assn.list (pGamma + lenRX + x.ΦR.length + lenRY) (x.ΦL.map Fin.val) *
      Assn.free pT0 Frim * Assn.free pT1 Frim * Assn.free pT2 Frim * Assn.free pLab Frim *
      Assn.free pOnC Frim * Assn.tank pTank (Frim + Frim + x.rTank) *
      Assn.free pCycA lenΓ * Assn.free pKept Frim * Assn.free pOTN Frim *
      Assn.free pNT0 Frim * Assn.free pNT1 Frim * Assn.free pNT2 Frim * Assn.free pNLab Frim *
      Assn.list pEmbV x.embV * Assn.free pRectLab Frim
  post := fun x args ret =>
    let F := x.M_tr.F
    let m := x.ω.length
    let Frim := F + 4 * m
    let lenRX := x.iR - x.i1
    let lenRY := x.j1 - x.jR
    let lenΓ := lenRX + x.ΦR.length + lenRY + x.ΦL.length
    ⨆ (t0 : ℕ) (t1 : ℕ) (t2 : ℕ) (lb : ℕ) (dict : ℕ) (work : ℕ) (csBuf : ℕ) (pGamma : ℕ)
      (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pOnC : ℕ) (pTank : ℕ) (pCycA : ℕ)
      (pKept : ℕ) (pOTN : ℕ) (pNT0 : ℕ) (pNT1 : ℕ) (pNT2 : ℕ) (pNLab : ℕ)
      (pEmbV : ℕ) (pRectLab : ℕ) (csL : List ℕ) (side : List ℕ),
      let M_rim := x.M_tr.rimFold csL
      ⨆ (hF : M_rim.F = Frim) (hm4' : 4 ≤ m),
        let r_rim : Fin M_rim.F := ⟨F + 2, by dsimp only [Frim] at hF; wr_omega⟩
        let lift : Fin F → Fin M_rim.F := fun z => ⟨z.1, by dsimp only [Frim] at hF; wr_omega⟩
        let Γ_rect := rectBoundaryCycleDet M_rim r_rim x.lenX x.i1 x.iR x.jR x.j1
          (x.ΦR.map lift) (x.ΦL.map lift)
        let f_side := rectInteriorSeedDet M_rim r_rim x.i1
        let C' := M_rim.toMap.alignCycleToSide Γ_rect f_side
        let kept := keptFlagsBySide M_rim.toMap side
        let M_sp := concretePeelMap M_rim C' kept
        let M_rect := rectPeelMapDet M_rim Γ_rect side (fun u => x.embV.getD u 0)
        ⌜args = [t0, t1, t2, lb, x.fOut.1, F, dict, x.dsz, m, work, csBuf,
                 x.lenX, x.i1, x.iR, x.jR, x.j1, x.ΦR.length, x.ΦL.length, pGamma,
                 pT0, pT1, pT2, pLab, pOnC, pTank, pCycA, pKept, pOTN,
                 pNT0, pNT1, pNT2, pNLab, pEmbV, pRectLab] ∧
          x.M_tr.IsRimCorners x.fOut x.ω csL ∧ csL = findRimCornersDet x.M_tr x.fOut x.ω ∧
          ret = M_rect.F ∧ M_rect.F ≤ Frim ∧ side.length = Frim ∧
          (∀ z : Fin M_rim.F, side.getD z.1 0 = 1 ↔ M_rim.toMap.SameFaceSide Γ_rect f_side z) ∧
          (∀ z < Frim, side.getD z 0 = 0 ∨ side.getD z 0 = 1)⌝ *
        Assn.list t0 (tab x.cap M_rim.t0N) * Assn.list t1 (tab x.cap M_rim.t1N) *
        Assn.list t2 (tab x.cap M_rim.t2N) * Assn.list lb (tab x.cap M_rim.labN) *
        Assn.list dict (tab x.dsz (surfDictKey x.ω)) *
        Assn.block work (4 * m + 8 * F) * Assn.list csBuf csL *
        Assn.list pGamma (Γ_rect.map Fin.val) *
        Assn.list pT0 (mapT0Table M_rim.toMap) * Assn.list pT1 (mapT1Table M_rim.toMap) *
        Assn.list pT2 (mapT2Table M_rim.toMap) * Assn.list pLab (nodeMapLabTable M_rim) *
        Assn.list pOnC (cycleMarkArray M_rim.toMap Γ_rect) *
        Assn.list pTank side * Assn.block (pTank + Frim) Frim * Assn.tank (pTank + (Frim + Frim)) x.rTank *
        Assn.list pCycA (C'.map Fin.val) *
        Assn.list pKept (kept.map Fin.val) * Assn.free (pKept + M_sp.F) (Frim - M_sp.F) *
        Assn.list pOTN (oldToNewTable M_rim.toMap side) *
        Assn.list pNT0 (mapT0Table M_rect.toMap) * Assn.free (pNT0 + M_rect.F) (Frim - M_rect.F) *
        Assn.list pNT1 (mapT1Table M_rect.toMap) * Assn.free (pNT1 + M_rect.F) (Frim - M_rect.F) *
        Assn.list pNT2 (mapT2Table M_rect.toMap) * Assn.free (pNT2 + M_rect.F) (Frim - M_rect.F) *
        Assn.list pNLab (nodeMapLabTable M_sp) * Assn.free (pNLab + M_sp.F) (Frim - M_sp.F) *
        Assn.list pEmbV x.embV *
        Assn.list pRectLab (nodeMapLabTable M_rect) * Assn.free (pRectLab + M_rect.F) (Frim - M_rect.F)

end

private theorem free_split_le' (base a b : ℕ) (h : a ≤ b) :
    Assn.free base b = Assn.free base a * Assn.free (base + a) (b - a) := by
  have h1 : b = a + (b - a) := by wr_omega
  conv_lhs => rw [h1]
  exact Assn.free_add' base a (b - a)

set_option maxHeartbeats 1200000 in
public theorem bandRectCutMain_meets {w : ℕ} {p : Program}
    {fn corners rimFold walkArc unpackPeel peelSide relabelLab : ℕ}
    (hp : p.procs[fn]? = some (bandRectCutMain corners rimFold walkArc unpackPeel peelSide relabelLab))
    (hCorners : Meets w p corners ((pcCornersSpec w).withCost fun x _ =>
      pcCornersCost x.2.2.2.1.length x.1.F))
    (hRim : Meets w p rimFold ((pcRimFoldSpec w).withCost fun x _ => 260 * x.2.2.length + 20))
    (hWalk : Meets w p walkArc ((rectWalkRimArcSpec w).withCost fun x _ =>
      rectWalkRimArcCost x.start x.len))
    (hUnpack : Meets w p unpackPeel ((rectUnpackPeelTablesSpec w).withCost fun x _ =>
      rectUnpackPeelTablesCost x.1.F))
    (hPeel : Meets w p peelSide ((peelMapSideSpec w).withCost fun s _ =>
      peelMapSideCost s.M.F s.C.length))
    (hRelab : Meets w p relabelLab ((rectRelabelLabSpec w).withCost fun x _ =>
      rectRelabelLabCost x.1.F)) :
    Meets w p fn ((bandRectCutSpec w).withCost fun x _ => bandRectCutCost x) := by
  sep_enter x with hMval hMchi hm4 hωnd hωsz happ hi1R hjR1 hcyc hlab_lt hlab_none
    hcap hwcap hww hcsbuf hpΓ hlenX hpT0 hpT1 hpT2 hpLab hpOnC hpTank hpCycA hpKept hpOTN
    hpNT0 hpNT1 hpNT2 hpNLab hpEmb hpRect hw4
  have hMcl : x.M_tr.IsClosed := hMval.1
  let argC : (M : NodeMap) × ℕ × Fin M.F × List ℕ × ℕ := ⟨x.M_tr, x.cap, x.fOut, x.ω, x.dsz⟩
  sep_step from argC
  have hrc : x.M_tr.IsRimCorners x.fOut x.ω csL := h_1
  have hfirst : csL = findRimCornersDet x.M_tr x.fOut x.ω :=
    NodeMap.IsFirstRimCorners.eq_findRimCornersDet hMcl
      (by assumption : x.M_tr.IsFirstRimCorners x.fOut x.ω csL)
  have hcsLen : csL.length = x.ω.length := hrc.length_eq
  wr_set M_rim := x.M_tr.rimFold csL
  obtain ⟨hFrim_eq, emb, f', hemb, hf', hMr_val, hMr_chi, _, hMr_node, hMr_lab, _, _, _, _, _, _, _, _, _, _⟩ :=
    rimFold_spec_ext hMval hm4 hωnd hrc
  change M_rim.F = x.M_tr.F + 4 * x.ω.length at hFrim_eq
  sep_step from (x.M_tr, x.cap, csL)
  rw [hFrim_eq] at hFrim
  let r_rim : Fin M_rim.F := ⟨x.M_tr.F + 2, by wr_omega⟩
  let lift : Fin x.M_tr.F → Fin M_rim.F := fun z => ⟨z.1, by wr_omega⟩
  sep_step; sep_step; sep_step
  sep_step from (⟨M_rim.toMap, x.cap, r_rim, x.i1, x.iR - x.i1⟩ : RectWalkRimArcInput)
  sep_step from (⟨M_rim.toMap, x.cap, r_rim, x.lenX + x.jR, x.j1 - x.jR⟩ : RectWalkRimArcInput)
  -- Merge the 4 contiguous segments of `pGamma` into `Γ_rect.map Fin.val`:
  let Γ_rect := rectBoundaryCycleDet M_rim r_rim x.lenX x.i1 x.iR x.jR x.j1
    (x.ΦR.map lift) (x.ΦL.map lift)
  have hΓ_val : Γ_rect.map Fin.val =
      ((List.range (x.iR - x.i1)).map fun d => (M_rim.faceStep^[x.i1 + d] r_rim).1) ++
      (x.ΦR.map Fin.val) ++
      ((List.range (x.j1 - x.jR)).map fun d => (M_rim.faceStep^[x.lenX + x.jR + d] r_rim).1) ++
      (x.ΦL.map Fin.val) := by
    simp [Γ_rect, rectBoundaryCycleDet, List.map_map, Function.comp_def, lift]
  have hΓ_merge :
      Assn.list pGamma ((List.range (x.iR - x.i1)).map fun d => (M_rim.faceStep^[x.i1 + d] r_rim).1) *
      Assn.list (pGamma + (x.iR - x.i1)) (x.ΦR.map Fin.val) *
      Assn.list (pGamma + (x.iR - x.i1) + x.ΦR.length)
        ((List.range (x.j1 - x.jR)).map fun d => (M_rim.faceStep^[x.lenX + x.jR + d] r_rim).1) *
      Assn.list (pGamma + (x.iR - x.i1) + x.ΦR.length + (x.j1 - x.jR)) (x.ΦL.map Fin.val) =
      Assn.list pGamma (Γ_rect.map Fin.val) := by
    rw [hΓ_val, Assn.list_append, Assn.list_append, Assn.list_append]
    simp only [List.length_append, List.length_map, List.length_range, Nat.add_assoc]
  sep_apply hΓ_merge
  have hΓ_len : Γ_rect.length = (x.iR - x.i1) + x.ΦR.length + (x.j1 - x.jR) + x.ΦL.length := by
    simp [Γ_rect, rectBoundaryCycleDet]; wr_omega
  have hΓ_pos : 0 < Γ_rect.length := by wr_omega
  have hΓ0 : (Γ_rect.map Fin.val)[0]'(by simp; wr_omega) = (M_rim.faceStep^[x.i1] r_rim).1 := by
    rw [List.getElem_map]
    simp only [Γ_rect, rectBoundaryCycleDet]
    rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega),
        List.getElem_append_left (by simp; wr_omega)]
    simp
  sep_step; have hz0' : z0 = (M_rim.faceStep^[x.i1] r_rim).1 := by simpa only [hΓ0] using hz0
  have hz0_lt : z0 < x.cap := by
    rw [hz0']; exact Nat.lt_of_lt_of_le (M_rim.faceStep^[x.i1] r_rim).2 (by wr_omega)
  have ht2_z0 : (tab x.cap M_rim.t2N)[(M_rim.faceStep^[x.i1] r_rim).1]'(by simp; wr_omega) =
      (rectInteriorSeedDet M_rim r_rim x.i1).1 := by
    simp [rectInteriorSeedDet, Map.t2N_val]
  sep_step; have hfSide' : fSide = (rectInteriorSeedDet M_rim r_rim x.i1).1 := by
    simpa only [hz0', ht2_z0] using (show fSide = (tab x.cap M_rim.t2N)[z0]'_ from hfSide)
  sep_step
  have hMr_chi2 : M_rim.eulerChar = 2 := hMr_chi.trans hMchi
  have hΓ_cyc : M_rim.toMap.IsCycle Γ_rect := hcyc csL hrc hfirst hFrim_eq hm4
  sep_step from (M_rim, x.cap)
  sep_step from (⟨M_rim, Γ_rect, rectInteriorSeedDet M_rim r_rim x.i1, x.rTank⟩ : PeelMapInput)
  have hside_len : side.length = M_rim.F := by assumption
  have hside_iff : ∀ z : Fin M_rim.F, side.getD z.1 0 = 1 ↔
      M_rim.toMap.SameFaceSide Γ_rect (rectInteriorSeedDet M_rim r_rim x.i1) z := by assumption
  have hside_bin : ∀ z < M_rim.F, side.getD z 0 = 0 ∨ side.getD z 0 = 1 := by assumption
  -- Prepare `rectRelabelLab` preconditions on `M_sp`:
  wr_set C' := M_rim.toMap.alignCycleToSide Γ_rect (rectInteriorSeedDet M_rim r_rim x.i1)
  wr_set kept := keptFlagsBySide M_rim.toMap side
  wr_set M_sp := concretePeelMap M_rim C' kept
  have hMsp_le : M_sp.F ≤ M_rim.F := by
    dsimp only [M_sp, concretePeelMap, kept, keptFlagsBySide]
    exact le_trans (List.length_filter_le _ _) (by simp)
  have hMsp_lab_lt : ∀ z : Fin M_sp.F, (M_sp.lab z).getD 0 < x.embV.length := by
    intro z
    cases h : M_sp.lab z with
    | none =>
      have hpos_emb : 0 < x.embV.length := by
        have := hlab_lt x.fOut; wr_omega
      simpa using hpos_emb
    | some u =>
      have hu_mr : M_rim.IsNode u := by
        obtain ⟨e, _, _, _, _, _, _, hMsp_lab, _, _, _, _, _, _, _⟩ :=
          concretePeelMap_spec hMr_val hMr_chi2 hΓ_cyc (rectInteriorSeedDet M_rim r_rim x.i1) side hside_iff
        have h1 := hMsp_lab (e.symm z)
        rw [Equiv.apply_symm_apply] at h1
        exact ⟨(e.symm z).1, h1.symm.trans h⟩
      obtain ⟨z0, hz0_lab⟩ := (hMr_node u).mp hu_mr
      have := hlab_lt z0
      simpa [hz0_lab] using this
  have hMsp_lab_none : ∀ z : Fin M_sp.F, M_sp.lab z = none → x.embV.getD 0 0 = 0 := by
    intro z hz
    obtain ⟨e, _, _, _, _, _, _, hMsp_lab, _, _, _, _, _, _, _⟩ :=
      concretePeelMap_spec hMr_val hMr_chi2 hΓ_cyc (rectInteriorSeedDet M_rim r_rim x.i1) side hside_iff
    have h1 := hMsp_lab (e.symm z)
    rw [Equiv.apply_symm_apply] at h1
    have hmr_none : M_rim.lab (e.symm z).1 = none := h1.symm.trans hz
    by_cases hw_lt : (e.symm z).1.1 < x.M_tr.F
    · have hw_eq : (e.symm z).1 = emb ⟨(e.symm z).1.1, hw_lt⟩ :=
        Fin.ext (hemb ⟨(e.symm z).1.1, hw_lt⟩).symm
      rw [hw_eq, hMr_lab] at hmr_none
      exact hlab_none ⟨(e.symm z).1.1, hw_lt⟩ hmr_none
    · have hgen_lab : ∀ (K : NodeMap) (fs : List (ℕ × ℕ)) (q : ℕ), q < K.F →
          (fs.foldl NodeMap.addEdgeN K).labN q = K.labN q := by
        intro K fs
        induction fs generalizing K with
        | nil => intro _ _; rfl
        | cons e0 fs0 ih0 =>
          intro q hq0
          have hleK : K.F ≤ (K.addEdgeN e0).F := by
            unfold NodeMap.addEdgeN; split_ifs
            · exact Nat.le_add_right K.F 4
            · exact le_rfl
          rw [List.foldl_cons, ih0 (K.addEdgeN e0) q (by wr_omega)]
          unfold NodeMap.addEdgeN; split_ifs
          · rw [surf_addEdge_labN, ite_eq_left hq0]
          · rfl
      have hnew_some : ∀ (k : ℕ) (hk : k ≤ csL.length) (z' : ℕ),
          x.M_tr.F ≤ z' → z' < (((rimChords x.M_tr.F csL).take k).foldl NodeMap.addEdgeN x.M_tr).F →
          (((rimChords x.M_tr.F csL).take k).foldl NodeMap.addEdgeN x.M_tr).labN z' ≠ 0 := by
        obtain ⟨f₂, idx, _, _, _, _, hidx_lab, hcs_eq⟩ := hrc
        intro k
        induction k with
        | zero => intro _ z' h1 h2; simp at h2; wr_omega
        | succ k ih =>
          intro hk z' h1 h2
          rw [NodeMap.foldl_rimChords_take_succ x.M_tr csL (by wr_omega)] at h2 ⊢
          wr_set Mk := ((rimChords x.M_tr.F csL).take k).foldl NodeMap.addEdgeN x.M_tr
          have hlab_cs : ∀ i (hi : i < csL.length), Mk.labN (csL.getD i 0) ≠ 0 := by
            intro i hi
            have hi' : i < x.ω.length := hcsLen ▸ hi
            have hci : csL.getD i 0 = (x.M_tr.faceStep^[idx ⟨i, hi'⟩] f₂).1 := by
              rw [hcs_eq, List.getD_eq_getElem _ _ (by simp [hi'])]; simp
            rw [hgen_lab x.M_tr _ _ (by rw [hci]; exact (x.M_tr.faceStep^[idx ⟨i, hi'⟩] f₂).2), hci]
            simp [NodeMap.labN, hidx_lab ⟨i, hi'⟩, labCode]
          let yEnd := if k + 1 < csL.length then csL.getD (k + 1) 0 else x.M_tr.F + 2
          change (Mk.addEdgeN (csL.getD k 0, yEnd)).labN z' ≠ 0
          change z' < (Mk.addEdgeN (csL.getD k 0, yEnd)).F at h2
          unfold NodeMap.addEdgeN at h2 ⊢
          by_cases hxy : (csL.getD k 0, yEnd).1 < Mk.F ∧ (csL.getD k 0, yEnd).2 < Mk.F
          · rw [dite_eq_left hxy] at h2 ⊢
            rw [surf_addEdge_labN]
            by_cases hzMk : z' < Mk.F
            · rw [ite_eq_left hzMk]; exact ih (by wr_omega) z' h1 hzMk
            · rw [ite_eq_right hzMk]
              have hy_ne0 : Mk.labN yEnd ≠ 0 := by
                dsimp only [yEnd]
                split_ifs with hlt
                · exact hlab_cs (k + 1) hlt
                · exact ih (by wr_omega) (x.M_tr.F + 2) (by wr_omega) (by simpa [yEnd, hlt] using hxy.2)
              have h2' : z' < Mk.F + 4 := h2
              have hx_ne0 := hlab_cs k (by wr_omega)
              split_ifs <;> first | exact hx_ne0 | exact hy_ne0 | wr_omega
          · rw [dite_eq_right hxy] at h2 ⊢
            exact ih (by wr_omega) z' h1 h2
      have hne0 := hnew_some csL.length le_rfl (e.symm z).1.1 (by wr_omega) (by
        rw [List.take_of_length_le (by rw [rimChords_length])]; exact (e.symm z).1.2)
      rw [List.take_of_length_le (by rw [rimChords_length])] at hne0
      have h0 : M_rim.labN (e.symm z).1.1 = 0 := by
        simp [NodeMap.labN, hmr_none, labCode]
      exact absurd h0 hne0
  sep_apply (free_split_le' pRectLab M_sp.F (x.M_tr.F + 4 * x.ω.length) (by wr_omega))
  sep_step from (M_sp, x.embV)
  -- Show `relabelNodeMap M_sp (fun u => x.embV.getD u 0) = rectPeelMapDet M_rim Γ_rect side (fun u => x.embV.getD u 0)`:
  wr_set M_rect := rectPeelMapDet M_rim Γ_rect side (fun u => x.embV.getD u 0)
  have hrect_eq : relabelNodeMap M_sp (fun u => x.embV.getD u 0) = M_rect := by
    unfold M_rect rectPeelMapDet
    have halign : alignCycleBySideDet M_rim.toMap Γ_rect side = C' := by
      unfold alignCycleBySideDet C' Map.alignCycleToSide
      apply List.map_congr_left
      intro c _
      by_cases hc : M_rim.toMap.SameFaceSide Γ_rect (rectInteriorSeedDet M_rim r_rim x.i1) c
      · rw [ite_eq_left ((hside_iff c).mpr hc), ite_eq_left hc]
      · rw [ite_eq_right (fun h => hc ((hside_iff c).mp h)), ite_eq_right hc]
    rw [halign]
  have hrect_toMap : M_sp.toMap = M_rect.toMap :=
    show (relabelNodeMap M_sp fun u => x.embV.getD u 0).toMap = M_rect.toMap from congrArg NodeMap.toMap hrect_eq
  have hrect_F : M_sp.F = M_rect.F := congrArg (fun M => M.F) hrect_eq
  have hfix_nt0 : Assn.list pNT0 (mapT0Table M_sp.toMap) * Assn.free (pNT0 + M_sp.F) (M_rim.F - M_sp.F) =
      Assn.list pNT0 (mapT0Table M_rect.toMap) * Assn.free (pNT0 + M_rect.F) (x.M_tr.F + 4 * x.ω.length - M_rect.F) := by
    rw [hrect_toMap, hFrim_eq]
  have hfix_nt1 : Assn.list pNT1 (mapT1Table M_sp.toMap) * Assn.free (pNT1 + M_sp.F) (M_rim.F - M_sp.F) =
      Assn.list pNT1 (mapT1Table M_rect.toMap) * Assn.free (pNT1 + M_rect.F) (x.M_tr.F + 4 * x.ω.length - M_rect.F) := by
    rw [hrect_toMap, hFrim_eq]
  have hfix_nt2 : Assn.list pNT2 (mapT2Table M_sp.toMap) * Assn.free (pNT2 + M_sp.F) (M_rim.F - M_sp.F) =
      Assn.list pNT2 (mapT2Table M_rect.toMap) * Assn.free (pNT2 + M_rect.F) (x.M_tr.F + 4 * x.ω.length - M_rect.F) := by
    rw [hrect_toMap, hFrim_eq]
  have hfix_nlab : Assn.free (pNLab + M_sp.F) (M_rim.F - M_sp.F) =
      Assn.free (pNLab + M_sp.F) (x.M_tr.F + 4 * x.ω.length - M_sp.F) := by rw [hFrim_eq]
  have hfix_kept : Assn.free (pKept + M_sp.F) (M_rim.F - M_sp.F) =
      Assn.free (pKept + M_sp.F) (x.M_tr.F + 4 * x.ω.length - M_sp.F) := by rw [hFrim_eq]
  have hfix_rlab : Assn.list pRectLab (nodeMapLabTable (relabelNodeMap M_sp fun u => x.embV.getD u 0)) *
      Assn.free (pRectLab + M_sp.F) (x.M_tr.F + 4 * x.ω.length - M_sp.F) =
      Assn.list pRectLab (nodeMapLabTable M_rect) *
      Assn.free (pRectLab + M_rect.F) (x.M_tr.F + 4 * x.ω.length - M_rect.F) := by
    rw [hrect_eq, hrect_F]
  have hfix_tank : Assn.block (pTank + M_rim.F) M_rim.F * Assn.tank (pTank + (M_rim.F + M_rim.F)) x.rTank =
      Assn.block (pTank + (x.M_tr.F + 4 * x.ω.length)) (x.M_tr.F + 4 * x.ω.length) *
      Assn.tank (pTank + (x.M_tr.F + 4 * x.ω.length + (x.M_tr.F + 4 * x.ω.length))) x.rTank := by
    rw [hFrim_eq]
  sep_apply hfix_nt0; sep_apply hfix_nt1; sep_apply hfix_nt2
  sep_apply hfix_nlab; sep_apply hfix_kept; sep_apply hfix_rlab; sep_apply hfix_tank
  have hcost_unp : rectUnpackPeelTablesCost M_rim.F = rectUnpackPeelTablesCost (x.M_tr.F + 4 * x.ω.length) :=
    congrArg rectUnpackPeelTablesCost hFrim_eq
  have hcost_peel : peelMapSideCost M_rim.F Γ_rect.length =
      peelMapSideCost (x.M_tr.F + 4 * x.ω.length) ((x.iR - x.i1) + x.ΦR.length + (x.j1 - x.jR) + x.ΦL.length) := by
    rw [hΓ_len, hFrim_eq]
  have hcost_cor : pcCornersCost argC.snd.2.2.1.length argC.fst.F = pcCornersCost x.ω.length x.M_tr.F := rfl
  have hcost_rel : rectRelabelLabCost M_sp.F ≤ rectRelabelLabCost (x.M_tr.F + 4 * x.ω.length) := by
    dsimp only [rectRelabelLabCost]; wr_omega
  sep_run
  all_goals first
    | exact hFrim_eq
    | exact hm4
    | (rw [← hrect_F]; exact hFrect)
    | (rw [← hrect_F]; wr_omega)
    | exact hside_iff
    | (rw [← hFrim_eq]; exact hside_bin)
    | (dsimp only [argC]; wr_omega)
    | (try dsimp only [bandRectCutCost]; wr_omega)

@[expose] public section

/-- Self-contained deterministic Word-RAM module for Piece 2 (non-vortex cell refinement,
path tracing, boundary cycle, and rectangle cut), with entries `"bandRefineCells"`,
`"bandTraceRail"`, and `"bandCutRect"`. -/
def bandRectMod : Module String :=
  ⟨[("br.pcPeriod", fun _ => pcPeriod),
    ("br.pcKey", fun _ => pcKey),
    ("br.pcStep", fun _ => pcStep),
    ("br.pcChain", fun _ => pcChain),
    ("br.pcScan", fun idx => pcScan (idx "br.pcKey") (idx "br.pcStep") (idx "br.pcChain")),
    ("br.pcCorners", fun idx => pcCorners (idx "br.pcPeriod") (idx "br.pcScan")),
    ("br.pcAddEdge", fun _ => pcAddEdge),
    ("br.pcRimFold", fun idx => pcRimFold (idx "br.pcAddEdge")),
    ("br.scanStep", fun _ => rectScanStep),
    ("br.scanCell", fun idx => rectScanCell (idx "br.scanStep")),
    ("br.refineCell", fun idx => rectRefineCell (idx "br.scanCell") (idx "br.pcAddEdge")),
    ("bandRefineCells", fun idx => rectRefineOrdCells (idx "br.refineCell")),
    ("br.lookupChord", fun _ => rectLookupChord),
    ("bandTraceRail", fun idx => rectTraceRail (idx "br.lookupChord")),
    ("br.walkRimArc", fun _ => rectWalkRimArc),
    ("br.unpackPeel", fun _ => rectUnpackPeelTables),
    ("br.relabelLab", fun _ => rectRelabelLab),
    ("br.traceRelaxFlag", fun _ => traceRelaxFlag),
    ("br.traceSideScan", fun idx => traceSideScan (idx "br.traceRelaxFlag")),
    ("br.markCycleFlags", fun _ => markCycleFlags),
    ("br.alignCycleBySide", fun _ => alignCycleBySideAlgo),
    ("br.collectKeptFlags", fun _ => collectKeptFlags),
    ("br.copyPeeledTables", fun _ => copyPeeledTables),
    ("br.rewirePeelT1", fun _ => rewirePeelT1),
    ("br.peelMapScan", fun idx => peelMapScan
      (idx "br.markCycleFlags") (idx "br.traceSideScan") (idx "br.alignCycleBySide")),
    ("br.peelMapBuild", fun idx => peelMapBuild
      (idx "br.collectKeptFlags") (idx "br.copyPeeledTables") (idx "br.rewirePeelT1")),
    ("br.peelMapSide", fun idx => peelMapSide (idx "br.peelMapScan") (idx "br.peelMapBuild")),
    ("bandCutRect", fun idx => bandRectCutMain
      (idx "br.pcCorners") (idx "br.pcRimFold") (idx "br.walkRimArc")
      (idx "br.unpackPeel") (idx "br.peelMapSide") (idx "br.relabelLab"))]⟩

end

public theorem bandRectMod_noRand : bandRectMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

/-- **P2 deterministic Word-RAM theorem (non-vortex cell refinement):** whenever `bandRectMod` is
placed in a program `p`, `"bandRefineCells"` refines all non-vortex cells `i ≠ center` in place
into `refineOrdCellsDet M cells center` in linear time `O(M.F + |cells|)`. -/
public theorem bandRectMod_refine_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : bandRectMod.Placed p idx) :
    Meets w p (idx "bandRefineCells")
      ((rectRefineOrdCellsSpec w).withCost fun x _ => rectRefineOrdCellsCost x.M.F x.cells.length) := by
  have hAdd := pcAddEdge_meets (w := w) (hpl.get (n := "br.pcAddEdge") (by simp [bandRectMod]; rfl))
  have hStep := rectScanStep_meets (w := w) (hpl.get (n := "br.scanStep") (by simp [bandRectMod]; rfl))
  have hScan := rectScanCell_meets (w := w) (hpl.get (n := "br.scanCell") (by simp [bandRectMod]; rfl)) hStep
  have hRef := rectRefineCell_meets (w := w) (hpl.get (n := "br.refineCell") (by simp [bandRectMod]; rfl)) hScan hAdd
  exact rectRefineOrdCells_meets (w := w) (hpl.get (n := "bandRefineCells") (by simp [bandRectMod]; rfl)) hRef

/-- **P2 deterministic Word-RAM theorem (path tracing):** whenever `bandRectMod` is placed in a
program `p`, `"bandTraceRail"` traces any path `P` (`rails 1` or `rails (m - 2)`) into
`tracePathDet` in linear time `O(|P|)`. -/
public theorem bandRectMod_trace_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : bandRectMod.Placed p idx) :
    Meets w p (idx "bandTraceRail")
      ((rectTraceRailSpec w).withCost fun x _ => rectTraceRailCost x.P.verts.length) := by
  have hLk := rectLookupChord_meets (w := w) (hpl.get (n := "br.lookupChord") (by simp [bandRectMod]; rfl))
  exact rectTraceRail_meets (w := w) (hpl.get (n := "bandTraceRail") (by simp [bandRectMod]; rfl)) hLk

/-- **P2 deterministic Word-RAM theorem (boundary cycle and rectangle cut):** whenever `bandRectMod`
is placed in a program `p`, `"bandCutRect"` carves the boundary cycle, assembles `Γ_rect`, peels
along `Γ_rect`, and relabels into `rectPeelMapDet` in linear time `O(F + |ω| + |Γ_rect|)`. -/
public theorem bandRectMod_cut_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw2 : 2 < 2 ^ w) (hpl : bandRectMod.Placed p idx) :
    Meets w p (idx "bandCutRect")
      ((bandRectCutSpec w).withCost fun x _ => bandRectCutCost x) := by
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hPer := pcPeriod_meets (w := w) (hpl.get (n := "br.pcPeriod") (by simp [bandRectMod]; rfl))
  have hKey := pcKey_meets (w := w) (hpl.get (n := "br.pcKey") (by simp [bandRectMod]; rfl))
  have hStp := pcStep_meets (w := w) (hpl.get (n := "br.pcStep") (by simp [bandRectMod]; rfl))
  have hChn := pcChain_meets (w := w) (hpl.get (n := "br.pcChain") (by simp [bandRectMod]; rfl))
  have hScn := pcScan_meets (w := w) (hpl.get (n := "br.pcScan") (by simp [bandRectMod]; rfl)) hKey hStp hChn
  have hCor := pcCorners_meets (w := w) (hpl.get (n := "br.pcCorners") (by simp [bandRectMod]; rfl)) hPer hScn
  have hAdd := pcAddEdge_meets (w := w) (hpl.get (n := "br.pcAddEdge") (by simp [bandRectMod]; rfl))
  have hRim := pcRimFold_meets (w := w) (hpl.get (n := "br.pcRimFold") (by simp [bandRectMod]; rfl)) hAdd
  have hWlk := rectWalkRimArc_meets (w := w) (hpl.get (n := "br.walkRimArc") (by simp [bandRectMod]; rfl))
  have hUnp := rectUnpackPeelTables_meets (w := w) (hpl.get (n := "br.unpackPeel") (by simp [bandRectMod]; rfl))
  have hRel := rectRelabelLab_meets (w := w) (hpl.get (n := "br.relabelLab") (by simp [bandRectMod]; rfl))
  have hRelax := traceRelaxFlag_meets hw1 (hpl.get (n := "br.traceRelaxFlag") (by simp [bandRectMod]; rfl))
  have hSide := traceSideScan_meets hw1 (hpl.get (n := "br.traceSideScan") (by simp [bandRectMod]; rfl)) hRelax
  have hMark := markCycleFlags_meets hw2 (hpl.get (n := "br.markCycleFlags") (by simp [bandRectMod]; rfl))
  have hAlgn := alignCycleBySide_meets hw2 (hpl.get (n := "br.alignCycleBySide") (by simp [bandRectMod]; rfl))
  have hColl := collectKeptFlags_meets hw2 (hpl.get (n := "br.collectKeptFlags") (by simp [bandRectMod]; rfl))
  have hCopy := copyPeeledTables_meets hw1 (hpl.get (n := "br.copyPeeledTables") (by simp [bandRectMod]; rfl))
  have hRewr := rewirePeelT1_meets hw1 (hpl.get (n := "br.rewirePeelT1") (by simp [bandRectMod]; rfl))
  have hPScn := peelMapScan_meets (hpl.get (n := "br.peelMapScan") (by simp [bandRectMod]; rfl)) hMark hSide hAlgn
  have hPBld := peelMapBuild_meets hw2 (hpl.get (n := "br.peelMapBuild") (by simp [bandRectMod]; rfl)) hColl hCopy hRewr
  have hPeel := peelMapSide_meets (hpl.get (n := "br.peelMapSide") (by simp [bandRectMod]; rfl)) hPScn hPBld
  exact bandRectCutMain_meets (w := w) (hpl.get (n := "bandCutRect") (by simp [bandRectMod]; rfl))
    hCor hRim hWlk hUnp hPeel hRel

end MinorDecomp
