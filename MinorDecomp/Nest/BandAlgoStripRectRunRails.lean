/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoStripRectRunCutFacts
public import MinorDecomp.Nest.BandAlgoStripRectRunLen
public import MinorDecomp.Nest.BandAlgoStripRectRunDecode
public import MinorDecomp.Nest.BandAlgoPasteTwo
public import MinorDecomp.Nest.L107ChildPeelLabN
import MinorDecomp.Nest.BandAlgoLetterHandleRunCropMath
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The paths phase of the rectangle of a strip: `bandStripRectRails`

The third part of `bandStripRect` gets the traced map ready for the cut. It copies the tables of
the traced map out of the tables of the refinement into slots with room for the boundary cycle, and
traces path `8 n - 2` and path `1`, read backwards, through the traced map (`rectTraceRail`). The
flags of the two traced paths go into the slot of the boundary of the rectangle, at the places where
`bandRectCutMain` wants them: after the `iR - i1` flags of the boundary cycle arc on the boundary
`XQ`, and after the `j1 - jR` flags of the boundary cycle arc on the boundary `YQd`. The number of
vertices of each path is read from the words of the paths in `G` (`bandRectTxLen`).

The phase uses slots `44` to `51`: the tables of the traced map with room `S` (slots `44` to `47`),
the nodes of the two traced paths (slots `48` and `49`), the boundary (slot `50`), and the numbers
`[|nds R|, |nds L|, F]` (slot `51`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Copy the tables of the traced map and trace the two paths, in the slots of `S` words from
`b`. -/
wram_def bandStripRectRails (txLen copy trace : ℕ) (nn, b, S) {
  F := mem[b + 40 * S]
  pT0 := mem[b + 40 * S + 2]
  pT1 := mem[b + 40 * S + 3]
  pT2 := mem[b + 40 * S + 4]
  pLb := mem[b + 40 * S + 5]
  pCh := mem[b + 40 * S + 8]
  pIsN := mem[b + 40 * S + 9]
  pEC := mem[b + 40 * S + 10]
  r := copy(pT0, b + 44 * S, F)
  r := copy(pT1, b + 45 * S, F)
  r := copy(pT2, b + 46 * S, F)
  r := copy(pLb, b + 47 * S, F)
  i1 := mem[b + 23 * S + 4]
  iR := mem[b + 23 * S + 5]
  jR := mem[b + 23 * S + 6]
  j1 := mem[b + 23 * S + 7]
  oR := txLen(b + 3 * S, 8 * nn - 2)
  lR := mem[b + 3 * S + oR]
  oL := txLen(b + 3 * S, 1)
  lL := mem[b + 3 * S + oL]
  nR := trace(b + 19 * S, lR, b + 20 * S, pIsN, pEC, pCh, b + 50 * S + (iR - i1), b + 48 * S)
  nL := trace(b + 21 * S, lL, b + 22 * S, pIsN, pEC, pCh,
    b + 50 * S + (iR - i1) + (nR - 1) + (j1 - jR), b + 49 * S)
  mem[b + 51 * S] := nR
  mem[b + 51 * S + 1] := nL
  mem[b + 51 * S + 2] := F
  return 0
}

/-- The cost of the paths phase: linear in the unit. -/
def bandStripRectRailsCost (x : BandStripRectInput) : ℕ := 4000 * x.unit

/-- The descriptor of the refinement, with the traced map for the refined map. -/
def bandStripRectRailsDesc (x : BandStripRectInput) (g : x.Guards) (po : LhRunRefOnePtrs) :
    List ℕ :=
  [(x.MtrG g.hOut).F, (BandStripRectInput.cellsTrG g).length, po.pT0, po.pT1, po.pT2, po.pLb,
    po.pFA, po.pFB, po.pCh, po.pIsNode, po.pEdgeCell]

/-- **The spec of the paths phase.** The pre owns the words of the paths in `G`, the pulled paths
and the boundary places from the decode phase, the tables of the refinement with their descriptor at
slot `40`, and slots `44` to `51`. The post gives the tables of the traced map with room `S`, the
nodes of the two traced paths, the boundary slot with the flags of the traced paths at their
places, and the numbers `[|nds R|, |nds L|, F]`. It keeps the descriptor and the faces `A` of the
refined cells, which the filter of the cells reads later. -/
def bandStripRectRailsSpec (w : ℕ) : Spec BandStripRectInput where
  pre := fun x args =>
    let S := 8 * x.unit
    ⨆ (b : ℕ) (g : x.Guards) (po : LhRunRefOnePtrs),
      ⌜args = [x.n, b, S] ∧ BandStripFacts x ∧ po.pDesc = b + 40 * S ∧
        po.Fits x.Sst.graph (x.sp.R_st.map.rimFold (x.cs1G g.hOut))
          (BandStripRectInput.cellsTrG g) w ∧
        b + 52 * S < 2 ^ w⌝ *
      Assn.list (b + 3 * S) (Transaction.mk x.rect.rails_S).encode *
      Assn.list (b + 19 * S) x.pullR.verts * Assn.list (b + 20 * S) x.pullR.edges *
      Assn.list (b + 21 * S) x.pullL.verts * Assn.list (b + 22 * S) x.pullL.edges *
      Assn.list (b + 23 * S) [x.rect.x1, x.rect.xR, x.rect.yR, x.rect.y1, x.i1, x.iR, x.jR, x.j1] *
      lhRunRefOneTabs x.Sst.graph (x.sp.R_st.map.rimFold (x.cs1G g.hOut))
        (BandStripRectInput.cellsTrG g) po *
      Assn.free (b + 44 * S) (8 * S)
  post := fun x args ret =>
    let S := 8 * x.unit
    ⨆ (b : ℕ) (g : x.Guards) (po : LhRunRefOnePtrs),
      ⌜args = [x.n, b, S] ∧ ret = 0 ∧ po.pDesc = b + 40 * S ∧
        po.Fits x.Sst.graph (x.sp.R_st.map.rimFold (x.cs1G g.hOut))
          (BandStripRectInput.cellsTrG g) w⌝ *
      Assn.list (b + 3 * S) (Transaction.mk x.rect.rails_S).encode *
      Assn.list (b + 19 * S) x.pullR.verts * Assn.list (b + 20 * S) x.pullR.edges *
      Assn.list (b + 21 * S) x.pullL.verts * Assn.list (b + 22 * S) x.pullL.edges *
      Assn.list (b + 23 * S) [x.rect.x1, x.rect.xR, x.rect.yR, x.rect.y1, x.i1, x.iR, x.jR, x.j1] *
      Assn.list (b + 40 * S) (bandStripRectRailsDesc x g po) *
      Assn.list po.pFA (BandStripRectInput.faceAsG g) *
      Assn.list (b + 44 * S) (tab S (x.MtrG g.hOut).t0N) *
      Assn.list (b + 45 * S) (tab S (x.MtrG g.hOut).t1N) *
      Assn.list (b + 46 * S) (tab S (x.MtrG g.hOut).t2N) *
      Assn.list (b + 47 * S) (tab S (x.MtrG g.hOut).labN) *
      Assn.list (b + 48 * S) (BandStripRectInput.trRG g).2 *
      Assn.list (b + 49 * S) (BandStripRectInput.trLG g).2 *
      Assn.free (b + 50 * S) (x.iR - x.i1) *
      Assn.list (b + 50 * S + (x.iR - x.i1)) (BandStripRectInput.trRG g).1 *
      Assn.free (b + 50 * S + (x.iR - x.i1) + (BandStripRectInput.trRG g).1.length)
        (x.j1 - x.jR) *
      Assn.list (b + 50 * S + (x.iR - x.i1) + (BandStripRectInput.trRG g).1.length +
        (x.j1 - x.jR)) (BandStripRectInput.trLG g).1 *
      Assn.list (b + 51 * S) [(BandStripRectInput.trRG g).2.length,
        (BandStripRectInput.trLG g).2.length, (x.MtrG g.hOut).F]

end

/-! ### Facts for the proof -/

public section

namespace BandStripRectInput

variable {x : BandStripRectInput}

/-- **The tables of the refinement**, with the traced map for the refined map (`refine_M`) and
`faceAsG` for its faces `A` (`refine_faceAs`). -/
theorem refOneTabs_split (g : x.Guards) (po : LhRunRefOnePtrs) :
    lhRunRefOneTabs x.Sst.graph (x.sp.R_st.map.rimFold (x.cs1G g.hOut)) (cellsTrG g) po =
      Assn.list po.pDesc [(x.MtrG g.hOut).F, (cellsTrG g).length, po.pT0, po.pT1, po.pT2,
        po.pLb, po.pFA, po.pFB, po.pCh, po.pIsNode, po.pEdgeCell] *
      Assn.list po.pT0 (mapT0Table (x.MtrG g.hOut).toMap) *
      Assn.list po.pT1 (mapT1Table (x.MtrG g.hOut).toMap) *
      Assn.list po.pT2 (mapT2Table (x.MtrG g.hOut).toMap) *
      Assn.list po.pLb (nodeMapLabEnc (x.MtrG g.hOut)) *
      Assn.list po.pFA (faceAsG g) *
      Assn.list po.pFB (letterRefineDet (x.sp.R_st.map.rimFold (x.cs1G g.hOut)) (cellsTrG g)).faceBs *
      Assn.list po.pCh (lcRefineChordTabDet (x.sp.R_st.map.rimFold (x.cs1G g.hOut)).F
        (x.MtrG g.hOut) (cellsTrG g) (cellsTrG g).length) *
      Assn.list po.pIsNode (lcNodeMaskDet (x.MtrG g.hOut) x.Sst.graph.n) *
      Assn.list po.pEdgeCell (lcEdgeCellTabDet (cellsTrG g) x.Sst.graph.m) := by
  unfold lhRunRefOneTabs LhRunRefOnePtrs.desc
  dsimp only
  rw [refine_M g, refine_faceAs g]

/-- Path `k` in `G` has as many vertices as path `k` of the program, and the words of the paths in
`G` give it after the first `k` paths (`bandRect_tx_getD_len`). -/
theorem railsS_len (k : ℕ) (hk : k < 8 * x.n) :
    (Transaction.mk x.rect.rails_S).encode.getD
        (1 + ((x.rect.rails_S.take k).flatMap Path.encode).length) 0 =
      (x.railsG.getD k ⟨[], []⟩).verts.length := by
  have hl : k < x.rect.rails_S.length := by
    rw [rect_rails_S, rect_rails_g, List.length_map, railsG_length]; exact hk
  rw [bandRect_tx_getD_len _ hl]
  have hk' : k < x.railsG.length := by rw [railsG_length]; exact hk
  rw [List.getD_eq_getElem _ _ hk']
  simp only [rect_rails_S, rect_rails_g, List.getElem_map, List.length_map]

/-- There are `8 n` paths in `G`. -/
theorem railsS_length : x.rect.rails_S.length = 8 * x.n := by
  rw [rect_rails_S, rect_rails_g, List.length_map, railsG_length]

/-- The pulled path `8 n - 2` has the vertices of path `8 n - 2`. -/
theorem pullR_len : x.pullR.verts.length = (x.railsG.getD (8 * x.n - 2) ⟨[], []⟩).verts.length := by
  simp [pullR, pullPath, railR]

/-- The pulled path `1`, read backwards, has the vertices of path `1`. -/
theorem pullL_len : x.pullL.verts.length = (x.railsG.getD 1 ⟨[], []⟩).verts.length := by
  simp [pullL, pullPath, rail1, Path.reverse]

end BandStripRectInput

/-- The words of path `r` of a written transaction start before its end. -/
theorem bandRect_tx_len_lt (Ps : List Path) {r : ℕ} (hr : r < Ps.length) :
    1 + ((Ps.take r).flatMap Path.encode).length < (Transaction.mk Ps).encode.length := by
  have e : Ps.flatMap Path.encode = (Ps.take r).flatMap Path.encode ++
      (Ps[r].encode ++ (Ps.drop (r + 1)).flatMap Path.encode) := by
    conv_lhs => rw [← List.take_append_drop r Ps, List.drop_eq_getElem_cons hr]
    simp only [List.flatMap_append, List.flatMap_cons]
  simp only [Transaction.encode, List.length_cons, e, List.length_append, Path.encode, encList]
  wr_omega

/-- A free block is named by its start and its length. -/
theorem bandRect_free_congr (p q n k : ℕ) (hp : p = q) (hn : n = k) :
    Assn.free p n = Assn.free q k := by
  subst hp hn; rfl

/-- A list is named by its start. -/
theorem bandRect_list_congr (p q : ℕ) (l : List ℕ) (hp : p = q) :
    Assn.list p l = Assn.list q l := by
  subst hp; rfl

/-- Two free blocks side by side are one free block. -/
theorem bandRect_free_join (p q n k : ℕ) (hq : q = p + n) :
    Assn.free p n * Assn.free q k = Assn.free p (n + k) := by
  subst hq; rw [Assn.free_add']

end

open BandStripRectInput in
set_option maxHeartbeats 16000000 in
public theorem bandStripRectRails_meets {w : ℕ} {p : Program} {fn txLen copy trace : ℕ}
    (hp : p.procs[fn]? = some (bandStripRectRails txLen copy trace))
    (hTx : Meets w p txLen ((bandRectTxLenSpec w).withCost fun x _ => 50 * x.2 + 20))
    (hCp : Meets w p copy ((bandCopySpec w).withCost fun x _ => 40 * x.1.length + 20))
    (hTr : Meets w p trace ((rectTraceRailSpec w).withCost fun x _ =>
      rectTraceRailCost x.P.verts.length)) :
    Meets w p fn ((bandStripRectRailsSpec w).withCost fun x _ => bandStripRectRailsCost x) := by
  sep_enter x with g h hpo hfits hb
  dsimp only [bandStripRectRailsCost] at *
  wr_set S := 8 * x.unit with hS
  have cf := cutFacts_of h
  have hU0 := unit_eq (x := x)
  have hRw := R_words (x := x)
  have hsl := Sst_sites_length (x := x)
  have hmF := mtr_F_le h g
  have pf := pull_facts h
  obtain ⟨hlR2, hlR1, hRF, hRn⟩ := cf.trR g
  obtain ⟨hlL2, hlL1, hLF, hLn⟩ := cf.trL g
  obtain ⟨hi, hiX, hj, hjY⟩ := banks_of h
  have hn1 := h.hn
  have hvR := rail_verts_le h (8 * x.n - 2) (by wr_omega)
  have hvL := rail_verts_le h 1 (by wr_omega)
  have hpR := pullR_len (x := x)
  have hpL := pullL_len (x := x)
  have hf := hfits
  simp only [LhRunRefOnePtrs.Fits, refine_M g] at hf
  obtain ⟨hfD, hfT0, hfT1, hfT2, hfLb, hfFA, hfFB, hfCh, hfIN, hfEC⟩ := hf
  sep_apply (refOneTabs_split g po)
  rw [hpo]
  have hsplit : Assn.free (b + 44 * S) (8 * S) =
      Assn.free (b + 44 * S) S * Assn.free (b + 45 * S) S * Assn.free (b + 46 * S) S *
      Assn.free (b + 47 * S) S * Assn.free (b + 48 * S) S * Assn.free (b + 49 * S) S *
      Assn.free (b + 50 * S) S * Assn.free (b + 51 * S) S := by
    conv_lhs => rw [bandRect_free_slots, bandRect_free_slots, bandRect_free_slots,
      bandRect_free_slots, bandRect_free_slots, bandRect_free_slots, bandRect_free_slots]
    simp only [Nat.reduceAdd, one_mul, mul_assoc]
  sep_apply hsplit
  -- Read the descriptor.
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hF hpT0 hpT1 hpT2 hpLb
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpCh hpIsN hpEC
  subst hF hpT0 hpT1 hpT2 hpLb hpCh hpIsN hpEC
  -- Copy the tables of the traced map, with room `S`.
  have hl0 := mapT0Table_length (x.MtrG g.hOut).toMap
  have hl1 := mapT1Table_length (x.MtrG g.hOut).toMap
  have hl2 := mapT2Table_length (x.MtrG g.hOut).toMap
  have hl3 := nodeMapLabEnc_length (x.MtrG g.hOut)
  have hMS : (x.MtrG g.hOut).F ≤ S := by wr_omega
  sep_apply (show Assn.list po.pT0 (mapT0Table (x.MtrG g.hOut).toMap) =
    Assn.list po.pT0 (mapT0Table (x.MtrG g.hOut).toMap ++ []) by rw [List.append_nil])
  sep_step from (mapT0Table (x.MtrG g.hOut).toMap, ([] : List ℕ), S)
  sep_apply (show Assn.list po.pT1 (mapT1Table (x.MtrG g.hOut).toMap) =
    Assn.list po.pT1 (mapT1Table (x.MtrG g.hOut).toMap ++ []) by rw [List.append_nil])
  sep_step from (mapT1Table (x.MtrG g.hOut).toMap, ([] : List ℕ), S)
  sep_apply (show Assn.list po.pT2 (mapT2Table (x.MtrG g.hOut).toMap) =
    Assn.list po.pT2 (mapT2Table (x.MtrG g.hOut).toMap ++ []) by rw [List.append_nil])
  sep_step from (mapT2Table (x.MtrG g.hOut).toMap, ([] : List ℕ), S)
  sep_apply (show Assn.list po.pLb (nodeMapLabEnc (x.MtrG g.hOut)) =
    Assn.list po.pLb (nodeMapLabEnc (x.MtrG g.hOut) ++ []) by rw [List.append_nil])
  sep_step from (nodeMapLabEnc (x.MtrG g.hOut), ([] : List ℕ), S)
  sep_apply (show Assn.list (b + 44 * S) (mapT0Table (x.MtrG g.hOut).toMap ++
      List.replicate (S - (mapT0Table (x.MtrG g.hOut).toMap).length) 0) =
      Assn.list (b + 44 * S) (tab S (x.MtrG g.hOut).t0N) by
    rw [hl0, tab_t0N_eq_append_free _ hMS])
  sep_apply (show Assn.list (b + 45 * S) (mapT1Table (x.MtrG g.hOut).toMap ++
      List.replicate (S - (mapT1Table (x.MtrG g.hOut).toMap).length) 0) =
      Assn.list (b + 45 * S) (tab S (x.MtrG g.hOut).t1N) by
    rw [hl1, tab_t1N_eq_append_free _ hMS])
  sep_apply (show Assn.list (b + 46 * S) (mapT2Table (x.MtrG g.hOut).toMap ++
      List.replicate (S - (mapT2Table (x.MtrG g.hOut).toMap).length) 0) =
      Assn.list (b + 46 * S) (tab S (x.MtrG g.hOut).t2N) by
    rw [hl2, tab_t2N_eq_append_free _ hMS])
  sep_apply (show Assn.list (b + 47 * S) (nodeMapLabEnc (x.MtrG g.hOut) ++
      List.replicate (S - (nodeMapLabEnc (x.MtrG g.hOut)).length) 0) =
      Assn.list (b + 47 * S) (tab S (x.MtrG g.hOut).labN) by
    rw [hl3, tab_labN_eq_append_free _ hMS])
  -- The boundary places of the two paths.
  sep_step
  sep_step
  sep_step
  sep_step
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hi1 hiR hjR hj1
  subst hi1 hiR hjR hj1
  -- The numbers of vertices of the two paths.
  have hRS := railsS_length (x := x)
  have hRE := rails_S_encode_length h
  have hoRl := bandRect_tx_len_lt x.rect.rails_S (r := 8 * x.n - 2) (by wr_omega)
  have hoLl := bandRect_tx_len_lt x.rect.rails_S (r := 1) (by wr_omega)
  sep_step from (x.rect.rails_S, 8 * x.n - 2)
  subst hoR
  sep_step
  have hlR' : lR = x.pullR.verts.length := by
    rw [hlR, ← List.getD_eq_getElem _ 0, railsS_len _ (by wr_omega), hpR]
  subst hlR'
  sep_step from (x.rect.rails_S, 1)
  subst hoL
  sep_step
  have hlL' : lL = x.pullL.verts.length := by
    rw [hlL, ← List.getD_eq_getElem _ 0, railsS_len _ (by wr_omega), hpL]
  subst hlL'
  -- Trace path `8 n - 2` into the boundary slot.
  have hNL := bandRect_nodeMask_length (x.MtrG g.hOut) x.Sst.graph.n
  have hEL := bandRect_edgeCellTab_length (cellsTrG g) x.Sst.graph.m
  have hCL := lcRefineChordTabDet_length (x.sp.R_st.map.rimFold (x.cs1G g.hOut)).F
    (x.MtrG g.hOut) (cellsTrG g) (cellsTrG g).length
  have hcpos : 0 < (cellsTrG g).length := by simp [cellsTrG]
  have hEC := bandRect_edgeCellTab_lt (cellsTrG g) x.Sst.graph.m hcpos
  obtain ⟨⟨hRe, hRv, hRe2⟩, ⟨hLe, hLv, hLe2⟩⟩ := pf
  have hVR : ∀ v ∈ x.pullR.verts, v < (lcNodeMaskDet (x.MtrG g.hOut) x.Sst.graph.n).length := by
    intro v hv; rw [hNL]; exact hRv v hv
  have hER : ∀ e ∈ x.pullR.edges, e < (lcEdgeCellTabDet (cellsTrG g) x.Sst.graph.m).length ∧
      10 * (lcEdgeCellTabDet (cellsTrG g) x.Sst.graph.m).getD e 0 + 10 ≤
        (lcRefineChordTabDet (x.sp.R_st.map.rimFold (x.cs1G g.hOut)).F (x.MtrG g.hOut)
          (cellsTrG g) (cellsTrG g).length).length := by
    intro e he; rw [hEL, hCL]; have := hEC e; exact ⟨hRe2 e he, by wr_omega⟩
  have hVL : ∀ v ∈ x.pullL.verts, v < (lcNodeMaskDet (x.MtrG g.hOut) x.Sst.graph.n).length := by
    intro v hv; rw [hNL]; exact hLv v hv
  have hEL' : ∀ e ∈ x.pullL.edges, e < (lcEdgeCellTabDet (cellsTrG g) x.Sst.graph.m).length ∧
      10 * (lcEdgeCellTabDet (cellsTrG g) x.Sst.graph.m).getD e 0 + 10 ≤
        (lcRefineChordTabDet (x.sp.R_st.map.rimFold (x.cs1G g.hOut)).F (x.MtrG g.hOut)
          (cellsTrG g) (cellsTrG g).length).length := by
    intro e he; rw [hEL, hCL]; have := hEC e; exact ⟨hLe2 e he, by wr_omega⟩
  sep_apply (bandRect_free_take (b + 50 * S) S (x.iR - x.i1) (by wr_omega))
  sep_apply (bandRect_free_take (b + 50 * S + (x.iR - x.i1)) (S - (x.iR - x.i1))
    x.pullR.verts.length (by wr_omega))
  sep_apply (bandRect_free_take (b + 48 * S) S x.pullR.verts.length (by wr_omega))
  sep_step from (⟨x.pullR, lcNodeMaskDet (x.MtrG g.hOut) x.Sst.graph.n,
    lcEdgeCellTabDet (cellsTrG g) x.Sst.graph.m,
    lcRefineChordTabDet (x.sp.R_st.map.rimFold (x.cs1G g.hOut)).F (x.MtrG g.hOut) (cellsTrG g)
      (cellsTrG g).length⟩ : RectTraceRailInput)
  rw [trace_R h g] at *
  subst hnR
  have hn1' : (trRG g).2.length - 1 = (trRG g).1.length := by wr_omega
  -- The room of the boundary after the flags of path `8 n - 2`.
  sep_apply (bandRect_free_join (b + 50 * S + (x.iR - x.i1) + (trRG g).1.length)
    (b + 50 * S + (x.iR - x.i1) + x.pullR.verts.length)
    (x.pullR.verts.length - (trRG g).1.length) (S - (x.iR - x.i1) - x.pullR.verts.length)
    (by wr_omega))
  sep_apply (bandRect_free_congr (b + 50 * S + (x.iR - x.i1) + (trRG g).1.length)
    (b + 50 * S + (x.iR - x.i1) + ((trRG g).2.length - 1))
    (x.pullR.verts.length - (trRG g).1.length + (S - (x.iR - x.i1) - x.pullR.verts.length))
    (S - (x.iR - x.i1) - (trRG g).1.length) (by wr_omega) (by wr_omega))
  sep_apply (bandRect_free_take (b + 50 * S + (x.iR - x.i1) + ((trRG g).2.length - 1))
    (S - (x.iR - x.i1) - (trRG g).1.length) (x.j1 - x.jR) (by wr_omega))
  sep_apply (bandRect_free_take
    (b + 50 * S + (x.iR - x.i1) + ((trRG g).2.length - 1) + (x.j1 - x.jR))
    (S - (x.iR - x.i1) - (trRG g).1.length - (x.j1 - x.jR)) x.pullL.verts.length (by wr_omega))
  sep_apply (bandRect_free_take (b + 49 * S) S x.pullL.verts.length (by wr_omega))
  have hfit1 : b + 50 * S + (x.iR - x.i1) + ((trRG g).2.length - 1) + (x.j1 - x.jR) +
      x.pullL.verts.length < 2 ^ w := by wr_omega
  have hfit2 : b + 49 * S + x.pullL.verts.length < 2 ^ w := by wr_omega
  have hfit3 : b + 21 * S + x.pullL.verts.length < 2 ^ w := by wr_omega
  have hfit4 : b + 22 * S + x.pullL.edges.length < 2 ^ w := by wr_omega
  -- Trace path `1`, read backwards, after the room of the boundary cycle arc on `YQd`.
  sep_step from (⟨x.pullL, lcNodeMaskDet (x.MtrG g.hOut) x.Sst.graph.n,
    lcEdgeCellTabDet (cellsTrG g) x.Sst.graph.m,
    lcRefineChordTabDet (x.sp.R_st.map.rimFold (x.cs1G g.hOut)).F (x.MtrG g.hOut) (cellsTrG g)
      (cellsTrG g).length⟩ : RectTraceRailInput)
  rw [trace_L h g] at *
  subst hnL
  -- The numbers of the two traces and of the flags.
  sep_apply (bandRect_free_take (b + 51 * S) S 3 (by wr_omega))
  sep_step
  sep_step
  sep_step
  sep_apply (bandRect_free_congr (b + 50 * S + (x.iR - x.i1) + ((trRG g).2.length - 1))
    (b + 50 * S + (x.iR - x.i1) + (trRG g).1.length) (x.j1 - x.jR) (x.j1 - x.jR)
    (by wr_omega) rfl)
  sep_apply (bandRect_list_congr (b + 50 * S + (x.iR - x.i1) + ((trRG g).2.length - 1) +
      (x.j1 - x.jR)) (b + 50 * S + (x.iR - x.i1) + (trRG g).1.length + (x.j1 - x.jR))
    (trLG g).1 (by wr_omega))
  dsimp only [rectTraceRailCost]
  sep_run

end MinorDecomp
