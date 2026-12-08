/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunCropMath
public import MinorDecomp.Nest.BandAlgoGlueRefine
public import MinorDecomp.Nest.BandAlgoGlueCells
public import MinorDecomp.Nest.BandAlgoLayersCycleProcs
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Refining the cells of one map: `bandRefineMap`

The band programs refine each non-vortex cell of a map before they cut it into pieces
(`letterRefineDet`). The map comes in plain tables (`mapT0Table`, …, `nodeMapLabEnc`) and its cells
in flat arrays. Here we compute the refined map and its lookup tables, in the form
`lhRunRefOneTabs` that the later stages read. Nothing here depends on the band, so the crosscap
and planar programs can call `bandRefineMap` too.

`bandRefineMap` takes a heap pointer `hp` with `bandRefineMapSpace` free words. It writes the
descriptor at `hp`, copies the tables of the map into tables with room for the refinement, writes
the codes of the terminals, and calls `"bandRefineCells"` (`rectRefineOrdCells`, with no cell as the
center). Then it writes the faces and chords of each cell (`lcRefineTabs`), the mask of the nodes
(`lcNodeMask`) and the cell of each edge (`lcEdgeCellTab`). The refined tables stay where they
were refined: their first `F` words are the plain tables of the refined map.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Refine the cells of the map with plain tables at `pT0`, `pT1`, `pT2`, `pLb` and `F` flags,
whose `nc` cells have the arrays at `pFace`, `pNp`, `pPF`, `pPO`, `pEF`, `pEO`. The tables of the
result start at `hp`. Return the number of flags of the refined map. -/
wram_def bandRefineMap (copyOff portCodes refineCells refineTabs nodeMask edgeCellTab : ℕ)
    (pT0, pT1, pT2, pLb, F, nc, pFace, pNp, pPF, pPO, pEF, pEO, gn, gm, hp) {
  cap := F + 12 * nc
  qT0 := hp + 11
  qT1 := qT0 + cap
  qT2 := qT1 + cap
  qLb := qT2 + cap
  qFA := qLb + cap
  qFB := qFA + nc
  qCh := qFB + nc
  qNode := qCh + 10 * nc
  qEC := qNode + gn
  qC0 := qEC + gm
  qC1 := qC0 + nc
  qC2 := qC1 + nc
  qTmp := qC2 + nc
  r := copyOff(pT0, 0, qT0, 0, F)
  r := copyOff(pT1, 0, qT1, 0, F)
  r := copyOff(pT2, 0, qT2, 0, F)
  r := copyOff(pLb, 0, qLb, 0, F)
  r := portCodes(pNp, pPF, pPO, nc, qC0, qC1, qC2)
  F2 := refineCells(qT0, qT1, qT2, qLb, F, nc, nc, pFace, pNp, qC0, qC1, qC2, qTmp)
  r := refineTabs(F, nc, nc, pFace, pNp, pPF, pPO, qLb, qFA, qFB, qCh)
  r := nodeMask(qLb, F2, gn, qNode)
  r := edgeCellTab(pEF, pEO, nc, qEC, gm)
  mem[hp] := F2
  mem[hp + 1] := nc
  mem[hp + 2] := qT0
  mem[hp + 3] := qT1
  mem[hp + 4] := qT2
  mem[hp + 5] := qLb
  mem[hp + 6] := qFA
  mem[hp + 7] := qFB
  mem[hp + 8] := qCh
  mem[hp + 9] := qNode
  mem[hp + 10] := qEC
  return F2
}

/-- The input of `bandRefineMap`: the graph `G`, the map `M` and its cells. -/
structure BandRefineMapInput where
  G : Graph
  M : NodeMap
  cells : List Cell

/-- **The facts that `bandRefineMap` needs.** The map is valid. Each cell has distinct terminals, at
most three of them, which appear in order around its face, and they are vertices of `G`. The
faces of two cells are not the same face. -/
structure BandRefineMapFacts (x : BandRefineMapInput) : Prop where
  hM : x.M.IsValid
  hcells : ∀ c ∈ x.cells, c.ports.Nodup ∧ c.ports.length ≤ 3 ∧
    ∃ h : c.face < x.M.F, x.M.AppearsAround ⟨c.face, h⟩ c.ports
  hdisj : ∀ i j : Fin x.cells.length, i ≠ j →
    ∀ (hi : x.cells[i].face < x.M.F) (hj : x.cells[j].face < x.M.F),
      ¬ x.M.SameFace ⟨x.cells[i].face, hi⟩ ⟨x.cells[j].face, hj⟩
  hports : ∀ c ∈ x.cells, ∀ a ∈ c.ports, a < x.G.n

/-- The words that `bandRefineMap` uses from `hp`: the descriptor, four tables with room for the
refinement, and the arrays of the cells, of the nodes and of the edges. -/
def bandRefineMapSpace (x : BandRefineMapInput) : ℕ :=
  4 * x.M.F + 66 * x.cells.length + x.G.n + x.G.m + 11

/-- The cost of `bandRefineMap`: linear in the flags, the cells, and the edges of the cells. -/
def bandRefineMapCost (x : BandRefineMapInput) : ℕ :=
  1000 * x.M.F + 4000 * x.cells.length + 70 * (x.cells.map Cell.edges).flatten.length + 1000

/-- **The spec of `bandRefineMap`.** The pre owns the plain tables of `M`, the arrays of its cells,
and `bandRefineMapSpace x` free words at `hp`. The post keeps these tables and owns the tables
`lhRunRefOneTabs` of the refined map, with the descriptor at `hp`. -/
def bandRefineMapSpec (w : ℕ) : Spec BandRefineMapInput where
  pre := fun x args =>
    let nc := x.cells.length
    let ps := x.cells.map Cell.ports
    let es := x.cells.map Cell.edges
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLb : ℕ) (pFace : ℕ) (pNp : ℕ) (pPF : ℕ) (pPO : ℕ)
      (pEF : ℕ) (pEO : ℕ) (hp : ℕ),
      ⌜args = [pT0, pT1, pT2, pLb, x.M.F, nc, pFace, pNp, pPF, pPO, pEF, pEO, x.G.n, x.G.m,
          hp] ∧
        BandRefineMapFacts x ∧
        pT0 + x.M.F < 2 ^ w ∧ pT1 + x.M.F < 2 ^ w ∧ pT2 + x.M.F < 2 ^ w ∧
        pLb + x.M.F < 2 ^ w ∧ pFace + nc < 2 ^ w ∧ pNp + nc < 2 ^ w ∧
        pPF + ps.flatten.length < 2 ^ w ∧ pPO + nc + 1 < 2 ^ w ∧
        pEF + es.flatten.length < 2 ^ w ∧ pEO + nc + 1 < 2 ^ w ∧
        hp + bandRefineMapSpace x < 2 ^ w ∧ 16 < 2 ^ w⌝ *
      Assn.list pT0 (mapT0Table x.M.toMap) * Assn.list pT1 (mapT1Table x.M.toMap) *
      Assn.list pT2 (mapT2Table x.M.toMap) * Assn.list pLb (nodeMapLabEnc x.M) *
      Assn.list pFace (x.cells.map Cell.face) *
      Assn.list pNp (x.cells.map fun c => c.ports.length) *
      Assn.list pPF ps.flatten * Assn.list pPO (csrListOffs ps) *
      Assn.list pEF es.flatten * Assn.list pEO (csrListOffs es) *
      Assn.free hp (bandRefineMapSpace x)
  post := fun x args ret =>
    let nc := x.cells.length
    let ps := x.cells.map Cell.ports
    let es := x.cells.map Cell.edges
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLb : ℕ) (pFace : ℕ) (pNp : ℕ) (pPF : ℕ) (pPO : ℕ)
      (pEF : ℕ) (pEO : ℕ) (hp : ℕ) (po : LhRunRefOnePtrs),
      ⌜args = [pT0, pT1, pT2, pLb, x.M.F, nc, pFace, pNp, pPF, pPO, pEF, pEO, x.G.n, x.G.m,
          hp] ∧
        ret = (letterRefineDet x.M x.cells).M.F ∧ po.pDesc = hp ∧
        po.Fits x.G x.M x.cells w⌝ *
      Assn.list pT0 (mapT0Table x.M.toMap) * Assn.list pT1 (mapT1Table x.M.toMap) *
      Assn.list pT2 (mapT2Table x.M.toMap) * Assn.list pLb (nodeMapLabEnc x.M) *
      Assn.list pFace (x.cells.map Cell.face) *
      Assn.list pNp (x.cells.map fun c => c.ports.length) *
      Assn.list pPF ps.flatten * Assn.list pPO (csrListOffs ps) *
      Assn.list pEF es.flatten * Assn.list pEO (csrListOffs es) *
      lhRunRefOneTabs x.G x.M x.cells po

end

/-- A block of words holds no debt, so the end of a body may drop it. -/
private instance bandRM_affine_block {a n : ℕ} : Affine (Assn.block a n) :=
  ⟨Assn.noDebt_block a n⟩

/-- The refinement adds at most `12` flags for each cell. -/
private theorem bandRefine_cellBase_le (F0 : ℕ) (cells : List Cell) (center : ℕ) :
    ∀ k, lcRefineCellBase F0 cells center k ≤ F0 + 12 * k := by
  intro k
  induction k with
  | zero => rw [lcRefineCellBase_zero]; wr_omega
  | succ k ih =>
    rw [lcRefineCellBase_succ]
    split_ifs
    · wr_omega
    · simp only []
      split_ifs <;> wr_omega

/-- Cut the first `a` words off a free block that ends at `e`. -/
private theorem bandRM_split {p e : ℕ} (a q : ℕ) (hq : q = p + a) (he : q ≤ e) :
    Assn.free p (e - p) = Assn.free p a * Assn.free q (e - q) := by
  subst hq
  rw [← Assn.free_add']
  congr 1
  wr_omega

/-- A copy of the whole list `S` over zeros is `S`. -/
private theorem bandRM_copy_eq (S : List ℕ) {n : ℕ} (h : S.length = n) :
    (List.replicate n 0).take 0 ++ (S.drop 0).take n ++ (List.replicate n 0).drop (0 + n) = S := by
  subst h
  simp

/-- The tables of the refined map, split as `lhRunRefOneTabs` lists them. -/
private theorem bandRM_tabs_eq (G : Graph) (M : NodeMap) (cells : List Cell)
    (po : LhRunRefOnePtrs) :
    lhRunRefOneTabs G M cells po =
      Assn.list po.pDesc (po.desc M cells) *
      Assn.list po.pT0 (mapT0Table (letterRefineDet M cells).M.toMap) *
      Assn.list po.pT1 (mapT1Table (letterRefineDet M cells).M.toMap) *
      Assn.list po.pT2 (mapT2Table (letterRefineDet M cells).M.toMap) *
      Assn.list po.pLb (nodeMapLabEnc (letterRefineDet M cells).M) *
      Assn.list po.pFA (letterRefineDet M cells).faceAs *
      Assn.list po.pFB (letterRefineDet M cells).faceBs *
      Assn.list po.pCh (lcRefineChordTabDet M.F (letterRefineDet M cells).M cells cells.length) *
      Assn.list po.pIsNode (lcNodeMaskDet (letterRefineDet M cells).M G.n) *
      Assn.list po.pEdgeCell (lcEdgeCellTabDet cells G.m) := rfl

set_option maxHeartbeats 8000000 in
public theorem bandRefineMap_meets {w : ℕ} {p : Program}
    {fn copyOff portCodes refineCells refineTabs nodeMask edgeCellTab : ℕ}
    (hproc : p.procs[fn]? = some
      (bandRefineMap copyOff portCodes refineCells refineTabs nodeMask edgeCellTab))
    (hCO : Meets w p copyOff ((layerCopyOffSpec w).withCost fun x _ => 45 * x.2.2.1 + 20))
    (hPC : Meets w p portCodes ((lcPortCodesSpec w).withCost fun x _ =>
      lcPortCodesCost x.1.length))
    (hRC : Meets w p refineCells ((rectRefineOrdCellsSpec w).withCost fun x _ =>
      rectRefineOrdCellsCost x.M.F x.cells.length))
    (hRT : Meets w p refineTabs ((lcRefineTabsSpec w).withCost fun x _ =>
      lcRefineTabsCost x.cells.length))
    (hNM : Meets w p nodeMask ((lcNodeMaskSpec w).withCost fun x _ => lcNodeMaskCost x.1.F))
    (hEC : Meets w p edgeCellTab ((lcEdgeCellTabSpec w).withCost fun x _ =>
      lcEdgeCellTabCost (x.1.map Cell.edges).flatten.length x.1.length)) :
    Meets w p fn ((bandRefineMapSpec w).withCost fun x _ => bandRefineMapCost x) := by
  sep_enter x with hfacts hp0 hp1 hp2 hpL hpFa hpNp hpPF hpPO hpEF hpEO hhp hw16
  rcases x with ⟨G, M, cells⟩
  dsimp only at *
  obtain ⟨hMv, hcells, hdisj, hports⟩ := hfacts
  dsimp only at hMv hcells hdisj hports
  have hS : bandRefineMapSpace ⟨G, M, cells⟩ =
      4 * M.F + 66 * cells.length + G.n + G.m + 11 := rfl
  dsimp only [bandRefineMapCost]
  -- The layout of the words from `hp`.
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hFc : M.F ≤ cap := by wr_omega
  sep_apply (show Assn.free hp (bandRefineMapSpace ⟨G, M, cells⟩) =
      Assn.free hp (hp + bandRefineMapSpace ⟨G, M, cells⟩ - hp) by congr 1; wr_omega)
  sep_apply (bandRM_split (p := hp) 11 (hp + 11) (by wr_omega) (by wr_omega))
  sep_apply (bandRM_split (p := (hp + 11)) M.F ((hp + 11) + M.F) rfl (by wr_omega))
  sep_apply (bandRM_split (p := (hp + 11) + M.F) (cap - M.F) qT1 (by wr_omega) (by wr_omega))
  sep_apply (bandRM_split (p := qT1) M.F (qT1 + M.F) rfl (by wr_omega))
  sep_apply (bandRM_split (p := qT1 + M.F) (cap - M.F) (qT1 + cap) (by wr_omega) (by wr_omega))
  sep_apply (bandRM_split (p := (qT1 + cap)) M.F ((qT1 + cap) + M.F) rfl (by wr_omega))
  sep_apply (bandRM_split (p := (qT1 + cap) + M.F) (cap - M.F) qLb (by wr_omega) (by wr_omega))
  sep_apply (bandRM_split (p := qLb) M.F (qLb + M.F) rfl (by wr_omega))
  sep_apply (bandRM_split (p := qLb + M.F) (cap - M.F) (qLb + cap) (by wr_omega) (by wr_omega))
  sep_apply (bandRM_split (p := (qLb + cap)) cells.length qFB (by wr_omega) (by wr_omega))
  sep_apply (bandRM_split (p := qFB) cells.length qCh (by wr_omega) (by wr_omega))
  sep_apply (bandRM_split (p := qCh) (10 * cells.length) qNode (by wr_omega) (by wr_omega))
  sep_apply (bandRM_split (p := qNode) G.n qEC (by wr_omega) (by wr_omega))
  sep_apply (bandRM_split (p := qEC) G.m qC0 (by wr_omega) (by wr_omega))
  sep_apply (bandRM_split (p := qC0) cells.length qC1 (by wr_omega) (by wr_omega))
  sep_apply (bandRM_split (p := qC1) cells.length qC2 (by wr_omega) (by wr_omega))
  sep_apply (bandRM_split (p := qC2) cells.length qTmp (by wr_omega) (by wr_omega))
  sep_apply (show Assn.free qTmp (hp + bandRefineMapSpace ⟨G, M, cells⟩ - qTmp) =
      Assn.free qTmp (3 * cells.length) by congr 1; wr_omega)
  -- The four copies of the tables of `M`.
  have hl0 := mapT0Table_length M.toMap
  have hl1 := mapT1Table_length M.toMap
  have hl2 := mapT2Table_length M.toMap
  have hlL := nodeMapLabEnc_length M
  have hrep : (List.replicate M.F 0).length = M.F := List.length_replicate
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_apply (show Assn.free (hp + 11) M.F = Assn.list (hp + 11) (List.replicate M.F 0) from rfl)
  sep_step from ((mapT0Table M.toMap, 0, M.F, List.replicate M.F 0, 0) :
    List ℕ × ℕ × ℕ × List ℕ × ℕ)
  rw [bandRM_copy_eq _ hl0]
  sep_apply (lhRun_tab_t0_merge (hp + 11) M.toMap hFc)
  sep_apply (show Assn.free qT1 M.F = Assn.list qT1 (List.replicate M.F 0) from rfl)
  sep_step from ((mapT1Table M.toMap, 0, M.F, List.replicate M.F 0, 0) :
    List ℕ × ℕ × ℕ × List ℕ × ℕ)
  rw [bandRM_copy_eq _ hl1]
  sep_apply (lhRun_tab_t1_merge qT1 M.toMap hFc)
  sep_apply (show Assn.free (qT1 + cap) M.F = Assn.list (qT1 + cap) (List.replicate M.F 0) from rfl)
  sep_step from ((mapT2Table M.toMap, 0, M.F, List.replicate M.F 0, 0) :
    List ℕ × ℕ × ℕ × List ℕ × ℕ)
  rw [bandRM_copy_eq _ hl2]
  sep_apply (lhRun_tab_t2_merge (qT1 + cap) M.toMap hFc)
  sep_apply (show Assn.free qLb M.F = Assn.list qLb (List.replicate M.F 0) from rfl)
  sep_step from ((nodeMapLabEnc M, 0, M.F, List.replicate M.F 0, 0) :
    List ℕ × ℕ × ℕ × List ℕ × ℕ)
  rw [bandRM_copy_eq _ hlL]
  sep_apply (lhRun_tab_lab_merge qLb M hFc)
  -- The codes of the terminals.
  have hpw : ∀ a ∈ (cells.map Cell.ports).flatten, a + 1 < 2 ^ w := by
    intro a ha
    obtain ⟨l, hl, hal⟩ := List.mem_flatten.mp ha
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
    have := hports c hc a hal
    wr_omega
  have hpad : Assn.list pPF (cells.map Cell.ports).flatten =
      Assn.list pPF ((cells.map Cell.ports).flatten ++ List.replicate
        ((cells.map Cell.ports).flatten.length - (cells.map Cell.ports).flatten.length) 0) := by
    simp
  sep_apply hpad
  have hflat_le : (cells.map Cell.ports).flatten.length ≤
      (cells.map Cell.ports).flatten.length := le_rfl
  have hpPF' : pPF + (cells.map Cell.ports).flatten.length < 2 ^ w := hpPF
  sep_step from ((cells, (cells.map Cell.ports).flatten.length) : List Cell × ℕ)
  sep_apply hpad.symm
  -- The refinement of the cells, with no cell as the center.
  have hord : ∀ i : Fin cells.length, i.1 ≠ cells.length →
      cells[i].ports.Nodup ∧ cells[i].ports.length ≤ 3 ∧
        ∃ h : cells[i].face < M.F, M.AppearsAround ⟨cells[i].face, h⟩ cells[i].ports :=
    fun i _ => hcells _ (List.getElem_mem i.2)
  have hdist : ∀ i j : Fin cells.length, i ≠ j → i.1 ≠ cells.length → j.1 ≠ cells.length →
      ∀ (hi : cells[i].face < M.F) (hj : cells[j].face < M.F),
        ¬ M.SameFace ⟨cells[i].face, hi⟩ ⟨cells[j].face, hj⟩ :=
    fun i j hij _ _ => hdisj i j hij
  have hcapF : M.F + 12 * cells.length ≤ cap := by wr_omega
  sep_step from (⟨M, cap, cells, cells.length⟩ : RectRefineOrdCellsInput)
  wr_set M' := refineOrdCellsDet M cells cells.length with hM'
  -- The faces and chords of the cells.
  have hbEnd : lcRefineCellBase M.F cells cells.length cells.length ≤ cap :=
    le_trans (bandRefine_cellBase_le M.F cells cells.length cells.length) hcapF
  have hM'cap : M'.F ≤ cap := by wr_omega
  sep_step from (⟨M.F, M', cap, cells, cells.length⟩ : RefineTabsInput)
  -- The mask of the nodes and the cell of each edge.
  sep_step from ((M', cap, G.n) : NodeMap × ℕ × ℕ)
  have hncw : cells.length < 2 ^ w := by wr_omega
  sep_step from ((cells, G.m) : List Cell × ℕ)
  -- The descriptor.
  sep_apply (show Assn.free hp 11 = Assn.list hp (List.replicate 11 0) from rfl)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  -- The plain tables of the refined map are the first words of its tables.
  sep_apply (lhRun_tab_t0_merge (hp + 11) M'.toMap hM'cap).symm
  sep_apply (lhRun_tab_t1_merge qT1 M'.toMap hM'cap).symm
  sep_apply (lhRun_tab_t2_merge (qT1 + cap) M'.toMap hM'cap).symm
  sep_apply (lhRun_tab_lab_merge qLb M' hM'cap).symm
  sep_apply (show
      Assn.list hp ((((((((((((List.replicate 11 0).set 0 M'.F).set 1 cells.length).set 2
        (hp + 11)).set 3 qT1).set 4 (qT1 + cap)).set 5 qLb).set 6 (qLb + cap)).set 7 qFB).set 8 qCh).set 9
        qNode).set 10 qEC) *
      Assn.list (hp + 11) (mapT0Table M'.toMap) * Assn.list qT1 (mapT1Table M'.toMap) *
      Assn.list (qT1 + cap) (mapT2Table M'.toMap) * Assn.list qLb (nodeMapLabEnc M') *
      Assn.list (qLb + cap) (lcRefineFaceAs M.F M' cells cells.length) *
      Assn.list qFB (lcRefineFaceBs M.F M' cells cells.length) *
      Assn.list qCh (lcRefineChordTabDet M.F M' cells cells.length) *
      Assn.list qNode (lcNodeMaskDet M' G.n) *
      Assn.list qEC (lcEdgeCellTabDet cells G.m) =
      lhRunRefOneTabs G M cells ⟨hp, (hp + 11), qT1, (qT1 + cap), qLb, (qLb + cap), qFB, qCh, qNode, qEC⟩ by
    rw [bandRM_tabs_eq]; rfl)
  -- refined map face count matches `F2`
  have hF2r : F2 = (letterRefineDet M cells).M.F := hF2
  sep_step
  simp only [lcPortCodesCost, rectRefineOrdCellsCost, lcRefineTabsCost, lcNodeMaskCost,
    lcEdgeCellTabCost]
  wr_omega

end MinorDecomp
