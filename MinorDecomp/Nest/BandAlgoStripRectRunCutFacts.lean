/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoStripRectRunMapFacts
import MinorDecomp.Nest.Lemma103
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Facts for the cut phase of the rectangle of a strip

The cut phase of `bandStripRect` traces the two paths in the traced map, cuts the rectangle out of
the boundary cycle map (`bandRectCutMain`), writes the labels of the rectangle in `G`, and finds its
outer flag. Here are the facts it needs.

* The traced map is a valid map of the sphere, the society vertices appear around its first boundary
  cycle flag, and the labels of the traced map and of its boundary cycle map are vertices of the
  strip society (`mtr_facts`).
* Flags read from a list of numbers, and the same flags in a larger map (`bandRect_lcFlagsFin_val`,
  `bandRect_lcFlagsFin_lift`).
* Relabeling with two maps that agree on the labels gives the same map
  (`bandRect_relabel_congr`), and the labels of a peeled map are the labels of its kept flags
  (`bandRect_peel_labEnc`).
* The number of vertices of path `r` of a written transaction is the word after the first `r`
  paths (`bandRect_tx_getD_len`).
* Refining a cell adds at most `12` flags (`bandRect_refineOrdCellsDet_F_le`), so the traced map
  has at most `F + 4 m + 12 (nc + 1)` flags (`mtr_F_le`).
* The tables that the trace reads have the right sizes (`bandRect_edgeCellTab_length`,
  `bandRect_edgeCellTab_lt`, `bandRect_nodeMask_length`), and the trace of the tables is the
  trace `trRG` (`trace_eq`).
* A `0/1` list with the side facts is the side mask (`bandRect_side_eq`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind

@[expose] public section

/-! ### Flags read from numbers -/

/-- A number below the number of flags is read as a flag. -/
theorem bandRect_lcFlagsFin_cons {M : NodeMap} {a : ℕ} (ha : a < M.F) (fs : List ℕ) :
    lcFlagsFin M (a :: fs) = ⟨a, ha⟩ :: lcFlagsFin M fs := by
  simp [lcFlagsFin, ha]

/-- Numbers below the number of flags are read back as themselves. -/
theorem bandRect_lcFlagsFin_val {M : NodeMap} {fs : List ℕ} (h : ∀ z ∈ fs, z < M.F) :
    (lcFlagsFin M fs).map Fin.val = fs := by
  induction fs with
  | nil => rfl
  | cons a fs ih =>
    rw [bandRect_lcFlagsFin_cons (h a (by simp)), List.map_cons,
      ih fun z hz => h z (by simp [hz])]

/-- Numbers below the number of flags give one flag each. -/
theorem bandRect_lcFlagsFin_length {M : NodeMap} {fs : List ℕ} (h : ∀ z ∈ fs, z < M.F) :
    (lcFlagsFin M fs).length = fs.length := by
  rw [← bandRect_lcFlagsFin_val h, List.length_map, bandRect_lcFlagsFin_val h]

/-- **The same flags in a larger map.** A map of flags that keeps the numbers sends the flags read
in `M` to the flags read in `M'`. -/
theorem bandRect_lcFlagsFin_lift {M M' : NodeMap} {fs : List ℕ} (h : ∀ z ∈ fs, z < M.F)
    (hle : M.F ≤ M'.F) (f : Fin M.F → Fin M'.F) (hf : ∀ z, (f z).1 = z.1) :
    (lcFlagsFin M fs).map f = lcFlagsFin M' fs := by
  induction fs with
  | nil => rfl
  | cons a fs ih =>
    have ha : a < M.F := h a (by simp)
    rw [bandRect_lcFlagsFin_cons ha, bandRect_lcFlagsFin_cons (show a < M'.F by wr_omega),
      List.map_cons, ih fun z hz => h z (by simp [hz])]
    congr 1
    exact Fin.ext (hf _)

/-! ### Labels -/

/-- **Relabeling depends only on the labels.** Two maps that agree on the labels of `M` relabel
`M` the same way. -/
theorem bandRect_relabel_congr {M : NodeMap} {f f' : ℕ → ℕ}
    (h : ∀ z u, M.lab z = some u → f u = f' u) : relabelNodeMap M f = relabelNodeMap M f' := by
  have e : (fun z => (M.lab z).map f) = (fun z => (M.lab z).map f') := by
    funext z
    cases hz : M.lab z with
    | none => rfl
    | some u => simp [h z u hz]
  simp only [relabelNodeMap, e]

/-- **The labels of a peeled map.** The label codes of the peeled map are the label codes of the
kept flags, read in a table of the codes of `M` with room `cap`. -/
theorem bandRect_peel_labEnc (M : NodeMap) (C kept : List (Fin M.F)) {cap : ℕ}
    (hcap : M.F ≤ cap) :
    (kept.map Fin.val).map (fun v => (tab cap M.labN).getD v 0) =
      nodeMapLabEnc (concretePeelMap M C kept) := by
  apply List.ext_getElem (by simp [nodeMapLabEnc, tab, concretePeelMap])
  intro i h1 h2
  have hi : i < kept.length := by simpa using h1
  have hk := kept[i].2
  simp only [List.getElem_map, nodeMapLabEnc, tab, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simp; wr_omega)]
  simp only [List.getElem_map, List.getElem_range]
  rw [NodeMap.labN_val M kept[i]]
  simp [NodeMap.labN, concretePeelMap, hi]

/-! ### The words of a transaction -/

/-- **The length of path `r`.** In the words of a transaction, the word after the first `r`
paths (and the count) is the number of vertices of path `r`. -/
theorem bandRect_tx_getD_len (Ps : List Path) {r : ℕ} (hr : r < Ps.length) :
    (Transaction.mk Ps).encode.getD (1 + ((Ps.take r).flatMap Path.encode).length) 0 =
      Ps[r].verts.length := by
  have e : Ps.flatMap Path.encode = (Ps.take r).flatMap Path.encode ++
      (Ps[r].encode ++ (Ps.drop (r + 1)).flatMap Path.encode) := by
    conv_lhs => rw [← List.take_append_drop r Ps, List.drop_eq_getElem_cons hr]
    simp only [List.flatMap_append, List.flatMap_cons]
  simp only [Transaction.encode, e, Nat.add_comm 1, List.getD_cons_succ]
  rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
  simp [Path.encode, encList]

/-! ### The size of the refined map -/

/-- Refining at the corners adds at most `12` flags. -/
theorem bandRect_refineCellAtCorners_F_le (M : NodeMap) (cs : List (Fin M.F)) :
    (refineCellAtCorners M cs).F ≤ M.F + 12 := by
  match cs with
  | [x₀, x₁] => unfold refineCellAtCorners; dsimp only [NodeMap.addEdge, Map.addEdge]; wr_omega
  | [x₀, x₁, x₂] => unfold refineCellAtCorners; dsimp only [NodeMap.addEdge, Map.addEdge]; wr_omega
  | [] | [_] | _ :: _ :: _ :: _ :: _ => simp [refineCellAtCorners]

/-- Refining a cell adds at most `12` flags. -/
theorem bandRect_refineCellDet_F_le (M : NodeMap) (c : Cell) :
    (refineCellDet M c).F ≤ M.F + 12 := by
  unfold refineCellDet
  split_ifs
  · exact bandRect_refineCellAtCorners_F_le M _
  · wr_omega

/-- Refining a list of cells adds at most `12` flags for each cell. -/
theorem bandRect_refineCellsListDet_F_le (M : NodeMap) (cs : List Cell) :
    (refineCellsListDet M cs).F ≤ M.F + 12 * cs.length := by
  induction cs generalizing M with
  | nil => simp [refineCellsListDet]
  | cons c rest ih =>
    have h1 := bandRect_refineCellDet_F_le M c
    have h2 := ih (refineCellDet M c)
    simp only [refineCellsListDet, List.length_cons] at h2 ⊢
    wr_omega

/-- Refining the cells other than the center adds at most `12` flags for each cell. -/
theorem bandRect_refineOrdCellsDet_F_le (M : NodeMap) (cells : List Cell) (center : ℕ) :
    (refineOrdCellsDet M cells center).F ≤ M.F + 12 * cells.length := by
  unfold refineOrdCellsDet
  dsimp only
  refine le_trans (bandRect_refineCellsListDet_F_le M _) ?_
  have : (((List.finRange cells.length).filter fun i => decide (i.1 ≠ center)).map
      fun i => cells[i]).length ≤ cells.length := by
    rw [List.length_map]
    exact le_trans (List.length_filter_le _ _) (by simp)
  wr_omega

/-! ### The tables of the trace -/

/-- The table of the cells of the edges has an entry for each edge. -/
theorem bandRect_edgeCellTab_length (cs : List Cell) (m : ℕ) :
    (lcEdgeCellTabDet cs m).length = m := by
  unfold lcEdgeCellTabDet
  suffices h : ∀ (ks : List ℕ) (acc : List ℕ), (ks.foldl (fun acc k =>
      (cs.getD k emptyCell).edges.foldl
        (fun a e => if e < a.length then a.set e k else a) acc) acc).length = acc.length by
    rw [h]; simp
  have inner : ∀ (k : ℕ) (es : List ℕ) (acc : List ℕ), (es.foldl
      (fun a e => if e < a.length then a.set e k else a) acc).length = acc.length := by
    intro k es
    induction es with
    | nil => intro acc; rfl
    | cons e es ih =>
      intro acc
      rw [List.foldl_cons, ih]
      split_ifs <;> simp
  intro ks
  induction ks with
  | nil => intro acc; rfl
  | cons k ks ih => intro acc; rw [List.foldl_cons, ih, inner]

/-- Each entry of the table of the cells of the edges is a cell. -/
theorem bandRect_edgeCellTab_lt (cs : List Cell) (m : ℕ) (hcs : 0 < cs.length) (e : ℕ) :
    (lcEdgeCellTabDet cs m).getD e 0 < cs.length := by
  unfold lcEdgeCellTabDet
  suffices h : ∀ (ks : List ℕ) (acc : List ℕ), (∀ k ∈ ks, k < cs.length) →
      (∀ y ∈ acc, y < cs.length) → ∀ y ∈ ks.foldl (fun acc k =>
        (cs.getD k emptyCell).edges.foldl
          (fun a e => if e < a.length then a.set e k else a) acc) acc, y < cs.length by
    have hall := h (List.range cs.length) (List.replicate m 0) (fun k hk => List.mem_range.mp hk)
      (fun y hy => by rw [List.eq_of_mem_replicate hy]; exact hcs)
    rw [List.getD_eq_getElem?_getD]
    cases hg : (List.foldl _ (List.replicate m 0) (List.range cs.length))[e]? with
    | none => exact hcs
    | some y => exact hall y (List.mem_of_getElem? hg)
  have inner : ∀ (k : ℕ) (hk : k < cs.length) (es : List ℕ) (acc : List ℕ),
      (∀ y ∈ acc, y < cs.length) → ∀ y ∈ es.foldl
        (fun a e => if e < a.length then a.set e k else a) acc, y < cs.length := by
    intro k hk es
    induction es with
    | nil => intro acc hacc; exact hacc
    | cons e es ih =>
      intro acc hacc
      rw [List.foldl_cons]
      refine ih _ fun y hy => ?_
      split_ifs at hy
      · rcases List.mem_or_eq_of_mem_set hy with hy | rfl
        · exact hacc y hy
        · exact hk
      · exact hacc y hy
  intro ks
  induction ks with
  | nil => intro acc _ hacc; exact hacc
  | cons k ks ih =>
    intro acc hks hacc
    rw [List.foldl_cons]
    exact ih _ (fun k' hk' => hks k' (by simp [hk'])) (inner k (hks k (by simp)) _ acc hacc)

/-- The node mask has an entry for each vertex. -/
theorem bandRect_nodeMask_length (M : NodeMap) (n : ℕ) : (lcNodeMaskDet M n).length = n := by
  rw [lcNodeMaskDet_eq_markListMask]; simp [markListMask]

/-- A path in the graph has one edge fewer than vertices, and its vertices and edges are in the
graph. -/
theorem bandRect_path_facts {G : Graph} {P : Path}
    (hP : P.IsPathIn G {v | v < G.n} {e | e < G.m}) :
    P.edges.length + 1 = P.verts.length ∧ (∀ v ∈ P.verts, v < G.n) ∧ ∀ e ∈ P.edges, e < G.m := by
  obtain ⟨-, -, hlen, hV, hE⟩ := hP
  refine ⟨hlen, hV, fun e he => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  exact (hE ⟨i, hi⟩).1

/-- **The side mask.** A `0/1` list of the right length that marks exactly the flags on the side
of `f` is the side mask of `C` and `f`. -/
theorem bandRect_side_eq {M : Map} {C : List (Fin M.F)} {f : Fin M.F} {side : List ℕ}
    (hlen : side.length = M.F) (hiff : ∀ z : Fin M.F, side.getD z.1 0 = 1 ↔ M.SameFaceSide C f z)
    (hbin : ∀ z < M.F, side.getD z 0 = 0 ∨ side.getD z 0 = 1) : side = lcSideMaskDet M C f := by
  apply List.ext_getElem (by rw [hlen]; simp [lcSideMaskDet])
  intro i h1 h2
  have hi : i < M.F := by wr_omega
  have e1 : side.getD i 0 = 1 ↔ M.SameFaceSide C f ⟨i, hi⟩ := hiff ⟨i, hi⟩
  have e2 : (lcSideMaskDet M C f).getD i 0 = 1 ↔ M.SameFaceSide C f ⟨i, hi⟩ :=
    lcSideMaskDet_getD_eq_one M C f ⟨i, hi⟩
  have b2 : (lcSideMaskDet M C f).getD i 0 = 0 ∨ (lcSideMaskDet M C f).getD i 0 = 1 := by
    classical
    rw [List.getD_eq_getElem _ _ h2]
    simp only [lcSideMaskDet, List.getElem_ofFn]
    split_ifs <;> simp
  rw [← List.getD_eq_getElem side 0 h1, ← List.getD_eq_getElem _ 0 h2]
  rcases hbin i hi with h | h <;> rcases b2 with h' | h'
  · rw [h, h']
  · exact absurd (e1.mpr (e2.mp h')) (by rw [h]; decide)
  · exact absurd (e2.mpr (e1.mp h)) (by rw [h']; decide)
  · rw [h, h']

/-- Finding a flag by its number finds the flag. -/
theorem bandRect_idxOf_map_val {F : ℕ} (l : List (Fin F)) (a : Fin F) :
    (l.map Fin.val).idxOf a.1 = l.idxOf a := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    by_cases hy : y = a
    · subst hy; simp
    · have hv : y.1 ≠ a.1 := fun h => hy (Fin.ext h)
      rw [List.map_cons, List.idxOf_cons_ne _ hv, List.idxOf_cons_ne _ hy, ih]

end

public section

namespace BandStripRectInput

variable {x : BandStripRectInput}

/-- **The traced map and its boundary cycle map.** The traced map is a valid map of the sphere whose
first boundary cycle flag `F + 2` has the society vertices around it, and the labels of the traced
map and of its boundary cycle map are vertices of the strip society. All of it comes from
`stripTracedRimDet_closed`: the traced map is the map of a traced drawing, whose nodes are the nodes
of the drawing. -/
theorem mtr_facts (h : BandStripFacts x) (g : x.Guards) :
    (x.MtrG g.hOut).IsValid ∧ (x.MtrG g.hOut).eulerChar = 2 ∧
      (x.MtrG g.hOut).AppearsAround ⟨x.sp.R_st.map.F + 2, g.hftr⟩ x.Sst.sites ∧
      (∀ z u, (x.MtrG g.hOut).lab z = some u → u < x.Sst.graph.n) ∧
      (∀ z u, (x.MrimH g.hOut g.hftr).lab z = some u → u < x.Sst.graph.n) := by
  have cf := cutFacts_of h
  obtain ⟨_, _, rim, -, hmap, hout, hMrim, -, -, -⟩ :=
    stripTracedRimDet_closed cf.hSst h.hR h.hR_ord cf.hsites4
  have hnode : ∀ u, rim.T_st.map.IsNode u → u < x.Sst.graph.n := fun u hu =>
    h.hR.2.2.1 u ((rim.hM1_node u).mp ((rim.T_st.isNode_iff u).mp hu))
  have hrnode : ∀ u, rim.M_rim.IsNode u → u < x.Sst.graph.n := fun u hu =>
    hnode u ((rim.hMr_node u).mp hu)
  have key : ∀ (M : NodeMap) (_ : M = x.MtrG g.hOut) (f : Fin M.F)
      (_ : f.1 = x.sp.R_st.map.F + 2), M.IsValid → M.eulerChar = 2 →
      M.AppearsAround f x.Sst.sites → (∀ u, M.IsNode u → u < x.Sst.graph.n) →
      (x.MtrG g.hOut).IsValid ∧ (x.MtrG g.hOut).eulerChar = 2 ∧
        (x.MtrG g.hOut).AppearsAround ⟨x.sp.R_st.map.F + 2, g.hftr⟩ x.Sst.sites ∧
        (∀ z u, (x.MtrG g.hOut).lab z = some u → u < x.Sst.graph.n) := by
    intro M hM f hf hv he ha hl
    subst hM
    obtain rfl : f = ⟨x.sp.R_st.map.F + 2, g.hftr⟩ := Fin.ext hf
    exact ⟨hv, he, ha, fun z u hz => hl u ⟨z, hz⟩⟩
  obtain ⟨h1, h2, h3, h4⟩ := key rim.T_st.map hmap rim.T_st.outerFlag hout rim.T_st.valid
    rim.T_st.sphere rim.T_st.outer_appears hnode
  have key2 : ∀ (M : NodeMap) (_ : M = x.MrimH g.hOut g.hftr),
      (∀ u, M.IsNode u → u < x.Sst.graph.n) →
      ∀ z u, (x.MrimH g.hOut g.hftr).lab z = some u → u < x.Sst.graph.n := by
    intro M hM hl z u hz
    subst hM
    exact hl u ⟨z, hz⟩
  exact ⟨h1, h2, h3, h4, key2 rim.M_rim hMrim hrnode⟩

/-- **The size of the traced map.** The boundary cycle adds four flags for each society vertex, and
refining the cells, with the dummy cell in front, adds at most `12` flags for each cell. -/
theorem mtr_F_le (h : BandStripFacts x) (g : x.Guards) :
    (x.MtrG g.hOut).F ≤
      x.sp.R_st.map.F + 4 * x.Sst.sites.length + 12 * (x.sp.R_st.cells.length + 1) := by
  have hF := rim_F h g
  unfold MtrG stripTracedMapDet
  dsimp only
  split
  · have := bandRect_refineOrdCellsDet_F_le (x.sp.R_st.map.rimFold (x.cs1G g.hOut))
      ({ ports := [], verts := [], edges := [],
         face := ((x.sp.R_st.map.rimFold (x.cs1G g.hOut)).t2 ⟨x.sp.R_st.map.F + 2, ‹_›⟩).1 } ::
        x.sp.R_st.cells) 0
    simp only [List.length_cons] at this
    wr_omega
  · wr_omega

/-- **The trace of the tables.** Tracing a path of the strip society with the node mask, the
table of the cells of the edges, and the chord table of the refined map gives the trace that
`trRG` and `trLG` use. It is `bandRect_trace_eq`, with the face of the dummy cell read with the
guard `g.hf1`. -/
theorem trace_eq (h : BandStripFacts x) (g : x.Guards) {P : Path}
    (hP : P.IsPathIn x.Sst.graph {v | v < x.Sst.graph.n} {e | e < x.Sst.graph.m})
    (hP_len : 2 ≤ P.verts.length) (hfirst : P.first ∈ x.Sst.sites)
    (hlast : P.last ∈ x.Sst.sites) :
    tracePathDet P (fun v => decide ((lcNodeMaskDet (x.MtrG g.hOut) x.Sst.graph.n).getD v 0 ≠ 0))
        (fun e => (lcEdgeCellTabDet (cellsTrG g) x.Sst.graph.m).getD e 0)
        (chordLookup10 (lcRefineChordTabDet (x.sp.R_st.map.rimFold (x.cs1G g.hOut)).F
          (x.MtrG g.hOut) (cellsTrG g) (cellsTrG g).length)) =
      tracePathDet P (lcIsNodeFn (x.MtrG g.hOut) x.Sst.graph.n)
        (lcEdgeCellFn x.sp.R_st.cells x.Sst.graph.m)
        (fun k a b => lcRefineChordFn (x.sp.R_st.map.rimFold (x.cs1G g.hOut)).F (x.MtrG g.hOut)
          (cellsTrG g) 0 (k + 1) a b) := by
  have cf := cutFacts_of h
  have hR : x.sp.R_st.IsRendition x.Sst := h.hR
  have e := bandRect_trace_eq cf.hSst hR h.hR_ord cf.hsites4 hP hP_len hfirst hlast
  have hcs : findRimCornersDet x.sp.R_st.map ⟨x.sp.R_st.outer, hR.outer_appears.1⟩ x.Sst.sites =
      x.cs1G g.hOut := rfl
  dsimp only at e
  rw [hcs, dite_eq_left g.hf1] at e
  exact e

/-- **The trace of path `8 n - 2`.** -/
theorem trace_R (h : BandStripFacts x) (g : x.Guards) :
    tracePathDet x.pullR
        (fun v => decide ((lcNodeMaskDet (x.MtrG g.hOut) x.Sst.graph.n).getD v 0 ≠ 0))
        (fun e => (lcEdgeCellTabDet (cellsTrG g) x.Sst.graph.m).getD e 0)
        (chordLookup10 (lcRefineChordTabDet (x.sp.R_st.map.rimFold (x.cs1G g.hOut)).F
          (x.MtrG g.hOut) (cellsTrG g) (cellsTrG g).length)) = trRG g := by
  have cf := cutFacts_of h
  exact trace_eq h g cf.pullR.1 cf.pullR.2.1 cf.pullR.2.2.1 cf.pullR.2.2.2

/-- **The trace of path `1`, read backwards.** The reversed path is a path, with the same number
of vertices and with its ends swapped (`Path.reverse_isPathIn`, `Path.reverse_first`,
`Path.reverse_last`). -/
theorem trace_L (h : BandStripFacts x) (g : x.Guards) :
    tracePathDet x.pullL
        (fun v => decide ((lcNodeMaskDet (x.MtrG g.hOut) x.Sst.graph.n).getD v 0 ≠ 0))
        (fun e => (lcEdgeCellTabDet (cellsTrG g) x.Sst.graph.m).getD e 0)
        (chordLookup10 (lcRefineChordTabDet (x.sp.R_st.map.rimFold (x.cs1G g.hOut)).F
          (x.MtrG g.hOut) (cellsTrG g) (cellsTrG g).length)) = trLG g := by
  have cf := cutFacts_of h
  obtain ⟨hP, hlen, hf, hl⟩ := cf.pull1
  have hne : (pullPath (fun u => x.vInvT.getD u 0) (fun e => x.eInvT.getD e 0)
      x.rail1).verts ≠ [] := hP.1
  refine trace_eq h g (Path.reverse_isPathIn hP) ?_ ?_ ?_
  · rw [pullL]; simp only [Path.reverse, List.length_reverse]; exact hlen
  · rw [pullL, Path.reverse_first hne]; exact hl
  · rw [pullL, Path.reverse_last hne]; exact hf

/-- The facts of the paths that the trace needs: one edge fewer than vertices, vertices and
edges in the strip society, and at least two vertices. -/
theorem pull_facts (h : BandStripFacts x) :
    (x.pullR.edges.length + 1 = x.pullR.verts.length ∧
      (∀ v ∈ x.pullR.verts, v < x.Sst.graph.n) ∧ ∀ e ∈ x.pullR.edges, e < x.Sst.graph.m) ∧
    (x.pullL.edges.length + 1 = x.pullL.verts.length ∧
      (∀ v ∈ x.pullL.verts, v < x.Sst.graph.n) ∧ ∀ e ∈ x.pullL.edges, e < x.Sst.graph.m) := by
  have cf := cutFacts_of h
  exact ⟨bandRect_path_facts cf.pullR.1, bandRect_path_facts (Path.reverse_isPathIn cf.pull1.1)⟩

end BandStripRectInput

end

end MinorDecomp
