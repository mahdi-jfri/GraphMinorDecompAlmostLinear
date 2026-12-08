/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.WallStripBridge
public import MinorDecomp.Wall.StripCutsTrim
import all MinorDecomp.Nest.WallStripBridge
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import MinorDecomp.Wram.FastArithHook

/-!
# The drawn strip of a planar strip found by the strip program

Lemma 10.6 (`lem:strip-cuts`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time*, returns, for each family, a planar strip `Q` of `S - Z` with boundaries
`XQ`, `YQ`, isolated and flat, and the strip program also returns a drawing `R_st` of the strip.
Lemma 10.7 (`lem:band-step`) uses the strip as a `DrawnIsolatedStrip`. `drawnIsolatedStrip_of_wall`
builds one, but it trims the boundaries and chooses its own drawing. The program instead uses the
boundaries and the drawing it was given. Here we build the drawn strip from them, when the
boundaries are already trimmed to the paths (`drawnIsolatedStrip_of_hit`).

1. Path `i` is path `i` of `Q`, turned to start on `XQ`, with its edges read in `S.graph`
   (`stripRail`). The boundaries are trimmed when they start and end at the ends of the outer
   paths (`StripBanksTrimmed`). The posts of the strip program state this trim.
2. The edge `j` of `S - Z` is the edge `j` of the list `delEdgeOrig` of edges of `S` that miss
   `Z`, so lifting a path through it is `liftDelPath`.
3. With trimmed boundaries, the proof of `drawnIsolatedStrip_of_wall` goes through without the trim,
   and the drawing of the program can be used, since its edge set is the edge set of the strip
   read in `S.graph`.
-/

namespace MinorDecomp

open MinorDecomp.Wall

public section

/-! ## 1. Edges of `S - Z` -/

private theorem finRange_map_val (n : ℕ) : (List.finRange n).map Fin.val = List.range n :=
  List.ext_getElem (by simp) fun i _ _ => by simp

/-- Edge `j` of `S - Z` is edge `j` of the list `delEdgeOrig` of the edges of `S` that miss `Z`. -/
private theorem delEdgeEmb_val (G : Graph) (Z : Finset ℕ) (j : Fin (deleteVertsGraph G Z).m) :
    (delEdgeEmb G Z j).1 = (delEdgeOrig G Z).getD j.1 0 := by
  let p : ℕ × ℕ → Bool := fun e => !(e.1 ∈ Z || e.2 ∈ Z)
  let flt := (List.finRange G.edges.length).filter (fun k => p G.edges[k])
  have hmap : flt.map Fin.val = delEdgeOrig G Z := by
    have h1 : delEdgeOrig G Z =
        ((List.finRange G.edges.length).map Fin.val).filter (edgeMissesZ G Z) := by
      rw [finRange_map_val]; rfl
    rw [h1, List.filter_map]
    congr 1
    apply List.filter_congr
    intro k _
    have hk : k.1 < G.m := k.2
    simp only [Function.comp_apply, edgeMissesZ, hk, true_and, p,
      List.getD_eq_getElem _ _ k.2]
    by_cases h1 : (G.edges[k.1]'k.2).1 ∈ Z <;> by_cases h2 : (G.edges[k.1]'k.2).2 ∈ Z <;>
      simp_all
  have hlen : j.1 < flt.length := by
    have h := congrArg List.length hmap
    rw [List.length_map, delEdgeOrig_length] at h
    wr_omega
  have hE : delEdgeEmb G Z j = flt[j.1]'hlen := rfl
  have h2 : j.1 < (delEdgeOrig G Z).length := by rw [← hmap, List.length_map]; exact hlen
  rw [hE, List.getD_eq_getElem _ _ h2, List.getElem_of_eq hmap.symm h2, List.getElem_map]

/-- Reading the edges of a path of `S - Z` through `delEdgeOrig` is `liftDelPath`. -/
private theorem liftDelPath_eq (G : Graph) (Z : Finset ℕ) (P : Path) :
    liftDelPath G Z P = ⟨P.verts, P.edges.map fun j => (delEdgeOrig G Z).getD j 0⟩ := by
  unfold liftDelPath
  congr 1
  apply List.map_congr_left
  intro j _
  by_cases h : j < (deleteVertsGraph G Z).m
  · simp only [h, ↓reduceDIte]
    exact delEdgeEmb_val G Z ⟨j, h⟩
  · simp only [h, ↓reduceDIte]
    rw [List.getD_eq_default _ _ (by rw [delEdgeOrig_length]; wr_omega)]

/-! ## 2. The drawn strip -/

/-- **The drawn strip of a planar strip found by the strip program.** Let `Q` be a planar strip
of `S - Z` with boundaries `XQ`, `YQ`, isolated and flat, whose boundaries are trimmed to its paths,
and let `R_st` be an vortex-free drawing of the strip on `XQ ++ YQ` whose edges are the edges `e` of
`S` marked in `M_E`, where `M_E` marks the edges of `S` that miss `Z` and lie in the strip. Then
there is a drawn isolated strip with paths `stripRail`, boundaries `XQ`, `YQ`, vertices those of the
strip, edges those marked in `M_E`, and drawing `R_st`.

The proof is the proof of `drawnIsolatedStrip_of_wall` without the trim: since the boundaries are
trimmed, the ends of the boundaries are the ends of the outer paths, and the strip is the strip on
its own boundaries. The edge set of `R_st` is that of the strip, since edge `j` of `S - Z` is edge
`j` of `delEdgeOrig` (`delEdgeEmb_val`). -/
theorem drawnIsolatedStrip_of_hit {S : Society} (hS : S.IsValid) (Z : Finset ℕ)
    (hZ : ∀ z ∈ Z, z < S.graph.n ∧ z ∉ S.sites) {n : ℕ} (hn : 2 ≤ n)
    {Q : Transaction} {XQ YQ : List ℕ} (hQlen : Q.paths.length = n)
    (hPl : IsPlanarWithSegments (deleteVertsSociety S Z) Q XQ YQ)
    (hIso : IsIsolatedTransaction (deleteVertsSociety S Z) Q XQ YQ)
    (hFlat : IsFlatTransaction (deleteVertsSociety S Z) Q XQ YQ)
    (htrim : StripBanksTrimmed S.graph Z Q XQ YQ n) {M_E : List ℕ}
    (hM_E : ∀ e < S.graph.m, M_E.getD e 0 ≠ 0 ↔ ∃ (_ : edgeMissesZ S.graph Z e = true),
      delEdgeNewId S.graph Z e ∈ (stripSubgraph (deleteVertsSociety S Z) Q XQ YQ).edges)
    {R_st : Rendition}
    (hR_rend : R_st.IsRenditionOn S.graph (stripSubgraph (deleteVertsSociety S Z) Q XQ YQ).verts
      {e | e < S.graph.m ∧ M_E.getD e 0 ≠ 0} (XQ ++ YQ))
    (hR_ord : R_st.IsOrdinary) :
    ∃ st : DrawnIsolatedStrip S Z n hn,
      (∀ i : Fin n, st.rails i = stripRail S.graph Z Q XQ i.1) ∧ st.X' = XQ ∧ st.Y' = YQ ∧
      st.V_st = (stripSubgraph (deleteVertsSociety S Z) Q XQ YQ).verts ∧
      st.E_st = {e | e < S.graph.m ∧ M_E.getD e 0 ≠ 0} ∧ st.R_st = R_st ∧
      (∀ i : Fin n, (st.rails i).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m}) ∧
      (∀ i : Fin n, (st.rails i).verts = (Q.paths[i.1]'(hQlen.symm ▸ i.2)).verts ∨
        (st.rails i).verts = (Q.paths[i.1]'(hQlen.symm ▸ i.2)).verts.reverse) := by
  classical
  let SZ := deleteVertsSociety S Z
  have hndX : XQ.Nodup := isSegmentList_nodup hS.2.1 hPl.2.2.1
  have hndY : YQ.Nodup := isSegmentList_nodup hS.2.1 hPl.2.2.2.1
  obtain ⟨xs, ys, hxs_len, hys_len, hends, hxs_sub, hys_sub⟩ := hPl.2.2.2.2.2.2
  have hxs_mem : ∀ j : Fin Q.paths.length, xs[j.1]'(by wr_omega) ∈ XQ := fun j =>
    hxs_sub.subset (List.getElem_mem _)
  have hys_mem : ∀ j : Fin Q.paths.length, ys[j.1]'(by wr_omega) ∈ YQ := fun j =>
    hys_sub.subset (List.mem_reverse.mpr (List.getElem_mem _))
  have h0lt : 0 < Q.paths.length := by wr_omega
  have hmlt : Q.paths.length - 1 < Q.paths.length := by wr_omega
  obtain ⟨hV_sub, hE_sub, hE_ends, -⟩ := stripRendition_to_isRenditionOn hS Z hZ hPl hFlat
  obtain ⟨_, hdel_get, _, hdel_surj⟩ := delEdgeEmb_props S.graph Z
  let V_st := (stripSubgraph SZ Q XQ YQ).verts
  let E_st := {e | ∃ j : Fin SZ.graph.m,
    j.1 ∈ (stripSubgraph SZ Q XQ YQ).edges ∧ (delEdgeEmb S.graph Z j).1 = e}
  -- The edges marked in `M_E` are the edges of the strip, read in `S.graph`.
  have hE_eq : {e | e < S.graph.m ∧ M_E.getD e 0 ≠ 0} = E_st := by
    ext e
    constructor
    · rintro ⟨he, hM⟩
      obtain ⟨hmiss, hin⟩ := (hM_E e he).mp hM
      exact ⟨⟨_, delEdgeNewId_lt he hmiss⟩, hin,
        (delEdgeEmb_val S.graph Z ⟨_, delEdgeNewId_lt he hmiss⟩).trans
          (delEdgeOrig_getD_delEdgeNewId he hmiss)⟩
    · rintro ⟨j, hj, rfl⟩
      have hv : (delEdgeEmb S.graph Z j).1 = (delEdgeOrig S.graph Z).getD j.1 0 :=
        delEdgeEmb_val S.graph Z j
      rw [hv]
      obtain ⟨hlt, hmiss⟩ := delEdgeOrig_getD_lt_and_miss j.2
      refine ⟨hlt, (hM_E _ hlt).mpr ⟨hmiss, ?_⟩⟩
      rw [delEdgeNewId_delEdgeOrig_getD j.2]
      exact hj
  -- Orient each path of `Q` from `XQ` to `YQ`.
  let orientQ : Fin n → Path := fun i =>
    let P := Q.paths[i.1]'(hQlen.symm ▸ i.2)
    if P.first ∈ XQ then P else P.reverse
  have horient_ends : ∀ i : Fin n,
      (orientQ i).first = xs[i.1]'(by wr_omega) ∧ (orientQ i).last = ys[i.1]'(by wr_omega) := by
    intro i
    dsimp only [orientQ]
    have hPne : (Q.paths[i.1]'(hQlen.symm ▸ i.2)).verts ≠ [] :=
      (hPl.1.1 _ (List.getElem_mem _)).1.1
    have hpair := hends ⟨i.1, hQlen.symm ▸ i.2⟩
    simp only [Fin.getElem_fin] at hpair
    rcases hpair with ⟨hf, hl⟩ | ⟨hf, hl⟩
    · have hin : (Q.paths[i.1]'(hQlen.symm ▸ i.2)).first ∈ XQ := by
        rw [hf]; exact hxs_mem ⟨i.1, hQlen.symm ▸ i.2⟩
      rw [ite_eq_left hin]
      exact ⟨hf, hl⟩
    · have hne : (Q.paths[i.1]'(hQlen.symm ▸ i.2)).first ∉ XQ := by
        intro hx
        have hy : (Q.paths[i.1]'(hQlen.symm ▸ i.2)).first ∈ YQ := by
          rw [hf]; exact hys_mem ⟨i.1, hQlen.symm ▸ i.2⟩
        exact Set.disjoint_left.mp hPl.2.2.2.2.1 hx hy
      rw [ite_eq_right hne, Path.reverse_first hPne, Path.reverse_last hPne]
      exact ⟨hl, hf⟩
  let rails : Fin n → Path := fun i => stripRail S.graph Z Q XQ i.1
  have hrail_eq : ∀ i : Fin n, rails i = liftDelPath S.graph Z (orientQ i) := by
    intro i
    have hget : Q.paths.getD i.1 ⟨[], []⟩ = Q.paths[i.1]'(hQlen.symm ▸ i.2) :=
      List.getD_eq_getElem _ _ _
    rw [liftDelPath_eq]
    dsimp only [rails, stripRail, orientQ]
    rw [hget]
  have hrv : ∀ i : Fin n, (rails i).verts = (orientQ i).verts := fun i => by
    rw [hrail_eq]; rfl
  have hrails_verts : ∀ i : Fin n,
      (rails i).verts = (Q.paths[i.1]'(hQlen.symm ▸ i.2)).verts ∨
      (rails i).verts = (Q.paths[i.1]'(hQlen.symm ▸ i.2)).verts.reverse := fun i => by
    rw [hrv]
    dsimp only [orientQ]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hrails_first : ∀ i : Fin n, (rails i).first = xs[i.1]'(by wr_omega) := fun i => by
    rw [← (horient_ends i).1]
    unfold Path.first
    rw [hrv]
  have hrails_last : ∀ i : Fin n, (rails i).last = ys[i.1]'(by wr_omega) := fun i => by
    rw [← (horient_ends i).2]
    unfold Path.last
    rw [hrv]
  have hiso_S : ∀ (j : Fin S.graph.m) (u v : ℕ),
      Joins (S.graph.edge j) u v → u ∉ Z → v ∉ Z →
      u ∈ V_st → u ∉ (rails ⟨0, by wr_omega⟩).verts → u ∉ (rails ⟨n - 1, by wr_omega⟩).verts →
      v ∈ V_st ∧ j.1 ∈ E_st := by
    intro j u v hJ huZ hvZ huV hu0 hun
    have h1Z : (S.graph.edge j).1 ∉ Z := by
      rcases hJ with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1.symm ▸ huZ
      · exact h1.symm ▸ hvZ
    have h2Z : (S.graph.edge j).2 ∉ Z := by
      rcases hJ with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2.symm ▸ hvZ
      · exact h2.symm ▸ huZ
    obtain ⟨j0, hj0⟩ := hdel_surj j h1Z h2Z
    have hJ0 : Joins (SZ.graph.edge j0) u v := by
      change Joins ((deleteVertsGraph S.graph Z).edge j0) u v
      rw [← hdel_get j0, hj0]; exact hJ
    have hJ0_symm : Joins (SZ.graph.edge j0) v u := hJ0.symm
    have hu_not_bd : u ∉ boundaryPathsVerts Q := by
      rintro (⟨P, hP, huP⟩ | ⟨P, hP, huP⟩)
      · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0lt, Option.mem_def,
          Option.some.injEq] at hP
        subst hP
        rcases hrails_verts ⟨0, by wr_omega⟩ with hv0 | hv0
        · exact hu0 (hv0.symm ▸ huP)
        · exact hu0 (hv0.symm ▸ List.mem_reverse.mpr huP)
      · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hmlt, Option.mem_def,
          Option.some.injEq] at hP
        subst hP
        have hidx_eq : Q.paths[Q.paths.length - 1]'hmlt = Q.paths[n - 1]'(by wr_omega) := by
          congr 1; wr_omega
        rw [hidx_eq] at huP
        rcases hrails_verts ⟨n - 1, by wr_omega⟩ with hvn | hvn
        · exact hun (hvn.symm ▸ huP)
        · exact hun (hvn.symm ▸ List.mem_reverse.mpr huP)
    have hv_in : v ∈ V_st := hIso j0 u v hJ0 ⟨huV, hu_not_bd⟩
    refine ⟨hv_in, ⟨j0, ?_, congrArg Fin.val hj0⟩⟩
    have hmem_H' : ∀ x, x ∈ V_st → x ∈ (stripBaseH SZ Q).verts →
        x ∈ (stripBaseH' Q XQ YQ).verts := by
      intro x hxV hxH
      rcases hxV with hx | ⟨B, _, _, hxNot⟩
      · exact hx
      · exact by_contra fun h => hxNot ⟨hxH, h⟩
    have hfin_j0 : (⟨j0.1, j0.2⟩ : Fin SZ.graph.m) = j0 := Fin.ext rfl
    have hu_lt : u < S.graph.n := (hV_sub huV).1
    by_cases hbase : j0.1 ∈ (stripBaseH' Q XQ YQ).edges
    · exact Or.inl hbase
    · right
      by_cases huH : u ∈ (stripBaseH SZ Q).verts
      · by_cases hvH : v ∈ (stripBaseH SZ Q).verts
        · refine ⟨chordBridge SZ.graph j0.1 j0.2, ⟨Or.inl ⟨j0.1, j0.2, hbase, ?_, ?_, rfl⟩,
              ⟨u, ⟨?_, huH⟩, ⟨hmem_H' u huV huH, hu_not_bd⟩⟩⟩, rfl, j0.2, ?_, ?_⟩
          · rw [hfin_j0]
            rcases hJ0 with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact h1.symm ▸ huH
            · exact h1.symm ▸ hvH
          · rw [hfin_j0]
            rcases hJ0 with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact h2.symm ▸ hvH
            · exact h2.symm ▸ huH
          · rcases hJ0 with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact Or.inl h1.symm
            · exact Or.inr h2.symm
          · rw [hfin_j0]
            rcases hJ0 with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact ⟨Or.inl rfl, fun h => h.2 (h1.symm ▸ hmem_H' u huV (h1 ▸ h.1))⟩
            · exact ⟨Or.inl rfl, fun h => h.2 (h1.symm ▸ hmem_H' v hv_in (h1 ▸ h.1))⟩
          · rw [hfin_j0]
            rcases hJ0 with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact ⟨Or.inr rfl, fun h => h.2 (h2.symm ▸ hmem_H' v hv_in (h2 ▸ h.1))⟩
            · exact ⟨Or.inr rfl, fun h => h.2 (h2.symm ▸ hmem_H' u huV (h2 ▸ h.1))⟩
        · refine ⟨compBridge SZ.graph (stripBaseH SZ Q) v,
            ⟨Or.inr ⟨v, (hV_sub hv_in).1, hvH,
              ⟨j0, v, u, Relation.ReflTransGen.refl, huH, hJ0_symm⟩, rfl⟩,
             ⟨u, ⟨Or.inr ⟨huH, j0, v, Relation.ReflTransGen.refl, hJ0_symm⟩, huH⟩,
              ⟨hmem_H' u huV huH, hu_not_bd⟩⟩⟩,
            ⟨j0.2, by
              rw [hfin_j0]
              rcases hJ0 with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact Or.inr (h2.symm ▸ Relation.ReflTransGen.refl)
              · exact Or.inl (h1.symm ▸ Relation.ReflTransGen.refl)⟩,
            j0.2, ?_, ?_⟩
          · rw [hfin_j0]
            rcases hJ0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1]
              exact ⟨Or.inr ⟨huH, j0, v, Relation.ReflTransGen.refl, hJ0_symm⟩,
                fun h => h.2 (hmem_H' u huV h.1)⟩
            · rw [h1]; exact ⟨Or.inl Relation.ReflTransGen.refl, fun h => hvH h.1⟩
          · rw [hfin_j0]
            rcases hJ0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h2]; exact ⟨Or.inl Relation.ReflTransGen.refl, fun h => hvH h.1⟩
            · rw [h2]
              exact ⟨Or.inr ⟨huH, j0, v, Relation.ReflTransGen.refl, hJ0_symm⟩,
                fun h => h.2 (hmem_H' u huV h.1)⟩
      · rcases huV with huH' | ⟨B, hB, huB, _⟩
        · exfalso; apply huH
          rcases huH' with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (h2.elim (fun h => isSegmentList_subset hPl.2.2.1 u h)
              (fun h => isSegmentList_subset hPl.2.2.2.1 u h))
        · rcases hB.1 with ⟨e, he, _, h1H, h2H, rfl⟩ | ⟨c, hc_lt, hcH, hconn, rfl⟩
          · exfalso
            rcases huB with h1 | h2
            · exact huH (h1 ▸ h1H)
            · exact huH (h2 ▸ h2H)
          · have hcu : SameOffComp SZ.graph (stripBaseH SZ Q) c u :=
              huB.resolve_right (fun h => huH h.1)
            have hv_comp : v ∉ (stripBaseH SZ Q).verts →
                SameOffComp SZ.graph (stripBaseH SZ Q) c v := fun hvH => by
              by_cases huv : u = v
              · exact huv ▸ hcu
              · exact Relation.ReflTransGen.tail hcu ⟨hu_lt, (hV_sub hv_in).1, huH, hvH,
                  ⟨huv, SZ.graph.edge j0, List.getElem_mem j0.2, hJ0⟩⟩
            have hv_mem : v ∈ (trimBridge SZ.graph (stripBaseH SZ Q) (stripBaseH' Q XQ YQ)
                (compBridge SZ.graph (stripBaseH SZ Q) c)).verts := by
              by_cases hvH : v ∈ (stripBaseH SZ Q).verts
              · exact ⟨Or.inr ⟨hvH, j0, u, hcu, hJ0⟩, fun h => h.2 (hmem_H' v hv_in h.1)⟩
              · exact ⟨Or.inl (hv_comp hvH), fun h => hvH h.1⟩
            have hu_mem : u ∈ (trimBridge SZ.graph (stripBaseH SZ Q) (stripBaseH' Q XQ YQ)
                (compBridge SZ.graph (stripBaseH SZ Q) c)).verts :=
              ⟨Or.inl hcu, fun h => huH h.1⟩
            refine ⟨compBridge SZ.graph (stripBaseH SZ Q) c, hB,
              ⟨j0.2, by
                rw [hfin_j0]
                rcases hJ0 with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact Or.inl (h1.symm ▸ hcu)
                · exact Or.inr (h2.symm ▸ hcu)⟩,
              j0.2, ?_, ?_⟩
            · rw [hfin_j0]
              rcases hJ0 with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact h1.symm ▸ hu_mem
              · exact h1.symm ▸ hv_mem
            · rw [hfin_j0]
              rcases hJ0 with ⟨_, h2⟩ | ⟨_, h2⟩
              · exact h2.symm ▸ hv_mem
              · exact h2.symm ▸ hu_mem
  have hrails_path : ∀ i : Fin n,
      (rails i).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} := fun i => by
    have hiQ : i.1 < Q.paths.length := by wr_omega
    have hPp := (hPl.1.1 _ (List.getElem_mem hiQ)).1
    have hori : (orientQ i).IsPathIn (deleteVertsGraph S.graph Z) {v | v < S.graph.n}
        {e | e < (deleteVertsGraph S.graph Z).m} := by
      dsimp only [orientQ]
      split_ifs
      · exact hPp
      · exact Path.reverse_isPathIn hPp
    have hlift := liftDelPath_isPathIn hori
    rw [hrail_eq]
    exact ⟨hlift.1, hlift.2.1, hlift.2.2.1, hlift.2.2.2.1, fun j =>
      let ⟨h1, _, h3⟩ := hlift.2.2.2.2 j; ⟨h1, h1, h3⟩⟩
  refine ⟨{
    rails := rails, X' := XQ, Y' := YQ, V_st := V_st, E_st := E_st, R_st := R_st
    hX'_seg := hPl.2.2.1, hY'_seg := Or.inl hPl.2.2.2.1, hXY'_disj := hPl.2.2.2.2.1
    hX'_nd := hndX, hY'_nd := hndY
    hX'_sub := by
      have heq : (List.ofFn fun i : Fin n => (rails i).first) = xs := by
        apply List.ext_getElem (by simp [hxs_len, hQlen])
        intro i hi1 hi2
        simp [hrails_first ⟨i, by simpa using hi1⟩]
      rw [heq]; exact hxs_sub
    hY'_sub := by
      have heq : (List.ofFn fun i : Fin n => (rails i).last) = ys := by
        apply List.ext_getElem (by simp [hys_len, hQlen])
        intro i hi1 hi2
        simp [hrails_last ⟨i, by simpa using hi1⟩]
      rw [heq]; exact hys_sub
    hX'_ends := ⟨htrim.1, htrim.2.1⟩, hY'_ends := ⟨htrim.2.2.1, htrim.2.2.2⟩
    hV_sub := hV_sub, hE_sub := hE_sub, hE_ends := hE_ends
    hrails_V := fun i v hv => Or.inl (Or.inl ⟨Q.paths[i.1]'(hQlen.symm ▸ i.2), List.getElem_mem _,
      (hrails_verts i).elim (fun h => h ▸ hv) (fun h => List.mem_reverse.mp (h ▸ hv))⟩)
    hrails_E := fun i e he => by
      rw [hrail_eq] at he
      simp only [liftDelPath, List.mem_map] at he
      obtain ⟨j, hj, rfl⟩ := he
      have hjQ : j ∈ (Q.paths[i.1]'(hQlen.symm ▸ i.2)).edges := by
        dsimp only [orientQ] at hj
        split_ifs at hj
        · exact hj
        · exact List.mem_reverse.mp hj
      have hiQ : i.1 < Q.paths.length := by wr_omega
      have hPp := (hPl.1.1 _ (List.getElem_mem hiQ)).1
      obtain ⟨k, hk, hjeq⟩ := List.mem_iff_getElem.mp hjQ
      have hjlt : j < (deleteVertsGraph S.graph Z).m := by
        rw [← hjeq]; exact (hPp.2.2.2.2 ⟨k, hk⟩).1
      simp only [hjlt, ↓reduceDIte]
      exact ⟨⟨j, hjlt⟩, Or.inl ⟨Q.paths[i.1]'hiQ, List.getElem_mem hiQ, hjQ⟩, rfl⟩
    hsites_in := fun v hv => Or.inl (Or.inr hv)
    hsites_only := fun v hv hvS => stripSubgraph_sites_subset hPl hv hvS
    hisolated := hiso_S
    hR_rend := hE_eq ▸ hR_rend, hR_ord := hR_ord },
    fun _ => rfl, rfl, rfl, rfl, hE_eq.symm, rfl, hrails_path, hrails_verts⟩


/-! ## 3. The renumbered strip society -/

/-- **The renumbered strip society of the strip program embeds in the graph on the strip.** Let
`M_V` and `M_E` mark a vertex set `V` and an edge set `E` of `G` whose edges have both ends in
`V`, and let the boundaries lie in `V`. Then vertex `u` of `stripRenumberedSociety G M_V M_E XQ YQ`
goes to vertex `u` of `subOrigV`, and edge `i` to edge `i` of `maskOrigE`. The new numbers
`subNewId` invert these lists on the marked vertices (`subOrigV_getD_subNewId`,
`subNewId_subOrigV_getD`), which gives each field. This is the embedding of a strip society that
the cut of a strip to a rectangle takes (`cutDrawnStripToRect_of_choices`), for any kind of
band. -/
def stripRenumberedEmbed {G : Graph} {M_V M_E XQ YQ : List ℕ} {V E : Set ℕ}
    (hV : ∀ v, v ∈ V ↔ v < G.n ∧ M_V.getD v 0 ≠ 0)
    (hE : ∀ e, e ∈ E ↔ e < G.m ∧ M_E.getD e 0 ≠ 0)
    (hE_ends : ∀ e ∈ E, ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ V ∧ (G.edge ⟨e, h⟩).2 ∈ V)
    (hXY : ∀ v ∈ XQ ++ YQ, v ∈ V) :
    SocietyEmbed (stripRenumberedSociety G M_V M_E XQ YQ) G V E (XQ ++ YQ) where
  vEmb u := (Wram.subOrigV G.n (Wram.markPred M_V)).getD u 0
  eEmb i := (maskOrigE G M_E).getD i 0
  hv_inj := by
    intro u₁ hu₁ u₂ hu₂ heq
    have h₁ := Wram.subNewId_subOrigV_getD (n := G.n) (P := Wram.markPred M_V) hu₁
    have h₂ := Wram.subNewId_subOrigV_getD (n := G.n) (P := Wram.markPred M_V) hu₂
    dsimp only at heq
    rw [← h₁, ← h₂, heq]
  hv_img := by
    intro v
    rw [hV]
    constructor
    · rintro ⟨hv, hM⟩
      have hP : Wram.markPred M_V v = true := decide_eq_true hM
      exact ⟨Wram.subNewId (Wram.markPred M_V) v, Wram.subNewId_lt hv hP,
        Wram.subOrigV_getD_subNewId hv hP⟩
    · rintro ⟨u, hu, rfl⟩
      have h := Wram.subOrigV_getD_lt_and_pred (n := G.n) (P := Wram.markPred M_V) hu
      exact ⟨h.1, of_decide_eq_true h.2⟩
  hv_lt := fun u hu => (Wram.subOrigV_getD_lt_and_pred (n := G.n) (P := Wram.markPred M_V) hu).1
  he_inj := by
    intro i₁ hi₁ i₂ hi₂ heq
    have hi₁' : i₁ < (maskOrigE G M_E).length := by
      rw [← maskSubGraph_m G M_V M_E]; exact hi₁
    have hi₂' : i₂ < (maskOrigE G M_E).length := by
      rw [← maskSubGraph_m G M_V M_E]; exact hi₂
    have h₁ := Wram.subNewId_subOrigV_getD (n := G.m)
      (P := fun e => decide (M_E.getD e 0 ≠ 0)) hi₁'
    have h₂ := Wram.subNewId_subOrigV_getD (n := G.m)
      (P := fun e => decide (M_E.getD e 0 ≠ 0)) hi₂'
    dsimp only at heq
    rw [← h₁, ← h₂]
    exact congrArg _ heq
  he_img := by
    intro j
    rw [hE]
    constructor
    · rintro ⟨hj, hM⟩
      have hP : (fun e => decide (M_E.getD e 0 ≠ 0)) j = true := decide_eq_true hM
      refine ⟨Wram.subNewId (fun e => decide (M_E.getD e 0 ≠ 0)) j, ?_,
        Wram.subOrigV_getD_subNewId (n := G.m) hj hP⟩
      change _ < (maskSubGraph G M_V M_E).m
      rw [maskSubGraph_m]
      exact Wram.subNewId_lt (n := G.m) hj hP
    · rintro ⟨i, hi, rfl⟩
      exact maskOrigE_getD_lt_and_pred (by rw [← maskSubGraph_m G M_V M_E]; exact hi)
  he_lt := fun i hi =>
    (maskOrigE_getD_lt_and_pred (by rw [← maskSubGraph_m G M_V M_E]; exact hi)).1
  he_ends := by
    intro i hi
    have hi' : i < (maskOrigE G M_E).length := by rw [← maskSubGraph_m G M_V M_E]; exact hi
    obtain ⟨hlt, hM⟩ := maskOrigE_getD_lt_and_pred hi'
    obtain ⟨_, h1, h2⟩ := hE_ends _ ((hE _).mpr ⟨hlt, hM⟩)
    have hfix : ∀ a ∈ V, (Wram.subOrigV G.n (Wram.markPred M_V)).getD
        (Wram.subNewId (Wram.markPred M_V) a) 0 = a := fun a ha =>
      Wram.subOrigV_getD_subNewId ((hV a).mp ha).1 (decide_eq_true ((hV a).mp ha).2)
    have hedge : G.edge ⟨(maskOrigE G M_E).getD i 0, hlt⟩ =
        G.edges.getD ((maskOrigE G M_E).getD i 0) (0, 0) :=
      (List.getD_eq_getElem _ _ hlt).symm
    have hsub : (stripRenumberedSociety G M_V M_E XQ YQ).graph.edge ⟨i, hi⟩ =
        (Wram.subNewId (Wram.markPred M_V) (G.edges.getD ((maskOrigE G M_E).getD i 0) (0, 0)).1,
         Wram.subNewId (Wram.markPred M_V)
          (G.edges.getD ((maskOrigE G M_E).getD i 0) (0, 0)).2) := by
      change (maskSubGraph G M_V M_E).edges[i]'hi = _
      simp only [maskSubGraph, List.getElem_map, List.getD_eq_getElem _ _ hi']
    rw [hsub]
    dsimp only
    rw [← hedge, hfix _ h1, hfix _ h2]
  hsites := by
    change ((XQ ++ YQ).map (Wram.subNewId (Wram.markPred M_V))).map
      (fun u => (Wram.subOrigV G.n (Wram.markPred M_V)).getD u 0) = XQ ++ YQ
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (XQ ++ YQ)]
    apply List.map_congr_left
    intro v hv
    have h := (hV v).mp (hXY v hv)
    exact Wram.subOrigV_getD_subNewId h.1 (decide_eq_true h.2)

end

end MinorDecomp
