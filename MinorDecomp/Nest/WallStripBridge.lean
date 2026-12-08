module

public import MinorDecomp.Nest.InnerCropRing
public import MinorDecomp.Nest.PathOps
public import MinorDecomp.Wall.Lemma106
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Bridging `Wall.Lemma106` and Cycle Restricting to `DrawnIsolatedStrip`

This file connects **Lemma 10.6** (`Wall.lemma_10_6_single` and
`Wall.lemma_10_6_two`, `MinorDecomp/Wall/Lemma106.lean`) to the `DrawnIsolatedStrip` interface used
by **Lemma 10.7** (`lem:band-step`, `StripRect.lean`, `Lemma107.lean`):

1. **Edge-index embeddings** for `deleteVertsGraph` and `Wall.stripSociety`, lifting paths and
   renditions back to original edge indices in `S.graph`.
2. **`drawnIsolatedStrip_of_wall`:** converts an isolated flat planar strip from
   `Wall.lemma_10_6_single` / `Wall.lemma_10_6_two` into a `DrawnIsolatedStrip S Z n hn` with
   trimmed boundary endpoints `X', Y'` and an vortex-free disk rendition `R_st.IsRenditionOn`.
3. **Unconditional planar strip extraction (`wall_lemma_10_6_single_strip`,
   `wall_lemma_10_6_two_strip`):** directly invokes `Wall.lemma_10_6_single` and
   `Wall.lemma_10_6_two` on `rc.S_g` to produce `DrawnIsolatedStrip`(s) with zero unproved
   hypotheses.
-/

namespace MinorDecomp

/-! ## 1. Edge embeddings for `List.filter` / `deleteVertsGraph` / `Wall.stripSociety` -/

/-- Exact index embedding from `L.filter p` back into `L`. -/
private def filterIdxEmb {α : Type*} (p : α → Bool) (L : List α) :
    Fin (L.filter p).length → Fin L.length :=
  let flt := (List.finRange L.length).filter (fun j => p L[j])
  have h1 : L = (List.finRange L.length).map (fun j => L[j]) := by
    apply List.ext_getElem (by simp); intro i _ _; simp
  have hmap : L.filter p = flt.map (fun j => L[j]) := by
    dsimp only [flt]
    conv_lhs => rw [h1]
    rw [List.filter_map]; rfl
  have hlen : (L.filter p).length = flt.length := by rw [hmap, List.length_map]
  fun i => flt[i.1]'(hlen ▸ i.2)

private theorem filterIdxEmb_props {α : Type*} (p : α → Bool) (L : List α) :
    Function.Injective (filterIdxEmb p L) ∧
    (∀ i : Fin (L.filter p).length, L[filterIdxEmb p L i] = (L.filter p)[i]) ∧
    (∀ i : Fin (L.filter p).length, p L[filterIdxEmb p L i] = true) ∧
    (∀ j : Fin L.length, p L[j] = true → ∃ i : Fin (L.filter p).length, filterIdxEmb p L i = j) := by
  let flt := (List.finRange L.length).filter (fun j => p L[j])
  have h1 : L = (List.finRange L.length).map (fun j => L[j]) := by
    apply List.ext_getElem (by simp); intro i _ _; simp
  have hmap : L.filter p = flt.map (fun j => L[j]) := by
    dsimp only [flt]
    conv_lhs => rw [h1]
    rw [List.filter_map]; rfl
  have hlen : (L.filter p).length = flt.length := by rw [hmap, List.length_map]
  have hnd : flt.Nodup := (List.nodup_finRange L.length).filter _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i₁ i₂ heq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
  · intro i
    have hi' : i.1 < flt.length := hlen ▸ i.2
    have hget : (L.filter p)[i.1]'i.2 = (flt.map (fun j => L[j]))[i.1]'(by rw [List.length_map]; exact hi') := by
      simp only [hmap]
    change L[filterIdxEmb p L i] = (L.filter p)[i.1]'i.2
    rw [hget, List.getElem_map]; rfl
  · intro i
    have hmem := List.getElem_mem (hlen ▸ i.2 : i.1 < flt.length)
    simp only [flt, List.mem_filter, List.mem_finRange, true_and] at hmem
    exact hmem
  · intro j hj
    have hmem : j ∈ flt := by simp only [flt, List.mem_filter, List.mem_finRange, true_and]; exact hj
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨⟨k, hlen.symm ▸ hk⟩, hget⟩

/-- Exact edge-index embedding from `deleteVertsGraph G Z` back to `G`. -/
private def delEdgeEmb (G : Graph) (Z : Finset ℕ) :
    Fin (deleteVertsGraph G Z).m → Fin G.m :=
  filterIdxEmb (fun e : ℕ × ℕ => !(e.1 ∈ Z || e.2 ∈ Z)) G.edges

private theorem delEdgeEmb_props (G : Graph) (Z : Finset ℕ) :
    Function.Injective (delEdgeEmb G Z) ∧
    (∀ j : Fin (deleteVertsGraph G Z).m, G.edge (delEdgeEmb G Z j) = (deleteVertsGraph G Z).edge j) ∧
    (∀ j : Fin (deleteVertsGraph G Z).m,
      (G.edge (delEdgeEmb G Z j)).1 ∉ Z ∧ (G.edge (delEdgeEmb G Z j)).2 ∉ Z) ∧
    (∀ e : Fin G.m, (G.edge e).1 ∉ Z → (G.edge e).2 ∉ Z →
      ∃ j : Fin (deleteVertsGraph G Z).m, delEdgeEmb G Z j = e) := by
  obtain ⟨hinj, hget, hp, hsurj⟩ :=
    filterIdxEmb_props (fun e : ℕ × ℕ => !(e.1 ∈ Z || e.2 ∈ Z)) G.edges
  refine ⟨hinj, hget, fun j => ?_, fun e h1 h2 => ?_⟩
  · have h := hp j
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
    exact h
  · have hok : (!(decide ((G.edge e).1 ∈ Z) || decide ((G.edge e).2 ∈ Z))) = true := by
      simp [h1, h2]
    exact hsurj e hok

/-- Lift a path in `deleteVertsGraph G Z` back to `G` by remapping edge indices via `delEdgeEmb`. -/
private def liftDelPath (G : Graph) (Z : Finset ℕ) (P : Path) : Path where
  verts := P.verts
  edges := P.edges.map fun j =>
    if h : j < (deleteVertsGraph G Z).m then (delEdgeEmb G Z ⟨j, h⟩).1 else 0

private theorem liftDelPath_isPathIn {G : Graph} {Z : Finset ℕ} {P : Path}
    (hP : P.IsPathIn (deleteVertsGraph G Z) {v | v < G.n} {e | e < (deleteVertsGraph G Z).m}) :
    (liftDelPath G Z P).IsPathIn G {v | v < G.n}
      {e | ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∉ Z ∧ (G.edge ⟨e, h⟩).2 ∉ Z} := by
  obtain ⟨_, hget, hnoZ, _⟩ := delEdgeEmb_props G Z
  refine ⟨hP.1, hP.2.1, by simp [liftDelPath, hP.2.2.1], hP.2.2.2.1, fun ⟨i, hi⟩ => ?_⟩
  have hi' : i < P.edges.length := by simpa [liftDelPath] using hi
  obtain ⟨hjm, _, hJ⟩ := hP.2.2.2.2 ⟨i, hi'⟩
  have he_eq : (liftDelPath G Z P).edges[i]'hi = (delEdgeEmb G Z ⟨P.edges[i]'hi', hjm⟩).1 := by
    simp only [liftDelPath, List.getElem_map]; exact dite_eq_left hjm
  have hlt : (liftDelPath G Z P).edges[i]'hi < G.m := he_eq ▸ (delEdgeEmb G Z ⟨P.edges[i]'hi', hjm⟩).2
  have hfin : (⟨(liftDelPath G Z P).edges[i]'hi, hlt⟩ : Fin G.m) = delEdgeEmb G Z ⟨P.edges[i]'hi', hjm⟩ :=
    Fin.ext he_eq
  refine ⟨hlt, ⟨hlt, ?_⟩, ?_⟩
  · change (G.edge ⟨(liftDelPath G Z P).edges[i]'hi, hlt⟩).1 ∉ Z ∧
      (G.edge ⟨(liftDelPath G Z P).edges[i]'hi, hlt⟩).2 ∉ Z
    rw [hfin]; exact hnoZ _
  · change Joins (G.edge ⟨(liftDelPath G Z P).edges[i]'hi, hlt⟩) _ _
    rw [hfin, hget]
    simpa [liftDelPath] using hJ

/-- Exact edge-index embedding from `Wall.stripSociety S Q X Y` into `S.graph`. -/
private noncomputable def stripSocEdgeEmb (S : Society) (Q : Transaction) (X Y : List ℕ) :
    Fin (Wall.stripSociety S Q X Y).graph.m → Fin S.graph.m := by
  classical
  let p : Fin S.graph.m → Bool := fun j => decide (j.1 ∈ (Wall.stripSubgraph S Q X Y).edges)
  let flt := (List.finRange S.graph.m).filter p
  have hlen : (Wall.stripSociety S Q X Y).graph.m = flt.length := by
    dsimp only [Graph.m, Wall.stripSociety, flt, p]
    have haux : ∀ (L : List (Fin S.graph.m)) (q : Fin S.graph.m → Bool),
        (L.filterMap fun j => if q j = true then some (S.graph.edge j) else none).length =
        (L.filter q).length := by
      intro L q; induction L with
      | nil => simp
      | cons a tl ih =>
        simp only [List.filterMap_cons, List.filter_cons]
        cases q a <;> simp [ih]
    exact haux _ _
  exact fun idx => flt[idx.1]'(hlen ▸ idx.2)

private theorem stripSocEdgeEmb_props (S : Society) (Q : Transaction) (X Y : List ℕ) :
    Function.Injective (stripSocEdgeEmb S Q X Y) ∧
    (∀ idx : Fin (Wall.stripSociety S Q X Y).graph.m,
      S.graph.edge (stripSocEdgeEmb S Q X Y idx) = (Wall.stripSociety S Q X Y).graph.edge idx) ∧
    (∀ idx : Fin (Wall.stripSociety S Q X Y).graph.m,
      (stripSocEdgeEmb S Q X Y idx).1 ∈ (Wall.stripSubgraph S Q X Y).edges) ∧
    (∀ j : Fin S.graph.m, j.1 ∈ (Wall.stripSubgraph S Q X Y).edges →
      ∃ idx : Fin (Wall.stripSociety S Q X Y).graph.m, stripSocEdgeEmb S Q X Y idx = j) := by
  classical
  let p : Fin S.graph.m → Bool := fun j => decide (j.1 ∈ (Wall.stripSubgraph S Q X Y).edges)
  let flt := (List.finRange S.graph.m).filter p
  have hfm : (Wall.stripSociety S Q X Y).graph.edges = flt.map S.graph.edge := by
    dsimp only [Wall.stripSociety, flt, p]
    have haux : ∀ (L : List (Fin S.graph.m)) (q : Fin S.graph.m → Bool),
        L.filterMap (fun j => if q j = true then some (S.graph.edge j) else none) =
        (L.filter q).map S.graph.edge := by
      intro L q; induction L with
      | nil => simp
      | cons a tl ih =>
        simp only [List.filterMap_cons, List.filter_cons]
        cases q a <;> simp [ih]
    exact haux _ _
  have hnd : flt.Nodup := (List.nodup_finRange S.graph.m).filter p
  have hlen : (Wall.stripSociety S Q X Y).graph.m = flt.length := by
    change (Wall.stripSociety S Q X Y).graph.edges.length = flt.length
    rw [hfm, List.length_map]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i₁ i₂ heq
    have := (List.Nodup.getElem_inj_iff hnd).mp heq
    exact Fin.ext this
  · intro idx
    have h1 : (Wall.stripSociety S Q X Y).graph.edge idx = (flt.map S.graph.edge)[idx.1]'(by rw [List.length_map]; exact hlen ▸ idx.2) := by
      change (Wall.stripSociety S Q X Y).graph.edges[idx.1]'idx.2 = _
      simp only [hfm]
    rw [h1, List.getElem_map]; rfl
  · intro idx
    have hmem := List.getElem_mem (hlen ▸ idx.2 : idx.1 < flt.length)
    simp only [flt, p, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hmem
    exact hmem
  · intro j hj
    have hmem : j ∈ flt := by
      simp only [flt, p, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]; exact hj
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨⟨k, hlen.symm ▸ hk⟩, hget⟩

/-! ## 2. Converting `Wall` isolated flat strips to `DrawnIsolatedStrip` -/

/-- Restrict a rendition `R₀` of `Wall.stripSociety SZ Q XQ YQ` to a `Rendition.IsRenditionOn` in
`S.graph` on `(V_st, E_st, XQ ++ YQ)` by erasing isolated vertices outside `V_st` and lifting edge
indices back to `S.graph`. -/
private theorem stripRendition_to_isRenditionOn {S : Society} (hS : S.IsValid) (Z : Finset ℕ)
    {Q : Transaction} {XQ YQ : List ℕ}
    (hZ_site : ∀ z ∈ Z, z < S.graph.n ∧ z ∉ S.sites)
    (hPl : Wall.IsPlanarWithSegments (Wall.deleteVertsSociety S Z) Q XQ YQ)
    (hFlat : Wall.IsFlatTransaction (Wall.deleteVertsSociety S Z) Q XQ YQ) :
    let SZ := Wall.deleteVertsSociety S Z
    let V_st : Set ℕ := (Wall.stripSubgraph SZ Q XQ YQ).verts
    let E_st : Set ℕ := {e | ∃ j : Fin SZ.graph.m,
      j.1 ∈ (Wall.stripSubgraph SZ Q XQ YQ).edges ∧ (delEdgeEmb S.graph Z j).1 = e}
    (V_st ⊆ {v | v < S.graph.n ∧ v ∉ Z}) ∧
    (E_st ⊆ {e | ∃ h : e < S.graph.m, (S.graph.edge ⟨e, h⟩).1 ∉ Z ∧ (S.graph.edge ⟨e, h⟩).2 ∉ Z}) ∧
    (∀ e ∈ E_st, ∃ h : e < S.graph.m, (S.graph.edge ⟨e, h⟩).1 ∈ V_st ∧ (S.graph.edge ⟨e, h⟩).2 ∈ V_st) ∧
    ∃ R_st : Rendition,
      R_st.IsRenditionOn S.graph V_st E_st (XQ ++ YQ) ∧ R_st.IsOrdinary := by
  classical
  intro SZ V_st E_st
  obtain ⟨hdel_inj, hdel_get, hdel_noZ, _⟩ := delEdgeEmb_props S.graph Z
  obtain ⟨hss_inj, hss_get, hss_mem, hss_surj⟩ := stripSocEdgeEmb_props SZ Q XQ YQ
  -- Every edge of `stripSubgraph SZ Q XQ YQ` has both ends in `V_st` and `< S.graph.n`, `∉ Z`.
  have hSZ_noZ_edge : ∀ j : Fin SZ.graph.m, (SZ.graph.edge j).1 ∉ Z ∧ (SZ.graph.edge j).2 ∉ Z := fun j => by
    change ((deleteVertsGraph S.graph Z).edge j).1 ∉ Z ∧ ((deleteVertsGraph S.graph Z).edge j).2 ∉ Z
    rw [← hdel_get j]; exact hdel_noZ j
  have hSZ_valid : SZ.IsValid := Wall.deleteVertsSociety_isValid hS Z
  have hE_SZ_ends : ∀ e ∈ (Wall.stripSubgraph SZ Q XQ YQ).edges,
      ∃ h : e < SZ.graph.m, (SZ.graph.edge ⟨e, h⟩).1 ∈ V_st ∧ (SZ.graph.edge ⟨e, h⟩).2 ∈ V_st := by
    intro e he
    rcases he with ⟨P, hP, heP⟩ | ⟨B, hB, heB, hlt, h1, h2⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp heP
      have hPp := (hPl.1.1 P hP).1
      obtain ⟨h_lt, _, hJ⟩ := hPp.2.2.2.2 ⟨i, hi⟩
      have hlen := hPp.2.2.1
      rw [List.getD_eq_getElem _ _ (by omega : i < P.verts.length),
          List.getD_eq_getElem _ _ (by omega : i + 1 < P.verts.length)] at hJ
      have hm1 : P.verts[i]'(by omega) ∈ V_st := Or.inl (Or.inl ⟨P, hP, List.getElem_mem _⟩)
      have hm2 : P.verts[i + 1]'(by omega) ∈ V_st := Or.inl (Or.inl ⟨P, hP, List.getElem_mem _⟩)
      refine ⟨h_lt, ?_, ?_⟩
      · rcases hJ with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1.symm ▸ hm1
        · exact h1.symm ▸ hm2
      · rcases hJ with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2.symm ▸ hm2
        · exact h2.symm ▸ hm1
    · exact ⟨hlt, Or.inr ⟨B, hB, h1⟩, Or.inr ⟨B, hB, h2⟩⟩
  have hV_sub : V_st ⊆ {v | v < S.graph.n ∧ v ∉ Z} := by
    intro v hv
    rcases hv with (⟨P, hP, hvP⟩ | hvXY) | ⟨B, hB, hvB, hvNot⟩
    · have hPp := (hPl.1.1 P hP).1
      refine ⟨hPp.2.2.2.1 v hvP, fun hvZ => ?_⟩
      by_cases hlen : P.verts.length = 1
      · have hv_eq : v = P.first := by
          cases hvs : P.verts with
          | nil => exact (hPp.1 hvs).elim
          | cons a tl =>
            simp [hvs] at hlen; subst hlen
            simp [hvs] at hvP; simp [Path.first, hvs, hvP]
        have hf_mem : P.first ∈ S.sites := by
          obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hP
          obtain ⟨xs, ys, hxs, hys, hends, hxs_sub, hys_sub⟩ := hPl.2.2.2.2.2.2
          have hpair := hends ⟨i, hi⟩
          simp only [Fin.getElem_fin, hget] at hpair
          rcases hpair with ⟨hf, _⟩ | ⟨hf, _⟩
          · exact Wall.isSegmentList_subset hPl.2.2.1 _ (hxs_sub.subset (hf ▸ List.getElem_mem _))
          · exact Wall.isSegmentList_subset hPl.2.2.2.1 _ (hys_sub.subset (List.mem_reverse.mpr (hf ▸ List.getElem_mem _)))
        exact (hZ_site v hvZ).2 (hv_eq ▸ hf_mem)
      · have hpos : 0 < P.edges.length := by have := hPp.2.2.1; have := List.length_pos_of_ne_nil hPp.1; omega
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hvP
        have hex_e : ∃ i : Fin P.edges.length, (SZ.graph.edge ⟨P.edges[i], (hPp.2.2.2.2 i).1⟩).1 = P.verts[k]'hk ∨
            (SZ.graph.edge ⟨P.edges[i], (hPp.2.2.2.2 i).1⟩).2 = P.verts[k]'hk := by
          by_cases hk0 : k < P.edges.length
          · refine ⟨⟨k, hk0⟩, ?_⟩
            have hJ := (hPp.2.2.2.2 ⟨k, hk0⟩).2.2
            rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (by have := hPp.2.2.1; omega)] at hJ
            rcases hJ with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact Or.inl h1
            · exact Or.inr h2
          · have hk1 : k - 1 < P.edges.length := by have := hPp.2.2.1; omega
            refine ⟨⟨k - 1, hk1⟩, ?_⟩
            have hJ := (hPp.2.2.2.2 ⟨k - 1, hk1⟩).2.2
            rw [List.getD_eq_getElem _ _ (by omega : k - 1 < P.verts.length),
                List.getD_eq_getElem _ _ (by omega : k - 1 + 1 < P.verts.length)] at hJ
            have heqk : k - 1 + 1 = k := by omega
            simp only [heqk] at hJ
            rcases hJ with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact Or.inr h2
            · exact Or.inl h1
        obtain ⟨i, h1 | h2⟩ := hex_e
        · exact (hSZ_noZ_edge _).1 (h1.symm ▸ hvZ)
        · exact (hSZ_noZ_edge _).2 (h2.symm ▸ hvZ)
    · have hvS : v ∈ S.sites := hvXY.elim (fun h => Wall.isSegmentList_subset hPl.2.2.1 v h)
        (fun h => Wall.isSegmentList_subset hPl.2.2.2.1 v h)
      exact ⟨hS.2.2 v hvS, fun hvZ => (hZ_site v hvZ).2 hvS⟩
    · rcases hB.1 with ⟨e, he, _, _, _, rfl⟩ | ⟨c, hc_lt, _, ⟨j, u, a, hcomp, _, hJ⟩, rfl⟩
      · rcases hvB with rfl | rfl
        · exact ⟨(hSZ_valid.1 _ (List.getElem_mem he)).1, (hSZ_noZ_edge ⟨e, he⟩).1⟩
        · exact ⟨(hSZ_valid.1 _ (List.getElem_mem he)).2, (hSZ_noZ_edge ⟨e, he⟩).2⟩
      · rcases hvB with hsc | ⟨_, j', u', _, hJ'⟩
        · have hvu : Wall.SameOffComp SZ.graph (Wall.stripBaseH SZ Q) v u :=
            (Wall.sameOffComp_symm hsc).trans hcomp
          cases hvu using Relation.ReflTransGen.head_induction_on with
          | refl =>
            rcases hJ with ⟨rfl, _⟩ | ⟨_, rfl⟩
            · exact ⟨(hSZ_valid.1 _ (List.getElem_mem j.2)).1, (hSZ_noZ_edge j).1⟩
            · exact ⟨(hSZ_valid.1 _ (List.getElem_mem j.2)).2, (hSZ_noZ_edge j).2⟩
          | head hstep _ =>
            obtain ⟨hv_lt, _, _, _, _, ep, hep, hJe⟩ := hstep
            obtain ⟨j0, hj0, hget0⟩ := List.mem_iff_getElem.mp hep
            refine ⟨hv_lt, fun hvZ => ?_⟩
            have h12 := hSZ_noZ_edge ⟨j0, hj0⟩
            have hep_eq : SZ.graph.edge ⟨j0, hj0⟩ = ep := hget0
            rw [hep_eq] at h12
            rcases hJe with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact h12.1 (h1 ▸ hvZ)
            · exact h12.2 (h2 ▸ hvZ)
        · rcases hJ' with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact ⟨(hSZ_valid.1 _ (List.getElem_mem j'.2)).2, (hSZ_noZ_edge j').2⟩
          · exact ⟨(hSZ_valid.1 _ (List.getElem_mem j'.2)).1, (hSZ_noZ_edge j').1⟩
  have hE_sub : E_st ⊆ {e | ∃ h : e < S.graph.m, (S.graph.edge ⟨e, h⟩).1 ∉ Z ∧ (S.graph.edge ⟨e, h⟩).2 ∉ Z} := by
    rintro e ⟨j, _, rfl⟩
    exact ⟨(delEdgeEmb S.graph Z j).2, hdel_noZ j⟩
  have hE_ends : ∀ e ∈ E_st, ∃ h : e < S.graph.m, (S.graph.edge ⟨e, h⟩).1 ∈ V_st ∧ (S.graph.edge ⟨e, h⟩).2 ∈ V_st := by
    rintro e ⟨j, hj, rfl⟩
    obtain ⟨h_lt, h1, h2⟩ := hE_SZ_ends j.1 hj
    have hfin : (⟨j.1, h_lt⟩ : Fin SZ.graph.m) = j := Fin.ext rfl
    rw [hfin] at h1 h2
    exact ⟨(delEdgeEmb S.graph Z j).2, (hdel_get j).symm ▸ h1, (hdel_get j).symm ▸ h2⟩
  refine ⟨hV_sub, hE_sub, hE_ends, ?_⟩
  -- Build `R_st` from `hFlat : (Wall.stripSociety SZ Q XQ YQ).HasOrdinaryRendition`!
  obtain ⟨R₀, hR₀, hR₀_ord⟩ := hFlat
  let SS := Wall.stripSociety SZ Q XQ YQ
  let eLift : ℕ → ℕ := fun i =>
    if h : i < SS.graph.m then (delEdgeEmb S.graph Z (stripSocEdgeEmb SZ Q XQ YQ ⟨i, h⟩)).1 else 0
  let M_st : NodeMap :=
    { toMap := R₀.map.toMap
      lab := fun z => match R₀.map.lab z with
        | some v => if v ∈ V_st then some v else none
        | none => none }
  have hM_val : M_st.IsValid := by
    refine ⟨hR₀.1.1, fun z => ?_, fun x y v hx hy => ?_⟩
    · dsimp only [M_st]
      rw [(hR₀.1.2.1 z).1, (hR₀.1.2.1 z).2]; exact ⟨rfl, rfl⟩
    · dsimp only [M_st] at hx hy
      cases h1 : R₀.map.lab x with
      | none => simp [h1] at hx
      | some v1 =>
        simp only [h1] at hx; split_ifs at hx with h1v
        cases h2 : R₀.map.lab y with
        | none => simp [h2] at hy
        | some v2 =>
          simp only [h2] at hy; split_ifs at hy with h2v
          exact hR₀.1.2.2 x y v (Option.some.inj hx ▸ h1) (Option.some.inj hy ▸ h2)
  have hM_node_iff : ∀ v, M_st.IsNode v ↔ R₀.map.IsNode v ∧ v ∈ V_st := fun v => by
    constructor
    · rintro ⟨z, hz⟩; dsimp only [M_st] at hz
      cases h : R₀.map.lab z with
      | none => simp [h] at hz
      | some u =>
        simp only [h] at hz; split_ifs at hz with hu
        have := Option.some.inj hz; subst this; exact ⟨⟨z, h⟩, hu⟩
    · rintro ⟨⟨z, hz⟩, hv⟩
      exact ⟨z, by dsimp only [M_st]; simp [hz, hv]⟩
  have hM_app : ∀ (f : Fin R₀.map.F) (ω : List ℕ), (∀ v ∈ ω, v ∈ V_st) →
      R₀.map.AppearsAround f ω → M_st.AppearsAround f ω := by
    rintro f ω hω ⟨r, hsf, pos, hsm, hlt, hlab⟩
    refine ⟨r, hsf, pos, hsm, hlt, fun i => ?_⟩
    dsimp only [M_st]; rw [hlab i]; exact ite_eq_left (hω _ (List.getElem_mem i.2))
  have hsub_app : ∀ {f : Fin R₀.map.F} {ω₁ ω₂ : List ℕ}, ω₁.Sublist ω₂ →
      R₀.map.AppearsAround f ω₂ → R₀.map.AppearsAround f ω₁ := by
    intro f ω₁ ω₂ hsub ⟨r, hsf, pos, hsm, hlt, hlab⟩
    have hidx : ∃ g : Fin ω₁.length → Fin ω₂.length, StrictMono g ∧ ∀ i, ω₂[g i] = ω₁[i] := by
      clear f r hsf pos hsm hlt hlab
      induction hsub with
      | slnil => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      | cons a _ ih =>
        obtain ⟨g, hgm, hg⟩ := ih
        exact ⟨fun i => ⟨(g i).1 + 1, Nat.succ_lt_succ (g i).2⟩,
          fun i j hij => Fin.mk_lt_mk.mpr (Nat.succ_lt_succ (hgm hij)), fun i => hg i⟩
      | @cons_cons l₁ l₂ a _ ih =>
        obtain ⟨g, hgm, hg⟩ := ih
        refine ⟨fun i => if h0 : i.1 = 0 then ⟨0, Nat.zero_lt_succ _⟩ else
            ⟨(g ⟨i.1 - 1, by have h := i.2; simp only [List.length_cons] at h; omega⟩).1 + 1,
             Nat.succ_lt_succ (g ⟨i.1 - 1, by have h := i.2; simp only [List.length_cons] at h; omega⟩).2⟩,
          fun i j hij => ?_, fun i => ?_⟩
        · dsimp only; by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
          · have : i.1 < j.1 := hij; omega
          · rw [dite_eq_left hi, dite_eq_right hj]; exact Fin.mk_lt_mk.mpr (Nat.zero_lt_succ _)
          · have : i.1 < j.1 := hij; omega
          · rw [dite_eq_right hi, dite_eq_right hj]
            exact Fin.mk_lt_mk.mpr (Nat.succ_lt_succ (hgm (Fin.mk_lt_mk.mpr (by have : i.1 < j.1 := hij; omega))))
        · dsimp only; rcases i with ⟨_ | k, hk⟩
          · simp
          · simp only [Nat.add_one_ne_zero, dite_false]
            exact hg ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    obtain ⟨g, hgm, hg⟩ := hidx
    exact ⟨r, hsf, fun i => pos (g i), fun i j hij => hsm (hgm hij), fun i => hlt (g i),
      fun i => (hlab (g i)).trans (congrArg some (hg i))⟩
  let filterCell : Cell → Cell := fun c =>
    { ports := c.ports.filter (fun v => decide (v ∈ V_st))
      verts := c.verts.filter (fun v => decide (v ∈ V_st))
      edges := c.edges.map eLift
      face := c.face }
  let R_st : Rendition :=
    { map := M_st
      outer := R₀.outer
      cells := R₀.cells.map filterCell
      center := R₀.center }
  have hR_st_ord : R_st.IsOrdinary := by
    intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    exact le_trans (List.length_filter_le _ _) (hR₀_ord c₀ hc₀)
  refine ⟨R_st, ?_, hR_st_ord⟩
  refine ⟨hM_val, hR₀.2.1, fun v hv => ((hM_node_iff v).mp hv).2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `outer` appears around `XQ ++ YQ`:
    exact ⟨hR₀.2.2.2.1.1, hM_app _ _ (fun v hv => by
      rcases List.mem_append.mp hv with h | h <;> exact Or.inl (Or.inr (by tauto))) hR₀.2.2.2.1.2⟩
  · -- `cell_props`:
    intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hnd, hpv, hvn, hf, happ⟩ := hR₀.cell_props hc₀
    refine ⟨hnd.filter _, fun v hv => by
        simp only [filterCell, List.mem_filter, decide_eq_true_eq] at hv ⊢
        exact ⟨hpv v hv.1, hv.2⟩,
      fun v hv => by simp only [filterCell, List.mem_filter, decide_eq_true_eq] at hv; exact hv.2,
      hf, hM_app _ _ (fun v hv => by simp only [filterCell, List.mem_filter, decide_eq_true_eq] at hv; exact hv.2)
        (hsub_app (List.filter_sublist) happ)⟩
  · -- `cell_ne_outer`:
    intro c hc hf
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    exact hR₀.2.2.2.2.2.1 c₀ hc₀ hf
  · -- `cells_disj`:
    intro i j hij hi hj
    have hi' : i.1 < R₀.cells.length := by simpa [R_st] using i.2
    have hj' : j.1 < R₀.cells.length := by simpa [R_st] using j.2
    have hfi : R_st.cells[i].face = R₀.cells[i.1].face := by simp [R_st, filterCell]
    have hfj : R_st.cells[j].face = R₀.cells[j.1].face := by simp [R_st, filterCell]
    have h1 := hR₀.2.2.2.2.2.2.1 ⟨i.1, hi'⟩ ⟨j.1, hj'⟩
      (fun h => hij (Fin.ext (congrArg (fun x : Fin R₀.cells.length => x.1) h))) (hfi ▸ hi) (hfj ▸ hj)
    have he1 : (⟨R_st.cells[i].face, hi⟩ : Fin M_st.F) = ⟨R₀.cells[i.1].face, hfi ▸ hi⟩ := Fin.ext hfi
    have he2 : (⟨R_st.cells[j].face, hj⟩ : Fin M_st.F) = ⟨R₀.cells[j.1].face, hfj ▸ hj⟩ := Fin.ext hfj
    rw [he1, he2]; exact h1
  · -- `cell_edges`:
    intro c hc e he
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    obtain ⟨h_lt, hu, hv⟩ := hR₀.edge_ends_in_cell hc₀ hi
    have he_eq : eLift i = (delEdgeEmb S.graph Z (stripSocEdgeEmb SZ Q XQ YQ ⟨i, h_lt⟩)).1 := by
      dsimp only [eLift]; rw [dite_eq_left h_lt]
    have hlt_S : eLift i < S.graph.m := he_eq ▸ (delEdgeEmb S.graph Z (stripSocEdgeEmb SZ Q XQ YQ ⟨i, h_lt⟩)).2
    have hfin_S : (⟨eLift i, hlt_S⟩ : Fin S.graph.m) = delEdgeEmb S.graph Z (stripSocEdgeEmb SZ Q XQ YQ ⟨i, h_lt⟩) :=
      Fin.ext he_eq
    have hedge_eq : S.graph.edge ⟨eLift i, hlt_S⟩ = SS.graph.edge ⟨i, h_lt⟩ := by
      rw [hfin_S]
      exact (hdel_get (stripSocEdgeEmb SZ Q XQ YQ ⟨i, h_lt⟩)).trans (hss_get ⟨i, h_lt⟩)
    have he_Est : eLift i ∈ E_st := ⟨stripSocEdgeEmb SZ Q XQ YQ ⟨i, h_lt⟩, hss_mem _, he_eq.symm⟩
    obtain ⟨h_lt', h1V, h2V⟩ := hE_ends (eLift i) he_Est
    have h1V' : (S.graph.edge ⟨eLift i, hlt_S⟩).1 ∈ V_st := h1V
    have h2V' : (S.graph.edge ⟨eLift i, hlt_S⟩).2 ∈ V_st := h2V
    refine ⟨hlt_S, he_Est, ?_, ?_⟩
    · simp only [filterCell, List.mem_filter, decide_eq_true_eq]
      exact ⟨hedge_eq.symm ▸ hu, h1V'⟩
    · simp only [filterCell, List.mem_filter, decide_eq_true_eq]
      exact ⟨hedge_eq.symm ▸ hv, h2V'⟩
  · -- `edge_cov`:
    intro e he
    obtain ⟨j, hj, rfl⟩ := he
    obtain ⟨idx, hidx⟩ := hss_surj j hj
    obtain ⟨k, hke, huniq⟩ := hR₀.2.2.2.2.2.2.2.2.1 idx.1 idx.2
    refine ⟨⟨k.1, by simp [R_st, k.2]⟩, ?_, fun k' hk' => ?_⟩
    · change (delEdgeEmb S.graph Z j).1 ∈ (R₀.cells.map filterCell)[k.1].edges
      rw [List.getElem_map]; exact List.mem_map.mpr ⟨idx.1, hke, by dsimp only [eLift]; rw [dite_eq_left idx.2, hidx]⟩
    · have hk'_lt : k'.1 < R₀.cells.length := by simpa [R_st] using k'.2
      change (delEdgeEmb S.graph Z j).1 ∈ (R₀.cells.map filterCell)[k'.1].edges at hk'
      rw [List.getElem_map] at hk'
      obtain ⟨idx', hidx'_mem, hidx'_eq⟩ := List.mem_map.mp hk'
      have hidx'_lt : idx' < SS.graph.m := (hR₀.edge_ends_in_cell (List.getElem_mem hk'_lt) hidx'_mem).1
      simp only [eLift, dite_eq_left hidx'_lt] at hidx'_eq
      have hfin_eq : stripSocEdgeEmb SZ Q XQ YQ ⟨idx', hidx'_lt⟩ = stripSocEdgeEmb SZ Q XQ YQ idx :=
        hdel_inj (Fin.ext (hidx'_eq.trans (congrArg (fun x => (delEdgeEmb S.graph Z x).1) hidx.symm)))
      have hidx_eq : idx' = idx.1 := congrArg Fin.val (hss_inj hfin_eq)
      have := huniq ⟨k'.1, hk'_lt⟩ (hidx_eq ▸ hidx'_mem)
      exact Fin.ext (congrArg (fun x : Fin R₀.cells.length => x.1) this)
  · -- `vert_cov`:
    intro v hv
    rcases hR₀.2.2.2.2.2.2.2.2.2.1 v (hV_sub hv).1 with hn | ⟨c₀, hc₀, hvc₀⟩
    · exact Or.inl ((hM_node_iff v).mpr ⟨hn, hv⟩)
    · exact Or.inr ⟨filterCell c₀, List.mem_map_of_mem hc₀,
        by simp only [filterCell, List.mem_filter, decide_eq_true_eq]; exact ⟨hvc₀, hv⟩⟩
  · -- `node_port` and `shared_node`:
    refine ⟨fun c hc v hv hn => ?_, fun i j hij v hvi hvj => ?_⟩
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      simp only [filterCell, List.mem_filter, decide_eq_true_eq] at hv ⊢
      exact ⟨hR₀.2.2.2.2.2.2.2.2.2.2.1 c₀ hc₀ v hv.1 ((hM_node_iff v).mp hn).1, hv.2⟩
    · have hi' : i.1 < R₀.cells.length := by simpa [R_st] using i.2
      have hj' : j.1 < R₀.cells.length := by simpa [R_st] using j.2
      change v ∈ (R₀.cells.map filterCell)[i.1].verts at hvi
      change v ∈ (R₀.cells.map filterCell)[j.1].verts at hvj
      rw [List.getElem_map] at hvi hvj
      simp only [filterCell, List.mem_filter, decide_eq_true_eq] at hvi hvj
      exact (hM_node_iff v).mpr
        ⟨hR₀.2.2.2.2.2.2.2.2.2.2.2 ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ (fun h => hij (Fin.ext (congrArg (fun x : Fin R₀.cells.length => x.1) h)))
          v hvi.1 hvj.1, hvi.2⟩

/-- Convert an isolated flat planar strip in `Wall.deleteVertsSociety S Z` (returned by
`Wall.lemma_10_6_single` or `Wall.lemma_10_6_two`) into a `DrawnIsolatedStrip S Z n hn` with
trimmed boundary segments `X', Y'` and oriented paths `rails : Fin n → Path` from `X'` to `Y'`. -/
public theorem drawnIsolatedStrip_of_wall {S : Society} (hS : S.IsValid) (Z : Finset ℕ)
    (hZ : ∀ z ∈ Z, z < S.graph.n ∧ z ∉ S.sites)
    {n : ℕ} (hn : 2 ≤ n)
    {Q : Transaction} {X Y : List ℕ}
    (hQlen : Q.paths.length = n)
    (hPl : Wall.IsPlanarWithSegments (Wall.deleteVertsSociety S Z) Q X Y)
    (hIso : Wall.IsIsolatedTransaction (Wall.deleteVertsSociety S Z) Q X Y)
    (hFlat : Wall.IsFlatTransaction (Wall.deleteVertsSociety S Z) Q X Y) :
    ∃ st : DrawnIsolatedStrip S Z n hn,
      (∀ i : Fin n,
        (st.rails i).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m}) ∧
      (∀ i : Fin n,
        (st.rails i).verts = (Q.paths[i.1]'(hQlen.symm ▸ i.2)).verts ∨
        (st.rails i).verts = (Q.paths[i.1]'(hQlen.symm ▸ i.2)).verts.reverse) ∧
      st.X'.Sublist X ∧ st.Y'.Sublist Y ∧
      st.V_st ⊆ (Wall.stripSubgraph (Wall.deleteVertsSociety S Z) Q X Y).verts := by
  classical
  let SZ := Wall.deleteVertsSociety S Z
  have hSZ : SZ.IsValid := Wall.deleteVertsSociety_isValid hS Z
  have hndX : X.Nodup := Wall.isSegmentList_nodup hS.2.1 hPl.2.2.1
  have hndY : Y.Nodup := Wall.isSegmentList_nodup hS.2.1 hPl.2.2.2.1
  obtain ⟨xs, ys, hxs_len, hys_len, hends, hxs_sub, hys_sub⟩ := hPl.2.2.2.2.2.2
  have hxs_mem : ∀ j : Fin Q.paths.length, xs[j.1]'(by omega) ∈ X := fun j =>
    hxs_sub.subset (List.getElem_mem _)
  have hys_mem : ∀ j : Fin Q.paths.length, ys[j.1]'(by omega) ∈ Y := fun j =>
    hys_sub.subset (List.mem_reverse.mpr (List.getElem_mem _))
  have h0lt : 0 < Q.paths.length := by omega
  have hmlt : Q.paths.length - 1 < Q.paths.length := by omega
  let xL := xs[0]'(by omega)
  let xR := xs[Q.paths.length - 1]'(by omega)
  let yL := ys[0]'(by omega)
  let yR := ys[Q.paths.length - 1]'(by omega)
  have hxL : xL ∈ X := hxs_mem ⟨0, h0lt⟩
  have hxR : xR ∈ X := hxs_mem ⟨Q.paths.length - 1, hmlt⟩
  have hyL : yL ∈ Y := hys_mem ⟨0, h0lt⟩
  have hyR : yR ∈ Y := hys_mem ⟨Q.paths.length - 1, hmlt⟩
  have hxLR : X.idxOf xL < X.idxOf xR :=
    Wall.sublist_idxOf_lt hxs_sub hndX (i := 0) (j := Q.paths.length - 1) (by omega) (by omega) (by omega)
  have hyRL : Y.idxOf yR < Y.idxOf yL := by
    have hlt := Wall.sublist_idxOf_lt hys_sub hndY
      (i := ys.length - 1 - (Q.paths.length - 1)) (j := ys.length - 1 - 0)
      (by rw [List.length_reverse]; omega) (by rw [List.length_reverse]; omega) (by omega)
    rw [List.getElem_reverse, List.getElem_reverse] at hlt
    have h1 : ys.length - 1 - (ys.length - 1 - (Q.paths.length - 1)) = Q.paths.length - 1 := by omega
    have h2 : ys.length - 1 - (ys.length - 1 - 0) = 0 := by omega
    simpa only [h1, h2] using hlt
  let X' := Wall.subSlice X (X.idxOf xL) (X.idxOf xR)
  let Y' := Wall.subSlice Y (Y.idxOf yR) (Y.idxOf yL)
  have hX'_sub : X'.Sublist X := Wall.subSlice_sublist X _ _
  have hY'_sub : Y'.Sublist Y := Wall.subSlice_sublist Y _ _
  have hX'_iff : ∀ v ∈ X, v ∈ X' ↔ X.idxOf xL ≤ X.idxOf v ∧ X.idxOf v ≤ X.idxOf xR := fun v hv => by
    rw [Wall.mem_subSlice_iff (le_of_lt hxLR) (List.idxOf_lt_length_iff.mpr hxR)]
    constructor
    · rintro ⟨k, h1, h2, hklt, rfl⟩
      have hidx : X.idxOf (X[k]'hklt) = k :=
        (hndX.getElem_inj_iff).mp (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (List.getElem_mem hklt)))
      rw [hidx]; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨X.idxOf v, h1, h2, List.idxOf_lt_length_iff.mpr hv, List.getElem_idxOf _⟩
  have hY'_iff : ∀ v ∈ Y, v ∈ Y' ↔ Y.idxOf yR ≤ Y.idxOf v ∧ Y.idxOf v ≤ Y.idxOf yL := fun v hv => by
    rw [Wall.mem_subSlice_iff (le_of_lt hyRL) (List.idxOf_lt_length_iff.mpr hyL)]
    constructor
    · rintro ⟨k, h1, h2, hklt, rfl⟩
      have hidx : Y.idxOf (Y[k]'hklt) = k :=
        (hndY.getElem_inj_iff).mp (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (List.getElem_mem hklt)))
      rw [hidx]; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Y.idxOf v, h1, h2, List.idxOf_lt_length_iff.mpr hv, List.getElem_idxOf _⟩
  have hX'_seg : Wall.IsSegmentList S.sites X' :=
    Wall.subSlice_isSegmentList hPl.2.2.1 _ _
  have hY'_seg : Wall.IsSegmentList S.sites Y' :=
    Wall.subSlice_isSegmentList hPl.2.2.2.1 _ _
  have hXY'_disj : Disjoint {v | v ∈ X'} {v | v ∈ Y'} :=
    Disjoint.mono (fun _ h => hX'_sub.subset h) (fun _ h => hY'_sub.subset h) hPl.2.2.2.2.1
  have hXY'_ord : CyclicSublist (X' ++ Y') S.sites ∨ CyclicSublist (X' ++ Y') S.sites.reverse :=
    hPl.2.2.2.2.2.1.elim
      (fun h => Or.inl (CyclicSublist.of_sublist_left (List.Sublist.append hX'_sub hY'_sub) h))
      (fun h => Or.inr (CyclicSublist.of_sublist_left (List.Sublist.append hX'_sub hY'_sub) h))
  -- `xs.Sublist X'` and `ys.reverse.Sublist Y'`:
  have hsub_of_idx : ∀ {L A : List ℕ} (hndL : L.Nodup) (hsub : A.Sublist L) {lo hi : ℕ}
      (hlo : lo ≤ hi) (hhi : hi < L.length)
      (hmem : ∀ a ∈ A, lo ≤ L.idxOf a ∧ L.idxOf a ≤ hi),
      A.Sublist (Wall.subSlice L lo hi) := by
    intro L A hndL hsub lo hi hlo hhi hmem
    have hndA : A.Nodup := hsub.nodup hndL
    have hA_to_L : ∀ i j (hi' : i < A.length) (hj' : j < A.length), i < j → L.idxOf (A[i]'hi') < L.idxOf (A[j]'hj') :=
      fun i j hi' hj' hij => Wall.sublist_idxOf_lt hsub hndL hi' hj' hij
    have haux : ∀ (rem : ℕ) (k : ℕ) (B : List ℕ), hi + 1 - k = rem →
        B.Nodup → (∀ b ∈ B, b ∈ L) →
        (∀ b ∈ B, k ≤ L.idxOf b ∧ L.idxOf b ≤ hi) →
        (∀ i j (hi' : i < B.length) (hj' : j < B.length), i < j → L.idxOf (B[i]'hi') < L.idxOf (B[j]'hj')) →
        k ≤ hi + 1 → B.Sublist ((List.range rem).map (fun d => L.getD (k + d) 0)) := by
      intro rem
      induction rem with
      | zero =>
        intro k B hrem _ _ hbk _ hk_le
        cases B with
        | nil => exact List.nil_sublist _
        | cons b _ => have := hbk b (List.mem_cons_self ..); omega
      | succ rem ih =>
        intro k B hrem hndB hBL hbk hord hk_le
        have hstep : ((List.range (rem + 1)).map (fun d => L.getD (k + d) 0)) =
            L.getD k 0 :: (List.range rem).map (fun d => L.getD (k + 1 + d) 0) := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          simp only [Nat.add_zero]
          congr 1
          apply List.map_congr_left; intro d _; dsimp only [Function.comp_apply]; congr 1; omega
        rw [hstep]
        cases B with
        | nil => exact List.nil_sublist _
        | cons b bs =>
          obtain ⟨hb_not, hnd_bs⟩ := List.nodup_cons.mp hndB
          have hbk0 := hbk b (List.mem_cons_self ..)
          by_cases heq : L.idxOf b = k
          · have hbeq' : b = L.getD k 0 := by
              have hidx_lt : L.idxOf b < L.length := List.idxOf_lt_length_iff.mpr (hBL b (List.mem_cons_self ..))
              have hg : L[L.idxOf b]'hidx_lt = b := List.getElem_idxOf hidx_lt
              rw [← hg, ← List.getD_eq_getElem _ _ hidx_lt, heq]
            rw [← hbeq']
            refine List.Sublist.cons_cons b (ih (k + 1) bs (by omega) hnd_bs
              (fun x hx => hBL x (List.mem_cons_of_mem _ hx))
              (fun x hx => by
                obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
                have hgt := hord 0 (j + 1) (by simp) (by simp; omega) (by omega)
                simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hgt
                have hle := (hbk _ (List.mem_cons_of_mem _ (List.getElem_mem hj))).2
                omega)
              (fun i j hi' hj' hij => by
                have := hord (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)
                simpa using this)
              (by omega))
          · refine List.Sublist.cons _ (ih (k + 1) (b :: bs) (by omega) hndB hBL (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx'
              · omega
              · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx'
                have hgt := hord 0 (j + 1) (by simp) (by simp; omega) (by omega)
                simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hgt
                have hle := (hbk _ (List.mem_cons_of_mem _ (List.getElem_mem hj))).2
                omega) hord (by omega))
    have hres := haux (hi + 1 - lo) lo A rfl hndA (fun a ha => hsub.subset ha) hmem hA_to_L (by omega)
    have hss_eq : Wall.subSlice L lo hi = (List.range (hi + 1 - lo)).map (fun d => L.getD (lo + d) 0) := by
      apply List.ext_getElem
      · simp [Wall.subSlice]; omega
      · intro i hi1 hi2
        simp only [Wall.subSlice, List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
        exact (List.getD_eq_getElem _ _ (by simp at hi2; omega)).symm
    rwa [hss_eq]
  have hxs_sub' : xs.Sublist X' := hsub_of_idx hndX hxs_sub (le_of_lt hxLR) (List.idxOf_lt_length_iff.mpr hxR)
    (fun a ha => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
      refine ⟨?_, ?_⟩
      · by_cases h0 : j = 0
        · subst h0; exact le_rfl
        · exact le_of_lt (Wall.sublist_idxOf_lt hxs_sub hndX (i := 0) (j := j) (by omega) hj (by omega))
      · by_cases hm : j = xs.length - 1
        · subst hm; exact le_of_eq (congrArg X.idxOf (by dsimp only [xR]; congr 1; omega))
        · exact le_of_lt (Wall.sublist_idxOf_lt hxs_sub hndX (i := j) (j := Q.paths.length - 1) hj (by omega) (by omega)))
  have hys_sub' : ys.reverse.Sublist Y' := hsub_of_idx hndY hys_sub (le_of_lt hyRL) (List.idxOf_lt_length_iff.mpr hyL)
    (fun a ha => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
      have hrev_len : ys.reverse.length = Q.paths.length := by rw [List.length_reverse, hys_len]
      have h0_eq : ys.reverse[0]'(by omega) = yR := by
        rw [List.getElem_reverse]; dsimp only [yR]; congr 1; omega
      have hm_eq : ys.reverse[ys.reverse.length - 1]'(by omega) = yL := by
        rw [List.getElem_reverse]; dsimp only [yL]; congr 1; omega
      refine ⟨?_, ?_⟩
      · by_cases h0 : j = 0
        · subst h0; rw [h0_eq]
        · rw [← h0_eq]; exact le_of_lt (Wall.sublist_idxOf_lt hys_sub hndY (i := 0) (j := j) (by omega) hj (by omega))
      · by_cases hm : j = ys.reverse.length - 1
        · subst hm; rw [hm_eq]
        · rw [← hm_eq]; exact le_of_lt (Wall.sublist_idxOf_lt hys_sub hndY (i := j) (j := ys.reverse.length - 1) hj (by omega) (by omega)))
  have hPl' : Wall.IsPlanarWithSegments SZ Q X' Y' :=
    ⟨hPl.1, hPl.2.1, hX'_seg, hY'_seg, hXY'_disj, hXY'_ord, xs, ys, hxs_len, hys_len, hends, hxs_sub', hys_sub'⟩
  obtain ⟨hIso', hFlat', hV_trim, _⟩ := Wall.substrip_isolated_and_flat hSZ hPl hIso hFlat hPl' (by omega)
    _root_.id strictMono_id (fun _ => rfl) hX'_sub hY'_sub xL xR yL yR
    (hends ⟨0, h0lt⟩) (hends ⟨Q.paths.length - 1, hmlt⟩) hxL hxR hyL hyR hxLR hyRL hX'_iff hY'_iff
  obtain ⟨hV_sub, hE_sub, hE_ends, R_st, hR_rend, hR_ord⟩ :=
    stripRendition_to_isRenditionOn hS Z hZ hPl' hFlat'
  -- Orient each path from `X'` to `Y'` and lift edge indices from `SZ` to `S`:
  let orientQ : Fin n → Path := fun i =>
    let P := Q.paths[i.1]'(hQlen.symm ▸ i.2)
    if P.first = xs[i.1]'(by omega) then P else P.reverse
  let rails : Fin n → Path := fun i => liftDelPath S.graph Z (orientQ i)
  have horient_ends : ∀ i : Fin n,
      (orientQ i).first = xs[i.1]'(by omega) ∧ (orientQ i).last = ys[i.1]'(by omega) := fun i => by
    dsimp only [orientQ]
    have hPne : (Q.paths[i.1]'(hQlen.symm ▸ i.2)).verts ≠ [] := (hPl.1.1 _ (List.getElem_mem _)).1.1
    have hpair := hends ⟨i.1, hQlen.symm ▸ i.2⟩
    simp only [Fin.getElem_fin] at hpair
    rcases hpair with ⟨hf, hl⟩ | ⟨hf, hl⟩
    · rw [ite_eq_left hf]; exact ⟨hf, hl⟩
    · have hne : (Q.paths[i.1]'(hQlen.symm ▸ i.2)).first ≠ xs[i.1]'(by omega) := fun heq =>
        Set.disjoint_left.mp hPl.2.2.2.2.1 (hxs_mem ⟨i.1, hQlen.symm ▸ i.2⟩) ((heq.symm.trans hf) ▸ hys_mem ⟨i.1, hQlen.symm ▸ i.2⟩)
      rw [ite_eq_right hne, Path.reverse_first hPne, Path.reverse_last hPne]; exact ⟨hl, hf⟩
  have hrails_verts : ∀ i : Fin n,
      (rails i).verts = (Q.paths[i.1]'(hQlen.symm ▸ i.2)).verts ∨
      (rails i).verts = (Q.paths[i.1]'(hQlen.symm ▸ i.2)).verts.reverse := fun i => by
    dsimp only [rails, liftDelPath, orientQ]; split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hrails_first : ∀ i : Fin n, (rails i).first = xs[i.1]'(by omega) := fun i => (horient_ends i).1
  have hrails_last : ∀ i : Fin n, (rails i).last = ys[i.1]'(by omega) := fun i => (horient_ends i).2
  have hX'_ends : X'.head? = some (rails ⟨0, by omega⟩).first ∧
      X'.getLast? = some (rails ⟨n - 1, by omega⟩).first := by
    rw [hrails_first ⟨0, by omega⟩, hrails_first ⟨n - 1, by omega⟩]
    have hxR_lt : X.idxOf xR < X.length := List.idxOf_lt_length_iff.mpr hxR
    have hlen_X' : X'.length = X.idxOf xR - X.idxOf xL + 1 := by simp [X', Wall.subSlice]; omega
    have h0_eq : X'[0]'(by omega) = xL := by
      simp [X', Wall.subSlice, List.getElem_idxOf]
    have hm_eq : X'[X'.length - 1]'(by omega) = xR := by
      rw [← List.getD_eq_getElem X' 0 (by omega)]
      have hg : X'[X'.length - 1]'(by omega) = X[X.idxOf xL + (X'.length - 1)]'(by omega) := by
        simp only [X', Wall.subSlice, List.getElem_take, List.getElem_drop]
      rw [List.getD_eq_getElem _ _ (by omega), hg]
      have hpos : X.idxOf xL + (X'.length - 1) = X.idxOf xR := by omega
      rw [← List.getD_eq_getElem X 0 (by omega), hpos, List.getD_eq_getElem X 0 hxR_lt, List.getElem_idxOf]
    refine ⟨?_, ?_⟩
    · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), h0_eq]
    · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), hm_eq]
      exact congrArg some (by dsimp only [xR]; congr 1; omega)
  have hY'_ends : Y'.head? = some (rails ⟨n - 1, by omega⟩).last ∧
      Y'.getLast? = some (rails ⟨0, by omega⟩).last := by
    rw [hrails_last ⟨n - 1, by omega⟩, hrails_last ⟨0, by omega⟩]
    have hyL_lt : Y.idxOf yL < Y.length := List.idxOf_lt_length_iff.mpr hyL
    have hlen_Y' : Y'.length = Y.idxOf yL - Y.idxOf yR + 1 := by simp [Y', Wall.subSlice]; omega
    have h0_eq : Y'[0]'(by omega) = yR := by
      simp [Y', Wall.subSlice, List.getElem_idxOf]
    have hm_eq : Y'[Y'.length - 1]'(by omega) = yL := by
      have hg : Y'[Y'.length - 1]'(by omega) = Y[Y.idxOf yR + (Y'.length - 1)]'(by omega) := by
        simp only [Y', Wall.subSlice, List.getElem_take, List.getElem_drop]
      rw [hg]
      have hpos : Y.idxOf yR + (Y'.length - 1) = Y.idxOf yL := by omega
      rw [← List.getD_eq_getElem Y 0 (by omega), hpos, List.getD_eq_getElem Y 0 hyL_lt, List.getElem_idxOf]
    refine ⟨?_, ?_⟩
    · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), h0_eq]
      exact congrArg some (by dsimp only [yR]; congr 1; omega)
    · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), hm_eq]
  obtain ⟨_, hdel_get, _, hdel_surj⟩ := delEdgeEmb_props S.graph Z
  let V_st := (Wall.stripSubgraph SZ Q X' Y').verts
  let E_st := {e | ∃ j : Fin SZ.graph.m,
    j.1 ∈ (Wall.stripSubgraph SZ Q X' Y').edges ∧ (delEdgeEmb S.graph Z j).1 = e}
  have hiso_S : ∀ (j : Fin S.graph.m) (u v : ℕ),
      Joins (S.graph.edge j) u v → u ∉ Z → v ∉ Z →
      u ∈ V_st → u ∉ (rails ⟨0, by omega⟩).verts → u ∉ (rails ⟨n - 1, by omega⟩).verts →
      v ∈ V_st ∧ j.1 ∈ E_st := by
    intro j u v hJ huZ hvZ huV hu0 hun
    have h1Z : (S.graph.edge j).1 ∉ Z := by rcases hJ with ⟨h1, _⟩ | ⟨h1, _⟩; exact h1.symm ▸ huZ; exact h1.symm ▸ hvZ
    have h2Z : (S.graph.edge j).2 ∉ Z := by rcases hJ with ⟨_, h2⟩ | ⟨_, h2⟩; exact h2.symm ▸ hvZ; exact h2.symm ▸ huZ
    obtain ⟨j0, hj0⟩ := hdel_surj j h1Z h2Z
    have hJ0 : Joins (SZ.graph.edge j0) u v := by
      change Joins ((deleteVertsGraph S.graph Z).edge j0) u v
      rw [← hdel_get j0, hj0]; exact hJ
    have hJ0_symm : Joins (SZ.graph.edge j0) v u := hJ0.symm
    have hu_not_bd : u ∉ Wall.boundaryPathsVerts Q := by
      rintro (⟨P, hP, huP⟩ | ⟨P, hP, huP⟩)
      · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0lt, Option.mem_def, Option.some.injEq] at hP
        subst hP
        rcases hrails_verts ⟨0, by omega⟩ with hv0 | hv0
        · exact hu0 (hv0.symm ▸ huP)
        · exact hu0 (hv0.symm ▸ List.mem_reverse.mpr huP)
      · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hmlt, Option.mem_def, Option.some.injEq] at hP
        subst hP
        have hidx_eq : Q.paths[Q.paths.length - 1]'hmlt = Q.paths[n - 1]'(by omega) := by
          congr 1; omega
        rw [hidx_eq] at huP
        rcases hrails_verts ⟨n - 1, by omega⟩ with hvn | hvn
        · exact hun (hvn.symm ▸ huP)
        · exact hun (hvn.symm ▸ List.mem_reverse.mpr huP)
    have hv_in : v ∈ V_st := hIso' j0 u v hJ0 ⟨huV, hu_not_bd⟩
    refine ⟨hv_in, ⟨j0, ?_, congrArg Fin.val hj0⟩⟩
    have hmem_H' : ∀ x, x ∈ V_st → x ∈ (Wall.stripBaseH SZ Q).verts → x ∈ (Wall.stripBaseH' Q X' Y').verts := by
      intro x hxV hxH
      rcases hxV with hx | ⟨B, _, _, hxNot⟩
      · exact hx
      · exact by_contra fun h => hxNot ⟨hxH, h⟩
    have hfin_j0 : (⟨j0.1, j0.2⟩ : Fin SZ.graph.m) = j0 := Fin.ext rfl
    have hu_lt : u < S.graph.n := (hV_sub huV).1
    by_cases hbase : j0.1 ∈ (Wall.stripBaseH' Q X' Y').edges
    · exact Or.inl hbase
    · right
      by_cases huH : u ∈ (Wall.stripBaseH SZ Q).verts
      · by_cases hvH : v ∈ (Wall.stripBaseH SZ Q).verts
        · refine ⟨Wall.chordBridge SZ.graph j0.1 j0.2, ⟨Or.inl ⟨j0.1, j0.2, hbase, ?_, ?_, rfl⟩,
              ⟨u, ⟨?_, huH⟩, ⟨hmem_H' u huV huH, hu_not_bd⟩⟩⟩, rfl, j0.2, ?_, ?_⟩
          · rw [hfin_j0]; rcases hJ0 with ⟨h1, _⟩ | ⟨h1, _⟩; exact h1.symm ▸ huH; exact h1.symm ▸ hvH
          · rw [hfin_j0]; rcases hJ0 with ⟨_, h2⟩ | ⟨_, h2⟩; exact h2.symm ▸ hvH; exact h2.symm ▸ huH
          · rcases hJ0 with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1.symm; exact Or.inr h2.symm
          · rw [hfin_j0]; rcases hJ0 with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact ⟨Or.inl rfl, fun h => h.2 (h1.symm ▸ hmem_H' u huV (h1 ▸ h.1))⟩
            · exact ⟨Or.inl rfl, fun h => h.2 (h1.symm ▸ hmem_H' v hv_in (h1 ▸ h.1))⟩
          · rw [hfin_j0]; rcases hJ0 with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact ⟨Or.inr rfl, fun h => h.2 (h2.symm ▸ hmem_H' v hv_in (h2 ▸ h.1))⟩
            · exact ⟨Or.inr rfl, fun h => h.2 (h2.symm ▸ hmem_H' u huV (h2 ▸ h.1))⟩
        · refine ⟨Wall.compBridge SZ.graph (Wall.stripBaseH SZ Q) v,
            ⟨Or.inr ⟨v, (hV_sub hv_in).1, hvH, ⟨j0, v, u, Relation.ReflTransGen.refl, huH, hJ0_symm⟩, rfl⟩,
             ⟨u, ⟨Or.inr ⟨huH, j0, v, Relation.ReflTransGen.refl, hJ0_symm⟩, huH⟩,
              ⟨hmem_H' u huV huH, hu_not_bd⟩⟩⟩,
            ⟨j0.2, by rw [hfin_j0]; rcases hJ0 with ⟨_, h2⟩ | ⟨h1, _⟩; exact Or.inr (h2.symm ▸ Relation.ReflTransGen.refl); exact Or.inl (h1.symm ▸ Relation.ReflTransGen.refl)⟩,
            j0.2, ?_, ?_⟩
          · rw [hfin_j0]; rcases hJ0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1]; exact ⟨Or.inr ⟨huH, j0, v, Relation.ReflTransGen.refl, hJ0_symm⟩, fun h => h.2 (hmem_H' u huV h.1)⟩
            · rw [h1]; exact ⟨Or.inl Relation.ReflTransGen.refl, fun h => hvH h.1⟩
          · rw [hfin_j0]; rcases hJ0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h2]; exact ⟨Or.inl Relation.ReflTransGen.refl, fun h => hvH h.1⟩
            · rw [h2]; exact ⟨Or.inr ⟨huH, j0, v, Relation.ReflTransGen.refl, hJ0_symm⟩, fun h => h.2 (hmem_H' u huV h.1)⟩
      · rcases huV with huH' | ⟨B, hB, huB, _⟩
        · exfalso; apply huH
          rcases huH' with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (h2.elim (fun h => Wall.isSegmentList_subset hX'_seg u h) (fun h => Wall.isSegmentList_subset hY'_seg u h))
        · rcases hB.1 with ⟨e, he, _, h1H, h2H, rfl⟩ | ⟨c, hc_lt, hcH, hconn, rfl⟩
          · exfalso; rcases huB with h1 | h2; exact huH (h1 ▸ h1H); exact huH (h2 ▸ h2H)
          · have hcu : Wall.SameOffComp SZ.graph (Wall.stripBaseH SZ Q) c u :=
              huB.resolve_right (fun h => huH h.1)
            have hv_comp : v ∉ (Wall.stripBaseH SZ Q).verts → Wall.SameOffComp SZ.graph (Wall.stripBaseH SZ Q) c v := fun hvH => by
              by_cases huv : u = v
              · exact huv ▸ hcu
              · exact Relation.ReflTransGen.tail hcu ⟨hu_lt, (hV_sub hv_in).1, huH, hvH,
                  ⟨huv, SZ.graph.edge j0, List.getElem_mem j0.2, hJ0⟩⟩
            have hv_mem : v ∈ (Wall.trimBridge SZ.graph (Wall.stripBaseH SZ Q) (Wall.stripBaseH' Q X' Y')
                (Wall.compBridge SZ.graph (Wall.stripBaseH SZ Q) c)).verts := by
              by_cases hvH : v ∈ (Wall.stripBaseH SZ Q).verts
              · exact ⟨Or.inr ⟨hvH, j0, u, hcu, hJ0⟩, fun h => h.2 (hmem_H' v hv_in h.1)⟩
              · exact ⟨Or.inl (hv_comp hvH), fun h => hvH h.1⟩
            have hu_mem : u ∈ (Wall.trimBridge SZ.graph (Wall.stripBaseH SZ Q) (Wall.stripBaseH' Q X' Y')
                (Wall.compBridge SZ.graph (Wall.stripBaseH SZ Q) c)).verts :=
              ⟨Or.inl hcu, fun h => huH h.1⟩
            refine ⟨Wall.compBridge SZ.graph (Wall.stripBaseH SZ Q) c, hB,
              ⟨j0.2, by rw [hfin_j0]; rcases hJ0 with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl (h1.symm ▸ hcu); exact Or.inr (h2.symm ▸ hcu)⟩,
              j0.2, ?_, ?_⟩
            · rw [hfin_j0]; rcases hJ0 with ⟨h1, _⟩ | ⟨h1, _⟩; exact h1.symm ▸ hu_mem; exact h1.symm ▸ hv_mem
            · rw [hfin_j0]; rcases hJ0 with ⟨_, h2⟩ | ⟨_, h2⟩; exact h2.symm ▸ hv_mem; exact h2.symm ▸ hu_mem
  refine ⟨{
    rails := rails, X' := X', Y' := Y', V_st := V_st, E_st := E_st, R_st := R_st
    hX'_seg := hX'_seg, hY'_seg := Or.inl hY'_seg, hXY'_disj := hXY'_disj
    hX'_nd := hX'_sub.nodup hndX, hY'_nd := hY'_sub.nodup hndY
    hX'_sub := by
      have heq : (List.ofFn fun i : Fin n => (rails i).first) = xs := by
        apply List.ext_getElem (by simp [hxs_len, hQlen])
        intro i hi1 hi2; simp [hrails_first ⟨i, by simpa using hi1⟩]
      rw [heq]; exact hxs_sub'
    hY'_sub := by
      have heq : (List.ofFn fun i : Fin n => (rails i).last) = ys := by
        apply List.ext_getElem (by simp [hys_len, hQlen])
        intro i hi1 hi2; simp [hrails_last ⟨i, by simpa using hi1⟩]
      rw [heq]; exact hys_sub'
    hX'_ends := hX'_ends, hY'_ends := hY'_ends
    hV_sub := hV_sub, hE_sub := hE_sub, hE_ends := hE_ends
    hrails_V := fun i v hv => Or.inl (Or.inl ⟨Q.paths[i.1]'(hQlen.symm ▸ i.2), List.getElem_mem _,
      (hrails_verts i).elim (fun h => h ▸ hv) (fun h => List.mem_reverse.mp (h ▸ hv))⟩)
    hrails_E := fun i e he => by
      simp only [rails, liftDelPath, List.mem_map] at he
      obtain ⟨j, hj, rfl⟩ := he
      have hjQ : j ∈ (Q.paths[i.1]'(hQlen.symm ▸ i.2)).edges := by
        dsimp only [orientQ] at hj; split_ifs at hj
        · exact hj
        · exact List.mem_reverse.mp hj
      have hiQ : i.1 < Q.paths.length := by omega
      have hPp := (hPl.1.1 _ (List.getElem_mem hiQ)).1
      obtain ⟨k, hk, hjeq⟩ := List.mem_iff_getElem.mp hjQ
      have hjlt : j < (deleteVertsGraph S.graph Z).m := by rw [← hjeq]; exact (hPp.2.2.2.2 ⟨k, hk⟩).1
      rw [dite_eq_left hjlt]
      exact ⟨⟨j, hjlt⟩, Or.inl ⟨Q.paths[i.1]'hiQ, List.getElem_mem hiQ, hjQ⟩, rfl⟩
    hsites_in := fun v hv => Or.inl (Or.inr hv)
    hsites_only := fun v hv hvS => Wall.stripSubgraph_sites_subset hPl' hv hvS
    hisolated := hiso_S
    hR_rend := hR_rend, hR_ord := hR_ord },
    fun i => by
      have hiQ : i.1 < Q.paths.length := by omega
      have hPp := (hPl.1.1 _ (List.getElem_mem hiQ)).1
      have hori : (orientQ i).IsPathIn (deleteVertsGraph S.graph Z) {v | v < S.graph.n}
          {e | e < (deleteVertsGraph S.graph Z).m} := by
        dsimp only [orientQ]; split_ifs
        · exact hPp
        · exact Path.reverse_isPathIn hPp
      have hlift := liftDelPath_isPathIn hori
      exact ⟨hlift.1, hlift.2.1, hlift.2.2.1, hlift.2.2.2.1, fun j =>
        let ⟨h1, _, h3⟩ := hlift.2.2.2.2 j; ⟨h1, h1, h3⟩⟩,
    hrails_verts, hX'_sub, hY'_sub, hV_trim⟩

end MinorDecomp
