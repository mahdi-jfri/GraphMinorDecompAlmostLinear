module

public import MinorDecomp.Torso.Lemma71Emit
public import MinorDecomp.Torso.MapCompressAlgo
public import MinorDecomp.Society.OrderedBagsAlgo
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Linear-time Word-RAM algorithm for Lemma 7.1 (`Lemma71Algo`)

This file implements and verifies the full Word-RAM algorithm of **Lemma 7.1** (Section 7) of M.
Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of
November 27, 2026), together with the linear encoding-size guarantee required by Theorem 2.1
(`SplitContract`):

1. `l71Stage1Apex`: builds `markP` (`K₀ ∪ D`), calls `buildTorsoEdges` to construct the simple
   graph `F_graph` representing `addClique (J.torso (K₀ ∪ D)) X.toFinset`, builds `markZ` (`A ∪ D`)
   and `markA'` / `A'` (`A ∪ D` plus vertices of discarded vortices with `< 4` surviving society
   vertices), and records `(survPtrs, vFaces)` for surviving vortices.
2. `l71Stage2Map`: builds the base-map edge query graph `G_base`, tests membership in `F_graph`
   via `markQueryEdgesInF`, constructs `(baseMapRestrict E₀.map A' F).encode`, and compresses it
   via `mapCompress` to `(M', vFaces')`.
3. `l71Stage3Vortices`: collects surviving-vortex edges outside `Z` into `G_vort`, tests membership
   in `F_graph` via `markQueryEdgesInF`, copies marked edges into `G_vortF`, deduplicates all
   surviving vortices' edges globally via a single `incBuild` + `simpleShadow` call (`keep` bitmap
   from `origE`, guaranteeing `∑ |W'.edges| ≤ F_graph.m`), and emits all surviving vortices via
   `l71EmitAllVortices`.
4. `lemma71Main`, `lemma71Spec`, `lemma71Main_meets`, `lemma71Mod`, `lemma71Mod_noRand`:
   top-level 100% block-preserving procedure and linkable `Module String`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-! ## Pure bridge lemmas for Stage 3 deduplication and Stage 1/2/3 composition -/

/-- If `G'` and `F_graph` are simple graphs with `G'.adj ≤ F_graph.adj`, then `G'.m ≤ F_graph.m`. -/
lemma l71_simple_m_le_of_adj_le {G' F_graph : Graph}
    (hG' : G'.IsSimple) (hF : F_graph.IsSimple)
    (hle : ∀ u v, G'.adj.Adj u v → F_graph.adj.Adj u v) :
    G'.m ≤ F_graph.m := by
  have h1 : G'.m = (G'.edges.map fun e => s(e.1, e.2)).toFinset.card := by
    rw [List.toFinset_card_of_nodup hG'.2.2, List.length_map]; rfl
  have h2 : F_graph.m = (F_graph.edges.map fun e => s(e.1, e.2)).toFinset.card := by
    rw [List.toFinset_card_of_nodup hF.2.2, List.length_map]; rfl
  rw [h1, h2]
  refine Finset.card_le_card fun s hs => ?_
  rw [List.mem_toFinset, List.mem_map] at hs ⊢
  rcases hs with ⟨e, he, rfl⟩
  have hne : e.1 ≠ e.2 := hG'.2.1 e he
  have hadjG : G'.adj.Adj e.1 e.2 := ⟨hne, e, he, Or.inl ⟨rfl, rfl⟩⟩
  have hadjF : F_graph.adj.Adj e.1 e.2 := hle e.1 e.2 hadjG
  rcases hadjF.2 with ⟨e', he', hJ⟩
  refine ⟨e', he', ?_⟩
  rcases hJ with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
  · rw [h1', h2']
  · rw [h1', h2', Sym2.eq_swap]

/-- Sum of `l71MarkedSlice` lengths over a contiguous partition of `[0, m)` equals the full count.
-/
private lemma l71_graph_encode_len (G : Graph) : G.encode.length = 2 + 2 * G.m := by
  unfold Graph.encode encPairs; simp [Graph.m, List.length_flatMap]; wr_omega

private lemma l71_block_split_le (p a b : ℕ) (h : a ≤ b) :
    Assn.block p b = Assn.block p a * Assn.block (p + a) (b - a) := by
  have := l71_block_split p a (b - a)
  rw [Nat.add_sub_cancel' h] at this; exact this

private lemma l71_getD_replicate_zero {n i : ℕ} (hi : i < n) :
    (List.replicate n 0).getD i 0 = 0 := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_replicate]

lemma l71_sum_markedSlice_partition {es : List (ℕ × ℕ)} {keep : List ℕ} {sCnt : ℕ}
    {vfS vfE : List ℕ}
    (h0 : sCnt = 0 → es.length = 0)
    (hpos : 0 < sCnt → vfS.getD 0 0 = 0 ∧ vfE.getD (sCnt - 1) 0 = es.length)
    (hord : ∀ k < sCnt, vfS.getD k 0 ≤ vfE.getD k 0 ∧ vfE.getD k 0 ≤ es.length)
    (hchain : ∀ k, k + 1 < sCnt → vfE.getD k 0 = vfS.getD (k + 1) 0) :
    ((List.finRange sCnt).map fun k =>
      (l71MarkedSlice es keep (vfS.getD k.1 0) (vfE.getD k.1 0)).length).sum =
      (l71MarkedSlice es keep 0 es.length).length := by
  have hgen : ∀ n (hn : n ≤ sCnt),
      (((List.finRange sCnt).take n).map fun k =>
        (l71MarkedSlice es keep (vfS.getD k.1 0) (vfE.getD k.1 0)).length).sum =
      (l71MarkedSlice es keep 0 (if n = 0 then 0 else vfE.getD (n - 1) 0)).length := by
    intro n hn
    induction n with
    | zero => simp [l71MarkedSlice]
    | succ n' ih =>
      have hn' : n' < sCnt := by wr_omega
      have htk : (List.finRange sCnt).take (n' + 1) = (List.finRange sCnt).take n' ++ [⟨n', hn'⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; wr_omega), Option.toList_some]; simp
      rw [htk, List.map_append, List.sum_append, ih (by wr_omega)]
      simp only [List.map_singleton, List.sum_singleton, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hlo : (if n' = 0 then 0 else vfE.getD (n' - 1) 0) = vfS.getD n' 0 := by
        by_cases h0' : n' = 0
        · subst h0'; exact (hpos (by wr_omega)).1.symm
        · simp only [h0', ↓reduceIte]
          have := hchain (n' - 1) (by wr_omega)
          simpa [Nat.sub_add_cancel (by wr_omega : 1 ≤ n')] using this
      rw [hlo]
      have hle := (hord n' hn').1
      have happ : l71MarkedSlice es keep 0 (vfS.getD n' 0) ++
          l71MarkedSlice es keep (vfS.getD n' 0) (vfE.getD n' 0) =
          l71MarkedSlice es keep 0 (vfE.getD n' 0) := by
        unfold l71MarkedSlice
        simp only [Nat.sub_zero, Nat.zero_add]
        have hsplit : vfE.getD n' 0 = vfS.getD n' 0 + (vfE.getD n' 0 - vfS.getD n' 0) := by wr_omega
        conv_rhs => rw [hsplit, List.range_add (n := vfS.getD n' 0) (m := vfE.getD n' 0 - vfS.getD n' 0),
          List.filter_append, List.map_append]
        congr 1
        rw [List.filter_map, List.map_map]; rfl
      rw [← List.length_append, happ]
  have hfull := hgen sCnt le_rfl
  rw [show (List.finRange sCnt).take sCnt = List.finRange sCnt by exact List.take_of_length_le (by simp)] at hfull
  rw [hfull]
  by_cases hc : sCnt = 0
  · simp [hc, h0 hc]
  · rw [ite_eq_right hc, (hpos (by wr_omega)).2]

/-- Count of nonzero entries in `markListRun (List.replicate m 0) origE` is at most `origE.length`. -/
lemma l71_markedSlice_markListRun_le {es : List (ℕ × ℕ)} {origE : List ℕ}
    (horig : ∀ x ∈ origE, x < es.length) :
    (l71MarkedSlice es (markListRun (List.replicate es.length 0) origE) 0 es.length).length ≤
      origE.length := by
  wr_set keep := markListRun (List.replicate es.length 0) origE
  unfold l71MarkedSlice
  rw [List.length_map, Nat.sub_zero]
  have hnd : ((List.range es.length).filter fun d => decide (keep.getD (0 + d) 0 ≠ 0)).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have hsub : ((List.range es.length).filter fun d => decide (keep.getD (0 + d) 0 ≠ 0)).toFinset ⊆
      origE.toFinset := by
    intro d hd
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq, Nat.zero_add] at hd ⊢
    by_contra hnot
    have hzero : keep.getD d 0 = 0 := by
      have hml : ∀ (xs ms : List ℕ), (∀ x ∈ xs, x < ms.length) → d ∉ xs →
          (markListRun ms xs).getD d 0 = ms.getD d 0 := by
        intro xs
        induction xs with
        | nil => intros; rfl
        | cons x xs' ih =>
          intro ms hms hd_not
          have hx : x < ms.length := hms x (List.mem_cons_self ..)
          have hne : d ≠ x := fun h => hd_not (h ▸ List.mem_cons_self ..)
          change (markListRun (ms.set x 1) xs').getD d 0 = ms.getD d 0
          rw [ih (ms.set x 1) (fun y hy => by simpa using hms y (List.mem_cons_of_mem x hy))
            (fun h => hd_not (List.mem_cons_of_mem x h)), l71_getD_set hx, ite_eq_right hne]
      have := hml origE (List.replicate es.length 0) (by simpa using horig) hnot
      rw [this]; exact l71_getD_replicate_zero hd.1
    exact hd.2 hzero
  exact (Finset.card_le_card hsub).trans (List.toFinset_card_le origE)

/-- `markListRun` sets every element of `xs` to `1` (nonzero). -/
lemma l71_markListRun_mem_ne_zero {ms xs : List ℕ} (hxs : ∀ x ∈ xs, x < ms.length) {v : ℕ}
    (hv : v ∈ xs) : (markListRun ms xs).getD v 0 ≠ 0 := by
  induction xs generalizing ms with
  | nil => simp at hv
  | cons x xs' ih =>
    have hx : x < ms.length := hxs x (List.mem_cons_self ..)
    change (markListRun (ms.set x 1) xs').getD v 0 ≠ 0
    rcases List.mem_cons.mp hv with rfl | hv'
    · by_cases hmem : v ∈ xs'
      · exact ih (fun y hy => by simpa using hxs y (List.mem_cons_of_mem v hy)) hmem
      · have hstay : ∀ (ys m : List ℕ), (∀ y ∈ ys, y < m.length) → v ∉ ys →
            (markListRun m ys).getD v 0 = m.getD v 0 := by
          intro ys
          induction ys with
          | nil => intros; rfl
          | cons y ys' ihy =>
            intro m hm hvn
            have hy : y < m.length := hm y (List.mem_cons_self ..)
            have hne : v ≠ y := fun h => hvn (by rw [h]; exact List.mem_cons_self ..)
            change (markListRun (m.set y 1) ys').getD v 0 = m.getD v 0
            rw [ihy (m.set y 1) (fun z hz => by simpa using hm z (List.mem_cons_of_mem y hz))
              (fun h => hvn (List.mem_cons_of_mem y h)), l71_getD_set hy, ite_eq_right hne]
        rw [hstay xs' (ms.set v 1) (fun y hy => by simpa using hxs y (List.mem_cons_of_mem v hy)) hmem,
          l71_getD_set hx, ite_eq_left rfl]
        wr_omega
    · exact ih (fun y hy => by simpa using hxs y (List.mem_cons_of_mem x hy)) hv'

/-- `markListRun` starting from `ms` marks `v` iff `ms[v] ≠ 0 ∨ v ∈ xs`. -/
lemma l71_markListRun_getD_ne_zero_iff {ms xs : List ℕ} (hxs : ∀ x ∈ xs, x < ms.length)
    {v : ℕ} (hv : v < ms.length) :
    (markListRun ms xs).getD v 0 ≠ 0 ↔ ms.getD v 0 ≠ 0 ∨ v ∈ xs := by
  induction xs generalizing ms with
  | nil => simp [markListRun]
  | cons x xs' ih =>
    have hx : x < ms.length := hxs x (List.mem_cons_self ..)
    change (markListRun (ms.set x 1) xs').getD v 0 ≠ 0 ↔ ms.getD v 0 ≠ 0 ∨ v ∈ x :: xs'
    rw [ih (fun y hy => by simpa using hxs y (List.mem_cons_of_mem x hy)) (by simpa using hv),
      l71_getD_set hx, List.mem_cons]
    by_cases hvx : v = x
    · subst hvx; simp
    · simp [hvx]

/-- Core Stage-3 correctness lemma: deduplicating `GvF` via `simpleShadow` + `keep` from `origE`
preserves every valid edge of every surviving vortex `k` (using pairwise vertex-disjointness of
vortices!) and keeps total edge count `≤ F_graph.m`. -/
lemma l71_stage3_edges_correct
    {E₀ : AlmostEmbedding} {L : SimpleGraph ℕ} {K₀ A Z : Finset ℕ}
    {F_graph Gv GvF G' : Graph} {markZ inFVort vEdgeStart vEdgeEnd vfStart vfEnd origE : List ℕ}
    (hAE : E₀.IsAlmostEmbedding L (K₀ \ A))
    (hF_simp : F_graph.IsSimple)
    (hZiff : ∀ u < F_graph.n, markZ.getD u 0 ≠ 0 ↔ u ∈ Z)
    (hK₀_lt : K₀ ⊆ Finset.range F_graph.n)
    (hGv_edges : Gv.edges = l71SurvVortEdges E₀.vortices (l71SurvFin E₀.vortices markZ) markZ
      (l71SurvFin E₀.vortices markZ).length)
    (hvS_len : vEdgeStart.length = (l71SurvFin E₀.vortices markZ).length)
    (hvE_len : vEdgeEnd.length = (l71SurvFin E₀.vortices markZ).length)
    (hvSE_eq : ∀ k : Fin (l71SurvFin E₀.vortices markZ).length,
      vEdgeStart.getD k.1 0 = (l71SurvVortEdges E₀.vortices (l71SurvFin E₀.vortices markZ) markZ k.1).length ∧
      vEdgeEnd.getD k.1 0 = (l71SurvVortEdges E₀.vortices (l71SurvFin E₀.vortices markZ) markZ (k.1 + 1)).length)
    (_hinF_len : inFVort.length = Gv.m)
    (hinF_iff : ∀ eid < Gv.m, inFVort.getD eid 0 ≠ 0 ↔
      F_graph.adj.Adj (Gv.edges.getD eid (0, 0)).1 (Gv.edges.getD eid (0, 0)).2)
    (hGvF_edges : GvF.edges = l71MarkedSlice Gv.edges inFVort 0 Gv.m)
    (hvfS_len : vfStart.length = (l71SurvFin E₀.vortices markZ).length)
    (hvfE_len : vfEnd.length = (l71SurvFin E₀.vortices markZ).length)
    (hvfSE_eq : ∀ k < (l71SurvFin E₀.vortices markZ).length,
      vfStart.getD k 0 = (l71MarkedSlice Gv.edges inFVort 0 (vEdgeStart.getD k 0)).length ∧
      vfEnd.getD k 0 = (l71MarkedSlice Gv.edges inFVort 0 (vEdgeEnd.getD k 0)).length)
    (hsh : IsSimpleShadow GvF G' origE) :
    let survFin := l71SurvFin E₀.vortices markZ
    let keep := markListRun (List.replicate GvF.m 0) origE
    (∀ k : Fin survFin.length,
      let W0 := E₀.vortices[survFin[k]]
      let es' := l71MarkedSlice GvF.edges keep (vfStart.getD k.1 0) (vfEnd.getD k.1 0)
      (∀ e ∈ es', e ∈ W0.edges ∧ e.1 ∉ Z ∧ e.2 ∉ Z ∧ F_graph.adj.Adj e.1 e.2) ∧
      (∀ u v, (∃ e ∈ W0.edges, e.1 ∉ Z ∧ e.2 ∉ Z ∧ F_graph.adj.Adj e.1 e.2 ∧ Joins e u v) →
        ∃ e' ∈ es', Joins e' u v)) ∧
    ((List.finRange survFin.length).map fun k =>
      (l71MarkedSlice GvF.edges keep (vfStart.getD k.1 0) (vfEnd.getD k.1 0)).length).sum ≤ F_graph.m := by
  wr_set survFin := l71SurvFin E₀.vortices markZ
  wr_set keep := markListRun (List.replicate GvF.m 0) origE
  have hV_props := hAE.2.2.2.2.1
  have hV_disj := hAE.2.2.2.2.2.2.2.1
  have hsurv_nd : survFin.Nodup := (List.nodup_finRange _).filter _
  -- Helper: slice `[vEdgeStart[k], vEdgeEnd[k])` of `Gv.edges` is exactly
  -- `l71FilterVortEdges W_k.edges markZ`
  have hGv_slice : ∀ k : Fin survFin.length, ∀ idx,
      vEdgeStart.getD k.1 0 ≤ idx → idx < vEdgeEnd.getD k.1 0 →
      Gv.edges.getD idx (0, 0) ∈ l71FilterVortEdges (E₀.vortices[survFin[k]]).edges markZ := by
    intro k idx hlo hhi
    obtain ⟨hs, he⟩ := hvSE_eq k
    have hsplit : Gv.edges =
        l71SurvVortEdges E₀.vortices survFin markZ k.1 ++
        l71FilterVortEdges (E₀.vortices[survFin[k]]).edges markZ ++
        ((survFin.drop (k.1 + 1)).flatMap fun i => l71FilterVortEdges (E₀.vortices[i]).edges markZ) := by
      rw [hGv_edges]
      unfold l71SurvVortEdges
      have h1 : survFin = survFin.take k.1 ++ [survFin[k]] ++ survFin.drop (k.1 + 1) := by
        have htd := List.take_append_drop k.1 survFin
        rw [List.drop_eq_getElem_cons k.2] at htd
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        exact htd.symm
      conv_lhs => rw [List.take_length, h1]
      simp only [List.flatMap_append, List.flatMap_singleton]
    have hlen_mid : (l71FilterVortEdges (E₀.vortices[survFin[k]]).edges markZ).length =
        vEdgeEnd.getD k.1 0 - vEdgeStart.getD k.1 0 := by
      rw [he, hs]
      unfold l71SurvVortEdges
      rw [List.take_add_one, List.getElem?_eq_getElem k.2, Option.toList_some,
        List.flatMap_append, List.flatMap_singleton, List.length_append]
      simp only [Fin.getElem_fin]; wr_omega
    have hidx_lt : idx < Gv.edges.length := by
      rw [hsplit, List.length_append, List.length_append]; wr_omega
    rw [List.getD_eq_getElem _ _ hidx_lt]
    have hget : Gv.edges[idx]'hidx_lt =
        (l71FilterVortEdges (E₀.vortices[survFin[k]]).edges markZ)[idx - vEdgeStart.getD k.1 0]'(by wr_omega) := by
      simp only [hsplit]
      rw [List.getElem_append_left (by rw [List.length_append]; wr_omega),
        List.getElem_append_right (by wr_omega)]
      congr 1; wr_omega
    rw [hget]
    exact List.getElem_mem (by wr_omega)
  -- Helper: slice `[vfStart[k], vfEnd[k])` of `GvF.edges` equals
  -- `l71MarkedSlice Gv.edges inFVort vEdgeStart[k] vEdgeEnd[k]`
  have hGvF_slice_eq : ∀ k : Fin survFin.length, ∀ idx,
      vfStart.getD k.1 0 ≤ idx → idx < vfEnd.getD k.1 0 →
      ∃ eid, vEdgeStart.getD k.1 0 ≤ eid ∧ eid < vEdgeEnd.getD k.1 0 ∧
        inFVort.getD eid 0 ≠ 0 ∧ GvF.edges.getD idx (0, 0) = Gv.edges.getD eid (0, 0) := by
    intro k idx hlo hhi
    obtain ⟨hfs, hfe⟩ := hvfSE_eq k.1 k.2
    obtain ⟨hvs, hve⟩ := hvSE_eq k
    have hv_ord : vEdgeStart.getD k.1 0 ≤ vEdgeEnd.getD k.1 0 ∧ vEdgeEnd.getD k.1 0 ≤ Gv.m := by
      rw [hvs, hve, show Gv.m = Gv.edges.length from rfl, hGv_edges]
      unfold l71SurvVortEdges
      have h1 : (survFin.take k.1).flatMap (fun i => l71FilterVortEdges (E₀.vortices[i]).edges markZ) ++
          l71FilterVortEdges (E₀.vortices[survFin[k]]).edges markZ =
          (survFin.take (k.1 + 1)).flatMap (fun i => l71FilterVortEdges (E₀.vortices[i]).edges markZ) := by
        rw [List.take_add_one, List.getElem?_eq_getElem k.2, Option.toList_some,
          List.flatMap_append, List.flatMap_singleton]; rfl
      have h2 := List.take_append_drop (k.1 + 1) survFin
      constructor
      · rw [← h1, List.length_append]; wr_omega
      · rw [List.take_length]
        conv_rhs => rw [← h2, List.flatMap_append, List.length_append]
        wr_omega
    have hsplit : GvF.edges =
        l71MarkedSlice Gv.edges inFVort 0 (vEdgeStart.getD k.1 0) ++
        l71MarkedSlice Gv.edges inFVort (vEdgeStart.getD k.1 0) (vEdgeEnd.getD k.1 0) ++
        l71MarkedSlice Gv.edges inFVort (vEdgeEnd.getD k.1 0) Gv.m := by
      rw [hGvF_edges]
      have h1 : l71MarkedSlice Gv.edges inFVort 0 (vEdgeStart.getD k.1 0) ++
          l71MarkedSlice Gv.edges inFVort (vEdgeStart.getD k.1 0) (vEdgeEnd.getD k.1 0) =
          l71MarkedSlice Gv.edges inFVort 0 (vEdgeEnd.getD k.1 0) := by
        unfold l71MarkedSlice
        simp only [Nat.sub_zero, Nat.zero_add]
        have hs : vEdgeEnd.getD k.1 0 = vEdgeStart.getD k.1 0 + (vEdgeEnd.getD k.1 0 - vEdgeStart.getD k.1 0) := by wr_omega
        conv_rhs => rw [hs, List.range_add (n := vEdgeStart.getD k.1 0) (m := vEdgeEnd.getD k.1 0 - vEdgeStart.getD k.1 0),
          List.filter_append, List.map_append]
        congr 1; rw [List.filter_map, List.map_map]; rfl
      have h2 : l71MarkedSlice Gv.edges inFVort 0 (vEdgeEnd.getD k.1 0) ++
          l71MarkedSlice Gv.edges inFVort (vEdgeEnd.getD k.1 0) Gv.m =
          l71MarkedSlice Gv.edges inFVort 0 Gv.m := by
        unfold l71MarkedSlice
        simp only [Nat.sub_zero, Nat.zero_add]
        have hs : Gv.m = vEdgeEnd.getD k.1 0 + (Gv.m - vEdgeEnd.getD k.1 0) := by wr_omega
        conv_rhs => rw [hs, List.range_add (n := vEdgeEnd.getD k.1 0) (m := Gv.m - vEdgeEnd.getD k.1 0),
          List.filter_append, List.map_append]
        congr 1; rw [List.filter_map, List.map_map]; rfl
      rw [h1, h2]
    have hmid_len : (l71MarkedSlice Gv.edges inFVort (vEdgeStart.getD k.1 0) (vEdgeEnd.getD k.1 0)).length =
        vfEnd.getD k.1 0 - vfStart.getD k.1 0 := by
      rw [hfe, hfs]
      have h1 : l71MarkedSlice Gv.edges inFVort 0 (vEdgeStart.getD k.1 0) ++
          l71MarkedSlice Gv.edges inFVort (vEdgeStart.getD k.1 0) (vEdgeEnd.getD k.1 0) =
          l71MarkedSlice Gv.edges inFVort 0 (vEdgeEnd.getD k.1 0) := by
        unfold l71MarkedSlice; simp only [Nat.sub_zero, Nat.zero_add]
        have hs : vEdgeEnd.getD k.1 0 = vEdgeStart.getD k.1 0 + (vEdgeEnd.getD k.1 0 - vEdgeStart.getD k.1 0) := by wr_omega
        conv_rhs => rw [hs, List.range_add (n := vEdgeStart.getD k.1 0) (m := vEdgeEnd.getD k.1 0 - vEdgeStart.getD k.1 0),
          List.filter_append, List.map_append]
        congr 1; rw [List.filter_map, List.map_map]; rfl
      rw [← h1, List.length_append]; wr_omega
    have hidx_lt : idx < GvF.edges.length := by
      rw [hsplit, List.length_append, List.length_append]; wr_omega
    have hmem : GvF.edges.getD idx (0, 0) ∈
        l71MarkedSlice Gv.edges inFVort (vEdgeStart.getD k.1 0) (vEdgeEnd.getD k.1 0) := by
      rw [List.getD_eq_getElem _ _ hidx_lt]
      have hget : GvF.edges[idx]'hidx_lt =
          (l71MarkedSlice Gv.edges inFVort (vEdgeStart.getD k.1 0) (vEdgeEnd.getD k.1 0))[idx - vfStart.getD k.1 0]'(by wr_omega) := by
        simp only [hsplit]
        rw [List.getElem_append_left (by rw [List.length_append]; wr_omega),
          List.getElem_append_right (by wr_omega)]
        congr 1; wr_omega
      rw [hget]; exact List.getElem_mem (by wr_omega)
    simp only [l71MarkedSlice, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hmem
    rcases hmem with ⟨d, ⟨hd, hnz⟩, heq⟩
    exact ⟨vEdgeStart.getD k.1 0 + d, by wr_omega, by wr_omega, hnz, heq.symm⟩
  -- Every edge in `GvF.edges` is adjacent in `F_graph`
  have hGvF_adj_F : ∀ e ∈ GvF.edges, F_graph.adj.Adj e.1 e.2 := by
    intro e he
    rw [hGvF_edges] at he
    simp only [l71MarkedSlice, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq,
      Nat.sub_zero, Nat.zero_add] at he
    rcases he with ⟨eid, ⟨heid, hnz⟩, rfl⟩
    exact (hinF_iff eid heid).mp hnz
  -- Therefore `G'.adj ≤ F_graph.adj`, so `G'.m ≤ F_graph.m`!
  have hG'_m_le : G'.m ≤ F_graph.m := by
    apply l71_simple_m_le_of_adj_le hsh.2.1 hF_simp
    intro u v huv
    rw [hsh.2.2.1] at huv
    rcases huv.2 with ⟨e, he, hJ⟩
    have hadj := hGvF_adj_F e he
    rcases hJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact hadj.symm
  -- Partition properties for `(vfStart, vfEnd)`
  have hvf_part0 : survFin.length = 0 → GvF.edges.length = 0 := fun h0 => by
    have hgv0 : Gv.m = 0 := by
      change Gv.edges.length = 0
      rw [hGv_edges, h0]; simp [l71SurvVortEdges]
    rw [hGvF_edges, hgv0]; simp [l71MarkedSlice]
  have hvf_pos : 0 < survFin.length → vfStart.getD 0 0 = 0 ∧ vfEnd.getD (survFin.length - 1) 0 = GvF.edges.length := by
    intro hpos
    obtain ⟨hfs0, _⟩ := hvfSE_eq 0 hpos
    obtain ⟨_, hfeL⟩ := hvfSE_eq (survFin.length - 1) (by wr_omega)
    obtain ⟨hvs0, _⟩ := hvSE_eq ⟨0, hpos⟩
    obtain ⟨_, hveL⟩ := hvSE_eq ⟨survFin.length - 1, by wr_omega⟩
    have hvs0' : vEdgeStart.getD 0 0 = 0 := by simpa [l71SurvVortEdges] using hvs0
    have hveL' : vEdgeEnd.getD (survFin.length - 1) 0 = Gv.m := by
      rw [show survFin.length - 1 + 1 = survFin.length by wr_omega] at hveL
      rw [show Gv.m = Gv.edges.length from rfl, hGv_edges]; exact hveL
    exact ⟨by rw [hfs0, hvs0']; simp [l71MarkedSlice], by rw [hfeL, hveL', hGvF_edges]⟩
  have hvf_ord : ∀ k < survFin.length, vfStart.getD k 0 ≤ vfEnd.getD k 0 ∧ vfEnd.getD k 0 ≤ GvF.edges.length := by
    intro k hk
    obtain ⟨hfs, hfe⟩ := hvfSE_eq k hk
    obtain ⟨hvs, hve⟩ := hvSE_eq ⟨k, hk⟩
    have hle1 : vEdgeStart.getD k 0 ≤ vEdgeEnd.getD k 0 := by
      rw [hvs, hve]; unfold l71SurvVortEdges
      rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.flatMap_append, List.length_append]; wr_omega
    have hle2 : vEdgeEnd.getD k 0 ≤ Gv.m := by
      dsimp only at hve
      rw [hve, show Gv.m = Gv.edges.length from rfl, hGv_edges]; unfold l71SurvVortEdges
      have hsp := List.take_append_drop (k + 1) survFin
      rw [List.take_length]
      conv_rhs => rw [← hsp, List.flatMap_append, List.length_append]
      wr_omega
    have hmono : ∀ a b, a ≤ b → (l71MarkedSlice Gv.edges inFVort 0 a).length ≤ (l71MarkedSlice Gv.edges inFVort 0 b).length := by
      intro a b hab
      have happ : l71MarkedSlice Gv.edges inFVort 0 a ++ l71MarkedSlice Gv.edges inFVort a b =
          l71MarkedSlice Gv.edges inFVort 0 b := by
        unfold l71MarkedSlice; simp only [Nat.sub_zero, Nat.zero_add]
        have hs : b = a + (b - a) := by wr_omega
        conv_rhs => rw [hs, List.range_add (n := a) (m := b - a), List.filter_append, List.map_append]
        congr 1; rw [List.filter_map, List.map_map]; rfl
      rw [← happ, List.length_append]; wr_omega
    exact ⟨by rw [hfs, hfe]; exact hmono _ _ hle1, by rw [hfe, hGvF_edges]; exact hmono _ _ hle2⟩
  have hvf_chain : ∀ k, k + 1 < survFin.length → vfEnd.getD k 0 = vfStart.getD (k + 1) 0 := by
    intro k hk
    rw [(hvfSE_eq k (by wr_omega)).2, (hvfSE_eq (k + 1) hk).1,
      (hvSE_eq ⟨k, by wr_omega⟩).2, (hvSE_eq ⟨k + 1, hk⟩).1]
  -- Every index `idx < GvF.m` belongs to some unique vortex slice `k'`
  have hex_slice : ∀ idx < GvF.edges.length, ∃ k : Fin survFin.length,
      vfStart.getD k.1 0 ≤ idx ∧ idx < vfEnd.getD k.1 0 := by
    intro idx hidx
    have hpos : 0 < survFin.length := by by_contra h0; exact absurd hidx (by rw [hvf_part0 (by wr_omega)]; wr_omega)
    have hgen : ∀ n (hn : n ≤ survFin.length), 0 < n → idx < vfEnd.getD (n - 1) 0 →
        ∃ k : Fin survFin.length, k.1 < n ∧ vfStart.getD k.1 0 ≤ idx ∧ idx < vfEnd.getD k.1 0 := by
      intro n hn hn0 hlt
      induction n with
      | zero => wr_omega
      | succ n' ih =>
        by_cases h0 : n' = 0
        · subst h0; exact ⟨⟨0, hpos⟩, by wr_omega, by rw [(hvf_pos hpos).1]; wr_omega, hlt⟩
        · by_cases hlt' : idx < vfEnd.getD (n' - 1) 0
          · obtain ⟨k, hk, h1, h2⟩ := ih (by wr_omega) (by wr_omega) hlt'
            exact ⟨k, by wr_omega, h1, h2⟩
          · have hch := hvf_chain (n' - 1) (by wr_omega)
            rw [show n' - 1 + 1 = n' by wr_omega] at hch
            exact ⟨⟨n', by wr_omega⟩, by dsimp; wr_omega, by rw [← hch]; wr_omega, by simpa only [Nat.add_sub_cancel] using hlt⟩
    obtain ⟨k, _, h1, h2⟩ := hgen survFin.length le_rfl hpos (by rw [(hvf_pos hpos).2]; exact hidx)
    exact ⟨k, h1, h2⟩
  have horig_lt : ∀ x ∈ origE, x < GvF.edges.length := by
    intro x hx
    rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
    have hj' : j < G'.m := by rw [← hsh.2.2.2.1]; exact hj
    rw [← l71_getD_lt hj]; exact (hsh.2.2.2.2.2 j hj').1
  constructor
  · intro k
    wr_set W0 := E₀.vortices[survFin[k]]
    have hW0_mem : W0 ∈ E₀.vortices := List.getElem_mem (survFin[k]).2
    constructor
    · intro e he
      simp only [l71MarkedSlice, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at he
      rcases he with ⟨d, ⟨hd, _⟩, rfl⟩
      obtain ⟨eid, hlo, hhi, hnz, heq⟩ := hGvF_slice_eq k (vfStart.getD k.1 0 + d) (by wr_omega) (by wr_omega)
      rw [heq]
      have hmemF := hGv_slice k eid hlo hhi
      simp only [l71FilterVortEdges, List.mem_filter, decide_eq_true_eq] at hmemF
      rcases hmemF with ⟨heW0, hz1, hz2, _⟩
      have hv1 := ((hV_props W0 hW0_mem).2 _ heW0).1
      have hv2 := ((hV_props W0 hW0_mem).2 _ heW0).2.1
      have hl1 : (Gv.edges.getD eid (0, 0)).1 < F_graph.n :=
        Finset.mem_range.mp (hK₀_lt (Finset.mem_sdiff.mp ((hV_props W0 hW0_mem).1 _ hv1).1).1)
      have hl2 : (Gv.edges.getD eid (0, 0)).2 < F_graph.n :=
        Finset.mem_range.mp (hK₀_lt (Finset.mem_sdiff.mp ((hV_props W0 hW0_mem).1 _ hv2).1).1)
      have h1Z : (Gv.edges.getD eid (0, 0)).1 ∉ Z := fun h => (hZiff _ hl1).mpr h hz1
      have h2Z : (Gv.edges.getD eid (0, 0)).2 ∉ Z := fun h => (hZiff _ hl2).mpr h hz2
      have heid_lt : eid < Gv.m := by
        have hv_le : vEdgeEnd.getD k.1 0 ≤ Gv.m := by
          rw [(hvSE_eq k).2, show Gv.m = Gv.edges.length from rfl, hGv_edges]; unfold l71SurvVortEdges
          have hsp := List.take_append_drop (k.1 + 1) survFin
          rw [List.take_length]
          conv_rhs => rw [← hsp, List.flatMap_append, List.length_append]
          wr_omega
        wr_omega
      exact ⟨heW0, h1Z, h2Z, (hinF_iff eid heid_lt).mp hnz⟩
    · rintro u v ⟨e, heW0, h1Z, h2Z, hFadj, hJ⟩
      have hne_e : e.1 ≠ e.2 := F_graph.adj.ne_of_adj hFadj
      have hv1 := ((hV_props W0 hW0_mem).2 e heW0).1
      have hv2 := ((hV_props W0 hW0_mem).2 e heW0).2.1
      have hl1 : e.1 < F_graph.n :=
        Finset.mem_range.mp (hK₀_lt (Finset.mem_sdiff.mp ((hV_props W0 hW0_mem).1 _ hv1).1).1)
      have hl2 : e.2 < F_graph.n :=
        Finset.mem_range.mp (hK₀_lt (Finset.mem_sdiff.mp ((hV_props W0 hW0_mem).1 _ hv2).1).1)
      have hz1 : markZ.getD e.1 0 = 0 := not_not.mp fun h => h1Z ((hZiff _ hl1).mp h)
      have hz2 : markZ.getD e.2 0 = 0 := not_not.mp fun h => h2Z ((hZiff _ hl2).mp h)
      have he_filt : e ∈ l71FilterVortEdges W0.edges markZ := by
        simp only [l71FilterVortEdges, List.mem_filter, decide_eq_true_eq]
        exact ⟨heW0, hz1, hz2, hne_e⟩
      have he_Gv : e ∈ Gv.edges := by
        rw [hGv_edges]; unfold l71SurvVortEdges
        rw [List.take_length, List.mem_flatMap]
        exact ⟨survFin[k], List.getElem_mem k.2, he_filt⟩
      rcases List.mem_iff_getElem.mp he_Gv with ⟨eid, heid, rfl⟩
      have hnz : inFVort.getD eid 0 ≠ 0 :=
        (hinF_iff eid heid).mpr (by rw [List.getD_eq_getElem _ _ heid]; exact hFadj)
      have he_GvF : Gv.edges[eid]'heid ∈ GvF.edges := by
        rw [hGvF_edges]; unfold l71MarkedSlice
        simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq,
          Nat.sub_zero, Nat.zero_add]
        exact ⟨eid, ⟨heid, hnz⟩, List.getD_eq_getElem _ _ heid⟩
      have hadj_GvF : GvF.adj.Adj u v := by
        have hne_uv : u ≠ v := by rcases hJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hne_e; exact hne_e.symm]
        exact ⟨hne_uv, Gv.edges[eid]'heid, he_GvF, hJ⟩
      have hadj_G' : G'.adj.Adj u v := by rw [hsh.2.2.1]; exact hadj_GvF
      rcases hadj_G'.2 with ⟨eG', heG', hJG'⟩
      rcases List.mem_iff_getElem.mp heG' with ⟨j, hj, rfl⟩
      obtain ⟨hidx_lt, hJidx⟩ := hsh.2.2.2.2.2 j hj
      wr_set idx := origE.getD j 0
      have hidx_mem : idx ∈ origE := by
        have hj' : j < origE.length := by rw [hsh.2.2.2.1]; exact hj
        unfold idx; rw [l71_getD_lt hj']; exact List.getElem_mem hj'
      have hkeep_nz : keep.getD idx 0 ≠ 0 :=
        l71_markListRun_mem_ne_zero (fun x hx => by rw [List.length_replicate]; exact horig_lt x hx) hidx_mem
      have hJ_idx_uv : Joins (GvF.edges.getD idx (0, 0)) u v := by
        rw [List.getD_eq_getElem _ _ hj] at hJidx
        rcases hJG' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · rw [h1', h2'] at hJidx; exact hJidx
        · rw [h1', h2'] at hJidx; rcases hJidx with ⟨a, b⟩ | ⟨a, b⟩
          · exact Or.inr ⟨a, b⟩
          · exact Or.inl ⟨a, b⟩
      -- Show `idx` belongs to slice `k` by vertex-disjointness of vortices!
      obtain ⟨k', hk'lo, hk'hi⟩ := hex_slice idx hidx_lt
      have hk'_eq : k' = k := by
        obtain ⟨eid', hlo', hhi', _, heq'⟩ := hGvF_slice_eq k' idx hk'lo hk'hi
        have he_W' : Gv.edges.getD eid' (0, 0) ∈ (E₀.vortices[survFin[k']]).edges :=
          (List.mem_filter.mp (hGv_slice k' eid' hlo' hhi')).1
        have hu_W0 : u ∈ W0.verts := by rcases hJ with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact hv1; exact hv2]
        have hu_W' : u ∈ (E₀.vortices[survFin[k']]).verts := by
          have hp := (hV_props _ (List.getElem_mem (survFin[k']).2)).2 _ he_W'
          rw [heq'] at hJ_idx_uv
          rcases hJ_idx_uv with ⟨h1', _⟩ | ⟨_, h2'⟩
          · rw [← h1']; exact hp.1
          · rw [← h2']; exact hp.2.1
        by_contra hne_k
        have hne_sf : survFin[k'] ≠ survFin[k] := fun h =>
          hne_k (List.nodup_iff_injective_getElem.mp hsurv_nd h)
        exact hV_disj (survFin[k']) (survFin[k]) hne_sf u hu_W' hu_W0
      subst hk'_eq
      refine ⟨GvF.edges.getD idx (0, 0), ?_, hJ_idx_uv⟩
      unfold l71MarkedSlice
      simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
      refine ⟨idx - vfStart.getD k'.1 0, ⟨by wr_omega, ?_⟩, ?_⟩
      · rwa [show vfStart.getD k'.1 0 + (idx - vfStart.getD k'.1 0) = idx by wr_omega]
      · rw [show vfStart.getD k'.1 0 + (idx - vfStart.getD k'.1 0) = idx by wr_omega]
  · rw [l71_sum_markedSlice_partition hvf_part0 hvf_pos hvf_ord hvf_chain]
    exact (l71_markedSlice_markListRun_le horig_lt).trans (by rw [hsh.2.2.2.1]; exact hG'_m_le)

/-! ## Top-level space budget and stage procedures -/

/-- Total scratch space (in words) for `lemma71Main` (reused cleanly via sequential slices). -/
def lemma71Space (n m degBound xLen e0Len : ℕ) : ℕ :=
  let mCap := torsoCandCap m degBound xLen
  (4 * n + 2 * e0Len + 4) +
  (14 * e0Len + 4 + mapCompressSpace e0Len) +
  (11 * e0Len + n + 4) +
  torsoBuildSpace n m degBound xLen +
  markQuerySpace n mCap e0Len +
  markQuerySpace n mCap e0Len +
  (n + 1 + 4 * e0Len) +
  (2 + 3 * e0Len + n)

/-- Stage 1 of Lemma 7.1: build `markP`, call `buildTorsoEdges` → `F_graph`, build `markZ`,
build `markA'` and `a'Buf`, and scan `E₀.vortices` via `l71ScanVortices`.
Writes `a'Out.length` at `mem[infoPtr]` and returns `sCnt`. -/
wram_def l71Stage1Apex (copyP fillP markListP buildTorsoP appendUnseenP scanVortP : ℕ)
    (jPtr, aPtr, aLen, k0MarkPtr, e0Ptr, dPtr, dLen, xPtr, xLen, degBound,
      fOutPtr, markP, markZ, markA', a'Buf, survPtrs, vFaces, infoPtr, tbWork) {
  n := mem[jPtr]
  tmp := copyP(k0MarkPtr, markP, n)
  tmp := markListP(dPtr, dLen, markP)
  mF := buildTorsoP(jPtr, markP, xPtr, xLen, degBound, fOutPtr, tbWork)
  tmp := fillP(markZ, n, 0)
  tmp := markListP(aPtr, aLen, markZ)
  tmp := markListP(dPtr, dLen, markZ)
  tmp := fillP(markA', n, 0)
  a'Cnt := appendUnseenP(aPtr, aLen, markA', a'Buf, 0)
  a'Cnt := appendUnseenP(dPtr, dLen, markA', a'Buf, a'Cnt)
  F0 := mem[e0Ptr + 1]
  vHdr := e0Ptr + 1 + 1 + F0 + F0 + F0 + F0 + F0
  b0 := mem[vHdr]
  sCnt := scanVortP(vHdr + 1, b0, markZ, markA', a'Buf, a'Cnt, survPtrs, vFaces, infoPtr)
  return sCnt
}

/-- Stage 2 of Lemma 7.1: build `G_base`, call `markQueryEdgesInF`, build `M_rest`, and run
`mapCompress` into `mCompPtr`, returning `M'.F`. -/
wram_def l71Stage2Map (buildBaseQP markQueryP buildRestMP mapCompressP : ℕ)
    (n, e0Len, mPtr, markA', fOutPtr, sCnt, vFaces, s2Head, mCompPtr, mqWork) {
  F0 := mem[mPtr]
  gBasePtr := s2Head
  flagQidPtr := gBasePtr + 2 + 2 * e0Len
  inFBasePtr := flagQidPtr + e0Len
  mRestPtr := inFBasePtr + e0Len
  mcScr := mRestPtr + 1 + 5 * e0Len
  qCnt := buildBaseQP(n, mPtr, markA', gBasePtr, flagQidPtr)
  tmp := markQueryP(fOutPtr, gBasePtr, inFBasePtr, mqWork)
  tmp := buildRestMP(mPtr, markA', flagQidPtr, inFBasePtr, mRestPtr)
  nf := mapCompressP(F0, sCnt, mRestPtr, mCompPtr, vFaces, mcScr)
  return nf
}

/-- Stage 3 of Lemma 7.1: collect surviving-vortex edges, filter against `F_graph`, deduplicate
globally via `incBuild` + `simpleShadow`, build `keep`, and emit all surviving vortices at
`vOutPtr`, returning `vOutEnd`. -/
wram_def l71Stage3Vortices (collectVP markQueryP copyMarkedP incP shadP fillP markListP emitAllP : ℕ)
    (n, e0Len, survPtrs, sCnt, markZ, fOutPtr, vFaces, vOutPtr, infoPtr, s3Head, mqWork, shWork) {
  gVortPtr := s3Head
  vEdgeStart := gVortPtr + 2 + 2 * e0Len
  vEdgeEnd := vEdgeStart + e0Len
  inFVortPtr := vEdgeEnd + e0Len
  gVortFPtr := inFVortPtr + e0Len
  vfStart := gVortFPtr + 2 + 2 * e0Len
  vfEnd := vfStart + e0Len
  keepPtr := vfEnd + e0Len
  stampPtr := keepPtr + e0Len
  survIdxBuf := stampPtr + n
  mV := collectVP(n, survPtrs, sCnt, markZ, gVortPtr, vEdgeStart, vEdgeEnd, infoPtr)
  tmp := markQueryP(fOutPtr, gVortPtr, inFVortPtr, mqWork)
  mVF := copyMarkedP(gVortPtr, inFVortPtr, vEdgeStart, vEdgeEnd, sCnt, gVortFPtr, vfStart, vfEnd)
  shOut := incP(gVortFPtr, shWork)
  shEnd := shadP(shWork, shWork + n + 1, shWork + n + 1 + mVF + mVF, n, mVF, shOut)
  mSimp := mem[shOut + 1]
  origEPtr := shOut + 2 + mVF + mVF
  tmp := fillP(keepPtr, mVF, 0)
  tmp := markListP(origEPtr, mSimp, keepPtr)
  tmp := fillP(stampPtr, n, 0)
  vEnd := emitAllP(survPtrs, sCnt, markZ, gVortFPtr, vfStart, vfEnd, keepPtr, vFaces,
    stampPtr, survIdxBuf, vOutPtr, infoPtr)
  return vEnd
}

/-- Top-level Word-RAM procedure for **Lemma 7.1** (Section 7).
Writes `F_graph.encode` at `fOutPtr` and `E'.encode` at `eOutPtr`, returning `E'.encode.length`,
and leaves all scratch memory `[h, h + lemma71Space ...)` as a single `Assn.block`. -/
wram_def lemma71Main (stage1P stage2P stage3P copyP : ℕ)
    (jPtr, aPtr, aLen, k0MarkPtr, e0Ptr, e0Len, dPtr, dLen, xPtr, xLen, degBound,
      fOutPtr, eOutPtr, h) {
  n := mem[jPtr]
  m := mem[jPtr + 1]
  mCap := m + degBound * (m + m) + xLen * xLen
  -- Layout shared Stage-1 buffers and Stage-2/3 head pointers
  markP := h
  markZ := markP + n
  markA' := markZ + n
  a'Buf := markA' + n
  survPtrs := a'Buf + n
  vFaces := survPtrs + e0Len
  infoPtr := vFaces + e0Len
  s2Head := infoPtr + 4
  mCompPtr := s2Head + 28 * e0Len + 4
  s3Head := mCompPtr + 1 + 5 * e0Len
  tbWork := s3Head + 11 * e0Len + n + 4
  spTB := 7 * n + 6 * m + 9 * mCap + 8
  mq1Work := tbWork + spTB
  spMQ := 3 * n + 4 * mCap + 4 * e0Len + 2
  mq2Work := mq1Work + spMQ
  shWork := mq2Work + spMQ
  -- Stage 1: build `F_graph`, `markZ`, `markA'`, `A'`, and scan vortices
  sCnt := stage1P(jPtr, aPtr, aLen, k0MarkPtr, e0Ptr, dPtr, dLen, xPtr, xLen, degBound,
    fOutPtr, markP, markZ, markA', a'Buf, survPtrs, vFaces, infoPtr, tbWork)
  a'Len := mem[infoPtr]
  -- Stage 2: restrict and compress base map
  nf := stage2P(n, e0Len, e0Ptr + 1, markA', fOutPtr, sCnt, vFaces, s2Head, mCompPtr, mq1Work)
  -- Emit `encList A'`, `M'.encode`, `sCnt`, then Stage 3 emits surviving vortices directly
  mem[eOutPtr] := a'Len
  tmp := copyP(a'Buf, eOutPtr + 1, a'Len)
  mOutPtr := eOutPtr + 1 + a'Len
  mOutLen := 1 + 5 * nf
  tmp := copyP(mCompPtr, mOutPtr, mOutLen)
  vCntPtr := mOutPtr + mOutLen
  mem[vCntPtr] := sCnt
  vEnd := stage3P(n, e0Len, survPtrs, sCnt, markZ, fOutPtr, vFaces,
    vCntPtr + 1, infoPtr, s3Head, mq2Work, shWork)
  return vEnd - eOutPtr
}

/-! ## Input bundle and top-level specification `lemma71Spec` -/

/-- Input bundle for `lemma71Main`. -/
structure Lemma71Input where
  J : Graph
  A : List ℕ
  K₀ : Finset ℕ
  k0Mark : List ℕ
  L : SimpleGraph ℕ
  E₀ : AlmostEmbedding
  D : List ℕ
  X : List ℕ
  b : ℕ
  wBag : ℕ
  σ : ℕ
  degBound : ℕ
  r : ℕ

/-- Cost shape of `lemma71Main`: linear in
`(degBound + 1) * (J.size + 1) + X.length^2 + E₀.encode.length + A.length + D.length`. -/
def lemma71CostShape (s : Lemma71Input) : ℕ :=
  (s.degBound + 1) * (s.J.size + 1) + s.X.length * s.X.length +
    s.E₀.encode.length + s.A.length + s.D.length + 1

/-- Full Word-RAM specification of **Lemma 7.1** (`lemma71Main`). -/
def lemma71Spec (w : ℕ) : Spec Lemma71Input where
  pre := fun s args => ⨆ (jPtr : ℕ) (aPtr : ℕ) (k0Ptr : ℕ) (e0Ptr : ℕ)
      (dPtr : ℕ) (xPtr : ℕ) (fOutPtr : ℕ) (eOutPtr : ℕ) (h : ℕ),
    let mCap := torsoCandCap s.J.m s.degBound s.X.length
    let sp := lemma71Space s.J.n s.J.m s.degBound s.X.length s.E₀.encode.length
    ⌜args = [jPtr, aPtr, s.A.length, k0Ptr, e0Ptr, s.E₀.encode.length,
        dPtr, s.D.length, xPtr, s.X.length, s.degBound, fOutPtr, eOutPtr, h] ∧
      s.J.IsValid ∧
      s.A.toFinset ⊆ s.K₀ ∧ s.K₀ ⊆ Finset.range s.J.n ∧ s.D.toFinset ⊆ Finset.range s.J.n ∧
      s.X.toFinset ⊆ s.D.toFinset ∧
      s.k0Mark.length = s.J.n ∧
      (∀ u < s.J.n, s.k0Mark.getD u 0 ≠ 0 ↔ u ∈ s.K₀) ∧
      (∀ (w₀ : ℕ) (hw₀ : w₀ < s.J.n ∧ w₀ ∉ s.K₀ ∪ s.D.toFinset),
        (s.J.compOffNbr (s.K₀ ∪ s.D.toFinset) w₀ hw₀).card ≤ s.degBound) ∧
      deleteSet (s.J.torso s.K₀) s.A.toFinset ≤ s.L ∧
      s.E₀.IsAlmostEmbedding s.L (s.K₀ \ s.A.toFinset) ∧
      s.E₀.apex = [] ∧
      s.E₀.vortices.length ≤ s.b ∧ s.b ≤ s.σ ∧
      2 - s.E₀.map.eulerChar ≤ (s.σ : ℤ) ∧
      (∀ W ∈ s.E₀.vortices, ∀ bag ∈ W.bags, bag.toFinset.card ≤ s.wBag) ∧
      jPtr + s.J.encode.length < 2 ^ w ∧
      aPtr + s.A.length < 2 ^ w ∧
      k0Ptr + s.J.n < 2 ^ w ∧
      e0Ptr + s.E₀.encode.length < 2 ^ w ∧
      dPtr + s.D.length < 2 ^ w ∧
      xPtr + s.X.length < 2 ^ w ∧
      fOutPtr + (2 + 2 * mCap) < 2 ^ w ∧
      eOutPtr + (s.J.n + s.E₀.encode.length) < 2 ^ w ∧
      h + sp + s.r < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list jPtr s.J.encode *
    Assn.list aPtr s.A *
    Assn.list k0Ptr s.k0Mark *
    Assn.list e0Ptr s.E₀.encode *
    Assn.list dPtr s.D *
    Assn.list xPtr s.X *
    Assn.block fOutPtr (2 + 2 * mCap) *
    Assn.block eOutPtr (s.J.n + s.E₀.encode.length) *
    Assn.tank h (sp + s.r)
  post := fun s args eOutLen => ⨆ (jPtr : ℕ) (aPtr : ℕ) (k0Ptr : ℕ) (e0Ptr : ℕ)
      (dPtr : ℕ) (xPtr : ℕ) (fOutPtr : ℕ) (eOutPtr : ℕ) (h : ℕ)
      (F_graph : Graph) (E' : AlmostEmbedding),
    let mCap := torsoCandCap s.J.m s.degBound s.X.length
    let sp := lemma71Space s.J.n s.J.m s.degBound s.X.length s.E₀.encode.length
    let P := s.K₀ ∪ s.D.toFinset
    let F := addClique (s.J.torso P) s.X.toFinset
    let a := (s.A.toFinset ∪ s.D.toFinset).card
    ⌜args = [jPtr, aPtr, s.A.length, k0Ptr, e0Ptr, s.E₀.encode.length,
        dPtr, s.D.length, xPtr, s.X.length, s.degBound, fOutPtr, eOutPtr, h] ∧
      eOutLen = E'.encode.length ∧
      E'.encode.length ≤ s.J.n + s.E₀.encode.length ∧
      F_graph.m ≤ mCap ∧ F_graph.IsSimple ∧ F_graph.n = s.J.n ∧
      (F_graph.edges.map fun e => s(e.1, e.2)).Nodup ∧
      (∀ e ∈ F_graph.edges, e.1 ≠ e.2) ∧
      (∀ u v, F.Adj u v ↔ ∃ e ∈ F_graph.edges, Joins e u v) ∧
      E'.IsAlmostEmbedding F P ∧
      E'.map.eulerChar = s.E₀.map.eulerChar ∧
      (E'.map.IsOrientable ↔ s.E₀.map.IsOrientable) ∧
      E'.apex.toFinset.card ≤ a + (a + 3 * s.b) * s.wBag ∧
      E'.vortices.length ≤ s.b ∧
      (∀ W ∈ E'.vortices, ∀ bag ∈ W.bags, bag.toFinset.card ≤ (a + 1) * s.wBag) ∧
      E'.encode.length ≤ lemma71LinFactor a s.b s.wBag s.σ * (P.card + F_graph.m + 1)⌝ *
    Assn.list jPtr s.J.encode *
    Assn.list aPtr s.A *
    Assn.list k0Ptr s.k0Mark *
    Assn.list e0Ptr s.E₀.encode *
    Assn.list dPtr s.D *
    Assn.list xPtr s.X *
    Assn.list fOutPtr F_graph.encode *
    Assn.block (fOutPtr + F_graph.encode.length) (2 + 2 * mCap - F_graph.encode.length) *
    Assn.list eOutPtr E'.encode *
    Assn.block (eOutPtr + E'.encode.length) (s.J.n + s.E₀.encode.length - E'.encode.length) *
    Assn.block h sp * Assn.tank (h + sp) s.r

/-! ## Stage specifications and proofs -/

structure L71Stage1Input where
  J : Graph
  A : List ℕ
  K₀ : Finset ℕ
  k0Mark : List ℕ
  E₀ : AlmostEmbedding
  D : List ℕ
  X : List ℕ
  degBound : ℕ
  r : ℕ

def l71Stage1ApexSpec (w : ℕ) : Spec L71Stage1Input where
  pre := fun s args => ⨆ (jPtr : ℕ) (aPtr : ℕ) (k0Ptr : ℕ) (e0Ptr : ℕ) (dPtr : ℕ) (xPtr : ℕ)
      (fOutPtr : ℕ) (mPPtr : ℕ) (mZPtr : ℕ) (mAPtr : ℕ) (apPtr : ℕ) (spPtr : ℕ) (vfPtr : ℕ)
      (infoPtr : ℕ) (tbWork : ℕ),
    let mCap := torsoCandCap s.J.m s.degBound s.X.length
    let spTB := torsoBuildSpace s.J.n s.J.m s.degBound s.X.length
    ⌜args = [jPtr, aPtr, s.A.length, k0Ptr, e0Ptr, dPtr, s.D.length, xPtr, s.X.length, s.degBound,
        fOutPtr, mPPtr, mZPtr, mAPtr, apPtr, spPtr, vfPtr, infoPtr, tbWork] ∧
      s.J.IsValid ∧ s.A.toFinset ⊆ s.K₀ ∧ s.K₀ ⊆ Finset.range s.J.n ∧
      s.D.toFinset ⊆ Finset.range s.J.n ∧ s.X.toFinset ⊆ s.D.toFinset ∧
      s.k0Mark.length = s.J.n ∧ (∀ u < s.J.n, s.k0Mark.getD u 0 ≠ 0 ↔ u ∈ s.K₀) ∧
      (∀ (w₀ : ℕ) (hw₀ : w₀ < s.J.n ∧ w₀ ∉ s.K₀ ∪ s.D.toFinset),
        (s.J.compOffNbr (s.K₀ ∪ s.D.toFinset) w₀ hw₀).card ≤ s.degBound) ∧
      s.E₀.apex = [] ∧
      (∀ W ∈ s.E₀.vortices, (∀ v ∈ W.sites, v < s.J.n) ∧ (∀ v ∈ W.verts, v < s.J.n)) ∧
      jPtr + s.J.encode.length < 2 ^ w ∧ aPtr + s.A.length < 2 ^ w ∧
      k0Ptr + s.J.n < 2 ^ w ∧ e0Ptr + s.E₀.encode.length < 2 ^ w ∧
      dPtr + s.D.length < 2 ^ w ∧ xPtr + s.X.length < 2 ^ w ∧
      fOutPtr + (2 + 2 * mCap) < 2 ^ w ∧
      mPPtr + s.J.n < 2 ^ w ∧ mZPtr + s.J.n < 2 ^ w ∧
      mAPtr + s.J.n < 2 ^ w ∧ apPtr + s.J.n < 2 ^ w ∧
      spPtr + s.E₀.encode.length < 2 ^ w ∧ vfPtr + s.E₀.encode.length < 2 ^ w ∧
      infoPtr + 4 < 2 ^ w ∧ tbWork + spTB + s.r < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list jPtr s.J.encode * Assn.list aPtr s.A * Assn.list k0Ptr s.k0Mark *
    Assn.list e0Ptr s.E₀.encode * Assn.list dPtr s.D * Assn.list xPtr s.X *
    Assn.block fOutPtr (2 + 2 * mCap) *
    Assn.block mPPtr s.J.n * Assn.block mZPtr s.J.n *
    Assn.block mAPtr s.J.n * Assn.block apPtr s.J.n *
    Assn.block spPtr s.E₀.encode.length * Assn.block vfPtr s.E₀.encode.length *
    Assn.block infoPtr 4 * Assn.tank tbWork (spTB + s.r)
  post := fun s args sCnt => ⨆ (jPtr : ℕ) (aPtr : ℕ) (k0Ptr : ℕ) (e0Ptr : ℕ) (dPtr : ℕ) (xPtr : ℕ)
      (fOutPtr : ℕ) (mPPtr : ℕ) (mZPtr : ℕ) (mAPtr : ℕ) (apPtr : ℕ) (spPtr : ℕ) (vfPtr : ℕ)
      (infoPtr : ℕ) (tbWork : ℕ)
      (F_graph : Graph) (markZ : List ℕ) (markA' : List ℕ) (A' : List ℕ)
      (survPtrs : List ℕ) (vFaces : List ℕ),
    let mCap := torsoCandCap s.J.m s.degBound s.X.length
    let spTB := torsoBuildSpace s.J.n s.J.m s.degBound s.X.length
    let survFin := l71SurvFin s.E₀.vortices markZ
    let vStart := e0Ptr + 1 + (1 + 5 * s.E₀.map.F) + 1
    ⌜args = [jPtr, aPtr, s.A.length, k0Ptr, e0Ptr, dPtr, s.D.length, xPtr, s.X.length, s.degBound,
        fOutPtr, mPPtr, mZPtr, mAPtr, apPtr, spPtr, vfPtr, infoPtr, tbWork] ∧
      sCnt = survFin.length ∧
      F_graph.m ≤ mCap ∧ F_graph.IsSimple ∧ F_graph.n = s.J.n ∧
      (F_graph.edges.map fun e => s(e.1, e.2)).Nodup ∧
      (∀ e ∈ F_graph.edges, e.1 ≠ e.2) ∧
      (∀ u v, (addClique (s.J.torso (s.K₀ ∪ s.D.toFinset)) s.X.toFinset).Adj u v ↔
        ∃ e ∈ F_graph.edges, Joins e u v) ∧
      markZ.length = s.J.n ∧ (∀ u < s.J.n, markZ.getD u 0 ≠ 0 ↔ u ∈ s.A.toFinset ∪ s.D.toFinset) ∧
      markA'.length = s.J.n ∧ A'.Nodup ∧ A'.length ≤ s.J.n ∧ (∀ v ∈ A', v < s.J.n) ∧
      A'.toFinset = (s.A.toFinset ∪ s.D.toFinset) ∪
        (Finset.univ.filter fun i : Fin s.E₀.vortices.length =>
          (survIdxL s.E₀.vortices[i] markZ).length < 4).biUnion
          (fun i => s.E₀.vortices[i].verts.toFinset) ∧
      (∀ u < s.J.n, markA'.getD u 0 ≠ 0 ↔ u ∈ A'.toFinset) ∧
      survPtrs.length = survFin.length ∧ vFaces.length = survFin.length ∧
      survFin.length ≤ s.E₀.encode.length ∧
      (∀ k : Fin survFin.length,
        survPtrs.getD k.1 0 = vStart + l71VortOff s.E₀.vortices (survFin[k]).1 ∧
        vFaces.getD k.1 0 = (s.E₀.vortices[survFin[k]]).face)⌝ *
    Assn.list jPtr s.J.encode * Assn.list aPtr s.A * Assn.list k0Ptr s.k0Mark *
    Assn.list e0Ptr s.E₀.encode * Assn.list dPtr s.D * Assn.list xPtr s.X *
    Assn.list fOutPtr F_graph.encode *
    Assn.block (fOutPtr + F_graph.encode.length) (2 + 2 * mCap - F_graph.encode.length) *
    Assn.block mPPtr s.J.n * Assn.list mZPtr markZ *
    Assn.list mAPtr markA' * Assn.list apPtr A' * Assn.block (apPtr + A'.length) (s.J.n - A'.length) *
    Assn.list spPtr survPtrs * Assn.block (spPtr + survPtrs.length) (s.E₀.encode.length - survPtrs.length) *
    Assn.list vfPtr vFaces * Assn.block (vfPtr + vFaces.length) (s.E₀.encode.length - vFaces.length) *
    (infoPtr ↦ A'.length) * Assn.block (infoPtr + 1) 3 *
    Assn.block tbWork spTB * Assn.tank (tbWork + spTB) s.r

private lemma l71_e0_encode_split (p : ℕ) {E₀ : AlmostEmbedding} (hapex : E₀.apex = []) :
    Assn.list p E₀.encode =
      (p ↦ 0) *
      Assn.list (p + 1) E₀.map.encode *
      (p + 1 + (1 + 5 * E₀.map.F) ↦ E₀.vortices.length) *
      Assn.list (p + 1 + (1 + 5 * E₀.map.F) + 1) (E₀.vortices.flatMap Vortex.encode) := by
  have hm : E₀.map.encode.length = 1 + 5 * E₀.map.F := by
    simp [BaseMap.encode, NodeMap.encode, Map.encode]; wr_omega
  simp only [AlmostEmbedding.encode, hapex, encList, List.length_nil, List.cons_append,
    List.nil_append, Assn.list_cons, Assn.list_append, hm]
  rw [show p + 1 + (1 + 5 * E₀.map.F) = p + 1 + (1 + 5 * E₀.map.F) from rfl]
  ac_rfl

private lemma l71_e0_encode_len_bounds {E₀ : AlmostEmbedding} (hapex : E₀.apex = []) :
    E₀.encode.length = 1 + (1 + 5 * E₀.map.F) + 1 + (E₀.vortices.flatMap Vortex.encode).length ∧
    E₀.vortices.length ≤ (E₀.vortices.flatMap Vortex.encode).length ∧
    (E₀.vortices.map fun W => W.edges.length).sum ≤ (E₀.vortices.flatMap Vortex.encode).length := by
  have hm : E₀.map.encode.length = 1 + 5 * E₀.map.F := by
    simp [BaseMap.encode, NodeMap.encode, Map.encode]; wr_omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [AlmostEmbedding.encode, hapex, encList, List.length_nil, List.length_append,
      List.length_cons, hm]; wr_omega
  · induction E₀.vortices with
    | nil => simp
    | cons W ws ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 : 1 ≤ W.encode.length := by have := l71_vortex_encode_len_eq W; wr_omega
      wr_omega
  · induction E₀.vortices with
    | nil => simp
    | cons W ws ih =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append]
      have h1 := l71_vortex_edges_len_le_enc W
      wr_omega

set_option maxHeartbeats 400000 in
theorem l71Stage1Apex_meets {w : ℕ} {p : Program}
    {f copyP fillP markListP buildTorsoP appendUnseenP scanVortP Ktb : ℕ}
    (hp : p.procs[f]? = some (l71Stage1Apex copyP fillP markListP buildTorsoP appendUnseenP scanVortP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hmark : Meets w p markListP ((ordMarkListSpec w).withCost fun x _ => 35 * x.1.length + 25))
    (htb : Meets w p buildTorsoP ((buildTorsoEdgesSpec w).withCost fun s _ =>
      Ktb * ((s.degBound + 1) * (s.J.size + 1) + s.X.length * s.X.length)))
    (happ : Meets w p appendUnseenP ((l71AppendUnseenSpec w).withCost fun s _ => 70 * s.src.length + 30))
    (hscan : Meets w p scanVortP ((l71ScanVorticesSpec w).withCost fun s _ =>
      250 * (s.vortices.flatMap Vortex.encode).length + 260 * s.vortices.length + 80)) :
    Meets w p f ((l71Stage1ApexSpec w).withCost fun s _ =>
      (Ktb + 600) * ((s.degBound + 1) * (s.J.size + 1) + s.X.length * s.X.length +
        s.E₀.encode.length + s.A.length + s.D.length + 1)) := by
  sep_enter s with hJ hAK₀ hK₀V hDV hXD hk0L hk0Iff hdeg hapex hVlt
    hjF haF hk0F he0F hdF hxF hfF hmPF hmZF hmAF hapF hspF hvfF hinfoF htbF hw4
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hA_lt : ∀ v ∈ s.A, v < s.J.n := fun v hv =>
    Finset.mem_range.mp (hK₀V (hAK₀ (List.mem_toFinset.mpr hv)))
  have hD_lt : ∀ v ∈ s.D, v < s.J.n := fun v hv =>
    Finset.mem_range.mp (hDV (List.mem_toFinset.mpr hv))
  have hX_inP : ∀ x ∈ s.X, x ∈ s.K₀ ∪ s.D.toFinset := fun x hx =>
    Finset.mem_union_right _ (hXD (List.mem_toFinset.mpr hx))
  have hP_sub : s.K₀ ∪ s.D.toFinset ⊆ Finset.range s.J.n := Finset.union_subset hK₀V hDV
  -- Read `n` and unpack `markP`
  sep_apply list_encode_eq jPtr s.J
  sep_step with hn_eq; subst hn_eq
  sep_apply (list_encode_eq jPtr s.J).symm
  -- Copy `k0Mark` → `markP` and mark `D`
  sep_apply l71_list_of_block mPPtr s.J.n
  have hmp0_l : l.length = s.J.n := by assumption
  have hk0_eq : s.k0Mark.length = l.length := by wr_omega
  rw [← hk0L]
  sep_step from (s.k0Mark, l) -- copyP
  rw [hk0L]
  have hD_lt' : ∀ v ∈ s.D, v < s.k0Mark.length := fun v hv => by rw [hk0L]; exact hD_lt v hv
  sep_step from (s.D, s.k0Mark) -- markListP D into markP
  wr_set markP_l := markListRun s.k0Mark s.D
  have hmP_len : markP_l.length = s.J.n := by rw [length_markListRun, hk0L]
  have hmP_iff : ∀ u < s.J.n, markP_l.getD u 0 ≠ 0 ↔ u ∈ s.K₀ ∪ s.D.toFinset := fun u hu => by
    rw [l71_markListRun_getD_ne_zero_iff hD_lt' (by wr_omega), hk0Iff u hu, Finset.mem_union, List.mem_toFinset]
  -- Call `buildTorsoEdges`
  sep_step from ⟨s.J, s.K₀ ∪ s.D.toFinset, markP_l, s.X, s.degBound, s.r⟩
    with hFm_le hF_simp hF_n hF_nd hF_ll hF_adj
  sep_apply Assn.list_le_block (a := mPPtr) hmP_len
  -- Build `markZ` = `markListRun (markListRun (replicate n 0) A) D`
  sep_apply l71_list_of_block mZPtr s.J.n
  have hmz0_l : l_1.length = s.J.n := by assumption
  rw [← hmz0_l]
  sep_step from (l_1, 0) -- fillP markZ 0
  rw [hmz0_l]
  sep_step from (s.A, List.replicate s.J.n 0) -- markListP A
  have hD_lt2 : ∀ v ∈ s.D, v < (markListRun (List.replicate s.J.n 0) s.A).length := fun v hv => by
    rw [length_markListRun, List.length_replicate]; exact hD_lt v hv
  sep_step from (s.D, markListRun (List.replicate s.J.n 0) s.A) -- markListP D
  wr_set markZ_l := markListRun (markListRun (List.replicate s.J.n 0) s.A) s.D
  have hmZ_len : markZ_l.length = s.J.n := by rw [length_markListRun, length_markListRun, List.length_replicate]
  have hmZ_iff : ∀ u < s.J.n, markZ_l.getD u 0 ≠ 0 ↔ u ∈ s.A.toFinset ∪ s.D.toFinset := fun u hu => by
    rw [l71_markListRun_getD_ne_zero_iff hD_lt2 (by rw [length_markListRun, List.length_replicate]; exact hu),
      l71_markListRun_getD_ne_zero_iff (by simpa using hA_lt) (by simpa using hu),
      l71_getD_replicate_zero hu, Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
    simp
  -- Build `markA'` and `a'Buf` with `A` then `D`
  sep_apply l71_list_of_block mAPtr s.J.n
  have hma0_l : l_2.length = s.J.n := by assumption
  rw [← hma0_l]
  sep_step from (l_2, 0) -- fillP markA' 0
  rw [hma0_l]
  have hap0 : Assn.block apPtr s.J.n =
      Assn.list apPtr ([] : List ℕ) * Assn.block (apPtr + ([] : List ℕ).length) (s.J.n - ([] : List ℕ).length) := by
    simp
  sep_apply hap0
  have hrep0_iff : ∀ v < (List.replicate s.J.n 0).length,
      (List.replicate s.J.n 0).getD v 0 ≠ 0 ↔ v ∈ ([] : List ℕ) := fun v hv => by
    rw [List.length_replicate] at hv; rw [l71_getD_replicate_zero hv]; simp
  have hnil_lt : ∀ v ∈ ([] : List ℕ), v < (List.replicate s.J.n 0).length := by simp
  sep_step from ⟨s.A, List.replicate s.J.n 0, [], s.J.n⟩
    with _ hmk1_l ha1_nd ha1_le ha1_lt ha1_fin hmk1_iff
  have hmk1_iff' : ∀ v < mark'.length, mark'.getD v 0 ≠ 0 ↔ v ∈ out' := by
    rw [hmk1_l]; exact hmk1_iff
  have ha1_lt' : ∀ v ∈ out', v < mark'.length := by rw [hmk1_l]; exact ha1_lt
  have hD_lt_mk1 : ∀ v ∈ s.D, v < mark'.length := fun v hv => by
    rw [hmk1_l, List.length_replicate]; exact hD_lt v hv
  sep_step from ⟨s.D, mark', out', s.J.n⟩
    with hmk2_l ha2_nd ha2_le ha2_lt ha2_fin hmk2_iff
  have hmk2_l' : mark'_1.length = s.J.n := by rw [hmk2_l, hmk1_l, List.length_replicate]
  have ha2_lt' : ∀ v ∈ out'_1, v < s.J.n := fun v hv => by
    have := ha2_lt v hv; rw [hmk1_l, List.length_replicate] at this; exact this
  have hmk2_iff' : ∀ v < s.J.n, mark'_1.getD v 0 ≠ 0 ↔ v ∈ out'_1 := fun v hv =>
    hmk2_iff v (by rw [hmk1_l, List.length_replicate]; exact hv)
  -- Unpack `E₀.encode` to read `F₀` and `b0`, then call `l71ScanVortices`
  obtain ⟨he0_len, hb0_le, _⟩ := l71_e0_encode_len_bounds hapex
  sep_apply l71_e0_encode_split e0Ptr hapex
  sep_apply l71_baseMap_encode_split (e0Ptr + 1) s.E₀.map
  sep_step with hF0_eq; subst hF0_eq
  sep_apply (l71_baseMap_encode_split (e0Ptr + 1) s.E₀.map).symm
  sep_step with hvHdr_eq; subst hvHdr_eq
  have hvHdr_a : e0Ptr + 1 + 1 + s.E₀.map.F + s.E₀.map.F + s.E₀.map.F + s.E₀.map.F + s.E₀.map.F =
      e0Ptr + 1 + (1 + 5 * s.E₀.map.F) := by wr_omega
  rw [hvHdr_a]
  sep_step with hb0_eq; subst hb0_eq
  -- Split `spPtr` and `vfPtr` blocks into `b0` + leftover `e0Len - b0`
  have hb0_le_e0 : s.E₀.vortices.length ≤ s.E₀.encode.length := by wr_omega
  sep_apply l71_block_split_le spPtr s.E₀.vortices.length s.E₀.encode.length hb0_le_e0
  sep_apply l71_block_split_le vfPtr s.E₀.vortices.length s.E₀.encode.length hb0_le_e0
  sep_step from ⟨s.E₀.vortices, markZ_l, mark'_1, out'_1, s.J.n⟩
    with hmk3_l ha3_nd ha3_le ha3_lt ha3_fin hmk3_iff hsp_l hvf_l hspvf_eq
  -- Reassemble `E₀.encode`, `spPtr` tail, `vfPtr` tail
  sep_apply (l71_e0_encode_split e0Ptr hapex).symm
  have hsp_tail : Assn.block (spPtr + survPtrs.length) (s.E₀.vortices.length - survPtrs.length) *
      Assn.block (spPtr + s.E₀.vortices.length) (s.E₀.encode.length - s.E₀.vortices.length) =
      Assn.block (spPtr + survPtrs.length) (s.E₀.encode.length - survPtrs.length) := by
    have hle : survPtrs.length ≤ s.E₀.vortices.length := by
      rw [hsp_l]; exact (List.length_filter_le _ _).trans (by simp)
    rw [l71_block_add_eq (by wr_omega)]; congr 1; wr_omega
  have hvf_tail : Assn.block (vfPtr + vFaces.length) (s.E₀.vortices.length - vFaces.length) *
      Assn.block (vfPtr + s.E₀.vortices.length) (s.E₀.encode.length - s.E₀.vortices.length) =
      Assn.block (vfPtr + vFaces.length) (s.E₀.encode.length - vFaces.length) := by
    have hle : vFaces.length ≤ s.E₀.vortices.length := by
      rw [hvf_l]; exact (List.length_filter_le _ _).trans (by simp)
    rw [l71_block_add_eq (by wr_omega)]; congr 1; wr_omega
  sep_apply hsp_tail; sep_apply hvf_tail
  have hsurv_le_e0 : (l71SurvFin s.E₀.vortices markZ_l).length ≤ s.E₀.encode.length := by
    have : (l71SurvFin s.E₀.vortices markZ_l).length ≤ s.E₀.vortices.length :=
      (List.length_filter_le _ _).trans (by simp)
    wr_omega
  have ha3_fin' : a'Out.toFinset = (s.A.toFinset ∪ s.D.toFinset) ∪
      (Finset.univ.filter fun i : Fin s.E₀.vortices.length =>
        (survIdxL s.E₀.vortices[i] markZ_l).length < 4).biUnion
        (fun i => s.E₀.vortices[i].verts.toFinset) := by
    rw [ha3_fin, ha2_fin, ha1_fin]; simp
  sep_run
  · have hsz : s.J.n ≤ s.J.size := Nat.le_add_right ..
    have hmul : s.J.size + 1 ≤ (s.degBound + 1) * (s.J.size + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hKtb_le : Ktb * ((s.degBound + 1) * (s.J.size + 1) + s.X.length * s.X.length) ≤
        Ktb * ((s.degBound + 1) * (s.J.size + 1) + s.X.length * s.X.length +
          s.E₀.encode.length + s.A.length + s.D.length + 1) :=
      Nat.mul_le_mul_left Ktb (by wr_omega)
    have hdist : (Ktb + 600) * ((s.degBound + 1) * (s.J.size + 1) + s.X.length * s.X.length +
        s.E₀.encode.length + s.A.length + s.D.length + 1) =
        Ktb * ((s.degBound + 1) * (s.J.size + 1) + s.X.length * s.X.length +
          s.E₀.encode.length + s.A.length + s.D.length + 1) +
        600 * ((s.degBound + 1) * (s.J.size + 1) + s.X.length * s.X.length +
          s.E₀.encode.length + s.A.length + s.D.length + 1) := Nat.add_mul ..
    rw [hdist]; wr_omega
  · intro u hu; rw [hmk3_iff u hu, List.mem_toFinset]

structure L71Stage2Input where
  M : BaseMap
  n : ℕ
  e0Len : ℕ
  mCap : ℕ
  markA' : List ℕ
  A' : Finset ℕ
  F_graph : Graph
  sCnt : ℕ
  faces0 : Fin sCnt → Fin M.F
  ωs : Fin sCnt → List ℕ
  vFaces0 : List ℕ
  r : ℕ

private lemma l71_s2_head_split (s2Head e0Len : ℕ) :
    Assn.block s2Head (28 * e0Len + 4) =
      Assn.block s2Head (2 + 2 * e0Len) *
      Assn.block (s2Head + (2 + 2 * e0Len)) e0Len *
      Assn.block (s2Head + (2 + 2 * e0Len) + e0Len) e0Len *
      Assn.block (s2Head + (2 + 2 * e0Len) + e0Len + e0Len) (1 + 5 * e0Len) *
      Assn.block (s2Head + (2 + 2 * e0Len) + e0Len + e0Len + (1 + 5 * e0Len))
        (mapCompressSpace e0Len) := by
  symm
  repeat' rw [l71_block_add_eq (by wr_omega)]
  congr 1; unfold mapCompressSpace; wr_omega

def l71Stage2MapSpec (w : ℕ) : Spec L71Stage2Input where
  pre := fun s args => ⨆ (mPtr : ℕ) (maPtr : ℕ) (fOutPtr : ℕ) (vfPtr : ℕ) (s2Head : ℕ)
      (mcPtr : ℕ) (mqWork : ℕ),
    let spMQ := markQuerySpace s.n s.mCap s.e0Len
    ⌜args = [s.n, s.e0Len, mPtr, maPtr, fOutPtr, s.sCnt, vfPtr, s2Head, mcPtr, mqWork] ∧
      s.M.IsValid ∧ s.M.F ≤ s.e0Len ∧ s.markA'.length = s.n ∧
      (∀ v, s.M.IsNode v → v < s.n) ∧
      (∀ v < s.n, s.markA'.getD v 0 ≠ 0 ↔ v ∈ s.A') ∧
      s.F_graph.IsSimple ∧ s.F_graph.n = s.n ∧ s.F_graph.m ≤ s.mCap ∧
      (∀ i : Fin s.sCnt, (s.ωs i).Nodup ∧ (∀ v ∈ s.ωs i, v ∉ s.A') ∧
        s.M.AppearsAround (s.faces0 i) (s.ωs i)) ∧
      (∀ i j : Fin s.sCnt, i ≠ j → ¬ s.M.SameFace (s.faces0 i) (s.faces0 j)) ∧
      s.vFaces0.length = s.sCnt ∧ (∀ i : Fin s.sCnt, s.vFaces0.getD i.1 0 = (s.faces0 i).1) ∧
      mPtr + (1 + 5 * s.M.F) < 2 ^ w ∧ maPtr + s.n < 2 ^ w ∧
      fOutPtr + s.F_graph.encode.length < 2 ^ w ∧
      s2Head + (28 * s.e0Len + 4) < 2 ^ w ∧
      mcPtr + (1 + 5 * s.e0Len) < 2 ^ w ∧
      mqWork + spMQ + s.r < 2 ^ w ∧ s.n + 1 < 2 ^ w ∧ 5 < 2 ^ w⌝ *
    Assn.list mPtr s.M.encode * Assn.list maPtr s.markA' * Assn.list fOutPtr s.F_graph.encode *
    Assn.list vfPtr s.vFaces0 *
    Assn.block s2Head (28 * s.e0Len + 4) *
    Assn.block mcPtr (1 + 5 * s.e0Len) *
    Assn.tank mqWork (spMQ + s.r)
  post := fun s args nf => ⨆ (mPtr : ℕ) (maPtr : ℕ) (fOutPtr : ℕ) (vfPtr : ℕ) (s2Head : ℕ)
      (mcPtr : ℕ) (mqWork : ℕ) (M' : BaseMap) (vFaces' : List ℕ),
    let spMQ := markQuerySpace s.n s.mCap s.e0Len
    ⌜args = [s.n, s.e0Len, mPtr, maPtr, fOutPtr, s.sCnt, vfPtr, s2Head, mcPtr, mqWork] ∧
      nf = M'.F ∧ M'.F ≤ s.M.F ∧
      MapCompressed ⟨baseMapRestrict s.M s.A' s.F_graph.adj, s.sCnt, s.faces0, s.ωs, s.vFaces0⟩
        M' vFaces'⌝ *
    Assn.list mPtr s.M.encode * Assn.list maPtr s.markA' * Assn.list fOutPtr s.F_graph.encode *
    Assn.list vfPtr vFaces' *
    Assn.block s2Head (28 * s.e0Len + 4) *
    Assn.list mcPtr M'.encode * Assn.block (mcPtr + (1 + 5 * M'.F)) (5 * (s.e0Len - M'.F)) *
    Assn.block mqWork spMQ * Assn.tank (mqWork + spMQ) s.r

set_option maxHeartbeats 400000 in
theorem l71Stage2Map_meets {w : ℕ} {p : Program}
    {f buildBaseQP markQueryP buildRestMP mapCompressP Kmq Kmc : ℕ}
    (hp : p.procs[f]? = some (l71Stage2Map buildBaseQP markQueryP buildRestMP mapCompressP))
    (hbq : Meets w p buildBaseQP ((l71BuildBaseQuerySpec w).withCost fun s _ => 140 * s.M.F + 60))
    (hmq : Meets w p markQueryP ((markQueryEdgesInFSpec w).withCost fun s _ =>
      Kmq * (s.F_graph.n + s.F_graph.m + s.Gq.m + 1)))
    (hrm : Meets w p buildRestMP ((l71BuildRestMapSpec w).withCost fun s _ => 220 * s.M.F + 90))
    (hmc : Meets w p mapCompressP ((mapCompressSpec w).withCost fun s _ => Kmc * (s.M.F + s.b + 1))) :
    Meets w p f ((l71Stage2MapSpec w).withCost fun s _ =>
      (Kmq + Kmc + 500) * (s.n + s.F_graph.m + s.e0Len + s.sCnt + 1)) := by
  sep_enter s with hM hF_le hmAl hMn hmA hFs hFn hFm hωs hdist hvfL hvfEq
    hmF hmaF hfF hs2F hmcF hmqF hnF hw5
  have hw4 : 4 < 2 ^ w := by wr_omega
  wr_set F0 := s.M.F
  wr_set spMQ := markQuerySpace s.n s.mCap s.e0Len
  -- Read `F0` and compute `s2Head` sub-buffer pointers BEFORE splitting `s2Head`
  sep_apply l71_baseMap_encode_split mPtr s.M
  sep_step with hF0_eq; subst hF0_eq
  sep_apply (l71_baseMap_encode_split mPtr s.M).symm
  sep_step -- gBasePtr := s2Head
  sep_step with hfq_p; subst hfq_p
  sep_step with hin_p; subst hin_p
  sep_step with hmr_p; subst hmr_p
  sep_step with hmcs_p; subst hmcs_p
  wr_set gbPtr := s2Head
  wr_set fqPtr := s2Head + (2 + 2 * s.e0Len)
  wr_set inFPtr := fqPtr + s.e0Len
  wr_set mrPtr := inFPtr + s.e0Len
  wr_set mcScr := mrPtr + (1 + 5 * s.e0Len)
  have hp1 : s2Head + 2 + 2 * s.e0Len = fqPtr := by dsimp [fqPtr]; wr_omega
  have hp2 : mrPtr + 1 + 5 * s.e0Len = mcScr := by dsimp [mcScr]; wr_omega
  rw [hp1, hp2]
  have hmcScr_fit : mcScr + mapCompressSpace s.e0Len < 2 ^ w := by
    dsimp [mcScr, mrPtr, inFPtr, fqPtr, mapCompressSpace]; wr_omega
  sep_apply l71_s2_head_split s2Head s.e0Len
  -- Split buffers to exact `F0` sizes using `l71_block_split_le` (never rewrites `s.e0Len`!)
  sep_apply l71_block_split_le gbPtr (2 + 2 * F0) (2 + 2 * s.e0Len) (by wr_omega)
  sep_apply l71_block_split_le fqPtr F0 s.e0Len hF_le
  -- Step 1: `l71BuildBaseQuery`
  sep_step from ⟨s.M, s.n, s.markA', s.A'⟩
    with hGq_m_le hGq_n hGq_val hfq_l hfq_iff
  -- Step 2: `markQueryEdgesInF`
  have hGq_enc : Gq.encode.length = 2 + 2 * Gq.m := l71_graph_encode_len Gq
  sep_apply l71_block_split_le inFPtr Gq.m s.e0Len (by wr_omega)
  wr_set spMQ_act := markQuerySpace s.F_graph.n s.F_graph.m Gq.m
  have hsp_le : spMQ_act ≤ spMQ := by unfold spMQ_act spMQ markQuerySpace; wr_omega
  sep_apply (show Assn.tank mqWork (spMQ + s.r) = Assn.tank mqWork (spMQ_act + ((spMQ - spMQ_act) + s.r)) by
    congr 1; wr_omega)
  sep_step from ⟨s.F_graph, Gq, (spMQ - spMQ_act) + s.r⟩ with hin_l hin_iff
  -- Step 3: `l71BuildRestMap`
  sep_apply l71_block_split_le mrPtr (1 + 5 * F0) (1 + 5 * s.e0Len) (by wr_omega)
  sep_step from ⟨s.M, s.n, s.markA', s.A', s.F_graph.adj, Gq, flagQid, inF⟩ with _
  -- Step 4: `mapCompress`
  sep_apply l71_block_split_le mcPtr (1 + 5 * F0) (1 + 5 * s.e0Len) (by wr_omega)
  have hmcSp_le : mapCompressSpace F0 ≤ mapCompressSpace s.e0Len := by unfold mapCompressSpace; wr_omega
  have hmcScr_F0 : mcScr + mapCompressSpace s.M.F < 2 ^ w := by
    have := hmcSp_le; dsimp [F0] at this; wr_omega
  sep_apply l71_block_split_le mcScr (mapCompressSpace F0) (mapCompressSpace s.e0Len) hmcSp_le
  have hMr_val : (baseMapRestrict s.M s.A' s.F_graph.adj).IsValid :=
    baseMapRestrict_isValid hM s.A' s.F_graph.adj
  have hMr_app : ∀ i : Fin s.sCnt, (baseMapRestrict s.M s.A' s.F_graph.adj).AppearsAround (s.faces0 i) (s.ωs i) :=
    fun i => baseMapRestrict_appearsAround_sublist (hωs i).2.2 (List.Sublist.refl _) (hωs i).2.1
  sep_step from ⟨baseMapRestrict s.M s.A' s.F_graph.adj, s.sCnt, s.faces0, s.ωs, s.vFaces0⟩
    with hcomp
  -- Reassemble all scratch blocks cleanly!
  sep_apply Assn.list_le_block (a := gbPtr) (l71_graph_encode_len Gq)
  sep_apply l71_block_add_eq (a := gbPtr) (b := gbPtr + Gq.encode.length)
    (k := 2 + 2 * Gq.m) (m := 2 + 2 * F0 - Gq.encode.length) (by rw [l71_graph_encode_len Gq])
  sep_apply (show Assn.block gbPtr (2 + 2 * Gq.m + (2 + 2 * F0 - Gq.encode.length)) *
      Assn.block (gbPtr + (2 + 2 * F0)) (2 + 2 * s.e0Len - (2 + 2 * F0)) =
      Assn.block gbPtr (2 + 2 * s.e0Len) by
    rw [l71_block_add_eq (by rw [l71_graph_encode_len Gq]; wr_omega)]; congr 1; rw [l71_graph_encode_len Gq]; wr_omega)
  sep_apply Assn.list_le_block (a := fqPtr) hfq_l
  sep_apply (l71_block_split_le fqPtr F0 s.e0Len hF_le).symm
  sep_apply Assn.list_le_block (a := inFPtr) hin_l
  sep_apply (l71_block_split_le inFPtr Gq.m s.e0Len (by wr_omega)).symm
  have hMr_len : (baseMapRestrict s.M s.A' s.F_graph.adj).encode.length = 1 + 5 * F0 := by
    simp [BaseMap.encode, NodeMap.encode, Map.encode, F0]; wr_omega
  sep_apply Assn.list_le_block (a := mrPtr) hMr_len
  sep_apply (l71_block_split_le mrPtr (1 + 5 * F0) (1 + 5 * s.e0Len) (by wr_omega)).symm
  have hM'_le : M'.F ≤ F0 := hcomp.2.1
  sep_apply (show Assn.block (mcPtr + (1 + 5 * M'.F)) (5 * (F0 - M'.F)) *
      Assn.block (mcPtr + (1 + 5 * F0)) (1 + 5 * s.e0Len - (1 + 5 * F0)) =
      Assn.block (mcPtr + (1 + 5 * M'.F)) (5 * (s.e0Len - M'.F)) by
    rw [l71_block_add_eq (by wr_omega)]; congr 1; wr_omega)
  sep_apply (l71_block_split_le mcScr (mapCompressSpace F0) (mapCompressSpace s.e0Len) hmcSp_le).symm
  sep_apply (l71_s2_head_split s2Head s.e0Len).symm
  sep_apply Assn.tank_take (mqWork + spMQ_act) (spMQ - spMQ_act) s.r
  sep_apply Assn.list_le_block (a := mqWork + spMQ_act) (List.length_replicate (n := spMQ - spMQ_act) (a := 0))
  sep_apply (show Assn.block mqWork spMQ_act * Assn.block (mqWork + spMQ_act) (spMQ - spMQ_act) =
      Assn.block mqWork spMQ by rw [l71_block_add_eq rfl]; congr 1; wr_omega)
  sep_apply (show Assn.tank (mqWork + spMQ_act + (spMQ - spMQ_act)) s.r = Assn.tank (mqWork + spMQ) s.r by
    congr 1; wr_omega)
  sep_run
  have h1 : Kmq * (s.F_graph.n + s.F_graph.m + Gq.m + 1) ≤
      Kmq * (s.n + s.F_graph.m + s.e0Len + s.sCnt + 1) :=
    Nat.mul_le_mul_left Kmq (by wr_omega)
  have h2 : Kmc * (s.M.F + s.sCnt + 1) ≤ Kmc * (s.n + s.F_graph.m + s.e0Len + s.sCnt + 1) :=
    Nat.mul_le_mul_left Kmc (by wr_omega)
  have hdist : (Kmq + Kmc + 500) * (s.n + s.F_graph.m + s.e0Len + s.sCnt + 1) =
      Kmq * (s.n + s.F_graph.m + s.e0Len + s.sCnt + 1) +
      Kmc * (s.n + s.F_graph.m + s.e0Len + s.sCnt + 1) +
      500 * (s.n + s.F_graph.m + s.e0Len + s.sCnt + 1) := by ring
  rw [hdist]; wr_omega

structure L71Stage3Input where
  E₀ : AlmostEmbedding
  L : SimpleGraph ℕ
  K₀ : Finset ℕ
  A : Finset ℕ
  Z : Finset ℕ
  F_graph : Graph
  markZ : List ℕ
  survPtrs : List ℕ
  vFaces' : List ℕ
  vStart : ℕ
  mCap : ℕ
  outCap : ℕ
  r : ℕ

private lemma l71_s3_head_split (s3Head n e0Len : ℕ) :
    Assn.block s3Head (11 * e0Len + n + 4) =
      Assn.block s3Head (2 + 2 * e0Len) *
      Assn.block (s3Head + (2 + 2 * e0Len)) e0Len *
      Assn.block (s3Head + (2 + 2 * e0Len) + e0Len) e0Len *
      Assn.block (s3Head + (2 + 2 * e0Len) + e0Len + e0Len) e0Len *
      Assn.block (s3Head + (2 + 2 * e0Len) + e0Len + e0Len + e0Len) (2 + 2 * e0Len) *
      Assn.block (s3Head + (2 + 2 * e0Len) + e0Len + e0Len + e0Len + (2 + 2 * e0Len)) e0Len *
      Assn.block (s3Head + (2 + 2 * e0Len) + e0Len + e0Len + e0Len + (2 + 2 * e0Len) + e0Len) e0Len *
      Assn.block (s3Head + (2 + 2 * e0Len) + e0Len + e0Len + e0Len + (2 + 2 * e0Len) + e0Len + e0Len) e0Len *
      Assn.block (s3Head + (2 + 2 * e0Len) + e0Len + e0Len + e0Len + (2 + 2 * e0Len) + e0Len + e0Len + e0Len) n *
      Assn.block (s3Head + (2 + 2 * e0Len) + e0Len + e0Len + e0Len + (2 + 2 * e0Len) + e0Len + e0Len + e0Len + n) e0Len := by
  symm
  repeat' rw [l71_block_add_eq (by wr_omega)]
  congr 1; wr_omega

def l71Stage3VorticesSpec (w : ℕ) : Spec L71Stage3Input where
  pre := fun s args => ⨆ (spPtr : ℕ) (mzPtr : ℕ) (fOutPtr : ℕ) (vfPtr : ℕ)
      (vOutPtr : ℕ) (infoPtr : ℕ) (s3Head : ℕ) (mqWork : ℕ) (shWork : ℕ),
    let survFin := l71SurvFin s.E₀.vortices s.markZ
    let e0Len := s.E₀.encode.length
    let spMQ := markQuerySpace s.F_graph.n s.mCap e0Len
    let spSh := (s.F_graph.n + 1 + 4 * e0Len) + (2 + 3 * e0Len + s.F_graph.n)
    ⌜args = [s.F_graph.n, e0Len, spPtr, survFin.length, mzPtr, fOutPtr, vfPtr,
        vOutPtr, infoPtr, s3Head, mqWork, shWork] ∧
      s.E₀.IsAlmostEmbedding s.L (s.K₀ \ s.A) ∧ s.E₀.apex = [] ∧
      s.K₀ ⊆ Finset.range s.F_graph.n ∧
      s.F_graph.IsSimple ∧ s.F_graph.m ≤ s.mCap ∧
      s.markZ.length = s.F_graph.n ∧ (∀ u < s.F_graph.n, s.markZ.getD u 0 ≠ 0 ↔ u ∈ s.Z) ∧
      s.survPtrs.length = survFin.length ∧ s.vFaces'.length = survFin.length ∧
      (∀ k : Fin survFin.length, s.survPtrs.getD k.1 0 = s.vStart + l71VortOff s.E₀.vortices (survFin[k]).1) ∧
      (s.E₀.vortices.flatMap Vortex.encode).length ≤ s.outCap ∧
      s.vStart + (s.E₀.vortices.flatMap Vortex.encode).length < 2 ^ w ∧
      spPtr + survFin.length < 2 ^ w ∧ mzPtr + s.F_graph.n < 2 ^ w ∧
      fOutPtr + s.F_graph.encode.length < 2 ^ w ∧ vfPtr + survFin.length < 2 ^ w ∧
      vOutPtr + s.outCap < 2 ^ w ∧ infoPtr + 4 < 2 ^ w ∧
      s3Head + (11 * e0Len + s.F_graph.n + 4) < 2 ^ w ∧
      mqWork + spMQ + spSh + s.r < 2 ^ w ∧
      shWork = mqWork + spMQ ∧
      s.F_graph.n + 1 < 2 ^ w ∧ 2 * e0Len + 2 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list s.vStart (s.E₀.vortices.flatMap Vortex.encode) *
    Assn.list spPtr s.survPtrs * Assn.list mzPtr s.markZ *
    Assn.list fOutPtr s.F_graph.encode * Assn.list vfPtr s.vFaces' *
    Assn.block vOutPtr s.outCap * Assn.block infoPtr 4 *
    Assn.block s3Head (11 * e0Len + s.F_graph.n + 4) *
    Assn.tank mqWork (spMQ + spSh + s.r)
  post := fun s args vEnd => ⨆ (spPtr : ℕ) (mzPtr : ℕ) (fOutPtr : ℕ) (vfPtr : ℕ)
      (vOutPtr : ℕ) (infoPtr : ℕ) (s3Head : ℕ) (mqWork : ℕ) (shWork : ℕ)
      (vortices' : List Vortex),
    let survFin := l71SurvFin s.E₀.vortices s.markZ
    let e0Len := s.E₀.encode.length
    let spMQ := markQuerySpace s.F_graph.n s.mCap e0Len
    let spSh := (s.F_graph.n + 1 + 4 * e0Len) + (2 + 3 * e0Len + s.F_graph.n)
    ⌜args = [s.F_graph.n, e0Len, spPtr, survFin.length, mzPtr, fOutPtr, vfPtr,
        vOutPtr, infoPtr, s3Head, mqWork, shWork] ∧
      vEnd = vOutPtr + (vortices'.flatMap Vortex.encode).length ∧
      (vortices'.flatMap Vortex.encode).length ≤ (s.E₀.vortices.flatMap Vortex.encode).length ∧
      vortices'.length = survFin.length ∧
      (∀ (k : Fin survFin.length) (hk : k.1 < vortices'.length),
        SurvivingVortexSpec s.E₀.vortices[survFin[k]] s.markZ s.Z s.F_graph.adj
          (s.vFaces'.getD k.1 0) (vortices'[k.1]'hk)) ∧
      (vortices'.map fun W => W.edges.length).sum ≤ s.F_graph.m⌝ *
    Assn.list s.vStart (s.E₀.vortices.flatMap Vortex.encode) *
    Assn.list spPtr s.survPtrs * Assn.list mzPtr s.markZ *
    Assn.list fOutPtr s.F_graph.encode * Assn.list vfPtr s.vFaces' *
    Assn.list vOutPtr (vortices'.flatMap Vortex.encode) *
    Assn.block vEnd (s.outCap - (vortices'.flatMap Vortex.encode).length) *
    Assn.block infoPtr 4 *
    Assn.block s3Head (11 * e0Len + s.F_graph.n + 4) *
    Assn.block mqWork (spMQ + spSh) * Assn.tank (mqWork + (spMQ + spSh)) s.r

set_option maxHeartbeats 2400000 in
theorem l71Stage3Vortices_meets {w : ℕ} {p : Program}
    {f collectVP markQueryP copyMarkedP incP shadP fillP markListP emitAllP Kmq Kinc : ℕ}
    (hp : p.procs[f]? = some (l71Stage3Vortices collectVP markQueryP copyMarkedP incP shadP fillP markListP emitAllP))
    (hcoll : Meets w p collectVP ((l71CollectVortEdgesSpec w).withCost fun s _ =>
      180 * (s.vortices.flatMap Vortex.encode).length + 200 * s.vortices.length + 80))
    (hmq : Meets w p markQueryP ((markQueryEdgesInFSpec w).withCost fun s _ =>
      Kmq * (s.F_graph.n + s.F_graph.m + s.Gq.m + 1)))
    (hcm : Meets w p copyMarkedP ((l71CopyMarkedEdgesSpec w).withCost fun s _ =>
      110 * s.Gv.m + 130 * s.sCnt + 80))
    (hinc : Meets w p incP ((incBuildSpec w).withCost fun x _ => Kinc * (x.1.size + 1)))
    (hshad : Meets w p shadP ((simpleShadowSpec w).withCost fun x _ => simpleShadowCost x.1.n x.1.m))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hmark : Meets w p markListP ((ordMarkListSpec w).withCost fun x _ => 35 * x.1.length + 25))
    (hemit : Meets w p emitAllP ((l71EmitAllVorticesSpec w).withCost fun s _ =>
      620 * (s.vortices.flatMap Vortex.encode).length + 520 * s.vortices.length + 80)) :
    Meets w p f ((l71Stage3VorticesSpec w).withCost fun s _ =>
      (Kmq + Kinc + 2000) * (s.F_graph.n + s.F_graph.m + s.E₀.encode.length + 1)) := by
  sep_enter s with hAE hapex hK₀V hFs hFm hmZl hmZiff hspL hvfL hspEq houtCap
    hvF hspF hmF hfF hvfF hvoutF hinfoF hs3F hmqF hshW hnF he02F hw4
  subst hshW
  have hw1 : 1 < 2 ^ w := by wr_omega
  wr_set survFin := l71SurvFin s.E₀.vortices s.markZ
  wr_set e0Len := s.E₀.encode.length
  wr_set n := s.F_graph.n
  wr_set spMQ := markQuerySpace n s.mCap e0Len
  wr_set spSh := (n + 1 + 4 * e0Len) + (2 + 3 * e0Len + n)
  obtain ⟨he0_len, hb0_le, he_sum_le⟩ := l71_e0_encode_len_bounds hapex
  have hsurv_le_e0 : survFin.length ≤ e0Len := by
    have : survFin.length ≤ s.E₀.vortices.length := (List.length_filter_le _ _).trans (by simp)
    wr_omega
  have hV_props := hAE.2.2.2.2.1
  have hV_sites := hAE.2.2.2.2.2.2.2.2.1
  have hV_pd := hAE.2.2.2.2.2.2.2.2.2.1
  have hVe_lt : ∀ W ∈ s.E₀.vortices, ∀ e ∈ W.edges, e.1 < n ∧ e.2 < n := fun W hW e he =>
    ⟨Finset.mem_range.mp (hK₀V (Finset.mem_sdiff.mp ((hV_props W hW).1 _ ((hV_props W hW).2 e he).1).1).1),
     Finset.mem_range.mp (hK₀V (Finset.mem_sdiff.mp ((hV_props W hW).1 _ ((hV_props W hW).2 e he).2.1).1).1)⟩
  -- Compute local pointers inside `s3Head` BEFORE splitting `s3Head`
  sep_step -- gVortPtr := s3Head
  sep_step with hvs_p; subst hvs_p
  sep_step with hve_p; subst hve_p
  sep_step with hinf_p; subst hinf_p
  sep_step with hgvf_p; subst hgvf_p
  sep_step with hvfs_p; subst hvfs_p
  sep_step with hvfe_p; subst hvfe_p
  sep_step with hkp_p; subst hkp_p
  sep_step with hst_p; subst hst_p
  sep_step with hsi_p; subst hsi_p
  wr_set gvPtr := s3Head
  wr_set vsPtr := s3Head + (2 + 2 * e0Len)
  wr_set vePtr := vsPtr + e0Len
  wr_set inFPtr := vePtr + e0Len
  wr_set gvfPtr := inFPtr + e0Len
  wr_set vfsPtr := gvfPtr + (2 + 2 * e0Len)
  wr_set vfePtr := vfsPtr + e0Len
  wr_set kPtr := vfePtr + e0Len
  wr_set stPtr := kPtr + e0Len
  wr_set siPtr := stPtr + n
  have h3a : s3Head + 2 + 2 * e0Len = vsPtr := by dsimp [vsPtr]; wr_omega
  have h3b : gvfPtr + 2 + 2 * e0Len = vfsPtr := by dsimp [vfsPtr]; wr_omega
  rw [h3a, h3b]
  sep_apply l71_s3_head_split s3Head n e0Len
  -- Split `vsPtr`, `vePtr` to `survFin.length` via `l71_block_split_le`
  sep_apply l71_block_split_le vsPtr survFin.length e0Len hsurv_le_e0
  sep_apply l71_block_split_le vePtr survFin.length e0Len hsurv_le_e0
  have hvs_fit : vsPtr + (l71SurvFin s.E₀.vortices s.markZ).length < 2 ^ w := by
    dsimp [vsPtr, survFin] at *; wr_omega
  have hve_fit : vsPtr + e0Len + (l71SurvFin s.E₀.vortices s.markZ).length < 2 ^ w := by
    dsimp [vsPtr, survFin] at *; wr_omega
  -- Step 1: `l71CollectVortEdges`
  sep_step from ⟨s.E₀.vortices, s.survPtrs, s.vStart, s.markZ, n, e0Len⟩
    with hGv_le hGv_n hGv_val hGv_edges hvS_l hvE_l hvSE_eq
  -- Step 2: `markQueryEdgesInF` on `Gv`
  have hGv_enc : Gv.encode.length = 2 + 2 * Gv.m := l71_graph_encode_len Gv
  sep_apply l71_block_split_le inFPtr Gv.m e0Len hGv_le
  wr_set spMQ_act := markQuerySpace n s.F_graph.m Gv.m
  have hspMQ_le : spMQ_act ≤ spMQ := by unfold spMQ_act spMQ markQuerySpace; wr_omega
  have hmq_fit : mqWork + markQuerySpace s.F_graph.n s.F_graph.m Gv.m + (spMQ - spMQ_act + (spSh + s.r)) < 2 ^ w := by
    change mqWork + spMQ_act + (spMQ - spMQ_act + (spSh + s.r)) < 2 ^ w; wr_omega
  sep_apply (show Assn.tank mqWork (spMQ + spSh + s.r) =
      Assn.tank mqWork (spMQ_act + ((spMQ - spMQ_act) + (spSh + s.r))) by congr 1; wr_omega)
  sep_step from ⟨s.F_graph, Gv, (spMQ - spMQ_act) + (spSh + s.r)⟩ with hin_l hin_iff
  -- Step 3: `l71CopyMarkedEdges`
  sep_apply l71_block_split_le gvfPtr (2 + 2 * Gv.m) (2 + 2 * e0Len) (by wr_omega)
  sep_apply l71_block_split_le vfsPtr survFin.length e0Len hsurv_le_e0
  sep_apply l71_block_split_le vfePtr survFin.length e0Len hsurv_le_e0
  have hGv0 : survFin.length = 0 → Gv.m = 0 := fun h0 => by
    change Gv.edges.length = 0; rw [hGv_edges, h0]; simp [l71SurvVortEdges]
  have hGvPos : 0 < survFin.length → vEdgeStart.getD 0 0 = 0 ∧ vEdgeEnd.getD (survFin.length - 1) 0 = Gv.m := fun hp => by
    have hlen_p : 0 < (l71SurvFin s.E₀.vortices s.markZ).length := hp
    refine ⟨by simpa [l71SurvVortEdges] using (hvSE_eq ⟨0, hlen_p⟩).1, ?_⟩
    have hve := (hvSE_eq ⟨survFin.length - 1, by dsimp [survFin]; wr_omega⟩).2
    dsimp only at hve
    rw [show survFin.length - 1 + 1 = (l71SurvFin s.E₀.vortices s.markZ).length by dsimp [survFin]; wr_omega] at hve
    rw [hve, show Gv.m = Gv.edges.length from rfl, hGv_edges]
  have hGvOrd : ∀ k < survFin.length, vEdgeStart.getD k 0 ≤ vEdgeEnd.getD k 0 ∧ vEdgeEnd.getD k 0 ≤ Gv.m := fun k hk => by
    have hk' : k < (l71SurvFin s.E₀.vortices s.markZ).length := hk
    have hvs := (hvSE_eq ⟨k, hk'⟩).1
    have hve := (hvSE_eq ⟨k, hk'⟩).2
    dsimp only at hvs hve
    rw [hvs, hve, show Gv.m = Gv.edges.length from rfl, hGv_edges]
    unfold l71SurvVortEdges
    constructor
    · rw [List.take_add_one, List.getElem?_eq_getElem hk', Option.toList_some, List.flatMap_append, List.length_append]; wr_omega
    · have hsp := List.take_append_drop (k + 1) (l71SurvFin s.E₀.vortices s.markZ)
      rw [List.take_length]
      conv_rhs => rw [← hsp, List.flatMap_append, List.length_append]
      wr_omega
  have hGvChain : ∀ k, k + 1 < survFin.length → vEdgeEnd.getD k 0 = vEdgeStart.getD (k + 1) 0 := fun k hk => by
    have hk1 : k < (l71SurvFin s.E₀.vortices s.markZ).length := by dsimp [survFin] at hk; wr_omega
    have hk2 : k + 1 < (l71SurvFin s.E₀.vortices s.markZ).length := hk
    rw [(hvSE_eq ⟨k, hk1⟩).2, (hvSE_eq ⟨k + 1, hk2⟩).1]
  sep_step from ⟨Gv, inF, vEdgeStart, vEdgeEnd, survFin.length⟩
    with hGvF_le hGvF_n hGvF_val hGvF_edges hvfS_l hvfE_l hvfSE_eq
  have hGvF_enc : GvF.encode.length = 2 + 2 * GvF.m := l71_graph_encode_len GvF
  -- Advance tank from `mqWork + spMQ_act` to `mqWork + spMQ`
  sep_apply Assn.tank_take (mqWork + spMQ_act) (spMQ - spMQ_act) (spSh + s.r)
  sep_apply Assn.list_le_block (a := mqWork + spMQ_act) (List.length_replicate (n := spMQ - spMQ_act) (a := 0))
  sep_apply (show Assn.block mqWork spMQ_act * Assn.block (mqWork + spMQ_act) (spMQ - spMQ_act) =
      Assn.block mqWork spMQ by rw [l71_block_add_eq rfl]; congr 1; wr_omega)
  sep_apply (show Assn.tank (mqWork + spMQ_act + (spMQ - spMQ_act)) (spSh + s.r) =
      Assn.tank (mqWork + spMQ) (spSh + s.r) by congr 1; wr_omega)
  -- Step 4: `incBuild` + `simpleShadow` on `GvF`
  wr_set spInc := n + 1 + (GvF.m + GvF.m) + (GvF.m + GvF.m)
  wr_set spShAct := 1 + 1 + (GvF.m + GvF.m) + GvF.m + n
  have hspSh_le : spInc + spShAct ≤ spSh := by dsimp [spInc, spShAct, spSh]; wr_omega
  sep_apply (show Assn.tank (mqWork + spMQ) (spSh + s.r) =
      Assn.tank (mqWork + spMQ) (GvF.n + 1 + (GvF.m + GvF.m) + (GvF.m + GvF.m) +
        (spShAct + ((spSh - spInc - spShAct) + s.r))) by congr 1; dsimp [spInc]; wr_omega)
  sep_step from (GvF, spShAct + ((spSh - spInc - spShAct) + s.r)) with hshOut_eq
  subst hshOut_eq
  have hGvF_sp : GvF.n + 1 + (GvF.m + GvF.m) + (GvF.m + GvF.m) = spInc := by dsimp [spInc]; wr_omega
  rw [hGvF_sp]
  have hGvF_sh : 1 + 1 + (GvF.m + GvF.m) + GvF.m + GvF.n = spShAct := by dsimp [spShAct]; wr_omega
  sep_apply (show Assn.tank (mqWork + spMQ + spInc) (spShAct + ((spSh - spInc - spShAct) + s.r)) =
      Assn.tank (mqWork + spMQ + spInc)
        (1 + 1 + (GvF.m + GvF.m) + GvF.m + GvF.n + ((spSh - spInc - spShAct) + s.r)) by
    congr 1; wr_omega)
  have hGvF_inc_eq : incAssn (mqWork + spMQ) (mqWork + spMQ + GvF.n + 1)
      (mqWork + spMQ + GvF.n + 1 + (GvF.m + GvF.m)) GvF =
      incAssn (mqWork + spMQ) (mqWork + spMQ + n + 1)
      (mqWork + spMQ + n + 1 + (GvF.m + GvF.m)) GvF := by congr 1 <;> wr_omega
  sep_apply hGvF_inc_eq
  sep_step from (GvF, (spSh - spInc - spShAct) + s.r)
  rw [hGvF_sh]
  have hshOut_a : mqWork + spMQ + GvF.n + 1 + (GvF.m + GvF.m) + (GvF.m + GvF.m) = mqWork + spMQ + spInc := by
    dsimp [spInc]; wr_omega
  rw [hshOut_a]
  -- Unpack `simpleShadowAssn`
  sep_apply (show simpleShadowAssn (mqWork + spMQ + spInc) GvF =
      ⨆ (G' : Graph) (origE : List ℕ),
        ⌜IsSimpleShadow GvF G' origE ∧ G'.m ≤ GvF.m⌝ *
        Assn.list (mqWork + spMQ + spInc) G'.encode *
        Assn.block (mqWork + spMQ + spInc + 1 + 1 + (G'.m + G'.m)) (GvF.m + GvF.m - (G'.m + G'.m)) *
        Assn.list (mqWork + spMQ + spInc + 1 + 1 + (GvF.m + GvF.m)) origE *
        Assn.block (mqWork + spMQ + spInc + 1 + 1 + (GvF.m + GvF.m) + G'.m) (GvF.m - G'.m) *
        Assn.block (mqWork + spMQ + spInc + 1 + 1 + (GvF.m + GvF.m) + GvF.m) GvF.n from rfl)
  have hsh : IsSimpleShadow GvF G' origE := by assumption
  have hG'le : G'.m ≤ GvF.m := by assumption
  sep_apply list_encode_eq (mqWork + spMQ + spInc) G'
  sep_step
  sep_apply (list_encode_eq (mqWork + spMQ + spInc) G').symm
  sep_step with hoe_eq; subst hoe_eq
  -- Step 5: fill `keep` + mark `origE`, fill `stamp`
  sep_apply l71_block_split_le kPtr GvF.m e0Len (by wr_omega)
  sep_apply l71_list_of_block kPtr GvF.m
  have hkp0_l : l.length = GvF.m := by assumption
  rw [← hkp0_l]
  sep_step from (l, 0) -- fillP keep 0
  rw [hkp0_l]
  have horig_lt : ∀ x ∈ origE, x < (List.replicate GvF.m 0).length := fun x hx => by
    rw [List.length_replicate]
    rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
    rw [← l71_getD_lt hj]; exact (hsh.2.2.2.2.2 j (by rw [← hsh.2.2.2.1]; exact hj)).1
  have hoe_a : mqWork + spMQ + spInc + 2 + GvF.m + GvF.m =
      mqWork + spMQ + spInc + 1 + 1 + (GvF.m + GvF.m) := by wr_omega
  rw [hoe_a, ← hsh.2.2.2.1]
  sep_step from (origE, List.replicate GvF.m 0) -- markListP origE into keep
  rw [hsh.2.2.2.1]
  sep_apply l71_list_of_block stPtr n
  have hst0_l : l_1.length = n := by assumption
  rw [← hst0_l]
  sep_step from (l_1, 0) -- fillP stamp 0
  rw [hst0_l]
  -- Step 6: `l71EmitAllVortices`
  have hV_all : ∀ W ∈ s.E₀.vortices, W.bags.length = W.sites.length ∧ W.sites.length ≤ e0Len ∧
      (∀ v ∈ W.sites, v < s.markZ.length) ∧ (∀ v ∈ W.verts, v < s.markZ.length) ∧
      (∀ b ∈ W.bags, ∀ v ∈ b, v < s.markZ.length) := fun W hW => by
    have hpd := hV_pd W hW
    have hv_lt : ∀ v ∈ W.verts, v < s.markZ.length := fun v hv => by
      rw [hmZl]; exact Finset.mem_range.mp (hK₀V (Finset.mem_sdiff.mp ((hV_props W hW).1 v hv).1).1)
    have hs_le : W.sites.length ≤ e0Len := by
      have h1 := l71_vortex_sites_len_le_enc W
      have h2 : W.encode.length ≤ (s.E₀.vortices.flatMap Vortex.encode).length := by
        rcases List.mem_iff_getElem.mp hW with ⟨i, hi, rfl⟩
        have hsp := l71VortOff_succ hi
        have hle := l71VortOff_le (vs := s.E₀.vortices) (i := i + 1); wr_omega
      wr_omega
    exact ⟨hpd.1, hs_le, fun v hv => hv_lt v (((hV_sites W hW).2 v).mp hv).2, hv_lt,
      fun b hb v hv => hv_lt v (hpd.2.2.1 b hb v hv)⟩
  have hvf_diff : ∀ k : Fin survFin.length,
      vfStart.getD k.1 0 ≤ vfEnd.getD k.1 0 ∧ vfEnd.getD k.1 0 ≤ GvF.m ∧
      vfEnd.getD k.1 0 - vfStart.getD k.1 0 ≤ (s.E₀.vortices[survFin[k]]).edges.length := fun k => by
    obtain ⟨hfs, hfe⟩ := hvfSE_eq k.1 k.2
    obtain ⟨hvs, hve⟩ := hvSE_eq k
    have hle1 : vEdgeStart.getD k.1 0 ≤ vEdgeEnd.getD k.1 0 := (hGvOrd k.1 k.2).1
    have hle2 : vEdgeEnd.getD k.1 0 ≤ Gv.m := (hGvOrd k.1 k.2).2
    have hdiff_v : vEdgeEnd.getD k.1 0 - vEdgeStart.getD k.1 0 ≤ (s.E₀.vortices[survFin[k]]).edges.length := by
      dsimp only [survFin] at hve hvs ⊢
      rw [hve, hvs]; unfold l71SurvVortEdges
      rw [List.take_add_one, List.getElem?_eq_getElem k.2, Option.toList_some, List.flatMap_append,
        List.flatMap_singleton, List.length_append, Nat.add_sub_cancel_left]
      exact List.length_filter_le _ _
    have hsplit_len : ∀ a b, a ≤ b →
        (l71MarkedSlice Gv.edges inF 0 b).length =
          (l71MarkedSlice Gv.edges inF 0 a).length + (l71MarkedSlice Gv.edges inF a b).length := fun a b hab => by
      have happ : l71MarkedSlice Gv.edges inF 0 a ++ l71MarkedSlice Gv.edges inF a b =
          l71MarkedSlice Gv.edges inF 0 b := by
        unfold l71MarkedSlice; simp only [Nat.sub_zero, Nat.zero_add]
        have hs : b = a + (b - a) := by wr_omega
        conv_rhs => rw [hs, List.range_add (n := a) (m := b - a), List.filter_append, List.map_append]
        congr 1; rw [List.filter_map, List.map_map]; rfl
      rw [← happ, List.length_append]
    have hms_le : (l71MarkedSlice Gv.edges inF (vEdgeStart.getD k.1 0) (vEdgeEnd.getD k.1 0)).length ≤
        vEdgeEnd.getD k.1 0 - vEdgeStart.getD k.1 0 := by
      unfold l71MarkedSlice; rw [List.length_map]; exact (List.length_filter_le _ _).trans (by simp)
    rw [hfs, hfe, hsplit_len _ _ hle1]
    refine ⟨by wr_omega, ?_, by wr_omega⟩
    rw [show GvF.m = GvF.edges.length from rfl, hGvF_edges, hsplit_len _ _ hle2, hsplit_len _ _ hle1]; wr_omega
  have hmZ_iff' : ∀ v < s.markZ.length, s.markZ.getD v 0 ≠ 0 ↔ v ∈ s.Z := by rw [hmZl]; exact hmZiff
  have hkp_len : (markListRun (List.replicate GvF.m 0) origE).length = GvF.m := by
    rw [length_markListRun, List.length_replicate]
  have hst_zero : ∀ v < s.markZ.length, (List.replicate n 0).getD v 0 = 0 := fun v hv =>
    l71_getD_replicate_zero (by rw [hmZl] at hv; exact hv)
  have hvfs_fit : vfsPtr + (l71SurvFin s.E₀.vortices s.markZ).length < 2 ^ w := by
    dsimp [vfsPtr, gvfPtr, inFPtr, vePtr, vsPtr, survFin] at *; wr_omega
  have hvfe_fit : vfsPtr + e0Len + (l71SurvFin s.E₀.vortices s.markZ).length < 2 ^ w := by
    dsimp [vfsPtr, gvfPtr, inFPtr, vePtr, vsPtr, survFin] at *; wr_omega
  have htk_fit : (l71SurvFin s.E₀.vortices s.markZ).length + (s.E₀.vortices.flatMap Vortex.encode).length + 2 < 2 ^ w := by
    dsimp [survFin] at *; wr_omega
  sep_step from ⟨s.E₀.vortices, s.survPtrs, s.vStart, s.markZ, s.Z, GvF, vfStart, vfEnd,
      markListRun (List.replicate GvF.m 0) origE, s.vFaces', List.replicate n 0, e0Len, s.outCap⟩
    with hv'_enc_le hv'_len hv'_spec hst'_l hvEnd_eq
  subst hvEnd_eq
  -- Reassemble ALL scratch blocks cleanly!
  sep_apply Assn.list_le_block (a := gvPtr) (l71_graph_encode_len Gv)
  sep_apply (show Assn.block gvPtr (2 + 2 * Gv.m) * Assn.block (gvPtr + Gv.encode.length) (2 + 2 * e0Len - Gv.encode.length) =
      Assn.block gvPtr (2 + 2 * e0Len) by
    rw [l71_block_add_eq (by rw [l71_graph_encode_len Gv])]; congr 1; rw [l71_graph_encode_len Gv]; wr_omega)
  sep_apply Assn.list_le_block (a := vsPtr) hvS_l
  sep_apply (l71_block_split_le vsPtr survFin.length e0Len hsurv_le_e0).symm
  sep_apply Assn.list_le_block (a := vePtr) hvE_l
  sep_apply (l71_block_split_le vePtr survFin.length e0Len hsurv_le_e0).symm
  sep_apply Assn.list_le_block (a := inFPtr) hin_l
  sep_apply (l71_block_split_le inFPtr Gv.m e0Len hGv_le).symm
  sep_apply Assn.list_le_block (a := gvfPtr) (l71_graph_encode_len GvF)
  sep_apply (show Assn.block gvfPtr (2 + 2 * GvF.m) * Assn.block (gvfPtr + GvF.encode.length) (2 + 2 * Gv.m - GvF.encode.length) =
      Assn.block gvfPtr (2 + 2 * Gv.m) by
    rw [l71_block_add_eq (by rw [l71_graph_encode_len GvF])]; congr 1; rw [l71_graph_encode_len GvF]; wr_omega)
  sep_apply (l71_block_split_le gvfPtr (2 + 2 * Gv.m) (2 + 2 * e0Len) (by wr_omega)).symm
  sep_apply Assn.list_le_block (a := vfsPtr) hvfS_l
  sep_apply (l71_block_split_le vfsPtr survFin.length e0Len hsurv_le_e0).symm
  sep_apply Assn.list_le_block (a := vfePtr) hvfE_l
  sep_apply (l71_block_split_le vfePtr survFin.length e0Len hsurv_le_e0).symm
  sep_apply Assn.list_le_block (a := kPtr) (by rw [length_markListRun, List.length_replicate] : (markListRun (List.replicate GvF.m 0) origE).length = GvF.m)
  sep_apply (l71_block_split_le kPtr GvF.m e0Len (by wr_omega)).symm
  sep_apply Assn.list_le_block (a := stPtr) (by wr_omega : stamp'.length = n)
  -- Fold `incAssn` + `simpleShadow` + leftover tank into `Assn.block mqWork (spMQ + spSh)`
  sep_apply hGvF_inc_eq.symm
  have hinc_blk : incAssn (mqWork + spMQ) (mqWork + spMQ + GvF.n + 1)
      (mqWork + spMQ + GvF.n + 1 + (GvF.m + GvF.m)) GvF ≤ Assn.block (mqWork + spMQ) spInc := by
    rw [Wram.incAssn_eq, Assn.adj]
    have h1 := Assn.list_le_block (a := mqWork + spMQ) (length_offsets GvF.n (incNbrList GvF))
    have h2 : Assn.list (mqWork + spMQ + GvF.n + 1) (targets GvF.n (incNbrList GvF)) ≤
        Assn.block (mqWork + spMQ + (GvF.n + 1)) (GvF.m + GvF.m) := by
      rw [show mqWork + spMQ + (GvF.n + 1) = mqWork + spMQ + GvF.n + 1 by wr_omega]
      exact Assn.list_le_block (by rw [length_targets, Wram.start_incNbrList_eq hGvF_val])
    have h3 : Assn.list (mqWork + spMQ + GvF.n + 1 + (GvF.m + GvF.m)) (targets GvF.n (incEidList GvF)) ≤
        Assn.block (mqWork + spMQ + (GvF.n + 1 + (GvF.m + GvF.m))) (GvF.m + GvF.m) := by
      rw [show mqWork + spMQ + (GvF.n + 1 + (GvF.m + GvF.m)) = mqWork + spMQ + GvF.n + 1 + (GvF.m + GvF.m) by wr_omega]
      exact Assn.list_le_block (Wram.length_targets_incEidList hGvF_val)
    have h12 := le_trans (Assn.mul_le_mul_of_le h1 h2) (le_of_eq (l71_block_add_eq rfl))
    have h123 := le_trans (Assn.mul_le_mul_of_le h12 h3) (le_of_eq (l71_block_add_eq rfl))
    simpa [spInc, hGvF_n, hGv_n] using h123
  sep_apply hinc_blk
  sep_apply Assn.list_le_block (a := mqWork + spMQ + spInc) (l71_graph_encode_len G')
  sep_apply Assn.list_le_block (a := mqWork + spMQ + spInc + 1 + 1 + (GvF.m + GvF.m)) hsh.2.2.2.1
  sep_apply Assn.tank_take (mqWork + spMQ + spInc + spShAct) (spSh - spInc - spShAct) s.r
  sep_apply Assn.list_le_block (a := mqWork + spMQ + spInc + spShAct)
    (List.length_replicate (n := spSh - spInc - spShAct) (a := 0))
  have hmerge_sh :
      Assn.block mqWork spMQ *
      Assn.block (mqWork + spMQ) spInc *
      Assn.block (mqWork + spMQ + spInc) (2 + 2 * G'.m) *
      Assn.block (mqWork + spMQ + spInc + 1 + 1 + (G'.m + G'.m)) (GvF.m + GvF.m - (G'.m + G'.m)) *
      Assn.block (mqWork + spMQ + spInc + 1 + 1 + (GvF.m + GvF.m)) G'.m *
      Assn.block (mqWork + spMQ + spInc + 1 + 1 + (GvF.m + GvF.m) + G'.m) (GvF.m - G'.m) *
      Assn.block (mqWork + spMQ + spInc + 1 + 1 + (GvF.m + GvF.m) + GvF.m) GvF.n *
      Assn.block (mqWork + spMQ + spInc + spShAct) (spSh - spInc - spShAct) =
      Assn.block mqWork (spMQ + spSh) := by
    rw [l71_block_add_eq rfl, l71_block_add_eq (by wr_omega),
      l71_block_add_eq (by wr_omega), l71_block_add_eq (by wr_omega),
      l71_block_add_eq (by wr_omega), l71_block_add_eq (by wr_omega),
      l71_block_add_eq (by dsimp [spShAct]; wr_omega)]
    congr 1; dsimp [spShAct]; wr_omega
  sep_apply hmerge_sh
  sep_apply (l71_s3_head_split s3Head n e0Len).symm
  rw [show mqWork + spMQ + spInc + spShAct + (spSh - spInc - spShAct) = mqWork + (spMQ + spSh) by wr_omega]
  -- Apply `l71_stage3_edges_correct`!
  obtain ⟨hed_ok, hsum_ok⟩ := l71_stage3_edges_correct hAE hFs hmZiff hK₀V hGv_edges hvS_l hvE_l
    hvSE_eq hin_l hin_iff hGvF_edges hvfS_l hvfE_l hvfSE_eq hsh
  sep_run
  · unfold simpleShadowCost
    have hsz : GvF.size = s.F_graph.n + GvF.m := by simp [Graph.size, hGvF_n, hGv_n, n]
    have hKinc_le : Kinc * (GvF.size + 1) ≤ Kinc * (s.F_graph.n + s.F_graph.m + s.E₀.encode.length + 1) := by
      rw [hsz]; exact Nat.mul_le_mul_left Kinc (by dsimp [e0Len] at *; wr_omega)
    have hKmq_le : Kmq * (s.F_graph.n + s.F_graph.m + Gv.m + 1) ≤
        Kmq * (s.F_graph.n + s.F_graph.m + s.E₀.encode.length + 1) :=
      Nat.mul_le_mul_left Kmq (by dsimp [e0Len] at *; wr_omega)
    have hdist : (Kmq + Kinc + 2000) * (s.F_graph.n + s.F_graph.m + s.E₀.encode.length + 1) =
        Kmq * (s.F_graph.n + s.F_graph.m + s.E₀.encode.length + 1) +
        Kinc * (s.F_graph.n + s.F_graph.m + s.E₀.encode.length + 1) +
        2000 * (s.F_graph.n + s.F_graph.m + s.E₀.encode.length + 1) := by ring
    rw [hdist]; dsimp only [n, e0Len] at *; wr_omega
  · intro k hk
    obtain ⟨hs, hvnd, hvf, heq, hbl, hbs, hfc⟩ := hv'_spec k hk
    obtain ⟨he1, he2⟩ := hed_ok k
    exact ⟨hs, hvnd, hvf, fun e he => he1 e (heq ▸ he),
      fun u v h => let ⟨e', he', hJ⟩ := he2 u v h; ⟨e', heq.symm ▸ he', hJ⟩,
      hbl, hbs, hfc⟩
  · have hmap_eq : (vortices'.map fun W => W.edges.length) =
        (List.finRange survFin.length).map fun k =>
          (l71MarkedSlice GvF.edges (markListRun (List.replicate GvF.m 0) origE)
            (vfStart.getD k.1 0) (vfEnd.getD k.1 0)).length := by
      apply List.ext_getElem (by simp [hv'_len]; rfl)
      intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_finRange]
      have hi' : i < (l71SurvFin s.E₀.vortices s.markZ).length := by simpa [hv'_len] using hi1
      rw [(hv'_spec ⟨i, hi'⟩ (by simpa using hi1)).2.2.2.1]; rfl
    rw [hmap_eq]; exact hsum_ok

/-! ## Top-level `lemma71Main_meets` and `lemma71Mod` -/

private lemma l71_appearsAround_sublist {M : BaseMap} {f₀ : Fin M.F} {ω ω' : List ℕ}
    (ha : M.AppearsAround f₀ ω) (hsub : List.Sublist ω' ω) : M.AppearsAround f₀ ω' := by
  obtain ⟨x, hfx, pos, hmono, hlt, hlab⟩ :=
    baseMapRestrict_appearsAround_sublist (A' := ∅) (F := ⊥) ha hsub (by simp)
  refine ⟨x, hfx, pos, hmono, hlt, fun i => ?_⟩
  have h1 := hlab i; rw [baseMapRestrict_lab_eq_some_iff] at h1; exact h1.1

private lemma l71_s1_head_split (h n e0Len : ℕ) :
    Assn.block h (4 * n + 2 * e0Len + 4) =
      Assn.block h n * Assn.block (h + n) n * Assn.block (h + n + n) n *
      Assn.block (h + n + n + n) n * Assn.block (h + n + n + n + n) e0Len *
      Assn.block (h + n + n + n + n + e0Len) e0Len *
      Assn.block (h + n + n + n + n + e0Len + e0Len) 4 := by
  symm
  repeat' rw [l71_block_add_eq (by wr_omega)]
  congr 1; wr_omega

set_option maxHeartbeats 2400000 in
theorem lemma71Main_meets {w : ℕ} {p : Program}
    {f stage1P stage2P stage3P copyP K1 K2 K3 : ℕ}
    (hp : p.procs[f]? = some (lemma71Main stage1P stage2P stage3P copyP))
    (hs1 : Meets w p stage1P ((l71Stage1ApexSpec w).withCost fun s _ =>
      K1 * ((s.degBound + 1) * (s.J.size + 1) + s.X.length * s.X.length +
        s.E₀.encode.length + s.A.length + s.D.length + 1)))
    (hs2 : Meets w p stage2P ((l71Stage2MapSpec w).withCost fun s _ =>
      K2 * (s.n + s.F_graph.m + s.e0Len + s.sCnt + 1)))
    (hs3 : Meets w p stage3P ((l71Stage3VorticesSpec w).withCost fun s _ =>
      K3 * (s.F_graph.n + s.F_graph.m + s.E₀.encode.length + 1)))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p f ((lemma71Spec w).withCost fun s _ =>
      (K1 + 3 * K2 + 3 * K3 + 500) * lemma71CostShape s) := by
  sep_enter s with hJ hAK₀ hK₀V hDV hXD hk0L hk0Iff hdeg hsub hAE hapex hvort hb_le hgenus hbag
    hjF haF hk0F he0F hdF hxF hfF heoutF hspF hw4
  have hw1 : 1 < 2 ^ w := by wr_omega
  wr_set n := s.J.n
  wr_set m := s.J.m
  wr_set e0Len := s.E₀.encode.length
  wr_set mCap := torsoCandCap m s.degBound s.X.length
  wr_set spTB := torsoBuildSpace n m s.degBound s.X.length
  wr_set spMQ := markQuerySpace n mCap e0Len
  wr_set spSh := (n + 1 + 4 * e0Len) + (2 + 3 * e0Len + n)
  wr_set spHead := (4 * n + 2 * e0Len + 4) + (14 * e0Len + 4 + mapCompressSpace e0Len) + (11 * e0Len + n + 4)
  wr_set sp := lemma71Space n m s.degBound s.X.length e0Len
  have hsp_eq : sp + s.r = spHead + (spTB + (spMQ + (spMQ + spSh + s.r))) := by
    dsimp only [sp, lemma71Space, spHead, spTB, spMQ, spSh, mCap]; wr_omega
  obtain ⟨he0_len, hb0_le, he_sum_le⟩ := l71_e0_encode_len_bounds hapex
  have hM0_val : s.E₀.map.IsValid := hAE.1
  have hM0_nodes : ∀ v, s.E₀.map.IsNode v → v < n := fun v hv =>
    Finset.mem_range.mp (hK₀V (Finset.mem_sdiff.mp (hAE.2.2.1 v hv).1).1)
  have hV_lt : ∀ W ∈ s.E₀.vortices, (∀ v ∈ W.sites, v < n) ∧ (∀ v ∈ W.verts, v < n) := fun W hW =>
    ⟨fun v hv => Finset.mem_range.mp (hK₀V (Finset.mem_sdiff.mp
      ((hAE.2.2.2.2.1 W hW).1 v (((hAE.2.2.2.2.2.2.2.2.1 W hW).2 v).mp hv).2).1).1),
     fun v hv => Finset.mem_range.mp (hK₀V (Finset.mem_sdiff.mp ((hAE.2.2.2.2.1 W hW).1 v hv).1).1)⟩
  -- Read `n`, `m`, compute all pointers BEFORE splitting the tank (only 16 assignments on 9 atoms!)
  have hsp_ge28 : 28 ≤ sp := by
    dsimp only [sp, lemma71Space, torsoBuildSpace, markQuerySpace, mapCompressSpace]; wr_omega
  have hmCap_def : mCap = s.J.m + s.degBound * (s.J.m + s.J.m) + s.X.length * s.X.length := rfl
  have hspTB_def : spTB = 7 * n + 6 * m + 9 * mCap + 8 := by
    dsimp only [spTB, torsoBuildSpace, mCap]; wr_omega
  have hspMQ_def : spMQ = 3 * n + 4 * mCap + 4 * e0Len + 2 := by
    dsimp only [spMQ, markQuerySpace]; wr_omega
  have hspHead_def : spHead = 5 * n + 46 * e0Len + 13 := by
    dsimp only [spHead, mapCompressSpace]; wr_omega
  have hsp_def : sp = spHead + spTB + spMQ + spMQ + spSh := by
    dsimp only [sp, lemma71Space, spHead, spTB, spMQ, spSh, mCap]; wr_omega
  have hspSh_def : spSh = 2 * n + 7 * e0Len + 3 := by dsimp only [spSh]; wr_omega
  have htb_fit : h + spHead + torsoBuildSpace s.J.n s.J.m s.degBound s.X.length + (spMQ + (spMQ + spSh + s.r)) < 2 ^ w := by
    change h + spHead + spTB + (spMQ + (spMQ + spSh + s.r)) < 2 ^ w; wr_omega
  sep_apply list_encode_eq jPtr s.J
  sep_step with hn_eq; subst hn_eq
  sep_step with hm_eq; subst hm_eq
  sep_apply (list_encode_eq jPtr s.J).symm
  sep_step with hmCap_eq; subst hmCap_eq
  have hmCap_val : m + s.degBound * (m + m) + s.X.length * s.X.length = mCap := rfl
  rw [hmCap_val]
  sep_step -- markP := h
  sep_step with hp1; subst hp1 -- markZ
  sep_step with hp2; subst hp2 -- markA'
  sep_step with hp3; subst hp3 -- a'Buf
  sep_step with hp4; subst hp4 -- survPtrs
  sep_step with hp5; subst hp5 -- vFaces
  sep_step with hp6; subst hp6 -- infoPtr
  sep_step with hp7; subst hp7 -- s2Head
  sep_step with hp8; subst hp8 -- mCompPtr
  sep_step with hp9; subst hp9 -- s3Head
  sep_step with hp10; subst hp10 -- tbWork
  sep_step with hp11; subst hp11 -- spTB
  sep_step with hp12; subst hp12 -- mq1Work
  sep_step with hp13; subst hp13 -- spMQ
  sep_step with hp14; subst hp14 -- mq2Work
  sep_step with hp15; subst hp15 -- shWork
  wr_set p1 := h + n
  wr_set p2 := p1 + n
  wr_set p3 := p2 + n
  wr_set p4 := p3 + n
  wr_set p5 := p4 + e0Len
  wr_set p6 := p5 + e0Len
  wr_set s2H := p6 + 4
  wr_set mcP := s2H + (28 * e0Len + 4)
  wr_set s3H := mcP + (1 + 5 * e0Len)
  have hmcP_eq : s2H + 28 * e0Len + 4 = mcP := by dsimp [mcP]; wr_omega
  have hs3H_eq : mcP + 1 + 5 * e0Len = s3H := by dsimp [s3H]; wr_omega
  have htbW_eq : s3H + 11 * e0Len + n + 4 = h + spHead := by
    dsimp [s3H, mcP, s2H, p6, p5, p4, p3, p2, p1, spHead, mapCompressSpace]; wr_omega
  have hspTB_eq : 7 * n + 6 * m + 9 * mCap + 8 = spTB := by
    dsimp only [spTB, torsoBuildSpace, mCap]; wr_omega
  have hspMQ_eq : 3 * n + 4 * mCap + 4 * e0Len + 2 = spMQ := by
    dsimp only [spMQ, markQuerySpace]; wr_omega
  rw [hmcP_eq, hs3H_eq, htbW_eq, hspTB_eq, hspMQ_eq]
  -- Split tank into Stage-1 head + s2Head + mCompPtr + s3Head + tank tail
  sep_apply (show Assn.tank h (sp + s.r) = Assn.tank h (spHead + (spTB + (spMQ + (spMQ + spSh + s.r)))) by
    rw [hsp_eq])
  sep_apply Assn.tank_take h spHead (spTB + (spMQ + (spMQ + spSh + s.r)))
  sep_apply Assn.list_le_block (a := h) (List.length_replicate (n := spHead) (a := 0))
  have hhead4 : Assn.block h spHead =
      Assn.block h (4 * n + 2 * e0Len + 4) *
      Assn.block s2H (28 * e0Len + 4) *
      Assn.block mcP (1 + 5 * e0Len) *
      Assn.block s3H (11 * e0Len + n + 4) := by
    symm
    rw [l71_block_add_eq (by dsimp [s2H, p6, p5, p4, p3, p2, p1]; wr_omega),
      l71_block_add_eq (by dsimp [mcP, s2H, p6, p5, p4, p3, p2, p1]; wr_omega),
      l71_block_add_eq (by dsimp [s3H, mcP, s2H, p6, p5, p4, p3, p2, p1]; wr_omega)]
    congr 1; dsimp [spHead, mapCompressSpace]; wr_omega
  sep_apply hhead4
  sep_apply l71_s1_head_split h n e0Len
  -- Stage 1: `l71Stage1Apex`
  sep_step from ⟨s.J, s.A, s.K₀, s.k0Mark, s.E₀, s.D, s.X, s.degBound,
      spMQ + (spMQ + spSh + s.r)⟩
    with hFm_cap hFs hFn hFnd hFll hFadj hmZl hmZiff hmA'l hA'nd hA'le hA'lt hA'fin
      hmA'iff hspL hvfL hsurvLe hspEq
  subst hsCnt
  have hF_enc : F_graph.encode.length = 2 + 2 * F_graph.m := l71_graph_encode_len F_graph
  wr_set survFin := l71SurvFin s.E₀.vortices markZ
  -- Read `a'Len := mem[infoPtr]` and merge `infoPtr` back into `Assn.block p6 4`
  sep_step
  sep_apply (by simpa [Assn.list_singleton] using
      (Assn.list_le_block (a := p6) (l := [A'.length]) rfl) : (p6 ↦ A'.length) ≤ Assn.block p6 1)
  sep_apply l71_block_add_eq (a := p6) (b := p6 + 1) (k := 1) (m := 3) rfl
  -- Split `E₀.encode` for Stages 2 and 3
  sep_apply l71_e0_encode_split e0Ptr hapex
  -- Stage 2: `l71Stage2Map`
  wr_set faces0 : Fin survFin.length → Fin s.E₀.map.F := fun k =>
    ⟨(s.E₀.vortices[survFin[k]]).face,
      (hAE.2.2.2.2.2.2.2.2.2.2.1 _ (List.getElem_mem (survFin[k]).2)).1⟩
  wr_set ωs : Fin survFin.length → List ℕ := fun k =>
    (s.E₀.vortices[survFin[k]]).sites.filter (fun v => decide (markZ.getD v 0 = 0))
  have hsurv_nd : survFin.Nodup := (List.nodup_finRange _).filter _
  have hsurv_inj : Function.Injective (fun k : Fin survFin.length => survFin[k]) :=
    List.nodup_iff_injective_getElem.mp hsurv_nd
  have hωs_ok : ∀ k : Fin survFin.length, (ωs k).Nodup ∧ (∀ v ∈ ωs k, v ∉ A'.toFinset) ∧
      s.E₀.map.AppearsAround (faces0 k) (ωs k) := by
    intro k
    have hiW : s.E₀.vortices[survFin[k]] ∈ s.E₀.vortices := List.getElem_mem (survFin[k]).2
    refine ⟨(hAE.2.2.2.2.2.2.2.2.1 _ hiW).1.filter _, ?_, ?_⟩
    · intro v hv hvA'
      rw [List.mem_filter, decide_eq_true_eq] at hv
      have hv_lt : v < n := (hV_lt _ hiW).1 v hv.1
      have hv_vert : v ∈ (s.E₀.vortices[survFin[k]]).verts :=
        (((hAE.2.2.2.2.2.2.2.2.1 _ hiW).2 v).mp hv.1).2
      rw [hA'fin, Finset.mem_union] at hvA'
      rcases hvA' with hvZ | hvDisc
      · exact (hmZiff v hv_lt).mpr hvZ hv.2
      · rcases Finset.mem_biUnion.mp hvDisc with ⟨j, hj, hvj⟩
        have hlt4 : (survIdxL s.E₀.vortices[j] markZ).length < 4 := (Finset.mem_filter.mp hj).2
        have hge4 : 4 ≤ (survIdxL s.E₀.vortices[survFin[k]] markZ).length :=
          decide_eq_true_eq.mp (List.mem_filter.mp (List.getElem_mem k.2)).2
        have hne : j ≠ survFin[k] := fun h => by rw [h] at hlt4; wr_omega
        exact hAE.2.2.2.2.2.2.2.1 j (survFin[k]) hne v (List.mem_toFinset.mp hvj) hv_vert
    · exact l71_appearsAround_sublist
        (hAE.2.2.2.2.2.2.2.2.2.2.1 _ hiW).2 List.filter_sublist
  have hdist_ok : ∀ k₁ k₂ : Fin survFin.length, k₁ ≠ k₂ →
      ¬ s.E₀.map.SameFace (faces0 k₁) (faces0 k₂) := fun k₁ k₂ hne =>
    hAE.2.2.2.2.2.2.2.2.2.2.2 (survFin[k₁]) (survFin[k₂]) (fun h => hne (hsurv_inj h))
      (faces0 k₁).2 (faces0 k₂).2
  have hvf_eq0 : ∀ i : Fin survFin.length, vFaces.getD i.1 0 = (faces0 i).1 := fun i => (hspEq i).2
  have hf_enc_fit : fOutPtr + F_graph.encode.length < 2 ^ w := by
    rw [hF_enc]; change F_graph.m ≤ mCap at hFm_cap; wr_omega
  sep_step from ⟨s.E₀.map, n, e0Len, mCap, markA', A'.toFinset, F_graph,
      survFin.length, faces0, ωs, vFaces, spMQ + spSh + s.r⟩
    with hM'_F_le hcomp
  subst hnf
  -- Emit `A'.length`, `A'`, `M'.encode`, `sCnt` into `eOutPtr`
  have hM'_enc_len : M'.encode.length = 1 + 5 * M'.F := by
    simp [BaseMap.encode, NodeMap.encode, Map.encode]; wr_omega
  wr_set outCap := (n + e0Len) - (1 + A'.length + (1 + 5 * M'.F) + 1)
  have hout_ge : (s.E₀.vortices.flatMap Vortex.encode).length ≤ outCap := by
    dsimp [outCap]; wr_omega
  sep_apply (show Assn.block eOutPtr (n + e0Len) =
      Assn.block eOutPtr 1 *
      Assn.block (eOutPtr + 1) A'.length *
      Assn.block (eOutPtr + 1 + A'.length) (1 + 5 * M'.F) *
      Assn.block (eOutPtr + 1 + A'.length + (1 + 5 * M'.F)) 1 *
      Assn.block (eOutPtr + 1 + A'.length + (1 + 5 * M'.F) + 1) outCap by
    symm; repeat' rw [l71_block_add_eq (by wr_omega)]
    congr 1; dsimp [outCap]; wr_omega)
  sep_apply l71_list_of_block eOutPtr 1
  rcases List.length_eq_one_iff.mp (by assumption : l.length = 1) with ⟨ze0, rfl⟩
  sep_apply Assn.list_singleton eOutPtr ze0
  sep_step -- mem[eOutPtr] := A'.length
  sep_apply l71_list_of_block (eOutPtr + 1) A'.length
  have ha'_dst : l.length = A'.length := by assumption
  rw [← ha'_dst]
  sep_step from (A', l) -- copyP A'
  rw [ha'_dst]
  sep_step with hmOutPtr_eq; subst hmOutPtr_eq
  sep_step with hmOutLen_eq; subst hmOutLen_eq
  sep_apply l71_list_of_block (eOutPtr + 1 + A'.length) (1 + 5 * M'.F)
  have hm'_dst : l_1.length = 1 + 5 * M'.F := by assumption
  rw [← hM'_enc_len]
  sep_step from (M'.encode, l_1) -- copyP M'.encode
  rw [hM'_enc_len]
  sep_apply Assn.list_le_block (a := mcP) hM'_enc_len
  sep_apply (show Assn.block mcP (1 + 5 * M'.F) * Assn.block (mcP + (1 + 5 * M'.F)) (5 * (e0Len - M'.F)) =
      Assn.block mcP (1 + 5 * e0Len) by rw [l71_block_add_eq rfl]; congr 1; wr_omega)
  sep_step with hvCntPtr_eq; subst hvCntPtr_eq
  sep_apply l71_list_of_block (eOutPtr + 1 + A'.length + (1 + 5 * M'.F)) 1
  rcases List.length_eq_one_iff.mp (by assumption : l_2.length = 1) with ⟨zv0, rfl⟩
  sep_apply Assn.list_singleton (eOutPtr + 1 + A'.length + (1 + 5 * M'.F)) zv0
  sep_step -- mem[vCntPtr] := survFin.length
  -- Stage 3: `l71Stage3Vortices`
  have hK₀_F : s.K₀ ⊆ Finset.range F_graph.n := by rw [hFn]; exact hK₀V
  have hmZ_F : ∀ u < F_graph.n, markZ.getD u 0 ≠ 0 ↔ u ∈ s.A.toFinset ∪ s.D.toFinset := by
    rw [hFn]; exact hmZiff
  have hvf'_l : vFaces'.length = survFin.length := hcomp.2.2.2.2.2.2.1
  have hsp_eq1 : ∀ k : Fin survFin.length,
      survPtrs.getD k.1 0 = e0Ptr + 1 + (1 + 5 * s.E₀.map.F) + 1 +
        l71VortOff s.E₀.vortices (survFin[k]).1 := fun k => (hspEq k).1
  have hmq_Fn : markQuerySpace F_graph.n mCap s.E₀.encode.length = spMQ := by dsimp [spMQ, e0Len]; rw [hFn]
  have hsh_Fn : F_graph.n + 1 + 4 * s.E₀.encode.length + (2 + 3 * s.E₀.encode.length + F_graph.n) = spSh := by
    dsimp [spSh, e0Len]; rw [hFn]
  have hmq3_eq : h + spHead + spTB + spMQ + spMQ =
      h + spHead + spTB + spMQ + markQuerySpace F_graph.n mCap s.E₀.encode.length := by rw [hmq_Fn]
  have hmq3_fit : h + spHead + spTB + spMQ + markQuerySpace F_graph.n mCap s.E₀.encode.length +
      (F_graph.n + 1 + 4 * s.E₀.encode.length + (2 + 3 * s.E₀.encode.length + F_graph.n)) + s.r < 2 ^ w := by
    rw [hmq_Fn, hsh_Fn]; wr_omega
  have hp4_fit : p4 + survFin.length < 2 ^ w := by dsimp [p4, p3, p2, p1]; wr_omega
  have hp5_fit : p5 + survFin.length < 2 ^ w := by dsimp [p5, p4, p3, p2, p1]; wr_omega
  sep_apply (show Assn.tank (h + spHead + spTB + spMQ) (spMQ + spSh + s.r) =
      Assn.tank (h + spHead + spTB + spMQ)
        (markQuerySpace F_graph.n mCap e0Len + ((F_graph.n + 1 + 4 * e0Len) + (2 + 3 * e0Len + F_graph.n)) + s.r) by
    dsimp [spMQ, spSh]; rw [hFn])
  sep_apply (show Assn.block s3H (11 * e0Len + n + 4) = Assn.block s3H (11 * e0Len + F_graph.n + 4) by rw [hFn])
  sep_step from ⟨s.E₀, s.L, s.K₀, s.A.toFinset, s.A.toFinset ∪ s.D.toFinset, F_graph,
      markZ, survPtrs, vFaces', e0Ptr + 1 + (1 + 5 * s.E₀.map.F) + 1, mCap, outCap, s.r⟩
    with _ hvort_enc_le hvort_len hvort_spec hvort_esum
  subst hvEnd
  sep_apply (show Assn.block s3H (11 * e0Len + F_graph.n + 4) = Assn.block s3H (11 * e0Len + n + 4) by rw [hFn])
  sep_apply (show Assn.block (h + spHead + spTB + spMQ)
        (markQuerySpace F_graph.n mCap e0Len + ((F_graph.n + 1 + 4 * e0Len) + (2 + 3 * e0Len + F_graph.n))) =
      Assn.block (h + spHead + spTB + spMQ) (spMQ + spSh) by dsimp [spMQ, spSh]; rw [hFn])
  sep_apply (show Assn.tank (h + spHead + spTB + spMQ +
        (markQuerySpace F_graph.n mCap e0Len + ((F_graph.n + 1 + 4 * e0Len) + (2 + 3 * e0Len + F_graph.n)))) s.r =
      Assn.tank (h + spHead + spTB + spMQ + (spMQ + spSh)) s.r by dsimp [spMQ, spSh]; rw [hFn])
  -- Assemble `E' := ⟨A', M', vortices'⟩` and its encoding at `eOutPtr`
  let E' : AlmostEmbedding := ⟨A', M', vortices'⟩
  have hE'_enc_eq :
      (eOutPtr ↦ A'.length) *
      Assn.list (eOutPtr + 1) A' *
      Assn.list (eOutPtr + 1 + A'.length) M'.encode *
      (eOutPtr + 1 + A'.length + (1 + 5 * M'.F) ↦ survFin.length) *
      Assn.list (eOutPtr + 1 + A'.length + (1 + 5 * M'.F) + 1) (vortices'.flatMap Vortex.encode) =
      Assn.list eOutPtr E'.encode := by
    have h1 : (eOutPtr ↦ A'.length) * Assn.list (eOutPtr + 1) A' = Assn.list eOutPtr (encList A') := by
      simp [encList, Assn.list_cons]
    have h2 : (eOutPtr + 1 + A'.length + (1 + 5 * M'.F) ↦ survFin.length) *
        Assn.list (eOutPtr + 1 + A'.length + (1 + 5 * M'.F) + 1) (vortices'.flatMap Vortex.encode) =
        Assn.list (eOutPtr + (1 + A'.length + (1 + 5 * M'.F)))
          (vortices'.length :: vortices'.flatMap Vortex.encode) := by
      rw [hvort_len, Assn.list_cons,
        show eOutPtr + 1 + A'.length + (1 + 5 * M'.F) = eOutPtr + (1 + A'.length + (1 + 5 * M'.F)) by wr_omega]
    have h3 : (encList A').length = 1 + A'.length := by simp [encList]; wr_omega
    simp only [E', AlmostEmbedding.encode, Assn.list_append, List.length_append, h3, hM'_enc_len]
    rw [show eOutPtr + (1 + A'.length) = eOutPtr + 1 + A'.length by wr_omega, ← h1, ← h2]
    ac_rfl
  have hE'_enc_len : E'.encode.length =
      1 + A'.length + (1 + 5 * M'.F) + 1 + (vortices'.flatMap Vortex.encode).length := by
    simp [E', AlmostEmbedding.encode, encList, hM'_enc_len]; wr_omega
  sep_apply hE'_enc_eq
  sep_apply (l71_e0_encode_split e0Ptr hapex).symm
  -- Reassemble Stage-1 head and merge everything into `Assn.block h sp * Assn.tank (h + sp) s.r`!
  sep_apply Assn.list_le_block (a := p1) hmZl
  sep_apply Assn.list_le_block (a := p2) hmA'l
  sep_apply Assn.list_le_block (a := p3) (rfl : A'.length = A'.length)
  sep_apply l71_block_add_eq (a := p3) (b := p3 + A'.length) (k := A'.length) (m := n - A'.length) rfl
  rw [show A'.length + (n - A'.length) = n by wr_omega]
  sep_apply Assn.list_le_block (a := p4) hspL
  sep_apply l71_block_add_eq (a := p4) (b := p4 + survPtrs.length)
    (k := survPtrs.length) (m := e0Len - survPtrs.length) rfl
  rw [show survPtrs.length + (e0Len - survPtrs.length) = e0Len by wr_omega]
  sep_apply Assn.list_le_block (a := p5) hvf'_l
  sep_apply l71_block_add_eq (a := p5) (b := p5 + survFin.length)
    (k := survFin.length) (m := e0Len - survFin.length) (by rw [← hvfL])
  rw [show survFin.length + (e0Len - survFin.length) = e0Len by wr_omega]
  sep_apply (l71_s1_head_split h n e0Len).symm
  sep_apply hhead4.symm
  have hmerge_tail :
      Assn.block h spHead * Assn.block (h + spHead) spTB * Assn.block (h + spHead + spTB) spMQ *
      Assn.block (h + spHead + spTB + spMQ) (spMQ + spSh) =
      Assn.block h sp := by
    rw [l71_block_add_eq (by wr_omega), l71_block_add_eq (by wr_omega), l71_block_add_eq (by wr_omega)]
    congr 1; wr_omega
  sep_apply hmerge_tail
  rw [show h + spHead + spTB + spMQ + (spMQ + spSh) = h + sp by wr_omega]
  rw [show eOutPtr + 1 + A'.length + (1 + 5 * M'.F) + 1 + (vortices'.flatMap Vortex.encode).length =
      eOutPtr + E'.encode.length by wr_omega]
  rw [show outCap - (vortices'.flatMap Vortex.encode).length = n + e0Len - E'.encode.length by
    dsimp [outCap]; wr_omega]
  -- Apply `lemma71Algo_correct`!
  have hF_edges_iff : ∀ u v, (addClique (s.J.torso (s.K₀ ∪ s.D.toFinset)) s.X.toFinset).Adj u v ↔
      F_graph.adj.Adj u v := fun u v => by
    rw [hFadj u v]
    constructor
    · rintro ⟨e, he, hJ'⟩
      have hne : e.1 ≠ e.2 := hFll e he
      refine ⟨?_, e, he, hJ'⟩
      rcases hJ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne
      · exact hne.symm
    · rintro ⟨_, e, he, hJ'⟩; exact ⟨e, he, hJ'⟩
  have hF_eq : F_graph.adj = addClique (s.J.torso (s.K₀ ∪ s.D.toFinset)) s.X.toFinset := by
    ext u v; exact (hF_edges_iff u v).symm
  have hcomp' : MapCompressed
      ⟨baseMapRestrict s.E₀.map A'.toFinset (addClique (s.J.torso (s.K₀ ∪ s.D.toFinset)) s.X.toFinset),
        survFin.length, faces0, ωs, vFaces⟩ M' vFaces' := by
    rw [← hF_eq]; exact hcomp
  have hvort_spec' : ∀ k : Fin survFin.length,
      SurvivingVortexSpec s.E₀.vortices[survFin[k]] markZ (s.A.toFinset ∪ s.D.toFinset)
        (addClique (s.J.torso (s.K₀ ∪ s.D.toFinset)) s.X.toFinset) (vFaces'.getD k.1 0)
        (vortices'[k.1]'(hvort_len.symm ▸ k.2)) := by
    intro k; rw [← hF_eq]; exact hvort_spec k (hvort_len.symm ▸ k.2)
  have hcorrect := lemma71Algo_correct (J := s.J) (A := s.A.toFinset) (K₀ := s.K₀)
    (D := s.D.toFinset) (X := s.X.toFinset) (b := s.b) (w := s.wBag) (σ := s.σ)
    (L := s.L) (E₀ := s.E₀) (markZ := markZ) (edges := F_graph.edges)
    (A' := A') (M' := M') (vFaces' := vFaces') (vortices' := vortices')
    hAK₀ hK₀V hDV hsub hAE hapex hvort hb_le hgenus hbag hXD hmZl hmZiff
    hFadj hA'nd hA'fin hvort_len (by rw [hvf'_l, hvort_len])
    ⟨faces0, vFaces, fun k => rfl, hcomp'⟩
    hvort_spec' hvort_esum
  have hE'_isAE := hcorrect.1
  have hE'_eu := hcorrect.2.1
  have hE'_ori := hcorrect.2.2.1
  have hE'_ap := hcorrect.2.2.2.1
  have hE'_vl := hcorrect.2.2.2.2.1
  have hE'_bg := hcorrect.2.2.2.2.2.1
  have hE'_lin := hcorrect.2.2.2.2.2.2
  have hE'_lin' : E'.encode.length ≤
      lemma71LinFactor (s.A.toFinset ∪ s.D.toFinset).card s.b s.wBag s.σ *
        ((s.K₀ ∪ s.D.toFinset).card + F_graph.m + 1) := hE'_lin
  sep_run
  -- Credit bound!
  have hsz_n : n ≤ s.J.size := Nat.le_add_right ..
  have hsz_m : m ≤ s.J.size := Nat.le_add_left ..
  have hmul : s.J.size + 1 ≤ (s.degBound + 1) * (s.J.size + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hdeg_m : s.degBound * m ≤ s.degBound * (s.J.size + 1) :=
    Nat.mul_le_mul_left _ (by wr_omega)
  have hmul_exp : (s.degBound + 1) * (s.J.size + 1) =
      s.degBound * (s.J.size + 1) + (s.J.size + 1) := by ring
  have hFm_le : F_graph.m ≤ 2 * ((s.degBound + 1) * (s.J.size + 1)) + s.X.length * s.X.length := by
    have h2m : s.degBound * (s.J.m + s.J.m) = 2 * (s.degBound * s.J.m) := by ring
    change F_graph.m ≤ mCap at hFm_cap
    change s.degBound * s.J.m ≤ s.degBound * (s.J.size + 1) at hdeg_m
    change s.J.m ≤ s.J.size at hsz_m
    wr_omega
  have hcs : lemma71CostShape s =
      (s.degBound + 1) * (s.J.size + 1) + s.X.length * s.X.length +
        e0Len + s.A.length + s.D.length + 1 := rfl
  have hK2 : K2 * (n + F_graph.m + e0Len + survFin.length + 1) ≤ 3 * K2 * lemma71CostShape s := by
    rw [show 3 * K2 * lemma71CostShape s = K2 * (3 * lemma71CostShape s) by ring]
    exact Nat.mul_le_mul_left K2 (by rw [hcs]; wr_omega)
  have hK3 : K3 * (F_graph.n + F_graph.m + e0Len + 1) ≤ 3 * K3 * lemma71CostShape s := by
    rw [show 3 * K3 * lemma71CostShape s = K3 * (3 * lemma71CostShape s) by ring]
    exact Nat.mul_le_mul_left K3 (by rw [hcs, hFn]; wr_omega)
  have hK1 : K1 * ((s.degBound + 1) * (s.J.size + 1) + s.X.length * s.X.length +
      s.E₀.encode.length + s.A.length + s.D.length + 1) = K1 * lemma71CostShape s := rfl
  have hdist : (K1 + 3 * K2 + 3 * K3 + 500) * lemma71CostShape s =
      K1 * lemma71CostShape s + 3 * K2 * lemma71CostShape s +
      3 * K3 * lemma71CostShape s + 500 * lemma71CostShape s := by ring
  have hM'_F_e0 : M'.F ≤ e0Len := by wr_omega
  have hK3' : K3 * (F_graph.n + F_graph.m + s.E₀.encode.length + 1) ≤ 3 * K3 * lemma71CostShape s := hK3
  rw [hdist, hK1]
  wr_omega

/-! ## Linkable module `lemma71Mod` -/

/-- Linkable Word-RAM module for **Lemma 7.1** (depends on `torsoBuildMod`, `mapCompressMod`,
`orderedBagsMod`, `wramGraphMod`, `arrayMod`). -/
def lemma71Mod : Module String :=
  ⟨[("l71AppendUnseen", fun _ => l71AppendUnseen),
    ("l71CountSurv", fun _ => l71CountSurv),
    ("l71SkipVortex", fun _ => l71SkipVortex),
    ("l71ScanVortices", fun idx => l71ScanVortices (idx "l71SkipVortex") (idx "l71CountSurv")
      (idx "l71AppendUnseen")),
    ("l71BuildBaseQuery", fun _ => l71BuildBaseQuery),
    ("l71BuildRestMap", fun idx => l71BuildRestMap (idx "copy")),
    ("l71CollectOneVortEdges", fun _ => l71CollectOneVortEdges),
    ("l71CollectVortEdges", fun idx => l71CollectVortEdges (idx "l71SkipVortex")
      (idx "l71CollectOneVortEdges")),
    ("l71CopyMarkedSlice", fun _ => l71CopyMarkedSlice),
    ("l71CopyMarkedEdges", fun idx => l71CopyMarkedEdges (idx "l71CopyMarkedSlice")),
    ("l71EmitSites", fun _ => l71EmitSites),
    ("l71EmitDedupVerts", fun _ => l71EmitDedupVerts),
    ("l71EmitKeptEdges", fun _ => l71EmitKeptEdges),
    ("l71EmitOneOldBag", fun _ => l71EmitOneOldBag),
    ("l71EmitMergedBagRange", fun idx => l71EmitMergedBagRange (idx "l71EmitOneOldBag")),
    ("l71EmitMergedBags", fun idx => l71EmitMergedBags (idx "l71EmitMergedBagRange")),
    ("l71EmitOneVortex", fun idx => l71EmitOneVortex (idx "l71SkipVortex") (idx "l71EmitSites")
      (idx "l71EmitDedupVerts") (idx "l71EmitKeptEdges") (idx "l71EmitMergedBags")),
    ("l71EmitAllVortices", fun idx => l71EmitAllVortices (idx "l71EmitOneVortex")),
    ("l71Stage1Apex", fun idx => l71Stage1Apex (idx "copy") (idx "fill") (idx "ordMarkList")
      (idx "buildTorsoEdges") (idx "l71AppendUnseen") (idx "l71ScanVortices")),
    ("l71Stage2Map", fun idx => l71Stage2Map (idx "l71BuildBaseQuery") (idx "markQueryEdgesInF")
      (idx "l71BuildRestMap") (idx "mapCompress")),
    ("l71Stage3Vortices", fun idx => l71Stage3Vortices (idx "l71CollectVortEdges")
      (idx "markQueryEdgesInF") (idx "l71CopyMarkedEdges") (idx "incBuild") (idx "simpleShadow")
      (idx "fill") (idx "ordMarkList") (idx "l71EmitAllVortices")),
    ("lemma71Main", fun idx => lemma71Main (idx "l71Stage1Apex") (idx "l71Stage2Map")
      (idx "l71Stage3Vortices") (idx "copy"))]⟩

theorem lemma71Mod_noRand : lemma71Mod.NoRand := by
  unfold lemma71Mod
  wram_no_rand

end MinorDecomp
