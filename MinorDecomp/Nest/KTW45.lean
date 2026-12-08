module

public import MinorDecomp.Nest.KTW44
public import MinorDecomp.Nest.CrookedExchange
import MinorDecomp.Nest.ResidualMenger
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# `[KTW, Lemma 4.5]`: Redirecting a crooked transaction onto orthogonal radial paths

This file formalizes and proves **`[KTW, Lemma 4.5]`** of Kawarabayashi, Thomas, and Wollan,
*Quickly Excluding a Non-Planar Graph* (`arXiv:2010.12397v2`, pp. 22–23), as used in Lemma 10.4 of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of
November 27, 2026):

> Let `(G, Ω)` be a society with a cylindrical rendition `R`, a nest `C_1, …, C_s` with
> `s ≥ 2r + 7` (`r ≥ 1`), and `2r + 6` pairwise vertex-disjoint orthogonal radial paths
`P_1, …, P_{2r+6}`.
> If `(G, Ω)` has a proper crooked transaction of order at least `r`, then it has a proper crooked
> transaction `Q` of order `t` with `r ≤ t ≤ r'` (where `r' = 2` for `r ≤ 2` and `r' = max{4, r}`
> for `r ≥ 3`) whose endpoints lie on `2t` of the radial paths and which is coterminal with those
`2t`
> radial paths on `O_{2r+7}` (0-indexed `2r + 6`).

## The choice of `r'`
We set `r' = if r ≤ 2 then 2 else max 4 r`. This is `max{4, r}` (`[KTW]`, p. 22) for all `r ≥ 3`,
and it gives `2t + 2 ≤ 2r + 6` for every `r ≥ 1` and `r ≤ t ≤ r'`, which the Menger separator
bound needs, since only `2r + 6` radial paths are available. The value `2` suffices for `r ≤ 2`,
since `crooked_exists_cross` yields a crooked transaction of order `2` whenever any crooked
transaction exists, and `ktw_lemma_3_5` never triggers its order-increasing case when `t = 2 < 3`.
-/

namespace MinorDecomp

/-! ## 1. Path conversion between `G` and `G.edgeSubgraph E_set` -/

private theorem path_first_eq_getElem0 {P : Path} (hpos : 0 < P.verts.length) :
    P.verts[0]'hpos = P.first := by
  unfold Path.first
  rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]; rfl

private theorem path_last_eq_getElem {P : Path} (hpos : 0 < P.verts.length) :
    P.verts[P.verts.length - 1]'(by omega) = P.last := by
  unfold Path.last
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by omega : P.verts.length - 1 < P.verts.length)]; rfl

private theorem path_first_mem {P : Path} (hne : P.verts ≠ []) : P.first ∈ P.verts :=
  path_first_eq_getElem0 (List.length_pos_of_ne_nil hne) ▸ List.getElem_mem _

private theorem path_last_mem {P : Path} (hne : P.verts ≠ []) : P.last ∈ P.verts :=
  path_last_eq_getElem (List.length_pos_of_ne_nil hne) ▸ List.getElem_mem _

private theorem path_ext {P₁ P₂ : Path} (hv : P₁.verts = P₂.verts) (he : P₁.edges = P₂.edges) :
    P₁ = P₂ := by
  cases P₁; cases P₂; cases hv; cases he; rfl

private theorem path_to_edgeSubgraph {G : Graph} {E_set : Finset (Fin G.m)}
    {P : Path} (hP : P.IsPathIn G {v | v < G.n} {e | ∃ h : e < G.m, ⟨e, h⟩ ∈ E_set}) :
    ∃ P_H : Path,
      P_H.IsPathIn (G.edgeSubgraph E_set)
        {v | v < (G.edgeSubgraph E_set).n} {e | e < (G.edgeSubgraph E_set).m} ∧
      P_H.verts = P.verts ∧ P_H.first = P.first ∧ P_H.last = P.last := by
  classical
  let H := G.edgeSubgraph E_set
  have hHm : H.m = E_set.toList.length := by simp [H, Graph.edgeSubgraph, Graph.m]
  let es : List ℕ := List.ofFn fun i : Fin P.edges.length =>
    let he := (hP.2.2.2.2 i).2.1
    E_set.toList.idxOf ⟨P.edges[i], he.1⟩
  refine ⟨⟨P.verts, es⟩, ⟨hP.1, hP.2.1, ?_, hP.2.2.2.1, ?_⟩, rfl, rfl, rfl⟩
  · simp only [es, List.length_ofFn]; exact hP.2.2.1
  · intro ⟨i, hi⟩
    have hi' : i < P.edges.length := by simpa [es] using hi
    have he := (hP.2.2.2.2 ⟨i, hi'⟩).2.1
    have hidx_lt : E_set.toList.idxOf ⟨P.edges[i]'hi', he.1⟩ < E_set.toList.length :=
      List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr he.2)
    have hget_es : es[i]'hi = E_set.toList.idxOf ⟨P.edges[i]'hi', he.1⟩ := by
      simp [es]
    have hlt : es[i]'hi < H.m := by rw [hget_es, hHm]; exact hidx_lt
    refine ⟨hlt, hlt, ?_⟩
    have hedge_eq : H.edge ⟨es[i]'hi, hlt⟩ = G.edge ⟨P.edges[i]'hi', he.1⟩ := by
      simp only [H, Graph.edge, Graph.edgeSubgraph, List.getElem_map]
      congr 1
      have h1 : E_set.toList[es[i]'hi]'(by rwa [← hHm]) =
          E_set.toList[E_set.toList.idxOf ⟨P.edges[i]'hi', he.1⟩]'hidx_lt := by congr 1
      exact congrArg Fin.val (h1.trans (List.getElem_idxOf hidx_lt))
    simp only [Fin.getElem_fin]
    rw [hedge_eq]
    exact (hP.2.2.2.2 ⟨i, hi'⟩).2.2

private theorem path_of_edgeSubgraph {G : Graph} {E_set : Finset (Fin G.m)}
    {P_H : Path} (hP : P_H.IsPathIn (G.edgeSubgraph E_set)
      {v | v < (G.edgeSubgraph E_set).n} {e | e < (G.edgeSubgraph E_set).m}) :
    ∃ P : Path,
      P.IsPathIn G {v | v < G.n} {e | ∃ h : e < G.m, ⟨e, h⟩ ∈ E_set} ∧
      P.verts = P_H.verts ∧ P.first = P_H.first ∧ P.last = P_H.last := by
  let H := G.edgeSubgraph E_set
  have hHm : H.m = E_set.toList.length := by simp [H, Graph.edgeSubgraph, Graph.m]
  let es : List ℕ := List.ofFn fun i : Fin P_H.edges.length =>
    (E_set.toList[P_H.edges[i]]'(by rw [← hHm]; exact (hP.2.2.2.2 i).1)).1
  refine ⟨⟨P_H.verts, es⟩, ⟨hP.1, hP.2.1, ?_, hP.2.2.2.1, ?_⟩, rfl, rfl, rfl⟩
  · simp only [es, List.length_ofFn]; exact hP.2.2.1
  · intro ⟨i, hi⟩
    have hi' : i < P_H.edges.length := by simpa [es] using hi
    have hlt_H : P_H.edges[i]'hi' < H.m := (hP.2.2.2.2 ⟨i, hi'⟩).1
    have hlt_L : P_H.edges[i]'hi' < E_set.toList.length := by rwa [← hHm]
    let fin_e := E_set.toList[P_H.edges[i]'hi']'hlt_L
    have hget_es : es[i]'hi = fin_e.1 := by simp [es, fin_e]
    have hlt_G : es[i]'hi < G.m := hget_es ▸ fin_e.2
    have hmem_E : ⟨es[i]'hi, hlt_G⟩ ∈ E_set := by
      have : (⟨es[i]'hi, hlt_G⟩ : Fin G.m) = fin_e := Fin.ext hget_es
      rw [this]; exact Finset.mem_toList.mp (List.getElem_mem hlt_L)
    refine ⟨hlt_G, ⟨hlt_G, hmem_E⟩, ?_⟩
    have hedge_eq : G.edge ⟨es[i]'hi, hlt_G⟩ = H.edge ⟨P_H.edges[i]'hi', hlt_H⟩ := by
      simp only [H, Graph.edge, Graph.edgeSubgraph, List.getElem_map, es, List.getElem_ofFn]; rfl
    simp only [Fin.getElem_fin]
    rw [hedge_eq]
    exact (hP.2.2.2.2 ⟨i, hi'⟩).2.2

/-! ## 2. Unhooked interiors, hooks, and restricting measure -/

private noncomputable def outEdgeIdxSet (G : Graph) (E_set : Finset (Fin G.m)) (P : Path) :
    Finset ℕ := by
  classical
  exact (Finset.range P.edges.length).filter fun i =>
    ∃ hi : i < P.edges.length, ∀ h : P.edges[i]'hi < G.m, ⟨P.edges[i]'hi, h⟩ ∉ E_set

private theorem mem_outEdgeIdxSet_iff {G : Graph} {E_set : Finset (Fin G.m)} {P : Path} {i : ℕ} :
    i ∈ outEdgeIdxSet G E_set P ↔
      ∃ hi : i < P.edges.length, ∀ h : P.edges[i]'hi < G.m, ⟨P.edges[i]'hi, h⟩ ∉ E_set := by
  classical
  simp only [outEdgeIdxSet, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨hi, _⟩; exact hi

private theorem outEdgeIdxSet_nonempty_of_exists {G : Graph} {E_set : Finset (Fin G.m)} {P : Path}
    {e : ℕ} (he : e ∈ P.edges) (hnot : ∀ h : e < G.m, ⟨e, h⟩ ∉ E_set) :
    (outEdgeIdxSet G E_set P).Nonempty := by
  rcases List.mem_iff_getElem.mp he with ⟨i, hi, rfl⟩
  exact ⟨i, mem_outEdgeIdxSet_iff.mpr ⟨hi, hnot⟩⟩

private noncomputable def unhookLo (G : Graph) (E_set : Finset (Fin G.m)) (P : Path)
    (hne : (outEdgeIdxSet G E_set P).Nonempty) : ℕ :=
  (outEdgeIdxSet G E_set P).min' hne

private noncomputable def unhookHi (G : Graph) (E_set : Finset (Fin G.m)) (P : Path)
    (hne : (outEdgeIdxSet G E_set P).Nonempty) : ℕ :=
  (outEdgeIdxSet G E_set P).max' hne

private theorem unhookLo_le_hi {G : Graph} {E_set : Finset (Fin G.m)} {P : Path}
    (hne : (outEdgeIdxSet G E_set P).Nonempty) :
    unhookLo G E_set P hne ≤ unhookHi G E_set P hne :=
  Finset.min'_le _ _ (Finset.max'_mem _ hne)

private theorem unhookHi_lt_edges {G : Graph} {E_set : Finset (Fin G.m)} {P : Path}
    (hne : (outEdgeIdxSet G E_set P).Nonempty) :
    unhookHi G E_set P hne < P.edges.length :=
  (mem_outEdgeIdxSet_iff.mp (Finset.max'_mem _ hne)).1

private theorem unhookLo_lt_edges {G : Graph} {E_set : Finset (Fin G.m)} {P : Path}
    (hne : (outEdgeIdxSet G E_set P).Nonempty) :
    unhookLo G E_set P hne < P.edges.length :=
  lt_of_le_of_lt (unhookLo_le_hi hne) (unhookHi_lt_edges hne)

private theorem edge_in_E_of_lt_unhookLo {G : Graph} {E_set : Finset (Fin G.m)} {P : Path}
    (hP : P.IsPathIn G {v | v < G.n} {e | e < G.m})
    (hne : (outEdgeIdxSet G E_set P).Nonempty)
    {m : ℕ} (hm : m < unhookLo G E_set P hne) :
    ∃ h : P.edges[m]'(lt_trans hm (unhookLo_lt_edges hne)) < G.m,
      ⟨P.edges[m]'(lt_trans hm (unhookLo_lt_edges hne)), h⟩ ∈ E_set := by
  have hm_lt : m < P.edges.length := lt_trans hm (unhookLo_lt_edges hne)
  have hlt_G : P.edges[m]'hm_lt < G.m := (hP.2.2.2.2 ⟨m, hm_lt⟩).1
  refine ⟨hlt_G, ?_⟩
  by_contra hnot
  have hmem : m ∈ outEdgeIdxSet G E_set P :=
    mem_outEdgeIdxSet_iff.mpr ⟨hm_lt, fun _ => hnot⟩
  have hle : unhookLo G E_set P hne ≤ m := Finset.min'_le _ _ hmem
  omega

private theorem edge_in_E_of_gt_unhookHi {G : Graph} {E_set : Finset (Fin G.m)} {P : Path}
    (hP : P.IsPathIn G {v | v < G.n} {e | e < G.m})
    (hne : (outEdgeIdxSet G E_set P).Nonempty)
    {m : ℕ} (hm : unhookHi G E_set P hne < m) (hml : m < P.edges.length) :
    ∃ h : P.edges[m]'hml < G.m, ⟨P.edges[m]'hml, h⟩ ∈ E_set := by
  have hlt_G : P.edges[m]'hml < G.m := (hP.2.2.2.2 ⟨m, hml⟩).1
  refine ⟨hlt_G, ?_⟩
  by_contra hnot
  have hmem : m ∈ outEdgeIdxSet G E_set P :=
    mem_outEdgeIdxSet_iff.mpr ⟨hml, fun _ => hnot⟩
  have hle : m ≤ unhookHi G E_set P hne := Finset.le_max' _ _ hmem
  omega

/-- The unhooked core of `P`: the subpath from the first edge outside `E_set` through the last
edge outside `E_set`. -/
private noncomputable def unhookedCore (G : Graph) (E_set : Finset (Fin G.m)) (P : Path) : Path := by
  classical
  exact if hne : (outEdgeIdxSet G E_set P).Nonempty then
    P.subpath (unhookLo G E_set P hne) (unhookHi G E_set P hne + 1)
  else P

/-- The first hook of `P` (from `P.first` to `P.verts[unhookLo]`) or last hook (from `P.last`
to `P.verts[unhookHi + 1]`). -/
private noncomputable def pathHook (G : Graph) (E_set : Finset (Fin G.m)) (P : Path)
    (isFirst : Bool) : Path := by
  classical
  exact if hne : (outEdgeIdxSet G E_set P).Nonempty then
    if isFirst then P.subpath 0 (unhookLo G E_set P hne)
    else (P.subpath (unhookHi G E_set P hne + 1) (P.verts.length - 1)).reverse
  else P

/-- The edge set of `unhookedCore` (empty if all edges of `P` lie in `E_set`). -/
private noncomputable def pathUnhookedEdges (G : Graph) (E_set : Finset (Fin G.m)) (P : Path) :
    Finset ℕ := by
  classical
  exact if hne : (outEdgeIdxSet G E_set P).Nonempty then
    (P.subpath (unhookLo G E_set P hne) (unhookHi G E_set P hne + 1)).edges.toFinset
  else ∅

/-- Total set of edges in the unhooked cores of all paths of a transaction `Q`. -/
private noncomputable def transUnhookedEdges (G : Graph) (E_set : Finset (Fin G.m))
    (Q : Transaction) : Finset ℕ :=
  Q.paths.foldr (fun P acc => pathUnhookedEdges G E_set P ∪ acc) ∅

private theorem mem_transUnhookedEdges_iff {G : Graph} {E_set : Finset (Fin G.m)}
    {Q : Transaction} {e : ℕ} :
    e ∈ transUnhookedEdges G E_set Q ↔ ∃ P ∈ Q.paths, e ∈ pathUnhookedEdges G E_set P := by
  unfold transUnhookedEdges
  induction Q.paths with
  | nil => simp
  | cons P Ps ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]

private theorem mem_pathUnhookedEdges_of_nonempty {G : Graph} {E_set : Finset (Fin G.m)} {P : Path}
    (hne : (outEdgeIdxSet G E_set P).Nonempty) {e : ℕ} :
    e ∈ pathUnhookedEdges G E_set P ↔
      ∃ (m : ℕ) (hm : m < P.edges.length),
        unhookLo G E_set P hne ≤ m ∧ m ≤ unhookHi G E_set P hne ∧ P.edges[m]'hm = e := by
  classical
  simp only [pathUnhookedEdges, dif_pos hne, List.mem_toFinset]
  have hlo_le : unhookLo G E_set P hne ≤ unhookHi G E_set P hne + 1 := by
    have := unhookLo_le_hi hne; omega
  have hhi_le : unhookHi G E_set P hne + 1 ≤ P.edges.length := by
    have := unhookHi_lt_edges hne; omega
  rw [Path.mem_subpath_edges_iff hlo_le hhi_le]
  constructor
  · rintro ⟨m, h1, h2, hm, rfl⟩; exact ⟨m, hm, h1, by omega, rfl⟩
  · rintro ⟨m, hm, h1, h2, rfl⟩; exact ⟨m, h1, by omega, hm, rfl⟩

private theorem pathUnhookedEdges_subset_edges {G : Graph} {E_set : Finset (Fin G.m)} {P : Path}
    {e : ℕ} (he : e ∈ pathUnhookedEdges G E_set P) : e ∈ P.edges := by
  classical
  by_cases hne : (outEdgeIdxSet G E_set P).Nonempty
  · rcases (mem_pathUnhookedEdges_of_nonempty hne).mp he with ⟨m, hm, _, _, rfl⟩
    exact List.getElem_mem hm
  · simp [pathUnhookedEdges, dif_neg hne] at he

private theorem pathHook_isPathIn_E {G : Graph} {E_set : Finset (Fin G.m)} {P : Path}
    (hP : P.IsPathIn G {v | v < G.n} {e | e < G.m})
    (hne : (outEdgeIdxSet G E_set P).Nonempty) (isFirst : Bool) :
    (pathHook G E_set P isFirst).IsPathIn G {v | v < G.n} {e | ∃ h : e < G.m, ⟨e, h⟩ ∈ E_set} := by
  classical
  have hEL := hP.2.2.1
  have hlo_lt := unhookLo_lt_edges hne
  have hhi_lt := unhookHi_lt_edges hne
  simp only [pathHook, dif_pos hne]
  cases isFirst
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hsub := Path.subpath_isPathIn hP (show unhookHi G E_set P hne + 1 ≤ P.verts.length - 1 by omega)
      (by omega)
    have hrev := Path.reverse_isPathIn hsub
    refine ⟨hrev.1, hrev.2.1, hrev.2.2.1, hrev.2.2.2.1, fun i => ?_⟩
    have hi_e := hrev.2.2.2.2 i
    refine ⟨hi_e.1, ?_, hi_e.2.2⟩
    have hmem_s : (P.subpath (unhookHi G E_set P hne + 1) (P.verts.length - 1)).reverse.edges[i] ∈
        (P.subpath (unhookHi G E_set P hne + 1) (P.verts.length - 1)).edges :=
      List.mem_reverse.mp (List.getElem_mem i.2)
    rcases (Path.mem_subpath_edges_iff (by omega) (by omega) _).mp hmem_s with ⟨m, hm1, _, hml, heq⟩
    have hE := edge_in_E_of_gt_unhookHi hP hne (by omega : unhookHi G E_set P hne < m) hml
    rw [← heq]; exact hE
  · simp only [↓reduceIte]
    have hsub := Path.subpath_isPathIn hP (Nat.zero_le (unhookLo G E_set P hne)) (by omega)
    refine ⟨hsub.1, hsub.2.1, hsub.2.2.1, hsub.2.2.2.1, fun i => ?_⟩
    have hi_e := hsub.2.2.2.2 i
    refine ⟨hi_e.1, ?_, hi_e.2.2⟩
    rcases (Path.mem_subpath_edges_iff (Nat.zero_le _) (by omega) _).mp (List.getElem_mem i.2) with
      ⟨m, _, hm2, hml, heq⟩
    have hE := edge_in_E_of_lt_unhookLo hP hne hm2
    simp only [Fin.getElem_fin]
    rw [← heq]; exact hE

/-- Replacing a first-hook suffix (`q ≤ unhookLo P`) by a path `R` with all edges in `E_set`
preserves `unhookedCore`, `pathUnhookedEdges`, and the last hook, while updating the first hook to
`R.append ((firstHook P).subpath q end)`. -/
private theorem unhookedCore_switch_first {G : Graph} {E_set : Finset (Fin G.m)}
    {P R : Path} (hP : P.IsPathIn G {v | v < G.n} {e | e < G.m})
    (hR : R.IsPathIn G {v | v < G.n} {e | ∃ h : e < G.m, ⟨e, h⟩ ∈ E_set})
    (hne : (outEdgeIdxSet G E_set P).Nonempty)
    {q : ℕ} (hq : q ≤ unhookLo G E_set P hne)
    (hjoin : R.last = P.verts[q]'(by have := hP.2.2.1; have := unhookLo_lt_edges hne; omega)) :
    let P' := R.append (P.subpath q (P.verts.length - 1))
    (outEdgeIdxSet G E_set P').Nonempty ∧
    unhookedCore G E_set P' = unhookedCore G E_set P ∧
    pathUnhookedEdges G E_set P' = pathUnhookedEdges G E_set P ∧
    (pathHook G E_set P' true).verts =
      (R.append ((pathHook G E_set P true).subpath q (unhookLo G E_set P hne))).verts ∧
    (pathHook G E_set P' false).verts = (pathHook G E_set P false).verts := by
  classical
  intro P'
  have hEL := hP.2.2.1
  have hR_EL := hR.2.2.1
  have hhi_lt := unhookHi_lt_edges hne
  have hlo_le := unhookLo_le_hi hne
  have hsub_elen : (P.subpath q (P.verts.length - 1)).edges.length = P.edges.length - q := by
    rw [Path.subpath_edges_length]; omega
  have hsub_vlen : (P.subpath q (P.verts.length - 1)).verts.length = P.verts.length - q := by
    rw [Path.subpath_verts_length]; omega
  have hP'_elen : P'.edges.length = R.edges.length + (P.edges.length - q) := by
    simp [P', Path.append, hsub_elen]
  have hP'_vlen : P'.verts.length = R.edges.length + (P.verts.length - q) := by
    simp only [P', Path.append, List.length_append, List.length_tail, hsub_vlen]; omega
  have hP'_edge_left : ∀ i (hi : i < R.edges.length),
      P'.edges[i]'(by omega) = R.edges[i]'hi := fun i hi => by
    simp only [P', Path.append, List.getElem_append_left hi]
  have hP'_edge_right : ∀ d (hd : d < P.edges.length - q),
      P'.edges[R.edges.length + d]'(by omega) = P.edges[q + d]'(by omega) := fun d hd => by
    simp only [P', Path.append, List.getElem_append_right (Nat.le_add_right R.edges.length d),
      Nat.add_sub_cancel_left]
    exact Path.subpath_edges_getElem (by omega) (by omega)
  have hP'_vert_left : ∀ i (hi : i < R.verts.length),
      P'.verts[i]'(by omega) = R.verts[i]'hi := fun i hi => by
    simp only [P', Path.append, List.getElem_append_left hi]
  have hP'_vert_right : ∀ d (hd : d < P.verts.length - q),
      P'.verts[R.edges.length + d]'(by omega) = P.verts[q + d]'(by omega) := by
    intro d hd
    cases d with
    | zero =>
      simp only [Nat.add_zero]
      rw [hP'_vert_left R.edges.length (by omega)]
      have h1 : R.verts[R.edges.length]'(by omega) = R.verts[R.verts.length - 1]'(by omega) := by
        congr 1; omega
      rw [h1, path_last_eq_getElem (List.length_pos_of_ne_nil hR.1), hjoin]
    | succ d' =>
      simp only [P', Path.append,
        List.getElem_append_right (by omega : R.verts.length ≤ R.edges.length + (d' + 1)),
        List.getElem_tail]
      have h1 : R.edges.length + (d' + 1) - R.verts.length + 1 = d' + 1 := by omega
      have h2 := Path.subpath_verts_getElem (P := P) (lo := q) (hi := P.verts.length - 1)
        (d := d' + 1) (by omega) (by omega)
      simpa only [h1] using h2
  have hR_in_E : ∀ i (hi : i < R.edges.length), ∃ h : R.edges[i]'hi < G.m, ⟨R.edges[i]'hi, h⟩ ∈ E_set :=
    fun i hi => (hR.2.2.2.2 ⟨i, hi⟩).2.1
  have hout_iff : ∀ idx, idx ∈ outEdgeIdxSet G E_set P' ↔
      ∃ m ∈ outEdgeIdxSet G E_set P, idx = R.edges.length + (m - q) := by
    intro idx; constructor
    · intro hidx
      rcases mem_outEdgeIdxSet_iff.mp hidx with ⟨hi, hnot⟩
      by_cases hlt : idx < R.edges.length
      · rw [hP'_edge_left idx hlt] at hnot
        obtain ⟨hG, hE⟩ := hR_in_E idx hlt
        exact (hnot hG hE).elim
      · let d := idx - R.edges.length
        have hd : d < P.edges.length - q := by omega
        have hidx_eq : idx = R.edges.length + d := by omega
        have heq : P'.edges[idx]'hi = P.edges[q + d]'(by omega) := by
          have := hP'_edge_right d hd
          simpa only [← hidx_eq] using this
        rw [heq] at hnot
        refine ⟨q + d, mem_outEdgeIdxSet_iff.mpr ⟨by omega, hnot⟩, by omega⟩
    · rintro ⟨m, hm, rfl⟩
      rcases mem_outEdgeIdxSet_iff.mp hm with ⟨hm_lt, hnot⟩
      have hm_ge : q ≤ m := le_trans hq (Finset.min'_le _ _ hm)
      have hd : m - q < P.edges.length - q := by omega
      refine mem_outEdgeIdxSet_iff.mpr ⟨by omega, ?_⟩
      rw [hP'_edge_right (m - q) hd]
      have hmq : q + (m - q) = m := by omega
      simpa only [hmq] using hnot
  have hne' : (outEdgeIdxSet G E_set P').Nonempty :=
    ⟨R.edges.length + (unhookLo G E_set P hne - q),
      (hout_iff _).mpr ⟨unhookLo G E_set P hne, Finset.min'_mem _ hne, rfl⟩⟩
  have hlo' : unhookLo G E_set P' hne' = R.edges.length + (unhookLo G E_set P hne - q) := by
    apply le_antisymm
    · exact Finset.min'_le _ _ ((hout_iff _).mpr ⟨unhookLo G E_set P hne, Finset.min'_mem _ hne, rfl⟩)
    · rcases (hout_iff _).mp (Finset.min'_mem _ hne') with ⟨m, hm, heq⟩
      have hle : unhookLo G E_set P hne ≤ m := Finset.min'_le _ _ hm
      change R.edges.length + (unhookLo G E_set P hne - q) ≤ (outEdgeIdxSet G E_set P').min' hne'
      omega
  have hhi' : unhookHi G E_set P' hne' = R.edges.length + (unhookHi G E_set P hne - q) := by
    apply le_antisymm
    · rcases (hout_iff _).mp (Finset.max'_mem _ hne') with ⟨m, hm, heq⟩
      have hle : m ≤ unhookHi G E_set P hne := Finset.le_max' _ _ hm
      change (outEdgeIdxSet G E_set P').max' hne' ≤ R.edges.length + (unhookHi G E_set P hne - q)
      omega
    · exact Finset.le_max' _ _ ((hout_iff _).mpr ⟨unhookHi G E_set P hne, Finset.max'_mem _ hne, rfl⟩)
  have hcore : unhookedCore G E_set P' = unhookedCore G E_set P := by
    simp only [unhookedCore, dif_pos hne', dif_pos hne, hlo', hhi']
    apply path_ext
    · apply List.ext_getElem
      · rw [Path.subpath_verts_length, Path.subpath_verts_length]; omega
      · intro d hd1 hd2
        rw [Path.subpath_verts_length] at hd1 hd2
        rw [Path.subpath_verts_getElem hd1 (by omega), Path.subpath_verts_getElem hd2 (by omega)]
        have h1 : R.edges.length + (unhookLo G E_set P hne - q) + d =
            R.edges.length + (unhookLo G E_set P hne - q + d) := by omega
        have h2 : q + (unhookLo G E_set P hne - q + d) = unhookLo G E_set P hne + d := by omega
        simpa only [h1, h2] using hP'_vert_right (unhookLo G E_set P hne - q + d) (by omega)
    · apply List.ext_getElem
      · rw [Path.subpath_edges_length, Path.subpath_edges_length]; omega
      · intro d hd1 hd2
        rw [Path.subpath_edges_length] at hd1 hd2
        rw [Path.subpath_edges_getElem hd1 (by omega), Path.subpath_edges_getElem hd2 (by omega)]
        have h1 : R.edges.length + (unhookLo G E_set P hne - q) + d =
            R.edges.length + (unhookLo G E_set P hne - q + d) := by omega
        have h2 : q + (unhookLo G E_set P hne - q + d) = unhookLo G E_set P hne + d := by omega
        simpa only [h1, h2] using hP'_edge_right (unhookLo G E_set P hne - q + d) (by omega)
  have hedges : pathUnhookedEdges G E_set P' = pathUnhookedEdges G E_set P := by
    simp only [pathUnhookedEdges, dif_pos hne', dif_pos hne]
    have hc := congrArg Path.edges hcore
    simp only [unhookedCore, dif_pos hne', dif_pos hne] at hc
    rw [hc]
  have hhookT : (pathHook G E_set P' true).verts =
      (R.append ((pathHook G E_set P true).subpath q (unhookLo G E_set P hne))).verts := by
    simp only [pathHook, dif_pos hne', dif_pos hne, ↓reduceIte, hlo']
    apply List.ext_getElem
    · simp only [Path.append, List.length_append, List.length_tail, Path.subpath_verts_length]
      omega
    · intro d hd1 hd2
      rw [Path.subpath_verts_length] at hd1
      rw [Path.subpath_verts_getElem hd1 (by omega)]
      simp only [Nat.zero_add]
      by_cases hlt : d < R.verts.length
      · rw [hP'_vert_left d hlt]
        simp only [Path.append, List.getElem_append_left hlt]
      · simp only [Path.append, List.getElem_append_right (Nat.le_of_not_lt hlt), List.getElem_tail]
        have h1 := hP'_vert_right (d - R.edges.length) (by omega)
        have hd_eq : R.edges.length + (d - R.edges.length) = d := by omega
        have h1' : P'.verts[d]'(by omega) = P.verts[q + (d - R.edges.length)]'(by omega) := by
          simpa only [hd_eq] using h1
        rw [h1']
        have h2 := Path.subpath_verts_getElem (P := P.subpath 0 (unhookLo G E_set P hne))
          (lo := q) (hi := unhookLo G E_set P hne) (d := d - R.verts.length + 1)
          (by omega) (by rw [Path.subpath_verts_length]; omega)
        rw [h2]
        have h3 := Path.subpath_verts_getElem (P := P) (lo := 0) (hi := unhookLo G E_set P hne)
          (d := q + (d - R.verts.length + 1)) (by omega) (by omega)
        rw [h3]; congr 1; omega
  have hhookF : (pathHook G E_set P' false).verts = (pathHook G E_set P false).verts := by
    simp only [pathHook, dif_pos hne', dif_pos hne, Bool.false_eq_true, ↓reduceIte, hhi', Path.reverse]
    congr 1
    apply List.ext_getElem
    · rw [Path.subpath_verts_length, Path.subpath_verts_length]; omega
    · intro d hd1 hd2
      rw [Path.subpath_verts_length] at hd1 hd2
      rw [Path.subpath_verts_getElem hd1 (by omega), Path.subpath_verts_getElem hd2 (by omega)]
      have h1 : R.edges.length + (unhookHi G E_set P hne - q) + 1 + d =
          R.edges.length + (unhookHi G E_set P hne - q + 1 + d) := by omega
      have h2 : q + (unhookHi G E_set P hne - q + 1 + d) = unhookHi G E_set P hne + 1 + d := by omega
      simpa only [h1, h2] using hP'_vert_right (unhookHi G E_set P hne - q + 1 + d) (by omega)
  exact ⟨hne', hcore, hedges, hhookT, hhookF⟩

/-- Symmetric version for replacing the last hook: replacing `P.subpath (P.verts.length - 1 - q) end`
(where `unhookHi P + 1 ≤ P.verts.length - 1 - q`) by `R.reverse` preserves `unhookedCore`,
`pathUnhookedEdges`, and the first hook, while updating the last hook to
`R.append ((lastHook P).subpath q end)`. -/
private theorem unhookedCore_switch_last {G : Graph} {E_set : Finset (Fin G.m)}
    {P R : Path} (hP : P.IsPathIn G {v | v < G.n} {e | e < G.m})
    (hR : R.IsPathIn G {v | v < G.n} {e | ∃ h : e < G.m, ⟨e, h⟩ ∈ E_set})
    (hne : (outEdgeIdxSet G E_set P).Nonempty)
    {q : ℕ} (hq : q ≤ P.edges.length - (unhookHi G E_set P hne + 1))
    (hjoin : R.last = P.verts[P.verts.length - 1 - q]'(by have := hP.2.2.1; omega)) :
    let cut := P.verts.length - 1 - q
    let P' := (P.subpath 0 cut).append R.reverse
    (outEdgeIdxSet G E_set P').Nonempty ∧
    unhookedCore G E_set P' = unhookedCore G E_set P ∧
    pathUnhookedEdges G E_set P' = pathUnhookedEdges G E_set P ∧
    (pathHook G E_set P' true).verts = (pathHook G E_set P true).verts ∧
    (pathHook G E_set P' false).verts =
      (R.append ((pathHook G E_set P false).subpath q
        ((pathHook G E_set P false).verts.length - 1))).verts := by
  classical
  intro cut P'
  have hEL := hP.2.2.1
  have hR_EL := hR.2.2.1
  have hhi_lt := unhookHi_lt_edges hne
  have hlo_le := unhookLo_le_hi hne
  have hcut_ge : unhookHi G E_set P hne + 1 ≤ cut := by dsimp only [cut]; omega
  have hcut_le : cut ≤ P.edges.length := by dsimp only [cut]; omega
  have hsub_elen : (P.subpath 0 cut).edges.length = cut := by
    rw [Path.subpath_edges_length]; omega
  have hsub_vlen : (P.subpath 0 cut).verts.length = cut + 1 := by
    rw [Path.subpath_verts_length]; omega
  have hP'_elen : P'.edges.length = cut + R.edges.length := by
    simp [P', Path.append, Path.reverse, hsub_elen]
  have hP'_vlen : P'.verts.length = cut + R.verts.length := by
    simp only [P', Path.append, Path.reverse, List.length_append, List.length_tail,
      List.length_reverse, hsub_vlen]; omega
  have hP'_edge_left : ∀ i (hi : i < cut),
      P'.edges[i]'(by omega) = P.edges[i]'(by omega) := fun i hi => by
    simp only [P', Path.append, List.getElem_append_left (by rw [hsub_elen]; exact hi)]
    simpa only [Nat.zero_add] using Path.subpath_edges_getElem (P := P) (lo := 0) (hi := cut) (d := i) (by omega) (by omega)
  have hP'_edge_right : ∀ d (hd : d < R.edges.length),
      P'.edges[cut + d]'(by omega) = R.edges[R.edges.length - 1 - d]'(by omega) := fun d hd => by
    simp only [P', Path.append, Path.reverse,
      List.getElem_append_right (show (P.subpath 0 cut).edges.length ≤ cut + d by rw [hsub_elen]; omega),
      hsub_elen, Nat.add_sub_cancel_left, List.getElem_reverse]
  have hP'_vert_left : ∀ i (hi : i ≤ cut),
      P'.verts[i]'(by omega) = P.verts[i]'(by omega) := fun i hi => by
    simp only [P', Path.append, List.getElem_append_left (show i < (P.subpath 0 cut).verts.length by rw [hsub_vlen]; omega)]
    simpa only [Nat.zero_add] using Path.subpath_verts_getElem (P := P) (lo := 0) (hi := cut) (d := i) (by omega) (by omega)
  have hP'_vert_right : ∀ d (hd : d < R.verts.length),
      P'.verts[cut + d]'(by omega) = R.verts[R.verts.length - 1 - d]'(by omega) := by
    intro d hd
    cases d with
    | zero =>
      simp only [Nat.add_zero, Nat.sub_zero]
      rw [hP'_vert_left cut (le_refl _), path_last_eq_getElem (List.length_pos_of_ne_nil hR.1)]
      exact hjoin.symm
    | succ d' =>
      simp only [P', Path.append, Path.reverse,
        List.getElem_append_right (by rw [hsub_vlen]; omega : (P.subpath 0 cut).verts.length ≤ cut + (d' + 1)),
        hsub_vlen, List.getElem_tail, List.getElem_reverse]
      congr 1; omega
  have hR_in_E : ∀ i (hi : i < R.edges.length), ∃ h : R.edges[i]'hi < G.m, ⟨R.edges[i]'hi, h⟩ ∈ E_set :=
    fun i hi => (hR.2.2.2.2 ⟨i, hi⟩).2.1
  have hout_eq : outEdgeIdxSet G E_set P' = outEdgeIdxSet G E_set P := by
    ext idx; rw [mem_outEdgeIdxSet_iff, mem_outEdgeIdxSet_iff]; constructor
    · rintro ⟨hi, hnot⟩
      by_cases hlt : idx < cut
      · rw [hP'_edge_left idx hlt] at hnot
        exact ⟨by omega, hnot⟩
      · let d := idx - cut
        have hd : d < R.edges.length := by omega
        have hidx_eq : idx = cut + d := by omega
        have heq : P'.edges[idx]'hi = R.edges[R.edges.length - 1 - d]'(by omega) := by
          have := hP'_edge_right d hd
          simpa only [← hidx_eq] using this
        rw [heq] at hnot
        obtain ⟨hG, hE⟩ := hR_in_E (R.edges.length - 1 - d) (by omega)
        exact (hnot hG hE).elim
    · rintro ⟨hi, hnot⟩
      have hidx_le : idx ≤ unhookHi G E_set P hne :=
        Finset.le_max' _ _ (mem_outEdgeIdxSet_iff.mpr ⟨hi, hnot⟩)
      have hlt : idx < cut := by omega
      refine ⟨by omega, ?_⟩
      rw [hP'_edge_left idx hlt]; exact hnot
  have hne' : (outEdgeIdxSet G E_set P').Nonempty := hout_eq ▸ hne
  have hlo' : unhookLo G E_set P' hne' = unhookLo G E_set P hne := by
    simp only [unhookLo, hout_eq]
  have hhi' : unhookHi G E_set P' hne' = unhookHi G E_set P hne := by
    simp only [unhookHi, hout_eq]
  have hcore : unhookedCore G E_set P' = unhookedCore G E_set P := by
    simp only [unhookedCore, dif_pos hne', dif_pos hne, hlo', hhi']
    apply path_ext
    · apply List.ext_getElem
      · rw [Path.subpath_verts_length, Path.subpath_verts_length]
      · intro d hd1 hd2
        rw [Path.subpath_verts_length] at hd1 hd2
        rw [Path.subpath_verts_getElem hd1 (by omega), Path.subpath_verts_getElem hd2 (by omega)]
        exact hP'_vert_left _ (by omega)
    · apply List.ext_getElem
      · rw [Path.subpath_edges_length, Path.subpath_edges_length]
      · intro d hd1 hd2
        rw [Path.subpath_edges_length] at hd1 hd2
        rw [Path.subpath_edges_getElem hd1 (by omega), Path.subpath_edges_getElem hd2 (by omega)]
        exact hP'_edge_left _ (by omega)
  have hedges : pathUnhookedEdges G E_set P' = pathUnhookedEdges G E_set P := by
    simp only [pathUnhookedEdges, dif_pos hne', dif_pos hne]
    have hc := congrArg Path.edges hcore
    simp only [unhookedCore, dif_pos hne', dif_pos hne] at hc
    rw [hc]
  have hhookT : (pathHook G E_set P' true).verts = (pathHook G E_set P true).verts := by
    simp only [pathHook, dif_pos hne', dif_pos hne, ↓reduceIte, hlo']
    apply List.ext_getElem
    · rw [Path.subpath_verts_length, Path.subpath_verts_length]
    · intro d hd1 hd2
      rw [Path.subpath_verts_length] at hd1 hd2
      rw [Path.subpath_verts_getElem hd1 (by omega), Path.subpath_verts_getElem hd2 (by omega)]
      simp only [Nat.zero_add]; exact hP'_vert_left d (by omega)
  have hhookF : (pathHook G E_set P' false).verts =
      (R.append ((pathHook G E_set P false).subpath q
        ((pathHook G E_set P false).verts.length - 1))).verts := by
    simp only [pathHook, dif_pos hne', dif_pos hne, Bool.false_eq_true, ↓reduceIte, hhi', Path.reverse]
    have hlen_old : ((P.subpath (unhookHi G E_set P hne + 1) (P.verts.length - 1)).verts.reverse).length =
        P.verts.length - (unhookHi G E_set P hne + 1) := by
      rw [List.length_reverse, Path.subpath_verts_length]; omega
    apply List.ext_getElem
    · simp only [Path.append, List.length_append, List.length_tail, List.length_reverse,
        Path.subpath_verts_length, hlen_old]
      omega
    · intro d hd1 hd2
      rw [List.length_reverse, Path.subpath_verts_length] at hd1
      rw [List.getElem_reverse]
      have hsub_len' : (P'.subpath (unhookHi G E_set P hne + 1) (P'.verts.length - 1)).verts.length =
          P'.verts.length - (unhookHi G E_set P hne + 1) := by
        rw [Path.subpath_verts_length]; omega
      rw [Path.subpath_verts_getElem (by rw [hsub_len'] at *; omega) (by omega)]
      by_cases hlt : d < R.verts.length
      · simp only [Path.append, List.getElem_append_left hlt]
        have h1 := hP'_vert_right (R.verts.length - 1 - d) (by omega)
        have hidx1 : unhookHi G E_set P hne + 1 +
            ((P'.subpath (unhookHi G E_set P hne + 1) (P'.verts.length - 1)).verts.length - 1 - d) =
            cut + (R.verts.length - 1 - d) := by rw [hsub_len']; omega
        have hidx2 : R.verts.length - 1 - (R.verts.length - 1 - d) = d := by omega
        simpa only [hidx1, hidx2] using h1
      · simp only [Path.append, List.getElem_append_right (Nat.le_of_not_lt hlt), List.getElem_tail]
        have hidx_l : unhookHi G E_set P hne + 1 +
            ((P'.subpath (unhookHi G E_set P hne + 1) (P'.verts.length - 1)).verts.length - 1 - d) ≤ cut := by
          rw [hsub_len']; omega
        rw [hP'_vert_left _ hidx_l]
        have hsub2 := Path.subpath_verts_getElem
          (P := ⟨(P.subpath (unhookHi G E_set P hne + 1) (P.verts.length - 1)).verts.reverse,
                 (P.subpath (unhookHi G E_set P hne + 1) (P.verts.length - 1)).edges.reverse⟩)
          (lo := q) (hi := ((P.subpath (unhookHi G E_set P hne + 1) (P.verts.length - 1)).verts.reverse).length - 1)
          (d := d - R.verts.length + 1) (by rw [hlen_old]; omega) (by rw [hlen_old]; omega)
        have hsub_old_len : (P.subpath (unhookHi G E_set P hne + 1) (P.verts.length - 1)).verts.length =
            P.verts.length - (unhookHi G E_set P hne + 1) := by
          rw [Path.subpath_verts_length]; omega
        rw [hsub2]
        dsimp only
        rw [List.getElem_reverse]
        rw [Path.subpath_verts_getElem (by rw [hsub_old_len]; omega) (by omega)]
        congr 1; rw [hsub_len', hsub_old_len]; omega
  exact ⟨hne', hcore, hedges, hhookT, hhookF⟩

/-- Restricting `P` on the left (`(P.subpath 0 pos).append Q.reverse`) where all edges of `Q` lie in
`E_set` can only shrink `pathUnhookedEdges`. -/
private theorem pathUnhookedEdges_crop_left_subset {G : Graph} {E_set : Finset (Fin G.m)}
    {P Q : Path} (hQ : Q.IsPathIn G {v | v < G.n} {e | ∃ h : e < G.m, ⟨e, h⟩ ∈ E_set})
    {pos : ℕ} (hpos : pos ≤ P.edges.length) :
    pathUnhookedEdges G E_set ((P.subpath 0 pos).append Q.reverse) ⊆
      pathUnhookedEdges G E_set P := by
  classical
  let P' := (P.subpath 0 pos).append Q.reverse
  intro e he
  by_cases hne' : (outEdgeIdxSet G E_set P').Nonempty
  · rcases (mem_pathUnhookedEdges_of_nonempty hne').mp he with ⟨m, hm, hlo'm, hmhi', rfl⟩
    have hL_eq : (P.subpath 0 pos).edges.length = pos := by
      rw [Path.subpath_edges_length]; omega
    have hP'_elen : P'.edges.length = pos + Q.edges.length := by
      simp [P', Path.append, Path.reverse, hL_eq]
    have hP'_edge_left : ∀ i (hi : i < pos), P'.edges[i]'(by omega) = P.edges[i]'(by omega) :=
      fun i hi => by
        have h1 : P'.edges[i]'(by omega) = (P.subpath 0 pos).edges[i]'(by omega) := by
          simp only [P', Path.append, List.getElem_append_left (show i < (P.subpath 0 pos).edges.length by omega)]
        rw [h1]
        simpa only [Nat.zero_add] using Path.subpath_edges_getElem (P := P) (lo := 0) (hi := pos) (d := i) (by omega) (by omega)
    have hout_sub : ∀ idx ∈ outEdgeIdxSet G E_set P', idx < pos ∧ idx ∈ outEdgeIdxSet G E_set P := by
      intro idx hidx
      rcases mem_outEdgeIdxSet_iff.mp hidx with ⟨hi, hnot⟩
      by_cases hlt : idx < pos
      · rw [hP'_edge_left idx hlt] at hnot
        exact ⟨hlt, mem_outEdgeIdxSet_iff.mpr ⟨by omega, hnot⟩⟩
      · exfalso
        have hd : idx - pos < Q.edges.length := by omega
        have heq : P'.edges[idx]'hi = Q.edges[Q.edges.length - 1 - (idx - pos)]'(by omega) := by
          have h1 : P'.edges[idx]'hi = Q.edges.reverse[idx - (P.subpath 0 pos).edges.length]'(by rw [List.length_reverse, hL_eq]; omega) := by
            simp only [P', Path.append, Path.reverse,
              List.getElem_append_right (show (P.subpath 0 pos).edges.length ≤ idx by omega)]
          rw [h1, List.getElem_reverse]; congr 1; omega
        rw [heq] at hnot
        obtain ⟨hG, hE⟩ := (hQ.2.2.2.2 ⟨Q.edges.length - 1 - (idx - pos), by omega⟩).2.1
        exact hnot hG hE
    have hhi_out := hout_sub _ (Finset.max'_mem _ hne')
    have hlo_out := hout_sub _ (Finset.min'_mem _ hne')
    have hne : (outEdgeIdxSet G E_set P).Nonempty := ⟨_, hlo_out.2⟩
    have hm_lt : m < pos := lt_of_le_of_lt hmhi' hhi_out.1
    rw [mem_pathUnhookedEdges_of_nonempty hne]
    refine ⟨m, by omega, le_trans (Finset.min'_le _ _ hlo_out.2) hlo'm,
      le_trans hmhi' (Finset.le_max' _ _ hhi_out.2), (hP'_edge_left m hm_lt).symm⟩
  · unfold pathUnhookedEdges at he; rw [dif_neg hne'] at he; exact (Finset.notMem_empty e he).elim

/-- Restricting `P` on the right (`Q.append (P.subpath pos end)`) where all edges of `Q` lie in
`E_set` can only shrink `pathUnhookedEdges`. -/
private theorem pathUnhookedEdges_crop_right_subset {G : Graph} {E_set : Finset (Fin G.m)}
    {P Q : Path} (hP : P.IsPathIn G {v | v < G.n} {e | e < G.m})
    (hQ : Q.IsPathIn G {v | v < G.n} {e | ∃ h : e < G.m, ⟨e, h⟩ ∈ E_set})
    {pos : ℕ} (hpos : pos ≤ P.edges.length) :
    pathUnhookedEdges G E_set (Q.append (P.subpath pos (P.verts.length - 1))) ⊆
      pathUnhookedEdges G E_set P := by
  classical
  let P' := Q.append (P.subpath pos (P.verts.length - 1))
  intro e he
  by_cases hne' : (outEdgeIdxSet G E_set P').Nonempty
  · rcases (mem_pathUnhookedEdges_of_nonempty hne').mp he with ⟨m, hm, hlo'm, hmhi', rfl⟩
    have hEL := hP.2.2.1
    have hsub_elen : (P.subpath pos (P.verts.length - 1)).edges.length = P.edges.length - pos := by
      rw [Path.subpath_edges_length]; omega
    have hP'_elen : P'.edges.length = Q.edges.length + (P.edges.length - pos) := by
      simp [P', Path.append, hsub_elen]
    have hP'_edge_right : ∀ d (hd : d < P.edges.length - pos),
        P'.edges[Q.edges.length + d]'(by omega) = P.edges[pos + d]'(by omega) := fun d hd => by
      have h1 : P'.edges[Q.edges.length + d]'(by omega) =
          (P.subpath pos (P.verts.length - 1)).edges[d]'(by omega) := by
        simp only [P', Path.append, List.getElem_append_right (Nat.le_add_right Q.edges.length d),
          Nat.add_sub_cancel_left]
      rw [h1]
      exact Path.subpath_edges_getElem (by omega) (by omega)
    have hout_sub : ∀ idx ∈ outEdgeIdxSet G E_set P',
        Q.edges.length ≤ idx ∧ (pos + (idx - Q.edges.length)) ∈ outEdgeIdxSet G E_set P := by
      intro idx hidx
      rcases mem_outEdgeIdxSet_iff.mp hidx with ⟨hi, hnot⟩
      by_cases hlt : idx < Q.edges.length
      · exfalso
        have heq : P'.edges[idx]'hi = Q.edges[idx]'hlt := by
          simp only [P', Path.append, List.getElem_append_left hlt]
        rw [heq] at hnot
        obtain ⟨hG, hE⟩ := (hQ.2.2.2.2 ⟨idx, hlt⟩).2.1
        exact hnot hG hE
      · have hge : Q.edges.length ≤ idx := Nat.le_of_not_lt hlt
        have hd : idx - Q.edges.length < P.edges.length - pos := by omega
        have hidx_eq : Q.edges.length + (idx - Q.edges.length) = idx := by omega
        have heq : P'.edges[idx]'hi = P.edges[pos + (idx - Q.edges.length)]'(by omega) := by
          simpa only [hidx_eq] using hP'_edge_right (idx - Q.edges.length) hd
        rw [heq] at hnot
        exact ⟨hge, mem_outEdgeIdxSet_iff.mpr ⟨by omega, hnot⟩⟩
    have hlo_out := hout_sub _ (Finset.min'_mem _ hne')
    have hhi_out := hout_sub _ (Finset.max'_mem _ hne')
    have hne : (outEdgeIdxSet G E_set P).Nonempty := ⟨_, hlo_out.2⟩
    have hm_ge : Q.edges.length ≤ m := le_trans hlo_out.1 hlo'm
    have hd : m - Q.edges.length < P.edges.length - pos := by omega
    have hm_eq : Q.edges.length + (m - Q.edges.length) = m := by omega
    rw [mem_pathUnhookedEdges_of_nonempty hne]
    refine ⟨pos + (m - Q.edges.length), by omega, ?_, ?_, ?_⟩
    · dsimp only [unhookLo] at hlo'm ⊢
      have := Finset.min'_le _ _ hlo_out.2; omega
    · dsimp only [unhookHi] at hmhi' ⊢
      have := Finset.le_max' _ _ hhi_out.2; omega
    · simpa only [hm_eq] using (hP'_edge_right (m - Q.edges.length) hd).symm
  · unfold pathUnhookedEdges at he; rw [dif_neg hne'] at he; exact (Finset.notMem_empty e he).elim

/-! ## 3. Nest inner-avoidance, termination, and `(X, Y)`-separator bound -/

namespace TracedMap

/-- If a path `P` in `S.graph` contains a vertex of `(R.cells[R.center]'hCyl.1).verts` and avoids
every vertex of a nest cycle `C k`, then every vertex and edge of `P` lies in `I_k`. -/
private theorem path_in_inner_of_avoids_ring {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (k : Fin s)
    {P : Path} (hP : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    {v_c : ℕ} (hvc_P : v_c ∈ P.verts) (hvc_ctr : v_c ∈ (R.cells[R.center]'hCyl.1).verts)
    (hav : ∀ v ∈ P.verts, v ∉ (C k).verts) :
    let Γ := T.fullTrace hR (hN.grounded k) (hN.avoids_center k)
    (∀ v ∈ P.verts, v ∈ (T.innerSubgraph arcChoice Γ).verts) ∧
    (∀ e ∈ P.edges, e ∈ (T.innerSubgraph arcChoice Γ).edges) := by
  intro Γ
  have hΓ := T.fullTrace_isCycle hR (hN.grounded k) (hN.avoids_center k)
  have hsep := hN.separates k
  have hctr_I : v_c ∈ (T.innerSubgraph arcChoice Γ).verts :=
    (T.inner_outer_partition hR hCyl arcChoice hΓ hsep).2.2.2.2.2.2.2.1 v_c hvc_ctr
  have hav_tr : ∀ v ∈ P.verts, v ∉ T.trackNodes Γ := fun v hv htr =>
    hav v hv (T.trackNodes_fullTrace_subset hR (hN.grounded k) (hN.avoids_center k) htr)
  rcases List.mem_iff_getElem.mp hvc_P with ⟨p, hp, rfl⟩
  have hEL := hP.2.2.1
  let P1 := P.subpath 0 p
  have hP1 := Path.subpath_isPathIn hP (Nat.zero_le p) hp
  have hP1_last : P1.last ∈ (T.innerSubgraph arcChoice Γ).verts := by
    rw [Path.subpath_last (Nat.zero_le p) hp]; exact hctr_I
  have hP1_in := T.path_suffix_in_inner hR hCyl arcChoice hΓ hsep hP1 hP1_last
    (show 0 < P1.verts.length by rw [Path.subpath_verts_length]; omega)
    (fun j hj _ => by
      rcases (Path.mem_subpath_verts_iff (Nat.zero_le p) hp _).mp (List.getElem_mem hj) with ⟨t, _, _, ht, heq⟩
      exact heq ▸ hav_tr _ (List.getElem_mem ht))
  let P20 := P.subpath p (P.verts.length - 1)
  have hP20 := Path.subpath_isPathIn hP (show p ≤ P.verts.length - 1 by omega) (by omega)
  let P2 := P20.reverse
  have hP2 := Path.reverse_isPathIn hP20
  have hP2_last : P2.last ∈ (T.innerSubgraph arcChoice Γ).verts := by
    rw [Path.reverse_last hP20.1, Path.subpath_first (by omega) (by omega)]; exact hctr_I
  have hP2_in := T.path_suffix_in_inner hR hCyl arcChoice hΓ hsep hP2 hP2_last
    (show 0 < P2.verts.length by simp [P2, P20, Path.reverse, Path.subpath_verts_length])
    (fun j hj _ => by
      have hm : P2.verts[j]'hj ∈ P20.verts := List.mem_reverse.mp (List.getElem_mem hj)
      rcases (Path.mem_subpath_verts_iff (by omega) (by omega) _).mp hm with ⟨t, _, _, ht, heq⟩
      exact heq ▸ hav_tr _ (List.getElem_mem ht))
  constructor
  · intro v hv
    rcases List.mem_iff_getElem.mp hv with ⟨t, ht, rfl⟩
    by_cases htp : t ≤ p
    · have hm : P.verts[t]'ht ∈ P1.verts :=
        (Path.mem_subpath_verts_iff (Nat.zero_le p) hp _).mpr ⟨t, Nat.zero_le t, htp, ht, rfl⟩
      rcases List.mem_iff_getElem.mp hm with ⟨j, hj, heq⟩
      exact heq ▸ hP1_in.1 j hj (Nat.zero_le j)
    · have hm : P.verts[t]'ht ∈ P2.verts :=
        List.mem_reverse.mpr ((Path.mem_subpath_verts_iff (by omega) (by omega) _).mpr
          ⟨t, by omega, by omega, ht, rfl⟩)
      rcases List.mem_iff_getElem.mp hm with ⟨j, hj, heq⟩
      exact heq ▸ hP2_in.1 j hj (Nat.zero_le j)
  · intro e he
    rcases List.mem_iff_getElem.mp he with ⟨t, ht, rfl⟩
    by_cases htp : t < p
    · have hm : P.edges[t]'ht ∈ P1.edges :=
        (Path.mem_subpath_edges_iff (Nat.zero_le p) (by omega) _).mpr ⟨t, Nat.zero_le t, htp, ht, rfl⟩
      rcases List.mem_iff_getElem.mp hm with ⟨j, hj, heq⟩
      exact heq ▸ hP1_in.2.1 j hj (Nat.zero_le j)
    · have hm : P.edges[t]'ht ∈ P2.edges :=
        List.mem_reverse.mpr ((Path.mem_subpath_edges_iff (by omega) (by omega) _).mpr
          ⟨t, by omega, by omega, ht, rfl⟩)
      rcases List.mem_iff_getElem.mp hm with ⟨j, hj, heq⟩
      exact heq ▸ hP2_in.2.1 j hj (Nat.zero_le j)

/-- Helper 0 for `ktw_4_5_termination`: when no unhooked core of `Q` meets `C (K - 1)`, every
unhooked core lies in `I_{K-1}` and every endpoint of every path of `Q` equals `(P j).first` for
some radial path `j`. -/
private theorem ktw_4_5_termination_core {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {K s : ℕ} (hK : 1 ≤ K) (hs : K + 1 ≤ s)
    {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (P : Fin K → Path)
    (hP_orth : ∀ j : Fin K, T.IsOrthogonal arcChoice (by omega)
      (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C (P j))
    (a₀_0 : Fin K → ℕ) (ha0_0_lt : ∀ j : Fin K, a₀_0 j < (P j).verts.length)
    (E_H : Finset (Fin S.graph.m))
    (hE_H_mem : ∀ e : Fin S.graph.m, e ∈ E_H ↔
      (∃ k : Fin K, e.1 ∈ (C ⟨k.1, by omega⟩).edges) ∨
      (∃ j : Fin K, e.1 ∈ ((P j).subpath 0 (a₀_0 j)).edges))
    (hE_H_av : ∀ e ∈ E_H, e.1 ∉ (R.cells[R.center]'hCyl.1).edges)
    {Q : Transaction} (hQ : Q.IsTransaction S) (hC : Q.IsCrooked S.sites)
    (hno_hit : ∀ q : Fin Q.paths.length, ∀ v ∈ (unhookedCore S.graph E_H Q.paths[q]).verts,
      v ∉ (C ⟨K - 1, by omega⟩).verts) :
    let k_last : Fin s := ⟨K - 1, by omega⟩
    let Γ_last := T.fullTrace hR (hN.grounded k_last) (hN.avoids_center k_last)
    (∀ q : Fin Q.paths.length,
      (∀ v ∈ (unhookedCore S.graph E_H Q.paths[q]).verts, v ∈ (T.innerSubgraph arcChoice Γ_last).verts) ∧
      (∀ e ∈ (unhookedCore S.graph E_H Q.paths[q]).edges, e ∈ (T.innerSubgraph arcChoice Γ_last).edges)) ∧
    (∀ q : Fin Q.paths.length,
      (∃ j : Fin K, Q.paths[q].first = (P j).first) ∧
      (∃ j : Fin K, Q.paths[q].last = (P j).first)) := by
  classical
  let k_last : Fin s := ⟨K - 1, by omega⟩
  let k_out : Fin s := ⟨K, by omega⟩
  let Γ_last := T.fullTrace hR (hN.grounded k_last) (hN.avoids_center k_last)
  let Γ_out := T.fullTrace hR (hN.grounded k_out) (hN.avoids_center k_out)
  have hΓ_last := T.fullTrace_isCycle hR (hN.grounded k_last) (hN.avoids_center k_last)
  have hΓ_out := T.fullTrace_isCycle hR (hN.grounded k_out) (hN.avoids_center k_out)
  have hpart_last := T.inner_outer_partition hR hCyl arcChoice hΓ_last (hN.separates k_last)
  have hpart_out := T.inner_outer_partition hR hCyl arcChoice hΓ_out (hN.separates k_out)
  have hsep_lo := T.lemma_10_3_part1 hR hCyl arcChoice hN (show k_last < k_out from Fin.mk_lt_mk.mpr (by omega))
  have hQ_ne : ∀ q : Fin Q.paths.length, (outEdgeIdxSet S.graph E_H Q.paths[q]).Nonempty := fun q => by
    obtain ⟨ec, hec_m, hec_c⟩ := T.ktw_lemma_4_4 hS hR hCyl hQ hC _ (List.getElem_mem q.2)
    exact outEdgeIdxSet_nonempty_of_exists hec_m fun h hE => hE_H_av ⟨ec, h⟩ hE hec_c
  have hcore_I : ∀ q : Fin Q.paths.length,
      (∀ v ∈ (unhookedCore S.graph E_H Q.paths[q]).verts, v ∈ (T.innerSubgraph arcChoice Γ_last).verts) ∧
      (∀ e ∈ (unhookedCore S.graph E_H Q.paths[q]).edges, e ∈ (T.innerSubgraph arcChoice Γ_last).edges) := by
    intro q
    have hP_in : Q.paths[q].IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
      (hQ.1 _ (List.getElem_mem q.2)).1
    have hne := hQ_ne q
    have hEL := hP_in.2.2.1
    have hlo_le := unhookLo_le_hi hne
    have hhi_lt := unhookHi_lt_edges hne
    have hcore_eq : unhookedCore S.graph E_H Q.paths[q] =
        Q.paths[q].subpath (unhookLo S.graph E_H Q.paths[q] hne) (unhookHi S.graph E_H Q.paths[q] hne + 1) := by
      unfold unhookedCore; exact dif_pos hne
    have hcore_p : (unhookedCore S.graph E_H Q.paths[q]).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
      hcore_eq ▸ Path.subpath_isPathIn hP_in (by omega) (by omega)
    obtain ⟨ec, hec_m, hec_c⟩ := T.ktw_lemma_4_4 hS hR hCyl hQ hC _ (List.getElem_mem q.2)
    rcases List.mem_iff_getElem.mp hec_m with ⟨m, hm, rfl⟩
    have hm_out : m ∈ outEdgeIdxSet S.graph E_H Q.paths[q] :=
      mem_outEdgeIdxSet_iff.mpr ⟨hm, fun h hE => hE_H_av ⟨_, h⟩ hE hec_c⟩
    have hm_lo : unhookLo S.graph E_H Q.paths[q] hne ≤ m := Finset.min'_le _ _ hm_out
    have hm_hi : m ≤ unhookHi S.graph E_H Q.paths[q] hne := Finset.le_max' _ _ hm_out
    obtain ⟨_, h1, h2⟩ := hR.2.2.2.2.2.2.2.1 (R.cells[R.center]'hCyl.1) (List.getElem_mem hCyl.1) _ hec_c
    have hJ := (hP_in.2.2.2.2 ⟨m, hm⟩).2.2
    dsimp only at hJ
    rw [List.getD_eq_getElem _ _ (by omega : m < Q.paths[q].verts.length),
        List.getD_eq_getElem _ _ (by omega : m + 1 < Q.paths[q].verts.length)] at hJ
    have hvm_ctr : Q.paths[q].verts[m]'(by omega) ∈ (R.cells[R.center]'hCyl.1).verts := by
      rcases hJ with ⟨ha, _⟩ | ⟨_, hb⟩; exact ha ▸ h1; exact hb ▸ h2
    have hvm_core : Q.paths[q].verts[m]'(by omega) ∈ (unhookedCore S.graph E_H Q.paths[q]).verts := by
      rw [hcore_eq]
      exact (Path.mem_subpath_verts_iff (by omega) (by omega) _).mpr ⟨m, hm_lo, by omega, by omega, rfl⟩
    exact T.path_in_inner_of_avoids_ring hR hCyl arcChoice hN k_last hcore_p hvm_core hvm_ctr (hno_hit q)
  have hring_disj_out : ∀ r : Fin K,
      Disjoint {v | v ∈ (C ⟨r.1, by omega⟩).verts} (T.outerSubgraph arcChoice Γ_out).verts ∧
      Disjoint {e | e ∈ (C ⟨r.1, by omega⟩).edges} (T.outerSubgraph arcChoice Γ_out).edges := by
    intro r
    have hsep_r := T.lemma_10_3_part1 hR hCyl arcChoice hN
      (show (⟨r.1, by omega⟩ : Fin s) < k_out from Fin.mk_lt_mk.mpr (by omega))
    exact ⟨Set.disjoint_left.mpr fun v hv1 hv2 => Set.disjoint_left.mp hsep_r.1 (Or.inr hv1) (Or.inl hv2),
           Set.disjoint_left.mpr fun e he1 he2 => Set.disjoint_left.mp hsep_r.2 (Or.inr he1) (Or.inl he2)⟩
  refine ⟨hcore_I, fun q => by
    have hP_in : Q.paths[q].IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
      (hQ.1 _ (List.getElem_mem q.2)).1
    have hQ_pair := hQ.isCrookedPairing hC
    have hf_s : Q.paths[q].first ∈ S.sites :=
      hQ_pair.1.mem_sites (mem_pairEnds_iff.mpr ⟨_, List.mem_map.mpr ⟨_, List.getElem_mem q.2, rfl⟩, Or.inl rfl⟩)
    have hl_s : Q.paths[q].last ∈ S.sites :=
      hQ_pair.1.mem_sites (mem_pairEnds_iff.mpr ⟨_, List.mem_map.mpr ⟨_, List.getElem_mem q.2, rfl⟩, Or.inr rfl⟩)
    have hne := hQ_ne q
    have hEL := hP_in.2.2.1
    have hlo_pos : 0 < unhookLo S.graph E_H Q.paths[q] hne := by
      by_contra h0
      have h0e : unhookLo S.graph E_H Q.paths[q] hne = 0 := by omega
      have hmem_c : Q.paths[q].first ∈ (unhookedCore S.graph E_H Q.paths[q]).verts := by
        simp only [unhookedCore, dif_pos hne]
        rw [← path_first_eq_getElem0 (List.length_pos_of_ne_nil hP_in.1)]
        exact (Path.mem_subpath_verts_iff (by have := unhookLo_le_hi hne; omega)
          (by have := unhookHi_lt_edges hne; omega) _).mpr ⟨0, by omega, by omega, by omega, rfl⟩
      exact Set.disjoint_left.mp hsep_lo.1 (Or.inl ((hcore_I q).1 _ hmem_c))
        (Or.inl (hpart_out.2.2.2.2.2.2.1 _ hf_s))
    have hhi_lt' : unhookHi S.graph E_H Q.paths[q] hne + 1 < Q.paths[q].edges.length := by
      by_contra hge
      have hhe : unhookHi S.graph E_H Q.paths[q] hne + 1 = Q.paths[q].verts.length - 1 := by
        have := unhookHi_lt_edges hne; omega
      have hmem_c : Q.paths[q].last ∈ (unhookedCore S.graph E_H Q.paths[q]).verts := by
        have hlo_le := unhookLo_le_hi hne
        have hhi_lt := unhookHi_lt_edges hne
        simp only [unhookedCore, dif_pos hne]
        rw [← path_last_eq_getElem (List.length_pos_of_ne_nil hP_in.1)]
        exact (Path.mem_subpath_verts_iff (by omega) (by omega) _).mpr
          ⟨Q.paths[q].verts.length - 1, by omega, by omega, by omega, rfl⟩
      exact Set.disjoint_left.mp hsep_lo.1 (Or.inl ((hcore_I q).1 _ hmem_c))
        (Or.inl (hpart_out.2.2.2.2.2.2.1 _ hl_s))
    -- First edge `Q.paths[q].edges[0]` is in `E_H` and incident to `Q.paths[q].first ∈ S.sites`.
    -- Any society vertex incident to an edge of `E_H` must be `(P j).first` for some `j`!
    have hsite_of_E : ∀ v ∈ S.sites, ∀ e ∈ E_H,
        (S.graph.edge e).1 = v ∨ (S.graph.edge e).2 = v → ∃ j : Fin K, v = (P j).first := by
      intro v hvS e heE hinc
      rcases (hE_H_mem e).mp heE with ⟨r, hr⟩ | ⟨j, hj⟩
      · exfalso
        rcases List.mem_iff_getElem.mp hr with ⟨t, ht, heq⟩
        have hC_in := (hN.grounded ⟨r.1, by omega⟩).1
        have hJ := (hC_in.2.2.2.2.2 ⟨t, ht⟩).2
        dsimp only at hJ; simp only [Fin.getElem_fin] at hJ
        have hC_el := hC_in.2.1
        rw [List.getD_eq_getElem _ _ (by omega : t < (C ⟨r.1, by omega⟩).verts.length),
            List.getD_eq_getElem _ _ (Nat.mod_lt _ hC_in.1)] at hJ
        have hedge_eq : S.graph.edge ⟨(C ⟨r.1, by omega⟩).edges[t]'ht, (hC_in.2.2.2.2.2 ⟨t, ht⟩).1⟩ = S.graph.edge e := by
          congr 1; exact Fin.ext heq
        rw [hedge_eq] at hJ
        have hvC : v ∈ (C ⟨r.1, by omega⟩).verts := by
          rcases hinc with h1 | h2 <;> rcases hJ with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact (h1.symm.trans ha) ▸ List.getElem_mem _
          · exact (h1.symm.trans ha) ▸ List.getElem_mem _
          · exact (h2.symm.trans hb) ▸ List.getElem_mem _
          · exact (h2.symm.trans hb) ▸ List.getElem_mem _
        exact Set.disjoint_left.mp (hring_disj_out r).1 hvC (hpart_out.2.2.2.2.2.2.1 v hvS)
      · rcases (Path.mem_subpath_edges_iff (Nat.zero_le _) (by have := (hP_orth j).1.1.2.2.1; have := ha0_0_lt j; omega) _).mp hj with
          ⟨t, _, ht2, htl, heq⟩
        have hPj := (hP_orth j).1.1
        have hJ := (hPj.2.2.2.2 ⟨t, htl⟩).2.2
        dsimp only at hJ; simp only [Fin.getElem_fin] at hJ
        have hPj_el := hPj.2.2.1
        rw [List.getD_eq_getElem _ _ (by omega : t < (P j).verts.length),
            List.getD_eq_getElem _ _ (by omega : t + 1 < (P j).verts.length)] at hJ
        have hedge_eq : S.graph.edge ⟨(P j).edges[t]'htl, (hPj.2.2.2.2 ⟨t, htl⟩).1⟩ = S.graph.edge e := by
          congr 1; exact Fin.ext heq
        rw [hedge_eq] at hJ
        have hvP : v ∈ (P j).verts := by
          rcases hinc with h1 | h2 <;> rcases hJ with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact (h1.symm.trans ha) ▸ List.getElem_mem _
          · exact (h1.symm.trans ha) ▸ List.getElem_mem _
          · exact (h2.symm.trans hb) ▸ List.getElem_mem _
          · exact (h2.symm.trans hb) ▸ List.getElem_mem _
        by_cases hvf : v = (P j).first
        · exact ⟨j, hvf⟩
        · exfalso
          by_cases hvl : v = (P j).last
          · subst hvl
            have hlast_I := (hP_orth j).1.2.2.1
            have hI_mono := (hN.fullTrace_inner_mono arcChoice (show (⟨0, by omega⟩ : Fin s) ≤ k_last from Fin.mk_le_mk.mpr (Nat.zero_le _))).1 hlast_I
            exact Set.disjoint_left.mp hsep_lo.1 (Or.inl hI_mono)
              (Or.inl (hpart_out.2.2.2.2.2.2.1 _ hvS))
          · exact (hP_orth j).1.2.2.2 v ((Path.mem_inner_iff hPj.2.1 hPj.1 v).mpr ⟨hvP, hvf, hvl⟩) hvS
    constructor
    · obtain ⟨hG, hE⟩ := edge_in_E_of_lt_unhookLo hP_in hne hlo_pos
      have hJ := (hP_in.2.2.2.2 ⟨0, by omega⟩).2.2
      dsimp only at hJ
      rw [List.getD_eq_getElem _ _ (by omega : 0 < Q.paths[q].verts.length),
          path_first_eq_getElem0 (by omega)] at hJ
      exact hsite_of_E _ hf_s ⟨_, hG⟩ hE (by rcases hJ with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2)
    · obtain ⟨hG, hE⟩ := edge_in_E_of_gt_unhookHi hP_in hne (by omega : unhookHi S.graph E_H Q.paths[q] hne < Q.paths[q].edges.length - 1) (by omega)
      have hJ := (hP_in.2.2.2.2 ⟨Q.paths[q].edges.length - 1, by omega⟩).2.2
      dsimp only at hJ
      have h1 : Q.paths[q].edges.length - 1 + 1 = Q.paths[q].verts.length - 1 := by omega
      rw [h1, List.getD_eq_getElem _ _ (by omega : Q.paths[q].verts.length - 1 < Q.paths[q].verts.length),
          path_last_eq_getElem (by omega)] at hJ
      exact hsite_of_E _ hl_s ⟨_, hG⟩ hE (by rcases hJ with ⟨_, h2⟩ | ⟨h1, _⟩; exact Or.inr h2; exact Or.inl h1)⟩

/-- Helper 1 for `ktw_4_5_termination`: package the endpoint-to-radial correspondence into an
injective selector `sel : Fin (2 * Q.paths.length) → Fin K`. -/
private theorem ktw_4_5_termination_ends {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {K s : ℕ} (hK : 1 ≤ K) (hs : K + 1 ≤ s)
    {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (P : Fin K → Path)
    (hP_orth : ∀ j : Fin K, T.IsOrthogonal arcChoice (by omega)
      (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C (P j))
    (hP_disj : ∀ j₁ j₂ : Fin K, j₁ ≠ j₂ →
      Disjoint {v | v ∈ (P j₁).verts} {v | v ∈ (P j₂).verts})
    (a₀_0 : Fin K → ℕ) (ha0_0_lt : ∀ j : Fin K, a₀_0 j < (P j).verts.length)
    (E_H : Finset (Fin S.graph.m))
    (hE_H_mem : ∀ e : Fin S.graph.m, e ∈ E_H ↔
      (∃ k : Fin K, e.1 ∈ (C ⟨k.1, by omega⟩).edges) ∨
      (∃ j : Fin K, e.1 ∈ ((P j).subpath 0 (a₀_0 j)).edges))
    (hE_H_av : ∀ e ∈ E_H, e.1 ∉ (R.cells[R.center]'hCyl.1).edges)
    {Q : Transaction} (hQ : Q.IsTransaction S) (hC : Q.IsCrooked S.sites)
    (hno_hit : ∀ q : Fin Q.paths.length, ∀ v ∈ (unhookedCore S.graph E_H Q.paths[q]).verts,
      v ∉ (C ⟨K - 1, by omega⟩).verts) :
    let k_last : Fin s := ⟨K - 1, by omega⟩
    let Γ_last := T.fullTrace hR (hN.grounded k_last) (hN.avoids_center k_last)
    ∃ (jFirst jLast : Fin Q.paths.length → Fin K),
      (∀ q : Fin Q.paths.length,
        (∀ v ∈ (unhookedCore S.graph E_H Q.paths[q]).verts, v ∈ (T.innerSubgraph arcChoice Γ_last).verts) ∧
        (∀ e ∈ (unhookedCore S.graph E_H Q.paths[q]).edges, e ∈ (T.innerSubgraph arcChoice Γ_last).edges)) ∧
      (∀ q : Fin Q.paths.length, Q.paths[q].first = (P (jFirst q)).first) ∧
      (∀ q : Fin Q.paths.length, Q.paths[q].last = (P (jLast q)).first) ∧
      let sel : Fin (2 * Q.paths.length) → Fin K := fun i =>
        if h : i.1 < Q.paths.length then jFirst ⟨i.1, h⟩
        else jLast ⟨i.1 - Q.paths.length, by omega⟩
      Function.Injective sel ∧
      (∀ v, v ∈ Q.ends ↔ ∃ i : Fin (2 * Q.paths.length), v = (P (sel i)).first) := by
  classical
  obtain ⟨hcore_I, hQ_end_in_X⟩ :=
    T.ktw_4_5_termination_core hS hR hCyl arcChoice hK hs hN P hP_orth a₀_0 ha0_0_lt E_H
      hE_H_mem hE_H_av hQ hC hno_hit
  have hQ_end_f : ∀ q : Fin Q.paths.length, ∃ j : Fin K, Q.paths[q].first = (P j).first :=
    fun q => (hQ_end_in_X q).1
  have hQ_end_l : ∀ q : Fin Q.paths.length, ∃ j : Fin K, Q.paths[q].last = (P j).first :=
    fun q => (hQ_end_in_X q).2
  choose jFirst hjFirst using hQ_end_f
  choose jLast hjLast using hQ_end_l
  let sel : Fin (2 * Q.paths.length) → Fin K := fun i =>
    if h : i.1 < Q.paths.length then jFirst ⟨i.1, h⟩
    else jLast ⟨i.1 - Q.paths.length, by omega⟩
  have hf_inj : Function.Injective (fun j : Fin K => (P j).first) := fun j₁ j₂ heq => by
    by_contra hne
    dsimp only at heq
    exact Set.disjoint_left.mp (hP_disj j₁ j₂ hne) (path_first_mem (hP_orth j₁).1.1.1)
      (heq ▸ path_first_mem (hP_orth j₂).1.1.1)
  have hQ_pair := hQ.isCrookedPairing hC
  have hsel_inj : Function.Injective sel := by
    intro i₁ i₂ heq
    have hfeq : (P (sel i₁)).first = (P (sel i₂)).first := congrArg (fun j => (P j).first) heq
    have hpe_nd := hQ_pair.1.1
    rw [pairEnds, List.nodup_flatMap] at hpe_nd
    have hpw := List.pairwise_iff_getElem.mp hpe_nd.2
    have hdisj_q : ∀ q₁ q₂ : Fin Q.paths.length, q₁ ≠ q₂ →
        ∀ v ∈ [Q.paths[q₁].first, Q.paths[q₁].last], v ∉ [Q.paths[q₂].first, Q.paths[q₂].last] := by
      intro q₁ q₂ hne v hv1 hv2
      have hlen_m : (Q.paths.map fun X => (X.first, X.last)).length = Q.paths.length := List.length_map _
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hpw q₁.1 q₂.1 (by rw [hlen_m]; exact q₁.2) (by rw [hlen_m]; exact q₂.2) hlt
          (by simpa [List.getElem_map] using hv1) (by simpa [List.getElem_map] using hv2)
      · exact hpw q₂.1 q₁.1 (by rw [hlen_m]; exact q₂.2) (by rw [hlen_m]; exact q₁.2) hgt
          (by simpa [List.getElem_map] using hv2) (by simpa [List.getElem_map] using hv1)
    by_cases h1 : i₁.1 < Q.paths.length <;> by_cases h2 : i₂.1 < Q.paths.length
    · simp only [sel, dif_pos h1, dif_pos h2] at hfeq
      let q1 : Fin Q.paths.length := ⟨i₁.1, h1⟩
      let q2 : Fin Q.paths.length := ⟨i₂.1, h2⟩
      have heq' : Q.paths[q1].first = Q.paths[q2].first :=
        (hjFirst q1).trans (hfeq.trans (hjFirst q2).symm)
      by_contra hne
      exact hdisj_q q1 q2 (fun h => hne (Fin.ext (congrArg (Fin.val : Fin Q.paths.length → ℕ) h)))
        Q.paths[q1].first List.mem_cons_self (by rw [heq']; exact List.mem_cons_self)
    · simp only [sel, dif_pos h1, dif_neg h2] at hfeq
      let q1 : Fin Q.paths.length := ⟨i₁.1, h1⟩
      let q2 : Fin Q.paths.length := ⟨i₂.1 - Q.paths.length, by omega⟩
      have heq' : Q.paths[q1].first = Q.paths[q2].last :=
        (hjFirst q1).trans (hfeq.trans (hjLast q2).symm)
      by_cases hqq : q1 = q2
      · have hPeq : Q.paths[q2] = Q.paths[q1] := congrArg (fun x : Fin Q.paths.length => Q.paths[x]) hqq.symm
        rw [hPeq] at heq'
        exact (hQ_pair.1.fst_ne_snd (List.mem_map.mpr ⟨_, List.getElem_mem q1.2, rfl⟩) heq').elim
      · exact (hdisj_q q1 q2 hqq Q.paths[q1].first List.mem_cons_self
          (by rw [heq']; exact List.mem_cons_of_mem _ List.mem_cons_self)).elim
    · simp only [sel, dif_neg h1, dif_pos h2] at hfeq
      let q1 : Fin Q.paths.length := ⟨i₁.1 - Q.paths.length, by omega⟩
      let q2 : Fin Q.paths.length := ⟨i₂.1, h2⟩
      have heq' : Q.paths[q1].last = Q.paths[q2].first :=
        (hjLast q1).trans (hfeq.trans (hjFirst q2).symm)
      by_cases hqq : q1 = q2
      · have hPeq : Q.paths[q1] = Q.paths[q2] := congrArg (fun x : Fin Q.paths.length => Q.paths[x]) hqq
        rw [hPeq] at heq'
        exact (hQ_pair.1.fst_ne_snd (List.mem_map.mpr ⟨_, List.getElem_mem q2.2, rfl⟩) heq'.symm).elim
      · exact (hdisj_q q1 q2 hqq Q.paths[q1].last (List.mem_cons_of_mem _ List.mem_cons_self)
          (by rw [heq']; exact List.mem_cons_self)).elim
    · simp only [sel, dif_neg h1, dif_neg h2] at hfeq
      let q1 : Fin Q.paths.length := ⟨i₁.1 - Q.paths.length, by omega⟩
      let q2 : Fin Q.paths.length := ⟨i₂.1 - Q.paths.length, by omega⟩
      have heq' : Q.paths[q1].last = Q.paths[q2].last :=
        (hjLast q1).trans (hfeq.trans (hjLast q2).symm)
      by_contra hne
      exact hdisj_q q1 q2
        (fun h => hne (Fin.ext (by have := congrArg (Fin.val : Fin Q.paths.length → ℕ) h; dsimp only [q1, q2] at this; omega)))
        Q.paths[q1].last (List.mem_cons_of_mem _ List.mem_cons_self)
        (by rw [heq']; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hends_iff : ∀ v, v ∈ Q.ends ↔ ∃ i : Fin (2 * Q.paths.length), v = (P (sel i)).first := by
    intro v; constructor
    · intro hv
      rw [Transaction.ends, List.mem_flatMap] at hv
      rcases hv with ⟨X, hX, hvX⟩
      rcases List.mem_iff_getElem.mp hX with ⟨q, hq, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hvX
      rcases hvX with rfl | rfl
      · exact ⟨⟨q, by omega⟩, by simp only [sel, dif_pos hq]; exact hjFirst ⟨q, hq⟩⟩
      · exact ⟨⟨Q.paths.length + q, by omega⟩, by
          simp only [sel, dif_neg (show ¬ Q.paths.length + q < Q.paths.length by omega),
            Nat.add_sub_cancel_left]
          exact hjLast ⟨q, hq⟩⟩
    · rintro ⟨i, rfl⟩
      rw [Transaction.ends, List.mem_flatMap]
      by_cases hi : i.1 < Q.paths.length
      · refine ⟨Q.paths[i.1]'hi, List.getElem_mem hi, ?_⟩
        simp only [sel, dif_pos hi, List.mem_cons]; left; exact (hjFirst ⟨i.1, hi⟩).symm
      · refine ⟨Q.paths[i.1 - Q.paths.length]'(by omega), List.getElem_mem _, ?_⟩
        simp only [sel, dif_neg hi, List.mem_cons]; right; left; exact (hjLast ⟨i.1 - Q.paths.length, by omega⟩).symm
  exact ⟨jFirst, jLast, hcore_I, hjFirst, hjLast, hsel_inj, hends_iff⟩

/-- Helper 2a for `ktw_4_5_termination`: strict-prefix edge incidence on `(P j)[0 .. a0L j)`. -/
private theorem ktw_4_5_termination_inc_strict {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {K s : ℕ} (hK : 1 ≤ K) (hs : K + 1 ≤ s)
    {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (P : Fin K → Path)
    (hP_orth : ∀ j : Fin K, T.IsOrthogonal arcChoice (by omega)
      (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C (P j))
    (hP_disj : ∀ j₁ j₂ : Fin K, j₁ ≠ j₂ →
      Disjoint {v | v ∈ (P j₁).verts} {v | v ∈ (P j₂).verts})
    (a₀_0 : Fin K → ℕ) (ha0_0_lt : ∀ j : Fin K, a₀_0 j < (P j).verts.length)
    (E_H : Finset (Fin S.graph.m))
    (hE_H_mem : ∀ e : Fin S.graph.m, e ∈ E_H ↔
      (∃ k : Fin K, e.1 ∈ (C ⟨k.1, by omega⟩).edges) ∨
      (∃ j : Fin K, e.1 ∈ ((P j).subpath 0 (a₀_0 j)).edges))
    (hE_H_av : ∀ e ∈ E_H, e.1 ∉ (R.cells[R.center]'hCyl.1).edges)
    {Q : Transaction} (hQ : Q.IsTransaction S) (hC : Q.IsCrooked S.sites)
    (hcore_I : ∀ q : Fin Q.paths.length,
      (∀ v ∈ (unhookedCore S.graph E_H Q.paths[q]).verts,
        v ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded ⟨K - 1, by omega⟩) (hN.avoids_center ⟨K - 1, by omega⟩))).verts) ∧
      (∀ e ∈ (unhookedCore S.graph E_H Q.paths[q]).edges,
        e ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded ⟨K - 1, by omega⟩) (hN.avoids_center ⟨K - 1, by omega⟩))).edges))
    (a0L a1L : Fin K → ℕ)
    (ha01L : ∀ j : Fin K, a0L j ≤ a1L j)
    (ha1ltL : ∀ j : Fin K, a1L j < (P j).verts.length)
    (haVL : ∀ j : Fin K, ∀ t : Fin (P j).verts.length,
      (P j).verts[t] ∈ (C ⟨K - 1, by omega⟩).verts ↔ a0L j ≤ t.1 ∧ t.1 ≤ a1L j) :
    ∀ (q : Fin Q.paths.length) (j : Fin K) (m : ℕ) (hm : m < a0L j)
      (e : ℕ) (heQ : e ∈ Q.paths[q].edges) (he_lt : e < S.graph.m) (w : ℕ),
      Joins (S.graph.edge ⟨e, he_lt⟩) ((P j).verts[m]'(by have := ha01L j; have := ha1ltL j; omega)) w →
      (e = (P j).edges[m]'(by have := (hP_orth j).1.1.2.2.1; have := ha01L j; have := ha1ltL j; omega) ∧
        w = (P j).verts[m + 1]'(by have := ha01L j; have := ha1ltL j; omega)) ∨
      (0 < m ∧ e = (P j).edges[m - 1]'(by have := (hP_orth j).1.1.2.2.1; have := ha01L j; have := ha1ltL j; omega) ∧
        w = (P j).verts[m - 1]'(by have := ha01L j; have := ha1ltL j; omega)) := by
  classical
  let k_last : Fin s := ⟨K - 1, by omega⟩
  let Γ_last := T.fullTrace hR (hN.grounded k_last) (hN.avoids_center k_last)
  have hΓ_last := T.fullTrace_isCycle hR (hN.grounded k_last) (hN.avoids_center k_last)
  have hpart_last := T.inner_outer_partition hR hCyl arcChoice hΓ_last (hN.separates k_last)
  have hQ_ne : ∀ q : Fin Q.paths.length, (outEdgeIdxSet S.graph E_H Q.paths[q]).Nonempty := fun q => by
    obtain ⟨ec, hec_m, hec_c⟩ := T.ktw_lemma_4_4 hS hR hCyl hQ hC _ (List.getElem_mem q.2)
    exact outEdgeIdxSet_nonempty_of_exists hec_m fun h hE => hE_H_av ⟨ec, h⟩ hE hec_c
  have hstrict_not_I : ∀ (j : Fin K) (m : ℕ) (hm : m < a0L j),
      (P j).verts[m]'(by have := ha01L j; have := ha1ltL j; omega) ∉ (T.innerSubgraph arcChoice Γ_last).verts := by
    intro j m hm
    have hpref := T.path_prefix_in_outer hR hCyl arcChoice hΓ_last (hN.separates k_last)
      (hP_orth j).1.1 (hpart_last.2.2.2.2.2.2.1 _ (hP_orth j).1.2.1)
      (show a0L j < (P j).verts.length by have := ha01L j; have := ha1ltL j; omega)
      (fun t ht htr => by
        have hmemC := T.trackNodes_fullTrace_subset hR (hN.grounded k_last) (hN.avoids_center k_last) htr
        have := (haVL j ⟨t, by have := ha01L j; have := ha1ltL j; omega⟩).mp hmemC
        dsimp only at this; omega)
    exact hpref.2.2 m hm
  have hstrict_not_ring : ∀ (j : Fin K) (m : ℕ) (hm : m < a0L j) (r : Fin K),
      (P j).verts[m]'(by have := ha01L j; have := ha1ltL j; omega) ∉ (C ⟨r.1, by omega⟩).verts := by
    intro j m hm r hmemC
    by_cases hr : r.1 = K - 1
    · have hreq : (⟨r.1, by omega⟩ : Fin s) = k_last := Fin.ext hr
      rw [hreq] at hmemC
      have := (haVL j ⟨m, by have := ha01L j; have := ha1ltL j; omega⟩).mp hmemC
      dsimp only at this; omega
    · have hsep_r := T.lemma_10_3_part1 hR hCyl arcChoice hN
        (show (⟨r.1, by omega⟩ : Fin s) < k_last from Fin.mk_lt_mk.mpr (by omega))
      have hpref := T.path_prefix_in_outer hR hCyl arcChoice hΓ_last (hN.separates k_last)
        (hP_orth j).1.1 (hpart_last.2.2.2.2.2.2.1 _ (hP_orth j).1.2.1)
        (show a0L j < (P j).verts.length by have := ha01L j; have := ha1ltL j; omega)
        (fun t ht htr => by
          have hmemC' := T.trackNodes_fullTrace_subset hR (hN.grounded k_last) (hN.avoids_center k_last) htr
          have := (haVL j ⟨t, by have := ha01L j; have := ha1ltL j; omega⟩).mp hmemC'
          dsimp only at this; omega)
      exact Set.disjoint_left.mp hsep_r.1 (Or.inr hmemC) (Or.inl (hpref.1 m (le_of_lt hm)))
  intro q j m hm e heQ he_lt w hJ
  have hP_in : Q.paths[q].IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    (hQ.1 _ (List.getElem_mem q.2)).1
  have he_not_I : e ∉ (T.innerSubgraph arcChoice Γ_last).edges := fun heI => by
    obtain ⟨_, h1, h2⟩ := hpart_last.1.2 e heI
    have hvm_I : (P j).verts[m]'(by have := ha01L j; have := ha1ltL j; omega) ∈
        (T.innerSubgraph arcChoice Γ_last).verts := by
      rcases hJ with ⟨ha, _⟩ | ⟨_, ha⟩; exact ha ▸ h1; exact ha ▸ h2
    exact hstrict_not_I j m hm hvm_I
  rcases List.mem_iff_getElem.mp heQ with ⟨t, ht, rfl⟩
  have hne := hQ_ne q
  have hnot_core : ¬ (unhookLo S.graph E_H Q.paths[q] hne ≤ t ∧ t ≤ unhookHi S.graph E_H Q.paths[q] hne) := by
    rintro ⟨h1, h2⟩
    have hm_c : Q.paths[q].edges[t]'ht ∈ (unhookedCore S.graph E_H Q.paths[q]).edges := by
      simp only [unhookedCore, dif_pos hne]
      exact (Path.mem_subpath_edges_iff (by have := unhookLo_le_hi hne; omega)
        (by have := unhookHi_lt_edges hne; omega) _).mpr ⟨t, h1, by omega, ht, rfl⟩
    exact he_not_I ((hcore_I q).2 _ hm_c)
  have hE : ⟨Q.paths[q].edges[t]'ht, he_lt⟩ ∈ E_H := by
    by_cases hlt : t < unhookLo S.graph E_H Q.paths[q] hne
    · exact (edge_in_E_of_lt_unhookLo hP_in hne hlt).2
    · exact (edge_in_E_of_gt_unhookHi hP_in hne (by omega) ht).2
  rcases (hE_H_mem ⟨_, he_lt⟩).mp hE with ⟨r, hr⟩ | ⟨j', hj'⟩
  · exfalso
    rcases List.mem_iff_getElem.mp hr with ⟨idx_c, hidx_c, heq_c⟩
    have hC_in := (hN.grounded ⟨r.1, by omega⟩).1
    have hJc := (hC_in.2.2.2.2.2 ⟨idx_c, hidx_c⟩).2
    have hC_el := hC_in.2.1
    rw [List.getD_eq_getElem _ _ (by omega : idx_c < (C ⟨r.1, by omega⟩).verts.length),
        List.getD_eq_getElem _ _ (Nat.mod_lt _ hC_in.1)] at hJc
    have hedge_eq : S.graph.edge ⟨(C ⟨r.1, by omega⟩).edges[idx_c]'hidx_c, (hC_in.2.2.2.2.2 ⟨idx_c, hidx_c⟩).1⟩ =
        S.graph.edge ⟨Q.paths[q].edges[t]'ht, he_lt⟩ := by congr 1; exact Fin.ext heq_c
    simp only [Fin.getElem_fin] at hJc
    rw [hedge_eq] at hJc
    have hvm_C : (P j).verts[m]'(by have := ha01L j; have := ha1ltL j; omega) ∈ (C ⟨r.1, by omega⟩).verts := by
      rcases hJ with ⟨a1, _⟩ | ⟨_, a1⟩ <;> rcases hJc with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · exact (a1.symm.trans b1) ▸ List.getElem_mem _
      · exact (a1.symm.trans b1) ▸ List.getElem_mem _
      · exact (a1.symm.trans b2) ▸ List.getElem_mem _
      · exact (a1.symm.trans b2) ▸ List.getElem_mem _
    exact hstrict_not_ring j m hm r hvm_C
  · rcases (Path.mem_subpath_edges_iff (Nat.zero_le _)
        (by have := (hP_orth j').1.1.2.2.1; have := ha0_0_lt j'; omega) _).mp hj' with
      ⟨s_idx, _, _, hs_lt, heq_s⟩
    have hPj' := (hP_orth j').1.1
    have hJs := (hPj'.2.2.2.2 ⟨s_idx, hs_lt⟩).2.2
    have hPj'_el := hPj'.2.2.1
    rw [List.getD_eq_getElem _ _ (by omega : s_idx < (P j').verts.length),
        List.getD_eq_getElem _ _ (by omega : s_idx + 1 < (P j').verts.length)] at hJs
    have hedge_eq : S.graph.edge ⟨(P j').edges[s_idx]'hs_lt, (hPj'.2.2.2.2 ⟨s_idx, hs_lt⟩).1⟩ =
        S.graph.edge ⟨Q.paths[q].edges[t]'ht, he_lt⟩ := by congr 1; exact Fin.ext heq_s
    simp only [Fin.getElem_fin] at hJs
    rw [hedge_eq] at hJs
    have hvm_j' : (P j).verts[m]'(by have := ha01L j; have := ha1ltL j; omega) ∈ (P j').verts := by
      rcases hJ with ⟨a1, _⟩ | ⟨_, a1⟩ <;> rcases hJs with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · exact (a1.symm.trans b1) ▸ List.getElem_mem _
      · exact (a1.symm.trans b1) ▸ List.getElem_mem _
      · exact (a1.symm.trans b2) ▸ List.getElem_mem _
      · exact (a1.symm.trans b2) ▸ List.getElem_mem _
    have hj_eq : j' = j := by
      by_contra hne'
      exact Set.disjoint_left.mp (hP_disj j j' (Ne.symm hne')) (List.getElem_mem _) hvm_j'
    subst hj_eq
    have heq_s' : (P j').edges[s_idx]'hs_lt = Q.paths[q].edges[t]'ht := heq_s
    rw [← heq_s']
    have hJs_orig : Joins (S.graph.edge ⟨Q.paths[q].edges[t]'ht, he_lt⟩)
        ((P j').verts[s_idx]'(by omega)) ((P j').verts[s_idx + 1]'(by omega)) := hJs
    rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hJs_orig with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · have hm_eq := (List.Nodup.getElem_inj_iff hPj'.2.1).mp (h1.symm.trans g1)
      subst hm_eq; exact Or.inl ⟨rfl, h2.symm.trans g2⟩
    · have hm_eq := (List.Nodup.getElem_inj_iff hPj'.2.1).mp (h1.symm.trans g1)
      have hse : s_idx = m - 1 := by omega
      subst hse; refine Or.inr ⟨by omega, rfl, ?_⟩
      convert h2.symm.trans g2 using 2
    · have hm_eq := (List.Nodup.getElem_inj_iff hPj'.2.1).mp (h2.symm.trans g2)
      have hse : s_idx = m - 1 := by omega
      subst hse; refine Or.inr ⟨by omega, rfl, ?_⟩
      convert h1.symm.trans g1 using 2
    · have hm_eq := (List.Nodup.getElem_inj_iff hPj'.2.1).mp (h2.symm.trans g2)
      subst hm_eq; exact Or.inl ⟨rfl, h1.symm.trans g1⟩

/-- Helper 2 for `ktw_4_5_termination`: strict-prefix forcing and avoidance along the radial paths
`P` outside the outer working cycle `C (K - 1)`. -/
private theorem ktw_4_5_termination_forcing {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {K s : ℕ} (hK : 1 ≤ K) (hs : K + 1 ≤ s)
    {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (P : Fin K → Path)
    (hP_orth : ∀ j : Fin K, T.IsOrthogonal arcChoice (by omega)
      (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C (P j))
    (hP_disj : ∀ j₁ j₂ : Fin K, j₁ ≠ j₂ →
      Disjoint {v | v ∈ (P j₁).verts} {v | v ∈ (P j₂).verts})
    (a₀_0 : Fin K → ℕ) (ha0_0_lt : ∀ j : Fin K, a₀_0 j < (P j).verts.length)
    (E_H : Finset (Fin S.graph.m))
    (hE_H_mem : ∀ e : Fin S.graph.m, e ∈ E_H ↔
      (∃ k : Fin K, e.1 ∈ (C ⟨k.1, by omega⟩).edges) ∨
      (∃ j : Fin K, e.1 ∈ ((P j).subpath 0 (a₀_0 j)).edges))
    (hE_H_av : ∀ e ∈ E_H, e.1 ∉ (R.cells[R.center]'hCyl.1).edges)
    {Q : Transaction} (hQ : Q.IsTransaction S) (hC : Q.IsCrooked S.sites)
    (jFirst jLast : Fin Q.paths.length → Fin K)
    (hcore_I : ∀ q : Fin Q.paths.length,
      (∀ v ∈ (unhookedCore S.graph E_H Q.paths[q]).verts,
        v ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded ⟨K - 1, by omega⟩) (hN.avoids_center ⟨K - 1, by omega⟩))).verts) ∧
      (∀ e ∈ (unhookedCore S.graph E_H Q.paths[q]).edges,
        e ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded ⟨K - 1, by omega⟩) (hN.avoids_center ⟨K - 1, by omega⟩))).edges))
    (hjFirst : ∀ q : Fin Q.paths.length, Q.paths[q].first = (P (jFirst q)).first)
    (hjLast : ∀ q : Fin Q.paths.length, Q.paths[q].last = (P (jLast q)).first) :
    let k_out : Fin s := ⟨K, by omega⟩
    let Γ_out := T.fullTrace hR (hN.grounded k_out) (hN.avoids_center k_out)
    ∃ (a0L : Fin K → ℕ) (ha0L : ∀ j : Fin K, a0L j < (P j).verts.length),
      (∀ (q : Fin Q.paths.length) (P_q : Path) (j : Fin K),
        P_q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} →
        (∀ e ∈ P_q.edges, e ∈ Q.paths[q].edges) →
        P_q.first = (P j).first → P_q.last ≠ (P j).first → P_q.last ∈ S.sites →
        (∀ m (hm : m ≤ a0L j), ∃ hqm : m < P_q.verts.length,
          P_q.verts[m]'hqm = (P j).verts[m]'(by have := ha0L j; omega)) ∧
        (∀ m (hm : m < a0L j), ∃ hqm : m < P_q.edges.length,
          P_q.edges[m]'hqm = (P j).edges[m]'(by have := (hP_orth j).1.1.2.2.1; have := ha0L j; omega))) ∧
      (∀ (j : Fin K) (t : ℕ) (ht : t < (P j).verts.length), a0L j ≤ t →
        (P j).verts[t]'ht ∉ (T.outerSubgraph arcChoice Γ_out).verts) ∧
      (∀ (j : Fin K) (t : ℕ) (ht : t < (P j).edges.length), a0L j ≤ t →
        (P j).edges[t]'ht ∉ (T.outerSubgraph arcChoice Γ_out).edges) ∧
      (∀ (q : Fin Q.paths.length) (j : Fin K),
        j ≠ jFirst q → j ≠ jLast q → ∀ m (hm : m < a0L j),
        (P j).verts[m]'(by have := ha0L j; omega) ∉ Q.paths[q].verts) := by
  classical
  let k_last : Fin s := ⟨K - 1, by omega⟩
  let k_out : Fin s := ⟨K, by omega⟩
  let Γ_last := T.fullTrace hR (hN.grounded k_last) (hN.avoids_center k_last)
  let Γ_out := T.fullTrace hR (hN.grounded k_out) (hN.avoids_center k_out)
  have hΓ_last := T.fullTrace_isCycle hR (hN.grounded k_last) (hN.avoids_center k_last)
  have hΓ_out := T.fullTrace_isCycle hR (hN.grounded k_out) (hN.avoids_center k_out)
  have hpart_last := T.inner_outer_partition hR hCyl arcChoice hΓ_last (hN.separates k_last)
  have hpart_out := T.inner_outer_partition hR hCyl arcChoice hΓ_out (hN.separates k_out)
  have hsep_lo := T.lemma_10_3_part1 hR hCyl arcChoice hN (show k_last < k_out from Fin.mk_lt_mk.mpr (by omega))
  have hQ_ne : ∀ q : Fin Q.paths.length, (outEdgeIdxSet S.graph E_H Q.paths[q]).Nonempty := fun q => by
    obtain ⟨ec, hec_m, hec_c⟩ := T.ktw_lemma_4_4 hS hR hCyl hQ hC _ (List.getElem_mem q.2)
    exact outEdgeIdxSet_nonempty_of_exists hec_m fun h hE => hE_H_av ⟨ec, h⟩ hE hec_c
  have hQ_pair := hQ.isCrookedPairing hC
  have hf_inj : Function.Injective (fun j : Fin K => (P j).first) := fun j₁ j₂ heq => by
    by_contra hne
    dsimp only at heq
    exact Set.disjoint_left.mp (hP_disj j₁ j₂ hne) (path_first_mem (hP_orth j₁).1.1.1)
      (heq ▸ path_first_mem (hP_orth j₂).1.1.1)
  have ha_last : ∀ j : Fin K, ∃ a₀ a₁ : ℕ, a₀ ≤ a₁ ∧ a₁ < (P j).verts.length ∧
      (∀ t : Fin (P j).verts.length, (P j).verts[t] ∈ (C k_last).verts ↔ a₀ ≤ t.1 ∧ t.1 ≤ a₁) := fun j => by
    obtain ⟨x, y, h1, h2, h3, _⟩ := (hP_orth j).2 k_last; exact ⟨x, y, h1, h2, h3⟩
  choose a0L a1L ha01L ha1ltL haVL using ha_last
  have hQ_inc_strict := T.ktw_4_5_termination_inc_strict hS hR hCyl arcChoice hK hs hN P hP_orth
    hP_disj a₀_0 ha0_0_lt E_H hE_H_mem hE_H_av hQ hC hcore_I a0L a1L ha01L ha1ltL haVL
  -- Forward/backward forcing along `(P j)[0 .. a0L j]` for every `Q.paths[q]`!
  have hfwd : ∀ (q : Fin Q.paths.length) (P_q : Path) (j : Fin K),
      P_q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} →
      (∀ e ∈ P_q.edges, e ∈ Q.paths[q].edges) →
      P_q.first = (P j).first → P_q.last ≠ (P j).first → P_q.last ∈ S.sites →
      (∀ m (hm : m ≤ a0L j), ∃ hqm : m < P_q.verts.length,
        P_q.verts[m]'hqm = (P j).verts[m]'(by have := ha01L j; have := ha1ltL j; omega)) ∧
      (∀ m (hm : m < a0L j), ∃ hqm : m < P_q.edges.length,
        P_q.edges[m]'hqm = (P j).edges[m]'(by have := (hP_orth j).1.1.2.2.1; have := ha01L j; have := ha1ltL j; omega)) := by
    intro q P_q j hPq hPq_e hPqf hPql hlast_S
    have hEL_q := hPq.2.2.1
    have hEL_j := (hP_orth j).1.1.2.2.1
    have hlt_j : a0L j < (P j).verts.length := by have := ha01L j; have := ha1ltL j; omega
    have hV : ∀ m (hm : m ≤ a0L j), ∃ hqm : m < P_q.verts.length, P_q.verts[m]'hqm = (P j).verts[m]'(by omega) := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm
        cases m with
        | zero =>
          have hp := List.length_pos_of_ne_nil hPq.1
          exact ⟨hp, (path_first_eq_getElem0 hp).trans (hPqf.trans (path_first_eq_getElem0 (List.length_pos_of_ne_nil (hP_orth j).1.1.1)).symm)⟩
        | succ m =>
          obtain ⟨hqm, hvm⟩ := ih m (by omega) (by omega)
          have hm1 : m + 1 < P_q.verts.length := by
            by_contra hge
            have hlast_eq : P_q.verts[m]'hqm = P_q.last := by
              have : m = P_q.verts.length - 1 := by omega
              subst this; exact path_last_eq_getElem (by omega)
            cases m with
            | zero => exact hPql (hlast_eq.symm.trans (path_first_eq_getElem0 hqm |>.trans hPqf))
            | succ m' =>
              have hinner : (P j).verts[m' + 1]'(by omega) ∈ (P j).inner := by
                rw [Path.mem_inner_iff (hP_orth j).1.1.2.1 (hP_orth j).1.1.1]
                refine ⟨List.getElem_mem _, ?_, ?_⟩
                · intro h; rw [← path_first_eq_getElem0 (List.length_pos_of_ne_nil (hP_orth j).1.1.1)] at h
                  have := (List.Nodup.getElem_inj_iff (hP_orth j).1.1.2.1).mp h; omega
                · intro h; rw [← path_last_eq_getElem (List.length_pos_of_ne_nil (hP_orth j).1.1.1)] at h
                  have := (List.Nodup.getElem_inj_iff (hP_orth j).1.1.2.1).mp h; omega
              exact (hP_orth j).1.2.2.2 _ hinner (hvm ▸ hlast_eq.symm ▸ hlast_S)
          have hJ := (hPq.2.2.2.2 ⟨m, by omega⟩).2.2
          dsimp only at hJ
          rw [List.getD_eq_getElem _ _ hqm, List.getD_eq_getElem _ _ hm1, hvm] at hJ
          rcases hQ_inc_strict q j m (by omega) _ (hPq_e _ (List.getElem_mem (by omega)))
              (hPq.2.2.2.2 ⟨m, by omega⟩).1 _ hJ with ⟨_, hw⟩ | ⟨hmpos, _, hw⟩
          · exact ⟨hm1, hw⟩
          · exfalso
            obtain ⟨hqm1, hvm1⟩ := ih (m - 1) (by omega) (by omega)
            have := (List.Nodup.getElem_inj_iff hPq.2.1).mp (hw.trans hvm1.symm)
            omega
    refine ⟨hV, fun m hm => ?_⟩
    obtain ⟨hqm, hvm⟩ := hV m (le_of_lt hm)
    obtain ⟨hqm1, hvm1⟩ := hV (m + 1) (by omega)
    have hme : m < P_q.edges.length := by omega
    have hJ := (hPq.2.2.2.2 ⟨m, hme⟩).2.2
    dsimp only at hJ
    rw [List.getD_eq_getElem _ _ hqm, List.getD_eq_getElem _ _ hqm1, hvm] at hJ
    rcases hQ_inc_strict q j m hm _ (hPq_e _ (List.getElem_mem hme)) (hPq.2.2.2.2 ⟨m, hme⟩).1 _ hJ with
      ⟨he, _⟩ | ⟨hmpos, _, hw⟩
    · exact ⟨hme, he⟩
    · exfalso
      have := (List.Nodup.getElem_inj_iff (hP_orth j).1.1.2.1).mp (hvm1.symm.trans hw)
      omega
  -- Every vertex `(P j).verts[t]` (`t ≥ a0L j`) and edge `(P j).edges[t]` (`t ≥ a0L j`) lies OUTSIDE `O_K`!
  have hP_ge_not_out : ∀ (j : Fin K) (t : ℕ) (ht : t < (P j).verts.length), a0L j ≤ t →
      (P j).verts[t]'ht ∉ (T.outerSubgraph arcChoice Γ_out).verts := by
    intro j t ht hge hvO
    by_cases hle : t ≤ a1L j
    · have hvC := (haVL j ⟨t, ht⟩).mpr ⟨hge, hle⟩
      exact Set.disjoint_left.mp hsep_lo.1 (Or.inr hvC) (Or.inl hvO)
    · have hsuf := T.path_suffix_in_inner hR hCyl arcChoice hΓ_last (hN.separates k_last)
        (hP_orth j).1.1 ((hN.fullTrace_inner_mono arcChoice (show (⟨0, by omega⟩ : Fin s) ≤ k_last from Fin.mk_le_mk.mpr (Nat.zero_le _))).1 (hP_orth j).1.2.2.1)
        (ha1ltL j) (fun k hk hgt htr => by
          have hvC := T.trackNodes_fullTrace_subset hR (hN.grounded k_last) (hN.avoids_center k_last) htr
          have := (haVL j ⟨k, hk⟩).mp hvC; dsimp only at this; omega)
      exact Set.disjoint_left.mp hsep_lo.1 (Or.inl (hsuf.1 t ht (by omega))) (Or.inl hvO)
  have hP_ge_edge_not_out : ∀ (j : Fin K) (t : ℕ) (ht : t < (P j).edges.length), a0L j ≤ t →
      (P j).edges[t]'ht ∉ (T.outerSubgraph arcChoice Γ_out).edges := by
    intro j t ht hge heO
    obtain ⟨_, h1, h2⟩ := hpart_out.2.1.2 _ heO
    have hPj := (hP_orth j).1.1
    have hEL := hPj.2.2.1
    have hJ := (hPj.2.2.2.2 ⟨t, ht⟩).2.2
    dsimp only at hJ
    rw [List.getD_eq_getElem _ _ (by omega : t < (P j).verts.length),
        List.getD_eq_getElem _ _ (by omega : t + 1 < (P j).verts.length)] at hJ
    have hvt_O : (P j).verts[t]'(by omega) ∈ (T.outerSubgraph arcChoice Γ_out).verts := by
      rcases hJ with ⟨ha, _⟩ | ⟨_, hb⟩; exact ha ▸ h1; exact hb ▸ h2
    exact hP_ge_not_out j t (by omega) hge hvt_O
  have hQ_avoids_other_strict : ∀ (q : Fin Q.paths.length) (j : Fin K),
      j ≠ jFirst q → j ≠ jLast q → ∀ m (hm : m < a0L j),
      (P j).verts[m]'(by have := ha01L j; have := ha1ltL j; omega) ∉ Q.paths[q].verts := by
    intro q j hjf hjl m
    induction m with
    | zero =>
      intro hm hmem
      have hP_in : Q.paths[q].IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
        (hQ.1 _ (List.getElem_mem q.2)).1
      rcases List.mem_iff_getElem.mp hmem with ⟨idx, hidx, heq⟩
      have hne0 : idx ≠ 0 := fun h0 => by
        subst h0
        have h1 := heq.symm.trans ((path_first_eq_getElem0 hidx).trans (hjFirst q))
        have h2 := (path_first_eq_getElem0 (List.length_pos_of_ne_nil (hP_orth j).1.1.1)).symm.trans h1
        exact hjf (hf_inj h2)
      have hne_end : idx ≠ Q.paths[q].verts.length - 1 := fun hl => by
        have h1 : Q.paths[q].verts[idx]'hidx = Q.paths[q].last := by
          have : Q.paths[q].verts[idx]'hidx = Q.paths[q].verts[Q.paths[q].verts.length - 1]'(by omega) := by congr 1
          exact this.trans (path_last_eq_getElem (by omega))
        have h2 := (path_first_eq_getElem0 (List.length_pos_of_ne_nil (hP_orth j).1.1.1)).symm.trans (heq.symm.trans (h1.trans (hjLast q)))
        exact hjl (hf_inj h2)
      have hEL := hP_in.2.2.1
      have hJ1 := (hP_in.2.2.2.2 ⟨idx - 1, by omega⟩).2.2
      have hJ2 := (hP_in.2.2.2.2 ⟨idx, by omega⟩).2.2
      dsimp only at hJ1 hJ2
      have hsub1 : idx - 1 + 1 = idx := by omega
      rw [hsub1, List.getD_eq_getElem _ _ (by omega : idx - 1 < Q.paths[q].verts.length),
          List.getD_eq_getElem _ _ hidx, heq] at hJ1
      rw [List.getD_eq_getElem _ _ hidx,
          List.getD_eq_getElem _ _ (by omega : idx + 1 < Q.paths[q].verts.length), heq] at hJ2
      have hJ1' : Joins (S.graph.edge ⟨Q.paths[q].edges[idx - 1]'(by omega), (hP_in.2.2.2.2 ⟨idx - 1, by omega⟩).1⟩)
          ((P j).verts[0]'(by have := ha01L j; have := ha1ltL j; omega))
          (Q.paths[q].verts[idx - 1]'(by omega)) := by
        rcases hJ1 with ⟨a, b⟩ | ⟨a, b⟩; exact Or.inr ⟨a, b⟩; exact Or.inl ⟨a, b⟩
      rcases hQ_inc_strict q j 0 hm _ (List.getElem_mem (by omega)) (hP_in.2.2.2.2 ⟨idx - 1, by omega⟩).1 _ hJ1' with
        ⟨_, hw1⟩ | ⟨h0, _, _⟩
      · rcases hQ_inc_strict q j 0 hm _ (List.getElem_mem (by omega)) (hP_in.2.2.2.2 ⟨idx, by omega⟩).1 _ hJ2 with
          ⟨_, hw2⟩ | ⟨h0, _, _⟩
        · have := (List.Nodup.getElem_inj_iff hP_in.2.1).mp (hw1.trans hw2.symm); omega
        · omega
      · omega
    | succ m ih =>
      intro hm hmem
      have hP_in : Q.paths[q].IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
        (hQ.1 _ (List.getElem_mem q.2)).1
      rcases List.mem_iff_getElem.mp hmem with ⟨idx, hidx, heq⟩
      have hinner_j : (P j).verts[m + 1]'(by have := ha01L j; have := ha1ltL j; omega) ∈ (P j).inner := by
        rw [Path.mem_inner_iff (hP_orth j).1.1.2.1 (hP_orth j).1.1.1]
        refine ⟨List.getElem_mem _, ?_, ?_⟩
        · intro h; rw [← path_first_eq_getElem0 (List.length_pos_of_ne_nil (hP_orth j).1.1.1)] at h
          have := (List.Nodup.getElem_inj_iff (hP_orth j).1.1.2.1).mp h; omega
        · intro h; rw [← path_last_eq_getElem (List.length_pos_of_ne_nil (hP_orth j).1.1.1)] at h
          have := (List.Nodup.getElem_inj_iff (hP_orth j).1.1.2.1).mp h
          have := ha01L j; have := ha1ltL j; omega
      have hnotS : (P j).verts[m + 1]'(by have := ha01L j; have := ha1ltL j; omega) ∉ S.sites :=
        (hP_orth j).1.2.2.2 _ hinner_j
      have hne0 : idx ≠ 0 := fun h0 => by
        subst h0
        have hf_s := hQ_pair.1.mem_sites (mem_pairEnds_iff.mpr ⟨_, List.mem_map.mpr ⟨_, List.getElem_mem q.2, rfl⟩, Or.inl rfl⟩)
        exact hnotS (heq.symm.trans (path_first_eq_getElem0 hidx) ▸ hf_s)
      have hne_end : idx ≠ Q.paths[q].verts.length - 1 := fun hl => by
        have hl_s := hQ_pair.1.mem_sites (mem_pairEnds_iff.mpr ⟨_, List.mem_map.mpr ⟨_, List.getElem_mem q.2, rfl⟩, Or.inr rfl⟩)
        have h1 : Q.paths[q].verts[idx]'hidx = Q.paths[q].last := by
          have : Q.paths[q].verts[idx]'hidx = Q.paths[q].verts[Q.paths[q].verts.length - 1]'(by omega) := by congr 1
          exact this.trans (path_last_eq_getElem (by omega))
        exact hnotS (heq.symm.trans h1 ▸ hl_s)
      have hEL := hP_in.2.2.1
      have hJ1 := (hP_in.2.2.2.2 ⟨idx - 1, by omega⟩).2.2
      have hJ2 := (hP_in.2.2.2.2 ⟨idx, by omega⟩).2.2
      dsimp only at hJ1 hJ2
      have hsub1 : idx - 1 + 1 = idx := by omega
      rw [hsub1, List.getD_eq_getElem _ _ (by omega : idx - 1 < Q.paths[q].verts.length),
          List.getD_eq_getElem _ _ hidx, heq] at hJ1
      rw [List.getD_eq_getElem _ _ hidx,
          List.getD_eq_getElem _ _ (by omega : idx + 1 < Q.paths[q].verts.length), heq] at hJ2
      have hJ1' : Joins (S.graph.edge ⟨Q.paths[q].edges[idx - 1]'(by omega), (hP_in.2.2.2.2 ⟨idx - 1, by omega⟩).1⟩)
          ((P j).verts[m + 1]'(by have := ha01L j; have := ha1ltL j; omega))
          (Q.paths[q].verts[idx - 1]'(by omega)) := by
        rcases hJ1 with ⟨a, b⟩ | ⟨a, b⟩; exact Or.inr ⟨a, b⟩; exact Or.inl ⟨a, b⟩
      rcases hQ_inc_strict q j (m + 1) hm _ (List.getElem_mem (by omega)) (hP_in.2.2.2.2 ⟨idx - 1, by omega⟩).1 _ hJ1' with
        ⟨_, hw1⟩ | ⟨_, _, hw1⟩
      · rcases hQ_inc_strict q j (m + 1) hm _ (List.getElem_mem (by omega)) (hP_in.2.2.2.2 ⟨idx, by omega⟩).1 _ hJ2 with
          ⟨_, hw2⟩ | ⟨_, _, hw2⟩
        · have := (List.Nodup.getElem_inj_iff hP_in.2.1).mp (hw1.trans hw2.symm); omega
        · exact ih (by omega) (by simpa only [Nat.add_sub_cancel] using hw2.symm ▸ List.getElem_mem _)
      · exact ih (by omega) (by simpa only [Nat.add_sub_cancel] using hw1.symm ▸ List.getElem_mem _)
  exact ⟨a0L, fun j => by have := ha01L j; have := ha1ltL j; omega, hfwd, hP_ge_not_out, hP_ge_edge_not_out, hQ_avoids_other_strict⟩

/-- Termination case of `[KTW, Lemma 4.5]`: if no unhooked core of `Q` meets the outer working
cycle `C (K - 1)`, then `Q`'s endpoints all lie in `{(P j).first}` and `Q` is coterminal with its
`2 * |Q|` selected radial paths on `O_K`. -/
private theorem ktw_4_5_termination {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {K s : ℕ} (hK : 1 ≤ K) (hs : K + 1 ≤ s)
    {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (P : Fin K → Path)
    (hP_orth : ∀ j : Fin K, T.IsOrthogonal arcChoice (by omega)
      (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C (P j))
    (hP_disj : ∀ j₁ j₂ : Fin K, j₁ ≠ j₂ →
      Disjoint {v | v ∈ (P j₁).verts} {v | v ∈ (P j₂).verts})
    (a₀_0 : Fin K → ℕ) (ha0_0_lt : ∀ j : Fin K, a₀_0 j < (P j).verts.length)
    (ha0_0_ge : ∀ j : Fin K, ∀ k : Fin K, ∀ t (ht : t < (P j).verts.length),
      (P j).verts[t]'ht ∈ (C ⟨k.1, by omega⟩).verts → t ≤ a₀_0 j ∨ k.1 = 0)
    (E_H : Finset (Fin S.graph.m))
    (hE_H_mem : ∀ e : Fin S.graph.m, e ∈ E_H ↔
      (∃ k : Fin K, e.1 ∈ (C ⟨k.1, by omega⟩).edges) ∨
      (∃ j : Fin K, e.1 ∈ ((P j).subpath 0 (a₀_0 j)).edges))
    (hE_H_av : ∀ e ∈ E_H, e.1 ∉ (R.cells[R.center]'hCyl.1).edges)
    {Q : Transaction} (hQ : Q.IsTransaction S) (hC : Q.IsCrooked S.sites)
    (hno_hit : ∀ q : Fin Q.paths.length, ∀ v ∈ (unhookedCore S.graph E_H Q.paths[q]).verts,
      v ∉ (C ⟨K - 1, by omega⟩).verts) :
    ∃ sel : Fin (2 * Q.paths.length) → Fin K,
      Function.Injective sel ∧
      (∀ v, v ∈ Q.ends ↔ ∃ i : Fin (2 * Q.paths.length), v = (P (sel i)).first) ∧
      IsCoterminal Q.paths (List.ofFn fun i : Fin (2 * Q.paths.length) => P (sel i))
        (T.outerSubgraph arcChoice
          (T.fullTrace hR (hN.grounded ⟨K, by omega⟩) (hN.avoids_center ⟨K, by omega⟩))) := by
  classical
  let k_last : Fin s := ⟨K - 1, by omega⟩
  let k_out : Fin s := ⟨K, by omega⟩
  let Γ_last := T.fullTrace hR (hN.grounded k_last) (hN.avoids_center k_last)
  let Γ_out := T.fullTrace hR (hN.grounded k_out) (hN.avoids_center k_out)
  have hsep_lo := T.lemma_10_3_part1 hR hCyl arcChoice hN (show k_last < k_out from Fin.mk_lt_mk.mpr (by omega))
  have hQ_ne : ∀ q : Fin Q.paths.length, (outEdgeIdxSet S.graph E_H Q.paths[q]).Nonempty := fun q => by
    obtain ⟨ec, hec_m, hec_c⟩ := T.ktw_lemma_4_4 hS hR hCyl hQ hC _ (List.getElem_mem q.2)
    exact outEdgeIdxSet_nonempty_of_exists hec_m fun h hE => hE_H_av ⟨ec, h⟩ hE hec_c
  have hQ_pair := hQ.isCrookedPairing hC
  obtain ⟨jFirst, jLast, hcore_I, hjFirst, hjLast, hsel_inj, hends_iff⟩ :=
    T.ktw_4_5_termination_ends hS hR hCyl arcChoice hK hs hN P hP_orth hP_disj a₀_0 ha0_0_lt
      E_H hE_H_mem hE_H_av hQ hC hno_hit
  let sel : Fin (2 * Q.paths.length) → Fin K := fun i =>
    if h : i.1 < Q.paths.length then jFirst ⟨i.1, h⟩
    else jLast ⟨i.1 - Q.paths.length, by omega⟩
  obtain ⟨a0L, ha0L_lt, hfwd, hP_ge_not_out, hP_ge_edge_not_out, hQ_avoids_other_strict⟩ :=
    T.ktw_4_5_termination_forcing hS hR hCyl arcChoice hK hs hN P hP_orth hP_disj a₀_0 ha0_0_lt
      E_H hE_H_mem hE_H_av hQ hC jFirst jLast hcore_I hjFirst hjLast
  have hring_disj_out : ∀ r : Fin K,
      Disjoint {v | v ∈ (C ⟨r.1, by omega⟩).verts} (T.outerSubgraph arcChoice Γ_out).verts ∧
      Disjoint {e | e ∈ (C ⟨r.1, by omega⟩).edges} (T.outerSubgraph arcChoice Γ_out).edges := by
    intro r
    have hsep_r := T.lemma_10_3_part1 hR hCyl arcChoice hN
      (show (⟨r.1, by omega⟩ : Fin s) < k_out from Fin.mk_lt_mk.mpr (by omega))
    exact ⟨Set.disjoint_left.mpr fun v hv1 hv2 => Set.disjoint_left.mp hsep_r.1 (Or.inr hv1) (Or.inl hv2),
           Set.disjoint_left.mpr fun e he1 he2 => Set.disjoint_left.mp hsep_r.2 (Or.inr he1) (Or.inl he2)⟩
  have hQ_out_in_P : ∀ (q : Fin Q.paths.length) (e : ℕ),
      e ∈ Q.paths[q].edges → e ∈ (T.outerSubgraph arcChoice Γ_out).edges →
      ∃ j : Fin K, e ∈ ((P j).subpath 0 (a₀_0 j)).edges := by
    intro q e heQ heO
    have hP_in : Q.paths[q].IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
      (hQ.1 _ (List.getElem_mem q.2)).1
    rcases List.mem_iff_getElem.mp heQ with ⟨m, hm, rfl⟩
    have hne := hQ_ne q
    have hnot_core : ¬ (unhookLo S.graph E_H Q.paths[q] hne ≤ m ∧ m ≤ unhookHi S.graph E_H Q.paths[q] hne) := by
      rintro ⟨h1, h2⟩
      have hmem_c : Q.paths[q].edges[m]'hm ∈ (unhookedCore S.graph E_H Q.paths[q]).edges := by
        simp only [unhookedCore, dif_pos hne]
        exact (Path.mem_subpath_edges_iff (by have := unhookLo_le_hi hne; omega)
          (by have := unhookHi_lt_edges hne; omega) _).mpr ⟨m, h1, by omega, hm, rfl⟩
      exact Set.disjoint_left.mp hsep_lo.2 (Or.inl ((hcore_I q).2 _ hmem_c)) (Or.inl heO)
    have hE : ∃ h : Q.paths[q].edges[m]'hm < S.graph.m, ⟨Q.paths[q].edges[m]'hm, h⟩ ∈ E_H := by
      by_cases hlt : m < unhookLo S.graph E_H Q.paths[q] hne
      · exact edge_in_E_of_lt_unhookLo hP_in hne hlt
      · exact edge_in_E_of_gt_unhookHi hP_in hne (by omega) hm
    obtain ⟨hlt_G, hmem_E⟩ := hE
    rcases (hE_H_mem ⟨Q.paths[q].edges[m]'hm, hlt_G⟩).mp hmem_E with ⟨r, hr⟩ | ⟨j, hj⟩
    · exact (Set.disjoint_left.mp (hring_disj_out r).2 hr heO).elim
    · exact ⟨j, hj⟩
  refine ⟨sel, hsel_inj, hends_iff, ?_, ?_⟩
  · -- Vertices agreement on `O_K`!
    ext v; simp only [Set.mem_inter_iff, unionPaths]; constructor
    · rintro ⟨⟨X, hX, hvX⟩, hvO⟩
      refine ⟨?_, hvO⟩
      rcases List.mem_iff_getElem.mp hX with ⟨q, hq, rfl⟩
      let qf : Fin Q.paths.length := ⟨q, hq⟩
      have hvX' : v ∈ Q.paths[qf].verts := hvX
      have hP_in : Q.paths[qf].IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
        (hQ.1 _ (List.getElem_mem qf.2)).1
      rcases List.mem_iff_getElem.mp hvX' with ⟨t, ht, rfl⟩
      have hne := hQ_ne qf
      have hEL := hP_in.2.2.1
      have hnot_c : ¬ (unhookLo S.graph E_H Q.paths[qf] hne ≤ t ∧
          t ≤ unhookHi S.graph E_H Q.paths[qf] hne + 1) := by
        rintro ⟨h1, h2⟩
        have hm_c : Q.paths[qf].verts[t]'ht ∈ (unhookedCore S.graph E_H Q.paths[qf]).verts := by
          simp only [unhookedCore, dif_pos hne]
          exact (Path.mem_subpath_verts_iff (by have := unhookLo_le_hi hne; omega)
            (by have := unhookHi_lt_edges hne; omega) _).mpr ⟨t, h1, h2, ht, rfl⟩
        exact Set.disjoint_left.mp hsep_lo.1 (Or.inl ((hcore_I qf).1 _ hm_c)) (Or.inl hvO)
      have hex_j : ∃ j : Fin K, Q.paths[qf].verts[t]'ht ∈ (P j).verts := by
        by_cases hlt : t < unhookLo S.graph E_H Q.paths[qf] hne
        · obtain ⟨hG, hE⟩ := edge_in_E_of_lt_unhookLo hP_in hne hlt
          have hJ := (hP_in.2.2.2.2 ⟨t, lt_trans hlt (unhookLo_lt_edges hne)⟩).2.2
          dsimp only at hJ
          rw [List.getD_eq_getElem _ _ ht] at hJ
          rcases (hE_H_mem ⟨_, hG⟩).mp hE with ⟨r, hr⟩ | ⟨j, hj⟩
          · exfalso
            rcases List.mem_iff_getElem.mp hr with ⟨ic, hic, heqc⟩
            have hC_in := (hN.grounded ⟨r.1, by omega⟩).1
            have hJc := (hC_in.2.2.2.2.2 ⟨ic, hic⟩).2
            have hC_el := hC_in.2.1
            rw [List.getD_eq_getElem _ _ (by omega : ic < (C ⟨r.1, by omega⟩).verts.length),
                List.getD_eq_getElem _ _ (Nat.mod_lt _ hC_in.1)] at hJc
            have heq_e : S.graph.edge ⟨(C ⟨r.1, by omega⟩).edges[ic]'hic, (hC_in.2.2.2.2.2 ⟨ic, hic⟩).1⟩ =
                S.graph.edge ⟨Q.paths[qf].edges[t]'(lt_trans hlt (unhookLo_lt_edges hne)), hG⟩ := by
              congr 1; exact Fin.ext heqc
            simp only [Fin.getElem_fin] at hJc; rw [heq_e] at hJc
            have hvC : Q.paths[qf].verts[t]'ht ∈ (C ⟨r.1, by omega⟩).verts := by
              rcases hJ with ⟨a1, _⟩ | ⟨_, a1⟩ <;> rcases hJc with ⟨b1, b2⟩ | ⟨b1, b2⟩
              · exact (a1.symm.trans b1) ▸ List.getElem_mem _
              · exact (a1.symm.trans b1) ▸ List.getElem_mem _
              · exact (a1.symm.trans b2) ▸ List.getElem_mem _
              · exact (a1.symm.trans b2) ▸ List.getElem_mem _
            exact Set.disjoint_left.mp (hring_disj_out r).1 hvC hvO
          · rcases (Path.mem_subpath_edges_iff (Nat.zero_le _)
                (by have := (hP_orth j).1.1.2.2.1; have := ha0_0_lt j; omega) _).mp hj with
              ⟨s_idx, _, _, hs_lt, heq_s⟩
            have hPj := (hP_orth j).1.1
            have hJs := (hPj.2.2.2.2 ⟨s_idx, hs_lt⟩).2.2
            have hPj_el := hPj.2.2.1
            rw [List.getD_eq_getElem _ _ (by omega : s_idx < (P j).verts.length),
                List.getD_eq_getElem _ _ (by omega : s_idx + 1 < (P j).verts.length)] at hJs
            have heq_e : S.graph.edge ⟨(P j).edges[s_idx]'hs_lt, (hPj.2.2.2.2 ⟨s_idx, hs_lt⟩).1⟩ =
                S.graph.edge ⟨Q.paths[qf].edges[t]'(lt_trans hlt (unhookLo_lt_edges hne)), hG⟩ := by
              congr 1; exact Fin.ext heq_s
            simp only [Fin.getElem_fin] at hJs; rw [heq_e] at hJs
            refine ⟨j, ?_⟩
            rcases hJ with ⟨a1, _⟩ | ⟨_, a1⟩ <;> rcases hJs with ⟨b1, b2⟩ | ⟨b1, b2⟩
            · exact (a1.symm.trans b1) ▸ List.getElem_mem _
            · exact (a1.symm.trans b1) ▸ List.getElem_mem _
            · exact (a1.symm.trans b2) ▸ List.getElem_mem _
            · exact (a1.symm.trans b2) ▸ List.getElem_mem _
        · have hgt : unhookHi S.graph E_H Q.paths[qf] hne < t - 1 := by omega
          obtain ⟨hG, hE⟩ := edge_in_E_of_gt_unhookHi hP_in hne hgt (by omega)
          have hJ := (hP_in.2.2.2.2 ⟨t - 1, by omega⟩).2.2
          dsimp only at hJ
          have ht1 : t - 1 + 1 = t := by omega
          rw [ht1, List.getD_eq_getElem _ _ ht] at hJ
          rcases (hE_H_mem ⟨_, hG⟩).mp hE with ⟨r, hr⟩ | ⟨j, hj⟩
          · exfalso
            rcases List.mem_iff_getElem.mp hr with ⟨ic, hic, heqc⟩
            have hC_in := (hN.grounded ⟨r.1, by omega⟩).1
            have hJc := (hC_in.2.2.2.2.2 ⟨ic, hic⟩).2
            have hC_el := hC_in.2.1
            rw [List.getD_eq_getElem _ _ (by omega : ic < (C ⟨r.1, by omega⟩).verts.length),
                List.getD_eq_getElem _ _ (Nat.mod_lt _ hC_in.1)] at hJc
            have heq_e : S.graph.edge ⟨(C ⟨r.1, by omega⟩).edges[ic]'hic, (hC_in.2.2.2.2.2 ⟨ic, hic⟩).1⟩ =
                S.graph.edge ⟨Q.paths[qf].edges[t - 1]'(by omega), hG⟩ := by
              congr 1; exact Fin.ext heqc
            simp only [Fin.getElem_fin] at hJc; rw [heq_e] at hJc
            have hvC : Q.paths[qf].verts[t]'ht ∈ (C ⟨r.1, by omega⟩).verts := by
              rcases hJ with ⟨_, a1⟩ | ⟨a1, _⟩ <;> rcases hJc with ⟨b1, b2⟩ | ⟨b1, b2⟩
              · exact (a1.symm.trans b2) ▸ List.getElem_mem _
              · exact (a1.symm.trans b2) ▸ List.getElem_mem _
              · exact (a1.symm.trans b1) ▸ List.getElem_mem _
              · exact (a1.symm.trans b1) ▸ List.getElem_mem _
            exact Set.disjoint_left.mp (hring_disj_out r).1 hvC hvO
          · rcases (Path.mem_subpath_edges_iff (Nat.zero_le _)
                (by have := (hP_orth j).1.1.2.2.1; have := ha0_0_lt j; omega) _).mp hj with
              ⟨s_idx, _, _, hs_lt, heq_s⟩
            have hPj := (hP_orth j).1.1
            have hJs := (hPj.2.2.2.2 ⟨s_idx, hs_lt⟩).2.2
            have hPj_el := hPj.2.2.1
            rw [List.getD_eq_getElem _ _ (by omega : s_idx < (P j).verts.length),
                List.getD_eq_getElem _ _ (by omega : s_idx + 1 < (P j).verts.length)] at hJs
            have heq_e : S.graph.edge ⟨(P j).edges[s_idx]'hs_lt, (hPj.2.2.2.2 ⟨s_idx, hs_lt⟩).1⟩ =
                S.graph.edge ⟨Q.paths[qf].edges[t - 1]'(by omega), hG⟩ := by
              congr 1; exact Fin.ext heq_s
            simp only [Fin.getElem_fin] at hJs; rw [heq_e] at hJs
            refine ⟨j, ?_⟩
            rcases hJ with ⟨_, a1⟩ | ⟨a1, _⟩ <;> rcases hJs with ⟨b1, b2⟩ | ⟨b1, b2⟩
            · exact (a1.symm.trans b2) ▸ List.getElem_mem _
            · exact (a1.symm.trans b2) ▸ List.getElem_mem _
            · exact (a1.symm.trans b1) ▸ List.getElem_mem _
            · exact (a1.symm.trans b1) ▸ List.getElem_mem _
      rcases hex_j with ⟨j, hvj⟩
      rcases List.mem_iff_getElem.mp hvj with ⟨m, hm, heqm⟩
      have hm_lt : m < a0L j := by
        by_contra hge
        exact hP_ge_not_out j m hm (Nat.le_of_not_lt hge) (heqm ▸ hvO)
      by_cases hj1 : j = jFirst qf
      · refine ⟨P (sel ⟨q, by omega⟩), List.mem_ofFn.mpr ⟨⟨q, by omega⟩, rfl⟩, ?_⟩
        simp only [sel, dif_pos hq]; exact hj1 ▸ hvj
      · by_cases hj2 : j = jLast qf
        · refine ⟨P (sel ⟨Q.paths.length + q, by omega⟩), List.mem_ofFn.mpr ⟨⟨Q.paths.length + q, by omega⟩, rfl⟩, ?_⟩
          simp only [sel, dif_neg (show ¬ Q.paths.length + q < Q.paths.length by omega),
            Nat.add_sub_cancel_left]
          exact hj2 ▸ hvj
        · exact (hQ_avoids_other_strict qf j hj1 hj2 m hm_lt (heqm ▸ List.getElem_mem ht)).elim
    · rintro ⟨⟨X, hX, hvX⟩, hvO⟩
      refine ⟨?_, hvO⟩
      rcases List.mem_ofFn.mp hX with ⟨i, rfl⟩
      rcases List.mem_iff_getElem.mp hvX with ⟨m, hm, rfl⟩
      have hm_lt : m < a0L (sel i) := by
        by_contra hge; exact hP_ge_not_out (sel i) m hm (Nat.le_of_not_lt hge) hvO
      by_cases hi : i.1 < Q.paths.length
      · let qf : Fin Q.paths.length := ⟨i.1, hi⟩
        have hP_in : Q.paths[qf].IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
          (hQ.1 _ (List.getElem_mem qf.2)).1
        have hne_fl := hQ_pair.1.fst_ne_snd (List.mem_map.mpr ⟨_, List.getElem_mem qf.2, rfl⟩)
        have hsel_eq : sel i = jFirst qf := by simp [sel, dif_pos hi, qf]
        generalize hj_s : sel i = js at hm hm_lt ⊢
        have hjeq : js = jFirst qf := hj_s.symm.trans hsel_eq
        subst hjeq
        obtain ⟨hV, _⟩ := hfwd qf Q.paths[qf] (jFirst qf) hP_in
          (fun _ h => h) (hjFirst qf) (fun h => hne_fl ((hjFirst qf).trans h.symm))
          (hQ_pair.1.mem_sites (mem_pairEnds_iff.mpr ⟨_, List.mem_map.mpr ⟨_, List.getElem_mem qf.2, rfl⟩, Or.inr rfl⟩))
        obtain ⟨hqm, hvm⟩ := hV m (le_of_lt hm_lt)
        exact ⟨Q.paths[qf], List.getElem_mem qf.2, hvm ▸ List.getElem_mem hqm⟩
      · let qf : Fin Q.paths.length := ⟨i.1 - Q.paths.length, by omega⟩
        have hP_in : Q.paths[qf].IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
          (hQ.1 _ (List.getElem_mem qf.2)).1
        have hne_fl := hQ_pair.1.fst_ne_snd (List.mem_map.mpr ⟨_, List.getElem_mem qf.2, rfl⟩)
        have hsel_eq : sel i = jLast qf := by simp [sel, dif_neg hi, qf]
        generalize hj_s : sel i = js at hm hm_lt ⊢
        have hjeq : js = jLast qf := hj_s.symm.trans hsel_eq
        subst hjeq
        obtain ⟨hV, _⟩ := hfwd qf Q.paths[qf].reverse (jLast qf) (Path.reverse_isPathIn hP_in)
          (fun _ h => List.mem_reverse.mp h)
          ((Path.reverse_first hP_in.1).trans (hjLast qf))
          (fun h => hne_fl (((Path.reverse_last hP_in.1).symm.trans h).trans (hjLast qf).symm))
          ((Path.reverse_last hP_in.1).symm ▸
            hQ_pair.1.mem_sites (mem_pairEnds_iff.mpr ⟨_, List.mem_map.mpr ⟨_, List.getElem_mem qf.2, rfl⟩, Or.inl rfl⟩))
        obtain ⟨hqm, hvm⟩ := hV m (le_of_lt hm_lt)
        exact ⟨Q.paths[qf], List.getElem_mem qf.2, List.mem_reverse.mp (hvm ▸ List.getElem_mem hqm)⟩
  · -- Edges agreement on `O_K`!
    ext e; simp only [Set.mem_inter_iff, unionPaths]; constructor
    · rintro ⟨⟨X, hX, heX⟩, heO⟩
      refine ⟨?_, heO⟩
      rcases List.mem_iff_getElem.mp hX with ⟨q, hq, rfl⟩
      let qf : Fin Q.paths.length := ⟨q, hq⟩
      have heX' : e ∈ Q.paths[qf].edges := heX
      obtain ⟨j, hj⟩ := hQ_out_in_P qf e heX' heO
      rcases (Path.mem_subpath_edges_iff (Nat.zero_le _)
          (by have := (hP_orth j).1.1.2.2.1; have := ha0_0_lt j; omega) _).mp hj with
        ⟨m, _, _, hml, rfl⟩
      have hm_lt : m < a0L j := by
        by_contra hge; exact hP_ge_edge_not_out j m hml (Nat.le_of_not_lt hge) heO
      have hv_on_Q : (P j).verts[m]'(by have := (hP_orth j).1.1.2.2.1; omega) ∈ Q.paths[qf].verts := by
        rcases List.mem_iff_getElem.mp heX' with ⟨t, ht, heqt⟩
        have hP_in : Q.paths[qf].IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
          (hQ.1 _ (List.getElem_mem qf.2)).1
        have hEL := hP_in.2.2.1
        have hJ := (hP_in.2.2.2.2 ⟨t, ht⟩).2.2
        dsimp only at hJ
        rw [List.getD_eq_getElem _ _ (by omega : t < Q.paths[qf].verts.length),
            List.getD_eq_getElem _ _ (by omega : t + 1 < Q.paths[qf].verts.length)] at hJ
        have hPj := (hP_orth j).1.1
        have hJm := (hPj.2.2.2.2 ⟨m, hml⟩).2.2
        have hPj_el := hPj.2.2.1
        rw [List.getD_eq_getElem _ _ (by omega : m < (P j).verts.length),
            List.getD_eq_getElem _ _ (by omega : m + 1 < (P j).verts.length)] at hJm
        have heq_e : S.graph.edge ⟨Q.paths[qf].edges[t]'ht, (hP_in.2.2.2.2 ⟨t, ht⟩).1⟩ =
            S.graph.edge ⟨(P j).edges[m]'hml, (hPj.2.2.2.2 ⟨m, hml⟩).1⟩ := by congr 1; exact Fin.ext heqt
        simp only [Fin.getElem_fin] at hJ heq_e; rw [heq_e] at hJ
        rcases hJm with ⟨a1, _⟩ | ⟨_, a1⟩ <;> rcases hJ with ⟨b1, b2⟩ | ⟨b1, b2⟩
        · exact (a1.symm.trans b1) ▸ List.getElem_mem _
        · exact (a1.symm.trans b1) ▸ List.getElem_mem _
        · exact (a1.symm.trans b2) ▸ List.getElem_mem _
        · exact (a1.symm.trans b2) ▸ List.getElem_mem _
      by_cases hj1 : j = jFirst qf
      · refine ⟨P (sel ⟨q, by omega⟩), List.mem_ofFn.mpr ⟨⟨q, by omega⟩, rfl⟩, ?_⟩
        simp only [sel, dif_pos hq]; exact hj1 ▸ List.getElem_mem hml
      · by_cases hj2 : j = jLast qf
        · refine ⟨P (sel ⟨Q.paths.length + q, by omega⟩), List.mem_ofFn.mpr ⟨⟨Q.paths.length + q, by omega⟩, rfl⟩, ?_⟩
          simp only [sel, dif_neg (show ¬ Q.paths.length + q < Q.paths.length by omega),
            Nat.add_sub_cancel_left]
          exact hj2 ▸ List.getElem_mem hml
        · exact (hQ_avoids_other_strict qf j hj1 hj2 m hm_lt hv_on_Q).elim
    · rintro ⟨⟨X, hX, heX⟩, heO⟩
      refine ⟨?_, heO⟩
      rcases List.mem_ofFn.mp hX with ⟨i, rfl⟩
      rcases List.mem_iff_getElem.mp heX with ⟨m, hm, rfl⟩
      have hm_lt : m < a0L (sel i) := by
        by_contra hge; exact hP_ge_edge_not_out (sel i) m hm (Nat.le_of_not_lt hge) heO
      by_cases hi : i.1 < Q.paths.length
      · let qf : Fin Q.paths.length := ⟨i.1, hi⟩
        have hP_in : Q.paths[qf].IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
          (hQ.1 _ (List.getElem_mem qf.2)).1
        have hne_fl := hQ_pair.1.fst_ne_snd (List.mem_map.mpr ⟨_, List.getElem_mem qf.2, rfl⟩)
        have hsel_eq : sel i = jFirst qf := by simp [sel, dif_pos hi, qf]
        generalize hj_s : sel i = js at hm hm_lt ⊢
        have hjeq : js = jFirst qf := hj_s.symm.trans hsel_eq
        subst hjeq
        obtain ⟨_, hE⟩ := hfwd qf Q.paths[qf] (jFirst qf) hP_in
          (fun _ h => h) (hjFirst qf) (fun h => hne_fl ((hjFirst qf).trans h.symm))
          (hQ_pair.1.mem_sites (mem_pairEnds_iff.mpr ⟨_, List.mem_map.mpr ⟨_, List.getElem_mem qf.2, rfl⟩, Or.inr rfl⟩))
        obtain ⟨hqm, hem⟩ := hE m hm_lt
        exact ⟨Q.paths[qf], List.getElem_mem qf.2, hem ▸ List.getElem_mem hqm⟩
      · let qf : Fin Q.paths.length := ⟨i.1 - Q.paths.length, by omega⟩
        have hP_in : Q.paths[qf].IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
          (hQ.1 _ (List.getElem_mem qf.2)).1
        have hne_fl := hQ_pair.1.fst_ne_snd (List.mem_map.mpr ⟨_, List.getElem_mem qf.2, rfl⟩)
        have hsel_eq : sel i = jLast qf := by simp [sel, dif_neg hi, qf]
        generalize hj_s : sel i = js at hm hm_lt ⊢
        have hjeq : js = jLast qf := hj_s.symm.trans hsel_eq
        subst hjeq
        obtain ⟨_, hE⟩ := hfwd qf Q.paths[qf].reverse (jLast qf) (Path.reverse_isPathIn hP_in)
          (fun _ h => List.mem_reverse.mp h)
          ((Path.reverse_first hP_in.1).trans (hjLast qf))
          (fun h => hne_fl (((Path.reverse_last hP_in.1).symm.trans h).trans (hjLast qf).symm))
          ((Path.reverse_last hP_in.1).symm ▸
            hQ_pair.1.mem_sites (mem_pairEnds_iff.mpr ⟨_, List.mem_map.mpr ⟨_, List.getElem_mem qf.2, rfl⟩, Or.inl rfl⟩))
        obtain ⟨hqm, hem⟩ := hE m hm_lt
        exact ⟨Q.paths[qf], List.getElem_mem qf.2, List.mem_reverse.mp (hem ▸ List.getElem_mem hqm)⟩

/-- Separator lower bound in Case 2 of `[KTW, Lemma 4.5]`: if some unhooked core of `Q` meets
`C (K - 1)`, then every `(X, Y)`-separator in `H := S.graph.edgeSubgraph E_H` has size at least `K`. -/
private theorem ktw_4_5_separator_bound {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {K s : ℕ} (hK : 1 ≤ K) (hs : K + 1 ≤ s)
    {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (P : Fin K → Path)
    (hP_orth : ∀ j : Fin K, T.IsOrthogonal arcChoice (by omega)
      (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C (P j))
    (hP_disj : ∀ j₁ j₂ : Fin K, j₁ ≠ j₂ →
      Disjoint {v | v ∈ (P j₁).verts} {v | v ∈ (P j₂).verts})
    (a₀_0 : Fin K → ℕ) (ha0_0_lt : ∀ j : Fin K, a₀_0 j < (P j).verts.length)
    (ha0_0_first : ∀ j : Fin K, ∀ t (ht : t < a₀_0 j),
      (P j).verts[t]'(by have := ha0_0_lt j; omega) ∉ (C ⟨0, by omega⟩).verts)
    (ha0_0_hit : ∀ j : Fin K, (P j).verts[a₀_0 j]'(ha0_0_lt j) ∈ (C ⟨0, by omega⟩).verts)
    (E_H : Finset (Fin S.graph.m))
    (hE_H_ring : ∀ k : Fin K, ∀ e ∈ (C ⟨k.1, by omega⟩).edges, ∃ h : e < S.graph.m, ⟨e, h⟩ ∈ E_H)
    (hE_H_rad : ∀ j : Fin K, ∀ e ∈ ((P j).subpath 0 (a₀_0 j)).edges, ∃ h : e < S.graph.m, ⟨e, h⟩ ∈ E_H)
    (X Y : Finset ℕ)
    (hX_mem : ∀ j : Fin K, (P j).first ∈ X)
    {Q_hit : Path} (hQ_hit : Q_hit.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    {v_ctr v_out : ℕ}
    (hv_ctr_Q : v_ctr ∈ Q_hit.verts) (hv_ctr_C : v_ctr ∈ (R.cells[R.center]'hCyl.1).verts)
    (hv_out_Q : v_out ∈ Q_hit.verts) (hv_out_C : v_out ∈ (C ⟨K - 1, by omega⟩).verts)
    (hY_ring : ∀ k : Fin K, ∀ v ∈ Q_hit.verts, v ∈ (C ⟨k.1, by omega⟩).verts → v ∈ Y) :
    ∀ S_sep : Finset ℕ, (S.graph.edgeSubgraph E_H).IsSeparator X Y S_sep → K ≤ S_sep.card := by
  classical
  intro S_sep hsep
  by_contra hlt; push Not at hlt
  -- Pigeonhole on the `K` disjoint radial paths `(P j).subpath 0 (a₀_0 j)` gives `j₀` avoiding
  -- `S_sep`.
  have hex_j : ∃ j : Fin K, ∀ v ∈ ((P j).subpath 0 (a₀_0 j)).verts, v ∉ S_sep := by
    by_contra hall; push Not at hall
    choose f hfP hfS using hall
    have hinj : Function.Injective (fun j : Fin K => (⟨f j, hfS j⟩ : {v // v ∈ S_sep})) := by
      intro j₁ j₂ heq
      have hfeq : f j₁ = f j₂ := congrArg Subtype.val heq
      by_contra hne
      have h1 : f j₁ ∈ (P j₁).verts := by
        rcases (Path.mem_subpath_verts_iff (Nat.zero_le _) (ha0_0_lt j₁) _).mp (hfP j₁) with ⟨t, _, _, ht, heq⟩
        exact heq ▸ List.getElem_mem ht
      have h2 : f j₂ ∈ (P j₂).verts := by
        rcases (Path.mem_subpath_verts_iff (Nat.zero_le _) (ha0_0_lt j₂) _).mp (hfP j₂) with ⟨t, _, _, ht, heq⟩
        exact heq ▸ List.getElem_mem ht
      exact Set.disjoint_left.mp (hP_disj j₁ j₂ hne) h1 (hfeq ▸ h2)
    have hle := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin, Fintype.card_coe] at hle
    omega
  -- Pigeonhole on the `K` disjoint cycles `C 0 .. C (K - 1)` gives `k₀` avoiding `S_sep`.
  have hex_k : ∃ k : Fin K, ∀ v ∈ (C ⟨k.1, by omega⟩).verts, v ∉ S_sep := by
    by_contra hall; push Not at hall
    choose f hfC hfS using hall
    have hinj : Function.Injective (fun k : Fin K => (⟨f k, hfS k⟩ : {v // v ∈ S_sep})) := by
      intro k₁ k₂ heq
      have hfeq : f k₁ = f k₂ := congrArg Subtype.val heq
      by_contra hne
      have hne_s : (⟨k₁.1, by omega⟩ : Fin s) ≠ ⟨k₂.1, by omega⟩ := fun h =>
        hne (Fin.ext (congrArg (fun x : Fin s => x.1) h))
      exact Set.disjoint_left.mp (hN.disjoint _ _ hne_s) (hfC k₁) (hfeq ▸ hfC k₂)
    have hle := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin, Fintype.card_coe] at hle
    omega
  obtain ⟨j₀, hj₀_av⟩ := hex_j
  obtain ⟨k₀, hk₀_av⟩ := hex_k
  -- 1. `(P j₀).subpath 0 (a₀_0 j₀)` meets `C k₀` at some vertex `u`.
  have hex_u : ∃ u ∈ ((P j₀).subpath 0 (a₀_0 j₀)).verts, u ∈ (C ⟨k₀.1, by omega⟩).verts := by
    by_cases hk0 : k₀.1 = 0
    · refine ⟨(P j₀).verts[a₀_0 j₀]'(ha0_0_lt j₀),
        (Path.mem_subpath_verts_iff (Nat.zero_le _) (ha0_0_lt j₀) _).mpr ⟨a₀_0 j₀, Nat.zero_le _, le_refl _, ha0_0_lt j₀, rfl⟩, ?_⟩
      have hke : (⟨k₀.1, by omega⟩ : Fin s) = ⟨0, by omega⟩ := Fin.ext hk0
      rw [hke]; exact ha0_0_hit j₀
    · obtain ⟨b0i, b1i, b0j, b1j, hb01j, hblt, hb01i, hb1lti, hVi, hVj, _, _⟩ :=
        T.lemma_10_3_part2_prefix hR hCyl arcChoice (by omega) hN (hP_orth j₀)
          (show (⟨0, by omega⟩ : Fin s) < ⟨k₀.1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
      have hb0i_le : a₀_0 j₀ ≤ b0i := by
        by_contra hgt
        exact ha0_0_first j₀ b0i (by omega) ((hVi ⟨b0i, by omega⟩).mpr ⟨le_refl _, hb01i⟩)
      have hb0i_ge : b0i ≤ a₀_0 j₀ := ((hVi ⟨a₀_0 j₀, ha0_0_lt j₀⟩).mp (ha0_0_hit j₀)).1
      refine ⟨(P j₀).verts[b0j]'(by omega),
        (Path.mem_subpath_verts_iff (Nat.zero_le _) (ha0_0_lt j₀) _).mpr ⟨b0j, Nat.zero_le _, by omega, by omega, rfl⟩,
        (hVj ⟨b0j, by omega⟩).mpr ⟨le_refl _, hb01j⟩⟩
  -- 2. `Q_hit` meets `C k₀` at some vertex `w ∈ Y`!
  have hex_w : ∃ w ∈ Q_hit.verts, w ∈ (C ⟨k₀.1, by omega⟩).verts := by
    by_cases hk_last : k₀.1 = K - 1
    · refine ⟨v_out, hv_out_Q, ?_⟩
      have hke : (⟨k₀.1, by omega⟩ : Fin s) = ⟨K - 1, by omega⟩ := Fin.ext hk_last
      rw [hke]; exact hv_out_C
    · by_contra hno; push Not at hno
      have hin := T.path_in_inner_of_avoids_ring hR hCyl arcChoice hN ⟨k₀.1, by omega⟩ hQ_hit
        hv_ctr_Q hv_ctr_C hno
      have hsep_k := T.lemma_10_3_part1 hR hCyl arcChoice hN
        (show (⟨k₀.1, by omega⟩ : Fin s) < ⟨K - 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
      exact Set.disjoint_left.mp hsep_k.1 (Or.inl (hin.1 v_out hv_out_Q)) (Or.inr hv_out_C)
  obtain ⟨u, hu_P, hu_C⟩ := hex_u
  obtain ⟨w, hw_Q, hw_C⟩ := hex_w
  -- 3. Walk in `H := S.graph.edgeSubgraph E_H` from `(P j₀).first ∈ X` to `u` along `P_hat j₀`,
  --    then from `u` to `w ∈ Y` along `C k₀`, avoiding `S_sep`!
  let H := S.graph.edgeSubgraph E_H
  have hPhat_in : ((P j₀).subpath 0 (a₀_0 j₀)).IsPathIn S.graph {v | v < S.graph.n}
      {e | ∃ h : e < S.graph.m, ⟨e, h⟩ ∈ E_H} := by
    have hs_in := Path.subpath_isPathIn (hP_orth j₀).1.1 (Nat.zero_le _) (ha0_0_lt j₀)
    exact ⟨hs_in.1, hs_in.2.1, hs_in.2.2.1, hs_in.2.2.2.1,
      fun i => ⟨(hs_in.2.2.2.2 i).1, hE_H_rad j₀ _ (List.getElem_mem i.2), (hs_in.2.2.2.2 i).2.2⟩⟩
  rcases List.mem_iff_getElem.mp hu_P with ⟨idx_u, hidx_u, rfl⟩
  let P_xu := ((P j₀).subpath 0 (a₀_0 j₀)).subpath 0 idx_u
  have hPxu_in : P_xu.IsPathIn S.graph {v | v < S.graph.n} {e | ∃ h : e < S.graph.m, ⟨e, h⟩ ∈ E_H} :=
    Path.subpath_isPathIn hPhat_in (Nat.zero_le idx_u) hidx_u
  have hPxu_f : P_xu.first = (P j₀).first := by
    rw [Path.subpath_first (Nat.zero_le _) hidx_u]
    exact (Path.subpath_verts_getElem (P := P j₀) (lo := 0) (hi := a₀_0 j₀) (d := 0) (by omega)
        (by have := ha0_0_lt j₀; omega)).trans
      (by simp only [Nat.zero_add]; exact path_first_eq_getElem0 (List.length_pos_of_ne_nil (hP_orth j₀).1.1.1))
  have hPxu_l : P_xu.last = ((P j₀).subpath 0 (a₀_0 j₀)).verts[idx_u]'hidx_u :=
    Path.subpath_last (Nat.zero_le _) hidx_u
  obtain ⟨w_xu, hw_xu_supp⟩ := path_to_walk_in_edgeSubgraph hPxu_in
  have hw_xu_av : ∀ v ∈ w_xu.support, v ∉ S_sep := fun v hv => by
    rw [hw_xu_supp] at hv
    rcases (Path.mem_subpath_verts_iff (Nat.zero_le _) hidx_u v).mp hv with ⟨t, _, _, ht, rfl⟩
    exact hj₀_av _ (List.getElem_mem ht)
  -- Build walk along `C k₀` from `u` to `w` in `H`!
  let Ck := C ⟨k₀.1, by omega⟩
  have hCk := (hN.grounded ⟨k₀.1, by omega⟩).1
  rcases List.mem_iff_getElem.mp hu_C with ⟨iu, hiu, hequ⟩
  rcases List.mem_iff_getElem.mp hw_C with ⟨iw, hiw, heqw⟩
  have hcycle_walk : ∀ d : ℕ, ∃ w_c : H.adj.Walk (Ck.verts[iu]'hiu) (Ck.verts[(iu + d) % Ck.verts.length]'(Nat.mod_lt _ hCk.1)),
      ∀ v ∈ w_c.support, v ∈ Ck.verts := by
    intro d
    induction d with
    | zero =>
      have hmod : (iu + 0) % Ck.verts.length = iu := by rw [Nat.add_zero, Nat.mod_eq_of_lt hiu]
      have hveq : Ck.verts[iu]'hiu = Ck.verts[(iu + 0) % Ck.verts.length]'(Nat.mod_lt _ hCk.1) := by
        congr 1; exact hmod.symm
      refine ⟨SimpleGraph.Walk.copy SimpleGraph.Walk.nil rfl hveq, fun v hv => ?_⟩
      rw [SimpleGraph.Walk.support_copy] at hv
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
      exact hv ▸ List.getElem_mem hiu
    | succ d ih =>
      obtain ⟨w_prev, hw_prev⟩ := ih
      let pos := (iu + d) % Ck.verts.length
      have hpos : pos < Ck.verts.length := Nat.mod_lt _ hCk.1
      have hpos_e : pos < Ck.edges.length := hCk.2.1.symm ▸ hpos
      have hnext_mod : (pos + 1) % Ck.verts.length = (iu + (d + 1)) % Ck.verts.length := by
        dsimp only [pos]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hJ := (hCk.2.2.2.2.2 ⟨pos, hpos_e⟩).2
      dsimp only at hJ
      rw [List.getD_eq_getElem _ _ hpos, List.getD_eq_getElem _ _ (Nat.mod_lt _ hCk.1)] at hJ
      obtain ⟨hG, hE⟩ := hE_H_ring k₀ _ (List.getElem_mem hpos_e)
      have hadj : H.adj.Adj (Ck.verts[pos]'hpos) (Ck.verts[(pos + 1) % Ck.verts.length]'(Nat.mod_lt _ hCk.1)) := by
        rw [Graph.edgeSubgraph_adj_iff]
        refine ⟨?_, ⟨Ck.edges[pos]'hpos_e, hG⟩, hE, hJ⟩
        intro heq_v
        have hidx_eq := (List.Nodup.getElem_inj_iff hCk.2.2.1).mp heq_v
        have hL2 : 2 ≤ Ck.verts.length := (hN.grounded ⟨k₀.1, by omega⟩).length_ge_two hR
        by_cases hlast : pos + 1 < Ck.verts.length
        · rw [Nat.mod_eq_of_lt hlast] at hidx_eq; omega
        · have : pos + 1 = Ck.verts.length := by omega
          rw [this, Nat.mod_self] at hidx_eq; omega
      have hadj' : H.adj.Adj (Ck.verts[pos]'hpos) (Ck.verts[(iu + (d + 1)) % Ck.verts.length]'(Nat.mod_lt _ hCk.1)) := by
        simpa only [hnext_mod] using hadj
      refine ⟨w_prev.append (SimpleGraph.Walk.cons hadj' SimpleGraph.Walk.nil), fun v hv => ?_⟩
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hv with h1 | h2
      · exact hw_prev v h1
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl <;> exact List.getElem_mem _
  let dist := (iw + Ck.verts.length - iu) % Ck.verts.length
  obtain ⟨w_uw0, hw_uw0⟩ := hcycle_walk dist
  have hmod_end : (iu + dist) % Ck.verts.length = iw := by
    have h1 : (iu + (iw + Ck.verts.length - iu)) % Ck.verts.length = iw := by
      have hiu' : iu < Ck.verts.length := hiu
      have : iu + (iw + Ck.verts.length - iu) = iw + Ck.verts.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hiw]
    dsimp only [dist]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact h1
  have hveq_end : Ck.verts[(iu + dist) % Ck.verts.length]'(Nat.mod_lt _ hCk.1) = w := by
    have : Ck.verts[(iu + dist) % Ck.verts.length]'(Nat.mod_lt _ hCk.1) = Ck.verts[iw]'hiw := by
      congr 1
    exact this.trans heqw
  let w_uw : H.adj.Walk (((P j₀).subpath 0 (a₀_0 j₀)).verts[idx_u]'hidx_u) w :=
    SimpleGraph.Walk.copy w_uw0 hequ hveq_end
  have hw_uw_av : ∀ v ∈ w_uw.support, v ∉ S_sep := fun v hv => by
    rw [SimpleGraph.Walk.support_copy] at hv
    exact hk₀_av v (hw_uw0 v hv)
  let w_xy0 : H.adj.Walk (P j₀).first (((P j₀).subpath 0 (a₀_0 j₀)).verts[idx_u]'hidx_u) :=
    SimpleGraph.Walk.copy w_xu hPxu_f hPxu_l
  have hw_xy0_av : ∀ v ∈ w_xy0.support, v ∉ S_sep := fun v hv => by
    rw [SimpleGraph.Walk.support_copy] at hv
    exact hw_xu_av v hv
  let w_full := w_xy0.append w_uw
  obtain ⟨z, hz_supp, hz_S⟩ := (Graph.isSeparator_iff_walk.mp hsep).2 (P j₀).first (hX_mem j₀) w (hY_ring k₀ w hw_Q hw_C) w_full
  rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hz_supp with h1 | h2
  · exact hw_xy0_av z h1 hz_S
  · exact hw_uw_av z h2 hz_S

end TracedMap

/-! ## 4. Claim 1 of `[KTW, Lemma 4.5]`: Two-pass residual-Menger hook switching -/

/-- The list of `(q, isFirst)` hook slots of `Q` whose endpoint lies in `X`. -/
private noncomputable def hookSlots (X : Finset ℕ) (Q : Transaction) :
    List (Fin Q.paths.length × Bool) := by
  classical
  exact (List.finRange Q.paths.length).flatMap fun q =>
    (if Q.paths[q].first ∈ X then [(q, true)] else []) ++
    (if Q.paths[q].last ∈ X then [(q, false)] else [])

private theorem hookSlots_length_le (X : Finset ℕ) (Q : Transaction) :
    (hookSlots X Q).length ≤ 2 * Q.paths.length := by
  classical
  have h1 : ∀ l : List (Fin Q.paths.length),
      (l.flatMap fun q =>
        (if Q.paths[q].first ∈ X then [(q, true)] else []) ++
        (if Q.paths[q].last ∈ X then [(q, false)] else [])).length ≤ 2 * l.length := by
    intro l; induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      split_ifs <;> simp at * <;> omega
  simpa only [hookSlots, List.length_finRange] using h1 (List.finRange Q.paths.length)

private theorem mem_hookSlots_iff (X : Finset ℕ) (Q : Transaction)
    (q : Fin Q.paths.length) (b : Bool) :
    (q, b) ∈ hookSlots X Q ↔ (if b then Q.paths[q].first else Q.paths[q].last) ∈ X := by
  classical
  simp only [hookSlots, List.mem_flatMap, List.mem_finRange, true_and, List.mem_append]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨q', h1 | h2⟩
      · split_ifs at h1 <;> simp at h1
      · split_ifs at h2 with hx <;> simp at h2
        rcases h2 with rfl; exact hx
    · intro hx; simp only [Fin.getElem_fin] at hx; exact ⟨q, Or.inr (by simp [hx])⟩
  · simp only [↓reduceIte]
    constructor
    · rintro ⟨q', h1 | h2⟩
      · split_ifs at h1 with hx <;> simp at h1
        rcases h1 with rfl; exact hx
      · split_ifs at h2 <;> simp at h2
    · intro hx; simp only [Fin.getElem_fin] at hx; exact ⟨q, Or.inl (by simp [hx])⟩

private theorem hookSlots_nodup (X : Finset ℕ) (Q : Transaction) : (hookSlots X Q).Nodup := by
  classical
  rw [hookSlots, List.nodup_flatMap]
  refine ⟨fun q _ => ?_, ?_⟩
  · split_ifs <;> simp
  · refine (List.nodup_finRange Q.paths.length).imp_of_mem ?_
    intro q₁ q₂ _ _ hne x hx1 hx2
    simp only [List.mem_append] at hx1 hx2
    have hq1 : x.1 = q₁ := by
      rcases hx1 with h | h <;> (split_ifs at h <;> simp at h <;> rw [h])
    have hq2 : x.1 = q₂ := by
      rcases hx2 with h | h <;> (split_ifs at h <;> simp at h <;> rw [h])
    exact hne (hq1.symm.trans hq2)

namespace TracedMap

/-- Helper: if a path `Q.paths[j]` has a non-empty first hook (`0 < unhookLo`), then its first
endpoint lies in `X`. -/
private theorem ktw_4_5_first_in_X {S : Society} {E_H : Finset (Fin S.graph.m)} {X : Finset ℕ}
    (hV_H_sites : ∀ e ∈ E_H, ∀ v, ((S.graph.edge e).1 = v ∨ (S.graph.edge e).2 = v) → v ∈ S.sites → v ∈ X)
    {Q : Transaction} (hQ : Q.IsTransaction S) (hC : Q.IsCrooked S.sites)
    (j : Fin Q.paths.length) (hne : (outEdgeIdxSet S.graph E_H Q.paths[j]).Nonempty)
    (hpos : 0 < unhookLo S.graph E_H Q.paths[j] hne) :
    Q.paths[j].first ∈ X := by
  have hPj : Q.paths[j].IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    (hQ.1 _ (List.getElem_mem j.2)).1
  have hEL := hPj.2.2.1
  have hlo_lt := unhookLo_lt_edges hne
  obtain ⟨hG, hE⟩ := edge_in_E_of_lt_unhookLo hPj hne hpos
  have hJ0 := (hPj.2.2.2.2 ⟨0, by omega⟩).2.2; dsimp only at hJ0
  rw [List.getD_eq_getElem _ _ (by omega : 0 < Q.paths[j].verts.length),
      path_first_eq_getElem0 (by omega)] at hJ0
  have hfS : Q.paths[j].first ∈ S.sites :=
    (hQ.isCrookedPairing hC).1.mem_sites (mem_pairEnds_iff.mpr ⟨_, List.mem_map.mpr ⟨_, List.getElem_mem j.2, rfl⟩, Or.inl rfl⟩)
  exact hV_H_sites ⟨_, hG⟩ hE _ (by rcases hJ0 with ⟨a, _⟩ | ⟨_, b⟩; exact Or.inl a; exact Or.inr b) hfS

/-- Helper: if a path `Q.paths[j]` has a non-empty last hook (`unhookHi < edges.length - 1`),
then its last endpoint lies in `X`. -/
private theorem ktw_4_5_last_in_X {S : Society} {E_H : Finset (Fin S.graph.m)} {X : Finset ℕ}
    (hV_H_sites : ∀ e ∈ E_H, ∀ v, ((S.graph.edge e).1 = v ∨ (S.graph.edge e).2 = v) → v ∈ S.sites → v ∈ X)
    {Q : Transaction} (hQ : Q.IsTransaction S) (hC : Q.IsCrooked S.sites)
    (j : Fin Q.paths.length) (hne : (outEdgeIdxSet S.graph E_H Q.paths[j]).Nonempty)
    (hlt : unhookHi S.graph E_H Q.paths[j] hne < Q.paths[j].edges.length - 1) :
    Q.paths[j].last ∈ X := by
  have hPj : Q.paths[j].IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    (hQ.1 _ (List.getElem_mem j.2)).1
  have hEL := hPj.2.2.1
  have hhi_lt := unhookHi_lt_edges hne
  obtain ⟨hG, hE⟩ := edge_in_E_of_gt_unhookHi hPj hne hlt (by omega)
  have hJl := (hPj.2.2.2.2 ⟨Q.paths[j].edges.length - 1, by omega⟩).2.2; dsimp only at hJl
  have h1 : Q.paths[j].edges.length - 1 + 1 = Q.paths[j].verts.length - 1 := by omega
  rw [h1, List.getD_eq_getElem _ _ (by omega : Q.paths[j].verts.length - 1 < Q.paths[j].verts.length),
      path_last_eq_getElem (by omega)] at hJl
  have hlS : Q.paths[j].last ∈ S.sites :=
    (hQ.isCrookedPairing hC).1.mem_sites (mem_pairEnds_iff.mpr ⟨_, List.mem_map.mpr ⟨_, List.getElem_mem j.2, rfl⟩, Or.inr rfl⟩)
  exact hV_H_sites ⟨_, hG⟩ hE _ (by rcases hJl with ⟨_, b⟩ | ⟨a, _⟩; exact Or.inr b; exact Or.inl a) hlS

/-- Sub-helper for `ktw_4_5_hook_switch_arc`: verify the self-intersection and non-center edge
condition on `Q.paths[idx]` required by `nonCenter_hook_arc_empty`. -/
private theorem ktw_4_5_hook_switch_W_self {S : Society} {R : Rendition} (hCyl : R.IsCylindrical)
    {E_H : Finset (Fin S.graph.m)}
    (hE_av : ∀ e ∈ E_H, e.1 ∉ (R.cells[R.center]'hCyl.1).edges)
    {Q : Transaction} (hQ : Q.IsTransaction S)
    (idx : Fin Q.paths.length) (isFirst : Bool)
    (hne_idx : (outEdgeIdxSet S.graph E_H Q.paths[idx]).Nonempty)
    (q_pos : ℕ) (hql' : q_pos < (pathHook S.graph E_H Q.paths[idx] isFirst).verts.length)
    (R₁_G : Path)
    (hR1G_path : R₁_G.IsPathIn S.graph {v | v < S.graph.n} {e | ∃ h : e < S.graph.m, ⟨e, h⟩ ∈ E_H})
    (hhp_in : ((pathHook S.graph E_H Q.paths[idx] isFirst).subpath 0 q_pos).IsPathIn S.graph
      {v | v < S.graph.n} {e | ∃ h : e < S.graph.m, ⟨e, h⟩ ∈ E_H})
    (hhp_l : ((pathHook S.graph E_H Q.paths[idx] isFirst).subpath 0 q_pos).last = R₁_G.last)
    (hR1G_disj_all : ∀ k : Fin Q.paths.length, ∀ v ∈ R₁_G.verts, v ≠ R₁_G.last → v ∉ Q.paths[k].verts)
    (hR1G_last_idx :
      if isFirst then ∃ hq_le : q_pos ≤ unhookLo S.graph E_H Q.paths[idx] hne_idx,
          R₁_G.last = Q.paths[idx].verts[q_pos]'(by have h1 := (hQ.1 _ (List.getElem_mem idx.2)).1.2.2.1; simp only [← Fin.getElem_fin] at h1; have := unhookLo_lt_edges hne_idx; omega)
      else ∃ hq_le : q_pos ≤ Q.paths[idx].edges.length - (unhookHi S.graph E_H Q.paths[idx] hne_idx + 1),
          R₁_G.last = Q.paths[idx].verts[Q.paths[idx].verts.length - 1 - q_pos]'(by have h1 := (hQ.1 _ (List.getElem_mem idx.2)).1.2.2.1; simp only [← Fin.getElem_fin] at h1; have := unhookHi_lt_edges hne_idx; omega))
    (q : ℕ) (hq_def : q = if isFirst then q_pos else Q.paths[idx].verts.length - 1 - q_pos)
    (hq_cut_lt : q < Q.paths[idx].verts.length) :
    let W := ((pathHook S.graph E_H Q.paths[idx] isFirst).subpath 0 q_pos).append R₁_G.reverse
    if isFirst then
      (∀ k (hk : k < Q.paths[idx].verts.length), Q.paths[idx].verts[k]'hk ∈ W.verts → k ≤ q) ∧
      (∀ m (hm : m < q), Q.paths[idx].edges[m]'(by have := (hQ.1 _ (List.getElem_mem idx.2)).1.2.2.1; have hq' := hq_cut_lt; simp only [Fin.getElem_fin] at hq' ⊢; omega) ∉ (R.cells[R.center]'hCyl.1).edges)
    else
      (∀ k (hk : k < Q.paths[idx].verts.length), Q.paths[idx].verts[k]'hk ∈ W.verts → q ≤ k) ∧
      (∀ m (hm : q ≤ m) (hml : m < Q.paths[idx].edges.length), Q.paths[idx].edges[m]'hml ∉ (R.cells[R.center]'hCyl.1).edges) := by
  intro W
  have hPidx : Q.paths[idx].IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    (hQ.1 _ (List.getElem_mem idx.2)).1
  have hEL_idx := hPidx.2.2.1
  have hlo_idx_lt := unhookLo_lt_edges hne_idx
  have hhi_idx_lt := unhookHi_lt_edges hne_idx
  cases isFirst <;> simp only [W, Bool.false_eq_true, ↓reduceIte] at hq_def hR1G_last_idx ⊢
  · subst hq_def
    rcases hR1G_last_idx with ⟨hqle, hrl⟩
    refine ⟨fun k hk hvW => ?_, fun t ht htl => ?_⟩
    · rcases (Path.mem_append_verts_iff hhp_in.1 (Path.reverse_isPathIn hR1G_path).1
          (hhp_l.trans (Path.reverse_first hR1G_path.1).symm) _).mp hvW with hv1 | hv2
      · rcases (Path.mem_subpath_verts_iff (Nat.zero_le _) hql' _).mp hv1 with ⟨d, _, hd2, hdl, heq⟩
        have hhook_v : (pathHook S.graph E_H Q.paths[idx] false).verts =
            (Q.paths[idx].subpath (unhookHi S.graph E_H Q.paths[idx] hne_idx + 1) (Q.paths[idx].verts.length - 1)).verts.reverse := by
          simp only [pathHook, dif_pos hne_idx, Bool.false_eq_true, ↓reduceIte, Path.reverse]
        have hget_h : (pathHook S.graph E_H Q.paths[idx] false).verts[d]'hdl =
            (Q.paths[idx].subpath (unhookHi S.graph E_H Q.paths[idx] hne_idx + 1) (Q.paths[idx].verts.length - 1)).verts.reverse[d]'(hhook_v ▸ hdl) := by
          have haux : ∀ {L₁ L₂ : List ℕ} (h : L₁ = L₂) (hd : d < L₁.length), L₁[d]'hd = L₂[d]'(h ▸ hd) := by
            rintro _ _ rfl _; rfl
          exact haux hhook_v hdl
        have hsub_len : (Q.paths[idx].subpath (unhookHi S.graph E_H Q.paths[idx] hne_idx + 1) (Q.paths[idx].verts.length - 1)).verts.length =
            Q.paths[idx].verts.length - (unhookHi S.graph E_H Q.paths[idx] hne_idx + 1) := by
          rw [Path.subpath_verts_length]; omega
        rw [hget_h, List.getElem_reverse,
            Path.subpath_verts_getElem (by omega) (by omega)] at heq
        have := (List.Nodup.getElem_inj_iff hPidx.2.1).mp heq
        rw [hsub_len] at this; omega
      · have hvR : Q.paths[idx].verts[k]'hk ∈ R₁_G.verts := List.mem_reverse.mp hv2
        by_cases hvl : Q.paths[idx].verts[k]'hk = R₁_G.last
        · rw [hrl] at hvl
          have := (List.Nodup.getElem_inj_iff hPidx.2.1).mp hvl; omega
        · exact (hR1G_disj_all idx _ hvR hvl (List.getElem_mem hk)).elim
    · obtain ⟨hG, hE⟩ := edge_in_E_of_gt_unhookHi hPidx hne_idx (by omega) htl
      exact hE_av ⟨_, hG⟩ hE
  · subst hq_def
    rcases hR1G_last_idx with ⟨hqle, hrl⟩
    refine ⟨fun k hk hvW => ?_, fun t ht => ?_⟩
    · rcases (Path.mem_append_verts_iff hhp_in.1 (Path.reverse_isPathIn hR1G_path).1
          (hhp_l.trans (Path.reverse_first hR1G_path.1).symm) _).mp hvW with hv1 | hv2
      · rcases (Path.mem_subpath_verts_iff (Nat.zero_le _) hql' _).mp hv1 with ⟨d, _, hd2, hdl, heq⟩
        have hhook_v : (pathHook S.graph E_H Q.paths[idx] true).verts =
            (Q.paths[idx].subpath 0 (unhookLo S.graph E_H Q.paths[idx] hne_idx)).verts := by
          simp only [pathHook, dif_pos hne_idx, ↓reduceIte]
        have hget_h : (pathHook S.graph E_H Q.paths[idx] true).verts[d]'hdl =
            (Q.paths[idx].subpath 0 (unhookLo S.graph E_H Q.paths[idx] hne_idx)).verts[d]'(hhook_v ▸ hdl) := by
          have haux : ∀ {L₁ L₂ : List ℕ} (h : L₁ = L₂) (hd : d < L₁.length), L₁[d]'hd = L₂[d]'(h ▸ hd) := by
            rintro _ _ rfl _; rfl
          exact haux hhook_v hdl
        rw [hget_h, Path.subpath_verts_getElem (by omega) (by omega)] at heq
        have := (List.Nodup.getElem_inj_iff hPidx.2.1).mp heq; omega
      · have hvR : Q.paths[idx].verts[k]'hk ∈ R₁_G.verts := List.mem_reverse.mp hv2
        by_cases hvl : Q.paths[idx].verts[k]'hk = R₁_G.last
        · rw [hrl] at hvl
          have := (List.Nodup.getElem_inj_iff hPidx.2.1).mp hvl; omega
        · exact (hR1G_disj_all idx _ hvR hvl (List.getElem_mem hk)).elim
    · obtain ⟨hG, hE⟩ := edge_in_E_of_lt_unhookLo hPidx hne_idx (by omega : t < unhookLo S.graph E_H Q.paths[idx] hne_idx)
      exact hE_av ⟨_, hG⟩ hE

/-- Helper for `ktw_4_5_hook_switch`: construct the non-center detour `W` from the old endpoint of
`Q.paths[idx]` to `R₁_G.first` and invoke `nonCenter_hook_arc_empty` to find an empty boundary arc
between them. -/
private theorem ktw_4_5_hook_switch_arc {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    {E_H : Finset (Fin S.graph.m)} {X : Finset ℕ}
    (hE_av : ∀ e ∈ E_H, e.1 ∉ (R.cells[R.center]'hCyl.1).edges)
    (hX_sub : ∀ x ∈ X, x ∈ S.sites)
    {Q : Transaction} (hQ : Q.IsTransaction S) (hC : Q.IsCrooked S.sites)
    {m : ℕ} (slots : Fin m → Fin Q.paths.length × Bool)
    (J : Fin m → Path)
    (hJ_verts : ∀ j : Fin m, (J j).verts = (pathHook S.graph E_H Q.paths[(slots j).1] (slots j).2).verts)
    (i : Fin m) (idx : Fin Q.paths.length) (isFirst : Bool) (hslot_i : slots i = (idx, isFirst))
    (hne_idx : (outEdgeIdxSet S.graph E_H Q.paths[idx]).Nonempty)
    (q_pos : ℕ) (hq0 : 0 < q_pos) (hql : q_pos < (J i).verts.length)
    (R₁ R₁_G : Path)
    (hR1G_path : R₁_G.IsPathIn S.graph {v | v < S.graph.n} {e | ∃ h : e < S.graph.m, ⟨e, h⟩ ∈ E_H})
    (hR1G_verts : R₁_G.verts = R₁.verts) (hR1G_f : R₁_G.first = R₁.first) (hR1G_l : R₁_G.last = R₁.last)
    (hR1_f : R₁.first ∈ X) (hR1_l : R₁.last = (J i).verts[q_pos]'hql)
    (hR1_disjJ : ∀ v ∈ R₁.verts, v ≠ R₁.last → ¬ InLinkage J v)
    (hR1G_disj_all : ∀ k : Fin Q.paths.length, ∀ v ∈ R₁_G.verts, v ≠ R₁_G.last → v ∉ Q.paths[k].verts)
    (hR1G_last_idx :
      if isFirst then ∃ hq_le : q_pos ≤ unhookLo S.graph E_H Q.paths[idx] hne_idx,
          R₁_G.last = Q.paths[idx].verts[q_pos]'(by have h1 := (hQ.1 _ (List.getElem_mem idx.2)).1.2.2.1; simp only [← Fin.getElem_fin] at h1; have := unhookLo_lt_edges hne_idx; omega)
      else ∃ hq_le : q_pos ≤ Q.paths[idx].edges.length - (unhookHi S.graph E_H Q.paths[idx] hne_idx + 1),
          R₁_G.last = Q.paths[idx].verts[Q.paths[idx].verts.length - 1 - q_pos]'(by have h1 := (hQ.1 _ (List.getElem_mem idx.2)).1.2.2.1; simp only [← Fin.getElem_fin] at h1; have := unhookHi_lt_edges hne_idx; omega))
    (hR1G_last_inner : R₁_G.last ∈ Q.paths[idx].inner)
    (hR1G_not_ends : R₁_G.first ∉ Q.ends) :
    ∃ b_arc : Bool, ∀ z ∈ Q.ends,
      ¬ (let x := if isFirst then Q.paths[idx].first else Q.paths[idx].last
         if b_arc then CyclicBetween (S.sites.idxOf x) (S.sites.idxOf R₁_G.first) (S.sites.idxOf z)
         else CyclicBetween (S.sites.idxOf R₁_G.first) (S.sites.idxOf x) (S.sites.idxOf z)) := by
  have hPidx : Q.paths[idx].IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    (hQ.1 _ (List.getElem_mem idx.2)).1
  have hEL_idx := hPidx.2.2.1
  have hlo_idx_lt := unhookLo_lt_edges hne_idx
  have hhi_idx_lt := unhookHi_lt_edges hne_idx
  have hJv : (J i).verts = (pathHook S.graph E_H Q.paths[idx] isFirst).verts := by
    simpa only [hslot_i] using hJ_verts i
  have hql' : q_pos < (pathHook S.graph E_H Q.paths[idx] isFirst).verts.length := hJv ▸ hql
  have hget : (J i).verts[q_pos]'hql = (pathHook S.graph E_H Q.paths[idx] isFirst).verts[q_pos]'hql' := by
    have haux : ∀ {L₁ L₂ : List ℕ} (h : L₁ = L₂) (hq : q_pos < L₁.length), L₁[q_pos]'hq = L₂[q_pos]'(h ▸ hq) := by
      rintro _ _ rfl _; rfl
    exact haux hJv hql
  let hook_pref : Path := (pathHook S.graph E_H Q.paths[idx] isFirst).subpath 0 q_pos
  have hhook_in := pathHook_isPathIn_E hPidx hne_idx isFirst
  have hhp_in : hook_pref.IsPathIn S.graph {v | v < S.graph.n} {e | ∃ h : e < S.graph.m, ⟨e, h⟩ ∈ E_H} :=
    Path.subpath_isPathIn hhook_in (Nat.zero_le q_pos) hql'
  have hhp_l : hook_pref.last = R₁_G.last := by
    rw [Path.subpath_last (Nat.zero_le q_pos) hql', hR1G_l, hR1_l, hget]
  let W : Path := hook_pref.append R₁_G.reverse
  have hW_in_E : W.IsPathIn S.graph {v | v < S.graph.n} {e | ∃ h : e < S.graph.m, ⟨e, h⟩ ∈ E_H} := by
    apply Path.append_isPathIn hhp_in (Path.reverse_isPathIn hR1G_path)
    · exact hhp_l.trans (Path.reverse_first hR1G_path.1).symm
    · intro v hv1 hv2
      have hvR : v ∈ R₁_G.verts := List.mem_reverse.mp hv2
      by_contra hne_l
      have hne_R : v ≠ R₁_G.last := fun h => hne_l (h.trans hhp_l.symm)
      have hvJ : InLinkage J v := by
        refine ⟨i, ?_⟩
        rw [hJv]
        rcases (Path.mem_subpath_verts_iff (Nat.zero_le q_pos) hql' v).mp hv1 with ⟨t, _, _, ht, rfl⟩
        exact List.getElem_mem ht
      exact hR1_disjJ v (hR1G_verts ▸ hvR) (hR1G_l ▸ hne_R) hvJ
  have hW_in : W.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    ⟨hW_in_E.1, hW_in_E.2.1, hW_in_E.2.2.1, hW_in_E.2.2.2.1,
      fun k => ⟨(hW_in_E.2.2.2.2 k).1, (hW_in_E.2.2.2.2 k).1, (hW_in_E.2.2.2.2 k).2.2⟩⟩
  have hW_av : ∀ e ∈ W.edges, e ∉ (R.cells[R.center]'hCyl.1).edges := fun e he => by
    rcases List.mem_iff_getElem.mp he with ⟨t, ht, rfl⟩
    obtain ⟨hG, hE⟩ := (hW_in_E.2.2.2.2 ⟨t, ht⟩).2.1
    exact hE_av ⟨_, hG⟩ hE
  have hW_f : W.first = if isFirst then Q.paths[idx].first else Q.paths[idx].last := by
    rw [Path.append_first hhp_in.1, Path.subpath_first (Nat.zero_le _) hql',
        path_first_eq_getElem0 (List.length_pos_of_ne_nil hhook_in.1)]
    simp only [pathHook, dif_pos hne_idx]
    cases isFirst
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hsub := Path.subpath_isPathIn hPidx (show unhookHi S.graph E_H Q.paths[idx] hne_idx + 1 ≤ Q.paths[idx].verts.length - 1 by omega) (by omega)
      exact (Path.reverse_first hsub.1).trans ((Path.subpath_last (by omega) (by omega)).trans (path_last_eq_getElem (by omega)))
    · simp only [↓reduceIte]
      exact (Path.subpath_first (Nat.zero_le _) (by omega)).trans (path_first_eq_getElem0 (by omega))
  have hW_l : W.last = R₁_G.first :=
    (Path.append_last hhp_in.1 (Path.reverse_isPathIn hR1G_path).1
      (hhp_l.trans (Path.reverse_first hR1G_path.1).symm)).trans (Path.reverse_last hR1G_path.1)
  have hW_other : ∀ k : Fin Q.paths.length, k ≠ idx → ∀ v ∈ Q.paths[k].verts, v ∉ W.verts := by
    intro k hne v hvQ hvW
    rcases (Path.mem_append_verts_iff hhp_in.1 (Path.reverse_isPathIn hR1G_path).1
      (hhp_l.trans (Path.reverse_first hR1G_path.1).symm) v).mp hvW with hv1 | hv2
    · have hv_idx : v ∈ Q.paths[idx].verts := by
        rcases (Path.mem_subpath_verts_iff (Nat.zero_le _) hql' v).mp hv1 with ⟨t, _, _, ht, hveq⟩
        have hm : v ∈ (pathHook S.graph E_H Q.paths[idx] isFirst).verts := hveq ▸ List.getElem_mem ht
        simp only [pathHook, dif_pos hne_idx] at hm
        cases isFirst <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm
        · rcases (Path.mem_subpath_verts_iff (by omega) (by omega) v).mp (List.mem_reverse.mp hm) with ⟨u, _, _, hu, heq⟩
          exact heq ▸ List.getElem_mem hu
        · rcases (Path.mem_subpath_verts_iff (Nat.zero_le _) (by omega) v).mp hm with ⟨u, _, _, hu, heq⟩
          exact heq ▸ List.getElem_mem hu
      exact hQ.2.1 k idx hne v hvQ hv_idx
    · have hvR : v ∈ R₁_G.verts := List.mem_reverse.mp hv2
      by_cases hvl : v = R₁_G.last
      · exact hQ.2.1 k idx hne v hvQ (hvl ▸ (Path.mem_inner_iff hPidx.2.1 hPidx.1 _).mp hR1G_last_inner |>.1)
      · exact hR1G_disj_all k v hvR hvl hvQ
  have hq_cut_lt : (if isFirst then q_pos else Q.paths[idx].verts.length - 1 - q_pos) < Q.paths[idx].verts.length := by
    cases isFirst <;> simp only [Bool.false_eq_true, ↓reduceIte] at hR1G_last_idx ⊢
    · rcases hR1G_last_idx with ⟨hqle, _⟩; omega
    · rcases hR1G_last_idx with ⟨hqle, _⟩; omega
  obtain ⟨b_arc, hb_empty⟩ := T.nonCenter_hook_arc_empty hS hR hCyl hQ hC idx isFirst hW_in hW_f
    (hW_l ▸ hX_sub _ (hR1G_f ▸ hR1_f)) (hW_l ▸ hR1G_not_ends) hW_av hW_other
    (if isFirst then q_pos else Q.paths[idx].verts.length - 1 - q_pos) hq_cut_lt
    (ktw_4_5_hook_switch_W_self hCyl hE_av hQ idx isFirst hne_idx q_pos hql' R₁_G hR1G_path
      hhp_in hhp_l hR1G_disj_all hR1G_last_idx _ rfl hq_cut_lt)
  refine ⟨b_arc, fun z hz => ?_⟩
  simpa only [hW_f, hW_l] using hb_empty z hz

/-- Helper 2 for `ktw_4_5_hook_switch`: construct the switched path `Q_new` and verify its path
validity, properness, endpoints, and pairwise vertex-disjointness in `Q' := ⟨Q.paths.set idx.1 Q_new⟩`. -/
private theorem ktw_4_5_hook_switch_build {S : Society} {E_H : Finset (Fin S.graph.m)}
    {Q : Transaction} (hQ : Q.IsTransaction S)
    (idx : Fin Q.paths.length) (isFirst : Bool)
    (hne_idx : (outEdgeIdxSet S.graph E_H Q.paths[idx]).Nonempty)
    (q_pos : ℕ) (hq0 : 0 < q_pos)
    (R₁_G : Path)
    (hR1G_path : R₁_G.IsPathIn S.graph {v | v < S.graph.n} {e | ∃ h : e < S.graph.m, ⟨e, h⟩ ∈ E_H})
    (hR1G_disj_all : ∀ k : Fin Q.paths.length, ∀ v ∈ R₁_G.verts, v ≠ R₁_G.last → v ∉ Q.paths[k].verts)
    (hR1G_last_idx :
      if isFirst then ∃ hq_le : q_pos ≤ unhookLo S.graph E_H Q.paths[idx] hne_idx,
          R₁_G.last = Q.paths[idx].verts[q_pos]'(by have h1 := (hQ.1 _ (List.getElem_mem idx.2)).1.2.2.1; simp only [← Fin.getElem_fin] at h1; have := unhookLo_lt_edges hne_idx; omega)
      else ∃ hq_le : q_pos ≤ Q.paths[idx].edges.length - (unhookHi S.graph E_H Q.paths[idx] hne_idx + 1),
          R₁_G.last = Q.paths[idx].verts[Q.paths[idx].verts.length - 1 - q_pos]'(by have h1 := (hQ.1 _ (List.getElem_mem idx.2)).1.2.2.1; simp only [← Fin.getElem_fin] at h1; have := unhookHi_lt_edges hne_idx; omega))
    (hR1G_last_inner : R₁_G.last ∈ Q.paths[idx].inner)
    (hR1G_proper : ∀ v ∈ R₁_G.verts, v ≠ R₁_G.first → v ∉ S.sites) :
    let Q_new : Path :=
      if isFirst then R₁_G.append (Q.paths[idx].subpath q_pos (Q.paths[idx].verts.length - 1))
      else (Q.paths[idx].subpath 0 (Q.paths[idx].verts.length - 1 - q_pos)).append R₁_G.reverse
    let Q' : Transaction := ⟨Q.paths.set idx.1 Q_new⟩
    Q_new.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
    (∀ v ∈ Q_new.inner, v ∉ S.sites) ∧
    Q_new.first = (if isFirst then R₁_G.first else Q.paths[idx].first) ∧
    Q_new.last = (if isFirst then Q.paths[idx].last else R₁_G.first) ∧
    (∀ j₁ j₂ : Fin Q'.paths.length, j₁ ≠ j₂ → ∀ v ∈ Q'.paths[j₁].verts, v ∉ Q'.paths[j₂].verts) := by
  intro Q_new Q'
  have hPidx : Q.paths[idx].IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    (hQ.1 _ (List.getElem_mem idx.2)).1
  have hEL_idx := hPidx.2.2.1
  have hlo_idx_lt := unhookLo_lt_edges hne_idx
  have hhi_idx_lt := unhookHi_lt_edges hne_idx
  have hR1G_G : R₁_G.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    ⟨hR1G_path.1, hR1G_path.2.1, hR1G_path.2.2.1, hR1G_path.2.2.2.1,
      fun t => ⟨(hR1G_path.2.2.2.2 t).1, (hR1G_path.2.2.2.2 t).1, (hR1G_path.2.2.2.2 t).2.2⟩⟩
  have hQnew_path : Q_new.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      (∀ v ∈ Q_new.inner, v ∉ S.sites) ∧
      Q_new.first = (if isFirst then R₁_G.first else Q.paths[idx].first) ∧
      Q_new.last = (if isFirst then Q.paths[idx].last else R₁_G.first) := by
    cases isFirst <;> simp only [Q_new, Bool.false_eq_true, ↓reduceIte] at hR1G_last_idx ⊢
    · rcases hR1G_last_idx with ⟨hqle, hrl⟩
      let cut := Q.paths[idx].verts.length - 1 - q_pos
      have hsub := Path.subpath_isPathIn hPidx (Nat.zero_le cut) (by omega)
      have hjoin : (Q.paths[idx].subpath 0 cut).last = R₁_G.reverse.first := by
        rw [Path.subpath_last (Nat.zero_le cut) (by omega), Path.reverse_first hR1G_G.1]
        exact hrl.symm
      have hdisj : ∀ v ∈ (Q.paths[idx].subpath 0 cut).verts, v ∈ R₁_G.reverse.verts →
          v = (Q.paths[idx].subpath 0 cut).last := by
        intro v hv1 hv2
        by_contra hne
        have hvQ : v ∈ Q.paths[idx].verts := by
          rcases (Path.mem_subpath_verts_iff (Nat.zero_le cut) (by omega) v).mp hv1 with ⟨t, _, _, ht, rfl⟩
          exact List.getElem_mem ht
        have hneR : v ≠ R₁_G.last := fun h => hne (h.trans ((Path.reverse_first hR1G_G.1).symm.trans hjoin.symm))
        exact hR1G_disj_all idx v (List.mem_reverse.mp hv2) hneR hvQ
      have happ := Path.append_isPathIn hsub (Path.reverse_isPathIn hR1G_G) hjoin hdisj
      have hf : ((Q.paths[idx].subpath 0 cut).append R₁_G.reverse).first = Q.paths[idx].first := by
        rw [Path.append_first hsub.1, Path.subpath_first (Nat.zero_le cut) (by omega)]
        exact path_first_eq_getElem0 (List.length_pos_of_ne_nil hPidx.1)
      have hl : ((Q.paths[idx].subpath 0 cut).append R₁_G.reverse).last = R₁_G.first :=
        (Path.append_last hsub.1 (Path.reverse_isPathIn hR1G_G).1 hjoin).trans (Path.reverse_last hR1G_G.1)
      refine ⟨happ, fun v hv => ?_, hf, hl⟩
      rw [Path.mem_inner_iff happ.2.1 happ.1, hf, hl] at hv
      rcases (Path.mem_append_verts_iff hsub.1 (Path.reverse_isPathIn hR1G_G).1 hjoin v).mp hv.1 with hv1 | hv2
      · rcases (Path.mem_subpath_verts_iff (Nat.zero_le cut) (by omega) v).mp hv1 with ⟨t, _, ht2, ht, rfl⟩
        have hinner_Q : Q.paths[idx].verts[t]'ht ∈ Q.paths[idx].inner := by
          rw [Path.mem_inner_iff hPidx.2.1 hPidx.1]
          refine ⟨List.getElem_mem ht, hv.2.1, fun h => ?_⟩
          rw [← path_last_eq_getElem (List.length_pos_of_ne_nil hPidx.1)] at h
          have := (List.Nodup.getElem_inj_iff hPidx.2.1).mp h; omega
        exact (hQ.1 _ (List.getElem_mem idx.2)).2 _ hinner_Q
      · exact hR1G_proper v (List.mem_reverse.mp hv2) hv.2.2
    · rcases hR1G_last_idx with ⟨hqle, hrl⟩
      have hsub := Path.subpath_isPathIn hPidx (show q_pos ≤ Q.paths[idx].verts.length - 1 by omega) (by omega)
      have hjoin : R₁_G.last = (Q.paths[idx].subpath q_pos (Q.paths[idx].verts.length - 1)).first := by
        rw [Path.subpath_first (by omega) (by omega)]; exact hrl
      have hdisj : ∀ v ∈ R₁_G.verts, v ∈ (Q.paths[idx].subpath q_pos (Q.paths[idx].verts.length - 1)).verts →
          v = R₁_G.last := by
        intro v hv1 hv2
        by_contra hne
        have hvQ : v ∈ Q.paths[idx].verts := by
          rcases (Path.mem_subpath_verts_iff (by omega) (by omega) v).mp hv2 with ⟨t, _, _, ht, rfl⟩
          exact List.getElem_mem ht
        exact hR1G_disj_all idx v hv1 hne hvQ
      have happ := Path.append_isPathIn hR1G_G hsub hjoin hdisj
      have hf : (R₁_G.append (Q.paths[idx].subpath q_pos (Q.paths[idx].verts.length - 1))).first = R₁_G.first :=
        Path.append_first hR1G_G.1
      have hl : (R₁_G.append (Q.paths[idx].subpath q_pos (Q.paths[idx].verts.length - 1))).last = Q.paths[idx].last := by
        rw [Path.append_last hR1G_G.1 hsub.1 hjoin, Path.subpath_last (by omega) (by omega)]
        exact path_last_eq_getElem (List.length_pos_of_ne_nil hPidx.1)
      refine ⟨happ, fun v hv => ?_, hf, hl⟩
      rw [Path.mem_inner_iff happ.2.1 happ.1, hf, hl] at hv
      rcases (Path.mem_append_verts_iff hR1G_G.1 hsub.1 hjoin v).mp hv.1 with hv1 | hv2
      · exact hR1G_proper v hv1 hv.2.1
      · rcases (Path.mem_subpath_verts_iff (by omega) (by omega) v).mp hv2 with ⟨t, ht1, _, ht, rfl⟩
        have hinner_Q : Q.paths[idx].verts[t]'ht ∈ Q.paths[idx].inner := by
          rw [Path.mem_inner_iff hPidx.2.1 hPidx.1]
          refine ⟨List.getElem_mem ht, fun h => ?_, hv.2.2⟩
          rw [← path_first_eq_getElem0 (List.length_pos_of_ne_nil hPidx.1)] at h
          have := (List.Nodup.getElem_inj_iff hPidx.2.1).mp h; omega
        exact (hQ.1 _ (List.getElem_mem idx.2)).2 _ hinner_Q
  have hlen : Q'.paths.length = Q.paths.length := List.length_set
  have hQnew_sub : ∀ w ∈ Q_new.verts, w ∈ Q.paths[idx].verts ∨ w ∈ R₁_G.verts := by
    intro w hw
    cases isFirst <;> simp only [Q_new, Bool.false_eq_true, ↓reduceIte] at hw hR1G_last_idx
    · rcases hR1G_last_idx with ⟨hqle, hrl⟩
      have hsub := Path.subpath_isPathIn hPidx (Nat.zero_le (Q.paths[idx].verts.length - 1 - q_pos)) (by omega)
      have hjoin : (Q.paths[idx].subpath 0 (Q.paths[idx].verts.length - 1 - q_pos)).last = R₁_G.reverse.first := by
        rw [Path.subpath_last (Nat.zero_le _) (by omega), Path.reverse_first hR1G_path.1]; exact hrl.symm
      rcases (Path.mem_append_verts_iff hsub.1 (Path.reverse_isPathIn hR1G_path).1 hjoin w).mp hw with h1 | h2
      · rcases (Path.mem_subpath_verts_iff (Nat.zero_le _) (by omega) w).mp h1 with ⟨t, _, _, ht, rfl⟩
        exact Or.inl (List.getElem_mem ht)
      · exact Or.inr (List.mem_reverse.mp h2)
    · rcases hR1G_last_idx with ⟨hqle, hrl⟩
      have hsub := Path.subpath_isPathIn hPidx (show q_pos ≤ Q.paths[idx].verts.length - 1 by omega) (by omega)
      have hjoin : R₁_G.last = (Q.paths[idx].subpath q_pos (Q.paths[idx].verts.length - 1)).first := by
        rw [Path.subpath_first (by omega) (by omega)]; exact hrl
      rcases (Path.mem_append_verts_iff hR1G_path.1 hsub.1 hjoin w).mp hw with h1 | h2
      · exact Or.inr h1
      · rcases (Path.mem_subpath_verts_iff (by omega) (by omega) w).mp h2 with ⟨t, _, _, ht, rfl⟩
        exact Or.inl (List.getElem_mem ht)
  refine ⟨hQnew_path.1, hQnew_path.2.1, hQnew_path.2.2.1, hQnew_path.2.2.2, ?_⟩
  intro j₁ j₂ hne v hv1 hv2
  have hj1' : j₁.1 < Q.paths.length := hlen ▸ j₁.2
  have hj2' : j₂.1 < Q.paths.length := hlen ▸ j₂.2
  by_cases h1 : j₁.1 = idx.1
  · have h2 : j₂.1 ≠ idx.1 := fun h => hne (Fin.ext (h1.trans h.symm))
    rw [Fin.getElem_fin] at hv1 hv2
    have hv1' : v ∈ Q_new.verts := by
      have hg : Q'.paths[j₁.1]'j₁.2 = Q_new := by
        have : Q'.paths[j₁.1]'j₁.2 = Q'.paths[idx.1]'(h1 ▸ j₁.2) := by congr 1
        exact this.trans (List.getElem_set_self _)
      exact hg ▸ hv1
    have hv2' : v ∈ (Q.paths[j₂.1]'hj2').verts := by
      have hg : Q'.paths[j₂.1]'j₂.2 = Q.paths[j₂.1]'hj2' := List.getElem_set_ne (Ne.symm h2) j₂.2
      exact hg ▸ hv2
    rcases hQnew_sub v hv1' with hQ1 | hR1
    · exact hQ.2.1 idx ⟨j₂.1, hj2'⟩ (fun h => h2 (congrArg Fin.val h).symm) v hQ1 hv2'
    · by_cases hvl : v = R₁_G.last
      · exact hQ.2.1 idx ⟨j₂.1, hj2'⟩ (fun h => h2 (congrArg Fin.val h).symm) v
          (hvl ▸ (Path.mem_inner_iff hPidx.2.1 hPidx.1 _).mp hR1G_last_inner |>.1) hv2'
      · exact hR1G_disj_all ⟨j₂.1, hj2'⟩ v hR1 hvl hv2'
  · by_cases h2 : j₂.1 = idx.1
    · rw [Fin.getElem_fin] at hv1 hv2
      have hv1' : v ∈ (Q.paths[j₁.1]'hj1').verts := by
        have hg : Q'.paths[j₁.1]'j₁.2 = Q.paths[j₁.1]'hj1' := List.getElem_set_ne (Ne.symm h1) j₁.2
        exact hg ▸ hv1
      have hv2' : v ∈ Q_new.verts := by
        have hg : Q'.paths[j₂.1]'j₂.2 = Q_new := by
          have : Q'.paths[j₂.1]'j₂.2 = Q'.paths[idx.1]'(h2 ▸ j₂.2) := by congr 1
          exact this.trans (List.getElem_set_self _)
        exact hg ▸ hv2
      rcases hQnew_sub v hv2' with hQ2 | hR2
      · exact hQ.2.1 ⟨j₁.1, hj1'⟩ idx (fun h => h1 (congrArg Fin.val h)) v hv1' hQ2
      · by_cases hvl : v = R₁_G.last
        · exact hQ.2.1 ⟨j₁.1, hj1'⟩ idx (fun h => h1 (congrArg Fin.val h)) v hv1'
            (hvl ▸ (Path.mem_inner_iff hPidx.2.1 hPidx.1 _).mp hR1G_last_inner |>.1)
        · exact hR1G_disj_all ⟨j₁.1, hj1'⟩ v hR2 hvl hv1'
    · rw [Fin.getElem_fin] at hv1 hv2
      have hg1 : Q'.paths[j₁.1]'j₁.2 = Q.paths[j₁.1]'hj1' := List.getElem_set_ne (Ne.symm h1) j₁.2
      have hg2 : Q'.paths[j₂.1]'j₂.2 = Q.paths[j₂.1]'hj2' := List.getElem_set_ne (Ne.symm h2) j₂.2
      exact hQ.2.1 ⟨j₁.1, hj1'⟩ ⟨j₂.1, hj2'⟩ (fun h => hne (Fin.ext (congrArg (Fin.val : Fin Q.paths.length → ℕ) h))) v (hg1 ▸ hv1) (hg2 ▸ hv2)

/-- Helper 3 for `ktw_4_5_hook_switch`: every vertex of `R₁_G` lies in `V_H`, and every vertex of
`R₁_G` other than `R₁_G.last` avoids every path of `Q`. -/
private theorem ktw_4_5_hook_switch_disj {S : Society} {E_H : Finset (Fin S.graph.m)} {X Y : Finset ℕ}
    (hV_H_sites : ∀ e ∈ E_H, ∀ v, ((S.graph.edge e).1 = v ∨ (S.graph.edge e).2 = v) → v ∈ S.sites → v ∈ X)
    {Q : Transaction} (hQ : Q.IsTransaction S) (hC : Q.IsCrooked S.sites)
    (hQ_ne : ∀ k : Fin Q.paths.length, (outEdgeIdxSet S.graph E_H Q.paths[k]).Nonempty)
    (hY_spec : ∀ v, v ∈ Y ↔
      (v ∈ X ∨ ∃ e ∈ E_H, (S.graph.edge e).1 = v ∨ (S.graph.edge e).2 = v) ∧
      ∃ k : Fin Q.paths.length, v ∈ (unhookedCore S.graph E_H Q.paths[k]).verts)
    {m : ℕ} (slots : Fin m → Fin Q.paths.length × Bool)
    (hslots_bij : ∀ q : Fin Q.paths.length, ∀ b : Bool,
      ((if b then Q.paths[q].first else Q.paths[q].last) ∈ X) ↔ ∃ i : Fin m, slots i = (q, b))
    (J : Fin m → Path)
    (hJ_verts : ∀ i : Fin m, (J i).verts = (pathHook S.graph E_H Q.paths[(slots i).1] (slots i).2).verts)
    (R₁ R₁_G : Path)
    (hR1G_path : R₁_G.IsPathIn S.graph {v | v < S.graph.n} {e | ∃ h : e < S.graph.m, ⟨e, h⟩ ∈ E_H})
    (hR1G_verts : R₁_G.verts = R₁.verts) (hR1G_f : R₁_G.first = R₁.first) (hR1G_l : R₁_G.last = R₁.last)
    (hR1_f : R₁.first ∈ X)
    (hR1_disjJ : ∀ v ∈ R₁.verts, v ≠ R₁.last → ¬ InLinkage J v)
    (hR1_intY : ∀ v ∈ R₁.verts, v ≠ R₁.last → v ∉ Y) :
    (∀ v ∈ R₁_G.verts, v ∈ X ∨ ∃ e ∈ E_H, (S.graph.edge e).1 = v ∨ (S.graph.edge e).2 = v) ∧
    (∀ k : Fin Q.paths.length, ∀ v ∈ R₁_G.verts, v ≠ R₁_G.last → v ∉ Q.paths[k].verts) := by
  have hR1G_VH : ∀ v ∈ R₁_G.verts, v ∈ X ∨ ∃ e ∈ E_H, (S.graph.edge e).1 = v ∨ (S.graph.edge e).2 = v := by
    intro v hv
    rcases List.mem_iff_getElem.mp hv with ⟨t, ht, rfl⟩
    by_cases ht0 : R₁_G.edges.length = 0
    · have ht0' : t = 0 := by have := hR1G_path.2.2.1; omega
      subst ht0'; left; rw [path_first_eq_getElem0 ht, hR1G_f]; exact hR1_f
    · right
      have hEL := hR1G_path.2.2.1
      by_cases hte : t < R₁_G.edges.length
      · obtain ⟨hG, hE⟩ := (hR1G_path.2.2.2.2 ⟨t, hte⟩).2.1
        have hJ := (hR1G_path.2.2.2.2 ⟨t, hte⟩).2.2
        dsimp only at hJ; rw [List.getD_eq_getElem _ _ ht] at hJ
        exact ⟨⟨_, hG⟩, hE, by rcases hJ with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2⟩
      · obtain ⟨hG, hE⟩ := (hR1G_path.2.2.2.2 ⟨t - 1, by omega⟩).2.1
        have hJ := (hR1G_path.2.2.2.2 ⟨t - 1, by omega⟩).2.2
        dsimp only at hJ
        have ht1 : t - 1 + 1 = t := by omega
        rw [ht1, List.getD_eq_getElem _ _ ht] at hJ
        exact ⟨⟨_, hG⟩, hE, by rcases hJ with ⟨_, h2⟩ | ⟨h1, _⟩; exact Or.inr h2; exact Or.inl h1⟩
  refine ⟨hR1G_VH, fun k v hvR hne hvQ => ?_⟩
  have hvR' : v ∈ R₁.verts := hR1G_verts ▸ hvR
  have hne' : v ≠ R₁.last := hR1G_l ▸ hne
  have hnotJ : ¬ InLinkage J v := hR1_disjJ v hvR' hne'
  have hnotY : v ∉ Y := hR1_intY v hvR' hne'
  have hPk : Q.paths[k].IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    (hQ.1 _ (List.getElem_mem k.2)).1
  have hEL := hPk.2.2.1
  have hnek := hQ_ne k
  rcases List.mem_iff_getElem.mp hvQ with ⟨t, ht, rfl⟩
  by_cases h1 : t < unhookLo S.graph E_H Q.paths[k] hnek
  · have hfX := ktw_4_5_first_in_X hV_H_sites hQ hC k hnek (by omega)
    obtain ⟨j, hj⟩ := (hslots_bij k true).mp hfX
    apply hnotJ; refine ⟨j, ?_⟩
    have hj1 : (slots j).1 = k := congrArg Prod.fst hj
    have hj2 : (slots j).2 = true := congrArg Prod.snd hj
    have hslot_eq : Q.paths[(slots j).1] = Q.paths[k] := congrArg (fun x : Fin Q.paths.length => Q.paths[x]) hj1
    rw [hJ_verts j, hslot_eq, hj2]
    simp only [pathHook, dif_pos hnek, ↓reduceIte]
    exact (Path.mem_subpath_verts_iff (Nat.zero_le _) (by have := unhookLo_lt_edges hnek; omega) _).mpr
      ⟨t, Nat.zero_le t, le_of_lt h1, ht, rfl⟩
  · by_cases h2 : t ≤ unhookHi S.graph E_H Q.paths[k] hnek + 1
    · apply hnotY; rw [hY_spec]
      refine ⟨hR1G_VH _ hvR, k, ?_⟩
      simp only [unhookedCore, dif_pos hnek]
      exact (Path.mem_subpath_verts_iff (by have := unhookLo_le_hi hnek; omega)
        (by have := unhookHi_lt_edges hnek; omega) _).mpr ⟨t, by omega, h2, ht, rfl⟩
    · have hlX := ktw_4_5_last_in_X hV_H_sites hQ hC k hnek (by omega)
      obtain ⟨j, hj⟩ := (hslots_bij k false).mp hlX
      apply hnotJ; refine ⟨j, ?_⟩
      have hj1 : (slots j).1 = k := congrArg Prod.fst hj
      have hj2 : (slots j).2 = false := congrArg Prod.snd hj
      have hslot_eq : Q.paths[(slots j).1] = Q.paths[k] := congrArg (fun x : Fin Q.paths.length => Q.paths[x]) hj1
      rw [hJ_verts j, hslot_eq, hj2]
      simp only [pathHook, dif_pos hnek, Bool.false_eq_true, ↓reduceIte, Path.reverse]
      exact List.mem_reverse.mpr ((Path.mem_subpath_verts_iff (by have := unhookHi_lt_edges hnek; omega)
        (by omega) _).mpr ⟨t, by omega, by omega, ht, rfl⟩)

/-- Helper 5 for `ktw_4_5_hook_switch`: assemble `Q'`, prove crookedness/transactionhood, and
verify unhooked-core invariance and hook updates. -/
private theorem ktw_4_5_hook_switch_finish {S : Society}
    (hS : S.IsValid)
    {E_H : Finset (Fin S.graph.m)} {X : Finset ℕ}
    (hX_sub : ∀ x ∈ X, x ∈ S.sites)
    {Q : Transaction} (hQ : Q.IsTransaction S) (hC : Q.IsCrooked S.sites)
    {k_h : ℕ} (slots : Fin k_h → Fin Q.paths.length × Bool)
    (hslots_inj : Function.Injective slots)
    (hslots_bij : ∀ (k : Fin Q.paths.length) (b : Bool),
      (if b then Q.paths[k].first else Q.paths[k].last) ∈ X ↔ ∃ j : Fin k_h, slots j = (k, b))
    (J : Fin k_h → Path)
    (hJ_verts : ∀ j : Fin k_h, (J j).verts = (pathHook S.graph E_H Q.paths[(slots j).1] (slots j).2).verts)
    (i : Fin k_h) (idx : Fin Q.paths.length) (isFirst : Bool)
    (hslot_i : slots i = (idx, isFirst))
    (hne_idx : (outEdgeIdxSet S.graph E_H Q.paths[idx]).Nonempty)
    (q_pos : ℕ) (hq0 : 0 < q_pos)
    (R₁ R₁_G : Path)
    (hR1G_path : R₁_G.IsPathIn S.graph {v | v < S.graph.n} {e | ∃ h : e < S.graph.m, ⟨e, h⟩ ∈ E_H})
    (hR1G_verts : R₁_G.verts = R₁.verts)
    (hR1G_f : R₁_G.first = R₁.first)
    (hR1_f : R₁.first ∈ X)
    (hR1G_disj_all : ∀ k : Fin Q.paths.length, ∀ v ∈ R₁_G.verts, v ≠ R₁_G.last → v ∉ Q.paths[k].verts)
    (hR1G_last_idx : if isFirst then
        ∃ hq_le : q_pos ≤ unhookLo S.graph E_H Q.paths[idx] hne_idx,
          R₁_G.last = Q.paths[idx].verts[q_pos]'(by
            have h1 : Q.paths[idx].edges.length + 1 = Q.paths[idx].verts.length :=
              (hQ.1 _ (List.getElem_mem idx.2)).1.2.2.1
            have := unhookLo_lt_edges hne_idx; omega)
      else
        ∃ hq_le : q_pos ≤ Q.paths[idx].edges.length - (unhookHi S.graph E_H Q.paths[idx] hne_idx + 1),
          R₁_G.last = Q.paths[idx].verts[Q.paths[idx].verts.length - 1 - q_pos]'(by
            have h1 : Q.paths[idx].edges.length + 1 = Q.paths[idx].verts.length :=
              (hQ.1 _ (List.getElem_mem idx.2)).1.2.2.1
            have := unhookHi_lt_edges hne_idx; omega))
    (hR1G_last_inner : R₁_G.last ∈ Q.paths[idx].inner)
    (hR1G_not_ends : R₁_G.first ∉ Q.ends)
    (hR1G_proper : ∀ v ∈ R₁_G.verts, v ≠ R₁_G.first → v ∉ S.sites)
    (b_arc : Bool)
    (hb_empty : ∀ z ∈ Q.ends, ¬ (if b_arc then
        CyclicBetween (S.sites.idxOf (if isFirst then Q.paths[idx].first else Q.paths[idx].last))
          (S.sites.idxOf R₁_G.first) (S.sites.idxOf z)
      else
        CyclicBetween (S.sites.idxOf R₁_G.first)
          (S.sites.idxOf (if isFirst then Q.paths[idx].first else Q.paths[idx].last)) (S.sites.idxOf z))) :
    ∃ Q' : Transaction,
      Q'.IsTransaction S ∧ Q'.IsCrooked S.sites ∧
      ∃ hlen : Q'.paths.length = Q.paths.length,
        (∀ k : Fin Q.paths.length,
          unhookedCore S.graph E_H (Q'.paths[k.1]'(hlen.symm ▸ k.2)) =
            unhookedCore S.graph E_H Q.paths[k]) ∧
        (∀ k : Fin Q.paths.length,
          ((Q'.paths[k.1]'(hlen.symm ▸ k.2)).first ∈ X ↔ Q.paths[k].first ∈ X) ∧
          ((Q'.paths[k.1]'(hlen.symm ▸ k.2)).last ∈ X ↔ Q.paths[k].last ∈ X)) ∧
        (∀ j : Fin k_h,
          (Function.update J i (R₁.append ((J i).subpath q_pos ((J i).verts.length - 1))) j).verts =
            (pathHook S.graph E_H (Q'.paths[(slots j).1.1]'(hlen.symm ▸ (slots j).1.2)) (slots j).2).verts) := by
  have hPidx : Q.paths[idx].IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    (hQ.1 _ (List.getElem_mem idx.2)).1
  have hJv : (J i).verts = (pathHook S.graph E_H Q.paths[idx] isFirst).verts := by
    have h1 : (slots i).1 = idx := congrArg Prod.fst hslot_i
    have h2 : (slots i).2 = isFirst := congrArg Prod.snd hslot_i
    have h3 : Q.paths[(slots i).1] = Q.paths[idx] := congrArg (fun k : Fin Q.paths.length => Q.paths[k]) h1
    have h := hJ_verts i
    rw [h3, h2] at h
    exact h
  let Q_new : Path :=
    if isFirst then R₁_G.append (Q.paths[idx].subpath q_pos (Q.paths[idx].verts.length - 1))
    else (Q.paths[idx].subpath 0 (Q.paths[idx].verts.length - 1 - q_pos)).append R₁_G.reverse
  let Q' : Transaction := ⟨Q.paths.set idx.1 Q_new⟩
  have hlen : Q'.paths.length = Q.paths.length := List.length_set
  obtain ⟨hQnew_p, hQnew_in, hQnew_f, hQnew_l, hQ'_disj⟩ :=
    ktw_4_5_hook_switch_build hQ idx isFirst hne_idx q_pos hq0 R₁_G hR1G_path
      hR1G_disj_all hR1G_last_idx hR1G_last_inner hR1G_proper
  have hQ'_cp : IsCrookedPairing S.sites (Q'.paths.map fun P => (P.first, P.last)) := by
    let ps : List (ℕ × ℕ) := Q.paths.map fun P => (P.first, P.last)
    have hmap_eq : Q'.paths.map (fun P => (P.first, P.last)) =
        ps.set idx.1
          (if isFirst then (R₁_G.first, Q.paths[idx].last) else (Q.paths[idx].first, R₁_G.first)) := by
      dsimp only [Q', ps]; rw [List.map_set]
      congr 1; rw [hQnew_f, hQnew_l]; cases isFirst <;> rfl
    rw [hmap_eq]
    have hidx_p : idx.1 < ps.length := by simp [ps, idx.2]
    let idxp : Fin ps.length := ⟨idx.1, hidx_p⟩
    have hcp := isCrookedPairing_replace_across_empty_arc hS.2.1 (hQ.isCrookedPairing hC)
      idxp isFirst (hX_sub _ (hR1G_f ▸ hR1_f))
      (by rwa [Transaction.pairEnds_eq_ends Q]) b_arc
      (by
        dsimp only
        intro z hz
        rw [Transaction.pairEnds_eq_ends Q] at hz
        have hbe := hb_empty z hz
        simpa only [ps, idxp, Fin.getElem_fin, List.getElem_map] using hbe)
    simpa only [ps, idxp, Fin.getElem_fin, List.getElem_map] using hcp
  have hQ'_trans := transaction_of_crookedPairing (Ps := Q'.paths)
    (fun P hP => by
      rcases List.mem_iff_getElem.mp hP with ⟨k, hk, rfl⟩
      by_cases hki : k = idx.1
      · have hg : Q'.paths[k]'hk = Q_new := by
          have : Q'.paths[k]'hk = Q'.paths[idx.1]'(hki ▸ hk) := by congr 1
          exact this.trans (List.getElem_set_self _)
        rw [hg]; exact ⟨hQnew_p, hQnew_in⟩
      · have hg : Q'.paths[k]'hk = Q.paths[k]'(hlen ▸ hk) := List.getElem_set_ne (Ne.symm hki) hk
        rw [hg]; exact hQ.1 _ (List.getElem_mem _))
    hQ'_disj hQ'_cp
  have hsw : unhookedCore S.graph E_H Q_new = unhookedCore S.graph E_H Q.paths[idx] ∧
      (pathHook S.graph E_H Q_new isFirst).verts =
        (R₁.append ((J i).subpath q_pos ((J i).verts.length - 1))).verts ∧
      (pathHook S.graph E_H Q_new (!isFirst)).verts =
        (pathHook S.graph E_H Q.paths[idx] (!isFirst)).verts := by
    cases isFirst <;> simp only [Q_new, Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte] at hR1G_last_idx hJv ⊢
    · rcases hR1G_last_idx with ⟨hqle, hrl⟩
      obtain ⟨_, hcore, _, hT, hF⟩ := unhookedCore_switch_last hPidx hR1G_path hne_idx hqle hrl
      refine ⟨hcore, ?_, hT⟩
      rw [hF]
      simp only [Path.append, Path.subpath, hR1G_verts, hJv]
    · rcases hR1G_last_idx with ⟨hqle, hrl⟩
      obtain ⟨_, hcore, _, hT, hF⟩ := unhookedCore_switch_first hPidx hR1G_path hne_idx hqle hrl
      refine ⟨hcore, ?_, hF⟩
      have hlen_hi : (J i).verts.length - 1 = unhookLo S.graph E_H Q.paths[idx] hne_idx := by
        rw [hJv]; simp only [pathHook, dif_pos hne_idx, ↓reduceIte, Path.subpath_verts_length]; omega
      rw [hT, hlen_hi]
      simp only [Path.append, Path.subpath, hR1G_verts, hJv]
  refine ⟨Q', hQ'_trans.1, hQ'_trans.2, hlen, fun k => ?_, fun k => ?_, fun j => ?_⟩
  · by_cases hki : k.1 = idx.1
    · have hk_eq : k = idx := Fin.ext hki
      subst hk_eq
      have hg : Q'.paths[k.1]'(hlen.symm ▸ k.2) = Q_new := List.getElem_set_self _
      rw [hg]; exact hsw.1
    · have hg : Q'.paths[k.1]'(hlen.symm ▸ k.2) = Q.paths[k] := List.getElem_set_ne (Ne.symm hki) _
      rw [hg]
  · by_cases hki : k.1 = idx.1
    · have hk_eq : k = idx := Fin.ext hki
      subst hk_eq
      have hg : Q'.paths[k.1]'(hlen.symm ▸ k.2) = Q_new := List.getElem_set_self _
      rw [hg, hQnew_f, hQnew_l]
      have hidx_X : (if isFirst then Q.paths[k].first else Q.paths[k].last) ∈ X :=
        (hslots_bij k isFirst).mpr ⟨i, hslot_i⟩
      cases isFirst <;> simp only [Bool.false_eq_true, ↓reduceIte] at hidx_X ⊢
      · exact ⟨trivial, ⟨fun _ => hidx_X, fun _ => hR1G_f ▸ hR1_f⟩⟩
      · exact ⟨⟨fun _ => hidx_X, fun _ => hR1G_f ▸ hR1_f⟩, trivial⟩
    · have hg : Q'.paths[k.1]'(hlen.symm ▸ k.2) = Q.paths[k] := List.getElem_set_ne (Ne.symm hki) _
      rw [hg]; exact ⟨Iff.rfl, Iff.rfl⟩
  · by_cases hji : j = i
    · subst hji
      rw [Function.update_self]
      have hg : Q'.paths[(slots j).1.1]'(hlen.symm ▸ (slots j).1.2) = Q_new := by
        have : Q'.paths[(slots j).1.1]'(hlen.symm ▸ (slots j).1.2) = Q'.paths[idx.1]'(hlen.symm ▸ idx.2) := by
          congr 1; exact congrArg (fun x => x.1.1) hslot_i
        exact this.trans (List.getElem_set_self _)
      have hb_eq : (slots j).2 = isFirst := congrArg Prod.snd hslot_i
      rw [hg, hb_eq]; exact hsw.2.1.symm
    · rw [Function.update_of_ne hji]
      by_cases hkj : (slots j).1 = idx
      · have hbj : (slots j).2 = !isFirst := by
          cases h1 : (slots j).2 <;> cases isFirst
          · exact (hji (hslots_inj ((Prod.ext hkj h1).trans hslot_i.symm))).elim
          · rfl
          · rfl
          · exact (hji (hslots_inj ((Prod.ext hkj h1).trans hslot_i.symm))).elim
        have hg : Q'.paths[(slots j).1.1]'(hlen.symm ▸ (slots j).1.2) = Q_new := by
          have : Q'.paths[(slots j).1.1]'(hlen.symm ▸ (slots j).1.2) = Q'.paths[idx.1]'(hlen.symm ▸ idx.2) := by
            congr 1; exact congrArg Fin.val hkj
          exact this.trans (List.getElem_set_self _)
        rw [hg, hbj, hsw.2.2, ← hbj, ← hkj]
        exact hJ_verts j
      · have hg : Q'.paths[(slots j).1.1]'(hlen.symm ▸ (slots j).1.2) = Q.paths[(slots j).1] :=
          List.getElem_set_ne (fun h => hkj (Fin.ext h.symm)) _
        rw [hg]; exact hJ_verts j

/-- Single hook-switch step: given a proper crooked transaction `Q`, a slot `i` (`(idx, isFirst)`)
of `Q`, a vertex `0 < q < (J i).verts.length` on its hook, and a path `R₁` in `H` from
`X \ V(J)` to `(J i).verts[q]` internally disjoint from `X ∪ Y ∪ V(J)`, switching the hook of
`Q.paths[idx]` yields a proper crooked transaction `Q'` with the exact same `unhookedCore`s,
the exact same `X`-endpoint indicator on every path, and updated hooks `Function.update J i ...`. -/
private theorem ktw_4_5_hook_switch {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    {E_H : Finset (Fin S.graph.m)} {X Y : Finset ℕ}
    (hE_av : ∀ e ∈ E_H, e.1 ∉ (R.cells[R.center]'hCyl.1).edges)
    (hX_sub : ∀ x ∈ X, x ∈ S.sites)
    (hV_H_sites : ∀ e ∈ E_H, ∀ v, ((S.graph.edge e).1 = v ∨ (S.graph.edge e).2 = v) → v ∈ S.sites → v ∈ X)
    {Q : Transaction} (hQ : Q.IsTransaction S) (hC : Q.IsCrooked S.sites)
    (hY_spec : ∀ v, v ∈ Y ↔
      (v ∈ X ∨ ∃ e ∈ E_H, (S.graph.edge e).1 = v ∨ (S.graph.edge e).2 = v) ∧
      ∃ k : Fin Q.paths.length, v ∈ (unhookedCore S.graph E_H Q.paths[k]).verts)
    {m : ℕ} (slots : Fin m → Fin Q.paths.length × Bool)
    (hslots_bij : ∀ q : Fin Q.paths.length, ∀ b : Bool,
      ((if b then Q.paths[q].first else Q.paths[q].last) ∈ X) ↔ ∃ i : Fin m, slots i = (q, b))
    (hslots_inj : Function.Injective slots)
    (J : Fin m → Path)
    (hJ_path : ∀ i : Fin m, (J i).IsPathIn (S.graph.edgeSubgraph E_H)
      {v | v < (S.graph.edgeSubgraph E_H).n} {e | e < (S.graph.edgeSubgraph E_H).m})
    (hJ_verts : ∀ i : Fin m, (J i).verts = (pathHook S.graph E_H Q.paths[(slots i).1] (slots i).2).verts)
    (i : Fin m) (q_pos : ℕ) (hq0 : 0 < q_pos) (hql : q_pos < (J i).verts.length)
    (R₁ : Path)
    (hR1_path : R₁.IsPathIn (S.graph.edgeSubgraph E_H)
      {v | v < (S.graph.edgeSubgraph E_H).n} {e | e < (S.graph.edgeSubgraph E_H).m})
    (hR1_f : R₁.first ∈ X)
    (hR1_l : R₁.last = (J i).verts[q_pos]'hql)
    (hR1_disjJ : ∀ v ∈ R₁.verts, v ≠ R₁.last → ¬ InLinkage J v)
    (hR1_intX : ∀ v ∈ R₁.verts, v ≠ R₁.first → v ≠ R₁.last → v ∉ X)
    (hR1_intY : ∀ v ∈ R₁.verts, v ≠ R₁.last → v ∉ Y) :
    ∃ Q' : Transaction,
      Q'.IsTransaction S ∧ Q'.IsCrooked S.sites ∧
      ∃ hlen : Q'.paths.length = Q.paths.length,
        (∀ k : Fin Q.paths.length,
          unhookedCore S.graph E_H (Q'.paths[k.1]'(hlen.symm ▸ k.2)) =
            unhookedCore S.graph E_H Q.paths[k]) ∧
        (∀ k : Fin Q.paths.length,
          ((Q'.paths[k.1]'(hlen.symm ▸ k.2)).first ∈ X ↔ Q.paths[k].first ∈ X) ∧
          ((Q'.paths[k.1]'(hlen.symm ▸ k.2)).last ∈ X ↔ Q.paths[k].last ∈ X)) ∧
        (∀ j : Fin m,
          (Function.update J i (R₁.append ((J i).subpath q_pos ((J i).verts.length - 1))) j).verts =
            (pathHook S.graph E_H (Q'.paths[(slots j).1.1]'(hlen.symm ▸ (slots j).1.2)) (slots j).2).verts) := by
  classical
  obtain ⟨idx, isFirst, hslot_i⟩ : ∃ idx isFirst, slots i = (idx, isFirst) := ⟨(slots i).1, (slots i).2, rfl⟩
  have hQ_ne : ∀ k : Fin Q.paths.length, (outEdgeIdxSet S.graph E_H Q.paths[k]).Nonempty := fun k => by
    obtain ⟨ec, hec_m, hec_c⟩ := T.ktw_lemma_4_4 hS hR hCyl hQ hC _ (List.getElem_mem k.2)
    exact outEdgeIdxSet_nonempty_of_exists hec_m fun h hE => hE_av ⟨ec, h⟩ hE hec_c
  obtain ⟨R₁_G, hR1G_path, hR1G_verts, hR1G_f, hR1G_l⟩ := path_of_edgeSubgraph hR1_path
  obtain ⟨hR1G_VH, hR1G_disj_all⟩ :=
    ktw_4_5_hook_switch_disj hV_H_sites hQ hC hQ_ne hY_spec slots hslots_bij J hJ_verts
      R₁ R₁_G hR1G_path hR1G_verts hR1G_f hR1G_l hR1_f hR1_disjJ hR1_intY
  have hPidx : Q.paths[idx].IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    (hQ.1 _ (List.getElem_mem idx.2)).1
  have hEL_idx := hPidx.2.2.1
  have hne_idx := hQ_ne idx
  have hlo_idx_lt := unhookLo_lt_edges hne_idx
  have hhi_idx_lt := unhookHi_lt_edges hne_idx
  have hJv : (J i).verts = (pathHook S.graph E_H Q.paths[idx] isFirst).verts := by
    simpa only [hslot_i] using hJ_verts i
  -- Express `R₁_G.last` as `Q.paths[idx].verts[pos_idx]` where `0 < pos_idx < verts.length - 1`!
  have hR1G_last_idx :
      (if isFirst then ∃ hq_le : q_pos ≤ unhookLo S.graph E_H Q.paths[idx] hne_idx,
          R₁_G.last = Q.paths[idx].verts[q_pos]'(by omega)
       else ∃ hq_le : q_pos ≤ Q.paths[idx].edges.length - (unhookHi S.graph E_H Q.paths[idx] hne_idx + 1),
          R₁_G.last = Q.paths[idx].verts[Q.paths[idx].verts.length - 1 - q_pos]'(by omega)) := by
    have haux : ∀ {L₁ L₂ : List ℕ} (h : L₁ = L₂) (hq : q_pos < L₁.length), L₁[q_pos]'hq = L₂[q_pos]'(h ▸ hq) := by
      rintro _ _ rfl _; rfl
    cases isFirst
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hJv' : (J i).verts = (Q.paths[idx].subpath (unhookHi S.graph E_H Q.paths[idx] hne_idx + 1) (Q.paths[idx].verts.length - 1)).verts.reverse := by
        simpa only [pathHook, dif_pos hne_idx, Bool.false_eq_true, ↓reduceIte, Path.reverse] using hJv
      have hql' : q_pos < (Q.paths[idx].subpath (unhookHi S.graph E_H Q.paths[idx] hne_idx + 1) (Q.paths[idx].verts.length - 1)).verts.reverse.length := hJv' ▸ hql
      have hql'' := hql'; rw [List.length_reverse, Path.subpath_verts_length] at hql''
      have hsub_len : (Q.paths[idx].subpath (unhookHi S.graph E_H Q.paths[idx] hne_idx + 1) (Q.paths[idx].verts.length - 1)).verts.length =
          Q.paths[idx].verts.length - (unhookHi S.graph E_H Q.paths[idx] hne_idx + 1) := by
        rw [Path.subpath_verts_length]; omega
      refine ⟨by omega, ?_⟩
      rw [hR1G_l, hR1_l, haux hJv' hql, List.getElem_reverse]
      rw [Path.subpath_verts_getElem (by omega) (by omega)]
      congr 1; rw [hsub_len]; omega
    · simp only [↓reduceIte]
      have hJv' : (J i).verts = (Q.paths[idx].subpath 0 (unhookLo S.graph E_H Q.paths[idx] hne_idx)).verts := by
        simpa only [pathHook, dif_pos hne_idx, ↓reduceIte] using hJv
      have hql' : q_pos < (Q.paths[idx].subpath 0 (unhookLo S.graph E_H Q.paths[idx] hne_idx)).verts.length := hJv' ▸ hql
      have hql'' := hql'; rw [Path.subpath_verts_length] at hql''
      refine ⟨by omega, ?_⟩
      rw [hR1G_l, hR1_l, haux hJv' hql]
      simpa only [Nat.zero_add] using Path.subpath_verts_getElem (P := Q.paths[idx])
        (lo := 0) (hi := unhookLo S.graph E_H Q.paths[idx] hne_idx) (d := q_pos) hql'' (by omega)
  have hR1G_last_inner : R₁_G.last ∈ Q.paths[idx].inner := by
    rw [Path.mem_inner_iff hPidx.2.1 hPidx.1]
    cases isFirst <;> simp only [Bool.false_eq_true, ↓reduceIte] at hR1G_last_idx
    · rcases hR1G_last_idx with ⟨hqle, hrl⟩
      rw [hrl]; refine ⟨List.getElem_mem _, ?_, ?_⟩
      · intro h; rw [← path_first_eq_getElem0 (List.length_pos_of_ne_nil hPidx.1)] at h
        have := (List.Nodup.getElem_inj_iff hPidx.2.1).mp h; omega
      · intro h; rw [← path_last_eq_getElem (List.length_pos_of_ne_nil hPidx.1)] at h
        have := (List.Nodup.getElem_inj_iff hPidx.2.1).mp h; omega
    · rcases hR1G_last_idx with ⟨hqle, hrl⟩
      rw [hrl]; refine ⟨List.getElem_mem _, ?_, ?_⟩
      · intro h; rw [← path_first_eq_getElem0 (List.length_pos_of_ne_nil hPidx.1)] at h
        have := (List.Nodup.getElem_inj_iff hPidx.2.1).mp h; omega
      · intro h; rw [← path_last_eq_getElem (List.length_pos_of_ne_nil hPidx.1)] at h
        have := (List.Nodup.getElem_inj_iff hPidx.2.1).mp h; omega
  have hR1G_last_notS : R₁_G.last ∉ S.sites := (hQ.1 _ (List.getElem_mem idx.2)).2 _ hR1G_last_inner
  have hR1G_ne_fl : R₁_G.first ≠ R₁_G.last := fun h => hR1G_last_notS (h ▸ hX_sub _ (hR1G_f ▸ hR1_f))
  have hR1G_not_ends : R₁_G.first ∉ Q.ends := by
    intro hmem
    rw [Transaction.ends, List.mem_flatMap] at hmem
    rcases hmem with ⟨P', hP', hvP'⟩
    rcases List.mem_iff_getElem.mp hP' with ⟨k, hk, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hvP'
    have hvQ : R₁_G.first ∈ (Q.paths[k]'hk).verts := by
      rcases hvP' with h | h
      · exact h ▸ path_first_mem (hQ.1 _ (List.getElem_mem hk)).1.1
      · exact h ▸ path_last_mem (hQ.1 _ (List.getElem_mem hk)).1.1
    exact hR1G_disj_all ⟨k, hk⟩ R₁_G.first (path_first_mem hR1G_path.1) hR1G_ne_fl hvQ
  have hR1G_proper : ∀ v ∈ R₁_G.verts, v ≠ R₁_G.first → v ∉ S.sites := by
    intro v hv hnef hvS
    by_cases hnl : v = R₁_G.last
    · exact hR1G_last_notS (hnl ▸ hvS)
    · have hvX : v ∈ X := by
        rcases hR1G_VH v hv with hx | ⟨e, he, hinc⟩
        · exact hx
        · exact hV_H_sites e he v hinc hvS
      exact hR1_intX v (hR1G_verts ▸ hv) (hR1G_f ▸ hnef) (hR1G_l ▸ hnl) hvX
  obtain ⟨b_arc, hb_empty⟩ := T.ktw_4_5_hook_switch_arc hS hR hCyl hE_av hX_sub hQ hC slots J hJ_verts
    i idx isFirst hslot_i hne_idx q_pos hq0 hql R₁ R₁_G hR1G_path hR1G_verts hR1G_f hR1G_l
    hR1_f hR1_l hR1_disjJ hR1G_disj_all hR1G_last_idx hR1G_last_inner hR1G_not_ends
  exact ktw_4_5_hook_switch_finish hS hX_sub hQ hC slots hslots_inj hslots_bij J hJ_verts
    i idx isFirst hslot_i hne_idx q_pos hq0 R₁ R₁_G hR1G_path hR1G_verts hR1G_f hR1_f
    hR1G_disj_all hR1G_last_idx hR1G_last_inner hR1G_not_ends hR1G_proper b_arc hb_empty

/-- Helper 1 for `ktw_4_5_claim1`: any shifted `(Q, J)` state satisfies the disjointness and
`(X, Y)`-endpoint properties required by `ResidualMenger`. -/
private theorem ktw_4_5_claim1_props {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    {E_H : Finset (Fin S.graph.m)} {X Y : Finset ℕ}
    (hE_av : ∀ e ∈ E_H, e.1 ∉ (R.cells[R.center]'hCyl.1).edges)
    (hX_sub : ∀ x ∈ X, x ∈ S.sites)
    {Q₀ : Transaction}
    (hY_spec : ∀ v, v ∈ Y ↔
      (v ∈ X ∨ ∃ e ∈ E_H, (S.graph.edge e).1 = v ∨ (S.graph.edge e).2 = v) ∧
      ∃ k : Fin Q₀.paths.length, v ∈ (unhookedCore S.graph E_H Q₀.paths[k]).verts)
    {m : ℕ} (slots : Fin m → Fin Q₀.paths.length × Bool)
    (hslots_inj : Function.Injective slots)
    (hslots_bij₀ : ∀ q : Fin Q₀.paths.length, ∀ b : Bool,
      ((if b then Q₀.paths[q].first else Q₀.paths[q].last) ∈ X) ↔ ∃ i : Fin m, slots i = (q, b))
    {Q : Transaction} {J : Fin m → Path}
    (hQ : Q.IsTransaction S) (hC : Q.IsCrooked S.sites)
    (hlen : Q.paths.length = Q₀.paths.length)
    (hcores : ∀ k : Fin Q₀.paths.length,
      unhookedCore S.graph E_H (Q.paths[k.1]'(hlen.symm ▸ k.2)) = unhookedCore S.graph E_H Q₀.paths[k])
    (hXeq : ∀ k : Fin Q₀.paths.length,
      ((Q.paths[k.1]'(hlen.symm ▸ k.2)).first ∈ X ↔ Q₀.paths[k].first ∈ X) ∧
      ((Q.paths[k.1]'(hlen.symm ▸ k.2)).last ∈ X ↔ Q₀.paths[k].last ∈ X))
    (hJ : ∀ i : Fin m,
      (J i).IsPathIn (S.graph.edgeSubgraph E_H)
        {v | v < (S.graph.edgeSubgraph E_H).n} {e | e < (S.graph.edgeSubgraph E_H).m} ∧
      (J i).verts = (pathHook S.graph E_H (Q.paths[(slots i).1.1]'(hlen.symm ▸ (slots i).1.2)) (slots i).2).verts) :
    (∀ i j : Fin m, i ≠ j → ∀ v ∈ (J i).verts, v ∉ (J j).verts) ∧
    (∀ i : Fin m, (J i).first ∈ X ∧ ∀ v ∈ (J i).verts, v ∈ X → v = (J i).first) ∧
    (∀ i : Fin m, (J i).last ∈ Y ∧ ∀ v ∈ (J i).verts, v ∈ Y → v = (J i).last) := by
  classical
  have hQ_ne : ∀ k : Fin Q.paths.length, (outEdgeIdxSet S.graph E_H Q.paths[k]).Nonempty := fun k => by
    obtain ⟨ec, hec_m, hec_c⟩ := T.ktw_lemma_4_4 hS hR hCyl hQ hC _ (List.getElem_mem k.2)
    exact outEdgeIdxSet_nonempty_of_exists hec_m fun h hE => hE_av ⟨ec, h⟩ hE hec_c
  let qIdx : Fin m → Fin Q.paths.length := fun i => ⟨(slots i).1.1, hlen.symm ▸ (slots i).1.2⟩
  have hJ_mem_Q : ∀ (i : Fin m) (v : ℕ), v ∈ (J i).verts →
      ∃ (k : ℕ) (hk : k < Q.paths[qIdx i].verts.length), Q.paths[qIdx i].verts[k]'hk = v ∧
        (if (slots i).2 then k ≤ unhookLo S.graph E_H Q.paths[qIdx i] (hQ_ne (qIdx i))
         else unhookHi S.graph E_H Q.paths[qIdx i] (hQ_ne (qIdx i)) + 1 ≤ k) := by
    intro i v hv
    have hv' : v ∈ (pathHook S.graph E_H Q.paths[qIdx i] (slots i).2).verts := by
      simpa only [qIdx, Fin.getElem_fin] using (hJ i).2 ▸ hv
    have hP_in : Q.paths[qIdx i].IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
      (hQ.1 _ (List.getElem_mem (qIdx i).2)).1
    have hEL := hP_in.2.2.1
    have hne := hQ_ne (qIdx i)
    have hlo_lt := unhookLo_lt_edges hne
    have hhi_lt := unhookHi_lt_edges hne
    simp only [pathHook, dif_pos hne] at hv'
    cases hb : (slots i).2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hv' ⊢
    · rcases (Path.mem_subpath_verts_iff (by omega) (by omega) v).mp (List.mem_reverse.mp hv') with ⟨k, h1, _, hk, rfl⟩
      exact ⟨k, hk, rfl, h1⟩
    · rcases (Path.mem_subpath_verts_iff (Nat.zero_le _) (by omega) v).mp hv' with ⟨k, _, h2, hk, rfl⟩
      exact ⟨k, hk, rfl, h2⟩
  have hJ_fl : ∀ i : Fin m,
      (J i).first = (if (slots i).2 then Q.paths[qIdx i].first else Q.paths[qIdx i].last) ∧
      (J i).last = (if (slots i).2 then
          Q.paths[qIdx i].verts[unhookLo S.graph E_H Q.paths[qIdx i] (hQ_ne (qIdx i))]'(by
            have hP_in : Q.paths[qIdx i].IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
              (hQ.1 _ (List.getElem_mem (qIdx i).2)).1
            have := hP_in.2.2.1; have := unhookLo_lt_edges (hQ_ne (qIdx i)); omega)
        else
          Q.paths[qIdx i].verts[unhookHi S.graph E_H Q.paths[qIdx i] (hQ_ne (qIdx i)) + 1]'(by
            have hP_in : Q.paths[qIdx i].IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
              (hQ.1 _ (List.getElem_mem (qIdx i).2)).1
            have := hP_in.2.2.1; have := unhookHi_lt_edges (hQ_ne (qIdx i)); omega)) := by
    intro i
    have hP_in : Q.paths[qIdx i].IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
      (hQ.1 _ (List.getElem_mem (qIdx i).2)).1
    have hEL := hP_in.2.2.1
    have hne := hQ_ne (qIdx i)
    have hlo_lt := unhookLo_lt_edges hne
    have hhi_lt := unhookHi_lt_edges hne
    have hJv : (J i).verts = (pathHook S.graph E_H Q.paths[qIdx i] (slots i).2).verts := by
      simpa only [qIdx, Fin.getElem_fin] using (hJ i).2
    have hfe : (J i).first = (pathHook S.graph E_H Q.paths[qIdx i] (slots i).2).first := by
      unfold Path.first; rw [hJv]
    have hle : (J i).last = (pathHook S.graph E_H Q.paths[qIdx i] (slots i).2).last := by
      unfold Path.last; rw [hJv]
    rw [hfe, hle]; dsimp only [pathHook]; rw [dif_pos hne]
    cases hb : (slots i).2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · have hsub := Path.subpath_isPathIn hP_in (show unhookHi S.graph E_H Q.paths[qIdx i] hne + 1 ≤ Q.paths[qIdx i].verts.length - 1 by omega) (by omega)
      refine ⟨(Path.reverse_first hsub.1).trans ((Path.subpath_last (by omega) (by omega)).trans (path_last_eq_getElem (by omega))),
        (Path.reverse_last hsub.1).trans (Path.subpath_first (by omega) (by omega))⟩
    · refine ⟨(Path.subpath_first (Nat.zero_le _) (by omega)).trans (path_first_eq_getElem0 (by omega)),
        Path.subpath_last (Nat.zero_le _) (by omega)⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij v hvi hvj
    obtain ⟨ki, hki, rfl, hbi⟩ := hJ_mem_Q i v hvi
    obtain ⟨kj, hkj, heqv, hbj⟩ := hJ_mem_Q j _ hvj
    by_cases hk : (slots i).1 = (slots j).1
    · have hne_b : (slots i).2 ≠ (slots j).2 := fun hb => hij (hslots_inj (Prod.ext hk hb))
      have hq_eq : qIdx j = qIdx i := Fin.ext (congrArg (Fin.val : Fin Q₀.paths.length → ℕ) hk.symm)
      have hP_in : Q.paths[qIdx i].IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
        (hQ.1 _ (List.getElem_mem (qIdx i).2)).1
      have heq_idx : ki = kj := by
        have hget : Q.paths[qIdx j] = Q.paths[qIdx i] := congrArg (fun x : Fin Q.paths.length => Q.paths[x]) hq_eq
        have heqv' : Q.paths[qIdx i].verts[kj]'(hget ▸ hkj) = Q.paths[qIdx i].verts[ki]'hki := by
          simpa only [hget] using heqv
        exact ((List.Nodup.getElem_inj_iff hP_in.2.1).mp heqv').symm
      have hlo_le := unhookLo_le_hi (hQ_ne (qIdx i))
      cases h1 : (slots i).2 <;> cases h2 : (slots j).2
      · exact hne_b (h1.trans h2.symm)
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hbi hbj
        have heq_lo : unhookLo S.graph E_H Q.paths[qIdx j] (hQ_ne (qIdx j)) =
            unhookLo S.graph E_H Q.paths[qIdx i] (hQ_ne (qIdx i)) :=
          congrArg (fun x : Fin Q.paths.length => unhookLo S.graph E_H Q.paths[x] (hQ_ne x)) hq_eq
        omega
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hbi hbj
        have heq_hi : unhookHi S.graph E_H Q.paths[qIdx j] (hQ_ne (qIdx j)) =
            unhookHi S.graph E_H Q.paths[qIdx i] (hQ_ne (qIdx i)) :=
          congrArg (fun x : Fin Q.paths.length => unhookHi S.graph E_H Q.paths[x] (hQ_ne x)) hq_eq
        omega
      · exact hne_b (h1.trans h2.symm)
    · exact hQ.2.1 (qIdx i) (qIdx j)
        (fun h => hk (Fin.ext (congrArg (Fin.val : Fin Q.paths.length → ℕ) h))) _
        (List.getElem_mem hki) (heqv ▸ List.getElem_mem hkj)
  · intro i
    obtain ⟨hfi, _⟩ := hJ_fl i
    have hX0 := (hslots_bij₀ (slots i).1 (slots i).2).mpr ⟨i, rfl⟩
    have hXi : (J i).first ∈ X := by
      rw [hfi]; cases hb : (slots i).2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hX0 ⊢
      · exact (hXeq (slots i).1).2.mpr hX0
      · exact (hXeq (slots i).1).1.mpr hX0
    refine ⟨hXi, fun v hv hvX => ?_⟩
    obtain ⟨k, hk, rfl, hbi⟩ := hJ_mem_Q i v hv
    have hP_in : Q.paths[qIdx i].IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
      (hQ.1 _ (List.getElem_mem (qIdx i).2)).1
    have hEL := hP_in.2.2.1
    have hne := hQ_ne (qIdx i)
    have hlo_lt := unhookLo_lt_edges hne
    have hhi_lt := unhookHi_lt_edges hne
    rw [hfi]
    by_cases h0 : k = 0
    · subst h0
      cases hb : (slots i).2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hbi ⊢
      · omega
      · exact path_first_eq_getElem0 hk
    · by_cases hl : k = Q.paths[qIdx i].verts.length - 1
      · cases hb : (slots i).2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hbi ⊢
        · exact (by congr 1 : _ = Q.paths[qIdx i].verts[_ - 1]'(by omega)).trans
            (path_last_eq_getElem (by omega))
        · omega
      · exfalso
        have hinner : Q.paths[qIdx i].verts[k]'hk ∈ Q.paths[qIdx i].inner := by
          rw [Path.mem_inner_iff hP_in.2.1 hP_in.1]
          refine ⟨List.getElem_mem hk, ?_, ?_⟩
          · intro h; rw [← path_first_eq_getElem0 (by omega)] at h
            exact h0 ((List.Nodup.getElem_inj_iff hP_in.2.1).mp h)
          · intro h; rw [← path_last_eq_getElem (by omega)] at h
            exact hl ((List.Nodup.getElem_inj_iff hP_in.2.1).mp h)
        exact (hQ.1 _ (List.getElem_mem (qIdx i).2)).2 _ hinner (hX_sub _ hvX)
  · intro i
    obtain ⟨hfi, hli⟩ := hJ_fl i
    have hP_in : Q.paths[qIdx i].IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
      (hQ.1 _ (List.getElem_mem (qIdx i).2)).1
    have hEL := hP_in.2.2.1
    have hne := hQ_ne (qIdx i)
    have hlo_le := unhookLo_le_hi hne
    have hhi_lt := unhookHi_lt_edges hne
    have hX0 := (hslots_bij₀ (slots i).1 (slots i).2).mpr ⟨i, rfl⟩
    have hXi : (J i).first ∈ X := by
      rw [hfi]; cases hb : (slots i).2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hX0 ⊢
      · exact (hXeq (slots i).1).2.mpr hX0
      · exact (hXeq (slots i).1).1.mpr hX0
    have hlast_VH : (J i).last ∈ X ∨ ∃ e ∈ E_H, (S.graph.edge e).1 = (J i).last ∨ (S.graph.edge e).2 = (J i).last := by
      obtain ⟨P_G, hPG, _, hPGf, hPGl⟩ := path_of_edgeSubgraph (hJ i).1
      by_cases he0 : P_G.edges.length = 0
      · left; have : P_G.last = P_G.first := by
          have h1 := hPG.2.2.1
          rw [← path_last_eq_getElem (List.length_pos_of_ne_nil hPG.1),
              ← path_first_eq_getElem0 (List.length_pos_of_ne_nil hPG.1)]
          congr 1; omega
        rw [← hPGl, this, hPGf]; exact hXi
      · right
        have h1 := hPG.2.2.1
        obtain ⟨hG, hE⟩ := (hPG.2.2.2.2 ⟨P_G.edges.length - 1, by omega⟩).2.1
        have hJ_e := (hPG.2.2.2.2 ⟨P_G.edges.length - 1, by omega⟩).2.2
        dsimp only at hJ_e
        have h2 : P_G.edges.length - 1 + 1 = P_G.verts.length - 1 := by omega
        rw [h2, List.getD_eq_getElem _ _ (by omega : P_G.verts.length - 1 < P_G.verts.length),
            path_last_eq_getElem (by omega), hPGl] at hJ_e
        exact ⟨⟨_, hG⟩, hE, by rcases hJ_e with ⟨_, b⟩ | ⟨a, _⟩; exact Or.inr b; exact Or.inl a⟩
    have hlast_Y : (J i).last ∈ Y := by
      rw [hY_spec]; refine ⟨hlast_VH, (slots i).1, ?_⟩
      rw [← hcores (slots i).1]
      have hcore_i : (J i).last ∈ (unhookedCore S.graph E_H Q.paths[qIdx i]).verts := by
        simp only [unhookedCore, dif_pos hne, hli]
        cases hb : (slots i).2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact (Path.mem_subpath_verts_iff (by omega) (by omega) _).mpr ⟨_, by omega, le_refl _, by omega, rfl⟩
        · exact (Path.mem_subpath_verts_iff (by omega) (by omega) _).mpr ⟨_, le_refl _, by omega, by omega, rfl⟩
      simpa only [qIdx, Fin.getElem_fin] using hcore_i
    refine ⟨hlast_Y, fun v hv hvY => ?_⟩
    obtain ⟨k, hk, rfl, hbi⟩ := hJ_mem_Q i v hv
    rcases (hY_spec _).mp hvY with ⟨_, q_y, hqy_core⟩
    rw [← hcores q_y] at hqy_core
    have hq_eq : q_y = (slots i).1 := by
      by_contra hne_q
      let qy_idx : Fin Q.paths.length := ⟨q_y.1, hlen.symm ▸ q_y.2⟩
      have hney := hQ_ne qy_idx
      have hPy : Q.paths[qy_idx].IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
        (hQ.1 _ (List.getElem_mem qy_idx.2)).1
      have hELy := hPy.2.2.1
      have hqy_core' : Q.paths[qIdx i].verts[k]'hk ∈ (unhookedCore S.graph E_H Q.paths[qy_idx]).verts := by
        simpa only [qy_idx, Fin.getElem_fin] using hqy_core
      simp only [unhookedCore, dif_pos hney] at hqy_core'
      rcases (Path.mem_subpath_verts_iff (by have := unhookLo_le_hi hney; omega)
          (by have := unhookHi_lt_edges hney; omega) _).mp hqy_core' with
        ⟨u, _, _, hu, hequ⟩
      exact hQ.2.1 (qIdx i) qy_idx
        (fun h => hne_q (Fin.ext (congrArg (Fin.val : Fin Q.paths.length → ℕ) h).symm)) _
        (List.getElem_mem hk) (hequ ▸ List.getElem_mem hu)
    subst hq_eq
    have hqy_core' : Q.paths[qIdx i].verts[k]'hk ∈ (unhookedCore S.graph E_H Q.paths[qIdx i]).verts := by
      simpa only [qIdx, Fin.getElem_fin] using hqy_core
    simp only [unhookedCore, dif_pos hne] at hqy_core'
    rcases (Path.mem_subpath_verts_iff (by omega) (by omega) _).mp hqy_core' with ⟨u, hu1, hu2, hu, hequ⟩
    have huk : u = k := (List.Nodup.getElem_inj_iff hP_in.2.1).mp hequ
    rw [hli]
    cases hb : (slots i).2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hbi ⊢ <;>
      (congr 1; omega)

/-- Helper 2 for `ktw_4_5_claim1`: lift a `J`-disjoint `(X, Y)`-path `R_H` in `H` back to `S.graph`,
ending at a strict inner vertex of some `unhookedCore`. -/
private theorem ktw_4_5_claim1_lift {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    {E_H : Finset (Fin S.graph.m)} {X Y : Finset ℕ}
    (hE_av : ∀ e ∈ E_H, e.1 ∉ (R.cells[R.center]'hCyl.1).edges)
    (hX_sub : ∀ x ∈ X, x ∈ S.sites)
    (hV_H_sites : ∀ e ∈ E_H, ∀ v, ((S.graph.edge e).1 = v ∨ (S.graph.edge e).2 = v) → v ∈ S.sites → v ∈ X)
    {Q₀ : Transaction}
    (hY_spec : ∀ v, v ∈ Y ↔
      (v ∈ X ∨ ∃ e ∈ E_H, (S.graph.edge e).1 = v ∨ (S.graph.edge e).2 = v) ∧
      ∃ k : Fin Q₀.paths.length, v ∈ (unhookedCore S.graph E_H Q₀.paths[k]).verts)
    {m : ℕ} (slots : Fin m → Fin Q₀.paths.length × Bool)
    (hslots_bij₀ : ∀ q : Fin Q₀.paths.length, ∀ b : Bool,
      ((if b then Q₀.paths[q].first else Q₀.paths[q].last) ∈ X) ↔ ∃ i : Fin m, slots i = (q, b))
    {Q : Transaction} {J : Fin m → Path}
    (hQ : Q.IsTransaction S) (hC : Q.IsCrooked S.sites)
    (hlen : Q.paths.length = Q₀.paths.length)
    (hcores : ∀ k : Fin Q₀.paths.length,
      unhookedCore S.graph E_H (Q.paths[k.1]'(hlen.symm ▸ k.2)) = unhookedCore S.graph E_H Q₀.paths[k])
    (hXeq : ∀ k : Fin Q₀.paths.length,
      ((Q.paths[k.1]'(hlen.symm ▸ k.2)).first ∈ X ↔ Q₀.paths[k].first ∈ X) ∧
      ((Q.paths[k.1]'(hlen.symm ▸ k.2)).last ∈ X ↔ Q₀.paths[k].last ∈ X))
    (hJ : ∀ i : Fin m,
      (J i).IsPathIn (S.graph.edgeSubgraph E_H)
        {v | v < (S.graph.edgeSubgraph E_H).n} {e | e < (S.graph.edgeSubgraph E_H).m} ∧
      (J i).verts = (pathHook S.graph E_H (Q.paths[(slots i).1.1]'(hlen.symm ▸ (slots i).1.2)) (slots i).2).verts)
    (R_H : Path)
    (hRH : R_H.IsPathIn (S.graph.edgeSubgraph E_H)
      {v | v < (S.graph.edgeSubgraph E_H).n} {e | e < (S.graph.edgeSubgraph E_H).m})
    (hRf : R_H.first ∈ X) (hRl : R_H.last ∈ Y)
    (hRdisj : ∀ v ∈ R_H.verts, ¬ InLinkage J v)
    (hRintX : ∀ v ∈ R_H.verts, v ≠ R_H.first → v ∉ X)
    (hRintY : ∀ v ∈ R_H.verts, v ≠ R_H.last → v ∉ Y) :
    ∃ (R_G : Path) (idx : Fin Q.paths.length) (pos : ℕ),
      R_G.IsPathIn S.graph {v | v < S.graph.n} {e | ∃ h : e < S.graph.m, ⟨e, h⟩ ∈ E_H} ∧
      R_G.verts = R_H.verts ∧ R_G.first ∈ S.sites ∧
      (∀ v ∈ R_G.verts, v ≠ R_G.first → v ∉ S.sites) ∧
      (∃ hne : (outEdgeIdxSet S.graph E_H Q.paths[idx]).Nonempty,
        unhookLo S.graph E_H Q.paths[idx] hne < pos ∧ pos ≤ unhookHi S.graph E_H Q.paths[idx] hne) ∧
      0 < pos ∧
      (∃ hpos_lt : pos + 1 < Q.paths[idx].verts.length,
        R_G.last = Q.paths[idx].verts[pos]'(by omega)) ∧
      (∀ j : Fin Q.paths.length, ∀ v ∈ R_G.verts, v ∈ Q.paths[j].verts → v = R_G.last) := by
  classical
  have hQ_ne : ∀ k : Fin Q.paths.length, (outEdgeIdxSet S.graph E_H Q.paths[k]).Nonempty := fun k => by
    obtain ⟨ec, hec_m, hec_c⟩ := T.ktw_lemma_4_4 hS hR hCyl hQ hC _ (List.getElem_mem k.2)
    exact outEdgeIdxSet_nonempty_of_exists hec_m fun h hE => hE_av ⟨ec, h⟩ hE hec_c
  have hJ_slot_verts : ∀ (u : Fin m) (j : Fin Q.paths.length) (b : Bool),
      slots u = (⟨j.1, hlen ▸ j.2⟩, b) →
      (J u).verts = (pathHook S.graph E_H Q.paths[j] b).verts := fun u j b hu => by
    have h0 := (hJ u).2
    have hu1 : (slots u).1.1 = j.1 := congrArg (fun x => x.1.1) hu
    have hu2 : (slots u).2 = b := congrArg Prod.snd hu
    have hPeq : Q.paths[(slots u).1.1]'(hlen.symm ▸ (slots u).1.2) = Q.paths[j] := by
      rw [Fin.getElem_fin]; congr 1
    rwa [hPeq, hu2] at h0
  obtain ⟨R_G, hRG, hRGv, hRGf, hRGl⟩ := path_of_edgeSubgraph hRH
  have hRG_VH : ∀ v ∈ R_G.verts, v ∈ X ∨ ∃ e ∈ E_H, (S.graph.edge e).1 = v ∨ (S.graph.edge e).2 = v := by
    intro v hv
    rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
    by_cases he0 : R_G.edges.length = 0
    · have hk0 : k = 0 := by have := hRG.2.2.1; omega
      subst hk0; left; rw [path_first_eq_getElem0 hk, hRGf]; exact hRf
    · right; have hEL := hRG.2.2.1
      by_cases hke : k < R_G.edges.length
      · obtain ⟨hG, hE⟩ := (hRG.2.2.2.2 ⟨k, hke⟩).2.1
        have hJe := (hRG.2.2.2.2 ⟨k, hke⟩).2.2; dsimp only at hJe
        rw [List.getD_eq_getElem _ _ hk] at hJe
        exact ⟨⟨_, hG⟩, hE, by rcases hJe with ⟨a, _⟩ | ⟨_, b⟩; exact Or.inl a; exact Or.inr b⟩
      · obtain ⟨hG, hE⟩ := (hRG.2.2.2.2 ⟨k - 1, by omega⟩).2.1
        have hJe := (hRG.2.2.2.2 ⟨k - 1, by omega⟩).2.2; dsimp only at hJe
        have hk1 : k - 1 + 1 = k := by omega
        rw [hk1, List.getD_eq_getElem _ _ hk] at hJe
        exact ⟨⟨_, hG⟩, hE, by rcases hJe with ⟨_, b⟩ | ⟨a, _⟩; exact Or.inr b; exact Or.inl a⟩
  rcases (hY_spec R_H.last).mp hRl with ⟨_, k_y, hky_core⟩
  rw [← hcores k_y] at hky_core
  let idx : Fin Q.paths.length := ⟨k_y.1, hlen.symm ▸ k_y.2⟩
  have hky_core' : R_H.last ∈ (unhookedCore S.graph E_H Q.paths[idx]).verts := by
    simpa only [idx, Fin.getElem_fin] using hky_core
  have hne_idx := hQ_ne idx
  have hPidx : Q.paths[idx].IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    (hQ.1 _ (List.getElem_mem idx.2)).1
  have hEL := hPidx.2.2.1
  have hlo_le := unhookLo_le_hi hne_idx
  have hhi_lt := unhookHi_lt_edges hne_idx
  simp only [unhookedCore, dif_pos hne_idx] at hky_core'
  rcases (Path.mem_subpath_verts_iff (by omega) (by omega) _).mp hky_core' with ⟨pos, hpos1, hpos2, hpos_lt, heq_pos⟩
  have hpos_gt_lo : unhookLo S.graph E_H Q.paths[idx] hne_idx < pos := by
    by_contra hle
    have hpeq : pos = unhookLo S.graph E_H Q.paths[idx] hne_idx := by omega
    have hfX : Q.paths[idx].first ∈ X := by
      by_cases hlo0 : unhookLo S.graph E_H Q.paths[idx] hne_idx = 0
      · have hf_eq : Q.paths[idx].first = R_H.last := by
          rw [← path_first_eq_getElem0 (List.length_pos_of_ne_nil hPidx.1), ← heq_pos]; congr 1; omega
        have hfS : Q.paths[idx].first ∈ S.sites :=
          (hQ.isCrookedPairing hC).1.mem_sites (mem_pairEnds_iff.mpr ⟨_, List.mem_map.mpr ⟨_, List.getElem_mem idx.2, rfl⟩, Or.inl rfl⟩)
        rcases hRG_VH R_G.last (path_last_mem hRG.1) with hx | ⟨e, he, hinc⟩
        · exact hf_eq.symm ▸ hRGl ▸ hx
        · exact hV_H_sites e he _ (by rwa [hRGl, ← hf_eq] at hinc) hfS
      · exact ktw_4_5_first_in_X hV_H_sites hQ hC idx hne_idx (by omega)
    obtain ⟨j, hj⟩ := (hslots_bij₀ k_y true).mp ((hXeq k_y).1.mp hfX)
    apply hRdisj R_H.last (path_last_mem hRH.1)
    refine ⟨j, ?_⟩
    rw [hJ_slot_verts j idx true hj]; simp only [pathHook, dif_pos hne_idx, ↓reduceIte]
    exact (Path.mem_subpath_verts_iff (Nat.zero_le _) (by omega) _).mpr ⟨pos, Nat.zero_le _, by omega, hpos_lt, heq_pos⟩
  have hpos_le_hi : pos ≤ unhookHi S.graph E_H Q.paths[idx] hne_idx := by
    by_contra hgt
    have hpeq : pos = unhookHi S.graph E_H Q.paths[idx] hne_idx + 1 := by omega
    have hlX : Q.paths[idx].last ∈ X := by
      by_cases hhi_end : unhookHi S.graph E_H Q.paths[idx] hne_idx + 1 = Q.paths[idx].verts.length - 1
      · have hl_eq : Q.paths[idx].last = R_H.last := by
          rw [← path_last_eq_getElem (List.length_pos_of_ne_nil hPidx.1), ← heq_pos]; congr 1; omega
        have hlS : Q.paths[idx].last ∈ S.sites :=
          (hQ.isCrookedPairing hC).1.mem_sites (mem_pairEnds_iff.mpr ⟨_, List.mem_map.mpr ⟨_, List.getElem_mem idx.2, rfl⟩, Or.inr rfl⟩)
        rcases hRG_VH R_G.last (path_last_mem hRG.1) with hx | ⟨e, he, hinc⟩
        · exact hl_eq.symm ▸ hRGl ▸ hx
        · exact hV_H_sites e he _ (by rwa [hRGl, ← hl_eq] at hinc) hlS
      · exact ktw_4_5_last_in_X hV_H_sites hQ hC idx hne_idx (by omega)
    obtain ⟨j, hj⟩ := (hslots_bij₀ k_y false).mp ((hXeq k_y).2.mp hlX)
    apply hRdisj R_H.last (path_last_mem hRH.1)
    refine ⟨j, ?_⟩
    rw [hJ_slot_verts j idx false hj]; simp only [pathHook, dif_pos hne_idx, Bool.false_eq_true, ↓reduceIte, Path.reverse]
    exact List.mem_reverse.mpr ((Path.mem_subpath_verts_iff (by omega) (by omega) _).mpr
      ⟨pos, by omega, by omega, hpos_lt, heq_pos⟩)
  have hpos_notS : R_G.last ∉ S.sites := by
    have hinner : Q.paths[idx].verts[pos]'hpos_lt ∈ Q.paths[idx].inner := by
      rw [Path.mem_inner_iff hPidx.2.1 hPidx.1]
      refine ⟨List.getElem_mem hpos_lt, ?_, ?_⟩
      · intro h; rw [← path_first_eq_getElem0 (List.length_pos_of_ne_nil hPidx.1)] at h
        have := (List.Nodup.getElem_inj_iff hPidx.2.1).mp h; omega
      · intro h; rw [← path_last_eq_getElem (List.length_pos_of_ne_nil hPidx.1)] at h
        have := (List.Nodup.getElem_inj_iff hPidx.2.1).mp h; omega
    rw [hRGl, ← heq_pos]; exact (hQ.1 _ (List.getElem_mem idx.2)).2 _ hinner
  refine ⟨R_G, idx, pos, hRG, hRGv, hX_sub _ (hRGf ▸ hRf), fun v hv hnef hvS => ?_,
    ⟨hne_idx, hpos_gt_lo, hpos_le_hi⟩, by omega, ⟨by omega, hRGl.trans heq_pos.symm⟩, fun j v hvR hvQ => ?_⟩
  · by_cases hvl : v = R_G.last
    · exact hpos_notS (hvl ▸ hvS)
    · have hvX : v ∈ X := by
        rcases hRG_VH v hv with hx | ⟨e, he, hinc⟩
        · exact hx
        · exact hV_H_sites e he v hinc hvS
      exact hRintX v (hRGv ▸ hv) (hRGf ▸ hnef) hvX
  · by_contra hne_l
    have hvRH : v ∈ R_H.verts := hRGv ▸ hvR
    have hnotJ := hRdisj v hvRH
    have hnotY := hRintY v hvRH (hRGl ▸ hne_l)
    have hPj : Q.paths[j].IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
      (hQ.1 _ (List.getElem_mem j.2)).1
    have hELj := hPj.2.2.1
    have hnej := hQ_ne j
    rcases List.mem_iff_getElem.mp hvQ with ⟨s_i, hs_i, rfl⟩
    by_cases h1 : s_i < unhookLo S.graph E_H Q.paths[j] hnej
    · have hfX := ktw_4_5_first_in_X hV_H_sites hQ hC j hnej (by omega)
      obtain ⟨u, hu⟩ := (hslots_bij₀ ⟨j.1, hlen ▸ j.2⟩ true).mp ((hXeq ⟨j.1, hlen ▸ j.2⟩).1.mp hfX)
      apply hnotJ; refine ⟨u, ?_⟩
      rw [hJ_slot_verts u j true hu]; simp only [pathHook, dif_pos hnej, ↓reduceIte]
      exact (Path.mem_subpath_verts_iff (Nat.zero_le _) (by have := unhookLo_lt_edges hnej; omega) _).mpr
        ⟨s_i, Nat.zero_le _, le_of_lt h1, hs_i, rfl⟩
    · by_cases h2 : s_i ≤ unhookHi S.graph E_H Q.paths[j] hnej + 1
      · apply hnotY; rw [hY_spec]
        refine ⟨hRG_VH _ hvR, ⟨j.1, hlen ▸ j.2⟩, ?_⟩
        rw [← hcores ⟨j.1, hlen ▸ j.2⟩]
        have hcore_j : Q.paths[j].verts[s_i]'hs_i ∈ (unhookedCore S.graph E_H Q.paths[j]).verts := by
          simp only [unhookedCore, dif_pos hnej]
          exact (Path.mem_subpath_verts_iff (by have := unhookLo_le_hi hnej; omega)
            (by have := unhookHi_lt_edges hnej; omega) _).mpr ⟨s_i, by omega, h2, hs_i, rfl⟩
        simpa only [Fin.getElem_fin] using hcore_j
      · have hlX := ktw_4_5_last_in_X hV_H_sites hQ hC j hnej (by omega)
        obtain ⟨u, hu⟩ := (hslots_bij₀ ⟨j.1, hlen ▸ j.2⟩ false).mp ((hXeq ⟨j.1, hlen ▸ j.2⟩).2.mp hlX)
        apply hnotJ; refine ⟨u, ?_⟩
        rw [hJ_slot_verts u j false hu]; simp only [pathHook, dif_pos hnej, Bool.false_eq_true, ↓reduceIte, Path.reverse]
        exact List.mem_reverse.mpr ((Path.mem_subpath_verts_iff (by have := unhookHi_lt_edges hnej; omega)
          (by omega) _).mpr ⟨s_i, by omega, by omega, hs_i, rfl⟩)

/-- **Claim 1 of `[KTW, Lemma 4.5]`**: when every `(X, Y)`-separator in `H` has size at least
`2 * Q.paths.length + 2`, two passes of residual-Menger hook switching produce a proper crooked
transaction `Q'` with the exact same `unhookedCore`s (hence the exact same `transUnhookedEdges`)
and two disjoint paths `R₁, R₂` in `H` from `X \ Q'.ends` to strict inner vertices of `unhookedCore`s
of `Q'`, internally disjoint from `V(Q')` and `S.sites`. -/
private theorem ktw_4_5_claim1 {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    {E_H : Finset (Fin S.graph.m)} {X Y : Finset ℕ}
    (hE_av : ∀ e ∈ E_H, e.1 ∉ (R.cells[R.center]'hCyl.1).edges)
    (hX_sub : ∀ x ∈ X, x ∈ S.sites)
    (hY_sub : Y ⊆ Finset.range S.graph.n)
    (hV_H_sites : ∀ e ∈ E_H, ∀ v, ((S.graph.edge e).1 = v ∨ (S.graph.edge e).2 = v) → v ∈ S.sites → v ∈ X)
    {Q₀ : Transaction} (hQ₀ : Q₀.IsTransaction S) (hC₀ : Q₀.IsCrooked S.sites)
    (hY_spec : ∀ v, v ∈ Y ↔
      (v ∈ X ∨ ∃ e ∈ E_H, (S.graph.edge e).1 = v ∨ (S.graph.edge e).2 = v) ∧
      ∃ k : Fin Q₀.paths.length, v ∈ (unhookedCore S.graph E_H Q₀.paths[k]).verts)
    (hsep : ∀ S_sep : Finset ℕ, (S.graph.edgeSubgraph E_H).IsSeparator X Y S_sep →
      2 * Q₀.paths.length + 2 ≤ S_sep.card) :
    ∃ (Q' : Transaction) (idx₁ idx₂ : Fin Q'.paths.length) (R₁ R₂ : Path) (pos₁ pos₂ : ℕ),
      Q'.IsTransaction S ∧ Q'.IsCrooked S.sites ∧
      Q'.paths.length = Q₀.paths.length ∧
      transUnhookedEdges S.graph E_H Q' = transUnhookedEdges S.graph E_H Q₀ ∧
      R₁.IsPathIn S.graph {v | v < S.graph.n} {e | ∃ h : e < S.graph.m, ⟨e, h⟩ ∈ E_H} ∧
      R₂.IsPathIn S.graph {v | v < S.graph.n} {e | ∃ h : e < S.graph.m, ⟨e, h⟩ ∈ E_H} ∧
      R₁.first ∈ S.sites ∧ R₂.first ∈ S.sites ∧
      (∀ v ∈ R₁.verts, v ≠ R₁.first → v ∉ S.sites) ∧
      (∀ v ∈ R₂.verts, v ≠ R₂.first → v ∉ S.sites) ∧
      (∀ v ∈ R₁.verts, v ∉ R₂.verts) ∧
      (∃ hne₁ : (outEdgeIdxSet S.graph E_H Q'.paths[idx₁]).Nonempty,
        unhookLo S.graph E_H Q'.paths[idx₁] hne₁ < pos₁ ∧
        pos₁ ≤ unhookHi S.graph E_H Q'.paths[idx₁] hne₁) ∧
      0 < pos₁ ∧
      (∃ hpos1_lt : pos₁ + 1 < Q'.paths[idx₁].verts.length,
        R₁.last = Q'.paths[idx₁].verts[pos₁]'(by omega)) ∧
      (∀ j : Fin Q'.paths.length, ∀ v ∈ R₁.verts, v ∈ Q'.paths[j].verts → v = R₁.last) ∧
      (∃ hne₂ : (outEdgeIdxSet S.graph E_H Q'.paths[idx₂]).Nonempty,
        unhookLo S.graph E_H Q'.paths[idx₂] hne₂ < pos₂ ∧
        pos₂ ≤ unhookHi S.graph E_H Q'.paths[idx₂] hne₂) ∧
      0 < pos₂ ∧
      (∃ hpos2_lt : pos₂ + 1 < Q'.paths[idx₂].verts.length,
        R₂.last = Q'.paths[idx₂].verts[pos₂]'(by omega)) ∧
      (∀ j : Fin Q'.paths.length, ∀ v ∈ R₂.verts, v ∈ Q'.paths[j].verts → v = R₂.last) := by
  classical
  let H := S.graph.edgeSubgraph E_H
  have hH : H.IsValid := Graph.edgeSubgraph_isValid hS.1 E_H
  have hX_rng : X ⊆ Finset.range H.n := fun x hx =>
    Finset.mem_range.mpr (hS.2.2 x (hX_sub x hx))
  have hY_rng : Y ⊆ Finset.range H.n := hY_sub
  let t := Q₀.paths.length
  let slotsList := hookSlots X Q₀
  let m := slotsList.length
  have hm_le : m ≤ 2 * t := hookSlots_length_le X Q₀
  let slots : Fin m → Fin t × Bool := fun i => slotsList[i]
  have hslots_inj : Function.Injective slots := fun i₁ i₂ heq =>
    Fin.ext ((List.Nodup.getElem_inj_iff (hookSlots_nodup X Q₀)).mp heq)
  have hslots_bij₀ : ∀ q : Fin t, ∀ b : Bool,
      ((if b then Q₀.paths[q].first else Q₀.paths[q].last) ∈ X) ↔ ∃ i : Fin m, slots i = (q, b) := by
    intro q b; rw [← mem_hookSlots_iff X Q₀ q b]
    constructor
    · intro hm; rcases List.mem_iff_getElem.mp hm with ⟨i, hi, heq⟩; exact ⟨⟨i, hi⟩, heq⟩
    · rintro ⟨i, hi⟩; exact hi ▸ List.getElem_mem i.2
  -- Common validity predicate for a shifted `(Q, J)` pair with the exact same cores and slot structure!
  let ValidState (Q : Transaction) (J : Fin m → Path) : Prop :=
    Q.IsTransaction S ∧ Q.IsCrooked S.sites ∧
    ∃ hlen : Q.paths.length = t,
      (∀ k : Fin t, unhookedCore S.graph E_H (Q.paths[k.1]'(hlen.symm ▸ k.2)) = unhookedCore S.graph E_H Q₀.paths[k]) ∧
      (∀ k : Fin t, ((Q.paths[k.1]'(hlen.symm ▸ k.2)).first ∈ X ↔ Q₀.paths[k].first ∈ X) ∧
        ((Q.paths[k.1]'(hlen.symm ▸ k.2)).last ∈ X ↔ Q₀.paths[k].last ∈ X)) ∧
      (∀ i : Fin m, (J i).IsPathIn H {v | v < H.n} {e | e < H.m} ∧
        (J i).verts = (pathHook S.graph E_H (Q.paths[(slots i).1.1]'(hlen.symm ▸ (slots i).1.2)) (slots i).2).verts)
  have hvalid_props : ∀ {Q J}, ValidState Q J →
      (∀ i j : Fin m, i ≠ j → ∀ v ∈ (J i).verts, v ∉ (J j).verts) ∧
      (∀ i : Fin m, (J i).first ∈ X ∧ ∀ v ∈ (J i).verts, v ∈ X → v = (J i).first) ∧
      (∀ i : Fin m, (J i).last ∈ Y ∧ ∀ v ∈ (J i).verts, v ∈ Y → v = (J i).last) :=
    fun ⟨hQ, hC, hlen, hcores, hXeq, hJ⟩ =>
      T.ktw_4_5_claim1_props hS hR hCyl hE_av hX_sub hY_spec slots hslots_inj hslots_bij₀
        hQ hC hlen hcores hXeq hJ
  have hlift_R : ∀ {Q J}, ValidState Q J → ∀ (R_H : Path),
      R_H.IsPathIn H {v | v < H.n} {e | e < H.m} →
      R_H.first ∈ X → R_H.last ∈ Y →
      (∀ v ∈ R_H.verts, ¬ InLinkage J v) →
      (∀ v ∈ R_H.verts, v ≠ R_H.first → v ∉ X) →
      (∀ v ∈ R_H.verts, v ≠ R_H.last → v ∉ Y) →
      ∃ (R_G : Path) (idx : Fin Q.paths.length) (pos : ℕ),
        R_G.IsPathIn S.graph {v | v < S.graph.n} {e | ∃ h : e < S.graph.m, ⟨e, h⟩ ∈ E_H} ∧
        R_G.verts = R_H.verts ∧ R_G.first ∈ S.sites ∧
        (∀ v ∈ R_G.verts, v ≠ R_G.first → v ∉ S.sites) ∧
        (∃ hne : (outEdgeIdxSet S.graph E_H Q.paths[idx]).Nonempty,
          unhookLo S.graph E_H Q.paths[idx] hne < pos ∧ pos ≤ unhookHi S.graph E_H Q.paths[idx] hne) ∧
        0 < pos ∧
        (∃ hpos_lt : pos + 1 < Q.paths[idx].verts.length,
          R_G.last = Q.paths[idx].verts[pos]'(by omega)) ∧
        (∀ j : Fin Q.paths.length, ∀ v ∈ R_G.verts, v ∈ Q.paths[j].verts → v = R_G.last) :=
    fun ⟨hQ, hC, hlen, hcores, hXeq, hJ⟩ R_H hRH hRf hRl hRdisj hRintX hRintY =>
      T.ktw_4_5_claim1_lift hS hR hCyl hE_av hX_sub hV_H_sites hY_spec slots hslots_bij₀
        hQ hC hlen hcores hXeq hJ R_H hRH hRf hRl hRdisj hRintX hRintY
  -- Helper: initial valid state `(Q₀, J₀)`!
  have hex_J0 : ∃ J₀ : Fin m → Path, ValidState Q₀ J₀ := by
    have hQ₀_ne : ∀ k : Fin Q₀.paths.length, (outEdgeIdxSet S.graph E_H Q₀.paths[k]).Nonempty := fun k => by
      obtain ⟨ec, hec_m, hec_c⟩ := T.ktw_lemma_4_4 hS hR hCyl hQ₀ hC₀ _ (List.getElem_mem k.2)
      exact outEdgeIdxSet_nonempty_of_exists hec_m fun h hE => hE_av ⟨ec, h⟩ hE hec_c
    have hex_i : ∀ i : Fin m, ∃ P_H : Path,
        P_H.IsPathIn H {v | v < H.n} {e | e < H.m} ∧
        P_H.verts = (pathHook S.graph E_H Q₀.paths[(slots i).1] (slots i).2).verts := fun i => by
      obtain ⟨P_H, h1, h2, _, _⟩ := path_to_edgeSubgraph
        (pathHook_isPathIn_E (hQ₀.1 _ (List.getElem_mem (slots i).1.2)).1 (hQ₀_ne (slots i).1) (slots i).2)
      exact ⟨P_H, h1, h2⟩
    choose J₀ hJ₀ using hex_i
    exact ⟨J₀, hQ₀, hC₀, rfl, fun _ => rfl, fun _ => ⟨Iff.rfl, Iff.rfl⟩, hJ₀⟩
  -- PASS 1: Find `(Q₁, J₁, R₁_H)` with `ValidState Q₁ J₁` and `R₁_H` disjoint from `V(J₁)`!
  have hpass1 : ∃ (Q₁ : Transaction) (J₁ : Fin m → Path) (R₁_H : Path),
      ValidState Q₁ J₁ ∧
      R₁_H.IsPathIn H {v | v < H.n} {e | e < H.m} ∧
      R₁_H.first ∈ X ∧ R₁_H.last ∈ Y ∧
      (∀ v ∈ R₁_H.verts, ¬ InLinkage J₁ v) ∧
      (∀ v ∈ R₁_H.verts, v ≠ R₁_H.first → v ∉ X) ∧
      (∀ v ∈ R₁_H.verts, v ≠ R₁_H.last → v ∉ Y) := by
    let P1 (k : ℕ) : Prop := ∃ (Q : Transaction) (J : Fin m → Path) (π : List (ℕ × Bool)),
      ValidState Q J ∧ IsResPath H J X Y π ∧ resHitCount J π = k
    have hex1 : ∃ k, P1 k := by
      obtain ⟨J₀, hv₀⟩ := hex_J0
      obtain ⟨hdisj, hJX, hJY⟩ := hvalid_props hv₀
      obtain ⟨π, hπ⟩ := exists_residual_augmenting_path hH hX_rng hY_rng J₀
        (fun i => (hv₀.2.2.choose_spec.2.2 i).1) hdisj hJX hJY
        (fun S_sep hs => le_trans (by omega) (hsep S_sep hs))
      exact ⟨_, Q₀, J₀, π, hv₀, hπ, rfl⟩
    obtain ⟨Q₁, J₁, π₁, hv₁, hπ₁, hcnt₁⟩ := Nat.find_spec hex1
    by_cases h0 : resHitCount J₁ π₁ = 0
    · obtain ⟨R₁_H, h1, h2, h3, h4, h5, h6⟩ := resPath_zero_hits_to_path hH hX_rng J₁ hπ₁ h0
      exact ⟨Q₁, J₁, R₁_H, hv₁, h1, h2, h3, h4, h5, h6⟩
    · obtain ⟨hdisj, hJX, _⟩ := hvalid_props hv₁
      rcases resPath_first_hit_switch hH hX_rng J₁
          (fun i => (hv₁.2.2.choose_spec.2.2 i).1) hdisj (fun i => (hJX i).1) hπ₁ (by omega) with
        ⟨R₁_H, h1, h2, h3, h4, h5, h6⟩ |
        ⟨i, q_pos, hq0, hql, R_sw, π', hRsw, hRsw_f, hRsw_l, hRsw_d, hRsw_iX, hRsw_iY, hπ', hlt_cnt⟩
      · exact ⟨Q₁, J₁, R₁_H, hv₁, h1, h2, h3, h4, h5, h6⟩
      · exfalso
        rcases hv₁ with ⟨hQ₁, hC₁, hlen₁, hcores₁, hXeq₁, hJ₁⟩
        let slots₁ : Fin m → Fin Q₁.paths.length × Bool := fun j => (⟨(slots j).1.1, hlen₁.symm ▸ (slots j).1.2⟩, (slots j).2)
        have hY₁ : ∀ v, v ∈ Y ↔ (v ∈ X ∨ ∃ e ∈ E_H, (S.graph.edge e).1 = v ∨ (S.graph.edge e).2 = v) ∧
            ∃ k : Fin Q₁.paths.length, v ∈ (unhookedCore S.graph E_H Q₁.paths[k]).verts := fun v => by
          rw [hY_spec]; constructor
          · rintro ⟨hvH, k, hk⟩
            have hc := hcores₁ k
            refine ⟨hvH, ⟨k.1, hlen₁.symm ▸ k.2⟩, ?_⟩
            simp only [Fin.getElem_fin]; rw [hc]; exact hk
          · rintro ⟨hvH, k, hk⟩
            have hk0 : k.1 < Q₀.paths.length := by change k.1 < t; rw [← hlen₁]; exact k.2
            have hc := hcores₁ ⟨k.1, hk0⟩
            refine ⟨hvH, ⟨k.1, hk0⟩, ?_⟩
            rw [← hc]; simpa only [Fin.getElem_fin] using hk
        obtain ⟨Q₁', hQ₁', hC₁', hlen₁', hcores₁', hXeq₁', hJ₁'⟩ :=
          T.ktw_4_5_hook_switch hS hR hCyl hE_av hX_sub hV_H_sites hQ₁ hC₁ hY₁ slots₁
            (fun q b => by
              let q0 : Fin t := ⟨q.1, hlen₁ ▸ q.2⟩
              have h1 := hslots_bij₀ q0 b
              have h2 := hXeq₁ q0
              constructor
              · intro hx
                simp only [Fin.getElem_fin] at hx
                have hx0 : (if b then Q₀.paths[q0].first else Q₀.paths[q0].last) ∈ X := by
                  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx ⊢
                  · exact h2.2.mp hx
                  · exact h2.1.mp hx
                obtain ⟨j, hj⟩ := h1.mp hx0
                exact ⟨j, Prod.ext (Fin.ext (congrArg (fun x : Fin t × Bool => x.1.1) hj))
                  (congrArg (Prod.snd : Fin t × Bool → Bool) hj)⟩
              · rintro ⟨j, hj⟩
                have hj0 : slots j = (q0, b) :=
                  Prod.ext (Fin.ext (congrArg (fun x : Fin Q₁.paths.length × Bool => x.1.1) hj))
                    (congrArg (Prod.snd : Fin Q₁.paths.length × Bool → Bool) hj)
                have hx0 := h1.mpr ⟨j, hj0⟩
                simp only [Fin.getElem_fin]
                cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx0 ⊢
                · exact h2.2.mpr hx0
                · exact h2.1.mpr hx0)
            (fun j₁ j₂ heq => hslots_inj (Prod.ext
              (Fin.ext (congrArg (fun x : Fin Q₁.paths.length × Bool => x.1.1) heq))
              (congrArg (Prod.snd : Fin Q₁.paths.length × Bool → Bool) heq)))
            J₁ (fun j => (hJ₁ j).1) (fun j => (hJ₁ j).2)
            i q_pos hq0 hql R_sw hRsw hRsw_f hRsw_l hRsw_d hRsw_iX hRsw_iY
        let J₁' := Function.update J₁ i (R_sw.append ((J₁ i).subpath q_pos ((J₁ i).verts.length - 1)))
        have hJ₁'_path : ∀ j : Fin m, (J₁' j).IsPathIn H {v | v < H.n} {e | e < H.m} := by
          intro j; dsimp only [J₁']; by_cases hji : j = i
          · subst hji; rw [Function.update_self]
            have hsub := Path.subpath_isPathIn (hJ₁ j).1 (show q_pos ≤ (J₁ j).verts.length - 1 by omega) (by omega)
            have hjoin : R_sw.last = ((J₁ j).subpath q_pos ((J₁ j).verts.length - 1)).first :=
              hRsw_l.trans (Path.subpath_first (by omega) (by omega)).symm
            exact Path.append_isPathIn hRsw hsub hjoin fun v hv1 hv2 => by
              by_contra hne
              have hvJ : InLinkage J₁ v := ⟨j, by
                rcases (Path.mem_subpath_verts_iff (by omega) (by omega) v).mp hv2 with ⟨u, _, _, hu, rfl⟩
                exact List.getElem_mem hu⟩
              exact hRsw_d v hv1 hne hvJ
          · rw [Function.update_of_ne hji]; exact (hJ₁ j).1
        have hv₁' : ValidState Q₁' J₁' :=
          ⟨hQ₁', hC₁', hlen₁'.trans hlen₁,
            fun k => (hcores₁' ⟨k.1, hlen₁.symm ▸ k.2⟩).trans (hcores₁ k),
            fun k => ⟨(hXeq₁' ⟨k.1, hlen₁.symm ▸ k.2⟩).1.trans (hXeq₁ k).1,
                      (hXeq₁' ⟨k.1, hlen₁.symm ▸ k.2⟩).2.trans (hXeq₁ k).2⟩,
            fun j => ⟨hJ₁'_path j, hJ₁' j⟩⟩
        exact Nat.find_min hex1 (hcnt₁ ▸ hlt_cnt) ⟨Q₁', J₁', π', hv₁', hπ', rfl⟩
  -- PASS 2: Starting from `(Q₁, J₁, R₁_H)`, minimize `resHitCount (Fin.snoc J₁ R₁_H) π` to get `R₂_H`!
  have hpass2 : ∃ (Q₂ : Transaction) (J₂ : Fin m → Path) (R₁_H R₂_H : Path),
      ValidState Q₂ J₂ ∧
      R₁_H.IsPathIn H {v | v < H.n} {e | e < H.m} ∧ R₁_H.first ∈ X ∧ R₁_H.last ∈ Y ∧
      (∀ v ∈ R₁_H.verts, ¬ InLinkage J₂ v) ∧
      (∀ v ∈ R₁_H.verts, v ≠ R₁_H.first → v ∉ X) ∧
      (∀ v ∈ R₁_H.verts, v ≠ R₁_H.last → v ∉ Y) ∧
      R₂_H.IsPathIn H {v | v < H.n} {e | e < H.m} ∧ R₂_H.first ∈ X ∧ R₂_H.last ∈ Y ∧
      (∀ v ∈ R₂_H.verts, ¬ InLinkage J₂ v) ∧
      (∀ v ∈ R₂_H.verts, v ∉ R₁_H.verts) ∧
      (∀ v ∈ R₂_H.verts, v ≠ R₂_H.first → v ∉ X) ∧
      (∀ v ∈ R₂_H.verts, v ≠ R₂_H.last → v ∉ Y) := by
    let P2 (k : ℕ) : Prop := ∃ (Q : Transaction) (J : Fin m → Path) (R₁_H : Path) (π : List (ℕ × Bool)),
      ValidState Q J ∧
      R₁_H.IsPathIn H {v | v < H.n} {e | e < H.m} ∧ R₁_H.first ∈ X ∧ R₁_H.last ∈ Y ∧
      (∀ v ∈ R₁_H.verts, ¬ InLinkage J v) ∧
      (∀ v ∈ R₁_H.verts, v ≠ R₁_H.first → v ∉ X) ∧
      (∀ v ∈ R₁_H.verts, v ≠ R₁_H.last → v ∉ Y) ∧
      IsResPath H (Fin.snoc J R₁_H) X Y π ∧ resHitCount (Fin.snoc J R₁_H) π = k
    have hsnoc_props : ∀ {Q : Transaction} {J : Fin m → Path} {R₁_H : Path}, ValidState Q J →
        R₁_H.IsPathIn H {v | v < H.n} {e | e < H.m} → R₁_H.first ∈ X → R₁_H.last ∈ Y →
        (∀ v ∈ R₁_H.verts, ¬ InLinkage J v) →
        (∀ v ∈ R₁_H.verts, v ≠ R₁_H.first → v ∉ X) →
        (∀ v ∈ R₁_H.verts, v ≠ R₁_H.last → v ∉ Y) →
        (∀ i : Fin (m + 1), (Fin.snoc (α := fun _ => Path) J R₁_H i).IsPathIn H {v | v < H.n} {e | e < H.m}) ∧
        (∀ i j : Fin (m + 1), i ≠ j → ∀ v ∈ (Fin.snoc (α := fun _ => Path) J R₁_H i).verts, v ∉ (Fin.snoc (α := fun _ => Path) J R₁_H j).verts) ∧
        (∀ i : Fin (m + 1), (Fin.snoc (α := fun _ => Path) J R₁_H i).first ∈ X ∧ ∀ v ∈ (Fin.snoc (α := fun _ => Path) J R₁_H i).verts, v ∈ X → v = (Fin.snoc (α := fun _ => Path) J R₁_H i).first) ∧
        (∀ i : Fin (m + 1), (Fin.snoc (α := fun _ => Path) J R₁_H i).last ∈ Y ∧ ∀ v ∈ (Fin.snoc (α := fun _ => Path) J R₁_H i).verts, v ∈ Y → v = (Fin.snoc (α := fun _ => Path) J R₁_H i).last) := by
      intro Q J R₁_H hv hR1 hR1f hR1l hR1d hR1iX hR1iY
      obtain ⟨hdisj, hJX, hJY⟩ := hvalid_props hv
      refine ⟨fun i => Fin.lastCases (by simpa using hR1) (fun j => by simpa using (hv.2.2.choose_spec.2.2 j).1) i,
        ?_,
        fun i => Fin.lastCases (by simpa using ⟨hR1f, fun v hv hvX => by by_contra hne; exact hR1iX v hv hne hvX⟩)
          (fun j => by simpa using hJX j) i,
        fun i => Fin.lastCases (by simpa using ⟨hR1l, fun v hv hvY => by by_contra hne; exact hR1iY v hv hne hvY⟩)
          (fun j => by simpa using hJY j) i⟩
      intro i j
      refine Fin.lastCases ?_ (fun i' => Fin.lastCases ?_ (fun j' => ?_) j) i
      · refine Fin.lastCases (fun hij _ _ _ => (hij rfl).elim) (fun j' => ?_) j
        intro _ v hvi' hvj'
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hvi' hvj'
        exact hR1d v hvi' ⟨j', hvj'⟩
      · intro _ v hvi' hvj'
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hvi' hvj'
        exact hR1d v hvj' ⟨i', hvi'⟩
      · intro hij v hvi' hvj'
        simp only [Fin.snoc_castSucc] at hvi' hvj'
        exact hdisj i' j' (fun h => hij (congrArg Fin.castSucc h)) v hvi' hvj'
    have hex2 : ∃ k, P2 k := by
      obtain ⟨Q₁, J₁, R₁_H, hv₁, hR1, hR1f, hR1l, hR1d, hR1iX, hR1iY⟩ := hpass1
      obtain ⟨hp, hd, hX', hY'⟩ := hsnoc_props hv₁ hR1 hR1f hR1l hR1d hR1iX hR1iY
      obtain ⟨π, hπ⟩ := exists_residual_augmenting_path hH hX_rng hY_rng (Fin.snoc J₁ R₁_H)
        hp hd hX' hY' (fun S_sep hs => le_trans (by omega) (hsep S_sep hs))
      exact ⟨_, Q₁, J₁, R₁_H, π, hv₁, hR1, hR1f, hR1l, hR1d, hR1iX, hR1iY, hπ, rfl⟩
    obtain ⟨Q₂, J₂, R₁_H, π₂, hv₂, hR1, hR1f, hR1l, hR1d, hR1iX, hR1iY, hπ₂, hcnt₂⟩ := Nat.find_spec hex2
    have hunpack_snoc : ∀ {R₂_H : Path}, (∀ v ∈ R₂_H.verts, ¬ InLinkage (Fin.snoc J₂ R₁_H) v) →
        (∀ v ∈ R₂_H.verts, ¬ InLinkage J₂ v) ∧ (∀ v ∈ R₂_H.verts, v ∉ R₁_H.verts) := fun h =>
      ⟨fun v hv ⟨j, hvj⟩ => h v hv ⟨j.castSucc, by simpa using hvj⟩,
       fun v hv hv1 => h v hv ⟨Fin.last m, by simpa using hv1⟩⟩
    by_cases h0 : resHitCount (Fin.snoc J₂ R₁_H) π₂ = 0
    · obtain ⟨R₂_H, h1, h2, h3, h4, h5, h6⟩ := resPath_zero_hits_to_path hH hX_rng (Fin.snoc J₂ R₁_H) hπ₂ h0
      obtain ⟨h4a, h4b⟩ := hunpack_snoc h4
      exact ⟨Q₂, J₂, R₁_H, R₂_H, hv₂, hR1, hR1f, hR1l, hR1d, hR1iX, hR1iY, h1, h2, h3, h4a, h4b, h5, h6⟩
    · obtain ⟨hp, hd, hX', _⟩ := hsnoc_props hv₂ hR1 hR1f hR1l hR1d hR1iX hR1iY
      rcases resPath_first_hit_switch hH hX_rng (Fin.snoc J₂ R₁_H) hp hd (fun i => (hX' i).1) hπ₂ (by omega) with
        ⟨R₂_H, h1, h2, h3, h4, h5, h6⟩ |
        ⟨i, q_pos, hq0, hql, R_sw, π', hRsw, hRsw_f, hRsw_l, hRsw_d, hRsw_iX, hRsw_iY, hπ', hlt_cnt⟩
      · obtain ⟨h4a, h4b⟩ := hunpack_snoc h4
        exact ⟨Q₂, J₂, R₁_H, R₂_H, hv₂, hR1, hR1f, hR1l, hR1d, hR1iX, hR1iY, h1, h2, h3, h4a, h4b, h5, h6⟩
      · exfalso
        -- Split on whether `i` hits `R₁_H` (`Fin.last m`) or some hook `J₂ j` (`Fin.castSucc j`)!
        refine Fin.lastCases ?_ ?_ i hql hRsw_l hπ' hlt_cnt
        · -- `i = Fin.last m`: replace `R₁_H` by `R_sw.append (R₁_H.subpath q_pos end)`!
          intro hql' hRsw_l' hπ'' hlt_cnt'
          simp only [Fin.snoc_last] at hql' hRsw_l'
          let R₁' := R_sw.append (R₁_H.subpath q_pos (R₁_H.verts.length - 1))
          have hsub := Path.subpath_isPathIn hR1 (show q_pos ≤ R₁_H.verts.length - 1 by omega) (by omega)
          have hjoin : R_sw.last = (R₁_H.subpath q_pos (R₁_H.verts.length - 1)).first :=
            hRsw_l'.trans (Path.subpath_first (by omega) (by omega)).symm
          have hR₁'_path : R₁'.IsPathIn H {v | v < H.n} {e | e < H.m} :=
            Path.append_isPathIn hRsw hsub hjoin fun v hv1 hv2 => by
              by_contra hne
              rcases (Path.mem_subpath_verts_iff (by omega) (by omega) v).mp hv2 with ⟨u, _, _, hu, rfl⟩
              exact hRsw_d _ hv1 hne ⟨Fin.last m, by simpa using List.getElem_mem hu⟩
          have hR₁'_f : R₁'.first ∈ X := by rw [Path.append_first hRsw.1]; exact hRsw_f
          have hR₁'_l : R₁'.last ∈ Y := by
            rw [Path.append_last hRsw.1 hsub.1 hjoin, Path.subpath_last (by omega) (by omega),
                path_last_eq_getElem (List.length_pos_of_ne_nil hR1.1)]
            exact hR1l
          have hR₁'_d : ∀ v ∈ R₁'.verts, ¬ InLinkage J₂ v := by
            intro v hv hvJ
            rcases (Path.mem_append_verts_iff hRsw.1 hsub.1 hjoin v).mp hv with h1 | h2
            · by_cases hvl : v = R_sw.last
              · exact hR1d v (hvl ▸ hRsw_l' ▸ List.getElem_mem hql') hvJ
              · exact hRsw_d v h1 hvl (by rcases hvJ with ⟨j, hj⟩; exact ⟨j.castSucc, by simpa using hj⟩)
            · rcases (Path.mem_subpath_verts_iff (by omega) (by omega) v).mp h2 with ⟨u, _, _, hu, rfl⟩
              exact hR1d _ (List.getElem_mem hu) hvJ
          have hR₁'_iX : ∀ v ∈ R₁'.verts, v ≠ R₁'.first → v ∉ X := by
            intro v hv hnef hvX
            rw [Path.append_first hRsw.1] at hnef
            rcases (Path.mem_append_verts_iff hRsw.1 hsub.1 hjoin v).mp hv with h1 | h2
            · by_cases hvl : v = R_sw.last
              · rw [hvl, hRsw_l'] at hvX
                have hne_f1 : R₁_H.verts[q_pos]'hql' ≠ R₁_H.first := fun h => by
                  rw [← path_first_eq_getElem0 (List.length_pos_of_ne_nil hR1.1)] at h
                  have := (List.Nodup.getElem_inj_iff hR1.2.1).mp h; omega
                exact hR1iX _ (List.getElem_mem hql') hne_f1 hvX
              · exact hRsw_iX v h1 hnef hvl hvX
            · rcases (Path.mem_subpath_verts_iff (by omega) (by omega) v).mp h2 with ⟨u, hu1, _, hu, rfl⟩
              have hne_f1 : R₁_H.verts[u]'hu ≠ R₁_H.first := fun h => by
                rw [← path_first_eq_getElem0 (List.length_pos_of_ne_nil hR1.1)] at h
                have := (List.Nodup.getElem_inj_iff hR1.2.1).mp h; omega
              exact hR1iX _ (List.getElem_mem hu) hne_f1 hvX
          have hR₁'_iY : ∀ v ∈ R₁'.verts, v ≠ R₁'.last → v ∉ Y := by
            intro v hv hnel hvY
            have hl_eq : R₁'.last = R₁_H.last := by
              rw [Path.append_last hRsw.1 hsub.1 hjoin, Path.subpath_last (by omega) (by omega),
                  path_last_eq_getElem (List.length_pos_of_ne_nil hR1.1)]
            rw [hl_eq] at hnel
            rcases (Path.mem_append_verts_iff hRsw.1 hsub.1 hjoin v).mp hv with h1 | h2
            · by_cases hvl : v = R_sw.last
              · exact hR1iY v (hvl ▸ hRsw_l' ▸ List.getElem_mem hql') hnel hvY
              · exact hRsw_iY v h1 hvl hvY
            · rcases (Path.mem_subpath_verts_iff (by omega) (by omega) v).mp h2 with ⟨u, _, _, hu, rfl⟩
              exact hR1iY _ (List.getElem_mem hu) hnel hvY
          have hupd_eq : Function.update (Fin.snoc (α := fun _ => Path) J₂ R₁_H) (Fin.last m)
              (R_sw.append ((Fin.snoc (α := fun _ => Path) J₂ R₁_H (Fin.last m)).subpath q_pos
                ((Fin.snoc (α := fun _ => Path) J₂ R₁_H (Fin.last m)).verts.length - 1))) =
              Fin.snoc J₂ R₁' := by
            ext k
            refine Fin.lastCases ?_ (fun j => ?_) k
            · simp [R₁']
            · simp [Fin.castSucc_ne_last]
          rw [hupd_eq] at hπ'' hlt_cnt'
          exact Nat.find_min hex2 (hcnt₂ ▸ hlt_cnt')
            ⟨Q₂, J₂, R₁', π', hv₂, hR₁'_path, hR₁'_f, hR₁'_l, hR₁'_d, hR₁'_iX, hR₁'_iY, hπ'', rfl⟩
        · -- `i = Fin.castSucc j`: switch hook `j` of `Q₂` while keeping `R₁_H` unchanged!
          intro j hql' hRsw_l' hπ'' hlt_cnt'
          simp only [Fin.snoc_castSucc] at hql' hRsw_l'
          rcases hv₂ with ⟨hQ₂, hC₂, hlen₂, hcores₂, hXeq₂, hJ₂⟩
          let slots₂ : Fin m → Fin Q₂.paths.length × Bool := fun u => (⟨(slots u).1.1, hlen₂.symm ▸ (slots u).1.2⟩, (slots u).2)
          have hY₂ : ∀ v, v ∈ Y ↔ (v ∈ X ∨ ∃ e ∈ E_H, (S.graph.edge e).1 = v ∨ (S.graph.edge e).2 = v) ∧
              ∃ k : Fin Q₂.paths.length, v ∈ (unhookedCore S.graph E_H Q₂.paths[k]).verts := fun v => by
            rw [hY_spec]; constructor
            · rintro ⟨hvH, k, hk⟩
              have hc := hcores₂ k
              refine ⟨hvH, ⟨k.1, hlen₂.symm ▸ k.2⟩, ?_⟩
              simp only [Fin.getElem_fin]; rw [hc]; exact hk
            · rintro ⟨hvH, k, hk⟩
              have hk0 : k.1 < Q₀.paths.length := by change k.1 < t; rw [← hlen₂]; exact k.2
              have hc := hcores₂ ⟨k.1, hk0⟩
              refine ⟨hvH, ⟨k.1, hk0⟩, ?_⟩
              rw [← hc]; simpa only [Fin.getElem_fin] using hk
          have hRsw_dJ : ∀ v ∈ R_sw.verts, v ≠ R_sw.last → ¬ InLinkage J₂ v := fun v hv hne ⟨u, hu⟩ =>
            hRsw_d v hv hne ⟨u.castSucc, by simpa using hu⟩
          obtain ⟨Q₂', hQ₂', hC₂', hlen₂', hcores₂', hXeq₂', hJ₂'⟩ :=
            T.ktw_4_5_hook_switch hS hR hCyl hE_av hX_sub hV_H_sites hQ₂ hC₂ hY₂ slots₂
              (fun q b => by
                let q0 : Fin t := ⟨q.1, hlen₂ ▸ q.2⟩
                have h1 := hslots_bij₀ q0 b
                have h2 := hXeq₂ q0
                constructor
                · intro hx
                  simp only [Fin.getElem_fin] at hx
                  have hx0 : (if b then Q₀.paths[q0].first else Q₀.paths[q0].last) ∈ X := by
                    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx ⊢
                    · exact h2.2.mp hx
                    · exact h2.1.mp hx
                  obtain ⟨u, hu⟩ := h1.mp hx0
                  exact ⟨u, Prod.ext (Fin.ext (congrArg (fun x : Fin t × Bool => x.1.1) hu))
                    (congrArg (Prod.snd : Fin t × Bool → Bool) hu)⟩
                · rintro ⟨u, hu⟩
                  have hu0 : slots u = (q0, b) :=
                    Prod.ext (Fin.ext (congrArg (fun x : Fin Q₂.paths.length × Bool => x.1.1) hu))
                      (congrArg (Prod.snd : Fin Q₂.paths.length × Bool → Bool) hu)
                  have hx0 := h1.mpr ⟨u, hu0⟩
                  simp only [Fin.getElem_fin]
                  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx0 ⊢
                  · exact h2.2.mpr hx0
                  · exact h2.1.mpr hx0)
              (fun u₁ u₂ heq => hslots_inj (Prod.ext
                (Fin.ext (congrArg (fun x : Fin Q₂.paths.length × Bool => x.1.1) heq))
                (congrArg (Prod.snd : Fin Q₂.paths.length × Bool → Bool) heq)))
              J₂ (fun u => (hJ₂ u).1) (fun u => (hJ₂ u).2)
              j q_pos hq0 hql' R_sw hRsw hRsw_f hRsw_l' hRsw_dJ hRsw_iX hRsw_iY
          let J₂' := Function.update J₂ j (R_sw.append ((J₂ j).subpath q_pos ((J₂ j).verts.length - 1)))
          have hJ₂'_path : ∀ u : Fin m, (J₂' u).IsPathIn H {v | v < H.n} {e | e < H.m} := by
            intro u; dsimp only [J₂']; by_cases huj : u = j
            · subst huj; rw [Function.update_self]
              have hsub := Path.subpath_isPathIn (hJ₂ u).1 (show q_pos ≤ (J₂ u).verts.length - 1 by omega) (by omega)
              have hjoin : R_sw.last = ((J₂ u).subpath q_pos ((J₂ u).verts.length - 1)).first :=
                hRsw_l'.trans (Path.subpath_first (by omega) (by omega)).symm
              exact Path.append_isPathIn hRsw hsub hjoin fun v hv1 hv2 => by
                by_contra hne
                rcases (Path.mem_subpath_verts_iff (by omega) (by omega) v).mp hv2 with ⟨w, _, _, hw, rfl⟩
                exact hRsw_dJ _ hv1 hne ⟨u, List.getElem_mem hw⟩
            · rw [Function.update_of_ne huj]; exact (hJ₂ u).1
          have hv₂' : ValidState Q₂' J₂' :=
            ⟨hQ₂', hC₂', hlen₂'.trans hlen₂,
              fun k => (hcores₂' ⟨k.1, hlen₂.symm ▸ k.2⟩).trans (hcores₂ k),
              fun k => ⟨(hXeq₂' ⟨k.1, hlen₂.symm ▸ k.2⟩).1.trans (hXeq₂ k).1,
                        (hXeq₂' ⟨k.1, hlen₂.symm ▸ k.2⟩).2.trans (hXeq₂ k).2⟩,
              fun u => ⟨hJ₂'_path u, hJ₂' u⟩⟩
          have hR1_d' : ∀ v ∈ R₁_H.verts, ¬ InLinkage J₂' v := by
            intro v hv ⟨u, hvu⟩
            dsimp only [J₂'] at hvu
            by_cases huj : u = j
            · subst huj; rw [Function.update_self] at hvu
              have hsub := Path.subpath_isPathIn (hJ₂ u).1 (show q_pos ≤ (J₂ u).verts.length - 1 by omega) (by omega)
              have hjoin : R_sw.last = ((J₂ u).subpath q_pos ((J₂ u).verts.length - 1)).first :=
                hRsw_l'.trans (Path.subpath_first (by omega) (by omega)).symm
              rcases (Path.mem_append_verts_iff hRsw.1 hsub.1 hjoin v).mp hvu with h1 | h2
              · by_cases hvl : v = R_sw.last
                · exact hR1d v hv ⟨u, hvl ▸ hRsw_l' ▸ List.getElem_mem hql'⟩
                · exact hRsw_d v h1 hvl ⟨Fin.last m, by simpa using hv⟩
              · rcases (Path.mem_subpath_verts_iff (by omega) (by omega) v).mp h2 with ⟨w, _, _, hw, rfl⟩
                exact hR1d _ hv ⟨u, List.getElem_mem hw⟩
            · rw [Function.update_of_ne huj] at hvu
              exact hR1d v hv ⟨u, hvu⟩
          have hupd_eq : Function.update (Fin.snoc (α := fun _ => Path) J₂ R₁_H) j.castSucc
              (R_sw.append ((Fin.snoc (α := fun _ => Path) J₂ R₁_H j.castSucc).subpath q_pos
                ((Fin.snoc (α := fun _ => Path) J₂ R₁_H j.castSucc).verts.length - 1))) =
              Fin.snoc J₂' R₁_H := by
            ext k
            refine Fin.lastCases ?_ (fun u => ?_) k
            · simp [Ne.symm (Fin.castSucc_ne_last j)]
            · by_cases huj : u = j
              · subst huj; simp [J₂']
              · have hne : u.castSucc ≠ j.castSucc := fun h => huj (Fin.castSucc_inj.mp h)
                simp [J₂', hne, huj]
          rw [hupd_eq] at hπ'' hlt_cnt'
          exact Nat.find_min hex2 (hcnt₂ ▸ hlt_cnt')
            ⟨Q₂', J₂', R₁_H, π', hv₂', hR1, hR1f, hR1l, hR1_d', hR1iX, hR1iY, hπ'', rfl⟩
  -- Lift `R₁_H, R₂_H` back to `S.graph` and verify `transUnhookedEdges Q₂ = transUnhookedEdges Q₀`!
  obtain ⟨Q₂, J₂, R₁_H, R₂_H, hv₂, hR1, hR1f, hR1l, hR1d, hR1iX, hR1iY,
    hR2, hR2f, hR2l, hR2d, hR21, hR2iX, hR2iY⟩ := hpass2
  obtain ⟨R₁_G, idx₁, pos₁, hR1G, hR1Gv, hR1Gf, hR1Gp, hR1_core, hpos1_gt, ⟨hpos1_lt, hR1Gl⟩, hR1Gm⟩ :=
    hlift_R hv₂ R₁_H hR1 hR1f hR1l hR1d hR1iX hR1iY
  obtain ⟨R₂_G, idx₂, pos₂, hR2G, hR2Gv, hR2Gf, hR2Gp, hR2_core, hpos2_gt, ⟨hpos2_lt, hR2Gl⟩, hR2Gm⟩ :=
    hlift_R hv₂ R₂_H hR2 hR2f hR2l hR2d hR2iX hR2iY
  rcases hv₂ with ⟨hQ₂, hC₂, hlen₂, hcores₂, _, _⟩
  have hedges_eq : transUnhookedEdges S.graph E_H Q₂ = transUnhookedEdges S.graph E_H Q₀ := by
    have hQ₀_ne : ∀ k : Fin Q₀.paths.length, (outEdgeIdxSet S.graph E_H Q₀.paths[k]).Nonempty := fun k => by
      obtain ⟨ec, hec_m, hec_c⟩ := T.ktw_lemma_4_4 hS hR hCyl hQ₀ hC₀ _ (List.getElem_mem k.2)
      exact outEdgeIdxSet_nonempty_of_exists hec_m fun h hE => hE_av ⟨ec, h⟩ hE hec_c
    have hQ₂_ne : ∀ k : Fin Q₂.paths.length, (outEdgeIdxSet S.graph E_H Q₂.paths[k]).Nonempty := fun k => by
      obtain ⟨ec, hec_m, hec_c⟩ := T.ktw_lemma_4_4 hS hR hCyl hQ₂ hC₂ _ (List.getElem_mem k.2)
      exact outEdgeIdxSet_nonempty_of_exists hec_m fun h hE => hE_av ⟨ec, h⟩ hE hec_c
    ext e; rw [mem_transUnhookedEdges_iff, mem_transUnhookedEdges_iff]; constructor
    · rintro ⟨P, hP, heP⟩
      rcases List.mem_iff_getElem.mp hP with ⟨k, hk, rfl⟩
      have hk0 : k < Q₀.paths.length := by change k < t; rw [← hlen₂]; exact hk
      refine ⟨Q₀.paths[k]'hk0, List.getElem_mem hk0, ?_⟩
      have hne2 : (outEdgeIdxSet S.graph E_H (Q₂.paths[k]'hk)).Nonempty := hQ₂_ne ⟨k, hk⟩
      have hne0 : (outEdgeIdxSet S.graph E_H (Q₀.paths[k]'hk0)).Nonempty := hQ₀_ne ⟨k, hk0⟩
      have hc := congrArg Path.edges (hcores₂ ⟨k, hk0⟩)
      simp only [Fin.getElem_fin] at hc
      unfold unhookedCore at hc
      rw [dif_pos hne2, dif_pos hne0] at hc
      unfold pathUnhookedEdges at heP ⊢
      rw [dif_pos hne2] at heP
      rw [dif_pos hne0]
      rwa [← hc]
    · rintro ⟨P, hP, heP⟩
      rcases List.mem_iff_getElem.mp hP with ⟨k, hk, rfl⟩
      have hk2 : k < Q₂.paths.length := by rw [hlen₂]; exact hk
      refine ⟨Q₂.paths[k]'hk2, List.getElem_mem hk2, ?_⟩
      have hne2 : (outEdgeIdxSet S.graph E_H (Q₂.paths[k]'hk2)).Nonempty := hQ₂_ne ⟨k, hk2⟩
      have hne0 : (outEdgeIdxSet S.graph E_H (Q₀.paths[k]'hk)).Nonempty := hQ₀_ne ⟨k, hk⟩
      have hc := congrArg Path.edges (hcores₂ ⟨k, hk⟩)
      simp only [Fin.getElem_fin] at hc
      unfold unhookedCore at hc
      rw [dif_pos hne2, dif_pos hne0] at hc
      unfold pathUnhookedEdges at heP ⊢
      rw [dif_pos hne0] at heP
      rw [dif_pos hne2]
      rwa [hc]
  exact ⟨Q₂, idx₁, idx₂, R₁_G, R₂_G, pos₁, pos₂, hQ₂, hC₂, hlen₂, hedges_eq,
    hR1G, hR2G, hR1Gf, hR2Gf, hR1Gp, hR2Gp,
    fun v hv1 hv2 => hR21 v (hR2Gv ▸ hv2) (hR1Gv ▸ hv1),
    hR1_core, hpos1_gt, ⟨hpos1_lt, hR1Gl⟩, hR1Gm,
    hR2_core, hpos2_gt, ⟨hpos2_lt, hR2Gl⟩, hR2Gm⟩

end TracedMap

/-! ## 5. `[KTW, Lemma 4.5]` -/

public section

namespace TracedMap

/-- **`[KTW, Lemma 4.5]`** (`arXiv:2010.12397v2`, pp. 22–23; used in Lemma 10.4): in a cylinder with
a nest of `s ≥ 2r + 7` cycles (`r ≥ 1`) and `2r + 6` pairwise vertex-disjoint orthogonal radial
paths `P`, if `(S)` has a proper crooked transaction of order at least `r`, then it has a proper
crooked transaction `Q` of order `t` with `r ≤ t ≤ r'` (where `r' = if r ≤ 2 then 2 else max 4 r`)
whose `2t` endpoints lie on `2t` of the radial paths `P` and which is coterminal with those `2t`
radial paths on `O_{2r+7}` (0-indexed `2r + 6`). -/
theorem ktw_lemma_4_5 {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {r : ℕ} (hr : 1 ≤ r) {s : ℕ} (hs : 2 * r + 7 ≤ s)
    {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (P : Fin (2 * r + 6) → Path)
    (hP_orth : ∀ j : Fin (2 * r + 6), T.IsOrthogonal arcChoice (by omega)
      (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C (P j))
    (hP_disj : ∀ j₁ j₂ : Fin (2 * r + 6), j₁ ≠ j₂ →
      Disjoint {v | v ∈ (P j₁).verts} {v | v ∈ (P j₂).verts})
    {Q₀ : Transaction} (hQ₀ : Q₀.IsTransaction S) (hC₀ : Q₀.IsCrooked S.sites)
    (hord₀ : r ≤ Q₀.paths.length) :
    ∃ (Q : Transaction) (sel : Fin (2 * Q.paths.length) → Fin (2 * r + 6)),
      Q.IsTransaction S ∧ Q.IsCrooked S.sites ∧
      r ≤ Q.paths.length ∧ Q.paths.length ≤ (if r ≤ 2 then 2 else max 4 r) ∧
      Function.Injective sel ∧
      (∀ v, v ∈ Q.ends ↔ ∃ i : Fin (2 * Q.paths.length), v = (P (sel i)).first) ∧
      IsCoterminal Q.paths (List.ofFn fun i : Fin (2 * Q.paths.length) => P (sel i))
        (T.outerSubgraph arcChoice
          (T.fullTrace hR (hN.grounded ⟨2 * r + 6, by omega⟩) (hN.avoids_center ⟨2 * r + 6, by omega⟩))) := by
  classical
  let K := 2 * r + 6
  let r' := if r ≤ 2 then 2 else max 4 r
  have hr_le_r' : r ≤ r' := by dsimp only [r']; split_ifs <;> omega
  have hr'_2t2 : ∀ t, t ≤ r' → 2 * t + 2 ≤ K := fun t ht => by
    dsimp only [K, r'] at ht ⊢; split_ifs at ht <;> omega
  -- Extract first contact `a₀_0 j` of each radial path `P j` with the innermost cycle `C 0`.
  have hrad0 : ∀ j : Fin K, ∃ a₀ a₁ : ℕ, a₀ ≤ a₁ ∧ a₁ < (P j).verts.length ∧
      (∀ q : Fin (P j).verts.length, (P j).verts[q] ∈ (C ⟨0, by omega⟩).verts ↔ a₀ ≤ q.1 ∧ q.1 ≤ a₁) := fun j => by
    obtain ⟨x, y, h1, h2, h3, _⟩ := (hP_orth j).2 ⟨0, by omega⟩; exact ⟨x, y, h1, h2, h3⟩
  choose a0_0 a1_0 ha01_0 ha1lt_0 haV_0 using hrad0
  have ha0_0_lt : ∀ j : Fin K, a0_0 j < (P j).verts.length := fun j => by
    have := ha01_0 j; have := ha1lt_0 j; omega
  have ha0_0_first : ∀ j : Fin K, ∀ t (ht : t < a0_0 j),
      (P j).verts[t]'(by have := ha0_0_lt j; omega) ∉ (C ⟨0, by omega⟩).verts := fun j t ht hmem => by
    have := (haV_0 j ⟨t, by have := ha0_0_lt j; omega⟩).mp hmem; dsimp only at this; omega
  have ha0_0_hit : ∀ j : Fin K, (P j).verts[a0_0 j]'(ha0_0_lt j) ∈ (C ⟨0, by omega⟩).verts := fun j =>
    (haV_0 j ⟨a0_0 j, ha0_0_lt j⟩).mpr ⟨le_refl _, ha01_0 j⟩
  -- Build `E_H` (edges of cycles `C 0 .. C (K - 1)` and radial prefixes
  -- `(P j).subpath 0 (a0_0 j)`).
  let E_H : Finset (Fin S.graph.m) := Finset.univ.filter fun e : Fin S.graph.m =>
    (∃ k : Fin K, e.1 ∈ (C ⟨k.1, by omega⟩).edges) ∨
    (∃ j : Fin K, e.1 ∈ ((P j).subpath 0 (a0_0 j)).edges)
  have hE_H_mem : ∀ e : Fin S.graph.m, e ∈ E_H ↔
      (∃ k : Fin K, e.1 ∈ (C ⟨k.1, by omega⟩).edges) ∨
      (∃ j : Fin K, e.1 ∈ ((P j).subpath 0 (a0_0 j)).edges) := fun e => by
    simp [E_H]
  -- Every edge in `E_H` avoids `(R.cells[R.center]'hCyl.1).edges`!
  have hE_H_av : ∀ e ∈ E_H, e.1 ∉ (R.cells[R.center]'hCyl.1).edges := by
    intro e he hctr
    rcases (hE_H_mem e).mp he with ⟨k, hk⟩ | ⟨j, hj⟩
    · exact hN.avoids_center ⟨k.1, by omega⟩ hCyl.1 e.1 hk hctr
    · rcases (Path.mem_subpath_edges_iff (Nat.zero_le _)
          (by have := (hP_orth j).1.1.2.2.1; have := ha0_0_lt j; omega) _).mp hj with
        ⟨t, _, ht2, htl, heq⟩
      let Γ₀ := T.fullTrace hR (hN.grounded ⟨0, by omega⟩) (hN.avoids_center ⟨0, by omega⟩)
      have hΓ₀ := T.fullTrace_isCycle hR (hN.grounded ⟨0, by omega⟩) (hN.avoids_center ⟨0, by omega⟩)
      have hpart₀ := T.inner_outer_partition hR hCyl arcChoice hΓ₀ (hN.separates ⟨0, by omega⟩)
      have hpref := T.path_prefix_in_outer hR hCyl arcChoice hΓ₀ (hN.separates ⟨0, by omega⟩)
        (hP_orth j).1.1 (hpart₀.2.2.2.2.2.2.1 _ (hP_orth j).1.2.1) (ha0_0_lt j)
        (fun m hm htr => ha0_0_first j m hm
          (T.trackNodes_fullTrace_subset hR (hN.grounded ⟨0, by omega⟩) (hN.avoids_center ⟨0, by omega⟩) htr))
      exact Set.disjoint_left.mp hpart₀.2.2.2.2.1 (hpart₀.2.2.2.2.2.2.2.2 e.1 hctr)
        (heq ▸ hpref.2.1 t ht2)
  -- `X := {(P j).first | j : Fin K}`, and `V_H ∩ S.sites = X`!
  let X : Finset ℕ := Finset.univ.image fun j : Fin K => (P j).first
  have hX_sub : ∀ x ∈ X, x ∈ S.sites := fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact (hP_orth j).1.2.1
  have hV_H_sites : ∀ e ∈ E_H, ∀ v, ((S.graph.edge e).1 = v ∨ (S.graph.edge e).2 = v) → v ∈ S.sites → v ∈ X := by
    intro e he v hinc hvS
    have hpart_out := T.inner_outer_partition hR hCyl arcChoice
      (T.fullTrace_isCycle hR (hN.grounded ⟨K, by omega⟩) (hN.avoids_center ⟨K, by omega⟩))
      (hN.separates ⟨K, by omega⟩)
    rcases (hE_H_mem e).mp he with ⟨k, hk⟩ | ⟨j, hj⟩
    · exfalso
      rcases List.mem_iff_getElem.mp hk with ⟨t, ht, heqt⟩
      have hCk := (hN.grounded ⟨k.1, by omega⟩).1
      have hJ := (hCk.2.2.2.2.2 ⟨t, ht⟩).2; dsimp only at hJ
      have hCk_el := hCk.2.1
      rw [List.getD_eq_getElem _ _ (by omega : t < (C ⟨k.1, by omega⟩).verts.length),
          List.getD_eq_getElem _ _ (Nat.mod_lt _ hCk.1)] at hJ
      have heq_e : S.graph.edge ⟨(C ⟨k.1, by omega⟩).edges[t]'ht, (hCk.2.2.2.2.2 ⟨t, ht⟩).1⟩ = S.graph.edge e := by
        congr 1; exact Fin.ext heqt
      simp only [Fin.getElem_fin] at hJ
      rw [heq_e] at hJ
      have hvC : v ∈ (C ⟨k.1, by omega⟩).verts := by
        rcases hinc with h1 | h2 <;> rcases hJ with ⟨a, b⟩ | ⟨a, b⟩
        · exact (h1.symm.trans a) ▸ List.getElem_mem _
        · exact (h1.symm.trans a) ▸ List.getElem_mem _
        · exact (h2.symm.trans b) ▸ List.getElem_mem _
        · exact (h2.symm.trans b) ▸ List.getElem_mem _
      have hsep := T.lemma_10_3_part1 hR hCyl arcChoice hN (show (⟨k.1, by omega⟩ : Fin s) < ⟨K, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
      exact Set.disjoint_left.mp hsep.1 (Or.inr hvC) (Or.inl (hpart_out.2.2.2.2.2.2.1 v hvS))
    · rcases (Path.mem_subpath_edges_iff (Nat.zero_le _)
          (by have := (hP_orth j).1.1.2.2.1; have := ha0_0_lt j; omega) _).mp hj with
        ⟨t, _, _, htl, heqt⟩
      have hPj := (hP_orth j).1.1
      have hJ := (hPj.2.2.2.2 ⟨t, htl⟩).2.2; dsimp only at hJ
      have hPj_el := hPj.2.2.1
      rw [List.getD_eq_getElem _ _ (by omega : t < (P j).verts.length),
          List.getD_eq_getElem _ _ (by omega : t + 1 < (P j).verts.length)] at hJ
      have heq_e : S.graph.edge ⟨(P j).edges[t]'htl, (hPj.2.2.2.2 ⟨t, htl⟩).1⟩ = S.graph.edge e := by
        congr 1; exact Fin.ext heqt
      simp only [Fin.getElem_fin] at hJ
      rw [heq_e] at hJ
      have hvP : v ∈ (P j).verts := by
        rcases hinc with h1 | h2 <;> rcases hJ with ⟨a, b⟩ | ⟨a, b⟩
        · exact (h1.symm.trans a) ▸ List.getElem_mem _
        · exact (h1.symm.trans a) ▸ List.getElem_mem _
        · exact (h2.symm.trans b) ▸ List.getElem_mem _
        · exact (h2.symm.trans b) ▸ List.getElem_mem _
      by_cases hvf : v = (P j).first
      · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hvf.symm⟩
      · exfalso
        by_cases hvl : v = (P j).last
        · have hsep := T.lemma_10_3_part1 hR hCyl arcChoice hN
            (show (⟨0, by omega⟩ : Fin s) < ⟨K, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
          exact Set.disjoint_left.mp hsep.1 (Or.inl (hvl ▸ (hP_orth j).1.2.2.1))
            (Or.inl (hpart_out.2.2.2.2.2.2.1 v hvS))
        · exact (hP_orth j).1.2.2.2 v ((Path.mem_inner_iff hPj.2.1 hPj.1 v).mpr ⟨hvP, hvf, hvl⟩) hvS
  -- Step 1: Obtain an initial proper crooked transaction `Q_init` with `r ≤ Q_init.paths.length ≤ r'`.
  have hex_init : ∃ Q : Transaction, Q.IsTransaction S ∧ Q.IsCrooked S.sites ∧
      r ≤ Q.paths.length ∧ Q.paths.length ≤ r' := by
    by_cases hr2 : r ≤ 2
    · obtain ⟨Q2, hQ2, hC2, hlen2⟩ := crooked_exists_cross hS hQ₀ hC₀ (by omega)
      exact ⟨Q2, hQ2, hC2, by omega, by dsimp only [r']; simp only [hr2, ↓reduceIte]; omega⟩
    · have hr'_eq : r' = max 4 r := by dsimp only [r']; simp only [hr2, ↓reduceIte]
      have hr'_ge4 : 4 ≤ r' := by omega
      by_cases hle : Q₀.paths.length ≤ r'
      · exact ⟨Q₀, hQ₀, hC₀, hord₀, hle⟩
      · obtain ⟨Qr', hQr', hCr', hlenr'⟩ := ktw_lemma_3_2_reduce hS hr'_ge4 hQ₀ hC₀ (by omega)
        exact ⟨Qr', hQr', hCr', by omega, by omega⟩
  -- Step 2: Minimize `(transUnhookedEdges S.graph E_H Q).card` over all proper crooked `Q` with `r ≤ |Q| ≤ r'`.
  let Pred (n : ℕ) : Prop := ∃ Q : Transaction, Q.IsTransaction S ∧ Q.IsCrooked S.sites ∧
    r ≤ Q.paths.length ∧ Q.paths.length ≤ r' ∧ (transUnhookedEdges S.graph E_H Q).card = n
  have hex_n : ∃ n, Pred n := by
    obtain ⟨Q, h1, h2, h3, h4⟩ := hex_init; exact ⟨_, Q, h1, h2, h3, h4, rfl⟩
  obtain ⟨Q, hQ, hC, hQ_ge, hQ_le, hQ_card⟩ := Nat.find_spec hex_n
  -- Case split: does any unhooked core of `Q` meet `C (K - 1)`?
  by_cases hhit : ∃ q : Fin Q.paths.length, ∃ v ∈ (unhookedCore S.graph E_H Q.paths[q]).verts,
      v ∈ (C ⟨K - 1, by omega⟩).verts
  · -- Case 2 (Augmentation): contradicts minimality of `(transUnhookedEdges S.graph E_H Q).card`!
    exfalso
    let Y : Finset ℕ := (Finset.range S.graph.n).filter fun v =>
      (v ∈ X ∨ ∃ e ∈ E_H, (S.graph.edge e).1 = v ∨ (S.graph.edge e).2 = v) ∧
      ∃ k : Fin Q.paths.length, v ∈ (unhookedCore S.graph E_H Q.paths[k]).verts
    have hY_spec : ∀ v, v ∈ Y ↔
        (v ∈ X ∨ ∃ e ∈ E_H, (S.graph.edge e).1 = v ∨ (S.graph.edge e).2 = v) ∧
        ∃ k : Fin Q.paths.length, v ∈ (unhookedCore S.graph E_H Q.paths[k]).verts := by
      intro v; simp only [Y, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
      rintro ⟨hx | ⟨e, _, h1 | h2⟩, _⟩
      · exact hS.2.2 v (hX_sub v hx)
      · exact h1 ▸ (hS.1 _ (List.getElem_mem e.2)).1
      · exact h2 ▸ (hS.1 _ (List.getElem_mem e.2)).2
    have hY_sub : Y ⊆ Finset.range S.graph.n := fun v hv => (Finset.mem_filter.mp hv).1
    -- Separator lower bound `≥ K ≥ 2 * Q.paths.length + 2`!
    obtain ⟨q_hit, v_out, hv_out_core, hv_out_C⟩ := hhit
    have hQhit_ne : (outEdgeIdxSet S.graph E_H Q.paths[q_hit]).Nonempty := by
      obtain ⟨ec, hec_m, hec_c⟩ := T.ktw_lemma_4_4 hS hR hCyl hQ hC _ (List.getElem_mem q_hit.2)
      exact outEdgeIdxSet_nonempty_of_exists hec_m fun h hE => hE_H_av ⟨ec, h⟩ hE hec_c
    have hP_hit : Q.paths[q_hit].IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
      (hQ.1 _ (List.getElem_mem q_hit.2)).1
    have hEL_hit := hP_hit.2.2.1
    have hcore_hit_eq : unhookedCore S.graph E_H Q.paths[q_hit] =
        Q.paths[q_hit].subpath (unhookLo S.graph E_H Q.paths[q_hit] hQhit_ne)
          (unhookHi S.graph E_H Q.paths[q_hit] hQhit_ne + 1) := by
      unfold unhookedCore; exact dif_pos hQhit_ne
    have hcore_hit_p : (unhookedCore S.graph E_H Q.paths[q_hit]).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
      hcore_hit_eq ▸ Path.subpath_isPathIn hP_hit
        (by have := unhookLo_le_hi hQhit_ne; omega) (by have := unhookHi_lt_edges hQhit_ne; omega)
    obtain ⟨ec, hec_m, hec_c⟩ := T.ktw_lemma_4_4 hS hR hCyl hQ hC _ (List.getElem_mem q_hit.2)
    rcases List.mem_iff_getElem.mp hec_m with ⟨ec_i, hec_i, rfl⟩
    have hec_i' : ec_i < Q.paths[q_hit].edges.length := hec_i
    have hec_out : ec_i ∈ outEdgeIdxSet S.graph E_H Q.paths[q_hit] :=
      mem_outEdgeIdxSet_iff.mpr ⟨hec_i', fun h hE => hE_H_av ⟨_, h⟩ hE hec_c⟩
    obtain ⟨_, hc1, hc2⟩ := hR.2.2.2.2.2.2.2.1 (R.cells[R.center]'hCyl.1) (List.getElem_mem hCyl.1) _ hec_c
    have hJc := (hP_hit.2.2.2.2 ⟨ec_i, hec_i'⟩).2.2; dsimp only at hJc
    rw [List.getD_eq_getElem _ _ (by omega : ec_i < Q.paths[q_hit].verts.length),
        List.getD_eq_getElem _ _ (by omega : ec_i + 1 < Q.paths[q_hit].verts.length)] at hJc
    have hv_ctr_C : Q.paths[q_hit].verts[ec_i]'(by omega) ∈ (R.cells[R.center]'hCyl.1).verts := by
      rcases hJc with ⟨a, _⟩ | ⟨_, b⟩; exact a ▸ hc1; exact b ▸ hc2
    have hv_ctr_core : Q.paths[q_hit].verts[ec_i]'(by omega) ∈ (unhookedCore S.graph E_H Q.paths[q_hit]).verts := by
      rw [hcore_hit_eq]
      have hlo_le_ec : unhookLo S.graph E_H Q.paths[q_hit] hQhit_ne ≤ ec_i := Finset.min'_le _ _ hec_out
      have hec_le_hi : ec_i ≤ unhookHi S.graph E_H Q.paths[q_hit] hQhit_ne := Finset.le_max' _ _ hec_out
      exact (Path.mem_subpath_verts_iff (by have := unhookLo_le_hi hQhit_ne; omega)
        (by have := unhookHi_lt_edges hQhit_ne; omega) _).mpr
        ⟨ec_i, hlo_le_ec, by omega, by omega, rfl⟩
    have hsep_K := T.ktw_4_5_separator_bound hS hR hCyl arcChoice (by omega : 1 ≤ K) (by omega : K + 1 ≤ s)
      hN P hP_orth hP_disj a0_0 ha0_0_lt ha0_0_first ha0_0_hit E_H
      (fun k e he => by
        rcases List.mem_iff_getElem.mp he with ⟨t, ht, rfl⟩
        have hlt := ((hN.grounded ⟨k.1, by omega⟩).1.2.2.2.2.2 ⟨t, ht⟩).1
        exact ⟨hlt, (hE_H_mem ⟨_, hlt⟩).mpr (Or.inl ⟨k, List.getElem_mem ht⟩)⟩)
      (fun j e he => by
        have hsub := Path.subpath_isPathIn (hP_orth j).1.1 (Nat.zero_le _) (ha0_0_lt j)
        rcases List.mem_iff_getElem.mp he with ⟨t, ht, rfl⟩
        have hlt := (hsub.2.2.2.2 ⟨t, ht⟩).1
        exact ⟨hlt, (hE_H_mem ⟨_, hlt⟩).mpr (Or.inr ⟨j, List.getElem_mem ht⟩)⟩)
      X Y (fun j => Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
      hcore_hit_p hv_ctr_core hv_ctr_C hv_out_core hv_out_C
      (fun k v hv_core hv_C => by
        rw [hY_spec]; refine ⟨Or.inr ?_, q_hit, hv_core⟩
        have hCk := (hN.grounded ⟨k.1, by omega⟩).1
        rcases List.mem_iff_getElem.mp hv_C with ⟨t, ht, rfl⟩
        have hte : t < (C ⟨k.1, by omega⟩).edges.length := hCk.2.1.symm ▸ ht
        have hlt := (hCk.2.2.2.2.2 ⟨t, hte⟩).1
        have hJt := (hCk.2.2.2.2.2 ⟨t, hte⟩).2; dsimp only at hJt
        rw [List.getD_eq_getElem _ _ ht] at hJt
        exact ⟨⟨_, hlt⟩, (hE_H_mem ⟨_, hlt⟩).mpr (Or.inl ⟨k, List.getElem_mem hte⟩),
          by rcases hJt with ⟨a, _⟩ | ⟨_, b⟩; exact Or.inl a; exact Or.inr b⟩)
    -- Apply Claim 1!
    obtain ⟨Q', idx₁, idx₂, R₁, R₂, pos₁, pos₂, hQ', hC', hlen', hedges_eq',
      hR1E, hR2E, hR1f, hR2f, hR1p, hR2p, hR12d,
      ⟨hne₁, hpos1_lo, hpos1_hi⟩, hpos1_gt, ⟨hpos1_lt, hR1l⟩, hR1m,
      ⟨hne₂, hpos2_lo, hpos2_hi⟩, hpos2_gt, ⟨hpos2_lt, hR2l⟩, hR2m⟩ :=
      T.ktw_4_5_claim1 hS hR hCyl hE_H_av hX_sub hY_sub hV_H_sites hQ hC hY_spec
        (fun S_sep hs => le_trans (hr'_2t2 Q.paths.length hQ_le) (hsep_K S_sep hs))
    -- Apply `[KTW, Lemma 3.5]` (`ktw_lemma_3_5`) to `Q'` with `R₁, R₂`!
    have hR1G : R₁.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
      ⟨hR1E.1, hR1E.2.1, hR1E.2.2.1, hR1E.2.2.2.1,
        fun i => ⟨(hR1E.2.2.2.2 i).1, (hR1E.2.2.2.2 i).1, (hR1E.2.2.2.2 i).2.2⟩⟩
    have hR2G : R₂.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
      ⟨hR2E.1, hR2E.2.1, hR2E.2.2.1, hR2E.2.2.2.1,
        fun i => ⟨(hR2E.2.2.2.2 i).1, (hR2E.2.2.2.2 i).1, (hR2E.2.2.2.2 i).2.2⟩⟩
    obtain ⟨T', hT', hCT', hT'_ord, idx, dIdx, hdIdx, hd_spec, hd_not_T', hT'_mem⟩ :=
      ktw_lemma_3_5 hS hQ' hC' idx₁ idx₂ R₁ R₂ hR1G hR2G hR1f hR2f hR1p hR2p hR12d
        pos₁ hpos1_gt hpos1_lt hR1l hR1m pos₂ hpos2_gt hpos2_lt hR2l hR2m
    -- Show `transUnhookedEdges S.graph E_H T' ⊂ transUnhookedEdges S.graph E_H Q'`!
    have hsub_T' : transUnhookedEdges S.graph E_H T' ⊆ transUnhookedEdges S.graph E_H Q' := by
      intro e he
      rcases mem_transUnhookedEdges_iff.mp he with ⟨P', hP', heP'⟩
      have hP1 : Q'.paths[idx₁].IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
        (hQ'.1 _ (List.getElem_mem idx₁.2)).1
      have hP2 : Q'.paths[idx₂].IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
        (hQ'.1 _ (List.getElem_mem idx₂.2)).1
      rcases hT'_mem P' hP' with h1 | rfl | rfl | rfl | rfl
      · exact mem_transUnhookedEdges_iff.mpr ⟨P', h1, heP'⟩
      · exact mem_transUnhookedEdges_iff.mpr ⟨Q'.paths[idx₁], List.getElem_mem idx₁.2,
          pathUnhookedEdges_crop_left_subset hR1E (by have := hP1.2.2.1; omega) heP'⟩
      · exact mem_transUnhookedEdges_iff.mpr ⟨Q'.paths[idx₁], List.getElem_mem idx₁.2,
          pathUnhookedEdges_crop_right_subset hP1 hR1E (by have := hP1.2.2.1; omega) heP'⟩
      · exact mem_transUnhookedEdges_iff.mpr ⟨Q'.paths[idx₂], List.getElem_mem idx₂.2,
          pathUnhookedEdges_crop_left_subset hR2E (by have := hP2.2.2.1; omega) heP'⟩
      · exact mem_transUnhookedEdges_iff.mpr ⟨Q'.paths[idx₂], List.getElem_mem idx₂.2,
          pathUnhookedEdges_crop_right_subset hP2 hR2E (by have := hP2.2.2.1; omega) heP'⟩
    have hd_in_Q' : Q'.paths[idx].edges[dIdx]'hdIdx ∈ transUnhookedEdges S.graph E_H Q' := by
      refine mem_transUnhookedEdges_iff.mpr ⟨Q'.paths[idx], List.getElem_mem idx.2, ?_⟩
      rcases hd_spec with ⟨rfl, hd1 | hd1⟩ | ⟨rfl, hd2 | hd2⟩
      · exact (mem_pathUnhookedEdges_of_nonempty hne₁).mpr ⟨dIdx, hdIdx, by omega, by omega, rfl⟩
      · exact (mem_pathUnhookedEdges_of_nonempty hne₁).mpr ⟨dIdx, hdIdx, by omega, by omega, rfl⟩
      · exact (mem_pathUnhookedEdges_of_nonempty hne₂).mpr ⟨dIdx, hdIdx, by omega, by omega, rfl⟩
      · exact (mem_pathUnhookedEdges_of_nonempty hne₂).mpr ⟨dIdx, hdIdx, by omega, by omega, rfl⟩
    have hd_not_U : Q'.paths[idx].edges[dIdx]'hdIdx ∉ transUnhookedEdges S.graph E_H T' := by
      intro hmem
      rcases mem_transUnhookedEdges_iff.mp hmem with ⟨P', hP', heP'⟩
      exact hd_not_T' ⟨P', hP', pathUnhookedEdges_subset_edges heP'⟩
    have hlt_card_T' : (transUnhookedEdges S.graph E_H T').card < (transUnhookedEdges S.graph E_H Q).card := by
      rw [← hedges_eq']
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_T', fun h => hd_not_U (h ▸ hd_in_Q')⟩)
    -- If `T'.paths.length ≤ r'`, we are done directly; if `T'.paths.length = r' + 1`, then
    -- `3 ≤ Q'.paths.length = r'`, so `r' ≥ 4` (since `r' ∈ {2} ∪ [4, ∞)`!), so `T'.paths.length ≥ 5`,
    -- and `ktw_lemma_3_2` trims one path without increasing `transUnhookedEdges`!
    by_cases hle_T' : T'.paths.length ≤ r'
    · exact Nat.find_min hex_n (hQ_card ▸ hlt_card_T')
        ⟨T', hT', hCT', by omega, hle_T', rfl⟩
    · rcases hT'_ord with heq | ⟨hge3, hsucc⟩
      · omega
      · have hr'4 : 4 ≤ r' := by
          have : 3 ≤ r' := by omega
          dsimp only [r'] at this ⊢; split_ifs at this ⊢ <;> omega
        have hT'_ge5 : 5 ≤ T'.paths.length := by omega
        obtain ⟨d, hT'', hCT'', hT''_len⟩ := ktw_lemma_3_2 hS hT' hCT' hT'_ge5
        let T'' : Transaction := ⟨T'.paths.eraseIdx d.1⟩
        have hT''_len' : T''.paths.length = T'.paths.length - 1 := hT''_len
        have hsub_T'' : transUnhookedEdges S.graph E_H T'' ⊆ transUnhookedEdges S.graph E_H T' := by
          intro e he
          rcases mem_transUnhookedEdges_iff.mp he with ⟨P'', hP'', heP''⟩
          exact mem_transUnhookedEdges_iff.mpr ⟨P'', List.mem_of_mem_eraseIdx hP'', heP''⟩
        have hlt_card_T'' : (transUnhookedEdges S.graph E_H T'').card < (transUnhookedEdges S.graph E_H Q).card :=
          lt_of_le_of_lt (Finset.card_le_card hsub_T'') hlt_card_T'
        exact Nat.find_min hex_n (hQ_card ▸ hlt_card_T'')
          ⟨T'', hT'', hCT'', by omega, by omega, rfl⟩
  · -- Case 1 (Termination): no unhooked core of `Q` meets `C (K - 1)`!
    push Not at hhit
    have ha0_0_ge : ∀ j : Fin K, ∀ k : Fin K, ∀ t (ht : t < (P j).verts.length),
        (P j).verts[t]'ht ∈ (C ⟨k.1, by omega⟩).verts → t ≤ a0_0 j ∨ k.1 = 0 := by
      intro j k t ht hvC
      by_cases hk0 : k.1 = 0
      · exact Or.inr hk0
      · left
        obtain ⟨b0i, b1i, b0j, b1j, hb01j, hblt, hb01i, hb1lti, hVi, hVj, _, _⟩ :=
          T.lemma_10_3_part2_prefix hR hCyl arcChoice (by omega) hN (hP_orth j)
            (show (⟨0, by omega⟩ : Fin s) < ⟨k.1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
        have hb0i_eq : a0_0 j = b0i := by
          have h1 : b0i ≤ a0_0 j := ((hVi ⟨a0_0 j, ha0_0_lt j⟩).mp (ha0_0_hit j)).1
          have h2 : a0_0 j ≤ b0i := by
            by_contra hgt; exact ha0_0_first j b0i (by omega) ((hVi ⟨b0i, by omega⟩).mpr ⟨le_refl _, hb01i⟩)
          omega
        have ht_le : t ≤ b1j := ((hVj ⟨t, ht⟩).mp hvC).2
        omega
    obtain ⟨sel, hsel_inj, hends, hcot⟩ :=
      T.ktw_4_5_termination hS hR hCyl arcChoice (by omega : 1 ≤ K) (by omega : K + 1 ≤ s)
        hN P hP_orth hP_disj a0_0 ha0_0_lt ha0_0_ge E_H hE_H_mem hE_H_av hQ hC hhit
    exact ⟨Q, sel, hQ, hC, hQ_ge, hQ_le, hsel_inj, hends, hcot⟩

end TracedMap

/-- Top-level wrapper for **`[KTW, Lemma 4.5]`** (`TracedMap.ktw_lemma_4_5`). -/
theorem ktw_lemma_4_5 {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {r : ℕ} (hr : 1 ≤ r) {s : ℕ} (hs : 2 * r + 7 ≤ s)
    {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (P : Fin (2 * r + 6) → Path)
    (hP_orth : ∀ j : Fin (2 * r + 6), T.IsOrthogonal arcChoice (by omega)
      (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C (P j))
    (hP_disj : ∀ j₁ j₂ : Fin (2 * r + 6), j₁ ≠ j₂ →
      Disjoint {v | v ∈ (P j₁).verts} {v | v ∈ (P j₂).verts})
    {Q₀ : Transaction} (hQ₀ : Q₀.IsTransaction S) (hC₀ : Q₀.IsCrooked S.sites)
    (hord₀ : r ≤ Q₀.paths.length) :
    ∃ (Q : Transaction) (sel : Fin (2 * Q.paths.length) → Fin (2 * r + 6)),
      Q.IsTransaction S ∧ Q.IsCrooked S.sites ∧
      r ≤ Q.paths.length ∧ Q.paths.length ≤ (if r ≤ 2 then 2 else max 4 r) ∧
      Function.Injective sel ∧
      (∀ v, v ∈ Q.ends ↔ ∃ i : Fin (2 * Q.paths.length), v = (P (sel i)).first) ∧
      IsCoterminal Q.paths (List.ofFn fun i : Fin (2 * Q.paths.length) => P (sel i))
        (T.outerSubgraph arcChoice
          (T.fullTrace hR (hN.grounded ⟨2 * r + 6, by omega⟩) (hN.avoids_center ⟨2 * r + 6, by omega⟩))) :=
  T.ktw_lemma_4_5 hS hR hCyl arcChoice hr hs hN P hP_orth hP_disj hQ₀ hC₀ hord₀

end

end MinorDecomp
