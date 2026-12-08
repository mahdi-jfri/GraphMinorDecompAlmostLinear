module

public import MinorDecomp.Wall.Substrip
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Substrips of flat, isolated transactions (Lemma 10.6, "Take substrips")

This file proves the substrip extraction theorem of **Lemma 10.6** ("Disjoint rural strips",
`\label{lem:strip-cuts}`, Section 10) of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026):

* `substrip_isolated_and_flat`: inside a flat, isolated planar transaction `T` with end segments
  `X, Y` in a valid society `S`, any subtransaction `Q` of at least two paths of `T` (preserving
  order) with the minimal boundary sub-intervals `XQ ⊆ X`, `YQ ⊆ Y` between its extreme paths is
  again isolated and flat in `S`, with `stripSubgraph S Q XQ YQ ⊆ stripSubgraph S T X Y`.
-/

namespace MinorDecomp

namespace Wall

/-! ## Helpers for lifting edges into `stripSubgraph` and `stripSociety` -/

private lemma mem_support_append' {G : SimpleGraph ℕ} {u v w x : ℕ}
    {p : G.Walk u v} {q : G.Walk v w} (h : x ∈ (p.append q).support) :
    x ∈ p.support ∨ x ∈ q.support := by
  induction p with
  | nil => exact Or.inr h
  | @cons a b c hab rest ih =>
    simp only [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.support_cons, List.mem_cons] at h ⊢
    rcases h with rfl | hr
    · exact Or.inl (Or.inl rfl)
    · rcases ih hr with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2

private lemma walk_getElem_support_zero {G : SimpleGraph ℕ} {u v : ℕ} (w : G.Walk u v) :
    w.support[0]'(List.length_pos_of_ne_nil w.support_ne_nil) = u := by
  cases w <;> rfl

private lemma walk_adj_getElem_succ {G : SimpleGraph ℕ} {u v : ℕ} (w : G.Walk u v)
    (i : ℕ) (hi : i + 1 < w.support.length) :
    G.Adj (w.support[i]'(by omega)) (w.support[i + 1]'hi) := by
  induction w generalizing i with
  | nil => simp at hi
  | @cons a b c hab rest ih =>
    cases i with
    | zero =>
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [walk_getElem_support_zero rest]
      exact hab
    | succ i' =>
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ]
      exact ih i' (by simpa using hi)

private lemma sublist_idxOf_strictMono' {α : Type*} [DecidableEq α] {l₁ l₂ : List α}
    (hsub : l₁.Sublist l₂) (hnd : l₂.Nodup) :
    ∀ i j (hi : i < l₁.length) (hj : j < l₁.length), i < j →
      l₂.idxOf (l₁[i]'hi) < l₂.idxOf (l₁[j]'hj) := by
  induction hsub with
  | slnil => intro _ _ hi; simp at hi
  | @cons l₁ l₂ a hsub' ih =>
    intro i j hi hj hij
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hne_i : l₁[i]'hi ≠ a := fun h => hnot (h ▸ hsub'.subset (List.getElem_mem hi))
    have hne_j : l₁[j]'hj ≠ a := fun h => hnot (h ▸ hsub'.subset (List.getElem_mem hj))
    rw [List.idxOf_cons_ne _ hne_i.symm, List.idxOf_cons_ne _ hne_j.symm]
    exact Nat.succ_lt_succ (ih hnd' i j hi hj hij)
  | @cons_cons l₁ l₂ a hsub' ih =>
    intro i j hi hj hij
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.idxOf_cons_self]
        have hne_j : l₁[j']'(by simpa using hj) ≠ a := fun h =>
          hnot (h ▸ hsub'.subset (List.getElem_mem _))
        rw [List.idxOf_cons_ne _ hne_j.symm]
        exact Nat.zero_lt_succ _
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ]
        have hne_i : l₁[i']'(by simpa using hi) ≠ a := fun h =>
          hnot (h ▸ hsub'.subset (List.getElem_mem _))
        have hne_j : l₁[j']'(by simpa using hj) ≠ a := fun h =>
          hnot (h ▸ hsub'.subset (List.getElem_mem _))
        rw [List.idxOf_cons_ne _ hne_i.symm, List.idxOf_cons_ne _ hne_j.symm]
        exact Nat.succ_lt_succ (ih hnd' i' j' (by simpa using hi) (by simpa using hj) (by omega))

private lemma path_verts_zero'' {P : Path} (hne : P.verts ≠ []) :
    P.verts[0]'(List.length_pos_of_ne_nil hne) = P.first := by
  have h0 : ∀ (l : List ℕ) (hl : l ≠ []), l[0]'(List.length_pos_of_ne_nil hl) = l.headD 0 := by
    intro l hl; cases l with | nil => exact (hl rfl).elim | cons a as => rfl
  exact h0 P.verts hne

private lemma path_verts_last'' {P : Path} (hne : P.verts ≠ []) :
    P.verts[P.verts.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega) = P.last := by
  have hgl : ∀ (l : List ℕ) (hl : l ≠ []), l.getLastD 0 = l.getLast hl := by
    intro l
    induction l with
    | nil => intro h; exact (h rfl).elim
    | cons a t ih =>
      intro _
      cases t with
      | nil => rfl
      | cons b t' => exact ih (List.cons_ne_nil b t')
  unfold Path.last
  rw [hgl P.verts hne, List.getLast_eq_getElem]

private lemma path_first_mem'' {P : Path} (hne : P.verts ≠ []) : P.first ∈ P.verts := by
  rw [← path_verts_zero'' hne]; exact List.getElem_mem _

private lemma path_last_mem'' {P : Path} (hne : P.verts ≠ []) : P.last ∈ P.verts := by
  rw [← path_verts_last'' hne]; exact List.getElem_mem _

private lemma path_walk_between' {G : Graph} {P : Path}
    (hP : P.IsPathIn G {v | v < G.n} {e | e < G.m}) {u v : ℕ}
    (hu : u ∈ P.verts) (hv : v ∈ P.verts) :
    ∃ w : G.adj.Walk u v, ∀ z ∈ w.support, z ∈ P.verts := by
  have hsub : ∀ (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi < P.verts.length),
      ∃ w : G.adj.Walk (P.verts[lo]'(by omega)) (P.verts[hi]'hhi),
        ∀ z ∈ w.support, z ∈ P.verts := by
    intro lo hi hlo hhi
    induction hi with
    | zero =>
      have : lo = 0 := by omega
      subst this; exact ⟨.nil, fun z hz => by simp at hz; subst hz; exact List.getElem_mem _⟩
    | succ hi ih =>
      by_cases heq : lo = hi + 1
      · subst heq; exact ⟨.nil, fun z hz => by simp at hz; subst hz; exact List.getElem_mem _⟩
      · obtain ⟨w, hw⟩ := ih (by omega) (by omega)
        have he_lt : hi < P.edges.length := by have := hP.2.2.1; omega
        obtain ⟨hm, _, hj⟩ := hP.2.2.2.2 ⟨hi, he_lt⟩
        rw [List.getD_eq_getElem _ _ (by omega : hi < P.verts.length),
            List.getD_eq_getElem _ _ hhi] at hj
        have hne : P.verts[hi]'(by omega) ≠ P.verts[hi + 1]'hhi := fun h => by
          have := (hP.2.1.getElem_inj_iff).mp h; omega
        have hadj : G.adj.Adj (P.verts[hi]'(by omega)) (P.verts[hi + 1]'hhi) :=
          ⟨hne, G.edge ⟨P.edges[hi]'he_lt, hm⟩, List.getElem_mem hm, hj⟩
        refine ⟨w.append (.cons hadj .nil), fun z hz => ?_⟩
        rcases mem_support_append' hz with h | h
        · exact hw z h
        · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl <;> exact List.getElem_mem _
  rcases List.mem_iff_getElem.mp hu with ⟨i₁, hi₁, rfl⟩
  rcases List.mem_iff_getElem.mp hv with ⟨i₂, hi₂, rfl⟩
  by_cases hle : i₁ ≤ i₂
  · exact hsub i₁ i₂ hle hi₂
  · obtain ⟨w, hw⟩ := hsub i₂ i₁ (by omega) hi₁
    exact ⟨w.reverse, fun z hz => hw z (by rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz; exact hz)⟩

private lemma sameOffComp_walk' {G : Graph} {H : Subgraph} {c u : ℕ}
    (hc_out : c ∉ H.verts) (h : SameOffComp G H c u) :
    ∃ w : G.adj.Walk c u, ∀ z ∈ w.support, z ∉ H.verts := by
  induction h with
  | refl => exact ⟨.nil, fun z hz => by simp at hz; subst hz; exact hc_out⟩
  | tail _ hstep ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w.append (.cons hstep.2.2.2.2 .nil), fun z hz => ?_⟩
    rcases mem_support_append' hz with h1 | h2
    · exact hw z h1
    · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl
      · exact hstep.2.2.1
      · exact hstep.2.2.2.1

/-- In an isolated planar transaction `T`, every edge `j` of `S.graph` with at least one endpoint in
`(stripSubgraph S T X Y).verts \ boundaryPathsVerts T` belongs to `(stripSubgraph S T X Y).edges`. -/
private lemma edge_mem_stripSubgraph_of_isolated {S : Society} (hS : S.IsValid)
    {T : Transaction} {X Y : List ℕ} (hP : IsPlanarWithSegments S T X Y)
    (hIso : IsIsolatedTransaction S T X Y) {j : Fin S.graph.m} {u v : ℕ}
    (hjoin : Joins (S.graph.edge j) u v)
    (hu : u ∈ (stripSubgraph S T X Y).verts \ boundaryPathsVerts T) :
    j.1 ∈ (stripSubgraph S T X Y).edges := by
  have hv_S1 : v ∈ (stripSubgraph S T X Y).verts := hIso j u v hjoin hu
  by_cases hjH' : j.1 ∈ (stripBaseH' T X Y).edges
  · exact Or.inl hjH'
  · have hH'_sub_H : (stripBaseH' T X Y).verts ⊆ (stripBaseH S T).verts := fun x hx => by
      rcases hx with hxP | (hxX | hxY)
      · exact Or.inl hxP
      · exact Or.inr (isSegmentList_subset hP.2.2.1 x hxX)
      · exact Or.inr (isSegmentList_subset hP.2.2.2.1 x hxY)
    have hlt := hS.1 (S.graph.edge j) (List.getElem_mem j.2)
    have hu_lt : u < S.graph.n := by rcases hjoin with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact hlt.1; exact hlt.2]
    have hv_lt : v < S.graph.n := by rcases hjoin with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> [exact hlt.2; exact hlt.1]
    have hmem_of_H : ∀ x, x ∈ (stripSubgraph S T X Y).verts → x ∈ (stripBaseH S T).verts →
        x ∈ (stripBaseH' T X Y).verts := by
      intro x hx1 hxH
      rcases hx1 with h | ⟨_, _, _, hnot⟩
      · exact h
      · by_contra hnot'; exact hnot ⟨hxH, hnot'⟩
    by_cases huH : u ∈ (stripBaseH S T).verts
    · have huH' : u ∈ (stripBaseH' T X Y).verts := hmem_of_H u hu.1 huH
      by_cases hvH : v ∈ (stripBaseH S T).verts
      · have hvH' : v ∈ (stripBaseH' T X Y).verts := hmem_of_H v hv_S1 hvH
        -- Chord bridge!
        let B := chordBridge S.graph j.1 j.2
        have hB_br : IsHBridge S.graph (stripBaseH S T) B :=
          Or.inl ⟨j.1, j.2, hjH',
            by rcases hjoin with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [rw [h1]; rw [h1]] <;> assumption,
            by rcases hjoin with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [rw [h2]; rw [h2]] <;> assumption, rfl⟩
        have hu_in_B : u ∈ B.verts := by
          rcases hjoin with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact Or.inl h1.symm; exact Or.inr h2.symm]
        have hv_in_B : v ∈ B.verts := by
          rcases hjoin with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact Or.inr h2.symm; exact Or.inl h1.symm]
        have hB_strip : IsStripBridge S T X Y B :=
          ⟨hB_br, ⟨u, ⟨hu_in_B, huH⟩, ⟨huH', hu.2⟩⟩⟩
        refine Or.inr ⟨B, hB_strip, rfl, j.2, ?_, ?_⟩
        · rcases hjoin with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [h1]; exact ⟨hu_in_B, fun h => h.2 huH'⟩
          · rw [h1]; exact ⟨hv_in_B, fun h => h.2 hvH'⟩
        · rcases hjoin with ⟨_, h2⟩ | ⟨_, h2⟩
          · rw [h2]; exact ⟨hv_in_B, fun h => h.2 hvH'⟩
          · rw [h2]; exact ⟨hu_in_B, fun h => h.2 huH'⟩
      · -- `u ∈ H'`, `v ∉ H`: component bridge `compBridge S.graph H v`!
        let B := compBridge S.graph (stripBaseH S T) v
        have hB_br : IsHBridge S.graph (stripBaseH S T) B :=
          Or.inr ⟨v, hv_lt, hvH, ⟨j, v, u, sameOffComp_refl _ _ v, huH, hjoin.symm⟩, rfl⟩
        have hu_att : u ∈ bridgeAttachments (stripBaseH S T) B :=
          ⟨Or.inr ⟨huH, j, v, sameOffComp_refl _ _ v, hjoin.symm⟩, huH⟩
        have hB_strip : IsStripBridge S T X Y B := ⟨hB_br, ⟨u, hu_att, ⟨huH', hu.2⟩⟩⟩
        refine Or.inr ⟨B, hB_strip, ⟨j.2, ?_⟩, j.2, ?_, ?_⟩
        · rcases hjoin with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Or.inr (by rw [h2]; exact sameOffComp_refl _ _ v)
          · exact Or.inl (by rw [h1]; exact sameOffComp_refl _ _ v)
        · rcases hjoin with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [h1]; exact ⟨hu_att.1, fun h => h.2 huH'⟩
          · rw [h1]; exact ⟨Or.inl (sameOffComp_refl _ _ v), fun h => hvH h.1⟩
        · rcases hjoin with ⟨_, h2⟩ | ⟨_, h2⟩
          · rw [h2]; exact ⟨Or.inl (sameOffComp_refl _ _ v), fun h => hvH h.1⟩
          · rw [h2]; exact ⟨hu_att.1, fun h => h.2 huH'⟩
    · -- `u ∉ H`: `u` lies in a component strip bridge `B = compBridge H c`!
      rcases hu.1 with huH' | ⟨B, hB, huB, _⟩
      · exact (huH (hH'_sub_H huH')).elim
      · rcases hB.1 with ⟨e, he, _, h1, h2, rfl⟩ | ⟨c, hc_lt, hc_out, _, rfl⟩
        · rcases huB with rfl | rfl <;> contradiction
        · have hcu : SameOffComp S.graph (stripBaseH S T) c u := by
            rcases huB with h | ⟨h, _⟩
            · exact h
            · exact (huH h).elim
          have hv_B' : v ∈ (trimBridge S.graph (stripBaseH S T) (stripBaseH' T X Y)
              (compBridge S.graph (stripBaseH S T) c)).verts := by
            by_cases hvH : v ∈ (stripBaseH S T).verts
            · exact ⟨Or.inr ⟨hvH, j, u, hcu, hjoin⟩, fun h => h.2 (hmem_of_H v hv_S1 hvH)⟩
            · by_cases huv : u = v
              · exact ⟨Or.inl (huv ▸ hcu), fun h => hvH h.1⟩
              · have hadj : S.graph.adj.Adj u v := ⟨huv, S.graph.edge j, List.getElem_mem j.2, hjoin⟩
                exact ⟨Or.inl (Relation.ReflTransGen.tail hcu ⟨hu_lt, hv_lt, huH, hvH, hadj⟩), fun h => hvH h.1⟩
          refine Or.inr ⟨compBridge S.graph (stripBaseH S T) c, hB, ⟨j.2, ?_⟩, j.2, ?_, ?_⟩
          · rcases hjoin with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact Or.inl (by rw [h1]; exact hcu)
            · exact Or.inr (by rw [h2]; exact hcu)
          · rcases hjoin with ⟨h1, _⟩ | ⟨h1, _⟩
            · rw [h1]; exact ⟨Or.inl hcu, fun h => huH h.1⟩
            · rw [h1]; exact hv_B'
          · rcases hjoin with ⟨_, h2⟩ | ⟨_, h2⟩
            · rw [h2]; exact hv_B'
            · rw [h2]; exact ⟨Or.inl hcu, fun h => huH h.1⟩

/-- Lift any edge `j` in `(stripSubgraph S T X Y).edges` to an edge index of `(stripSociety S T X Y).graph`. -/
private lemma exists_edge_stripSociety {S : Society} {T : Transaction} {X Y : List ℕ}
    {j : Fin S.graph.m} (hj : j.1 ∈ (stripSubgraph S T X Y).edges) :
    ∃ j' : Fin (stripSociety S T X Y).graph.m,
      (stripSociety S T X Y).graph.edge j' = S.graph.edge j := by
  classical
  have hmem : S.graph.edge j ∈ (stripSociety S T X Y).graph.edges := by
    simp only [stripSociety, List.mem_filterMap, List.mem_finRange, true_and]
    exact ⟨j, by simp [hj]⟩
  rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hgk⟩
  exact ⟨⟨k, hk⟩, hgk⟩

/-- Convert a simple path in `S.graph` whose edges all lie in `stripSubgraph S T X Y` into a valid
`Path` in `(stripSociety S T X Y).graph` with the same vertex list. -/
private lemma lift_path_to_stripSociety {S : Society} {T : Transaction} {X Y : List ℕ}
    {P : Path} (hP : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hE : ∀ e ∈ P.edges, e ∈ (stripSubgraph S T X Y).edges) :
    ∃ P' : Path, P'.IsPathIn (stripSociety S T X Y).graph
      {v | v < (stripSociety S T X Y).graph.n} {e | e < (stripSociety S T X Y).graph.m} ∧
      P'.verts = P.verts ∧ P'.first = P.first ∧ P'.last = P.last ∧ P'.inner = P.inner := by
  classical
  have hstep : ∀ i : Fin P.edges.length,
      ∃ j' : Fin (stripSociety S T X Y).graph.m,
        (stripSociety S T X Y).graph.edge j' = S.graph.edge ⟨P.edges[i], (hP.2.2.2.2 i).1⟩ := fun i =>
    exists_edge_stripSociety (hE _ (List.getElem_mem i.2))
  let P' : Path := ⟨P.verts, List.ofFn fun i : Fin P.edges.length => (hstep i).choose.1⟩
  refine ⟨P', ⟨hP.1, hP.2.1, by simp [P', hP.2.2.1], hP.2.2.2.1, ?_⟩, rfl, rfl, rfl, rfl⟩
  intro ⟨i, hi⟩
  have hi' : i < P.edges.length := by simpa [P'] using hi
  have hget : P'.edges[i]'hi = (hstep ⟨i, hi'⟩).choose.1 := by simp [P']
  have hlt := (hstep ⟨i, hi'⟩).choose.2
  refine ⟨hget ▸ hlt, hget ▸ hlt, ?_⟩
  have hge : (stripSociety S T X Y).graph.edge ⟨P'.edges[i]'hi, hget ▸ hlt⟩ =
      (stripSociety S T X Y).graph.edge (hstep ⟨i, hi'⟩).choose := by congr 1; exact Fin.ext hget
  change Joins ((stripSociety S T X Y).graph.edge ⟨P'.edges[i]'hi, hget ▸ hlt⟩)
    (P.verts.getD i 0) (P.verts.getD (i + 1) 0)
  rw [hge, (hstep ⟨i, hi'⟩).choose_spec]
  exact (hP.2.2.2.2 ⟨i, hi'⟩).2.2

/-- Convert a `Walk` in `S.graph` whose consecutive steps each lie in `(stripSubgraph S T X Y).edges`
to a simple `Path` in `(stripSociety S T X Y).graph` with the same endpoints and support subset. -/
private lemma walk_to_stripPath {S : Society} (hS : S.IsValid) {T : Transaction} {X Y : List ℕ}
    {u v : ℕ} (hu : u < S.graph.n) (w : S.graph.adj.Walk u v)
    (hstep : ∀ x y, S.graph.adj.Adj x y → x ∈ w.support → y ∈ w.support →
      ∃ j : Fin S.graph.m, Joins (S.graph.edge j) x y ∧ j.1 ∈ (stripSubgraph S T X Y).edges) :
    ∃ P : Path,
      P.IsPathIn (stripSociety S T X Y).graph
        {z | z < (stripSociety S T X Y).graph.n} {e | e < (stripSociety S T X Y).graph.m} ∧
      P.first = u ∧ P.last = v ∧ ∀ z ∈ P.verts, z ∈ w.support := by
  classical
  let p := w.toPath
  have hp_sub : ∀ z ∈ p.1.support, z ∈ w.support := fun z hz => w.support_toPath_subset_support hz
  have hlt_all : ∀ z ∈ p.1.support, z < S.graph.n := by
    have haux : ∀ {a b : ℕ} (q : S.graph.adj.Walk a b), a < S.graph.n → ∀ z ∈ q.support, z < S.graph.n := by
      intro a b q
      induction q with
      | nil => intro ha z hz; simp at hz; exact hz ▸ ha
      | @cons a₁ a₂ a₃ hadj rest ih =>
        intro ha₁ z hz
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact ha₁
        · rcases hadj with ⟨_, e, he, hj⟩
          have hev := hS.1 e he
          have ha₂ : a₂ < S.graph.n := by rcases hj with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> [exact hev.2; exact hev.1]
          exact ih ha₂ z hz'
    exact haux p.1 hu
  have hstep_p : ∀ i : Fin (p.1.support.length - 1),
      ∃ j' : Fin (stripSociety S T X Y).graph.m,
        Joins ((stripSociety S T X Y).graph.edge j')
          (p.1.support[i.1]'(by omega)) (p.1.support[i.1 + 1]'(by omega)) := by
    intro ⟨i, hi⟩
    have hadj : S.graph.adj.Adj (p.1.support[i]'(by omega)) (p.1.support[i + 1]'(by omega)) :=
      walk_adj_getElem_succ p.1 i (by omega)
    obtain ⟨j, hjoin, hjS⟩ := hstep _ _ hadj (hp_sub _ (List.getElem_mem _)) (hp_sub _ (List.getElem_mem _))
    obtain ⟨j', hj'⟩ := exists_edge_stripSociety hjS
    exact ⟨j', hj'.symm ▸ hjoin⟩
  let P : Path := ⟨p.1.support, List.ofFn fun i : Fin (p.1.support.length - 1) => (hstep_p i).choose.1⟩
  have hne : p.1.support ≠ [] := SimpleGraph.Walk.support_ne_nil p.1
  have hpos : 0 < p.1.support.length := List.length_pos_of_ne_nil hne
  refine ⟨P, ⟨hne, p.2.support_nodup, by simp [P], hlt_all, ?_⟩, ?_, ?_, hp_sub⟩
  · intro ⟨i, hi⟩
    have hi' : i < p.1.support.length - 1 := by simpa [P] using hi
    have hget : P.edges[i]'hi = (hstep_p ⟨i, hi'⟩).choose.1 := by simp [P]
    have hlt := (hstep_p ⟨i, hi'⟩).choose.2
    refine ⟨hget ▸ hlt, hget ▸ hlt, ?_⟩
    have hge : (stripSociety S T X Y).graph.edge ⟨P.edges[i]'hi, hget ▸ hlt⟩ =
        (stripSociety S T X Y).graph.edge (hstep_p ⟨i, hi'⟩).choose := by congr 1; exact Fin.ext hget
    change Joins ((stripSociety S T X Y).graph.edge ⟨P.edges[i]'hi, hget ▸ hlt⟩)
      (P.verts.getD i 0) (P.verts.getD (i + 1) 0)
    rw [hge]
    rw [List.getD_eq_getElem _ _ (by dsimp only [P]; omega : i < P.verts.length),
        List.getD_eq_getElem _ _ (by dsimp only [P]; omega : i + 1 < P.verts.length)]
    exact (hstep_p ⟨i, hi'⟩).choose_spec
  · rw [← path_verts_zero'' hne]; exact walk_getElem_support_zero p.1
  · rw [← path_verts_last'' hne]
    have : p.1.support[p.1.support.length - 1]'(by omega) = p.1.support.getLast hne :=
      (List.getLast_eq_getElem hne).symm
    change p.1.support[p.1.support.length - 1]'(by omega) = _
    rw [this]
    exact p.1.getLast_support

/-- Trim a valid path `P` in `G` from a vertex in `A` to a vertex in `B` (`Disjoint A B`) to a
proper subpath whose first vertex is in `A`, last vertex is in `B`, and all internal vertices avoid
`A ∪ B`. -/
private lemma trim_path_proper {G : Graph} {P : Path}
    (hP : P.IsPathIn G {v | v < G.n} {e | e < G.m}) {A B : Set ℕ}
    (hdisj : Disjoint A B) (hfA : P.first ∈ A) (hlB : P.last ∈ B) :
    ∃ P' : Path,
      P'.IsPathIn G {v | v < G.n} {e | e < G.m} ∧
      P'.first ∈ A ∧ P'.last ∈ B ∧
      (∀ v ∈ P'.inner, v ∉ A ∧ v ∉ B) ∧
      ∀ v ∈ P'.verts, v ∈ P.verts := by
  classical
  have hpos : 0 < P.verts.length := List.length_pos_of_ne_nil hP.1
  -- First index `hi` with `P.verts[hi] ∈ B`:
  have hexB : ∃ k, ∃ hk : k < P.verts.length, P.verts[k]'hk ∈ B :=
    ⟨P.verts.length - 1, by omega, by rwa [path_verts_last'' hP.1]⟩
  let hi := Nat.find hexB
  obtain ⟨hhi_lt, hhi_B⟩ := Nat.find_spec hexB
  have hhi_min : ∀ k (hk : k < hi), P.verts[k]'(by omega) ∉ B := fun k hk hB =>
    Nat.find_min hexB hk ⟨by omega, hB⟩
  -- Last index `lo ≤ hi` with `P.verts[lo] ∈ A`:
  let SA : Finset ℕ := (Finset.range (hi + 1)).filter fun k => ∃ hk : k < P.verts.length, P.verts[k]'hk ∈ A
  have hSA_ne : SA.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpos,
    by rwa [path_verts_zero'' hP.1]⟩⟩
  let lo := SA.max' hSA_ne
  have hlo_mem : lo ∈ SA := Finset.max'_mem SA hSA_ne
  have hlo_le : lo ≤ hi := by have := Finset.mem_range.mp (Finset.mem_filter.mp hlo_mem).1; omega
  have hlo_A : P.verts[lo]'(by omega) ∈ A := (Finset.mem_filter.mp hlo_mem).2.choose_spec
  have hlo_lt_hi : lo < hi := by
    by_contra hge
    have heq : lo = hi := by omega
    have hlo_A' : P.verts[hi]'hhi_lt ∈ A := by simpa only [heq] using hlo_A
    exact Set.disjoint_left.mp hdisj hlo_A' hhi_B
  have hlo_max : ∀ k (hk1 : lo < k) (hk2 : k ≤ hi), P.verts[k]'(by omega) ∉ A := by
    intro k hk1 hk2 hA
    have hk_in : k ∈ SA := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hA⟩
    have := Finset.le_max' SA k hk_in; omega
  have hlen := hP.2.2.1
  let P' : Path :=
    ⟨List.ofFn fun k : Fin (hi - lo + 1) => P.verts[lo + k.1]'(by omega),
     List.ofFn fun k : Fin (hi - lo) => P.edges[lo + k.1]'(by omega)⟩
  have hne' : P'.verts ≠ [] := List.ne_nil_of_length_pos (by simp [P'])
  have hnd' : P'.verts.Nodup := by
    rw [show P'.verts = _ from rfl, List.nodup_ofFn]
    intro a b hab
    have := (hP.2.1.getElem_inj_iff).mp hab
    exact Fin.ext (by omega)
  have hP'_p : P'.IsPathIn G {v | v < G.n} {e | e < G.m} := by
    refine ⟨hne', hnd', by simp [P'], ?_, ?_⟩
    · intro v hv
      simp only [P', List.mem_ofFn] at hv
      rcases hv with ⟨k, rfl⟩
      exact hP.2.2.2.1 _ (List.getElem_mem _)
    · intro ⟨i, hi_e⟩
      have hi_d : i < hi - lo := by simpa [P'] using hi_e
      obtain ⟨hm, _, hj⟩ := hP.2.2.2.2 ⟨lo + i, by omega⟩
      have hedge : P'.edges[i]'hi_e = P.edges[lo + i]'(by omega) := by simp [P']
      refine ⟨hedge ▸ hm, hedge ▸ hm, ?_⟩
      have hge : G.edge ⟨P'.edges[i]'hi_e, hedge ▸ hm⟩ = G.edge ⟨P.edges[lo + i]'(by omega), hm⟩ := by
        congr 1; exact Fin.ext hedge
      change Joins (G.edge ⟨P'.edges[i]'hi_e, hedge ▸ hm⟩) (P'.verts.getD i 0) (P'.verts.getD (i + 1) 0)
      rw [hge]
      rw [List.getD_eq_getElem _ _ (by simp [P']; omega : i < P'.verts.length),
          List.getD_eq_getElem _ _ (by simp [P']; omega : i + 1 < P'.verts.length)]
      rw [List.getD_eq_getElem _ _ (by omega : lo + i < P.verts.length),
          List.getD_eq_getElem _ _ (by omega : lo + i + 1 < P.verts.length)] at hj
      simp only [P', List.getElem_ofFn]
      convert hj using 2
  have hP'_f : P'.first = P.verts[lo]'(by omega) := by
    rw [← path_verts_zero'' hne']; simp [P']
  have hP'_l : P'.last = P.verts[hi]'hhi_lt := by
    rw [← path_verts_last'' hne']
    simp only [P', List.length_ofFn, List.getElem_ofFn]; congr 1; omega
  refine ⟨P', hP'_p, hP'_f ▸ hlo_A, hP'_l ▸ hhi_B, ?_, ?_⟩
  · intro v hv
    unfold Path.inner at hv
    rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
    rw [List.length_dropLast, List.length_tail] at hk
    rw [List.getElem_dropLast, List.getElem_tail]
    simp only [P', List.length_ofFn] at hk
    simp only [P', List.getElem_ofFn]
    exact ⟨hlo_max (lo + (k + 1)) (by omega) (by omega), hhi_min (lo + (k + 1)) (by omega)⟩
  · intro v hv
    simp only [P', List.mem_ofFn] at hv
    rcases hv with ⟨k, rfl⟩
    exact List.getElem_mem _

/-! ## Main Theorem: `substrip_isolated_and_flat` (Lemma 10.6) -/

public section

/-- **Substrips of flat, isolated transactions (Lemma 10.6, "Take substrips"):**
Inside an isolated, flat planar transaction `T` (with end segments `X, Y`) in a valid society `S`,
let `Q` be a subtransaction of `m ≥ 2` paths of `T` preserving order (`Q.paths` indexed by a
strictly monotone `idx : Fin m → Fin T.paths.length`), with `XQ, YQ` the minimal boundary
sub-intervals of `X, Y` bounded by the extreme paths `Q.paths[0]` and `Q.paths[m - 1]`. Then:
1. `Q` is isolated in `S`,
2. `Q` is flat in `S`,
3. `(stripSubgraph S Q XQ YQ).verts ⊆ (stripSubgraph S T X Y).verts`, and
4. `(stripSubgraph S Q XQ YQ).edges ⊆ (stripSubgraph S T X Y).edges`. -/
theorem substrip_isolated_and_flat {S : Society} (hS : S.IsValid)
    {T Q : Transaction} {X Y XQ YQ : List ℕ}
    (hT : IsPlanarWithSegments S T X Y)
    (hIso : IsIsolatedTransaction S T X Y)
    (hFlat : IsFlatTransaction S T X Y)
    (hQ : IsPlanarWithSegments S Q XQ YQ)
    (hm : 2 ≤ Q.paths.length)
    (idx : Fin Q.paths.length → Fin T.paths.length)
    (hidx_mono : StrictMono idx)
    (hidx_eq : ∀ i : Fin Q.paths.length, Q.paths[i] = T.paths[idx i])
    (hXQ_sub : XQ.Sublist X) (hYQ_sub : YQ.Sublist Y)
    (xL xR yL yR : ℕ)
    (hPL_ends : (Q.paths[0]'(by omega)).first = xL ∧ (Q.paths[0]'(by omega)).last = yL ∨
                (Q.paths[0]'(by omega)).first = yL ∧ (Q.paths[0]'(by omega)).last = xL)
    (hPR_ends : (Q.paths[Q.paths.length - 1]'(by omega)).first = xR ∧
                  (Q.paths[Q.paths.length - 1]'(by omega)).last = yR ∨
                (Q.paths[Q.paths.length - 1]'(by omega)).first = yR ∧
                  (Q.paths[Q.paths.length - 1]'(by omega)).last = xR)
    (hxL : xL ∈ X) (hxR : xR ∈ X) (hyL : yL ∈ Y) (hyR : yR ∈ Y)
    (hxLR : X.idxOf xL < X.idxOf xR) (hyRL : Y.idxOf yR < Y.idxOf yL)
    (hXQ_iff : ∀ v ∈ X, v ∈ XQ ↔ X.idxOf xL ≤ X.idxOf v ∧ X.idxOf v ≤ X.idxOf xR)
    (hYQ_iff : ∀ v ∈ Y, v ∈ YQ ↔ Y.idxOf yR ≤ Y.idxOf v ∧ Y.idxOf v ≤ Y.idxOf yL) :
    IsIsolatedTransaction S Q XQ YQ ∧
    IsFlatTransaction S Q XQ YQ ∧
    (stripSubgraph S Q XQ YQ).verts ⊆ (stripSubgraph S T X Y).verts ∧
    (stripSubgraph S Q XQ YQ).edges ⊆ (stripSubgraph S T X Y).edges := by
  let PL := Q.paths[0]'(by omega)
  let PR := Q.paths[Q.paths.length - 1]'(by omega)
  have hPL_memQ : PL ∈ Q.paths := List.getElem_mem _
  have hPR_memQ : PR ∈ Q.paths := List.getElem_mem _
  have hPL_memT : PL ∈ T.paths := by
    dsimp only [PL]
    rw [show Q.paths[0]'(by omega) = Q.paths[(⟨0, by omega⟩ : Fin Q.paths.length)] from rfl,
        hidx_eq ⟨0, by omega⟩]
    exact List.getElem_mem _
  have hPR_memT : PR ∈ T.paths := by
    dsimp only [PR]
    rw [show Q.paths[Q.paths.length - 1]'(by omega) =
          Q.paths[(⟨Q.paths.length - 1, by omega⟩ : Fin Q.paths.length)] from rfl,
        hidx_eq ⟨Q.paths.length - 1, by omega⟩]
    exact List.getElem_mem _
  have hbdQ_iff : ∀ v, v ∈ boundaryPathsVerts Q ↔ v ∈ PL.verts ∨ v ∈ PR.verts := by
    intro v
    unfold boundaryPathsVerts
    have hhd : Q.paths.head? = some PL := by
      rw [List.head?_eq_some_head (List.ne_nil_of_length_pos (by omega)), List.head_eq_getElem_zero]
    have hgl : Q.paths.getLast? = some PR := by
      rw [List.getLast?_eq_getLast_of_ne_nil (List.ne_nil_of_length_pos (by omega)), List.getLast_eq_getElem]
    simp [hhd, hgl]
  have hX_nd : X.Nodup := isSegmentList_nodup hS.2.1 hT.2.2.1
  have hY_nd : Y.Nodup := isSegmentList_nodup hS.2.1 hT.2.2.2.1
  have hXY_nd : (X ++ Y).Nodup := List.nodup_append.mpr
    ⟨hX_nd, hY_nd, fun a ha b hb h => Set.disjoint_left.mp hT.2.2.2.2.1 ha (h ▸ hb)⟩
  -- Key crossing property on `Ω_T = X ++ Y`: any `a ∈ (XQ ∪ YQ) \ {xL, xR, yL, yR}` and
  -- `b ∈ (X ∪ Y) \ (XQ ∪ YQ)` cross either `(xL, yL)` or `(xR, yR)` on `X ++ Y`!
  have hcross_LR : ∀ a b : ℕ,
      (a ∈ XQ ∨ a ∈ YQ) → a ≠ xL → a ≠ xR → a ≠ yL → a ≠ yR →
      (b ∈ X ∨ b ∈ Y) → b ∉ XQ → b ∉ YQ →
      Crosses (X ++ Y) a b xL yL ∨ Crosses (X ++ Y) a b xR yR := by
    intro a b ha ha1 ha2 ha3 ha4 hb hb1 hb2
    have hidxX : ∀ v ∈ X, (X ++ Y).idxOf v = X.idxOf v := fun v hv => List.idxOf_append_of_mem hv
    have hidxY : ∀ v ∈ Y, (X ++ Y).idxOf v = X.length + Y.idxOf v := fun v hv => by
      rw [List.idxOf_append_of_notMem (fun hvX => Set.disjoint_left.mp hT.2.2.2.2.1 hvX hv)]
    have hxL_lt : X.idxOf xL < X.length := List.idxOf_lt_length_iff.mpr hxL
    have hxR_lt : X.idxOf xR < X.length := List.idxOf_lt_length_iff.mpr hxR
    have hyL_lt : Y.idxOf yL < Y.length := List.idxOf_lt_length_iff.mpr hyL
    have hyR_lt : Y.idxOf yR < Y.length := List.idxOf_lt_length_iff.mpr hyR
    have hidx_ne_X : ∀ u v, u ∈ X → v ∈ X → u ≠ v → X.idxOf u ≠ X.idxOf v := fun u v hu hv hne heq =>
      hne (by rw [← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hu),
                  ← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hv)]; congr 1)
    have hidx_ne_Y : ∀ u v, u ∈ Y → v ∈ Y → u ≠ v → Y.idxOf u ≠ Y.idxOf v := fun u v hu hv hne heq =>
      hne (by rw [← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hu),
                  ← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hv)]; congr 1)
    -- `ia` lies strictly in `(ixL, ixR)` or `(X.length + iyR, X.length + iyL)`;
    -- `ib` lies strictly outside `[ixL, ixR]` and `[X.length + iyR, X.length + iyL]`!
    have ha_rng : (X.idxOf xL < (X ++ Y).idxOf a ∧ (X ++ Y).idxOf a < X.idxOf xR) ∨
        (X.length + Y.idxOf yR < (X ++ Y).idxOf a ∧ (X ++ Y).idxOf a < X.length + Y.idxOf yL) := by
      rcases ha with haX | haY
      · left
        have haX' : a ∈ X := hXQ_sub.subset haX
        rw [hidxX a haX']
        have hr := (hXQ_iff a haX').mp haX
        have hn1 := hidx_ne_X a xL haX' hxL ha1
        have hn2 := hidx_ne_X a xR haX' hxR ha2
        omega
      · right
        have haY' : a ∈ Y := hYQ_sub.subset haY
        rw [hidxY a haY']
        have hr := (hYQ_iff a haY').mp haY
        have hn3 := hidx_ne_Y a yL haY' hyL ha3
        have hn4 := hidx_ne_Y a yR haY' hyR ha4
        omega
    have hb_rng : ((X ++ Y).idxOf b < X.idxOf xL) ∨
        (X.idxOf xR < (X ++ Y).idxOf b ∧ (X ++ Y).idxOf b < X.length + Y.idxOf yR) ∨
        (X.length + Y.idxOf yL < (X ++ Y).idxOf b) := by
      rcases hb with hbX | hbY
      · rw [hidxX b hbX]
        have hnot := mt (hXQ_iff b hbX).mpr hb1
        have hblt := List.idxOf_lt_length_iff.mpr hbX
        omega
      · rw [hidxY b hbY]
        have hnot := mt (hYQ_iff b hbY).mpr hb2
        omega
    unfold Crosses CyclicBetween
    rw [hidxX xL hxL, hidxX xR hxR, hidxY yL hyL, hidxY yR hyR]
    rcases ha_rng with ⟨ha1', ha2'⟩ | ⟨ha1', ha2'⟩ <;> rcases hb_rng with hb' | ⟨hb1', hb2'⟩ | hb'
    · left; split_ifs <;> omega
    · right; split_ifs <;> omega
    · left; split_ifs <;> omega
    · left; split_ifs <;> omega
    · right; split_ifs <;> omega
    · left; split_ifs <;> omega
  -- Helper: NO walk in `S.graph` from `a ∈ (XQ ∪ YQ) \ ends(PL, PR)` to `b ∈ (X ∪ Y) \ (XQ ∪ YQ)`
  -- whose internal vertices lie inside `stripSubgraph S T X Y` and whose edges lie in `stripSubgraph S T X Y`
  -- can avoid `boundaryPathsVerts Q`!
  have hno_strip_cross : ∀ (a b : ℕ),
      (a ∈ XQ ∨ a ∈ YQ) → a ∉ boundaryPathsVerts Q →
      (b ∈ X ∨ b ∈ Y) → b ∉ XQ → b ∉ YQ →
      ∀ (P : Path),
        P.IsPathIn (stripSociety S T X Y).graph
          {z | z < (stripSociety S T X Y).graph.n} {e | e < (stripSociety S T X Y).graph.m} →
        P.first = a → P.last = b →
        (∀ z ∈ P.verts, z ∉ boundaryPathsVerts Q) → False := by
    intro a b ha ha_nb hb hb1 hb2 P hPp hPf hPl hP_nb
    have hdisj_AB : Disjoint {z | z ∈ XQ ∨ z ∈ YQ} {z | (z ∈ X ∨ z ∈ Y) ∧ z ∉ XQ ∧ z ∉ YQ} := by
      rw [Set.disjoint_left]; rintro z (hz | hz) ⟨_, h1, h2⟩ <;> contradiction
    obtain ⟨P', hP'p, hP'fA, hP'lB, hP'in, hP'sub⟩ :=
      trim_path_proper hPp hdisj_AB (hPf ▸ ha) (hPl ▸ ⟨hb, hb1, hb2⟩)
    have hP'_in_sites : ∀ z ∈ P'.inner, z ∉ (stripSociety S T X Y).sites := by
      intro z hz hzS
      simp only [stripSociety, List.mem_append] at hzS
      by_cases hzQ : z ∈ XQ ∨ z ∈ YQ
      · exact (hP'in z hz).1 hzQ
      · push Not at hzQ; exact (hP'in z hz).2 ⟨hzS, hzQ.1, hzQ.2⟩
    have hP'f_nb : P'.first ∉ boundaryPathsVerts Q := hP_nb _ (hP'sub _ (path_first_mem'' hP'p.1))
    have hP'f_ne : P'.first ≠ xL ∧ P'.first ≠ xR ∧ P'.first ≠ yL ∧ P'.first ≠ yR := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h; apply hP'f_nb; rw [hbdQ_iff]; left
        rcases hPL_ends with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h ▸ h1 ▸ path_first_mem'' (hQ.1.1 PL hPL_memQ).1.1
        · exact h ▸ h2 ▸ path_last_mem'' (hQ.1.1 PL hPL_memQ).1.1
      · intro h; apply hP'f_nb; rw [hbdQ_iff]; right
        rcases hPR_ends with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h ▸ h1 ▸ path_first_mem'' (hQ.1.1 PR hPR_memQ).1.1
        · exact h ▸ h2 ▸ path_last_mem'' (hQ.1.1 PR hPR_memQ).1.1
      · intro h; apply hP'f_nb; rw [hbdQ_iff]; left
        rcases hPL_ends with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h ▸ h2 ▸ path_last_mem'' (hQ.1.1 PL hPL_memQ).1.1
        · exact h ▸ h1 ▸ path_first_mem'' (hQ.1.1 PL hPL_memQ).1.1
      · intro h; apply hP'f_nb; rw [hbdQ_iff]; right
        rcases hPR_ends with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h ▸ h2 ▸ path_last_mem'' (hQ.1.1 PR hPR_memQ).1.1
        · exact h ▸ h1 ▸ path_first_mem'' (hQ.1.1 PR hPR_memQ).1.1
    have hP'_fl : P'.first ≠ P'.last := fun h =>
      Set.disjoint_left.mp hdisj_AB hP'fA (h ▸ hP'lB)
    have hP'f_XY : P'.first ∈ (stripSociety S T X Y).sites := by
      simp only [stripSociety, List.mem_append]
      rcases hP'fA with h | h <;> [exact Or.inl (hXQ_sub.subset h); exact Or.inr (hYQ_sub.subset h)]
    have hP'l_XY : P'.last ∈ (stripSociety S T X Y).sites := by
      simp only [stripSociety, List.mem_append]; exact hP'lB.1
    have hnoCross := (isFlatTransaction_iff_no_properCross hS hT).mp hFlat
    rcases hcross_LR P'.first P'.last hP'fA hP'f_ne.1 hP'f_ne.2.1 hP'f_ne.2.2.1 hP'f_ne.2.2.2
        hP'lB.1 hP'lB.2.1 hP'lB.2.2 with hcrL | hcrR
    · obtain ⟨PL', hPL'p, hPL'v, hPL'f, hPL'l, hPL'in⟩ :=
        lift_path_to_stripSociety (T := T) (X := X) (Y := Y) (hT.1.1 PL hPL_memT).1
          (fun e he => Or.inl ⟨PL, hPL_memT, he⟩)
      apply hnoCross
      refine ⟨P', PL', ⟨hP'p, hP'_in_sites⟩, ⟨hPL'p, fun z hz hzS => ?_⟩, ?_,
        hP'_fl, ?_, hP'f_XY, hP'l_XY, ?_, ?_, ?_⟩
      · have hzS' : z ∈ S.sites := by
          simp only [stripSociety, List.mem_append] at hzS
          rcases hzS with h | h <;> [exact isSegmentList_subset hT.2.2.1 _ h; exact isSegmentList_subset hT.2.2.2.1 _ h]
        exact (hT.1.1 PL hPL_memT).2 z (hPL'in ▸ hz) hzS'
      · intro z hzP hzPL
        exact hP_nb z (hP'sub z hzP) ((hbdQ_iff z).mpr (Or.inl (hPL'v ▸ hzPL)))
      · rw [hPL'f, hPL'l]
        rcases hPL_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact fun h => Set.disjoint_left.mp hT.2.2.2.2.1 (h1 ▸ hxL) (h ▸ h2 ▸ hyL)
        · exact fun h => Set.disjoint_left.mp hT.2.2.2.2.1 (h2 ▸ hxL) (h.symm ▸ h1 ▸ hyL)
      · rw [hPL'f]; simp only [stripSociety, List.mem_append]
        rcases hPL_ends with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact Or.inl (h1 ▸ hxL); exact Or.inr (h1 ▸ hyL)]
      · rw [hPL'l]; simp only [stripSociety, List.mem_append]
        rcases hPL_ends with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact Or.inr (h2 ▸ hyL); exact Or.inl (h2 ▸ hxL)]
      · rw [hPL'f, hPL'l]; simp only [stripSociety]
        rcases hPL_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rwa [h1, h2]
        · rw [h1, h2]; exact hcrL.symm_right
    · obtain ⟨PR', hPR'p, hPR'v, hPR'f, hPR'l, hPR'in⟩ :=
        lift_path_to_stripSociety (T := T) (X := X) (Y := Y) (hT.1.1 PR hPR_memT).1
          (fun e he => Or.inl ⟨PR, hPR_memT, he⟩)
      apply hnoCross
      refine ⟨P', PR', ⟨hP'p, hP'_in_sites⟩, ⟨hPR'p, fun z hz hzS => ?_⟩, ?_,
        hP'_fl, ?_, hP'f_XY, hP'l_XY, ?_, ?_, ?_⟩
      · have hzS' : z ∈ S.sites := by
          simp only [stripSociety, List.mem_append] at hzS
          rcases hzS with h | h <;> [exact isSegmentList_subset hT.2.2.1 _ h; exact isSegmentList_subset hT.2.2.2.1 _ h]
        exact (hT.1.1 PR hPR_memT).2 z (hPR'in ▸ hz) hzS'
      · intro z hzP hzPR
        exact hP_nb z (hP'sub z hzP) ((hbdQ_iff z).mpr (Or.inr (hPR'v ▸ hzPR)))
      · rw [hPR'f, hPR'l]
        rcases hPR_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact fun h => Set.disjoint_left.mp hT.2.2.2.2.1 (h1 ▸ hxR) (h ▸ h2 ▸ hyR)
        · exact fun h => Set.disjoint_left.mp hT.2.2.2.2.1 (h2 ▸ hxR) (h.symm ▸ h1 ▸ hyR)
      · rw [hPR'f]; simp only [stripSociety, List.mem_append]
        rcases hPR_ends with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact Or.inl (h1 ▸ hxR); exact Or.inr (h1 ▸ hyR)]
      · rw [hPR'l]; simp only [stripSociety, List.mem_append]
        rcases hPR_ends with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact Or.inr (h2 ▸ hyR); exact Or.inl (h2 ▸ hxR)]
      · rw [hPR'f, hPR'l]; simp only [stripSociety]
        rcases hPR_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rwa [h1, h2]
        · rw [h1, h2]; exact hcrR.symm_right
  -- Step 1: No walk in `S.graph` starting at `a ∈ (XQ ∪ YQ) \ boundaryPathsVerts Q` and avoiding
  -- `boundaryPathsVerts Q` can reach EITHER `boundaryPathsVerts T` OR `S.sites \ (XQ ∪ YQ)`!
  have hno_escape_walk : ∀ (a u : ℕ) (w : S.graph.adj.Walk a u),
      (a ∈ XQ ∨ a ∈ YQ) → a ∉ boundaryPathsVerts Q →
      (∀ z ∈ w.support, z ∉ boundaryPathsVerts Q) →
      (u ∉ boundaryPathsVerts T) ∧ (u ∈ S.sites → u ∈ XQ ∨ u ∈ YQ) ∧
      (∀ z ∈ w.support, z ∈ (stripSubgraph S T X Y).verts \ boundaryPathsVerts T) := by
    intro a u w ha ha_nb havQ
    have ha_in_S1 : a ∈ (stripSubgraph S T X Y).verts := by
      left; right
      rcases ha with h | h <;> [exact Or.inl (hXQ_sub.subset h); exact Or.inr (hYQ_sub.subset h)]
    have ha_lt : a < S.graph.n := (stripSubgraph_isSubgraphOf hS hT).1 a ha_in_S1
    -- First show no vertex of `w.support` lies in `boundaryPathsVerts T`!
    have hno_bdT : ∀ z ∈ w.support, z ∉ boundaryPathsVerts T := by
      by_contra hex
      push Not at hex
      -- Build the walk `w1` (step-by-step in `stripSubgraph S T X Y`) and append `P_old` from `z'` to `b_end'`!
      -- Walk `w_pref` avoids `boundaryPathsVerts T` before `z`, so every step of `w_pref` is an edge of `stripSubgraph S T X Y`!
      have hwalk_edges : ∀ {x y : ℕ} (q : S.graph.adj.Walk x y),
          x ∈ (stripSubgraph S T X Y).verts →
          (∀ v ∈ q.support.dropLast, v ∉ boundaryPathsVerts T) →
          (∀ v ∈ q.support, v ∈ (stripSubgraph S T X Y).verts) ∧
          ∃ P' : Path, P'.IsPathIn (stripSociety S T X Y).graph
            {v | v < (stripSociety S T X Y).graph.n} {e | e < (stripSociety S T X Y).graph.m} ∧
            P'.first = x ∧ P'.last = y ∧ ∀ v ∈ P'.verts, v ∈ q.support := by
        intro x y q
        induction q with
        | @nil u =>
          intro hx _
          have hxlt : u < S.graph.n := (stripSubgraph_isSubgraphOf hS hT).1 u hx
          refine ⟨fun v hv => by simp at hv; exact hv ▸ hx,
            ⟨[u], []⟩, ⟨by simp, by simp, rfl, fun v hv => by simp at hv; exact hv ▸ hxlt, fun i => absurd i.2 (by simp)⟩,
            rfl, rfl, fun v hv => by simp at hv; subst hv; exact SimpleGraph.Walk.start_mem_support _⟩
        | @cons a₁ a₂ a₃ hadj rest ih =>
          intro ha₁ hdrop
          have ha₁_notT : a₁ ∉ boundaryPathsVerts T := by
            apply hdrop a₁
            rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil rest)]
            exact List.mem_cons_self
          have hadj' := hadj
          rcases hadj' with ⟨hne, e, he, hjoin⟩
          rcases List.mem_iff_getElem.mp he with ⟨j, hj, hgj⟩
          have hjoin' : Joins (S.graph.edge ⟨j, hj⟩) a₁ a₂ := by
            change Joins (S.graph.edges[j]'hj) a₁ a₂; rwa [hgj]
          have ha₂_S1 : a₂ ∈ (stripSubgraph S T X Y).verts := hIso ⟨j, hj⟩ a₁ a₂ hjoin' ⟨ha₁, ha₁_notT⟩
          have hj_S1 : j ∈ (stripSubgraph S T X Y).edges :=
            edge_mem_stripSubgraph_of_isolated hS hT hIso hjoin' ⟨ha₁, ha₁_notT⟩
          have hdrop_rest : ∀ v ∈ rest.support.dropLast, v ∉ boundaryPathsVerts T := fun v hv => by
            apply hdrop v
            rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil rest)]
            exact List.mem_cons_of_mem a₁ hv
          obtain ⟨hrest_V, P_rest, hPr_p, hPr_f, hPr_l, hPr_sub⟩ := ih ha₂_S1 hdrop_rest
          refine ⟨fun v hv => by
              rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
              rcases hv with rfl | hv' <;> [exact ha₁; exact hrest_V v hv'], ?_⟩
          -- Prepend edge `(a₁, a₂)` to `P_rest` (or trim if `a₁ ∈ P_rest.verts`)!
          by_cases ha₁_in : a₁ ∈ P_rest.verts
          · rcases List.mem_iff_getElem.mp ha₁_in with ⟨t, ht, hgt⟩
            have hlen := hPr_p.2.2.1
            let Ps : Path :=
              ⟨List.ofFn fun i : Fin (P_rest.verts.length - t) => P_rest.verts[t + i.1]'(by omega),
               List.ofFn fun i : Fin (P_rest.verts.length - 1 - t) => P_rest.edges[t + i.1]'(by omega)⟩
            have hne_s : Ps.verts ≠ [] := List.ne_nil_of_length_pos (by simp [Ps]; omega)
            refine ⟨Ps, ⟨hne_s, ?_, by simp [Ps]; omega, ?_, ?_⟩, ?_, ?_, ?_⟩
            · rw [show Ps.verts = _ from rfl, List.nodup_ofFn]
              intro r₁ r₂ heq; exact Fin.ext (by have := (hPr_p.2.1.getElem_inj_iff).mp heq; omega)
            · intro v hv; simp only [Ps, List.mem_ofFn] at hv; rcases hv with ⟨i, rfl⟩
              exact hPr_p.2.2.2.1 _ (List.getElem_mem _)
            · intro ⟨i, hi⟩
              have hi' : i < P_rest.verts.length - 1 - t := by simpa [Ps] using hi
              obtain ⟨hm', _, hjo⟩ := hPr_p.2.2.2.2 ⟨t + i, by omega⟩
              have hed : Ps.edges[i]'hi = P_rest.edges[t + i]'(by omega) := by simp [Ps]
              refine ⟨hed ▸ hm', hed ▸ hm', ?_⟩
              have hge : (stripSociety S T X Y).graph.edge ⟨Ps.edges[i]'hi, hed ▸ hm'⟩ =
                  (stripSociety S T X Y).graph.edge ⟨P_rest.edges[t + i]'(by omega), hm'⟩ := by
                congr 1; exact Fin.ext hed
              change Joins ((stripSociety S T X Y).graph.edge ⟨Ps.edges[i]'hi, hed ▸ hm'⟩)
                (Ps.verts.getD i 0) (Ps.verts.getD (i + 1) 0)
              rw [hge]
              rw [List.getD_eq_getElem _ _ (by simp [Ps]; omega : i < Ps.verts.length),
                  List.getD_eq_getElem _ _ (by simp [Ps]; omega : i + 1 < Ps.verts.length)]
              rw [List.getD_eq_getElem _ _ (by omega : t + i < P_rest.verts.length),
                  List.getD_eq_getElem _ _ (by omega : t + i + 1 < P_rest.verts.length)] at hjo
              simp only [Ps, List.getElem_ofFn]
              convert hjo using 2
            · rw [← path_verts_zero'' hne_s]; simpa [Ps] using hgt
            · rw [← path_verts_last'' hne_s, ← hPr_l, ← path_verts_last'' hPr_p.1]
              simp only [Ps, List.length_ofFn, List.getElem_ofFn]; congr 1; omega
            · intro v hv; simp only [Ps, List.mem_ofFn] at hv; rcases hv with ⟨i, rfl⟩
              exact List.mem_cons_of_mem a₁ (hPr_sub _ (List.getElem_mem _))
          · obtain ⟨j', hj'⟩ := exists_edge_stripSociety (j := ⟨j, hj⟩) hj_S1
            let Ps : Path := ⟨a₁ :: P_rest.verts, j'.1 :: P_rest.edges⟩
            refine ⟨Ps, ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨ha₁_in, hPr_p.2.1⟩,
              by simp [Ps, hPr_p.2.2.1], ?_, ?_⟩, rfl, ?_, ?_⟩
            · intro v hv
              simp only [Ps, List.mem_cons] at hv
              rcases hv with rfl | hv'
              · exact (stripSubgraph_isSubgraphOf hS hT).1 v ha₁
              · exact hPr_p.2.2.2.1 v hv'
            · intro ⟨i, hi⟩
              cases i with
              | zero =>
                refine ⟨j'.2, j'.2, ?_⟩
                change Joins ((stripSociety S T X Y).graph.edge j')
                  ((a₁ :: P_rest.verts).getD 0 0) ((a₁ :: P_rest.verts).getD 1 0)
                rw [hj', List.getD_eq_getElem _ _ (by simp : 0 < (a₁ :: P_rest.verts).length),
                    List.getD_eq_getElem _ _ (by have := List.length_pos_of_ne_nil hPr_p.1; simp; omega : 1 < (a₁ :: P_rest.verts).length)]
                simp only [List.getElem_cons_zero, List.getElem_cons_succ, path_verts_zero'' hPr_p.1, hPr_f]
                exact hjoin'
              | succ i' =>
                have hi' : i' < P_rest.edges.length := by simpa [Ps] using hi
                obtain ⟨hm', _, hjo⟩ := hPr_p.2.2.2.2 ⟨i', hi'⟩
                refine ⟨hm', hm', ?_⟩
                simp only [Ps]
                have hlen := hPr_p.2.2.1
                rw [List.getD_eq_getElem _ _ (by simp; omega : i' + 1 < (a₁ :: P_rest.verts).length),
                    List.getD_eq_getElem _ _ (by simp; omega : i' + 1 + 1 < (a₁ :: P_rest.verts).length)]
                rw [List.getD_eq_getElem _ _ (by omega : i' < P_rest.verts.length),
                    List.getD_eq_getElem _ _ (by omega : i' + 1 < P_rest.verts.length)] at hjo
                exact hjo
            · unfold Path.last
              cases hp : P_rest.verts with
              | nil => exact (hPr_p.1 hp).elim
              | cons b bs => simp [Ps, ← hPr_l, Path.last, hp]
            · intro v hv
              simp only [Ps, List.mem_cons] at hv
              rcases hv with rfl | hv'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem a₁ (hPr_sub v hv')
      -- Take a prefix of `w` up to the FIRST hit `z` in `boundaryPathsVerts T`!
      have hfirst_walk : ∃ (z' : ℕ) (w1 : S.graph.adj.Walk a z'),
          z' ∈ boundaryPathsVerts T ∧ (∀ v ∈ w1.support, v ∈ w.support) ∧
          (∀ v ∈ w1.support.dropLast, v ∉ boundaryPathsVerts T) := by
        -- Induction on `w`:
        have haux : ∀ {x y : ℕ} (q : S.graph.adj.Walk x y),
            (∃ v ∈ q.support, v ∈ boundaryPathsVerts T) →
            ∃ (z' : ℕ) (w1 : S.graph.adj.Walk x z'),
              z' ∈ boundaryPathsVerts T ∧ (∀ v ∈ w1.support, v ∈ q.support) ∧
              (∀ v ∈ w1.support.dropLast, v ∉ boundaryPathsVerts T) := by
          intro x y q
          induction q with
          | @nil u =>
            rintro ⟨v, hv, hvT⟩
            simp at hv; subst hv
            exact ⟨v, .nil, hvT, fun _ h => h, by simp⟩
          | @cons a₁ a₂ a₃ hadj rest ih =>
            intro hex'
            by_cases ha₁T : a₁ ∈ boundaryPathsVerts T
            · exact ⟨a₁, .nil, ha₁T, fun v hv => by simp at hv; subst hv; exact List.mem_cons_self, by simp⟩
            · have hex_rest : ∃ v ∈ rest.support, v ∈ boundaryPathsVerts T := by
                rcases hex' with ⟨v, hv, hvT⟩
                rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
                rcases hv with rfl | hv'
                · exact (ha₁T hvT).elim
                · exact ⟨v, hv', hvT⟩
              obtain ⟨z', w1, hz'T, hw1_sub, hw1_drop⟩ := ih hex_rest
              refine ⟨z', .cons hadj w1, hz'T, fun v hv => ?_, fun v hv => ?_⟩
              · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv ⊢
                rcases hv with rfl | hv'
                · exact Or.inl rfl
                · exact Or.inr (hw1_sub v hv')
              · rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil w1),
                    List.mem_cons] at hv
                rcases hv with rfl | hv'
                · exact ha₁T
                · exact hw1_drop v hv'
        exact haux w hex
      obtain ⟨z', w1, hz'T, hw1_sub, hw1_drop⟩ := hfirst_walk
      obtain ⟨_, P1, hP1p, hP1f, hP1l, hP1_sub⟩ := hwalk_edges w1 ha_in_S1 hw1_drop
      -- Now find the old boundary path `P_old'` containing `z'` and follow it to `b_end' ∈ (X ∪ Y) \ (XQ ∪ YQ)`!
      have hPold'_ex : ∃ (b_end' : ℕ) (P2 : Path),
          P2.IsPathIn (stripSociety S T X Y).graph
            {v | v < (stripSociety S T X Y).graph.n} {e | e < (stripSociety S T X Y).graph.m} ∧
          P2.first = z' ∧ P2.last = b_end' ∧
          (b_end' ∈ X ∨ b_end' ∈ Y) ∧ b_end' ∉ XQ ∧ b_end' ∉ YQ ∧
          (∀ v ∈ P2.verts, v ∉ boundaryPathsVerts Q) := by
        -- Repeat the `P_old` extraction for `z'`:
        have hTne : T.paths ≠ [] := List.ne_nil_of_length_pos hT.2.1
        have hhdT : T.paths.head? = some (T.paths[0]'hT.2.1) := by
          rw [List.head?_eq_some_head hTne, List.head_eq_getElem_zero]
        have hglT : T.paths.getLast? = some (T.paths[T.paths.length - 1]'(by have := hT.2.1; omega)) := by
          rw [List.getLast?_eq_getLast_of_ne_nil hTne, List.getLast_eq_getElem]
        have hbuild_P2 : ∀ (P_old : Path) (hPold_T : P_old ∈ T.paths) (hz'P : z' ∈ P_old.verts)
            (hPold_nb : ∀ x ∈ P_old.verts, x ∉ boundaryPathsVerts Q)
            (b_end' : ℕ) (hb_P : b_end' ∈ P_old.verts) (hb_XY : b_end' ∈ X ∨ b_end' ∈ Y)
            (hb_nXQ : b_end' ∉ XQ) (hb_nYQ : b_end' ∉ YQ),
            ∃ (P2 : Path),
              P2.IsPathIn (stripSociety S T X Y).graph
                {v | v < (stripSociety S T X Y).graph.n} {e | e < (stripSociety S T X Y).graph.m} ∧
              P2.first = z' ∧ P2.last = b_end' ∧
              (∀ v ∈ P2.verts, v ∉ boundaryPathsVerts Q) := by
          intro P_old hPold_T hz'P hPold_nb b_end' hb_P _ _ _
          obtain ⟨P_lifted, hPlp, hPlv, _, _, _⟩ :=
            lift_path_to_stripSociety (T := T) (X := X) (Y := Y) (hT.1.1 P_old hPold_T).1
              (fun e he => Or.inl ⟨P_old, hPold_T, he⟩)
          obtain ⟨w_old, hw_old⟩ := path_walk_between' hPlp (hPlv.symm ▸ hz'P) (hPlv.symm ▸ hb_P)
          -- Convert `w_old.toPath` to a `Path` in `(stripSociety S T X Y).graph`!
          let wp := w_old.toPath
          have hstep_wp : ∀ i : Fin (wp.1.support.length - 1),
              ∃ j' : Fin (stripSociety S T X Y).graph.m,
                Joins ((stripSociety S T X Y).graph.edge j')
                  (wp.1.support[i.1]'(by omega)) (wp.1.support[i.1 + 1]'(by omega)) := by
            intro ⟨i, hi⟩
            have hadj := walk_adj_getElem_succ wp.1 i (by omega)
            rcases hadj with ⟨_, e, he, hj⟩
            rcases List.mem_iff_getElem.mp he with ⟨j', hj', hgj'⟩
            exact ⟨⟨j', hj'⟩, by change Joins ((stripSociety S T X Y).graph.edges[j']'hj') _ _; rwa [hgj']⟩
          let P2 : Path := ⟨wp.1.support, List.ofFn fun i : Fin (wp.1.support.length - 1) => (hstep_wp i).choose.1⟩
          have hne2 : wp.1.support ≠ [] := SimpleGraph.Walk.support_ne_nil wp.1
          have hpos2 : 0 < wp.1.support.length := List.length_pos_of_ne_nil hne2
          refine ⟨P2, ⟨hne2, wp.2.support_nodup, by simp [P2], ?_, ?_⟩, ?_, ?_, ?_⟩
          · intro v hv
            exact hPlp.2.2.2.1 v (hw_old v (w_old.support_toPath_subset_support hv))
          · intro ⟨i, hi⟩
            have hi' : i < wp.1.support.length - 1 := by simpa [P2] using hi
            have hget : P2.edges[i]'hi = (hstep_wp ⟨i, hi'⟩).choose.1 := by simp [P2]
            have hlt := (hstep_wp ⟨i, hi'⟩).choose.2
            refine ⟨hget ▸ hlt, hget ▸ hlt, ?_⟩
            have hge : (stripSociety S T X Y).graph.edge ⟨P2.edges[i]'hi, hget ▸ hlt⟩ =
                (stripSociety S T X Y).graph.edge (hstep_wp ⟨i, hi'⟩).choose := by congr 1; exact Fin.ext hget
            change Joins ((stripSociety S T X Y).graph.edge ⟨P2.edges[i]'hi, hget ▸ hlt⟩)
              (P2.verts.getD i 0) (P2.verts.getD (i + 1) 0)
            rw [hge, List.getD_eq_getElem _ _ (by dsimp only [P2]; omega : i < P2.verts.length),
                List.getD_eq_getElem _ _ (by dsimp only [P2]; omega : i + 1 < P2.verts.length)]
            exact (hstep_wp ⟨i, hi'⟩).choose_spec
          · rw [← path_verts_zero'' hne2]; exact walk_getElem_support_zero wp.1
          · rw [← path_verts_last'' hne2]
            have : wp.1.support[wp.1.support.length - 1]'(by omega) = wp.1.support.getLast hne2 :=
              (List.getLast_eq_getElem hne2).symm
            change wp.1.support[wp.1.support.length - 1]'(by omega) = _
            rw [this]
            exact wp.1.getLast_support
          · intro v hv
            exact hPold_nb v (hPlv ▸ hw_old v (w_old.support_toPath_subset_support hv))
        have hPL_eqT : PL = T.paths[idx ⟨0, by omega⟩] := hidx_eq ⟨0, by omega⟩
        have hPR_eqT : PR = T.paths[idx ⟨Q.paths.length - 1, by omega⟩] := hidx_eq ⟨Q.paths.length - 1, by omega⟩
        rcases hz'T with ⟨P_old, hPold_h, hz'P⟩ | ⟨P_old, hPold_l, hz'P⟩
        · rw [hhdT] at hPold_h; injection hPold_h with hPeq; subst hPeq
          have hz'_w : z' ∈ w.support := hw1_sub z' w1.end_mem_support
          have hne0 : (⟨0, hT.2.1⟩ : Fin T.paths.length) ≠ idx ⟨0, by omega⟩ := fun heq => by
            have hpl : PL = T.paths[0]'hT.2.1 := hPL_eqT.trans (congrArg (fun k : Fin T.paths.length => T.paths[k]) heq.symm)
            exact havQ z' hz'_w ((hbdQ_iff z').mpr (Or.inl (hpl.symm ▸ hz'P)))
          have hlt0 : (⟨0, hT.2.1⟩ : Fin T.paths.length) < idx ⟨0, by omega⟩ := lt_of_le_of_ne (Nat.zero_le _) hne0
          have hltL : (⟨0, hT.2.1⟩ : Fin T.paths.length) < idx ⟨Q.paths.length - 1, by omega⟩ :=
            lt_trans hlt0 (hidx_mono (show (⟨0, by omega⟩ : Fin Q.paths.length) < ⟨Q.paths.length - 1, by omega⟩ by
              show 0 < Q.paths.length - 1; omega))
          have hnb : ∀ x ∈ (T.paths[0]'hT.2.1).verts, x ∉ boundaryPathsVerts Q := fun x hx hbd => by
            rw [hbdQ_iff] at hbd; rcases hbd with h | h
            · rw [hPL_eqT] at h; exact hT.1.2.1 ⟨0, hT.2.1⟩ (idx ⟨0, by omega⟩) (ne_of_lt hlt0) x hx h
            · rw [hPR_eqT] at h
              exact hT.1.2.1 ⟨0, hT.2.1⟩ (idx ⟨Q.paths.length - 1, by omega⟩) (ne_of_lt hltL) x hx h
          rcases hT.2.2.2.2.2.2 with ⟨xs, ys, hxs, hys, hends, hsubX, hsubY⟩
          have h0_memX : xs[0]'(by omega) ∈ X := hsubX.subset (List.getElem_mem _)
          have h0_in_P : xs[0]'(by omega) ∈ (T.paths[0]'hT.2.1).verts := by
            rcases hends ⟨0, hT.2.1⟩ with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact h1 ▸ path_first_mem'' (hT.1.1 _ (List.getElem_mem _)).1.1
            · exact h2 ▸ path_last_mem'' (hT.1.1 _ (List.getElem_mem _)).1.1
          have h0_lt_xL : X.idxOf (xs[0]'(by omega)) < X.idxOf xL := by
            have hidxL : xs[(idx ⟨0, by omega⟩).1]'(by omega) = xL := by
              rcases hends (idx ⟨0, by omega⟩) with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [← hidx_eq ⟨0, by omega⟩] at h1 h2
                rcases hPL_ends with ⟨p1, _⟩ | ⟨p1, _⟩
                · exact h1.symm.trans p1
                · exfalso; exact Set.disjoint_left.mp hT.2.2.2.2.1 (hsubX.subset (List.getElem_mem _)) ((h1.symm.trans p1) ▸ hyL)
              · rw [← hidx_eq ⟨0, by omega⟩] at h1 h2
                rcases hPL_ends with ⟨_, p2⟩ | ⟨_, p2⟩
                · exfalso; exact Set.disjoint_left.mp hT.2.2.2.2.1 (hsubX.subset (List.getElem_mem _)) ((h2.symm.trans p2) ▸ hyL)
                · exact h2.symm.trans p2
            rw [← hidxL]; exact sublist_idxOf_strictMono' hsubX hX_nd 0 (idx ⟨0, by omega⟩).1 (by omega) (by omega) hlt0
          have h0_nXQ : xs[0]'(by omega) ∉ XQ := fun h => by have := ((hXQ_iff _ h0_memX).mp h).1; omega
          have h0_nYQ : xs[0]'(by omega) ∉ YQ := fun h => Set.disjoint_left.mp hT.2.2.2.2.1 h0_memX (hYQ_sub.subset h)
          obtain ⟨P2, hP2p, hP2f, hP2l, hP2nb⟩ := hbuild_P2 _ (List.getElem_mem _) hz'P hnb _ h0_in_P (Or.inl h0_memX) h0_nXQ h0_nYQ
          exact ⟨xs[0]'(by omega), P2, hP2p, hP2f, hP2l, Or.inl h0_memX, h0_nXQ, h0_nYQ, hP2nb⟩
        · rw [hglT] at hPold_l; injection hPold_l with hPeq; subst hPeq
          let lastT : Fin T.paths.length := ⟨T.paths.length - 1, by have := hT.2.1; omega⟩
          have hz'_w : z' ∈ w.support := hw1_sub z' w1.end_mem_support
          have hneL : idx ⟨Q.paths.length - 1, by omega⟩ ≠ lastT := fun heq => by
            have hpr : PR = T.paths[lastT.1]'lastT.2 := hPR_eqT.trans (congrArg (fun k : Fin T.paths.length => T.paths[k]) heq)
            exact havQ z' hz'_w ((hbdQ_iff z').mpr (Or.inr (hpr.symm ▸ hz'P)))
          have hltR : idx ⟨Q.paths.length - 1, by omega⟩ < lastT :=
            lt_of_le_of_ne (by show (idx _).1 ≤ T.paths.length - 1; omega) hneL
          have hlt0 : idx ⟨0, by omega⟩ < lastT :=
            lt_trans (hidx_mono (show (⟨0, by omega⟩ : Fin Q.paths.length) < ⟨Q.paths.length - 1, by omega⟩ by
              show 0 < Q.paths.length - 1; omega)) hltR
          have hnb : ∀ x ∈ (T.paths[lastT.1]'lastT.2).verts, x ∉ boundaryPathsVerts Q := fun x hx hbd => by
            rw [hbdQ_iff] at hbd; rcases hbd with h | h
            · rw [hPL_eqT] at h; exact hT.1.2.1 lastT (idx ⟨0, by omega⟩) (ne_of_gt hlt0) x hx h
            · rw [hPR_eqT] at h
              exact hT.1.2.1 lastT (idx ⟨Q.paths.length - 1, by omega⟩) (ne_of_gt hltR) x hx h
          rcases hT.2.2.2.2.2.2 with ⟨xs, ys, hxs, hys, hends, hsubX, hsubY⟩
          have hl_memX : xs[lastT.1]'(by omega) ∈ X := hsubX.subset (List.getElem_mem _)
          have hl_in_P : xs[lastT.1]'(by omega) ∈ (T.paths[lastT.1]'lastT.2).verts := by
            rcases hends lastT with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact h1 ▸ path_first_mem'' (hT.1.1 _ (List.getElem_mem _)).1.1
            · exact h2 ▸ path_last_mem'' (hT.1.1 _ (List.getElem_mem _)).1.1
          have hxR_lt_l : X.idxOf xR < X.idxOf (xs[lastT.1]'(by omega)) := by
            have hidxR : xs[(idx ⟨Q.paths.length - 1, by omega⟩).1]'(by omega) = xR := by
              rcases hends (idx ⟨Q.paths.length - 1, by omega⟩) with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [← hidx_eq ⟨Q.paths.length - 1, by omega⟩] at h1 h2
                rcases hPR_ends with ⟨p1, _⟩ | ⟨p1, _⟩
                · exact h1.symm.trans p1
                · exfalso; exact Set.disjoint_left.mp hT.2.2.2.2.1 (hsubX.subset (List.getElem_mem _)) ((h1.symm.trans p1) ▸ hyR)
              · rw [← hidx_eq ⟨Q.paths.length - 1, by omega⟩] at h1 h2
                rcases hPR_ends with ⟨_, p2⟩ | ⟨_, p2⟩
                · exfalso; exact Set.disjoint_left.mp hT.2.2.2.2.1 (hsubX.subset (List.getElem_mem _)) ((h2.symm.trans p2) ▸ hyR)
                · exact h2.symm.trans p2
            rw [← hidxR]
            exact sublist_idxOf_strictMono' hsubX hX_nd (idx ⟨Q.paths.length - 1, by omega⟩).1 lastT.1
              (by omega) (by omega) hltR
          have hl_nXQ : xs[lastT.1]'(by omega) ∉ XQ := fun h => by have := ((hXQ_iff _ hl_memX).mp h).2; omega
          have hl_nYQ : xs[lastT.1]'(by omega) ∉ YQ := fun h => Set.disjoint_left.mp hT.2.2.2.2.1 hl_memX (hYQ_sub.subset h)
          obtain ⟨P2, hP2p, hP2f, hP2l, hP2nb⟩ := hbuild_P2 _ (List.getElem_mem _) hz'P hnb _ hl_in_P (Or.inl hl_memX) hl_nXQ hl_nYQ
          exact ⟨xs[lastT.1]'(by omega), P2, hP2p, hP2f, hP2l, Or.inl hl_memX, hl_nXQ, hl_nYQ, hP2nb⟩
      obtain ⟨b_end', P2, hP2p, hP2f, hP2l, hb'_XY, hb'_nXQ, hb'_nYQ, hP2nb⟩ := hPold'_ex
      -- Combine walks of `P1` and `P2` in `(stripSociety S T X Y).graph` and take `.toPath`!
      obtain ⟨wP1, hwP1⟩ := path_walk_between' hP1p (hP1f ▸ path_first_mem'' hP1p.1) (hP1l ▸ path_last_mem'' hP1p.1)
      obtain ⟨wP2, hwP2⟩ := path_walk_between' hP2p (hP2f ▸ path_first_mem'' hP2p.1) (hP2l ▸ path_last_mem'' hP2p.1)
      let wComb := (wP1.append wP2).toPath
      have hstep_c : ∀ i : Fin (wComb.1.support.length - 1),
          ∃ j' : Fin (stripSociety S T X Y).graph.m,
            Joins ((stripSociety S T X Y).graph.edge j')
              (wComb.1.support[i.1]'(by omega)) (wComb.1.support[i.1 + 1]'(by omega)) := by
        intro ⟨i, hi⟩
        have hadj := walk_adj_getElem_succ wComb.1 i (by omega)
        rcases hadj with ⟨_, e, he, hj⟩
        rcases List.mem_iff_getElem.mp he with ⟨j', hj', hgj'⟩
        exact ⟨⟨j', hj'⟩, by change Joins ((stripSociety S T X Y).graph.edges[j']'hj') _ _; rwa [hgj']⟩
      let Pcomb : Path := ⟨wComb.1.support, List.ofFn fun i : Fin (wComb.1.support.length - 1) => (hstep_c i).choose.1⟩
      have hne_c : wComb.1.support ≠ [] := SimpleGraph.Walk.support_ne_nil wComb.1
      have hPc_p : Pcomb.IsPathIn (stripSociety S T X Y).graph
          {v | v < (stripSociety S T X Y).graph.n} {e | e < (stripSociety S T X Y).graph.m} := by
        refine ⟨hne_c, wComb.2.support_nodup, by simp [Pcomb], ?_, ?_⟩
        · intro v hv
          rcases mem_support_append' ((wP1.append wP2).support_toPath_subset_support hv) with h1 | h2
          · exact hP1p.2.2.2.1 v (hwP1 v h1)
          · exact hP2p.2.2.2.1 v (hwP2 v h2)
        · intro ⟨i, hi⟩
          have hi' : i < wComb.1.support.length - 1 := by simpa [Pcomb] using hi
          have hget : Pcomb.edges[i]'hi = (hstep_c ⟨i, hi'⟩).choose.1 := by simp [Pcomb]
          have hlt := (hstep_c ⟨i, hi'⟩).choose.2
          refine ⟨hget ▸ hlt, hget ▸ hlt, ?_⟩
          have hge : (stripSociety S T X Y).graph.edge ⟨Pcomb.edges[i]'hi, hget ▸ hlt⟩ =
              (stripSociety S T X Y).graph.edge (hstep_c ⟨i, hi'⟩).choose := by congr 1; exact Fin.ext hget
          change Joins ((stripSociety S T X Y).graph.edge ⟨Pcomb.edges[i]'hi, hget ▸ hlt⟩)
            (Pcomb.verts.getD i 0) (Pcomb.verts.getD (i + 1) 0)
          rw [hge, List.getD_eq_getElem _ _ (by dsimp only [Pcomb]; omega : i < Pcomb.verts.length),
              List.getD_eq_getElem _ _ (by dsimp only [Pcomb]; omega : i + 1 < Pcomb.verts.length)]
          exact (hstep_c ⟨i, hi'⟩).choose_spec
      have hPc_f : Pcomb.first = a := by rw [← path_verts_zero'' hne_c]; exact walk_getElem_support_zero wComb.1
      have hPc_l : Pcomb.last = b_end' := by
        rw [← path_verts_last'' hne_c]
        have : wComb.1.support[wComb.1.support.length - 1]'(by have := List.length_pos_of_ne_nil hne_c; omega) =
            wComb.1.support.getLast hne_c := (List.getLast_eq_getElem hne_c).symm
        change wComb.1.support[wComb.1.support.length - 1]'(by have := List.length_pos_of_ne_nil hne_c; omega) = _
        rw [this]
        exact wComb.1.getLast_support
      exact hno_strip_cross a b_end' ha ha_nb hb'_XY hb'_nXQ hb'_nYQ Pcomb hPc_p hPc_f hPc_l fun z hz => by
        rcases mem_support_append' ((wP1.append wP2).support_toPath_subset_support hz) with h1 | h2
        · exact havQ z (hw1_sub z (hP1_sub z (hwP1 z h1)))
        · exact hP2nb z (hwP2 z h2)
    -- Since `w` avoids `boundaryPathsVerts T` completely, every vertex of `w` stays in `stripSubgraph S T X Y \ boundaryPathsVerts T`!
    have hstay : ∀ z ∈ w.support, z ∈ (stripSubgraph S T X Y).verts \ boundaryPathsVerts T := by
      have haux : ∀ {x y : ℕ} (q : S.graph.adj.Walk x y),
          x ∈ (stripSubgraph S T X Y).verts →
          (∀ v ∈ q.support, v ∉ boundaryPathsVerts T) →
          ∀ v ∈ q.support, v ∈ (stripSubgraph S T X Y).verts \ boundaryPathsVerts T := by
        intro x y q
        induction q with
        | nil => intro hx hnot v hv; have := hnot v hv; simp at hv; subst hv; exact ⟨hx, this⟩
        | @cons a₁ a₂ a₃ hadj rest ih =>
          intro ha₁ hnot v hv
          have ha₁_not := hnot a₁ (SimpleGraph.Walk.start_mem_support _)
          have hadj' := hadj
          rcases hadj' with ⟨_, e, he, hjoin⟩
          rcases List.mem_iff_getElem.mp he with ⟨j, hj, hgj⟩
          have ha₂ : a₂ ∈ (stripSubgraph S T X Y).verts :=
            hIso ⟨j, hj⟩ a₁ a₂ (by change Joins (S.graph.edges[j]'hj) _ _; rwa [hgj]) ⟨ha₁, ha₁_not⟩
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
          rcases hv with rfl | hv'
          · exact ⟨ha₁, ha₁_not⟩
          · exact ih ha₂ (fun q hq => hnot q (List.mem_cons_of_mem a₁ hq)) v hv'
      exact haux w ha_in_S1 hno_bdT
    refine ⟨hno_bdT u w.end_mem_support, fun huS => ?_, hstay⟩
    by_contra hu_nQ
    push Not at hu_nQ
    have hu_XY : u ∈ X ∨ u ∈ Y := stripSubgraph_sites_subset hT (hstay u w.end_mem_support).1 huS
    obtain ⟨P, hPp, hPf, hPl, hPsub⟩ := walk_to_stripPath hS ha_lt w fun x y hadj hx hy => by
      rcases hadj with ⟨_, e, he, hjoin⟩
      rcases List.mem_iff_getElem.mp he with ⟨j, hj, hgj⟩
      have hjoin' : Joins (S.graph.edge ⟨j, hj⟩) x y := by change Joins (S.graph.edges[j]'hj) _ _; rwa [hgj]
      exact ⟨⟨j, hj⟩, hjoin', edge_mem_stripSubgraph_of_isolated hS hT hIso hjoin' (hstay x hx)⟩
    exact hno_strip_cross a u ha ha_nb hu_XY hu_nQ.1 hu_nQ.2 P hPp hPf hPl fun z hz => havQ z (hPsub z hz)
  -- Helper: every `v ∈ stripInnerCore Q XQ YQ` has a walk avoiding `boundaryPathsVerts Q` to some `a ∈ (XQ ∪ YQ) \ boundaryPathsVerts Q`!
  have hcore_to_bank : ∀ v ∈ stripInnerCore Q XQ YQ,
      ∃ a : ℕ, (a ∈ XQ ∨ a ∈ YQ) ∧ a ∉ boundaryPathsVerts Q ∧
        ∃ w : S.graph.adj.Walk a v, ∀ z ∈ w.support, z ∉ boundaryPathsVerts Q := by
    intro v ⟨hvH', hv_nb⟩
    rcases hvH' with ⟨P, hPm, hvP⟩ | hvXY
    · have hP_nb : ∀ z ∈ P.verts, z ∉ boundaryPathsVerts Q := by
        intro z hzP hbd
        rcases List.mem_iff_getElem.mp hPm with ⟨i, hi, rfl⟩
        rw [hbdQ_iff] at hbd
        rcases hbd with h | h
        · have : i = 0 := by
            by_contra hne
            exact hQ.1.2.1 ⟨i, hi⟩ ⟨0, by omega⟩ (fun heq => hne (congrArg Fin.val heq)) z hzP h
          subst this; exact hv_nb ((hbdQ_iff v).mpr (Or.inl hvP))
        · have : i = Q.paths.length - 1 := by
            by_contra hne
            exact hQ.1.2.1 ⟨i, hi⟩ ⟨Q.paths.length - 1, by omega⟩ (fun heq => hne (congrArg Fin.val heq)) z hzP h
          subst this; exact hv_nb ((hbdQ_iff v).mpr (Or.inr hvP))
      have hf_XY : P.first ∈ XQ ∨ P.first ∈ YQ := by
        rcases List.mem_iff_getElem.mp hPm with ⟨i, hi, rfl⟩
        rcases hQ.2.2.2.2.2.2 with ⟨xs, ys, hxs, hys, hends, hsubX, hsubY⟩
        rcases hends ⟨i, hi⟩ with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl (hsubX.subset (h1 ▸ List.getElem_mem _))
        · exact Or.inr (hsubY.subset (List.mem_reverse.mpr (h1 ▸ List.getElem_mem _)))
      obtain ⟨w, hw⟩ := path_walk_between' (hQ.1.1 P hPm).1 (path_first_mem'' (hQ.1.1 P hPm).1.1) hvP
      exact ⟨P.first, hf_XY, hP_nb _ (path_first_mem'' (hQ.1.1 P hPm).1.1), w, fun z hz => hP_nb z (hw z hz)⟩
    · exact ⟨v, hvXY, hv_nb, .nil, fun z hz => by simp at hz; exact hz ▸ hv_nb⟩
  -- Step 2: Prove `IsIsolatedTransaction S Q XQ YQ` via `isIsolatedTransaction_of_bridges_stay_in_H'`!
  have hQIso : IsIsolatedTransaction S Q XQ YQ := by
    refine isIsolatedTransaction_of_bridges_stay_in_H' hS hQ ?_ ?_
    · intro B hB v hv_att
      by_contra hv_notH'
      have hv_site : v ∈ S.sites := by
        rcases hv_att.2 with hvP | hvS
        · exact (hv_notH' (Or.inl hvP)).elim
        · exact hvS
      obtain ⟨u, hu_att, hu_core⟩ := hB.2
      obtain ⟨a, haXY, ha_nb, w_au, hw_au⟩ := hcore_to_bank u hu_core
      -- Walk from `u` to `v` inside `B` avoiding `boundaryPathsVerts Q`!
      have hex_uv : ∃ w_uv : S.graph.adj.Walk u v, ∀ z ∈ w_uv.support, z ∉ boundaryPathsVerts Q := by
        rcases hB.1 with ⟨e, he, _, _, _, rfl⟩ | ⟨c, hc_lt, hc_out, _, rfl⟩
        · by_cases huv : u = v
          · subst huv; exact ⟨.nil, fun z hz => by simp at hz; exact hz ▸ hu_core.2⟩
          · have hadj : S.graph.adj.Adj u v := by
              refine ⟨huv, S.graph.edge ⟨e, he⟩, List.getElem_mem he, ?_⟩
              rcases hu_att.1 with h1 | h1 <;> rcases hv_att.1 with h2 | h2
              · exact (huv (h1.trans h2.symm)).elim
              · exact Or.inl ⟨h1.symm, h2.symm⟩
              · exact Or.inr ⟨h2.symm, h1.symm⟩
              · exact (huv (h1.trans h2.symm)).elim
            refine ⟨.cons hadj .nil, fun z hz => ?_⟩
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl
            · exact hu_core.2
            · intro hbd; apply hv_notH'; left
              rw [hbdQ_iff] at hbd; rcases hbd with h | h
              · exact ⟨PL, hPL_memQ, h⟩
              · exact ⟨PR, hPR_memQ, h⟩
        · rcases hu_att.1 with hcu | ⟨_, j₁, x₁, hcx₁, hj₁⟩
          · exact ((sameOffComp_lt_and_notMem hc_lt hc_out hcu).2 hu_att.2).elim
          · rcases hv_att.1 with hcv | ⟨_, j₂, x₂, hcx₂, hj₂⟩
            · exact ((sameOffComp_lt_and_notMem hc_lt hc_out hcv).2 hv_att.2).elim
            · obtain ⟨w_12, hw_12⟩ := sameOffComp_walk' (sameOffComp_lt_and_notMem hc_lt hc_out hcx₁).2
                (sameOffComp_trans (sameOffComp_symm hcx₁) hcx₂)
              have hux₁ : S.graph.adj.Adj u x₁ :=
                ⟨fun h => (sameOffComp_lt_and_notMem hc_lt hc_out hcx₁).2 (h ▸ hu_att.2),
                 S.graph.edge j₁, List.getElem_mem j₁.2, hj₁.symm⟩
              have hx₂v : S.graph.adj.Adj x₂ v :=
                ⟨fun h => (sameOffComp_lt_and_notMem hc_lt hc_out hcx₂).2 (h.symm ▸ hv_att.2),
                 S.graph.edge j₂, List.getElem_mem j₂.2, hj₂⟩
              refine ⟨(SimpleGraph.Walk.cons hux₁ w_12).append (.cons hx₂v .nil), fun z hz => ?_⟩
              rcases mem_support_append' hz with h1 | h2
              · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at h1
                rcases h1 with rfl | h1'
                · exact hu_core.2
                · intro hbd; apply hw_12 z h1'; left
                  rw [hbdQ_iff] at hbd; rcases hbd with h | h
                  · exact ⟨PL, hPL_memQ, h⟩
                  · exact ⟨PR, hPR_memQ, h⟩
              · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                  List.mem_cons, List.not_mem_nil, or_false] at h2
                rcases h2 with rfl | rfl
                · intro hbd; apply (sameOffComp_lt_and_notMem hc_lt hc_out hcx₂).2; left
                  rw [hbdQ_iff] at hbd; rcases hbd with h | h
                  · exact ⟨PL, hPL_memQ, h⟩
                  · exact ⟨PR, hPR_memQ, h⟩
                · intro hbd; apply hv_notH'; left
                  rw [hbdQ_iff] at hbd; rcases hbd with h | h
                  · exact ⟨PL, hPL_memQ, h⟩
                  · exact ⟨PR, hPR_memQ, h⟩
      obtain ⟨w_uv, hw_uv⟩ := hex_uv
      have hres := (hno_escape_walk a v (w_au.append w_uv) haXY ha_nb fun z hz => by
        rcases mem_support_append' hz with h1 | h2 <;> [exact hw_au z h1; exact hw_uv z h2]).2.1 hv_site
      exact hv_notH' (Or.inr hres)
    · intro j u v hjoin hu_core hvH
      by_contra hv_notH'
      have hv_site : v ∈ S.sites := by
        rcases hvH with hvP | hvS
        · exact (hv_notH' (Or.inl hvP)).elim
        · exact hvS
      obtain ⟨a, haXY, ha_nb, w_au, hw_au⟩ := hcore_to_bank u hu_core
      by_cases huv : u = v
      · exact hv_notH' (huv ▸ hu_core.1)
      · have hadj : S.graph.adj.Adj u v := ⟨huv, S.graph.edge j, List.getElem_mem j.2, hjoin⟩
        have hres := (hno_escape_walk a v (w_au.append (.cons hadj .nil)) haXY ha_nb fun z hz => by
          rcases mem_support_append' hz with h1 | h2
          · exact hw_au z h1
          · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.mem_cons, List.not_mem_nil, or_false] at h2
            rcases h2 with rfl | rfl
            · exact hu_core.2
            · intro hbd; apply hv_notH'; left
              rw [hbdQ_iff] at hbd; rcases hbd with h | h <;> [exact ⟨PL, hPL_memQ, h⟩; exact ⟨PR, hPR_memQ, h⟩]).2.1 hv_site
        exact hv_notH' (Or.inr hres)
  -- Step 3: Containment of vertices and edges in `stripSubgraph S T X Y`!
  have hQ_sub_T_V : (stripSubgraph S Q XQ YQ).verts ⊆ (stripSubgraph S T X Y).verts := by
    intro v hv
    by_cases hv_bd : v ∈ boundaryPathsVerts Q
    · rw [hbdQ_iff] at hv_bd; left; left
      rcases hv_bd with h | h <;> [exact ⟨PL, hPL_memT, h⟩; exact ⟨PR, hPR_memT, h⟩]
    · -- Every vertex in `stripSubgraph S Q XQ YQ \ boundaryPathsVerts Q` is reachable avoiding `boundaryPathsVerts Q`
      -- from some `a ∈ (XQ ∪ YQ) \ boundaryPathsVerts Q`!
      have hreach : ∃ a : ℕ, (a ∈ XQ ∨ a ∈ YQ) ∧ a ∉ boundaryPathsVerts Q ∧
          ∃ w : S.graph.adj.Walk a v, ∀ z ∈ w.support, z ∉ boundaryPathsVerts Q := by
        rcases hv with hvH' | ⟨B, hB, hvB, _⟩
        · exact hcore_to_bank v ⟨hvH', hv_bd⟩
        · obtain ⟨u, hu_att, hu_core⟩ := hB.2
          obtain ⟨a, haXY, ha_nb, w_au, hw_au⟩ := hcore_to_bank u hu_core
          rcases hB.1 with ⟨e, he, _, _, _, rfl⟩ | ⟨c, hc_lt, hc_out, _, rfl⟩
          · by_cases huv : u = v
            · subst huv; exact ⟨a, haXY, ha_nb, w_au, hw_au⟩
            · have hadj : S.graph.adj.Adj u v := by
                refine ⟨huv, S.graph.edge ⟨e, he⟩, List.getElem_mem he, ?_⟩
                rcases hu_att.1 with h1 | h1 <;> rcases hvB with h2 | h2
                · exact (huv (h1.trans h2.symm)).elim
                · exact Or.inl ⟨h1.symm, h2.symm⟩
                · exact Or.inr ⟨h2.symm, h1.symm⟩
                · exact (huv (h1.trans h2.symm)).elim
              refine ⟨a, haXY, ha_nb, w_au.append (.cons hadj .nil), fun z hz => ?_⟩
              rcases mem_support_append' hz with h1 | h2
              · exact hw_au z h1
              · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                  List.mem_cons, List.not_mem_nil, or_false] at h2
                rcases h2 with rfl | rfl <;> [exact hu_core.2; exact hv_bd]
          · rcases hu_att.1 with hcu | ⟨_, j₁, x₁, hcx₁, hj₁⟩
            · exact ((sameOffComp_lt_and_notMem hc_lt hc_out hcu).2 hu_att.2).elim
            · have hux₁ : S.graph.adj.Adj u x₁ :=
                ⟨fun h => (sameOffComp_lt_and_notMem hc_lt hc_out hcx₁).2 (h ▸ hu_att.2),
                 S.graph.edge j₁, List.getElem_mem j₁.2, hj₁.symm⟩
              rcases hvB with hcv | ⟨hvH, j₂, x₂, hcx₂, hj₂⟩
              · obtain ⟨w_1v, hw_1v⟩ := sameOffComp_walk' (sameOffComp_lt_and_notMem hc_lt hc_out hcx₁).2
                  (sameOffComp_trans (sameOffComp_symm hcx₁) hcv)
                refine ⟨a, haXY, ha_nb, w_au.append (.cons hux₁ w_1v), fun z hz => ?_⟩
                rcases mem_support_append' hz with h1 | h2
                · exact hw_au z h1
                · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at h2
                  rcases h2 with rfl | h2'
                  · exact hu_core.2
                  · intro hbd; apply hw_1v z h2'; left
                    rw [hbdQ_iff] at hbd; rcases hbd with h | h <;> [exact ⟨PL, hPL_memQ, h⟩; exact ⟨PR, hPR_memQ, h⟩]
              · obtain ⟨w_12, hw_12⟩ := sameOffComp_walk' (sameOffComp_lt_and_notMem hc_lt hc_out hcx₁).2
                  (sameOffComp_trans (sameOffComp_symm hcx₁) hcx₂)
                have hx₂v : S.graph.adj.Adj x₂ v :=
                  ⟨fun h => (sameOffComp_lt_and_notMem hc_lt hc_out hcx₂).2 (h.symm ▸ hvH),
                   S.graph.edge j₂, List.getElem_mem j₂.2, hj₂⟩
                refine ⟨a, haXY, ha_nb, w_au.append ((SimpleGraph.Walk.cons hux₁ w_12).append (.cons hx₂v .nil)), fun z hz => ?_⟩
                rcases mem_support_append' hz with h1 | h2
                · exact hw_au z h1
                · rcases mem_support_append' h2 with h21 | h22
                  · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at h21
                    rcases h21 with rfl | h21'
                    · exact hu_core.2
                    · intro hbd; apply hw_12 z h21'; left
                      rw [hbdQ_iff] at hbd; rcases hbd with h | h <;> [exact ⟨PL, hPL_memQ, h⟩; exact ⟨PR, hPR_memQ, h⟩]
                  · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                      List.mem_cons, List.not_mem_nil, or_false] at h22
                    rcases h22 with rfl | rfl
                    · intro hbd; apply (sameOffComp_lt_and_notMem hc_lt hc_out hcx₂).2; left
                      rw [hbdQ_iff] at hbd; rcases hbd with h | h <;> [exact ⟨PL, hPL_memQ, h⟩; exact ⟨PR, hPR_memQ, h⟩]
                    · exact hv_bd
      obtain ⟨a, haXY, ha_nb, w, hw⟩ := hreach
      exact ((hno_escape_walk a v w haXY ha_nb hw).2.2 v w.end_mem_support).1
  have hQ_sub_T_E : (stripSubgraph S Q XQ YQ).edges ⊆ (stripSubgraph S T X Y).edges := by
    intro e he
    rcases he with ⟨P, hPm, heP⟩ | ⟨B, hB, heB, hm, h1, h2⟩
    · rcases List.mem_iff_getElem.mp hPm with ⟨i, hi, rfl⟩
      rw [show Q.paths[i]'hi = Q.paths[(⟨i, hi⟩ : Fin Q.paths.length)] from rfl, hidx_eq ⟨i, hi⟩] at heP
      exact Or.inl ⟨T.paths[idx ⟨i, hi⟩], List.getElem_mem _, heP⟩
    · -- At least one endpoint of `e` is NOT in `boundaryPathsVerts Q` (else `B` couldn't attach to `innerCore`!).
      -- In fact, if `B` is a chord bridge, its attachment in `innerCore` is one of the two endpoints of `e`;
      -- if `B` is a component bridge, one of the two endpoints of `e` is outside `H`, hence outside `boundaryPathsVerts Q`!
      have hex_nbQ : (S.graph.edge ⟨e, hm⟩).1 ∉ boundaryPathsVerts Q ∨
          (S.graph.edge ⟨e, hm⟩).2 ∉ boundaryPathsVerts Q := by
        rcases hB.1 with ⟨e₀, he₀, _, _, _, rfl⟩ | ⟨c, hc_lt, hc_out, _, rfl⟩
        · dsimp only [chordBridge] at heB; rw [Set.mem_singleton_iff] at heB; subst heB
          obtain ⟨u, hu_att, hu_core⟩ := hB.2
          rcases hu_att.1 with rfl | rfl
          · exact Or.inl hu_core.2
          · exact Or.inr hu_core.2
        · rcases heB with ⟨_, h1c | h2c⟩
          · left; intro hbd; apply (sameOffComp_lt_and_notMem hc_lt hc_out h1c).2; left
            rw [hbdQ_iff] at hbd; rcases hbd with h | h <;> [exact ⟨PL, hPL_memQ, h⟩; exact ⟨PR, hPR_memQ, h⟩]
          · right; intro hbd; apply (sameOffComp_lt_and_notMem hc_lt hc_out h2c).2; left
            rw [hbdQ_iff] at hbd; rcases hbd with h | h <;> [exact ⟨PL, hPL_memQ, h⟩; exact ⟨PR, hPR_memQ, h⟩]
      have hnot_bdT_of_nbQ : ∀ v, v ∈ (stripSubgraph S Q XQ YQ).verts → v ∉ boundaryPathsVerts Q →
          v ∉ boundaryPathsVerts T := by
        intro v hv hv_nb hvT
        -- Same reachability from `a ∈ (XQ ∪ YQ) \ boundaryPathsVerts Q` gives `v ∉ boundaryPathsVerts T`!
        rcases hv with hvH' | ⟨B', hB', hvB', _⟩
        · obtain ⟨a, haXY, ha_nb, w, hw⟩ := hcore_to_bank v ⟨hvH', hv_nb⟩
          exact (hno_escape_walk a v w haXY ha_nb hw).1 hvT
        · obtain ⟨u, hu_att, hu_core⟩ := hB'.2
          obtain ⟨a, haXY, ha_nb, w_au, hw_au⟩ := hcore_to_bank u hu_core
          rcases hB'.1 with ⟨e', he', _, _, _, rfl⟩ | ⟨c', hc'_lt, hc'_out, _, rfl⟩
          · by_cases huv : u = v
            · exact (hno_escape_walk a u w_au haXY ha_nb hw_au).1 (huv ▸ hvT)
            · have hadj : S.graph.adj.Adj u v := by
                refine ⟨huv, S.graph.edge ⟨e', he'⟩, List.getElem_mem he', ?_⟩
                rcases hu_att.1 with h1' | h1' <;> rcases hvB' with h2' | h2'
                · exact (huv (h1'.trans h2'.symm)).elim
                · exact Or.inl ⟨h1'.symm, h2'.symm⟩
                · exact Or.inr ⟨h2'.symm, h1'.symm⟩
                · exact (huv (h1'.trans h2'.symm)).elim
              exact (hno_escape_walk a v (w_au.append (.cons hadj .nil)) haXY ha_nb fun z hz => by
                rcases mem_support_append' hz with h1' | h2'
                · exact hw_au z h1'
                · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                    List.mem_cons, List.not_mem_nil, or_false] at h2'
                  rcases h2' with rfl | rfl <;> [exact hu_core.2; exact hv_nb]).1 hvT
          · rcases hu_att.1 with hcu | ⟨_, j₁, x₁, hcx₁, hj₁⟩
            · exact ((sameOffComp_lt_and_notMem hc'_lt hc'_out hcu).2 hu_att.2).elim
            · have hux₁ : S.graph.adj.Adj u x₁ :=
                ⟨fun h => (sameOffComp_lt_and_notMem hc'_lt hc'_out hcx₁).2 (h ▸ hu_att.2),
                 S.graph.edge j₁, List.getElem_mem j₁.2, hj₁.symm⟩
              rcases hvB' with hcv | ⟨hvH, j₂, x₂, hcx₂, hj₂⟩
              · obtain ⟨w_1v, hw_1v⟩ := sameOffComp_walk' (sameOffComp_lt_and_notMem hc'_lt hc'_out hcx₁).2
                  (sameOffComp_trans (sameOffComp_symm hcx₁) hcv)
                exact (hno_escape_walk a v (w_au.append (.cons hux₁ w_1v)) haXY ha_nb fun z hz => by
                  rcases mem_support_append' hz with h1' | h2'
                  · exact hw_au z h1'
                  · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at h2'
                    rcases h2' with rfl | h2''
                    · exact hu_core.2
                    · intro hbd; apply hw_1v z h2''; left
                      rw [hbdQ_iff] at hbd; rcases hbd with h | h <;> [exact ⟨PL, hPL_memQ, h⟩; exact ⟨PR, hPR_memQ, h⟩]).1 hvT
              · obtain ⟨w_12, hw_12⟩ := sameOffComp_walk' (sameOffComp_lt_and_notMem hc'_lt hc'_out hcx₁).2
                  (sameOffComp_trans (sameOffComp_symm hcx₁) hcx₂)
                have hx₂v : S.graph.adj.Adj x₂ v :=
                  ⟨fun h => (sameOffComp_lt_and_notMem hc'_lt hc'_out hcx₂).2 (h.symm ▸ hvH),
                   S.graph.edge j₂, List.getElem_mem j₂.2, hj₂⟩
                exact (hno_escape_walk a v (w_au.append ((SimpleGraph.Walk.cons hux₁ w_12).append (.cons hx₂v .nil))) haXY ha_nb fun z hz => by
                  rcases mem_support_append' hz with h1' | h2'
                  · exact hw_au z h1'
                  · rcases mem_support_append' h2' with h21 | h22
                    · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at h21
                      rcases h21 with rfl | h21'
                      · exact hu_core.2
                      · intro hbd; apply hw_12 z h21'; left
                        rw [hbdQ_iff] at hbd; rcases hbd with h | h <;> [exact ⟨PL, hPL_memQ, h⟩; exact ⟨PR, hPR_memQ, h⟩]
                    · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                        List.mem_cons, List.not_mem_nil, or_false] at h22
                      rcases h22 with rfl | rfl
                      · intro hbd; apply (sameOffComp_lt_and_notMem hc'_lt hc'_out hcx₂).2; left
                        rw [hbdQ_iff] at hbd; rcases hbd with h | h <;> [exact ⟨PL, hPL_memQ, h⟩; exact ⟨PR, hPR_memQ, h⟩]
                      · exact hv_nb).1 hvT
      have h1Q : (S.graph.edge ⟨e, hm⟩).1 ∈ (stripSubgraph S Q XQ YQ).verts := Or.inr ⟨B, hB, h1⟩
      have h2Q : (S.graph.edge ⟨e, hm⟩).2 ∈ (stripSubgraph S Q XQ YQ).verts := Or.inr ⟨B, hB, h2⟩
      rcases hex_nbQ with hnb1 | hnb2
      · exact edge_mem_stripSubgraph_of_isolated hS hT hIso (j := ⟨e, hm⟩) (Or.inl ⟨rfl, rfl⟩)
          ⟨hQ_sub_T_V h1Q, hnot_bdT_of_nbQ _ h1Q hnb1⟩
      · exact edge_mem_stripSubgraph_of_isolated hS hT hIso (j := ⟨e, hm⟩) (Or.inr ⟨rfl, rfl⟩)
          ⟨hQ_sub_T_V h2Q, hnot_bdT_of_nbQ _ h2Q hnb2⟩
  -- Step 4: Flatness of `Q` (any proper cross in `stripSociety S Q XQ YQ` lifts to `stripSociety S T X Y`)!
  have hQFlat : IsFlatTransaction S Q XQ YQ := by
    rw [isFlatTransaction_iff_no_properCross hS hQ]
    rintro ⟨P₁, P₂, hP₁, hP₂, hdisj, h1ne, h2ne, h1f, h1l, h2f, h2l, hcr⟩
    have hnoCross := (isFlatTransaction_iff_no_properCross hS hT).mp hFlat
    -- Lift any edge of `stripSociety S Q XQ YQ` to `stripSociety S T X Y`:
    have hlift_strip : ∀ P : Path,
        P.IsPathIn (stripSociety S Q XQ YQ).graph
          {v | v < (stripSociety S Q XQ YQ).graph.n} {e | e < (stripSociety S Q XQ YQ).graph.m} →
        P.first ∈ (stripSociety S Q XQ YQ).sites → P.last ∈ (stripSociety S Q XQ YQ).sites →
        (∀ v ∈ P.inner, v ∉ (stripSociety S Q XQ YQ).sites) →
        ∃ P' : Path,
          P'.IsPathIn (stripSociety S T X Y).graph
            {v | v < (stripSociety S T X Y).graph.n} {e | e < (stripSociety S T X Y).graph.m} ∧
          P'.verts = P.verts ∧ P'.first = P.first ∧ P'.last = P.last ∧
          ∀ v ∈ P'.inner, v ∉ (stripSociety S T X Y).sites := by
      intro P hPp hPf hPl hPin
      have hedge_lift : ∀ i : Fin P.edges.length,
          ∃ j' : Fin (stripSociety S T X Y).graph.m,
            (stripSociety S T X Y).graph.edge j' =
              (stripSociety S Q XQ YQ).graph.edge ⟨P.edges[i], (hPp.2.2.2.2 i).1⟩ := by
        intro i
        have hmem := List.getElem_mem (hPp.2.2.2.2 i).1
        simp only [stripSociety, List.mem_filterMap, List.mem_finRange, true_and] at hmem
        rcases hmem with ⟨j, hj⟩
        split_ifs at hj with hdec
        simp only [Option.some.injEq] at hj
        have hdec' : j.1 ∈ (stripSubgraph S Q XQ YQ).edges := by simpa only [decide_eq_true_eq] using hdec
        obtain ⟨j', hj'⟩ := exists_edge_stripSociety (T := T) (X := X) (Y := Y) (j := j) (hQ_sub_T_E hdec')
        exact ⟨j', hj'.trans hj⟩
      let P' : Path := ⟨P.verts, List.ofFn fun i : Fin P.edges.length => (hedge_lift i).choose.1⟩
      refine ⟨P', ⟨hPp.1, hPp.2.1, by simp [P', hPp.2.2.1], hPp.2.2.2.1, ?_⟩, rfl, rfl, rfl, ?_⟩
      · intro ⟨i, hi⟩
        have hi' : i < P.edges.length := by simpa [P'] using hi
        have hget : P'.edges[i]'hi = (hedge_lift ⟨i, hi'⟩).choose.1 := by simp [P']
        have hlt := (hedge_lift ⟨i, hi'⟩).choose.2
        refine ⟨hget ▸ hlt, hget ▸ hlt, ?_⟩
        have hge : (stripSociety S T X Y).graph.edge ⟨P'.edges[i]'hi, hget ▸ hlt⟩ =
            (stripSociety S T X Y).graph.edge (hedge_lift ⟨i, hi'⟩).choose := by congr 1; exact Fin.ext hget
        change Joins ((stripSociety S T X Y).graph.edge ⟨P'.edges[i]'hi, hget ▸ hlt⟩)
          (P.verts.getD i 0) (P.verts.getD (i + 1) 0)
        rw [hge, (hedge_lift ⟨i, hi'⟩).choose_spec]
        exact (hPp.2.2.2.2 ⟨i, hi'⟩).2.2
      · intro v hv hvS
        -- Every internal vertex `v` of `P` is incident to an edge of `P` (hence in `(stripSubgraph S Q XQ YQ).verts`),
        -- so `v ∈ S.sites → v ∈ XQ ∪ YQ`, contradicting `hPin`!
        have hvS' : v ∈ S.sites := by
          simp only [stripSociety, List.mem_append] at hvS
          rcases hvS with h | h <;> [exact isSegmentList_subset hT.2.2.1 _ h; exact isSegmentList_subset hT.2.2.2.1 _ h]
        unfold Path.inner at hv
        rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
        rw [List.length_dropLast, List.length_tail] at hk
        dsimp only [P'] at hk hvS'
        rw [List.getElem_dropLast, List.getElem_tail] at hvS'
        have he_lt : k < P.edges.length := by have := hPp.2.2.1; omega
        obtain ⟨hm_e, _, hjoin⟩ := hPp.2.2.2.2 ⟨k, he_lt⟩
        have hmem_e := List.getElem_mem hm_e
        simp only [stripSociety, List.mem_filterMap, List.mem_finRange, true_and] at hmem_e
        rcases hmem_e with ⟨j, hj⟩
        split_ifs at hj with hdec
        simp only [Option.some.injEq] at hj
        have hsubQ := stripSubgraph_isSubgraphOf hS hQ
        have hdec' : j.1 ∈ (stripSubgraph S Q XQ YQ).edges := by simpa only [decide_eq_true_eq] using hdec
        obtain ⟨_, h1, h2⟩ := hsubQ.2 j.1 hdec'
        have hj' : (stripSociety S Q XQ YQ).graph.edge ⟨P.edges[(⟨k, he_lt⟩ : Fin P.edges.length)], hm_e⟩ = S.graph.edge j := hj.symm
        rw [List.getD_eq_getElem _ _ (by omega : k < P.verts.length),
            List.getD_eq_getElem _ _ (by omega : k + 1 < P.verts.length), hj'] at hjoin
        have hv_in_Q : P.verts[k + 1]'(by omega) ∈ (stripSubgraph S Q XQ YQ).verts := by
          rcases hjoin with ⟨_, hb⟩ | ⟨ha, _⟩
          · exact hb ▸ h2
          · exact ha ▸ h1
        have hXYQ := stripSubgraph_sites_subset hQ hv_in_Q hvS'
        exact hPin (P.verts[k + 1]'(by omega)) (by
          unfold Path.inner; rw [List.mem_iff_getElem]
          exact ⟨k, by rw [List.length_dropLast, List.length_tail]; omega,
            by rw [List.getElem_dropLast, List.getElem_tail]⟩)
          (by simp only [stripSociety, List.mem_append]; exact hXYQ)
    obtain ⟨P₁', hP1'p, hP1'v, hP1'f, hP1'l, hP1'in⟩ := hlift_strip P₁ hP₁.1 h1f h1l hP₁.2
    obtain ⟨P₂', hP2'p, hP2'v, hP2'f, hP2'l, hP2'in⟩ := hlift_strip P₂ hP₂.1 h2f h2l hP₂.2
    have hcyc_sub : CyclicSublist (XQ ++ YQ) (X ++ Y) := ⟨0, by simpa using hXQ_sub.append hYQ_sub⟩
    have hsub_site : ∀ v ∈ (stripSociety S Q XQ YQ).sites, v ∈ (stripSociety S T X Y).sites := by
      intro v hv; simp only [stripSociety, List.mem_append] at hv ⊢
      rcases hv with h | h <;> [exact Or.inl (hXQ_sub.subset h); exact Or.inr (hYQ_sub.subset h)]
    apply hnoCross
    refine ⟨P₁', P₂', ⟨hP1'p, hP1'in⟩, ⟨hP2'p, hP2'in⟩,
      fun v h1 h2 => hdisj v (hP1'v ▸ h1) (hP2'v ▸ h2),
      hP1'f ▸ hP1'l ▸ h1ne, hP2'f ▸ hP2'l ▸ h2ne,
      hP1'f ▸ hsub_site _ h1f, hP1'l ▸ hsub_site _ h1l,
      hP2'f ▸ hsub_site _ h2f, hP2'l ▸ hsub_site _ h2l, ?_⟩
    rw [hP1'f, hP1'l, hP2'f, hP2'l]
    exact (Crosses.cyclicSublist_iff hXY_nd hcyc_sub h1f h1l h2f h2l).mp hcr
  exact ⟨hQIso, hQFlat, hQ_sub_T_V, hQ_sub_T_E⟩

end

end Wall

end MinorDecomp
