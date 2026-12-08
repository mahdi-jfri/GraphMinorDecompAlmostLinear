module

public import MinorDecomp.Wall.Strip
public import MinorDecomp.Grid.WallFlat
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Substrips, strip disjointness, and guard-avoidance pigeonhole (Lemma 10.6, "Take substrips")

This file formalizes the second half of **Lemma 10.6** ("Disjoint rural strips",
`\label{lem:strip-cuts}`, Section 10) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026):

* `stripSubgraph_sites_subset`: every society vertex in `stripSubgraph S T X Y` lies in `X ∪ Y`.
* `disjoint_stripSubgraphs`: two isolated planar transactions in `S` with pairwise disjoint paths
  and disjoint boundary segments have pairwise vertex-disjoint strip subgraphs.
* `substrip_isolated_and_flat`: inside a flat, isolated planar transaction `T` in `S`, any
  subtransaction `Q` of `≥ 2` paths with its induced boundary sub-intervals `XQ, YQ` is again
  isolated and flat, with `stripSubgraph S Q XQ YQ ⊆ stripSubgraph S T X Y`.
* `guard_avoidance_pigeonhole`: among `z + 1` pairwise vertex-disjoint isolated strips in `G - Z`
  (`|Z| ≤ z`), at least one strip avoids all vertices of any family of pairwise vertex-disjoint
  proper `S`-paths (`guards`) in `G` that avoid the transaction paths and have both ends outside
  the strip boundaries.
-/

namespace MinorDecomp

namespace Wall

/-! ## Basic helpers on `stripSubgraph` and `deleteVertsGraph` -/

private lemma path_first_mem' {P : Path} (hne : P.verts ≠ []) : P.first ∈ P.verts := by
  cases hp : P.verts with
  | nil => exact (hne hp).elim
  | cons a as => simp [Path.first, hp]

private lemma path_verts_zero' {P : Path} (hne : P.verts ≠ []) :
    P.verts[0]'(List.length_pos_of_ne_nil hne) = P.first := by
  have h0 : ∀ (l : List ℕ) (hl : l ≠ []), l[0]'(List.length_pos_of_ne_nil hl) = l.headD 0 := by
    intro l hl; cases l with | nil => exact (hl rfl).elim | cons a as => rfl
  exact h0 P.verts hne

private lemma path_verts_last' {P : Path} (hne : P.verts ≠ []) :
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

/-- Society obtained by deleting edges incident to `Z` in `S.graph` while keeping `S.sites`. -/
@[expose] public def deleteVertsSociety (S : Society) (Z : Finset ℕ) : Society where
  graph := deleteVertsGraph S.graph Z
  sites := S.sites

public section

lemma deleteVertsSociety_isValid {S : Society} (hS : S.IsValid) (Z : Finset ℕ) :
    (deleteVertsSociety S Z).IsValid := by
  refine ⟨?_, hS.2.1, hS.2.2⟩
  intro e he
  simp only [deleteVertsSociety, deleteVertsGraph, List.mem_filter] at he
  exact hS.1 e he.1

/-- Every society vertex belonging to `stripSubgraph S T X Y` lies in `X ∪ Y`. -/
theorem stripSubgraph_sites_subset {S : Society} {T : Transaction} {X Y : List ℕ}
    (hP : IsPlanarWithSegments S T X Y) {v : ℕ}
    (hv : v ∈ (stripSubgraph S T X Y).verts) (hvS : v ∈ S.sites) :
    v ∈ X ∨ v ∈ Y := by
  rcases hv with hvH' | ⟨B, _, hvB, hvNotDel⟩
  · rcases hvH' with ⟨P, hPm, hvP⟩ | hvXY
    · have hPp := hP.1.1 P hPm
      by_cases hf : v = P.first
      · subst hf
        rcases List.mem_iff_getElem.mp hPm with ⟨i, hi, rfl⟩
        rcases hP.2.2.2.2.2.2 with ⟨xs, ys, hxs, hys, hends, hsubX, hsubY⟩
        rcases hends ⟨i, hi⟩ with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl (hsubX.subset (h1 ▸ List.getElem_mem _))
        · exact Or.inr (hsubY.subset (List.mem_reverse.mpr (h1 ▸ List.getElem_mem _)))
      · by_cases hl : v = P.last
        · subst hl
          rcases List.mem_iff_getElem.mp hPm with ⟨i, hi, rfl⟩
          rcases hP.2.2.2.2.2.2 with ⟨xs, ys, hxs, hys, hends, hsubX, hsubY⟩
          rcases hends ⟨i, hi⟩ with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact Or.inr (hsubY.subset (List.mem_reverse.mpr (h2 ▸ List.getElem_mem _)))
          · exact Or.inl (hsubX.subset (h2 ▸ List.getElem_mem _))
        · exfalso
          rcases List.mem_iff_getElem.mp hvP with ⟨k, hk, rfl⟩
          have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 => hf (by
            rw [← path_verts_zero' hPp.1.1]; congr 1)
          have hkl : k + 1 < P.verts.length := by
            by_contra hge
            have hkeq : k = P.verts.length - 1 := by omega
            apply hl; rw [← path_verts_last' hPp.1.1]; congr 1
          have hin : P.verts[k]'hk ∈ P.inner := by
            unfold Path.inner; rw [List.mem_iff_getElem]
            refine ⟨k - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
            rw [List.getElem_dropLast, List.getElem_tail]; congr 1; omega
          exact hPp.2 _ hin hvS
    · exact hvXY
  · -- `v ∈ B.verts \ (H.verts \ H'.verts)` and `v ∈ S.sites ⊆ H.verts`, hence `v ∈ H'.verts`!
    have hvH' : v ∈ (stripBaseH' T X Y).verts := by
      by_contra hnot
      exact hvNotDel ⟨Or.inr hvS, hnot⟩
    rcases hvH' with ⟨P, hPm, hvP⟩ | hvXY
    · have hPp := hP.1.1 P hPm
      by_cases hf : v = P.first
      · subst hf
        rcases List.mem_iff_getElem.mp hPm with ⟨i, hi, rfl⟩
        rcases hP.2.2.2.2.2.2 with ⟨xs, ys, hxs, hys, hends, hsubX, hsubY⟩
        rcases hends ⟨i, hi⟩ with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl (hsubX.subset (h1 ▸ List.getElem_mem _))
        · exact Or.inr (hsubY.subset (List.mem_reverse.mpr (h1 ▸ List.getElem_mem _)))
      · by_cases hl : v = P.last
        · subst hl
          rcases List.mem_iff_getElem.mp hPm with ⟨i, hi, rfl⟩
          rcases hP.2.2.2.2.2.2 with ⟨xs, ys, hxs, hys, hends, hsubX, hsubY⟩
          rcases hends ⟨i, hi⟩ with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact Or.inr (hsubY.subset (List.mem_reverse.mpr (h2 ▸ List.getElem_mem _)))
          · exact Or.inl (hsubX.subset (h2 ▸ List.getElem_mem _))
        · exfalso
          rcases List.mem_iff_getElem.mp hvP with ⟨k, hk, rfl⟩
          have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 => hf (by
            rw [← path_verts_zero' hPp.1.1]; congr 1)
          have hkl : k + 1 < P.verts.length := by
            by_contra hge
            have hkeq : k = P.verts.length - 1 := by omega
            apply hl; rw [← path_verts_last' hPp.1.1]; congr 1
          have hin : P.verts[k]'hk ∈ P.inner := by
            unfold Path.inner; rw [List.mem_iff_getElem]
            refine ⟨k - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
            rw [List.getElem_dropLast, List.getElem_tail]; congr 1; omega
          exact hPp.2 _ hin hvS
    · exact hvXY

/-- In an isolated transaction, any vertex reachable in `G` from `V(G₁)` via a walk avoiding
`boundaryPathsVerts T` stays in `V(G₁)`. -/
theorem isIsolatedTransaction_walk_stays_in {S : Society} {T : Transaction} {X Y : List ℕ}
    (hIso : IsIsolatedTransaction S T X Y) {u v : ℕ} (w : S.graph.adj.Walk u v)
    (hu : u ∈ (stripSubgraph S T X Y).verts)
    (hav : ∀ z ∈ w.support, z ∉ boundaryPathsVerts T) :
    v ∈ (stripSubgraph S T X Y).verts := by
  induction w with
  | nil => exact hu
  | @cons a b c hab rest ih =>
    have ha_not : a ∉ boundaryPathsVerts T := hav a (SimpleGraph.Walk.start_mem_support _)
    rcases hab with ⟨_, e, he, hjoin⟩
    rcases List.mem_iff_getElem.mp he with ⟨j, hj, hgj⟩
    have hb : b ∈ (stripSubgraph S T X Y).verts :=
      hIso ⟨j, hj⟩ a b (by change Joins (S.graph.edges[j]'hj) a b; rwa [hgj]) ⟨hu, ha_not⟩
    exact ih hb (fun z hz => hav z (List.mem_cons_of_mem a hz))

private lemma mem_support_append {G : SimpleGraph ℕ} {u v w x : ℕ}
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

/-- Helper: build a walk in `G` from `u` to `v` along a `Path` `P`. -/
private lemma path_walk_between {G : Graph} {P : Path}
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
        rcases mem_support_append hz with h | h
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

/-- Helper: from `SameOffComp G H c u` build a walk in `G` whose vertices all stay outside `H.verts`. -/
private lemma sameOffComp_walk {G : Graph} {H : Subgraph} {c u : ℕ}
    (hc_out : c ∉ H.verts) (h : SameOffComp G H c u) :
    ∃ w : G.adj.Walk c u, ∀ z ∈ w.support, z ∉ H.verts := by
  induction h with
  | refl => exact ⟨.nil, fun z hz => by simp at hz; subst hz; exact hc_out⟩
  | tail _ hstep ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w.append (.cons hstep.2.2.2.2 .nil), fun z hz => ?_⟩
    rcases mem_support_append hz with h1 | h2
    · exact hw z h1
    · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl
      · exact hstep.2.2.1
      · exact hstep.2.2.2.1

/-- **Disjointness of isolated strips (Lemma 10.6):**
Two isolated planar transactions `T₁, T₂` in a valid society `S` whose paths are pairwise
vertex-disjoint and whose boundary segments `X₁ ++ Y₁` and `X₂ ++ Y₂` are disjoint have pairwise
vertex-disjoint strip subgraphs `stripSubgraph S T₁ X₁ Y₁` and `stripSubgraph S T₂ X₂ Y₂`. -/
theorem disjoint_stripSubgraphs {S : Society} (hS : S.IsValid) {T₁ T₂ : Transaction} {X₁ Y₁ X₂ Y₂ : List ℕ}
    (hP₁ : IsPlanarWithSegments S T₁ X₁ Y₁) (hP₂ : IsPlanarWithSegments S T₂ X₂ Y₂)
    (hIso₁ : IsIsolatedTransaction S T₁ X₁ Y₁) (hIso₂ : IsIsolatedTransaction S T₂ X₂ Y₂)
    (hpaths_disj : ∀ P₁ ∈ T₁.paths, ∀ P₂ ∈ T₂.paths, Disjoint {v | v ∈ P₁.verts} {v | v ∈ P₂.verts})
    (hbanks_disj : Disjoint {v | v ∈ X₁ ∨ v ∈ Y₁} {v | v ∈ X₂ ∨ v ∈ Y₂}) :
    Disjoint (stripSubgraph S T₁ X₁ Y₁).verts (stripSubgraph S T₂ X₂ Y₂).verts := by
  -- First, no path of `T₁` meets `stripSubgraph S T₂ X₂ Y₂` (and symmetrically for `T₂`).
  have hpath_misses_strip : ∀ (Ta Tb : Transaction) (Xa Ya Xb Yb : List ℕ),
      IsPlanarWithSegments S Ta Xa Ya → IsPlanarWithSegments S Tb Xb Yb →
      IsIsolatedTransaction S Tb Xb Yb →
      (∀ Pa ∈ Ta.paths, ∀ Pb ∈ Tb.paths, Disjoint {v | v ∈ Pa.verts} {v | v ∈ Pb.verts}) →
      Disjoint {v | v ∈ Xa ∨ v ∈ Ya} {v | v ∈ Xb ∨ v ∈ Yb} →
      ∀ Pa ∈ Ta.paths, ∀ v ∈ Pa.verts, v ∉ (stripSubgraph S Tb Xb Yb).verts := by
    intro Ta Tb Xa Ya Xb Yb hPa hPb hIsob hpd hbd Pa hPam v hvPa hvSb
    have hPap := (hPa.1.1 Pa hPam).1
    have hf_in_XYa : Pa.first ∈ Xa ∨ Pa.first ∈ Ya := by
      rcases List.mem_iff_getElem.mp hPam with ⟨i, hi, rfl⟩
      rcases hPa.2.2.2.2.2.2 with ⟨xs, ys, hxs, hys, hends, hsubX, hsubY⟩
      rcases hends ⟨i, hi⟩ with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl (hsubX.subset (h1 ▸ List.getElem_mem _))
      · exact Or.inr (hsubY.subset (List.mem_reverse.mpr (h1 ▸ List.getElem_mem _)))
    have hf_site : Pa.first ∈ S.sites := by
      rcases hf_in_XYa with h | h
      · exact isSegmentList_subset hPa.2.2.1 _ h
      · exact isSegmentList_subset hPa.2.2.2.1 _ h
    have hf_not_Sb : Pa.first ∉ (stripSubgraph S Tb Xb Yb).verts := fun h =>
      Set.disjoint_left.mp hbd hf_in_XYa (stripSubgraph_sites_subset hPb h hf_site)
    obtain ⟨w, hw⟩ := path_walk_between hPap hvPa (path_first_mem' hPap.1)
    have hav : ∀ z ∈ w.support, z ∉ boundaryPathsVerts Tb := by
      intro z hz hbd_z
      have hzPa := hw z hz
      rcases hbd_z with ⟨Pb, hPb_h, hzPb⟩ | ⟨Pb, hPb_l, hzPb⟩
      · exact Set.disjoint_left.mp (hpd Pa hPam Pb (List.mem_of_head? hPb_h)) hzPa hzPb
      · exact Set.disjoint_left.mp (hpd Pa hPam Pb (List.mem_of_getLast? hPb_l)) hzPa hzPb
    exact hf_not_Sb (isIsolatedTransaction_walk_stays_in hIsob w hvSb hav)
  -- Now prove full disjointness!
  rw [Set.disjoint_left]
  intro v hv1 hv2
  -- Helper: any vertex in `stripBaseH' T₂ X₂ Y₂` cannot lie in `stripSubgraph S T₁ X₁ Y₁`!
  have hH'2_not_S1 : ∀ u ∈ (stripBaseH' T₂ X₂ Y₂).verts, u ∉ (stripSubgraph S T₁ X₁ Y₁).verts := by
    intro u hu hu1
    rcases hu with ⟨P₂, hP2m, huP2⟩ | huXY2
    · exact hpath_misses_strip T₂ T₁ X₂ Y₂ X₁ Y₁ hP₂ hP₁ hIso₁
        (fun P₂ h2 P₁ h1 => (hpaths_disj P₁ h1 P₂ h2).symm) hbanks_disj.symm P₂ hP2m u huP2 hu1
    · have huS : u ∈ S.sites := by
        rcases huXY2 with h | h
        · exact isSegmentList_subset hP₂.2.2.1 _ h
        · exact isSegmentList_subset hP₂.2.2.2.1 _ h
      exact Set.disjoint_left.mp hbanks_disj (stripSubgraph_sites_subset hP₁ hu1 huS) huXY2
  rcases hv2 with hvH'2 | ⟨B₂, hB₂, hvB2, hvNotDel2⟩
  · exact hH'2_not_S1 v hvH'2 hv1
  · by_cases hvH2 : v ∈ (stripBaseH S T₂).verts
    · have hvH'2 : v ∈ (stripBaseH' T₂ X₂ Y₂).verts := by
        by_contra hnot; exact hvNotDel2 ⟨hvH2, hnot⟩
      exact hH'2_not_S1 v hvH'2 hv1
    · rcases hB₂.1 with ⟨e, he, _, h1, h2, rfl⟩ | ⟨c, hc_lt, hc_out, _, rfl⟩
      · rcases hvB2 with rfl | rfl <;> contradiction
      · have hcv : SameOffComp S.graph (stripBaseH S T₂) c v := by
          rcases hvB2 with h | ⟨h, _⟩
          · exact h
          · exact (hvH2 h).elim
        obtain ⟨a, ha_att, ha_core⟩ := hB₂.2
        have ha_H'2 : a ∈ (stripBaseH' T₂ X₂ Y₂).verts := ha_core.1
        rcases ha_att.1 with hca | ⟨_, j, u, hcu, hjoin⟩
        · exact (sameOffComp_lt_and_notMem hc_lt hc_out hca).2 ha_att.2
        · -- Walk from `v` to `u` inside `G - V(H₂)`, then one edge `u — a` to `a ∈ V(H'₂)`!
          obtain ⟨w_vu, hw_vu⟩ := sameOffComp_walk (sameOffComp_lt_and_notMem hc_lt hc_out hcv).2
            (sameOffComp_trans (sameOffComp_symm hcv) hcu)
          have hua_ne : u ≠ a := fun h => (sameOffComp_lt_and_notMem hc_lt hc_out hcu).2 (h ▸ ha_att.2)
          have hua_adj : S.graph.adj.Adj u a := ⟨hua_ne, S.graph.edge j, List.getElem_mem j.2, hjoin⟩
          let w_va : S.graph.adj.Walk v a := w_vu.append (.cons hua_adj .nil)
          -- Every vertex of `w_va` avoids `boundaryPathsVerts T₁`!
          have hav1 : ∀ z ∈ w_va.support, z ∉ boundaryPathsVerts T₁ := by
            intro z hz hbd1
            have hzS2 : z ∈ (stripSubgraph S T₂ X₂ Y₂).verts := by
              rcases mem_support_append hz with h1 | h2
              · have hz_vu := h1
                have hz_notH2 := hw_vu z hz_vu
                have hcz : SameOffComp S.graph (stripBaseH S T₂) c z := by
                  -- Follow prefix of `w_vu` from `v` to `z`:
                  have hvz : ∀ {x y : ℕ} (p : S.graph.adj.Walk x y),
                      SameOffComp S.graph (stripBaseH S T₂) c x →
                      (∀ q ∈ p.support, q ∉ (stripBaseH S T₂).verts) →
                      ∀ q ∈ p.support, SameOffComp S.graph (stripBaseH S T₂) c q := by
                    intro x y p
                    induction p with
                    | nil =>
                      intro hcx _ q hq; simp at hq; subst hq; exact hcx
                    | @cons x₁ x₂ x₃ hx12 rest ih =>
                      intro hcx hnot q hq
                      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hq
                      rcases hq with rfl | hq'
                      · exact hcx
                      · have hx1_lt := (sameOffComp_lt_and_notMem hc_lt hc_out hcx).1
                        have hx2_lt : x₂ < S.graph.n := by
                          rcases hx12 with ⟨_, e, he, hj⟩
                          have hlt := hS.1 e he
                          rcases hj with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> [exact hlt.2; exact hlt.1]
                        exact ih (Relation.ReflTransGen.tail hcx
                          ⟨hx1_lt, hx2_lt, hnot x₁ (SimpleGraph.Walk.start_mem_support _),
                           hnot x₂ (List.mem_cons_of_mem x₁ rest.start_mem_support), hx12⟩)
                          (fun q hq => hnot q (List.mem_cons_of_mem x₁ hq)) q hq'
                  exact hvz w_vu hcv hw_vu z hz_vu
                exact Or.inr ⟨_, hB₂, Or.inl hcz, fun h => hz_notH2 h.1⟩
              · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                  List.mem_cons, List.not_mem_nil, or_false] at h2
                rcases h2 with rfl | rfl
                · exact Or.inr ⟨_, hB₂, Or.inl hcu, fun h => (sameOffComp_lt_and_notMem hc_lt hc_out hcu).2 h.1⟩
                · exact Or.inl ha_H'2
            rcases hbd1 with ⟨P₁, hP1_h, hzP1⟩ | ⟨P₁, hP1_l, hzP1⟩
            · exact hpath_misses_strip T₁ T₂ X₁ Y₁ X₂ Y₂ hP₁ hP₂ hIso₂ hpaths_disj hbanks_disj
                P₁ (List.mem_of_head? hP1_h) z hzP1 hzS2
            · exact hpath_misses_strip T₁ T₂ X₁ Y₁ X₂ Y₂ hP₁ hP₂ hIso₂ hpaths_disj hbanks_disj
                P₁ (List.mem_of_getLast? hP1_l) z hzP1 hzS2
          have ha_in_S1 : a ∈ (stripSubgraph S T₁ X₁ Y₁).verts :=
            isIsolatedTransaction_walk_stays_in hIso₁ w_va hv1 hav1
          exact hH'2_not_S1 a ha_H'2 ha_in_S1

/-- **Guard-avoidance pigeonhole (Lemma 10.6):**
Given a valid society `S`, a deletion set `Z : Finset ℕ` with `Z.card ≤ z`, `z + 1` pairwise
vertex-disjoint isolated planar strips `Q b` (`b : Fin (z + 1)`) in `deleteVertsSociety S Z`, and a
list `guards` of pairwise vertex-disjoint proper `S`-paths in `S.graph` that are vertex-disjoint
from all paths of every `Q b` and have both endpoints outside all boundaries `Xb b ∪ Yb b`, there
exists a block `b : Fin (z + 1)` whose strip subgraph in `deleteVertsSociety S Z` is completely
disjoint from all vertices of all guards. -/
theorem guard_avoidance_pigeonhole {S : Society} (_hS : S.IsValid)
    {Z : Finset ℕ} {z : ℕ} (hZ : Z.card ≤ z)
    (Q : Fin (z + 1) → Transaction) (Xb Yb : Fin (z + 1) → List ℕ)
    (hQP : ∀ b, IsPlanarWithSegments (deleteVertsSociety S Z) (Q b) (Xb b) (Yb b))
    (hQIso : ∀ b, IsIsolatedTransaction (deleteVertsSociety S Z) (Q b) (Xb b) (Yb b))
    (hQdisj : Pairwise fun b₁ b₂ =>
      Disjoint (stripSubgraph (deleteVertsSociety S Z) (Q b₁) (Xb b₁) (Yb b₁)).verts
               (stripSubgraph (deleteVertsSociety S Z) (Q b₂) (Xb b₂) (Yb b₂)).verts)
    (guards : List Path)
    (hguards_p : ∀ g ∈ guards,
      g.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      g.first ∈ S.sites ∧ g.last ∈ S.sites ∧ ∀ v ∈ g.inner, v ∉ S.sites)
    (hguards_disj : ∀ i j : Fin guards.length, i ≠ j →
      ∀ v ∈ guards[i].verts, v ∉ guards[j].verts)
    (hguards_miss_Q : ∀ g ∈ guards, ∀ b, ∀ P ∈ (Q b).paths,
      Disjoint {v | v ∈ g.verts} {v | v ∈ P.verts})
    (hguards_ends_out : ∀ g ∈ guards, ∀ b,
      g.first ∉ Xb b ∧ g.first ∉ Yb b ∧ g.last ∉ Xb b ∧ g.last ∉ Yb b) :
    ∃ b : Fin (z + 1), ∀ g ∈ guards, ∀ v ∈ g.verts,
      v ∉ (stripSubgraph (deleteVertsSociety S Z) (Q b) (Xb b) (Yb b)).verts := by
  classical
  let SZ := deleteVertsSociety S Z
  let stripV (b : Fin (z + 1)) : Set ℕ := (stripSubgraph SZ (Q b) (Xb b) (Yb b)).verts
  by_contra hall
  push Not at hall
  -- For every `b`, pick a guard index `gi b`, vertex index `ki b`, such that `(guards[gi b]).verts[ki b] ∈ stripV b`!
  have hhit_idx : ∀ b : Fin (z + 1), ∃ (gi : Fin guards.length) (k : ℕ) (hk : k < guards[gi].verts.length),
      guards[gi].verts[k]'hk ∈ stripV b := by
    intro b
    obtain ⟨g, hg, v, hvg, hvb⟩ := hall b
    rcases List.mem_iff_getElem.mp hg with ⟨gi, hgi, rfl⟩
    rcases List.mem_iff_getElem.mp hvg with ⟨k, hk, rfl⟩
    exact ⟨⟨gi, hgi⟩, k, hk, hvb⟩
  choose gi ki hki hhit using hhit_idx
  -- Helper: any vertex of a guard `g` lying in `stripV b` is NOT in `Z`!
  have hguard_in_strip_notZ : ∀ (b : Fin (z + 1)) (g : Path), g ∈ guards →
      ∀ v ∈ g.verts, v ∈ stripV b → v ∉ Z := by
    intro b g hg v hvg hvb hvZ
    have hgp := hguards_p g hg
    have hv_not_H' : v ∉ (stripBaseH' (Q b) (Xb b) (Yb b)).verts := by
      rintro (⟨P, hPm, hvP⟩ | hvXY)
      · exact Set.disjoint_left.mp (hguards_miss_Q g hg b P hPm) hvg hvP
      · have hvS : v ∈ S.sites := by
          rcases hvXY with h | h
          · exact isSegmentList_subset (hQP b).2.2.1 _ h
          · exact isSegmentList_subset (hQP b).2.2.2.1 _ h
        have hends := hguards_ends_out g hg b
        by_cases hf : v = g.first
        · subst hf; rcases hvXY with h | h <;> [exact hends.1 h; exact hends.2.1 h]
        · by_cases hl : v = g.last
          · subst hl; rcases hvXY with h | h <;> [exact hends.2.2.1 h; exact hends.2.2.2 h]
          · rcases List.mem_iff_getElem.mp hvg with ⟨k, hk, rfl⟩
            have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 => hf (by rw [← path_verts_zero' hgp.1.1]; congr 1)
            have hkl : k + 1 < g.verts.length := by
              by_contra hge; apply hl; rw [← path_verts_last' hgp.1.1]; congr 1; omega
            have hin : g.verts[k]'hk ∈ g.inner := by
              unfold Path.inner; rw [List.mem_iff_getElem]
              refine ⟨k - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
              rw [List.getElem_dropLast, List.getElem_tail]; congr 1; omega
            exact hgp.2.2.2 _ hin hvS
    rcases hvb with hvH' | ⟨B, hB, hvB, hvNotDel⟩
    · exact hv_not_H' hvH'
    · by_cases hvH : v ∈ (stripBaseH SZ (Q b)).verts
      · exact hv_not_H' (by by_contra hnot; exact hvNotDel ⟨hvH, hnot⟩)
      · rcases hB.1 with ⟨e, he, _, h1, h2, rfl⟩ | ⟨c, hc_lt, hc_out, ⟨j, u, a, hcu, haH, hj⟩, rfl⟩
        · rcases hvB with rfl | rfl <;> contradiction
        · have hcv : SameOffComp SZ.graph (stripBaseH SZ (Q b)) c v := by
            rcases hvB with h | ⟨h, _⟩
            · exact h
            · exact (hvH h).elim
          have hvu : SameOffComp SZ.graph (stripBaseH SZ (Q b)) v u :=
            sameOffComp_trans (sameOffComp_symm hcv) hcu
          -- Any vertex with an edge in `SZ.graph = deleteVertsGraph S.graph Z` cannot lie in `Z`!
          have hno_edge_Z : ∀ {x y : ℕ}, SZ.graph.adj.Adj x y → x ∉ Z := by
            intro x y ⟨_, e, he, hjoin⟩ hxZ
            simp only [SZ, deleteVertsSociety, deleteVertsGraph, List.mem_filter,
              Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at he
            rcases hjoin with ⟨rfl, _⟩ | ⟨_, rfl⟩
            · exact he.2.1 hxZ
            · exact he.2.2 hxZ
          cases hvu with
          | refl =>
            have hj_mem : SZ.graph.edge j ∈ SZ.graph.edges := List.getElem_mem j.2
            simp only [SZ, deleteVertsSociety, deleteVertsGraph, List.mem_filter,
              Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at hj_mem
            rcases hj with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hj_mem.2.1 (h1 ▸ hvZ)
            · exact hj_mem.2.2 (h2 ▸ hvZ)
          | @tail w _ _ hstep =>
            -- Walk from `v` has at least one step; inspect the FIRST step via `head`!
            have hvu' : Relation.ReflTransGen (OffCompAdj SZ.graph (stripBaseH SZ (Q b))) v u :=
              Relation.ReflTransGen.tail (by assumption) hstep
            cases hvu' using Relation.ReflTransGen.head_induction_on with
            | refl =>
              have hj_mem : SZ.graph.edge j ∈ SZ.graph.edges := List.getElem_mem j.2
              simp only [SZ, deleteVertsSociety, deleteVertsGraph, List.mem_filter,
                Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at hj_mem
              rcases hj with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hj_mem.2.1 (h1 ▸ hvZ)
              · exact hj_mem.2.2 (h2 ▸ hvZ)
            | head hs _ => exact hno_edge_Z hs.2.2.2.2 hvZ
  -- Helper: a contiguous `Z`-avoiding segment of guard `g` gives a walk in `SZ.graph` avoiding `boundaryPathsVerts (Q b)`.
  have hseg_stays : ∀ (b : Fin (z + 1)) (g : Path) (hg : g ∈ guards)
      (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi < g.verts.length)
      (hnoZ : ∀ t (ht : lo ≤ t ∧ t ≤ hi), g.verts[t]'(by omega) ∉ Z)
      (k : ℕ) (hk : lo ≤ k ∧ k ≤ hi) (hkin : g.verts[k]'(by omega) ∈ stripV b),
      ∀ t (ht : lo ≤ t ∧ t ≤ hi), g.verts[t]'(by omega) ∈ stripV b := by
    intro b g hg lo hi hlo hhi hnoZ k hk hkin t ht
    have hgp := (hguards_p g hg).1
    have hstep_adj : ∀ m (hm : lo ≤ m ∧ m < hi),
        SZ.graph.adj.Adj (g.verts[m]'(by omega)) (g.verts[m + 1]'(by omega)) := by
      intro m hm
      have he_lt : m < g.edges.length := by have := hgp.2.2.1; omega
      obtain ⟨hgm, _, hjoin⟩ := hgp.2.2.2.2 ⟨m, he_lt⟩
      rw [List.getD_eq_getElem _ _ (by omega : m < g.verts.length),
          List.getD_eq_getElem _ _ (by omega : m + 1 < g.verts.length)] at hjoin
      have hne : g.verts[m]'(by omega) ≠ g.verts[m + 1]'(by omega) := fun h => by
        have := (hgp.2.1.getElem_inj_iff).mp h; omega
      have he_in_SZ : S.graph.edge ⟨g.edges[m]'he_lt, hgm⟩ ∈ SZ.graph.edges := by
        simp only [SZ, deleteVertsSociety, deleteVertsGraph, List.mem_filter,
          Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]
        refine ⟨List.getElem_mem hgm, ?_, ?_⟩
        · rcases hjoin with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact h1 ▸ hnoZ m ⟨hm.1, by omega⟩
          · exact h1 ▸ hnoZ (m + 1) ⟨by omega, by omega⟩
        · rcases hjoin with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact h2 ▸ hnoZ (m + 1) ⟨by omega, by omega⟩
          · exact h2 ▸ hnoZ m ⟨hm.1, by omega⟩
      exact ⟨hne, S.graph.edge ⟨g.edges[m]'he_lt, hgm⟩, he_in_SZ, hjoin⟩
    have hwalk : ∀ a c (ha : lo ≤ a ∧ a ≤ hi) (hc : lo ≤ c ∧ c ≤ hi),
        ∃ w : SZ.graph.adj.Walk (g.verts[a]'(by omega)) (g.verts[c]'(by omega)),
          ∀ x ∈ w.support, x ∈ g.verts := by
      intro a c ha hc
      have hup : ∀ x y (hx : lo ≤ x) (hxy : x ≤ y) (hy : y ≤ hi),
          ∃ w : SZ.graph.adj.Walk (g.verts[x]'(by omega)) (g.verts[y]'(by omega)),
            ∀ q ∈ w.support, q ∈ g.verts := by
        intro x y hx hxy hy
        induction y with
        | zero =>
          have : x = 0 := by omega
          subst this; exact ⟨.nil, fun q hq => by simp at hq; subst hq; exact List.getElem_mem _⟩
        | succ y ih =>
          by_cases heq : x = y + 1
          · subst heq; exact ⟨.nil, fun q hq => by simp at hq; subst hq; exact List.getElem_mem _⟩
          · obtain ⟨w, hw⟩ := ih (by omega) (by omega)
            refine ⟨w.append (.cons (hstep_adj y ⟨by omega, by omega⟩) .nil), fun q hq => ?_⟩
            rcases mem_support_append hq with h1 | h2
            · exact hw q h1
            · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                List.mem_cons, List.not_mem_nil, or_false] at h2
              rcases h2 with rfl | rfl <;> exact List.getElem_mem _
      by_cases hle : a ≤ c
      · exact hup a c ha.1 hle hc.2
      · obtain ⟨w, hw⟩ := hup c a hc.1 (by omega) ha.2
        exact ⟨w.reverse, fun q hq => hw q (by rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hq; exact hq)⟩
    obtain ⟨w, hw⟩ := hwalk k t hk ht
    have hav : ∀ x ∈ w.support, x ∉ boundaryPathsVerts (Q b) := by
      intro x hx hbd
      have hxg := hw x hx
      rcases hbd with ⟨P, hP, hxP⟩ | ⟨P, hP, hxP⟩
      · exact Set.disjoint_left.mp (hguards_miss_Q g hg b P (List.mem_of_head? hP)) hxg hxP
      · exact Set.disjoint_left.mp (hguards_miss_Q g hg b P (List.mem_of_getLast? hP)) hxg hxP
    exact isIsolatedTransaction_walk_stays_in (hQIso b) w hkin hav
  -- For each `b`, there MUST be a `Z`-vertex on `guards[gi b]` strictly BEFORE `ki b`!
  have hprev_Z : ∀ b : Fin (z + 1), ∃ j : ℕ, ∃ hj : j < ki b,
      guards[gi b].verts[j]'(by have := hki b; omega) ∈ Z ∧
      ∀ t (ht : j < t ∧ t ≤ ki b), guards[gi b].verts[t]'(by have := hki b; omega) ∉ Z := by
    intro b
    let g := guards[gi b]
    have hg : g ∈ guards := List.getElem_mem (gi b).2
    have hki_b : ki b < g.verts.length := hki b
    have hnot_all : ¬ (∀ t (ht : t ≤ ki b), g.verts[t]'(by omega) ∉ Z) := by
      intro hall_noZ
      have h0_in : g.verts[0]'(by omega) ∈ stripV b :=
        hseg_stays b g hg 0 (ki b) (Nat.zero_le _) hki_b
          (fun t ht => hall_noZ t ht.2) (ki b) ⟨Nat.zero_le _, le_rfl⟩ (hhit b) 0 ⟨le_rfl, Nat.zero_le _⟩
      rw [path_verts_zero' (hguards_p g hg).1.1] at h0_in
      have hXY := stripSubgraph_sites_subset (hQP b) h0_in (hguards_p g hg).2.1
      have hends := hguards_ends_out g hg b
      rcases hXY with h | h
      · exact hends.1 h
      · exact hends.2.1 h
    push Not at hnot_all
    -- Pick the LARGEST `j ≤ ki b` with `g.verts[j] ∈ Z`!
    let S_j : Finset ℕ := (Finset.range (ki b)).filter fun j =>
      ∃ hj : j < g.verts.length, g.verts[j]'hj ∈ Z
    have hSj_ne : S_j.Nonempty := by
      rcases hnot_all with ⟨j, hjle, hjZ⟩
      have hj_ne : j ≠ ki b := fun heq =>
        hguard_in_strip_notZ b g hg _ (List.getElem_mem hki_b) (hhit b) (heq ▸ hjZ)
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hjZ⟩⟩
    let jmax := S_j.max' hSj_ne
    have hjmax_mem : jmax ∈ S_j := Finset.max'_mem S_j hSj_ne
    have hjmax_lt : jmax < ki b := Finset.mem_range.mp (Finset.mem_filter.mp hjmax_mem).1
    have hjmax_Z : g.verts[jmax]'(by omega) ∈ Z :=
      (Finset.mem_filter.mp hjmax_mem).2.choose_spec
    refine ⟨jmax, hjmax_lt, hjmax_Z, fun t ht htZ => ?_⟩
    have ht_ne : t ≠ ki b := fun heq =>
      hguard_in_strip_notZ b g hg _ (List.getElem_mem hki_b) (hhit b) (heq ▸ htZ)
    have ht_in : t ∈ S_j := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by omega, htZ⟩
    have hle := Finset.le_max' S_j t ht_in
    omega
  choose jZ hjZ_lt hjZ_mem hjZ_clear using hprev_Z
  -- The map `b ↦ ⟨guards[gi b].verts[jZ b], hjZ_mem b⟩ : Z` is INJECTIVE!
  let f : Fin (z + 1) → Z := fun b => ⟨guards[gi b].verts[jZ b]'(by have := hki b; have := hjZ_lt b; omega), hjZ_mem b⟩
  have hf_inj : Function.Injective f := by
    intro b₁ b₂ heq
    by_contra hne
    have hveq : guards[gi b₁].verts[jZ b₁]'(by have := hki b₁; have := hjZ_lt b₁; omega) =
        guards[gi b₂].verts[jZ b₂]'(by have := hki b₂; have := hjZ_lt b₂; omega) :=
      congrArg Subtype.val heq
    have hgi_eq : gi b₁ = gi b₂ := by
      by_contra hne_g
      have h1m : guards[gi b₁].verts[jZ b₁]'(by have := hki b₁; have := hjZ_lt b₁; omega) ∈ guards[gi b₁].verts :=
        List.getElem_mem _
      have h2m : guards[gi b₂].verts[jZ b₂]'(by have := hki b₂; have := hjZ_lt b₂; omega) ∈ guards[gi b₂].verts :=
        List.getElem_mem _
      exact hguards_disj (gi b₁) (gi b₂) hne_g _ h1m (hveq ▸ h2m)
    have hglen : guards[gi b₁].verts.length = guards[gi b₂].verts.length :=
      congrArg (fun x => guards[x].verts.length) hgi_eq
    have hj_eq : jZ b₁ = jZ b₂ := by
      have hgnd := (hguards_p guards[gi b₁] (List.getElem_mem (gi b₁).2)).1.2.1
      have hcong : ∀ (l₁ l₂ : List ℕ) (i : ℕ) (h1 : i < l₁.length) (h2 : i < l₂.length),
          l₁ = l₂ → l₁[i]'h1 = l₂[i]'h2 := by rintro _ _ _ _ _ rfl; rfl
      have hveq' : guards[gi b₁].verts[jZ b₁]'(by have := hki b₁; have := hjZ_lt b₁; omega) =
          guards[gi b₁].verts[jZ b₂]'(by have := hki b₂; have := hjZ_lt b₂; omega) :=
        hveq.trans (hcong _ _ (jZ b₂) _ _ (congrArg (fun x => guards[x].verts) hgi_eq.symm))
      exact (hgnd.getElem_inj_iff).mp hveq'
    -- Vertex `jZ b₁ + 1` lies in BOTH `stripV b₁` and `stripV b₂`!
    have h1_in : guards[gi b₁].verts[jZ b₁ + 1]'(by have := hki b₁; have := hjZ_lt b₁; omega) ∈ stripV b₁ :=
      hseg_stays b₁ guards[gi b₁] (List.getElem_mem (gi b₁).2) (jZ b₁ + 1) (ki b₁)
        (by have := hjZ_lt b₁; omega) (hki b₁)
        (fun t ht => hjZ_clear b₁ t ⟨by omega, ht.2⟩) (ki b₁) ⟨by have := hjZ_lt b₁; omega, le_rfl⟩
        (hhit b₁) (jZ b₁ + 1) ⟨le_rfl, by have := hjZ_lt b₁; omega⟩
    have h2_in : guards[gi b₂].verts[jZ b₂ + 1]'(by have := hki b₂; have := hjZ_lt b₂; omega) ∈ stripV b₂ :=
      hseg_stays b₂ guards[gi b₂] (List.getElem_mem (gi b₂).2) (jZ b₂ + 1) (ki b₂)
        (by have := hjZ_lt b₂; omega) (hki b₂)
        (fun t ht => hjZ_clear b₂ t ⟨by omega, ht.2⟩) (ki b₂) ⟨by have := hjZ_lt b₂; omega, le_rfl⟩
        (hhit b₂) (jZ b₂ + 1) ⟨le_rfl, by have := hjZ_lt b₂; omega⟩
    have hsame : guards[gi b₁].verts[jZ b₁ + 1]'(by have := hki b₁; have := hjZ_lt b₁; omega) =
        guards[gi b₂].verts[jZ b₂ + 1]'(by have := hki b₂; have := hjZ_lt b₂; omega) := by
      have hcong : ∀ (l₁ l₂ : List ℕ) (i₁ i₂ : ℕ) (h1 : i₁ < l₁.length) (h2 : i₂ < l₂.length),
          l₁ = l₂ → i₁ = i₂ → l₁[i₁]'h1 = l₂[i₂]'h2 := by rintro _ _ _ _ _ _ rfl rfl; rfl
      exact hcong _ _ _ _ _ _ (congrArg (fun x => guards[x].verts) hgi_eq) (by omega)
    exact Set.disjoint_left.mp (hQdisj hne) h1_in (hsame ▸ h2_in)
  have hcard := Fintype.card_le_of_injective f hf_inj
  simp only [Fintype.card_fin, Fintype.card_coe] at hcard
  omega

end

end Wall

end MinorDecomp
