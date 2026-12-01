module

public import MinorDecomp.Nest.Lemma107LetterHyp
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sublists

/-!
# Crosscap Strip Helpers (`[GSW, Section 3.2]` and Lemma 10.6)

This file develops the strip-subgraph, strip-society, isolation, disjointness, and guard-avoidance
results for crosscap transactions (`IsCrosscapWithSegments`, imported from
`MinorDecomp/Nest/Lemma107LetterHyp.lean`).

Key structural facts verified here (paper Section 10):
* `stripBaseH'`, `stripInnerCore`, `IsStripBridge`, `stripSubgraph`, and `IsIsolatedTransaction`
  depend only on the unordered membership `v ∈ X ∨ v ∈ Y`, so reversing `Y` leaves all of them
  unchanged (`stripSubgraph_reverse_Y`).
* The strip society of a crosscap transaction `(T, X, Y)` has boundary `X ++ Y.reverse` (reading
  `X` in path order and `Y` in reverse path order), so its flatness is
  `IsFlatTransaction S T X Y.reverse`.
* `stripSubgraph_isSubgraphOf_cc`, `stripSociety_rev_isValid_cc`,
  `isFlatTransaction_rev_iff_no_properCross_cc`, `isIsolatedTransaction_of_bridges_stay_in_H'_cc`,
  `stripSubgraph_sites_subset_cc`, `disjoint_stripSubgraphs_cc`, and
  `guard_avoidance_pigeonhole_cc`.
-/

namespace MinorDecomp

namespace Wall

/-! ## Private path and walk helpers -/

private lemma cc_path_first_mem {P : Path} (hne : P.verts ≠ []) : P.first ∈ P.verts := by
  cases hp : P.verts with
  | nil => exact (hne hp).elim
  | cons a as => simp [Path.first, hp]

private lemma cc_path_verts_zero {P : Path} (hne : P.verts ≠ []) :
    P.verts[0]'(List.length_pos_of_ne_nil hne) = P.first := by
  have h0 : ∀ (l : List ℕ) (hl : l ≠ []), l[0]'(List.length_pos_of_ne_nil hl) = l.headD 0 := by
    intro l hl; cases l with | nil => exact (hl rfl).elim | cons a as => rfl
  exact h0 P.verts hne

private lemma cc_path_verts_last {P : Path} (hne : P.verts ≠ []) :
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

private lemma cc_mem_support_append {G : SimpleGraph ℕ} {u v w x : ℕ}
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

private lemma cc_path_walk_between {G : Graph} {P : Path}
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
        rcases cc_mem_support_append hz with h | h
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

private lemma cc_sameOffComp_walk {G : Graph} {H : Subgraph} {c u : ℕ}
    (hc_out : c ∉ H.verts) (h : SameOffComp G H c u) :
    ∃ w : G.adj.Walk c u, ∀ z ∈ w.support, z ∉ H.verts := by
  induction h with
  | refl => exact ⟨.nil, fun z hz => by simp at hz; subst hz; exact hc_out⟩
  | tail _ hstep ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w.append (.cons hstep.2.2.2.2 .nil), fun z hz => ?_⟩
    rcases cc_mem_support_append hz with h1 | h2
    · exact hw z h1
    · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl
      · exact hstep.2.2.1
      · exact hstep.2.2.2.1

/-! ## Invariance of strip subgraph and isolation under reversing `Y` -/

public section

lemma stripBaseH'_reverse_Y (T : Transaction) (X Y : List ℕ) :
    stripBaseH' T X Y.reverse = stripBaseH' T X Y := by
  unfold stripBaseH'
  congr 1
  ext v
  simp [List.mem_reverse]

lemma stripInnerCore_reverse_Y (T : Transaction) (X Y : List ℕ) :
    stripInnerCore T X Y.reverse = stripInnerCore T X Y := by
  unfold stripInnerCore
  rw [stripBaseH'_reverse_Y]

lemma isStripBridge_reverse_Y (S : Society) (T : Transaction) (X Y : List ℕ) (B : Subgraph) :
    IsStripBridge S T X Y.reverse B ↔ IsStripBridge S T X Y B := by
  unfold IsStripBridge
  rw [stripInnerCore_reverse_Y]

lemma stripSubgraph_reverse_Y (S : Society) (T : Transaction) (X Y : List ℕ) :
    stripSubgraph S T X Y.reverse = stripSubgraph S T X Y := by
  unfold stripSubgraph trimBridge
  simp only [stripBaseH'_reverse_Y, isStripBridge_reverse_Y]

/-! ## Basic strip validity and characterization for crosscap transactions -/

/-- `stripBaseH' T X Y` is a valid subgraph of `S.graph` for any crosscap transaction. -/
theorem stripBaseH'_isSubgraphOf_cc {S : Society} (hS : S.IsValid) {T : Transaction}
    {X Y : List ℕ} (hC : IsCrosscapWithSegments S T X Y) :
    (stripBaseH' T X Y).IsSubgraphOf S.graph := by
  refine ⟨?_, ?_⟩
  · intro v hv
    rcases hv with ⟨P, hP_mem, hvP⟩ | hvXY
    · exact (hC.1.1 P hP_mem).1.2.2.2.1 v hvP
    · rcases hvXY with hvX | hvY
      · exact hS.2.2 v (isSegmentList_subset hC.2.2.1 v hvX)
      · exact hS.2.2 v (isSegmentList_subset hC.2.2.2.1 v hvY)
  · intro e ⟨P, hP_mem, heP⟩
    have hPp := (hC.1.1 P hP_mem).1
    rcases List.mem_iff_getElem.mp heP with ⟨i, hi, rfl⟩
    obtain ⟨hlt, _, hjoins⟩ := hPp.2.2.2.2 ⟨i, hi⟩
    have hlen := hPp.2.2.1
    have h1 : P.verts.getD i 0 ∈ P.verts := by
      rw [List.getD_eq_getElem _ _ (by omega : i < P.verts.length)]
      exact List.getElem_mem (by omega)
    have h2 : P.verts.getD (i + 1) 0 ∈ P.verts := by
      rw [List.getD_eq_getElem _ _ (by omega : i + 1 < P.verts.length)]
      exact List.getElem_mem (by omega)
    refine ⟨hlt, ?_, ?_⟩
    · rcases hjoins with ⟨ha, _⟩ | ⟨ha, _⟩
      · exact Or.inl ⟨P, hP_mem, ha ▸ h1⟩
      · exact Or.inl ⟨P, hP_mem, ha ▸ h2⟩
    · rcases hjoins with ⟨_, hb⟩ | ⟨_, hb⟩
      · exact Or.inl ⟨P, hP_mem, hb ▸ h2⟩
      · exact Or.inl ⟨P, hP_mem, hb ▸ h1⟩

/-- The strip subgraph `stripSubgraph S T X Y` is a valid subgraph of `S.graph`. -/
theorem stripSubgraph_isSubgraphOf_cc {S : Society} (hS : S.IsValid) {T : Transaction}
    {X Y : List ℕ} (hC : IsCrosscapWithSegments S T X Y) :
    (stripSubgraph S T X Y).IsSubgraphOf S.graph := by
  have hH := stripBaseH_isSubgraphOf hS hC.1
  have hH' := stripBaseH'_isSubgraphOf_cc hS hC
  refine ⟨?_, ?_⟩
  · intro v hv
    rcases hv with hvH' | ⟨B, hB, hvB⟩
    · exact hH'.1 v hvH'
    · exact (hB.1.isSubgraphOf hS.1 hH).1 v hvB.1
  · intro e he
    rcases he with heH' | ⟨B, hB, _, hlt, h1, h2⟩
    · obtain ⟨hlt, h1, h2⟩ := hH'.2 e heH'
      exact ⟨hlt, Or.inl h1, Or.inl h2⟩
    · exact ⟨hlt, Or.inr ⟨B, hB, h1⟩, Or.inr ⟨B, hB, h2⟩⟩

/-- The crosscap strip society `stripSociety S T X Y.reverse` (boundary `X ++ Y.reverse`) is a valid
society. -/
theorem stripSociety_rev_isValid_cc {S : Society} (hS : S.IsValid) {T : Transaction}
    {X Y : List ℕ} (hC : IsCrosscapWithSegments S T X Y) :
    (stripSociety S T X Y.reverse).IsValid := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    simp only [stripSociety, List.mem_filterMap, List.mem_finRange, true_and] at he
    rcases he with ⟨j, hj⟩
    split_ifs at hj with hdec
    simp only [Option.some.injEq] at hj
    rw [← hj]
    exact hS.1 (S.graph.edge j) (List.getElem_mem j.2)
  · rw [stripSociety, List.nodup_append]
    refine ⟨isSegmentList_nodup hS.2.1 hC.2.2.1,
      List.nodup_reverse.mpr (isSegmentList_nodup hS.2.1 hC.2.2.2.1), ?_⟩
    intro x hx y hy hxy
    exact Set.disjoint_left.mp hC.2.2.2.2.1 hx (hxy ▸ List.mem_reverse.mp hy)
  · intro v hv
    simp only [stripSociety, List.mem_append, List.mem_reverse] at hv
    rcases hv with hvX | hvY
    · exact hS.2.2 v (isSegmentList_subset hC.2.2.1 v hvX)
    · exact hS.2.2 v (isSegmentList_subset hC.2.2.2.1 v hvY)

/-- **Flatness via Lemma 8.3 for a crosscap transaction:**
A crosscap transaction `T` (with end segments `X, Y`) in a valid society `S` is flat on the strip
boundary `X ++ Y.reverse` if and only if `stripSociety S T X Y.reverse` has no proper cross. -/
theorem isFlatTransaction_rev_iff_no_properCross_cc {S : Society} (hS : S.IsValid)
    {T : Transaction} {X Y : List ℕ} (hC : IsCrosscapWithSegments S T X Y) :
    IsFlatTransaction S T X Y.reverse ↔ ¬ (stripSociety S T X Y.reverse).HasProperCross :=
  lemma_8_3_iff (stripSociety_rev_isValid_cc hS hC)

/-- Bridge characterization of isolated crosscap transactions. -/
theorem isIsolatedTransaction_of_bridges_stay_in_H'_cc {S : Society} (hS : S.IsValid)
    {T : Transaction} {X Y : List ℕ} (hC : IsCrosscapWithSegments S T X Y)
    (hbridges : ∀ B, IsStripBridge S T X Y B →
      bridgeAttachments (stripBaseH S T) B ⊆ (stripBaseH' T X Y).verts)
    (hchords : ∀ (j : Fin S.graph.m) (u v : ℕ), Joins (S.graph.edge j) u v →
      u ∈ stripInnerCore T X Y → v ∈ (stripBaseH S T).verts → v ∈ (stripBaseH' T X Y).verts) :
    IsIsolatedTransaction S T X Y := by
  intro j u v hjoins ⟨huG₁, huNotBd⟩
  have hH'_sub_H : (stripBaseH' T X Y).verts ⊆ (stripBaseH S T).verts := fun x hx => by
    rcases hx with hxP | (hxX | hxY)
    · exact Or.inl hxP
    · exact Or.inr (isSegmentList_subset hC.2.2.1 x hxX)
    · exact Or.inr (isSegmentList_subset hC.2.2.2.1 x hxY)
  have hlt := hS.1 (S.graph.edge j) (List.getElem_mem j.2)
  have hv_lt : v < S.graph.n := by rcases hjoins with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> [exact hlt.2; exact hlt.1]
  have hu_lt : u < S.graph.n := by rcases hjoins with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact hlt.1; exact hlt.2]
  by_cases huv : u = v
  · exact huv ▸ huG₁
  · have hadj : S.graph.adj.Adj u v := ⟨huv, S.graph.edge j, List.getElem_mem j.2, hjoins⟩
    rcases huG₁ with huH' | ⟨B, hB, huB, huNotDel⟩
    · by_cases hvH : v ∈ (stripBaseH S T).verts
      · exact Or.inl (hchords j u v hjoins ⟨huH', huNotBd⟩ hvH)
      · let B := compBridge S.graph (stripBaseH S T) v
        have hB_br : IsHBridge S.graph (stripBaseH S T) B :=
          Or.inr ⟨v, hv_lt, hvH, ⟨j, v, u, sameOffComp_refl _ _ v, hH'_sub_H huH', hjoins.symm⟩, rfl⟩
        have hu_att : u ∈ bridgeAttachments (stripBaseH S T) B :=
          ⟨Or.inr ⟨hH'_sub_H huH', j, v, sameOffComp_refl _ _ v, hjoins.symm⟩, hH'_sub_H huH'⟩
        have hB_strip : IsStripBridge S T X Y B := ⟨hB_br, ⟨u, hu_att, ⟨huH', huNotBd⟩⟩⟩
        exact Or.inr ⟨B, hB_strip, Or.inl (sameOffComp_refl _ _ v), fun h => hvH h.1⟩
    · by_cases huH : u ∈ (stripBaseH S T).verts
      · have huH' : u ∈ (stripBaseH' T X Y).verts := by
          by_contra hnot; exact huNotDel ⟨huH, hnot⟩
        by_cases hvH : v ∈ (stripBaseH S T).verts
        · exact Or.inl (hchords j u v hjoins ⟨huH', huNotBd⟩ hvH)
        · let B₂ := compBridge S.graph (stripBaseH S T) v
          have hB₂_br : IsHBridge S.graph (stripBaseH S T) B₂ :=
            Or.inr ⟨v, hv_lt, hvH, ⟨j, v, u, sameOffComp_refl _ _ v, huH, hjoins.symm⟩, rfl⟩
          have hu_att : u ∈ bridgeAttachments (stripBaseH S T) B₂ :=
            ⟨Or.inr ⟨huH, j, v, sameOffComp_refl _ _ v, hjoins.symm⟩, huH⟩
          have hB₂_strip : IsStripBridge S T X Y B₂ := ⟨hB₂_br, ⟨u, hu_att, ⟨huH', huNotBd⟩⟩⟩
          exact Or.inr ⟨B₂, hB₂_strip, Or.inl (sameOffComp_refl _ _ v), fun h => hvH h.1⟩
      · rcases hB.1 with ⟨e, he, _, h1, h2, rfl⟩ | ⟨c, hc_lt, hc_out, _, rfl⟩
        · rcases huB with rfl | rfl <;> contradiction
        · have hcu : SameOffComp S.graph (stripBaseH S T) c u := by
            rcases huB with h | ⟨h, _⟩
            · exact h
            · exact absurd h huH
          by_cases hvH : v ∈ (stripBaseH S T).verts
          · have hv_att : v ∈ bridgeAttachments (stripBaseH S T) (compBridge S.graph (stripBaseH S T) c) :=
              ⟨Or.inr ⟨hvH, j, u, hcu, hjoins⟩, hvH⟩
            exact Or.inl (hbridges _ hB hv_att)
          · have hcv : SameOffComp S.graph (stripBaseH S T) c v :=
              Relation.ReflTransGen.tail hcu ⟨hu_lt, hv_lt, huH, hvH, hadj⟩
            exact Or.inr ⟨_, hB, Or.inl hcv, fun h => hvH h.1⟩

/-! ## Society vertices containment, disjoint strips, and guard-avoidance pigeonhole -/

/-- Every society vertex belonging to `stripSubgraph S T X Y` lies in `X ∪ Y`. -/
theorem stripSubgraph_sites_subset_cc {S : Society} {T : Transaction} {X Y : List ℕ}
    (hC : IsCrosscapWithSegments S T X Y) {v : ℕ}
    (hv : v ∈ (stripSubgraph S T X Y).verts) (hvS : v ∈ S.sites) :
    v ∈ X ∨ v ∈ Y := by
  have hFromH' : v ∈ (stripBaseH' T X Y).verts → v ∈ X ∨ v ∈ Y := by
    intro hvH'
    rcases hvH' with ⟨P, hPm, hvP⟩ | hvXY
    · have hPp := hC.1.1 P hPm
      by_cases hf : v = P.first
      · subst hf
        rcases List.mem_iff_getElem.mp hPm with ⟨i, hi, rfl⟩
        rcases hC.2.2.2.2.2.2 with ⟨xs, ys, hxs, hys, hends, hsubX, hsubY⟩
        rcases hends ⟨i, hi⟩ with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl (hsubX.subset (h1 ▸ List.getElem_mem _))
        · exact Or.inr (hsubY.subset (h1 ▸ List.getElem_mem _))
      · by_cases hl : v = P.last
        · subst hl
          rcases List.mem_iff_getElem.mp hPm with ⟨i, hi, rfl⟩
          rcases hC.2.2.2.2.2.2 with ⟨xs, ys, hxs, hys, hends, hsubX, hsubY⟩
          rcases hends ⟨i, hi⟩ with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact Or.inr (hsubY.subset (h2 ▸ List.getElem_mem _))
          · exact Or.inl (hsubX.subset (h2 ▸ List.getElem_mem _))
        · exfalso
          rcases List.mem_iff_getElem.mp hvP with ⟨k, hk, rfl⟩
          have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 => hf (by
            rw [← cc_path_verts_zero hPp.1.1]; congr 1)
          have hkl : k + 1 < P.verts.length := by
            by_contra hge
            apply hl; rw [← cc_path_verts_last hPp.1.1]; congr 1; omega
          have hin : P.verts[k]'hk ∈ P.inner := by
            unfold Path.inner; rw [List.mem_iff_getElem]
            refine ⟨k - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
            rw [List.getElem_dropLast, List.getElem_tail]; congr 1; omega
          exact hPp.2 _ hin hvS
    · exact hvXY
  rcases hv with hvH' | ⟨_, _, _, hvNotDel⟩
  · exact hFromH' hvH'
  · exact hFromH' (by by_contra hnot; exact hvNotDel ⟨Or.inr hvS, hnot⟩)

/-- **Disjointness of isolated crosscap strips (Lemma 10.6):**
Two isolated crosscap transactions `T₁, T₂` in a valid society `S` whose paths are pairwise
vertex-disjoint and whose boundary segments `X₁ ++ Y₁` and `X₂ ++ Y₂` are disjoint have pairwise
vertex-disjoint strip subgraphs. -/
theorem disjoint_stripSubgraphs_cc {S : Society} (hS : S.IsValid) {T₁ T₂ : Transaction}
    {X₁ Y₁ X₂ Y₂ : List ℕ}
    (hC₁ : IsCrosscapWithSegments S T₁ X₁ Y₁) (hC₂ : IsCrosscapWithSegments S T₂ X₂ Y₂)
    (hIso₁ : IsIsolatedTransaction S T₁ X₁ Y₁) (hIso₂ : IsIsolatedTransaction S T₂ X₂ Y₂)
    (hpaths_disj : ∀ P₁ ∈ T₁.paths, ∀ P₂ ∈ T₂.paths, Disjoint {v | v ∈ P₁.verts} {v | v ∈ P₂.verts})
    (hbanks_disj : Disjoint {v | v ∈ X₁ ∨ v ∈ Y₁} {v | v ∈ X₂ ∨ v ∈ Y₂}) :
    Disjoint (stripSubgraph S T₁ X₁ Y₁).verts (stripSubgraph S T₂ X₂ Y₂).verts := by
  have hpath_misses_strip : ∀ (Ta Tb : Transaction) (Xa Ya Xb Yb : List ℕ),
      IsCrosscapWithSegments S Ta Xa Ya → IsCrosscapWithSegments S Tb Xb Yb →
      IsIsolatedTransaction S Tb Xb Yb →
      (∀ Pa ∈ Ta.paths, ∀ Pb ∈ Tb.paths, Disjoint {v | v ∈ Pa.verts} {v | v ∈ Pb.verts}) →
      Disjoint {v | v ∈ Xa ∨ v ∈ Ya} {v | v ∈ Xb ∨ v ∈ Yb} →
      ∀ Pa ∈ Ta.paths, ∀ v ∈ Pa.verts, v ∉ (stripSubgraph S Tb Xb Yb).verts := by
    intro Ta Tb Xa Ya Xb Yb hCa hCb hIsob hpd hbd Pa hPam v hvPa hvSb
    have hPap := (hCa.1.1 Pa hPam).1
    have hf_in_XYa : Pa.first ∈ Xa ∨ Pa.first ∈ Ya := by
      rcases List.mem_iff_getElem.mp hPam with ⟨i, hi, rfl⟩
      rcases hCa.2.2.2.2.2.2 with ⟨xs, ys, hxs, hys, hends, hsubX, hsubY⟩
      rcases hends ⟨i, hi⟩ with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl (hsubX.subset (h1 ▸ List.getElem_mem _))
      · exact Or.inr (hsubY.subset (h1 ▸ List.getElem_mem _))
    have hf_site : Pa.first ∈ S.sites := by
      rcases hf_in_XYa with h | h
      · exact isSegmentList_subset hCa.2.2.1 _ h
      · exact isSegmentList_subset hCa.2.2.2.1 _ h
    have hf_not_Sb : Pa.first ∉ (stripSubgraph S Tb Xb Yb).verts := fun h =>
      Set.disjoint_left.mp hbd hf_in_XYa (stripSubgraph_sites_subset_cc hCb h hf_site)
    obtain ⟨w, hw⟩ := cc_path_walk_between hPap hvPa (cc_path_first_mem hPap.1)
    have hav : ∀ z ∈ w.support, z ∉ boundaryPathsVerts Tb := by
      intro z hz hbd_z
      have hzPa := hw z hz
      rcases hbd_z with ⟨Pb, hPb_h, hzPb⟩ | ⟨Pb, hPb_l, hzPb⟩
      · exact Set.disjoint_left.mp (hpd Pa hPam Pb (List.mem_of_head? hPb_h)) hzPa hzPb
      · exact Set.disjoint_left.mp (hpd Pa hPam Pb (List.mem_of_getLast? hPb_l)) hzPa hzPb
    exact hf_not_Sb (isIsolatedTransaction_walk_stays_in hIsob w hvSb hav)
  rw [Set.disjoint_left]
  intro v hv1 hv2
  have hH'2_not_S1 : ∀ u ∈ (stripBaseH' T₂ X₂ Y₂).verts, u ∉ (stripSubgraph S T₁ X₁ Y₁).verts := by
    intro u hu hu1
    rcases hu with ⟨P₂, hP2m, huP2⟩ | huXY2
    · exact hpath_misses_strip T₂ T₁ X₂ Y₂ X₁ Y₁ hC₂ hC₁ hIso₁
        (fun P₂ h2 P₁ h1 => (hpaths_disj P₁ h1 P₂ h2).symm) hbanks_disj.symm P₂ hP2m u huP2 hu1
    · have huS : u ∈ S.sites := by
        rcases huXY2 with h | h
        · exact isSegmentList_subset hC₂.2.2.1 _ h
        · exact isSegmentList_subset hC₂.2.2.2.1 _ h
      exact Set.disjoint_left.mp hbanks_disj (stripSubgraph_sites_subset_cc hC₁ hu1 huS) huXY2
  rcases hv2 with hvH'2 | ⟨B₂, hB₂, hvB2, hvNotDel2⟩
  · exact hH'2_not_S1 v hvH'2 hv1
  · by_cases hvH2 : v ∈ (stripBaseH S T₂).verts
    · exact hH'2_not_S1 v (by by_contra hnot; exact hvNotDel2 ⟨hvH2, hnot⟩) hv1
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
        · obtain ⟨w_vu, hw_vu⟩ := cc_sameOffComp_walk (sameOffComp_lt_and_notMem hc_lt hc_out hcv).2
            (sameOffComp_trans (sameOffComp_symm hcv) hcu)
          have hua_ne : u ≠ a := fun h => (sameOffComp_lt_and_notMem hc_lt hc_out hcu).2 (h ▸ ha_att.2)
          have hua_adj : S.graph.adj.Adj u a := ⟨hua_ne, S.graph.edge j, List.getElem_mem j.2, hjoin⟩
          let w_va : S.graph.adj.Walk v a := w_vu.append (.cons hua_adj .nil)
          have hav1 : ∀ z ∈ w_va.support, z ∉ boundaryPathsVerts T₁ := by
            intro z hz hbd1
            have hzS2 : z ∈ (stripSubgraph S T₂ X₂ Y₂).verts := by
              rcases cc_mem_support_append hz with h1 | h2
              · have hz_notH2 := hw_vu z h1
                have hvz : ∀ {x y : ℕ} (p : S.graph.adj.Walk x y),
                    SameOffComp S.graph (stripBaseH S T₂) c x →
                    (∀ q ∈ p.support, q ∉ (stripBaseH S T₂).verts) →
                    ∀ q ∈ p.support, SameOffComp S.graph (stripBaseH S T₂) c q := by
                  intro x y p
                  induction p with
                  | nil => intro hcx _ q hq; simp at hq; subst hq; exact hcx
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
                exact Or.inr ⟨_, hB₂, Or.inl (hvz w_vu hcv hw_vu z h1), fun h => hz_notH2 h.1⟩
              · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                  List.mem_cons, List.not_mem_nil, or_false] at h2
                rcases h2 with rfl | rfl
                · exact Or.inr ⟨_, hB₂, Or.inl hcu, fun h => (sameOffComp_lt_and_notMem hc_lt hc_out hcu).2 h.1⟩
                · exact Or.inl ha_H'2
            rcases hbd1 with ⟨P₁, hP1_h, hzP1⟩ | ⟨P₁, hP1_l, hzP1⟩
            · exact hpath_misses_strip T₁ T₂ X₁ Y₁ X₂ Y₂ hC₁ hC₂ hIso₂ hpaths_disj hbanks_disj
                P₁ (List.mem_of_head? hP1_h) z hzP1 hzS2
            · exact hpath_misses_strip T₁ T₂ X₁ Y₁ X₂ Y₂ hC₁ hC₂ hIso₂ hpaths_disj hbanks_disj
                P₁ (List.mem_of_getLast? hP1_l) z hzP1 hzS2
          have ha_in_S1 : a ∈ (stripSubgraph S T₁ X₁ Y₁).verts :=
            isIsolatedTransaction_walk_stays_in hIso₁ w_va hv1 hav1
          exact hH'2_not_S1 a ha_H'2 ha_in_S1

/-- **Guard-avoidance pigeonhole for crosscap strips (Lemma 10.6):**
Among `z + 1` pairwise vertex-disjoint isolated crosscap strips in `deleteVertsSociety S Z`
(`|Z| ≤ z`), at least one strip avoids every vertex of any family of pairwise vertex-disjoint
proper `S`-paths (`guards`) in `S.graph` that miss all transaction paths and have both ends
outside all boundaries. -/
theorem guard_avoidance_pigeonhole_cc {S : Society} (_hS : S.IsValid)
    {Z : Finset ℕ} {z : ℕ} (hZ : Z.card ≤ z)
    (Q : Fin (z + 1) → Transaction) (Xb Yb : Fin (z + 1) → List ℕ)
    (hQC : ∀ b, IsCrosscapWithSegments (deleteVertsSociety S Z) (Q b) (Xb b) (Yb b))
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
  have hhit_idx : ∀ b : Fin (z + 1), ∃ (gi : Fin guards.length) (k : ℕ) (hk : k < guards[gi].verts.length),
      guards[gi].verts[k]'hk ∈ stripV b := by
    intro b
    obtain ⟨g, hg, v, hvg, hvb⟩ := hall b
    rcases List.mem_iff_getElem.mp hg with ⟨gi, hgi, rfl⟩
    rcases List.mem_iff_getElem.mp hvg with ⟨k, hk, rfl⟩
    exact ⟨⟨gi, hgi⟩, k, hk, hvb⟩
  choose gi ki hki hhit using hhit_idx
  have hguard_in_strip_notZ : ∀ (b : Fin (z + 1)) (g : Path), g ∈ guards →
      ∀ v ∈ g.verts, v ∈ stripV b → v ∉ Z := by
    intro b g hg v hvg hvb hvZ
    have hgp := hguards_p g hg
    have hv_not_H' : v ∉ (stripBaseH' (Q b) (Xb b) (Yb b)).verts := by
      rintro (⟨P, hPm, hvP⟩ | hvXY)
      · exact Set.disjoint_left.mp (hguards_miss_Q g hg b P hPm) hvg hvP
      · have hvS : v ∈ S.sites := by
          rcases hvXY with h | h
          · exact isSegmentList_subset (hQC b).2.2.1 _ h
          · exact isSegmentList_subset (hQC b).2.2.2.1 _ h
        have hends := hguards_ends_out g hg b
        by_cases hf : v = g.first
        · subst hf; rcases hvXY with h | h <;> [exact hends.1 h; exact hends.2.1 h]
        · by_cases hl : v = g.last
          · subst hl; rcases hvXY with h | h <;> [exact hends.2.2.1 h; exact hends.2.2.2 h]
          · rcases List.mem_iff_getElem.mp hvg with ⟨k, hk, rfl⟩
            have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 => hf (by rw [← cc_path_verts_zero hgp.1.1]; congr 1)
            have hkl : k + 1 < g.verts.length := by
              by_contra hge; apply hl; rw [← cc_path_verts_last hgp.1.1]; congr 1; omega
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
            rcases cc_mem_support_append hq with h1 | h2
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
      rw [cc_path_verts_zero (hguards_p g hg).1.1] at h0_in
      have hXY := stripSubgraph_sites_subset_cc (hQC b) h0_in (hguards_p g hg).2.1
      have hends := hguards_ends_out g hg b
      rcases hXY with h | h
      · exact hends.1 h
      · exact hends.2.1 h
    push Not at hnot_all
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
  let f : Fin (z + 1) → Z := fun b =>
    ⟨guards[gi b].verts[jZ b]'(by have := hki b; have := hjZ_lt b; omega), hjZ_mem b⟩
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
