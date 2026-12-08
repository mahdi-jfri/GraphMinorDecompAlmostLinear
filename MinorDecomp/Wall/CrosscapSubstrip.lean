module

public import MinorDecomp.Wall.CrosscapStrip
import MinorDecomp.Wall.SubstripFlat
import MinorDecomp.Wram.FastArithHook

/-!
# Substrips of an isolated, flat crosscap transaction (`CrosscapSubstrip`)

Reduces `substrip_isolated_and_flat_cc` directly to the planar theorem
`substrip_isolated_and_flat` (`MinorDecomp/Wall/SubstripFlat.lean`) by reordering the society
boundary `S.sites` into `X ++ Y.reverse ++ rest`, under which `(T, X, Y)` and `(Q, XQ, YQ)`
become planar transactions with identical strip subgraphs, isolation, and flatness.
-/

namespace MinorDecomp

namespace Wall

private lemma ccSub_idxOf_reverse {l : List ℕ} (hnd : l.Nodup) {v : ℕ} (hv : v ∈ l) :
    l.reverse.idxOf v = l.length - 1 - l.idxOf v := by
  have hi : l.idxOf v < l.length := List.idxOf_lt_length_iff.mpr hv
  have hk : l.length - 1 - l.idxOf v < l.reverse.length := by rw [List.length_reverse]; omega
  have hget : l.reverse[l.length - 1 - l.idxOf v]'hk = v := by
    rw [List.getElem_reverse]
    have hidx : l.length - 1 - (l.length - 1 - l.idxOf v) = l.idxOf v := by omega
    simp only [hidx, List.getElem_idxOf hi]
  exact ((List.nodup_reverse.mpr hnd).idxOf_getElem (l.length - 1 - l.idxOf v) hk).symm.trans (by rw [hget]) |>.symm

private lemma ccSub_eq_subSlice_of_sublist_iff {l s : List ℕ} (hnd : l.Nodup)
    (hsub : s.Sublist l) {a b : ℕ} (hab : a ≤ b) (hb : b < l.length)
    (hiff : ∀ v ∈ l, v ∈ s ↔ a ≤ l.idxOf v ∧ l.idxOf v ≤ b) :
    s = (l.drop a).take (b - a + 1) := by
  let t := (l.drop a).take (b - a + 1)
  have ht_sub : t.Sublist l := (List.take_sublist _ _).trans (List.drop_sublist _ _)
  have ht_iff : ∀ v ∈ l, v ∈ t ↔ a ≤ l.idxOf v ∧ l.idxOf v ≤ b := by
    intro v hv
    have hv_lt : l.idxOf v < l.length := List.idxOf_lt_length_iff.mpr hv
    constructor
    · intro hvt
      obtain ⟨i, hi, hgi⟩ := List.mem_iff_getElem.mp hvt
      rw [List.length_take, List.length_drop] at hi
      rw [List.getElem_take, List.getElem_drop] at hgi
      have hidx : l.idxOf v = a + i := by
        rw [← hgi]; exact hnd.idxOf_getElem (a + i) (by omega)
      omega
    · rintro ⟨h1, h2⟩
      rw [List.mem_iff_getElem]
      refine ⟨l.idxOf v - a, by rw [List.length_take, List.length_drop]; omega, ?_⟩
      rw [List.getElem_take, List.getElem_drop]
      have hidx : a + (l.idxOf v - a) = l.idxOf v := by omega
      simp only [hidx, List.getElem_idxOf hv_lt]
  -- Two sublists of a `Nodup` list with the same elements are equal.
  have huniq : ∀ {L S₁ S₂ : List ℕ}, L.Nodup → S₁.Sublist L → S₂.Sublist L →
      (∀ x ∈ L, x ∈ S₁ ↔ x ∈ S₂) → S₁ = S₂ := by
    intro L; induction L with
    | nil =>
      intro S₁ S₂ _ h1 h2 _
      rw [List.sublist_nil.mp h1, List.sublist_nil.mp h2]
    | cons x xs ih =>
      intro S₁ S₂ hndL h1 h2 heq
      rw [List.nodup_cons] at hndL
      have hx_iff : x ∈ S₁ ↔ x ∈ S₂ := heq x (List.mem_cons_self ..)
      cases h1 with
      | cons _ h1' =>
        have hx1 : x ∉ S₁ := fun hx => hndL.1 (h1'.subset hx)
        cases h2 with
        | cons _ h2' =>
          exact ih hndL.2 h1' h2' (fun y hy => heq y (List.mem_cons_of_mem x hy))
        | cons_cons _ h2' => exact (hx1 (hx_iff.mpr (List.mem_cons_self ..))).elim
      | cons_cons _ h1' =>
        cases h2 with
        | cons _ h2' => exact ((fun hx => hndL.1 (h2'.subset hx)) (hx_iff.mp (List.mem_cons_self ..))).elim
        | cons_cons _ h2' =>
          congr 1
          exact ih hndL.2 h1' h2' fun y hy => by
            have hyx : y ≠ x := fun h => hndL.1 (h ▸ hy)
            simpa [List.mem_cons, hyx] using heq y (List.mem_cons_of_mem x hy)
  exact huniq hnd hsub ht_sub fun v hv => (hiff v hv).trans (ht_iff v hv).symm

private lemma ccSub_seg_of_infix {L A W : List ℕ} (hA : IsSegmentList L A) (hW : W <:+: A) :
    IsSegmentList L W := by
  obtain ⟨k, u, hu⟩ := hA
  obtain ⟨s, t, rfl⟩ := hW
  have hs : s.length ≤ (L.rotate k).length := by
    have := congrArg List.length hu; simp only [List.length_append] at this; omega
  refine ⟨k + s.length, ?_⟩
  rw [← List.rotate_rotate, List.rotate_eq_drop_append_take hs, ← hu]
  simp only [List.append_assoc, List.drop_left']
  exact List.prefix_append _ _

private lemma ccSub_stripSubgraph_congr {S S' : Society} (hG : S'.graph = S.graph)
    (hmem : ∀ v, v ∈ S'.sites ↔ v ∈ S.sites) (Q : Transaction) {X Y X' Y' : List ℕ}
    (hX : ∀ v, v ∈ X' ↔ v ∈ X) (hY : ∀ v, v ∈ Y' ↔ v ∈ Y) :
    stripSubgraph S' Q X' Y' = stripSubgraph S Q X Y := by
  obtain ⟨G', s'⟩ := S'; obtain ⟨G, s⟩ := S; simp only at hG hmem; subst hG
  have hH : stripBaseH ⟨G', s'⟩ Q = stripBaseH ⟨G', s⟩ Q := by
    unfold stripBaseH; congr 1; ext v; simp only [Set.mem_union, Set.mem_ofPred_eq, hmem]
  have hH' : stripBaseH' Q X' Y' = stripBaseH' Q X Y := by
    unfold stripBaseH'; congr 1; ext v; simp only [Set.mem_union, Set.mem_ofPred_eq, hX, hY]
  unfold stripSubgraph IsStripBridge stripInnerCore; rw [hH, hH']

public section

/-- **Substrips of an isolated, flat crosscap transaction inherit isolation, flatness (on
`XQ ++ YQ.reverse`), and nested strip subgraphs.**
Let `(T, X, Y)` be an isolated, flat crosscap transaction in a valid society `S`, and let
`(Q, XQ, YQ)` be an order-preserving crosscap subtransaction of `T` of order `m ≥ 2` whose first
and last paths end at `(xL, yL)` and `(xR, yR)` (`X.idxOf xL < X.idxOf xR` and
`Y.idxOf yL < Y.idxOf yR`) with `XQ = X[xL..xR]` and `YQ = Y[yL..yR]`. Then:
1. `Q` is isolated in `S`,
2. `Q` is flat in `S` on `XQ ++ YQ.reverse`,
3. `(stripSubgraph S Q XQ YQ).verts ⊆ (stripSubgraph S T X Y).verts`, and
4. `(stripSubgraph S Q XQ YQ).edges ⊆ (stripSubgraph S T X Y).edges`. -/
theorem substrip_isolated_and_flat_cc {S : Society} (hS : S.IsValid)
    {T Q : Transaction} {X Y XQ YQ : List ℕ}
    (hT : IsCrosscapWithSegments S T X Y)
    (hIso : IsIsolatedTransaction S T X Y)
    (hFlat : IsFlatTransaction S T X Y.reverse)
    (hQ : IsCrosscapWithSegments S Q XQ YQ)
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
    (hxLR : X.idxOf xL < X.idxOf xR) (hyLR : Y.idxOf yL < Y.idxOf yR)
    (hXQ_iff : ∀ v ∈ X, v ∈ XQ ↔ X.idxOf xL ≤ X.idxOf v ∧ X.idxOf v ≤ X.idxOf xR)
    (hYQ_iff : ∀ v ∈ Y, v ∈ YQ ↔ Y.idxOf yL ≤ Y.idxOf v ∧ Y.idxOf v ≤ Y.idxOf yR) :
    IsIsolatedTransaction S Q XQ YQ ∧
    IsFlatTransaction S Q XQ YQ.reverse ∧
    (stripSubgraph S Q XQ YQ).verts ⊆ (stripSubgraph S T X Y).verts ∧
    (stripSubgraph S Q XQ YQ).edges ⊆ (stripSubgraph S T X Y).edges := by
  have hXsub : ∀ v ∈ X, v ∈ S.sites := isSegmentList_subset hT.2.2.1
  have hYsub : ∀ v ∈ Y, v ∈ S.sites := isSegmentList_subset hT.2.2.2.1
  have hXn : X.Nodup := isSegmentList_nodup hS.2.1 hT.2.2.1
  have hYn : Y.Nodup := isSegmentList_nodup hS.2.1 hT.2.2.2.1
  have hXY : Disjoint {v | v ∈ X} {v | v ∈ Y} := hT.2.2.2.2.1
  let S' : Society := ⟨S.graph, X ++ (Y.reverse ++ S.sites.filter fun v => decide (v ∉ X ∧ v ∉ Y))⟩
  have hmem : ∀ v, v ∈ S'.sites ↔ v ∈ S.sites := fun v => by
    simp only [S', List.mem_append, List.mem_reverse, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro (h | h | ⟨h, -⟩); exact hXsub v h; exact hYsub v h; exact h
    · intro h; by_cases hx : v ∈ X; exact Or.inl hx
      by_cases hy : v ∈ Y; exact Or.inr (Or.inl hy); exact Or.inr (Or.inr ⟨h, hx, hy⟩)
  have hS' : S'.IsValid := by
    refine ⟨hS.1, ?_, fun v hv => hS.2.2 v ((hmem v).mp hv)⟩
    simp only [S', List.nodup_append]
    refine ⟨hXn, ⟨List.nodup_reverse.mpr hYn, hS.2.1.filter _, ?_⟩, ?_⟩
    · intro a ha b hb hab; subst hab
      simp only [List.mem_filter, decide_eq_true_eq] at hb; exact hb.2.2 (List.mem_reverse.mp ha)
    · intro a ha b hb hab; subst hab
      simp only [List.mem_append, List.mem_reverse, List.mem_filter, decide_eq_true_eq] at hb
      rcases hb with hb | ⟨-, hb, -⟩
      · exact Set.disjoint_left.mp hXY ha hb
      · exact hb ha
  have hsegX' : IsSegmentList S'.sites X := ⟨0, by rw [List.rotate_zero]; exact List.prefix_append _ _⟩
  have hsegY' : IsSegmentList S'.sites Y.reverse := ⟨X.length, by
    change Y.reverse <+: (X ++ _).rotate X.length
    rw [List.rotate_append_length_eq, List.append_assoc]; exact List.prefix_append _ _⟩
  have hXQ_eq : XQ = (X.drop (X.idxOf xL)).take (X.idxOf xR - X.idxOf xL + 1) :=
    ccSub_eq_subSlice_of_sublist_iff hXn hXQ_sub (le_of_lt hxLR) (List.idxOf_lt_length_iff.mpr hxR) hXQ_iff
  have hYQ_eq : YQ = (Y.drop (Y.idxOf yL)).take (Y.idxOf yR - Y.idxOf yL + 1) :=
    ccSub_eq_subSlice_of_sublist_iff hYn hYQ_sub (le_of_lt hyLR) (List.idxOf_lt_length_iff.mpr hyR) hYQ_iff
  have hXQ_inf : XQ <:+: X := by
    rw [hXQ_eq]; exact ((List.take_prefix _ _).isInfix).trans (List.drop_suffix _ _).isInfix
  have hYQ_inf : YQ.reverse <:+: Y.reverse := by
    have hinf : YQ <:+: Y := by
      rw [hYQ_eq]; exact ((List.take_prefix _ _).isInfix).trans (List.drop_suffix _ _).isInfix
    obtain ⟨s, t, hst⟩ := hinf
    refine ⟨t.reverse, s.reverse, ?_⟩
    rw [← hst]; simp [List.append_assoc]
  have hsegXQ' : IsSegmentList S'.sites XQ := ccSub_seg_of_infix hsegX' hXQ_inf
  have hsegYQ' : IsSegmentList S'.sites YQ.reverse := ccSub_seg_of_infix hsegY' hYQ_inf
  have hmkPlanar : ∀ {U : Transaction} {XU YU : List ℕ},
      IsCrosscapWithSegments S U XU YU → IsSegmentList S'.sites XU → IsSegmentList S'.sites YU.reverse →
      XU.Sublist X → YU.Sublist Y → IsPlanarWithSegments S' U XU YU.reverse := by
    intro U XU YU hU hXU hYU hXUs hYUs
    obtain ⟨hTx, hpos, _, _, hdisj, _, xs, ys, hxs, hys, hends, hxsX, hysY⟩ := hU
    have hdisj' : Disjoint {v | v ∈ XU} {v | v ∈ YU.reverse} := by
      simpa only [List.mem_reverse] using hdisj
    have hTx' : U.IsTransaction S' := by
      refine ⟨fun P hP => ⟨(hTx.1 P hP).1, fun v hv hvs => (hTx.1 P hP).2 v hv ((hmem v).mp hvs)⟩, hTx.2.1,
        {v | v ∈ XU}, {v | v ∈ YU.reverse}, isSegmentList_to_isSegment hXU, isSegmentList_to_isSegment hYU,
        hdisj', fun P hP => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hP
      have hxm : xs[i]'(hxs.symm ▸ hi) ∈ XU := hxsX.subset (List.getElem_mem _)
      have hym : ys[i]'(hys.symm ▸ hi) ∈ YU.reverse := List.mem_reverse.mpr (hysY.subset (List.getElem_mem _))
      rcases hends ⟨i, hi⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1 ▸ hxm, h2 ▸ hym⟩
      · exact Or.inr ⟨h1 ▸ hym, h2 ▸ hxm⟩
    have hcyc : CyclicSublist (XU ++ YU.reverse) S'.sites := ⟨0, by
      rw [List.rotate_zero]
      exact (List.Sublist.append hXUs hYUs.reverse).trans (by
        change (X ++ Y.reverse).Sublist (X ++ (Y.reverse ++ _))
        rw [← List.append_assoc]; exact List.sublist_append_left _ _)⟩
    exact ⟨hTx', hpos, hXU, hYU, hdisj', Or.inl hcyc, xs, ys, hxs, hys, hends, hxsX, hysY.reverse⟩
  have hT' : IsPlanarWithSegments S' T X Y.reverse :=
    hmkPlanar hT hsegX' hsegY' (List.Sublist.refl _) (List.Sublist.refl _)
  have hQ' : IsPlanarWithSegments S' Q XQ YQ.reverse :=
    hmkPlanar hQ hsegXQ' hsegYQ' hXQ_sub hYQ_sub
  have hsubT : stripSubgraph S' T X Y.reverse = stripSubgraph S T X Y :=
    ccSub_stripSubgraph_congr (S := S) (S' := S') rfl hmem T (fun _ => Iff.rfl) (fun _ => List.mem_reverse)
  have hsubQ : stripSubgraph S' Q XQ YQ.reverse = stripSubgraph S Q XQ YQ :=
    ccSub_stripSubgraph_congr (S := S) (S' := S') rfl hmem Q (fun _ => Iff.rfl) (fun _ => List.mem_reverse)
  have hIso' : IsIsolatedTransaction S' T X Y.reverse := by
    unfold IsIsolatedTransaction; rw [hsubT]; exact hIso
  have hFlat' : IsFlatTransaction S' T X Y.reverse := by
    unfold IsFlatTransaction stripSociety
    rw [hsubT, ← stripSubgraph_reverse_Y]; exact hFlat
  have hyRL : Y.reverse.idxOf yR < Y.reverse.idxOf yL := by
    rw [ccSub_idxOf_reverse hYn hyR, ccSub_idxOf_reverse hYn hyL]
    have := List.idxOf_lt_length_iff.mpr hyR; omega
  have hYQ_iff' : ∀ v ∈ Y.reverse, v ∈ YQ.reverse ↔
      Y.reverse.idxOf yR ≤ Y.reverse.idxOf v ∧ Y.reverse.idxOf v ≤ Y.reverse.idxOf yL := by
    intro v hv
    have hvY : v ∈ Y := List.mem_reverse.mp hv
    rw [List.mem_reverse, hYQ_iff v hvY, ccSub_idxOf_reverse hYn hyR, ccSub_idxOf_reverse hYn hvY,
      ccSub_idxOf_reverse hYn hyL]
    have := List.idxOf_lt_length_iff.mpr hvY
    have := List.idxOf_lt_length_iff.mpr hyR; omega
  obtain ⟨hIsoQ', hFlatQ', hVsub', hEsub'⟩ :=
    substrip_isolated_and_flat hS' hT' hIso' hFlat' hQ' hm idx hidx_mono hidx_eq
      hXQ_sub hYQ_sub.reverse xL xR yL yR hPL_ends hPR_ends hxL hxR
      (List.mem_reverse.mpr hyL) (List.mem_reverse.mpr hyR) hxLR hyRL hXQ_iff hYQ_iff'
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold IsIsolatedTransaction; rw [← hsubQ]; exact hIsoQ'
  · unfold IsFlatTransaction stripSociety
    rw [stripSubgraph_reverse_Y, ← hsubQ]; exact hFlatQ'
  · rw [← hsubQ, ← hsubT]; exact hVsub'
  · rw [← hsubQ, ← hsubT]; exact hEsub'

end

end Wall

end MinorDecomp
