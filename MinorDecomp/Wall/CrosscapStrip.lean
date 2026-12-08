module

public import MinorDecomp.Nest.Lemma107LetterHyp
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Crosscap Strip Helpers (`[GSW, Section 3.2]` and Lemma 10.6)

Reduces the strip-subgraph, strip-society, isolation, disjointness, and guard-avoidance
theorems for crosscap transactions (`IsCrosscapWithSegments`) directly to their planar
counterparts in `Strip.lean` and `Substrip.lean` by reordering `S.sites` to flip each
`Y`-bank in place (`multiFlipSoc`).
-/

namespace MinorDecomp

namespace Wall

private def ccMultiFlipSites (Ω : List ℕ) (pairs : List (List ℕ × List ℕ)) : List ℕ :=
  pairs.flatMap (fun p => p.1 ++ p.2.reverse) ++
    Ω.filter fun v => decide (∀ p ∈ pairs, v ∉ p.1 ∧ v ∉ p.2)

private def ccMultiFlipSoc (S : Society) (pairs : List (List ℕ × List ℕ)) : Society :=
  ⟨S.graph, ccMultiFlipSites S.sites pairs⟩

private lemma ccMultiFlipSites_mem {Ω : List ℕ} {pairs : List (List ℕ × List ℕ)}
    (hsub : ∀ p ∈ pairs, (∀ v ∈ p.1, v ∈ Ω) ∧ (∀ v ∈ p.2, v ∈ Ω)) (v : ℕ) :
    v ∈ ccMultiFlipSites Ω pairs ↔ v ∈ Ω := by
  unfold ccMultiFlipSites
  simp only [List.mem_append, List.mem_flatMap, List.mem_reverse, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (⟨p, hp, h1 | h2⟩ | ⟨h, _⟩)
    · exact (hsub p hp).1 v h1
    · exact (hsub p hp).2 v h2
    · exact h
  · intro hv
    by_cases hex : ∃ p ∈ pairs, v ∈ p.1 ∨ v ∈ p.2
    · exact Or.inl hex
    · push Not at hex; exact Or.inr ⟨hv, hex⟩

private lemma ccMultiFlipSoc_isValid {S : Society} (hS : S.IsValid)
    {pairs : List (List ℕ × List ℕ)}
    (hsub : ∀ p ∈ pairs, (∀ v ∈ p.1, v ∈ S.sites) ∧ (∀ v ∈ p.2, v ∈ S.sites))
    (hnd : ∀ p ∈ pairs, p.1.Nodup ∧ p.2.Nodup ∧ Disjoint {v | v ∈ p.1} {v | v ∈ p.2})
    (hdisj : ∀ i j : Fin pairs.length, i ≠ j →
      Disjoint {v | v ∈ pairs[i].1 ∨ v ∈ pairs[i].2} {v | v ∈ pairs[j].1 ∨ v ∈ pairs[j].2}) :
    (ccMultiFlipSoc S pairs).IsValid := by
  refine ⟨hS.1, ?_, fun v hv => hS.2.2 v ((ccMultiFlipSites_mem hsub v).mp hv)⟩
  unfold ccMultiFlipSoc ccMultiFlipSites
  rw [List.nodup_append]
  refine ⟨?_, hS.2.1.filter _, ?_⟩
  · have hpair_nd : ∀ p ∈ pairs, (p.1 ++ p.2.reverse).Nodup := fun p hp => by
      obtain ⟨h1, h2, hd⟩ := hnd p hp
      rw [List.nodup_append]
      exact ⟨h1, List.nodup_reverse.mpr h2, fun a ha b hb hab =>
        Set.disjoint_left.mp hd ha (hab ▸ List.mem_reverse.mp hb)⟩
    have hgo : ∀ (L : List (List ℕ × List ℕ)),
        (∀ p ∈ L, (p.1 ++ p.2.reverse).Nodup) →
        (∀ i j : Fin L.length, i ≠ j →
          Disjoint {v | v ∈ L[i].1 ∨ v ∈ L[i].2} {v | v ∈ L[j].1 ∨ v ∈ L[j].2}) →
        (L.flatMap fun p => p.1 ++ p.2.reverse).Nodup := by
      intro L; induction L with
      | nil => intros; exact List.nodup_nil
      | cons p t ih =>
        intro hpn hpd
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨hpn p (List.mem_cons_self ..),
          ih (fun q hq => hpn q (List.mem_cons_of_mem _ hq)) (fun i j hij =>
            hpd ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
              (fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))), ?_⟩
        intro a ha b hb hab; subst hab
        simp only [List.mem_flatMap, List.mem_append, List.mem_reverse] at ha hb
        obtain ⟨q, hq, hqa⟩ := hb
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
        exact Set.disjoint_left.mp
          (hpd ⟨0, Nat.zero_lt_succ _⟩ ⟨j + 1, Nat.succ_lt_succ hj⟩
            (fun h => by have := congrArg Fin.val h; dsimp at this; omega)) ha hqa
    exact hgo pairs hpair_nd hdisj
  · intro a ha b hb hab; subst hab
    simp only [List.mem_flatMap, List.mem_append, List.mem_reverse] at ha
    simp only [List.mem_filter, decide_eq_true_eq] at hb
    obtain ⟨p, hp, h1 | h2⟩ := ha
    · exact (hb.2 p hp).1 h1
    · exact (hb.2 p hp).2 h2

private lemma ccMultiFlipSoc_planar {S : Society} {pairs : List (List ℕ × List ℕ)}
    (hsub : ∀ p ∈ pairs, (∀ v ∈ p.1, v ∈ S.sites) ∧ (∀ v ∈ p.2, v ∈ S.sites))
    {T : Transaction} {X Y : List ℕ} (hmem : (X, Y) ∈ pairs)
    (hC : IsCrosscapWithSegments S T X Y) :
    IsPlanarWithSegments (ccMultiFlipSoc S pairs) T X Y.reverse := by
  obtain ⟨hTx, hpos, _, _, hdisj, _, xs, ys, hxs, hys, hends, hxsX, hysY⟩ := hC
  have hmemS := ccMultiFlipSites_mem hsub
  obtain ⟨pre, suf, hpeq⟩ := List.append_of_mem hmem
  have hflat : (pairs.flatMap fun p => p.1 ++ p.2.reverse) =
      (pre.flatMap fun p => p.1 ++ p.2.reverse) ++ (X ++ Y.reverse) ++
        (suf.flatMap fun p => p.1 ++ p.2.reverse) := by
    rw [hpeq]; simp [List.flatMap_append, List.append_assoc]
  have hinfXY : (X ++ Y.reverse) <:+: (ccMultiFlipSoc S pairs).sites := by
    refine ⟨pre.flatMap (fun p => p.1 ++ p.2.reverse),
      suf.flatMap (fun p => p.1 ++ p.2.reverse) ++
        S.sites.filter (fun v => decide (∀ p ∈ pairs, v ∉ p.1 ∧ v ∉ p.2)), ?_⟩
    change _ = ccMultiFlipSites S.sites pairs
    unfold ccMultiFlipSites; rw [hflat]; simp [List.append_assoc]
  have hseg_of_inf : ∀ {W : List ℕ}, W <:+: (ccMultiFlipSoc S pairs).sites →
      IsSegmentList (ccMultiFlipSoc S pairs).sites W := by
    intro W ⟨s, t, hst⟩
    refine ⟨s.length, ?_⟩
    rw [List.rotate_eq_drop_append_take (by rw [← hst]; simp [List.length_append]), ← hst]
    simp only [List.append_assoc, List.drop_left']; exact List.prefix_append _ _
  have hsegX : IsSegmentList (ccMultiFlipSoc S pairs).sites X :=
    hseg_of_inf ((List.prefix_append X Y.reverse).isInfix.trans hinfXY)
  have hsegY : IsSegmentList (ccMultiFlipSoc S pairs).sites Y.reverse :=
    hseg_of_inf ((List.suffix_append X Y.reverse).isInfix.trans hinfXY)
  have hdisj' : Disjoint {v | v ∈ X} {v | v ∈ Y.reverse} := by
    simpa only [List.mem_reverse] using hdisj
  have hTx' : T.IsTransaction (ccMultiFlipSoc S pairs) := by
    refine ⟨fun P hP => ⟨(hTx.1 P hP).1, fun v hv hvs => (hTx.1 P hP).2 v hv ((hmemS v).mp hvs)⟩,
      hTx.2.1, {v | v ∈ X}, {v | v ∈ Y.reverse}, isSegmentList_to_isSegment hsegX,
      isSegmentList_to_isSegment hsegY, hdisj', fun P hP => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hP
    have hxm : xs[i]'(hxs.symm ▸ hi) ∈ X := hxsX.subset (List.getElem_mem _)
    have hym : ys[i]'(hys.symm ▸ hi) ∈ Y.reverse := List.mem_reverse.mpr (hysY.subset (List.getElem_mem _))
    rcases hends ⟨i, hi⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1 ▸ hxm, h2 ▸ hym⟩
    · exact Or.inr ⟨h1 ▸ hym, h2 ▸ hxm⟩
  have hcyc : CyclicSublist (X ++ Y.reverse) (ccMultiFlipSoc S pairs).sites :=
    CyclicSublist.of_sublist hinfXY.sublist
  exact ⟨hTx', hpos, hsegX, hsegY, hdisj', Or.inl hcyc, xs, ys, hxs, hys, hends, hxsX, hysY.reverse⟩

private lemma ccMultiFlipSoc_stripSubgraph {S : Society} {pairs : List (List ℕ × List ℕ)}
    (hsub : ∀ p ∈ pairs, (∀ v ∈ p.1, v ∈ S.sites) ∧ (∀ v ∈ p.2, v ∈ S.sites))
    (T : Transaction) (X Y : List ℕ) :
    stripSubgraph (ccMultiFlipSoc S pairs) T X Y.reverse = stripSubgraph S T X Y := by
  have hH : stripBaseH (ccMultiFlipSoc S pairs) T = stripBaseH S T := by
    unfold stripBaseH; congr 1; ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq, ccMultiFlipSoc, ccMultiFlipSites_mem hsub]
  have hH' : stripBaseH' T X Y.reverse = stripBaseH' T X Y := by
    unfold stripBaseH'; congr 1; ext v; simp [List.mem_reverse]
  unfold stripSubgraph IsStripBridge stripInnerCore; rw [hH, hH']; rfl

/-! ## Invariance of strip subgraph and isolation under reversing `Y` -/

public section

lemma stripBaseH'_reverse_Y (T : Transaction) (X Y : List ℕ) :
    stripBaseH' T X Y.reverse = stripBaseH' T X Y := by
  unfold stripBaseH'; congr 1; ext v; simp [List.mem_reverse]

lemma stripInnerCore_reverse_Y (T : Transaction) (X Y : List ℕ) :
    stripInnerCore T X Y.reverse = stripInnerCore T X Y := by
  unfold stripInnerCore; rw [stripBaseH'_reverse_Y]

lemma isStripBridge_reverse_Y (S : Society) (T : Transaction) (X Y : List ℕ) (B : Subgraph) :
    IsStripBridge S T X Y.reverse B ↔ IsStripBridge S T X Y B := by
  unfold IsStripBridge; rw [stripInnerCore_reverse_Y]

lemma stripSubgraph_reverse_Y (S : Society) (T : Transaction) (X Y : List ℕ) :
    stripSubgraph S T X Y.reverse = stripSubgraph S T X Y := by
  unfold stripSubgraph trimBridge
  simp only [stripBaseH'_reverse_Y, isStripBridge_reverse_Y]

/-! ## Basic strip validity and characterization for crosscap transactions -/

private lemma ccSingleFlip_ok {S : Society} (hS : S.IsValid) {T : Transaction} {X Y : List ℕ}
    (hC : IsCrosscapWithSegments S T X Y) :
    (∀ p ∈ [(X, Y)], (∀ v ∈ p.1, v ∈ S.sites) ∧ (∀ v ∈ p.2, v ∈ S.sites)) ∧
    (ccMultiFlipSoc S [(X, Y)]).IsValid := by
  have hsub : ∀ p ∈ [(X, Y)], (∀ v ∈ p.1, v ∈ S.sites) ∧ (∀ v ∈ p.2, v ∈ S.sites) := by
    intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨isSegmentList_subset hC.2.2.1, isSegmentList_subset hC.2.2.2.1⟩
  refine ⟨hsub, ccMultiFlipSoc_isValid hS hsub ?_
    (fun i j hij => (hij (Fin.ext (by have := i.2; have := j.2; simp at *))).elim)⟩
  intro p hp; simp only [List.mem_singleton] at hp; subst hp
  exact ⟨isSegmentList_nodup hS.2.1 hC.2.2.1, isSegmentList_nodup hS.2.1 hC.2.2.2.1, hC.2.2.2.2.1⟩

/-- `stripBaseH' T X Y` is a valid subgraph of `S.graph` for any crosscap transaction. -/
theorem stripBaseH'_isSubgraphOf_cc {S : Society} (hS : S.IsValid) {T : Transaction}
    {X Y : List ℕ} (hC : IsCrosscapWithSegments S T X Y) :
    (stripBaseH' T X Y).IsSubgraphOf S.graph := by
  obtain ⟨hsub, hS'⟩ := ccSingleFlip_ok hS hC
  have h := stripBaseH'_isSubgraphOf hS' (ccMultiFlipSoc_planar hsub (List.mem_singleton_self _) hC)
  rwa [stripBaseH'_reverse_Y] at h

/-- The strip subgraph `stripSubgraph S T X Y` is a valid subgraph of `S.graph`. -/
theorem stripSubgraph_isSubgraphOf_cc {S : Society} (hS : S.IsValid) {T : Transaction}
    {X Y : List ℕ} (hC : IsCrosscapWithSegments S T X Y) :
    (stripSubgraph S T X Y).IsSubgraphOf S.graph := by
  obtain ⟨hsub, hS'⟩ := ccSingleFlip_ok hS hC
  have h := stripSubgraph_isSubgraphOf hS' (ccMultiFlipSoc_planar hsub (List.mem_singleton_self _) hC)
  rwa [ccMultiFlipSoc_stripSubgraph hsub] at h

/-- The crosscap strip society `stripSociety S T X Y.reverse` (boundary `X ++ Y.reverse`) is a valid
society. -/
theorem stripSociety_rev_isValid_cc {S : Society} (hS : S.IsValid) {T : Transaction}
    {X Y : List ℕ} (hC : IsCrosscapWithSegments S T X Y) :
    (stripSociety S T X Y.reverse).IsValid := by
  obtain ⟨hsub, hS'⟩ := ccSingleFlip_ok hS hC
  have h := stripSociety_isValid hS' (ccMultiFlipSoc_planar hsub (List.mem_singleton_self _) hC)
  unfold stripSociety at h ⊢
  rwa [ccMultiFlipSoc_stripSubgraph hsub, ← stripSubgraph_reverse_Y] at h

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
  obtain ⟨hsub, hS'⟩ := ccSingleFlip_ok hS hC
  have hH : stripBaseH (ccMultiFlipSoc S [(X, Y)]) T = stripBaseH S T := by
    unfold stripBaseH; congr 1; ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq, ccMultiFlipSoc, ccMultiFlipSites_mem hsub]
  have h := isIsolatedTransaction_of_bridges_stay_in_H' hS'
    (ccMultiFlipSoc_planar hsub (List.mem_singleton_self _) hC)
    (fun B hB => by
      rw [hH, stripBaseH'_reverse_Y]; apply hbridges B
      unfold IsStripBridge at hB ⊢; rwa [hH, stripInnerCore_reverse_Y] at hB)
    (fun j u v hj hu hv => by
      rw [stripBaseH'_reverse_Y]; rw [stripInnerCore_reverse_Y] at hu; rw [hH] at hv
      exact hchords j u v hj hu hv)
  unfold IsIsolatedTransaction at h ⊢
  rwa [ccMultiFlipSoc_stripSubgraph hsub] at h

/-! ## Society vertices containment, disjoint strips, and guard-avoidance pigeonhole -/

/-- Every society vertex belonging to `stripSubgraph S T X Y` lies in `X ∪ Y`. -/
theorem stripSubgraph_sites_subset_cc {S : Society} {T : Transaction} {X Y : List ℕ}
    (hC : IsCrosscapWithSegments S T X Y) {v : ℕ}
    (hv : v ∈ (stripSubgraph S T X Y).verts) (hvS : v ∈ S.sites) :
    v ∈ X ∨ v ∈ Y := by
  have hsub : ∀ p ∈ [(X, Y)], (∀ v ∈ p.1, v ∈ S.sites) ∧ (∀ v ∈ p.2, v ∈ S.sites) := by
    intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨isSegmentList_subset hC.2.2.1, isSegmentList_subset hC.2.2.2.1⟩
  have h := stripSubgraph_sites_subset (ccMultiFlipSoc_planar hsub (List.mem_singleton_self _) hC)
    (by rw [ccMultiFlipSoc_stripSubgraph hsub]; exact hv) ((ccMultiFlipSites_mem hsub v).mpr hvS)
  simpa only [List.mem_reverse] using h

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
  let pairs := [(X₁, Y₁), (X₂, Y₂)]
  have hsub : ∀ p ∈ pairs, (∀ v ∈ p.1, v ∈ S.sites) ∧ (∀ v ∈ p.2, v ∈ S.sites) := by
    intro p hp; simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨isSegmentList_subset hC₁.2.2.1, isSegmentList_subset hC₁.2.2.2.1⟩
    · exact ⟨isSegmentList_subset hC₂.2.2.1, isSegmentList_subset hC₂.2.2.2.1⟩
  have hS' := ccMultiFlipSoc_isValid hS hsub
    (by intro p hp; simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact ⟨isSegmentList_nodup hS.2.1 hC₁.2.2.1, isSegmentList_nodup hS.2.1 hC₁.2.2.2.1, hC₁.2.2.2.2.1⟩
        · exact ⟨isSegmentList_nodup hS.2.1 hC₂.2.2.1, isSegmentList_nodup hS.2.1 hC₂.2.2.2.1, hC₂.2.2.2.2.1⟩)
    (fun i j hij => by
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hbanks_disj
      · exact hbanks_disj.symm
      · exact (hij rfl).elim)
  have h := disjoint_stripSubgraphs hS'
    (ccMultiFlipSoc_planar hsub (by simp [pairs]) hC₁)
    (ccMultiFlipSoc_planar hsub (by simp [pairs]) hC₂)
    (by unfold IsIsolatedTransaction; rw [ccMultiFlipSoc_stripSubgraph hsub]; exact hIso₁)
    (by unfold IsIsolatedTransaction; rw [ccMultiFlipSoc_stripSubgraph hsub]; exact hIso₂)
    hpaths_disj (by simpa only [List.mem_reverse] using hbanks_disj)
  rwa [ccMultiFlipSoc_stripSubgraph hsub, ccMultiFlipSoc_stripSubgraph hsub] at h

/-- **Guard-avoidance pigeonhole for crosscap strips (Lemma 10.6):**
Among `z + 1` pairwise vertex-disjoint isolated crosscap strips in `deleteVertsSociety S Z`
(`|Z| ≤ z`), at least one strip avoids every vertex of any family of pairwise vertex-disjoint
proper `S`-paths (`guards`) in `S.graph` that miss all transaction paths and have both ends
outside all boundaries. -/
theorem guard_avoidance_pigeonhole_cc {S : Society} (hS : S.IsValid)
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
  let pairs := (List.finRange (z + 1)).map fun b => (Xb b, Yb b)
  have hsub : ∀ p ∈ pairs, (∀ v ∈ p.1, v ∈ S.sites) ∧ (∀ v ∈ p.2, v ∈ S.sites) := by
    intro p hp; simp only [pairs, List.mem_map, List.mem_finRange, true_and] at hp
    obtain ⟨b, rfl⟩ := hp
    exact ⟨isSegmentList_subset (hQC b).2.2.1, isSegmentList_subset (hQC b).2.2.2.1⟩
  have hS' := ccMultiFlipSoc_isValid hS hsub
    (by intro p hp; simp only [pairs, List.mem_map, List.mem_finRange, true_and] at hp
        obtain ⟨b, rfl⟩ := hp
        exact ⟨isSegmentList_nodup hS.2.1 (hQC b).2.2.1,
               isSegmentList_nodup hS.2.1 (hQC b).2.2.2.1, (hQC b).2.2.2.2.1⟩)
    (fun i j hij => by
      have hi : i.1 < z + 1 := by simpa [pairs] using i.2
      have hj : j.1 < z + 1 := by simpa [pairs] using j.2
      have hbi : pairs[i] = (Xb ⟨i.1, hi⟩, Yb ⟨i.1, hi⟩) := by simp [pairs]
      have hbj : pairs[j] = (Xb ⟨j.1, hj⟩, Yb ⟨j.1, hj⟩) := by simp [pairs]
      rw [hbi, hbj]
      refine (hQdisj (show (⟨i.1, hi⟩ : Fin (z + 1)) ≠ ⟨j.1, hj⟩ from
        fun h => hij (Fin.ext (Fin.mk.inj h)))).mono ?_ ?_
      · intro v hv; exact Or.inl (Or.inr hv)
      · intro v hv; exact Or.inl (Or.inr hv))
  have hdel_eq : deleteVertsSociety (ccMultiFlipSoc S pairs) Z =
      ccMultiFlipSoc (deleteVertsSociety S Z) pairs := rfl
  have hsubZ : ∀ p ∈ pairs, (∀ v ∈ p.1, v ∈ (deleteVertsSociety S Z).sites) ∧
      (∀ v ∈ p.2, v ∈ (deleteVertsSociety S Z).sites) := hsub
  have hmemS := ccMultiFlipSites_mem hsub
  have hstrip : ∀ b, stripSubgraph (deleteVertsSociety (ccMultiFlipSoc S pairs) Z) (Q b) (Xb b) (Yb b).reverse =
      stripSubgraph (deleteVertsSociety S Z) (Q b) (Xb b) (Yb b) := fun b => by
    rw [hdel_eq]; exact ccMultiFlipSoc_stripSubgraph hsubZ (Q b) (Xb b) (Yb b)
  obtain ⟨b, hb⟩ := guard_avoidance_pigeonhole hS' hZ Q Xb (fun b => (Yb b).reverse)
    (fun b => by
      rw [hdel_eq]
      exact ccMultiFlipSoc_planar hsubZ (List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩) (hQC b))
    (fun b => by unfold IsIsolatedTransaction; rw [hstrip b]; exact hQIso b)
    (fun b₁ b₂ hne => by dsimp only; rw [hstrip b₁, hstrip b₂]; exact hQdisj hne)
    guards
    (fun g hg => by
      obtain ⟨h1, h2, h3, h4⟩ := hguards_p g hg
      exact ⟨h1, (hmemS _).mpr h2, (hmemS _).mpr h3, fun v hv hvs => h4 v hv ((hmemS v).mp hvs)⟩)
    hguards_disj hguards_miss_Q
    (fun g hg b => by
      obtain ⟨h1, h2, h3, h4⟩ := hguards_ends_out g hg b
      exact ⟨h1, by simpa only [List.mem_reverse] using h2, h3, by simpa only [List.mem_reverse] using h4⟩)
  exact ⟨b, fun g hg v hv => by rw [← hstrip b]; exact hb g hg v hv⟩

end

end Wall

end MinorDecomp
