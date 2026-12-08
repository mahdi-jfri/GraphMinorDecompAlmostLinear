module

public import MinorDecomp.Surface.Lemma101Hyps
public import MinorDecomp.Nest.Lemma105
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Linkages on the radial paths of a cylinder

The proof of Lemma 10.1 (`lem:r5g-local`, Section 10) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026), moves linkages between cylinders. A linkage on radial paths (`IsRayLinkage`) has disjoint
paths between society ends of radial paths, and it agrees with its radial paths outside a cycle.
This file collects the facts the proof uses:

* a cylinder keeps its properties on its first cycles and radial paths (`IsNest.restrict`,
  `IsRays.restrict`, `IsRays.comp`);
* the outer graphs of the cycles shrink outward (`ringOuter_anti`);
* linkages on radial paths can be relabeled along a choice of radial paths, joined, and restricted
  to a smaller outer graph;
* a linkage that agrees with its radial paths outside cycle `i` is supported at every cycle `k ≥ i`
  ("A proper family agreeing with its radial paths on `O_i` has this support at each later cycle");
* each path of such a linkage agrees with its own two radial paths outside every later cycle (Lemma
  10.3, part 3), so any part of the linkage is again a linkage on radial paths.
-/

namespace MinorDecomp

public section

/-! ## The first cycles and radial paths of a cylinder -/

namespace TracedMap

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {s : ℕ} {C : Fin s → Cycle}

/-- The first `t` cycles of a nest form a nest. -/
theorem IsNest.restrict (hN : T.IsNest hR C) (t : ℕ) (ht : t ≤ s) :
    T.IsNest hR (fun i : Fin t => C ⟨i.1, Nat.lt_of_lt_of_le i.2 ht⟩) where
  grounded i := hN.grounded ⟨i.1, Nat.lt_of_lt_of_le i.2 ht⟩
  avoids_center i := hN.avoids_center ⟨i.1, Nat.lt_of_lt_of_le i.2 ht⟩
  disjoint i j hij := hN.disjoint ⟨i.1, Nat.lt_of_lt_of_le i.2 ht⟩ ⟨j.1, Nat.lt_of_lt_of_le j.2 ht⟩
    (fun h => hij (Fin.ext (Fin.mk.inj h)))
  separates i := hN.separates ⟨i.1, Nat.lt_of_lt_of_le i.2 ht⟩
  nested i j hij := hN.nested ⟨i.1, Nat.lt_of_lt_of_le i.2 ht⟩ ⟨j.1, Nat.lt_of_lt_of_le j.2 ht⟩
    (Fin.mk_lt_mk.mpr hij)

/-- The outer graphs of the cycles shrink outward: `O_j ⊆ O_i` for `i ≤ j`. -/
theorem ringOuter_anti (arcChoice : Fin R.cells.length → Bool) (hN : T.IsNest hR C)
    {i j : Fin s} (hij : i ≤ j) :
    (T.ringOuter hR arcChoice hN j).verts ⊆ (T.ringOuter hR arcChoice hN i).verts ∧
    (T.ringOuter hR arcChoice hN j).edges ⊆ (T.ringOuter hR arcChoice hN i).edges :=
  hN.fullTrace_outer_anti arcChoice hij

/-- Radial paths of a nest stay radial paths of its first `t` cycles, and their first `u` members
are radial paths. -/
theorem IsRays.restrict {arcChoice : Fin R.cells.length → Bool} {hN : T.IsNest hR C}
    {hs : 0 < s} {K : ℕ} {P : Fin K → Path} (hP : T.IsRays hR arcChoice hN hs P)
    (t : ℕ) (ht0 : 0 < t) (ht : t ≤ s) (u : ℕ) (hu : u ≤ K) :
    T.IsRays hR arcChoice (hN.restrict t ht) ht0
      (fun i : Fin u => P ⟨i.1, Nat.lt_of_lt_of_le i.2 hu⟩) := by
  refine ⟨fun i => ⟨(hP.1 _).1, fun k => (hP.1 _).2 ⟨k.1, Nat.lt_of_lt_of_le k.2 ht⟩⟩,
    fun i j hij => hP.2.1 _ _ (fun h => hij (Fin.ext (Fin.mk.inj h))), ?_⟩
  have hsub := ofFn_getElem_sublist (xs := List.ofFn fun i : Fin K => (P i).first)
    (fun i : Fin u => i.1) (fun i => by simp; wr_omega) (fun i j hij => hij)
  refine CyclicSublist.of_sublist_left ?_ hP.2.2
  convert hsub using 1
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp

/-- A strictly increasing choice of radial paths is again a family of radial paths. -/
theorem IsRays.comp {arcChoice : Fin R.cells.length → Bool} {hN : T.IsNest hR C}
    {hs : 0 < s} {K : ℕ} {P : Fin K → Path} (hP : T.IsRays hR arcChoice hN hs P)
    {u : ℕ} (f : Fin u → Fin K) (hf : StrictMono f) :
    T.IsRays hR arcChoice hN hs (fun i => P (f i)) := by
  refine ⟨fun i => hP.1 _, fun i j hij => hP.2.1 _ _ (fun h => hij (hf.injective h)), ?_⟩
  have hsub := ofFn_getElem_sublist (xs := List.ofFn fun i : Fin K => (P i).first)
    (fun i : Fin u => (f i).1) (fun i => by simp) (fun i j hij => hf hij)
  refine CyclicSublist.of_sublist_left ?_ hP.2.2
  convert hsub using 1
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp

/-- The society end of a radial path is a society vertex. -/
theorem IsRays.first_mem_sites {arcChoice : Fin R.cells.length → Bool} {hN : T.IsNest hR C}
    {hs : 0 < s} {K : ℕ} {P : Fin K → Path} (hP : T.IsRays hR arcChoice hN hs P) (i : Fin K) :
    (P i).first ∈ S.sites :=
  (hP.1 i).1.2.1

/-- A radial path is a path of the society graph. -/
theorem IsRays.isPath {arcChoice : Fin R.cells.length → Bool} {hN : T.IsNest hR C}
    {hs : 0 < s} {K : ℕ} {P : Fin K → Path} (hP : T.IsRays hR arcChoice hN hs P) (i : Fin K) :
    (P i).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
  (hP.1 i).1.1

end TracedMap

/-! ## Basic facts on radial path linkages -/

theorem gapIndex_of_lt {n K : ℕ} (gap : Fin n → Fin K) {k : ℕ} (hk : k < n) :
    gapIndex gap k = (gap ⟨k, hk⟩).1 := by
  simp [gapIndex, hk]

private theorem ofFn_getD {K : ℕ} (f : Fin K → ℕ) {a : ℕ} (ha : a < K) :
    (List.ofFn f).getD a 0 = f ⟨a, ha⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_ofFn]

/-- The empty linkage. -/
theorem IsRayLinkage.nil (S : Society) {K : ℕ} (P : Fin K → Path) (O : Subgraph) :
    IsRayLinkage S P [] [] O := by
  refine ⟨⟨by simp, by simp⟩, ⟨rfl, by simp, by simp⟩, by simp, ?_⟩
  constructor <;> ext x <;> simp [unionPaths, selectedRays]

/-- A radial path linkage agrees with its radial paths on every smaller outer graph. -/
theorem IsRayLinkage.mono {S : Society} {K : ℕ} {P : Fin K → Path} {pairs : List (ℕ × ℕ)}
    {L : List Path} {O O' : Subgraph} (h : IsRayLinkage S P pairs L O)
    (hsub : O'.verts ⊆ O.verts ∧ O'.edges ⊆ O.edges) :
    IsRayLinkage S P pairs L O' :=
  ⟨h.1, h.2.1, h.2.2.1, isCoterminal_of_subset h.2.2.2 hsub⟩

/-- The radial paths selected through a choice `f` of radial paths are the radial paths selected by
the pairs read through `f`. -/
theorem selectedRays_comp {k K : ℕ} (P : Fin K → Path) (f : Fin k → Fin K)
    (pairs : List (ℕ × ℕ)) (hpairs : ∀ q ∈ pairs, q.1 < k ∧ q.2 < k) :
    selectedRays (fun i => P (f i)) pairs =
      selectedRays P (pairs.map fun q => (gapIndex f q.1, gapIndex f q.2)) := by
  induction pairs with
  | nil => rfl
  | cons q rest ih =>
    have hq := hpairs q (by simp)
    have hrest : ∀ q' ∈ rest, q'.1 < k ∧ q'.2 < k := fun q' hq' => hpairs q' (by simp [hq'])
    simp only [selectedRays, List.flatMap_cons, List.map_cons] at ih ⊢
    have hP_eq : ∀ (a : ℕ) (ha : a < k) (h' : gapIndex f a < K),
        P ⟨gapIndex f a, h'⟩ = P (f ⟨a, ha⟩) :=
      fun a ha _ => congrArg P (Fin.ext (gapIndex_of_lt f ha))
    rw [ih hrest, dite_eq_left hq, dite_eq_left (show gapIndex f q.1 < K ∧ gapIndex f q.2 < K from
      ⟨by rw [gapIndex_of_lt f hq.1]; exact (f _).2, by rw [gapIndex_of_lt f hq.2]; exact (f _).2⟩),
      hP_eq q.1 hq.1, hP_eq q.2 hq.2]

/-- The ends of pairs read through `g`. -/
theorem flatMap_pairs_map (g : ℕ → ℕ) (pairs : List (ℕ × ℕ)) :
    ((pairs.map fun q => (g q.1, g q.2)).flatMap fun q => [q.1, q.2]) =
      (pairs.flatMap fun q => [q.1, q.2]).map g := by
  induction pairs with
  | nil => rfl
  | cons q rest ih => simp [List.flatMap_cons, ih]

/-- A linkage on a strictly increasing choice `f` of the radial paths `P` is a linkage on `P`, with
its pairs read through `f`. -/
theorem IsRayLinkage.reindex {S : Society} {k K : ℕ} {P : Fin K → Path} {f : Fin k → Fin K}
    (hf : Function.Injective f) (hsites : ∀ i, (P i).first ∈ S.sites)
    {pairs : List (ℕ × ℕ)} {L : List Path} {O : Subgraph}
    (h : IsRayLinkage S (fun i => P (f i)) pairs L O) :
    IsRayLinkage S P (pairs.map fun q => (gapIndex f q.1, gapIndex f q.2)) L O := by
  obtain ⟨⟨hm1, hm2⟩, ⟨hlen, hpath, hdisj⟩, hprop, hcot⟩ := h
  have hlt : ∀ q ∈ pairs, q.1 < k ∧ q.2 < k := fun q hq => ⟨(hm1 q hq).1, (hm1 q hq).2.1⟩
  have hinj_on : ∀ a < k, ∀ b < k, gapIndex f a = gapIndex f b → a = b := by
    intro a ha b hb hab
    rw [gapIndex_of_lt f ha, gapIndex_of_lt f hb] at hab
    exact congrArg Fin.val (hf (Fin.ext hab))
  refine ⟨⟨?_, ?_⟩, ⟨by simp [hlen], ?_, ?_⟩, ?_, ?_⟩
  · intro q hq
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    obtain ⟨h1, h2, hne⟩ := hm1 q₀ hq₀
    refine ⟨by rw [gapIndex_of_lt f h1]; exact (f _).2, by rw [gapIndex_of_lt f h2]; exact (f _).2,
      fun he => hne (hinj_on _ h1 _ h2 he)⟩
  · rw [flatMap_pairs_map]
    refine hm2.map_on ?_
    intro a ha b hb hab
    have ha' : a < k := by
      obtain ⟨q, hq, hqa⟩ := List.mem_flatMap.mp ha
      simp at hqa; rcases hqa with rfl | rfl
      · exact (hlt q hq).1
      · exact (hlt q hq).2
    have hb' : b < k := by
      obtain ⟨q, hq, hqb⟩ := List.mem_flatMap.mp hb
      simp at hqb; rcases hqb with rfl | rfl
      · exact (hlt q hq).1
      · exact (hlt q hq).2
    exact hinj_on a ha' b hb' hab
  · intro i hi
    have hi' : i < pairs.length := by simpa using hi
    obtain ⟨hP, hf1, hf2, hin⟩ := hpath i hi'
    have hq := hlt _ (List.getElem_mem hi')
    simp only [List.getElem_map]
    refine ⟨hP, ?_, ?_, ?_⟩
    · rw [hf1, ofFn_getD _ hq.1, gapIndex_of_lt f hq.1, ofFn_getD _ (f _).2]
    · rw [hf2, ofFn_getD _ hq.2, gapIndex_of_lt f hq.2, ofFn_getD _ (f _).2]
    · intro w hw hwX
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hwX
      simp only [List.getElem_ofFn] at hw
      exact hprop i hi' _ hw (hsites _)
  · intro i hi j hj hij
    exact hdisj i (by simpa using hi) j (by simpa using hj) hij
  · intro i hi
    exact hprop i (by simpa using hi)
  · rwa [← selectedRays_comp P f pairs hlt]

/-- A linkage on the radial paths `P` whose pairs are read through a choice `f` of radial paths is a
linkage on the chosen radial paths. -/
theorem IsRayLinkage.unreindex {S : Society} {k K : ℕ} {P : Fin K → Path} {f : Fin k → Fin K}
    {pairs : List (ℕ × ℕ)} {L : List Path} {O : Subgraph}
    (hlt : ∀ q ∈ pairs, q.1 < k ∧ q.2 < k)
    (h : IsRayLinkage S P (pairs.map fun q => (gapIndex f q.1, gapIndex f q.2)) L O) :
    IsRayLinkage S (fun i => P (f i)) pairs L O := by
  obtain ⟨⟨hm1, hm2⟩, ⟨hlen, hpath, hdisj⟩, hprop, hcot⟩ := h
  refine ⟨⟨fun q hq => ⟨(hlt q hq).1, (hlt q hq).2, fun he => ?_⟩, ?_⟩,
    ⟨by simpa using hlen, fun i hi => ?_, fun i hi j hj hij => ?_⟩, fun i hi => ?_, ?_⟩
  · exact (hm1 _ (List.mem_map_of_mem (f := fun q => (gapIndex f q.1, gapIndex f q.2)) hq)).2.2
      (by simp only; rw [he])
  · rw [flatMap_pairs_map] at hm2
    exact hm2.of_map _
  · have hi' : i < (pairs.map fun q => (gapIndex f q.1, gapIndex f q.2)).length := by simpa using hi
    obtain ⟨hP, hf1, hf2, hin⟩ := hpath i hi'
    have hq := hlt _ (List.getElem_mem hi)
    simp only [List.getElem_map] at hf1 hf2
    refine ⟨hP, ?_, ?_, ?_⟩
    · rw [hf1, gapIndex_of_lt f hq.1, ofFn_getD _ (f _).2, ofFn_getD _ hq.1]
    · rw [hf2, gapIndex_of_lt f hq.2, ofFn_getD _ (f _).2, ofFn_getD _ hq.2]
    · intro w hw hwX
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hwX
      simp only [List.getElem_ofFn] at hw ⊢
      exact hin _ hw (List.mem_ofFn.mpr ⟨f ⟨j, by simpa using hj⟩, rfl⟩)
  · exact hdisj i (by simpa using hi) j (by simpa using hj) hij
  · exact hprop i (by simpa using hi)
  · rwa [selectedRays_comp P f pairs hlt]

private theorem unionPaths_append (L₁ L₂ : List Path) :
    (unionPaths (L₁ ++ L₂)).verts = (unionPaths L₁).verts ∪ (unionPaths L₂).verts ∧
    (unionPaths (L₁ ++ L₂)).edges = (unionPaths L₁).edges ∪ (unionPaths L₂).edges := by
  constructor <;> ext x <;> simp [unionPaths, or_and_right, exists_or]

private theorem selectedRays_append {K : ℕ} (P : Fin K → Path) (p₁ p₂ : List (ℕ × ℕ)) :
    selectedRays P (p₁ ++ p₂) = selectedRays P p₁ ++ selectedRays P p₂ := by
  simp [selectedRays, List.flatMap_append]

/-- Two radial path linkages with distinct ends and disjoint paths form one radial path linkage. -/
theorem IsRayLinkage.append {S : Society} {K : ℕ} {P : Fin K → Path}
    {p₁ p₂ : List (ℕ × ℕ)} {L₁ L₂ : List Path} {O : Subgraph}
    (h₁ : IsRayLinkage S P p₁ L₁ O) (h₂ : IsRayLinkage S P p₂ L₂ O)
    (hnd : ((p₁ ++ p₂).flatMap fun q => [q.1, q.2]).Nodup)
    (hdisj : ∀ a ∈ L₁, ∀ b ∈ L₂, Disjoint {v | v ∈ a.verts} {v | v ∈ b.verts}) :
    IsRayLinkage S P (p₁ ++ p₂) (L₁ ++ L₂) O := by
  obtain ⟨⟨hm1, _⟩, ⟨hlen1, hpath1, hdisj1⟩, hprop1, hcot1⟩ := h₁
  obtain ⟨⟨hm1', _⟩, ⟨hlen2, hpath2, hdisj2⟩, hprop2, hcot2⟩ := h₂
  have hget : ∀ k, (L₁ ++ L₂).getD k ⟨[], []⟩ =
      if k < p₁.length then L₁.getD k ⟨[], []⟩ else L₂.getD (k - p₁.length) ⟨[], []⟩ := by
    intro k
    split_ifs with hk
    · rw [List.getD_append _ _ _ _ (by wr_omega)]
    · rw [List.getD_append_right _ _ _ _ (by wr_omega), hlen1]
  have hmem1 : ∀ k < p₁.length, L₁.getD k ⟨[], []⟩ ∈ L₁ := fun k hk => by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
  have hmem2 : ∀ k < p₂.length, L₂.getD k ⟨[], []⟩ ∈ L₂ := fun k hk => by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
  refine ⟨⟨fun q hq => ?_, hnd⟩, ⟨by simp [hlen1, hlen2], ?_, ?_⟩, ?_, ?_⟩
  · rcases List.mem_append.mp hq with h | h
    · exact hm1 q h
    · exact hm1' q h
  · intro k hk
    rw [hget k]
    split_ifs with hk1
    · simpa [List.getElem_append_left hk1] using hpath1 k hk1
    · have hk2 : k - p₁.length < p₂.length := by simp at hk; wr_omega
      have := hpath2 (k - p₁.length) hk2
      simpa [List.getElem_append_right (Nat.le_of_not_lt hk1)] using this
  · intro k₁ hk₁ k₂ hk₂ hne
    simp only [List.length_append] at hk₁ hk₂
    rw [hget k₁, hget k₂]
    split_ifs with h1 h2 h2
    · exact hdisj1 k₁ h1 k₂ h2 hne
    · exact hdisj _ (hmem1 k₁ h1) _ (hmem2 _ (by wr_omega))
    · exact (hdisj _ (hmem1 k₂ h2) _ (hmem2 _ (by wr_omega))).symm
    · exact hdisj2 _ (by wr_omega) _ (by wr_omega) (by wr_omega)
  · intro k hk
    simp only [List.length_append] at hk
    rw [hget k]
    split_ifs with hk1
    · exact hprop1 k hk1
    · exact hprop2 _ (by wr_omega)
  · unfold IsCoterminal Subgraph.AgreesOn at hcot1 hcot2 ⊢
    rw [selectedRays_append, (unionPaths_append L₁ L₂).1, (unionPaths_append L₁ L₂).2,
      (unionPaths_append _ _).1, (unionPaths_append _ _).2, Set.union_inter_distrib_right,
      Set.union_inter_distrib_right, Set.union_inter_distrib_right, Set.union_inter_distrib_right,
      hcot1.1, hcot1.2, hcot2.1, hcot2.2]
    exact ⟨rfl, rfl⟩

end

end MinorDecomp
