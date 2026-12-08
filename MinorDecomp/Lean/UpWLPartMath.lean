module

public import MinorDecomp.Lean.LocalKWL
public import MinorDecomp.Lean.DownWLPartMath
import MinorDecomp.Wram.FastArithHook

/-!
# The process of Korhonen's Lemma 10.1

Lemma 10.1 runs Lemma 7.4 again and again to split `Ā` into classes
`C₁, …, C_h, C_{h+1}`. The program runs it inside the superbranch store, on the hyperedges of one
torso. These form a closed set `R` of hyperedges of the arena `G` (`IsClosedSet`): no vertex lies
in a hyperedge of `R` and in one outside. So we state the process for a closed set `R` that
contains `A`: the classes partition `R \ A`, and every order is taken in `G`. The last class is
the rest, `R \ (A ∪ C₁ ∪ … ∪ C_h)` (`kpLast`).

The invariant `KpInv` is the one of the paper: the classes are non-empty and
disjoint, the first `h` have fewer than `s` vertices and at most `M` hyperedges,
`∑ 2^{λ(C_i)} ≤ 2^{λ(A)}`, the complement of each class is linked into `A`, and at most one class
has order at least `k`.

* `KpInv.init`: the start, with no class but the last.
* `KpInv.split`: Case 1 of the proof. Lemma 7.4 on `A ∪ C₁ ∪ … ∪ C_h` returns a set `B`; its part
  `B ∩ R` becomes a new class. Lemma 7.4 sees the whole arena, so `B` may have hyperedges outside
  `R`; dropping them keeps every bound, since the order is additive over a closed set.
* `KpInv.refine`: Case 2. Lemma 7.2, run by the program of Lemma 9.6 on one class, splits it into
  `k`-well-linked parts.
* `kpLast_kwl`: when Lemma 7.4 finds `Ā` for `A ∪ C₁ ∪ … ∪ C_h` `k`-well-linked, the last class
  is `k`-well-linked.
-/

@[expose] public section

open Finset

namespace MinorDecomp

open HGraph DownWL

namespace HGraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

omit [DecidableEq V] in
lemma compl_inter_edgesIn (G : HGraph V E) (R : Set E) (A : Finset E) :
    G.compl A ∩ G.edgesIn R = G.edgesIn R \ A := by
  ext e
  simp only [mem_inter, HGraph.mem_compl, mem_sdiff, mem_edgesIn]
  tauto

omit [DecidableEq V] in
lemma compl_sdiff_edgesIn (G : HGraph V E) {R : Set E} {A : Finset E}
    (hA : A ⊆ G.edgesIn R) : G.compl A \ G.edgesIn R = G.edges \ G.edgesIn R := by
  ext e
  simp only [mem_sdiff, HGraph.mem_compl]
  exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, fun h => h3 (hA h)⟩, h3⟩⟩

/-- For `A` in a closed set `R`, the rest of `R` has the order of `A`. -/
lemma IsClosedSet.lam_edgesIn_sdiff {G : HGraph V E} {R : Set E} (hR : G.IsClosedSet R)
    {A : Finset E} (hA : A ⊆ G.edgesIn R) : G.lam (G.edgesIn R \ A) = G.lam A := by
  rw [← G.lam_compl A, hR.lam_add (G.compl A), compl_inter_edgesIn, compl_sdiff_edgesIn G hA,
    hR.lam_out, add_zero]

/-- Adding the hyperedges outside a closed set does not change the order of a set inside it. -/
lemma IsClosedSet.lam_union_out {G : HGraph V E} {R : Set E} (hR : G.IsClosedSet R)
    {X : Finset E} (hX : X ⊆ G.edgesIn R) :
    G.lam (X ∪ (G.edges \ G.edgesIn R)) = G.lam X := by
  rw [hR.lam_add]
  have h1 : (X ∪ (G.edges \ G.edgesIn R)) ∩ G.edgesIn R = X := by
    ext e
    simp only [mem_union, mem_inter, mem_sdiff]
    exact ⟨fun ⟨h, h'⟩ => h.elim id fun h'' => absurd h' h''.2, fun h => ⟨Or.inl h, hX h⟩⟩
  have h2 : (X ∪ (G.edges \ G.edgesIn R)) \ G.edgesIn R = G.edges \ G.edgesIn R := by
    ext e
    simp only [mem_union, mem_sdiff]
    exact ⟨fun ⟨h, h'⟩ => h.elim (fun h'' => absurd (hX h'') h') fun h'' => h'',
      fun h => ⟨Or.inr h, h.2⟩⟩
  rw [h1, h2, hR.lam_out, add_zero]

/-- If a set `X` inside a closed set `R` together with all hyperedges outside `R` is
`k`-well-linked, then `X` is `k`-well-linked: a bipartition of `X` extends by putting the
outside on one side, and this changes no order. -/
lemma IsClosedSet.isKWellLinked_of_union_out {G : HGraph V E} {R : Set E}
    (hR : G.IsClosedSet R) {k : ℕ} {X : Finset E} (hX : X ⊆ G.edgesIn R)
    (h : G.IsKWellLinked k (X ∪ (G.edges \ G.edgesIn R))) : G.IsKWellLinked k X := by
  intro B₁ B₂ hu hd
  have hB₁ : B₁ ⊆ G.edgesIn R := fun e he => hX (hu ▸ mem_union_left _ he)
  have hB₂ : B₂ ⊆ G.edgesIn R := fun e he => hX (hu ▸ mem_union_right _ he)
  have hu' : (B₁ ∪ (G.edges \ G.edgesIn R)) ∪ B₂ = X ∪ (G.edges \ G.edgesIn R) := by
    rw [← hu]; ext e; simp only [mem_union]; tauto
  have hd' : Disjoint (B₁ ∪ (G.edges \ G.edgesIn R)) B₂ := by
    rw [disjoint_union_left]
    exact ⟨hd, disjoint_left.mpr fun e he he' => (mem_sdiff.mp he).2 (hB₂ he')⟩
  have e1 := hR.lam_union_out hX
  have e2 := hR.lam_union_out hB₁
  rcases h _ _ hu' hd' with h1 | h1 | ⟨h1, h2⟩
  · left; wr_omega
  · right; left; wr_omega
  · right; right; exact ⟨by wr_omega, h2⟩

/-- A linked set stays linked into any set between its two ends. -/
lemma IsLinkedInto.mono_inner {G : HGraph V E} {A B Y : Finset E} (h : G.IsLinkedInto B A)
    (hAY : A ⊆ Y) (hYB : Y ⊆ B) : G.IsLinkedInto B Y :=
  ⟨hYB, fun X hYX hXB => h.2 X (hAY.trans hYX) hXB⟩

/-- For `A` in a closed set `R`: if the complement of `Y` is linked into `A`, then so is the
complement of the part of `Y` in `R`. -/
lemma IsClosedSet.linkedInto_compl_inter {G : HGraph V E} {R : Set E} (hR : G.IsClosedSet R)
    {Y A : Finset E} (hA : A ⊆ G.edgesIn R) (h : G.IsLinkedInto (G.compl Y) A) :
    G.IsLinkedInto (G.compl (Y ∩ G.edgesIn R)) A := by
  have hsub : G.compl Y ⊆ G.compl (Y ∩ G.edgesIn R) := fun e he => by
    rw [HGraph.mem_compl] at he ⊢
    exact ⟨he.1, fun h' => he.2 (mem_inter.mp h').1⟩
  refine ⟨h.1.trans hsub, fun X hAX hXC => ?_⟩
  have hXR : X ∩ G.edgesIn R ⊆ G.compl Y := fun e he => by
    obtain ⟨heX, heR⟩ := mem_inter.mp he
    obtain ⟨heG, hn⟩ := HGraph.mem_compl.mp (hXC heX)
    exact HGraph.mem_compl.mpr ⟨heG, fun hY => hn (mem_inter.mpr ⟨hY, heR⟩)⟩
  have h1 := h.2 (X ∩ G.edgesIn R) (subset_inter hAX hA) hXR
  have h2 := hR.lam_inter_le X
  have h3 := hR.lam_inter_le Y
  rw [lam_compl] at h1 ⊢
  wr_omega

end HGraph

/-! ## The invariant -/

variable {G : HGraph ℕ ℕ} {R : Set ℕ}

/-- The last class of Lemma 10.1: the hyperedges in `R` outside `A` and the other classes. -/
noncomputable def kpLast (G : HGraph ℕ ℕ) (R : Set ℕ) (A : List ℕ) (Cs : List (List ℕ)) :
    Finset ℕ :=
  G.edgesIn R \ (A ++ Cs.flatten).toFinset

/-- **The invariant of Lemma 10.1**, for the classes `Cs` and the last
class `kpLast G R A Cs`. -/
structure KpInv (G : HGraph ℕ ℕ) (R : Set ℕ) (s k M : ℕ) (A : List ℕ) (Cs : List (List ℕ)) :
    Prop where
  nodup : (A ++ Cs.flatten).Nodup
  sub : ∀ e ∈ Cs.flatten, e ∈ G.edgesIn R
  ne : ∀ C ∈ Cs, C ≠ []
  last_ne : (kpLast G R A Cs).Nonempty
  verts : ∀ C ∈ Cs, (G.edgeVerts C.toFinset).card < s
  len : ∀ C ∈ Cs, C.length ≤ M
  weight : pwWeight G Cs + 2 ^ G.lam (kpLast G R A Cs) ≤ 2 ^ G.lam A.toFinset
  link : ∀ C ∈ Cs, G.IsLinkedInto (G.compl C.toFinset) A.toFinset
  link_last : G.IsLinkedInto (G.compl (kpLast G R A Cs)) A.toFinset
  one : pwBig G k Cs + (if k ≤ G.lam (kpLast G R A Cs) then 1 else 0) ≤ 1

/-- The hyperedges of `A` and of the classes lie in `R`. -/
lemma kp_sub {A : List ℕ} {Cs : List (List ℕ)} (hA : A.toFinset ⊆ G.edgesIn R)
    (hsub : ∀ e ∈ Cs.flatten, e ∈ G.edgesIn R) : (A ++ Cs.flatten).toFinset ⊆ G.edgesIn R := by
  intro e he
  rcases List.mem_append.mp (List.mem_toFinset.mp he) with h | h
  · exact hA (List.mem_toFinset.mpr h)
  · exact hsub e h

/-- The last class has the order of `A ∪ C₁ ∪ … ∪ C_h`. -/
lemma kpLast_lam (hR : G.IsClosedSet R) {A : List ℕ} {Cs : List (List ℕ)}
    (hA : A.toFinset ⊆ G.edgesIn R) (hsub : ∀ e ∈ Cs.flatten, e ∈ G.edgesIn R) :
    G.lam (kpLast G R A Cs) = G.lam (A ++ Cs.flatten).toFinset :=
  hR.lam_edgesIn_sdiff (kp_sub hA hsub)

/-- The complement of the last class is `A ∪ C₁ ∪ … ∪ C_h` with the hyperedges outside `R`. -/
lemma compl_kpLast {A : List ℕ} {Cs : List (List ℕ)} (hA : A.toFinset ⊆ G.edgesIn R)
    (hsub : ∀ e ∈ Cs.flatten, e ∈ G.edgesIn R) :
    G.compl (kpLast G R A Cs) = (A ++ Cs.flatten).toFinset ∪ (G.edges \ G.edgesIn R) := by
  have hs := kp_sub hA hsub
  ext e
  simp only [kpLast, HGraph.mem_compl, mem_sdiff, mem_union]
  constructor
  · rintro ⟨heG, hn⟩
    by_cases heR : e ∈ G.edgesIn R
    · exact Or.inl (by by_contra h; exact hn ⟨heR, h⟩)
    · exact Or.inr ⟨heG, heR⟩
  · rintro (h | ⟨heG, heR⟩)
    · exact ⟨edgesIn_subset _ _ (hs h), fun ⟨_, h'⟩ => h' h⟩
    · exact ⟨heG, fun ⟨h', _⟩ => heR h'⟩

/-- **The start of Lemma 10.1**: no class but the last, which is `R \ A`. It needs `R \ A` to be
non-empty. -/
lemma KpInv.init (hR : G.IsClosedSet R) {s k M : ℕ} {A : List ℕ} (hAn : A.Nodup)
    (hA : A.toFinset ⊆ G.edgesIn R) (hne : (G.edgesIn R \ A.toFinset).Nonempty) :
    KpInv G R s k M A [] where
  nodup := by simpa using hAn
  sub := by simp
  ne := by simp
  last_ne := by simpa [kpLast] using hne
  verts := by simp
  len := by simp
  weight := by
    rw [kpLast_lam hR hA (by simp)]
    simp [pwWeight]
  link := by simp
  link_last := by
    have h := hR.linkedInto_compl_inter hA (Y := G.compl A.toFinset)
      (by rw [compl_compl _ ((hA.trans (edgesIn_subset _ _)))]; exact isLinkedInto_refl _ _)
    rw [compl_inter_edgesIn] at h
    simpa [kpLast] using h
  one := by
    simp only [pwBig, List.filter_nil, List.length_nil, zero_add]
    split_ifs <;> wr_omega

/-- **Case 1 of Lemma 10.1**. Lemma 7.4 on `A' = A ∪ C₁ ∪ … ∪ C_h` returns a
set `B` (`KwSplit`), and `B'` lists the hyperedges of `B` in `R`, with at most `M` of them. Then
`B'` is a new class. -/
theorem KpInv.split (hR : G.IsClosedSet R) {s k M : ℕ} {A : List ℕ} {Cs : List (List ℕ)}
    (hI : KpInv G R s k M A Cs) (hA : A.toFinset ⊆ G.edgesIn R) {B : Finset ℕ}
    (hB : KwSplit G s k (A ++ Cs.flatten).toFinset B) {B' : List ℕ} (hB'n : B'.Nodup)
    (hB' : B'.toFinset = B ∩ G.edgesIn R) (hM : B'.length ≤ M) :
    KpInv G R s k M A (Cs ++ [B']) := by
  obtain ⟨hBc, hBV, hl1, hl2, hlk, hL1, hL2⟩ := hB
  wr_set A' := (A ++ Cs.flatten).toFinset with hA'
  have hA'R : A' ⊆ G.edgesIn R := kp_sub hA hI.sub
  have hlast := kpLast_lam hR hA hI.sub
  -- the new class and the new last class
  have hB'sub : ∀ e ∈ B', e ∈ G.edgesIn R := fun e he =>
    (mem_inter.mp (hB' ▸ List.mem_toFinset.mpr he)).2
  have hB'B : ∀ e ∈ B', e ∈ B := fun e he =>
    (mem_inter.mp (hB' ▸ List.mem_toFinset.mpr he)).1
  have hB'A : ∀ e ∈ B', e ∉ A' := fun e he heA => (HGraph.mem_compl.mp (hBc (hB'B e he))).2 heA
  have hflat : (A ++ (Cs ++ [B']).flatten).toFinset = A' ∪ B'.toFinset := by
    ext e; simp [hA']
  have hnewLast : kpLast G R A (Cs ++ [B']) = (G.compl A' \ B) ∩ G.edgesIn R := by
    rw [kpLast, hflat]
    ext e
    simp only [mem_sdiff, mem_union, mem_inter, HGraph.mem_compl, hB']
    constructor
    · rintro ⟨heR, hn⟩
      exact ⟨⟨⟨edgesIn_subset _ _ heR, fun h => hn (Or.inl h)⟩,
        fun h => hn (Or.inr ⟨h, heR⟩)⟩, heR⟩
    · rintro ⟨⟨⟨-, hnA⟩, hnB⟩, heR⟩
      exact ⟨heR, fun h => h.elim hnA fun h' => hnB h'.1⟩
  have hl1' : G.lam B'.toFinset < G.lam A' := by
    rw [hB']; exact lt_of_le_of_lt (hR.lam_inter_le B) hl1
  have hl2' : G.lam (kpLast G R A (Cs ++ [B'])) < G.lam A' := by
    rw [hnewLast]; exact lt_of_le_of_lt (hR.lam_inter_le _) hl2
  have hlastC : G.lam (kpLast G R A Cs) = G.lam A' := hlast
  -- the new last class is the old one without `B'`
  have hlastsplit : kpLast G R A (Cs ++ [B']) = kpLast G R A Cs \ B'.toFinset := by
    rw [kpLast, kpLast, hflat]
    ext e; simp only [mem_sdiff, mem_union]; tauto
  have hB'last : B'.toFinset ⊆ kpLast G R A Cs := fun e he => by
    rw [kpLast, mem_sdiff]
    exact ⟨hB'sub e (List.mem_toFinset.mp he), hB'A e (List.mem_toFinset.mp he)⟩
  have hB'ne : B' ≠ [] := by
    rintro rfl
    have : kpLast G R A (Cs ++ [[]]) = kpLast G R A Cs := by
      rw [hlastsplit]; simp
    rw [this] at hl2'; wr_omega
  have hnewne : (kpLast G R A (Cs ++ [B'])).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h0
    rw [hlastsplit, sdiff_eq_empty_iff_subset] at h0
    have : kpLast G R A Cs = B'.toFinset := Subset.antisymm h0 hB'last
    rw [this] at hlastC; wr_omega
  -- the complement of the old last class sits between `A'` and the complements
  have hA'G : A' ⊆ G.edges := hA'R.trans (edgesIn_subset _ _)
  have hcl := compl_kpLast (G := G) (R := R) hA hI.sub
  have hA'cl : A' ⊆ G.compl (kpLast G R A Cs) := by rw [hcl]; exact subset_union_left
  have hmono : ∀ X : Finset ℕ, X ⊆ kpLast G R A Cs →
      G.compl (kpLast G R A Cs) ⊆ G.compl X := fun X hX e he => by
    rw [HGraph.mem_compl] at he ⊢; exact ⟨he.1, fun h => he.2 (hX h)⟩
  refine ⟨?_, ?_, ?_, hnewne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- nodup
    have h := hI.nodup
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      ← List.append_assoc]
    refine List.nodup_append.mpr ⟨h, hB'n, fun a ha b hb hab => ?_⟩
    subst hab
    exact hB'A a hb (List.mem_toFinset.mpr ha)
  · -- sub
    intro e he
    simp only [List.flatten_append, List.mem_append, List.flatten_cons, List.flatten_nil,
      List.append_nil] at he
    exact he.elim (hI.sub e) (hB'sub e)
  · -- ne
    intro C hC
    rcases List.mem_append.mp hC with h | h
    · exact hI.ne C h
    · rw [List.mem_singleton.mp h]; exact hB'ne
  · -- verts
    intro C hC
    rcases List.mem_append.mp hC with h | h
    · exact hI.verts C h
    · rw [List.mem_singleton.mp h]
      refine lt_of_le_of_lt (card_le_card (G.edgeVerts_mono fun e he => ?_)) hBV
      exact hB'B e (List.mem_toFinset.mp he)
  · -- len
    intro C hC
    rcases List.mem_append.mp hC with h | h
    · exact hI.len C h
    · rw [List.mem_singleton.mp h]; exact hM
  · -- weight
    have h := hI.weight
    rw [pwWeight_append]
    have h2 : pwWeight G [B'] = 2 ^ G.lam B'.toFinset := by simp [pwWeight]
    rw [h2]
    have := two_pow_add_le hl1' hl2'
    rw [← hlastC] at this
    wr_omega
  · -- link
    intro C hC
    rcases List.mem_append.mp hC with h | h
    · exact hI.link C h
    · rw [List.mem_singleton.mp h, hB']
      have h1 := hR.linkedInto_compl_inter hA'R hL1
      exact (h1.mono_inner hA'cl (hmono _ (hB' ▸ hB'last))).trans hI.link_last
  · -- link_last
    rw [hnewLast]
    have h1 := hR.linkedInto_compl_inter hA'R hL2
    have hsub : (G.compl A' \ B) ∩ G.edgesIn R ⊆ kpLast G R A Cs := by
      rw [← hnewLast, hlastsplit]; exact sdiff_subset
    exact (h1.mono_inner hA'cl (hmono _ hsub)).trans hI.link_last
  · -- one
    have h := hI.one
    rw [pwBig_append, pwBig_cons]
    simp only [pwBig, List.filter_nil, List.length_nil, add_zero] at h ⊢
    have hk1 : G.lam B'.toFinset ≤ G.lam B := by rw [hB']; exact hR.lam_inter_le B
    have hk2 : G.lam (kpLast G R A (Cs ++ [B'])) ≤ G.lam (G.compl A' \ B) := by
      rw [hnewLast]; exact hR.lam_inter_le _
    split_ifs at h ⊢ <;> wr_omega

/-- **The end of Case 1**: when Lemma 7.4 finds the complement of `A ∪ C₁ ∪ … ∪ C_h`
`k`-well-linked, the last class is `k`-well-linked. -/
lemma kpLast_kwl (hR : G.IsClosedSet R) {k : ℕ} {A : List ℕ} {Cs : List (List ℕ)}
    (hA : A.toFinset ⊆ G.edgesIn R) (hsub : ∀ e ∈ Cs.flatten, e ∈ G.edgesIn R)
    (h : G.IsKWellLinked k (G.compl (A ++ Cs.flatten).toFinset)) :
    G.IsKWellLinked k (kpLast G R A Cs) := by
  refine hR.isKWellLinked_of_union_out sdiff_subset ?_
  have e : kpLast G R A Cs ∪ (G.edges \ G.edgesIn R) = G.compl (A ++ Cs.flatten).toFinset := by
    rw [kpLast, ← compl_inter_edgesIn]
    have := compl_sdiff_edgesIn G (kp_sub hA hsub)
    ext e
    simp only [mem_union, mem_inter, mem_sdiff, HGraph.mem_compl]
    constructor
    · rintro (⟨⟨h1, h2⟩, _⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2⟩
      · exact ⟨h1, fun h' => h2 (kp_sub hA hsub h')⟩
    · rintro ⟨h1, h2⟩
      by_cases h3 : e ∈ G.edgesIn R
      · exact Or.inl ⟨⟨h1, h2⟩, h3⟩
      · exact Or.inr ⟨h1, h3⟩
  rw [e]; exact h

/-- **Case 2 of Lemma 10.1**, for one class: the program of Lemma 9.6 with
`kk = k` splits the class `C` into `k`-well-linked parts `Ds` (`PwInv.output`). The parts
replace `C`. Here `Es` are the classes already split, all `k`-well-linked. -/
theorem KpInv.refine {s k M : ℕ} {A : List ℕ} {Es Cs Ds : List (List ℕ)} {C : List ℕ}
    (hI : KpInv G R s k M A (Es ++ C :: Cs)) (hperm : Ds.flatten.Perm C)
    (hne : ∀ D ∈ Ds, D ≠ []) (hlam : ∀ D ∈ Ds, G.lam D.toFinset ≤ G.lam C.toFinset)
    (hweight : pwWeight G Ds ≤ 2 ^ G.lam C.toFinset)
    (hlink : ∀ D ∈ Ds, G.IsLinkedInto (G.compl D.toFinset) (G.compl C.toFinset))
    (hbig : pwBig G k Ds ≤ 1) :
    KpInv G R s k M A (Es ++ Ds ++ Cs) := by
  have hCmem : C ∈ Es ++ C :: Cs := by simp
  have hflat : (Es ++ Ds ++ Cs).flatten.Perm (Es ++ C :: Cs).flatten := by
    simp only [List.flatten_append, List.flatten_cons]
    exact ((hperm.append_left _).append_right _).trans (by simp)
  have hlast : kpLast G R A (Es ++ Ds ++ Cs) = kpLast G R A (Es ++ C :: Cs) := by
    unfold kpLast
    congr 1
    ext e; simp only [List.mem_toFinset, List.mem_append]
    rw [hflat.mem_iff]
  have hDsub : ∀ D ∈ Ds, ∀ e ∈ D, e ∈ C := fun D hD e he =>
    hperm.subset (List.mem_flatten.mpr ⟨D, hD, he⟩)
  have hmem : ∀ X ∈ Es ++ Ds ++ Cs, X ∈ Es ++ C :: Cs ∨ X ∈ Ds := by
    intro X hX
    simp only [List.mem_append, List.mem_cons] at hX ⊢
    tauto
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hflat.append_left A).nodup_iff.mpr hI.nodup
  · exact fun e he => hI.sub e (hflat.subset he)
  · intro X hX
    rcases hmem X hX with h | h
    · exact hI.ne X h
    · exact hne X h
  · rw [hlast]; exact hI.last_ne
  · intro X hX
    rcases hmem X hX with h | h
    · exact hI.verts X h
    · refine lt_of_le_of_lt (card_le_card (G.edgeVerts_mono fun e he => ?_)) (hI.verts C hCmem)
      exact List.mem_toFinset.mpr (hDsub X h e (List.mem_toFinset.mp he))
  · intro X hX
    rcases hmem X hX with h | h
    · exact hI.len X h
    · refine le_trans ?_ (hI.len C hCmem)
      have : X.length ≤ Ds.flatten.length := by
        rw [List.length_flatten]
        exact List.le_sum_of_mem (List.mem_map_of_mem h)
      rw [hperm.length_eq] at this; exact this
  · have h := hI.weight
    rw [hlast]
    rw [pwWeight_append, pwWeight_cons] at h
    rw [pwWeight_append, pwWeight_append]
    wr_omega
  · intro X hX
    rcases hmem X hX with h | h
    · exact hI.link X h
    · exact (hlink X h).trans (hI.link C hCmem)
  · rw [hlast]; exact hI.link_last
  · have h := hI.one
    rw [hlast]
    rw [pwBig_append, pwBig_cons] at h
    rw [pwBig_append, pwBig_append]
    have hsmall : G.lam C.toFinset < k → pwBig G k Ds = 0 := by
      intro hC
      unfold pwBig
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro D hD
      have := hlam D hD
      simp only [decide_eq_true_eq, not_le]
      wr_omega
    by_cases hC : k ≤ G.lam C.toFinset
    · rw [ite_eq_left hC] at h
      split_ifs at h ⊢ <;> wr_omega
    · have := hsmall (by wr_omega)
      rw [ite_eq_right hC] at h
      split_ifs at h ⊢ <;> wr_omega

/-- A list of non-empty lists has at most as many lists as entries. -/
lemma kp_length_le_flatten {D : List (List ℕ)} (hne : ∀ C ∈ D, C ≠ []) :
    D.length ≤ D.flatten.length := by
  induction D with
  | nil => simp
  | cons C D ih =>
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    have h1 : 0 < C.length := List.length_pos_iff.mpr (hne C (List.mem_cons_self ..))
    have h2 := ih fun C' hC' => hne C' (List.mem_cons_of_mem _ hC')
    wr_omega

end MinorDecomp
