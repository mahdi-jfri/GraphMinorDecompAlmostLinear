module

public import MinorDecomp.Wall.GallaiJumps
import MinorDecomp.Wram.FastArithHook

/-!
# Consecutive-pair families for the forest program

Corollary 6.5 of GSW, arXiv:2504.02532v1, forms one family set from
each pair of consecutive columns. This file exposes the equivalence between
its family paths and column jumps, using the argument of `corollary_gg`.
-/

namespace MinorDecomp.Wall

@[expose] public section

/-- The vertex set of a consecutive pair in GSW Corollary 6.5. -/
def flatConsecutivePair {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : ℕ} (hw : 2 ≤ w)
    (𝒢 : Fin w → FinSubgraph G) (k : Fin (w - 1)) : Finset V :=
  (𝒢 ⟨k.1, by omega⟩).verts ∪ (𝒢 ⟨k.1 + 1, by omega⟩).verts

/-- The family of consecutive column pairs in GSW Corollary 6.5. -/
def flatConsecutiveFamily {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : ℕ} (hw : 2 ≤ w)
    (𝒢 : Fin w → FinSubgraph G) : Finset (Finset V) :=
  Finset.univ.image (flatConsecutivePair hw 𝒢)

/-- Consecutive pairs cover all columns when there are at least two columns. -/
theorem flatConsecutiveFamily_union {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : ℕ} (hw : 2 ≤ w)
    (𝒢 : Fin w → FinSubgraph G) :
    unionFamily (flatConsecutiveFamily hw 𝒢) = seqVerts 𝒢 := by
  classical
  let X_of := flatConsecutivePair hw 𝒢
  let 𝒜 := flatConsecutiveFamily hw 𝒢
  ext v
  simp only [unionFamily, flatConsecutiveFamily, seqVerts, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
    true_and, id_eq]
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, hv⟩
    rcases Finset.mem_union.mp hv with h | h
    · exact ⟨⟨k.1, by omega⟩, h⟩
    · exact ⟨⟨k.1 + 1, by omega⟩, h⟩
  · rintro ⟨i, hi⟩
    by_cases hlast : i.1 + 1 < w
    · exact ⟨X_of ⟨i.1, by omega⟩, ⟨⟨i.1, by omega⟩, rfl⟩, Finset.mem_union_left _ hi⟩
    · have hi_pos : 1 ≤ i.1 := by omega
      refine ⟨X_of ⟨i.1 - 1, by omega⟩, ⟨⟨i.1 - 1, by omega⟩, rfl⟩, Finset.mem_union_right _ ?_⟩
      have heq_i : (⟨i.1 - 1 + 1, by omega⟩ : Fin w) = i := Fin.ext (by dsimp; omega)
      rwa [heq_i]

/-- Vertices of disjoint columns share no consecutive-pair set exactly
when their column indices are independent. -/
theorem flatConsecutiveFamily_no_common_iff {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : ℕ} (hw : 2 ≤ w)
    (𝒢 : Fin w → FinSubgraph G)
    (hdisj : ∀ i j : Fin w, i ≠ j → Disjoint (𝒢 i).verts (𝒢 j).verts)
    {i j : Fin w} {u v : V}
    (hu : u ∈ (𝒢 i).verts) (hv : v ∈ (𝒢 j).verts) :
    (∀ X ∈ flatConsecutiveFamily hw 𝒢, ¬(u ∈ X ∧ v ∈ X)) ↔ SeqIndep i j := by
  classical
  let X_of := flatConsecutivePair hw 𝒢
  let 𝒜 := flatConsecutiveFamily hw 𝒢

  constructor
  · intro hno
    by_contra hnot
    unfold SeqIndep at hnot
    have hdiff : i.1 = j.1 ∨ j.1 = i.1 + 1 ∨ i.1 = j.1 + 1 := by omega
    rcases hdiff with heq | hji | hij
    · have heq' : i = j := Fin.ext heq
      subst heq'
      by_cases hlast : i.1 + 1 < w
      · exact hno (X_of ⟨i.1, by omega⟩) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          ⟨Finset.mem_union_left _ hu, Finset.mem_union_left _ hv⟩
      · have heq_i : (⟨i.1 - 1 + 1, by omega⟩ : Fin w) = i := Fin.ext (by dsimp; omega)
        exact hno (X_of ⟨i.1 - 1, by omega⟩) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          ⟨Finset.mem_union_right _ (by rwa [heq_i]), Finset.mem_union_right _ (by rwa [heq_i])⟩
    · have heq_j : (⟨i.1 + 1, by omega⟩ : Fin w) = j := Fin.ext hji.symm
      exact hno (X_of ⟨i.1, by omega⟩) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        ⟨Finset.mem_union_left _ hu, Finset.mem_union_right _ (by rwa [heq_j])⟩
    · have heq_i : (⟨j.1 + 1, by omega⟩ : Fin w) = i := Fin.ext hij.symm
      exact hno (X_of ⟨j.1, by omega⟩) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        ⟨Finset.mem_union_right _ (by rwa [heq_i]), Finset.mem_union_left _ hv⟩
  · intro hind X hX ⟨huX, hvX⟩
    rcases Finset.mem_image.mp hX with ⟨k, _, rfl⟩
    have hi_k : i.1 = k.1 ∨ i.1 = k.1 + 1 := by
      rcases Finset.mem_union.mp huX with h | h
      · left; by_contra hne
        exact Finset.disjoint_left.mp (hdisj i ⟨k.1, by omega⟩ (fun he => hne (congrArg Fin.val he))) hu h
      · right; by_contra hne
        exact Finset.disjoint_left.mp (hdisj i ⟨k.1 + 1, by omega⟩ (fun he => hne (congrArg Fin.val he))) hu h
    have hj_k : j.1 = k.1 ∨ j.1 = k.1 + 1 := by
      rcases Finset.mem_union.mp hvX with h | h
      · left; by_contra hne
        exact Finset.disjoint_left.mp (hdisj j ⟨k.1, by omega⟩ (fun he => hne (congrArg Fin.val he))) hv h
      · right; by_contra hne
        exact Finset.disjoint_left.mp (hdisj j ⟨k.1 + 1, by omega⟩ (fun he => hne (congrArg Fin.val he))) hv h
    rcases hind with h | h <;> rcases hi_k with h1 | h1 <;> rcases hj_k with h2 | h2 <;> omega
/-- Family paths of consecutive pairs are precisely column jumps
(GSW Corollary 6.5). -/
theorem flatConsecutiveFamily_path_iff {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : ℕ} (hw : 2 ≤ w)
    (𝒢 : Fin w → FinSubgraph G)
    (hdisj : ∀ i j : Fin w, i ≠ j → Disjoint (𝒢 i).verts (𝒢 j).verts)
    (P : List V) :
    IsFamilyPath G (flatConsecutiveFamily hw 𝒢) P ↔ IsSeqJump G 𝒢 P := by
  classical
  let 𝒜 := flatConsecutiveFamily hw 𝒢
  have hUA := flatConsecutiveFamily_union hw 𝒢
  have hnoX_iff := @flatConsecutiveFamily_no_common_iff V _ G w hw 𝒢 hdisj

  constructor
  · rintro ⟨hPs, hlen, u, v, huh, hvl, huA, hvA, hinner, hnoX⟩
    rw [hUA] at huA hvA
    rcases Finset.mem_biUnion.mp huA with ⟨i, _, hui⟩
    rcases Finset.mem_biUnion.mp hvA with ⟨j, _, hvj⟩
    refine ⟨hPs, hlen, fun x hx => by rw [← hUA]; exact hinner x hx,
      i, j, (hnoX_iff hui hvj).mp hnoX, ⟨u, hui, huh⟩, ⟨v, hvj, hvl⟩⟩
  · rintro ⟨hPs, hlen, hinner, i, j, hij, ⟨u, hui, huh⟩, ⟨v, hvj, hvl⟩⟩
    refine ⟨hPs, hlen, u, v, huh, hvl, ?_, ?_, fun x hx => by rw [hUA]; exact hinner x hx,
      (hnoX_iff hui hvj).mpr hij⟩
    · rw [hUA]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hui⟩
    · rw [hUA]; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hvj⟩

/-- A linkage for consecutive pairs gives the independent jump family
used in the packing branch of GSW Corollary 6.5. -/
theorem flatConsecutiveFamily_linkage_jumps {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : ℕ} (hw : 2 ≤ w)
    (𝒢 : Fin w → FinSubgraph G)
    (hdisj : ∀ i j : Fin w, i ≠ j → Disjoint (𝒢 i).verts (𝒢 j).verts)
    {ℛ : Finset (List V)}
    (hℛ : IsFamilyLinkage G (flatConsecutiveFamily hw 𝒢) ℛ) :
    (∀ P ∈ ℛ, IsSeqJump G 𝒢 P) ∧ PairwiseDisjointPaths ℛ ∧
      HasIndepEndpoints 𝒢 ℛ := by
  classical
  have hnoX_iff := @flatConsecutiveFamily_no_common_iff V _ G w hw 𝒢 hdisj
  refine ⟨fun P hP => (flatConsecutiveFamily_path_iff hw 𝒢 hdisj P).mp
    (hℛ.1 P hP), hℛ.2.1, ?_⟩
  intro P hP Q hQ u hu v hv hdiff i j hui hvj
  rw [← hnoX_iff hui hvj]
  by_cases hPQ : P = Q
  · subst hPQ
    rcases hdiff with hne | huv
    · exact absurd rfl hne
    · obtain ⟨_, _, u₀, v₀, huh, hvl, _, _, _, hnoX⟩ := hℛ.1 P hP
      rcases hu with hu1 | hu2 <;> rcases hv with hv1 | hv2
      · exact absurd ((Option.some.inj (hu1.symm.trans hv1))) huv
      · rw [huh] at hu1; rw [hvl] at hv2
        rw [← Option.some.inj hu1, ← Option.some.inj hv2]; exact hnoX
      · rw [hvl] at hu2; rw [huh] at hv1
        intro X hX ⟨ha, hb⟩
        exact hnoX X hX ⟨Option.some.inj hv1 ▸ hb, Option.some.inj hu2 ▸ ha⟩
      · exact absurd ((Option.some.inj (hu2.symm.trans hv2))) huv
  · exact fun X hX => hℛ.2.2 X hX P hP Q hQ hPQ u hu v hv

/-- Mapping the vertices of each column also maps its consecutive-pair family.
This identifies the family seen by the native and finite forest arguments. -/
theorem flatConsecutiveFamily_image {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {w : ℕ} (hw : 2 ≤ w)
    (𝒢 : Fin w → FinSubgraph G) (ℋ : Fin w → FinSubgraph H) (f : V → W)
    (hcols : ∀ i, ((𝒢 i).verts).image f = (ℋ i).verts) :
    (flatConsecutiveFamily hw 𝒢).image (fun X => X.image f) =
      flatConsecutiveFamily hw ℋ := by
  classical
  unfold flatConsecutiveFamily
  rw [Finset.image_image]
  congr 1
  funext k
  simp only [Function.comp_apply, flatConsecutivePair, Finset.image_union, hcols]

end

end MinorDecomp.Wall
