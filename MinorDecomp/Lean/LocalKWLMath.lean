module

public import MinorDecomp.Lean.LocalKWLCollect
public import MinorDecomp.Lean.LocalKWLSel
public import MinorDecomp.Lean.LocalChip
public import MinorDecomp.Lean.LocalSearchMath
import MinorDecomp.Wram.FastArithHook

/-!
# The mathematics of the search of Korhonen's Lemma 7.4

The proof of Lemma 7.4 looks at the witnesses `(B₁, B₂)` that `Ā`
is not `k`-well-linked with `|V(B₁)| < s`. These are the candidates (`KwCand`). Among them it
returns one with the least `λ(B₁) + λ(B₂)` (`kwSum`, where `λ(B₂) = λ(A ∪ B₁)` by
`lam_compl_sdiff`). Such a candidate has both complements linked into `A` (`kwCand_linked`),
because some candidate has the least sum over all witnesses.

That candidate comes from `kwlub_witness_structure_on`. It is a *key* (`KwKey`): the guess
`X = bd(A) \ bd(B₂)`, `Z = bd(B₁) ∩ bd(A)` finds it, since it satisfies the condition of the
recursion of Lemma 7.3 for `I = inc(X) \ A`, the seed `Z`, the bound `s - 1` on `|V(B₁)|` and
the bound `|Z| + k - 1` on `λ(B₁)` (`KwKey.lcCond`). Every key comes from some list of digits
(`exists_kwKey_on`), so the loop over all guesses finds a candidate whenever `Ā` is not
`k`-well-linked.
-/

public section

namespace MinorDecomp

open HGraph

variable {G : HGraph ℕ ℕ}

/-- For `B ⊆ Ā`, the rest `Ā \ B` has the order of `A ∪ B`. -/
lemma lam_compl_sdiff (G : HGraph ℕ ℕ) (A B : Finset ℕ) :
    G.lam (G.compl A \ B) = G.lam (A ∪ B) := by
  rw [show G.compl A \ B = G.compl (A ∪ B) by
    rw [HGraph.compl, HGraph.compl, sdiff_sdiff_left], lam_compl]

/-- A candidate for `B₁`: `(B, Ā \ B)` is a witness that `Ā` is not `k`-well-linked in which
either side may be the one of order `< k`, and `|V(B)| < s`. -/
@[expose] def KwCand (G : HGraph ℕ ℕ) (s k : ℕ) (A B : Finset ℕ) : Prop :=
  G.IsSymNonKWLWitness k (G.compl A) B (G.compl A \ B) ∧ (G.edgeVerts B).card < s

/-- The value `λ(B₁) + λ(B₂)` that the search makes least, with `λ(B₂) = λ(A ∪ B₁)`. -/
@[expose] def kwSum (G : HGraph ℕ ℕ) (A B : Finset ℕ) : ℕ := G.lam B + G.lam (A ∪ B)

/-- The test of the program: a candidate is a set `B ⊆ E(G)` disjoint from `A` with
`λ(B) < λ(A)`, `λ(A ∪ B) < λ(A)`, one of them `< k`, and `|V(B)| < s`. -/
lemma kwCand_iff {s k : ℕ} {A B : Finset ℕ} (hB : B ⊆ G.edges) :
    KwCand G s k A B ↔ Disjoint B A ∧ G.lam B < G.lam A ∧ G.lam (A ∪ B) < G.lam A ∧
      (G.lam B < k ∨ G.lam (A ∪ B) < k) ∧ (G.edgeVerts B).card < s := by
  unfold KwCand IsSymNonKWLWitness
  rw [lam_compl, lam_compl_sdiff]
  constructor
  · rintro ⟨⟨hu, -, h1, h2, h3⟩, h4⟩
    refine ⟨Finset.disjoint_left.mpr fun e he heA => ?_, h1, h2, h3, h4⟩
    have : e ∈ G.compl A := hu ▸ Finset.mem_union_left _ he
    exact (mem_compl.mp this).2 heA
  · rintro ⟨hd, h1, h2, h3, h4⟩
    refine ⟨⟨?_, Finset.disjoint_sdiff, h1, h2, h3⟩, h4⟩
    refine Finset.union_sdiff_of_subset fun _ he => mem_compl.mpr ⟨hB he, ?_⟩
    exact Finset.disjoint_left.mp hd he

lemma KwCand.subset_edges {s k : ℕ} {A B : Finset ℕ} (h : KwCand G s k A B) : B ⊆ G.edges :=
  fun _ he => (mem_compl.mp (h.1.1 ▸ Finset.mem_union_left _ he)).1

/-- **The linkedness of Lemma 7.4.** A candidate whose sum is at most that of every witness has
both complements linked into `A`. -/
theorem kwCand_linked {s k : ℕ} {A C : Finset ℕ} (hA : A ⊆ G.edges) (hC : KwCand G s k A C)
    (hmin : ∀ C₁ C₂ : Finset ℕ, G.IsSymNonKWLWitness k (G.compl A) C₁ C₂ →
      kwSum G A C ≤ G.lam C₁ + G.lam C₂) :
    G.IsLinkedInto (G.compl C) A ∧ G.IsLinkedInto (G.compl (G.compl A \ C)) A :=
  symNonKWLWitness_minSum_linked hA hC.1 fun D₁ D₂ hD => by
    rw [lam_compl_sdiff]; exact hmin D₁ D₂ hD

/-- A key of the search: a candidate `B` with the least sum over all witnesses, which the guess
`(X, Z)` finds. -/
structure KwKey (G : HGraph ℕ ℕ) (s k : ℕ) (A X Z B : Finset ℕ) : Prop where
  cand : KwCand G s k A B
  inc : kwInc G X A ⊆ B
  zb : Z ⊆ G.bd B
  lam : (G.bd B \ Z).card < k
  comp : ∀ C, G.IsInternalComponent B C → (C ∩ kwInc G X A).Nonempty
  min : ∀ C₁ C₂ : Finset ℕ, G.IsSymNonKWLWitness k (G.compl A) C₁ C₂ →
    kwSum G A B ≤ G.lam C₁ + G.lam C₂

/-- A key satisfies the condition of the recursion of Lemma 7.3 for `I = inc(X) \ A`, the seed
`Z`, the bound `s - 1` on `|V(B)|` and the bound `|Z| + k - 1` on `λ(B)`. -/
lemma KwKey.lcCond {s k : ℕ} {A X Z B : Finset ℕ} (h : KwKey G s k A X Z B) :
    LcCond G (s - 1) (Z.card + k - 1) (kwInc G X A) Z B := by
  have hlam : G.lam B < Z.card + k := by
    have h1 := Finset.card_sdiff_add_card_eq_card h.zb
    unfold HGraph.lam
    have := h.lam
    wr_omega
  refine ⟨h.inc, h.cand.subset_edges, ?_, h.zb, by wr_omega, h.comp⟩
  have := h.cand.2
  wr_omega

/-- **Every key comes from a guess**, for `G` unbreakable on a closed set `R` that contains `A`.
When `Ā` is not `k`-well-linked, some list of digits for the list `bdl` of `bd(A)` gives the pair
`(X, Z)` of a key. -/
theorem exists_kwKey_on {s k : ℕ} {A : Finset ℕ} {R : Set ℕ} (hA : A ⊆ G.edges)
    (hR : G.IsClosedSet R) (hAR : A ⊆ G.edgesIn R) (hunbr : G.IsUnbreakableOn R s k)
    (hnot : ¬ G.IsKWellLinked k (G.compl A)) {bdl : List ℕ} (hbdl : bdl.toFinset = G.bd A) :
    ∃ D : List ℕ, ∃ B : Finset ℕ, D.length = bdl.length ∧ (∀ x ∈ D, x < 3) ∧
      KwKey G s k A (kwSelL bdl D 2).toFinset (kwSelL bdl D 1).toFinset B := by
  obtain ⟨B₁, B₂, hu, hd, hV, hl1, hl2, hk, -, -, hXZ, hZA, hZB, -, hBZ, hI, hcomp, hmin⟩ :=
    kwlub_witness_structure_on hA hR hAR hunbr hnot
  have hB₂ : B₂ = G.compl A \ B₁ := by
    rw [← hu, Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint hd.symm]
  subst hB₂
  obtain ⟨D, hDl, hD3, hX, hZ⟩ := kwSel_guess (bdl := bdl) hXZ (hbdl ▸ hZA)
  refine ⟨D, B₁, hDl, hD3, ⟨⟨⟨hu, hd, by rwa [lam_compl], by rwa [lam_compl], hk⟩, hV⟩, ?_, ?_,
    ?_, ?_, ?_⟩⟩
  · rw [hX]; exact hI
  · rw [hZ]; exact hZB
  · rw [hZ]; exact hBZ
  · rw [hX]; exact hcomp
  · intro C₁ C₂ hC
    unfold kwSum
    rw [← lam_compl_sdiff]
    exact hmin C₁ C₂ hC

end MinorDecomp
