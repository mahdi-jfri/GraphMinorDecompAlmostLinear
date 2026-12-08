module

public import MinorDecomp.Lean.UpWLSplitInv
import MinorDecomp.Wram.FastArithHook

/-!
# Case 2.3 of Main Lemma 4.4: a split by two hyperedges of a violator

When Lemma 10.1 on `torso(p)` returns a multiplicity-`3`-violator `X` of the arena inside
`torso(p)`, the loop of Main Lemma 4.4 splits `p` by two hyperedges `C ⊆ X` (Lemma 8.2), and puts
both resulting nodes in `P`. This file proves that this keeps the invariant
(`UpInvAt.chip`):

* the new separation `(C ▷ 𝒯, C̄ ▷ 𝒯)` is doubly well-linked by Lemma 10.3
  (`UpInvAt.dwl_of_arena_violator`), so it is mixed-`k`-well-linked, and both new sides are
  well-linked, so invariant 5 at the two new nodes comes from invariant 5 at `p`;
* the new adhesion is the boundary of `C` in `torso(p)`, which lies in the vertex set of one
  hyperedge of `C`, since the hyperedges of a violator have the same vertex set; so its order is
  at most `adhsize(𝒯) ≤ 2k`.

The paper picks `C` with `e_t ∉ C`. The proof here does not need it.
-/

public section

namespace MinorDecomp

namespace SBDState

variable {G : HGraph ℕ ℕ} {S S' : SBDState} {P : Finset ℕ} {hVA : S.ValidAdh G} {k s : ℕ}

/-- The order in `torso(p)` of a set of hyperedges with one vertex set is at most the adhesion
size. -/
theorem torso_lam_le_of_same_inc (hVA : S.ValidAdh G) (p : S.ActiveNode)
    {A : Finset S.ActiveNode} (hA : A ⊆ (hVA.1.toSBD.torso p).edges) (hne : A.Nonempty)
    (hsame : ∀ a ∈ A, ∀ b ∈ A, (hVA.1.toSBD.torso p).inc a = (hVA.1.toSBD.torso p).inc b) :
    (hVA.1.toSBD.torso p).lam A ≤ hVA.1.toSBD.adhSize := by
  obtain ⟨a, ha⟩ := hne
  have h1 : (hVA.1.toSBD.torso p).bd A ⊆ (hVA.1.toSBD.torso p).inc a := by
    refine ((hVA.1.toSBD.torso p).bd_subset_edgeVerts hA).trans fun v hv => ?_
    obtain ⟨b, hb, hvb⟩ := HGraph.mem_edgeVerts.mp hv
    rw [hsame a ha b hb]; exact hvb
  have h2 : ((hVA.1.toSBD.torso p).inc a).card ≤ hVA.1.toSBD.adhSize :=
    hVA.1.toSBD.card_adh_le_adhSize ((S.activeTree.mem_neighborFinset _ _).mp (hA ha)).symm
  exact (Finset.card_le_card h1).trans h2

/-- **Case 2.3 keeps the invariant**. Let `p` be a node of `P`, `X` a
multiplicity-`3`-violator of the arena inside `torso(p)`, and `S'` the store after the split of
`p` by two hyperedges `C ⊆ X`. Then `S'` satisfies the invariant with the new node added to
`P`. -/
theorem UpInvAt.chip (hI : UpInvAt G k s S P hVA) {p : S.ActiveNode} (hp : p.1 ∈ P)
    {X : Finset ℕ} (hX : X ⊆ S.torsoEdgeSet p.1) (hv : S.hg.toHGraph.IsMultViolator 3 X)
    {C mapOut : List ℕ} (hCX : C.toFinset ⊆ X) (hC2 : C.toFinset.card = 2)
    (hSp : IsSplitState S S' p.1 C mapOut) (hVA' : S'.ValidAdh G) :
    UpInvAt G k s S' (Insert.insert S.nodeNext P) hVA' := by
  classical
  have ht := hI.int p hp
  wr_set f := arenaEdgeNbr hVA.1 p ht
  have hdwl := hI.dwl_of_arena_violator hp ht hX hv hCX hC2
  have hadj : ∀ v ∈ (hVA.1.toSBD.torso p).edges, S.activeTree.Adj v p := fun v hv =>
    ((S.activeTree.mem_neighborFinset _ _).mp hv).symm
  have hCsub : C.toFinset.image f ⊆ (hVA.1.toSBD.torso p).edges := fun v hv => by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
    exact (S.activeTree.mem_neighborFinset _ _).mpr (arenaEdgeNbr_adj hVA.1 ht (hX (hCX he)))
  have hXT := arena_isMultViolator_torso hVA ht hX hv
  have hlam : (hVA.1.toSBD.torso p).lam (C.toFinset.image f) ≤ 2 * k := by
    refine le_trans ?_ hI.adh
    refine torso_lam_le_of_same_inc hVA p hCsub ?_ ?_
    · have : C.toFinset.Nonempty := Finset.card_pos.mp (by wr_omega)
      exact this.image f
    · intro a ha b hb
      exact hXT.2.2 a (Finset.image_subset_image hCX ha) b (Finset.image_subset_image hCX hb)
  have hX' := (hI.toX).split_old (X' := ∅) hp ht hSp hVA' (fun _ _ _ _ => Finset.notMem_empty _)
    (Or.inl ⟨hdwl.1, hdwl.2.isKWellLinked k⟩)
    (fun _ => ⟨fun v₁ h₁ v₂ h₂ hn₁ hn₂ => hI.one p v₁ v₂ hp (hadj v₁ (hCsub h₁))
        (hadj v₂ (hCsub h₂)) hn₁ hn₂, fun h => absurd hdwl.2 h⟩)
    (fun _ => ⟨fun v₁ h₁ v₂ h₂ hn₁ hn₂ => hI.one p v₁ v₂ hp (hadj v₁ (Finset.sdiff_subset h₁))
        (hadj v₂ (Finset.sdiff_subset h₂)) hn₁ hn₂, fun h => absurd hdwl.1 h⟩)
    hlam
  exact hX'.toAt fun _ _ h => absurd h (Finset.notMem_empty _)

end SBDState

end MinorDecomp
