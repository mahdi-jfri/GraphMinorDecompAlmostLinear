module

public import MinorDecomp.Lean.UpWLSplitInv
public import MinorDecomp.Lean.SBDContractValid
import MinorDecomp.Lean.SBDTreeMath
import MinorDecomp.Lean.SmallAdhesionStep
import MinorDecomp.Wram.FastArithHook

/-!
# Case 1 of Main Lemma 4.4: a small parent

When the parent `p ∈ P` of the chosen node `t ∉ P` has a torso with at most `2^{2k} + 1`
hyperedges, the loop of Main Lemma 4.4 contracts `t` into `p` (Lemma 8.1, `IsContractedState`)
and the merged node keeps the number of `p`, so `P` does not change. This
file proves that this keeps the invariant (`UpInvAt.contract`):

* every other node keeps its side toward its parent, its torso, and its parent, with `t`
  renamed to `p` (`IsContractedState.downSide_eq`, `bagOf_other`, `parNode_eq`);
* a tree edge of the new store comes from an edge of the old one with the same side
  (`IsContractedGraph.exists_lift_adj`, `IsContractedOf.edgeSide_eq`); an edge between two nodes of
  `P` does not come from an edge at `t`, since the other neighbors of `t` are its children, which
  are outside `P`;
* the sides toward the merged node from the children of `t` are well-linked, so invariant 5 at the
  merged node comes from invariant 5 at `p`;
* the merged torso has the vertices of `torso(t)` and `torso(p)` (`bagOf_v`), which is
  `(s', k)`-unbreakable since `torso(p)` is small (`isUnbreakableSet_union_small_torso`).
-/

public section

namespace MinorDecomp

namespace SBDState

variable {G : HGraph ℕ ℕ} {S S' : SBDState} {P : Finset ℕ} {hVA : S.ValidAdh G} {k s : ℕ}

/-- **Case 1 keeps the invariant**. Let `t` be an internal node outside
`P` whose parent `p` is in `P`, with at most `2^{2k} + 1` hyperedges in `torso(p)`. After the
contraction of `t` into `p` along the parent edge of `t`, the store satisfies the invariant with
the same `P`. -/
theorem UpInvAt.contract (hI : UpInvAt G k s S P hVA) {t p : S.ActiveNode}
    (ht : 2 ≤ S.activeTree.degree t) (htP : t.1 ∉ P) (htp : S.parNode t.1 = p.1)
    (hp : p.1 ∈ P) (hE : (hVA.1.toSBD.torso p).edges.card ≤ 2 ^ (2 * k) + 1)
    {te : ℕ} (hte : te = S.nParEdge.getD t.1 0) (hC : IsContractedState S S' te t.1 p.1)
    (hVA' : S'.ValidAdh G) : UpInvAt G k s S' P hVA' := by
  classical
  have hV := hVA.1
  have hV' := hVA'.1
  have hu : S.nIsLeaf.getD t.1 0 = 0 := (hV.two_le_degree_iff t).mp ht
  have hv : S.nIsLeaf.getD p.1 0 = 0 := (hV.two_le_degree_iff p).mp (hI.int p hp)
  obtain ⟨hV2, wN', π, hwN', hπ, -, hCO⟩ := isContractedState_valid hVA hC hu hv
  have hCO' : SuperbranchDecomp.IsContractedOf hVA'.1.toSBD hVA.1.toSBD t p wN' π := hCO
  have hgr := hCO'.toGraph
  have htr : t.1 ≠ S.root := fun h => htP (h ▸ hI.root)
  have hpt : p.1 ≠ t.1 := fun h => htP (h ▸ hp)
  have hπv : ∀ x : S.ActiveNode, x.1 ≠ t.1 → (π x).1 = x.1 := fun x h => by
    rw [hπ x, if_neg h]
  have hπt : π t = wN' := hCO'.map_u
  have hπp : π p = wN' := hCO'.map_v
  -- Every node of the new store is an old node other than `t`.
  have hne_t : ∀ x' : S'.ActiveNode, x'.1 ≠ t.1 := fun x' h => by
    have := x'.2.2; rw [h, hC.nActive_u] at this; exact absurd this (by norm_num)
  let lift : S'.ActiveNode → S.ActiveNode := fun x' =>
    ⟨x'.1, hC.capN_eq ▸ x'.2.1, (hC.nActive_other x'.1 (hne_t x')).symm.trans x'.2.2⟩
  have hlift : ∀ x' : S'.ActiveNode, π (lift x') = x' := fun x' =>
    Subtype.ext (hπv (lift x') (hne_t x'))
  have hlift_ne : ∀ x' : S'.ActiveNode, (lift x').1 ≠ t.1 := hne_t
  have hint : ∀ x' : S'.ActiveNode,
      2 ≤ S'.activeTree.degree x' ↔ 2 ≤ S.activeTree.degree (lift x') := by
    intro x'
    rw [hV'.two_le_degree_iff, hV.two_le_degree_iff]
    exact ⟨fun h => (hC.nIsLeaf_eq x'.1 (hne_t x')).symm.trans h,
      fun h => (hC.nIsLeaf_eq x'.1 (hne_t x')).trans h⟩
  have hroot : S'.root = S.root := by rw [hC.root_eq, if_neg (Ne.symm htr)]
  -- The other neighbors of `t` are children of `t`, outside `P`.
  have hkid : ∀ b : S.ActiveNode, S.activeTree.Adj b t → b ≠ p →
      b.1 ≠ S.root ∧ S.parNode b.1 = t.1 ∧ b.1 ∉ P := by
    intro b hbt hbp
    rcases hVA.1.adj_parNode hbt with ⟨hbr, h⟩ | ⟨-, h⟩
    · exact ⟨hbr, h, fun hb => htP (h ▸ hI.par b hb hbr)⟩
    · exact absurd (Subtype.ext (h.symm.trans htp)) hbp
  -- The ends of a new edge between nodes of `P` come from an old edge between nodes of `P`.
  have hlift_P : ∀ a : S.ActiveNode, (π a).1 ∈ P → a ≠ t → a.1 ∈ P := by
    intro a ha hat
    rwa [hπv a (fun h => hat (Subtype.ext h))] at ha
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- act
    intro x hx
    have ha := hI.act x hx
    have hxt : x ≠ t.1 := fun h => htP (h ▸ hx)
    exact ⟨hC.capN_eq ▸ ha.1, (hC.nActive_other x hxt).trans ha.2⟩
  · -- int
    intro u' hu'
    exact (hint u').mpr (hI.int (lift u') hu')
  · -- root
    rw [hroot]; exact hI.root
  · -- par
    intro u' hu' hur
    rw [hroot] at hur
    have h := hC.parNode_eq hV hte htr (lift u') (hlift_ne u') hur
    change S'.parNode (lift u').1 ∈ P
    rw [h]
    have hq := hI.par (lift u') hu' hur
    unfold cMap
    split_ifs with hq'
    · exact hp
    · exact hq
  · -- wl
    intro u' hu2 huP
    have hur : (lift u').1 ≠ S.root := fun h => huP (h ▸ hI.root)
    change G.IsWellLinked (downSide G S' (lift u').1)
    rw [hC.downSide_eq hVA hu hv hte htr (lift u') (hlift_ne u') hur]
    exact hI.wl (lift u') ((hint u').mp hu2) huP
  · -- unbr
    intro u' hu2 huP
    have hup : (lift u').1 ≠ p.1 := fun h => huP (h ▸ hp)
    have hb := (hC.bagOf_other hVA hu hv (lift u') (hlift_ne u') hup).1
    rw [← bagOf_eq hV' u', show u'.1 = (lift u').1 from rfl, hb, bagOf_eq hV]
    exact hI.unbr (lift u') ((hint u').mp hu2) huP
  · -- adh
    exact hCO'.adhSize_le.trans hI.adh
  · -- mix
    intro u' v' huv hu' hv'
    obtain ⟨a, b, rfl, rfl, hab, hne⟩ := hgr.exists_lift_adj huv
    have hat : a ≠ t := by
      intro h
      subst h
      have hbp : b ≠ p := fun h => hne (by rw [h, hπt, hπp])
      have hbt : b ≠ a := fun h => hab.ne h.symm
      exact (hkid b hab.symm hbp).2.2 (hlift_P b hv' hbt)
    have hbt : b ≠ t := by
      intro h
      subst h
      have hap : a ≠ p := fun h => hne (by rw [h, hπt, hπp])
      have hat' : a ≠ b := hab.ne
      exact (hkid a hab hap).2.2 (hlift_P a hu' hat')
    rw [SuperbranchDecomp.IsContractedOf.edgeSide_eq hCO' hab hne]
    exact hI.mix a b hab (hlift_P a hu' hat) (hlift_P b hv' hbt)
  · -- one
    intro u' v₁' v₂' hu' h₁ h₂ hn₁ hn₂
    obtain ⟨b₁, a₁, rfl, ha₁, hba₁, hne₁⟩ := hgr.exists_lift_adj h₁
    obtain ⟨b₂, a₂, rfl, ha₂, hba₂, hne₂⟩ := hgr.exists_lift_adj h₂
    rw [← ha₁, SuperbranchDecomp.IsContractedOf.edgeSide_eq hCO' hba₁ hne₁] at hn₁
    rw [← ha₂, SuperbranchDecomp.IsContractedOf.edgeSide_eq hCO' hba₂ hne₂] at hn₂
    -- A side toward `t` from another neighbor is well-linked.
    have hnt : ∀ a b : S.ActiveNode, S.activeTree.Adj b a → π b ≠ π a →
        ¬ G.IsWellLinked (hVA.1.toSBD.edgeSide b a) → a ≠ t := by
      intro a b hba hne' hn h
      subst h
      have hbp : b ≠ p := fun h => hne' (by rw [h, hπt, hπp])
      obtain ⟨-, hpar, hbP⟩ := hkid b hba hbp
      exact hn (hI.wl_child hba hpar hbP)
    have ha₁t := hnt a₁ b₁ hba₁ hne₁ hn₁
    have ha₂t := hnt a₂ b₂ hba₂ hne₂ hn₂
    -- Both come from the same old node of `P`.
    have ha₁₂ : a₁ = a₂ := by
      rcases hCO'.map_inj_outside a₁ a₂ (ha₁.trans ha₂.symm) with h | ⟨h, -⟩ | ⟨-, h⟩
      · exact h
      · exact absurd h ha₁t
      · exact absurd h ha₂t
    subst ha₁₂
    have := hI.one a₁ b₁ b₂ (hlift_P a₁ (ha₁ ▸ hu') ha₁t) hba₁ hba₂ hn₁ hn₂
    rw [this]
  · -- unbrP
    intro u' hu'
    by_cases hup : u'.1 = p.1
    · have hw : u' = wN' := Subtype.ext (hup.trans hwN'.symm)
      rw [← bagOf_eq hV' u', hup, hC.bagOf_v hVA hu hv, bagOf_eq hV t, bagOf_eq hV p]
      exact hVA.1.toSBD.isUnbreakableSet_union_small_torso (hI.unbr t ht htP) hI.adh hE
    · have hb := (hC.bagOf_other hVA hu hv (lift u') (hlift_ne u') hup).1
      rw [← bagOf_eq hV' u', show u'.1 = (lift u').1 from rfl, hb, bagOf_eq hV]
      exact hI.unbrP (lift u') hu'

end SBDState

end MinorDecomp
