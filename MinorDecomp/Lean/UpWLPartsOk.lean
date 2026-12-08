module

public import MinorDecomp.Lean.UpWLParts
public import MinorDecomp.Lean.UpWLLemma101
public import MinorDecomp.Lean.UpWL
import MinorDecomp.Lean.UpWLStore
import MinorDecomp.Lean.DownWLTorso
import MinorDecomp.Wram.FastArithHook

/-!
# The parts of Case 2.2 from Lemmas 10.1 and 10.2

In Case 2.2 of Main Lemma 4.4, Lemma 10.1 runs on the arena of `torso(p)` with `A = {e_t}` and
returns parts `C₁, …, C_h` (`KpInv`), each `k`-well-linked in the arena, with a `k`-well-linked
last class `C_{h+1}`. This file turns these facts into the facts `PartOk` of `UpWLParts.lean` on the
expansions `C_i ▷ 𝒯`, and so proves that Case 2.2 keeps the invariant (`UpInvAt.case22`).

* `SuperbranchDecomp.expandTorso_parts_oneBig`: Lemma 10.2 with the part of order at least `k`
  in any place. Lemma 10.2 asks it to be the last part, so we swap it with the last one.
* `arena_isLinkedInto_torso`: the arena of `torso(p)` and `torso(p)` have the same orders of
  sets of its hyperedges, so a set linked into `{e_t}` in the arena is linked into `{e_t}` in
  `torso(p)`.
* `UpInvAt.partOk_of_kp`: every part has `PartOk`, with `Kb` the expansion of the one part of
  order at least `k`, if there is one. Every side toward `p` is well-linked, or is `Kb`, or belongs
  to a part with at least two hyperedges (`UpInvAt.center_of_kp`).
* `UpInvAt.case22`: the splits of `p` by the parts with at least two hyperedges keep the
  invariant.
-/

public section

namespace MinorDecomp

namespace SuperbranchDecomp

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {G : HGraph V E}

/-- **Lemma 10.2 with the big part in any place.** Lemma 10.2
(`expandTorso_kWellLinked_and_compl_wellLinked`) asks every part but the last to have order
less than `k`. If at most one part has order at least `k`, swap it with the last part. -/
theorem expandTorso_parts_oneBig (𝒯 : SuperbranchDecomp G) {t : 𝒯.ι}
    (ht : 2 ≤ 𝒯.tree.degree t) {k : ℕ}
    (hbl : ∀ u ∈ 𝒯.tree.neighborFinset t, G.IsKBetterLinked k (𝒯.edgeSide u t))
    {x : 𝒯.ι} (hx : x ∈ 𝒯.tree.neighborFinset t) (hxwl : G.IsWellLinked (𝒯.edgeSide x t))
    {n : ℕ} (C : Fin (n + 1) → Finset 𝒯.ι)
    (hC_disj : ∀ i j : Fin (n + 1), i ≠ j → Disjoint (C i) (C j))
    (hC_cover : Finset.univ.biUnion C = (𝒯.torso t).edges.erase x)
    (hC_kwl : ∀ i, (𝒯.torso t).IsKWellLinked k (C i))
    (hC_link : ∀ i, (𝒯.torso t).IsLinkedInto ((𝒯.torso t).compl (C i)) {x})
    (hC_one : ∀ i j : Fin (n + 1), i ≠ j →
      (𝒯.torso t).lam (C i) < k ∨ (𝒯.torso t).lam (C j) < k) :
    ∀ i, G.IsKWellLinked k (𝒯.expandTorso t (C i)) ∧
      G.IsWellLinked (G.compl (𝒯.expandTorso t (C i))) := by
  classical
  by_cases hb : ∃ i₀, k ≤ (𝒯.torso t).lam (C i₀)
  · obtain ⟨i₀, hi₀⟩ := hb
    have hσσ : ∀ i, Equiv.swap i₀ (Fin.last n) (Equiv.swap i₀ (Fin.last n) i) = i :=
      fun i => Equiv.swap_apply_self _ _ i
    have hcov : Finset.univ.biUnion (C ∘ Equiv.swap i₀ (Fin.last n)) =
        (𝒯.torso t).edges.erase x := by
      rw [← hC_cover]
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨j, hj⟩ => ⟨_, hj⟩, fun ⟨i, hi⟩ => ⟨Equiv.swap i₀ (Fin.last n) i, by
        rw [hσσ]; exact hi⟩⟩
    have h := 𝒯.expandTorso_kWellLinked_and_compl_wellLinked ht hbl hx hxwl (h := n + 1)
      (by wr_omega) (C ∘ Equiv.swap i₀ (Fin.last n))
      (fun i j hij => hC_disj _ _ fun h => hij ((Equiv.swap i₀ (Fin.last n)).injective h))
      hcov (fun i => hC_kwl _) (fun i => hC_link _) (fun j hj => by
        have hjl : j ≠ Fin.last n := fun h => by rw [h, Fin.val_last] at hj; wr_omega
        show (𝒯.torso t).lam (C (Equiv.swap i₀ (Fin.last n) j)) < k
        by_cases hji : j = i₀
        · rw [hji, Equiv.swap_apply_left]
          rcases hC_one i₀ (Fin.last n) (hji ▸ hjl) with h | h
          · wr_omega
          · exact h
        · rw [Equiv.swap_apply_of_ne_of_ne hji hjl]
          rcases hC_one i₀ j (Ne.symm hji) with h | h
          · wr_omega
          · exact h)
    intro i
    have := h (Equiv.swap i₀ (Fin.last n) i)
    simp only [Function.comp_apply, hσσ] at this
    exact this
  · push Not at hb
    exact 𝒯.expandTorso_kWellLinked_and_compl_wellLinked ht hbl hx hxwl (by wr_omega) C hC_disj
      hC_cover hC_kwl hC_link fun i _ => hb i

end SuperbranchDecomp

namespace SBDState

variable {G : HGraph ℕ ℕ} {S S' : SBDState} {k s : ℕ}

/-- The hyperedges of a torso are hyperedges of the arena. -/
lemma Valid.torsoEdgeSet_subset (hV : S.Valid G) (tN : S.ActiveNode)
    (ht : 2 ≤ S.activeTree.degree tN) : S.torsoEdgeSet tN.1 ⊆ S.hg.toHGraph.edges := by
  intro e he
  rw [← hV.edgesIn_kpR_eq tN ht] at he
  exact (HGraph.mem_edgesIn.mp he).1

/-- **Linkedness from the arena to the torso.** If the complement of a set `C` of hyperedges of
`torso(t)` is linked into `{e₀}` in the arena, then the complement of the matching set is linked
into `{e₀}` in `torso(t)`. -/
theorem arena_isLinkedInto_torso (hVA : S.ValidAdh G) {tN : S.ActiveNode}
    (ht : 2 ≤ S.activeTree.degree tN) {C : Finset ℕ} (hC : C ⊆ S.torsoEdgeSet tN.1) {e₀ : ℕ}
    (he₀ : e₀ ∈ S.torsoEdgeSet tN.1) (he₀C : e₀ ∉ C)
    (hlink : S.hg.toHGraph.IsLinkedInto (S.hg.toHGraph.compl C) {e₀}) :
    (hVA.1.toSBD.torso tN).IsLinkedInto
      ((hVA.1.toSBD.torso tN).compl (C.image (arenaEdgeNbr hVA.1 tN ht)))
      {arenaEdgeNbr hVA.1 tN ht e₀} := by
  classical
  wr_set f := arenaEdgeNbr hVA.1 tN ht with hf
  have hinj := arenaEdgeNbr_injOn hVA.1 ht
  have hlamT : ∀ B ⊆ S.torsoEdgeSet tN.1,
      S.hg.toHGraph.lam B = (hVA.1.toSBD.torso tN).lam (B.image f) :=
    fun B hB => (arena_bd_image_eq_torso_bd hVA ht hB).2.2.2.1
  have hf0 : f e₀ ∉ C.image f := by
    intro h
    obtain ⟨e, he, hfe⟩ := Finset.mem_image.mp h
    have := hinj (hC he) he₀ hfe
    exact he₀C (this ▸ he)
  have hT0 : f e₀ ∈ (hVA.1.toSBD.torso tN).edges :=
    (S.activeTree.mem_neighborFinset _ _).mpr (arenaEdgeNbr_adj hVA.1 ht he₀)
  refine ⟨Finset.singleton_subset_iff.mpr (HGraph.mem_compl.mpr ⟨hT0, hf0⟩), ?_⟩
  intro X' hX'1 hX'2
  let X₀ := (S.torsoEdgeSet tN.1).filter fun e => f e ∈ X'
  have hX₀sub : X₀ ⊆ S.torsoEdgeSet tN.1 := Finset.filter_subset _ _
  have hX₀img : X₀.image f = X' := by
    ext v
    constructor
    · intro hv
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp he).2
    · intro hv
      have hvN : v ∈ S.activeTree.neighborFinset tN :=
        ((hVA.1.toSBD.torso tN).compl_subset _) (hX'2 hv)
      rw [← arenaEdgeNbr_image_all hVA.1 ht] at hvN
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hvN
      exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hv⟩, rfl⟩
  have h1 : ({e₀} : Finset ℕ) ⊆ X₀ := Finset.singleton_subset_iff.mpr
    (Finset.mem_filter.mpr ⟨he₀, hX'1 (Finset.mem_singleton_self _)⟩)
  have h2 : X₀ ⊆ S.hg.toHGraph.compl C := by
    intro e he
    refine HGraph.mem_compl.mpr ⟨hVA.1.torsoEdgeSet_subset tN ht (hX₀sub he), fun heC => ?_⟩
    have := hX'2 (Finset.mem_filter.mp he).2
    exact (HGraph.mem_compl.mp this).2 (Finset.mem_image_of_mem f heC)
  have h3 := hlink.2 X₀ h1 h2
  rw [HGraph.lam_compl] at h3
  calc (hVA.1.toSBD.torso tN).lam ((hVA.1.toSBD.torso tN).compl (C.image f))
      = (hVA.1.toSBD.torso tN).lam (C.image f) := HGraph.lam_compl _ _
    _ = S.hg.toHGraph.lam C := (hlamT C hC).symm
    _ ≤ S.hg.toHGraph.lam X₀ := h3
    _ = (hVA.1.toSBD.torso tN).lam (X₀.image f) := hlamT X₀ hX₀sub
    _ = (hVA.1.toSBD.torso tN).lam X' := congrArg _ hX₀img

/-! ## The parts -/

/-- Two members of a list of length at most one are equal. -/
lemma _root_.List.eq_of_length_le_one {α : Type*} {l : List α} (hl : l.length ≤ 1) {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) : a = b := by
  match l, hl, ha, hb with
  | [_], _, ha, hb => rw [List.mem_singleton.mp ha, List.mem_singleton.mp hb]
  | _ :: _ :: _, hl, _, _ => simp at hl

/-- In a list of lists whose concatenation has no repeats, two lists at different places are
disjoint. -/
lemma disjoint_getElem_of_nodup {Q : List (List ℕ)} (hQ : Q.flatten.Nodup) {i j : ℕ}
    (hi : i < Q.length) (hj : j < Q.length) (hij : i ≠ j) :
    Disjoint Q[i].toFinset Q[j].toFinset := by
  have hp := (List.pairwise_iff_getElem.mp (List.nodup_flatten.mp hQ).2)
  rw [Finset.disjoint_left]
  intro e h1 h2
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact hp i j hi hj h (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)
  · exact hp j i hj hi h (List.mem_toFinset.mp h2) (List.mem_toFinset.mp h1)

variable {P : Finset ℕ} {hVA : S.ValidAdh G}

/-- The facts that Case 2.2 has on the parts `Q = C₁, …, C_{h+1}` of `torso(p) \ {e_t}` in the
arena, from Lemma 10.1: they have no repeats, they cover the hyperedges of `torso(p)` other than
`e_t`, each is non-empty, `k`-well-linked, and has its complement linked into `{e_t}`, and at
most one has order at least `k`. -/
structure KpParts (S : SBDState) (k : ℕ) (p e_t : ℕ) (Q : List (List ℕ)) : Prop where
  nodup : Q.flatten.Nodup
  cover : Q.flatten.toFinset = S.torsoEdgeSet p \ {e_t}
  ne : ∀ C ∈ Q, C ≠ []
  kwl : ∀ C ∈ Q, S.hg.toHGraph.IsKWellLinked k C.toFinset
  link : ∀ C ∈ Q, S.hg.toHGraph.IsLinkedInto (S.hg.toHGraph.compl C.toFinset) {e_t}
  one : ∀ C₁ ∈ Q, ∀ C₂ ∈ Q, k ≤ S.hg.toHGraph.lam C₁.toFinset →
    k ≤ S.hg.toHGraph.lam C₂.toFinset → C₁ = C₂

/-- **The output of Lemma 10.1 gives `KpParts`**, for the parts `Es` and a list `Lst` of the last
class. -/
theorem kpParts_of_kpInv (hV : S.Valid G) (pN : S.ActiveNode) (ht : 2 ≤ S.activeTree.degree pN)
    {s' M e_t : ℕ} {Es : List (List ℕ)}
    (hK : KpInv S.hg.toHGraph (kpR S.eToH S.hNode pN.1) s' k M [e_t] Es)
    (hEs : ∀ E ∈ Es, S.hg.toHGraph.IsKWellLinked k E.toFinset)
    (hL : S.hg.toHGraph.IsKWellLinked k (kpLast S.hg.toHGraph (kpR S.eToH S.hNode pN.1) [e_t] Es))
    {Lst : List ℕ} (hLnd : Lst.Nodup)
    (hLst : Lst.toFinset = kpLast S.hg.toHGraph (kpR S.eToH S.hNode pN.1) [e_t] Es) :
    KpParts S k pN.1 e_t (Es ++ [Lst]) := by
  classical
  have hR := hV.edgesIn_kpR_eq pN ht
  have hnd0 := hK.nodup
  have hEsnd : Es.flatten.Nodup := hnd0.of_append_right
  have hLast : ∀ e, e ∈ Lst ↔ e ∈ S.torsoEdgeSet pN.1 ∧ e ∉ ([e_t] ++ Es.flatten) := by
    intro e
    rw [← List.mem_toFinset, hLst, kpLast, hR, Finset.mem_sdiff, List.mem_toFinset]
  have hsub : ∀ e ∈ Es.flatten, e ∈ S.torsoEdgeSet pN.1 := fun e he => by
    have := hK.sub e he; rwa [hR] at this
  have het : e_t ∉ Es.flatten := by
    intro h
    exact List.disjoint_of_nodup_append hnd0 (List.mem_singleton_self e_t) h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.flatten_append, List.flatten_singleton]
    refine List.nodup_append.mpr ⟨hEsnd, hLnd, ?_⟩
    intro a ha b hb hab
    subst hab
    exact ((hLast a).mp hb).2 (List.mem_append_right _ ha)
  · ext e
    rw [List.flatten_append, List.flatten_singleton, List.mem_toFinset, List.mem_append, hLast,
      Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact ⟨hsub e h, fun h' => het (h' ▸ h)⟩
      · exact ⟨h1, fun h' => h2 (List.mem_append_left _ (h' ▸ List.mem_singleton_self _))⟩
    · rintro ⟨h1, h2⟩
      by_cases h : e ∈ Es.flatten
      · exact Or.inl h
      · refine Or.inr ⟨h1, fun h' => ?_⟩
        rcases List.mem_append.mp h' with h' | h'
        · exact h2 (List.mem_singleton.mp h')
        · exact h h'
  · intro C hC
    rcases List.mem_append.mp hC with hC | hC
    · exact hK.ne C hC
    · rw [List.mem_singleton.mp hC]
      intro h
      obtain ⟨e, he⟩ := hK.last_ne
      rw [← hLst, h] at he
      simp at he
  · intro C hC
    rcases List.mem_append.mp hC with hC | hC
    · exact hEs C hC
    · rw [List.mem_singleton.mp hC, hLst]; exact hL
  · intro C hC
    rcases List.mem_append.mp hC with hC | hC
    · exact hK.link C hC
    · rw [List.mem_singleton.mp hC, hLst]; exact hK.link_last
  · have hone := hK.one
    have hfilt : ∀ C ∈ Es, k ≤ S.hg.toHGraph.lam C.toFinset →
        C ∈ Es.filter fun C => k ≤ S.hg.toHGraph.lam C.toFinset := fun C hC h =>
      List.mem_filter.mpr ⟨hC, decide_eq_true h⟩
    have hlen : DownWL.pwBig S.hg.toHGraph k Es ≤ 1 := by wr_omega
    intro C₁ h₁ C₂ h₂ hb₁ hb₂
    rcases List.mem_append.mp h₁ with h₁ | h₁ <;> rcases List.mem_append.mp h₂ with h₂ | h₂
    · exact List.eq_of_length_le_one hlen (hfilt C₁ h₁ hb₁) (hfilt C₂ h₂ hb₂)
    · exfalso
      rw [List.mem_singleton.mp h₂, hLst] at hb₂
      have : 1 ≤ DownWL.pwBig S.hg.toHGraph k Es :=
        List.length_pos_of_mem (hfilt C₁ h₁ hb₁)
      rw [if_pos hb₂] at hone
      wr_omega
    · exfalso
      rw [List.mem_singleton.mp h₁, hLst] at hb₁
      have : 1 ≤ DownWL.pwBig S.hg.toHGraph k Es :=
        List.length_pos_of_mem (hfilt C₂ h₂ hb₂)
      rw [if_pos hb₁] at hone
      wr_omega
    · rw [List.mem_singleton.mp h₁, List.mem_singleton.mp h₂]

/-- The hyperedges of a part lie in `torso(p)` and are not `e_t`. -/
lemma KpParts.sub {p e_t : ℕ} {Q : List (List ℕ)} (hQ : KpParts S k p e_t Q) {C : List ℕ}
    (hC : C ∈ Q) {e : ℕ} (he : e ∈ C) : e ∈ S.torsoEdgeSet p ∧ e ≠ e_t := by
  have : e ∈ Q.flatten.toFinset := List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨C, hC, he⟩)
  rw [hQ.cover, Finset.mem_sdiff, Finset.mem_singleton] at this
  exact this

/-- The expansion of a part has the order of the part in the arena. -/
lemma lam_partSide (hVA : S.ValidAdh G) (pN : S.ActiveNode) (ht : 2 ≤ S.activeTree.degree pN)
    {C : List ℕ} (hC : C.toFinset ⊆ S.torsoEdgeSet pN.1) :
    G.lam (partSide G S pN.1 C) = S.hg.toHGraph.lam C.toFinset :=
  calc G.lam (partSide G S pN.1 C)
      = G.lam (hVA.1.toSBD.expandTorso pN (C.toFinset.image (arenaEdgeNbr hVA.1 pN ht))) :=
        congrArg G.lam (expandTorso_image_eq hVA.1 pN ht hC).symm
    _ = (hVA.1.toSBD.torso pN).lam (C.toFinset.image (arenaEdgeNbr hVA.1 pN ht)) :=
        (hVA.1.toSBD.lam_torso ht (image_arenaEdgeNbr_subset hVA.1 pN ht hC)).symm
    _ = S.hg.toHGraph.lam C.toFinset := (arena_bd_image_eq_torso_bd hVA ht hC).2.2.2.1.symm

/-- **The parts of Case 2.2 have `PartOk`**, by Lemma 10.2. Here `t` is a
child of `p ∈ P` outside `P`, and `e_t` the arena hyperedge of `torso(p)` toward `t`. -/
theorem UpInvAt.partOk_of_kp (hI : UpInvAt G k s S P hVA) {pN tN : S.ActiveNode}
    (hp : pN.1 ∈ P) (ht : 2 ≤ S.activeTree.degree pN) {e_t : ℕ}
    (he_t : e_t ∈ S.torsoEdgeSet pN.1) (htN : arenaEdgeNbr hVA.1 pN ht e_t = tN)
    (htpar : S.parNode tN.1 = pN.1) (htP : tN.1 ∉ P) {Q : List (List ℕ)}
    (hQ : KpParts S k pN.1 e_t Q) : ∃ Kb, ∀ C ∈ Q, PartOk G k S pN.1 Kb C := by
  classical
  have hadjt : S.activeTree.Adj pN tN := htN ▸ arenaEdgeNbr_adj hVA.1 ht he_t
  have htwl := hI.wl_child hadjt.symm htpar htP
  have hbl : ∀ u ∈ S.activeTree.neighborFinset pN,
      G.IsKBetterLinked k (hVA.1.toSBD.edgeSide u pN) := fun u hu =>
    hI.betterLinked hp ((S.activeTree.mem_neighborFinset _ _).mp hu).symm
  have hsubQ : ∀ C ∈ Q, C.toFinset ⊆ S.torsoEdgeSet pN.1 := fun C hC e he =>
    (hQ.sub hC (List.mem_toFinset.mp he)).1
  have hetQ : ∀ C ∈ Q, e_t ∉ C.toFinset := fun C hC he =>
    (hQ.sub hC (List.mem_toFinset.mp he)).2 rfl
  have hinj := arenaEdgeNbr_injOn hVA.1 ht
  -- The order of each part is at most `2k`.
  have hlam : ∀ C ∈ Q, S.hg.toHGraph.lam C.toFinset ≤ 2 * k := by
    intro C hC
    have h1 := (hQ.link C hC).2 {e_t} le_rfl (hQ.link C hC).1
    rw [HGraph.lam_compl] at h1
    exact (h1.trans (arena_lam_singleton_le hVA
      (hVA.1.torsoEdgeSet_subset pN ht he_t))).trans hI.adh
  -- Lemma 10.2 on the parts.
  have hmain : ∀ C ∈ Q, G.IsKWellLinked k (partSide G S pN.1 C) ∧
      G.IsWellLinked (G.compl (partSide G S pN.1 C)) := by
    intro C hC
    obtain ⟨n, hn⟩ : ∃ n, Q.length = n + 1 :=
      Nat.exists_eq_succ_of_ne_zero (List.length_pos_of_mem hC).ne'
    let Cf : Fin (n + 1) → Finset hVA.1.toSBD.ι := fun i =>
      (Q[i.1]'(by have := i.2; wr_omega)).toFinset.image (arenaEdgeNbr hVA.1 pN ht)
    have hmemQ : ∀ i : Fin (n + 1), Q[i.1]'(by have := i.2; wr_omega) ∈ Q := fun i =>
      List.getElem_mem _
    have h := hVA.1.toSBD.expandTorso_parts_oneBig ht hbl
      ((S.activeTree.mem_neighborFinset _ _).mpr hadjt) htwl Cf
      (fun i j hij => by
        rw [Finset.disjoint_left]
        intro v h1 h2
        obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨e₂, he₂, he⟩ := Finset.mem_image.mp h2
        have := hinj (hsubQ _ (hmemQ j) he₂) (hsubQ _ (hmemQ i) he₁) he
        subst this
        exact Finset.disjoint_left.mp (disjoint_getElem_of_nodup hQ.nodup _ _
          fun h => hij (Fin.ext h)) he₁ he₂)
      (by
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Cf]
        constructor
        · rintro ⟨i, hv⟩
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
          have hs := hQ.sub (hmemQ i) (List.mem_toFinset.mp he)
          exact Finset.mem_erase.mpr ⟨fun h => hs.2 (hinj hs.1 he_t (h.trans htN.symm)),
            (S.activeTree.mem_neighborFinset _ _).mpr (arenaEdgeNbr_adj hVA.1 ht hs.1)⟩
        · intro hv
          obtain ⟨hne, hvN⟩ := Finset.mem_erase.mp hv
          have hvN' : v ∈ S.activeTree.neighborFinset pN := hvN
          rw [← arenaEdgeNbr_image_all hVA.1 ht] at hvN'
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hvN'
          have het : e ≠ e_t := fun h => hne (by rw [h, htN])
          have : e ∈ Q.flatten.toFinset := by
            rw [hQ.cover]; exact Finset.mem_sdiff.mpr ⟨he, by simpa using het⟩
          obtain ⟨l, hl, hel⟩ := List.mem_flatten.mp (List.mem_toFinset.mp this)
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hl
          exact ⟨⟨i, by wr_omega⟩, Finset.mem_image.mpr ⟨e, List.mem_toFinset.mpr hel, rfl⟩⟩)
      (fun i => arena_isKWellLinked_torso hVA ht (hsubQ _ (hmemQ i))
        (hQ.kwl _ (hmemQ i)))
      (fun i => by
        have := arena_isLinkedInto_torso hVA ht (hsubQ _ (hmemQ i)) he_t (hetQ _ (hmemQ i))
          (by simpa using hQ.link _ (hmemQ i))
        rw [htN] at this
        exact this)
      (fun i j hij => by
        by_contra hb
        push Not at hb
        have heq := hQ.one _ (hmemQ i) _ (hmemQ j)
          (hb.1.trans_eq (arena_bd_image_eq_torso_bd hVA ht (hsubQ _ (hmemQ i))).2.2.2.1.symm)
          (hb.2.trans_eq (arena_bd_image_eq_torso_bd hVA ht (hsubQ _ (hmemQ j))).2.2.2.1.symm)
        have hd := disjoint_getElem_of_nodup hQ.nodup (i := i.1) (j := j.1)
          (by have := i.2; wr_omega) (by have := j.2; wr_omega) fun h => hij (Fin.ext h)
        rw [← heq, Finset.disjoint_self_iff_empty, List.toFinset_eq_empty_iff] at hd
        exact hQ.ne _ (hmemQ i) hd)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hC
    have h' := h ⟨i, by wr_omega⟩
    rw [show hVA.1.toSBD.expandTorso pN (Cf ⟨i, by wr_omega⟩) = partSide G S pN.1 Q[i] from
      expandTorso_image_eq hVA.1 pN ht (hsubQ _ (List.getElem_mem _))] at h'
    exact h'
  by_cases hb : ∃ C₀ ∈ Q, k ≤ S.hg.toHGraph.lam C₀.toFinset
  · obtain ⟨C₀, hC₀, hb₀⟩ := hb
    refine ⟨partSide G S pN.1 C₀, fun C hC => ⟨(hmain C hC).1, (hmain C hC).2, ?_, ?_⟩⟩
    · rw [lam_partSide hVA pN ht (hsubQ C hC)]; exact hlam C hC
    · by_cases hk : k ≤ S.hg.toHGraph.lam C.toFinset
      · exact Or.inr (by rw [hQ.one C hC C₀ hC₀ hk hb₀])
      · refine Or.inl ((hmain C hC).1.isWellLinked_of_lam_le ?_)
        rw [lam_partSide hVA pN ht (hsubQ C hC)]; wr_omega
  · push Not at hb
    refine ⟨∅, fun C hC => ⟨(hmain C hC).1, (hmain C hC).2, ?_, ?_⟩⟩
    · rw [lam_partSide hVA pN ht (hsubQ C hC)]; exact hlam C hC
    · refine Or.inl ((hmain C hC).1.isWellLinked_of_lam_le ?_)
      rw [lam_partSide hVA pN ht (hsubQ C hC)]; exact (hb C hC).le

/-- **Every side toward `p` is well-linked, or is `Kb`, or belongs to a part with at least two
hyperedges.** The side of `t` is well-linked (invariant 1), and the side of the node of a part
with one hyperedge is the expansion of that part. -/
theorem UpInvAt.center_of_kp (hI : UpInvAt G k s S P hVA) {pN tN : S.ActiveNode}
    (ht : 2 ≤ S.activeTree.degree pN) {e_t : ℕ}
    (he_t : e_t ∈ S.torsoEdgeSet pN.1) (htN : arenaEdgeNbr hVA.1 pN ht e_t = tN)
    (htpar : S.parNode tN.1 = pN.1) (htP : tN.1 ∉ P) {Q : List (List ℕ)}
    (hQ : KpParts S k pN.1 e_t Q) {Kb : Finset ℕ} (hok : ∀ C ∈ Q, PartOk G k S pN.1 Kb C) :
    ∀ pN' v : S.ActiveNode, pN'.1 = pN.1 → S.activeTree.Adj v pN' →
      G.IsWellLinked (hVA.1.toSBD.edgeSide v pN') ∨ hVA.1.toSBD.edgeSide v pN' = Kb ∨
        ∃ e ∈ (Q.filter fun C => 2 ≤ C.length).flatten, S.nbrOf e = v.1 := by
  classical
  intro pN' v hpN hv
  have hpp : pN' = pN := Subtype.ext hpN
  subst hpp
  have hvN : v ∈ S.activeTree.neighborFinset pN' :=
    (S.activeTree.mem_neighborFinset _ _).mpr hv.symm
  rw [← arenaEdgeNbr_image_all hVA.1 ht] at hvN
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hvN
  by_cases het : e = e_t
  · subst het
    rw [htN]
    exact Or.inl (hI.wl_child (htN ▸ hv) htpar htP)
  · have : e ∈ Q.flatten.toFinset := by
      rw [hQ.cover]; exact Finset.mem_sdiff.mpr ⟨he, by simpa using het⟩
    obtain ⟨C, hC, heC⟩ := List.mem_flatten.mp (List.mem_toFinset.mp this)
    by_cases h2 : 2 ≤ C.length
    · refine Or.inr (Or.inr ⟨e, List.mem_flatten.mpr ⟨C, List.mem_filter.mpr
        ⟨hC, decide_eq_true h2⟩, heC⟩, (arenaEdgeNbr_val hVA.1 ht he).symm⟩)
    · have hCe : C.toFinset = {e} := by
        ext a
        rw [List.mem_toFinset, Finset.mem_singleton]
        exact ⟨fun ha => List.eq_of_length_le_one (by wr_omega) ha heC, fun h => h ▸ heC⟩
      have hside : hVA.1.toSBD.edgeSide (arenaEdgeNbr hVA.1 pN' ht e) pN' =
          partSide G S pN'.1 C := by
        rw [side_arenaEdgeNbr hVA.1 ht he, partSide, hCe, Finset.singleton_biUnion]
      rw [hside]
      rcases (hok C hC).good with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

/-- **Case 2.2 keeps the invariant**. Let `t ∉ P` be a child of `p ∈ P`,
`e_t` the arena hyperedge of `torso(p)` toward `t`, and `Q` the parts of Lemma 10.1. After the
splits of `p` by the parts with at least two hyperedges, the invariant holds with the new nodes
added to `P`. -/
theorem UpInvAt.case22 (hI : UpInvAt G k s S P hVA) {pN tN : S.ActiveNode}
    (hp : pN.1 ∈ P) (ht : 2 ≤ S.activeTree.degree pN) {e_t : ℕ}
    (he_t : e_t ∈ S.torsoEdgeSet pN.1) (htN : arenaEdgeNbr hVA.1 pN ht e_t = tN)
    (htpar : S.parNode tN.1 = pN.1) (htP : tN.1 ∉ P) {Q : List (List ℕ)}
    (hQ : KpParts S k pN.1 e_t Q)
    (hc : SplitChain G S pN.1 (Q.filter fun C => 2 ≤ C.length) S') (hVA' : S'.ValidAdh G) :
    UpInvAt G k s S' (P ∪ Finset.Ico S.nodeNext S'.nodeNext) hVA' := by
  classical
  obtain ⟨Kb, hok⟩ := hI.partOk_of_kp hp ht he_t htN htpar htP hQ
  have hmemF : ∀ C ∈ Q.filter (fun C => 2 ≤ C.length), C ∈ Q := fun C hC =>
    (List.mem_filter.mp hC).1
  refine hI.splitParts hp (fun e he => ?_)
    (hI.center_of_kp ht he_t htN htpar htP hQ hok)
    (fun C hC => hok C (hmemF C hC)) ?_ hc hVA'
  · obtain ⟨C, hC, heC⟩ := List.mem_flatten.mp he
    exact (hQ.sub (hmemF C hC) heC).1
  · have h := List.nodup_flatten.mp hQ.nodup
    exact List.nodup_flatten.mpr ⟨fun l hl => h.1 l (hmemF l hl), h.2.filter _⟩

end SBDState

end MinorDecomp
