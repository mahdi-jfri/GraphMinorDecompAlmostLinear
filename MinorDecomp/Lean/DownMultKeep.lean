module

public import MinorDecomp.Lean.DownMultChain
import MinorDecomp.Wram.FastArithHook

/-!
# What the pair splits of Lemma 9.4 keep

The fix of Lemma 9.4 (`lem:algdownwlsemiconmult`) splits only the node `t` of its turn, and only
by two hyperedges below the parent of `t`. This file collects what such splits keep, by node
numbers, for the loops of the program.

* `MuKeep N0 t S S'`: the nodes below `N0` keep their flags, and those other than `t` keep their
  degrees and torso sizes. Every pair split at `t` keeps it (`MuKeep.split`), and it composes
  (`MuKeep.trans`).
* A pair split lowers the degree of `t` by one (`IsSplitState.nDeg_t`) and does not raise the size
  of its torso (`IsSplitState.nSize_pair_le`), since the two hyperedges have at most
  `‖torso(t)‖ - 2` vertices in all (`pair_card_le_nSize`).
* The hyperedges of `t` below its parent have no repeats, also at the root
  (`childArena_nodup`), and an internal node has degree at least `3` (`three_le_nDeg`).
-/

@[expose] public section

namespace MinorDecomp

open SBDState

variable {G : HGraph ℕ ℕ}

/-- The nodes below `N0` keep their flags from `S` to `S'`, and those other than `t` keep their
degrees and torso sizes. -/
structure MuKeep (N0 t : ℕ) (S S' : SBDState) : Prop where
  capN : S'.capN = S.capN
  root : S'.root = S.root
  act : ∀ x < N0, S'.nActive.getD x 0 = S.nActive.getD x 0
  leaf : ∀ x < N0, S'.nIsLeaf.getD x 0 = S.nIsLeaf.getD x 0
  deg : ∀ x < N0, x ≠ t → S'.nDeg.getD x 0 = S.nDeg.getD x 0
  size : ∀ x < N0, x ≠ t → S'.nSize.getD x 0 = S.nSize.getD x 0
  next : S.nodeNext ≤ S'.nodeNext

lemma MuKeep.refl (N0 t : ℕ) (S : SBDState) : MuKeep N0 t S S :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, le_rfl⟩

lemma MuKeep.trans {N0 t : ℕ} {S S' S'' : SBDState} (h : MuKeep N0 t S S')
    (h' : MuKeep N0 t S' S'') : MuKeep N0 t S S'' :=
  ⟨h'.capN.trans h.capN, h'.root.trans h.root, fun x hx => (h'.act x hx).trans (h.act x hx),
    fun x hx => (h'.leaf x hx).trans (h.leaf x hx),
    fun x hx hxt => (h'.deg x hx hxt).trans (h.deg x hx hxt),
    fun x hx hxt => (h'.size x hx hxt).trans (h.size x hx hxt), h.next.trans h'.next⟩

/-- A split of `t` keeps the other nodes below `N0`, when `N0 ≤ nodeNext`. -/
lemma MuKeep.split {N0 t : ℕ} {S S' : SBDState} {C mapOut : List ℕ}
    (hSp : IsSplitState S S' t C mapOut) (hN : N0 ≤ S.nodeNext) : MuKeep N0 t S S' :=
  ⟨hSp.capN_eq, hSp.root_eq, fun x hx => hSp.nActive_other x (by wr_omega),
    fun x hx => hSp.nIsLeaf_other x (by wr_omega), fun x hx hxt => hSp.nDeg_other x hxt (by wr_omega),
    fun x hx hxt => hSp.nSize_other x hxt (by wr_omega), by have := hSp.nodeNext_eq; wr_omega⟩

/-- An internal node has degree at least `3`, since the tree is supercubic. -/
lemma three_le_nDeg {S : SBDState} (hV : S.Valid G) {t : ℕ} (htc : t < S.capN)
    (hta : S.nActive.getD t 0 = 1) (htl : S.nIsLeaf.getD t 0 = 0) : 3 ≤ S.nDeg.getD t 0 := by
  let tN : S.ActiveNode := ⟨t, htc, hta⟩
  have h2 := hV.two_le_degree' tN htl
  rw [sbd_node_deg_eq hV tN]
  rcases hV.supercubic tN with h | h
  · wr_omega
  · exact h

/-- The hyperedges of an internal node `t` below its parent have no repeats. -/
lemma childArena_nodup {S : SBDState} (hV : S.Valid G) {t : ℕ} (htc : t < S.capN)
    (hta : S.nActive.getD t 0 = 1) (htl : S.nIsLeaf.getD t 0 = 0) : (S.childArena t).Nodup := by
  let tN : S.ActiveNode := ⟨t, htc, hta⟩
  have ht := hV.two_le_degree' tN htl
  have hnd := (hV.node_dll t htc hta).1.nodup
  unfold childArena dwSel
  refine (hnd.filter _).map_on fun h₁ hh₁ h₂ hh₂ heq => ?_
  have e₁ := (hV.arena_edge_of_half tN ht h₁ (List.mem_of_mem_filter hh₁)).2.1
  have e₂ := (hV.arena_edge_of_half tN ht h₂ (List.mem_of_mem_filter hh₂)).2.1
  rw [← e₁, ← e₂, heq]

/-- Two different hyperedges of an internal node `t` below its parent have at most
`‖torso(t)‖ - 2` vertices in all. -/
lemma pair_card_le_nSize {S : SBDState} (hV : S.Valid G) {t : ℕ} (htc : t < S.capN)
    (hta : S.nActive.getD t 0 = 1) (htl : S.nIsLeaf.getD t 0 = 0) {g e : ℕ}
    (hg : g ∈ S.childArena t) (he : e ∈ S.childArena t) (hge : g ≠ e) :
    2 + (S.hg.toHGraph.inc g).card + (S.hg.toHGraph.inc e).card ≤ S.nSize.getD t 0 := by
  classical
  let tN : S.ActiveNode := ⟨t, htc, hta⟩
  have ht := hV.two_le_degree' tN htl
  obtain ⟨hg', hhg, -, rfl, -⟩ := hV.mem_childArena tN ht hg
  obtain ⟨he', hhe, -, rfl, -⟩ := hV.mem_childArena tN ht he
  have hne : hg' ≠ he' := fun h => hge (by rw [h])
  have hcg := arena_inc_card_eq_adhLen hV ht hhg
  have hce := arena_inc_card_eq_adhLen hV ht hhe
  have hdll := hV.node_dll t htc hta
  have hnd := hdll.1.nodup
  rw [hV.node_size_eq tN ht]
  change 2 + _ + _ ≤ S.nDeg.getD t 0 +
    ((S.nodeHalfEdges t).map fun h => S.teAdhLen.getD (S.hEdge.getD h 0) 0).sum
  rw [hcg, hce, ← hdll.2.1, ← List.sum_toFinset _ hnd, ← List.toFinset_card_of_nodup hnd]
  have hsub : ({hg', he'} : Finset ℕ) ⊆ (S.nodeHalfEdges t).toFinset := by
    intro h hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl
    · exact List.mem_toFinset.mpr hhg
    · exact List.mem_toFinset.mpr hhe
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.sum_le_sum_of_subset (f := fun h => S.teAdhLen.getD (S.hEdge.getD h 0) 0) hsub
  rw [Finset.card_pair hne] at h1
  rw [Finset.sum_pair hne] at h2
  wr_omega

/-- **A pair split does not raise the size of the torso of `t`.** -/
lemma IsSplitState.nSize_pair_le {S S' : SBDState} {t g e : ℕ} {mapOut : List ℕ}
    (hV : S.Valid G) (hSp : IsSplitState S S' t [g, e] mapOut) (hg : g ∈ S.childArena t)
    (he : e ∈ S.childArena t) (hge : g ≠ e) : S'.nSize.getD t 0 ≤ S.nSize.getD t 0 := by
  have h1 := pair_card_le_nSize hV hSp.t_lt hSp.t_act hSp.t_int hg he hge
  have hCE : ∀ x ∈ [g, e], x ∈ S.hg.toHGraph.edges := by
    intro x hx
    let tN : S.ActiveNode := ⟨t, hSp.t_lt, hSp.t_act⟩
    exact hV.torsoEdge_mem tN (hV.two_le_degree' tN hSp.t_int) (hSp.C_sub x hx)
  have hlam := lam_le_sumC S.hg.toHGraph hCE
  have h2 := hSp.nSize_t
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil] at h2 hlam
  wr_omega

/-- A pair split lowers the degree of `t` by one. -/
lemma IsSplitState.nDeg_pair {S S' : SBDState} {t g e : ℕ} {mapOut : List ℕ}
    (hSp : IsSplitState S S' t [g, e] mapOut) :
    S'.nDeg.getD t 0 + 1 = S.nDeg.getD t 0 := by
  have h1 := hSp.nDeg_t
  have h2 := hSp.C_compl_ge2
  simp only [List.length_cons, List.length_nil] at h1 h2
  wr_omega

/-- Writing `v` at the place `c` of a list is an update of the function it gives. -/
lemma getD_set_fun {L : List ℕ} {c v : ℕ} (hc : c < L.length) :
    (fun c' => (L.set c v).getD c' 0) = Function.update (fun c' => L.getD c' 0) c v := by
  funext c'
  by_cases h : c' = c
  · subst h
    rw [Function.update_self]
    simp [List.getD_eq_getElem?_getD, hc]
  · rw [Function.update_of_ne h]
    simp [List.getD_eq_getElem?_getD, Ne.symm h]

end MinorDecomp
