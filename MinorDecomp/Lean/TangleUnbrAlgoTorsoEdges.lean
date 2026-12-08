module

public import MinorDecomp.Lean.DownWLCollect
import MinorDecomp.Wram.FastArithHook

/-!
# Full torso edge lists for Lemma 11.4

The existing collector writes all torso edges except the parent edge. Appending
that edge for a non-root node gives the full list used to initialize the local
store. The root already has its full list. These lists have no repetitions
and have exactly one entry per incident tree half-edge.
-/

@[expose] public section

namespace MinorDecomp

/-- The half-edge at `t` of its parent tree edge, found from the two endpoints. -/
def connChipParentHalf (S : SBDState) (t : ℕ) : ℕ :=
  let pe := S.nParEdge.getD t 0
  if S.hNode.getD (2 * pe) 0 = t then 2 * pe else 2 * pe + 1

/-- The full torso list: children first, with the parent edge appended when
present. This is the order used by the local-store initializer of Lemma 11.4. -/
def connChipTorsoEdges (S : SBDState) (t : ℕ) : List ℕ :=
  if S.nParEdge.getD t 0 = 0 then S.childArena t
  else S.childArena t ++ [S.hTorsoE.getD (connChipParentHalf S t) 0]

/-- The endpoint test finds the unique incident half-edge of the parent edge. -/
theorem connChipParentHalf_eq {G : HGraph ℕ ℕ} {S : SBDState} (hV : S.Valid G)
    {t hp : ℕ} (ht : t < S.capN) (ha : S.nActive.getD t 0 = 1)
    (hh : hp ∈ S.nodeHalfEdges t) (he : S.hEdge.getD hp 0 = S.nParEdge.getD t 0) :
    connChipParentHalf S t = hp := by
  obtain ⟨hactive, howner⟩ := ((hV.node_dll t ht ha).2.2.1 hp).mp hh
  have hte := hactive.1
  rw [he] at hte
  have hne := (hV.te_valid _ hte).2.2.2.2.1
  rcases hactive.2 with h | h
  · rw [he] at h
    subst hp
    simp only [connChipParentHalf, howner, ↓reduceIte]
  · rw [he] at h
    subst hp
    have hn : S.hNode.getD (2 * S.nParEdge.getD t 0) 0 ≠ t :=
      fun h => hne (h.trans howner.symm)
    simp only [connChipParentHalf, hn, ↓reduceIte]

/-- The complete list used by Lemma 11.4 has no repeated arena edge, covers
exactly the torso, and has length equal to the stored node degree. -/
theorem connChipTorsoEdges_facts {G : HGraph ℕ ℕ} {S : SBDState} (hV : S.Valid G)
    {t : ℕ} (ht : t < S.capN) (ha : S.nActive.getD t 0 = 1) (hi : S.nIsLeaf.getD t 0 = 0) :
    (connChipTorsoEdges S t).Nodup ∧
      (connChipTorsoEdges S t).toFinset = S.torsoEdgeSet t ∧
      (connChipTorsoEdges S t).length = (S.nodeHalfEdges t).length := by
  let x : S.ActiveNode := ⟨t, ht, ha⟩
  have hd : 2 ≤ S.activeTree.degree x := by
    by_contra h
    have hl := (hV.leaf_flag x).1.mpr (by wr_omega)
    change S.nIsLeaf.getD t 0 = 1 at hl
    wr_omega
  by_cases hroot : t = S.root
  · have hpar : S.nParEdge.getD t 0 = 0 := hroot ▸ hV.par_root
    have hsel : S.childArena t = (S.nodeHalfEdges t).map (fun h => S.hTorsoE.getD h 0) := by
      unfold SBDState.childArena SBDState.dwSel
      congr 1
      apply List.filter_eq_self.mpr
      intro h hh
      have hpos := (((hV.node_dll t ht ha).2.2.1 h).mp hh).1.1.1
      exact bne_iff_ne.mpr (by wr_omega)
    have hnd : ((S.nodeHalfEdges t).map fun h => S.hTorsoE.getD h 0).Nodup :=
      List.Nodup.map_on (fun a ha b hb heq => by
        have h1 := (hV.arena_edge_of_half x hd a ha).2.1
        have h2 := (hV.arena_edge_of_half x hd b hb).2.1
        rw [heq] at h1
        exact h1.symm.trans h2) (hV.node_dll t ht ha).1.nodup
    simp only [connChipTorsoEdges, hpar, ↓reduceIte, hsel]
    exact ⟨hnd, rfl, List.length_map _⟩
  · obtain ⟨hp, hhp, hpe, hnd, hset, hmem, _, hlen⟩ := hV.childArena_facts x hroot hd
    have hhalf := connChipParentHalf_eq hV ht ha hhp hpe
    have hpos := (hV.par_nonroot x hroot).1.1
    have hn : S.nParEdge.getD t 0 ≠ 0 := by change 1 ≤ S.nParEdge.getD t 0 at hpos; wr_omega
    rw [connChipTorsoEdges, ite_eq_right hn, hhalf]
    have hnot : S.hTorsoE.getD hp 0 ∉ S.childArena t := by
      intro hm
      have hm' := hset ▸ List.mem_toFinset.mpr hm
      exact (Finset.mem_sdiff.mp hm').2 (Finset.mem_singleton_self _)
    refine ⟨List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, ?_⟩, ?_, ?_⟩
    · intro a ha b hb hab
      have hb' := List.mem_singleton.mp hb
      exact hnot ((hab.trans hb') ▸ ha)
    · rw [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, hset]
      ext e
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert,
        Finset.notMem_empty, or_false]
      constructor
      · rintro (⟨he, _⟩ | rfl)
        · exact he
        · exact hmem
      · intro he
        by_cases heq : e = S.hTorsoE.getD hp 0
        · exact Or.inr heq
        · exact Or.inl ⟨he, heq⟩
    · simpa only [List.length_append, List.length_singleton] using hlen

end MinorDecomp
