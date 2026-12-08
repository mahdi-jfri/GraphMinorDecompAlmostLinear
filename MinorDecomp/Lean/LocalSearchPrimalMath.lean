module

public import MinorDecomp.Lean.LocalSearchEmit
public import MinorDecomp.Lean.LocalSearchMath
import MinorDecomp.Wram.FastArithHook

/-!
# The primal graph built from the clique pairs (for Korhonen, Lemma 7.1)

Korhonen's proof of Lemma 7.1 (`lem:algffwlpre`) uses the graph `G*` on
`V(A)` with an edge `uv` whenever some `e ∈ A` has `u, v ∈ V(e)`. The program `lsPrimal` numbers
the vertices of `V(A)` as `0, …, |V(A)| - 1` through a list `vOut` and a mark array `vMark` with
`vMark[vOut[i]] = i + 1`, and writes the pairs `clqPairs` of each `e ∈ A`. This file proves that
the graph with these edges is the primal graph of `A` in the sense of `HGraph.PrimalGraphOf`
(`primalGraphOf_lsPrimalGraph`), and bounds its number of edges (`lsPrimalGraph_m_le`).
-/

@[expose] public section

namespace MinorDecomp

/-- The edges written for the hyperedges of `A`, in order. -/
def lsPrimalEdges (S : HGState) (vMark A : List ℕ) : List (ℕ × ℕ) :=
  A.flatMap fun e => clqPairs (lsSlotIdx S.incV vMark) (S.eSlots e)

/-- The graph `G*` on `nV` vertices with the edges written for `A`. -/
def lsPrimalGraph (S : HGState) (vMark A : List ℕ) (nV : ℕ) : Graph :=
  ⟨nV, lsPrimalEdges S vMark A⟩

/-- The facts about the slot list of a hyperedge of a valid store that the programs use. -/
lemma lsEdge_facts {S : HGState} (hV : S.Valid) {e : ℕ} (he : e ∈ S.toHGraph.edges) :
    (S.eSlots e).Nodup ∧ (S.eSlots e).length = (S.toHGraph.inc e).card ∧
      (∀ s ∈ S.eSlots e, S.incV.getD s 0 < S.capV) ∧
      ∀ v, v ∈ S.toHGraph.inc e ↔ ∃ s ∈ S.eSlots e, S.incV.getD s 0 = v := by
  have ⟨he_lt, ha⟩ := hV.mem_edges_iff.mp he
  have ⟨_, hlen, hnd, hprops⟩ := (hV.eSLL e (lt_of_lt_of_le he_lt hV.edgeNext_le)).1 ha
  refine ⟨hnd.of_map _, by rw [hlen, hV.eSize_eq_card_inc he], fun s hs => (hprops s hs).2,
    fun v => ?_⟩
  simp [HGState.toHGraph]

lemma length_lsPrimalEdges_le {S : HGState} (hV : S.Valid) {vMark A : List ℕ}
    (hA : ∀ e ∈ A, e ∈ S.toHGraph.edges) :
    (lsPrimalEdges S vMark A).length ≤ (A.map fun e => lsSq (S.toHGraph.inc e).card).sum := by
  induction A with
  | nil => simp [lsPrimalEdges]
  | cons e A ih =>
    have h1 : (clqPairs (lsSlotIdx S.incV vMark) (S.eSlots e)).length ≤
        lsSq (S.toHGraph.inc e).card := by
      have := length_clqPairs_le (lsSlotIdx S.incV vMark) (S.eSlots e)
      rwa [(lsEdge_facts hV (hA e List.mem_cons_self)).2.1] at this
    have h2 := ih fun x hx => hA x (List.mem_cons_of_mem e hx)
    simp only [lsPrimalEdges, List.flatMap_cons, List.length_append, List.map_cons,
      List.sum_cons] at h2 ⊢
    wr_omega

/-- The graph written by `lsPrimal` is the primal graph of `A`, with vertex `i` standing for
`vOut[i]` and vertex `v` of `V(A)` numbered `vMark[v] - 1`. -/
theorem primalGraphOf_lsPrimalGraph {S : HGState} (hV : S.Valid) {A vOut vMark : List ℕ}
    {vLen : ℕ} (hA : ∀ e ∈ A, e ∈ S.toHGraph.edges)
    (hset : (vOut.take vLen).toFinset = S.toHGraph.edgeVerts A.toFinset)
    (hvLen : vLen ≤ vOut.length)
    (hat : ∀ i < vLen, vMark.getD (vOut.getD i 0) 0 = i + 1) :
    HGraph.PrimalGraphOf S.toHGraph A.toFinset (lsPrimalGraph S vMark A vLen)
      (fun i => vOut.getD i 0) (fun v => vMark.getD v 0 - 1) := by
  have hvert : ∀ i < vLen, vOut.getD i 0 ∈ S.toHGraph.edgeVerts A.toFinset := fun i hi => by
    rw [← hset, List.mem_toFinset, List.getD_eq_getElem _ _ (by wr_omega)]
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp; wr_omega, by simp⟩
  have hmemV : ∀ v ∈ S.toHGraph.edgeVerts A.toFinset, ∃ i < vLen, vOut.getD i 0 = v :=
    fun v hv => by
      rw [← hset, List.mem_toFinset, List.mem_iff_getElem] at hv
      obtain ⟨i, hi, rfl⟩ := hv
      have hi' : i < vLen := by simp at hi; wr_omega
      exact ⟨i, hi', by rw [List.getD_eq_getElem _ _ (by wr_omega)]; simp⟩
  have hidx : ∀ v ∈ S.toHGraph.edgeVerts A.toFinset,
      vMark.getD v 0 - 1 < vLen ∧ vOut.getD (vMark.getD v 0 - 1) 0 = v := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := hmemV v hv
    rw [hat i hi]
    exact ⟨by wr_omega, by simp⟩
  have hslot : ∀ e ∈ A, ∀ s ∈ S.eSlots e,
      S.incV.getD s 0 ∈ S.toHGraph.edgeVerts A.toFinset := fun e he s hs =>
    HGraph.mem_edgeVerts.mpr ⟨e, List.mem_toFinset.mpr he,
      ((lsEdge_facts hV (hA e he)).2.2.2 _).mpr ⟨s, hs, rfl⟩⟩
  refine ⟨?_, hvert, fun v hv => (hidx v hv).1, fun v hv => (hidx v hv).2,
    fun i hi => by simp only [hat i hi]; wr_omega, ?_⟩
  · intro p hp
    simp only [lsPrimalGraph, lsPrimalEdges, List.mem_flatMap] at hp
    obtain ⟨e, he, hpe⟩ := hp
    exact mem_clqPairs_lt (fun s hs => (hidx _ (hslot e he s hs)).1) hpe
  · intro i hi j hj
    change (i ≠ j ∧ ∃ p ∈ lsPrimalEdges S vMark A, Joins p i j) ↔ _
    simp only [lsPrimalEdges, List.mem_flatMap, List.mem_toFinset]
    constructor
    · rintro ⟨hij, p, ⟨e, he, hpe⟩, hj'⟩
      have hnd := (lsEdge_facts hV (hA e he)).1
      obtain ⟨a, ha, b, hb, _, hab⟩ := (exists_joins_clqPairs_iff hnd).mp ⟨p, hpe, hj'⟩
      have hva := hidx _ (hslot e he a ha)
      have hvb := hidx _ (hslot e he b hb)
      have hinc := (lsEdge_facts hV (hA e he)).2.2.2
      refine ⟨hij, e, he, ?_⟩
      simp only [lsSlotIdx] at hab
      rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, hva.2, ← h2, hvb.2]
        exact ⟨(hinc _).mpr ⟨a, ha, rfl⟩, (hinc _).mpr ⟨b, hb, rfl⟩⟩
      · rw [← h1, hva.2, ← h2, hvb.2]
        exact ⟨(hinc _).mpr ⟨b, hb, rfl⟩, (hinc _).mpr ⟨a, ha, rfl⟩⟩
    · rintro ⟨hij, e, he, hie, hje⟩
      have hinc := (lsEdge_facts hV (hA e he)).2.2.2
      obtain ⟨a, ha, hav⟩ := (hinc _).mp hie
      obtain ⟨b, hb, hbv⟩ := (hinc _).mp hje
      have hga : lsSlotIdx S.incV vMark a = i := by
        simp only [lsSlotIdx, hav, hat i hi]; wr_omega
      have hgb : lsSlotIdx S.incV vMark b = j := by
        simp only [lsSlotIdx, hbv, hat j hj]; wr_omega
      have hab : a ≠ b := fun h => hij (by rw [← hga, ← hgb, h])
      obtain ⟨p, hp, hjp⟩ := (exists_joins_clqPairs_iff (lsEdge_facts hV (hA e he)).1).mpr
        ⟨a, ha, b, hb, hab, Or.inl ⟨hga, hgb⟩⟩
      exact ⟨hij, p, ⟨e, he, hp⟩, hjp⟩

end MinorDecomp
