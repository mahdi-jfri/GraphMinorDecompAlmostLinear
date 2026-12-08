module

public import MinorDecomp.Rim.Defs
public import MinorDecomp.Rim.CyclePeel
public import MinorDecomp.Plane.Annulus
public import MinorDecomp.Society.Depth
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Part 1 of Lemma 9.2: Existence of a permitted pair in `F_0`

This file proves the first half of **Lemma 9.2 (A boundary cycle exists and encloses no rooted
grid)** (Section 9) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in
Almost-Linear Time* (version of November 27, 2026):

1. `ordinary_cell_verts_sub_ports`: under `FourNeighbourOff J Ω`, every non-vortex cell (`≤ 3`
   terminals) of a valid rendition of `(J, Ω)` has no internal vertices.
2. `lemma_9_2_exists`: under `RimHypotheses J Ω d b`, the full augmented graph
   `F_0 = rimAugGraph J Ω` admits a permitted pair `(C, E_C, W, E_H)`.
-/

namespace MinorDecomp

section Tetrahedron

public section

end

end Tetrahedron

/-! ## Labeling an unlabeled vertex of a `NodeMap` -/

private noncomputable abbrev NodeMap.labelVertex (M : NodeMap) (hub : Fin M.F) (u : ℕ) : NodeMap :=
  letI := Classical.decPred (M.SameVertex hub)
  ⟨M.toMap, fun z => if M.SameVertex hub z then some u else M.lab z⟩

private lemma NodeMap.labelVertex_isValid {M : NodeMap} (hM : M.IsValid) {hub : Fin M.F}
    (_hnone : M.lab hub = none) {u : ℕ} (hu : ¬ M.IsNode u) :
    (M.labelVertex hub u).IsValid := by
  classical
  refine ⟨hM.1, ?_, ?_⟩
  · intro x
    have h1 : M.SameVertex hub (M.t1 x) ↔ M.SameVertex hub x :=
      ⟨fun h => h.trans (M.sameVertex_t1 x).symm, fun h => h.trans (M.sameVertex_t1 x)⟩
    have h2 : M.SameVertex hub (M.t2 x) ↔ M.SameVertex hub x :=
      ⟨fun h => h.trans (M.sameVertex_t2 x).symm, fun h => h.trans (M.sameVertex_t2 x)⟩
    constructor
    · simp only [h1]; split_ifs; rfl; exact (hM.2.1 x).1
    · simp only [h2]; split_ifs; rfl; exact (hM.2.1 x).2
  · intro a b v ha hb
    change (if M.SameVertex hub a then some u else M.lab a) = some v at ha
    change (if M.SameVertex hub b then some u else M.lab b) = some v at hb
    split_ifs at ha hb with h1 h2 h2
    · exact h1.symm.trans h2
    · exfalso; rw [Option.some.injEq] at ha; subst ha; exact hu ⟨b, hb⟩
    · exfalso; rw [Option.some.injEq] at hb; subst hb; exact hu ⟨a, ha⟩
    · exact hM.2.2 a b v ha hb

private lemma NodeMap.labelVertex_lab_of_sameVertex {M : NodeMap} {hub z : Fin M.F} {u : ℕ}
    (h : M.SameVertex hub z) : (M.labelVertex hub u).lab z = some u := by
  classical simp [h]

private lemma NodeMap.labelVertex_lab_of_not_sameVertex {M : NodeMap} {hub z : Fin M.F} {u : ℕ}
    (h : ¬ M.SameVertex hub z) : (M.labelVertex hub u).lab z = M.lab z := by
  classical simp [h]

private lemma NodeMap.labelVertex_isNode_iff {M : NodeMap} (hM : M.IsValid) {hub : Fin M.F}
    (hnone : M.lab hub = none) (u v : ℕ) :
    (M.labelVertex hub u).IsNode v ↔ v = u ∨ M.IsNode v := by
  classical
  constructor
  · rintro ⟨z, hz⟩
    change (if M.SameVertex hub z then some u else M.lab z) = some v at hz
    split_ifs at hz with hsv
    · exact Or.inl (Option.some.inj hz).symm
    · exact Or.inr ⟨z, hz⟩
  · rintro (rfl | ⟨z, hz⟩)
    · exact ⟨hub, by simp [M.sameVertex_refl]⟩
    · have hnsv : ¬ M.SameVertex hub z := fun hsv => by
        have := hM.lab_eq_of_sameVertex hsv
        rw [hnone, hz] at this; exact absurd this (by simp)
      exact ⟨z, by simp [hnsv, hz]⟩

/-- Any valid graph whose adjacencies are realized by a valid sphere `NodeMap` (even if some
vertices of `G` are not yet nodes of `M`) embeds in the sphere. -/
private theorem embedsIn_sphere_of_adj_nodeMap {G : Graph} (hG : G.IsValid)
    {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    (hadj : ∀ u v, G.adj.Adj u v → ∃ z : Fin M.F, M.lab z = some u ∧ M.lab (M.t0 z) = some v) :
    G.EmbedsIn 2 True := by
  suffices hadd : ∀ n : ℕ, ∃ M' : NodeMap, M'.IsValid ∧ M'.eulerChar = 2 ∧
      (∀ u < n, M'.IsNode u) ∧
      (∀ u v, (∃ z : Fin M.F, M.lab z = some u ∧ M.lab (M.t0 z) = some v) →
        ∃ z' : Fin M'.F, M'.lab z' = some u ∧ M'.lab (M'.t0 z') = some v) by
    obtain ⟨M', hM', hχ', hnodes', hadj'⟩ := hadd G.n
    exact (embedsIn_sphere_iff_adj_nodeMap hG).mpr ⟨M', hM', hχ', hnodes', fun u v h => hadj' u v (hadj u v h)⟩
  intro n
  induction n with
  | zero => exact ⟨M, hM, hχ, fun _ h => by omega, fun _ _ h => h⟩
  | succ k ih =>
    obtain ⟨M₁, hM₁, hχ₁, hnodes₁, hadj₁⟩ := ih
    by_cases hk : M₁.IsNode k
    · exact ⟨M₁, hM₁, hχ₁, fun u hu => by by_cases huk : u = k; exact huk ▸ hk; exact hnodes₁ u (by omega), hadj₁⟩
    · let x : Fin M₁.F := ⟨0, hM₁.1.1⟩
      let M₂ := M₁.addLeaf x
      have hM₂ : M₂.IsValid := M₁.addLeaf_isValid hM₁ x
      have hχ₂ : M₂.eulerChar = 2 := (M₁.addLeaf_eulerChar hM₁ x).trans hχ₁
      have hnone₂ : M₂.lab M₁.newFlag1 = none := by simp [M₂, Map.newFlag1]
      have hk₂ : ¬ M₂.IsNode k := fun h => hk ((M₁.addLeaf_isNode_iff x k).mp h)
      let M₃ := M₂.labelVertex M₁.newFlag1 k
      have hM₃ : M₃.IsValid := M₂.labelVertex_isValid hM₂ hnone₂ hk₂
      refine ⟨M₃, hM₃, hχ₂, fun u hu => ?_, fun u v huv => ?_⟩
      · rw [M₂.labelVertex_isNode_iff hM₂ hnone₂ k u]
        by_cases huk : u = k
        · exact Or.inl huk
        · exact Or.inr ((M₁.addLeaf_isNode_iff x u).mpr (hnodes₁ u (by omega)))
      · obtain ⟨z, hz1, hz2⟩ := hadj₁ u v huv
        have hnsv1 : ¬ M₂.SameVertex M₁.newFlag1 (M₁.oldFlag z) := fun hsv => by
          have := hM₂.lab_eq_of_sameVertex hsv
          rw [hnone₂] at this
          have hlab_old : M₂.lab (M₁.oldFlag z) = some u := by simp [M₂, Map.oldFlag, z.2, hz1]
          rw [hlab_old] at this; exact absurd this (by simp)
        have hnsv2 : ¬ M₂.SameVertex M₁.newFlag1 (M₁.oldFlag (M₁.t0 z)) := fun hsv => by
          have := hM₂.lab_eq_of_sameVertex hsv
          rw [hnone₂] at this
          have hlab_old : M₂.lab (M₁.oldFlag (M₁.t0 z)) = some v := by
            simp [M₂, Map.oldFlag, (M₁.t0 z).2, hz2]
          rw [hlab_old] at this; exact absurd this (by simp)
        refine ⟨M₁.oldFlag z, ?_, ?_⟩
        · rw [NodeMap.labelVertex_lab_of_not_sameVertex hnsv1]
          simp [M₂, Map.oldFlag, z.2, hz1]
        · change M₃.lab (M₁.extT0 (M₁.oldFlag z)) = some v
          rw [Map.extT0_old, NodeMap.labelVertex_lab_of_not_sameVertex hnsv2]
          simp [M₂, Map.oldFlag, (M₁.t0 z).2, hz2]

/-! ## Non-vortex cells have no internal vertices under `FourNeighbourOff` -/

public section

/-- Under `FourNeighbourOff J Ω`, every non-vortex cell (`c.ports.length ≤ 3`) of a valid rendition
of `(J, Ω)` satisfies `c.verts ⊆ c.ports`. -/
theorem ordinary_cell_verts_sub_ports {J : Graph} {Ω : List ℕ}
    (_hS : (Society.mk J Ω).IsValid) (h4 : FourNeighbourOff J Ω)
    {R : Rendition} (hR : R.IsRendition ⟨J, Ω⟩)
    {c : Cell} (hc : c ∈ R.cells) (hord : c.ports.length ≤ 3) :
    ∀ v ∈ c.verts, v ∈ c.ports := by
  classical
  have hΩ_node : ∀ w ∈ Ω, R.map.IsNode w := by
    obtain ⟨ho, happ⟩ := hR.2.2.2.1
    obtain ⟨r, _, pos, _, _, hlab⟩ := happ
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    exact ⟨R.map.faceStep^[pos ⟨i, hi⟩] r, hlab ⟨i, hi⟩⟩
  let U : Finset ℕ := c.verts.toFinset \ c.ports.toFinset
  have hU_sub : U ⊆ Finset.range J.n \ Ω.toFinset := by
    intro v hv
    obtain ⟨hv_c, hv_np⟩ := Finset.mem_sdiff.mp hv
    rw [List.mem_toFinset] at hv_c hv_np
    have hv_lt : v < J.n := (hR.2.2.2.2.1 c hc).2.2.1 v hv_c
    have hv_notNode : ¬ R.map.IsNode v := fun hn => hv_np (hR.2.2.2.2.2.2.2.2.2.2.1 c hc v hv_c hn)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hv_lt,
      fun hΩ => hv_notNode (hΩ_node v (List.mem_toFinset.mp hΩ))⟩
  have hnbr_sub : J.openNbr U ⊆ c.ports.toFinset := by
    intro w hw
    obtain ⟨_, hw_notU, u, huU, huw⟩ := Graph.mem_openNbr.mp hw
    obtain ⟨hu_c, hu_np⟩ := Finset.mem_sdiff.mp huU
    rw [List.mem_toFinset] at hu_c hu_np
    have hu_notNode : ¬ R.map.IsNode u := fun hn => hu_np (hR.2.2.2.2.2.2.2.2.2.2.1 c hc u hu_c hn)
    obtain ⟨_, e, he, hJ⟩ := huw
    obtain ⟨j, hj, he_eq⟩ := List.mem_iff_getElem.mp he
    obtain ⟨ic, hic_mem, _⟩ := hR.2.2.2.2.2.2.2.2.1 j hj
    obtain ⟨_, he1, he2⟩ := hR.2.2.2.2.2.2.2.1 R.cells[ic] (List.getElem_mem ic.2) j hic_mem
    have huw_ic : u ∈ R.cells[ic].verts ∧ w ∈ R.cells[ic].verts := by
      have hJ' : Joins (J.edge ⟨j, hj⟩) u w := by
        change Joins (J.edges[j]'hj) u w; rw [he_eq]; exact hJ
      rcases hJ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨he1, he2⟩
      · exact ⟨he2, he1⟩
    obtain ⟨i0, hi0, hc_eq⟩ := List.mem_iff_getElem.mp hc
    have hic_eq : ic = ⟨i0, hi0⟩ := by
      by_contra hne
      have hu_in_i0 : u ∈ (R.cells[i0]'hi0).verts := by rw [hc_eq]; exact hu_c
      exact hu_notNode (hR.2.2.2.2.2.2.2.2.2.2.2 ic ⟨i0, hi0⟩ hne u huw_ic.1 hu_in_i0)
    have hw_c : w ∈ c.verts := by
      rw [← hc_eq]
      have hsub : R.cells[ic] = R.cells[i0]'hi0 := by cases hic_eq; rfl
      exact hsub ▸ huw_ic.2
    by_contra hw_np
    exact hw_notU (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hw_c, hw_np⟩)
  have hU_empty : U = ∅ := by
    by_contra hne
    have h4n := h4 U (Finset.nonempty_iff_ne_empty.mpr hne) hU_sub
    have hle1 : (J.openNbr U).card ≤ c.ports.toFinset.card := Finset.card_le_card hnbr_sub
    have hle2 : c.ports.toFinset.card ≤ c.ports.length := List.toFinset_card_le c.ports
    omega
  intro v hv
  by_contra hv_np
  have : v ∈ U := Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hv, by simpa using hv_np⟩
  rw [hU_empty] at this
  exact Finset.notMem_empty v this

end

/-! ## Drawing all non-vortex cells of a rendition inside their faces -/

private theorem draw_ordinary_cells {J : Graph} {Ω : List ℕ}
    (hS : (Society.mk J Ω).IsValid) (h4 : FourNeighbourOff J Ω)
    {R : Rendition} (hR : R.IsRendition ⟨J, Ω⟩) (skip : ℕ)
    (hord_all : ∀ i : Fin R.cells.length, i.1 ≠ skip → R.cells[i].ports.length ≤ 3) :
    ∃ (M : NodeMap) (emb : Fin R.map.F ↪ Fin M.F) (edgeId : Fin M.F → Option ℕ),
      M.IsValid ∧ M.eulerChar = 2 ∧
      (∀ v, M.IsNode v ↔ R.map.IsNode v) ∧
      (∀ z, M.lab (emb z) = R.map.lab z) ∧
      (∀ z, M.t0 (emb z) = emb (R.map.t0 z)) ∧
      (∀ z, M.t2 (emb z) = emb (R.map.t2 z)) ∧
      (∀ a b, M.SameVertex (emb a) (emb b) ↔ R.map.SameVertex a b) ∧
      (∀ a b, M.SameEdge (emb a) (emb b) ↔ R.map.SameEdge a b) ∧
      (∀ z : Fin R.map.F,
        (∀ i : Fin R.cells.length, i.1 ≠ skip →
          ∀ hi : R.cells[i].face < R.map.F, ¬ R.map.SameFace ⟨R.cells[i].face, hi⟩ z) →
        M.faceStep (emb z) = emb (R.map.faceStep z) ∧
        M.faceLength (emb z) = R.map.faceLength z ∧
        (∀ w, M.SameFace (emb z) (emb w) ↔ R.map.SameFace z w) ∧
        (∀ ω, R.map.AppearsAround z ω → M.AppearsAround (emb z) ω)) ∧
      (∀ a b, M.SameEdge a b → edgeId a = edgeId b) ∧
      (∀ a b id, edgeId a = some id → edgeId b = some id → M.SameEdge a b) ∧
      (∀ z, edgeId (emb z) = none) ∧
      (∀ a id, edgeId a = some id →
        ∃ (h : id < J.m) (i : Fin R.cells.length), i.1 ≠ skip ∧ id ∈ R.cells[i].edges ∧
          ∃ u v, M.lab a = some u ∧ M.lab (M.t0 a) = some v ∧ u ≠ v ∧ Joins (J.edge ⟨id, h⟩) u v) ∧
      (∀ (i : Fin R.cells.length), i.1 ≠ skip → ∀ j : Fin J.m,
        j.1 ∈ R.cells[i].edges → (J.edge j).1 ≠ (J.edge j).2 →
        ∃ a : Fin M.F, edgeId a = some j.1) := by
  classical
  suffices hrec : ∀ (k : ℕ) (hk : k ≤ R.cells.length),
      ∃ (M : NodeMap) (emb : Fin R.map.F ↪ Fin M.F) (edgeId : Fin M.F → Option ℕ),
        M.IsValid ∧ M.eulerChar = 2 ∧
        (∀ v, M.IsNode v ↔ R.map.IsNode v) ∧
        (∀ z, M.lab (emb z) = R.map.lab z) ∧
        (∀ z, M.t0 (emb z) = emb (R.map.t0 z)) ∧
        (∀ z, M.t2 (emb z) = emb (R.map.t2 z)) ∧
        (∀ a b, M.SameVertex (emb a) (emb b) ↔ R.map.SameVertex a b) ∧
        (∀ a b, M.SameEdge (emb a) (emb b) ↔ R.map.SameEdge a b) ∧
        (∀ z : Fin R.map.F,
          (∀ i : Fin R.cells.length, i.1 < k → i.1 ≠ skip →
            ∀ hi : R.cells[i].face < R.map.F, ¬ R.map.SameFace ⟨R.cells[i].face, hi⟩ z) →
          M.faceStep (emb z) = emb (R.map.faceStep z) ∧
          M.faceLength (emb z) = R.map.faceLength z ∧
          (∀ w, M.SameFace (emb z) (emb w) ↔ R.map.SameFace z w) ∧
          (∀ ω, R.map.AppearsAround z ω → M.AppearsAround (emb z) ω)) ∧
        (∀ a b, M.SameEdge a b → edgeId a = edgeId b) ∧
        (∀ a b id, edgeId a = some id → edgeId b = some id → M.SameEdge a b) ∧
        (∀ z, edgeId (emb z) = none) ∧
        (∀ a id, edgeId a = some id →
          ∃ (h : id < J.m) (i : Fin R.cells.length), i.1 < k ∧ i.1 ≠ skip ∧ id ∈ R.cells[i].edges ∧
            ∃ u v, M.lab a = some u ∧ M.lab (M.t0 a) = some v ∧ u ≠ v ∧ Joins (J.edge ⟨id, h⟩) u v) ∧
        (∀ (i : Fin R.cells.length), i.1 < k → i.1 ≠ skip → ∀ j : Fin J.m,
          j.1 ∈ R.cells[i].edges → (J.edge j).1 ≠ (J.edge j).2 →
          ∃ a : Fin M.F, edgeId a = some j.1) by
    obtain ⟨M, emb, edgeId, h1, h2, h3, h4', h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
      hrec R.cells.length le_rfl
    exact ⟨M, emb, edgeId, h1, h2, h3, h4', h5, h6, h7, h8,
      fun z hz => h9 z (fun i _ hne hi => hz i hne hi),
      h10, h11, h12,
      fun a id hid => by
        obtain ⟨h, i, _, hne, hmem, rest⟩ := h13 a id hid
        exact ⟨h, i, hne, hmem, rest⟩,
      fun i hne j hmem hnl => h14 i i.2 hne j hmem hnl⟩
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨R.map, Function.Embedding.refl _, fun _ => none,
      hR.1, hR.2.1, fun _ => Iff.rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
      fun _ _ => ⟨rfl, rfl, fun _ => Iff.rfl, fun _ h => h⟩,
      fun _ _ _ => rfl, fun _ _ _ h => absurd h (by simp), fun _ => rfl,
      fun _ _ h => absurd h (by simp), fun _ hi => by omega⟩
  | succ k ih =>
    intro hk
    obtain ⟨M, emb, edgeId, hM, hχ, hnodes, hlab, ht0, ht2, hsv, hse, hunt,
      hid_se, hid_uniq, hid_old, hid_info, hid_cov⟩ := ih (by omega)
    by_cases hskip : k = skip
    · refine ⟨M, emb, edgeId, hM, hχ, hnodes, hlab, ht0, ht2, hsv, hse,
        fun z hz => hunt z (fun i hik hne hi => hz i (by omega) hne hi),
        hid_se, hid_uniq, hid_old,
        fun a id hid => by
          obtain ⟨h, i, hik, hne, hmem, rest⟩ := hid_info a id hid
          exact ⟨h, i, by omega, hne, hmem, rest⟩,
        fun i hik hne j hmem hnl => hid_cov i (by
          have : i.1 ≠ k := fun h => hne (h.trans hskip)
          have := i.2; omega) hne j hmem hnl⟩
    · let c := R.cells[k]'hk
      have hc_mem : c ∈ R.cells := List.getElem_mem hk
      have hord : c.ports.length ≤ 3 := hord_all ⟨k, hk⟩ hskip
      have hverts_sub := ordinary_cell_verts_sub_ports hS h4 hR hc_mem hord
      obtain ⟨hnd, _, _, hfc_lt, happ_c⟩ := hR.2.2.2.2.1 c hc_mem
      let fc : Fin R.map.F := ⟨c.face, hfc_lt⟩
      have hfc_unt : ∀ i : Fin R.cells.length, i.1 < k → i.1 ≠ skip →
          ∀ hi : R.cells[i].face < R.map.F, ¬ R.map.SameFace ⟨R.cells[i].face, hi⟩ fc := by
        intro i hik _ hi
        exact hR.2.2.2.2.2.2.1 i ⟨k, hk⟩ (fun h => by
          have : i.1 = k := congrArg (fun x : Fin R.cells.length => x.1) h; omega) hi hfc_lt
      have happ_M : M.AppearsAround (emb fc) c.ports := (hunt fc hfc_unt).2.2.2 c.ports happ_c
      let jlist : List (Fin J.m) := (List.finRange J.m).filter fun j =>
        decide (j.1 ∈ c.edges ∧ (J.edge j).1 ≠ (J.edge j).2)
      have hjlist_nodup : jlist.Nodup := (List.nodup_finRange J.m).filter _
      let es : List (ℕ × ℕ) := jlist.map J.edge
      have hes : ∀ e ∈ es, e.1 ∈ c.ports ∧ e.2 ∈ c.ports ∧ e.1 ≠ e.2 := by
        intro e he
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
        have hpred := of_decide_eq_true (List.mem_filter.mp hj).2
        obtain ⟨_, h1, h2⟩ := hR.2.2.2.2.2.2.2.1 c hc_mem j.1 hpred.1
        exact ⟨hverts_sub _ h1, hverts_sub _ h2, hpred.2⟩
      obtain ⟨M', emb', fl, hM', hχ', hnodes', hlab', ht0', ht2', hsv', hse', hunt',
        hfl_inj, hfl_new, hfl_lab, _⟩ := NodeMap.drawOrdinaryCell hM hχ hnd hord happ_M es hes
      have hfl_len : es.length = jlist.length := List.length_map _
      let edgeId' (w : Fin M'.F) : Option ℕ :=
        if h : ∃ idx : Fin es.length, M'.SameEdge (fl idx) w then
          some (jlist[h.choose.1]'(hfl_len ▸ h.choose.2)).1
        else if h2 : ∃ z : Fin M.F, M'.SameEdge (emb' z) w then
          edgeId h2.choose
        else none
      have hse_id' : ∀ a b, M'.SameEdge a b → edgeId' a = edgeId' b := by
        intro a b hab
        have hiff1 : (∃ idx : Fin es.length, M'.SameEdge (fl idx) a) ↔
            (∃ idx : Fin es.length, M'.SameEdge (fl idx) b) :=
          ⟨fun ⟨i, hi⟩ => ⟨i, hi.trans hab⟩, fun ⟨i, hi⟩ => ⟨i, hi.trans hab.symm⟩⟩
        have hiff2 : (∃ z : Fin M.F, M'.SameEdge (emb' z) a) ↔
            (∃ z : Fin M.F, M'.SameEdge (emb' z) b) :=
          ⟨fun ⟨z, hz⟩ => ⟨z, hz.trans hab⟩, fun ⟨z, hz⟩ => ⟨z, hz.trans hab.symm⟩⟩
        simp only [edgeId']
        by_cases h1 : ∃ idx : Fin es.length, M'.SameEdge (fl idx) a
        · have h1b : ∃ idx : Fin es.length, M'.SameEdge (fl idx) b := hiff1.mp h1
          simp only [h1, h1b, ↓reduceDIte]
          have heq_idx : h1.choose = h1b.choose := by
            by_contra hne
            exact hfl_inj _ _ hne ((h1.choose_spec.trans hab).trans h1b.choose_spec.symm)
          rw [heq_idx]
        · have h1b : ¬ ∃ idx : Fin es.length, M'.SameEdge (fl idx) b := mt hiff1.mpr h1
          simp only [h1, h1b, ↓reduceDIte]
          by_cases h2 : ∃ z : Fin M.F, M'.SameEdge (emb' z) a
          · have h2b : ∃ z : Fin M.F, M'.SameEdge (emb' z) b := hiff2.mp h2
            simp only [h2, h2b, ↓reduceDIte]
            exact hid_se _ _ ((hse' _ _).mp ((h2.choose_spec.trans hab).trans h2b.choose_spec.symm))
          · have h2b : ¬ ∃ z : Fin M.F, M'.SameEdge (emb' z) b := mt hiff2.mpr h2
            simp only [h2, h2b, ↓reduceDIte]
      have hfl_id : ∀ idx : Fin es.length,
          edgeId' (fl idx) = some (jlist[idx.1]'(hfl_len ▸ idx.2)).1 := by
        intro idx
        have hex : ∃ i : Fin es.length, M'.SameEdge (fl i) (fl idx) := ⟨idx, M'.sameEdge_refl _⟩
        simp only [edgeId', hex, ↓reduceDIte]
        have heq : hex.choose = idx := by
          by_contra hne; exact hfl_inj _ _ hne hex.choose_spec
        rw [heq]
      have hemb'_id : ∀ z : Fin M.F, edgeId' (emb' z) = edgeId z := by
        intro z
        have hnot1 : ¬ ∃ idx : Fin es.length, M'.SameEdge (fl idx) (emb' z) :=
          fun ⟨idx, h⟩ => hfl_new idx z h
        have h2 : ∃ w : Fin M.F, M'.SameEdge (emb' w) (emb' z) := ⟨z, M'.sameEdge_refl _⟩
        simp only [edgeId', hnot1, h2, ↓reduceDIte]
        exact hid_se _ _ ((hse' _ _).mp h2.choose_spec)
      refine ⟨M', emb.trans emb', edgeId', hM', hχ',
        fun v => (hnodes' v).trans (hnodes v),
        fun z => (hlab' (emb z)).trans (hlab z),
        fun z => by show M'.t0 (emb' (emb z)) = emb' (emb (R.map.t0 z)); rw [ht0', ht0],
        fun z => by show M'.t2 (emb' (emb z)) = emb' (emb (R.map.t2 z)); rw [ht2', ht2],
        fun a b => (hsv' (emb a) (emb b)).trans (hsv a b),
        fun a b => (hse' (emb a) (emb b)).trans (hse a b),
        ?_, hse_id', ?_, fun z => by rw [show (emb.trans emb') z = emb' (emb z) from rfl, hemb'_id, hid_old],
        ?_, ?_⟩
      · intro z hz
        have hz_prev : ∀ i : Fin R.cells.length, i.1 < k → i.1 ≠ skip →
            ∀ hi : R.cells[i].face < R.map.F, ¬ R.map.SameFace ⟨R.cells[i].face, hi⟩ z :=
          fun i hik hne hi => hz i (by omega) hne hi
        have hz_nfc : ¬ R.map.SameFace fc z := hz ⟨k, hk⟩ (Nat.lt_succ_self k) hskip hfc_lt
        have h1 := hunt z hz_prev
        have hz_nM : ¬ M.SameFace (emb fc) (emb z) := fun h => hz_nfc (((hunt fc hfc_unt).2.2.1 z).mp h)
        have h2 := hunt' (emb z) hz_nM
        refine ⟨by show M'.faceStep (emb' (emb z)) = emb' (emb (R.map.faceStep z)); rw [h2.1, h1.1],
          h2.2.1.trans h1.2.1,
          fun w => (h2.2.2.1 (emb w)).trans (h1.2.2.1 w),
          fun ω hω => h2.2.2.2 ω (h1.2.2.2 ω hω)⟩
      · intro a b id ha hb
        simp only [edgeId'] at ha hb
        by_cases ha1 : ∃ idx : Fin es.length, M'.SameEdge (fl idx) a <;>
        by_cases hb1 : ∃ idx : Fin es.length, M'.SameEdge (fl idx) b
        · simp only [ha1, ↓reduceDIte, Option.some.injEq] at ha
          simp only [hb1, ↓reduceDIte, Option.some.injEq] at hb
          have hjeq : jlist[ha1.choose.1]'(hfl_len ▸ ha1.choose.2) =
              jlist[hb1.choose.1]'(hfl_len ▸ hb1.choose.2) := Fin.ext (ha.trans hb.symm)
          have hidx_eq : ha1.choose = hb1.choose :=
            Fin.ext ((List.Nodup.getElem_inj_iff hjlist_nodup).mp hjeq)
          exact ha1.choose_spec.symm.trans (hidx_eq ▸ hb1.choose_spec)
        · simp only [ha1, ↓reduceDIte, Option.some.injEq] at ha
          simp only [hb1, ↓reduceDIte] at hb
          split_ifs at hb with hb2
          · exfalso
            obtain ⟨_, i, hik, _, hmem_i, _⟩ := hid_info hb2.choose id hb
            have hj_mem : jlist[ha1.choose.1]'(hfl_len ▸ ha1.choose.2) ∈ jlist := List.getElem_mem _
            have hmem_k : id ∈ c.edges := by
              rw [← ha]
              exact (of_decide_eq_true (List.mem_filter.mp hj_mem).2).1
            obtain ⟨_, _, huniq⟩ := hR.2.2.2.2.2.2.2.2.1 id (ha ▸ (jlist[ha1.choose.1]'(hfl_len ▸ ha1.choose.2)).2)
            have hi_eq := (huniq i hmem_i).trans (huniq ⟨k, hk⟩ hmem_k).symm
            have : i.1 = k := congrArg Fin.val hi_eq
            omega
        · simp only [ha1, ↓reduceDIte] at ha
          simp only [hb1, ↓reduceDIte, Option.some.injEq] at hb
          split_ifs at ha with ha2
          · exfalso
            obtain ⟨_, i, hik, _, hmem_i, _⟩ := hid_info ha2.choose id ha
            have hj_mem : jlist[hb1.choose.1]'(hfl_len ▸ hb1.choose.2) ∈ jlist := List.getElem_mem _
            have hmem_k : id ∈ c.edges := by
              rw [← hb]
              exact (of_decide_eq_true (List.mem_filter.mp hj_mem).2).1
            obtain ⟨_, _, huniq⟩ := hR.2.2.2.2.2.2.2.2.1 id (hb ▸ (jlist[hb1.choose.1]'(hfl_len ▸ hb1.choose.2)).2)
            have hi_eq := (huniq i hmem_i).trans (huniq ⟨k, hk⟩ hmem_k).symm
            have : i.1 = k := congrArg Fin.val hi_eq
            omega
        · simp only [ha1, hb1, ↓reduceDIte] at ha hb
          split_ifs at ha hb with ha2 hb2
          exact ha2.choose_spec.symm.trans (((hse' _ _).mpr (hid_uniq _ _ id ha hb)).trans hb2.choose_spec)
      · intro a id ha
        simp only [edgeId'] at ha
        by_cases ha1 : ∃ idx : Fin es.length, M'.SameEdge (fl idx) a
        · simp only [ha1, ↓reduceDIte, Option.some.injEq] at ha
          let j : Fin J.m := jlist[ha1.choose.1]'(hfl_len ▸ ha1.choose.2)
          have hj_mem : j ∈ jlist := List.getElem_mem (hfl_len ▸ ha1.choose.2)
          have hj_pred := of_decide_eq_true (List.mem_filter.mp hj_mem).2
          obtain ⟨hl1, hl2⟩ := hfl_lab ha1.choose
          have hes_eq : es[ha1.choose.1]'ha1.choose.2 = J.edge j := by
            simp only [es, j, List.getElem_map]
          simp only [Fin.getElem_fin] at hl1 hl2
          rw [hes_eq] at hl1 hl2
          refine ⟨ha ▸ j.2, ⟨k, hk⟩, Nat.lt_succ_self k, hskip, ha ▸ hj_pred.1, ?_⟩
          rcases (M'.toMap.sameEdge_iff hM'.1).mp ha1.choose_spec with h | h | h | h
          · exact ⟨(J.edge j).1, (J.edge j).2, h ▸ hl1, h ▸ hl2, hj_pred.2,
              by subst ha; exact Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨(J.edge j).2, (J.edge j).1, h ▸ hl2, by rw [h, hM'.1.t0_t0]; exact hl1, hj_pred.2.symm,
              by subst ha; exact Or.inr ⟨rfl, rfl⟩⟩
          · exact ⟨(J.edge j).1, (J.edge j).2, by rw [h, (hM'.2.1 _).2]; exact hl1,
              by rw [h, hM'.1.t0_t2, (hM'.2.1 _).2]; exact hl2, hj_pred.2,
              by subst ha; exact Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨(J.edge j).2, (J.edge j).1, by rw [h, hM'.1.t0_t2, (hM'.2.1 _).2]; exact hl2,
              by rw [h, hM'.1.t0_t0, (hM'.2.1 _).2]; exact hl1, hj_pred.2.symm,
              by subst ha; exact Or.inr ⟨rfl, rfl⟩⟩
        · simp only [ha1, ↓reduceDIte] at ha
          split_ifs at ha with ha2
          obtain ⟨hjm, i, hik, hne, hmem, u, v, hu, hv, huv, hJ⟩ := hid_info ha2.choose id ha
          refine ⟨hjm, i, by omega, hne, hmem, ?_⟩
          have hl1 : M'.lab (emb' ha2.choose) = some u := (hlab' _).trans hu
          have hl2 : M'.lab (M'.t0 (emb' ha2.choose)) = some v := by rw [ht0']; exact (hlab' _).trans hv
          rcases (M'.toMap.sameEdge_iff hM'.1).mp ha2.choose_spec with h | h | h | h
          · exact ⟨u, v, h ▸ hl1, h ▸ hl2, huv, hJ⟩
          · exact ⟨v, u, h ▸ hl2, by rw [h, hM'.1.t0_t0]; exact hl1, huv.symm, hJ.symm⟩
          · exact ⟨u, v, by rw [h, (hM'.2.1 _).2]; exact hl1,
              by rw [h, hM'.1.t0_t2, (hM'.2.1 _).2]; exact hl2, huv, hJ⟩
          · exact ⟨v, u, by rw [h, hM'.1.t0_t2, (hM'.2.1 _).2]; exact hl2,
              by rw [h, hM'.1.t0_t0, (hM'.2.1 _).2]; exact hl1, huv.symm, hJ.symm⟩
      · intro i hik hne j hmem hnl
        by_cases hik' : i.1 < k
        · obtain ⟨a, ha⟩ := hid_cov i hik' hne j hmem hnl
          exact ⟨emb' a, by rw [hemb'_id]; exact ha⟩
        · have hi_eq : i = ⟨k, hk⟩ := Fin.ext (show i.1 = k by omega)
          subst hi_eq
          have hj_in : j ∈ jlist := List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true ⟨hmem, hnl⟩⟩
          obtain ⟨idx, hidx, hj_eq⟩ := List.mem_iff_getElem.mp hj_in
          have hidx_es : idx < es.length := by rw [hfl_len]; exact hidx
          refine ⟨fl ⟨idx, hidx_es⟩, ?_⟩
          rw [hfl_id ⟨idx, hidx_es⟩, hj_eq]

/-! ## Extracting a clean `faceStep`-indexed cycle from `addRimCycle` -/

private lemma addRimCycle_clean_face {M : NodeMap} (hM : M.IsValid) {f' : Fin M.F} {ω : List ℕ}
    (h4 : 4 ≤ ω.length) (hnd : ω.Nodup) (hfl : M.faceLength f' = ω.length)
    (happ : M.AppearsAround f' ω) :
    ∃ r : Fin M.F,
      M.SameFace f' r ∧
      M.faceLength r = ω.length ∧
      (∀ i : Fin ω.length, M.lab (M.faceStep^[i.1] r) = some ω[i]) ∧
      (∀ i : Fin ω.length,
        M.lab (M.t0 (M.faceStep^[i.1] r)) = some (ω[(i.1 + 1) % ω.length]'(Nat.mod_lt _ (by omega)))) ∧
      (∀ i j : Fin ω.length, i ≠ j → ¬ M.SameVertex (M.faceStep^[i.1] r) (M.faceStep^[j.1] r)) ∧
      (∀ i j : Fin ω.length, i ≠ j → ¬ M.SameEdge (M.faceStep^[i.1] r) (M.faceStep^[j.1] r)) ∧
      M.IsCycle (List.ofFn fun i : Fin ω.length => M.faceStep^[i.1] r) := by
  obtain ⟨r, hfr, pos, hsm, hlt, hlab⟩ := happ
  have hfl_r : M.faceLength r = ω.length := by
    have := hM.1.faceLength_eq_of_sameFace hfr; omega
  have hpos_eq : ∀ i : Fin ω.length, pos i = i.1 := by
    have hge : ∀ k (hk : k < ω.length), k ≤ pos ⟨k, hk⟩ := by
      intro k; induction k with
      | zero => intro _; omega
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hsm (a := ⟨k, by omega⟩) (b := ⟨k + 1, hk⟩) (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
        omega
    have hle : ∀ d (hd : d < ω.length), pos ⟨ω.length - 1 - d, by omega⟩ ≤ ω.length - 1 - d := by
      intro d; induction d with
      | zero =>
        intro _
        have hlt0 := hlt ⟨ω.length - 1, by omega⟩
        rw [hfl_r] at hlt0
        change pos ⟨ω.length - 1 - 0, _⟩ ≤ ω.length - 1 - 0
        have hsub0 : ω.length - 1 - 0 = ω.length - 1 := Nat.sub_zero _
        simpa only [hsub0] using Nat.le_sub_one_of_lt hlt0
      | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        have h2 := hsm (show (⟨ω.length - 1 - (d + 1), by omega⟩ : Fin ω.length) <
          ⟨ω.length - 1 - d, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
        omega
    intro i
    have hi := i.2
    have h1 := hge i.1 hi
    have h2 := hle (ω.length - 1 - i.1) (by omega)
    have hidx : (⟨ω.length - 1 - (ω.length - 1 - i.1), by omega⟩ : Fin ω.length) = i :=
      Fin.ext (show ω.length - 1 - (ω.length - 1 - i.1) = i.1 by omega)
    have hsub : ω.length - 1 - (ω.length - 1 - i.1) = i.1 := by omega
    have h2' : pos i ≤ i.1 := by
      have := h2; rw [hidx, hsub] at this; exact this
    have h1' : i.1 ≤ pos i := h1
    omega
  have hlab' : ∀ i : Fin ω.length, M.lab (M.faceStep^[i.1] r) = some ω[i] := fun i => by
    have := hlab i; rwa [hpos_eq i] at this
  have hstep_mod : ∀ i : Fin ω.length,
      M.faceStep (M.faceStep^[i.1] r) = M.faceStep^[(i.1 + 1) % ω.length] r := by
    intro i
    have hi_lt := i.2
    rw [← Function.iterate_succ_apply' M.faceStep]
    by_cases hlast : i.1 + 1 < ω.length
    · rw [Nat.mod_eq_of_lt hlast]
    · have hi : i.1 + 1 = ω.length := by omega
      have hmod0 : (i.1 + 1) % ω.length = 0 := by rw [hi, Nat.mod_self]
      rw [hmod0, show i.1.succ = M.faceLength r by rw [hfl_r]; omega,
        M.toMap.faceStep_iterate_faceLength r]; rfl
  have ht0_lab : ∀ i : Fin ω.length,
      M.lab (M.t0 (M.faceStep^[i.1] r)) = some (ω[(i.1 + 1) % ω.length]'(Nat.mod_lt _ (by omega))) := by
    intro i
    rw [← (hM.2.1 (M.t0 (M.faceStep^[i.1] r))).1]
    change M.lab (M.faceStep (M.faceStep^[i.1] r)) = _
    rw [hstep_mod i]
    exact hlab' ⟨(i.1 + 1) % ω.length, Nat.mod_lt _ (by omega)⟩
  have hv_dist : ∀ i j : Fin ω.length, i ≠ j →
      ¬ M.SameVertex (M.faceStep^[i.1] r) (M.faceStep^[j.1] r) := by
    intro i j hij hsv
    have h1 := hM.lab_eq_of_sameVertex hsv
    rw [hlab' i, hlab' j] at h1
    exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (Option.some.inj h1)))
  have he_dist : ∀ i j : Fin ω.length, i ≠ j →
      ¬ M.SameEdge (M.faceStep^[i.1] r) (M.faceStep^[j.1] r) := by
    intro i j hij hse
    have hlti := i.2
    rcases (M.toMap.sameEdge_iff hM.1).mp hse with h | h | h | h
    · exact hv_dist i j hij (h ▸ M.sameVertex_refl _)
    · have hsv1 : M.SameVertex (M.faceStep^[j.1] r) (M.faceStep^[(i.1 + 1) % ω.length] r) := by
        rw [← hstep_mod i, h]; exact M.sameVertex_t1 _
      have hsv2 : M.SameVertex (M.faceStep^[(j.1 + 1) % ω.length] r) (M.faceStep^[i.1] r) := by
        rw [← hstep_mod j]
        have ht0 : M.t0 (M.faceStep^[j.1] r) = M.faceStep^[i.1] r := by rw [h, hM.1.t0_t0]
        exact (M.sameVertex_t1 _).symm.trans (ht0 ▸ M.sameVertex_refl _)
      have hj1 : j = ⟨(i.1 + 1) % ω.length, Nat.mod_lt _ (by omega)⟩ := by
        by_contra hne; exact hv_dist _ _ hne hsv1
      have hi1 : i = ⟨(j.1 + 1) % ω.length, Nat.mod_lt _ (by omega)⟩ := by
        by_contra hne; exact hv_dist _ _ hne hsv2.symm
      have hival : i.1 = (j.1 + 1) % ω.length := congrArg Fin.val hi1
      have hjval : j.1 = (i.1 + 1) % ω.length := congrArg Fin.val hj1
      have h2eq : i.1 = (i.1 + 2) % ω.length := calc
        i.1 = (j.1 + 1) % ω.length := hival
        _ = ((i.1 + 1) % ω.length + 1) % ω.length := by rw [hjval]
        _ = (i.1 + 1 + 1) % ω.length := Nat.mod_add_mod _ _ _
        _ = (i.1 + 2) % ω.length := rfl
      by_cases h2 : i.1 + 2 < ω.length
      · rw [Nat.mod_eq_of_lt h2] at h2eq; omega
      · have hmod : (i.1 + 2) % ω.length = i.1 + 2 - ω.length := calc
          (i.1 + 2) % ω.length = ((i.1 + 2 - ω.length) + ω.length) % ω.length := by congr 1; omega
          _ = (i.1 + 2 - ω.length) % ω.length := Nat.add_mod_right _ _
          _ = i.1 + 2 - ω.length := Nat.mod_eq_of_lt (by omega)
        omega
    · exact hv_dist i j hij (h ▸ M.sameVertex_t2 _)
    · have hsv1 : M.SameVertex (M.faceStep^[j.1] r) (M.faceStep^[(i.1 + 1) % ω.length] r) := by
        rw [← hstep_mod i, h, hM.1.t0_t2]
        exact (M.sameVertex_t2 _).symm.trans (M.sameVertex_t1 _)
      have hsv2 : M.SameVertex (M.faceStep^[(j.1 + 1) % ω.length] r) (M.faceStep^[i.1] r) := by
        rw [← hstep_mod j]
        have ht0 : M.t0 (M.faceStep^[j.1] r) = M.t2 (M.faceStep^[i.1] r) := by
          rw [h, hM.1.t0_t0]
        exact (M.sameVertex_t1 _).symm.trans (ht0 ▸ (M.sameVertex_t2 _).symm)
      have hj1 : j = ⟨(i.1 + 1) % ω.length, Nat.mod_lt _ (by omega)⟩ := by
        by_contra hne; exact hv_dist _ _ hne hsv1
      have hi1 : i = ⟨(j.1 + 1) % ω.length, Nat.mod_lt _ (by omega)⟩ := by
        by_contra hne; exact hv_dist _ _ hne hsv2.symm
      have hival : i.1 = (j.1 + 1) % ω.length := congrArg Fin.val hi1
      have hjval : j.1 = (i.1 + 1) % ω.length := congrArg Fin.val hj1
      have h2eq : i.1 = (i.1 + 2) % ω.length := calc
        i.1 = (j.1 + 1) % ω.length := hival
        _ = ((i.1 + 1) % ω.length + 1) % ω.length := by rw [hjval]
        _ = (i.1 + 1 + 1) % ω.length := Nat.mod_add_mod _ _ _
        _ = (i.1 + 2) % ω.length := rfl
      by_cases h2 : i.1 + 2 < ω.length
      · rw [Nat.mod_eq_of_lt h2] at h2eq; omega
      · have hmod : (i.1 + 2) % ω.length = i.1 + 2 - ω.length := calc
          (i.1 + 2) % ω.length = ((i.1 + 2 - ω.length) + ω.length) % ω.length := by congr 1; omega
          _ = (i.1 + 2 - ω.length) % ω.length := Nat.add_mod_right _ _
          _ = i.1 + 2 - ω.length := Nat.mod_eq_of_lt (by omega)
        omega
  refine ⟨r, hfr, hfl_r, hlab', ht0_lab, hv_dist, he_dist, ?_⟩
  refine ⟨by simp; omega, ?_, ?_, ?_⟩
  · intro i j hij
    have hi : i.1 < ω.length := by simpa using i.2
    have hj : j.1 < ω.length := by simpa using j.2
    simp only [Fin.getElem_fin, List.getElem_ofFn]
    exact hv_dist ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (congrArg (fun x : Fin ω.length => x.1) h)))
  · intro i j hij
    have hi : i.1 < ω.length := by simpa using i.2
    have hj : j.1 < ω.length := by simpa using j.2
    simp only [Fin.getElem_fin, List.getElem_ofFn]
    exact he_dist ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (congrArg (fun x : Fin ω.length => x.1) h)))
  · intro i
    have hi : i.1 < ω.length := by simpa using i.2
    simp only [Fin.getElem_fin, List.length_ofFn, List.getElem_ofFn]
    rw [← hstep_mod ⟨i.1, hi⟩]
    exact M.sameVertex_t1 _

/-! ## Non-planarity of `F_0` forces the center cell to be a vortex (`≥ 4` terminals) -/

private lemma center_has_four_ports {J : Graph} {Ω : List ℕ}
    (hS : (Society.mk J Ω).IsValid) (hΩ4 : 4 ≤ Ω.length)
    (hnp : ¬ (rimAugGraph J Ω).EmbedsIn 2 True) (h4 : FourNeighbourOff J Ω)
    {R : Rendition} (hR : R.IsRendition ⟨J, Ω⟩) (hcyl : R.IsCylindrical) :
    4 ≤ (R.cells[R.center]'hcyl.1).ports.length := by
  by_contra hlt
  push Not at hlt
  have hord_all : ∀ i : Fin R.cells.length, i.1 ≠ R.cells.length → R.cells[i].ports.length ≤ 3 := by
    intro i _
    by_cases hci : i.1 = R.center
    · have : R.cells[i] = R.cells[R.center]'hcyl.1 := by simp [Fin.getElem_fin, hci]
      rw [this]; omega
    · exact hcyl.2 i hci
  obtain ⟨M₁, emb₁, edgeId₁, hM₁, hχ₁, hnodes₁, hlab₁, ht0₁, _, hsv₁, hse₁, hunt₁,
    _, _, _, hid₁_info, hid₁_cov⟩ :=
    draw_ordinary_cells hS h4 hR R.cells.length hord_all
  obtain ⟨ho_lt, ho_app⟩ := hR.2.2.2.1
  let fo : Fin R.map.F := ⟨R.outer, ho_lt⟩
  have hfo_unt : ∀ i : Fin R.cells.length, i.1 ≠ R.cells.length →
      ∀ hi : R.cells[i].face < R.map.F, ¬ R.map.SameFace ⟨R.cells[i].face, hi⟩ fo := by
    intro i _ hi
    exact hR.2.2.2.2.2.1 R.cells[i] (List.getElem_mem i.2) hi ho_lt
  have happ₁ : M₁.AppearsAround (emb₁ fo) Ω := (hunt₁ fo hfo_unt).2.2.2 Ω ho_app
  obtain ⟨M₂, emb₂, f_Ω, hM₂, hχ₂, hnodes₂, hlab₂, ht0₂, _, _, _, _, hfl_Ω, happ_Ω, _, _, _⟩ :=
    NodeMap.addRimCycle hM₁ hΩ4 hS.2.1 happ₁
  obtain ⟨r, _, hfl_r, hr_lab, hr_t0_lab, hr_vdist, _, _⟩ :=
    addRimCycle_clean_face hM₂ hΩ4 hS.2.1 hfl_Ω happ_Ω
  obtain ⟨M₃, emb₃, hub, spoke, hM₃, hχ₃, hnodes₃, hlab₃, ht0₃, _, _, _, _,
    hhub_none, hhub_fresh, hspoke_v, _, _, _, _, _⟩ :=
    NodeMap.addStarInFace hM₂ (by omega : 2 ≤ Ω.length) hfl_r hr_vdist
  have hhub_notNode : ¬ M₃.IsNode J.n := by
    intro h
    have hRnode : R.map.IsNode J.n := (hnodes₁ J.n).mp ((hnodes₂ J.n).mp ((hnodes₃ J.n).mp h))
    have hlt_n : J.n < J.n := hR.2.2.1 J.n hRnode
    omega
  let M₄ := M₃.labelVertex hub J.n
  have hM₄ : M₄.IsValid := M₃.labelVertex_isValid hM₃ hhub_none hhub_notNode
  have hχ₄ : M₄.eulerChar = 2 := by change M₃.eulerChar = 2; rw [hχ₃, hχ₂, hχ₁]
  apply hnp
  refine embedsIn_sphere_of_adj_nodeMap (rimAugGraph_isValid hS) hM₄ hχ₄ ?_
  have hlift : ∀ z : Fin M₃.F, ∀ u v, M₄.lab z = some u → M₄.lab (M₄.t0 z) = some v →
      ∃ w : Fin M₄.F, M₄.lab w = some u ∧ M₄.lab (M₄.t0 w) = some v := fun z _ _ h1 h2 => ⟨z, h1, h2⟩
  intro u v huv
  rw [rimAugGraph_adj_iff] at huv
  rcases huv with hJ | ⟨hne, idx, hidx⟩ | ⟨hne, ⟨rfl, hv⟩ | ⟨rfl, hu⟩⟩
  · obtain ⟨hne, e, he, hJoins⟩ := hJ
    obtain ⟨j, hj, he_eq⟩ := List.mem_iff_getElem.mp he
    obtain ⟨ic, hic_mem, _⟩ := hR.2.2.2.2.2.2.2.2.1 j hj
    have hJoins' : Joins (J.edge ⟨j, hj⟩) u v := by
      change Joins (J.edges[j]'hj) u v; rw [he_eq]; exact hJoins
    have hnl : (J.edge ⟨j, hj⟩).1 ≠ (J.edge ⟨j, hj⟩).2 := by
      rcases hJoins' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne
      · exact hne.symm
    obtain ⟨a, ha⟩ := hid₁_cov ic (by have := ic.2; omega) ⟨j, hj⟩ hic_mem hnl
    obtain ⟨_, _, _, _, u', v', hu', hv', _, hJ'⟩ := hid₁_info a j ha
    have hl1 : M₄.lab (emb₃ (emb₂ a)) = some u' := by
      rw [NodeMap.labelVertex_lab_of_not_sameVertex (hhub_fresh _), hlab₃, hlab₂]; exact hu'
    have hl2 : M₄.lab (M₄.t0 (emb₃ (emb₂ a))) = some v' := by
      change M₄.lab (M₃.t0 (emb₃ (emb₂ a))) = some v'
      rw [ht0₃, ht0₂, NodeMap.labelVertex_lab_of_not_sameVertex (hhub_fresh _), hlab₃, hlab₂]; exact hv'
    rcases hJoins' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hJ' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact hlift _ _ _ (h3 ▸ hl1) (h4 ▸ hl2)
    · exact hlift (M₃.t0 (emb₃ (emb₂ a))) _ _ (h3 ▸ hl2)
        (by change M₄.lab (M₃.t0 (M₃.t0 _)) = _; rw [hM₃.1.t0_t0]; exact h4 ▸ hl1)
    · exact hlift (M₃.t0 (emb₃ (emb₂ a))) _ _ (h4 ▸ hl2)
        (by change M₄.lab (M₃.t0 (M₃.t0 _)) = _; rw [hM₃.1.t0_t0]; exact h3 ▸ hl1)
    · exact hlift _ _ _ (h4 ▸ hl1) (h3 ▸ hl2)
  · have hl1 : M₄.lab (emb₃ (M₂.faceStep^[idx.1] r)) = some Ω[idx] := by
      rw [NodeMap.labelVertex_lab_of_not_sameVertex (hhub_fresh _), hlab₃]; exact hr_lab idx
    have hl2 : M₄.lab (M₄.t0 (emb₃ (M₂.faceStep^[idx.1] r))) =
        some (Ω[(idx.1 + 1) % Ω.length]'(Nat.mod_lt _ (by omega))) := by
      change M₄.lab (M₃.t0 (emb₃ (M₂.faceStep^[idx.1] r))) = _
      rw [ht0₃, NodeMap.labelVertex_lab_of_not_sameVertex (hhub_fresh _), hlab₃]; exact hr_t0_lab idx
    rcases hidx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hlift _ _ _ hl1 hl2
    · exact hlift (M₃.t0 (emb₃ (M₂.faceStep^[idx.1] r))) _ _ hl2
        (by change M₄.lab (M₃.t0 (M₃.t0 _)) = _; rw [hM₃.1.t0_t0]; exact hl1)
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    have hl1 : M₄.lab (spoke ⟨i, hi⟩) = some J.n :=
      NodeMap.labelVertex_lab_of_sameVertex (hspoke_v ⟨i, hi⟩).1.symm
    have hl2 : M₄.lab (M₄.t0 (spoke ⟨i, hi⟩)) = some (Ω[i]'hi) := by
      have hnsv : ¬ M₃.SameVertex hub (M₃.t0 (spoke ⟨i, hi⟩)) := fun h =>
        hhub_fresh _ (h.trans (hspoke_v ⟨i, hi⟩).2)
      change M₄.lab (M₃.t0 (spoke ⟨i, hi⟩)) = some (Ω[i]'hi)
      rw [NodeMap.labelVertex_lab_of_not_sameVertex hnsv,
        hM₃.lab_eq_of_sameVertex (hspoke_v ⟨i, hi⟩).2, hlab₃]
      exact hr_lab ⟨i, hi⟩
    exact hlift _ _ _ hl1 hl2
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    have hl1 : M₄.lab (spoke ⟨i, hi⟩) = some J.n :=
      NodeMap.labelVertex_lab_of_sameVertex (hspoke_v ⟨i, hi⟩).1.symm
    have hl2 : M₄.lab (M₄.t0 (spoke ⟨i, hi⟩)) = some (Ω[i]'hi) := by
      have hnsv : ¬ M₃.SameVertex hub (M₃.t0 (spoke ⟨i, hi⟩)) := fun h =>
        hhub_fresh _ (h.trans (hspoke_v ⟨i, hi⟩).2)
      change M₄.lab (M₃.t0 (spoke ⟨i, hi⟩)) = some (Ω[i]'hi)
      rw [NodeMap.labelVertex_lab_of_not_sameVertex hnsv,
        hM₃.lab_eq_of_sameVertex (hspoke_v ⟨i, hi⟩).2, hlab₃]
      exact hr_lab ⟨i, hi⟩
    exact hlift (M₃.t0 (spoke ⟨i, hi⟩)) _ _ hl2
      (by change M₄.lab (M₃.t0 (M₃.t0 _)) = _; rw [hM₃.1.t0_t0]; exact hl1)

/-! ## Helper: extracting a minimal off-`C` simple subwalk between two distinct `C`-vertices -/

private lemma exists_minimal_chord_path {G : Graph} {C : List ℕ} {a b : ℕ}
    (ha : a ∈ C) (hb : b ∈ C) (hab : a ≠ b) (hreach : G.adj.Reachable a b) :
    ∃ (u v : ℕ) (p : G.adj.Walk u v),
      u ∈ C ∧ v ∈ C ∧ u ≠ v ∧ p.IsPath ∧ 1 ≤ p.length ∧
      ∀ x ∈ p.support.tail.dropLast, x ∉ C := by
  classical
  obtain ⟨w0⟩ := hreach
  let P (k : ℕ) : Prop :=
    ∃ (u v : ℕ) (p : G.adj.Walk u v), u ∈ C ∧ v ∈ C ∧ u ≠ v ∧ p.IsPath ∧ p.length = k
  have hP_ex : ∃ k, P k := ⟨w0.toPath.1.length, a, b, w0.toPath.1, ha, hb, hab, w0.toPath.2, rfl⟩
  let kmin := Nat.find hP_ex
  obtain ⟨u, v, p, hu, hv, huv, hp, hlen⟩ := Nat.find_spec hP_ex
  have hlen1 : 1 ≤ p.length := by
    cases p with
    | nil => exact absurd rfl huv
    | cons _ _ => simp
  refine ⟨u, v, p, hu, hv, huv, hp, hlen1, ?_⟩
  intro x hx hxC
  have hne_supp : p.support ≠ [] := SimpleGraph.Walk.support_ne_nil p
  have hx_mem : x ∈ p.support := by
    cases hs : p.support with
    | nil => exact (hne_supp hs).elim
    | cons h t =>
      rw [hs, List.tail_cons] at hx
      exact List.mem_cons_of_mem h (List.dropLast_subset t hx)
  have hxu : x ≠ u := by
    intro h
    have hnd := hp.support_nodup
    cases hs : p.support with
    | nil => exact (hne_supp hs).elim
    | cons hd t =>
      have hhd : hd = u := by
        have h0 : p.support[0]'(by rw [hs]; simp) = u := by simp
        simp [hs] at h0; exact h0
      rw [hs, hhd, List.nodup_cons] at hnd
      rw [hs, List.tail_cons] at hx
      exact hnd.1 (h ▸ List.dropLast_subset t hx)
  have hxv : x ≠ v := by
    intro h
    have hnd := hp.support_nodup
    cases hs : p.support with
    | nil => exact (hne_supp hs).elim
    | cons hd t =>
      rw [hs, List.tail_cons] at hx
      have ht_ne : t ≠ [] := by intro ht0; rw [ht0] at hx; simp at hx
      have hlast : t.getLast ht_ne = v := by
        have hgl := SimpleGraph.Walk.getLast_support p
        have h1 : (hd :: t).getLast (List.cons_ne_nil hd t) = p.support.getLast hne_supp :=
          List.getLast_congr (List.cons_ne_nil hd t) hne_supp hs.symm
        rw [List.getLast_cons ht_ne] at h1
        exact h1.trans hgl
      have hsplit : t = t.dropLast ++ [v] := by rw [← hlast]; exact (List.dropLast_append_getLast ht_ne).symm
      rw [hs, List.nodup_cons] at hnd
      have hnd_t := List.nodup_append.mp (hsplit ▸ hnd.2)
      exact hnd_t.2.2 x hx v (by simp) h
  let p1 := p.takeUntil x hx_mem
  have hp1_path : p1.IsPath := hp.takeUntil hx_mem
  have hp1_lt : p1.length < kmin := by
    have hsum := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec p hx_mem)
    rw [SimpleGraph.Walk.length_append, hlen] at hsum
    have hdrop_pos : 0 < (p.dropUntil x hx_mem).length := by
      cases hq : p.dropUntil x hx_mem with
      | nil => exact absurd rfl hxv
      | cons _ _ => simp
    dsimp only [p1, kmin] at hsum ⊢
    omega
  exact Nat.find_min hP_ex hp1_lt ⟨u, x, p1, hu, hxC, hxu.symm, hp1_path, rfl⟩

/-! ## Part 1 of Lemma 9.2: Existence of a permitted pair in `F_0` -/

private structure RimBase (J : Graph) (Ω : List ℕ) (R : Rendition) (hcyl : R.IsCylindrical) where
  M₀ : NodeMap
  hM₀ : M₀.IsValid
  hχ₀ : M₀.eulerChar = 2
  f_vort : Fin M₀.F
  hub : Fin M₀.F
  edgeId₀ : Fin M₀.F → Option ℕ
  C_Ω : List (Fin M₀.F)
  happ_fv₀ : M₀.AppearsAround f_vort (R.cells[R.center]'hcyl.1).ports
  hlab_hub : M₀.lab hub = some J.n
  hnodes : ∀ v, M₀.IsNode v ↔ v = J.n ∨ R.map.IsNode v
  hid_se : ∀ a b, M₀.SameEdge a b → edgeId₀ a = edgeId₀ b
  hid_uniq : ∀ a b id, edgeId₀ a = some id → edgeId₀ b = some id → M₀.SameEdge a b
  hid_info : ∀ a id, edgeId₀ a = some id →
    ∃ (hid_lt : id < J.m + Ω.length),
      (id < J.m → id ∉ (R.cells[R.center]'hcyl.1).edges) ∧
      ∃ u v, u < J.n ∧ v < J.n ∧ u ≠ v ∧
        M₀.lab a = some u ∧ M₀.lab (M₀.t0 a) = some v ∧
        Joins ((rimAugGraph J Ω).edge ⟨id, by rw [rimAugGraph_m]; omega⟩) u v
  hord_cov : ∀ i : Fin R.cells.length, i.1 ≠ R.center → ∀ j : Fin J.m,
    j.1 ∈ R.cells[i].edges → (J.edge j).1 ≠ (J.edge j).2 → ∃ a : Fin M₀.F, edgeId₀ a = some j.1
  hrim_cov : ∀ idx : Fin Ω.length, ∃ a s : Fin M₀.F,
    M₀.SameVertex s hub ∧ M₀.SameFace s a ∧
    M₀.lab a = some Ω[idx] ∧
    M₀.lab (M₀.t0 a) = some (Ω[(idx.1 + 1) % Ω.length]'(Nat.mod_lt _ (Fin.pos idx)))
  hspoke_cov : ∀ idx : Fin Ω.length, ∃ a : Fin M₀.F,
    M₀.SameVertex a hub ∧ M₀.lab a = some J.n ∧ M₀.lab (M₀.t0 a) = some Ω[idx]
  hCΩ_cand : M₀.IsCycle C_Ω ∧ 2 ≤ C_Ω.length ∧
    (∀ c ∈ C_Ω, (edgeId₀ c).isSome) ∧ ¬ M₀.SameFaceSide C_Ω f_vort hub

private theorem build_rimBase {J : Graph} {Ω : List ℕ}
    (hS : (Society.mk J Ω).IsValid) (hΩ4 : 4 ≤ Ω.length) (h4 : FourNeighbourOff J Ω)
    {R : Rendition} (hR : R.IsRendition ⟨J, Ω⟩) (hcyl : R.IsCylindrical) :
    Nonempty (RimBase J Ω R hcyl) := by
  classical
  let F₀ := rimAugGraph J Ω
  let c_vort := R.cells[R.center]'hcyl.1
  have hc_vort_mem : c_vort ∈ R.cells := List.getElem_mem hcyl.1
  -- Step 1: Draw all non-loop edges of all non-vortex cells (`i ≠ R.center`).
  obtain ⟨M₁, emb₁, edgeId₁, hM₁, hχ₁, hnodes₁, hlab₁, ht0₁, ht2₁, hsv₁, hse₁, hunt₁,
    hid₁_se, hid₁_uniq, hid₁_old, hid₁_info, hid₁_cov⟩ :=
    draw_ordinary_cells hS h4 hR R.center hcyl.2
  obtain ⟨ho_lt, ho_app⟩ := hR.2.2.2.1
  obtain ⟨hvort_nd, hvort_psub, hvort_vlt, hfv_lt, hvort_app⟩ := hR.2.2.2.2.1 c_vort hc_vort_mem
  let fo_0 : Fin R.map.F := ⟨R.outer, ho_lt⟩
  let fv_0 : Fin R.map.F := ⟨c_vort.face, hfv_lt⟩
  have hfo_unt : ∀ i : Fin R.cells.length, i.1 ≠ R.center →
      ∀ hi : R.cells[i].face < R.map.F, ¬ R.map.SameFace ⟨R.cells[i].face, hi⟩ fo_0 := fun i _ hi =>
    hR.2.2.2.2.2.1 R.cells[i] (List.getElem_mem i.2) hi ho_lt
  have hfv_unt : ∀ i : Fin R.cells.length, i.1 ≠ R.center →
      ∀ hi : R.cells[i].face < R.map.F, ¬ R.map.SameFace ⟨R.cells[i].face, hi⟩ fv_0 := fun i hne hi =>
    hR.2.2.2.2.2.2.1 i ⟨R.center, hcyl.1⟩ (fun h => hne (congrArg Fin.val h)) hi hfv_lt
  have hfo_ne_fv : ¬ R.map.SameFace fo_0 fv_0 := fun h =>
    hR.2.2.2.2.2.1 c_vort hc_vort_mem hfv_lt ho_lt h.symm
  have happ_fo₁ : M₁.AppearsAround (emb₁ fo_0) Ω := (hunt₁ fo_0 hfo_unt).2.2.2 Ω ho_app
  have happ_fv₁ : M₁.AppearsAround (emb₁ fv_0) c_vort.ports := (hunt₁ fv_0 hfv_unt).2.2.2 c_vort.ports hvort_app
  have hfo_ne_fv₁ : ¬ M₁.SameFace (emb₁ fo_0) (emb₁ fv_0) := fun h =>
    hfo_ne_fv (((hunt₁ fo_0 hfo_unt).2.2.1 fv_0).mp h)
  -- Step 2: Carve the flagged cycle `C_Ω` inside `emb₁ fo_0`.
  obtain ⟨M₂, emb₂, f_Ω, hM₂, hχ₂, hnodes₂, hlab₂, ht0₂, ht2₂, hsv₂, hse₂, hunt₂,
    hfl_Ω, happ_Ω, _, hrim_new, hrim_off⟩ :=
    NodeMap.addRimCycle hM₁ hΩ4 hS.2.1 happ_fo₁
  obtain ⟨r, hfr_Ω, hfl_r, hr_lab, hr_t0_lab, hr_vdist, hr_edist, hr_cyc⟩ :=
    addRimCycle_clean_face hM₂ hΩ4 hS.2.1 hfl_Ω happ_Ω
  have hfv_ne_r : ¬ M₂.SameFace r (emb₂ (emb₁ fv_0)) := fun h =>
    hrim_off (emb₁ fv_0) hfo_ne_fv₁ (hfr_Ω.trans h)
  have happ_fv₂ : M₂.AppearsAround (emb₂ (emb₁ fv_0)) c_vort.ports :=
    (hunt₂ (emb₁ fv_0) hfo_ne_fv₁).2.2.2 c_vort.ports happ_fv₁
  have hr_new : ∀ i : Fin Ω.length, ∀ z : Fin M₁.F, ¬ M₂.SameEdge (M₂.faceStep^[i.1] r) (emb₂ z) := by
    intro i z hse_iz
    have hsf_fi : M₂.SameFace f_Ω (M₂.faceStep^[i.1] r) := hfr_Ω.trans (M₂.sameFace_faceStep_iterate r i.1)
    rcases (hM₂.1.sameFace_iff_orbits).mp hsf_fi with ⟨k, hk⟩ | horb
    · rw [← M₂.toMap.faceStep_iterate_mod_faceLength f_Ω k, hfl_Ω] at hk
      exact hrim_new ⟨k % Ω.length, Nat.mod_lt k (by omega)⟩ z (hk ▸ hse_iz)
    · obtain ⟨k, hk⟩ := hM₂.1.sameFaceOrbit_t0_iff.mp horb
      rw [← M₂.toMap.faceStep_iterate_mod_faceLength f_Ω k, hfl_Ω] at hk
      exact hrim_new ⟨k % Ω.length, Nat.mod_lt k (by omega)⟩ z
        (hk ▸ ((M₂.sameEdge_t0 _).symm.trans hse_iz))
  -- Step 3: Add the outer hub star inside `r`, and label the hub `J.n`.
  obtain ⟨M₃, emb₃, hub, spoke, hM₃, hχ₃, hnodes₃, hlab₃, ht0₃, ht2₃, hsv₃, hse₃, hunt₃,
    hhub_none, hhub_fresh, hspoke_v, hspoke_inj, hspoke_old, hcov₃, htri₃, hoff_hub₃⟩ :=
    NodeMap.addStarInFace hM₂ (by omega : 2 ≤ Ω.length) hfl_r hr_vdist
  have hhub_notNode : ¬ M₃.IsNode J.n := fun h => by
    have hlt_n : J.n < J.n := hR.2.2.1 J.n ((hnodes₁ J.n).mp ((hnodes₂ J.n).mp ((hnodes₃ J.n).mp h)))
    omega
  let M₀ : NodeMap := M₃.labelVertex hub J.n
  have hM₀ : M₀.IsValid := M₃.labelVertex_isValid hM₃ hhub_none hhub_notNode
  have hχ₀ : M₀.eulerChar = 2 := by change M₃.eulerChar = 2; rw [hχ₃, hχ₂, hχ₁]
  have hM₀_lab_emb : ∀ z : Fin M₂.F, M₀.lab (emb₃ z) = M₂.lab z := fun z =>
    (NodeMap.labelVertex_lab_of_not_sameVertex (hhub_fresh z)).trans (hlab₃ z)
  have hM₀_lab_hub : ∀ z : Fin M₀.F, M₀.SameVertex hub z → M₀.lab z = some J.n := fun _ h =>
    NodeMap.labelVertex_lab_of_sameVertex h
  have hM₀_nodes : ∀ v, M₀.IsNode v ↔ v = J.n ∨ R.map.IsNode v := fun v =>
    (M₃.labelVertex_isNode_iff hM₃ hhub_none J.n v).trans
      (or_congr_right ((hnodes₃ v).trans ((hnodes₂ v).trans (hnodes₁ v))))
  let f_vort : Fin M₀.F := emb₃ (emb₂ (emb₁ fv_0))
  have happ_fv₀ : M₀.AppearsAround f_vort c_vort.ports := by
    have h0 := (hunt₃ (emb₂ (emb₁ fv_0)) hfv_ne_r).2.2.2 c_vort.ports happ_fv₂
    obtain ⟨r', hsf, pos, hsm, hlt, hl⟩ := h0
    refine ⟨r', hsf, pos, hsm, hlt, fun i => ?_⟩
    have hnsv : ¬ M₃.SameVertex hub (M₃.faceStep^[pos i] r') := fun h => by
      have := hM₃.lab_eq_of_sameVertex h
      rw [hhub_none, hl i] at this; exact absurd this (by simp)
    exact (NodeMap.labelVertex_lab_of_not_sameVertex hnsv).trans (hl i)
  -- Step 4: Define `edgeId₀ : Fin M₀.F → Option ℕ` on ordinary non-loop edges `< J.m`
  -- and flagged cycle `C_Ω` edges `J.m .. J.m + |Ω| - 1`.
  let edgeId₀ (w : Fin M₀.F) : Option ℕ :=
    if h : ∃ i : Fin Ω.length, M₀.SameEdge (emb₃ (M₂.faceStep^[i.1] r)) w then
      some (J.m + h.choose.1)
    else if h2 : ∃ z : Fin M₁.F, M₀.SameEdge (emb₃ (emb₂ z)) w then
      edgeId₁ h2.choose
    else none
  have hid₀_se : ∀ a b, M₀.SameEdge a b → edgeId₀ a = edgeId₀ b := by
    intro a b hab
    have hiff1 : (∃ i : Fin Ω.length, M₀.SameEdge (emb₃ (M₂.faceStep^[i.1] r)) a) ↔
        (∃ i : Fin Ω.length, M₀.SameEdge (emb₃ (M₂.faceStep^[i.1] r)) b) :=
      ⟨fun ⟨i, hi⟩ => ⟨i, hi.trans hab⟩, fun ⟨i, hi⟩ => ⟨i, hi.trans hab.symm⟩⟩
    have hiff2 : (∃ z : Fin M₁.F, M₀.SameEdge (emb₃ (emb₂ z)) a) ↔
        (∃ z : Fin M₁.F, M₀.SameEdge (emb₃ (emb₂ z)) b) :=
      ⟨fun ⟨z, hz⟩ => ⟨z, hz.trans hab⟩, fun ⟨z, hz⟩ => ⟨z, hz.trans hab.symm⟩⟩
    simp only [edgeId₀]
    by_cases h1 : ∃ i : Fin Ω.length, M₀.SameEdge (emb₃ (M₂.faceStep^[i.1] r)) a
    · have h1b := hiff1.mp h1
      simp only [h1, h1b, ↓reduceDIte]
      have heq : h1.choose = h1b.choose := by
        by_contra hne
        exact hr_edist _ _ hne ((hse₃ _ _).mp ((h1.choose_spec.trans hab).trans h1b.choose_spec.symm))
      rw [heq]
    · have h1b := mt hiff1.mpr h1
      simp only [h1, h1b, ↓reduceDIte]
      by_cases h2 : ∃ z : Fin M₁.F, M₀.SameEdge (emb₃ (emb₂ z)) a
      · have h2b := hiff2.mp h2
        simp only [h2, h2b, ↓reduceDIte]
        exact hid₁_se _ _ ((hse₂ _ _).mp ((hse₃ _ _).mp ((h2.choose_spec.trans hab).trans h2b.choose_spec.symm)))
      · have h2b := mt hiff2.mpr h2
        simp only [h2, h2b, ↓reduceDIte]
  have hid₀_rim : ∀ i : Fin Ω.length, edgeId₀ (emb₃ (M₂.faceStep^[i.1] r)) = some (J.m + i.1) := by
    intro i
    have h1 : ∃ j : Fin Ω.length, M₀.SameEdge (emb₃ (M₂.faceStep^[j.1] r)) (emb₃ (M₂.faceStep^[i.1] r)) :=
      ⟨i, M₀.sameEdge_refl _⟩
    simp only [edgeId₀, h1, ↓reduceDIte]
    have heq : h1.choose = i := by
      by_contra hne; exact hr_edist _ _ hne ((hse₃ _ _).mp h1.choose_spec)
    rw [heq]
  have hid₀_ord : ∀ z : Fin M₁.F, edgeId₀ (emb₃ (emb₂ z)) = edgeId₁ z := by
    intro z
    have hnot1 : ¬ ∃ i : Fin Ω.length, M₀.SameEdge (emb₃ (M₂.faceStep^[i.1] r)) (emb₃ (emb₂ z)) :=
      fun ⟨i, h⟩ => hr_new i z ((hse₃ _ _).mp h)
    have h2 : ∃ w : Fin M₁.F, M₀.SameEdge (emb₃ (emb₂ w)) (emb₃ (emb₂ z)) := ⟨z, M₀.sameEdge_refl _⟩
    simp only [edgeId₀, hnot1, h2, ↓reduceDIte]
    exact hid₁_se _ _ ((hse₂ _ _).mp ((hse₃ _ _).mp h2.choose_spec))
  have hid₀_uniq : ∀ a b id, edgeId₀ a = some id → edgeId₀ b = some id → M₀.SameEdge a b := by
    intro a b id ha hb
    simp only [edgeId₀] at ha hb
    by_cases ha1 : ∃ i : Fin Ω.length, M₀.SameEdge (emb₃ (M₂.faceStep^[i.1] r)) a <;>
    by_cases hb1 : ∃ i : Fin Ω.length, M₀.SameEdge (emb₃ (M₂.faceStep^[i.1] r)) b
    · simp only [ha1, ↓reduceDIte, Option.some.injEq] at ha
      simp only [hb1, ↓reduceDIte, Option.some.injEq] at hb
      have hi : ha1.choose = hb1.choose := Fin.ext (by omega)
      exact ha1.choose_spec.symm.trans (hi ▸ hb1.choose_spec)
    · simp only [ha1, ↓reduceDIte, Option.some.injEq] at ha
      simp only [hb1, ↓reduceDIte] at hb
      split_ifs at hb with hb2
      obtain ⟨hjm, _⟩ := hid₁_info hb2.choose id hb; omega
    · simp only [ha1, ↓reduceDIte] at ha
      simp only [hb1, ↓reduceDIte, Option.some.injEq] at hb
      split_ifs at ha with ha2
      obtain ⟨hjm, _⟩ := hid₁_info ha2.choose id ha; omega
    · simp only [ha1, hb1, ↓reduceDIte] at ha hb
      split_ifs at ha hb with ha2 hb2
      exact ha2.choose_spec.symm.trans (((hse₃ _ _).mpr ((hse₂ _ _).mpr (hid₁_uniq _ _ id ha hb))).trans hb2.choose_spec)
  have hid₀_info : ∀ a id, edgeId₀ a = some id →
      ∃ (hid_lt : id < J.m + Ω.length),
        (id < J.m → id ∉ c_vort.edges) ∧
        ∃ u v, u < J.n ∧ v < J.n ∧ u ≠ v ∧
          M₀.lab a = some u ∧ M₀.lab (M₀.t0 a) = some v ∧
          Joins (F₀.edge ⟨id, by rw [rimAugGraph_m]; omega⟩) u v := by
    intro a id ha
    simp only [edgeId₀] at ha
    by_cases h1 : ∃ i : Fin Ω.length, M₀.SameEdge (emb₃ (M₂.faceStep^[i.1] r)) a
    · simp only [h1, ↓reduceDIte, Option.some.injEq] at ha
      obtain ⟨i, hi_se, hi_id⟩ : ∃ i : Fin Ω.length, M₀.SameEdge (emb₃ (M₂.faceStep^[i.1] r)) a ∧ J.m + i.1 = id :=
        ⟨h1.choose, h1.choose_spec, ha⟩
      clear ha h1
      have hlt_id : id < J.m + Ω.length := by have := i.2; omega
      have hu_lt : Ω[i] < J.n := hS.2.2 _ (List.getElem_mem i.2)
      have hv_lt : Ω[(i.1 + 1) % Ω.length]'(Nat.mod_lt _ (by omega)) < J.n :=
        hS.2.2 _ (List.getElem_mem _)
      have hne_uv : Ω[i] ≠ Ω[(i.1 + 1) % Ω.length]'(Nat.mod_lt _ (by omega)) := fun h => by
        have := (List.Nodup.getElem_inj_iff hS.2.1).mp h
        have hi2 := i.2
        by_cases hlast : i.1 + 1 < Ω.length
        · rw [Nat.mod_eq_of_lt hlast] at this; omega
        · have hi : i.1 + 1 = Ω.length := by omega
          rw [hi, Nat.mod_self] at this; omega
      have hl1 : M₀.lab (emb₃ (M₂.faceStep^[i.1] r)) = some Ω[i] := (hM₀_lab_emb _).trans (hr_lab i)
      have hl2 : M₀.lab (M₀.t0 (emb₃ (M₂.faceStep^[i.1] r))) =
          some (Ω[(i.1 + 1) % Ω.length]'(Nat.mod_lt _ (by omega))) := by
        change M₀.lab (M₃.t0 (emb₃ (M₂.faceStep^[i.1] r))) = _
        rw [ht0₃, hM₀_lab_emb]; exact hr_t0_lab i
      have hedge : F₀.edge ⟨id, by rw [rimAugGraph_m]; omega⟩ =
          (Ω[i], Ω[(i.1 + 1) % Ω.length]'(Nat.mod_lt _ (by omega))) := by
        subst hi_id; exact rimAugGraph_edge_flagged i.2
      refine ⟨hlt_id, fun h => by omega, ?_⟩
      rcases (M₀.toMap.sameEdge_iff hM₀.1).mp hi_se with h | h | h | h
      · exact ⟨_, _, hu_lt, hv_lt, hne_uv, h ▸ hl1, h ▸ hl2, hedge ▸ Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨_, _, hv_lt, hu_lt, hne_uv.symm, h ▸ hl2,
          by rw [h, hM₀.1.t0_t0]; exact hl1, hedge ▸ Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨_, _, hu_lt, hv_lt, hne_uv, by rw [h, (hM₀.2.1 _).2]; exact hl1,
          by rw [h, hM₀.1.t0_t2, (hM₀.2.1 _).2]; exact hl2, hedge ▸ Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨_, _, hv_lt, hu_lt, hne_uv.symm, by rw [h, hM₀.1.t0_t2, (hM₀.2.1 _).2]; exact hl2,
          by rw [h, hM₀.1.t0_t0, (hM₀.2.1 _).2]; exact hl1, hedge ▸ Or.inr ⟨rfl, rfl⟩⟩
    · simp only [h1, ↓reduceDIte] at ha
      split_ifs at ha with h2
      obtain ⟨z2, hz2_se, hz2_id⟩ : ∃ z2 : Fin M₁.F, M₀.SameEdge (emb₃ (emb₂ z2)) a ∧ edgeId₁ z2 = some id :=
        ⟨h2.choose, h2.choose_spec, ha⟩
      clear ha h1 h2
      obtain ⟨hjm, ic, hic_ne, hic_mem, u, v, hu, hv, huv, hJoins⟩ := hid₁_info z2 id hz2_id
      have hnot_vort : id ∉ c_vort.edges := fun hcv => by
        obtain ⟨_, _, huniq⟩ := hR.2.2.2.2.2.2.2.2.1 id hjm
        have := (huniq ic hic_mem).trans (huniq ⟨R.center, hcyl.1⟩ hcv).symm
        exact hic_ne (congrArg Fin.val this)
      have hlt_uv : u < J.n ∧ v < J.n := by
        obtain ⟨h1', h2'⟩ := hS.1 (J.edge ⟨id, hjm⟩) (List.getElem_mem hjm)
        rcases hJoins with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨h1', h2'⟩
        · exact ⟨h2', h1'⟩
      have hl1 : M₀.lab (emb₃ (emb₂ z2)) = some u := (hM₀_lab_emb _).trans ((hlab₂ _).trans hu)
      have hl2 : M₀.lab (M₀.t0 (emb₃ (emb₂ z2))) = some v := by
        change M₀.lab (M₃.t0 (emb₃ (emb₂ z2))) = some v
        rw [ht0₃, ht0₂, hM₀_lab_emb, hlab₂]; exact hv
      have hedge : F₀.edge ⟨id, by rw [rimAugGraph_m]; omega⟩ = J.edge ⟨id, hjm⟩ :=
        rimAugGraph_edge_orig hjm
      refine ⟨by omega, fun _ => hnot_vort, ?_⟩
      rcases (M₀.toMap.sameEdge_iff hM₀.1).mp hz2_se with h | h | h | h
      · exact ⟨u, v, hlt_uv.1, hlt_uv.2, huv, h ▸ hl1, h ▸ hl2, hedge ▸ hJoins⟩
      · exact ⟨v, u, hlt_uv.2, hlt_uv.1, huv.symm, h ▸ hl2,
          by rw [h, hM₀.1.t0_t0]; exact hl1, hedge ▸ hJoins.symm⟩
      · exact ⟨u, v, hlt_uv.1, hlt_uv.2, huv, by rw [h, (hM₀.2.1 _).2]; exact hl1,
          by rw [h, hM₀.1.t0_t2, (hM₀.2.1 _).2]; exact hl2, hedge ▸ hJoins⟩
      · exact ⟨v, u, hlt_uv.2, hlt_uv.1, huv.symm, by rw [h, hM₀.1.t0_t2, (hM₀.2.1 _).2]; exact hl2,
          by rw [h, hM₀.1.t0_t0, (hM₀.2.1 _).2]; exact hl1, hedge ▸ hJoins.symm⟩
  -- Step 5: Show `C_Ω` in `M₀` is a valid real cycle separating `f_vort` from `hub`.
  let C_Ω : List (Fin M₀.F) := List.ofFn fun i : Fin Ω.length => emb₃ (M₂.faceStep^[i.1] r)
  have hCΩ_len : C_Ω.length = Ω.length := List.length_ofFn
  have hCΩ_get : ∀ i : Fin C_Ω.length, C_Ω[i] = emb₃ (M₂.faceStep^[i.1] r) := fun i => by
    simp [C_Ω]
  have hCΩ_cyc : M₀.IsCycle C_Ω := by
    refine ⟨by rw [hCΩ_len]; omega, ?_, ?_, ?_⟩
    · intro i j hij
      have hi : i.1 < Ω.length := hCΩ_len ▸ i.2
      have hj : j.1 < Ω.length := hCΩ_len ▸ j.2
      rw [hCΩ_get i, hCΩ_get j]
      exact fun h => hr_vdist ⟨i.1, hi⟩ ⟨j.1, hj⟩
        (fun heq => hij (Fin.ext (congrArg (fun x : Fin Ω.length => x.1) heq))) ((hsv₃ _ _).mp h)
    · intro i j hij
      have hi : i.1 < Ω.length := hCΩ_len ▸ i.2
      have hj : j.1 < Ω.length := hCΩ_len ▸ j.2
      rw [hCΩ_get i, hCΩ_get j]
      exact fun h => hr_edist ⟨i.1, hi⟩ ⟨j.1, hj⟩
        (fun heq => hij (Fin.ext (congrArg (fun x : Fin Ω.length => x.1) heq))) ((hse₃ _ _).mp h)
    · intro i
      have hi : i.1 < Ω.length := hCΩ_len ▸ i.2
      have hnext : C_Ω[(i.1 + 1) % C_Ω.length]'(Nat.mod_lt _ (by rw [hCΩ_len]; omega)) =
          emb₃ (M₂.faceStep^[(i.1 + 1) % Ω.length] r) := by
        simp [C_Ω, hCΩ_len]
      rw [hCΩ_get i, hnext]
      change M₃.SameVertex (M₃.t0 (emb₃ _)) (emb₃ _)
      rw [ht0₃]
      have h1 := hr_cyc.2.2.2 ⟨i.1, by simp [hi]⟩
      simp only [Fin.getElem_fin, List.length_ofFn, List.getElem_ofFn] at h1
      exact (hsv₃ _ _).mpr h1
  have hCΩ_sep : ¬ M₀.SameFaceSide C_Ω f_vort hub := by
    let TouchesHub (w : Fin M₀.F) : Prop := ∃ s : Fin M₀.F, M₀.SameVertex s hub ∧ M₀.SameFace s w
    have hTH_inv : ∀ {a b : Fin M₀.F}, M₀.SameFaceSide C_Ω a b → (TouchesHub a ↔ TouchesHub b) := by
      intro a b h
      induction h with
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      | rel x y hxy =>
        rcases hxy with (rfl | rfl) | ⟨rfl, hnotC⟩
        · exact ⟨fun ⟨s, hsv, hsf⟩ => ⟨s, hsv, hsf.trans (M₀.sameFace_t0 x)⟩,
            fun ⟨s, hsv, hsf⟩ => ⟨s, hsv, hsf.trans (M₀.sameFace_t0 x).symm⟩⟩
        · exact ⟨fun ⟨s, hsv, hsf⟩ => ⟨s, hsv, hsf.trans (M₀.sameFace_t1 x)⟩,
            fun ⟨s, hsv, hsf⟩ => ⟨s, hsv, hsf.trans (M₀.sameFace_t1 x).symm⟩⟩
        · rcases hcov₃ x with ⟨z, rfl⟩ | ⟨i, hi⟩
          · have hz_nr : ¬ M₂.SameFace r z := fun hsf => hnotC <| by
              rcases (hM₂.1.sameFace_iff_orbits).mp hsf with ⟨k, hk⟩ | horb
              · rw [← M₂.toMap.faceStep_iterate_mod_faceLength r k, hfl_r] at hk
                refine ⟨emb₃ (M₂.faceStep^[k % Ω.length] r),
                  List.mem_ofFn.mpr ⟨⟨k % Ω.length, Nat.mod_lt k (by omega)⟩, rfl⟩,
                  hk ▸ M₀.sameEdge_refl _⟩
              · obtain ⟨k, hk⟩ := hM₂.1.sameFaceOrbit_t0_iff.mp horb
                rw [← M₂.toMap.faceStep_iterate_mod_faceLength r k, hfl_r] at hk
                refine ⟨emb₃ (M₂.faceStep^[k % Ω.length] r),
                  List.mem_ofFn.mpr ⟨⟨k % Ω.length, Nat.mod_lt k (by omega)⟩, rfl⟩,
                  (hse₃ _ _).mpr (by rw [hk]; exact (M₂.sameEdge_t0 z).symm)⟩
            have hzt2_nr : ¬ M₂.SameFace r (M₂.t2 z) := fun hsf => hnotC <| by
              rcases (hM₂.1.sameFace_iff_orbits).mp hsf with ⟨k, hk⟩ | horb
              · rw [← M₂.toMap.faceStep_iterate_mod_faceLength r k, hfl_r] at hk
                refine ⟨emb₃ (M₂.faceStep^[k % Ω.length] r),
                  List.mem_ofFn.mpr ⟨⟨k % Ω.length, Nat.mod_lt k (by omega)⟩, rfl⟩,
                  (hse₃ _ _).mpr (by rw [hk]; exact (M₂.sameEdge_t2 z).symm)⟩
              · obtain ⟨k, hk⟩ := hM₂.1.sameFaceOrbit_t0_iff.mp horb
                rw [← M₂.toMap.faceStep_iterate_mod_faceLength r k, hfl_r] at hk
                refine ⟨emb₃ (M₂.faceStep^[k % Ω.length] r),
                  List.mem_ofFn.mpr ⟨⟨k % Ω.length, Nat.mod_lt k (by omega)⟩, rfl⟩,
                  (hse₃ _ _).mpr (by rw [hk]; exact (M₂.sameEdge_t0 (M₂.t2 z)).symm.trans (M₂.sameEdge_t2 z).symm)⟩
            have hno : ∀ w : Fin M₂.F, ¬ M₂.SameFace r w → ¬ TouchesHub (emb₃ w) := by
              intro w hwr ⟨s, hsv_s, hsf_s⟩
              rcases (hM₃.1.sameFace_iff_orbits).mp hsf_s.symm with ⟨k, hk⟩ | horb
              · have hiter : ∀ n, M₃.faceStep^[n] (emb₃ w) = emb₃ (M₂.faceStep^[n] w) := by
                  intro n; induction n with
                  | zero => rfl
                  | succ n ihn =>
                    rw [Function.iterate_succ_apply', ihn,
                      (hunt₃ _ (fun h => hwr (h.trans (M₂.sameFace_faceStep_iterate w n).symm))).1,
                      Function.iterate_succ_apply']
                rw [hiter k] at hk
                exact hhub_fresh _ (hsv_s.symm.trans (by rw [← hk]))
              · obtain ⟨k, hk⟩ := hM₃.1.sameFaceOrbit_t0_iff.mp horb
                have hiter : ∀ n, M₃.faceStep^[n] (emb₃ w) = emb₃ (M₂.faceStep^[n] w) := by
                  intro n; induction n with
                  | zero => rfl
                  | succ n ihn =>
                    rw [Function.iterate_succ_apply', ihn,
                      (hunt₃ _ (fun h => hwr (h.trans (M₂.sameFace_faceStep_iterate w n).symm))).1,
                      Function.iterate_succ_apply']
                rw [hiter k] at hk
                have hs_eq : s = emb₃ (M₂.t0 (M₂.faceStep^[k] w)) := by
                  have h1 : M₃.t0 (M₃.t0 s) = M₃.t0 (emb₃ (M₂.faceStep^[k] w)) := congrArg M₃.t0 hk.symm
                  rw [hM₃.1.t0_t0, ht0₃] at h1; exact h1
                exact hhub_fresh _ (hsv_s.symm.trans (by rw [hs_eq]))
            have ht2_emb : M₀.t2 (emb₃ z) = emb₃ (M₂.t2 z) := ht2₃ z
            rw [ht2_emb]
            exact ⟨fun h => absurd h (hno z hz_nr), fun h => absurd h (hno (M₂.t2 z) hzt2_nr)⟩
          · have hth_of_se : ∀ w : Fin M₀.F, M₀.SameEdge (spoke i) w → TouchesHub w := by
              intro w hse_w
              rcases (M₀.toMap.sameEdge_iff hM₀.1).mp hse_w with h | h | h | h
              · exact ⟨spoke i, (hspoke_v i).1, h ▸ M₀.sameFace_refl _⟩
              · exact ⟨spoke i, (hspoke_v i).1, h ▸ M₀.sameFace_t0 _⟩
              · exact ⟨M₀.t2 (spoke i), (M₀.sameVertex_t2 _).symm.trans (hspoke_v i).1, h ▸ M₀.sameFace_refl _⟩
              · exact ⟨M₀.t2 (spoke i), (M₀.sameVertex_t2 _).symm.trans (hspoke_v i).1,
                  h ▸ M₀.sameFace_t0 (M₀.t2 (spoke i))⟩
            exact ⟨fun _ => hth_of_se (M₀.t2 x) (hi.trans (M₀.sameEdge_t2 x)),
              fun _ => hth_of_se x hi⟩
    intro hsf
    have hfv_no : ¬ TouchesHub f_vort := by
      rintro ⟨s, hsv_s, hsf_s⟩
      rcases (hM₃.1.sameFace_iff_orbits).mp hsf_s.symm with ⟨k, hk⟩ | horb
      · have hiter : ∀ n, M₃.faceStep^[n] f_vort = emb₃ (M₂.faceStep^[n] (emb₂ (emb₁ fv_0))) := by
          intro n; induction n with
          | zero => rfl
          | succ n ihn =>
            rw [Function.iterate_succ_apply', ihn,
              (hunt₃ _ (fun h => hfv_ne_r (h.trans (M₂.sameFace_faceStep_iterate _ n).symm))).1,
              Function.iterate_succ_apply']
        rw [hiter k] at hk
        exact hhub_fresh _ (hsv_s.symm.trans (by rw [← hk]))
      · obtain ⟨k, hk⟩ := hM₃.1.sameFaceOrbit_t0_iff.mp horb
        have hiter : ∀ n, M₃.faceStep^[n] f_vort = emb₃ (M₂.faceStep^[n] (emb₂ (emb₁ fv_0))) := by
          intro n; induction n with
          | zero => rfl
          | succ n ihn =>
            rw [Function.iterate_succ_apply', ihn,
              (hunt₃ _ (fun h => hfv_ne_r (h.trans (M₂.sameFace_faceStep_iterate _ n).symm))).1,
              Function.iterate_succ_apply']
        rw [hiter k] at hk
        have hs_eq : s = emb₃ (M₂.t0 (M₂.faceStep^[k] (emb₂ (emb₁ fv_0)))) := by
          have h1 : M₃.t0 (M₃.t0 s) = M₃.t0 (emb₃ (M₂.faceStep^[k] (emb₂ (emb₁ fv_0)))) := congrArg M₃.t0 hk.symm
          rw [hM₃.1.t0_t0, ht0₃] at h1; exact h1
        exact hhub_fresh _ (hsv_s.symm.trans (by rw [hs_eq]))
    exact hfv_no ((hTH_inv hsf).mpr ⟨hub, M₀.sameVertex_refl _, M₀.sameFace_refl _⟩)
  refine ⟨{
    M₀ := M₀, hM₀ := hM₀, hχ₀ := hχ₀, f_vort := f_vort, hub := hub, edgeId₀ := edgeId₀, C_Ω := C_Ω,
    happ_fv₀ := happ_fv₀, hlab_hub := hM₀_lab_hub hub (M₀.sameVertex_refl _), hnodes := hM₀_nodes,
    hid_se := hid₀_se, hid_uniq := hid₀_uniq, hid_info := hid₀_info,
    hord_cov := fun i hi j hmem hnl => by
      obtain ⟨a, ha⟩ := hid₁_cov i hi j hmem hnl
      exact ⟨emb₃ (emb₂ a), (hid₀_ord a).trans ha⟩,
    hrim_cov := fun idx => by
      obtain ⟨s, hsv_s, hsf_s⟩ := htri₃ idx
      refine ⟨emb₃ (M₂.faceStep^[idx.1] r), s, hsv_s, hsf_s, (hM₀_lab_emb _).trans (hr_lab idx), ?_⟩
      change M₀.lab (M₃.t0 (emb₃ _)) = _; rw [ht0₃, hM₀_lab_emb]; exact hr_t0_lab idx,
    hspoke_cov := fun idx => by
      refine ⟨spoke idx, (hspoke_v idx).1, hM₀_lab_hub (spoke idx) (hspoke_v idx).1.symm, ?_⟩
      have hnsv : ¬ M₃.SameVertex hub (M₃.t0 (spoke idx)) := fun h =>
        hhub_fresh _ (h.trans (hspoke_v idx).2)
      change M₀.lab (M₃.t0 (spoke idx)) = some Ω[idx]
      rw [NodeMap.labelVertex_lab_of_not_sameVertex hnsv,
        hM₃.lab_eq_of_sameVertex (hspoke_v idx).2, hlab₃]
      exact hr_lab idx,
    hCΩ_cand := ⟨hCΩ_cyc, by rw [hCΩ_len]; omega, fun c hc => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
      rw [hid₀_rim i]; rfl, hCΩ_sep⟩ }⟩

private lemma getElem_mem_tail_dropLast {α : Type*} {l : List α} {i : ℕ}
    (h0 : 0 < i) (hi : i + 1 < l.length) : l[i]'(by omega) ∈ l.tail.dropLast := by
  cases l with
  | nil => simp at hi
  | cons hd tl =>
    simp only [List.length_cons] at hi
    rw [List.tail_cons]
    have hlt : i - 1 < tl.dropLast.length := by rw [List.length_dropLast]; omega
    have h1 : tl.dropLast[i - 1]'hlt = tl[i - 1]'(by omega) := List.getElem_dropLast _
    have h2 : (hd :: tl)[i]'(by simp; omega) = tl[i - 1]'(by omega) := by
      cases i with
      | zero => omega
      | succ m => rfl
    rw [h2, ← h1]
    exact List.getElem_mem hlt

private lemma no_crosscut_of_min_cycle {M₀ : NodeMap} (hM₀ : M₀.IsValid) (hχ₀ : M₀.eulerChar = 2)
    {edgeId₀ : Fin M₀.F → Option ℕ} (hid₀_se : ∀ a b, M₀.SameEdge a b → edgeId₀ a = edgeId₀ b)
    {f_vort hub : Fin M₀.F} {C : List (Fin M₀.F)} (hC_cyc : M₀.IsCycle C)
    (hC_real : ∀ c ∈ C, (edgeId₀ c).isSome) (hC_sep : ¬ M₀.SameFaceSide C f_vort hub)
    (hC_min : ∀ C', (M₀.IsCycle C' ∧ 2 ≤ C'.length ∧ (∀ c ∈ C', (edgeId₀ c).isSome) ∧
        ¬ M₀.SameFaceSide C' f_vort hub) →
      Nat.card {z : Fin M₀.F // M₀.SameFaceSide C f_vort z} ≤
        Nat.card {z : Fin M₀.F // M₀.SameFaceSide C' f_vort z})
    {C_verts : List ℕ} (hmem_C_verts_iff : ∀ v : ℕ, v ∈ C_verts ↔ ∃ c ∈ C, M₀.lab c = some v)
    {P_ann : Graph}
    (hP_flag : ∀ u v, P_ann.adj.Adj u v →
      ∃ a : Fin M₀.F, (edgeId₀ a).isSome ∧ ¬ M₀.OnCycle C a ∧ M₀.SameFaceSide C f_vort a ∧
        M₀.lab a = some u ∧ M₀.lab (M₀.t0 a) = some v)
    {a b : ℕ} (ha : a ∈ C_verts) (hb : b ∈ C_verts) (hab : a ≠ b) :
    ¬ P_ann.adj.Reachable a b := by
  intro hreach
  obtain ⟨u, v, p, huC, hvC, huv, hp, hp_len, hp_int⟩ :=
    exists_minimal_chord_path ha hb hab hreach
  have hwalk_lift : ∀ {s t : ℕ} (q : P_ann.adj.Walk s t),
      ∃ (P : List (Fin M₀.F)) (hP : P.length = q.length),
        (∀ k : Fin P.length,
          (edgeId₀ P[k]).isSome ∧ ¬ M₀.OnCycle C P[k] ∧ M₀.SameFaceSide C f_vort P[k] ∧
          M₀.lab P[k] = some (q.support[k.1]'(by have := k.2; rw [SimpleGraph.Walk.length_support]; omega)) ∧
          M₀.lab (M₀.t0 P[k]) = some (q.support[k.1 + 1]'(by have := k.2; rw [SimpleGraph.Walk.length_support]; omega))) := by
    intro s t q
    induction q with
    | nil => exact ⟨[], rfl, fun k => Fin.elim0 k⟩
    | @cons x y z hxy rest ih =>
      obtain ⟨P', hP'_len, hP'_spec⟩ := ih
      obtain ⟨a, ha_id, ha_notC, ha_sfs, ha_x, ha_y⟩ := hP_flag x y hxy
      refine ⟨a :: P', by simp [hP'_len], fun k => ?_⟩
      match k with
      | ⟨0, _⟩ =>
        refine ⟨ha_id, ha_notC, ha_sfs, ?_, ?_⟩
        · simpa [SimpleGraph.Walk.support_cons] using ha_x
        · cases rest <;> simpa [SimpleGraph.Walk.support_cons] using ha_y
      | ⟨m + 1, hm⟩ =>
        have hm' : m < P'.length := by simp at hm; omega
        have hstep := hP'_spec ⟨m, hm'⟩
        simpa [SimpleGraph.Walk.support_cons] using hstep
  obtain ⟨P, hP_len, hP_spec⟩ := hwalk_lift p
  have hP_pos : 0 < P.length := by omega
  obtain ⟨ca, hca_mem, hca_lab⟩ := (hmem_C_verts_iff u).mp huC
  obtain ⟨cb, hcb_mem, hcb_lab⟩ := (hmem_C_verts_iff v).mp hvC
  obtain ⟨ia, hia, hca_eq⟩ := List.mem_iff_getElem.mp hca_mem
  obtain ⟨ib, hib, hcb_eq⟩ := List.mem_iff_getElem.mp hcb_mem
  have hiab : (⟨ia, hia⟩ : Fin C.length) ≠ ⟨ib, hib⟩ := fun h => by
    have hval : ia = ib := congrArg (fun x : Fin C.length => x.1) h
    have : C[ia]'hia = C[ib]'hib := by congr 1
    rw [hca_eq, hcb_eq] at this
    exact huv (Option.some.inj (hca_lab.symm.trans ((congrArg M₀.lab this).trans hcb_lab)))
  have hsupp_len : p.support.length = P.length + 1 := by
    rw [SimpleGraph.Walk.length_support, hP_len]
  have hsupp_nd : p.support.Nodup := hp.support_nodup
  have hP_start : M₀.SameVertex (P[0]'hP_pos) (C[ia]'hia) := by
    have h1 := (hP_spec ⟨0, hP_pos⟩).2.2.2.1
    have hs0 : p.support[0]'(by omega) = u := by simp
    rw [hs0] at h1
    exact hM₀.2.2 _ _ u h1 (hca_eq ▸ hca_lab)
  have hP_end : M₀.SameVertex (M₀.t0 (P[P.length - 1]'(by omega))) (C[ib]'hib) := by
    have h1 := (hP_spec ⟨P.length - 1, by omega⟩).2.2.2.2
    have hsl : p.support[P.length - 1 + 1]'(by omega) = v := by
      have : P.length - 1 + 1 = p.length := by omega
      simp [this]
    rw [hsl] at h1
    exact hM₀.2.2 _ _ v h1 (hcb_eq ▸ hcb_lab)
  have hP_chain : ∀ i : Fin (P.length - 1),
      M₀.SameVertex (M₀.t0 (P[i.1]'(by omega))) (P[i.1 + 1]'(by omega)) := by
    intro i
    have h1 := (hP_spec ⟨i.1, by omega⟩).2.2.2.2
    have h2 := (hP_spec ⟨i.1 + 1, by omega⟩).2.2.2.1
    exact hM₀.2.2 _ _ _ h1 h2
  have hP_int_offC : ∀ i : Fin P.length, 0 < i.1 → ∀ c ∈ C, ¬ M₀.SameVertex P[i] c := by
    intro i hi c hc hsv
    have h1 := (hP_spec i).2.2.2.1
    have hmem_in : p.support[i.1]'(by omega) ∈ p.support.tail.dropLast :=
      getElem_mem_tail_dropLast hi (by have := i.2; omega)
    have hmemC : p.support[i.1]'(by omega) ∈ C_verts :=
      (hmem_C_verts_iff _).mpr ⟨c, hc, (hM₀.lab_eq_of_sameVertex hsv.symm).trans h1⟩
    exact hp_int _ hmem_in hmemC
  have hP_vdist : ∀ i j : Fin P.length, i ≠ j → ¬ M₀.SameVertex P[i] P[j] := by
    intro i j hij hsv
    have h1 := (hP_spec i).2.2.2.1
    have h2 := (hP_spec j).2.2.2.1
    have heq := Option.some.inj (h1.symm.trans ((hM₀.lab_eq_of_sameVertex hsv).trans h2))
    exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hsupp_nd).mp heq))
  have hP_edist : ∀ i j : Fin P.length, i ≠ j → ¬ M₀.SameEdge P[i] P[j] := by
    intro i j hij hse
    have h1a := (hP_spec i).2.2.2.1
    have h1b := (hP_spec i).2.2.2.2
    have h2a := (hP_spec j).2.2.2.1
    have h2b := (hP_spec j).2.2.2.2
    rcases (M₀.toMap.sameEdge_iff hM₀.1).mp hse with h | h | h | h
    · exact hP_vdist i j hij (h ▸ M₀.sameVertex_refl _)
    · have heq1 : p.support[j.1]'(by omega) = p.support[i.1 + 1]'(by omega) :=
        Option.some.inj (h2a.symm.trans ((congrArg M₀.lab h).trans h1b))
      have heq2 : p.support[j.1 + 1]'(by omega) = p.support[i.1]'(by omega) :=
        Option.some.inj (h2b.symm.trans ((by rw [h, hM₀.1.t0_t0] : M₀.lab (M₀.t0 P[j]) = M₀.lab P[i]).trans h1a))
      have hidx1 := (List.Nodup.getElem_inj_iff hsupp_nd).mp heq1
      have hidx2 := (List.Nodup.getElem_inj_iff hsupp_nd).mp heq2
      omega
    · exact hP_vdist i j hij (h ▸ M₀.sameVertex_t2 _)
    · have hlab_j : M₀.lab P[j] = M₀.lab (M₀.t0 P[i]) := by
        rw [h, hM₀.1.t0_t2, (hM₀.2.1 _).2]
      have hlab_j0 : M₀.lab (M₀.t0 P[j]) = M₀.lab P[i] := by
        rw [h, hM₀.1.t0_t0, (hM₀.2.1 _).2]
      have heq1 : p.support[j.1]'(by omega) = p.support[i.1 + 1]'(by omega) :=
        Option.some.inj (h2a.symm.trans (hlab_j.trans h1b))
      have heq2 : p.support[j.1 + 1]'(by omega) = p.support[i.1]'(by omega) :=
        Option.some.inj (h2b.symm.trans (hlab_j0.trans h1a))
      have hidx1 := (List.Nodup.getElem_inj_iff hsupp_nd).mp heq1
      have hidx2 := (List.Nodup.getElem_inj_iff hsupp_nd).mp heq2
      omega
  obtain ⟨C', hC'_cyc, hC'_len2, hC'_mem, hC'_sep, hC'_lt⟩ :=
    Map.crosscut_splits_cycle_side hM₀.1 hχ₀ hC_cyc hC_sep hiab hP_pos
      (fun p' hp' => by obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp'; exact (hP_spec ⟨k, hk⟩).2.1)
      (fun p' hp' => by obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp'; exact (hP_spec ⟨k, hk⟩).2.2.1)
      hP_start hP_end hP_chain hP_int_offC hP_vdist hP_edist
  have hC'_real : ∀ c ∈ C', (edgeId₀ c).isSome := by
    intro c hc
    rcases hC'_mem c hc with hcC | hcP | hct0P
    · exact hC_real c hcC
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hcP; exact (hP_spec ⟨k, hk⟩).1
    · obtain ⟨k, hk, hEq⟩ := List.mem_iff_getElem.mp hct0P
      rw [hid₀_se c (M₀.t0 c) (M₀.sameEdge_t0 c), ← hEq]
      exact (hP_spec ⟨k, hk⟩).1
  have hle := hC_min C' ⟨hC'_cyc, hC'_len2, hC'_real, hC'_sep⟩
  omega

public section

/-- **Lemma 9.2, Part 1 (Existence of a permitted pair in `F_0`)** (Section 9): under
`RimHypotheses J Ω d b`, the full augmented graph `F_0 = rimAugGraph J Ω` admits a permitted pair
`(C, E_C, W, E_H)`. -/
theorem lemma_9_2_exists {J : Graph} {Ω : List ℕ} {d b : ℕ}
    (hH : RimHypotheses J Ω d b) :
    ∃ (C E_C : List ℕ) (W E_H : Finset ℕ),
      IsPermittedPair J Ω d (Finset.range (rimAugGraph J Ω).n) C E_C W E_H := by
  classical
  obtain ⟨hS, hΩ4, ⟨R, hR, hcyl, hdep⟩, hnp, h4, _⟩ := hH
  let F₀ := rimAugGraph J Ω
  let c_vort := R.cells[R.center]'hcyl.1
  have hc_vort_mem : c_vort ∈ R.cells := List.getElem_mem hcyl.1
  have hc_vort_4 : 4 ≤ c_vort.ports.length := center_has_four_ports hS hΩ4 hnp h4 hR hcyl
  have hc_vort_dep : (c_vort.toSociety J).depth ≤ d :=
    (Rendition.depthAtMost_iff_cellSociety_depth_le hR d).mp hdep c_vort hc_vort_mem hc_vort_4
  obtain ⟨ho_lt, ho_app⟩ := hR.2.2.2.1
  obtain ⟨hvort_nd, hvort_psub, hvort_vlt, _, _⟩ := hR.2.2.2.2.1 c_vort hc_vort_mem
  obtain ⟨B⟩ := build_rimBase hS hΩ4 h4 hR hcyl
  obtain ⟨M₀, hM₀, hχ₀, f_vort, hub, edgeId₀, C_Ω, happ_fv₀, hlab_hub, hM₀_nodes,
    hid₀_se, hid₀_uniq, hid₀_info, hord_cov, hrim_cov, hspoke_cov, hCΩ_cand⟩ := B
  -- Step 6: Minimize `Nat.card {z // M₀.SameFaceSide C f_vort z}` over real cycles separating `f_vort` and `hub`.
  let Cand (C : List (Fin M₀.F)) : Prop :=
    M₀.IsCycle C ∧ 2 ≤ C.length ∧ (∀ c ∈ C, (edgeId₀ c).isSome) ∧ ¬ M₀.SameFaceSide C f_vort hub
  have hEx_sz : ∃ k : ℕ, ∃ C, Cand C ∧ Nat.card {z : Fin M₀.F // M₀.SameFaceSide C f_vort z} = k :=
    ⟨_, C_Ω, hCΩ_cand, rfl⟩
  let kmin := Nat.find hEx_sz
  obtain ⟨C, ⟨hC_cyc, hC_len2, hC_real, hC_sep⟩, hC_card⟩ := Nat.find_spec hEx_sz
  have hC_min : ∀ C', Cand C' →
      Nat.card {z : Fin M₀.F // M₀.SameFaceSide C f_vort z} ≤
        Nat.card {z : Fin M₀.F // M₀.SameFaceSide C' f_vort z} := fun C' hC' => by
    rw [hC_card]; exact Nat.find_min' hEx_sz ⟨C', hC', rfl⟩
  -- Every flag on `C` has `edgeId₀` = `some _` and label `< J.n`.
  have honC_real : ∀ z : Fin M₀.F, M₀.OnCycle C z → (edgeId₀ z).isSome := by
    rintro z ⟨c, hc, hse⟩
    rw [← hid₀_se c z hse]; exact hC_real c hc
  have hhub_offC : ∀ c ∈ C, ¬ M₀.SameVertex c hub := by
    intro c hc hsv
    obtain ⟨id, hid⟩ := Option.isSome_iff_exists.mp (hC_real c hc)
    obtain ⟨_, _, u, _, hu_lt, _, _, hl, _, _⟩ := hid₀_info c id hid
    have h1 := (hM₀.lab_eq_of_sameVertex hsv).symm.trans hl
    rw [hlab_hub] at h1
    have : J.n = u := Option.some.inj h1
    omega
  -- Helper: any flag `z` with `OnCycle C z` is `SameVertex` with some `c ∈ C`.
  have honC_sv : ∀ z : Fin M₀.F, M₀.OnCycle C z → ∃ c ∈ C, M₀.SameVertex c z := by
    rintro z ⟨c, hc, hse⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    rcases (M₀.toMap.sameEdge_iff hM₀.1).mp hse with h | h | h | h
    · exact ⟨C[k]'hk, List.getElem_mem hk, h ▸ M₀.sameVertex_refl _⟩
    · refine ⟨C[(k + 1) % C.length]'(Nat.mod_lt _ hC_cyc.1), List.getElem_mem _, ?_⟩
      have h1 := hC_cyc.2.2.2 ⟨k, hk⟩
      simp only [Fin.getElem_fin] at h1
      exact h1.symm.trans (h ▸ M₀.sameVertex_refl _)
    · exact ⟨C[k]'hk, List.getElem_mem hk, h ▸ M₀.sameVertex_t2 _⟩
    · refine ⟨C[(k + 1) % C.length]'(Nat.mod_lt _ hC_cyc.1), List.getElem_mem _, ?_⟩
      have h1 := hC_cyc.2.2.2 ⟨k, hk⟩
      simp only [Fin.getElem_fin] at h1
      exact h1.symm.trans (by rw [h, hM₀.1.t0_t2]; exact M₀.sameVertex_t2 _)
  -- Step 7: Peel `M₀` to the `f_vort`-side and to the `hub`-side.
  obtain ⟨M_in, e_in, f_out, hM_in, hχ_in, hlab_in, ht0_in, _, hsv_in, hse_in, hunt_in,
    hf_out_len, hcorner_onC, hcorner_sv, hcorner_se, hf_out_ne⟩ :=
    NodeMap.peel_to_cycle_side hM₀ hχ₀ hC_cyc hC_len2 f_vort
  obtain ⟨M_out, e_out, f_in_out, hM_out, hχ_out, hlab_out, ht0_out, _, hsv_out, hse_out, hunt_out,
    hf_in_len, hcorner_out_onC, hcorner_out_sv, _, _⟩ :=
    NodeMap.peel_to_cycle_side hM₀ hχ₀ hC_cyc hC_len2 hub
  -- Define `C_verts` and `E_C` from the clean face `f_out` of `M_in`.
  let qCorner (k : Fin C.length) : Fin M_in.F := M_in.faceStep^[k.1] f_out
  have hqCorner_id_ex : ∀ k : Fin C.length, ∃ id, edgeId₀ (e_in.symm (qCorner k)).1 = some id :=
    fun k => Option.isSome_iff_exists.mp (honC_real _ (hcorner_onC k))
  let E_C : List ℕ := List.ofFn fun k : Fin C.length => (hqCorner_id_ex k).choose
  have hqCorner_lab_ex : ∀ k : Fin C.length, ∃ u < J.n, M_in.lab (qCorner k) = some u := by
    intro k
    obtain ⟨_, _, u, _, hu_lt, _, _, hl, _, _⟩ := hid₀_info _ _ (hqCorner_id_ex k).choose_spec
    refine ⟨u, hu_lt, ?_⟩
    rw [← e_in.apply_symm_apply (qCorner k), hlab_in]; exact hl
  let C_verts : List ℕ := List.ofFn fun k : Fin C.length => (hqCorner_lab_ex k).choose
  have hC_verts_len : C_verts.length = C.length := List.length_ofFn
  have hC_verts_lab : ∀ k : Fin C.length, M_in.lab (qCorner k) = some (C_verts[k.1]'(by rw [hC_verts_len]; exact k.2)) := by
    intro k; simp only [C_verts, List.getElem_ofFn]; exact (hqCorner_lab_ex k).choose_spec.2
  have hC_verts_lt : ∀ v ∈ C_verts, v < J.n := by
    intro v hv
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hv
    exact (hqCorner_lab_ex k).choose_spec.1
  have hC_verts_nd : C_verts.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : i.1 < C.length := hC_verts_len ▸ i.2
    have hj : j.1 < C.length := hC_verts_len ▸ j.2
    have hlab_i : M_in.lab (qCorner ⟨i.1, hi⟩) = some (C_verts[i.1]'i.2) := hC_verts_lab ⟨i.1, hi⟩
    have hlab_j : M_in.lab (qCorner ⟨j.1, hj⟩) = some (C_verts[i.1]'i.2) := by
      have hij' : C_verts[i.1]'i.2 = C_verts[j.1]'j.2 := hij
      rw [hij']; exact hC_verts_lab ⟨j.1, hj⟩
    have hsv := hM_in.2.2 _ _ _ hlab_i hlab_j
    by_contra hne
    exact hcorner_sv ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hne (Fin.ext (congrArg (fun x : Fin C.length => x.1) h))) hsv
  have hE_C_len : E_C.length = C_verts.length := by simp [E_C, C_verts]
  have hE_C_nd : E_C.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : i.1 < C.length := by simpa [E_C] using i.2
    have hj : j.1 < C.length := by simpa [E_C] using j.2
    simp only [E_C, List.getElem_ofFn] at hij
    have hse0 := hid₀_uniq _ _ _ (hqCorner_id_ex ⟨i.1, hi⟩).choose_spec
      (hij ▸ (hqCorner_id_ex ⟨j.1, hj⟩).choose_spec)
    have hse_in' : M_in.SameEdge (qCorner ⟨i.1, hi⟩) (qCorner ⟨j.1, hj⟩) := by
      rw [← e_in.apply_symm_apply (qCorner ⟨i.1, hi⟩), ← e_in.apply_symm_apply (qCorner ⟨j.1, hj⟩)]
      exact (hse_in _ _).mpr hse0
    by_contra hne
    exact hcorner_se ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hne (Fin.ext (congrArg (fun x : Fin C.length => x.1) h))) hse_in'
  -- Equivalence: `v ∈ C_verts ↔ ∃ c ∈ C, M₀.lab c = some v`.
  have hmem_C_verts_iff : ∀ v : ℕ, v ∈ C_verts ↔ ∃ c ∈ C, M₀.lab c = some v := by
    let clab (k : Fin C.length) : ℕ :=
      (hid₀_info C[k] (Option.isSome_iff_exists.mp (hC_real C[k] (List.getElem_mem k.2))).choose
        (Option.isSome_iff_exists.mp (hC_real C[k] (List.getElem_mem k.2))).choose_spec).2.2.choose
    have hclab_eq : ∀ k : Fin C.length, M₀.lab C[k] = some (clab k) := fun k =>
      (hid₀_info C[k] _ (Option.isSome_iff_exists.mp (hC_real C[k] (List.getElem_mem k.2))).choose_spec).2.2.choose_spec.choose_spec.2.2.2.1
    have hclab_inj : Function.Injective clab := fun i j hij => by
      by_contra hne
      exact hC_cyc.2.1 i j hne (hM₀.2.2 _ _ _ (hclab_eq i) (hij ▸ hclab_eq j))
    have hq_to_C : ∀ k : Fin C.length, ∃ m : Fin C.length, C_verts[k.1]'(by rw [hC_verts_len]; exact k.2) = clab m := by
      intro k
      obtain ⟨c, hc, hsvc⟩ := honC_sv _ (hcorner_onC k)
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hc
      refine ⟨⟨m, hm⟩, Option.some.inj ?_⟩
      have hcm : M₀.lab (C[m]'hm) = some (clab ⟨m, hm⟩) := hclab_eq ⟨m, hm⟩
      rw [← hC_verts_lab k, ← e_in.apply_symm_apply (qCorner k), hlab_in,
        ← hM₀.lab_eq_of_sameVertex hsvc, hcm]
    choose φ hφ using hq_to_C
    have hφ_inj : Function.Injective φ := fun i j hij => by
      have h1 : C_verts[i.1]'(by rw [hC_verts_len]; exact i.2) =
          C_verts[j.1]'(by rw [hC_verts_len]; exact j.2) := by
        rw [hφ i, hφ j, hij]
      exact Fin.ext ((List.Nodup.getElem_inj_iff hC_verts_nd).mp h1)
    have hφ_surj : Function.Surjective φ := Finite.injective_iff_surjective.mp hφ_inj
    intro v
    constructor
    · intro hv
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
      have hk' : k < C.length := hC_verts_len ▸ hk
      exact ⟨C[φ ⟨k, hk'⟩], List.getElem_mem _, by rw [hclab_eq, ← hφ ⟨k, hk'⟩]⟩
    · rintro ⟨c, hc, hlc⟩
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hc
      obtain ⟨k, hk⟩ := hφ_surj ⟨m, hm⟩
      have hv : C_verts[k.1]'(by rw [hC_verts_len]; exact k.2) = v := by
        rw [hφ k, hk]
        have hcm : M₀.lab (C[m]'hm) = some (clab ⟨m, hm⟩) := hclab_eq ⟨m, hm⟩
        exact Option.some.inj (hcm.symm.trans hlc)
      exact hv ▸ List.getElem_mem _
  -- Similarly, every vertex of `C_verts` appears as a corner of `f_in_out` in `M_out`.
  have hC_verts_on_Mout : ∀ v ∈ C_verts, ∃ k : Fin C.length, M_out.lab (M_out.faceStep^[k.1] f_in_out) = some v := by
    have hout_mem : ∀ k : Fin C.length, ∃ u ∈ C_verts, M_out.lab (M_out.faceStep^[k.1] f_in_out) = some u := by
      intro k
      obtain ⟨c, hc, hsvc⟩ := honC_sv _ (hcorner_out_onC k)
      obtain ⟨id, hid⟩ := Option.isSome_iff_exists.mp (hC_real c hc)
      obtain ⟨_, _, u, _, _, _, _, hlc, _, _⟩ := hid₀_info c id hid
      refine ⟨u, (hmem_C_verts_iff u).mpr ⟨c, hc, hlc⟩, ?_⟩
      rw [← e_out.apply_symm_apply (M_out.faceStep^[k.1] f_in_out), hlab_out,
        ← hM₀.lab_eq_of_sameVertex hsvc, hlc]
    choose g hg_mem hg_lab using hout_mem
    have hg_inj : Function.Injective g := fun i j hij => by
      by_contra hne
      exact hcorner_out_sv i j hne (hM_out.2.2 _ _ _ (hg_lab i) (hij ▸ hg_lab j))
    let f_fin : Fin C.length → Fin C_verts.length := fun k =>
      ⟨C_verts.idxOf (g k), List.idxOf_lt_length_iff.mpr (hg_mem k)⟩
    have hf_inj : Function.Injective f_fin := fun i j hij => hg_inj <| by
      have h1 : C_verts.idxOf (g i) = C_verts.idxOf (g j) := congrArg Fin.val hij
      have h2 := congrArg (fun idx => C_verts.getD idx 0) h1
      rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.mpr (hg_mem i)),
          List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.mpr (hg_mem j)),
          List.getElem_idxOf, List.getElem_idxOf] at h2
      exact h2
    have hcard_eq : Fintype.card (Fin C.length) = Fintype.card (Fin C_verts.length) := by
      simp [hC_verts_len]
    have hf_surj : Function.Surjective f_fin :=
      (Fintype.bijective_iff_injective_and_card f_fin).mpr ⟨hf_inj, hcard_eq⟩ |>.2
    intro v hv
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hv
    obtain ⟨k, hk⟩ := hf_surj ⟨m, hm⟩
    have hgv : g k = C_verts[m]'hm := by
      have h1 : C_verts.idxOf (g k) = m := congrArg Fin.val hk
      have h2 := congrArg (fun idx => C_verts.getD idx 0) h1
      rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.mpr (hg_mem k)),
          List.getD_eq_getElem _ _ hm, List.getElem_idxOf] at h2
      exact h2
    exact ⟨k, hgv ▸ hg_lab k⟩
  -- Step 8: Define `W` and `E_H`.
  let W_strict : Finset ℕ :=
    (c_vort.verts.toFinset \ c_vort.ports.toFinset) ∪
    (Finset.range J.n).filter fun v =>
      v ∉ C_verts ∧ ∃ z : Fin M₀.F, M₀.lab z = some v ∧ M₀.SameFaceSide C f_vort z
  let W : Finset ℕ := C_verts.toFinset ∪ W_strict
  have hW_lt : ∀ v ∈ W, v < J.n := by
    intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · exact hC_verts_lt v (List.mem_toFinset.mp h)
    · rcases Finset.mem_union.mp h with h1 | h2
      · exact hvort_vlt v (List.mem_toFinset.mp (Finset.mem_sdiff.mp h1).1)
      · exact Finset.mem_range.mp (Finset.mem_filter.mp h2).1
  -- All flags at a labeled vertex `v ∉ C_verts` lie on the same side of `C`.
  have hsame_side_offC : ∀ {v : ℕ} {a b : Fin M₀.F}, v ∉ C_verts →
      M₀.lab a = some v → M₀.lab b = some v → M₀.SameFaceSide C a b := by
    intro v a b hv ha hb
    have hnotC : ∀ c ∈ C, ¬ M₀.SameVertex c a := fun c hc h =>
      hv ((hmem_C_verts_iff v).mpr ⟨c, hc, (hM₀.lab_eq_of_sameVertex h).trans ha⟩)
    exact Map.sameFaceSide_of_sameVertex_not_on_cycle hM₀.1 hC_cyc hnotC (hM₀.2.2 a b v ha hb)
  -- `c_vort.verts ⊆ W`.
  have hvort_sub_W : ∀ v ∈ c_vort.verts, v ∈ W := by
    intro v hv
    by_cases hvp : v ∈ c_vort.ports
    · by_cases hvC : v ∈ C_verts
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hvC)
      · obtain ⟨r', hsf, pos, _, _, hlab_p⟩ := happ_fv₀
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hvp
        have hz_sf : M₀.SameFace f_vort (M₀.faceStep^[pos ⟨i, hi⟩] r') :=
          hsf.trans (M₀.sameFace_faceStep_iterate r' (pos ⟨i, hi⟩))
        have hz_sfs : M₀.SameFaceSide C f_vort (M₀.faceStep^[pos ⟨i, hi⟩] r') :=
          (Map.sameFace_iff_eqvGen.mp hz_sf).mono fun _ _ hf => Or.inl hf
        exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (hvort_vlt _ hv), hvC, _, hlab_p ⟨i, hi⟩, hz_sfs⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨List.mem_toFinset.mpr hv, by simpa using hvp⟩))
  -- Every `v ∈ W \ C_verts` avoids `Ω`.
  have hW_off_Ω : ∀ v ∈ W, v ∉ C_verts → v ∉ Ω := by
    intro v hvW hvC hvΩ
    have hv_strict : v ∈ W_strict := by
      rcases Finset.mem_union.mp hvW with h | h
      · exact absurd (List.mem_toFinset.mp h) hvC
      · exact h
    have hv_Rnode : R.map.IsNode v := by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hvΩ
      obtain ⟨r', _, pos, _, _, hlab_o⟩ := ho_app
      exact ⟨R.map.faceStep^[pos ⟨i, hi⟩] r', hlab_o ⟨i, hi⟩⟩
    rcases Finset.mem_union.mp hv_strict with h1 | h2
    · obtain ⟨hvc, hvnp⟩ := Finset.mem_sdiff.mp h1
      exact hvnp (List.mem_toFinset.mpr (hR.2.2.2.2.2.2.2.2.2.2.1 c_vort hc_vort_mem v
        (List.mem_toFinset.mp hvc) hv_Rnode))
    · obtain ⟨_, _, z, hz_lab, hz_sfs⟩ := Finset.mem_filter.mp h2
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hvΩ
      obtain ⟨a_r, s, hsv_s, hsf_s, hemb_lab, _⟩ := hrim_cov ⟨i, hi⟩
      have hs_sfs : M₀.SameFaceSide C hub s :=
        Map.sameFaceSide_of_sameVertex_not_on_cycle hM₀.1 hC_cyc hhub_offC hsv_s.symm
      have hemb_sfs : M₀.SameFaceSide C hub a_r :=
        Relation.EqvGen.trans _ s _ hs_sfs
          ((Map.sameFace_iff_eqvGen.mp hsf_s).mono fun _ _ hf => Or.inl hf)
      have hsame := hsame_side_offC hvC hz_lab hemb_lab
      exact hC_sep (Relation.EqvGen.trans _ z _ hz_sfs
        (Relation.EqvGen.trans _ a_r _ hsame (Relation.EqvGen.symm _ _ hemb_sfs)))
  -- Every `J`-neighbour of `u ∈ W \ C_verts` belongs to `W`.
  have hW_nbr_closed : ∀ u ∈ W, u ∉ C_verts → ∀ w, J.adj.Adj u w → w ∈ W := by
    intro u huW huC w huw
    obtain ⟨hne, e, he, hJoins⟩ := huw
    obtain ⟨j, hj, he_eq⟩ := List.mem_iff_getElem.mp he
    have hJoins' : Joins (J.edge ⟨j, hj⟩) u w := by
      change Joins (J.edges[j]'hj) u w; rw [he_eq]; exact hJoins
    obtain ⟨ic, hic_mem, _⟩ := hR.2.2.2.2.2.2.2.2.1 j hj
    by_cases hic : ic.1 = R.center
    · have hcv : R.cells[ic] = c_vort := by simp [c_vort, Fin.getElem_fin, hic]
      obtain ⟨_, he1, he2⟩ := hR.2.2.2.2.2.2.2.1 c_vort hc_vort_mem j (hcv ▸ hic_mem)
      have hw_cv : w ∈ c_vort.verts := by
        rcases hJoins' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact he2; exact he1
      exact hvort_sub_W w hw_cv
    · have hnl : (J.edge ⟨j, hj⟩).1 ≠ (J.edge ⟨j, hj⟩).2 := by
        rcases hJoins' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hne; exact hne.symm
      obtain ⟨a, ha₀⟩ := hord_cov ic hic ⟨j, hj⟩ hic_mem hnl
      obtain ⟨_, _, u', v', hu'_lt, hv'_lt, _, hl1, hl2, hJ₀⟩ := hid₀_info a j ha₀
      rw [rimAugGraph_edge_orig hj] at hJ₀
      -- Orient `a₀` so `M₀.lab a₀ = some u` and `M₀.lab (M₀.t0 a₀) = some w`.
      have horient : ∃ a₀ : Fin M₀.F, M₀.lab a₀ = some u ∧ M₀.lab (M₀.t0 a₀) = some w ∧ w < J.n := by
        rcases hJoins' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hJ₀ with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact ⟨a, h3 ▸ hl1, h4 ▸ hl2, h4 ▸ hv'_lt⟩
        · exact ⟨M₀.t0 a, h3 ▸ hl2, by rw [hM₀.1.t0_t0]; exact h4 ▸ hl1, h4 ▸ hu'_lt⟩
        · exact ⟨M₀.t0 a, h4 ▸ hl2, by rw [hM₀.1.t0_t0]; exact h3 ▸ hl1, h3 ▸ hu'_lt⟩
        · exact ⟨a, h4 ▸ hl1, h3 ▸ hl2, h3 ▸ hv'_lt⟩
      obtain ⟨a₀, ha₀_u, ha₀_w, hw_lt⟩ := horient
      have hu_in_ic : u ∈ R.cells[ic].verts := by
        obtain ⟨_, he1, he2⟩ := hR.2.2.2.2.2.2.2.1 R.cells[ic] (List.getElem_mem ic.2) j hic_mem
        rcases hJoins' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact he1; exact he2
      have hu_strict : u ∈ W_strict := by
        rcases Finset.mem_union.mp huW with h | h
        · exact absurd (List.mem_toFinset.mp h) huC
        · exact h
      have hu_flag : ∃ z : Fin M₀.F, M₀.lab z = some u ∧ M₀.SameFaceSide C f_vort z := by
        rcases Finset.mem_union.mp hu_strict with h1 | h2
        · exfalso
          obtain ⟨hu_cv, hu_np⟩ := Finset.mem_sdiff.mp h1
          have hu_node := hR.2.2.2.2.2.2.2.2.2.2.2 ic ⟨R.center, hcyl.1⟩
            (fun h => hic (congrArg Fin.val h)) u hu_in_ic (List.mem_toFinset.mp hu_cv)
          exact hu_np (List.mem_toFinset.mpr
            (hR.2.2.2.2.2.2.2.2.2.2.1 c_vort hc_vort_mem u (List.mem_toFinset.mp hu_cv) hu_node))
        · exact (Finset.mem_filter.mp h2).2.2
      obtain ⟨z, hz_lab, hz_sfs⟩ := hu_flag
      have ha₀_sfs : M₀.SameFaceSide C f_vort a₀ :=
        Relation.EqvGen.trans _ z _ hz_sfs (hsame_side_offC huC hz_lab ha₀_u)
      have ht0_sfs : M₀.SameFaceSide C f_vort (M₀.t0 a₀) :=
        Relation.EqvGen.trans _ a₀ _ ha₀_sfs (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
      by_cases hwC : w ∈ C_verts
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hwC)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw_lt, hwC, M₀.t0 a₀, ha₀_w, ht0_sfs⟩))
  -- Step 9: Deduce `4 ≤ C_verts.length` via `FourNeighbourOff J Ω`.
  have hC_verts_4 : 4 ≤ C_verts.length := by
    by_contra hlt
    push Not at hlt
    let U := W \ C_verts.toFinset
    have hU_sub : U ⊆ Finset.range J.n \ Ω.toFinset := by
      intro u hu
      obtain ⟨huW, huC⟩ := Finset.mem_sdiff.mp hu
      rw [List.mem_toFinset] at huC
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hW_lt u huW),
        fun h => hW_off_Ω u huW huC (List.mem_toFinset.mp h)⟩
    have hnbr_sub : J.openNbr U ⊆ C_verts.toFinset := by
      intro w hw
      obtain ⟨_, hw_notU, u, huU, huw⟩ := Graph.mem_openNbr.mp hw
      obtain ⟨huW, huC⟩ := Finset.mem_sdiff.mp huU
      have hwW := hW_nbr_closed u huW (by simpa using huC) w huw
      by_contra hwC
      exact hw_notU (Finset.mem_sdiff.mpr ⟨hwW, hwC⟩)
    have hU_empty : U = ∅ := by
      by_contra hne
      have h4n := h4 U (Finset.nonempty_iff_ne_empty.mpr hne) hU_sub
      have h1 : (J.openNbr U).card ≤ C_verts.toFinset.card := Finset.card_le_card hnbr_sub
      have h2 : C_verts.toFinset.card ≤ C_verts.length := List.toFinset_card_le C_verts
      omega
    have hW_sub_C : W ⊆ C_verts.toFinset := Finset.sdiff_eq_empty_iff_subset.mp hU_empty
    have hp_sub_C : c_vort.ports.toFinset ⊆ C_verts.toFinset := fun v hv =>
      hW_sub_C (hvort_sub_W v (hvort_psub v (List.mem_toFinset.mp hv)))
    have h1 : c_vort.ports.toFinset.card = c_vort.ports.length := List.toFinset_card_of_nodup hvort_nd
    have h2 : c_vort.ports.toFinset.card ≤ C_verts.toFinset.card := Finset.card_le_card hp_sub_C
    have h3 : C_verts.toFinset.card ≤ C_verts.length := List.toFinset_card_le C_verts
    omega
  -- Define `E_H : Finset ℕ`.
  let E_H : Finset ℕ := (Finset.range J.m).filter fun j =>
    j ∈ c_vort.edges ∨
    (∃ hj : j < J.m, (J.edge ⟨j, hj⟩).1 = (J.edge ⟨j, hj⟩).2 ∧
      (J.edge ⟨j, hj⟩).1 ∈ W ∧ (J.edge ⟨j, hj⟩).1 ∉ C_verts) ∨
    (∃ a : Fin M₀.F, edgeId₀ a = some j ∧ ¬ M₀.OnCycle C a ∧ M₀.SameFaceSide C f_vort a)
  -- Check `IsSimpleCycleCopies F₀ (J.m + Ω.length) (Finset.range F₀.n) C_verts E_C`.
  have hCycle : IsSimpleCycleCopies F₀ (J.m + Ω.length) (Finset.range F₀.n) C_verts E_C := by
    refine ⟨hC_verts_4, hC_verts_nd, fun v hv => ⟨Finset.mem_range.mpr (by
      rw [rimAugGraph_n]; have := hC_verts_lt v hv; omega), by rw [rimAugGraph_n]; have := hC_verts_lt v hv; omega⟩,
      hE_C_len, hE_C_nd, ?_⟩
    intro i
    have hi : i.1 < C.length := hC_verts_len ▸ i.2
    have hget : E_C.getD i.1 0 = (hqCorner_id_ex ⟨i.1, hi⟩).choose := by
      rw [List.getD_eq_getElem _ _ (by simp [E_C]; exact hi)]
      simp [E_C]
    rw [hget]
    obtain ⟨hlt_id, _, u, v, _, _, _, hl1, hl2, hJoins⟩ :=
      hid₀_info _ _ (hqCorner_id_ex ⟨i.1, hi⟩).choose_spec
    refine ⟨by rw [rimAugGraph_m]; omega, hlt_id, ?_⟩
    have hu_eq : u = C_verts[i] := by
      have h1 : M_in.lab (qCorner ⟨i.1, hi⟩) = some u := by
        rw [← e_in.apply_symm_apply (qCorner ⟨i.1, hi⟩), hlab_in]; exact hl1
      exact Option.some.inj (h1.symm.trans (hC_verts_lab ⟨i.1, hi⟩))
    have hv_eq : v = C_verts[(i.1 + 1) % C_verts.length]'(Nat.mod_lt _ (by omega)) := by
      have h1 : M_in.lab (M_in.t0 (qCorner ⟨i.1, hi⟩)) = some v := by
        have hstep_t0 : (e_in.symm (M_in.t0 (qCorner ⟨i.1, hi⟩))).1 =
            M₀.t0 (e_in.symm (qCorner ⟨i.1, hi⟩)).1 := by
          have := ht0_in (e_in.symm (qCorner ⟨i.1, hi⟩))
          simpa using this
        rw [← e_in.apply_symm_apply (M_in.t0 (qCorner ⟨i.1, hi⟩)), hlab_in, hstep_t0]; exact hl2
      have h2 : M_in.lab (M_in.t0 (qCorner ⟨i.1, hi⟩)) =
          M_in.lab (M_in.faceStep (qCorner ⟨i.1, hi⟩)) := ((hM_in.2.1 _).1).symm
      have h3 : M_in.faceStep (qCorner ⟨i.1, hi⟩) =
          qCorner ⟨(i.1 + 1) % C.length, Nat.mod_lt _ hC_cyc.1⟩ := by
        dsimp only [qCorner]
        rw [← Function.iterate_succ_apply' M_in.faceStep]
        by_cases hlast : i.1 + 1 < C.length
        · rw [Nat.mod_eq_of_lt hlast]
        · have hlast' : i.1 + 1 = C.length := by omega
          have hmod0 : (i.1 + 1) % C.length = 0 := by rw [hlast', Nat.mod_self]
          rw [hmod0, show i.1.succ = M_in.faceLength f_out by rw [hf_out_len]; omega,
            M_in.toMap.faceStep_iterate_faceLength f_out]; rfl
      rw [h2, h3, hC_verts_lab] at h1
      have hidx : (i.1 + 1) % C.length = (i.1 + 1) % C_verts.length :=
        congrArg (fun n => (i.1 + 1) % n) hC_verts_len.symm
      have hval := Option.some.inj h1.symm
      simpa only [hidx] using hval
    rwa [← hu_eq, ← hv_eq]
  -- Check `E_H` endpoints in `W`.
  have hEH_ends : ∀ j ∈ E_H, ∃ h : j < J.m, (J.edge ⟨j, h⟩).1 ∈ W ∧ (J.edge ⟨j, h⟩).2 ∈ W := by
    intro j hj
    obtain ⟨hj_lt, hcase⟩ := Finset.mem_filter.mp hj
    rw [Finset.mem_range] at hj_lt
    refine ⟨hj_lt, ?_⟩
    rcases hcase with hcv | ⟨_, hloop, huW, _⟩ | ⟨a, ha_id, _, ha_sfs⟩
    · obtain ⟨_, h1, h2⟩ := hR.2.2.2.2.2.2.2.1 c_vort hc_vort_mem j hcv
      exact ⟨hvort_sub_W _ h1, hvort_sub_W _ h2⟩
    · exact ⟨huW, hloop ▸ huW⟩
    · obtain ⟨_, _, u, v, hu_lt, hv_lt, _, hl1, hl2, hJoins⟩ := hid₀_info a j ha_id
      rw [rimAugGraph_edge_orig hj_lt] at hJoins
      have ht0_sfs : M₀.SameFaceSide C f_vort (M₀.t0 a) :=
        Relation.EqvGen.trans _ a _ ha_sfs (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
      have huW : u ∈ W := by
        by_cases huC : u ∈ C_verts
        · exact Finset.mem_union_left _ (List.mem_toFinset.mpr huC)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu_lt, huC, a, hl1, ha_sfs⟩))
      have hvW : v ∈ W := by
        by_cases hvC : v ∈ C_verts
        · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hvC)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv_lt, hvC, M₀.t0 a, hl2, ht0_sfs⟩))
      rcases hJoins with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨huW, hvW⟩
      · exact ⟨hvW, huW⟩
  -- Check `Disjoint E_H E_C.toFinset`.
  have hEH_disj : Disjoint E_H E_C.toFinset := by
    rw [Finset.disjoint_left]
    intro j hjH hjC
    obtain ⟨k, hk_eq⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hjC)
    have hq_id : edgeId₀ (e_in.symm (qCorner k)).1 = some j := hk_eq ▸ (hqCorner_id_ex k).choose_spec
    have hq_onC : M₀.OnCycle C (e_in.symm (qCorner k)).1 := hcorner_onC k
    obtain ⟨hj_lt, hcase⟩ := Finset.mem_filter.mp hjH
    rw [Finset.mem_range] at hj_lt
    rcases hcase with hcv | ⟨_, hloop, _, _⟩ | ⟨a, ha_id, ha_notC, _⟩
    · exact (hid₀_info _ j hq_id).2.1 hj_lt hcv
    · obtain ⟨_, _, u, v, _, _, huv, _, _, hJoins⟩ := hid₀_info _ j hq_id
      rw [rimAugGraph_edge_orig hj_lt] at hJoins
      rcases hJoins with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact huv (h1.symm.trans (hloop.trans h2))
      · exact huv (h2.symm.trans (hloop.symm.trans h1))
    · have hse := hid₀_uniq _ a j hq_id ha_id
      obtain ⟨c, hc, hsec⟩ := hq_onC
      exact ha_notC ⟨c, hc, hsec.trans hse⟩
  -- Check every edge of `J` incident to `W \ C_verts` belongs to `E_H`.
  have hEH_inc : ∀ j : Fin J.m,
      (((J.edge j).1 ∈ W ∧ (J.edge j).1 ∉ C_verts) ∨ ((J.edge j).2 ∈ W ∧ (J.edge j).2 ∉ C_verts)) →
        j.1 ∈ E_H := by
    intro j hj_inc
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.2, ?_⟩
    by_cases hcv : j.1 ∈ c_vort.edges
    · exact Or.inl hcv
    · by_cases hloop : (J.edge j).1 = (J.edge j).2
      · right; left
        refine ⟨j.2, hloop, ?_⟩
        rcases hj_inc with h | h
        · exact h
        · rwa [← hloop] at h
      · right; right
        obtain ⟨ic, hic_mem, _⟩ := hR.2.2.2.2.2.2.2.2.1 j.1 j.2
        have hic_ne : ic.1 ≠ R.center := fun h => hcv (by
          have : R.cells[ic] = c_vort := by simp [c_vort, Fin.getElem_fin, h]
          rwa [← this])
        obtain ⟨a, ha₀⟩ := hord_cov ic hic_ne j hic_mem hloop
        obtain ⟨_, _, u, v, _, _, _, hl1, hl2, hJoins⟩ := hid₀_info a j.1 ha₀
        rw [rimAugGraph_edge_orig j.2] at hJoins
        -- Pick the endpoint `x ∈ W \ C_verts` and its flag `b` (`a` or `t0 a`).
        have hpick : ∃ x ∈ W, x ∉ C_verts ∧ ∃ b : Fin M₀.F, M₀.SameEdge a b ∧
            M₀.lab b = some x ∧ x ∈ R.cells[ic].verts := by
          obtain ⟨_, he1, he2⟩ := hR.2.2.2.2.2.2.2.1 R.cells[ic] (List.getElem_mem ic.2) j.1 hic_mem
          rcases hj_inc with ⟨hW1, hC1⟩ | ⟨hW2, hC2⟩
          · rcases hJoins with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact ⟨(J.edge j).1, hW1, hC1, a, M₀.sameEdge_refl _, h1 ▸ hl1, he1⟩
            · exact ⟨(J.edge j).1, hW1, hC1, M₀.t0 a, M₀.sameEdge_t0 _, h1 ▸ hl2, he1⟩
          · rcases hJoins with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact ⟨(J.edge j).2, hW2, hC2, M₀.t0 a, M₀.sameEdge_t0 _, h2 ▸ hl2, he2⟩
            · exact ⟨(J.edge j).2, hW2, hC2, a, M₀.sameEdge_refl _, h2 ▸ hl1, he2⟩
        obtain ⟨x, hxW, hxC, b, hseb, hlb, hx_ic⟩ := hpick
        have hx_strict : x ∈ W_strict := by
          rcases Finset.mem_union.mp hxW with h | h
          · exact absurd (List.mem_toFinset.mp h) hxC
          · exact h
        have hx_flag : ∃ z : Fin M₀.F, M₀.lab z = some x ∧ M₀.SameFaceSide C f_vort z := by
          rcases Finset.mem_union.mp hx_strict with h1 | h2
          · exfalso
            obtain ⟨hx_cv, hx_np⟩ := Finset.mem_sdiff.mp h1
            have hx_node := hR.2.2.2.2.2.2.2.2.2.2.2 ic ⟨R.center, hcyl.1⟩
              (fun h => hic_ne (congrArg Fin.val h)) x hx_ic (List.mem_toFinset.mp hx_cv)
            exact hx_np (List.mem_toFinset.mpr
              (hR.2.2.2.2.2.2.2.2.2.2.1 c_vort hc_vort_mem x (List.mem_toFinset.mp hx_cv) hx_node))
          · exact (Finset.mem_filter.mp h2).2.2
        obtain ⟨z, hzl, hzsfs⟩ := hx_flag
        have hb_sfs : M₀.SameFaceSide C f_vort b :=
          Relation.EqvGen.trans _ z _ hzsfs (hsame_side_offC hxC hzl hlb)
        have hb_notC : ¬ M₀.OnCycle C b := fun hon => by
          obtain ⟨c, hc, hsvc⟩ := honC_sv b hon
          exact hxC ((hmem_C_verts_iff x).mpr ⟨c, hc, (hM₀.lab_eq_of_sameVertex hsvc).trans hlb⟩)
        exact ⟨b, (hid₀_se _ _ hseb).symm.trans ha₀, hb_notC, hb_sfs⟩
  -- Step 10: Depth `(Society.mk (edgeSubsetGraph J E_H) C_verts).depth ≤ d` via Lemma 8.5 & Lemma
  -- 8.6.
  have hDepth : (Society.mk (edgeSubsetGraph J E_H) C_verts).depth ≤ d := by
    let P_ann : Graph := edgeSubsetGraph J (E_H \ c_vort.edges.toFinset)
    let H_vort : Graph := (c_vort.toSociety J).graph
    have hP_val : P_ann.IsValid := edgeSubsetGraph_isValid hS.1 _
    have hH_val : H_vort.IsValid := (Cell.toSociety_isValid hR hc_vort_mem).1
    -- Every adjacency of `P_ann` comes from a real edge `a` off `C` on the `f_vort`-side.
    have hP_flag : ∀ u v, P_ann.adj.Adj u v →
        ∃ a : Fin M₀.F, (edgeId₀ a).isSome ∧ ¬ M₀.OnCycle C a ∧ M₀.SameFaceSide C f_vort a ∧
          M₀.lab a = some u ∧ M₀.lab (M₀.t0 a) = some v := by
      intro u v huv
      rw [edgeSubsetGraph_adj_iff] at huv
      obtain ⟨hne, j, hj_mem, hJoins⟩ := huv
      obtain ⟨hj_H, hj_ncv⟩ := Finset.mem_sdiff.mp hj_mem
      rw [List.mem_toFinset] at hj_ncv
      obtain ⟨_, hcase⟩ := Finset.mem_filter.mp hj_H
      rcases hcase with hcv | ⟨_, hloop, _, _⟩ | ⟨a, ha_id, ha_notC, ha_sfs⟩
      · exact absurd hcv hj_ncv
      · exfalso; rcases hJoins with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne hloop
        · exact hne hloop.symm
      · obtain ⟨_, _, u', v', _, _, _, hl1, hl2, hJ₀⟩ := hid₀_info a j.1 ha_id
        rw [rimAugGraph_edge_orig j.2] at hJ₀
        have ht0_notC : ¬ M₀.OnCycle C (M₀.t0 a) := fun ⟨c, hc, hse⟩ =>
          ha_notC ⟨c, hc, hse.trans (M₀.sameEdge_t0 a).symm⟩
        have ht0_sfs : M₀.SameFaceSide C f_vort (M₀.t0 a) :=
          Relation.EqvGen.trans _ a _ ha_sfs (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
        have ht0_id : edgeId₀ (M₀.t0 a) = some j.1 := (hid₀_se _ _ (M₀.sameEdge_t0 a)).symm.trans ha_id
        rcases hJoins with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hJ₀ with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact ⟨a, by rw [ha_id]; rfl, ha_notC, ha_sfs, h3 ▸ hl1, h4 ▸ hl2⟩
        · exact ⟨M₀.t0 a, by rw [ht0_id]; rfl, ht0_notC, ht0_sfs, h3 ▸ hl2,
            by rw [hM₀.1.t0_t0]; exact h4 ▸ hl1⟩
        · exact ⟨M₀.t0 a, by rw [ht0_id]; rfl, ht0_notC, ht0_sfs, h4 ▸ hl2,
            by rw [hM₀.1.t0_t0]; exact h3 ▸ hl1⟩
        · exact ⟨a, by rw [ha_id]; rfl, ha_notC, ha_sfs, h4 ▸ hl1, h3 ▸ hl2⟩
    -- Build `PlaneAnnulus P_ann H_vort C_verts c_vort.ports`.
    have hf_vort_keep : M₀.SameFaceSide C f_vort f_vort := Relation.EqvGen.refl _
    have hAnn : PlaneAnnulus P_ann H_vort C_verts c_vort.ports :=
      { P_valid := hP_val
        H_valid := hH_val
        O_nodup := hC_verts_nd
        O_lt := hC_verts_lt
        I_nodup := hvort_nd
        I_lt := fun v hv => hvort_vlt v (hvort_psub v hv)
        map := M_in
        map_valid := hM_in
        map_sphere := hχ_in
        outer := f_out
        inner := e_in ⟨f_vort, Or.inl hf_vort_keep⟩
        faces_ne := hf_out_ne f_vort hf_vort_keep
        outer_order := ⟨f_out, M_in.sameFace_refl _, fun i => i.1, fun _ _ h => h,
          fun i => by rw [hf_out_len]; exact hC_verts_len ▸ i.2,
          fun i => hC_verts_lab ⟨i.1, hC_verts_len ▸ i.2⟩⟩
        inner_order := (hunt_in f_vort hf_vort_keep).2.2.2 c_vort.ports happ_fv₀
        P_drawn := fun u v huv => by
          obtain ⟨a, _, _, ha_sfs, hl1, hl2⟩ := hP_flag u v huv
          refine ⟨e_in ⟨a, Or.inl ha_sfs⟩, (hlab_in _).trans hl1, ?_⟩
          have ht0 : (e_in.symm (M_in.t0 (e_in ⟨a, Or.inl ha_sfs⟩))).1 = M₀.t0 a := ht0_in _
          rw [← e_in.apply_symm_apply (M_in.t0 (e_in ⟨a, Or.inl ha_sfs⟩)), hlab_in, ht0]
          exact hl2
        meet_only_I := fun v ⟨u, huv⟩ hv_or => by
          -- `v` is in `c_vort.verts`, and is a node of `R.map`.
          obtain ⟨_, e, he, hJoins⟩ := huv
          simp only [H_vort, Cell.toSociety, List.mem_map] at he
          obtain ⟨j, hj_cv, rfl⟩ := he
          obtain ⟨hjm, h1, h2⟩ := hR.2.2.2.2.2.2.2.1 c_vort hc_vort_mem j hj_cv
          have hv_cv : v ∈ c_vort.verts := by
            rw [List.getD_eq_getElem _ _ hjm] at hJoins
            rcases hJoins with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h1; exact h2
          have hv_node : R.map.IsNode v := by
            rcases hv_or with hvC | ⟨w, hvw⟩
            · obtain ⟨c, hc, hlc⟩ := (hmem_C_verts_iff v).mp hvC
              have hlt_v := hC_verts_lt v hvC
              rcases (hM₀_nodes v).mp ⟨c, hlc⟩ with rfl | hRn
              · omega
              · exact hRn
            · obtain ⟨a, _, _, _, hla, _⟩ := hP_flag v w hvw
              have hlt_v : v < J.n := (hP_val.adj_lt hvw).1
              rcases (hM₀_nodes v).mp ⟨a, hla⟩ with rfl | hRn
              · omega
              · exact hRn
          exact hR.2.2.2.2.2.2.2.2.2.2.1 c_vort hc_vort_mem v hv_cv hv_node }
    -- `P_ann.union H_vort` has the exact same `n` and `adj` as `edgeSubsetGraph J E_H`.
    have h_union_n : (P_ann.union H_vort).n = (edgeSubsetGraph J E_H).n := by
      simp [Graph.union, P_ann, H_vort, Cell.toSociety, edgeSubsetGraph]
    have h_union_adj : (P_ann.union H_vort).adj = (edgeSubsetGraph J E_H).adj := by
      ext u v
      rw [Graph.union_adj_iff, edgeSubsetGraph_adj_iff, edgeSubsetGraph_adj_iff]
      constructor
      · rintro (⟨hne, j, hj, hJ⟩ | ⟨hne, e, he, hJ⟩)
        · exact ⟨hne, j, (Finset.mem_sdiff.mp hj).1, hJ⟩
        · simp only [H_vort, Cell.toSociety, List.mem_map] at he
          obtain ⟨j, hj_cv, rfl⟩ := he
          obtain ⟨hjm, _, _⟩ := hR.2.2.2.2.2.2.2.1 c_vort hc_vort_mem j hj_cv
          rw [List.getD_eq_getElem _ _ hjm] at hJ
          exact ⟨hne, ⟨j, hjm⟩, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjm, Or.inl hj_cv⟩, hJ⟩
      · rintro ⟨hne, j, hjH, hJ⟩
        by_cases hj_cv : j.1 ∈ c_vort.edges
        · right
          refine ⟨hne, J.edge j, ?_, hJ⟩
          simp only [H_vort, Cell.toSociety, List.mem_map]
          exact ⟨j.1, hj_cv, List.getD_eq_getElem _ _ j.2⟩
        · left
          exact ⟨hne, j, Finset.mem_sdiff.mpr ⟨hjH, by simpa using hj_cv⟩, hJ⟩
    -- By minimality of `C` + `Map.crosscut_splits_cycle_side`, no path in `P_ann` joins two distinct `C_verts`.
    have hP_no_cross : ∀ {a b : ℕ}, a ∈ C_verts → b ∈ C_verts → a ≠ b → ¬ P_ann.adj.Reachable a b :=
      fun ha hb hab => no_crosscut_of_min_cycle hM₀ hχ₀ hid₀_se hC_cyc hC_real hC_sep hC_min
        hmem_C_verts_iff hP_flag ha hb hab
    -- Apply `lemma_8_5` and `lemma_8_6`!
    have hSoc_val : (Society.mk (edgeSubsetGraph J E_H) C_verts).IsValid :=
      ⟨edgeSubsetGraph_isValid hS.1 E_H, hC_verts_nd, hC_verts_lt⟩
    rw [lemma_8_5 hSoc_val]
    unfold Society.maxIntervalCut
    refine csSup_le' ?_
    rintro k ⟨A, B, hpart, rfl⟩
    rw [← Graph.minCut_eq_of_adj_eq h_union_n h_union_adj]
    have hP_cut0 : P_ann.minCut A B = 0 := by
      apply Nat.eq_zero_of_le_zero
      have hsep0 : P_ann.SeparatesComponents A B ∅ := by
        refine ⟨Finset.empty_subset _, fun a ha _ b hb _ hreach => ?_⟩
        rw [Finset.sdiff_empty] at ha hb
        have haC : a ∈ C_verts := by
          have := hpart.2.2.2.2.2 ▸ Finset.mem_union_left B ha
          exact List.mem_toFinset.mp this
        have hbC : b ∈ C_verts := by
          have := hpart.2.2.2.2.2 ▸ Finset.mem_union_right A hb
          exact List.mem_toFinset.mp this
        have hab : a ≠ b := fun h => Finset.disjoint_left.mp hpart.2.2.2.2.1 ha (h ▸ hb)
        obtain ⟨q⟩ := hreach
        exact hP_no_cross haC hbC hab ⟨q.map ⟨Subtype.val, fun h => h⟩⟩
      simpa using Graph.minCut_le_of_separatesComponents hsep0
    have h66 := lemma_8_6 hAnn hpart
    rw [hP_cut0, Nat.zero_add] at h66
    exact h66.trans hc_vort_dep
  -- Step 11: Exterior planarity via `M_out` + `NodeMap.addStarInFace` + `labelVertex` + `addMissingNodes`.
  have hExtPlanar : (exteriorWithHub J Ω (Finset.range F₀.n) C_verts W E_H).EmbedsIn 2 True := by
    obtain ⟨M_star, emb_s, hub_in, spoke_in, hM_star, hχ_star, hnodes_star, hlab_star, ht0_star, _,
      _, _, _, hhub_in_none, hhub_in_fresh, hspoke_in_v, _, _, _, _, _⟩ :=
      NodeMap.addStarInFace hM_out hC_len2 hf_in_len hcorner_out_sv
    have hfresh_notNode : ¬ M_star.IsNode (freshHub J) := fun h => by
      obtain ⟨z, hz⟩ := (hnodes_star (freshHub J)).mp h
      have h0 : M₀.IsNode (freshHub J) := ⟨(e_out.symm z).1, by
        rw [← hlab_out (e_out.symm z), Equiv.apply_symm_apply]; exact hz⟩
      rcases (hM₀_nodes (freshHub J)).mp h0 with h1 | h2
      · unfold freshHub at h1; omega
      · have hlt : freshHub J < J.n := hR.2.2.1 (freshHub J) h2
        unfold freshHub at hlt; omega
    let M_ext0 : NodeMap := M_star.labelVertex hub_in (freshHub J)
    have hM_ext0 : M_ext0.IsValid := M_star.labelVertex_isValid hM_star hhub_in_none hfresh_notNode
    have hχ_ext0 : M_ext0.eulerChar = 2 := by change M_star.eulerChar = 2; rw [hχ_star, hχ_out]
    refine embedsIn_sphere_of_adj_nodeMap (exteriorWithHub_isValid hS hC_verts_lt W E_H) hM_ext0 hχ_ext0 ?_
    have hlift_out : ∀ a : Fin M₀.F, (ha : M₀.SameFaceSide C hub a ∨ M₀.OnCycle C a) →
        ∀ u v, M₀.lab a = some u → M₀.lab (M₀.t0 a) = some v →
        ∃ w : Fin M_ext0.F, M_ext0.lab w = some u ∧ M_ext0.lab (M_ext0.t0 w) = some v := by
      intro a ha u v h1 h2
      let z0 : Fin M_star.F := emb_s (e_out ⟨a, ha⟩)
      refine ⟨z0, ?_, ?_⟩
      · rw [NodeMap.labelVertex_lab_of_not_sameVertex (hhub_in_fresh _), hlab_star, hlab_out]
        exact h1
      · change M_ext0.lab (M_star.t0 (emb_s (e_out ⟨a, ha⟩))) = some v
        rw [ht0_star, NodeMap.labelVertex_lab_of_not_sameVertex (hhub_in_fresh _), hlab_star]
        have ht0 := ht0_out ⟨a, ha⟩
        rw [← e_out.apply_symm_apply (M_out.t0 (e_out ⟨a, ha⟩)), hlab_out, ht0]
        exact h2
    -- Every flag on `M₀` is either on the `f_vort`-side, on `C`, or on the `hub`-side.
    have hside_or : ∀ a : Fin M₀.F, ¬ M₀.SameFaceSide C f_vort a → M₀.SameFaceSide C hub a := by
      intro a ha
      have htwo := Map.cycle_two_sides hM₀.1 hχ₀ hC_cyc
      have hc0 := List.getElem_mem hC_cyc.1
      rcases htwo.2.2 (C[0]'hC_cyc.1) hc0 f_vort with hf1 | hf2 <;>
      rcases htwo.2.2 (C[0]'hC_cyc.1) hc0 hub with hh1 | hh2 <;>
      rcases htwo.2.2 (C[0]'hC_cyc.1) hc0 a with ha1 | ha2
      · exact absurd (Relation.EqvGen.trans _ _ _ hf1 (Relation.EqvGen.symm _ _ hh1)) hC_sep
      · exact absurd (Relation.EqvGen.trans _ _ _ hf1 (Relation.EqvGen.symm _ _ hh1)) hC_sep
      · exact absurd (Relation.EqvGen.trans _ _ _ hf1 (Relation.EqvGen.symm _ _ ha1)) ha
      · exact Relation.EqvGen.trans _ _ _ hh2 (Relation.EqvGen.symm _ _ ha2)
      · exact Relation.EqvGen.trans _ _ _ hh1 (Relation.EqvGen.symm _ _ ha1)
      · exact absurd (Relation.EqvGen.trans _ _ _ hf2 (Relation.EqvGen.symm _ _ ha2)) ha
      · exact absurd (Relation.EqvGen.trans _ _ _ hf2 (Relation.EqvGen.symm _ _ hh2)) hC_sep
      · exact absurd (Relation.EqvGen.trans _ _ _ hf2 (Relation.EqvGen.symm _ _ hh2)) hC_sep
    intro u v huv
    obtain ⟨hne, e, he, hJoins⟩ := huv
    simp only [exteriorWithHub, List.mem_append, List.mem_filterMap, List.mem_finRange,
      true_and, List.mem_map] at he
    rcases he with ⟨j, hj⟩ | ⟨c, hc, rfl⟩
    · split_ifs at hj with hcnd
      simp only [Option.some.injEq] at hj
      subst hj
      obtain ⟨hj_nH, _, _⟩ := hcnd
      by_cases hj1 : j.1 < J.m
      · have hj_ncv : j.1 ∉ c_vort.edges := fun hcv =>
          hj_nH (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj1, Or.inl hcv⟩)
        obtain ⟨ic, hic_mem, _⟩ := hR.2.2.2.2.2.2.2.2.1 j.1 hj1
        have hic_ne : ic.1 ≠ R.center := fun h => hj_ncv (by
          have : R.cells[ic] = c_vort := by simp [c_vort, Fin.getElem_fin, h]
          rwa [← this])
        have hnl : (J.edge ⟨j.1, hj1⟩).1 ≠ (J.edge ⟨j.1, hj1⟩).2 := by
          rw [show F₀.edge j = J.edge ⟨j.1, hj1⟩ from rimAugGraph_edge_orig hj1] at hJoins
          rcases hJoins with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hne; exact hne.symm
        obtain ⟨a, ha₀⟩ := hord_cov ic hic_ne ⟨j.1, hj1⟩ hic_mem hnl
        have ha_keep : M₀.SameFaceSide C hub a ∨ M₀.OnCycle C a := by
          by_cases hon : M₀.OnCycle C a
          · exact Or.inr hon
          · left; apply hside_or; intro hsfs
            exact hj_nH (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj1,
              Or.inr (Or.inr ⟨a, ha₀, hon, hsfs⟩)⟩)
        obtain ⟨_, _, u', v', _, _, _, hl1, hl2, hJ₀⟩ := hid₀_info a j.1 ha₀
        have ht0_keep : M₀.SameFaceSide C hub (M₀.t0 a) ∨ M₀.OnCycle C (M₀.t0 a) := by
          rcases ha_keep with h | ⟨c, hc, hse⟩
          · exact Or.inl (Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))))
          · exact Or.inr ⟨c, hc, hse.trans (M₀.sameEdge_t0 _)⟩
        rcases hJoins with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hJ₀ with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact hlift_out _ ha_keep _ _ (h3 ▸ hl1) (h4 ▸ hl2)
        · exact hlift_out _ ht0_keep _ _ (h3 ▸ hl2) (by rw [hM₀.1.t0_t0]; exact h4 ▸ hl1)
        · exact hlift_out _ ht0_keep _ _ (h4 ▸ hl2) (by rw [hM₀.1.t0_t0]; exact h3 ▸ hl1)
        · exact hlift_out _ ha_keep _ _ (h4 ▸ hl1) (h3 ▸ hl2)
      · by_cases hj2 : j.1 < J.m + Ω.length
        · let idx : Fin Ω.length := ⟨j.1 - J.m, by omega⟩
          have hedge : F₀.edge j = (Ω[idx], Ω[(idx.1 + 1) % Ω.length]'(Nat.mod_lt _ (by omega))) := by
            have h1 := rimAugGraph_edge_flagged (J := J) idx.2
            have hj_eq : (⟨J.m + idx.1, by rw [rimAugGraph_m]; omega⟩ : Fin F₀.m) = j :=
              Fin.ext (by dsimp [idx]; omega)
            rwa [hj_eq] at h1
          obtain ⟨a, s, hsv_s, hsf_s, hl1, hl2⟩ := hrim_cov idx
          have ha_sfs : M₀.SameFaceSide C hub a :=
            Relation.EqvGen.trans _ s _
              (Map.sameFaceSide_of_sameVertex_not_on_cycle hM₀.1 hC_cyc hhub_offC hsv_s.symm)
              ((Map.sameFace_iff_eqvGen.mp hsf_s).mono fun _ _ hf => Or.inl hf)
          have ht0_sfs : M₀.SameFaceSide C hub (M₀.t0 a) :=
            Relation.EqvGen.trans _ a _ ha_sfs (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
          rw [hedge] at hJoins
          rcases hJoins with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hlift_out a (Or.inl ha_sfs) _ _ hl1 hl2
          · exact hlift_out (M₀.t0 a) (Or.inl ht0_sfs) _ _ hl2 (by rw [hM₀.1.t0_t0]; exact hl1)
        · have hj_lt : j.1 < J.m + Ω.length + Ω.length := by rw [← rimAugGraph_m]; exact j.2
          let idx : Fin Ω.length := ⟨j.1 - (J.m + Ω.length), by omega⟩
          have hedge : F₀.edge j = (J.n, Ω[idx]) := by
            have h1 := rimAugGraph_edge_hub (J := J) idx.2
            have hj_eq : (⟨J.m + Ω.length + idx.1, by rw [rimAugGraph_m]; omega⟩ : Fin F₀.m) = j :=
              Fin.ext (by dsimp [idx]; omega)
            rwa [hj_eq] at h1
          obtain ⟨a_sp, hsv_sp, hl1, hl2⟩ := hspoke_cov idx
          have ha_sfs : M₀.SameFaceSide C hub a_sp :=
            Map.sameFaceSide_of_sameVertex_not_on_cycle hM₀.1 hC_cyc hhub_offC hsv_sp.symm
          have ht0_sfs : M₀.SameFaceSide C hub (M₀.t0 a_sp) :=
            Relation.EqvGen.trans _ _ _ ha_sfs (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
          rw [hedge] at hJoins
          rcases hJoins with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hlift_out a_sp (Or.inl ha_sfs) _ _ hl1 hl2
          · exact hlift_out (M₀.t0 a_sp) (Or.inl ht0_sfs) _ _ hl2 (by rw [hM₀.1.t0_t0]; exact hl1)
    · -- Fresh hub spoke `(freshHub J, c)` with `c ∈ C_verts`.
      obtain ⟨k, hk_lab⟩ := hC_verts_on_Mout c hc
      have hl1 : M_ext0.lab (spoke_in k) = some (freshHub J) :=
        NodeMap.labelVertex_lab_of_sameVertex (hspoke_in_v k).1.symm
      have hl2 : M_ext0.lab (M_ext0.t0 (spoke_in k)) = some c := by
        have hnsv : ¬ M_star.SameVertex hub_in (M_star.t0 (spoke_in k)) := fun h =>
          hhub_in_fresh _ (h.trans (hspoke_in_v k).2)
        rw [NodeMap.labelVertex_lab_of_not_sameVertex hnsv,
          hM_star.lab_eq_of_sameVertex (hspoke_in_v k).2, hlab_star]
        exact hk_lab
      rcases hJoins with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨spoke_in k, hl1, hl2⟩
      · exact ⟨M_ext0.t0 (spoke_in k), hl2, by rw [hM_ext0.1.t0_t0]; exact hl1⟩
  -- Assemble all 12 conjuncts of `IsPermittedPair`.
  refine ⟨C_verts, E_C, W, E_H, ?_⟩
  rw [isPermittedPair_full_iff hS]
  exact ⟨hCycle, hC_verts_lt, hW_lt, Finset.subset_union_left, hW_off_Ω,
    hEH_ends, hEH_disj, hEH_inc, hDepth, hExtPlanar⟩

end

end MinorDecomp
