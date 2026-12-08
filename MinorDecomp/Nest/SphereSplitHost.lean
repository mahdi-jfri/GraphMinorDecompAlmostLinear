module

public import MinorDecomp.Nest.SplitCellRef
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook
set_option fastArith false

/-!
# Host-Map Construction for Sphere Child-Cylinder Extraction (`SphereSplitHost`)

Builds the cut sphere map `M_c = M.splitSide ... Γ_top f_open`, the child subgraph `H_c`, the
host cylindrical rendition `c_ctr :: ordCells` on `(H_c, Ω_c)`, and the lifted interior
`CellRefinement`s `intRef` (leaving 2-terminal boundary cells unrefined for `buildChildCylinder`),
bundled into `SphereChildHost`.
-/

namespace MinorDecomp

public section

/-- Change only the `face` field of a cell while keeping its `CellRefinement` (whose fields depend
only on `c.ports`). -/
def CellRefinement.withFace {M : NodeMap} {c : Cell} (f : ℕ) (ref : CellRefinement M c) :
    CellRefinement M ⟨c.ports, c.verts, c.edges, f⟩ where
  faceA := ref.faceA
  faceB := ref.faceB
  chord := ref.chord
  faceB_eq_of_ne_two := ref.faceB_eq_of_ne_two
  faceA_ne_faceB_of_two := ref.faceA_ne_faceB_of_two
  port_in_faceA := ref.port_in_faceA
  port_in_faceB := ref.port_in_faceB
  chord_lab := ref.chord_lab
  chord_t0 := ref.chord_t0
  chord_sameFace_faceA := ref.chord_sameFace_faceA
  chord_t2_faceB_of_two := ref.chord_t2_faceB_of_two
  chord_sameEdge_iff := ref.chord_sameEdge_iff
  tri_boundary := ref.tri_boundary
  tri_t2_ne := ref.tri_t2_ne

/-- Cast a `CellRefinement` along a cell equality. -/
def CellRefinement.cast {M : NodeMap} {c₁ c₂ : Cell} (h : c₁ = c₂) (ref : CellRefinement M c₁) :
    CellRefinement M c₂ := h ▸ ref

@[simp] theorem CellRefinement.cast_faceA {M : NodeMap} {c₁ c₂ : Cell} (h : c₁ = c₂)
    (ref : CellRefinement M c₁) : (ref.cast h).faceA = ref.faceA := by subst h; rfl

@[simp] theorem CellRefinement.cast_faceB {M : NodeMap} {c₁ c₂ : Cell} (h : c₁ = c₂)
    (ref : CellRefinement M c₁) : (ref.cast h).faceB = ref.faceB := by subst h; rfl

@[simp] theorem CellRefinement.cast_chord {M : NodeMap} {c₁ c₂ : Cell} (h : c₁ = c₂)
    (ref : CellRefinement M c₁) (a b : ℕ) : (ref.cast h).chord a b = ref.chord a b := by
  subst h; rfl

/-- The vertex-label list of a simple cycle `Γ` whose flags are all labeled is duplicate-free and
matches `Γ.map M.lab = ω.map some`. -/
theorem cycle_nodeList_props {M : NodeMap} (hM : M.IsValid) {Γ : List (Fin M.F)} (hΓ : M.IsCycle Γ)
    (hlab : ∀ c ∈ Γ, ∃ v, M.lab c = some v) :
    let ω : List ℕ := Γ.map fun c => (M.lab c).getD 0
    ω.length = Γ.length ∧
    ω.Nodup ∧
    Γ.map M.lab = ω.map some ∧
    (∀ i : Fin Γ.length, M.lab Γ[i] = some (ω[i.1]'(by simp [ω]))) ∧
    (∀ v, v ∈ ω ↔ ∃ c ∈ Γ, M.lab c = some v) := by
  intro ω
  have hlen : ω.length = Γ.length := List.length_map _
  have hget : ∀ i : Fin Γ.length, M.lab Γ[i] = some (ω[i.1]'(by simp [ω])) := fun i => by
    obtain ⟨v, hv⟩ := hlab Γ[i] (List.getElem_mem i.2)
    have h1 : ω[i.1]'(by simp [ω]) = (M.lab Γ[i]).getD 0 := List.getElem_map _
    rw [h1, hv]; rfl
  have hmap : Γ.map M.lab = ω.map some := by
    apply List.ext_getElem (by simp [ω])
    intro i h1 h2
    have hi : i < Γ.length := by simpa using h1
    simp only [List.getElem_map]
    exact hget ⟨i, hi⟩
  have hnd : ω.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : i.1 < Γ.length := hlen ▸ i.2
    have hj : j.1 < Γ.length := hlen ▸ j.2
    have hl1 := hget ⟨i.1, hi⟩
    have hl2 := hget ⟨j.1, hj⟩
    dsimp only at hij
    have hsv := hM.2.2 _ _ _ hl1 (by simpa [hij] using hl2)
    by_contra hne
    exact hΓ.2.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hne (Fin.ext (Fin.mk.inj h))) hsv
  have hmem : ∀ v, v ∈ ω ↔ ∃ c ∈ Γ, M.lab c = some v := by
    intro v; constructor
    · intro hv
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      have hi' : i < Γ.length := hlen ▸ hi
      exact ⟨Γ[i]'hi', List.getElem_mem hi', hget ⟨i, hi'⟩⟩
    · rintro ⟨c, hc, hlc⟩
      exact List.mem_map.mpr ⟨c, hc, by rw [hlc]; rfl⟩
  exact ⟨hlen, hnd, hmap, hget, hmem⟩

/-- If a simple cycle `D` in `G` has edges covered by `cs` (with pairwise disjoint edge sets) and
meets at least two cells of `cs`, then every cell `cs[k]` containing an edge of `D` contains a
terminal of `cs[k]` on `D.verts`. -/
theorem cycle_hits_port_of_two_cells {G : Graph} {M : NodeMap}
    {cs : List Cell}
    (hcs_edges : ∀ c ∈ cs, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (hcs_edisj : ∀ i j : Fin cs.length, i ≠ j → ∀ e, e ∈ cs[i].edges → e ∉ cs[j].edges)
    (hcs_np : ∀ c ∈ cs, ∀ v ∈ c.verts, M.IsNode v → v ∈ c.ports)
    (hcs_sh : ∀ i j : Fin cs.length, i ≠ j → ∀ v ∈ cs[i].verts, v ∈ cs[j].verts → M.IsNode v)
    {D : Cycle} (hD : D.IsCycleIn G)
    (hD_cov : ∀ e ∈ D.edges, ∃ j : Fin cs.length, e ∈ cs[j].edges)
    (hD_two : ∃ j₁ j₂ : Fin cs.length, j₁ ≠ j₂ ∧
      (∃ e ∈ D.edges, e ∈ cs[j₁].edges) ∧ (∃ e ∈ D.edges, e ∈ cs[j₂].edges))
    {k : Fin cs.length} (he_in : ∃ e ∈ D.edges, e ∈ cs[k].edges) :
    ∃ v ∈ D.verts, v ∈ cs[k].ports := by
  classical
  have hL : 0 < D.verts.length := hD.1
  have hEL : D.edges.length = D.verts.length := hD.2.1
  obtain ⟨e_in, he_inD, he_ink⟩ := he_in
  obtain ⟨r_in, hr_in, hr_in_eq⟩ := List.mem_iff_getElem.mp he_inD
  have hex_out : ∃ r_out : Fin D.edges.length, D.edges[r_out] ∉ cs[k].edges := by
    obtain ⟨j₁, j₂, hj12, ⟨e1, he1D, he1c⟩, ⟨e2, he2D, he2c⟩⟩ := hD_two
    by_cases h1 : k = j₁
    · subst h1
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp he2D
      exact ⟨⟨r, hr⟩, fun h => hcs_edisj k j₂ hj12 _ h he2c⟩
    · obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp he1D
      exact ⟨⟨r, hr⟩, fun h => hcs_edisj k j₁ h1 _ h he1c⟩
  obtain ⟨r_out, hr_out⟩ := hex_out
  let dist := (r_out.1 + D.edges.length - r_in) % D.edges.length
  have hstep : ∀ d, (D.edges[(r_in + d) % D.edges.length]'(Nat.mod_lt _ (by omega)) ∉ cs[k].edges) →
      ∃ t < d,
        D.edges[(r_in + t) % D.edges.length]'(Nat.mod_lt _ (by omega)) ∈ cs[k].edges ∧
        D.edges[(r_in + t + 1) % D.edges.length]'(Nat.mod_lt _ (by omega)) ∉ cs[k].edges := by
    intro d
    induction d with
    | zero =>
      intro hout
      have h0 : (r_in + 0) % D.edges.length = r_in := by rw [Nat.add_zero, Nat.mod_eq_of_lt hr_in]
      have hmem0 : D.edges[(r_in + 0) % D.edges.length]'(Nat.mod_lt _ (by omega)) ∈ cs[k].edges := by
        have heq : D.edges[(r_in + 0) % D.edges.length]'(Nat.mod_lt _ (by omega)) = e_in := by
          rw [← hr_in_eq]; congr 1
        exact heq.symm ▸ he_ink
      exact (hout hmem0).elim
    | succ d ih =>
      intro hout
      by_cases hd : D.edges[(r_in + d) % D.edges.length]'(Nat.mod_lt _ (by omega)) ∈ cs[k].edges
      · exact ⟨d, by omega, hd, by simpa [Nat.add_assoc] using hout⟩
      · obtain ⟨t, ht, h1, h2⟩ := ih hd
        exact ⟨t, by omega, h1, h2⟩
  have hdist_eq : (r_in + dist) % D.edges.length = r_out.1 := by
    dsimp only [dist]
    rw [Nat.add_mod_mod]
    have h1 : r_in + (r_out.1 + D.edges.length - r_in) = r_out.1 + D.edges.length := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt r_out.2]
  obtain ⟨t, _, ht_in, ht_out⟩ := hstep dist (by simpa [hdist_eq] using hr_out)
  let p1 : Fin D.edges.length := ⟨(r_in + t) % D.edges.length, Nat.mod_lt _ (by omega)⟩
  let p2 : Fin D.edges.length := ⟨(r_in + t + 1) % D.edges.length, Nat.mod_lt _ (by omega)⟩
  obtain ⟨j2, hj2⟩ := hD_cov D.edges[p2] (List.getElem_mem p2.2)
  have hne_kj2 : k ≠ j2 := fun h => ht_out (h ▸ hj2)
  let vidx : Fin D.verts.length := ⟨(p1.1 + 1) % D.verts.length, Nat.mod_lt _ hL⟩
  have hp2_eq : p2.1 = vidx.1 := by
    dsimp only [p2, vidx, p1]
    rw [hEL, Nat.mod_add_mod]
  have hJ1 := hD.edge_joins p1
  have hJ2 := hD.edge_joins p2
  obtain ⟨hlt1, hv1a, hv1b⟩ := hcs_edges _ (List.getElem_mem k.2) _ ht_in
  obtain ⟨hlt2, hv2a, hv2b⟩ := hcs_edges _ (List.getElem_mem j2.2) _ hj2
  have hv_in_k : D.verts[vidx] ∈ cs[k].verts := by
    have h1 : G.edge ⟨D.edges[p1], hD.edge_lt p1⟩ = G.edge ⟨D.edges[p1], hlt1⟩ := rfl
    rw [h1] at hJ1
    rcases hJ1 with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact h ▸ hv1b; exact h ▸ hv1a]
  have hv_in_j2 : D.verts[vidx] ∈ cs[j2].verts := by
    have h2 : G.edge ⟨D.edges[p2], hD.edge_lt p2⟩ = G.edge ⟨D.edges[p2], hlt2⟩ := rfl
    rw [h2] at hJ2
    have hveq : D.verts[p2.1]'(hEL ▸ p2.2) = D.verts[vidx] := by congr 1
    rw [hveq] at hJ2
    rcases hJ2 with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact h ▸ hv2a; exact h ▸ hv2b]
  exact ⟨D.verts[vidx], List.getElem_mem vidx.2,
    hcs_np _ (List.getElem_mem k.2) _ hv_in_k (hcs_sh k j2 hne_kj2 _ hv_in_k hv_in_j2)⟩

/-- If a 2-terminal cell `c` with `ref : CellRefinement M c` has `faceA` on
`onChosenSide M.toMap Γ side` and `faceB` NOT on `onChosenSide M.toMap Γ side`, then every terminal
of `c` is a label on `Γ`. -/
theorem twoPort_split_ports_on_cycle {M : NodeMap} (hM : M.IsValid)
    {Γ : List (Fin M.F)} (hΓ : M.IsCycle Γ) {side : Fin M.F}
    {c : Cell} (hnd : c.ports.Nodup) (h2 : c.ports.length = 2) (ref : CellRefinement M c)
    (hA : onChosenSide M.toMap Γ side ref.faceA)
    (hnotB : ¬ onChosenSide M.toMap Γ side ref.faceB) :
    ∀ p ∈ c.ports, ∃ z ∈ Γ, M.lab z = some p := by
  rcases hp : c.ports with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · simp [hp] at h2
  · simp [hp] at h2
  · have hab : a ≠ b := by simpa [hp] using hnd
    have ha : a ∈ c.ports := by simp [hp]
    have hb : b ∈ c.ports := by simp [hp]
    have hch_in : onChosenSide M.toMap Γ side (ref.chord a b) :=
      (Map.onChosenSide_of_sameFace (ref.chord_sameFace_faceA a ha b hb hab)).mpr hA
    have ht2_out : ¬ onChosenSide M.toMap Γ side (M.t2 (ref.chord a b)) := fun h =>
      hnotB ((Map.onChosenSide_of_sameFace (ref.chord_t2_faceB_of_two h2 a ha b hb hab)).mp h)
    have hon : M.OnCycle Γ (ref.chord a b) := by
      by_contra hnot
      exact ht2_out (Relation.EqvGen.trans _ (ref.chord a b) _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot⟩))) hch_in)
    obtain ⟨z, hzΓ, hse⟩ := hon
    obtain ⟨hlab_a, hlab_b⟩ := ref.chord_lab a ha b hb hab
    have hlab_on : ∀ u : Fin M.F, M.SameVertex z u ∨ M.SameVertex (M.t0 z) u →
        ∀ v, M.lab u = some v → ∃ w ∈ Γ, M.lab w = some v := by
      intro u hu v hlu
      rcases hu with h1 | h2'
      · exact ⟨z, hzΓ, (hM.lab_eq_of_sameVertex h1).trans hlu⟩
      · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hzΓ
        have hnext := hΓ.2.2.2 ⟨idx, hidx⟩
        exact ⟨Γ[(idx + 1) % Γ.length]'(Nat.mod_lt _ hΓ.1), List.getElem_mem _,
          (hM.lab_eq_of_sameVertex (hnext.symm.trans h2')).trans hlu⟩
    have hmem_ab : ∀ x, M.SameEdge z x → ∀ v, M.lab x = some v → ∃ w ∈ Γ, M.lab w = some v := by
      intro x hsex v hlx
      rcases (M.toMap.sameEdge_iff hM.1).mp hsex with rfl | rfl | rfl | rfl
      · exact hlab_on _ (Or.inl (M.toMap.sameVertex_refl _)) v hlx
      · exact hlab_on _ (Or.inr (M.toMap.sameVertex_refl _)) v hlx
      · exact hlab_on _ (Or.inl (M.toMap.sameVertex_t2 _)) v hlx
      · exact hlab_on _ (Or.inr (by rw [hM.1.t0_t2]; exact M.toMap.sameVertex_t2 _)) v hlx
    intro p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact hmem_ab _ hse p hlab_a
    · exact hmem_ab _ (hse.trans (M.toMap.sameEdge_t0 _)) p hlab_b
  · simp [hp] at h2

/-- Bundled cut sphere map, host cylindrical rendition, and lifted interior `CellRefinement`s
produced by `buildSphereChildHost`. -/
structure SphereChildHost (G : Graph) {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    (f_open : Fin M.F) (surfCells : List Cell) (cellFace : Fin surfCells.length → Fin M.F)
    (isRef : Fin surfCells.length → Bool)
    (refs : ∀ k : Fin surfCells.length, isRef k = true → CellRefinement M surfCells[k])
    (Γ_top : List (Fin M.F)) (hΓtop_cyc : M.IsCycle Γ_top)
    (V_ctr E_ctr : List ℕ) (revBdry : Bool) where
  H_c : Subgraph
  Ω_c : List ℕ
  c_ctr : Cell
  ordCells : List Cell
  origK : Fin ordCells.length → Fin surfCells.length
  isInt : Fin ordCells.length → Bool
  intRef : ∀ j : Fin ordCells.length, isInt j = true →
    CellRefinement (M.splitSide hM hχ Γ_top hΓtop_cyc f_open) ordCells[j]
  hH_sub : H_c.IsSubgraphOf G
  hΩ_eq : Ω_c = if revBdry then (Γ_top.map fun c => (M.lab c).getD 0).reverse
                 else Γ_top.map fun c => (M.lab c).getD 0
  hΩ_nd : Ω_c.Nodup
  hΩ_sub : ∀ v ∈ Ω_c, v ∈ H_c.verts
  hc_ctr_face : c_ctr.face = (M.toMap.splitIn hM.1 hχ Γ_top hΓtop_cyc f_open f_open (Or.inl (Relation.EqvGen.refl _))).1
  hc_ctr_verts : c_ctr.verts = V_ctr
  hc_ctr_edges : c_ctr.edges = E_ctr
  hR_host : (Rendition.mk (M.splitSide hM hχ Γ_top hΓtop_cyc f_open)
    (M.toMap.splitBdryFlag hM.1 hχ Γ_top hΓtop_cyc f_open).1 (c_ctr :: ordCells) 0).IsRenditionOn
    G H_c.verts H_c.edges Ω_c
  hord_le3 : ∀ c ∈ ordCells, c.ports.length ≤ 3
  hbdry_two : ∀ j : Fin ordCells.length, isInt j = false → ordCells[j].ports.length = 2
  horigK_in : ∀ j : Fin ordCells.length, onChosenSide M.toMap Γ_top f_open (cellFace (origK j))
  horigK_inj : Function.Injective origK
  horigK_surj : ∀ k : Fin surfCells.length, onChosenSide M.toMap Γ_top f_open (cellFace k) →
    ∃ j : Fin ordCells.length, origK j = k
  hord_get : ∀ j : Fin ordCells.length,
    ordCells[j] = ⟨surfCells[origK j].ports, surfCells[origK j].verts, surfCells[origK j].edges,
      (M.toMap.splitIn hM.1 hχ Γ_top hΓtop_cyc f_open (cellFace (origK j)) (Or.inl (horigK_in j))).1⟩
  hisInt_iff : ∀ j : Fin ordCells.length, isInt j = true ↔
    ∃ hr : isRef (origK j) = true, onChosenSide M.toMap Γ_top f_open (refs (origK j) hr).faceB
  hint_faceA : ∀ (j : Fin ordCells.length) (hj : isInt j = true)
    (hfk : ordCells[j].face < (M.splitSide hM hχ Γ_top hΓtop_cyc f_open).F),
    (M.splitSide hM hχ Γ_top hΓtop_cyc f_open).SameFace (intRef j hj).faceA ⟨ordCells[j].face, hfk⟩
  hint_ne_outer : ∀ (j : Fin ordCells.length) (hj : isInt j = true),
    ¬ (M.splitSide hM hχ Γ_top hΓtop_cyc f_open).SameFace (intRef j hj).faceA
      (M.toMap.splitBdryFlag hM.1 hχ Γ_top hΓtop_cyc f_open) ∧
    ¬ (M.splitSide hM hχ Γ_top hΓtop_cyc f_open).SameFace (intRef j hj).faceB
      (M.toMap.splitBdryFlag hM.1 hχ Γ_top hΓtop_cyc f_open)
  hint_ne_center : ∀ (j : Fin ordCells.length) (hj : isInt j = true),
    ¬ (M.splitSide hM hχ Γ_top hΓtop_cyc f_open).SameFace (intRef j hj).faceA
      (M.toMap.splitIn hM.1 hχ Γ_top hΓtop_cyc f_open f_open (Or.inl (Relation.EqvGen.refl _))) ∧
    ¬ (M.splitSide hM hχ Γ_top hΓtop_cyc f_open).SameFace (intRef j hj).faceB
      (M.toMap.splitIn hM.1 hχ Γ_top hΓtop_cyc f_open f_open (Or.inl (Relation.EqvGen.refl _)))
  hint_ne_bdry : ∀ (j₁ : Fin ordCells.length) (hj₁ : isInt j₁ = true)
    (j₂ : Fin ordCells.length), isInt j₂ = false →
    ∀ (hfj₂ : ordCells[j₂].face < (M.splitSide hM hχ Γ_top hΓtop_cyc f_open).F),
    ¬ (M.splitSide hM hχ Γ_top hΓtop_cyc f_open).SameFace ⟨ordCells[j₂].face, hfj₂⟩ (intRef j₁ hj₁).faceA ∧
    ¬ (M.splitSide hM hχ Γ_top hΓtop_cyc f_open).SameFace ⟨ordCells[j₂].face, hfj₂⟩ (intRef j₁ hj₁).faceB
  hint_faces_disj : ∀ (j₁ j₂ : Fin ordCells.length) (hj₁ : isInt j₁ = true) (hj₂ : isInt j₂ = true),
    j₁ ≠ j₂ →
      ¬ (M.splitSide hM hχ Γ_top hΓtop_cyc f_open).SameFace (intRef j₁ hj₁).faceA (intRef j₂ hj₂).faceA ∧
      ¬ (M.splitSide hM hχ Γ_top hΓtop_cyc f_open).SameFace (intRef j₁ hj₁).faceA (intRef j₂ hj₂).faceB ∧
      ¬ (M.splitSide hM hχ Γ_top hΓtop_cyc f_open).SameFace (intRef j₁ hj₁).faceB (intRef j₂ hj₂).faceA ∧
      ¬ (M.splitSide hM hχ Γ_top hΓtop_cyc f_open).SameFace (intRef j₁ hj₁).faceB (intRef j₂ hj₂).faceB
  hint_chords_disj : ∀ (j₁ j₂ : Fin ordCells.length) (hj₁ : isInt j₁ = true) (hj₂ : isInt j₂ = true),
    j₁ ≠ j₂ →
    ∀ a ∈ ordCells[j₁].ports, ∀ b ∈ ordCells[j₁].ports, a ≠ b →
    ∀ a' ∈ ordCells[j₂].ports, ∀ b' ∈ ordCells[j₂].ports, a' ≠ b' →
      ¬ (M.splitSide hM hχ Γ_top hΓtop_cyc f_open).SameEdge ((intRef j₁ hj₁).chord a b) ((intRef j₂ hj₂).chord a' b')
  hint_chord_eq : ∀ (j : Fin ordCells.length) (hj : isInt j = true) (hr : isRef (origK j) = true),
    ∀ a ∈ surfCells[origK j].ports, ∀ b ∈ surfCells[origK j].ports, a ≠ b →
      ∃ hch_in : onChosenSide M.toMap Γ_top f_open ((refs (origK j) hr).chord a b),
        (intRef j hj).chord a b =
          M.toMap.splitIn hM.1 hχ Γ_top hΓtop_cyc f_open ((refs (origK j) hr).chord a b) (Or.inl hch_in)
  hH_verts : ∀ v, v ∈ H_c.verts ↔
    (∃ z : Fin M.F, (onChosenSide M.toMap Γ_top f_open z ∨ M.OnCycle Γ_top z) ∧ M.lab z = some v) ∨
    v ∈ V_ctr ∨
    ∃ k : Fin surfCells.length, onChosenSide M.toMap Γ_top f_open (cellFace k) ∧ v ∈ surfCells[k].verts
  hH_edges : ∀ e, e ∈ H_c.edges ↔
    e ∈ E_ctr ∨
    ∃ k : Fin surfCells.length, onChosenSide M.toMap Γ_top f_open (cellFace k) ∧ e ∈ surfCells[k].edges

/-- Step 1 of child-cylinder extraction: build `SphereChildHost` from `M`, `f_open`, `Γ_top`,
`surfCells`, and the center cell `(ports_ctr, V_ctr, E_ctr)`. -/
theorem buildSphereChildHost {G : Graph} {M : NodeMap}
    (hM : M.IsValid) (hχ : M.eulerChar = 2)
    (f_open : Fin M.F)
    (hM_nodes_lt : ∀ v, M.IsNode v → v < G.n)
    (surfCells : List Cell)
    (cellFace : Fin surfCells.length → Fin M.F)
    (isRef : Fin surfCells.length → Bool)
    (refs : ∀ k : Fin surfCells.length, isRef k = true → CellRefinement M surfCells[k])
    (hcell_faceA : ∀ (k : Fin surfCells.length) (hk : isRef k = true), (refs k hk).faceA = cellFace k)
    (hcell_ord : ∀ c ∈ surfCells, c.ports.length ≤ 3)
    (hcell_nd : ∀ c ∈ surfCells, c.ports.Nodup ∧ (∀ v ∈ c.ports, v ∈ c.verts) ∧ (∀ v ∈ c.verts, v < G.n))
    (hcell_bdry : ∀ k : Fin surfCells.length, isRef k = false →
      surfCells[k].ports.length = 2 ∧ M.AppearsAround (cellFace k) surfCells[k].ports)
    (hcell_faces_disj : ∀ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ →
      ¬ M.SameFace (cellFace k₁) (cellFace k₂) ∧
      (∀ h₁ : isRef k₁ = true, ¬ M.SameFace (refs k₁ h₁).faceB (cellFace k₂)) ∧
      (∀ h₂ : isRef k₂ = true, ¬ M.SameFace (cellFace k₁) (refs k₂ h₂).faceB) ∧
      (∀ (h₁ : isRef k₁ = true) (h₂ : isRef k₂ = true), ¬ M.SameFace (refs k₁ h₁).faceB (refs k₂ h₂).faceB))
    (hcell_ne_open : ∀ k : Fin surfCells.length,
      ¬ M.SameFace (cellFace k) f_open ∧
      (∀ hk : isRef k = true, ¬ M.SameFace (refs k hk).faceB f_open))
    (hcell_chords_disj : ∀ (k₁ k₂ : Fin surfCells.length) (h₁ : isRef k₁ = true) (h₂ : isRef k₂ = true),
      k₁ ≠ k₂ →
      ∀ a ∈ surfCells[k₁].ports, ∀ b ∈ surfCells[k₁].ports, a ≠ b →
      ∀ a' ∈ surfCells[k₂].ports, ∀ b' ∈ surfCells[k₂].ports, a' ≠ b' →
        ¬ M.SameEdge ((refs k₁ h₁).chord a b) ((refs k₂ h₂).chord a' b'))
    (hcell_edges : ∀ c ∈ surfCells, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (hcell_edisj : ∀ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ → ∀ e, e ∈ surfCells[k₁].edges → e ∉ surfCells[k₂].edges)
    (hcell_np : ∀ c ∈ surfCells, ∀ v ∈ c.verts, M.IsNode v → v ∈ c.ports)
    (hcell_sh : ∀ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ →
      ∀ v ∈ surfCells[k₁].verts, v ∈ surfCells[k₂].verts → M.IsNode v)
    (ports_ctr V_ctr E_ctr : List ℕ)
    (hctr_nd : ports_ctr.Nodup)
    (hctr_ports_sub : ∀ v ∈ ports_ctr, v ∈ V_ctr)
    (hctr_V_lt : ∀ v ∈ V_ctr, v < G.n)
    (hctr_app : M.AppearsAround f_open ports_ctr)
    (hctr_edges : ∀ e ∈ E_ctr, ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ V_ctr ∧ (G.edge ⟨e, h⟩).2 ∈ V_ctr)
    (hctr_edisj : ∀ e ∈ E_ctr, ∀ c ∈ surfCells, e ∉ c.edges)
    (hctr_np : ∀ v ∈ V_ctr, M.IsNode v → v ∈ ports_ctr)
    (hctr_meet_surf : ∀ c ∈ surfCells, ∀ v ∈ V_ctr, v ∈ c.verts → v ∈ ports_ctr)
    (Γ_top : List (Fin M.F))
    (hΓtop_cyc : M.IsCycle Γ_top)
    (hΓtop_lab : ∀ c ∈ Γ_top, ∃ v, M.lab c = some v)
    (revBdry : Bool) :
    Nonempty (SphereChildHost G hM hχ f_open surfCells cellFace isRef refs Γ_top hΓtop_cyc V_ctr E_ctr revBdry) := by
  classical
  let M_c : NodeMap := M.splitSide hM hχ Γ_top hΓtop_cyc f_open
  have hMc_val : M_c.IsValid := NodeMap.splitSide_isValid hM hχ hΓtop_cyc
  have hMc_chi : M_c.eulerChar = 2 := NodeMap.splitSide_eulerChar_eq_two hM hχ hΓtop_cyc
  let outer_c : Fin M_c.F := M.toMap.splitBdryFlag hM.1 hχ Γ_top hΓtop_cyc f_open
  have hopen_in : onChosenSide M.toMap Γ_top f_open f_open := Relation.EqvGen.refl _
  let center_c : Fin M_c.F := M.toMap.splitIn hM.1 hχ Γ_top hΓtop_cyc f_open f_open (Or.inl hopen_in)
  let Ω_raw : List ℕ := Γ_top.map fun c => (M.lab c).getD 0
  obtain ⟨hΩ_len, hΩ_raw_nd, _, hΩ_get, hΩ_mem⟩ := cycle_nodeList_props hM hΓtop_cyc hΓtop_lab
  let Ω_c : List ℕ := if revBdry then Ω_raw.reverse else Ω_raw
  have hΩ_nd : Ω_c.Nodup := by dsimp only [Ω_c]; split_ifs; exact List.nodup_reverse.mpr hΩ_raw_nd; exact hΩ_raw_nd
  have houter_app : M_c.AppearsAround outer_c Ω_c := by
    have hraw : M_c.AppearsAround outer_c Ω_raw :=
      NodeMap.splitSide_appearsAround_bdry hM hχ hΓtop_cyc Ω_raw hΩ_len hΩ_get
    dsimp only [Ω_c]; split_ifs
    · exact hMc_val.appearsAround_reverse_iff.mpr hraw
    · exact hraw
  let keepIdx : List (Fin surfCells.length) :=
    (List.finRange surfCells.length).filter fun k =>
      decide (onChosenSide M.toMap Γ_top f_open (cellFace k))
  have hkeep_nd : keepIdx.Nodup := List.Nodup.filter _ (List.nodup_finRange _)
  have hkeep_mem : ∀ k : Fin surfCells.length,
      k ∈ keepIdx ↔ onChosenSide M.toMap Γ_top f_open (cellFace k) := by
    intro k; simp [keepIdx]
  let ordCells : List Cell :=
    keepIdx.pmap (fun k hk =>
      let fk := M.toMap.splitIn hM.1 hχ Γ_top hΓtop_cyc f_open (cellFace k) (Or.inl ((hkeep_mem k).mp hk))
      ⟨surfCells[k].ports, surfCells[k].verts, surfCells[k].edges, fk.1⟩) (fun _ h => h)
  have hord_len : ordCells.length = keepIdx.length := List.length_pmap
  let origK (j : Fin ordCells.length) : Fin surfCells.length := keepIdx[j.1]'(hord_len ▸ j.2)
  have horigK_in : ∀ j : Fin ordCells.length, onChosenSide M.toMap Γ_top f_open (cellFace (origK j)) :=
    fun j => (hkeep_mem _).mp (List.getElem_mem (hord_len ▸ j.2))
  have horigK_inj : Function.Injective origK := fun j₁ j₂ heq =>
    Fin.ext ((List.Nodup.getElem_inj_iff hkeep_nd).mp heq)
  have horigK_surj : ∀ k : Fin surfCells.length, onChosenSide M.toMap Γ_top f_open (cellFace k) →
      ∃ j : Fin ordCells.length, origK j = k := by
    intro k hkin
    obtain ⟨j, hj, hkeq⟩ := List.mem_iff_getElem.mp ((hkeep_mem k).mpr hkin)
    exact ⟨⟨j, hord_len.symm ▸ hj⟩, hkeq⟩
  have hord_get : ∀ j : Fin ordCells.length,
      ordCells[j] = ⟨surfCells[origK j].ports, surfCells[origK j].verts, surfCells[origK j].edges,
        (M.toMap.splitIn hM.1 hχ Γ_top hΓtop_cyc f_open (cellFace (origK j)) (Or.inl (horigK_in j))).1⟩ :=
    fun j => List.getElem_pmap ..
  have hord_face_eq : ∀ (j : Fin ordCells.length) (hfk : ordCells[j].face < M_c.F),
      (⟨ordCells[j].face, hfk⟩ : Fin M_c.F) =
        M.toMap.splitIn hM.1 hχ Γ_top hΓtop_cyc f_open (cellFace (origK j)) (Or.inl (horigK_in j)) :=
    fun j hfk => Fin.ext (congrArg Cell.face (hord_get j))
  let c_ctr : Cell := ⟨ports_ctr, V_ctr, E_ctr, center_c.1⟩
  let H_c : Subgraph :=
    { verts := {v | M_c.IsNode v ∨ v ∈ V_ctr ∨ ∃ c ∈ ordCells, v ∈ c.verts}
      edges := {e | e ∈ E_ctr ∨ ∃ c ∈ ordCells, e ∈ c.edges} }
  have hMc_node : ∀ v, M_c.IsNode v ↔
      ∃ z : Fin M.F, (onChosenSide M.toMap Γ_top f_open z ∨ M.OnCycle Γ_top z) ∧ M.lab z = some v :=
    NodeMap.splitSide_isNode_iff hM hχ hΓtop_cyc
  have hH_verts_iff : ∀ v, v ∈ H_c.verts ↔
      (∃ z : Fin M.F, (onChosenSide M.toMap Γ_top f_open z ∨ M.OnCycle Γ_top z) ∧ M.lab z = some v) ∨
      v ∈ V_ctr ∨
      ∃ k : Fin surfCells.length, onChosenSide M.toMap Γ_top f_open (cellFace k) ∧ v ∈ surfCells[k].verts := by
    intro v; simp only [H_c, Set.mem_ofPred_eq, hMc_node]
    refine or_congr_right (or_congr_right ⟨?_, ?_⟩)
    · rintro ⟨c, hc, hvc⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
      refine ⟨origK ⟨j, hj⟩, horigK_in ⟨j, hj⟩, ?_⟩
      have hv' := hord_get ⟨j, hj⟩; simp only [Fin.getElem_fin] at hv'
      rwa [hv'] at hvc
    · rintro ⟨k, hkin, hvk⟩
      obtain ⟨j, rfl⟩ := horigK_surj k hkin
      refine ⟨ordCells[j], List.getElem_mem j.2, ?_⟩
      rw [hord_get j]; exact hvk
  have hH_edges_iff : ∀ e, e ∈ H_c.edges ↔
      e ∈ E_ctr ∨
      ∃ k : Fin surfCells.length, onChosenSide M.toMap Γ_top f_open (cellFace k) ∧ e ∈ surfCells[k].edges := by
    intro e; simp only [H_c, Set.mem_ofPred_eq]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨c, hc, hec⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
      refine ⟨origK ⟨j, hj⟩, horigK_in ⟨j, hj⟩, ?_⟩
      have he' := hord_get ⟨j, hj⟩; simp only [Fin.getElem_fin] at he'
      rwa [he'] at hec
    · rintro ⟨k, hkin, hek⟩
      obtain ⟨j, rfl⟩ := horigK_surj k hkin
      refine ⟨ordCells[j], List.getElem_mem j.2, ?_⟩
      rw [hord_get j]; exact hek
  have hH_sub : H_c.IsSubgraphOf G := by
    refine ⟨?_, ?_⟩
    · intro v hv
      rcases (hH_verts_iff v).mp hv with ⟨z, _, hlz⟩ | hvC | ⟨k, _, hvk⟩
      · exact hM_nodes_lt v ⟨z, hlz⟩
      · exact hctr_V_lt v hvC
      · exact (hcell_nd _ (List.getElem_mem k.2)).2.2 v hvk
    · intro e he
      rcases he with heC | ⟨c, hc, hec⟩
      · obtain ⟨hlt, h1, h2⟩ := hctr_edges e heC
        exact ⟨hlt, Or.inr (Or.inl h1), Or.inr (Or.inl h2)⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
        have hgetj := hord_get ⟨j, hj⟩; simp only [Fin.getElem_fin] at hgetj
        have he_orig : e ∈ surfCells[origK ⟨j, hj⟩].edges := by rwa [hgetj] at hec
        obtain ⟨hlt, h1, h2⟩ := hcell_edges _ (List.getElem_mem (origK ⟨j, hj⟩).2) e he_orig
        exact ⟨hlt, Or.inr (Or.inr ⟨ordCells[j]'hj, List.getElem_mem hj, by rw [hgetj]; exact h1⟩),
          Or.inr (Or.inr ⟨ordCells[j]'hj, List.getElem_mem hj, by rw [hgetj]; exact h2⟩)⟩
  have hΩ_sub : ∀ v ∈ Ω_c, v ∈ H_c.verts := fun v hv => by
    have hv_raw : v ∈ Ω_raw := by dsimp only [Ω_c] at hv; split_ifs at hv; exact List.mem_reverse.mp hv; exact hv
    obtain ⟨c, hc, hlc⟩ := (hΩ_mem v).mp hv_raw
    exact Or.inl ((hMc_node v).mpr ⟨c, Or.inr ⟨c, hc, M.toMap.sameEdge_refl c⟩, hlc⟩)
  have hport_Mc_node : ∀ j : Fin ordCells.length, ∀ p ∈ surfCells[origK j].ports, M_c.IsNode p := by
    intro j p hp
    have hsf : ∃ z : Fin M.F, M.SameFace (cellFace (origK j)) z ∧ M.lab z = some p := by
      by_cases hr : isRef (origK j) = true
      · obtain ⟨z, hfz, hlz⟩ := (refs (origK j) hr).port_in_faceA p hp
        exact ⟨z, (hcell_faceA (origK j) hr ▸ hfz).symm, hlz⟩
      · obtain ⟨_, happ⟩ := hcell_bdry (origK j) (Bool.eq_false_iff.mpr hr)
        obtain ⟨r, hfr, pos, _, _, hlab⟩ := happ
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hp
        exact ⟨M.faceStep^[pos ⟨idx, hidx⟩] r, hfr.trans (M.toMap.sameFace_faceStep_iterate r _), hlab ⟨idx, hidx⟩⟩
    obtain ⟨z, hfz, hlz⟩ := hsf
    exact (hMc_node p).mpr ⟨z, Or.inl ((Map.onChosenSide_of_sameFace hfz).mp (horigK_in j)), hlz⟩
  have hctr_port_Mc_node : ∀ p ∈ ports_ctr, M_c.IsNode p := by
    intro p hp
    obtain ⟨r, hfr, pos, _, _, hlab⟩ := hctr_app
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hp
    exact (hMc_node _).mpr ⟨M.faceStep^[pos ⟨idx, hidx⟩] r,
      Or.inl ((Map.onChosenSide_of_sameFace (hfr.trans (M.toMap.sameFace_faceStep_iterate r _))).mp hopen_in),
      hlab ⟨idx, hidx⟩⟩
  have hcons0 : ∀ (i : Fin (c_ctr :: ordCells).length), i.1 = 0 → (c_ctr :: ordCells)[i] = c_ctr := by
    rintro ⟨n, hn⟩ h; dsimp only at h; subst h; rfl
  have hconsS : ∀ (i : Fin (c_ctr :: ordCells).length) (j : ℕ) (hj : j < ordCells.length),
      i.1 = j + 1 → (c_ctr :: ordCells)[i] = ordCells[j]'hj := by
    rintro ⟨n, hn⟩ j hj h; dsimp only at h; subst h; rfl
  have hR_host : (Rendition.mk M_c outer_c.1 (c_ctr :: ordCells) 0).IsRenditionOn G H_c.verts H_c.edges Ω_c := by
    refine ⟨hMc_val, hMc_chi, fun v hv => Or.inl hv, ⟨outer_c.2, houter_app⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc_ord
      · exact ⟨hctr_nd, hctr_ports_sub, fun v hv => Or.inr (Or.inl hv), center_c.2,
          NodeMap.splitSide_appearsAround_inSide hM hχ hΓtop_cyc hopen_in hctr_app⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc_ord
        have hgetj := hord_get ⟨j, hj⟩; simp only [Fin.getElem_fin] at hgetj
        have hndj := hcell_nd _ (List.getElem_mem (origK ⟨j, hj⟩).2)
        have hfj_lt : (ordCells[j]'hj).face < M_c.F := by rw [hgetj]; exact (M.toMap.splitIn ..).2
        refine ⟨by rw [hgetj]; exact hndj.1, by rw [hgetj]; exact hndj.2.1,
          fun v hv => Or.inr (Or.inr ⟨ordCells[j]'hj, List.getElem_mem hj, hv⟩), hfj_lt, ?_⟩
        have hfe := hord_face_eq ⟨j, hj⟩ hfj_lt; simp only [Fin.getElem_fin] at hfe
        rw [hfe, congrArg Cell.ports hgetj]
        by_cases hr : isRef (origK ⟨j, hj⟩) = true
        · have hA_eq := hcell_faceA (origK ⟨j, hj⟩) hr
          have hA_in : onChosenSide M.toMap Γ_top f_open (refs (origK ⟨j, hj⟩) hr).faceA := hA_eq.symm ▸ horigK_in ⟨j, hj⟩
          have happ := NodeMap.splitSide_cell_appearsAround hM hχ hΓtop_cyc (refs (origK ⟨j, hj⟩) hr)
            (hcell_ord _ (List.getElem_mem (origK ⟨j, hj⟩).2)) hndj.1 hA_in
          have hfeq : M.toMap.splitIn hM.1 hχ Γ_top hΓtop_cyc f_open (refs (origK ⟨j, hj⟩) hr).faceA (Or.inl hA_in) =
              M.toMap.splitIn hM.1 hχ Γ_top hΓtop_cyc f_open (cellFace (origK ⟨j, hj⟩)) (Or.inl (horigK_in ⟨j, hj⟩)) :=
            Map.splitOut_injective hM.1 hχ hΓtop_cyc (by rw [Map.splitOut_splitIn, Map.splitOut_splitIn]; exact hA_eq)
          exact hfeq ▸ happ
        · exact NodeMap.splitSide_appearsAround_inSide hM hχ hΓtop_cyc (horigK_in ⟨j, hj⟩)
            (hcell_bdry (origK ⟨j, hj⟩) (Bool.eq_false_iff.mpr hr)).2
    · intro c hc hcf ho hsf
      have ho_eq : (⟨outer_c.1, ho⟩ : Fin M_c.F) = outer_c := Fin.ext rfl
      rw [ho_eq] at hsf
      have hnot := (Map.splitSide_bdryFace_iff hM.1 hχ hΓtop_cyc ⟨c.face, hcf⟩).mp hsf.symm
      rcases List.mem_cons.mp hc with rfl | hc_ord
      · have hce : (⟨c_ctr.face, hcf⟩ : Fin M_c.F) = center_c := Fin.ext rfl
        have hnot' : ¬ onChosenSide M.toMap Γ_top f_open
            (M.toMap.splitOut hM.1 hχ Γ_top hΓtop_cyc f_open center_c) := hce ▸ hnot
        rw [Map.splitOut_splitIn] at hnot'; exact hnot' hopen_in
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc_ord
        have hfe := hord_face_eq ⟨j, hj⟩ hcf; simp only [Fin.getElem_fin] at hfe
        have hnot' : ¬ onChosenSide M.toMap Γ_top f_open
            (M.toMap.splitOut hM.1 hχ Γ_top hΓtop_cyc f_open
              (M.toMap.splitIn hM.1 hχ Γ_top hΓtop_cyc f_open (cellFace (origK ⟨j, hj⟩)) (Or.inl (horigK_in ⟨j, hj⟩)))) :=
          hfe ▸ hnot
        rw [Map.splitOut_splitIn] at hnot'
        exact hnot' (horigK_in ⟨j, hj⟩)
    · intro i₁ i₂ hne hi₁ hi₂ hsf
      cases hi1 : i₁.1 with
      | zero =>
        cases hi2 : i₂.1 with
        | zero => exact hne (Fin.ext (hi1.trans hi2.symm))
        | succ j₂ =>
          have hj₂ : j₂ < ordCells.length := by have := i₂.2; simp only [List.length_cons] at this; omega
          have h1 : (⟨(c_ctr :: ordCells)[i₁].face, hi₁⟩ : Fin M_c.F) = center_c :=
            Fin.ext (congrArg Cell.face (hcons0 i₁ hi1))
          have h2 : (⟨(c_ctr :: ordCells)[i₂].face, hi₂⟩ : Fin M_c.F) =
              M.toMap.splitIn hM.1 hχ Γ_top hΓtop_cyc f_open (cellFace (origK ⟨j₂, hj₂⟩)) (Or.inl (horigK_in ⟨j₂, hj₂⟩)) := by
            have hget := hconsS i₂ j₂ hj₂ hi2
            exact (Fin.ext (congrArg Cell.face hget)).trans (hord_face_eq ⟨j₂, hj₂⟩ (hget ▸ hi₂))
          rw [h1, h2] at hsf
          have hM_sf := (Map.splitSide_sameFace_inSide hM.1 hχ hΓtop_cyc (by rw [Map.splitOut_splitIn]; exact hopen_in)).mp hsf
          rw [Map.splitOut_splitIn, Map.splitOut_splitIn] at hM_sf
          exact (hcell_ne_open (origK ⟨j₂, hj₂⟩)).1 hM_sf.symm
      | succ j₁ =>
        have hj₁ : j₁ < ordCells.length := by have := i₁.2; simp only [List.length_cons] at this; omega
        have h1 : (⟨(c_ctr :: ordCells)[i₁].face, hi₁⟩ : Fin M_c.F) =
            M.toMap.splitIn hM.1 hχ Γ_top hΓtop_cyc f_open (cellFace (origK ⟨j₁, hj₁⟩)) (Or.inl (horigK_in ⟨j₁, hj₁⟩)) := by
          have hget := hconsS i₁ j₁ hj₁ hi1
          exact (Fin.ext (congrArg Cell.face hget)).trans (hord_face_eq ⟨j₁, hj₁⟩ (hget ▸ hi₁))
        cases hi2 : i₂.1 with
        | zero =>
          have h2 : (⟨(c_ctr :: ordCells)[i₂].face, hi₂⟩ : Fin M_c.F) = center_c :=
            Fin.ext (congrArg Cell.face (hcons0 i₂ hi2))
          rw [h1, h2] at hsf
          have hM_sf := (Map.splitSide_sameFace_inSide hM.1 hχ hΓtop_cyc
            (by rw [Map.splitOut_splitIn]; exact horigK_in ⟨j₁, hj₁⟩)).mp hsf
          rw [Map.splitOut_splitIn, Map.splitOut_splitIn] at hM_sf
          exact (hcell_ne_open (origK ⟨j₁, hj₁⟩)).1 hM_sf
        | succ j₂ =>
          have hj₂ : j₂ < ordCells.length := by have := i₂.2; simp only [List.length_cons] at this; omega
          have h2 : (⟨(c_ctr :: ordCells)[i₂].face, hi₂⟩ : Fin M_c.F) =
              M.toMap.splitIn hM.1 hχ Γ_top hΓtop_cyc f_open (cellFace (origK ⟨j₂, hj₂⟩)) (Or.inl (horigK_in ⟨j₂, hj₂⟩)) := by
            have hget := hconsS i₂ j₂ hj₂ hi2
            exact (Fin.ext (congrArg Cell.face hget)).trans (hord_face_eq ⟨j₂, hj₂⟩ (hget ▸ hi₂))
          rw [h1, h2] at hsf
          have hM_sf := (Map.splitSide_sameFace_inSide hM.1 hχ hΓtop_cyc
            (by rw [Map.splitOut_splitIn]; exact horigK_in ⟨j₁, hj₁⟩)).mp hsf
          rw [Map.splitOut_splitIn, Map.splitOut_splitIn] at hM_sf
          have hj12 : origK ⟨j₁, hj₁⟩ ≠ origK ⟨j₂, hj₂⟩ := fun h => by
            have := congrArg Fin.val (horigK_inj h); dsimp only at this
            exact hne (Fin.ext (by omega))
          exact (hcell_faces_disj _ _ hj12).1 hM_sf
    · intro c hc e he
      rcases List.mem_cons.mp hc with rfl | hc_ord
      · obtain ⟨hlt, h1, h2⟩ := hctr_edges e he
        exact ⟨hlt, Or.inl he, h1, h2⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc_ord
        have hgetj := hord_get ⟨j, hj⟩; simp only [Fin.getElem_fin] at hgetj
        have he_orig : e ∈ surfCells[origK ⟨j, hj⟩].edges := by rwa [hgetj] at he
        obtain ⟨hlt, h1, h2⟩ := hcell_edges _ (List.getElem_mem (origK ⟨j, hj⟩).2) e he_orig
        exact ⟨hlt, Or.inr ⟨ordCells[j]'hj, List.getElem_mem hj, he⟩, by rw [hgetj]; exact h1, by rw [hgetj]; exact h2⟩
    · intro e he
      rcases he with heC | ⟨c, hc, hec⟩
      · refine ⟨⟨0, by simp⟩, heC, fun i' hi' => ?_⟩
        cases hi : i'.1 with
        | zero => exact Fin.ext hi
        | succ j =>
          have hj : j < ordCells.length := by have := i'.2; simp only [List.length_cons] at this; omega
          rw [hconsS i' j hj hi] at hi'
          have hgetj := hord_get ⟨j, hj⟩; simp only [Fin.getElem_fin] at hgetj
          rw [hgetj] at hi'
          exact (hctr_edisj e heC _ (List.getElem_mem (origK ⟨j, hj⟩).2) hi').elim
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
        have hgetj := hord_get ⟨j, hj⟩; simp only [Fin.getElem_fin] at hgetj
        have he_orig : e ∈ surfCells[origK ⟨j, hj⟩].edges := by rwa [hgetj] at hec
        refine ⟨⟨j + 1, by simp [hj]⟩, by simpa [Fin.getElem_fin] using hec, fun i' hi' => ?_⟩
        cases hi : i'.1 with
        | zero =>
          rw [hcons0 i' hi] at hi'
          exact (hctr_edisj e hi' _ (List.getElem_mem (origK ⟨j, hj⟩).2) he_orig).elim
        | succ j' =>
          have hj' : j' < ordCells.length := by have := i'.2; simp only [List.length_cons] at this; omega
          rw [hconsS i' j' hj' hi] at hi'
          have hgetj' := hord_get ⟨j', hj'⟩; simp only [Fin.getElem_fin] at hgetj'
          rw [hgetj'] at hi'
          by_contra hne
          have hkj : origK ⟨j, hj⟩ ≠ origK ⟨j', hj'⟩ := fun h => by
            have := congrArg Fin.val (horigK_inj h); dsimp only at this
            exact hne (Fin.ext (by dsimp only; omega))
          exact hcell_edisj _ _ hkj e he_orig hi'
    · intro v hv
      rcases hv with hn | hvC | ⟨c, hc, hvc⟩
      · exact Or.inl hn
      · exact Or.inr ⟨c_ctr, List.mem_cons_self .., hvC⟩
      · exact Or.inr ⟨c, List.mem_cons_of_mem _ hc, hvc⟩
    · intro c hc v hv hn
      have hnM : M.IsNode v := let ⟨z, _, hlz⟩ := (hMc_node v).mp hn; ⟨z, hlz⟩
      rcases List.mem_cons.mp hc with rfl | hc_ord
      · exact hctr_np v hv hnM
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc_ord
        have hgetj := hord_get ⟨j, hj⟩; simp only [Fin.getElem_fin] at hgetj
        rw [hgetj] at hv ⊢
        exact hcell_np _ (List.getElem_mem (origK ⟨j, hj⟩).2) v hv hnM
    · intro i₁ i₂ hne v hv₁ hv₂
      cases hi1 : i₁.1 with
      | zero =>
        cases hi2 : i₂.1 with
        | zero => exact (hne (Fin.ext (hi1.trans hi2.symm))).elim
        | succ j₂ =>
          have hj₂ : j₂ < ordCells.length := by have := i₂.2; simp only [List.length_cons] at this; omega
          rw [hcons0 i₁ hi1] at hv₁; rw [hconsS i₂ j₂ hj₂ hi2] at hv₂
          have hget2 := hord_get ⟨j₂, hj₂⟩; simp only [Fin.getElem_fin] at hget2; rw [hget2] at hv₂
          exact hctr_port_Mc_node v (hctr_meet_surf _ (List.getElem_mem (origK ⟨j₂, hj₂⟩).2) v hv₁ hv₂)
      | succ j₁ =>
        have hj₁ : j₁ < ordCells.length := by have := i₁.2; simp only [List.length_cons] at this; omega
        rw [hconsS i₁ j₁ hj₁ hi1] at hv₁
        have hget1 := hord_get ⟨j₁, hj₁⟩; simp only [Fin.getElem_fin] at hget1; rw [hget1] at hv₁
        cases hi2 : i₂.1 with
        | zero =>
          rw [hcons0 i₂ hi2] at hv₂
          exact hctr_port_Mc_node v (hctr_meet_surf _ (List.getElem_mem (origK ⟨j₁, hj₁⟩).2) v hv₂ hv₁)
        | succ j₂ =>
          have hj₂ : j₂ < ordCells.length := by have := i₂.2; simp only [List.length_cons] at this; omega
          rw [hconsS i₂ j₂ hj₂ hi2] at hv₂
          have hget2 := hord_get ⟨j₂, hj₂⟩; simp only [Fin.getElem_fin] at hget2; rw [hget2] at hv₂
          have hkj : origK ⟨j₁, hj₁⟩ ≠ origK ⟨j₂, hj₂⟩ := fun h => by
            have := congrArg Fin.val (horigK_inj h); dsimp only at this
            exact hne (Fin.ext (by omega))
          have hnM := hcell_sh _ _ hkj v hv₁ hv₂
          exact hport_Mc_node ⟨j₁, hj₁⟩ v (hcell_np _ (List.getElem_mem (origK ⟨j₁, hj₁⟩).2) v hv₁ hnM)
  let isInt : Fin ordCells.length → Bool := fun j =>
    if h : isRef (origK j) = true then decide (onChosenSide M.toMap Γ_top f_open (refs (origK j) h).faceB)
    else false
  have hisInt_iff : ∀ j : Fin ordCells.length, isInt j = true ↔
      ∃ hr : isRef (origK j) = true, onChosenSide M.toMap Γ_top f_open (refs (origK j) hr).faceB := by
    intro j; dsimp only [isInt]
    by_cases hr : isRef (origK j) = true
    · rw [dite_eq_left hr, decide_eq_true_eq]
      exact ⟨fun h => ⟨hr, h⟩, fun ⟨_, h⟩ => h⟩
    · rw [dite_eq_right hr]
      exact ⟨fun h => Bool.noConfusion h, fun ⟨h, _⟩ => (hr h).elim⟩
  let intRef : ∀ j : Fin ordCells.length, isInt j = true → CellRefinement M_c ordCells[j] := fun j hj =>
    let hr := ((hisInt_iff j).mp hj).1
    let hB := ((hisInt_iff j).mp hj).2
    let hA : onChosenSide M.toMap Γ_top f_open (refs (origK j) hr).faceA :=
      (hcell_faceA (origK j) hr).symm ▸ horigK_in j
    let r1 : CellRefinement M_c surfCells[origK j] :=
      (refs (origK j) hr).splitSide hM hχ hΓtop_cyc hA hB
    (r1.withFace _).cast (hord_get j).symm
  have hintRef_faceA : ∀ j hj, (intRef j hj).faceA =
      M.toMap.splitIn hM.1 hχ Γ_top hΓtop_cyc f_open (cellFace (origK j)) (Or.inl (horigK_in j)) := by
    intro j hj; dsimp only [intRef]
    rw [CellRefinement.cast_faceA]; dsimp only [CellRefinement.withFace]
    rw [CellRefinement.splitSide_faceA]
    exact Map.splitOut_injective hM.1 hχ hΓtop_cyc (by rw [Map.splitOut_splitIn, Map.splitOut_splitIn]; exact hcell_faceA _ _)
  have hintRef_faceB : ∀ j hj, (intRef j hj).faceB =
      M.toMap.splitIn hM.1 hχ Γ_top hΓtop_cyc f_open
        (refs (origK j) ((hisInt_iff j).mp hj).1).faceB (Or.inl ((hisInt_iff j).mp hj).2) := by
    intro j hj; dsimp only [intRef]
    rw [CellRefinement.cast_faceB]; dsimp only [CellRefinement.withFace]
    rw [CellRefinement.splitSide_faceB]
  refine ⟨⟨H_c, Ω_c, c_ctr, ordCells, origK, isInt, intRef,
    hH_sub, rfl, hΩ_nd, hΩ_sub, rfl, rfl, rfl, hR_host,
    fun c hc => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
      have hgetj := hord_get ⟨j, hj⟩; simp only [Fin.getElem_fin] at hgetj
      have hports : (ordCells[j]'hj).ports = surfCells[origK ⟨j, hj⟩].ports := by rw [hgetj]; rfl
      rw [hports]; exact hcell_ord _ (List.getElem_mem (origK ⟨j, hj⟩).2),
    fun j hj => by
      rw [hord_get j]; dsimp only [isInt] at hj
      by_cases hr : isRef (origK j) = true
      · rw [dite_eq_left hr] at hj
        by_contra hne2
        have hfB := (refs (origK j) hr).faceB_eq_of_ne_two hne2
        exact (decide_eq_false_iff_not.mp hj) (hfB ▸ (hcell_faceA (origK j) hr).symm ▸ horigK_in j)
      · exact (hcell_bdry (origK j) (Bool.eq_false_iff.mpr hr)).1,
    horigK_in, horigK_inj, horigK_surj, hord_get, hisInt_iff,
    fun j hj hfk => by rw [hintRef_faceA j hj, hord_face_eq j hfk]; exact M_c.toMap.sameFace_refl _,
    fun j hj => ⟨fun h => by
        rw [hintRef_faceA j hj] at h
        have hnot := (Map.splitSide_bdryFace_iff hM.1 hχ hΓtop_cyc _).mp h.symm
        rw [Map.splitOut_splitIn] at hnot; exact hnot (horigK_in j),
      fun h => by
        rw [hintRef_faceB j hj] at h
        have hnot := (Map.splitSide_bdryFace_iff hM.1 hχ hΓtop_cyc _).mp h.symm
        rw [Map.splitOut_splitIn] at hnot; exact hnot ((hisInt_iff j).mp hj).2⟩,
    fun j hj => ⟨fun h => by
        rw [hintRef_faceA j hj] at h
        have hM_sf := (Map.splitSide_sameFace_inSide hM.1 hχ hΓtop_cyc (by rw [Map.splitOut_splitIn]; exact horigK_in j)).mp h
        rw [Map.splitOut_splitIn, Map.splitOut_splitIn] at hM_sf
        exact (hcell_ne_open (origK j)).1 hM_sf,
      fun h => by
        rw [hintRef_faceB j hj] at h
        have hM_sf := (Map.splitSide_sameFace_inSide hM.1 hχ hΓtop_cyc (by rw [Map.splitOut_splitIn]; exact ((hisInt_iff j).mp hj).2)).mp h
        rw [Map.splitOut_splitIn, Map.splitOut_splitIn] at hM_sf
        exact (hcell_ne_open (origK j)).2 _ hM_sf⟩,
    fun j₁ hj₁ j₂ hj₂ hfj₂ => by
      have hne : origK j₁ ≠ origK j₂ := fun h => by
        have hjeq := horigK_inj h; subst hjeq; rw [hj₁] at hj₂; exact Bool.noConfusion hj₂
      exact ⟨fun h => by
          rw [hord_face_eq j₂ hfj₂, hintRef_faceA j₁ hj₁] at h
          have hM_sf := (Map.splitSide_sameFace_inSide hM.1 hχ hΓtop_cyc (by rw [Map.splitOut_splitIn]; exact horigK_in j₂)).mp h
          rw [Map.splitOut_splitIn, Map.splitOut_splitIn] at hM_sf
          exact (hcell_faces_disj _ _ hne).1 hM_sf.symm,
        fun h => by
          rw [hord_face_eq j₂ hfj₂, hintRef_faceB j₁ hj₁] at h
          have hM_sf := (Map.splitSide_sameFace_inSide hM.1 hχ hΓtop_cyc (by rw [Map.splitOut_splitIn]; exact horigK_in j₂)).mp h
          rw [Map.splitOut_splitIn, Map.splitOut_splitIn] at hM_sf
          exact (hcell_faces_disj _ _ hne).2.1 _ hM_sf.symm⟩,
    fun j₁ j₂ hj₁ hj₂ hne => by
      have hkne : origK j₁ ≠ origK j₂ := fun h => hne (horigK_inj h)
      have hd := hcell_faces_disj _ _ hkne
      exact ⟨fun h => by
          rw [hintRef_faceA j₁ hj₁, hintRef_faceA j₂ hj₂] at h
          have hM_sf := (Map.splitSide_sameFace_inSide hM.1 hχ hΓtop_cyc (by rw [Map.splitOut_splitIn]; exact horigK_in j₁)).mp h
          rw [Map.splitOut_splitIn, Map.splitOut_splitIn] at hM_sf; exact hd.1 hM_sf,
        fun h => by
          rw [hintRef_faceA j₁ hj₁, hintRef_faceB j₂ hj₂] at h
          have hM_sf := (Map.splitSide_sameFace_inSide hM.1 hχ hΓtop_cyc (by rw [Map.splitOut_splitIn]; exact horigK_in j₁)).mp h
          rw [Map.splitOut_splitIn, Map.splitOut_splitIn] at hM_sf; exact hd.2.2.1 _ hM_sf,
        fun h => by
          rw [hintRef_faceB j₁ hj₁, hintRef_faceA j₂ hj₂] at h
          have hM_sf := (Map.splitSide_sameFace_inSide hM.1 hχ hΓtop_cyc (by rw [Map.splitOut_splitIn]; exact ((hisInt_iff j₁).mp hj₁).2)).mp h
          rw [Map.splitOut_splitIn, Map.splitOut_splitIn] at hM_sf; exact hd.2.1 _ hM_sf,
        fun h => by
          rw [hintRef_faceB j₁ hj₁, hintRef_faceB j₂ hj₂] at h
          have hM_sf := (Map.splitSide_sameFace_inSide hM.1 hχ hΓtop_cyc (by rw [Map.splitOut_splitIn]; exact ((hisInt_iff j₁).mp hj₁).2)).mp h
          rw [Map.splitOut_splitIn, Map.splitOut_splitIn] at hM_sf; exact hd.2.2.2 _ _ hM_sf⟩,
    fun j₁ j₂ hj₁ hj₂ hne a ha b hb hab a' ha' b' hb' hab' hse => by
      have hkne : origK j₁ ≠ origK j₂ := fun h => hne (horigK_inj h)
      have ha1 : a ∈ surfCells[origK j₁].ports := by rwa [hord_get j₁] at ha
      have hb1 : b ∈ surfCells[origK j₁].ports := by rwa [hord_get j₁] at hb
      have ha2 : a' ∈ surfCells[origK j₂].ports := by rwa [hord_get j₂] at ha'
      have hb2 : b' ∈ surfCells[origK j₂].ports := by rwa [hord_get j₂] at hb'
      dsimp only [intRef] at hse
      rw [CellRefinement.cast_chord, CellRefinement.cast_chord] at hse
      dsimp only [CellRefinement.withFace] at hse
      rw [CellRefinement.splitSide_chord hM hχ hΓtop_cyc _ _ _ ha1 hb1 hab,
          CellRefinement.splitSide_chord hM hχ hΓtop_cyc _ _ _ ha2 hb2 hab'] at hse
      have hseM := (Map.splitSide_sameEdge_iff hM.1 hχ hΓtop_cyc _ _).mp hse
      rw [Map.splitOut_splitIn, Map.splitOut_splitIn] at hseM
      exact hcell_chords_disj _ _ _ _ hkne a ha1 b hb1 hab a' ha2 b' hb2 hab' hseM,
    fun j hj hr a ha b hb hab => by
      dsimp only [intRef]; rw [CellRefinement.cast_chord]; dsimp only [CellRefinement.withFace]
      have hA : onChosenSide M.toMap Γ_top f_open (refs (origK j) hr).faceA :=
        (hcell_faceA (origK j) hr).symm ▸ horigK_in j
      have hB : onChosenSide M.toMap Γ_top f_open (refs (origK j) hr).faceB :=
        ((hisInt_iff j).mp hj).2
      exact ⟨(Map.onChosenSide_of_sameFace ((refs (origK j) hr).chord_sameFace_faceA a ha b hb hab)).mpr hA,
        CellRefinement.splitSide_chord hM hχ hΓtop_cyc (refs (origK j) hr) hA hB ha hb hab⟩,
    hH_verts_iff, hH_edges_iff⟩⟩

end

end MinorDecomp
