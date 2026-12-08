module

public import MinorDecomp.Nest.Lemma108Assign
import MinorDecomp.Wram.FastArithHook

/-!
# The disk with two holes

Lemma 10.8 (`lem:disk-split`) returns a disk with two holes around the two
children. Lemma 10.7 gives, for an assignment, a rendition `B` of `S - Z - Z₂` on the sphere
(`BandKind.planar.eulerChar = 2`) whose cells are ordinary except the two vortex cells of the
openings. This file reads `B` as a `TwoHoleDisk`: the outer face is the face of `B` around the
society, the two holes are the faces of the vortex cells, and the cells are the non-vortex cells of
`B`.

The two child graphs are disjoint because the vortex of an opening holds its closed inside outside
the inner region and the part of the region assigned to it (`hole_verts`), and the closed insides
of different openings are disjoint.
-/

namespace MinorDecomp

@[expose] public section

namespace BandChildren

open SplitInput (opL opR op_cases)

variable {D : ℕ → ℕ} {p n : ℕ} {S : Society} {R : Rendition} {T : TracedMap S R}
  {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} {c : ℕ}
  {r : ℕ} {blk : Fin (BandKind.planar.blocks * r) → Fin K} {L Gd : List Path}
  {gpairs : List (ℕ × ℕ)} {nG : Fin BandKind.planar.openings → ℕ}
  {gap : (o : Fin BandKind.planar.openings) → Fin (nG o) → Fin K}
  {pic : BandPicture D p n T hR arcChoice hN P c .planar r blk L Gd gpairs nG gap}
  {m q : ℕ} {hmq : m + q = 3 * n} {hq : 0 < q} {Z₂ : Finset ℕ}
  {side : ℕ → Option (Fin BandKind.planar.openings)}
  (bc : BandChildren pic m q hmq hq Z₂ side)

/-- The indices of the non-vortex cells of `B`. -/
def ordIdx : List (Fin bc.B.cells.length) :=
  (List.finRange bc.B.cells.length).filter fun i => decide (∀ o, i ≠ bc.holes o)

/-- The non-vortex cells of `B`. -/
def ordCells : List Cell := (ordIdx bc).map fun i => bc.B.cells[i]

theorem ordIdx_nodup : (ordIdx bc).Nodup := (List.nodup_finRange _).filter _

theorem mem_ordIdx {i : Fin bc.B.cells.length} : i ∈ ordIdx bc ↔ ∀ o, i ≠ bc.holes o := by
  unfold ordIdx
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]

theorem ordCells_length : (ordCells bc).length = (ordIdx bc).length := List.length_map _

/-- The index in `B` of an non-vortex cell. -/
def idx (k : Fin (ordCells bc).length) : Fin bc.B.cells.length :=
  (ordIdx bc)[k.1]'(by rw [← ordCells_length]; exact k.2)

theorem ordCells_get (k : Fin (ordCells bc).length) : (ordCells bc)[k] = bc.B.cells[idx bc k] := by
  show ((ordIdx bc).map fun i => bc.B.cells[i])[k.1] = _
  rw [List.getElem_map]
  rfl

theorem idx_injective : Function.Injective (idx bc) := by
  intro k k' h
  unfold idx at h
  exact Fin.ext ((ordIdx_nodup bc).getElem_inj_iff.mp h)

theorem exists_idx {i : Fin bc.B.cells.length} (hi : ∀ o, i ≠ bc.holes o) :
    ∃ k, idx bc k = i := by
  obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp ((mem_ordIdx bc).mpr hi)
  exact ⟨⟨k, by rw [ordCells_length]; exact hk⟩, he⟩

theorem mem_ordCells {c' : Cell} : c' ∈ ordCells bc ↔
    ∃ i : Fin bc.B.cells.length, (∀ o, i ≠ bc.holes o) ∧ bc.B.cells[i] = c' := by
  unfold ordCells
  simp only [List.mem_map, mem_ordIdx]

/-- The vortex cell of opening `o`. -/
def hole (o : Fin BandKind.planar.openings) : Cell := bc.B.cells[bc.holes o]

/-- The vertices of the two vortex cells are disjoint. -/
theorem hole_disj {o o' : Fin BandKind.planar.openings} (hne : o ≠ o') {v : ℕ}
    (h : v ∈ (bc.hole o).verts) (h' : v ∈ (bc.hole o').verts) : False := by
  rcases (bc.hole_verts o v).mp h with ⟨hi, hr⟩ | ⟨hr, _, hs⟩ <;>
    rcases (bc.hole_verts o' v).mp h' with ⟨hi', hr'⟩ | ⟨hr', _, hs'⟩
  · exact Set.disjoint_left.mp (pic.disjoint o o' _ hne) ((pic.core_sub o).2.2.1 v hi)
      ((pic.core_sub o').2.2.1 v hi')
  · exact hr hr'
  · exact hr' hr
  · rw [hs] at hs'
    exact hne (Option.some_injective _ hs')

/-- The edge set of the society after deleting `Z`, as Lemma 10.8 writes it. -/
theorem mem_delE {Z : Finset ℕ} {j : ℕ} :
    j ∈ {j | j < S.graph.m ∧ ∃ h : j < S.graph.m,
      (S.graph.edge ⟨j, h⟩).1 ∉ Z ∧ (S.graph.edge ⟨j, h⟩).2 ∉ Z} ↔
    j ∈ {j | ∃ h : j < S.graph.m, (S.graph.edge ⟨j, h⟩).1 ∉ Z ∧ (S.graph.edge ⟨j, h⟩).2 ∉ Z} :=
  ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- **The rendition `B` as a disk with two holes**. The holes need at least four
terminals each. -/
noncomputable def twoHoleDisk (hports : ∀ o, 4 ≤ (bc.hole o).ports.length) :
    TwoHoleDisk S.graph {v | v < S.graph.n ∧ v ∉ pic.Z ∪ Z₂}
      {j | j < S.graph.m ∧ ∃ h : j < S.graph.m, (S.graph.edge ⟨j, h⟩).1 ∉ pic.Z ∪ Z₂ ∧
        (S.graph.edge ⟨j, h⟩).2 ∉ pic.Z ∪ Z₂}
      S.sites {v | v ∈ (bc.hole opL).verts} {j | j ∈ (bc.hole opL).edges} (bc.hole opL).ports
      {v | v ∈ (bc.hole opR).verts} {j | j ∈ (bc.hole opR).edges} (bc.hole opR).ports := by
  have hB := bc.B_rend
  have hvalid := hB.1
  have hnodes := hB.2.1
  have ho := hB.2.2.1.1
  have houter := hB.2.2.1.2
  have hcells := hB.2.2.2.1
  have hne_outer := hB.2.2.2.2.1
  have hcdisj := hB.2.2.2.2.2.1
  have hcedges := hB.2.2.2.2.2.2.1
  have hecov := hB.2.2.2.2.2.2.2.1
  have hvcov := hB.2.2.2.2.2.2.2.2.1
  have hnport := hB.2.2.2.2.2.2.2.2.2.1
  have hshared := hB.2.2.2.2.2.2.2.2.2.2
  have hmem : ∀ i : Fin bc.B.cells.length, bc.B.cells[i] ∈ bc.B.cells := fun i =>
    List.getElem_mem _
  have hf : ∀ i : Fin bc.B.cells.length, bc.B.cells[i].face < bc.B.map.F := fun i =>
    (hcells _ (hmem i)).2.2.2.1
  have hLR : opL ≠ opR := by decide
  have hhLR : bc.holes opL ≠ bc.holes opR := fun h => hLR (bc.holes_inj h)
  -- a vertex of an non-vortex cell and of a hole is a terminal of the hole
  have hcellV : ∀ o, ∀ c' ∈ ordCells bc, ∀ v ∈ c'.verts, v ∈ (bc.hole o).verts →
      v ∈ (bc.hole o).ports := by
    intro o c' hc v hv hv'
    obtain ⟨i, hi, rfl⟩ := (mem_ordCells bc).mp hc
    exact hnport _ (hmem _) v hv' (hshared i (bc.holes o) (hi o) v hv hv')
  -- an edge of a hole is in no other cell
  have hedge_uniq : ∀ (i : Fin bc.B.cells.length) (o : Fin BandKind.planar.openings),
      ∀ j ∈ bc.B.cells[i].edges, j ∈ (bc.hole o).edges → i = bc.holes o := by
    intro i o j hj hj'
    obtain ⟨_, hjE, _⟩ := hcedges _ (hmem i) j hj
    obtain ⟨i₀, _, huniq⟩ := hecov j hjE
    exact (huniq i hj).trans (huniq (bc.holes o) hj').symm
  exact {
    map := bc.B.map
    outer := ⟨bc.B.outer, ho⟩
    hole₁ := ⟨(bc.hole opL).face, hf _⟩
    hole₂ := ⟨(bc.hole opR).face, hf _⟩
    cells := ordCells bc
    hvalid := hvalid
    heuler := bc.B_euler
    hnodes := hnodes
    houter := houter
    hhole₁ := (hcells _ (hmem _)).2.2.2.2
    hhole₂ := (hcells _ (hmem _)).2.2.2.2
    hΩ₁_len := hports opL
    hΩ₁_nd := (hcells _ (hmem _)).1
    hΩ₂_len := hports opR
    hΩ₂_nd := (hcells _ (hmem _)).1
    houter_ne_h1 := fun h => hne_outer _ (hmem _) (hf _) ho h.symm
    houter_ne_h2 := fun h => hne_outer _ (hmem _) (hf _) ho h.symm
    hh1_ne_h2 := hcdisj _ _ hhLR (hf _) (hf _)
    hholes_disj := bc.holes_disj opL opR hLR (hf _) (hf _)
    hord := by
      intro c' hc
      obtain ⟨i, hi, rfl⟩ := (mem_ordCells bc).mp hc
      exact bc.ordinary i hi
    hcells := fun c' hc => by
      obtain ⟨i, _, rfl⟩ := (mem_ordCells bc).mp hc
      exact hcells _ (hmem i)
    hcell_ne_outer := fun c' hc hcf => by
      obtain ⟨i, _, rfl⟩ := (mem_ordCells bc).mp hc
      exact hne_outer _ (hmem i) hcf ho
    hcell_ne_h1 := fun c' hc hcf => by
      obtain ⟨i, hi, rfl⟩ := (mem_ordCells bc).mp hc
      exact hcdisj i (bc.holes opL) (hi opL) hcf (hf _)
    hcell_ne_h2 := fun c' hc hcf => by
      obtain ⟨i, hi, rfl⟩ := (mem_ordCells bc).mp hc
      exact hcdisj i (bc.holes opR) (hi opR) hcf (hf _)
    hcell_disj := by
      intro k k' hkk' hk hk'
      have e1 := ordCells_get bc k
      have e2 := ordCells_get bc k'
      simp only [Fin.getElem_fin] at e1 e2
      simp only [Fin.getElem_fin, e1, e2] at hk hk' ⊢
      exact hcdisj _ _ (fun h => hkk' (idx_injective bc h)) _ _
    hV1_sub := fun v hv => (hcells _ (hmem _)).2.2.1 v hv
    hV2_sub := fun v hv => (hcells _ (hmem _)).2.2.1 v hv
    hV12_disj := Set.disjoint_left.mpr fun v h h' => hole_disj bc hLR h h'
    hE1_sub := fun j hj => by
      obtain ⟨h, hjE, _⟩ := hcedges _ (hmem _) j hj
      exact (mem_delE).mpr hjE
    hE2_sub := fun j hj => by
      obtain ⟨h, hjE, _⟩ := hcedges _ (hmem _) j hj
      exact (mem_delE).mpr hjE
    hE12_disj := Set.disjoint_left.mpr fun j h h' =>
      hhLR (hedge_uniq (bc.holes opL) opR j h h')
    hΩ1_sub := fun v hv => (hcells _ (hmem _)).2.1 v hv
    hΩ2_sub := fun v hv => (hcells _ (hmem _)).2.1 v hv
    hnode_V1 := fun v hv hn => hnport _ (hmem _) v hv hn
    hnode_V2 := fun v hv hn => hnport _ (hmem _) v hv hn
    hcell_V1 := fun c' hc v hv hv' => hcellV opL c' hc v hv hv'
    hcell_V2 := fun c' hc v hv hv' => hcellV opR c' hc v hv hv'
    hcell_edges := by
      intro c' hc j hj
      obtain ⟨i, hi, rfl⟩ := (mem_ordCells bc).mp hc
      obtain ⟨h, hjE, h1, h2⟩ := hcedges _ (hmem i) j hj
      exact ⟨h, (mem_delE).mpr hjE, fun h' => hi opL (hedge_uniq i opL j hj h'),
        fun h' => hi opR (hedge_uniq i opR j hj h'), h1, h2⟩
    hedge_cov := by
      intro j hj hj1 hj2
      obtain ⟨i, hji, huniq⟩ := hecov j ((mem_delE).mp hj)
      have hi : ∀ o, i ≠ bc.holes o := by
        intro o h
        subst h
        rcases op_cases o with rfl | rfl
        · exact hj1 hji
        · exact hj2 hji
      obtain ⟨k, hk⟩ := exists_idx bc hi
      refine ⟨k, ?_, fun k' hk' => ?_⟩
      · have e := ordCells_get bc k
        simp only [Fin.getElem_fin] at e
        simp only [Fin.getElem_fin, e, hk]
        exact hji
      · have e := ordCells_get bc k'
        simp only [Fin.getElem_fin] at e
        simp only [Fin.getElem_fin, e] at hk'
        exact idx_injective bc ((huniq _ hk').trans hk.symm)
    hvert_cov := by
      intro v hv
      rcases hvcov v hv with hn | ⟨c', hc, hvc⟩
      · exact Or.inl hn
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      have hvc' : v ∈ bc.B.cells[(⟨i, hi⟩ : Fin bc.B.cells.length)].verts := hvc
      by_cases h1 : (⟨i, hi⟩ : Fin bc.B.cells.length) = bc.holes opL
      · refine Or.inr (Or.inr (Or.inl ?_))
        have e := congrArg (fun j : Fin bc.B.cells.length => bc.B.cells[j]) h1
        show v ∈ (bc.hole opL).verts
        unfold hole
        rw [← e]; exact hvc'
      by_cases h2 : (⟨i, hi⟩ : Fin bc.B.cells.length) = bc.holes opR
      · refine Or.inr (Or.inr (Or.inr ?_))
        have e := congrArg (fun j : Fin bc.B.cells.length => bc.B.cells[j]) h2
        show v ∈ (bc.hole opR).verts
        unfold hole
        rw [← e]; exact hvc'
      refine Or.inr (Or.inl ⟨bc.B.cells[i], (mem_ordCells bc).mpr ⟨⟨i, hi⟩, ?_, rfl⟩, hvc⟩)
      intro o ho'
      rcases op_cases o with rfl | rfl
      · exact h1 ho'
      · exact h2 ho'
    hcell_node_port := fun c' hc v hv hn => by
      obtain ⟨i, _, rfl⟩ := (mem_ordCells bc).mp hc
      exact hnport _ (hmem i) v hv hn
    hcell_shared := by
      intro k k' hkk' v hv hv'
      have e1 := ordCells_get bc k
      have e2 := ordCells_get bc k'
      simp only [Fin.getElem_fin] at e1 e2
      simp only [Fin.getElem_fin, e1, e2] at hv hv'
      exact hshared _ _ (fun h => hkk' (idx_injective bc h)) v hv hv' }

end BandChildren

end

end MinorDecomp
