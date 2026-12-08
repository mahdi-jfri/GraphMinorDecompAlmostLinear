module

public import MinorDecomp.Nest.Lemma108Cut
import MinorDecomp.Wram.FastArithHook

/-!
# The assignment at level `2x`

Lemma 10.8 deletes the separator of the two boundary cycles `D_x` and the cut `S` of each
fan, and puts the detached parts of each `A - S` in cells with no terminals. In terms of Lemma 10.7,
this is an assignment at level `2x`: the deleted set `Z₂` is the separator with both cuts, a vertex
of some `A` gets no opening, and every other vertex of the region gets its side (`preSide`).

* `Cuts`: a cut `S ⊆ A` for each side, possibly empty, closed in the fan network.
* `Cuts.Z₂`, `Cuts.side`, `Cuts.isAssignment`.
* `Cuts.children`: the children of Lemma 10.7 for this assignment.
-/

namespace MinorDecomp

@[expose] public section

namespace SplitInput

variable {p B x M : ℕ} {I : SplitInput p B x M} {D : ℕ → ℕ}

namespace Drawn

variable {dr : I.Drawn D}

/-- The boundary cycle at level `2x` is the cycle `D_{2x}`. -/
theorem mem_rim_2x {o : Fin BandKind.planar.openings} {v : ℕ} :
    v ∈ dr.pic.rim (2 * x) o ↔ v ∈ (dr.pic.Dcyc o I.lv2).verts := by
  have hx := I.x_pos
  have h0 : ¬ (2 * x = 0) := by wr_omega
  unfold BandPicture.rim
  simp only [h0, ↓reduceIte]
  constructor
  · rintro ⟨h, hv⟩; exact hv
  · intro hv; exact ⟨I.lv2_lt, hv⟩

/-- A vertex of the separator is in the region at level `2x` and off the boundary cycles `D_{2x}`.
-/
theorem sep_off_rim2 (sp : dr.Sep) {z : ℕ} (hz : z ∈ sp.Z) (o : Fin BandKind.planar.openings) :
    z ∈ dr.pic.regionV (2 * x) ∧ z ∉ (dr.pic.Dcyc o I.lv2).verts :=
  ⟨regionV_x_sub_2x (sep_mem sp hz).1, fun h => (annulus_rim h).2 (sep_mem sp hz).1⟩

variable (sp : dr.Sep)

/-- A cut `S ⊆ A` on each side, possibly empty: `A` lies in the fan network of
its side, misses the boundary cycles `D_{2x}`, and has no edge from `A - S` to the rest of the
network. -/
structure Cuts where
  A : Fin BandKind.planar.openings → Finset ℕ
  S : Fin BandKind.planar.openings → Finset ℕ
  S_sub : ∀ o, S o ⊆ A o
  S_card : ∀ o, (S o).card ≤ 2 * B - 1
  A_HV : ∀ o, ∀ a ∈ A o, a ∈ HV sp o
  A_off_rim : ∀ o, ∀ a ∈ A o, ∀ o', a ∉ (dr.pic.Dcyc o' I.lv2).verts
  closed : ∀ o, ∀ u ∈ A o, u ∉ S o → ∀ v ∈ HV sp o, (dr.GH o).adj.Adj u v → v ∈ A o

namespace Cuts

variable {sp} (cu : Cuts sp)

/-- The deleted set at level `2x`: the separator and both cuts. -/
def Z₂ : Finset ℕ := sp.Z ∪ (cu.S opL ∪ cu.S opR)

/-- The side at level `2x`: none on the sets `A`, and the side before the fans elsewhere. -/
noncomputable def side (v : ℕ) : Option (Fin BandKind.planar.openings) := by
  classical
  exact if ∃ o, v ∈ cu.A o then none else preSide sp v

theorem mem_S_Z₂ {o : Fin BandKind.planar.openings} {v : ℕ} (hv : v ∈ cu.S o) : v ∈ cu.Z₂ := by
  unfold Z₂
  rcases op_cases o with rfl | rfl
  · exact Finset.mem_union_right _ (Finset.mem_union_left _ hv)
  · exact Finset.mem_union_right _ (Finset.mem_union_right _ hv)

theorem sep_Z₂ {v : ℕ} (hv : v ∈ sp.Z) : v ∈ cu.Z₂ := Finset.mem_union_left _ hv

theorem mem_Z₂ {v : ℕ} : v ∈ cu.Z₂ ↔ v ∈ sp.Z ∨ ∃ o, v ∈ cu.S o := by
  constructor
  · intro h
    unfold Z₂ at h
    rcases Finset.mem_union.mp h with h | h
    · exact Or.inl h
    rcases Finset.mem_union.mp h with h | h
    · exact Or.inr ⟨opL, h⟩
    · exact Or.inr ⟨opR, h⟩
  · rintro (h | ⟨o, h⟩)
    · exact cu.sep_Z₂ h
    · exact cu.mem_S_Z₂ h

theorem card_Z₂ : cu.Z₂.card ≤ 3 * (2 * B - 1) := by
  unfold Z₂
  have h1 := Finset.card_union_le sp.Z (cu.S opL ∪ cu.S opR)
  have h2 := Finset.card_union_le (cu.S opL) (cu.S opR)
  have := sp.card_lt
  have := cu.S_card opL
  have := cu.S_card opR
  wr_omega

theorem side_of_A {o : Fin BandKind.planar.openings} {v : ℕ} (hv : v ∈ cu.A o) :
    cu.side v = none := by
  classical
  have h : ∃ o, v ∈ cu.A o := ⟨o, hv⟩
  unfold side
  simp only [h, ↓reduceIte]

theorem side_of_not_A {v : ℕ} (hv : ∀ o, v ∉ cu.A o) : cu.side v = preSide sp v := by
  classical
  have h : ¬ ∃ o, v ∈ cu.A o := fun ⟨o, h⟩ => hv o h
  unfold side
  simp only [h, ↓reduceIte]

/-- An edge of the region at level `2x` that misses `Z₂` and starts in some `A` ends in it. -/
theorem edge_A {e : ℕ} (he : e ∈ dr.pic.regionE (2 * x)) (h : e < I.S.graph.m) {a b : ℕ}
    (hJ : Joins (I.S.graph.edge ⟨e, h⟩) a b) (ha : a ∉ cu.Z₂) (hb : b ∉ cu.Z₂)
    {o : Fin BandKind.planar.openings} (haA : a ∈ cu.A o) : b ∈ cu.A o := by
  by_cases hab : a = b
  · exact hab ▸ haA
  obtain ⟨_, r1, r2⟩ := dr.pic.regionE_ends he
  have haS : a ∉ cu.S o := fun hs => ha (cu.mem_S_Z₂ hs)
  have haZ : a ∉ sp.Z := fun hs => ha (cu.sep_Z₂ hs)
  have hbZ : b ∉ sp.Z := fun hs => hb (cu.sep_Z₂ hs)
  have haHV := cu.A_HV o a haA
  have hside : preSide sp a = preSide sp b := by
    rcases hJ with ⟨j1, j2⟩ | ⟨j1, j2⟩
    · rw [← j1, ← j2]
      exact preSide_edge sp he h (j1 ▸ haZ) (j2 ▸ hbZ)
    · rw [← j1, ← j2]
      exact (preSide_edge sp he h (j1 ▸ hbZ) (j2 ▸ haZ)).symm
  have hbR : b ∈ dr.pic.regionV (2 * x) := by
    rcases hJ with ⟨_, j2⟩ | ⟨j1, _⟩
    · exact j2 ▸ r2
    · exact j1 ▸ r1
  have hbHV : b ∈ HV sp o := ⟨hbR, hbZ, hside ▸ haHV.2.2⟩
  have hadj : (dr.GH o).adj.Adj a b :=
    Graph.keepEdges_adj.mpr ⟨hab, ⟨e, h⟩, Or.inl he, hJ⟩
  exact cu.closed o a haA haS b hbHV hadj

/-- **The cuts give an assignment at level `2x`.** -/
theorem isAssignment : dr.pic.IsAssignment (2 * x) cu.Z₂ cu.side := by
  refine ⟨fun z hz => ?_, fun o v hv => ?_, fun e he h h1 h2 => ?_⟩
  · rcases (cu.mem_Z₂).mp hz with hz | ⟨o, hz⟩
    · exact ⟨(sep_off_rim2 sp hz opL).1, fun o' h' =>
        (sep_off_rim2 sp hz o').2 (mem_rim_2x.mp h')⟩
    · have hA := cu.S_sub o hz
      exact ⟨(cu.A_HV o z hA).1, fun o' h' => cu.A_off_rim o z hA o' (mem_rim_2x.mp h')⟩
  · have hv' := mem_rim_2x.mp hv
    rw [cu.side_of_not_A (fun o' h' => cu.A_off_rim o' v h' o hv')]
    exact preSide_annulus sp (annulus_rim hv')
  · wr_set a := (I.S.graph.edge ⟨e, h⟩).1 with ha
    wr_set b := (I.S.graph.edge ⟨e, h⟩).2 with hb
    have hJ : Joins (I.S.graph.edge ⟨e, h⟩) a b := Or.inl ⟨rfl, rfl⟩
    have hJ' : Joins (I.S.graph.edge ⟨e, h⟩) b a := Or.inr ⟨rfl, rfl⟩
    by_cases hA : ∃ o, a ∈ cu.A o
    · obtain ⟨o, haA⟩ := hA
      rw [cu.side_of_A haA, cu.side_of_A (cu.edge_A he h hJ h1 h2 haA)]
    by_cases hB : ∃ o, b ∈ cu.A o
    · obtain ⟨o, hbA⟩ := hB
      exact absurd ⟨o, cu.edge_A he h hJ' h2 h1 hbA⟩ hA
    push Not at hA hB
    rw [cu.side_of_not_A hA, cu.side_of_not_A hB]
    exact preSide_edge sp he h (fun hs => h1 (cu.sep_Z₂ hs)) (fun hs => h2 (cu.sep_Z₂ hs))

/-- **The children of Lemma 10.7** for the assignment of the cuts, with the `x` cycles
`D_{2x+1}, …, D_{3x}`. -/
theorem children : Nonempty (BandChildren dr.pic (2 * x) x (by wr_omega) I.x_pos cu.Z₂ cu.side) :=
  dr.children (2 * x) x (by wr_omega) I.x_pos cu.Z₂ cu.side cu.isAssignment

end Cuts

end Drawn

end SplitInput

end

end MinorDecomp
