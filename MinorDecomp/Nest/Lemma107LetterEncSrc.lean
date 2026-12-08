module

public import MinorDecomp.Nest.Lemma107LetterEncChain
public import MinorDecomp.Nest.Lemma107BandData
import all MinorDecomp.Nest.Lemma107LetterOfChords
import MinorDecomp.Wram.FastArithHook

/-!
# The closed inside of a level, read from the sources

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph
Minor Decomposition in Almost-Linear Time* (version of November 27, 2026) asks where the closed
inside of a level lies. The closed inside of level `i` is made of the labels on the opening side
of the trace `Γ i`, the cells whose face `faceA` is on that side, and the cycle `D i`.

For a letter, the child sphere is pasted from the kept sides of a few sources. Here we reduce a
bound on the closed inside to bounds on the sources. Every flag of the child sphere is in the
opening, in the outside, or the lift of a kept flag of a source (`fin_cover'`). The outside is not
on the opening side of `Γ i`, since `Γ i` separates the two faces. So it is enough to bound the
labels of the opening, and the labels and cells of the sources whose lifts are on the opening side
(`LetterChordRing.enc_of_src`).

In a source next to the outside, the flags on the side of a far face `o` land on the outside of
`Γ i` (`LetterChordRing.side_piece`). So a kept flag whose lift is on the opening side is off that
side (`LetterChordRing.off_side`).

We first move the closed inside of a traced sphere tied to the child sphere onto the child sphere
itself (`letterSph_inside`).
-/

namespace MinorDecomp

@[expose] public section

/-- **The closed inside of a traced sphere tied to a map.** Take a traced sphere `sph` with map
`A`, opening face `fo`, outside face `ft`, cells `cs` and refinements `crefs`. Then for each level
`i` there is a cycle `Γ` of `A` (the trace of `i`) whose flags have both ends labeled on `D i`, and
which separates the opening from the outside. The closed inside of `i` is made of labels on the
opening side of `Γ`, vertices and edges of cells whose face `faceA` is on that side, and the
vertices and edges of `D i`. -/
theorem letterSph_inside {G : Graph} {n : ℕ} (A : NodeMap) (fo ft : Fin A.F) (cs : List Cell)
    (crefs : ∀ t : Fin cs.length, CellRefinement A cs[t]) (sph : BandSphere G n) (hM : sph.M = A)
    (hfo : HEq sph.fOpen fo) (hft : HEq sph.fOut ft) (hcells : sph.cells = cs)
    (hrefs : HEq sph.refs crefs) (i : Fin (3 * n + 2)) :
    ∃ Γ : List (Fin A.F),
      (∀ c ∈ Γ, (∃ v ∈ (sph.D i).verts, A.lab c = some v) ∧
        ∃ v ∈ (sph.D i).verts, A.lab (A.t0 c) = some v) ∧
      ¬ A.SameFaceSide Γ fo ft ∧
      (∀ v ∈ sph.insideV i, (∃ z, A.SameFaceSide Γ z fo ∧ A.lab z = some v) ∨
        (∃ t : Fin cs.length, A.SameFaceSide Γ (crefs t).faceA fo ∧ v ∈ cs[t].verts) ∨
        v ∈ (sph.D i).verts) ∧
      ∀ e ∈ sph.insideE i,
        (∃ t : Fin cs.length, A.SameFaceSide Γ (crefs t).faceA fo ∧ e ∈ cs[t].edges) ∨
        e ∈ (sph.D i).edges := by
  rcases sph with ⟨M, _, _, fOpen, fOut, _, cells, refs, _, _, _, _, _, _, _, _, _, _, _, _, D, Γ,
    _, _, _, _, _, _, Γ_lab, _, _, Γ_sep, _⟩
  dsimp only at hM hfo hft hcells hrefs
  subst hcells
  subst hM
  obtain rfl := eq_of_heq hfo
  obtain rfl := eq_of_heq hft
  obtain rfl := eq_of_heq hrefs
  exact ⟨Γ i, Γ_lab i, Γ_sep i, fun v hv => hv, fun e he => he⟩

namespace LetterChordRing

variable {k : ℕ} (X : LetterChordRing k)

/-- **A kept flag whose lift is on the opening side is off the side of a far face.** In source
`i`, let the labels on the side of a face `o` of a list `Γ'` be in a set `Out` that misses `D`,
with the conditions of `side_piece`. If the lift of a kept flag `w` is on the opening side of a
cycle `Γ` that separates the opening from the outside, then `w` is not on the side of `o`. Indeed,
on the side of `o` the lift of `w` would be on the side of the outside (`side_piece`). -/
theorem off_side (L : LetterRingLabels k) (hL : L.all.Nodup)
    (hq : ∀ i, X.B.faceLabs (X.toRing.q i) = (L.quad i).map some)
    {foL : List ℕ} (hfo : X.B.faceLabs (X.fs 0) = foL.map some)
    (hfo_mem : ∀ u ∈ foL, ∃ j, u = L.a j ∨ u ∈ L.inI j)
    {Γ : List (Fin X.toRing.fin.A.F)} {D : Set ℕ}
    (hΓ : ∀ c ∈ Γ, (∃ v ∈ D, X.toRing.fin.A.lab c = some v) ∧
      ∃ v ∈ D, X.toRing.fin.A.lab (X.toRing.fin.A.t0 c) = some v)
    (hsep : ¬ X.toRing.fin.A.SameFaceSide Γ X.toRing.fo X.toRing.ft)
    (i : Fin k) {Γ' : List (Fin (X.Ms i).F)} {o : Fin (X.Ms i).F} {Out : Set ℕ}
    (hO : ∀ z, (X.Ms i).SameFaceSide Γ' z o → ∀ v, (X.Ms i).lab z = some v → v ∈ Out)
    (hDO : ∀ v ∈ D, v ∉ Out) (hν : ∀ u ∈ (X.ch i).ν, u ∈ Out → u ∈ L.inO i)
    (hfar : ¬ onChosenSide (X.Ms i).toMap (X.ch i).C (X.ch i).side o)
    {w : Fin (X.Ms i).F} (hwK : onChosenSide (X.Ms i).toMap (X.ch i).C (X.ch i).side w)
    (hw : X.toRing.fin.A.SameFaceSide Γ ((X.lift i).f w) X.toRing.fo) :
    ¬ (X.Ms i).SameFaceSide Γ' w o := fun h =>
  hsep (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hw)
    (X.side_piece L hL hq hfo hfo_mem hΓ i hO hDO hν hfar h hwK))

/-- **A bound on the closed inside from bounds on the sources.** Let `Γ` separate the opening from
the outside. Suppose the labels of the opening are in a set `In`. Suppose also that in each source
the labels of kept flags whose lifts are on the opening side of `Γ` are in `In`, and that the
kept cells whose lifted face `faceA` is on that side have their vertices in `In` and their edges
in `InE`. Then the same holds for all labels and cells on the opening side of `Γ`.

A flag on the opening side is in the opening, or the lift of a kept flag of a source
(`fin_cover'`). It is not in the outside, since `Γ` separates the two faces. A cell of the child
sphere is a kept cell of a source, with its face `faceA` lifted (`cellRefs_spec`). -/
theorem enc_of_src {Γ : List (Fin X.toRing.fin.A.F)}
    (hsep : ¬ X.toRing.fin.A.SameFaceSide Γ X.toRing.fo X.toRing.ft) {In InE : Set ℕ}
    {foL : List ℕ} (hfo : X.B.faceLabs (X.fs 0) = foL.map some) (hopen : ∀ u ∈ foL, u ∈ In)
    (hlab : ∀ i w, onChosenSide (X.Ms i).toMap (X.ch i).C (X.ch i).side w →
      X.toRing.fin.A.SameFaceSide Γ ((X.lift i).f w) X.toRing.fo →
      ∀ v, (X.Ms i).lab w = some v → v ∈ In)
    (hcell : ∀ i (τ : Fin (X.cs i).length), (X.ch i).KeptCell (X.refs i) τ →
      X.toRing.fin.A.SameFaceSide Γ ((X.lift i).f (X.refs i τ).faceA) X.toRing.fo →
      (∀ v ∈ (X.cs i)[τ].verts, v ∈ In) ∧ ∀ e ∈ (X.cs i)[τ].edges, e ∈ InE) :
    (∀ z, X.toRing.fin.A.SameFaceSide Γ z X.toRing.fo →
      ∀ v, X.toRing.fin.A.lab z = some v → v ∈ In) ∧
    ∀ t : Fin X.cells.length, X.toRing.fin.A.SameFaceSide Γ (X.cellRefs t).faceA X.toRing.fo →
      (∀ v ∈ X.cells[t].verts, v ∈ In) ∧ ∀ e ∈ X.cells[t].edges, e ∈ InE := by
  refine ⟨fun z hz v hv => ?_, fun t ht => ?_⟩
  · rcases X.fin_cover' z with h | h | ⟨i, w, hw, rfl⟩
    · have hmem := letterMem_faceLabs X.toRing.fin.valid h hv
      rw [X.toRing.fo_faceLabs, show X.toRing.B.faceLabs (X.toRing.fs 0) = foL.map some from hfo]
        at hmem
      obtain ⟨u, hu, he⟩ := List.mem_map.mp hmem
      exact Option.some.inj he ▸ hopen u hu
    · exact absurd (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _
        (LetterChord.sameFaceSide_of_sameFace h) hz)) hsep
    · exact hlab i w hw hz v (((X.lift i).lab w (X.kept_ok i hw)).symm.trans hv)
  · obtain ⟨i, j, -, hK, hc, hA, -, -⟩ := X.cellRefs_spec t
    rw [hc]
    exact hcell i _ hK (hA ▸ ht)

end LetterChordRing

end

end MinorDecomp
