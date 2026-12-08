module

public import MinorDecomp.Nest.BandAlgoLetterHandleCertGiven
public import MinorDecomp.Nest.BandAlgoLetterChildRays
public import MinorDecomp.Nest.BandAlgoPlanarKind
import all MinorDecomp.Nest.BandAlgoLetterHandleCertCells
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# The diagonal chords of the sphere of the handle program (Lemma 10.7)

The words of a traced sphere (`BandSphere.words`) list, for each cell, the chords between any two
of its terminals, the chord from a terminal to itself included. A refinement leaves this diagonal
chord free (`CellRefinement.chord`), so the sphere `lhSph pc` of the handle program need not have
the diagonal chords that the program writes. The child program reads the sphere as words, so its
words must be those of the tables of the program, diagonal included.

Here we put the diagonal chords of the program into the sphere (`BandSphere.withDiagChords`), and
call the result `lhSphW pc`. This is possible since each diagonal chord of the program is a flag
of the sphere: it is a chord from the terminal to another terminal, or the first face of the cell
(`lhSph_sphChord_diag`, from `lcRefineChordFn_diag`). Changing the diagonal chords changes no
other part of the sphere, so the given objects of the band carry over to `lhSphW pc`
(`lhGivenW_exists`). The words of `lhSphW pc` are the words of the tables of the program
(`lhSphW_words`).

Section 2 moves a host (`LetterHost.withDiagChords`, for any letter) and the radial paths and given
objects of a handle band to a sphere with other diagonal chords.
-/

namespace MinorDecomp

open MinorDecomp.Nest

public section

/-! ## 1. Changing the diagonal chords keeps the given objects -/

/-- A host of a sphere is a host of the sphere with other diagonal chords: no field of a host
reads a chord. -/
@[expose] def LetterHost.withDiagChords {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ}
    {sph : BandSphere S.graph n} {ℓ : SurfaceLetter} (Hh : LetterHost S Z Vout Eout sph ℓ)
    (diag : Fin sph.cells.length → ℕ → Fin sph.M.F) :
    LetterHost S Z Vout Eout (sph.withDiagChords diag) ℓ where
  host := Hh.host
  hole := Hh.hole
  host_rend := Hh.host_rend
  host_euler := Hh.host_euler
  host_orient := Hh.host_orient
  host_ordinary := Hh.host_ordinary
  hole_ports := Hh.hole_ports
  hole_verts := Hh.hole_verts
  hole_edges := Hh.hole_edges

/-- The gap radial paths of a handle band on a sphere are gap radial paths on the sphere with other
diagonal chords: no field of the radial paths reads a chord. -/
@[expose] def LetterHandleRaysData.withDiagChords {S : Society} {R : Rendition}
    {T : TracedMap S R} {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {hc_room : c + wallBandStepD p * n < s} {K : ℕ} {P : Fin K → Path}
    {nG : Fin (BandKind.letter .handle).openings → ℕ}
    {gap : (o : Fin (BandKind.letter .handle).openings) → Fin (nG o) → Fin K}
    {Z : Finset ℕ} {sph : BandSphere S.graph n}
    (rays : LetterHandleRaysData T hR arcChoice hn hs hN hc_room P nG gap Z sph)
    (diag : Fin sph.cells.length → ℕ → Fin sph.M.F) :
    LetterHandleRaysData T hR arcChoice hn hs hN hc_room P nG gap Z
      (sph.withDiagChords diag) where
  cut := rays.cut
  join := rays.join
  enter := rays.enter
  enter_le := rays.enter_le
  join_lt_cut := rays.join_lt_cut
  cut_opening := rays.cut_opening
  contacts := rays.contacts
  ray_off := rays.ray_off
  enter_out := rays.enter_out
  ray_cells := rays.ray_cells
  ray_orth := rays.ray_orth
  join_last := rays.join_last
  gap_order := rays.gap_order
  leg_outside := rays.leg_outside

/-- The given objects of a handle band on a sphere are given objects on the sphere with other
diagonal chords: no field reads a chord. -/
@[expose] def LetterHandleGiven.withDiagChords {p n : ℕ} {hn : 10 ≤ n} {S : Society}
    {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
    {arcChoice : Fin R.cells.length → Bool} {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle}
    {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} {c : Fin s}
    {hc : c.1 + wallBandStepD p * n < s} {r : ℕ}
    {blk : Fin ((BandKind.letter .handle).blocks * r) → Fin K} {L : List Path}
    {nG : Fin (BandKind.letter .handle).openings → ℕ}
    {gap : (o : Fin (BandKind.letter .handle).openings) → Fin (nG o) → Fin K}
    {su : LetterHandleSetup T hR arcChoice hn hs hN hc
      (fun φ (j : Fin r) => L.getD (φ.1 * r + j.1) ⟨[], []⟩)
      (fun φ j => P (letterHBlkX blk φ j)) (fun φ j => P (letterHBlkY blk φ j))
      (fun k => P (gap ⟨0, by decide⟩ k))}
    (G : LetterHandleGiven hn T hR arcChoice hs hN P c hc blk L nG gap su)
    (diag : Fin G.sph.cells.length → ℕ → Fin G.sph.M.F) :
    LetterHandleGiven hn T hR arcChoice hs hN P c hc blk L nG gap su where
  sph := G.sph.withDiagChords diag
  rays := G.rays.withDiagChords diag
  H := G.H.withDiagChords diag
  hD := G.hD
  hports := G.hports
  contact := G.contact
  sph_Z := G.sph_Z
  cells_Eout := G.cells_Eout
  Vout_meet := G.Vout_meet
  sites_out := G.sites_out
  enclose := G.enclose
  enclose_out := G.enclose_out
  mid_Vout := G.mid_Vout
  mid_inside := G.mid_inside
  top_order := G.top_order

/-! ## 2. The diagonal chords of the handle program -/

section Handle

variable {idx : Lemma107Idx} {H : LetterHandlePre idx} {cc : LetterHandleCropCert H}
  {st : LetterHandleStripOut}
  {run : LetterHandleRun idx.T idx.hR idx.arcChoice H.hn H.hs idx.hN H.hc_room (lhPaths idx)
    (lhRadX idx H.hK) (lhRadY idx H.hK) (lhRadG idx)}
  {hrun : LetterHandleRunHit cc st run} (pc : LetterHandlePasteCert hrun)

attribute [local irreducible] letterHandleSphereDet letterPasteRingDet letterRing8SkelDet

/-- An entry of a list of values over `Fin n`. -/
private theorem getD_map_finRange {n : ℕ} (f : Fin n → ℕ) (k : Fin n) :
    ((List.finRange n).map f).getD k.1 0 = f k := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
  rfl

/-- Each source of the handle program is a list of cells refined by `letterRefineDet`. -/
private theorem lhSrc_refine (i : Fin 8) : ∃ (F0 : ℕ) (M' : NodeMap),
    (letterHandle8 (lhSrcA idx) (lhSrcR idx st 0) (lhSrcR idx st 1) i).2.1 =
      lcRefineFaceAs F0 M' (letterHandle8 (lhSrcA idx) (lhSrcR idx st 0) (lhSrcR idx st 1) i).1
        (letterHandle8 (lhSrcA idx) (lhSrcR idx st 0) (lhSrcR idx st 1) i).1.length ∧
    (letterHandle8 (lhSrcA idx) (lhSrcR idx st 0) (lhSrcR idx st 1) i).2.2.2 =
      lcRefineChordFn F0 M' (letterHandle8 (lhSrcA idx) (lhSrcR idx st 0) (lhSrcR idx st 1) i).1
        (letterHandle8 (lhSrcA idx) (lhSrcR idx st 0) (lhSrcR idx st 1) i).1.length := by
  fin_cases i <;> exact ⟨_, _, rfl, rfl⟩

/-- Two chords of a refinement between distinct terminals are distinct flags when they join
different pairs: the chords from `p` to `q` and from `q` to `p` have different labels
(`chord_lab`), and two chords from one terminal to two other terminals are on different edges
(`chord_sameEdge_iff`). -/
private theorem chord_ne_facts {M : NodeMap} {c : Cell} (r : CellRefinement M c) :
    (∀ p ∈ c.ports, ∀ q ∈ c.ports, p ≠ q → r.chord p q ≠ r.chord q p) ∧
    ∀ a ∈ c.ports, ∀ p ∈ c.ports, ∀ q ∈ c.ports, a ≠ p → a ≠ q → p ≠ q →
      r.chord a p ≠ r.chord a q := by
  refine ⟨fun p hp q hq hpq h => hpq ?_, fun a ha p hp q hq hap haq hpq h => ?_⟩
  · have h1 := (r.chord_lab p hp q hq hpq).1
    rw [h, (r.chord_lab q hq p hp (Ne.symm hpq)).1] at h1
    exact (Option.some.inj h1).symm
  · have hse : M.SameEdge (r.chord a p) (r.chord a q) := by
      unfold Map.SameEdge
      rw [h]
    rcases (r.chord_sameEdge_iff a ha p hp hap a ha q hq haq).mp hse with h' | h'
    · exact hpq h'.2
    · exact haq h'.1

/-- The diagonal chords of the handle program at cell `k`, from the record of `k` in its
source `i` at place `t`. -/
private theorem lhSph_sphChord_diag_of (k : Fin (lhSph pc).cells.length) (i : Fin 8)
    (t : Fin (pc.X.toChordRing.cs i).length)
    (hr : (lhRecsD idx st).getD k.1 (emptyCell, 0, 0, fun _ _ => 0) = lhRec pc i t) {a : ℕ}
    (ha : a ∈ (lhSph pc).cells[k].ports) :
    (∃ b ∈ (lhSph pc).cells[k].ports, b ≠ a ∧
      (lhSpD idx st).sphChord k.1 a a = (lhSpD idx st).sphChord k.1 a b) ∨
    (lhSpD idx st).sphChord k.1 a a = (lhSpD idx st).sphFaceAs.getD k.1 0 := by
  obtain ⟨F0, M', hfa_src, hch_src⟩ := lhSrc_refine (idx := idx) (st := st) i
  obtain ⟨hcs, hfa_t, -, -⟩ := lhSrc_facts pc i
  obtain ⟨mp, hmp⟩ : ∃ mp : ℕ → ℕ, mp = fun x =>
      (lhPstD idx st).2.2.getD i.1 id ((lhPc8 (lhSpD idx st) i).otn.getD x 0) := ⟨_, rfl⟩
  have hlen : k.1 < (lhRecsD idx st).length := by
    have h := congrArg List.length (lhSpD_sphCells (idx := idx) (st := st))
    rw [List.length_map, lhSph_sphCells pc] at h
    rw [← h]; exact k.2
  -- the chords of the program are those of the source, moved by `mp`
  have hsc : ∀ a b, (lhSpD idx st).sphChord k.1 a b =
      mp (lcRefineChordFn F0 M' (letterHandle8 (lhSrcA idx) (lhSrcR idx st 0) (lhSrcR idx st 1) i).1
        (letterHandle8 (lhSrcA idx) (lhSrcR idx st 0) (lhSrcR idx st 1) i).1.length t.1 a b) := by
    intro a b
    rw [lhSpD_sphChord, hr, ← hch_src, hmp]
  -- the first face of the program is that of the source, moved by `mp`
  have hfa : (lhSpD idx st).sphFaceAs.getD k.1 0 =
      mp ((lcRefineFaceAs F0 M'
        (letterHandle8 (lhSrcA idx) (lhSrcR idx st 0) (lhSrcR idx st 1) i).1
        (letterHandle8 (lhSrcA idx) (lhSrcR idx st 0) (lhSrcR idx st 1) i).1.length).getD
          t.1 0) := by
    rw [lhSpD_sphFaceAs, List.getD_eq_getElem _ _ (by simpa using hlen), List.getElem_map,
      ← List.getD_eq_getElem _ (emptyCell, 0, 0, fun _ _ => 0), hr, ← hfa_src, hfa_t t, hmp]
  -- the cell of the sphere is that of the source
  have hcell : (lhSph pc).cells[k] =
      (letterHandle8 (lhSrcA idx) (lhSrcR idx st 0) (lhSrcR idx st 1) i).1.getD t.1 emptyCell := by
    have h1 : (lhSph pc).cells[k] = (lhSpD idx st).sphCells.getD k.1 emptyCell := by
      rw [lhSph_sphCells pc, List.getD_eq_getElem _ _ k.2]
      rfl
    rw [h1, lhSpD_sphCells, List.getD_eq_getElem _ _ (by simpa using hlen), List.getElem_map,
      ← List.getD_eq_getElem _ (emptyCell, 0, 0, fun _ _ => 0), hr, hcs,
      List.getD_eq_getElem _ _ t.2]
    rfl
  have hnd : (lhSph pc).cells[k].ports.Nodup :=
    ((lhSph pc).cell_nd _ (List.getElem_mem k.2)).1
  obtain ⟨hrev0, hinj0⟩ := chord_ne_facts ((lhSph pc).refs k)
  have hrev : ∀ p ∈ (lhSph pc).cells[k].ports, ∀ q ∈ (lhSph pc).cells[k].ports, p ≠ q →
      (lhSpD idx st).sphChord k.1 p q ≠ (lhSpD idx st).sphChord k.1 q p := by
    intro p hp q hq hpq h
    rw [lhSph_sphChord pc k p hp q hq hpq, lhSph_sphChord pc k q hq p hp (Ne.symm hpq)] at h
    exact hrev0 p hp q hq hpq (Fin.ext h)
  have hinj : ∀ a ∈ (lhSph pc).cells[k].ports, ∀ p ∈ (lhSph pc).cells[k].ports,
      ∀ q ∈ (lhSph pc).cells[k].ports, a ≠ p → a ≠ q → p ≠ q →
        (lhSpD idx st).sphChord k.1 a p ≠ (lhSpD idx st).sphChord k.1 a q := by
    intro a ha p hp q hq hap haq hpq h
    rw [lhSph_sphChord pc k a ha p hp hap, lhSph_sphChord pc k a ha q hq haq] at h
    exact hinj0 a ha p hp q hq hap haq hpq (Fin.ext h)
  rw [hcell] at ha hnd hrev hinj ⊢
  rcases lcRefineChordFn_diag F0 M' _ _ t.1 mp hnd
      (fun p hp q hq hpq h => hrev p hp q hq hpq (by rw [hsc, hsc]; exact h))
      (fun a ha p hp q hq hap haq hpq h => hinj a ha p hp q hq hap haq hpq
        (by rw [hsc, hsc]; exact h)) ha with
    ⟨b, hb, hba, hab⟩ | h
  · exact Or.inl ⟨b, hb, hba, by rw [hsc, hsc, hab]⟩
  · exact Or.inr (by rw [hsc, hfa, h])

/-- **The diagonal chords of the handle program.** For a terminal `a` of cell `k` of the sphere, the
chord that the program writes from `a` to itself is its chord from `a` to another terminal, or the
first face of the cell. -/
theorem lhSph_sphChord_diag (k : Fin (lhSph pc).cells.length) {a : ℕ}
    (ha : a ∈ (lhSph pc).cells[k].ports) :
    (∃ b ∈ (lhSph pc).cells[k].ports, b ≠ a ∧
      (lhSpD idx st).sphChord k.1 a a = (lhSpD idx st).sphChord k.1 a b) ∨
    (lhSpD idx st).sphChord k.1 a a = (lhSpD idx st).sphFaceAs.getD k.1 0 := by
  have hkX : k.1 < pc.X.toChordRing.cells.length := by rw [← lhSph_cells pc]; exact k.2
  obtain ⟨_, hr⟩ := lhRecsD_getD pc ⟨k.1, hkX⟩
  exact lhSph_sphChord_diag_of pc k _ _ hr ha

/-- Each diagonal chord of the handle program at a terminal of a cell is a flag of the sphere: it is
a chord or a first face of the sphere (`lhSph_sphChord_diag`). -/
theorem lhSph_sphChord_diag_lt (k : Fin (lhSph pc).cells.length) {a : ℕ}
    (ha : a ∈ (lhSph pc).cells[k].ports) :
    (lhSpD idx st).sphChord k.1 a a < (lhSph pc).M.F := by
  rcases lhSph_sphChord_diag pc k ha with ⟨b, hb, hba, h⟩ | h
  · rw [h, lhSph_sphChord pc k a ha b hb (Ne.symm hba)]
    exact Fin.isLt _
  · rw [h, lhSph_sphFaceAs pc, getD_map_finRange]
    exact Fin.isLt _

/-- The diagonal chord that `lhSphW pc` takes for a terminal: that of the program, when it is a flag
of the sphere. -/
@[expose] noncomputable def lhDiag (k : Fin (lhSph pc).cells.length) (a : ℕ) :
    Fin (lhSph pc).M.F :=
  if h : (lhSpD idx st).sphChord k.1 a a < (lhSph pc).M.F then ⟨_, h⟩
  else ((lhSph pc).refs k).chord a a

/-- **The traced sphere of the handle program with the diagonal chords of the program.** -/
@[expose] noncomputable def lhSphW : BandSphere idx.S.graph idx.n :=
  (lhSph pc).withDiagChords (lhDiag pc)

/-! ### The given objects carry over to `lhSphW pc` -/

/-- **The given objects of a handle band on `lhSphW pc`.** They are those of `lhGiven_exists`:
changing the diagonal chords changes none of the parts of the sphere that the given objects
read. -/
theorem lhGivenW_exists :
    ∃ G : LetterHandleGiven H.hn idx.T idx.hR idx.arcChoice H.hs idx.hN idx.P
        ⟨idx.c, by have := H.hc_room; wr_omega⟩ H.hc_room (lhBlk idx H.hK) idx.L (fun _ => idx.n)
        (fun _ => idx.gap) (lhSetup hrun),
      G.sph = lhSphW pc ∧
      G.H.host = (letterHandleHostDet (letterHandleCropDet idx) (lhRcD idx st) (lhRfA idx)
        (lhRfR idx st) (lhSpD idx st)).H ∧ G.H.hole.1 = 0 := by
  obtain ⟨G, hG, hH, h0⟩ := lhGiven_exists pc
  have key : ∀ (G : LetterHandleGiven H.hn idx.T idx.hR idx.arcChoice H.hs idx.hN idx.P
      ⟨idx.c, by have := H.hc_room; wr_omega⟩ H.hc_room (lhBlk idx H.hK) idx.L (fun _ => idx.n)
      (fun _ => idx.gap) (lhSetup hrun)) (B : BandSphere idx.S.graph idx.n) (hG : G.sph = B)
      (diag : Fin B.cells.length → ℕ → Fin B.M.F),
      ∃ G' : LetterHandleGiven H.hn idx.T idx.hR idx.arcChoice H.hs idx.hN idx.P
        ⟨idx.c, by have := H.hc_room; wr_omega⟩ H.hc_room (lhBlk idx H.hK) idx.L (fun _ => idx.n)
        (fun _ => idx.gap) (lhSetup hrun),
        G'.sph = B.withDiagChords diag ∧ G'.H.host = G.H.host ∧ G'.H.hole.1 = G.H.hole.1 := by
    intro G B hG diag
    subst hG
    exact ⟨G.withDiagChords diag, rfl, rfl, rfl⟩
  obtain ⟨G', hG', hH', h0'⟩ := key G _ hG (lhDiag pc)
  exact ⟨G', hG', hH'.trans hH, h0'.trans h0⟩

/-! ### The words of `lhSphW pc` -/

/-- The record of the sphere of the handle program, with the opening `opening`. Only the map,
the two faces, the opening, the cells with their faces and chords, the level cycles and their
traces enter its words; the other fields are the masks of the program. -/
@[expose] noncomputable def lhSphRec (sp : LetterHandleSphereDet) (opening : List ℕ) :
    PlanarSphereDet :=
  ⟨sp.A_sph, sp.fOpen, sp.fOut, opening, sp.sphCells, sp.sphFaceAs, sp.sphFaceBs, sp.sphChord,
    sp.D, sp.lv.Γ, sp.lv.insideV, sp.lv.insideE, sp.lv.coreVTop, sp.lv.coreETop,
    (lcFlagsFin sp.A_sph (sp.lv.Γ.getD (3 * idx.n + 1) [])).map fun z => sp.A_sph.labN z.1 - 1⟩

/-- **The words of `lhSphW pc` are those of the tables of the program**, once the opening of the
program is the opening of the sphere (`BandSphere.words_eq_lpSphereWords`). -/
theorem lhSphW_words {opening : List ℕ} (hopen : (lhSph pc).ports = opening) :
    (lhSphW pc).words = lpSphereWords (lhSphRec (idx := idx) (lhSpD idx st) opening) := by
  refine (lhSph pc).withDiagChords_words_eq (lhDiag pc) _ (lhSph_M pc) (lhSph_fOpen_val pc).symm
    (lhSph_fOut_val pc).symm hopen (lhSph_sphCells pc).symm
    (fun k => ((congrArg (fun l => l.getD k.1 0) (lhSph_sphFaceAs pc)).trans
      (getD_map_finRange _ k)).symm)
    (fun k => ((congrArg (fun l => l.getD k.1 0) (lhSph_sphFaceBs pc)).trans
      (getD_map_finRange _ k)).symm)
    (fun k a ha b hb hab => (lhSph_sphChord pc k a ha b hb hab).symm) ?_
    (fun i => (lhSph_D_getD pc i).symm) (fun i => (lhSph_lvΓ pc i).symm) lhSpD_D_length
    lhSpD_lvΓ_length
  intro k a ha
  simp only [lhDiag, dite_eq_left (lhSph_sphChord_diag_lt pc k ha)]
  rfl

end Handle

end

end MinorDecomp
