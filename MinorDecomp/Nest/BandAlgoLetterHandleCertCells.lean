module

public import MinorDecomp.Nest.BandAlgoLetterHandleCertSkel
import all MinorDecomp.Nest.Lemma107LetterOfChords
import all MinorDecomp.Nest.Lemma107LetterCells
import MinorDecomp.Wram.FastArithHook

/-!
# The cells of the sphere of the handle program (Lemma 10.7)

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) keeps, from each source of a
piece, the cells whose two faces lie on the kept side of the cut (`letterKeptCells`), and lifts
their faces and chords into the pasted sphere (`LetterChordRing.cellRefs`). The program does the
same with tables: it reads the side table of each cut at the two faces of each cell (`lhKeepFrom`),
and moves the faces and chords by the flag table of the cut and the flag map of the paste.

Here we show that the program finds the cells of the proof, and the faces and chords of the
proof moved to the sphere of the program by the isomorphism `e` of `LetterHandlePasteCert`:

* `lhKeepFrom_eq` (for any chord): the program keeps the cells that the proof keeps;
* `LetterChordRing.lift_val` and `LetterChordRing.cellRefs_val` (for any cycle of pieces): a
  lifted flag, moved by `e`, is the flag that the program computes;
* `lhSphCells_cert`: the cells of the sphere of the handle program are those of the cycle, and
  its faces and chords are those of the cycle moved by `e`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.LetterHostCert

public section

/-! ## 1. The kept cells of one source -/

section Keep

variable {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (W : LetterChord M f Ω) (cs : List Cell)
  (refs : ∀ t : Fin cs.length, CellRefinement M cs[t])

/-- **The program keeps the cells that the proof keeps.** If the tables of faces `fAs`, `fBs`
read the faces of the refinements `refs`, and the side table `side` reads the kept side of the
cut of `W`, then `lhKeepFrom` keeps the cells of `letterKeptIdx`, in the same order. -/
theorem lhKeepFrom_eq {cs' : List Cell} {fAs fBs side : List ℕ} (mp : ℕ → ℕ)
    (chf : ℕ → ℕ → ℕ → ℕ) (hcs : cs' = cs)
    (hfA : ∀ t : Fin cs.length, fAs.getD t.1 0 = (refs t).faceA.1)
    (hfB : ∀ t : Fin cs.length, fBs.getD t.1 0 = (refs t).faceB.1)
    (hside : ∀ z : Fin M.F, side.getD z.1 0 = 1 ↔ onChosenSide M.toMap W.C W.side z) :
    lhKeepFrom cs' fAs fBs side mp chf = (letterKeptIdx W cs refs).map fun t =>
      (cs[t], mp (refs t).faceA.1, mp (refs t).faceB.1, fun a b => mp (chf t.1 a b)) := by
  subst hcs
  unfold lhKeepFrom letterKeptIdx
  symm
  apply finRange_filter_map
  · intro t
    rw [hfA, hfB]
    exact decide_eq_decide.mpr (and_congr (hside _) (hside _)).symm
  · intro t _
    rw [hfA, hfB, List.getD_eq_getElem _ _ t.2]
    rfl

end Keep

/-! ## 2. The cells of a cycle of pieces, moved to the sphere of the program -/

section Pairs

/-- The lists of a family, joined, are read pair by pair (`letterCellPairs`). -/
theorem flatMap_eq_map_letterCellPairs {k : ℕ} {β : Type*} (B : Fin k → List β)
    (cs : Fin k → List Cell) (hlen : ∀ i, (B i).length = (cs i).length) (d : β) :
    (List.finRange k).flatMap B =
      (letterCellPairs cs).map fun p => (B p.1).getD p.2 d := by
  unfold letterCellPairs
  rw [List.map_flatMap]
  congr 1
  funext i
  rw [List.map_map]
  apply List.ext_getElem (by simp [hlen])
  intro n h1 h2
  simp [List.getElem?_eq_getElem h1]

/-- The cells of all pieces are the lists of the pieces, joined. -/
theorem letterCells_eq_flatMap {k : ℕ} (cs : Fin k → List Cell) :
    letterCells cs = (List.finRange k).flatMap cs :=
  (flatMap_eq_map_letterCellPairs cs cs (fun _ => rfl) letterNoCell).symm

end Pairs

namespace LetterChordRing

variable {k : ℕ} (X : LetterChordRing k) {A' : NodeMap} (e : NodeMapIso X.toRing.fin.A A')
  {P' : Fin k → NodeMap} (ψ : (i : Fin k) → NodeMapIso (X.ch i).piece (P' i))
  (lifts : Fin k → ℕ → ℕ) (otn : Fin k → List ℕ)
  (hlp : ∀ (i : Fin k) (b : Fin (X.ch i).piece.F), ¬ (X.ch i).piece.SameFace (X.g i) b →
    (e.e ((X.toRing.lp i).f b)).1 = lifts i ((ψ i).e b).1)
  (hotn : ∀ (i : Fin k) (z : Fin (X.Ms i).F) hz,
    ((ψ i).e ((X.Ms i).toMap.splitIn (X.ch i).hM.1 (X.ch i).hχ (X.ch i).C (X.ch i).isCycle
      (X.ch i).side z hz)).1 = (otn i).getD z.1 0)

include hlp hotn

/-- **A lifted flag, moved to the sphere of the program.** Let `e` move the pasted sphere of `X`
to a map of the program, `ψ i` move piece `i` to the map of the program, `lifts i` be the flag
map of the program for piece `i` (`hlp`), and `otn i` the flag table of the cut of the program
(`hotn`). Then a flag of source `i` that is lifted into the sphere is moved by `e` to
`lifts i (otn i z)`. -/
theorem lift_val (i : Fin k) {x : Fin (X.Ms i).F}
    (hx : ¬ ((¬ onChosenSide (X.Ms i).toMap (X.ch i).C (X.ch i).side x) ∨
      (X.ch i).piece.SameFace (X.g i) ((X.ch i).lift.f x))) :
    (e.e ((X.lift i).f x)).1 = lifts i ((otn i).getD x.1 0) := by
  have hon : onChosenSide (X.Ms i).toMap (X.ch i).C (X.ch i).side x :=
    Classical.byContradiction fun h => hx (Or.inl h)
  have hg : ¬ (X.ch i).piece.SameFace (X.g i) ((X.ch i).lift.f x) := fun h => hx (Or.inr h)
  change (e.e ((X.toRing.lp i).f ((X.ch i).lift.f x))).1 = _
  rw [hlp i _ hg, letterSplitLift_f _ _ _ _ hon, hotn]

/-- **The cell `t` of the cycle, moved to the sphere of the program.** If cell `t` is cell `j`
of the kept cells of piece `i` (`letterCellPairs`), then `e` moves its faces and chords to the
values of the program on the faces and chords of the source cell. -/
theorem cellRefs_val (t : Fin X.cells.length) {i : Fin k} {j : ℕ}
    (hj : j < (X.keptCells i).length)
    (hp : (letterCellPairs X.keptCells)[t.1]'(letterCells_lt _ t) = (i, j)) :
    let s := letterKeptAt (X.ch i) (X.cs i) (X.refs i) ⟨j, hj⟩
    X.cells[t] = (X.cs i)[s] ∧
      (e.e (X.cellRefs t).faceA).1 = lifts i ((otn i).getD (X.refs i s).faceA.1 0) ∧
      (e.e (X.cellRefs t).faceB).1 = lifts i ((otn i).getD (X.refs i s).faceB.1 0) ∧
      ∀ a ∈ (X.cs i)[s].ports, ∀ b ∈ (X.cs i)[s].ports, a ≠ b →
        (e.e ((X.cellRefs t).chord a b)).1 =
          lifts i ((otn i).getD ((X.refs i s).chord a b).1 0) := by
  intro s
  have hspec := letterCellRefs_spec (A := X.toRing.fin.A)
    (Ms := X.Ms) (cs := X.keptCells) X.lift (fun i => (X.ch i).hM) X.toRing.fin.valid
    (fun i => letterKeptRefs (X.ch i) (X.cs i) (X.refs i))
    (fun i j => X.kept_ok i (letterKeptRefs_side (X.ch i) (X.cs i) (X.refs i) j).1)
    (fun i j => X.kept_ok i (letterKeptRefs_side (X.ch i) (X.cs i) (X.refs i) j).2)
    (fun i x hx => X.lift_farSide i x hx) t
  obtain ⟨i', j', hj', hp', hc, hA, hB, hch⟩ := hspec
  obtain ⟨h1, h2⟩ := Prod.mk.inj (hp.symm.trans hp')
  subst h1 h2
  have hside := letterKeptAt_side (X.ch i) (X.cs i) (X.refs i) ⟨j, hj⟩
  refine ⟨hc.trans (letterKeptCells_getElem (X.ch i) (X.cs i) (X.refs i) ⟨j, hj⟩), ?_, ?_, ?_⟩
  · change (e.e (letterCellRefs _ _ _ _ _ _ _ t).faceA).1 = _
    rw [hA, letterKeptRefs_faceA]
    exact X.lift_val e ψ lifts otn hlp hotn i (X.kept_ok i hside.1)
  · change (e.e (letterCellRefs _ _ _ _ _ _ _ t).faceB).1 = _
    rw [hB, letterKeptRefs_faceB]
    exact X.lift_val e ψ lifts otn hlp hotn i (X.kept_ok i hside.2)
  · intro a ha b hb hab
    change (e.e ((letterCellRefs _ _ _ _ _ _ _ t).chord a b)).1 = _
    rw [hch, letterKeptRefs, CellRefinement.letterCast_chord]
    refine X.lift_val e ψ lifts otn hlp hotn i ?_
    exact (X.lift i).not_U_of_sameFace (X.ch i).hM.1 (X.kept_ok i hside.1)
      ((X.refs i s).chord_sameFace_faceA a ha b hb hab).symm

end LetterChordRing

/-! ## 3. The cells of the sphere of the handle program -/

/-- The source of the annulus in the handle program: its cells, the two faces of each cell and
the chords of the refined annulus. -/
noncomputable abbrev lhSrcA (idx : Lemma107Idx) :
    List Cell × List ℕ × List ℕ × (ℕ → ℕ → ℕ → ℕ) :=
  ((letterHandleCropDet idx).ring.outerCells, (lhRfA idx).faceAs, (lhRfA idx).faceBs,
    (lhRfA idx).chord)

/-- The source of the rectangle of family `φ` in the handle program. -/
noncomputable abbrev lhSrcR (idx : Lemma107Idx) (st : LetterHandleStripOut) (φ : Fin 2) :
    List Cell × List ℕ × List ℕ × (ℕ → ℕ → ℕ → ℕ) :=
  ((lhRcD idx st φ).rectCells, (lhRfR idx st φ).faceAs, (lhRfR idx st φ).faceBs,
    (lhRfR idx st φ).chord)

/-- The records of the kept cells of the handle program: each kept cell with its two faces and
its chords in the sphere. -/
noncomputable abbrev lhRecsD (idx : Lemma107Idx) (st : LetterHandleStripOut) :
    List (Cell × ℕ × ℕ × (ℕ → ℕ → ℕ)) :=
  (List.range 8).flatMap fun i =>
    let s := [lhSrcA idx, lhSrcR idx st 1, lhSrcA idx, lhSrcR idx st 0, lhSrcA idx,
      lhSrcR idx st 1, lhSrcA idx, lhSrcR idx st 0].getD i (lhSrcA idx)
    let pc := (letterHandlePieceList (lhSpD idx st).W1 (lhSpD idx st).W2 (lhSpD idx st).W3
      (lhSpD idx st).W4 (lhSpD idx st).S1 (lhSpD idx st).S2).getD i (lhSpD idx st).W1
    lhKeepFrom s.1 s.2.1 s.2.2.1 pc.side
      (fun z => (lhPstD idx st).2.2.getD i id (pc.otn.getD z 0)) s.2.2.2

variable {idx : Lemma107Idx} {st : LetterHandleStripOut}

/-- The cells of the sphere of the handle program are those of its records. -/
theorem lhSpD_sphCells : (lhSpD idx st).sphCells = (lhRecsD idx st).map fun r => r.1 := by
  simp only [lhSpD, letterHandleSphereDet, lhRecsD, lhSrcA, lhSrcR, lhPstD, lhSkelD]

/-- The first faces of the cells of the sphere of the handle program are those of its records. -/
theorem lhSpD_sphFaceAs : (lhSpD idx st).sphFaceAs = (lhRecsD idx st).map fun r => r.2.1 := by
  simp only [lhSpD, letterHandleSphereDet, lhRecsD, lhSrcA, lhSrcR, lhPstD, lhSkelD]

/-- The second faces of the cells of the sphere of the handle program are those of its
records. -/
theorem lhSpD_sphFaceBs : (lhSpD idx st).sphFaceBs = (lhRecsD idx st).map fun r => r.2.2.1 := by
  simp only [lhSpD, letterHandleSphereDet, lhRecsD, lhSrcA, lhSrcR, lhPstD, lhSkelD]

/-- The chords of the cells of the sphere of the handle program are those of its records. -/
theorem lhSpD_sphChord (k a b : ℕ) : (lhSpD idx st).sphChord k a b =
    ((lhRecsD idx st).getD k (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b := by
  simp only [lhSpD, letterHandleSphereDet, lhRecsD, lhSrcA, lhSrcR, lhPstD, lhSkelD]

variable {H : LetterHandlePre idx} {cc : LetterHandleCropCert H}
  {run : LetterHandleRun idx.T idx.hR idx.arcChoice H.hn H.hs idx.hN H.hc_room (lhPaths idx)
    (lhRadX idx H.hK) (lhRadY idx H.hK) (lhRadG idx)}
  {hrun : LetterHandleRunHit cc st run} (pc : LetterHandlePasteCert hrun)

/-- The sources of the program are those of the cycle: the cells, the two faces of each cell and
the chords of the refined annulus and rectangles (`lhCr_outerCells`, `lhRcD_spec`,
`lhRfA_meta`, `lhRfR_meta`). -/
private theorem lhSrc_facts (i : Fin 8) :
    let s := letterHandle8 (lhSrcA idx) (lhSrcR idx st 0) (lhSrcR idx st 1) i
    s.1 = pc.X.toChordRing.cs i ∧
      (∀ t : Fin (pc.X.toChordRing.cs i).length,
        s.2.1.getD t.1 0 = (pc.X.toChordRing.refs i t).faceA.1) ∧
      (∀ t : Fin (pc.X.toChordRing.cs i).length,
        s.2.2.1.getD t.1 0 = (pc.X.toChordRing.refs i t).faceB.1) ∧
      ∀ t : Fin (pc.X.toChordRing.cs i).length, ∀ a ∈ (pc.X.toChordRing.cs i)[t].ports,
        ∀ b ∈ (pc.X.toChordRing.cs i)[t].ports, a ≠ b →
          s.2.2.2 t.1 a b = ((pc.X.toChordRing.refs i t).chord a b).1 := by
  have hA := lhRfA_meta hrun
  have hR := lhRfR_meta hrun
  have hc := fun φ => (lhRcD_spec hrun φ).2.2.1
  intro s
  fin_cases i
  · exact ⟨lhCr_outerCells hrun, fun t => (hA.2 t).1, fun t => (hA.2 t).2.1, fun t => (hA.2 t).2.2⟩
  · exact ⟨hc 1, fun t => ((hR 1).2 t).1, fun t => ((hR 1).2 t).2.1, fun t => ((hR 1).2 t).2.2⟩
  · exact ⟨lhCr_outerCells hrun, fun t => (hA.2 t).1, fun t => (hA.2 t).2.1, fun t => (hA.2 t).2.2⟩
  · exact ⟨hc 0, fun t => ((hR 0).2 t).1, fun t => ((hR 0).2 t).2.1, fun t => ((hR 0).2 t).2.2⟩
  · exact ⟨lhCr_outerCells hrun, fun t => (hA.2 t).1, fun t => (hA.2 t).2.1, fun t => (hA.2 t).2.2⟩
  · exact ⟨hc 1, fun t => ((hR 1).2 t).1, fun t => ((hR 1).2 t).2.1, fun t => ((hR 1).2 t).2.2⟩
  · exact ⟨lhCr_outerCells hrun, fun t => (hA.2 t).1, fun t => (hA.2 t).2.1, fun t => (hA.2 t).2.2⟩
  · exact ⟨hc 0, fun t => ((hR 0).2 t).1, fun t => ((hR 0).2 t).2.1, fun t => ((hR 0).2 t).2.2⟩

/-- The record of the program for the cell `t` of source `i`. -/
private noncomputable abbrev lhRec (i : Fin 8) (t : Fin (pc.X.toChordRing.cs i).length) :
    Cell × ℕ × ℕ × (ℕ → ℕ → ℕ) :=
  ((pc.X.toChordRing.cs i)[t],
    (lhPstD idx st).2.2.getD i.1 id
      ((lhPc8 (lhSpD idx st) i).otn.getD (pc.X.toChordRing.refs i t).faceA.1 0),
    (lhPstD idx st).2.2.getD i.1 id
      ((lhPc8 (lhSpD idx st) i).otn.getD (pc.X.toChordRing.refs i t).faceB.1 0),
    fun a b => (lhPstD idx st).2.2.getD i.1 id ((lhPc8 (lhSpD idx st) i).otn.getD
      ((letterHandle8 (lhSrcA idx) (lhSrcR idx st 0) (lhSrcR idx st 1) i).2.2.2 t.1 a b) 0))

/-- The records of the program, source by source. -/
private theorem lhRecsD_eq : lhRecsD idx st = (List.finRange 8).flatMap fun i =>
    (letterKeptIdx (pc.X.toChordRing.ch i) (pc.X.toChordRing.cs i)
      (pc.X.toChordRing.refs i)).map (lhRec pc i) := by
  have hsrcs : ∀ i : Fin 8, [lhSrcA idx, lhSrcR idx st 1, lhSrcA idx, lhSrcR idx st 0,
      lhSrcA idx, lhSrcR idx st 1, lhSrcA idx, lhSrcR idx st 0].getD i.1 (lhSrcA idx) =
      letterHandle8 (lhSrcA idx) (lhSrcR idx st 0) (lhSrcR idx st 1) i := by
    intro i; fin_cases i <;> rfl
  have hpl : ∀ i : Fin 8, (letterHandlePieceList (lhSpD idx st).W1 (lhSpD idx st).W2
      (lhSpD idx st).W3 (lhSpD idx st).W4 (lhSpD idx st).S1 (lhSpD idx st).S2).getD i.1
      (lhSpD idx st).W1 = lhPc8 (lhSpD idx st) i := by
    intro i; fin_cases i <;> rfl
  unfold lhRecsD
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  congr 1
  funext i
  simp only [hsrcs i, hpl i]
  obtain ⟨h1, h2, h3, -⟩ := lhSrc_facts pc i
  exact lhKeepFrom_eq (pc.X.toChordRing.ch i) (pc.X.toChordRing.cs i) (pc.X.toChordRing.refs i)
    _ _ h1 h2 h3 fun z => (pc.hside i z).trans ⟨bs_symm, bs_symm⟩

/-- The record of the program for cell `t` of the cycle is that of its place in its source. -/
private theorem lhRecsD_getD (t : Fin pc.X.toChordRing.cells.length) :
    ∃ (hj : ((letterCellPairs pc.X.toChordRing.keptCells)[t.1]'(letterCells_lt _ t)).2 <
        (pc.X.toChordRing.keptCells
          ((letterCellPairs pc.X.toChordRing.keptCells)[t.1]'(letterCells_lt _ t)).1).length),
      (lhRecsD idx st).getD t.1 (emptyCell, 0, 0, fun _ _ => 0) =
        lhRec pc ((letterCellPairs pc.X.toChordRing.keptCells)[t.1]'(letterCells_lt _ t)).1
          (letterKeptAt _ _ _ ⟨_, hj⟩) := by
  wr_set p := (letterCellPairs pc.X.toChordRing.keptCells)[t.1]'(letterCells_lt _ t)
  have hj : p.2 < (pc.X.toChordRing.keptCells p.1).length := letterCellPairs_lt _ _ _
  refine ⟨hj, ?_⟩
  have hB := (lhRecsD_eq pc).trans (flatMap_eq_map_letterCellPairs _ pc.X.toChordRing.keptCells
    (fun i => by simp [letterKeptCells]) (emptyCell, 0, 0, fun _ _ => 0))
  have ht := letterCells_lt pc.X.toChordRing.keptCells t
  rw [hB, List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_map,
    List.getD_eq_getElem _ _ (by simpa [letterKeptCells] using hj), List.getElem_map]
  rfl

attribute [local irreducible] letterPasteRingDet in
/-- **The cells of the sphere of the handle program**. They are the cells of
the cycle `X` of the paste certificate, and its faces and chords are those of the cycle moved by
the isomorphism `e`. The program keeps the cells that the proof keeps (`lhKeepFrom_eq`), and it
moves their faces and chords as the lift of the proof does (`LetterChordRing.cellRefs_val`). -/
theorem lhSphCells_cert :
    (lhSpD idx st).sphCells = pc.X.toChordRing.cells ∧
      (lhSpD idx st).sphFaceAs = (List.finRange pc.X.toChordRing.cells.length).map
        (fun t => (pc.e.e (pc.X.toChordRing.cellRefs t).faceA).1) ∧
      (lhSpD idx st).sphFaceBs = (List.finRange pc.X.toChordRing.cells.length).map
        (fun t => (pc.e.e (pc.X.toChordRing.cellRefs t).faceB).1) ∧
      ∀ t : Fin pc.X.toChordRing.cells.length, ∀ a ∈ pc.X.toChordRing.cells[t].ports,
        ∀ b ∈ pc.X.toChordRing.cells[t].ports, a ≠ b →
          (lhSpD idx st).sphChord t.1 a b = (pc.e.e ((pc.X.toChordRing.cellRefs t).chord a b)).1 := by
  have hval := fun t {i} {j} hj hp => pc.X.toChordRing.cellRefs_val pc.e pc.ψ
    (fun i => (lhPstD idx st).2.2.getD i.1 id) (fun i => (lhPc8 (lhSpD idx st) i).otn)
    pc.hlp pc.hotn t (i := i) (j := j) hj hp
  have hlen : (lhRecsD idx st).length = pc.X.toChordRing.cells.length := by
    rw [lhRecsD_eq pc, LetterChordRing.cells, letterCells_eq_flatMap, List.length_flatMap,
      List.length_flatMap]
    simp [letterKeptCells]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lhSpD_sphCells, lhRecsD_eq pc, List.map_flatMap, LetterChordRing.cells,
      letterCells_eq_flatMap]
    congr 1
    funext i
    rw [List.map_map]
    rfl
  · rw [lhSpD_sphFaceAs]
    apply List.ext_getElem (by simp [hlen])
    intro n h1 h2
    have hn : n < pc.X.toChordRing.cells.length := by simpa [hlen] using h1
    obtain ⟨hj, hr⟩ := lhRecsD_getD pc ⟨n, hn⟩
    rw [List.getElem_map, List.getElem_map, List.getElem_finRange]
    change _ = (pc.e.e (pc.X.toChordRing.cellRefs ⟨n, hn⟩).faceA).1
    rw [(hval ⟨n, hn⟩ hj rfl).2.1, ← List.getD_eq_getElem _ (emptyCell, 0, 0, fun _ _ => 0), hr]
  · rw [lhSpD_sphFaceBs]
    apply List.ext_getElem (by simp [hlen])
    intro n h1 h2
    have hn : n < pc.X.toChordRing.cells.length := by simpa [hlen] using h1
    obtain ⟨hj, hr⟩ := lhRecsD_getD pc ⟨n, hn⟩
    rw [List.getElem_map, List.getElem_map, List.getElem_finRange]
    change _ = (pc.e.e (pc.X.toChordRing.cellRefs ⟨n, hn⟩).faceB).1
    rw [(hval ⟨n, hn⟩ hj rfl).2.2.1, ← List.getD_eq_getElem _ (emptyCell, 0, 0, fun _ _ => 0), hr]
  · intro t a ha b hb hab
    obtain ⟨hj, hr⟩ := lhRecsD_getD pc t
    obtain ⟨hc, -, -, hch⟩ := hval t hj rfl
    have ha' := hc ▸ ha
    have hb' := hc ▸ hb
    have hsrc := (lhSrc_facts pc _).2.2.2 _ a ha' b hb' hab
    rw [lhSpD_sphChord, hr, hch a ha' b hb' hab]
    change (lhPstD idx st).2.2.getD _ id ((lhPc8 (lhSpD idx st) _).otn.getD
      ((letterHandle8 (lhSrcA idx) (lhSrcR idx st 0) (lhSrcR idx st 1) _).2.2.2 _ a b) 0) = _
    rw [hsrc]

end

end MinorDecomp
