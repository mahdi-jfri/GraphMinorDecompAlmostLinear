module

public import MinorDecomp.Nest.BandAlgoLetterHandleCertChords
public import MinorDecomp.Nest.BandAlgoLetterHostCert
public import MinorDecomp.Nest.BandAlgoLetterRingPasteCert
public import MinorDecomp.Nest.Lemma107LetterHandleRingEx
public import MinorDecomp.Nest.BandAlgoPasteMath
import MinorDecomp.Nest.LetterHandleInputSrc

/-!
# The prism and the cycle of pieces of the handle program (Lemma 10.7)

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) pastes the eight pieces of a
handle band into the prism over an octagon. The proof (`Chords.pieceRing_exists`) takes some prism
with the labels `Chords.labels` and some flag of each sealing face. The program builds one prism,
`letterRing8SkelDet`, with labels that it reads from the chords (`letterHandleSkelDet`), and pastes
each piece at the flag of its sealing face labelled by its corner (`lhGlueFlag`).

Here we build the cycle of the proof with the prism and the flags of the program:

* the flag of the program reads the quadrilateral of the piece (`lhGlueFlag_fwd`,
  `lhGlueFlag_rev`, for any chord);
* `Chords.pieceRing_det`: for any maps of the program isomorphic to the eight pieces, there is a
  cycle `X : ch.PieceRing` whose prism is `letterRing8SkelDet` at the labels `ch.labels`, and
  whose sealing flags are those of the program;
* `lhSkel_eq`: for the run read from the programs, the prism of the program is
  `letterRing8SkelDet` at the labels `ch.labels` of the chords of `lhChords_cert`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.LetterHostCert

public section

/-! ## 1. The flag at which the program pastes a piece -/

section Glue

/-- Two rotations of a list without repeats that start with the same entry are equal. -/
private theorem rotate_eq_of_head {L : List ℕ} (hnd : L.Nodup) {i j : ℕ}
    (h : (L.rotate i).head? = (L.rotate j).head?) : L.rotate i = L.rotate j := by
  rcases Nat.eq_zero_or_pos L.length with h0 | hpos
  · rw [List.length_eq_zero_iff.mp h0]; simp
  rw [← List.rotate_mod L i, ← List.rotate_mod L j] at h ⊢
  rw [List.head?_rotate (Nat.mod_lt _ hpos), List.head?_rotate (Nat.mod_lt _ hpos),
    List.getElem?_eq_getElem (Nat.mod_lt _ hpos), List.getElem?_eq_getElem (Nat.mod_lt _ hpos),
    Option.some.injEq, hnd.getElem_inj_iff] at h
  rw [h]

/-- Moving the first entry to the end and reading backwards keeps the first entry. -/
private theorem head?_reverse_rotate_one (l : List ℕ) :
    ((l.rotate 1).reverse).head? = l.head? := by
  cases l with
  | nil => rfl
  | cons a t =>
    rw [show (a :: t).rotate 1 = (t ++ [a]).rotate 0 from List.rotate_cons_succ _ _ _]
    simp

/-- The first label that a face reads is the label of its flag. -/
private theorem faceLabs_head? {M : NodeMap} (hM : M.IsValid) (x : Fin M.F) :
    (M.faceLabs x).head? = some (M.lab x) := by
  have hpos : 0 < M.faceLength x := hM.1.faceLength_pos x
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by
    simpa [NodeMap.faceLabs, Map.faceFlags] using hpos)]
  simp [NodeMap.faceLabs, Map.faceFlags]

variable {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (W : LetterChord M f Ω)
  {pc : LetterCrossChordDet} (ψ : NodeMapIso W.piece pc.piece) (hψb : (ψ.e W.bdry).1 = pc.bdry)

/-- The program finds the corner `a` on the sealing face of the piece. -/
private theorem lhGlue_find {a : ℕ} (ha : a ∈ W.ν) :
    W.piece.lab (W.piece.faceStep^[lcFindFaceRot pc.piece (ψ.e W.bdry) pc.piece.F a] W.bdry) =
      some a := by
  classical
  have hP := W.piece_face 0
  have hlabs : pc.piece.faceLabs (ψ.e W.bdry) = W.ν.map some := by
    have h : W.piece.faceLabs (W.piece.faceStep^[0] W.bdry) = (W.ν.rotate 0).map some :=
      hP.2.2.2
    rw [List.rotate_zero, Function.iterate_zero, id] at h
    rw [ψ.faceLabs_eq, h]
  have ha_face : some a ∈ pc.piece.faceLabs (ψ.e W.bdry) := by
    rw [hlabs]; exact List.mem_map_of_mem ha
  have hPv : pc.piece.IsValid := ψ.isValid_of hP.1
  obtain ⟨y0, hy0, hy0lab⟩ := List.mem_map.mp ha_face
  obtain ⟨⟨j, hj⟩, rfl⟩ := List.mem_ofFn.mp hy0
  have hjF : j < pc.piece.F := by
    have hle : pc.piece.faceLength (ψ.e W.bdry) ≤ pc.piece.F := by
      rw [← hPv.1.card_faceOrbit_eq_faceLength, Nat.card_eq_fintype_card]
      simpa using Fintype.card_le_of_injective
        (fun y : {y : Fin pc.piece.F // pc.piece.toMap.SameFaceOrbit (ψ.e W.bdry) y} => y.1)
        Subtype.val_injective
    wr_omega
  have hfind : pc.piece.lab (pc.piece.faceStep^[lcFindFaceRot pc.piece (ψ.e W.bdry)
      pc.piece.F a] (ψ.e W.bdry)) = some a := by
    unfold lcFindFaceRot
    obtain ⟨r0, hr0⟩ := Option.isSome_iff_exists.mp
      ((List.find?_isSome (p := fun r => pc.piece.lab (pc.piece.faceStep^[r] (ψ.e W.bdry)) ==
        some a)).mpr ⟨j, List.mem_range.mpr hjF, by simpa using hy0lab⟩)
    rw [hr0, Option.getD_some]
    simpa using List.find?_some hr0
  rwa [ψ.map_faceStep_iter, ψ.map_lab] at hfind

include hψb in
/-- **The flag of a piece of the annulus.** If the quadrilateral `Q` of a piece reads the cut
turned by some step and starts at the corner `a`, then the program pastes the piece at the flag
of its sealing face labelled `a`, read forwards, and the face reads `Q` from that flag. -/
theorem lhGlueFlag_fwd {Q : List ℕ} (hQ : ∃ r, Q = W.ν.rotate r) {a : ℕ}
    (ha : Q.head? = some a) :
    Q = W.ν.rotate (lcFindFaceRot pc.piece (ψ.e W.bdry) pc.piece.F a) ∧
      lhGlueFlag pc a false = (ψ.e (W.piece.faceStep^[lcFindFaceRot pc.piece (ψ.e W.bdry)
        pc.piece.F a] W.bdry)).1 := by
  obtain ⟨r, rfl⟩ := hQ
  have haν : a ∈ W.ν := List.mem_rotate.mp (List.mem_of_mem_head? ha)
  wr_set r' := lcFindFaceRot pc.piece (ψ.e W.bdry) pc.piece.F a
  have hP := W.piece_face r'
  have hhead : (W.ν.rotate r').head? = some a := by
    have h := faceLabs_head? hP.1 (W.piece.faceStep^[r'] W.bdry)
    rw [hP.2.2.2, lhGlue_find W ψ haν, List.head?_map] at h
    simpa using h
  refine ⟨rotate_eq_of_head W.ν_nodup (ha.trans hhead.symm), ?_⟩
  have hlt : pc.bdry < pc.piece.F := hψb ▸ (ψ.e W.bdry).2
  have hb : (⟨pc.bdry, hlt⟩ : Fin pc.piece.F) = ψ.e W.bdry := Fin.ext hψb.symm
  unfold lhGlueFlag
  rw [dite_eq_left hlt, hb]
  simp only [Bool.false_eq_true, ite_false]
  rw [ψ.map_faceStep_iter]

include hψb in
/-- **The flag of a piece of a rectangle.** If the quadrilateral `Q` of a piece reads the cut
turned by some step, turned by one more and backwards, and starts at the corner `a`, then the
program pastes the piece at the flag of its sealing face labelled `a`, read backwards, and the
face reads `Q` from that flag. -/
theorem lhGlueFlag_rev {Q : List ℕ} (hQ : ∃ r, Q = ((W.ν.rotate r).rotate 1).reverse) {a : ℕ}
    (ha : Q.head? = some a) :
    Q = ((W.ν.rotate (lcFindFaceRot pc.piece (ψ.e W.bdry) pc.piece.F a)).rotate 1).reverse ∧
      lhGlueFlag pc a true = (ψ.e (W.piece.t1 (W.piece.faceStep^[lcFindFaceRot pc.piece
        (ψ.e W.bdry) pc.piece.F a] W.bdry))).1 := by
  obtain ⟨r, rfl⟩ := hQ
  rw [head?_reverse_rotate_one] at ha
  have haν : a ∈ W.ν := List.mem_rotate.mp (List.mem_of_mem_head? ha)
  wr_set r' := lcFindFaceRot pc.piece (ψ.e W.bdry) pc.piece.F a
  have hP := W.piece_face r'
  have hhead : (W.ν.rotate r').head? = some a := by
    have h := faceLabs_head? hP.1 (W.piece.faceStep^[r'] W.bdry)
    rw [hP.2.2.2, lhGlue_find W ψ haν, List.head?_map] at h
    simpa using h
  refine ⟨by rw [rotate_eq_of_head W.ν_nodup (ha.trans hhead.symm)], ?_⟩
  have hlt : pc.bdry < pc.piece.F := hψb ▸ (ψ.e W.bdry).2
  have hb : (⟨pc.bdry, hlt⟩ : Fin pc.piece.F) = ψ.e W.bdry := Fin.ext hψb.symm
  unfold lhGlueFlag
  rw [dite_eq_left hlt, hb]
  simp only [ite_true]
  rw [ψ.map_faceStep_iter, ψ.map_t1]

end Glue

/-! ## 2. The cycle of the proof with the prism and the flags of the program -/

namespace LetterHandleSetup

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g : ℕ} {P_paths : Fin 2 → Fin mP → Path} {radX₀ radY₀ : Fin 2 → Fin mP → Path}
  {radG : Fin g → Path}
  {su : LetterHandleSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG}

namespace Chords

variable (ch : su.Chords)

/-- The prism over an octagon of the program, at the labels of the chords. -/
abbrev skelDet : NodeMap :=
  letterRing8SkelDet (ch.labels.a 0) (ch.labels.a 1) (ch.labels.a 2) (ch.labels.a 3)
    (ch.labels.a 4) (ch.labels.a 5) (ch.labels.a 6) (ch.labels.a 7)
    (ch.labels.b 0) (ch.labels.b 1) (ch.labels.b 2) (ch.labels.b 3)
    (ch.labels.b 4) (ch.labels.b 5) (ch.labels.b 6) (ch.labels.b 7)
    (ch.labels.inI 0) (ch.labels.inI 1) (ch.labels.inI 2) (ch.labels.inI 3)
    (ch.labels.inI 4) (ch.labels.inI 5) (ch.labels.inI 6) (ch.labels.inI 7)
    (ch.labels.inO 0) (ch.labels.inO 1) (ch.labels.inO 2) (ch.labels.inO 3)
    (ch.labels.inO 4) (ch.labels.inO 5) (ch.labels.inO 6) (ch.labels.inO 7)
    (ch.labels.inR 0) (ch.labels.inR 1) (ch.labels.inR 2) (ch.labels.inR 3)
    (ch.labels.inR 4) (ch.labels.inR 5) (ch.labels.inR 6) (ch.labels.inR 7)

/-- The labels of the prism, in the order of `letterRing8SkelDet_spec`. -/
private theorem labels_all_eq : ch.labels.all = [ch.labels.a 0, ch.labels.a 1, ch.labels.a 2,
    ch.labels.a 3, ch.labels.a 4, ch.labels.a 5, ch.labels.a 6, ch.labels.a 7, ch.labels.b 0,
    ch.labels.b 1, ch.labels.b 2, ch.labels.b 3, ch.labels.b 4, ch.labels.b 5, ch.labels.b 6,
    ch.labels.b 7] ++ ch.labels.inI 0 ++ ch.labels.inI 1 ++ ch.labels.inI 2 ++ ch.labels.inI 3 ++
    ch.labels.inI 4 ++ ch.labels.inI 5 ++ ch.labels.inI 6 ++ ch.labels.inI 7 ++
    ch.labels.inO 0 ++ ch.labels.inO 1 ++ ch.labels.inO 2 ++ ch.labels.inO 3 ++
    ch.labels.inO 4 ++ ch.labels.inO 5 ++ ch.labels.inO 6 ++ ch.labels.inO 7 ++
    ch.labels.inR 0 ++ ch.labels.inR 1 ++ ch.labels.inR 2 ++ ch.labels.inR 3 ++
    ch.labels.inR 4 ++ ch.labels.inR 5 ++ ch.labels.inR 6 ++ ch.labels.inR 7 := by
  have h8 : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  simp only [LetterRingLabels.all, h8, List.map_cons, List.map_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.append_assoc]

/-- **The cycle of the eight pieces with the prism and the flags of the program.** Let `pc i` be
maps of the program with isomorphisms `ψ i` from the pieces that send the boundary flag of
each piece to the boundary flag of the program. Then there is a cycle `X` whose prism is the
prism of the program at the labels `ch.labels`, with its faces at the flags
`0, 32, 2, 6, …, 30`, and whose sealing flag `X.g i` is sent by `ψ i` to the flag at which the
program pastes piece `i`, the one labelled by the corner `ch.labels.a i`.

The facts on the prism come from `letterRing8SkelDet_spec`, as in
`LetterRingLabels.skeleton8`. The facts on the nodes of the pieces do not depend on the prism,
so we read them from the cycle of `pieceRing_exists`. The sealing flags read the quadrilaterals
by `lhGlueFlag_fwd` and `lhGlueFlag_rev`. -/
theorem pieceRing_det {pc : Fin 8 → LetterCrossChordDet}
    (ψ : (i : Fin 8) → NodeMapIso (ch.handleCh i).piece (pc i).piece)
    (hψb : ∀ i, ((ψ i).e (ch.handleCh i).bdry).1 = (pc i).bdry) :
    ∃ X : ch.PieceRing, X.B = ch.skelDet ∧
      (∀ i : Fin 10, (X.fs i).1 = #[0, 32, 2, 6, 10, 14, 18, 22, 26, 30].getD i.1 0) ∧
      ∀ i : Fin 8, ((ψ i).e (X.g i)).1 = lhGlueFlag (pc i) (ch.labels.a i) (i.1 % 2 == 1) := by
  obtain ⟨X0⟩ := ch.pieceRing_exists
  have hnd := ch.labels_nodup
  have hall := labels_all_eq ch
  have hnd' := hnd
  rw [hall] at hnd'
  obtain ⟨fs, hfs, hB, hBχ, hnode, hsimple, hne, hcover, h0, h1, q0, q1, q2, q3, q4, q5, q6, q7⟩ :=
    letterRing8SkelDet_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ hnd'
  have hq : ∀ i : Fin 8, ch.skelDet.faceLabs (fs ⟨i.1 + 2, by wr_omega⟩) =
      (ch.labels.quad i).map some := by
    have hsc : ch.labels.sc = letterNext8 := rfl
    intro i
    fin_cases i
    · rw [LetterRingLabels.quad, hsc]; exact q0
    · rw [LetterRingLabels.quad, hsc]; exact q1
    · rw [LetterRingLabels.quad, hsc]; exact q2
    · rw [LetterRingLabels.quad, hsc]; exact q3
    · rw [LetterRingLabels.quad, hsc]; exact q4
    · rw [LetterRingLabels.quad, hsc]; exact q5
    · rw [LetterRingLabels.quad, hsc]; exact q6
    · rw [LetterRingLabels.quad, hsc]; exact q7
  have hnode' : ∀ v, ch.skelDet.IsNode v ↔ v ∈ ch.labels.all := fun v => by rw [hnode, hall]
  -- the head of each quadrilateral is its corner
  have hhead : ∀ i : Fin 8, (ch.labels.quad i).head? = some (ch.labels.a i) := fun i => by
    simp [LetterRingLabels.quad]
  -- the sealing flags of the program, read back in the pieces
  obtain ⟨e0, f0⟩ := lhGlueFlag_fwd ch.W1 (ψ 0) (hψb 0) ch.quad0_eq (hhead 0)
  obtain ⟨e1, f1⟩ := lhGlueFlag_rev (ch.S1 1) (ψ 1) (hψb 1) ch.quad1_eq (hhead 1)
  obtain ⟨e2, f2⟩ := lhGlueFlag_fwd ch.W4 (ψ 2) (hψb 2) ch.quad2_eq (hhead 2)
  obtain ⟨e3, f3⟩ := lhGlueFlag_rev (ch.S1 0) (ψ 3) (hψb 3) ch.quad3_eq (hhead 3)
  obtain ⟨e4, f4⟩ := lhGlueFlag_fwd ch.W3 (ψ 4) (hψb 4) ch.quad4_eq (hhead 4)
  obtain ⟨e5, f5⟩ := lhGlueFlag_rev (ch.S2 1) (ψ 5) (hψb 5) ch.quad5_eq (hhead 5)
  obtain ⟨e6, f6⟩ := lhGlueFlag_fwd ch.W2 (ψ 6) (hψb 6) ch.quad6_eq (hhead 6)
  obtain ⟨e7, f7⟩ := lhGlueFlag_rev (ch.S2 0) (ψ 7) (hψb 7) ch.quad7_eq (hhead 7)
  wr_set r0 := lcFindFaceRot (pc 0).piece ((ψ 0).e ch.W1.bdry) (pc 0).piece.F (ch.labels.a 0)
  wr_set r1 := lcFindFaceRot (pc 1).piece ((ψ 1).e (ch.S1 1).bdry) (pc 1).piece.F (ch.labels.a 1)
  wr_set r2 := lcFindFaceRot (pc 2).piece ((ψ 2).e ch.W4.bdry) (pc 2).piece.F (ch.labels.a 2)
  wr_set r3 := lcFindFaceRot (pc 3).piece ((ψ 3).e (ch.S1 0).bdry) (pc 3).piece.F (ch.labels.a 3)
  wr_set r4 := lcFindFaceRot (pc 4).piece ((ψ 4).e ch.W3.bdry) (pc 4).piece.F (ch.labels.a 4)
  wr_set r5 := lcFindFaceRot (pc 5).piece ((ψ 5).e (ch.S2 1).bdry) (pc 5).piece.F (ch.labels.a 5)
  wr_set r6 := lcFindFaceRot (pc 6).piece ((ψ 6).e ch.W2.bdry) (pc 6).piece.F (ch.labels.a 6)
  wr_set r7 := lcFindFaceRot (pc 7).piece ((ψ 7).e (ch.S2 0).bdry) (pc 7).piece.F (ch.labels.a 7)
  have p0 := ch.W1.piece_face r0
  have p1 := (ch.S1 1).piece_face_rev r1
  have p2 := ch.W4.piece_face r2
  have p3 := (ch.S1 0).piece_face_rev r3
  have p4 := ch.W3.piece_face r4
  have p5 := (ch.S2 1).piece_face_rev r5
  have p6 := ch.W2.piece_face r6
  have p7 := (ch.S2 0).piece_face_rev r7
  refine ⟨{
    B := ch.skelDet
    fs := fs
    g := letterHandleG
      (ch.W1.piece.faceStep^[r0] ch.W1.bdry)
      ((ch.S1 1).piece.t1 ((ch.S1 1).piece.faceStep^[r1] (ch.S1 1).bdry))
      (ch.W4.piece.faceStep^[r2] ch.W4.bdry)
      ((ch.S1 0).piece.t1 ((ch.S1 0).piece.faceStep^[r3] (ch.S1 0).bdry))
      (ch.W3.piece.faceStep^[r4] ch.W3.bdry)
      ((ch.S2 1).piece.t1 ((ch.S2 1).piece.faceStep^[r5] (ch.S2 1).bdry))
      (ch.W2.piece.faceStep^[r6] ch.W2.bdry)
      ((ch.S2 0).piece.t1 ((ch.S2 0).piece.faceStep^[r7] (ch.S2 0).bdry))
    hB := hB
    hBχ := hBχ
    hfs_simple := hsimple
    hfs_ne := hne
    hfs_cover := hcover
    hB_lab := ?_
    hg_simple := ?_
    hg_labs := ?_
    hnodesB := ?_
    hnodesP := ?_
    hOT := ?_
    hg_bdry := ?_
    hB_node := hnode'
    hfs0 := h0
    hfs1 := h1
    hquad := hq }, rfl, hfs, ?_⟩
  · -- every flag lies in a face with a list of labels
    intro z
    obtain ⟨i, hi⟩ := hcover z
    have hlabs : ∃ l : List ℕ, ch.skelDet.faceLabs (fs i) = l.map some := by
      fin_cases i
      exacts [⟨_, h0⟩, ⟨_, h1⟩, ⟨_, q0⟩, ⟨_, q1⟩, ⟨_, q2⟩, ⟨_, q3⟩, ⟨_, q4⟩, ⟨_, q5⟩, ⟨_, q6⟩,
        ⟨_, q7⟩]
    obtain ⟨l, hl⟩ := hlabs
    obtain ⟨v, -, hv⟩ := letterLab_of_sameFace hB hl hi
    exact ⟨v, hv⟩
  · intro i
    fin_cases i
    exacts [p0.2.2.1, p1.1, p2.2.2.1, p3.1, p4.2.2.1, p5.1, p6.2.2.1, p7.1]
  · intro i
    fin_cases i
    · exact p0.2.2.2.trans (e0 ▸ (hq 0).symm)
    · exact p1.2.trans (e1 ▸ (hq 1).symm)
    · exact p2.2.2.2.trans (e2 ▸ (hq 2).symm)
    · exact p3.2.trans (e3 ▸ (hq 3).symm)
    · exact p4.2.2.2.trans (e4 ▸ (hq 4).symm)
    · exact p5.2.trans (e5 ▸ (hq 5).symm)
    · exact p6.2.2.2.trans (e6 ▸ (hq 6).symm)
    · exact p7.2.trans (e7 ▸ (hq 7).symm)
  · -- the nodes shared with the prism, read from the cycle of `pieceRing_exists`
    intro i v hBv hP
    have h := X0.hnodesB i v ((X0.hB_node v).mpr ((hnode' v).mp hBv)) hP
    rwa [X0.hquad i, ← hq i] at h
  · intro i i' v hii h h'
    have h2 := X0.hnodesP i i' v hii h h'
    rwa [X0.hquad i, ← hq i] at h2
  · -- a flag of the opening is labelled by an inner label, and its `t2` has the same label
    intro a ha hb
    obtain ⟨u, hu, hlu⟩ := letterLab_of_sameFace hB h0 ha
    obtain ⟨w, hw, hlw⟩ := letterLab_of_sameFace hB h1 hb
    rw [(hB.2.1 a).2, hlu, Option.some.injEq] at hlw
    subst hlw
    have hout : ch.labels.IsOut u := by
      simp only [List.mem_append, List.mem_singleton, or_assoc] at hw
      rcases hw with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      exacts [⟨0, Or.inl h⟩, ⟨0, Or.inr h⟩, ⟨1, Or.inl h⟩, ⟨1, Or.inr h⟩, ⟨2, Or.inl h⟩,
        ⟨2, Or.inr h⟩, ⟨3, Or.inl h⟩, ⟨3, Or.inr h⟩, ⟨4, Or.inl h⟩, ⟨4, Or.inr h⟩,
        ⟨5, Or.inl h⟩, ⟨5, Or.inr h⟩, ⟨6, Or.inl h⟩, ⟨6, Or.inr h⟩, ⟨7, Or.inl h⟩,
        ⟨7, Or.inr h⟩]
    simp only [List.mem_append, List.mem_singleton, or_assoc] at hu
    rcases hu with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · rw [h] at hout; exact ch.labels.a_not_out hnd 0 hout
    · exact ch.labels.inI_not_out hnd h hout
    · rw [h] at hout; exact ch.labels.a_not_out hnd 1 hout
    · exact ch.labels.inI_not_out hnd h hout
    · rw [h] at hout; exact ch.labels.a_not_out hnd 2 hout
    · exact ch.labels.inI_not_out hnd h hout
    · rw [h] at hout; exact ch.labels.a_not_out hnd 3 hout
    · exact ch.labels.inI_not_out hnd h hout
    · rw [h] at hout; exact ch.labels.a_not_out hnd 4 hout
    · exact ch.labels.inI_not_out hnd h hout
    · rw [h] at hout; exact ch.labels.a_not_out hnd 5 hout
    · exact ch.labels.inI_not_out hnd h hout
    · rw [h] at hout; exact ch.labels.a_not_out hnd 6 hout
    · exact ch.labels.inI_not_out hnd h hout
    · rw [h] at hout; exact ch.labels.a_not_out hnd 7 hout
    · exact ch.labels.inI_not_out hnd h hout
  · intro i
    fin_cases i
    · exact (ch.W1.piece.toMap.sameFace_faceStep_iterate _ _).symm
    · exact ((ch.S1 1).piece.toMap.sameFace_t1 _).symm.trans
        ((ch.S1 1).piece.toMap.sameFace_faceStep_iterate _ _).symm
    · exact (ch.W4.piece.toMap.sameFace_faceStep_iterate _ _).symm
    · exact ((ch.S1 0).piece.toMap.sameFace_t1 _).symm.trans
        ((ch.S1 0).piece.toMap.sameFace_faceStep_iterate _ _).symm
    · exact (ch.W3.piece.toMap.sameFace_faceStep_iterate _ _).symm
    · exact ((ch.S2 1).piece.toMap.sameFace_t1 _).symm.trans
        ((ch.S2 1).piece.toMap.sameFace_faceStep_iterate _ _).symm
    · exact (ch.W2.piece.toMap.sameFace_faceStep_iterate _ _).symm
    · exact ((ch.S2 0).piece.toMap.sameFace_t1 _).symm.trans
        ((ch.S2 0).piece.toMap.sameFace_faceStep_iterate _ _).symm
  · intro i
    fin_cases i
    · exact f0.symm
    · exact f1.symm
    · exact f2.symm
    · exact f3.symm
    · exact f4.symm
    · exact f5.symm
    · exact f6.symm
    · exact f7.symm

end Chords

end LetterHandleSetup

/-! ## 3. The pastes of the handle program -/

/-- The inner nodes of a chord of the program are those of the chord of the proof that it
matches. -/
theorem lhMid_of_matches {pc : LetterCrossChordDet} {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    {W : LetterChord M f Ω} (h : pc.Matches W) : lhMid pc = W.mid := by
  unfold lhMid LetterChord.mid
  rw [h.1, h.2.1, List.length_map]

/-- **The pastes of the handle program are those of a cycle.** Let `D` be a cycle of eight pieces
whose quadrilateral `i` sits at the flag `2 + 4 i` of the prism, and let `ψ i` move piece `i` to
the map of chord `i` of the program and its sealing flag to the flag of the program at the
corner `i`. Then the program pastes the maps of the chords as `D.detPieces` lists them. -/
theorem letterHandlePastesDet_eq (rc : Fin 2 → LetterCrossRectDet)
    (W1 W2 W3 W4 : LetterCrossChordDet) (S1 S2 : Fin 2 → LetterCrossChordDet)
    (D : LetterRingData 8)
    (ψ : (i : Fin 8) → NodeMapIso (D.P i)
      (letterFin8 W1 (S1 1) W4 (S1 0) W3 (S2 1) W2 (S2 0) i).piece)
    (hq : ∀ i, (D.q i).1 = 2 + 4 * i.1)
    (hg : ∀ i, ((ψ i).e (D.g i)).1 = lhGlueFlag (letterFin8 W1 (S1 1) W4 (S1 0) W3 (S2 1) W2
      (S2 0) i) ((letterHandleCornersDet rc).getD i.1 0) (i.1 % 2 == 1)) :
    letterHandlePastesDet rc W1 W2 W3 W4 S1 S2 =
      D.detPieces (fun i => (letterFin8 W1 (S1 1) W4 (S1 0) W3 (S2 1) W2 (S2 0) i).piece) ψ := by
  have hpl : ∀ n (h : n < 8), (letterHandlePieceList W1 W2 W3 W4 S1 S2).getD n W1 =
      letterFin8 W1 (S1 1) W4 (S1 0) W3 (S2 1) W2 (S2 0) ⟨n, h⟩ := by
    intro n h
    interval_cases n <;> rfl
  unfold letterHandlePastesDet LetterRingData.detPieces
  apply List.ext_getElem (by simp)
  intro n h1 h2
  have hn : n < 8 := by simpa using h1
  rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  simp only
  rw [hq ⟨n, hn⟩, hg ⟨n, hn⟩, hpl n hn]

/-- `letterPasteRingDet_cert` for a prism and pastes equal to those of the cycle. -/
theorem LetterRingData.letterPasteRingDet_cert_of_eq {k : ℕ} (D : LetterRingData k)
    (P' : Fin k → NodeMap) (ψ : (i : Fin k) → NodeMapIso (D.P i) (P' i)) {B : NodeMap}
    {pcs : List (ℕ × NodeMap × ℕ)} (hB : D.B = B) (hpcs : D.detPieces P' ψ = pcs) :
    ∃ e : NodeMapIso D.fin.A (letterPasteRingDet B pcs).1,
      (∀ a, ¬ D.glued k a → (e.e (D.fin.liftB.f a)).1 = (letterPasteRingDet B pcs).2.1 a.1) ∧
      ∀ (i : Fin k) (b : Fin (D.P i).F), ¬ (D.P i).SameFace (D.g i) b →
        (e.e ((D.lp i).f b)).1 = ((letterPasteRingDet B pcs).2.2.getD i.1 id) ((ψ i).e b).1 := by
  subst hB hpcs
  exact D.letterPasteRingDet_cert P' ψ

/-! ## 4. The paste of the handle program, read on the pieces -/

variable {idx : Lemma107Idx} {H : LetterHandlePre idx} {cc : LetterHandleCropCert H}
  {st : LetterHandleStripOut}
  {run : LetterHandleRun idx.T idx.hR idx.arcChoice H.hn H.hs idx.hN H.hc_room (lhPaths idx)
    (lhRadX idx H.hK) (lhRadY idx H.hK) (lhRadG idx)}

/-- The prism of the handle program. -/
noncomputable abbrev lhSkelD (idx : Lemma107Idx) (st : LetterHandleStripOut) : NodeMap :=
  letterHandleSkelDet (lhRcD idx st) (lhSpD idx st).Xb (lhSpD idx st).Yb (lhSpD idx st).inG1
    (lhSpD idx st).inG2 (lhSpD idx st).inG3 (lhSpD idx st).inG4 (lhSpD idx st).W1
    (lhSpD idx st).W2 (lhSpD idx st).W3 (lhSpD idx st).W4 (lhSpD idx st).S1 (lhSpD idx st).S2

/-- The paste of the handle program: the map, the flag map of the prism and those of the
pieces. -/
noncomputable abbrev lhPstD (idx : Lemma107Idx) (st : LetterHandleStripOut) :
    NodeMap × (ℕ → ℕ) × List (ℕ → ℕ) :=
  letterPasteRingDet (lhSkelD idx st)
    (letterHandlePastesDet (lhRcD idx st) (lhSpD idx st).W1 (lhSpD idx st).W2 (lhSpD idx st).W3
      (lhSpD idx st).W4 (lhSpD idx st).S1 (lhSpD idx st).S2)

/-- The sphere of the handle program is the map of its paste. -/
theorem lhSpD_A_sph : (lhSpD idx st).A_sph = (lhPstD idx st).1 := by
  simp only [lhSpD, letterHandleSphereDet, lhPstD, lhSkelD]

/-- The opening face of the handle program is the flag `0` of the prism, moved by the paste. -/
theorem lhSpD_fOpen : (lhSpD idx st).fOpen = (lhPstD idx st).2.1 0 := by
  simp only [lhSpD, letterHandleSphereDet, lhPstD, lhSkelD]

/-- The outside face of the handle program is the flag `32` of the prism, moved by the
paste. -/
theorem lhSpD_fOut : (lhSpD idx st).fOut = (lhPstD idx st).2.1 32 := by
  simp only [lhSpD, letterHandleSphereDet, lhPstD, lhSkelD]

variable (hrun : LetterHandleRunHit cc st run)

attribute [local irreducible] letterRing8SkelDet in
/-- **The prism of the handle program** is the prism at the labels of the chords. The corners
come from the rectangles (`lhRcD_spec`), the boundaries and gaps from `lhSpD_Xb`, …, `lhSpD_inG4`,
and the ends and inner nodes of the chords from the chords of the proof that they match
(`lhStart_of_matches`, `lhEnd_of_matches`, `lhMid_of_matches`, and the ends of the chords of
the proof, `HandleInput.W1_startLab`, …). -/
theorem lhSkel_eq {ch : (lhSetup hrun).Chords}
    (hm : ∀ i : Fin 8, (lhPc8 (lhSpD idx st) i).Matches (ch.handleCh i)) :
    lhSkelD idx st = ch.skelDet := by
  have m0 : (lhSpD idx st).W1.Matches ch.W1 := hm 0
  have m2 : (lhSpD idx st).W4.Matches ch.W4 := hm 2
  have m4 : (lhSpD idx st).W3.Matches ch.W3 := hm 4
  have m6 : (lhSpD idx st).W2.Matches ch.W2 := hm 6
  have mS1 : ∀ φ, ((lhSpD idx st).S1 φ).Matches (ch.S1 φ) := fun φ => by
    fin_cases φ
    exacts [hm 3, hm 1]
  have mS2 : ∀ φ, ((lhSpD idx st).S2 φ).Matches (ch.S2 φ) := fun φ => by
    fin_cases φ
    exacts [hm 7, hm 5]
  have hx1 : ∀ φ, (lhRcD idx st φ).x1 = (lhSetup hrun).x1' φ := fun φ => (lhRcD_spec hrun φ).2.2.2.2.2.2.2.1
  have hxR : ∀ φ, (lhRcD idx st φ).xR = (lhSetup hrun).xR' φ := fun φ =>
    (lhRcD_spec hrun φ).2.2.2.2.2.2.2.2.1
  have hyR : ∀ φ, (lhRcD idx st φ).yR = (lhSetup hrun).yR' φ := fun φ =>
    (lhRcD_spec hrun φ).2.2.2.2.2.2.2.2.2.1
  have hy1 : ∀ φ, (lhRcD idx st φ).y1 = (lhSetup hrun).y1' φ := fun φ =>
    (lhRcD_spec hrun φ).2.2.2.2.2.2.2.2.2.2
  have hinR : ∀ φ, (lhRcD idx st φ).inR = (lhSetup hrun).Rs φ := fun φ => (lhRcD_spec hrun φ).2.2.2.2.2.1
  have hinL : ∀ φ, (lhRcD idx st φ).inL = (lhSetup hrun).Ls φ := fun φ => (lhRcD_spec hrun φ).2.2.2.2.2.2.1
  simp only [lhSkelD, letterHandleSkelDet, lhSpD_Xb hrun, lhSpD_Yb hrun, lhSpD_inG1 hrun,
    lhSpD_inG2 hrun, lhSpD_inG3 hrun, lhSpD_inG4 hrun, hx1, hxR, hyR, hy1, hinR, hinL,
    lhStart_of_matches m0, lhEnd_of_matches m0, lhMid_of_matches m0,
    lhStart_of_matches m2, lhEnd_of_matches m2, lhMid_of_matches m2,
    lhStart_of_matches m4, lhEnd_of_matches m4, lhMid_of_matches m4,
    lhStart_of_matches m6, lhEnd_of_matches m6, lhMid_of_matches m6,
    fun φ => lhStart_of_matches (mS1 φ), fun φ => lhEnd_of_matches (mS1 φ),
    fun φ => lhMid_of_matches (mS1 φ), fun φ => lhStart_of_matches (mS2 φ),
    fun φ => lhEnd_of_matches (mS2 φ), fun φ => lhMid_of_matches (mS2 φ),
    HandleInput.W1_startLab (lhSetup hrun) ch, HandleInput.W1_endLab (lhSetup hrun) ch, HandleInput.W2_startLab (lhSetup hrun) ch,
    HandleInput.W2_endLab (lhSetup hrun) ch, HandleInput.W3_startLab (lhSetup hrun) ch, HandleInput.W3_endLab (lhSetup hrun) ch,
    HandleInput.W4_startLab (lhSetup hrun) ch, HandleInput.W4_endLab (lhSetup hrun) ch, HandleInput.S1_startLab (lhSetup hrun) ch,
    HandleInput.S1_endLab (lhSetup hrun) ch, HandleInput.S2_startLab (lhSetup hrun) ch, HandleInput.S2_endLab (lhSetup hrun) ch]
  rfl

/-- The corners of the program are the corners `a` of the labels of the chords. -/
theorem lhCorners_eq (ch : (lhSetup hrun).Chords) (i : Fin 8) :
    (letterHandleCornersDet (lhRcD idx st)).getD i.1 0 = ch.labels.a i := by
  have hc := fun φ => lhRcD_spec hrun φ
  fin_cases i
  · exact (hc 0).2.2.2.2.2.2.2.2.1
  · exact (hc 1).2.2.2.2.2.2.2.1
  · exact (hc 1).2.2.2.2.2.2.2.2.2.2
  · exact (hc 0).2.2.2.2.2.2.2.1
  · exact (hc 0).2.2.2.2.2.2.2.2.2.2
  · exact (hc 1).2.2.2.2.2.2.2.2.2.1
  · exact (hc 1).2.2.2.2.2.2.2.2.1
  · exact (hc 0).2.2.2.2.2.2.2.2.2.1

/-! ## 5. The paste of the handle program, read on the pieces -/

/-- Following an isomorphism by the isomorphism of an equality moves no flag further. -/
private theorem trans_ofEq_val {M₁ M₂ M₃ : NodeMap} (e : NodeMapIso M₁ M₂) (h : M₂ = M₃)
    (z : Fin M₁.F) : ((e.trans (NodeMapIso.ofEq h)).e z).1 = (e.e z).1 := by
  cases h; rfl

/-- **The paste of the handle program, read on the pieces.** The chords `ch` of the pieces that
the program traces (`hmatch`, with the side table `hside`), the isomorphism `ψ i` from piece `i`
to the map of the program (with its flag map `hotn` and boundary flag `hbdry`), the cycle `X`
with the prism of the program (`hB`, `hfs`) and the flags of the program (`hg`), and the
isomorphism `e` from the pasted sphere of `X` to the sphere of the program, with its values on
the flags of the prism and of the pieces (`hliftB`, `hlp`) and on the two faces of the band
(`hfo`, `hft`). -/
structure LetterHandlePasteCert where
  ch : (lhSetup hrun).Chords
  X : ch.PieceRing
  ψ : (i : Fin 8) → NodeMapIso (ch.handleCh i).piece (lhPc8 (lhSpD idx st) i).piece
  e : NodeMapIso X.toChordRing.toRing.fin.A (lhSpD idx st).A_sph
  hmatch : ∀ i, (lhPc8 (lhSpD idx st) i).Matches (ch.handleCh i)
  hside : ∀ (i : Fin 8) (z : Fin ((lhSetup hrun).Ms8 i).F),
    (lhPc8 (lhSpD idx st) i).side.getD z.1 0 = 1 ↔
      ((lhSetup hrun).Ms8 i).toMap.SameFaceSide (ch.handleCh i).C (ch.handleCh i).side z
  hotn : ∀ (i : Fin 8) (z : Fin ((lhSetup hrun).Ms8 i).F) hz,
    ((ψ i).e (((lhSetup hrun).Ms8 i).toMap.splitIn (ch.handleCh i).hM.1 (ch.handleCh i).hχ
      (ch.handleCh i).C (ch.handleCh i).isCycle (ch.handleCh i).side z hz)).1 =
      (lhPc8 (lhSpD idx st) i).otn.getD z.1 0
  hbdry : ∀ i, ((ψ i).e (ch.handleCh i).bdry).1 = (lhPc8 (lhSpD idx st) i).bdry
  hB : X.B = ch.skelDet
  hfs : ∀ i : Fin 10, (X.fs i).1 = #[0, 32, 2, 6, 10, 14, 18, 22, 26, 30].getD i.1 0
  hg : ∀ i : Fin 8,
    ((ψ i).e (X.g i)).1 = lhGlueFlag (lhPc8 (lhSpD idx st) i) (ch.labels.a i) (i.1 % 2 == 1)
  hliftB : ∀ a, ¬ X.toChordRing.toRing.glued 8 a →
    (e.e (X.toChordRing.toRing.fin.liftB.f a)).1 = (lhPstD idx st).2.1 a.1
  hlp : ∀ (i : Fin 8) (b : Fin (ch.handleCh i).piece.F),
    ¬ (ch.handleCh i).piece.SameFace (X.g i) b →
      (e.e ((X.toChordRing.toRing.lp i).f b)).1 = ((lhPstD idx st).2.2.getD i.1 id) ((ψ i).e b).1
  hfo : (e.e X.toChordRing.toRing.fo).1 = (lhSpD idx st).fOpen
  hft : (e.e X.toChordRing.toRing.ft).1 = (lhSpD idx st).fOut

attribute [local irreducible] letterPasteRingDet letterRing8SkelDet in
/-- **The paste of the handle program is the paste of the proof**. The chords
come from `lhChords_cert`, the isomorphisms of the pieces from `lcBuildChordPiece_spec`, the
cycle from `Chords.pieceRing_det`, and the isomorphism of the spheres from
`letterPasteRingDet_cert`, since the prism and the pastes of the program are those of the cycle
(`lhSkel_eq`, `letterHandlePastesDet_eq`). -/
theorem lhPasteCert_nonempty : Nonempty (LetterHandlePasteCert hrun) := by
  obtain ⟨ch, hpc⟩ := lhChords_cert hrun
  have hspec : ∀ i : Fin 8, (lhPc8 (lhSpD idx st) i).Matches (ch.handleCh i) ∧
      (∀ z : Fin ((lhSetup hrun).Ms8 i).F, (lhPc8 (lhSpD idx st) i).side.getD z.1 0 = 1 ↔
        ((lhSetup hrun).Ms8 i).toMap.SameFaceSide (ch.handleCh i).C (ch.handleCh i).side z) ∧
      ∃ ψ : NodeMapIso (ch.handleCh i).piece (lhPc8 (lhSpD idx st) i).piece,
        (∀ z hz, (ψ.e (((lhSetup hrun).Ms8 i).toMap.splitIn (ch.handleCh i).hM.1
          (ch.handleCh i).hχ (ch.handleCh i).C (ch.handleCh i).isCycle (ch.handleCh i).side z
          hz)).1 = (lhPc8 (lhSpD idx st) i).otn.getD z.1 0) ∧
        (ψ.e (ch.handleCh i).bdry).1 = (lhPc8 (lhSpD idx st) i).bdry := fun i => by
    rw [hpc i]
    exact lcBuildChordPiece_spec (ch.handleCh i)
  choose hm hside ψ hotn hbdry using hspec
  obtain ⟨X, hXB, hfs, hg⟩ := ch.pieceRing_det ψ hbdry
  have hq : ∀ i : Fin 8, (X.toChordRing.toRing.q i).1 = 2 + 4 * i.1 := fun i => by
    change (X.fs ⟨i.1 + 2, by wr_omega⟩).1 = _
    rw [hfs]
    fin_cases i <;> rfl
  have hg' : ∀ i : Fin 8, ((ψ i).e (X.toChordRing.toRing.g i)).1 =
      lhGlueFlag (lhPc8 (lhSpD idx st) i) ((letterHandleCornersDet (lhRcD idx st)).getD i.1 0)
        (i.1 % 2 == 1) := fun i => by
    rw [lhCorners_eq hrun ch i]
    exact hg i
  have hpastes := letterHandlePastesDet_eq (lhRcD idx st) (lhSpD idx st).W1 (lhSpD idx st).W2
    (lhSpD idx st).W3 (lhSpD idx st).W4 (lhSpD idx st).S1 (lhSpD idx st).S2
    X.toChordRing.toRing ψ hq hg'
  obtain ⟨e₀, he1, he2⟩ := X.toChordRing.toRing.letterPasteRingDet_cert_of_eq
    (fun i => (lhPc8 (lhSpD idx st) i).piece) ψ (B := lhSkelD idx st)
    (hXB.trans (lhSkel_eq hrun hm).symm) hpastes.symm
  have hval : ∀ x, ((e₀.trans (NodeMapIso.ofEq (lhSpD_A_sph (idx := idx) (st := st)).symm)).e
      x).1 = (e₀.e x).1 := trans_ofEq_val e₀ _
  refine ⟨⟨ch, X, ψ, e₀.trans (NodeMapIso.ofEq (lhSpD_A_sph (idx := idx) (st := st)).symm), hm,
    hside, hotn, hbdry, hXB, hfs, hg, fun a ha => (hval _).trans (he1 a ha),
    fun i b hb => (hval _).trans (he2 i b hb), ?_, ?_⟩⟩
  · rw [hval, he1 _ X.toChordRing.toRing.not_glued_fs0, lhSpD_fOpen]
    exact congrArg _ (hfs 0)
  · rw [hval, he1 _ X.toChordRing.toRing.not_glued_fs1, lhSpD_fOut]
    exact congrArg _ (hfs 1)

end

end MinorDecomp
