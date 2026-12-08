module

public import MinorDecomp.Nest.BandAlgoLetterHandleCertChords
public import MinorDecomp.Nest.BandAlgoLetterHostCert
public import MinorDecomp.Nest.BandAlgoLetterRingPasteCert
public import MinorDecomp.Nest.Lemma107LetterHandleRingEx
public import MinorDecomp.Nest.BandAlgoPasteMath
import MinorDecomp.Nest.LetterHandleInputSrc
import MinorDecomp.Wram.FastArithHook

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

include hψb in
/-- Existence of the forward sealing flag `g` of `W.piece` reading `Q` from corner `a`. -/
private theorem lhGlueFlag_seal_fwd {Q : List ℕ} (hQ : ∃ r, Q = W.ν.rotate r) {a : ℕ}
    (ha : Q.head? = some a) :
    ∃ g : Fin W.piece.F, W.piece.IsSimpleFace g ∧ W.piece.faceLabs g = Q.map some ∧
      W.piece.toMap.SameFace g W.bdry ∧ (ψ.e g).1 = lhGlueFlag pc a false := by
  obtain ⟨eQ, hf⟩ := lhGlueFlag_fwd W ψ hψb hQ ha
  let r := lcFindFaceRot pc.piece (ψ.e W.bdry) pc.piece.F a
  have hP := W.piece_face r
  exact ⟨W.piece.faceStep^[r] W.bdry, hP.2.2.1, hP.2.2.2.trans (congrArg (List.map some) eQ.symm),
    (W.piece.toMap.sameFace_faceStep_iterate _ _).symm, hf.symm⟩

include hψb in
/-- Existence of the reversed sealing flag `g` of `W.piece` reading `Q` from corner `a`. -/
private theorem lhGlueFlag_seal_rev {Q : List ℕ} (hQ : ∃ r, Q = ((W.ν.rotate r).rotate 1).reverse)
    {a : ℕ} (ha : Q.head? = some a) :
    ∃ g : Fin W.piece.F, W.piece.IsSimpleFace g ∧ W.piece.faceLabs g = Q.map some ∧
      W.piece.toMap.SameFace g W.bdry ∧ (ψ.e g).1 = lhGlueFlag pc a true := by
  obtain ⟨eQ, hf⟩ := lhGlueFlag_rev W ψ hψb hQ ha
  let r := lcFindFaceRot pc.piece (ψ.e W.bdry) pc.piece.F a
  have hP := W.piece_face_rev r
  exact ⟨W.piece.t1 (W.piece.faceStep^[r] W.bdry), hP.1,
    hP.2.trans (congrArg (List.map some) eQ.symm),
    ((W.piece.toMap.sameFace_t1 _).symm.trans (W.piece.toMap.sameFace_faceStep_iterate _ _).symm),
    hf.symm⟩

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
def skelDet : NodeMap :=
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

/-- Every label on the outer face list belongs to `L.IsOut`. -/
private theorem isOut_of_mem_outer (L : LetterRingLabels 8) {u : ℕ}
    (h : u ∈ [L.b 0] ++ L.inO 0 ++ [L.b 1] ++ L.inO 1 ++ [L.b 2] ++ L.inO 2 ++
      [L.b 3] ++ L.inO 3 ++ [L.b 4] ++ L.inO 4 ++ [L.b 5] ++ L.inO 5 ++
      [L.b 6] ++ L.inO 6 ++ [L.b 7] ++ L.inO 7) : L.IsOut u := by
  simp only [List.mem_append, List.mem_singleton, or_assoc] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  exacts [⟨0, Or.inl h⟩, ⟨0, Or.inr h⟩, ⟨1, Or.inl h⟩, ⟨1, Or.inr h⟩, ⟨2, Or.inl h⟩,
    ⟨2, Or.inr h⟩, ⟨3, Or.inl h⟩, ⟨3, Or.inr h⟩, ⟨4, Or.inl h⟩, ⟨4, Or.inr h⟩,
    ⟨5, Or.inl h⟩, ⟨5, Or.inr h⟩, ⟨6, Or.inl h⟩, ⟨6, Or.inr h⟩, ⟨7, Or.inl h⟩,
    ⟨7, Or.inr h⟩]

/-- No label on the inner face list belongs to `L.IsOut`. -/
private theorem not_isOut_of_mem_inner (L : LetterRingLabels 8) (hnd : L.all.Nodup)
    {u : ℕ}
    (h : u ∈ [L.a 0] ++ L.inI 0 ++ [L.a 1] ++ L.inI 1 ++ [L.a 2] ++ L.inI 2 ++
      [L.a 3] ++ L.inI 3 ++ [L.a 4] ++ L.inI 4 ++ [L.a 5] ++ L.inI 5 ++
      [L.a 6] ++ L.inI 6 ++ [L.a 7] ++ L.inI 7) (hout : L.IsOut u) : False := by
  simp only [List.mem_append, List.mem_singleton, or_assoc] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h] at hout; exact L.a_not_out hnd 0 hout
  · exact L.inI_not_out hnd h hout
  · rw [h] at hout; exact L.a_not_out hnd 1 hout
  · exact L.inI_not_out hnd h hout
  · rw [h] at hout; exact L.a_not_out hnd 2 hout
  · exact L.inI_not_out hnd h hout
  · rw [h] at hout; exact L.a_not_out hnd 3 hout
  · exact L.inI_not_out hnd h hout
  · rw [h] at hout; exact L.a_not_out hnd 4 hout
  · exact L.inI_not_out hnd h hout
  · rw [h] at hout; exact L.a_not_out hnd 5 hout
  · exact L.inI_not_out hnd h hout
  · rw [h] at hout; exact L.a_not_out hnd 6 hout
  · exact L.inI_not_out hnd h hout
  · rw [h] at hout; exact L.a_not_out hnd 7 hout
  · exact L.inI_not_out hnd h hout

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

/-- Assemble `ch.PieceRing` over an abstract prism `B : NodeMap`, avoiding expansion of the
40-argument `letterRing8SkelDet` term inside the proof. -/
private theorem pieceRing_of_skel {pc : Fin 8 → LetterCrossChordDet}
    (ψ : (i : Fin 8) → NodeMapIso (ch.handleCh i).piece (pc i).piece)
    (hψb : ∀ i, ((ψ i).e (ch.handleCh i).bdry).1 = (pc i).bdry)
    (B : NodeMap)
    (hspec : ∃ fs : Fin 10 → Fin B.F,
      (∀ i : Fin 10, (fs i).1 = #[0, 32, 2, 6, 10, 14, 18, 22, 26, 30].getD i.1 0) ∧
      B.IsValid ∧ B.eulerChar = 2 ∧
      (∀ v, B.IsNode v ↔ v ∈ [ch.labels.a 0, ch.labels.a 1, ch.labels.a 2, ch.labels.a 3,
        ch.labels.a 4, ch.labels.a 5, ch.labels.a 6, ch.labels.a 7, ch.labels.b 0, ch.labels.b 1,
        ch.labels.b 2, ch.labels.b 3, ch.labels.b 4, ch.labels.b 5, ch.labels.b 6, ch.labels.b 7] ++
        ch.labels.inI 0 ++ ch.labels.inI 1 ++ ch.labels.inI 2 ++ ch.labels.inI 3 ++
        ch.labels.inI 4 ++ ch.labels.inI 5 ++ ch.labels.inI 6 ++ ch.labels.inI 7 ++
        ch.labels.inO 0 ++ ch.labels.inO 1 ++ ch.labels.inO 2 ++ ch.labels.inO 3 ++
        ch.labels.inO 4 ++ ch.labels.inO 5 ++ ch.labels.inO 6 ++ ch.labels.inO 7 ++
        ch.labels.inR 0 ++ ch.labels.inR 1 ++ ch.labels.inR 2 ++ ch.labels.inR 3 ++
        ch.labels.inR 4 ++ ch.labels.inR 5 ++ ch.labels.inR 6 ++ ch.labels.inR 7) ∧
      (∀ i, B.IsSimpleFace (fs i)) ∧
      (∀ i j, B.SameFace (fs i) (fs j) → i = j) ∧
      (∀ z : Fin B.F, ∃ i, B.SameFace (fs i) z) ∧
      B.faceLabs (fs 0) =
        ([ch.labels.a 0] ++ ch.labels.inI 0 ++ [ch.labels.a 1] ++ ch.labels.inI 1 ++
         [ch.labels.a 2] ++ ch.labels.inI 2 ++ [ch.labels.a 3] ++ ch.labels.inI 3 ++
         [ch.labels.a 4] ++ ch.labels.inI 4 ++ [ch.labels.a 5] ++ ch.labels.inI 5 ++
         [ch.labels.a 6] ++ ch.labels.inI 6 ++ [ch.labels.a 7] ++ ch.labels.inI 7).map some ∧
      B.faceLabs (fs 1) =
        ([ch.labels.b 0] ++ ch.labels.inO 0 ++ [ch.labels.b 1] ++ ch.labels.inO 1 ++
         [ch.labels.b 2] ++ ch.labels.inO 2 ++ [ch.labels.b 3] ++ ch.labels.inO 3 ++
         [ch.labels.b 4] ++ ch.labels.inO 4 ++ [ch.labels.b 5] ++ ch.labels.inO 5 ++
         [ch.labels.b 6] ++ ch.labels.inO 6 ++ [ch.labels.b 7] ++ ch.labels.inO 7).map some ∧
      B.faceLabs (fs 2) = ([ch.labels.a 0] ++ ch.labels.inI 0 ++ [ch.labels.a 1] ++ ch.labels.inR 1 ++ [ch.labels.b 1] ++ (ch.labels.inO 0).reverse ++ [ch.labels.b 0] ++ (ch.labels.inR 0).reverse).map some ∧
      B.faceLabs (fs 3) = ([ch.labels.a 1] ++ ch.labels.inI 1 ++ [ch.labels.a 2] ++ ch.labels.inR 2 ++ [ch.labels.b 2] ++ (ch.labels.inO 1).reverse ++ [ch.labels.b 1] ++ (ch.labels.inR 1).reverse).map some ∧
      B.faceLabs (fs 4) = ([ch.labels.a 2] ++ ch.labels.inI 2 ++ [ch.labels.a 3] ++ ch.labels.inR 3 ++ [ch.labels.b 3] ++ (ch.labels.inO 2).reverse ++ [ch.labels.b 2] ++ (ch.labels.inR 2).reverse).map some ∧
      B.faceLabs (fs 5) = ([ch.labels.a 3] ++ ch.labels.inI 3 ++ [ch.labels.a 4] ++ ch.labels.inR 4 ++ [ch.labels.b 4] ++ (ch.labels.inO 3).reverse ++ [ch.labels.b 3] ++ (ch.labels.inR 3).reverse).map some ∧
      B.faceLabs (fs 6) = ([ch.labels.a 4] ++ ch.labels.inI 4 ++ [ch.labels.a 5] ++ ch.labels.inR 5 ++ [ch.labels.b 5] ++ (ch.labels.inO 4).reverse ++ [ch.labels.b 4] ++ (ch.labels.inR 4).reverse).map some ∧
      B.faceLabs (fs 7) = ([ch.labels.a 5] ++ ch.labels.inI 5 ++ [ch.labels.a 6] ++ ch.labels.inR 6 ++ [ch.labels.b 6] ++ (ch.labels.inO 5).reverse ++ [ch.labels.b 5] ++ (ch.labels.inR 5).reverse).map some ∧
      B.faceLabs (fs 8) = ([ch.labels.a 6] ++ ch.labels.inI 6 ++ [ch.labels.a 7] ++ ch.labels.inR 7 ++ [ch.labels.b 7] ++ (ch.labels.inO 6).reverse ++ [ch.labels.b 6] ++ (ch.labels.inR 6).reverse).map some ∧
      B.faceLabs (fs 9) = ([ch.labels.a 7] ++ ch.labels.inI 7 ++ [ch.labels.a 0] ++ ch.labels.inR 0 ++ [ch.labels.b 0] ++ (ch.labels.inO 7).reverse ++ [ch.labels.b 7] ++ (ch.labels.inR 7).reverse).map some) :
    ∃ X : ch.PieceRing, X.B = B ∧
      (∀ i : Fin 10, (X.fs i).1 = #[0, 32, 2, 6, 10, 14, 18, 22, 26, 30].getD i.1 0) ∧
      ∀ i : Fin 8, ((ψ i).e (X.g i)).1 = lhGlueFlag (pc i) (ch.labels.a i) (i.1 % 2 == 1) := by
  obtain ⟨X0⟩ := ch.pieceRing_exists
  have hnd := ch.labels_nodup
  have hall := labels_all_eq ch
  obtain ⟨fs, hfs, hB, hBχ, hnode, hsimple, hne, hcover, h0, h1, q0, q1, q2, q3, q4, q5, q6, q7⟩ :=
    hspec
  have hq : ∀ i : Fin 8, B.faceLabs (fs ⟨i.1 + 2, by wr_omega⟩) =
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
  have hnode' : ∀ v, B.IsNode v ↔ v ∈ ch.labels.all := fun v => by rw [hnode, hall]
  have hhead : ∀ i : Fin 8, (ch.labels.quad i).head? = some (ch.labels.a i) := fun i => by
    simp [LetterRingLabels.quad]
  have hseal : ∀ i : Fin 8, ∃ g : Fin (ch.handleCh i).piece.F,
      (ch.handleCh i).piece.IsSimpleFace g ∧
      (ch.handleCh i).piece.faceLabs g = (ch.labels.quad i).map some ∧
      (ch.handleCh i).piece.toMap.SameFace g (ch.handleCh i).bdry ∧
      ((ψ i).e g).1 = lhGlueFlag (pc i) (ch.labels.a i) (i.1 % 2 == 1) := fun i => by
    fin_cases i
    · exact lhGlueFlag_seal_fwd ch.W1 (ψ 0) (hψb 0) ch.quad0_eq (hhead 0)
    · exact lhGlueFlag_seal_rev (ch.S1 1) (ψ 1) (hψb 1) ch.quad1_eq (hhead 1)
    · exact lhGlueFlag_seal_fwd ch.W4 (ψ 2) (hψb 2) ch.quad2_eq (hhead 2)
    · exact lhGlueFlag_seal_rev (ch.S1 0) (ψ 3) (hψb 3) ch.quad3_eq (hhead 3)
    · exact lhGlueFlag_seal_fwd ch.W3 (ψ 4) (hψb 4) ch.quad4_eq (hhead 4)
    · exact lhGlueFlag_seal_rev (ch.S2 1) (ψ 5) (hψb 5) ch.quad5_eq (hhead 5)
    · exact lhGlueFlag_seal_fwd ch.W2 (ψ 6) (hψb 6) ch.quad6_eq (hhead 6)
    · exact lhGlueFlag_seal_rev (ch.S2 0) (ψ 7) (hψb 7) ch.quad7_eq (hhead 7)
  choose g hg_simple hg_labs hg_bdry hg_eq using hseal
  refine ⟨{
    B := B
    fs := fs
    g := g
    hB := hB
    hBχ := hBχ
    hfs_simple := hsimple
    hfs_ne := hne
    hfs_cover := hcover
    hB_lab := fun z => by
      obtain ⟨i, hi⟩ := hcover z
      have hlabs : ∃ l : List ℕ, B.faceLabs (fs i) = l.map some := by
        by_cases h0i : i.1 = 0
        · exact ⟨_, (show i = 0 from Fin.ext h0i) ▸ h0⟩
        · by_cases h1i : i.1 = 1
          · exact ⟨_, (show i = 1 from Fin.ext h1i) ▸ h1⟩
          · refine ⟨ch.labels.quad ⟨i.1 - 2, by wr_omega⟩, ?_⟩
            have hi' : (⟨(i.1 - 2) + 2, by wr_omega⟩ : Fin 10) = i := Fin.ext (by dsimp; wr_omega)
            exact hi' ▸ hq ⟨i.1 - 2, by wr_omega⟩
      obtain ⟨l, hl⟩ := hlabs
      obtain ⟨v, -, hv⟩ := letterLab_of_sameFace hB hl hi
      exact ⟨v, hv⟩
    hg_simple := hg_simple
    hg_labs := fun i => (hg_labs i).trans (hq i).symm
    hnodesB := fun i v hBv hP => by
      have h := X0.hnodesB i v ((X0.hB_node v).mpr ((hnode' v).mp hBv)) hP
      rwa [X0.hquad i, ← hq i] at h
    hnodesP := fun i i' v hii h h' => by
      have h2 := X0.hnodesP i i' v hii h h'
      rwa [X0.hquad i, ← hq i] at h2
    hOT := fun a ha hb => by
      obtain ⟨u, hu, hlu⟩ := letterLab_of_sameFace hB h0 ha
      obtain ⟨w, hw, hlw⟩ := letterLab_of_sameFace hB h1 hb
      rw [(hB.2.1 a).2, hlu, Option.some.injEq] at hlw
      subst hlw
      exact not_isOut_of_mem_inner ch.labels hnd hu (isOut_of_mem_outer ch.labels hw)
    hg_bdry := hg_bdry
    hB_node := hnode'
    hfs0 := h0
    hfs1 := h1
    hquad := hq }, rfl, hfs, hg_eq⟩

attribute [local irreducible] letterRing8SkelDet in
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
  have hnd' := ch.labels_nodup
  rw [labels_all_eq ch] at hnd'
  exact pieceRing_of_skel ch ψ hψb ch.skelDet
    (letterRing8SkelDet_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ hnd')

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
  simp only [lhSkelD, letterHandleSkelDet, LetterHandleSetup.Chords.skelDet, lhSpD_Xb hrun, lhSpD_Yb hrun, lhSpD_inG1 hrun,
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

set_option genInjectivity false in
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
