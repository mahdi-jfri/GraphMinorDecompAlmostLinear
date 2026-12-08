module

public import MinorDecomp.Nest.Lemma108Legs
public import MinorDecomp.Nest.Lemma108SepMask
public import MinorDecomp.Nest.Lemma108Net
public import MinorDecomp.Surface.LetterAlgo
public import MinorDecomp.Nest.Lemma108In107
import MinorDecomp.Wram.FastArithHook

/-!
# The legs of the gap radial paths in the masks (a step of `splitEntry`, the mathematics)

`l108Legs` (`Lemma108Legs.lean`) reads the legs of the gap radial paths out of two lists of words,
at offsets that the caller reads from the headers. Here the two lists are the words of the input of
Lemma 10.7 (`J.enc`) and the words of its drawing (`d.words`). We show that the slices are the legs:
leg `k` of opening `o` is the first `cut o k + 1` vertices and the first `cut o k` edges of the
radial path `gap o k` (`legV_words`, `legE_words`). With the mask of the inner region at level `x`,
the masks are then those of the network `netV`, `netE` of the separation step (`Drawn.netV_mask`,
`Drawn.netE_mask`).

The offsets are: part `5 + o` of the input (the gap radial paths of opening `o`), part `4 + o` of
the drawing (their cuts), part `0` of the input (the cylinder), and in the cylinder the starts of
the parts of the radial path vertices (word `10 + 2s + a`) and of the radial path edges (word
`10 + 2s + K + a`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- A slice of part `i` of `encParts ls`. -/
theorem l108_encParts_drop_take (ls : List (List ℕ)) {i j len : ℕ} (hi : i < ls.length)
    (hj : j + len ≤ (ls.getD i []).length) :
    ((encParts ls).drop (partStart ls i + j)).take len = ((ls.getD i []).drop j).take len := by
  have hle := partStart_add_le ls hi
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop]
    wr_omega
  · intro q h1 h2
    simp only [List.length_take, List.length_drop] at h1 h2
    rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop,
      ← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0, Nat.add_assoc,
      encParts_getD_part ls hi (by wr_omega)]

namespace Lemma107PlanarInput

variable {D : ℕ → ℕ} {J : Lemma107PlanarInput} (d : J.Drawing D)

theorem parts_length' : J.parts.length = 7 := by
  simp [parts, BandKind.openings]

theorem parts_getD_cyl :
    J.parts.getD 0 [] = encodeCylinder J.T J.hR J.arcChoice J.hN J.P := rfl

theorem parts_getD_gap (o : Fin BandKind.planar.openings) :
    J.parts.getD (5 + o.1) [] = List.ofFn fun k => (J.gap o k).1 := by
  unfold parts
  rw [List.getD_append_right _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp)]
  simp

theorem d_parts_getD_cut (o : Fin BandKind.planar.openings) :
    d.parts.getD (4 + o.1) [] = List.ofFn fun k => d.cut o k := by
  have ho := o.2
  simp only [BandKind.openings] at ho
  unfold BandSphereData.parts
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [show 4 + o.1 = o.1 + 1 + 1 + 1 + 1 by wr_omega]
  simp only [List.getD_cons_succ]
  rw [List.getD_append _ _ _ _ (by simp [BandKind.openings]; wr_omega),
    List.getD_eq_getElem _ _ (by simp [BandKind.openings]; wr_omega)]
  simp

/-- Word `k` of part `5 + o` of the input is the gap radial path `gap o k`. -/
theorem enc_getD_gap (o : Fin BandKind.planar.openings) (k : Fin (J.nG o)) :
    J.enc.getD (partStart J.parts (5 + o.1) + k.1) 0 = (J.gap o k).1 := by
  have ho := o.2
  simp only [BandKind.openings] at ho
  unfold enc
  rw [encParts_getD_part _ (by rw [parts_length']; wr_omega) (by rw [parts_getD_gap]; simp),
    parts_getD_gap, List.getD_eq_getElem _ _ (by simp)]
  simp

/-- Word `k` of part `4 + o` of the drawing is the cut `cut o k`. -/
theorem words_getD_cut (o : Fin BandKind.planar.openings) (k : Fin (J.nG o)) :
    d.words.getD (partStart d.parts (4 + o.1) + k.1) 0 = d.cut o k := by
  have ho := o.2
  simp only [BandKind.openings] at ho
  unfold BandSphereData.words
  rw [encParts_getD_part _ (by rw [parts_length]; wr_omega) (by rw [d_parts_getD_cut]; simp),
    d_parts_getD_cut, List.getD_eq_getElem _ _ (by simp)]
  simp

/-- Word `j` of the cylinder in the input. -/
theorem enc_getD_cyl {j : ℕ} (hj : j < (encodeCylinder J.T J.hR J.arcChoice J.hN J.P).length) :
    J.enc.getD (partStart J.parts 0 + j) 0 =
      (encodeCylinder J.T J.hR J.arcChoice J.hN J.P).getD j 0 := by
  unfold enc
  rw [encParts_getD_part _ (by rw [parts_length']; wr_omega) (by rw [parts_getD_cyl]; exact hj),
    parts_getD_cyl]

theorem cyl_length_ge :
    9 + 3 * J.s + 2 * J.K + J.R.cells.length + 2 ≤
      (encodeCylinder J.T J.hR J.arcChoice J.hN J.P).length := by
  unfold encodeCylinder
  rw [encParts_length, cylParts_length]
  wr_omega

theorem cyl_le_enc :
    partStart J.parts 0 + (encodeCylinder J.T J.hR J.arcChoice J.hN J.P).length ≤ J.enc.length :=
  parts_getD_cyl (J := J) ▸ partStart_add_le J.parts (by rw [parts_length']; wr_omega)

/-- Word `10 + 2s + a` of the cylinder in the input is the start of the vertices of radial path `a`.
-/
theorem enc_getD_vstart (a : Fin J.K) :
    J.enc.getD (partStart J.parts 0 + 10 + 2 * J.s + a.1) 0 =
      partStart (cylParts J.T J.hR J.arcChoice J.hN J.P) (9 + 2 * J.s + a.1) := by
  have := cyl_length_ge (J := J)
  have ha := a.2
  rw [show partStart J.parts 0 + 10 + 2 * J.s + a.1 =
    partStart J.parts 0 + (9 + 2 * J.s + a.1 + 1) by wr_omega, enc_getD_cyl (by wr_omega),
    encodeCylinder_start _ _ _ _ _ (by wr_omega)]

/-- Word `10 + 2s + K + a` of the cylinder in the input is the start of the edges of radial path
`a`. -/
theorem enc_getD_estart (a : Fin J.K) :
    J.enc.getD (partStart J.parts 0 + 10 + 2 * J.s + J.K + a.1) 0 =
      partStart (cylParts J.T J.hR J.arcChoice J.hN J.P) (9 + 2 * J.s + J.K + a.1) := by
  have := cyl_length_ge (J := J)
  have ha := a.2
  rw [show partStart J.parts 0 + 10 + 2 * J.s + J.K + a.1 =
    partStart J.parts 0 + (9 + 2 * J.s + J.K + a.1 + 1) by wr_omega, enc_getD_cyl (by wr_omega),
    encodeCylinder_start _ _ _ _ _ (by wr_omega)]

/-- The words of part `q` of the cylinder, in the input. -/
theorem enc_slice_cyl {q j len : ℕ} (hq : q < 9 + 3 * J.s + 2 * J.K + J.R.cells.length)
    (hj : j + len ≤ ((cylParts J.T J.hR J.arcChoice J.hN J.P).getD q []).length) :
    (J.enc.drop (partStart J.parts 0 + partStart (cylParts J.T J.hR J.arcChoice J.hN J.P) q +
      j)).take len = (((cylParts J.T J.hR J.arcChoice J.hN J.P).getD q []).drop j).take len := by
  have hle := partStart_add_le (cylParts J.T J.hR J.arcChoice J.hN J.P) (i := q)
    (by rw [cylParts_length]; exact hq)
  have hc : (encodeCylinder J.T J.hR J.arcChoice J.hN J.P).length =
      (encParts (cylParts J.T J.hR J.arcChoice J.hN J.P)).length := rfl
  unfold enc
  rw [Nat.add_assoc, l108_encParts_drop_take _ (by rw [parts_length']; wr_omega)
      (by rw [parts_getD_cyl, hc]; wr_omega), parts_getD_cyl]
  exact l108_encParts_drop_take (cylParts J.T J.hR J.arcChoice J.hN J.P)
    (by rw [cylParts_length]; exact hq) hj

/-- Word `i` of part `q` of the cylinder, in the input. -/
theorem enc_getD_cyl_part {q i : ℕ} (hq : q < 9 + 3 * J.s + 2 * J.K + J.R.cells.length)
    (hi : i < ((cylParts J.T J.hR J.arcChoice J.hN J.P).getD q []).length) :
    J.enc.getD (partStart J.parts 0 + partStart (cylParts J.T J.hR J.arcChoice J.hN J.P) q + i)
      0 = ((cylParts J.T J.hR J.arcChoice J.hN J.P).getD q []).getD i 0 := by
  have hle := partStart_add_le (cylParts J.T J.hR J.arcChoice J.hN J.P) (i := q)
    (by rw [cylParts_length]; exact hq)
  have hc : (encodeCylinder J.T J.hR J.arcChoice J.hN J.P).length =
      (encParts (cylParts J.T J.hR J.arcChoice J.hN J.P)).length := rfl
  rw [Nat.add_assoc, enc_getD_cyl (by wr_omega)]
  exact encodeCylinder_word _ _ _ _ _ hq hi

/-- The cut of a leg is below the number of vertices of its radial path. -/
theorem cut_lt' {hs : 0 < J.s} (hP : J.T.IsRays J.hR J.arcChoice J.hN hs J.P)
    (o : Fin BandKind.planar.openings) (k : Fin (J.nG o)) :
    d.cut o k < (J.P (J.gap o k)).verts.length :=
  ((d.toPicture hP).join_lt_cut o k).2

/-- **The vertices of leg `k` of opening `o`**, read by `l108Legs`, are the first `cut o k + 1`
vertices of the radial path `gap o k`. -/
theorem legV_words {hs : 0 < J.s} (hP : J.T.IsRays J.hR J.arcChoice J.hN hs J.P)
    (o : Fin BandKind.planar.openings) (k : Fin (J.nG o)) :
    l108LegV J.enc d.words (partStart J.parts (5 + o.1)) (partStart d.parts (4 + o.1))
        (partStart J.parts 0) (partStart J.parts 0 + 10 + 2 * J.s) k.1 =
      (J.P (J.gap o k)).verts.take (d.cut o k + 1) := by
  have hlt := cut_lt' d hP o k
  have ha := (J.gap o k).2
  unfold l108LegV
  rw [enc_getD_gap, words_getD_cut, enc_getD_vstart, ← Nat.add_zero (_ + partStart _ _),
    enc_slice_cyl (by wr_omega) (by rw [cylParts_getD_rayVerts _ _ _ _ _ (J.gap o k)]; wr_omega),
    cylParts_getD_rayVerts _ _ _ _ _ (J.gap o k), List.drop_zero]

/-- **The edges of leg `k` of opening `o`**, read by `l108Legs`, are the first `cut o k` edges of
the radial path `gap o k`. -/
theorem legE_words {hs : 0 < J.s} (hP : J.T.IsRays J.hR J.arcChoice J.hN hs J.P)
    (o : Fin BandKind.planar.openings) (k : Fin (J.nG o)) :
    l108LegE J.enc d.words (partStart J.parts (5 + o.1)) (partStart d.parts (4 + o.1))
        (partStart J.parts 0) (partStart J.parts 0 + 10 + 2 * J.s + J.K) k.1 =
      (J.P (J.gap o k)).edges.take (d.cut o k) := by
  have hlt := cut_lt' d hP o k
  have hpath := ((hP.1 (J.gap o k)).1.1).2.2.1
  have ha := (J.gap o k).2
  unfold l108LegE
  rw [enc_getD_gap, words_getD_cut, enc_getD_estart, ← Nat.add_zero (_ + partStart _ _),
    enc_slice_cyl (by wr_omega) (by rw [cylParts_getD_rayEdges _ _ _ _ _ (J.gap o k)]; wr_omega),
    cylParts_getD_rayEdges _ _ _ _ _ (J.gap o k), List.drop_zero]

/-- The facts that `l108Legs` needs hold for every leg of opening `o`, when the masks have one word
per vertex and one word per edge. -/
theorem legOk {hs : 0 < J.s} (hP : J.T.IsRays J.hR J.arcChoice J.hN hs J.P)
    (o : Fin BandKind.planar.openings) {MV ME : List ℕ} (hMV : MV.length = J.S.graph.n)
    (hME : ME.length = J.S.graph.m) {k : ℕ} (hk : k < J.nG o) :
    L108LegOk J.enc d.words (partStart J.parts (5 + o.1)) (partStart d.parts (4 + o.1))
      (partStart J.parts 0) (partStart J.parts 0 + 10 + 2 * J.s)
      (partStart J.parts 0 + 10 + 2 * J.s + J.K) MV ME k := by
  have ho := o.2
  simp only [BandKind.openings] at ho
  have hg : J.enc.getD (partStart J.parts (5 + o.1) + k) 0 = (J.gap o ⟨k, hk⟩).1 :=
    enc_getD_gap o ⟨k, hk⟩
  have hc : d.words.getD (partStart d.parts (4 + o.1) + k) 0 = d.cut o ⟨k, hk⟩ :=
    words_getD_cut d o ⟨k, hk⟩
  have hlt := cut_lt' d hP o ⟨k, hk⟩
  have hpath := (hP.1 (J.gap o ⟨k, hk⟩)).1.1
  have hlen := hpath.2.2.1
  have ha := (J.gap o ⟨k, hk⟩).2
  have hcl := cyl_length_ge (J := J)
  have hce := cyl_le_enc (J := J)
  have hcyl : 9 + 3 * J.s + 2 * J.K + J.R.cells.length =
      (cylParts J.T J.hR J.arcChoice J.hN J.P).length := (cylParts_length _ _ _ _ _).symm
  have hv := partStart_add_le (cylParts J.T J.hR J.arcChoice J.hN J.P)
    (i := 9 + 2 * J.s + (J.gap o ⟨k, hk⟩).1) (by wr_omega)
  have he := partStart_add_le (cylParts J.T J.hR J.arcChoice J.hN J.P)
    (i := 9 + 2 * J.s + J.K + (J.gap o ⟨k, hk⟩).1) (by wr_omega)
  rw [cylParts_getD_rayVerts] at hv
  rw [cylParts_getD_rayEdges] at he
  have hc' : (encodeCylinder J.T J.hR J.arcChoice J.hN J.P).length =
      (encParts (cylParts J.T J.hR J.arcChoice J.hN J.P)).length := rfl
  have hg5 := partStart_add_le J.parts (i := 5 + o.1) (by rw [parts_length']; wr_omega)
  have hc4 := partStart_add_le d.parts (i := 4 + o.1) (by rw [parts_length]; wr_omega)
  rw [parts_getD_gap, List.length_ofFn] at hg5
  rw [d_parts_getD_cut, List.length_ofFn] at hc4
  unfold L108LegOk
  rw [hg, hc, enc_getD_vstart, enc_getD_estart]
  have hwJ : J.enc = encParts J.parts := rfl
  have hwd : d.words = encParts d.parts := rfl
  refine ⟨by rw [hwJ]; wr_omega, by rw [hwd]; wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    fun i hi => ?_, fun i hi => ?_⟩
  · rw [enc_getD_cyl_part (by wr_omega) (by rw [cylParts_getD_rayVerts]; wr_omega),
      cylParts_getD_rayVerts, List.getD_eq_getElem _ _ (by wr_omega), hMV]
    exact hpath.2.2.2.1 _ (List.getElem_mem _)
  · rw [enc_getD_cyl_part (by wr_omega) (by rw [cylParts_getD_rayEdges]; wr_omega),
      cylParts_getD_rayEdges, List.getD_eq_getElem _ _ (by wr_omega), hME]
    exact (hpath.2.2.2.2 ⟨i, by wr_omega⟩).1

/-- The words of the legs of opening `o`, as `l108Legs` reads them. -/
noncomputable def legVW (o : Fin BandKind.planar.openings) : List ℕ :=
  (List.range (J.nG o)).flatMap (l108LegV J.enc d.words (partStart J.parts (5 + o.1))
    (partStart d.parts (4 + o.1)) (partStart J.parts 0) (partStart J.parts 0 + 10 + 2 * J.s))

/-- The words of the edges of the legs of opening `o`, as `l108Legs` reads them. -/
noncomputable def legEW (o : Fin BandKind.planar.openings) : List ℕ :=
  (List.range (J.nG o)).flatMap (l108LegE J.enc d.words (partStart J.parts (5 + o.1))
    (partStart d.parts (4 + o.1)) (partStart J.parts 0) (partStart J.parts 0 + 10 + 2 * J.s + J.K))

theorem mem_legVW {hs : 0 < J.s} (hP : J.T.IsRays J.hR J.arcChoice J.hN hs J.P)
    (o : Fin BandKind.planar.openings) {v : ℕ} :
    v ∈ legVW d o ↔ ∃ k, ∃ i ≤ d.cut o k, (J.P (J.gap o k)).verts.getD i 0 = v := by
  unfold legVW
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨k, hk, hv⟩
    rw [List.mem_range] at hk
    rw [show k = (⟨k, hk⟩ : Fin (J.nG o)).1 from rfl, legV_words d hP, List.mem_iff_getElem] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    rw [List.length_take] at hi
    refine ⟨⟨k, hk⟩, i, by wr_omega, ?_⟩
    rw [List.getElem_take, List.getD_eq_getElem]
  · rintro ⟨k, i, hi, rfl⟩
    have hlt := cut_lt' d hP o k
    refine ⟨k.1, List.mem_range.mpr k.2, ?_⟩
    rw [legV_words d hP, List.getD_eq_getElem _ _ (by wr_omega)]
    exact List.mem_iff_getElem.mpr ⟨i, by rw [List.length_take]; wr_omega, List.getElem_take⟩

theorem mem_legEW {hs : 0 < J.s} (hP : J.T.IsRays J.hR J.arcChoice J.hN hs J.P)
    (o : Fin BandKind.planar.openings) {e : ℕ} :
    e ∈ legEW d o ↔ ∃ k, ∃ i < d.cut o k, (J.P (J.gap o k)).edges.getD i 0 = e := by
  unfold legEW
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨k, hk, he⟩
    rw [List.mem_range] at hk
    rw [show k = (⟨k, hk⟩ : Fin (J.nG o)).1 from rfl, legE_words d hP, List.mem_iff_getElem] at he
    obtain ⟨i, hi, rfl⟩ := he
    rw [List.length_take] at hi
    refine ⟨⟨k, hk⟩, i, by wr_omega, ?_⟩
    rw [List.getElem_take, List.getD_eq_getElem]
  · rintro ⟨k, i, hi, rfl⟩
    have hlt := cut_lt' d hP o k
    have hlen := ((hP.1 (J.gap o k)).1.1).2.2.1
    refine ⟨k.1, List.mem_range.mpr k.2, ?_⟩
    rw [legE_words d hP, List.getD_eq_getElem _ _ (by wr_omega)]
    exact List.mem_iff_getElem.mpr ⟨i, by rw [List.length_take]; wr_omega, List.getElem_take⟩

end Lemma107PlanarInput

namespace SplitInput.Drawn

variable {p B x M : ℕ} {D : ℕ → ℕ} {I : SplitInput p B x M} (dr : I.Drawn D)

theorem mem_legV (d : dr.pc.in107.Drawing D) {hs : 0 < dr.pc.in107.s}
    (hP : dr.pc.in107.T.IsRays dr.pc.in107.hR dr.pc.in107.arcChoice dr.pc.in107.hN hs dr.pc.in107.P)
    (hpic : dr.pic = d.toPicture hP) {v : ℕ} :
    v ∈ dr.legV ↔ v ∈ Lemma107PlanarInput.legVW d opL ∨ v ∈ Lemma107PlanarInput.legVW d opR := by
  rw [Lemma107PlanarInput.mem_legVW d hP, Lemma107PlanarInput.mem_legVW d hP]
  unfold legV
  rw [hpic]
  constructor
  · rintro ⟨o, k, hk⟩
    rcases op_cases o with rfl | rfl
    · exact Or.inl ⟨k, hk⟩
    · exact Or.inr ⟨k, hk⟩
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · exact ⟨opL, k, hk⟩
    · exact ⟨opR, k, hk⟩

theorem mem_legE (d : dr.pc.in107.Drawing D) {hs : 0 < dr.pc.in107.s}
    (hP : dr.pc.in107.T.IsRays dr.pc.in107.hR dr.pc.in107.arcChoice dr.pc.in107.hN hs dr.pc.in107.P)
    (hpic : dr.pic = d.toPicture hP) {e : ℕ} :
    e ∈ dr.legE ↔ e ∈ Lemma107PlanarInput.legEW d opL ∨ e ∈ Lemma107PlanarInput.legEW d opR := by
  rw [Lemma107PlanarInput.mem_legEW d hP, Lemma107PlanarInput.mem_legEW d hP]
  unfold legE
  rw [hpic]
  constructor
  · rintro ⟨o, k, hk⟩
    rcases op_cases o with rfl | rfl
    · exact Or.inl ⟨k, hk⟩
    · exact Or.inr ⟨k, hk⟩
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · exact ⟨opL, k, hk⟩
    · exact ⟨opR, k, hk⟩

open Classical in
/-- **The mask of the vertices of the network**: the mask of the inner region at level `x` with
`1` put at the legs of both openings is positive exactly at the vertices of `netV`. -/
theorem netV_mask (d : dr.pc.in107.Drawing D) {hs : 0 < dr.pc.in107.s}
    (hP : dr.pc.in107.T.IsRays dr.pc.in107.hR dr.pc.in107.arcChoice dr.pc.in107.hN hs dr.pc.in107.P)
    (hpic : dr.pic = d.toPicture hP) {v : ℕ} (hv : v < I.S.graph.n) :
    0 < (l108Put (setMask I.S.graph.n ((d.toPicture hP).regionV x))
      (Lemma107PlanarInput.legVW d opL ++ Lemma107PlanarInput.legVW d opR) 1).getD v 0 ↔
      v ∈ dr.netV := by
  rw [l108Put_getD _ _ _ (by rw [Lemma107PlanarInput.setMask_length]; exact hv),
    Lemma107PlanarInput.setMask_getD hv]
  have hL := mem_legV dr d hP hpic (v := v)
  have hR : v ∈ dr.pic.regionV x ↔ v ∈ (d.toPicture hP).regionV x := by
    rw [hpic]; exact Iff.rfl
  unfold netV
  rw [Set.mem_union, hL, hR]
  by_cases h1 : v ∈ Lemma107PlanarInput.legVW d opL ∨ v ∈ Lemma107PlanarInput.legVW d opR
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (List.mem_append.mpr h1))]
    exact ⟨fun _ => Or.inr h1, fun _ => Nat.one_pos⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => h1 (List.mem_append.mp h)))]
    by_cases h2 : v ∈ (d.toPicture hP).regionV x
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
      exact ⟨fun _ => Or.inl h2, fun _ => Nat.one_pos⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
      exact ⟨fun h => absurd h (lt_irrefl 0),
        fun h => h.elim (fun h => absurd h h2) (fun h => absurd h h1)⟩

open Classical in
/-- **The mask of the edges of the network**: the mask of the edges of the inner region at level
`x` with `1` put at the edges of the legs of both openings is positive exactly at `netE`. -/
theorem netE_mask (d : dr.pc.in107.Drawing D) {hs : 0 < dr.pc.in107.s}
    (hP : dr.pc.in107.T.IsRays dr.pc.in107.hR dr.pc.in107.arcChoice dr.pc.in107.hN hs dr.pc.in107.P)
    (hpic : dr.pic = d.toPicture hP) {e : ℕ} (he : e < I.S.graph.m) :
    0 < (l108Put (setMask I.S.graph.m ((d.toPicture hP).regionE x))
      (Lemma107PlanarInput.legEW d opL ++ Lemma107PlanarInput.legEW d opR) 1).getD e 0 ↔
      e ∈ dr.netE := by
  rw [l108Put_getD _ _ _ (by rw [Lemma107PlanarInput.setMask_length]; exact he),
    Lemma107PlanarInput.setMask_getD he]
  have hL := mem_legE dr d hP hpic (e := e)
  have hR : e ∈ dr.pic.regionE x ↔ e ∈ (d.toPicture hP).regionE x := by
    rw [hpic]; exact Iff.rfl
  unfold netE
  rw [Set.mem_union, hL, hR]
  by_cases h1 : e ∈ Lemma107PlanarInput.legEW d opL ∨ e ∈ Lemma107PlanarInput.legEW d opR
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (List.mem_append.mpr h1))]
    exact ⟨fun _ => Or.inr h1, fun _ => Nat.one_pos⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => h1 (List.mem_append.mp h)))]
    by_cases h2 : e ∈ (d.toPicture hP).regionE x
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
      exact ⟨fun _ => Or.inl h2, fun _ => Nat.one_pos⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
      exact ⟨fun h => absurd h (lt_irrefl 0),
        fun h => h.elim (fun h => absurd h h2) (fun h => absurd h h1)⟩

end SplitInput.Drawn

end

end MinorDecomp
