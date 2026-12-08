module

public import MinorDecomp.Nest.Lemma108LegsMath
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The boundary cycles in the words of the drawing (a tool for `splitEntry`)

The separation step uses the boundary cycle `D_x` of each opening: the cycle of level `x - 1` of its
sphere. The words of the drawing hold the sphere of opening `o` as part `11 + o`, and the sphere
holds the vertices of the cycle of level `i` as its part `3 + 2c + i`, where `c` is its number of
cells (word `2` of its part `1`). So the vertices of the boundary cycle are a slice of the words of
the drawing, found by five reads (`l108RimW`).

* `l108RimSeg`, `l108RimLab`: put a word at the vertices of the boundary cycle, or at their labels.
* `Lemma107PlanarInput.rimW_eq`: the slice is the vertex list of the cycle.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- The start of the slice of the boundary cycle of opening `o` in the words `DW` of the drawing. -/
def l108RimOff (DW : List ℕ) (o x : ℕ) : ℕ :=
  DW.getD (12 + o) 0 + DW.getD (DW.getD (12 + o) 0 + 3 + 2 * DW.getD (DW.getD (12 + o) 0 +
    DW.getD (DW.getD (12 + o) 0 + 2) 0 + 2) 0 + x) 0

/-- The end of the slice of the boundary cycle of opening `o`. -/
def l108RimEnd (DW : List ℕ) (o x : ℕ) : ℕ :=
  DW.getD (12 + o) 0 + DW.getD (DW.getD (12 + o) 0 + 4 + 2 * DW.getD (DW.getD (12 + o) 0 +
    DW.getD (DW.getD (12 + o) 0 + 2) 0 + 2) 0 + x) 0

/-- The vertices of the boundary cycle of opening `o`, as a slice of the words of the drawing. -/
def l108RimW (DW : List ℕ) (o x : ℕ) : List ℕ :=
  (DW.drop (l108RimOff DW o x)).take (l108RimEnd DW o x - l108RimOff DW o x)

/-- The reads of `l108RimSeg` and `l108RimLab`: the five words that lead to the slice lie in `DW`,
and the slice too. -/
def L108RimOk (DW : List ℕ) (o x : ℕ) : Prop :=
  12 + o < DW.length ∧ DW.getD (12 + o) 0 + 2 < DW.length ∧
    DW.getD (12 + o) 0 + DW.getD (DW.getD (12 + o) 0 + 2) 0 + 2 < DW.length ∧
    DW.getD (12 + o) 0 + 4 + 2 * DW.getD (DW.getD (12 + o) 0 +
      DW.getD (DW.getD (12 + o) 0 + 2) 0 + 2) 0 + x < DW.length ∧
    l108RimOff DW o x ≤ l108RimEnd DW o x ∧ l108RimEnd DW o x ≤ DW.length

/-- Put the word `a` at the vertices of the boundary cycle of opening `o` in the mask at `mk`. -/
wram_def l108RimSeg (segP : ℕ) (dw, o, x, mk, a) {
  so := mem[dw + 12 + o]
  p1 := mem[dw + so + 2]
  nc := mem[dw + so + p1 + 2]
  st := mem[dw + so + 3 + 2 * nc + x]
  en := mem[dw + so + 4 + 2 * nc + x]
  z := segP(dw, so + st, (so + en) - (so + st), mk, a)
  return 0
}

/-- `l108RimSeg` puts `a` at the boundary cycle of opening `o`. -/
def l108RimSegSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × List ℕ × ℕ) where
  pre := fun (DW, o, x, M, a) args => ⨆ (dw : ℕ) (mk : ℕ),
    ⌜args = [dw, o, x, mk, a] ∧ 1 < 2 ^ w ∧ L108RimOk DW o x ∧ dw + DW.length < 2 ^ w ∧
      mk + M.length < 2 ^ w ∧ a < 2 ^ w ∧ ∀ v ∈ l108RimW DW o x, v < M.length⌝ *
    Assn.list dw DW * Assn.list mk M
  post := fun (DW, o, x, M, a) args r => ⨆ (dw : ℕ) (mk : ℕ),
    ⌜args = [dw, o, x, mk, a] ∧ r = 0⌝ *
    Assn.list dw DW * Assn.list mk (l108Put M (l108RimW DW o x) a)

theorem l108_getElem_getD {W : List ℕ} {i j : ℕ} (h : i < W.length) (e : i = j) :
    W[i] = W.getD j 0 := by
  subst e; exact (List.getD_eq_getElem _ _ h).symm

theorem l108_mem_slice {W : List ℕ} {off len : ℕ} (h : off + len ≤ W.length) {i : ℕ}
    (hi : i < len) : W.getD (off + i) 0 ∈ (W.drop off).take len := by
  rw [List.getD_eq_getElem _ _ (by wr_omega)]
  exact List.mem_iff_getElem.mpr ⟨i, by simp; wr_omega, by simp⟩

/-- `l108RimSeg` meets `l108RimSegSpec` in time `30 len + 100`, where `len` is the length of the
boundary cycle. -/
theorem l108RimSeg_meets {w : ℕ} {p : Program} {f segP : ℕ}
    (hp : p.procs[f]? = some (l108RimSeg segP))
    (hseg : Meets w p segP ((l108MarkSegSpec w).withCost fun x _ => 30 * x.2.2.1 + 20)) :
    Meets w p f ((l108RimSegSpec w).withCost fun x _ => 30 * (l108RimW x.1 x.2.1 x.2.2.1).length +
      100) := by
  sep_enter ⟨DW, o, x, M, a⟩ with hw hok hdw hmk ha hin
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hok
  have hlen : (l108RimW DW o x).length = l108RimEnd DW o x - l108RimOff DW o x := by
    unfold l108RimW; simp; wr_omega
  sep_step
  obtain rfl : so = DW.getD (12 + o) 0 := hso.trans (l108_getElem_getD _ (by wr_omega))
  sep_step
  obtain rfl : p1 = DW.getD (DW.getD (12 + o) 0 + 2) 0 := 
    hp1.trans (l108_getElem_getD _ (by wr_omega))
  sep_step
  obtain rfl : nc = DW.getD (DW.getD (12 + o) 0 + DW.getD (DW.getD (12 + o) 0 + 2) 0 + 2) 0 := 
    hnc.trans (l108_getElem_getD _ (by wr_omega))
  sep_step
  obtain rfl : st = DW.getD (DW.getD (12 + o) 0 + 3 + 2 * DW.getD (DW.getD (12 + o) 0 +
      DW.getD (DW.getD (12 + o) 0 + 2) 0 + 2) 0 + x) 0 := 
    hst.trans (l108_getElem_getD _ (by wr_omega))
  sep_step
  obtain rfl : en = DW.getD (DW.getD (12 + o) 0 + 4 + 2 * DW.getD (DW.getD (12 + o) 0 +
      DW.getD (DW.getD (12 + o) 0 + 2) 0 + 2) 0 + x) 0 := 
    hen.trans (l108_getElem_getD _ (by wr_omega))
  sep_step from (DW, l108RimOff DW o x, l108RimEnd DW o x - l108RimOff DW o x, M, a)
  all_goals try first
    | (unfold l108RimOff at *; unfold l108RimEnd at *; wr_omega)
    | exact fun i hi => hin _ (l108_mem_slice (by wr_omega) hi)
  sep_run

/-- Put the word `a` at the labels of the vertices of the boundary cycle of opening `o` in the mask
at `mk`. -/
wram_def l108RimLab (labP : ℕ) (dw, o, x, lab, mk, a) {
  so := mem[dw + 12 + o]
  p1 := mem[dw + so + 2]
  nc := mem[dw + so + p1 + 2]
  st := mem[dw + so + 3 + 2 * nc + x]
  en := mem[dw + so + 4 + 2 * nc + x]
  z := labP(dw, so + st, (so + en) - (so + st), lab, mk, a)
  return 0
}

/-- `l108RimLab` puts `a` at the labels of the boundary cycle of opening `o`. -/
def l108RimLabSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (DW, o, x, Lab, M, a) args => ⨆ (dw : ℕ) (lab : ℕ) (mk : ℕ),
    ⌜args = [dw, o, x, lab, mk, a] ∧ 1 < 2 ^ w ∧ L108RimOk DW o x ∧ dw + DW.length < 2 ^ w ∧
      lab + Lab.length < 2 ^ w ∧ mk + M.length < 2 ^ w ∧ a < 2 ^ w ∧
      ∀ v ∈ l108RimW DW o x, v < Lab.length ∧ Lab.getD v 0 < M.length⌝ *
    Assn.list dw DW * Assn.list lab Lab * Assn.list mk M
  post := fun (DW, o, x, Lab, M, a) args r => ⨆ (dw : ℕ) (lab : ℕ) (mk : ℕ),
    ⌜args = [dw, o, x, lab, mk, a] ∧ r = 0⌝ *
    Assn.list dw DW * Assn.list lab Lab *
    Assn.list mk (l108Put M ((l108RimW DW o x).map (Lab.getD · 0)) a)

/-- `l108RimLab` meets `l108RimLabSpec` in time `30 len + 100`, where `len` is the length of the
boundary cycle. -/
theorem l108RimLab_meets {w : ℕ} {p : Program} {f labP : ℕ}
    (hp : p.procs[f]? = some (l108RimLab labP))
    (hlab : Meets w p labP ((l108MarkLabSpec w).withCost fun x _ => 30 * x.2.2.1 + 20)) :
    Meets w p f ((l108RimLabSpec w).withCost fun x _ => 30 * (l108RimW x.1 x.2.1 x.2.2.1).length +
      100) := by
  sep_enter ⟨DW, o, x, Lab, M, a⟩ with hw hok hdw hlb hmk ha hin
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hok
  have hlen : (l108RimW DW o x).length = l108RimEnd DW o x - l108RimOff DW o x := by
    unfold l108RimW; simp; wr_omega
  sep_step
  obtain rfl : so = DW.getD (12 + o) 0 := hso.trans (l108_getElem_getD _ (by wr_omega))
  sep_step
  obtain rfl : p1 = DW.getD (DW.getD (12 + o) 0 + 2) 0 := 
    hp1.trans (l108_getElem_getD _ (by wr_omega))
  sep_step
  obtain rfl : nc = DW.getD (DW.getD (12 + o) 0 + DW.getD (DW.getD (12 + o) 0 + 2) 0 + 2) 0 := 
    hnc.trans (l108_getElem_getD _ (by wr_omega))
  sep_step
  obtain rfl : st = DW.getD (DW.getD (12 + o) 0 + 3 + 2 * DW.getD (DW.getD (12 + o) 0 +
      DW.getD (DW.getD (12 + o) 0 + 2) 0 + 2) 0 + x) 0 := 
    hst.trans (l108_getElem_getD _ (by wr_omega))
  sep_step
  obtain rfl : en = DW.getD (DW.getD (12 + o) 0 + 4 + 2 * DW.getD (DW.getD (12 + o) 0 +
      DW.getD (DW.getD (12 + o) 0 + 2) 0 + 2) 0 + x) 0 := 
    hen.trans (l108_getElem_getD _ (by wr_omega))
  sep_step from (DW, l108RimOff DW o x, l108RimEnd DW o x - l108RimOff DW o x, Lab, M, a)
  all_goals try first
    | (unfold l108RimOff at *; unfold l108RimEnd at *; wr_omega)
    | exact fun i hi => hin _ (l108_mem_slice (by wr_omega) hi)
  sep_run

namespace Lemma107PlanarInput

variable {D : ℕ → ℕ} {J : Lemma107PlanarInput} (d : J.Drawing D)

theorem d_parts_getD_sph (o : Fin BandKind.planar.openings) :
    d.parts.getD (11 + o.1) [] = (d.sph o).words := by
  have ho := o.2
  simp only [BandKind.openings] at ho
  unfold BandSphereData.parts
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [show 11 + o.1 = o.1 + 7 + 1 + 1 + 1 + 1 by wr_omega]
  simp only [List.getD_cons_succ]
  rw [List.getD_append_right _ _ _ _ (by simp [BandKind.openings]),
    List.getD_append_right _ _ _ _ (by simp [BandKind.openings]),
    List.getD_append_right _ _ _ _ (by simp [BandKind.openings]),
    List.getD_append_right _ _ _ _ (by simp [BandKind.openings, BandKind.families]),
    List.getD_append _ _ _ _ (by simp [BandKind.openings, BandKind.families]; wr_omega),
    List.getD_eq_getElem _ _ (by simp [BandKind.openings, BandKind.families]; wr_omega)]
  simp only [List.getElem_ofFn, List.length_ofFn, BandKind.openings, BandKind.families]
  congr 1

end Lemma107PlanarInput

namespace BandSphere

variable {G : Graph} {n : ℕ} (B : BandSphere G n)

theorem parts_getD_one : B.parts.getD 1 [] = [B.fOpen.1, B.fOut.1, B.cells.length] := by
  simp [parts]

theorem parts_length : B.parts.length = 3 + 2 * B.cells.length + 3 * (3 * n + 2) := by
  simp [parts]
  wr_omega

/-- Part `3 + 2c + i` of a sphere is the vertex list of its cycle of level `i`. -/
theorem parts_getD_Dverts (i : Fin (3 * n + 2)) :
    B.parts.getD (3 + 2 * B.cells.length + i.1) [] = (B.D i).verts := by
  have hi := i.2
  unfold parts
  rw [List.getD_append _ _ _ _ (by simp; wr_omega), List.getD_append _ _ _ _ (by simp; wr_omega),
    List.getD_append_right _ _ _ _ (by simp; wr_omega), List.getD_eq_getElem _ _ (by simp; wr_omega)]
  simp only [List.getElem_ofFn, List.length_append, List.length_cons, List.length_nil,
    List.length_ofFn]
  congr 2
  ext
  simp only
  wr_omega

end BandSphere

namespace Lemma107PlanarInput

variable {D : ℕ → ℕ} {J : Lemma107PlanarInput} (d : J.Drawing D)

/-- **The boundary cycle in the words of the drawing**: the slice read by `l108RimSeg` and
`l108RimLab` for opening `o` and `x = i + 1` is the vertex list of the cycle of level `i` of the
sphere of `o`, and the reads stay inside the words. -/
theorem rimW_eq (o : Fin BandKind.planar.openings) (i : Fin (3 * J.n + 2)) :
    l108RimW d.words o.1 (i.1 + 1) = ((d.sph o).D i).verts ∧ L108RimOk d.words o.1 (i.1 + 1) := by
  have ho := o.2
  have hi := i.2
  simp only [BandKind.openings] at ho
  have hpl := parts_length d
  have hsph := d_parts_getD_sph d o
  have hW : (d.sph o).words = encParts (d.sph o).parts := rfl
  have hdW : d.words = encParts d.parts := rfl
  have hBl := encParts_length (d.sph o).parts
  have hBpl := (d.sph o).parts_length
  have hle := partStart_add_le d.parts (i := 11 + o.1) (by wr_omega)
  rw [hsph, hW] at hle
  have hdl := encParts_length d.parts
  have e1 : d.words.getD (12 + o.1) 0 = partStart d.parts (11 + o.1) := by
    rw [hdW, show 12 + o.1 = 11 + o.1 + 1 by wr_omega]
    exact encParts_getD_start d.parts (by wr_omega)
  have rd : ∀ j < (encParts (d.sph o).parts).length,
      d.words.getD (partStart d.parts (11 + o.1) + j) 0 = (encParts (d.sph o).parts).getD j 0 :=
    fun j hj => by
      have h := encParts_getD_part d.parts (i := 11 + o.1) (j := j) (by wr_omega)
        (by rw [hsph, hW]; exact hj)
      rw [hsph, hW] at h
      rw [hdW]
      exact h
  have hp1 := partStart_add_le (d.sph o).parts (i := 1) (by wr_omega)
  rw [(d.sph o).parts_getD_one] at hp1
  simp only [List.length_cons, List.length_nil] at hp1
  have hq := partStart_add_le (d.sph o).parts (i := 3 + 2 * (d.sph o).cells.length + i.1)
    (by wr_omega)
  rw [(d.sph o).parts_getD_Dverts i] at hq
  have e2 : d.words.getD (partStart d.parts (11 + o.1) + 2) 0 = partStart (d.sph o).parts 1 := by
    rw [rd 2 (by wr_omega)]
    exact encParts_getD_start (d.sph o).parts (i := 1) (by wr_omega)
  have e3 : d.words.getD (partStart d.parts (11 + o.1) + partStart (d.sph o).parts 1 + 2) 0 =
      (d.sph o).cells.length := by
    rw [Nat.add_assoc, rd _ (by wr_omega),
      encParts_getD_part _ (by wr_omega) (by rw [(d.sph o).parts_getD_one]; simp),
      (d.sph o).parts_getD_one]
    rfl
  have e4 : d.words.getD (partStart d.parts (11 + o.1) + 3 + 2 * (d.sph o).cells.length +
      (i.1 + 1)) 0 = partStart (d.sph o).parts (3 + 2 * (d.sph o).cells.length + i.1) := by
    rw [show partStart d.parts (11 + o.1) + 3 + 2 * (d.sph o).cells.length + (i.1 + 1) =
      partStart d.parts (11 + o.1) + ((3 + 2 * (d.sph o).cells.length + i.1) + 1) by wr_omega,
      rd _ (by wr_omega)]
    exact encParts_getD_start (d.sph o).parts (by wr_omega)
  have e5 : d.words.getD (partStart d.parts (11 + o.1) + 4 + 2 * (d.sph o).cells.length +
      (i.1 + 1)) 0 = partStart (d.sph o).parts (3 + 2 * (d.sph o).cells.length + i.1) +
        ((d.sph o).D i).verts.length := by
    rw [show partStart d.parts (11 + o.1) + 4 + 2 * (d.sph o).cells.length + (i.1 + 1) =
      partStart d.parts (11 + o.1) + ((3 + 2 * (d.sph o).cells.length + i.1 + 1) + 1) by wr_omega,
      rd _ (by wr_omega), encParts_getD_start (d.sph o).parts (by wr_omega),
      partStart_succ _ (by wr_omega), (d.sph o).parts_getD_Dverts i]
  have hoff : l108RimOff d.words o.1 (i.1 + 1) = partStart d.parts (11 + o.1) +
      partStart (d.sph o).parts (3 + 2 * (d.sph o).cells.length + i.1) := by
    unfold l108RimOff
    rw [e1, e2, e3, e4]
  have hend : l108RimEnd d.words o.1 (i.1 + 1) = partStart d.parts (11 + o.1) +
      partStart (d.sph o).parts (3 + 2 * (d.sph o).cells.length + i.1) +
        ((d.sph o).D i).verts.length := by
    unfold l108RimEnd
    rw [e1, e2, e3, e5]
    wr_omega
  refine ⟨?_, ?_⟩
  · unfold l108RimW
    rw [hoff, hend, Nat.add_sub_cancel_left, hdW,
      l108_encParts_drop_take _ (by wr_omega) (by rw [hsph, hW]; wr_omega), hsph, hW]
    have h := encParts_drop_take (d.sph o).parts (i := 3 + 2 * (d.sph o).cells.length + i.1)
      (by wr_omega)
    rw [(d.sph o).parts_getD_Dverts i] at h
    exact h
  · have hdl' : d.words.length = (encParts d.parts).length := by rw [hdW]
    refine ⟨by wr_omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e1]; wr_omega
    · rw [e1, e2]; wr_omega
    · rw [e1, e2, e3]; wr_omega
    · rw [hoff, hend]; wr_omega
    · rw [hend]; wr_omega

/-- The vertices of the boundary cycles are vertices of the graph. -/
theorem rimW_lt {hs : 0 < J.s} (hP : J.T.IsRays J.hR J.arcChoice J.hN hs J.P)
    (o : Fin BandKind.planar.openings) (i : Fin (3 * J.n + 2)) {v : ℕ}
    (hv : v ∈ ((d.sph o).D i).verts) : v < J.S.graph.n :=
  ((d.toPicture hP).inside_sub o i).1.1 v (((d.toPicture hP).Dcyc_in_inside o i).1 v hv)

end Lemma107PlanarInput

end

end MinorDecomp
