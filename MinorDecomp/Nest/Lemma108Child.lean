module

public import MinorDecomp.Nest.Lemma108Disk
import MinorDecomp.Wram.FastArithHook

/-!
# The child cylinders

Lemma 10.8 returns, on each side, the `x` cycles `D_{2x+1}, …, D_{3x}` and `x/2`
legs of each colour from the gap of the side. Lemma 10.7 gives the child society of each opening
with its cylindrical rendition, these `x` cycles, and one child radial path for each chosen gap
radial path. This file takes the child radial paths of the first `x/2` red legs and the first `x/2`
blue legs of the gap as the red and blue radial paths of the child cylinder.

The red and blue ends of the child must appear in this order around the child society. The child
radial paths appear in gap order. In gap `0` the red legs come before the blue legs. In gap `1` the
blue legs come first, and a rotation puts the red legs first.
-/

namespace MinorDecomp

@[expose] public section

/-- A list read along a strictly increasing map is a sublist. -/
theorem List.ofFn_comp_sublist {α : Type*} {a n : ℕ} (h : Fin n → α) (g : Fin a → Fin n)
    (hg : StrictMono g) : (List.ofFn fun i => h (g i)).Sublist (List.ofFn h) := by
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  have e1 : (List.ofFn fun i => h (g i)).length = a := List.length_ofFn
  have e2 : (List.ofFn h).length = n := List.length_ofFn
  refine ⟨OrderEmbedding.ofStrictMono (fun ix => Fin.cast e2.symm (g (Fin.cast e1 ix)))
    (fun i j hij => hg hij), fun ix => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_ofFn]
  rfl

namespace SplitInput

variable {p B x M : ℕ} {I : SplitInput p B x M} {D : ℕ → ℕ}

namespace Drawn

variable {dr : I.Drawn D}

theorem redK_val (o : Fin BandKind.planar.openings) (i : Fin x) :
    (dr.pc.gap o (dr.redK o i)).1 = (I.rotIdx dr.pc.shift (I.redRay (I.redLeg o.1 i))).1 := by
  rw [redK_spec]

theorem blueK_val (o : Fin BandKind.planar.openings) (j : Fin x) :
    (dr.pc.gap o (dr.blueK o j)).1 = (I.rotIdx dr.pc.shift (I.blueRay (I.blueLeg o.1 j))).1 := by
  rw [blueK_spec]

theorem gap_lt_iff {o : Fin BandKind.planar.openings} {k k' : Fin (dr.pc.nG o)} :
    k < k' ↔ (dr.pc.gap o k).1 < (dr.pc.gap o k').1 :=
  (dr.pc.gap_strictMono o).lt_iff_lt.symm

/-- The red legs of a gap are in order. -/
theorem redK_strictMono (o : Fin BandKind.planar.openings) : StrictMono (dr.redK o) := by
  intro i i' h
  have hi : i.1 < i'.1 := h
  rw [gap_lt_iff, redK_val, redK_val]
  rcases op_cases o with rfl | rfl
  · rw [show (opL : Fin BandKind.planar.openings).1 = 0 from rfl, dr.pc.redLeg_rot_val0,
      dr.pc.redLeg_rot_val0]
    have := I.u_ge; have := I.half_eq; have := dr.pc.sel0_lt; have := i'.2
    unfold PlanarChoice.shift
    wr_omega
  · rw [show (opR : Fin BandKind.planar.openings).1 = 1 from rfl, dr.pc.redLeg_rot_val1,
      dr.pc.redLeg_rot_val1]
    have := dr.pc.shift_le
    wr_omega

/-- The blue legs of a gap are in order. -/
theorem blueK_strictMono (o : Fin BandKind.planar.openings) : StrictMono (dr.blueK o) := by
  intro j j' h
  have hj : j.1 < j'.1 := h
  rw [gap_lt_iff, blueK_val, blueK_val]
  rcases op_cases o with rfl | rfl
  · rw [show (opL : Fin BandKind.planar.openings).1 = 0 from rfl, dr.pc.blueLeg_rot_val0,
      dr.pc.blueLeg_rot_val0]
    have := I.u_ge; have := I.half_eq; have := dr.pc.sel0_lt
    unfold PlanarChoice.shift
    wr_omega
  · rw [show (opR : Fin BandKind.planar.openings).1 = 1 from rfl, dr.pc.blueLeg_rot_val1,
      dr.pc.blueLeg_rot_val1]
    have := I.u_ge; have := I.half_eq; have := dr.pc.sel0_lt
    unfold PlanarChoice.shift
    wr_omega

/-- In gap `0` the red legs come before the blue legs. -/
theorem redK_lt_blueK_L (i j : Fin x) : dr.redK opL i < dr.blueK opL j := by
  rw [gap_lt_iff, redK_val, blueK_val]
  have h0 : (opL : Fin BandKind.planar.openings).1 = 0 := rfl
  rw [h0, dr.pc.redLeg_rot_val0, dr.pc.blueLeg_rot_val0]
  have := I.u_ge; have := I.half_eq; have := dr.pc.sel0_lt; have := i.2
  unfold PlanarChoice.shift
  wr_omega

/-- In gap `1` the blue legs come before the red legs. -/
theorem blueK_lt_redK_R (i j : Fin x) : dr.blueK opR j < dr.redK opR i := by
  rw [gap_lt_iff, redK_val, blueK_val]
  have h1 : (opR : Fin BandKind.planar.openings).1 = 1 := rfl
  rw [h1, dr.pc.redLeg_rot_val1, dr.pc.blueLeg_rot_val1]
  have := I.u_ge; have := I.half_eq; have := dr.pc.sel0_lt; have := j.2
  have := dr.pc.shift_le
  unfold PlanarChoice.shift at *
  wr_omega

theorem half_lt (i : Fin (x / 2)) : i.1 < x := by have := i.2; wr_omega

variable (dr) in
/-- The gap index of the child red radial path `i`: the red leg `i`. -/
noncomputable def cRed (o : Fin BandKind.planar.openings) (i : Fin (x / 2)) : Fin (dr.pc.nG o) :=
  dr.redK o ⟨i.1, half_lt i⟩

variable (dr) in
/-- The gap index of the child blue radial path `j`: the blue leg `j`. -/
noncomputable def cBlue (o : Fin BandKind.planar.openings) (j : Fin (x / 2)) :
    Fin (dr.pc.nG o) :=
  dr.blueK o ⟨j.1, half_lt j⟩

theorem cRed_strictMono (o : Fin BandKind.planar.openings) : StrictMono (dr.cRed o) :=
  fun _ _ h => redK_strictMono o (show _ < _ from h)

theorem cBlue_strictMono (o : Fin BandKind.planar.openings) : StrictMono (dr.cBlue o) :=
  fun _ _ h => blueK_strictMono o (show _ < _ from h)

theorem cRed_ne_cBlue (o : Fin BandKind.planar.openings) (i j : Fin (x / 2)) :
    dr.cRed o i ≠ dr.cBlue o j := by
  rcases op_cases o with rfl | rfl
  · exact ne_of_lt (redK_lt_blueK_L _ _)
  · exact ne_of_gt (blueK_lt_redK_R _ _)

/-- The ends of the child radial paths of the red legs and then of the blue legs appear in this
cyclic order wherever the ends of all child radial paths appear in gap order. -/
theorem child_cyclic (o : Fin BandKind.planar.openings) (h : Fin (dr.pc.nG o) → ℕ) {Ω : List ℕ}
    (hΩ : CyclicSublist (List.ofFn h) Ω) :
    CyclicSublist ((List.ofFn fun i => h (dr.cRed o i)) ++ List.ofFn fun j => h (dr.cBlue o j))
      Ω := by
  rcases op_cases o with rfl | rfl
  · let g : Fin (x / 2 + x / 2) → Fin (dr.pc.nG opL) :=
      Fin.addCases (dr.cRed opL) (dr.cBlue opL)
    have hg : StrictMono g := by
      intro a b hab
      induction a using Fin.addCases with
      | left a =>
        induction b using Fin.addCases with
        | left b =>
          simp only [g, Fin.addCases_left]
          exact cRed_strictMono opL (show a < b from hab)
        | right b =>
          simp only [g, Fin.addCases_left, Fin.addCases_right]
          exact redK_lt_blueK_L _ _
      | right a =>
        induction b using Fin.addCases with
        | left b =>
          exfalso
          have h1 : (Fin.natAdd (x / 2) a).1 < (Fin.castAdd (x / 2) b).1 := hab
          simp only [Fin.natAdd, Fin.castAdd, Fin.castLE] at h1
          have := b.2
          wr_omega
        | right b =>
          simp only [g, Fin.addCases_right]
          have h1 : x / 2 + a.1 < x / 2 + b.1 := hab
          exact cBlue_strictMono opL (Fin.lt_def.mpr (by wr_omega))
    have e : (List.ofFn fun i => h (g i)) =
        (List.ofFn fun i => h (dr.cRed opL i)) ++ List.ofFn fun j => h (dr.cBlue opL j) := by
      rw [List.ofFn_add]
      congr 1
      · congr 1; funext i; exact congrArg h (Fin.addCases_left i)
      · congr 1; funext i; exact congrArg h (Fin.addCases_right i)
    rw [← e]
    exact CyclicSublist.trans (CyclicSublist.of_sublist (List.ofFn_comp_sublist h g hg)) hΩ
  · let g : Fin (x / 2 + x / 2) → Fin (dr.pc.nG opR) :=
      Fin.addCases (dr.cBlue opR) (dr.cRed opR)
    have hg : StrictMono g := by
      intro a b hab
      induction a using Fin.addCases with
      | left a =>
        induction b using Fin.addCases with
        | left b =>
          simp only [g, Fin.addCases_left]
          exact cBlue_strictMono opR (show a < b from hab)
        | right b =>
          simp only [g, Fin.addCases_left, Fin.addCases_right]
          exact blueK_lt_redK_R _ _
      | right a =>
        induction b using Fin.addCases with
        | left b =>
          exfalso
          have h1 : (Fin.natAdd (x / 2) a).1 < (Fin.castAdd (x / 2) b).1 := hab
          simp only [Fin.natAdd, Fin.castAdd, Fin.castLE] at h1
          have := b.2
          wr_omega
        | right b =>
          simp only [g, Fin.addCases_right]
          have h1 : x / 2 + a.1 < x / 2 + b.1 := hab
          exact cRed_strictMono opR (Fin.lt_def.mpr (by wr_omega))
    have e : (List.ofFn fun i => h (g i)) =
        (List.ofFn fun j => h (dr.cBlue opR j)) ++ List.ofFn fun i => h (dr.cRed opR i) := by
      rw [List.ofFn_add]
      congr 1
      · congr 1; funext i; exact congrArg h (Fin.addCases_left i)
      · congr 1; funext i; exact congrArg h (Fin.addCases_right i)
    have hBR := CyclicSublist.trans (CyclicSublist.of_sublist (List.ofFn_comp_sublist h g hg)) hΩ
    rw [e] at hBR
    have e2 := List.rotate_append_length_eq (List.ofFn fun j => h (dr.cBlue opR j))
      (List.ofFn fun i => h (dr.cRed opR i))
    rw [← e2]
    exact hBR.rotate _

/-! ## The child cylinder -/

variable (dr) in
/-- **The child cylinder of opening `o`**: the child society of Lemma 10.7 with
its `x` cycles `D_{2x+1}, …, D_{3x}`, and the child radial paths of the first `x/2` red legs and the
first `x/2` blue legs of the gap. -/
noncomputable def childCyl {Z₂ : Finset ℕ} {side : ℕ → Option (Fin BandKind.planar.openings)}
    (bc : BandChildren dr.pic (2 * x) x (by wr_omega) I.x_pos Z₂ side)
    (o : Fin BandKind.planar.openings) : BankedCylinder (bc.S' o) x where
  ht_pos := I.x_pos
  ht_even := I.hx_even
  R := bc.R' o
  T := bc.T' o
  hR := bc.hR' o
  hCyl := (bc.child_valid o).2.1
  arcChoice := bc.arcChoice' o
  C := bc.C' o
  hN := bc.hN' o
  red := fun i => bc.P' o (dr.cRed o i)
  blue := fun j => bc.P' o (dr.cBlue o j)
  hred_orth := fun _ => (bc.child_valid o).2.2.1 _
  hblue_orth := fun _ => (bc.child_valid o).2.2.1 _
  hred_disj := fun _ _ h =>
    (bc.child_valid o).2.2.2.1 _ _ (fun e => h ((cRed_strictMono o).injective e))
  hblue_disj := fun _ _ h =>
    (bc.child_valid o).2.2.2.1 _ _ (fun e => h ((cBlue_strictMono o).injective e))
  hred_blue_disj := fun i j => (bc.child_valid o).2.2.2.1 _ _ (cRed_ne_cBlue o i j)
  horder := child_cyclic o (fun k => (bc.P' o k).first) (bc.child_valid o).2.2.2.2

/-- The parent red radial path of the child red radial path `i`: the red leg `i`. -/
def rMap (o : Fin BandKind.planar.openings) (i : Fin (x / 2)) : Fin (I.t / 2) :=
  I.redLeg o.1 ⟨i.1, half_lt i⟩

/-- The parent blue radial path of the child blue radial path `j`: the blue leg `j`. -/
def bMap (o : Fin BandKind.planar.openings) (j : Fin (x / 2)) : Fin (I.t / 2) :=
  I.blueLeg o.1 ⟨j.1, half_lt j⟩

end Drawn

end SplitInput

end

end MinorDecomp
