module

public import MinorDecomp.Nest.Lemma108CrossW
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 10.8 from Lemma 10.7

This file puts the proof of Lemma 10.8 (`lem:disk-split`) together.

1. Draw the rectangle with Lemma 10.7 for the planar kind (`exists_drawn`).
2. Separate the two boundary cycles `D_x` by fewer than `k = 2B - 1` vertices (`exists_Sep`).
3. For each side, either the cross in the opposite gap is a witness, or a specified additional path
   from the opposite gap gives an arm, and the cut of the fan at its first hit gives a fan witness
   (`exists_sideCut`).
4. The cuts of both sides give an assignment at level `2x`, and Lemma 10.7 gives its two children
   (`Cuts.children`). They form the output, with the witness of each side (`exists_out`).

The result is `lemma108 : Lemma107KindHyp .planar → Lemma108Statement`. Its constant is
`lemma108M D p B = 512 (max (D p) p + k² + B)`, where `D` is the constant of Lemma 10.7.
-/

namespace MinorDecomp

@[expose] public section

namespace SplitInput

variable {p B x M : ℕ} {I : SplitInput p B x M} {D : ℕ → ℕ}

namespace Drawn

variable {dr : I.Drawn D}

/-- **The cut of side `c` and its witness.** The set `A` is empty when the cross in the opposite
gap is the witness. The witness holds for every child whose side gives `A` no side and gives the
other vertices of side `c` their side before the fans. -/
structure SideCut (sp : dr.Sep) (c : Fin 2) where
  A : Finset ℕ
  S : Finset ℕ
  S_sub : S ⊆ A
  S_card : S.card ≤ 2 * B - 1
  A_HV : ∀ a ∈ A, a ∈ HV sp (toOp c)
  A_off_rim : ∀ a ∈ A, ∀ o', a ∉ (dr.pic.Dcyc o' I.lv2).verts
  closed : ∀ u ∈ A, u ∉ S → ∀ v ∈ HV sp (toOp c), (dr.GH (toOp c)).adj.Adj u v → v ∈ A
  witness : ∀ {Z₂ : Finset ℕ} {side : ℕ → Option (Fin BandKind.planar.openings)}
    (bc : BandChildren dr.pic (2 * x) x (by wr_omega) I.x_pos Z₂ side),
    (∀ w, side w = some (toOp c) → w ∉ A ∧ preSide sp w = some (toOp c)) →
    Lemma108Witness B x I.cyl I.π dr.famF c (rMap (I := I) (toOp c)) (bMap (I := I) (toOp c))
      (contC bc c) (contC bc 0 ∪ contC bc 1)

/-- **Each side has a cut and a witness**. -/
theorem exists_sideCut (sp : dr.Sep) (hx : 2 * B + 2 ≤ x) (c : Fin 2) :
    Nonempty (SideCut sp c) := by
  rcases side_cases sp c with h | had
  · exact ⟨⟨∅, ∅, Finset.Subset.refl _, by simp, by simp, by simp, by simp,
      fun bc hside => h bc fun w hw => (hside w hw).2⟩⟩
  · obtain ⟨ad⟩ := had
    obtain ⟨fc⟩ := exists_fanCut sp ad.hz hx
    exact ⟨⟨fc.A, fc.S, fc.S_sub, le_of_eq fc.S_card, fc.A_HV, fc.A_off_rim, fc.closed,
      fun bc hside => fan_clause bc ad fc hside⟩⟩

/-- The cuts of both sides. -/
def cutsOf {sp : dr.Sep} (sc : (c : Fin 2) → SideCut sp c) : Cuts sp where
  A o := (sc (ofOp o)).A
  S o := (sc (ofOp o)).S
  S_sub o := (sc (ofOp o)).S_sub
  S_card o := (sc (ofOp o)).S_card
  A_HV o := (sc (ofOp o)).A_HV
  A_off_rim o := (sc (ofOp o)).A_off_rim
  closed o := (sc (ofOp o)).closed

/-- The side of the cuts gives `A` no side, and gives the other vertices their side before the
fans. -/
theorem cutsOf_side {sp : dr.Sep} (sc : (c : Fin 2) → SideCut sp c) (c : Fin 2) (w : ℕ)
    (h : (cutsOf sc).side w = some (toOp c)) : w ∉ (sc c).A ∧ preSide sp w = some (toOp c) := by
  have hA : ∀ o, w ∉ (cutsOf sc).A o := by
    intro o ho
    rw [(cutsOf sc).side_of_A ho] at h
    cases h
  refine ⟨hA (toOp c), ?_⟩
  rw [← (cutsOf sc).side_of_not_A hA]
  exact h

/-- **The output of Lemma 10.8 for a drawn rectangle**. -/
theorem exists_out (dr : I.Drawn D) (hM : M = lemma108M D p B) (ht : 2 ≤ M * x) (hx : 1 ≤ x) :
    Nonempty (Lemma108Out B x I.cyl ht hx I.π M) := by
  have hBx : 2 * B + 2 ≤ x := by
    have h1 := I.hxM
    have h2 := I.hB
    rw [hM] at h1
    unfold lemma108M at h1
    wr_omega
  obtain ⟨sp⟩ := dr.exists_Sep hBx
  have sc : (c : Fin 2) → SideCut sp c := fun c => Classical.choice (exists_sideCut sp hBx c)
  obtain ⟨bc⟩ := (cutsOf sc).children
  refine ⟨mkOut bc hM ht hx (cutsOf sc).card_Z₂ ?_
    fun c => (sc c).witness bc (cutsOf_side sc c)⟩
  intro z hz
  rcases (cutsOf sc).mem_Z₂.mp hz with h | ⟨o, h⟩
  · exact regionV_x_sub_2x (sep_mem sp h).1
  · exact ((cutsOf sc).A_HV o z ((cutsOf sc).S_sub o h)).1

end Drawn

end SplitInput

/-- **Lemma 10.8 from Lemma 10.7**. The planar kind of Lemma 10.7 draws the
rectangle and gives the children. The constant is `lemma108M D p B`, computable when `D` is. -/
def lemma108 (h107 : Lemma107KindHyp .planar) : Lemma108Statement where
  m := lemma108M h107.D
  hm_comp := lemma108M_computable h107.D_comp
  hm_div32 p B _ _ := lemma108M_div32 h107.D p B
  hm_ge _ _ hp _ := lemma108M_ge h107.D hp
  split := by
    intro p B x hp hB hxe hxg S hS hKp cyl hnoB Q π u hQ hcrook hlen hπ0 hpairs hcot
    have hM128 : 128 ≤ lemma108M h107.D p B :=
      le_trans (le_max_left _ _) (lemma108M_ge h107.D hp)
    let I : SplitInput p B x (lemma108M h107.D p B) :=
      ⟨hp, hB, hxe, hM128, lemma108M_div32 h107.D p B, hxg, S, hS, hKp, cyl, hnoB, Q, π, hQ,
        hcrook, hlen, hπ0, hpairs, hcot⟩
    obtain ⟨dr⟩ := I.exists_drawn h107 rfl
    exact dr.exists_out rfl _ _

end

end MinorDecomp
