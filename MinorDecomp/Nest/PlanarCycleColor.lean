module

public import MinorDecomp.Nest.BandCycleColor
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Planar Band (`AA^R`) Multi-Switch Seam Coloring (Lemma 10.7)

Combines `BandCycleColor.doublePaste_multiRun_color` with the seam geometry of
`planarBandSkeleton_full` (`BandSurface`) to produce a separating 2-coloring for ANY simple mixed
`M₁`/`M₂` cycle `Γ` on `P = paste (paste M₁ B) M₂` whose switch vertices lie in `inX ∪ inY` with an
odd number of switches in `inX`.

Main exports:
1. `sameEdge_end_labels`, `fourBlockPos`, `fourBlockPos_spec`, `fourBlock_elem_cases`: reusable
   4-block face-label indexing helpers (shared with crosscap `AA`).
2. `planarBand_multiPieceColor`: seam-glued separating 2-coloring for `AA^R` (`col f_open₁ = true`,
   `col f_open₂ = false`, `P.SameFaceSide Γ`-invariant).
-/

namespace MinorDecomp

public section

/-- Endpoint labels of two `SameEdge` flags match as an unordered pair. -/
theorem sameEdge_end_labels {B : NodeMap} (hB : B.IsValid) {a b : Fin B.F} {ua wa ub wb : ℕ}
    (hse : B.SameEdge a b) (ha1 : B.lab a = some ua) (ha2 : B.lab (B.t0 a) = some wa)
    (hb1 : B.lab b = some ub) (hb2 : B.lab (B.t0 b) = some wb) :
    (ua = ub ∧ wa = wb) ∨ (ua = wb ∧ wa = ub) := by
  rcases (B.toMap.sameEdge_iff hB.1).mp hse with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨Option.some.inj (ha1.symm.trans hb1), Option.some.inj (ha2.symm.trans hb2)⟩
  · rw [hB.1.t0_t0] at hb2
    exact Or.inr ⟨Option.some.inj (ha1.symm.trans hb2), Option.some.inj (ha2.symm.trans hb1)⟩
  · rw [(hB.2.1 a).2] at hb1; rw [hB.1.t0_t2, (hB.2.1 _).2] at hb2
    exact Or.inl ⟨Option.some.inj (ha1.symm.trans hb1), Option.some.inj (ha2.symm.trans hb2)⟩
  · rw [hB.1.t0_t2, (hB.2.1 _).2] at hb1; rw [hB.1.t0_t0, (hB.2.1 _).2] at hb2
    exact Or.inr ⟨Option.some.inj (ha1.symm.trans hb2), Option.some.inj (ha2.symm.trans hb1)⟩

/-- Position of `v ∈ inX ∪ inY` inside `[c0] ++ inX ++ [c1] ++ mid1 ++ [c2] ++ inY ++ [c3] ++ mid2`. -/
noncomputable def fourBlockPos (inX mid1 inY : List ℕ) (v : ℕ) : ℕ :=
  if h : ∃ i : Fin inX.length, inX[i] = v then
    1 + h.choose.1
  else if h' : ∃ j : Fin inY.length, inY[j] = v then
    1 + inX.length + 1 + mid1.length + 1 + h'.choose.1
  else 0

/-- Exact index and lookup specification of `fourBlockPos`. -/
theorem fourBlockPos_spec {c0 c1 c2 c3 : ℕ} {inX mid1 inY mid2 : List ℕ}
    (hX_nd : inX.Nodup) (hY_nd : inY.Nodup) (hXY_disj : ∀ x ∈ inX, x ∉ inY)
    {v : ℕ} (hv : v ∈ inX ∨ v ∈ inY) :
    let vs := [c0] ++ inX ++ [c1] ++ mid1 ++ [c2] ++ inY ++ [c3] ++ mid2
    let p := fourBlockPos inX mid1 inY v
    ∃ hp : p < vs.length, vs[p]'hp = v ∧
      (∀ i : Fin inX.length, inX[i] = v → p = 1 + i.1) ∧
      (∀ j : Fin inY.length, inY[j] = v → p = 1 + inX.length + 1 + mid1.length + 1 + j.1) := by
  intro vs p
  rcases hv with hX | hY
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hX
    have hex : ∃ i' : Fin inX.length, inX[i'] = inX[i]'hi := ⟨⟨i, hi⟩, rfl⟩
    have hch : hex.choose.1 = i := (List.Nodup.getElem_inj_iff hX_nd).mp hex.choose_spec
    have hp_eq : p = 1 + i := by simp only [p, fourBlockPos, hex, ↓reduceDIte, hch]
    have hp_lt : p < vs.length := by rw [hp_eq]; simp [vs]; omega
    refine ⟨hp_lt, ?_, fun i' hi' => ?_, fun j hj => (hXY_disj _ (List.getElem_mem hi) (hj ▸ List.getElem_mem j.2)).elim⟩
    · simp only [hp_eq, vs]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by simp)]
      simp
    · rw [hp_eq, (List.Nodup.getElem_inj_iff hX_nd).mp hi']
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hY
    have hnotX : ¬ ∃ i' : Fin inX.length, inX[i'] = inY[j]'hj := by
      rintro ⟨i', hi'⟩; exact hXY_disj _ (List.getElem_mem i'.2) (hi' ▸ List.getElem_mem hj)
    have hex : ∃ j' : Fin inY.length, inY[j'] = inY[j]'hj := ⟨⟨j, hj⟩, rfl⟩
    have hch : hex.choose.1 = j := (List.Nodup.getElem_inj_iff hY_nd).mp hex.choose_spec
    have hp_eq : p = 1 + inX.length + 1 + mid1.length + 1 + j := by
      simp only [p, fourBlockPos, hnotX, hex, ↓reduceDIte, hch]
    have hp_lt : p < vs.length := by rw [hp_eq]; simp [vs]; omega
    refine ⟨hp_lt, ?_, fun i hi => (hnotX ⟨i, hi⟩).elim, fun j' hj' => ?_⟩
    · simp only [hp_eq, vs]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by simp; omega)]
      congr 1; simp; omega
    · rw [hp_eq, (List.Nodup.getElem_inj_iff hY_nd).mp hj']

/-- Classifies element `k` of `[c0] ++ inX ++ [c1] ++ mid1 ++ [c2] ++ inY ++ [c3] ++ mid2`
into one of its 8 blocks. -/
theorem fourBlock_elem_cases (c0 c1 c2 c3 : ℕ) (inX mid1 inY mid2 : List ℕ)
    (k : ℕ) (hk : k < ([c0] ++ inX ++ [c1] ++ mid1 ++ [c2] ++ inY ++ [c3] ++ mid2).length) :
    let vs := [c0] ++ inX ++ [c1] ++ mid1 ++ [c2] ++ inY ++ [c3] ++ mid2
    (k = 0 ∧ vs[k]'hk = c0) ∨
    (∃ h1 : 1 ≤ k ∧ k < 1 + inX.length, vs[k]'hk = inX[k - 1]'(by omega)) ∨
    (k = 1 + inX.length ∧ vs[k]'hk = c1) ∨
    (∃ h3 : 1 + inX.length + 1 ≤ k ∧ k < 1 + inX.length + 1 + mid1.length,
      vs[k]'hk = mid1[k - (1 + inX.length + 1)]'(by omega)) ∨
    (k = 1 + inX.length + 1 + mid1.length ∧ vs[k]'hk = c2) ∨
    (∃ h5 : 1 + inX.length + 1 + mid1.length + 1 ≤ k ∧ k < 1 + inX.length + 1 + mid1.length + 1 + inY.length,
      vs[k]'hk = inY[k - (1 + inX.length + 1 + mid1.length + 1)]'(by omega)) ∨
    (k = 1 + inX.length + 1 + mid1.length + 1 + inY.length ∧ vs[k]'hk = c3) ∨
    (∃ h7 : 1 + inX.length + 1 + mid1.length + 1 + inY.length + 1 ≤ k ∧
        k < 1 + inX.length + 1 + mid1.length + 1 + inY.length + 1 + mid2.length,
      vs[k]'hk = mid2[k - (1 + inX.length + 1 + mid1.length + 1 + inY.length + 1)]'(by omega)) := by
  intro vs
  have hvlen : vs.length = 1 + inX.length + 1 + mid1.length + 1 + inY.length + 1 + mid2.length := by simp [vs]; omega
  have hk' : k < vs.length := hk
  by_cases h0 : k < 1
  · left
    obtain rfl : k = 0 := by omega
    exact ⟨rfl, by simp [vs]⟩
  · by_cases h1 : k < 1 + inX.length
    · right; left; refine ⟨⟨by omega, h1⟩, ?_⟩
      dsimp only [vs]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by simp; omega)]
      simp
    · by_cases h2 : k < 1 + inX.length + 1
      · right; right; left; refine ⟨by omega, ?_⟩
        dsimp only [vs]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp [show k - (1 + inX.length) = 0 by omega]
      · by_cases h3 : k < 1 + inX.length + 1 + mid1.length
        · right; right; right; left; refine ⟨⟨by omega, h3⟩, ?_⟩
          dsimp only [vs]
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]
          congr 1; simp; omega
        · by_cases h4 : k < 1 + inX.length + 1 + mid1.length + 1
          · right; right; right; right; left; refine ⟨by omega, ?_⟩
            dsimp only [vs]
            rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
            simp [show k - (1 + inX.length + 1 + mid1.length) = 0 by omega]
          · by_cases h5 : k < 1 + inX.length + 1 + mid1.length + 1 + inY.length
            · right; right; right; right; right; left; refine ⟨⟨by omega, h5⟩, ?_⟩
              dsimp only [vs]
              rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
                  List.getElem_append_right (by simp; omega)]
              congr 1; simp; omega
            · by_cases h6 : k < 1 + inX.length + 1 + mid1.length + 1 + inY.length + 1
              · right; right; right; right; right; right; left; refine ⟨by omega, ?_⟩
                dsimp only [vs]
                rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
                simp [show k - (1 + inX.length + 1 + mid1.length + 1 + inY.length) = 0 by omega]
              · right; right; right; right; right; right; right; refine ⟨⟨by omega, by omega⟩, ?_⟩
                dsimp only [vs]
                rw [List.getElem_append_right (by simp; omega)]
                congr 1; simp; omega

end

section PlanarSeam

/-- Lookup helpers into `all := [c0, c1, c2, c3] ++ inX ++ inG1 ++ inY ++ inG2 ++ inR ++ inL`
for fast `Nodup` index matching without 64-case disjointness splits. -/
private lemma allBlocks_get (c0 c1 c2 c3 : ℕ) (inX inG1 inY inG2 inR inL : List ℕ) :
    let all := [c0, c1, c2, c3] ++ inX ++ inG1 ++ inY ++ inG2 ++ inR ++ inL
    all[0]'(by simp [all]) = c0 ∧
    all[1]'(by simp [all]) = c1 ∧
    all[2]'(by simp [all]) = c2 ∧
    all[3]'(by simp [all]) = c3 ∧
    (∀ i (hi : i < inX.length), all[4 + i]'(by simp [all]; omega) = inX[i]'hi) ∧
    (∀ i (hi : i < inG1.length), all[4 + inX.length + i]'(by simp [all]; omega) = inG1[i]'hi) ∧
    (∀ i (hi : i < inY.length), all[4 + inX.length + inG1.length + i]'(by simp [all]; omega) = inY[i]'hi) ∧
    (∀ i (hi : i < inG2.length), all[4 + inX.length + inG1.length + inY.length + i]'(by simp [all]; omega) = inG2[i]'hi) ∧
    (∀ i (hi : i < inR.length), all[4 + inX.length + inG1.length + inY.length + inG2.length + i]'(by simp [all]; omega) = inR[i]'hi) ∧
    (∀ i (hi : i < inL.length), all[4 + inX.length + inG1.length + inY.length + inG2.length + inR.length + i]'(by simp [all]; omega) = inL[i]'hi) := by
  intro all
  refine ⟨by simp [all], by simp [all], by simp [all], by simp [all], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; dsimp only [all]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
    congr 1; simp
  · intro i hi; dsimp only [all]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simp; omega)]
    congr 1; simp; omega
  · intro i hi; dsimp only [all]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
    congr 1; simp; omega
  · intro i hi; dsimp only [all]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simp; omega)]
    congr 1; simp; omega
  · intro i hi; dsimp only [all]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
    congr 1; simp; omega
  · intro i hi; dsimp only [all]
    rw [List.getElem_append_right (by simp; omega)]
    congr 1; simp; omega

/-- Vertex index matching between `vo` and `vr` via injection into the `Nodup` concatenation `all`. -/
private lemma planar_seam_vert_match {c0 c1 c2 c3 : ℕ} {inX inG1 inY inG2 inR inL : List ℕ}
    (hnd : ([c0, c1, c2, c3] ++ inX ++ inG1 ++ inY ++ inG2 ++ inR ++ inL).Nodup)
    (a b : ℕ)
    (ha : a < ([c0] ++ inX ++ [c1] ++ inG1 ++ [c2] ++ inY ++ [c3] ++ inG2).length)
    (hb : b < ([c0] ++ inX ++ [c1] ++ inR ++ [c2] ++ inY ++ [c3] ++ inL).length)
    (hab : ([c0] ++ inX ++ [c1] ++ inG1 ++ [c2] ++ inY ++ [c3] ++ inG2)[a]'ha =
           ([c0] ++ inX ++ [c1] ++ inR ++ [c2] ++ inY ++ [c3] ++ inL)[b]'hb) :
    (a = 0 ∧ b = 0) ∨
    (1 ≤ a ∧ a < 1 + inX.length ∧ b = a) ∨
    (a = 1 + inX.length ∧ b = 1 + inX.length) ∨
    (a = 1 + inX.length + 1 + inG1.length ∧ b = 1 + inX.length + 1 + inR.length) ∨
    (1 + inX.length + 1 + inG1.length + 1 ≤ a ∧ a < 1 + inX.length + 1 + inG1.length + 1 + inY.length ∧
      1 + inX.length + 1 + inR.length + 1 ≤ b ∧ b < 1 + inX.length + 1 + inR.length + 1 + inY.length ∧
      a - (1 + inX.length + 1 + inG1.length + 1) = b - (1 + inX.length + 1 + inR.length + 1)) ∨
    (a = 1 + inX.length + 1 + inG1.length + 1 + inY.length ∧
      b = 1 + inX.length + 1 + inR.length + 1 + inY.length) := by
  let all := [c0, c1, c2, c3] ++ inX ++ inG1 ++ inY ++ inG2 ++ inR ++ inL
  let vo := [c0] ++ inX ++ [c1] ++ inG1 ++ [c2] ++ inY ++ [c3] ++ inG2
  let vr := [c0] ++ inX ++ [c1] ++ inR ++ [c2] ++ inY ++ [c3] ++ inL
  have hvo_len : vo.length = 1 + inX.length + 1 + inG1.length + 1 + inY.length + 1 + inG2.length := by simp [vo]; omega
  have hvr_len : vr.length = 1 + inX.length + 1 + inR.length + 1 + inY.length + 1 + inL.length := by simp [vr]; omega
  have ha' : a < vo.length := ha
  have hb' : b < vr.length := hb
  obtain ⟨hA0, hA1, hA2, hA3, hAX, hAG1, hAY, hAG2, hAR, hAL⟩ := allBlocks_get c0 c1 c2 c3 inX inG1 inY inG2 inR inL
  have hlo : ∃ ia : ℕ, ∃ hia : ia < all.length, all[ia]'hia = vo[a]'ha ∧
      ((a = 0 ∧ ia = 0) ∨
       (1 ≤ a ∧ a < 1 + inX.length ∧ ia = 4 + (a - 1)) ∨
       (a = 1 + inX.length ∧ ia = 1) ∨
       (1 + inX.length + 1 ≤ a ∧ a < 1 + inX.length + 1 + inG1.length ∧ ia = 4 + inX.length + (a - (1 + inX.length + 1))) ∨
       (a = 1 + inX.length + 1 + inG1.length ∧ ia = 2) ∨
       (1 + inX.length + 1 + inG1.length + 1 ≤ a ∧ a < 1 + inX.length + 1 + inG1.length + 1 + inY.length ∧
          ia = 4 + inX.length + inG1.length + (a - (1 + inX.length + 1 + inG1.length + 1))) ∨
       (a = 1 + inX.length + 1 + inG1.length + 1 + inY.length ∧ ia = 3) ∨
       (1 + inX.length + 1 + inG1.length + 1 + inY.length + 1 ≤ a ∧
          ia = 4 + inX.length + inG1.length + inY.length + (a - (1 + inX.length + 1 + inG1.length + 1 + inY.length + 1)))) := by
    rcases fourBlock_elem_cases c0 c1 c2 c3 inX inG1 inY inG2 a ha with
      ⟨h0, hv⟩ | ⟨⟨h1, h2⟩, hv⟩ | ⟨h0, hv⟩ | ⟨⟨h1, h2⟩, hv⟩ | ⟨h0, hv⟩ | ⟨⟨h1, h2⟩, hv⟩ | ⟨h0, hv⟩ | ⟨⟨h1, h2⟩, hv⟩
    · exact ⟨0, by simp [all], hA0.trans hv.symm, Or.inl ⟨h0, rfl⟩⟩
    · exact ⟨4 + (a - 1), by simp [all]; omega, (hAX _ (by omega)).trans hv.symm, Or.inr (Or.inl ⟨h1, h2, rfl⟩)⟩
    · exact ⟨1, by simp [all], hA1.trans hv.symm, Or.inr (Or.inr (Or.inl ⟨h0, rfl⟩))⟩
    · exact ⟨4 + inX.length + (a - (1 + inX.length + 1)), by simp [all]; omega,
        (hAG1 _ (by omega)).trans hv.symm, Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, rfl⟩)))⟩
    · exact ⟨2, by simp [all], hA2.trans hv.symm, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, rfl⟩))))⟩
    · exact ⟨4 + inX.length + inG1.length + (a - (1 + inX.length + 1 + inG1.length + 1)), by simp [all]; omega,
        (hAY _ (by omega)).trans hv.symm, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, rfl⟩)))))⟩
    · exact ⟨3, by simp [all], hA3.trans hv.symm, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, rfl⟩))))))⟩
    · exact ⟨4 + inX.length + inG1.length + inY.length + (a - (1 + inX.length + 1 + inG1.length + 1 + inY.length + 1)),
        by simp [all]; omega, (hAG2 _ (by omega)).trans hv.symm,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, rfl⟩))))))⟩
  have hlr : ∃ ib : ℕ, ∃ hib : ib < all.length, all[ib]'hib = vr[b]'hb ∧
      ((b = 0 ∧ ib = 0) ∨
       (1 ≤ b ∧ b < 1 + inX.length ∧ ib = 4 + (b - 1)) ∨
       (b = 1 + inX.length ∧ ib = 1) ∨
       (1 + inX.length + 1 ≤ b ∧ b < 1 + inX.length + 1 + inR.length ∧
          ib = 4 + inX.length + inG1.length + inY.length + inG2.length + (b - (1 + inX.length + 1))) ∨
       (b = 1 + inX.length + 1 + inR.length ∧ ib = 2) ∨
       (1 + inX.length + 1 + inR.length + 1 ≤ b ∧ b < 1 + inX.length + 1 + inR.length + 1 + inY.length ∧
          ib = 4 + inX.length + inG1.length + (b - (1 + inX.length + 1 + inR.length + 1))) ∨
       (b = 1 + inX.length + 1 + inR.length + 1 + inY.length ∧ ib = 3) ∨
       (1 + inX.length + 1 + inR.length + 1 + inY.length + 1 ≤ b ∧
          ib = 4 + inX.length + inG1.length + inY.length + inG2.length + inR.length +
            (b - (1 + inX.length + 1 + inR.length + 1 + inY.length + 1)))) := by
    rcases fourBlock_elem_cases c0 c1 c2 c3 inX inR inY inL b hb with
      ⟨h0, hv⟩ | ⟨⟨h1, h2⟩, hv⟩ | ⟨h0, hv⟩ | ⟨⟨h1, h2⟩, hv⟩ | ⟨h0, hv⟩ | ⟨⟨h1, h2⟩, hv⟩ | ⟨h0, hv⟩ | ⟨⟨h1, h2⟩, hv⟩
    · exact ⟨0, by simp [all], hA0.trans hv.symm, Or.inl ⟨h0, rfl⟩⟩
    · exact ⟨4 + (b - 1), by simp [all]; omega, (hAX _ (by omega)).trans hv.symm, Or.inr (Or.inl ⟨h1, h2, rfl⟩)⟩
    · exact ⟨1, by simp [all], hA1.trans hv.symm, Or.inr (Or.inr (Or.inl ⟨h0, rfl⟩))⟩
    · exact ⟨4 + inX.length + inG1.length + inY.length + inG2.length + (b - (1 + inX.length + 1)), by simp [all]; omega,
        (hAR _ (by omega)).trans hv.symm, Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, rfl⟩)))⟩
    · exact ⟨2, by simp [all], hA2.trans hv.symm, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, rfl⟩))))⟩
    · exact ⟨4 + inX.length + inG1.length + (b - (1 + inX.length + 1 + inR.length + 1)), by simp [all]; omega,
        (hAY _ (by omega)).trans hv.symm, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, rfl⟩)))))⟩
    · exact ⟨3, by simp [all], hA3.trans hv.symm, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, rfl⟩))))))⟩
    · exact ⟨4 + inX.length + inG1.length + inY.length + inG2.length + inR.length +
          (b - (1 + inX.length + 1 + inR.length + 1 + inY.length + 1)),
        by simp [all]; omega, (hAL _ (by omega)).trans hv.symm,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, rfl⟩))))))⟩
  obtain ⟨ia, hia, ha_eq, hca⟩ := hlo
  obtain ⟨ib, hib, hb_eq, hcb⟩ := hlr
  have hi_eq : ia = ib := (List.Nodup.getElem_inj_iff hnd).mp (ha_eq.trans (hab.trans hb_eq.symm))
  rcases hca with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
  rcases hcb with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
  first
    | exact Or.inl ⟨by omega, by omega⟩
    | exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, by omega⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
    | omega

/-- Pure integer forward-orientation seam edge classification. -/
private lemma planar_seam_edge_fwd {nX nG1 nY nG2 nR nL k k' kn kn' : ℕ}
    (_hk : k < 1 + nX + 1 + nG1 + 1 + nY + 1 + nG2)
    (_hk' : k' < 1 + nX + 1 + nR + 1 + nY + 1 + nL)
    (_hkn : (k + 1 < 1 + nX + 1 + nG1 + 1 + nY + 1 + nG2 ∧ kn = k + 1) ∨
           (k + 1 = 1 + nX + 1 + nG1 + 1 + nY + 1 + nG2 ∧ kn = 0))
    (_hkn' : (k' + 1 < 1 + nX + 1 + nR + 1 + nY + 1 + nL ∧ kn' = k' + 1) ∨
            (k' + 1 = 1 + nX + 1 + nR + 1 + nY + 1 + nL ∧ kn' = 0))
    (hm1 : (k = 0 ∧ k' = 0) ∨ (1 ≤ k ∧ k < 1 + nX ∧ k' = k) ∨
      (k = 1 + nX ∧ k' = 1 + nX) ∨ (k = 1 + nX + 1 + nG1 ∧ k' = 1 + nX + 1 + nR) ∨
      (1 + nX + 1 + nG1 + 1 ≤ k ∧ k < 1 + nX + 1 + nG1 + 1 + nY ∧
        1 + nX + 1 + nR + 1 ≤ k' ∧ k' < 1 + nX + 1 + nR + 1 + nY ∧
        k - (1 + nX + 1 + nG1 + 1) = k' - (1 + nX + 1 + nR + 1)) ∨
      (k = 1 + nX + 1 + nG1 + 1 + nY ∧ k' = 1 + nX + 1 + nR + 1 + nY))
    (_hm2 : (kn = 0 ∧ kn' = 0) ∨ (1 ≤ kn ∧ kn < 1 + nX ∧ kn' = kn) ∨
      (kn = 1 + nX ∧ kn' = 1 + nX) ∨ (kn = 1 + nX + 1 + nG1 ∧ kn' = 1 + nX + 1 + nR) ∨
      (1 + nX + 1 + nG1 + 1 ≤ kn ∧ kn < 1 + nX + 1 + nG1 + 1 + nY ∧
        1 + nX + 1 + nR + 1 ≤ kn' ∧ kn' < 1 + nX + 1 + nR + 1 + nY ∧
        kn - (1 + nX + 1 + nG1 + 1) = kn' - (1 + nX + 1 + nR + 1)) ∨
      (kn = 1 + nX + 1 + nG1 + 1 + nY ∧ kn' = 1 + nX + 1 + nR + 1 + nY)) :
    (k < 1 + nX ∧ k' = k) ∨
    (1 + nX ≤ k ∧ k < 1 + nX + 1 + nG1 ∧ 1 + nX ≤ k' ∧ k' < 1 + nX + 1 + nR) ∨
    (1 + nX + 1 + nG1 ≤ k ∧ k < 1 + nX + 1 + nG1 + 1 + nY ∧
      1 + nX + 1 + nR ≤ k' ∧ k' < 1 + nX + 1 + nR + 1 + nY ∧
      k - (1 + nX + 1 + nG1) = k' - (1 + nX + 1 + nR)) ∨
    (1 + nX + 1 + nG1 + 1 + nY ≤ k ∧ 1 + nX + 1 + nR + 1 + nY ≤ k') := by
  rcases hm1 with ⟨rfl, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨by omega, rfl⟩
  · exact Or.inl ⟨h2, rfl⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))

/-- Pure integer reverse-orientation seam edge classification. -/
private lemma planar_seam_edge_rev {nX nG1 nY nG2 nR nL k k' kn kn' : ℕ}
    (hk : k < 1 + nX + 1 + nG1 + 1 + nY + 1 + nG2)
    (hk' : k' < 1 + nX + 1 + nR + 1 + nY + 1 + nL)
    (hkn : (k + 1 < 1 + nX + 1 + nG1 + 1 + nY + 1 + nG2 ∧ kn = k + 1) ∨
           (k + 1 = 1 + nX + 1 + nG1 + 1 + nY + 1 + nG2 ∧ kn = 0))
    (hkn' : (k' + 1 < 1 + nX + 1 + nR + 1 + nY + 1 + nL ∧ kn' = k' + 1) ∨
            (k' + 1 = 1 + nX + 1 + nR + 1 + nY + 1 + nL ∧ kn' = 0))
    (hm1 : (k = 0 ∧ kn' = 0) ∨ (1 ≤ k ∧ k < 1 + nX ∧ kn' = k) ∨
      (k = 1 + nX ∧ kn' = 1 + nX) ∨ (k = 1 + nX + 1 + nG1 ∧ kn' = 1 + nX + 1 + nR) ∨
      (1 + nX + 1 + nG1 + 1 ≤ k ∧ k < 1 + nX + 1 + nG1 + 1 + nY ∧
        1 + nX + 1 + nR + 1 ≤ kn' ∧ kn' < 1 + nX + 1 + nR + 1 + nY ∧
        k - (1 + nX + 1 + nG1 + 1) = kn' - (1 + nX + 1 + nR + 1)) ∨
      (k = 1 + nX + 1 + nG1 + 1 + nY ∧ kn' = 1 + nX + 1 + nR + 1 + nY))
    (hm2 : (kn = 0 ∧ k' = 0) ∨ (1 ≤ kn ∧ kn < 1 + nX ∧ k' = kn) ∨
      (kn = 1 + nX ∧ k' = 1 + nX) ∨ (kn = 1 + nX + 1 + nG1 ∧ k' = 1 + nX + 1 + nR) ∨
      (1 + nX + 1 + nG1 + 1 ≤ kn ∧ kn < 1 + nX + 1 + nG1 + 1 + nY ∧
        1 + nX + 1 + nR + 1 ≤ k' ∧ k' < 1 + nX + 1 + nR + 1 + nY ∧
        kn - (1 + nX + 1 + nG1 + 1) = k' - (1 + nX + 1 + nR + 1)) ∨
      (kn = 1 + nX + 1 + nG1 + 1 + nY ∧ k' = 1 + nX + 1 + nR + 1 + nY)) :
    (k < 1 + nX ∧ k' = k) ∨
    (1 + nX ≤ k ∧ k < 1 + nX + 1 + nG1 ∧ 1 + nX ≤ k' ∧ k' < 1 + nX + 1 + nR) ∨
    (1 + nX + 1 + nG1 ≤ k ∧ k < 1 + nX + 1 + nG1 + 1 + nY ∧
      1 + nX + 1 + nR ≤ k' ∧ k' < 1 + nX + 1 + nR + 1 + nY ∧
      k - (1 + nX + 1 + nG1) = k' - (1 + nX + 1 + nR)) ∨
    (1 + nX + 1 + nG1 + 1 + nY ≤ k ∧ 1 + nX + 1 + nR + 1 + nY ≤ k') := by
  have hkn_eq : kn = k + 1 ∨ (k + 1 = 1 + nX + 1 + nG1 + 1 + nY + 1 + nG2 ∧ kn = 0) :=
    hkn.imp And.right id
  have hkn'_eq : kn' = k' + 1 ∨ (k' + 1 = 1 + nX + 1 + nR + 1 + nY + 1 + nL ∧ kn' = 0) :=
    hkn'.imp And.right id
  rcases hm1 with ⟨rfl, h0'⟩ | ⟨h1, h2, h0'⟩ | ⟨rfl, h0'⟩ | ⟨rfl, h0'⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨rfl, h0'⟩
  · have hkn1 : kn = 1 := by rcases hkn_eq with h | h <;> omega
    have hk'last : k' + 1 = 1 + nX + 1 + nR + 1 + nY + 1 + nL := by rcases hkn'_eq with h | h <;> omega
    rcases hm2 with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _⟩ <;> omega
  · have hkn1 : kn = k + 1 := by rcases hkn_eq with h | h <;> omega
    have hkn'1 : kn' = k' + 1 := by rcases hkn'_eq with h | h <;> omega
    rcases hm2 with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _⟩ <;> omega
  · have hkn1 : kn = 1 + nX + 1 := by rcases hkn_eq with h | h <;> omega
    have hkn'1 : kn' = k' + 1 := by rcases hkn'_eq with h | h <;> omega
    rcases hm2 with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _⟩ <;> omega
  · have hkn1 : kn = 1 + nX + 1 + nG1 + 1 := by rcases hkn_eq with h | h <;> omega
    have hkn'1 : kn' = k' + 1 := by rcases hkn'_eq with h | h <;> omega
    rcases hm2 with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _⟩ <;> omega
  · have hkn1 : kn = k + 1 := by rcases hkn_eq with h | h <;> omega
    have hkn'1 : kn' = k' + 1 := by rcases hkn'_eq with h | h <;> omega
    rcases hm2 with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _⟩ <;> omega
  · have hkn'1 : kn' = k' + 1 := by rcases hkn'_eq with h | h <;> omega
    rcases hkn_eq with hkn1 | ⟨_, hkn0⟩
    · rcases hm2 with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _⟩ <;> omega
    · rcases hm2 with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _⟩ <;> omega

/-- Fast edge matching between `vo = [c0]++inX++[c1]++inG1++[c2]++inY++[c3]++inG2` and
`vr = [c0]++inX++[c1]++inR++[c2]++inY++[c3]++inL` via injection into `all` (`Nodup`). -/
private lemma planar_seam_edge_match {c0 c1 c2 c3 : ℕ} {inX inG1 inY inG2 inR inL : List ℕ}
    (hnd : ([c0, c1, c2, c3] ++ inX ++ inG1 ++ inY ++ inG2 ++ inR ++ inL).Nodup)
    (k k' : ℕ)
    (hk : k < ([c0] ++ inX ++ [c1] ++ inG1 ++ [c2] ++ inY ++ [c3] ++ inG2).length)
    (hk' : k' < ([c0] ++ inX ++ [c1] ++ inR ++ [c2] ++ inY ++ [c3] ++ inL).length)
    (heq : let vo := [c0] ++ inX ++ [c1] ++ inG1 ++ [c2] ++ inY ++ [c3] ++ inG2
           let vr := [c0] ++ inX ++ [c1] ++ inR ++ [c2] ++ inY ++ [c3] ++ inL
           (vo[k]'hk = vr[k']'hk' ∧ vo[(k + 1) % vo.length]'(Nat.mod_lt _ (by simp [vo])) = vr[(k' + 1) % vr.length]'(Nat.mod_lt _ (by simp [vr]))) ∨
           (vo[k]'hk = vr[(k' + 1) % vr.length]'(Nat.mod_lt _ (by simp [vr])) ∧ vo[(k + 1) % vo.length]'(Nat.mod_lt _ (by simp [vo])) = vr[k']'hk')) :
    (k < 1 + inX.length ∧ k' = k) ∨
    (1 + inX.length ≤ k ∧ k < 1 + inX.length + 1 + inG1.length ∧
      1 + inX.length ≤ k' ∧ k' < 1 + inX.length + 1 + inR.length) ∨
    (1 + inX.length + 1 + inG1.length ≤ k ∧ k < 1 + inX.length + 1 + inG1.length + 1 + inY.length ∧
      1 + inX.length + 1 + inR.length ≤ k' ∧ k' < 1 + inX.length + 1 + inR.length + 1 + inY.length ∧
      k - (1 + inX.length + 1 + inG1.length) = k' - (1 + inX.length + 1 + inR.length)) ∨
    (1 + inX.length + 1 + inG1.length + 1 + inY.length ≤ k ∧
      1 + inX.length + 1 + inR.length + 1 + inY.length ≤ k') := by
  let vo := [c0] ++ inX ++ [c1] ++ inG1 ++ [c2] ++ inY ++ [c3] ++ inG2
  let vr := [c0] ++ inX ++ [c1] ++ inR ++ [c2] ++ inY ++ [c3] ++ inL
  have hvo_len : vo.length = 1 + inX.length + 1 + inG1.length + 1 + inY.length + 1 + inG2.length := by simp [vo]; omega
  have hvr_len : vr.length = 1 + inX.length + 1 + inR.length + 1 + inY.length + 1 + inL.length := by simp [vr]; omega
  have hk_vo : k < vo.length := hk
  have hk'_vr : k' < vr.length := hk'
  have h1m : (k + 1) % vo.length < vo.length := Nat.mod_lt _ (by omega)
  have h2m : (k' + 1) % vr.length < vr.length := Nat.mod_lt _ (by omega)
  have hkn : (k + 1 < 1 + inX.length + 1 + inG1.length + 1 + inY.length + 1 + inG2.length ∧
      (k + 1) % vo.length = k + 1) ∨
      (k + 1 = 1 + inX.length + 1 + inG1.length + 1 + inY.length + 1 + inG2.length ∧
      (k + 1) % vo.length = 0) := by
    by_cases hlt : k + 1 < vo.length
    · exact Or.inl ⟨by omega, Nat.mod_eq_of_lt hlt⟩
    · exact Or.inr ⟨by omega, by rw [show k + 1 = vo.length by omega, Nat.mod_self]⟩
  have hkn' : (k' + 1 < 1 + inX.length + 1 + inR.length + 1 + inY.length + 1 + inL.length ∧
      (k' + 1) % vr.length = k' + 1) ∨
      (k' + 1 = 1 + inX.length + 1 + inR.length + 1 + inY.length + 1 + inL.length ∧
      (k' + 1) % vr.length = 0) := by
    by_cases hlt : k' + 1 < vr.length
    · exact Or.inl ⟨by omega, Nat.mod_eq_of_lt hlt⟩
    · exact Or.inr ⟨by omega, by rw [show k' + 1 = vr.length by omega, Nat.mod_self]⟩
  rcases heq with ⟨he1, he2⟩ | ⟨he1, he2⟩
  · exact planar_seam_edge_fwd (by omega) (by omega) hkn hkn'
      (planar_seam_vert_match hnd k k' hk hk' he1)
      (planar_seam_vert_match hnd _ _ h1m h2m he2)
  · exact planar_seam_edge_rev (by omega) (by omega) hkn hkn'
      (planar_seam_vert_match hnd k _ hk h2m he1)
      (planar_seam_vert_match hnd _ k' h1m hk' he2)

/-- **Planar band (`AA^R`) multi-switch separating 2-coloring (Lemma 10.7):**
Colors ANY simple mixed `M₁`/`M₂` cycle `Γ` on `P = paste (paste M₁ B) M₂` whose switch vertices
all lie in `inX ∪ inY` with an ODD number of switches in `inX`, producing `colP : Fin P.F → Bool`
invariant under `P.SameFaceSide Γ` with `colP f_open₁ = true` and `colP f_open₂ = false`. -/
public theorem planarBand_multiPieceColor
    {M₁ B M₂ : NodeMap} (h1 : M₁.IsValid) (hB : B.IsValid) (h2 : M₂.IsValid)
    (h1_chi : M₁.eulerChar = 2) (h2_chi : M₂.eulerChar = 2)
    {x₁ : Fin M₁.F} {b₁ b₂ f_op1 f_op2 : Fin B.F} {x₂ : Fin M₂.F}
    (hS₁ : M₁.IsSimpleFace x₁) (hSb₁ : B.IsSimpleFace b₁) (hSb₂ : B.IsSimpleFace b₂) (hS₂ : M₂.IsSimpleFace x₂)
    (hb12 : ¬ B.SameFace b₁ b₂) (hb1_op1 : ¬ B.SameFace b₁ f_op1) (hb1_op2 : ¬ B.SameFace b₁ f_op2)
    (hop12 : ¬ B.SameFace f_op1 f_op2)
    (hL₁ : M₁.faceLength x₁ = B.faceLength b₁)
    (hP1_val : (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).IsValid)
    (hL₂ : (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).faceLength
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12) = M₂.faceLength x₂)
    (hSb₂' : (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).IsSimpleFace
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12))
    (hP2_val : ((M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).pasteSimpleFace M₂
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2.1 hL₂ hS₂).IsValid)
    {c0 c1 c2 c3 : ℕ} {inX inG1 inY inG2 inR inL : List ℕ}
    (hskel_nd : ([c0, c1, c2, c3] ++ inX ++ inG1 ++ inY ++ inG2 ++ inR ++ inL).Nodup)
    (hl1 : M₁.faceLabs x₁ = ([c0] ++ inX ++ [c1] ++ inG1 ++ [c2] ++ inY ++ [c3] ++ inG2).map some)
    (hlb1 : B.faceLabs b₁ = ([c0] ++ inX ++ [c1] ++ inG1 ++ [c2] ++ inY ++ [c3] ++ inG2).map some)
    (hlb2 : B.faceLabs b₂ = ([c0] ++ inX ++ [c1] ++ inR ++ [c2] ++ inY ++ [c3] ++ inL).map some)
    (hl2 : M₂.faceLabs x₂ = ([c0] ++ inX ++ [c1] ++ inR ++ [c2] ++ inY ++ [c3] ++ inL).map some)
    (hlop1 : B.faceLabs f_op1 = ([c1] ++ inR ++ [c2] ++ inG1.reverse).map some)
    (hlop2 : B.faceLabs f_op2 = ([c3] ++ inL ++ [c0] ++ inG2.reverse).map some)
    (hB_disj12 : ∀ z₁ z₂, B.SameFace f_op1 z₁ → B.SameFace f_op2 z₂ → ¬ B.SameVertex z₁ z₂)
    (hB_cover : ∀ z : Fin B.F, B.SameFace b₁ z ∨ B.SameFace b₂ z ∨ B.SameFace f_op1 z ∨ B.SameFace f_op2 z)
    (hop1_ne_b2 : ¬ (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).SameFace
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12)
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ f_op1 hb1_op1))
    (hop2_ne_b2 : ¬ (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).SameFace
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12)
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ f_op2 hb1_op2))
    {Γ : List (Fin ((M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).pasteSimpleFace M₂
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2.1 hL₂ hS₂).F)}
    (hΓ_cyc : ((M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).pasteSimpleFace M₂
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2.1 hL₂ hS₂).IsCycle Γ)
    (side : Fin ((M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).pasteSimpleFace M₂
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2.1 hL₂ hS₂).F → Bool)
    (hT : ∃ c ∈ Γ, side c = true) (hF : ∃ c ∈ Γ, side c = false)
    (hsplit_L : ∀ c ∈ Γ, side c = true →
      ∃ (c₁ : Fin M₁.F) (h1o : ¬ M₁.SameFace x₁ c₁),
        ¬ M₁.SameFace x₁ (M₁.t2 c₁) ∧
        c = Map.pasteInL (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).toMap M₂.toMap
          (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2.1 hL₂ hS₂
          (Map.pasteInL M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ c₁ h1o)
          (fun h => (pasteFace_sameFace_characterization h1.1 hB.1 hL₁ hSb₁).2.2 c₁ h1o b₂ hb12 h.symm))
    (hsplit_R : ∀ c ∈ Γ, side c = false →
      ∃ (c₂ : Fin M₂.F) (h2o : ¬ M₂.SameFace x₂ c₂),
        ¬ M₂.SameFace x₂ (M₂.t2 c₂) ∧
        c = Map.pasteInR (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).toMap M₂.toMap
          (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2.1 hL₂ hS₂ c₂ h2o)
    (hΓ_lab : ∀ c ∈ Γ, ∃ v, ((M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).pasteSimpleFace M₂
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2.1 hL₂ hS₂).lab c = some v)
    (hsw_mem : ∀ v ∈ switchVerts Γ side ((M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).pasteSimpleFace M₂
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2.1 hL₂ hS₂).lab,
      v ∈ inX ∨ v ∈ inY)
    (hsw_X_odd : xorParity (fun v => decide (v ∈ inX))
      (switchVerts Γ side ((M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).pasteSimpleFace M₂
        (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2.1 hL₂ hS₂).lab) = true) :
    let P₁ := M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁
    let inR1 := Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁
    let b₂' := inR1 b₂ hb12
    let P := P₁.pasteSimpleFace M₂ b₂' x₂ hP1_val.1 h2.1 hL₂ hS₂
    let inL2 := Map.pasteInL P₁.toMap M₂.toMap b₂' x₂ hP1_val.1 h2.1 hL₂ hS₂
    let f_open₁ := inL2 (inR1 f_op1 hb1_op1) hop1_ne_b2
    let f_open₂ := inL2 (inR1 f_op2 hb1_op2) hop2_ne_b2
    ∃ col : Fin P.F → Bool,
      col f_open₁ = true ∧ col f_open₂ = false ∧
      (∀ a b : Fin P.F, P.SameFaceSide Γ a b → col a = col b) := by
  classical
  intro P₁ inR1 b₂' P inL2 f_open₁ f_open₂
  let vo := [c0] ++ inX ++ [c1] ++ inG1 ++ [c2] ++ inY ++ [c3] ++ inG2
  let vr := [c0] ++ inX ++ [c1] ++ inR ++ [c2] ++ inY ++ [c3] ++ inL
  have hL1_len : M₁.faceLength x₁ = vo.length := by
    have h := congrArg List.length hl1; simpa [NodeMap.faceLabs, Map.faceFlags, vo] using h
  have hL2_len : M₂.faceLength x₂ = vr.length := by
    have h := congrArg List.length hl2; simpa [NodeMap.faceLabs, Map.faceFlags, vr] using h
  have hLb1_len : B.faceLength b₁ = vo.length := hL₁ ▸ hL1_len
  have hLb2_len : B.faceLength b₂ = vr.length := by
    have h := congrArg List.length hlb2; simpa [NodeMap.faceLabs, Map.faceFlags, vr] using h
  have hnd' : ([c0, c1, c2, c3] ++ (inX ++ (inG1 ++ (inY ++ (inG2 ++ (inR ++ inL)))))).Nodup := by
    simpa [List.append_assoc] using hskel_nd
  rw [List.nodup_append] at hnd'; obtain ⟨hc_nd, hnd', hd_c⟩ := hnd'
  rw [List.nodup_append] at hnd'; obtain ⟨hX_nd, hnd', hd_X⟩ := hnd'
  rw [List.nodup_append] at hnd'; obtain ⟨_, hnd', hd_G1⟩ := hnd'
  rw [List.nodup_append] at hnd'; obtain ⟨hY_nd, hnd', hd_Y⟩ := hnd'
  rw [List.nodup_append] at hnd'; obtain ⟨_, hnd', hd_G2⟩ := hnd'
  rw [List.nodup_append] at hnd'; obtain ⟨_, _, hd_RL⟩ := hnd'
  have hXY_disj : ∀ x ∈ inX, x ∉ inY := fun x hx hy =>
    hd_X x hx x (List.mem_append_right _ (List.mem_append_left _ hy)) rfl
  let pos1 : ℕ → Fin (M₁.faceLength x₁) := fun v =>
    if h : fourBlockPos inX inG1 inY v < M₁.faceLength x₁ then ⟨fourBlockPos inX inG1 inY v, h⟩
    else ⟨0, h1.1.faceLength_pos x₁⟩
  let pos2 : ℕ → Fin (M₂.faceLength x₂) := fun v =>
    if h : fourBlockPos inX inR inY v < M₂.faceLength x₂ then ⟨fourBlockPos inX inR inY v, h⟩
    else ⟨0, h2.1.faceLength_pos x₂⟩
  have hpos1_eq : ∀ v, (v ∈ inX ∨ v ∈ inY) → (pos1 v).1 = fourBlockPos inX inG1 inY v := fun v hv => by
    obtain ⟨hp, _, _, _⟩ := fourBlockPos_spec (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3) (mid1 := inG1) (mid2 := inG2) hX_nd hY_nd hXY_disj hv
    have hp' : fourBlockPos inX inG1 inY v < M₁.faceLength x₁ := hL1_len.symm ▸ hp
    simp [pos1, hp']
  have hpos2_eq : ∀ v, (v ∈ inX ∨ v ∈ inY) → (pos2 v).1 = fourBlockPos inX inR inY v := fun v hv => by
    obtain ⟨hp, _, _, _⟩ := fourBlockPos_spec (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3) (mid1 := inR) (mid2 := inL) hX_nd hY_nd hXY_disj hv
    have hp' : fourBlockPos inX inR inY v < M₂.faceLength x₂ := hL2_len.symm ▸ hp
    simp [pos2, hp']
  have hsw_pos : ∀ v ∈ switchVerts Γ side P.lab,
      M₁.lab (M₁.faceStep^[(pos1 v).1] x₁) = some v ∧ M₂.lab (M₂.faceStep^[(pos2 v).1] x₂) = some v := by
    intro v hv
    obtain ⟨hp1, hget1, _, _⟩ := fourBlockPos_spec (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3) (mid1 := inG1) (mid2 := inG2) hX_nd hY_nd hXY_disj (hsw_mem v hv)
    obtain ⟨hp2, hget2, _, _⟩ := fourBlockPos_spec (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3) (mid1 := inR) (mid2 := inL) hX_nd hY_nd hXY_disj (hsw_mem v hv)
    constructor
    · rw [(faceStep_lab_and_t0 h1 hl1 (pos1 v)).1]
      congr 1; simp only [hpos1_eq v (hsw_mem v hv)]; exact hget1
    · rw [(faceStep_lab_and_t0 h2 hl2 (pos2 v)).1]
      congr 1; simp only [hpos2_eq v (hsw_mem v hv)]; exact hget2
  obtain ⟨Γ₁, Γ₂, hΓ₁_off, hΓ₂_off, col₁, col₂, hSW_even, hOnCyc,
      h1_t0, h1_t1, h1_t2, h2_t0, h2_t1, h2_t2, h1_bdry, h2_bdry⟩ :=
    doublePaste_multiRun_color h1 hB h2 h1_chi h2_chi hS₁ hSb₁ hS₂ hb12 hL₁ hP1_val hL₂ hP2_val
      hΓ_cyc side hT hF hsplit_L hsplit_R hΓ_lab pos1 pos2 hsw_pos
  let SW := switchVerts Γ side P.lab
  have hcol1_G1 : ∀ k : Fin (M₁.faceLength x₁), 1 + inX.length ≤ k.1 → k.1 < 1 + inX.length + 1 + inG1.length →
      col₁ (M₁.t2 (M₁.faceStep^[k.1] x₁)) = true := fun k hk1 hk2 => by
    rw [h1_bdry k, ← hsw_X_odd]
    apply xorParity_congr; intro v hv
    rw [hpos1_eq v (hsw_mem v hv)]
    obtain ⟨_, _, hX_p, hY_p⟩ := fourBlockPos_spec (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3) (mid1 := inG1) (mid2 := inG2) hX_nd hY_nd hXY_disj (hsw_mem v hv)
    rcases hsw_mem v hv with hX | hY
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hX
      rw [hX_p ⟨i, hi⟩ rfl, decide_eq_true (by omega), decide_eq_true (List.getElem_mem hi)]
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hY
      rw [hY_p ⟨j, hj⟩ rfl, decide_eq_false (by omega), decide_eq_false (fun hx => hXY_disj _ hx (List.getElem_mem hj))]
  have hcol1_G2 : ∀ k : Fin (M₁.faceLength x₁), 1 + inX.length + 1 + inG1.length + 1 + inY.length ≤ k.1 →
      col₁ (M₁.t2 (M₁.faceStep^[k.1] x₁)) = false := fun k hk1 => by
    rw [h1_bdry k]
    have hall : xorParity (fun v => decide ((pos1 v).1 ≤ k.1)) SW = decide (SW.length % 2 = 1) := by
      apply xorParity_true; intro v hv
      rw [hpos1_eq v (hsw_mem v hv)]
      obtain ⟨_, _, hX_p, hY_p⟩ := fourBlockPos_spec (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3) (mid1 := inG1) (mid2 := inG2) hX_nd hY_nd hXY_disj (hsw_mem v hv)
      rcases hsw_mem v hv with hX | hY
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hX; rw [hX_p ⟨i, hi⟩ rfl]; exact decide_eq_true (by omega)
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hY; rw [hY_p ⟨j, hj⟩ rfl]; exact decide_eq_true (by omega)
    rw [hall]; have hSW_e : SW.length % 2 = 0 := hSW_even; exact decide_eq_false (by omega)
  have hcol2_R : ∀ k' : Fin (M₂.faceLength x₂), 1 + inX.length ≤ k'.1 → k'.1 < 1 + inX.length + 1 + inR.length →
      col₂ (M₂.t2 (M₂.faceStep^[k'.1] x₂)) = true := fun k' hk1 hk2 => by
    rw [h2_bdry k', ← hsw_X_odd]
    apply xorParity_congr; intro v hv
    rw [hpos2_eq v (hsw_mem v hv)]
    obtain ⟨_, _, hX_p, hY_p⟩ := fourBlockPos_spec (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3) (mid1 := inR) (mid2 := inL) hX_nd hY_nd hXY_disj (hsw_mem v hv)
    rcases hsw_mem v hv with hX | hY
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hX
      rw [hX_p ⟨i, hi⟩ rfl, decide_eq_true (by omega), decide_eq_true (List.getElem_mem hi)]
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hY
      rw [hY_p ⟨j, hj⟩ rfl, decide_eq_false (by omega), decide_eq_false (fun hx => hXY_disj _ hx (List.getElem_mem hj))]
  have hcol2_L : ∀ k' : Fin (M₂.faceLength x₂), 1 + inX.length + 1 + inR.length + 1 + inY.length ≤ k'.1 →
      col₂ (M₂.t2 (M₂.faceStep^[k'.1] x₂)) = false := fun k' hk1 => by
    rw [h2_bdry k']
    have hall : xorParity (fun v => decide ((pos2 v).1 ≤ k'.1)) SW = decide (SW.length % 2 = 1) := by
      apply xorParity_true; intro v hv
      rw [hpos2_eq v (hsw_mem v hv)]
      obtain ⟨_, _, hX_p, hY_p⟩ := fourBlockPos_spec (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3) (mid1 := inR) (mid2 := inL) hX_nd hY_nd hXY_disj (hsw_mem v hv)
      rcases hsw_mem v hv with hX | hY
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hX; rw [hX_p ⟨i, hi⟩ rfl]; exact decide_eq_true (by omega)
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hY; rw [hY_p ⟨j, hj⟩ rfl]; exact decide_eq_true (by omega)
    rw [hall]; have hSW_e : SW.length % 2 = 0 := hSW_even; exact decide_eq_false (by omega)
  have hX_ne : 0 < inX.length := by
    by_contra h0; have hnil : inX = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hfalse : xorParity (fun v => decide (v ∈ inX)) SW = false := xorParity_false (fun _ _ => by simp [hnil])
    rw [hfalse] at hsw_X_odd; exact Bool.noConfusion hsw_X_odd
  have hY_ne : 0 < inY.length := by
    by_contra h0; have hnil : inY = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hall : xorParity (fun v => decide (v ∈ inX)) SW = decide (SW.length % 2 = 1) :=
      xorParity_true fun v hv => decide_eq_true ((hsw_mem v hv).resolve_right (by simp [hnil]))
    have hSW_e : SW.length % 2 = 0 := hSW_even; rw [hall, decide_eq_false (by omega)] at hsw_X_odd; exact Bool.noConfusion hsw_X_odd
  have hnot_op_of_X : ∀ (w : Fin B.F) (v : ℕ), v ∈ inX → B.lab w = some v → ¬ B.SameFace f_op1 w ∧ ¬ B.SameFace f_op2 w := by
    intro w v hv hlw; constructor
    · intro hsf; have hm := lab_mem_of_sameFace hB hlop1 hsf hlw
      simp only [List.mem_append, List.mem_singleton, List.mem_reverse] at hm
      rcases hm with ((rfl | h) | rfl) | h
      · exact hd_c v (by simp) v (by simp [hv]) rfl
      · exact hd_X v hv v (by simp [h]) rfl
      · exact hd_c v (by simp) v (by simp [hv]) rfl
      · exact hd_X v hv v (by simp [h]) rfl
    · intro hsf; have hm := lab_mem_of_sameFace hB hlop2 hsf hlw
      simp only [List.mem_append, List.mem_singleton, List.mem_reverse] at hm
      rcases hm with ((rfl | h) | rfl) | h
      · exact hd_c v (by simp) v (by simp [hv]) rfl
      · exact hd_X v hv v (by simp [h]) rfl
      · exact hd_c v (by simp) v (by simp [hv]) rfl
      · exact hd_X v hv v (by simp [h]) rfl
  have hnot_op_of_Y : ∀ (w : Fin B.F) (v : ℕ), v ∈ inY → B.lab w = some v → ¬ B.SameFace f_op1 w ∧ ¬ B.SameFace f_op2 w := by
    intro w v hv hlw; constructor
    · intro hsf; have hm := lab_mem_of_sameFace hB hlop1 hsf hlw
      simp only [List.mem_append, List.mem_singleton, List.mem_reverse] at hm
      rcases hm with ((rfl | h) | rfl) | h
      · exact hd_c v (by simp) v (by simp [hv]) rfl
      · exact hd_Y v hv v (by simp [h]) rfl
      · exact hd_c v (by simp) v (by simp [hv]) rfl
      · exact hd_G1 v h v (by simp [hv]) rfl
    · intro hsf; have hm := lab_mem_of_sameFace hB hlop2 hsf hlw
      simp only [List.mem_append, List.mem_singleton, List.mem_reverse] at hm
      rcases hm with ((rfl | h) | rfl) | h
      · exact hd_c v (by simp) v (by simp [hv]) rfl
      · exact hd_Y v hv v (by simp [h]) rfl
      · exact hd_c v (by simp) v (by simp [hv]) rfl
      · exact hd_Y v hv v (by simp [h]) rfl
  let colB : Fin B.F → Bool := fun z => @decide (B.SameFace f_op1 z) (Classical.propDecidable _)
  obtain ⟨colP, _, hcolP_R1, _, hcolP_sfs⟩ := doublePaste_sameFaceSide_color h1.1 hB.1 h2.1
    hS₁ hSb₁ hSb₂ hS₂ hb12 hL₁ hL₂ hSb₂' hΓ₁_off hΓ₂_off col₁ colB col₂
    h1_t0 h1_t1
    (fun z => decide_eq_decide.mpr ⟨fun h => h.trans (B.toMap.sameFace_t0 z).symm, fun h => h.trans (B.toMap.sameFace_t0 z)⟩)
    (fun z => decide_eq_decide.mpr ⟨fun h => h.trans (B.toMap.sameFace_t1 z).symm, fun h => h.trans (B.toMap.sameFace_t1 z)⟩)
    h2_t0 h2_t1 h1_t2
    (fun z hz1 hz2 hzt1 hzt2 => by
      dsimp only [colB]; refine decide_eq_decide.mpr ⟨fun h => ?_, fun h => ?_⟩
      · rcases hB_cover z with ho | hr | h1' | h2'
        · exact (hz1 ho).elim
        · exact (hz2 hr).elim
        · exact h1'
        · exact (hB_disj12 _ _ h h2' (B.toMap.sameVertex_t2 z).symm).elim
      · rcases hB_cover (B.t2 z) with ho | hr | h1' | h2'
        · exact (hzt1 ho).elim
        · exact (hzt2 hr).elim
        · exact h1'
        · exact (hB_disj12 _ _ h h2' (B.toMap.sameVertex_t2 z)).elim)
    h2_t2
    (fun k => by
      dsimp only
      have hk_vo : k.1 < vo.length := hL1_len ▸ k.2
      have hk_b1 : k.1 < B.faceLength b₁ := hL₁ ▸ k.2
      obtain ⟨hlb1_0, hlb1_1⟩ := faceStep_lab_and_t0 hB hlb1 ⟨k.1, hk_b1⟩
      have ht2_l0 : B.lab (B.t2 (B.faceStep^[k.1] b₁)) = some (vo[k.1]'hk_vo) := by
        rw [(hB.2.1 _).2]; exact hlb1_0
      have ht2_l1 : B.lab (B.t0 (B.t2 (B.faceStep^[k.1] b₁))) = some (vo[(k.1 + 1) % vo.length]'(Nat.mod_lt _ (by omega))) := by
        rw [hB.1.t0_t2, (hB.2.1 _).2, hlb1_1]
        exact congrArg some (by congr 1; exact congrArg ((k.1 + 1) % ·) hLb1_len)
      constructor
      · intro k' hse
        have hk'_vr : k'.1 < vr.length := hL2_len ▸ k'.2
        have hk'_b2 : k'.1 < B.faceLength b₂ := hLb2_len.symm ▸ hk'_vr
        obtain ⟨hlb2_0, hlb2_1⟩ := faceStep_lab_and_t0 hB hlb2 ⟨k'.1, hk'_b2⟩
        have hlb2_1' : B.lab (B.t0 (B.faceStep^[k'.1] b₂)) = some (vr[(k'.1 + 1) % vr.length]'(Nat.mod_lt _ (by omega))) := by
          rw [hlb2_1]; exact congrArg some (by congr 1; exact congrArg ((k'.1 + 1) % ·) hLb2_len)
        have hends := sameEdge_end_labels hB hse ht2_l0 ht2_l1 hlb2_0 hlb2_1'
        rcases planar_seam_edge_match hskel_nd k.1 k'.1 hk_vo hk'_vr hends with
          ⟨hkX, hkk'⟩ | ⟨hk1, hk2, hk'1, hk'2⟩ | ⟨hk1, hk2, hk'1, hk'2, hdiff⟩ | ⟨hk1, hk'1⟩
        · rw [h1_bdry k, h2_bdry k']; apply xorParity_congr; intro v hv
          rw [hpos1_eq v (hsw_mem v hv), hpos2_eq v (hsw_mem v hv)]
          obtain ⟨_, _, hX1, hY1⟩ := fourBlockPos_spec (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3) (mid1 := inG1) (mid2 := inG2) hX_nd hY_nd hXY_disj (hsw_mem v hv)
          obtain ⟨_, _, hX2, hY2⟩ := fourBlockPos_spec (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3) (mid1 := inR) (mid2 := inL) hX_nd hY_nd hXY_disj (hsw_mem v hv)
          rcases hsw_mem v hv with hX | hY
          · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hX; rw [hX1 ⟨i, hi⟩ rfl, hX2 ⟨i, hi⟩ rfl, hkk']
          · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hY
            rw [hY1 ⟨j, hj⟩ rfl, hY2 ⟨j, hj⟩ rfl, decide_eq_false (by omega), decide_eq_false (by omega)]
        · rw [hcol1_G1 k hk1 hk2, hcol2_R k' hk'1 hk'2]
        · rw [h1_bdry k, h2_bdry k']; apply xorParity_congr; intro v hv
          rw [hpos1_eq v (hsw_mem v hv), hpos2_eq v (hsw_mem v hv)]
          obtain ⟨_, _, hX1, hY1⟩ := fourBlockPos_spec (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3) (mid1 := inG1) (mid2 := inG2) hX_nd hY_nd hXY_disj (hsw_mem v hv)
          obtain ⟨_, _, hX2, hY2⟩ := fourBlockPos_spec (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3) (mid1 := inR) (mid2 := inL) hX_nd hY_nd hXY_disj (hsw_mem v hv)
          rcases hsw_mem v hv with hX | hY
          · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hX
            rw [hX1 ⟨i, hi⟩ rfl, hX2 ⟨i, hi⟩ rfl, decide_eq_true (by omega), decide_eq_true (by omega)]
          · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hY
            rw [hY1 ⟨j, hj⟩ rfl, hY2 ⟨j, hj⟩ rfl]; exact decide_eq_decide.mpr (by omega)
        · rw [hcol1_G2 k hk1, hcol2_L k' hk'1]
      · intro hnb2
        have hop : B.SameFace f_op1 (B.t2 (B.faceStep^[k.1] b₁)) ∨ B.SameFace f_op2 (B.t2 (B.faceStep^[k.1] b₁)) := by
          rcases hB_cover (B.t2 (B.faceStep^[k.1] b₁)) with ho | hr | h1' | h2'
          · exact (hSb₁.1 _ (B.toMap.sameFace_faceStep_iterate b₁ k.1) ho).elim
          · exact (hnb2 hr).elim
          · exact Or.inl h1'
          · exact Or.inr h2'
        by_cases hkX : k.1 < 1 + inX.length
        · exfalso
          have hexX : vo[k.1]'hk_vo ∈ inX ∨ vo[(k.1 + 1) % vo.length]'(Nat.mod_lt _ (by omega)) ∈ inX := by
            rcases Nat.eq_zero_or_pos k.1 with hz | hpos_k
            · right; have hmod1 : (k.1 + 1) % vo.length = 1 := by rw [hz, Nat.zero_add, Nat.mod_eq_of_lt (by simp [vo])]
              have heq1 : vo[(k.1 + 1) % vo.length]'(Nat.mod_lt _ (by omega)) = vo[1]'(by simp [vo]) := by congr 1
              rw [heq1]
              rcases fourBlock_elem_cases c0 c1 c2 c3 inX inG1 inY inG2 1 (by simp) with
                ⟨_, _⟩ | ⟨⟨_, _⟩, h⟩ | ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩
              all_goals first | omega | exact h ▸ List.getElem_mem _
            · left
              rcases fourBlock_elem_cases c0 c1 c2 c3 inX inG1 inY inG2 k.1 hk_vo with
                ⟨_, _⟩ | ⟨⟨_, _⟩, h⟩ | ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩
              all_goals first | omega | exact h ▸ List.getElem_mem _
          rcases hexX with hvX | hvX
          · rcases hop with h1' | h2'
            · exact (hnot_op_of_X _ _ hvX ht2_l0).1 h1'
            · exact (hnot_op_of_X _ _ hvX ht2_l0).2 h2'
          · rcases hop with h1' | h2'
            · exact (hnot_op_of_X _ _ hvX ht2_l1).1 (h1'.trans (B.toMap.sameFace_t0 _))
            · exact (hnot_op_of_X _ _ hvX ht2_l1).2 (h2'.trans (B.toMap.sameFace_t0 _))
        · by_cases hkG1 : k.1 < 1 + inX.length + 1 + inG1.length
          · rw [hcol1_G1 k (by omega) hkG1]
            rcases hop with h1' | h2'
            · exact (decide_eq_true h1').symm
            · exfalso
              have hm := lab_mem_of_sameFace hB hlop2 h2' ht2_l0
              simp only [List.mem_append, List.mem_singleton, List.mem_reverse] at hm
              rcases fourBlock_elem_cases c0 c1 c2 c3 inX inG1 inY inG2 k.1 hk_vo with
                ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨_, hv⟩ | ⟨⟨_, _⟩, hv⟩ | ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩
              all_goals try omega
              · rw [hv] at hm; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hc_nd
                rcases hm with ((h | h) | h) | h
                · exact hc_nd.2.1.2 h
                · exact hd_c c1 (by simp) c1 (by simp [h]) rfl
                · exact hc_nd.1.1 h.symm
                · exact hd_c c1 (by simp) c1 (by simp [h]) rfl
              · have hvG1 : vo[k.1]'hk_vo ∈ inG1 := hv ▸ List.getElem_mem _
                rcases hm with ((h | h) | h) | h
                · exact hd_c c3 (by simp) c3 (by simp [h ▸ hvG1]) rfl
                · exact hd_G1 _ hvG1 _ (by simp [h]) rfl
                · exact hd_c c0 (by simp) c0 (by simp [h ▸ hvG1]) rfl
                · exact hd_G1 _ hvG1 _ (by simp [h]) rfl
          · by_cases hkY : k.1 < 1 + inX.length + 1 + inG1.length + 1 + inY.length
            · exfalso
              have hexY : vo[k.1]'hk_vo ∈ inY ∨ vo[(k.1 + 1) % vo.length]'(Nat.mod_lt _ (by omega)) ∈ inY := by
                by_cases hkc2 : k.1 = 1 + inX.length + 1 + inG1.length
                · right
                  have hmod1 : (k.1 + 1) % vo.length = k.1 + 1 := Nat.mod_eq_of_lt (by simp [vo]; omega)
                  have heq1 : vo[(k.1 + 1) % vo.length]'(Nat.mod_lt _ (by omega)) = vo[k.1 + 1]'(by simp [vo]; omega) := by congr 1
                  rw [heq1]
                  rcases fourBlock_elem_cases c0 c1 c2 c3 inX inG1 inY inG2 (k.1 + 1) (by simp [vo]; omega) with
                    ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ | ⟨⟨_, _⟩, h⟩ | ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩
                  all_goals first | omega | exact h ▸ List.getElem_mem _
                · left
                  rcases fourBlock_elem_cases c0 c1 c2 c3 inX inG1 inY inG2 k.1 hk_vo with
                    ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ | ⟨⟨_, _⟩, h⟩ | ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩
                  all_goals first | omega | exact h ▸ List.getElem_mem _
              rcases hexY with hvY | hvY
              · rcases hop with h1' | h2'
                · exact (hnot_op_of_Y _ _ hvY ht2_l0).1 h1'
                · exact (hnot_op_of_Y _ _ hvY ht2_l0).2 h2'
              · rcases hop with h1' | h2'
                · exact (hnot_op_of_Y _ _ hvY ht2_l1).1 (h1'.trans (B.toMap.sameFace_t0 _))
                · exact (hnot_op_of_Y _ _ hvY ht2_l1).2 (h2'.trans (B.toMap.sameFace_t0 _))
            · rw [hcol1_G2 k (by omega)]
              rcases hop with h1' | h2'
              · exfalso
                have hm := lab_mem_of_sameFace hB hlop1 h1' ht2_l0
                simp only [List.mem_append, List.mem_singleton, List.mem_reverse] at hm
                rcases fourBlock_elem_cases c0 c1 c2 c3 inX inG1 inY inG2 k.1 hk_vo with
                  ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨_, hv⟩ | ⟨⟨_, _⟩, hv⟩
                all_goals try omega
                · rw [hv] at hm; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hc_nd
                  rcases hm with ((h | h) | h) | h
                  · exact hc_nd.2.1.2 h.symm
                  · exact hd_c c3 (by simp) c3 (by simp [h]) rfl
                  · exact hc_nd.2.2.1 h.symm
                  · exact hd_c c3 (by simp) c3 (by simp [h]) rfl
                · have hvG2 : vo[k.1]'hk_vo ∈ inG2 := hv ▸ List.getElem_mem _
                  rcases hm with ((h | h) | h) | h
                  · exact hd_c c1 (by simp) c1 (by simp [h ▸ hvG2]) rfl
                  · exact hd_G2 _ hvG2 _ (by simp [h]) rfl
                  · exact hd_c c2 (by simp) c2 (by simp [h ▸ hvG2]) rfl
                  · exact hd_G1 _ h _ (by simp [hvG2]) rfl
              · exact (decide_eq_false (fun h1' => hop12 (h1'.trans h2'.symm))).symm)
    (fun k' hnb1 => by
      have hk'_vr : k'.1 < vr.length := hL2_len ▸ k'.2
      have hk'_b2 : k'.1 < B.faceLength b₂ := hLb2_len.symm ▸ hk'_vr
      obtain ⟨hlb2_0, hlb2_1⟩ := faceStep_lab_and_t0 hB hlb2 ⟨k'.1, hk'_b2⟩
      have ht2_l0 : B.lab (B.t2 (B.faceStep^[k'.1] b₂)) = some (vr[k'.1]'hk'_vr) := by
        rw [(hB.2.1 _).2]; exact hlb2_0
      have ht2_l1 : B.lab (B.t0 (B.t2 (B.faceStep^[k'.1] b₂))) = some (vr[(k'.1 + 1) % vr.length]'(Nat.mod_lt _ (by omega))) := by
        rw [hB.1.t0_t2, (hB.2.1 _).2, hlb2_1]
        exact congrArg some (by congr 1; exact congrArg ((k'.1 + 1) % ·) hLb2_len)
      have hop : B.SameFace f_op1 (B.t2 (B.faceStep^[k'.1] b₂)) ∨ B.SameFace f_op2 (B.t2 (B.faceStep^[k'.1] b₂)) := by
        rcases hB_cover (B.t2 (B.faceStep^[k'.1] b₂)) with ho | hr | h1' | h2'
        · exact (hnb1 ho).elim
        · exact (hSb₂.1 _ (B.toMap.sameFace_faceStep_iterate b₂ k'.1) hr).elim
        · exact Or.inl h1'
        · exact Or.inr h2'
      by_cases hkX : k'.1 < 1 + inX.length
      · exfalso
        have hexX : vr[k'.1]'hk'_vr ∈ inX ∨ vr[(k'.1 + 1) % vr.length]'(Nat.mod_lt _ (by omega)) ∈ inX := by
          rcases Nat.eq_zero_or_pos k'.1 with hz | hpos_k
          · right; have hmod1 : (k'.1 + 1) % vr.length = 1 := by rw [hz, Nat.zero_add, Nat.mod_eq_of_lt (by simp [vr])]
            have heq1 : vr[(k'.1 + 1) % vr.length]'(Nat.mod_lt _ (by omega)) = vr[1]'(by simp [vr]) := by congr 1
            rw [heq1]
            rcases fourBlock_elem_cases c0 c1 c2 c3 inX inR inY inL 1 (by simp) with
              ⟨_, _⟩ | ⟨⟨_, _⟩, h⟩ | ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩
            all_goals first | omega | exact h ▸ List.getElem_mem _
          · left
            rcases fourBlock_elem_cases c0 c1 c2 c3 inX inR inY inL k'.1 hk'_vr with
              ⟨_, _⟩ | ⟨⟨_, _⟩, h⟩ | ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩
            all_goals first | omega | exact h ▸ List.getElem_mem _
        rcases hexX with hvX | hvX
        · rcases hop with h1' | h2'
          · exact (hnot_op_of_X _ _ hvX ht2_l0).1 h1'
          · exact (hnot_op_of_X _ _ hvX ht2_l0).2 h2'
        · rcases hop with h1' | h2'
          · exact (hnot_op_of_X _ _ hvX ht2_l1).1 (h1'.trans (B.toMap.sameFace_t0 _))
          · exact (hnot_op_of_X _ _ hvX ht2_l1).2 (h2'.trans (B.toMap.sameFace_t0 _))
      · by_cases hkR : k'.1 < 1 + inX.length + 1 + inR.length
        · rw [hcol2_R k' (by omega) hkR]
          rcases hop with h1' | h2'
          · exact (decide_eq_true h1').symm
          · exfalso
            have hm := lab_mem_of_sameFace hB hlop2 h2' ht2_l0
            simp only [List.mem_append, List.mem_singleton, List.mem_reverse] at hm
            rcases fourBlock_elem_cases c0 c1 c2 c3 inX inR inY inL k'.1 hk'_vr with
              ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨_, hv⟩ | ⟨⟨_, _⟩, hv⟩ | ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩
            all_goals try omega
            · rw [hv] at hm; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hc_nd
              rcases hm with ((h | h) | h) | h
              · exact hc_nd.2.1.2 h
              · exact hd_c c1 (by simp) c1 (by simp [h]) rfl
              · exact hc_nd.1.1 h.symm
              · exact hd_c c1 (by simp) c1 (by simp [h]) rfl
            · have hvR : vr[k'.1]'hk'_vr ∈ inR := hv ▸ List.getElem_mem _
              rcases hm with ((h | h) | h) | h
              · exact hd_c c3 (by simp) c3 (by simp [h ▸ hvR]) rfl
              · exact hd_RL _ hvR _ h rfl
              · exact hd_c c0 (by simp) c0 (by simp [h ▸ hvR]) rfl
              · exact hd_G2 _ h _ (by simp [hvR]) rfl
        · by_cases hkY : k'.1 < 1 + inX.length + 1 + inR.length + 1 + inY.length
          · exfalso
            have hexY : vr[k'.1]'hk'_vr ∈ inY ∨ vr[(k'.1 + 1) % vr.length]'(Nat.mod_lt _ (by omega)) ∈ inY := by
              by_cases hkc2 : k'.1 = 1 + inX.length + 1 + inR.length
              · right
                have hmod1 : (k'.1 + 1) % vr.length = k'.1 + 1 := Nat.mod_eq_of_lt (by simp [vr]; omega)
                have heq1 : vr[(k'.1 + 1) % vr.length]'(Nat.mod_lt _ (by omega)) = vr[k'.1 + 1]'(by simp [vr]; omega) := by congr 1
                rw [heq1]
                rcases fourBlock_elem_cases c0 c1 c2 c3 inX inR inY inL (k'.1 + 1) (by simp [vr]; omega) with
                  ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ | ⟨⟨_, _⟩, h⟩ | ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩
                all_goals first | omega | exact h ▸ List.getElem_mem _
              · left
                rcases fourBlock_elem_cases c0 c1 c2 c3 inX inR inY inL k'.1 hk'_vr with
                  ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ | ⟨⟨_, _⟩, h⟩ | ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩
                all_goals first | omega | exact h ▸ List.getElem_mem _
            rcases hexY with hvY | hvY
            · rcases hop with h1' | h2'
              · exact (hnot_op_of_Y _ _ hvY ht2_l0).1 h1'
              · exact (hnot_op_of_Y _ _ hvY ht2_l0).2 h2'
            · rcases hop with h1' | h2'
              · exact (hnot_op_of_Y _ _ hvY ht2_l1).1 (h1'.trans (B.toMap.sameFace_t0 _))
              · exact (hnot_op_of_Y _ _ hvY ht2_l1).2 (h2'.trans (B.toMap.sameFace_t0 _))
          · rw [hcol2_L k' (by omega)]
            rcases hop with h1' | h2'
            · exfalso
              have hm := lab_mem_of_sameFace hB hlop1 h1' ht2_l0
              simp only [List.mem_append, List.mem_singleton, List.mem_reverse] at hm
              rcases fourBlock_elem_cases c0 c1 c2 c3 inX inR inY inL k'.1 hk'_vr with
                ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨_, hv⟩ | ⟨⟨_, _⟩, hv⟩
              all_goals try omega
              · rw [hv] at hm; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hc_nd
                rcases hm with ((h | h) | h) | h
                · exact hc_nd.2.1.2 h.symm
                · exact hd_c c3 (by simp) c3 (by simp [h]) rfl
                · exact hc_nd.2.2.1 h.symm
                · exact hd_c c3 (by simp) c3 (by simp [h]) rfl
              · have hvL : vr[k'.1]'hk'_vr ∈ inL := hv ▸ List.getElem_mem _
                rcases hm with ((h | h) | h) | h
                · exact hd_c c1 (by simp) c1 (by simp [h ▸ hvL]) rfl
                · exact hd_RL _ h _ hvL rfl
                · exact hd_c c2 (by simp) c2 (by simp [h ▸ hvL]) rfl
                · exact hd_G1 _ h _ (by simp [hvL]) rfl
            · exact (decide_eq_false (fun h1' => hop12 (h1'.trans h2'.symm))).symm)
  refine ⟨colP, ?_, ?_, fun a b hab => hcolP_sfs a b (sameFaceSide_of_onCycle_imp hOnCyc hab)⟩
  · rw [hcolP_R1]; exact decide_eq_true (B.toMap.sameFace_refl f_op1)
  · rw [hcolP_R1]; exact decide_eq_false hop12

end PlanarSeam

end MinorDecomp
