/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereFacts2
import MinorDecomp.Wram.FastArithHook

/-!
# The Chord Words of the Refined Cells (`BandAlgoPlanarRunRefBandSlot`)

Stage (c) of the planar picture program writes a table of ten words for each cell of the band:
the number of terminals, the terminals, and six chord flags (`lcRefineChordRow`). The later stages
read the six chord words of a cell through the renumbering of the pasted map, so they need all six
words to be flags of that map, also the words that no chord lookup reads.

We show this in two steps.

1. Each chord word is at most a flag whose number in the pasted map we know: a chord of two
   distinct terminals of the cell, or the face `faceA` of the cell (`lpRefineChordTab_slot_le`). For
   a cell with two terminals the unused words are `0`. For a cell with three terminals the largest
   word is `base + 11`, the chord from the terminal `u` (the label of the flag `base + 2`) to a
   terminal off `u` and `v`; the main step is that `u` is a terminal (`lpRefine3_u_mem`).
2. The renumberings of a paste keep the order of the flags (`lcPasteNDet_inL_mono`,
   `lcPasteNDet_inR_mono`), so a word at most such a flag has a number at most the number of the
   flag.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall

/-! ## 1. The paste renumberings keep the order -/

/-- The renumbering of the flags of the first map of a paste keeps their order. -/
public theorem lcPasteNDet_inL_mono (M₁ M₂ : NodeMap) (x₁ x₂ : ℕ) {a b : ℕ} (h : a ≤ b) :
    (lcPasteNDet M₁ M₂ x₁ x₂).2.1 a ≤ (lcPasteNDet M₁ M₂ x₁ x₂).2.1 b := by
  unfold lcPasteNDet
  split
  · exact surfCount_mono _ h
  · exact h

/-- The renumbering of the flags of the second map of a paste keeps their order. -/
public theorem lcPasteNDet_inR_mono (M₁ M₂ : NodeMap) (x₁ x₂ : ℕ) {a b : ℕ} (h : a ≤ b) :
    (lcPasteNDet M₁ M₂ x₁ x₂).2.2 a ≤ (lcPasteNDet M₁ M₂ x₁ x₂).2.2 b := by
  unfold lcPasteNDet
  split
  · exact Nat.add_le_add_left (surfCount_mono _ h) _
  · exact h

/-! ## 2. The chord words of one cell -/

/-- In a cell with three distinct terminals, the label `u` of the flag `base + 2` is a terminal. If
it were not, two terminals off `v` would have the same chord to the third terminal (both are
`base + 7`), and the labels of the chords would make the two terminals equal. -/
theorem lpRefine3_u_mem {F0 : ℕ} {M' : NodeMap} {cs : List Cell}
    (refs : ∀ k : Fin cs.length, CellRefinement M' cs[k])
    (hchord : ∀ k : Fin cs.length, ∀ a ∈ cs[k].ports, ∀ b ∈ cs[k].ports, a ≠ b →
      lcRefineChordFn F0 M' cs cs.length k.1 a b = ((refs k).chord a b).1)
    (k : Fin cs.length) (hnd : cs[k].ports.Nodup) (hc3 : cs[k].ports.length = 3) :
    M'.labN (lcRefineCellBase F0 cs cs.length k.1 + 2) - 1 ∈ cs[k].ports := by
  wr_set base := lcRefineCellBase F0 cs cs.length k.1
  wr_set u := M'.labN (base + 2) - 1
  wr_set v := M'.labN (base + 6) - 1
  wr_set w := M'.labN (base + 10) - 1
  have hev : ∀ a ∈ cs[k].ports, ∀ b ∈ cs[k].ports, a ≠ b →
      ((refs k).chord a b).1 =
        (if a = u then if b = v then base + 2 else base + 11
         else if a = v then if b = w then base + 6 else base + 3
         else if b = u then base + 10 else base + 7) := by
    intro a ha b hb hab
    rw [← hchord k a ha b hb hab]
    unfold lcRefineChordFn lcCellRefMeta
    rw [List.getD_eq_getElem _ _ k.2]
    have hc3' : cs[k.1].ports.length = 3 := hc3
    simp only [hc3', ↓reduceIte]
    rfl
  by_contra hu
  have hnu : ∀ a ∈ cs[k].ports, a ≠ u := fun a ha h => hu (h ▸ ha)
  -- Two terminals off `v` with a common third terminal have the same chord, so the same label.
  have key : ∀ a1 ∈ cs[k].ports, ∀ a2 ∈ cs[k].ports, ∀ b ∈ cs[k].ports,
      a1 ≠ a2 → a1 ≠ b → a2 ≠ b → a1 ≠ v → a2 ≠ v → False := by
    intro a1 ha1 a2 ha2 b hb h12 h1b h2b h1v h2v
    have e1 := hev a1 ha1 b hb h1b
    have e2 := hev a2 ha2 b hb h2b
    simp only [hnu a1 ha1, hnu b hb, h1v, ↓reduceIte] at e1
    simp only [hnu a2 ha2, hnu b hb, h2v, ↓reduceIte] at e2
    have hfin : (refs k).chord a1 b = (refs k).chord a2 b := Fin.ext (e1.trans e2.symm)
    have hl1 := ((refs k).chord_lab a1 ha1 b hb h1b).1
    have hl2 := ((refs k).chord_lab a2 ha2 b hb h2b).1
    rw [hfin] at hl1
    exact h12 (Option.some.inj (hl1.symm.trans hl2))
  rcases List.length_eq_three.mp hc3 with ⟨p0, p1, p2, hp⟩
  have hnd' := hnd
  rw [hp] at hnd'
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd'
  obtain ⟨⟨h01, h02⟩, ⟨h12, _⟩⟩ := hnd'
  have hm0 : p0 ∈ cs[k].ports := by rw [hp]; simp
  have hm1 : p1 ∈ cs[k].ports := by rw [hp]; simp
  have hm2 : p2 ∈ cs[k].ports := by rw [hp]; simp
  by_cases h0 : p0 = v
  · exact key p1 hm1 p2 hm2 p0 hm0 h12 (Ne.symm h01) (Ne.symm h02)
      (fun h => h01 (h0.trans h.symm)) (fun h => h02 (h0.trans h.symm))
  · by_cases h1 : p1 = v
    · exact key p0 hm0 p2 hm2 p1 hm1 h02 h01 (Ne.symm h12) h0
        (fun h => h12 (h1.trans h.symm))
    · exact key p0 hm0 p1 hm1 p2 hm2 h01 h02 h12 h0 h1

/-- Each of the six chord words of a cell is at most a chord of two distinct terminals of the cell,
or at most the face `faceA` of the cell. The words are those of `lcRefineChordRow`: for two
terminals the two chords and four zeros, for three terminals the flags `base + 2` to `base + 11`
(all at most the chord from `u` to a terminal off `u` and `v`, which is `base + 11`), and otherwise
the face of the cell, which is also its `faceA`. -/
public theorem lpRefineChordTab_slot_le {F0 : ℕ} {M' : NodeMap} {cs : List Cell}
    (hnd : ∀ c ∈ cs, c.ports.Nodup)
    (refs : ∀ k : Fin cs.length, CellRefinement M' cs[k])
    (hchord : ∀ k : Fin cs.length, ∀ a ∈ cs[k].ports, ∀ b ∈ cs[k].ports, a ≠ b →
      lcRefineChordFn F0 M' cs cs.length k.1 a b = ((refs k).chord a b).1)
    {k s : ℕ} (hk : k < cs.length) (hs4 : 4 ≤ s) (hs10 : s < 10) :
    (∃ a ∈ (cs.getD k emptyCell).ports, ∃ b ∈ (cs.getD k emptyCell).ports, a ≠ b ∧
      (lcRefineChordTabDet F0 M' cs cs.length).getD (10 * k + s) 0 ≤
        lcRefineChordFn F0 M' cs cs.length k a b) ∨
    (lcRefineChordTabDet F0 M' cs cs.length).getD (10 * k + s) 0 ≤
      (lcRefineFaceAs F0 M' cs cs.length).getD k 0 := by
  rw [lcRefineChordTabDet_slot F0 M' cs cs.length hk hs10]
  have hne : decide (k = cs.length) = false := by simp; wr_omega
  have hfa : (lcRefineFaceAs F0 M' cs cs.length).getD k 0 =
      (lcCellRefMeta M' (cs.getD k emptyCell) (lcRefineCellBase F0 cs cs.length k)).1 := by
    unfold lcRefineFaceAs
    rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map, List.getElem_range]
    simp only [show ¬ (k = cs.length) by wr_omega, ↓reduceIte]
  have hcf : ∀ a b, lcRefineChordFn F0 M' cs cs.length k a b =
      (lcCellRefMeta M' (cs.getD k emptyCell) (lcRefineCellBase F0 cs cs.length k)).2.2 a b :=
    fun _ _ => rfl
  rw [hne, hfa]
  simp only [hcf]
  have hget : cs.getD k emptyCell = cs[k] := List.getD_eq_getElem _ _ hk
  rw [hget]
  wr_set c := cs[k] with hc
  wr_set base := lcRefineCellBase F0 cs cs.length k
  have hndc : c.ports.Nodup := hnd c (List.getElem_mem hk)
  by_cases hc2 : c.ports.length = 2
  · rcases List.length_eq_two.mp hc2 with ⟨p0, p1, hp⟩
    have h01 : p0 ≠ p1 := by rw [hp] at hndc; simpa using hndc
    have hm0 : p0 ∈ c.ports := by rw [hp]; simp
    have hm1 : p1 ∈ c.ports := by rw [hp]; simp
    have hrow : lcRefineChordRow M' c false base =
        [2, p0, p1, 0, if p0 = M'.labN base - 1 then base else base + 1,
          if p1 = M'.labN base - 1 then base else base + 1, 0, 0, 0, 0] := by
      unfold lcRefineChordRow; simp [hp]
    have hmeta : ∀ a b, (lcCellRefMeta M' c base).2.2 a b =
        if a = M'.labN base - 1 then base else base + 1 := by
      intro a b; unfold lcCellRefMeta; simp [hc2]
    left
    rw [hrow]
    interval_cases s
    · exact ⟨p0, hm0, p1, hm1, h01, by rw [hmeta]; simp⟩
    · exact ⟨p1, hm1, p0, hm0, h01.symm, by rw [hmeta]; simp⟩
    all_goals exact ⟨p0, hm0, p1, hm1, h01, by simp⟩
  · by_cases hc3 : c.ports.length = 3
    · left
      have hu : M'.labN (base + 2) - 1 ∈ c.ports :=
        lpRefine3_u_mem refs hchord ⟨k, hk⟩ hndc hc3
      obtain ⟨b, hb, hbu, hbv⟩ : ∃ b ∈ c.ports, b ≠ M'.labN (base + 2) - 1 ∧
          b ≠ M'.labN (base + 6) - 1 := by
        rcases List.length_eq_three.mp hc3 with ⟨p0, p1, p2, hp⟩
        have hnd' := hndc
        rw [hp] at hnd'
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd'
        obtain ⟨⟨h01, h02⟩, ⟨h12, _⟩⟩ := hnd'
        rw [hp]
        simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
        wr_omega
      have hval : (lcCellRefMeta M' c base).2.2 (M'.labN (base + 2) - 1) b = base + 11 := by
        unfold lcCellRefMeta; simp [hc3, hbv]
      have hrow : lcRefineChordRow M' c false base =
          [3, M'.labN (base + 2) - 1, M'.labN (base + 6) - 1, M'.labN (base + 10) - 1,
            base + 2, base + 3, base + 6, base + 7, base + 10, base + 11] := by
        unfold lcRefineChordRow; simp [hc3]
      refine ⟨M'.labN (base + 2) - 1, hu, b, hb, Ne.symm hbu, ?_⟩
      rw [hrow, hval]
      interval_cases s <;> simp
    · right
      have hrow : lcRefineChordRow M' c false base =
          [0, 0, 0, 0, c.face, c.face, c.face, c.face, c.face, c.face] := by
        unfold lcRefineChordRow; simp [hc2, hc3]
      have hmeta : (lcCellRefMeta M' c base).1 = c.face := by
        unfold lcCellRefMeta; simp [hc2, hc3]
      rw [hrow, hmeta]
      interval_cases s <;> simp

end MinorDecomp
