module

public import MinorDecomp.Nest.Lemma107LetterHandleNodup
public import MinorDecomp.Nest.Lemma107LetterHandleRing
public import MinorDecomp.Nest.Lemma107LetterCrossRing
import MinorDecomp.Wram.FastArithHook

/-!
# The cycle of the eight pieces of a handle band exists

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) pastes the eight pieces of a
handle band into the prism over an octagon. Here we show that the cycle `Chords.PieceRing` exists
(`Chords.pieceRing_exists`). This is the crosscap's `Chords.pieceRing_exists` with eight pieces.

The prism needs that two pieces share only labels of the octagon side of the first, and that a
piece shares with the prism only labels of its octagon side.

* Two pieces of one source: they are never next to each other in the cycle, so their octagon sides
  hold disjoint parts of the labels of the prism (`quad_count_*`). So their cuts have disjoint
  labels, and their kept sides are disjoint (`LetterChord.kept_disj`).
* A piece of the annulus and a piece of a rectangle: a node of both sources is on `Ω_g`, and on
  the rectangle it is on a boundary. A label of the hole or of a cap off a cut is on the far side of
  the cut (`LetterChord.not_kept_of_Ω`).
* Pieces of the two rectangles share no node, since the rectangles are disjoint.
-/

namespace MinorDecomp

@[expose] public section

/-- The flags of the eight pieces of a handle. -/
def letterHandleG {Ma MA MB : NodeMap} {fa : Fin Ma.F} {fA : Fin MA.F} {fB : Fin MB.F}
    {Ωa ΩA ΩB : List ℕ} {W1 : LetterChord Ma fa Ωa} {SB1 : LetterChord MB fB ΩB}
    {W4 : LetterChord Ma fa Ωa} {SA1 : LetterChord MA fA ΩA} {W3 : LetterChord Ma fa Ωa}
    {SB2 : LetterChord MB fB ΩB} {W2 : LetterChord Ma fa Ωa} {SA2 : LetterChord MA fA ΩA}
    (g0 : Fin W1.piece.F) (g1 : Fin SB1.piece.F) (g2 : Fin W4.piece.F) (g3 : Fin SA1.piece.F)
    (g4 : Fin W3.piece.F) (g5 : Fin SB2.piece.F) (g6 : Fin W2.piece.F) (g7 : Fin SA2.piece.F) :
    (i : Fin 8) → Fin (letterHandleCh W1 SB1 W4 SA1 W3 SB2 W2 SA2 i).piece.F
  | ⟨0, _⟩ => g0
  | ⟨1, _⟩ => g1
  | ⟨2, _⟩ => g2
  | ⟨3, _⟩ => g3
  | ⟨4, _⟩ => g4
  | ⟨5, _⟩ => g5
  | ⟨6, _⟩ => g6
  | ⟨7, _⟩ => g7

/-- **The cycle skeleton with eight pieces, from its labels.** The prism over an octagon whose
labels are distinct is a valid sphere. Its labels are those of `L`, every flag is labelled, the
opening and the outside face are not joined by an edge, and the face of piece `i` reads its
octagon side. -/
theorem LetterRingLabels.skeleton8 (L : LetterRingLabels 8) (hL : L.all.Nodup)
    (hsc : L.sc = letterNext8) :
    ∃ (B : NodeMap) (fs : Fin 10 → Fin B.F), B.IsValid ∧ B.eulerChar = 2 ∧
      (∀ v, B.IsNode v ↔ v ∈ L.all) ∧ (∀ i, B.IsSimpleFace (fs i)) ∧
      (∀ i j, B.SameFace (fs i) (fs j) → i = j) ∧ (∀ z, ∃ i, B.SameFace (fs i) z) ∧
      (∀ z, ∃ v, B.lab z = some v) ∧
      (∀ a, B.SameFace (fs 0) a → ¬ B.SameFace (fs 1) (B.t2 a)) ∧
      B.faceLabs (fs 0) = ([L.a 0] ++ L.inI 0 ++ [L.a 1] ++ L.inI 1 ++ [L.a 2] ++ L.inI 2 ++
        [L.a 3] ++ L.inI 3 ++ [L.a 4] ++ L.inI 4 ++ [L.a 5] ++ L.inI 5 ++ [L.a 6] ++ L.inI 6 ++
        [L.a 7] ++ L.inI 7).map some ∧
      B.faceLabs (fs 1) = ([L.b 0] ++ L.inO 0 ++ [L.b 1] ++ L.inO 1 ++ [L.b 2] ++ L.inO 2 ++
        [L.b 3] ++ L.inO 3 ++ [L.b 4] ++ L.inO 4 ++ [L.b 5] ++ L.inO 5 ++ [L.b 6] ++ L.inO 6 ++
        [L.b 7] ++ L.inO 7).map some ∧
      ∀ i : Fin 8, B.faceLabs (fs ⟨i.1 + 2, by wr_omega⟩) = (L.quad i).map some := by
  have h8 : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  have hall : L.all = [L.a 0, L.a 1, L.a 2, L.a 3, L.a 4, L.a 5, L.a 6, L.a 7, L.b 0, L.b 1,
      L.b 2, L.b 3, L.b 4, L.b 5, L.b 6, L.b 7] ++ L.inI 0 ++ L.inI 1 ++ L.inI 2 ++ L.inI 3 ++
      L.inI 4 ++ L.inI 5 ++ L.inI 6 ++ L.inI 7 ++ L.inO 0 ++ L.inO 1 ++ L.inO 2 ++ L.inO 3 ++
      L.inO 4 ++ L.inO 5 ++ L.inO 6 ++ L.inO 7 ++ L.inR 0 ++ L.inR 1 ++ L.inR 2 ++ L.inR 3 ++
      L.inR 4 ++ L.inR 5 ++ L.inR 6 ++ L.inR 7 := by
    simp only [LetterRingLabels.all, h8, List.map_cons, List.map_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.append_assoc]
  have hnd := hL
  rw [hall] at hL
  obtain ⟨B, fs, hB, hBχ, hnode, hsimple, hne, hcover, h0, h1, q0, q1, q2, q3, q4, q5, q6, q7⟩ :=
    letterRing8Skeleton (L.a 0) (L.a 1) (L.a 2) (L.a 3) (L.a 4) (L.a 5) (L.a 6) (L.a 7)
      (L.b 0) (L.b 1) (L.b 2) (L.b 3) (L.b 4) (L.b 5) (L.b 6) (L.b 7)
      (L.inI 0) (L.inI 1) (L.inI 2) (L.inI 3) (L.inI 4) (L.inI 5) (L.inI 6) (L.inI 7)
      (L.inO 0) (L.inO 1) (L.inO 2) (L.inO 3) (L.inO 4) (L.inO 5) (L.inO 6) (L.inO 7)
      (L.inR 0) (L.inR 1) (L.inR 2) (L.inR 3) (L.inR 4) (L.inR 5) (L.inR 6) (L.inR 7) hL
  have hlabs : ∀ i, ∃ l : List ℕ, B.faceLabs (fs i) = l.map some := by
    intro i
    fin_cases i
    exacts [⟨_, h0⟩, ⟨_, h1⟩, ⟨_, q0⟩, ⟨_, q1⟩, ⟨_, q2⟩, ⟨_, q3⟩, ⟨_, q4⟩, ⟨_, q5⟩, ⟨_, q6⟩,
      ⟨_, q7⟩]
  refine ⟨B, fs, hB, hBχ, fun v => by rw [hnode, hall], hsimple, hne, hcover, ?_, ?_, h0, h1, ?_⟩
  · intro z
    obtain ⟨i, hi⟩ := hcover z
    obtain ⟨l, hl⟩ := hlabs i
    obtain ⟨v, -, hv⟩ := letterLab_of_sameFace hB hl hi
    exact ⟨v, hv⟩
  · -- A flag of the opening is labelled by an inner label, and its `t2` has the same label.
    intro a ha hb
    obtain ⟨u, hu, hlu⟩ := letterLab_of_sameFace hB h0 ha
    obtain ⟨w, hw, hlw⟩ := letterLab_of_sameFace hB h1 hb
    rw [(hB.2.1 a).2, hlu, Option.some.injEq] at hlw
    subst hlw
    have hout : L.IsOut u := by
      simp only [List.mem_append, List.mem_singleton, or_assoc] at hw
      rcases hw with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      exacts [⟨0, Or.inl h⟩, ⟨0, Or.inr h⟩, ⟨1, Or.inl h⟩, ⟨1, Or.inr h⟩, ⟨2, Or.inl h⟩, ⟨2, Or.inr
          h⟩,
        ⟨3, Or.inl h⟩, ⟨3, Or.inr h⟩, ⟨4, Or.inl h⟩, ⟨4, Or.inr h⟩, ⟨5, Or.inl h⟩, ⟨5, Or.inr h⟩,
        ⟨6, Or.inl h⟩, ⟨6, Or.inr h⟩, ⟨7, Or.inl h⟩, ⟨7, Or.inr h⟩]
    simp only [List.mem_append, List.mem_singleton, or_assoc] at hu
    rcases hu with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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
  · intro i
    fin_cases i
    · rw [LetterRingLabels.quad, hsc]; exact q0
    · rw [LetterRingLabels.quad, hsc]; exact q1
    · rw [LetterRingLabels.quad, hsc]; exact q2
    · rw [LetterRingLabels.quad, hsc]; exact q3
    · rw [LetterRingLabels.quad, hsc]; exact q4
    · rw [LetterRingLabels.quad, hsc]; exact q5
    · rw [LetterRingLabels.quad, hsc]; exact q6
    · rw [LetterRingLabels.quad, hsc]; exact q7

namespace LetterHandleSetup

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g : ℕ} {P_paths : Fin 2 → Fin mP → Path} {radX₀ radY₀ : Fin 2 → Fin mP → Path}
  {radG : Fin g → Path}
  (su : LetterHandleSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG)

/-! ## The nodes of the three sources -/

/-- A node of the refined annulus lies outside `C_g`. -/
theorem MA_out {v : ℕ} (h : su.msA.M'.IsNode v) :
    v ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).verts :=
  su.ext.rc.hM_out_nodes v (((letterAnnulus_props su.ext.rc su.msA).2.2.2.1 v).mp h)

/-- A node of the refined rectangle of family `φ` is pushed from its strip, and on `Ω_g` it is on
a boundary. -/
theorem MR_in {φ : Fin 2} {v : ℕ} (h : (su.msR φ).M'.IsNode v) :
    su.IsInR φ v ∧ (v ∈ su.ext.rc.Ω_g → v ∈ su.Xb φ ∨ v ∈ su.Yb φ) := by
  obtain ⟨u, hu, rfl⟩ :=
    ((letterRect_props su.ext.rc (su.prep.rect φ) (su.msR φ)).2.2.2.1 _).mp h
  refine ⟨⟨u, (su.prep.rect φ).hV_sub_st ((su.prep.rect φ).hnodes_sub u hu), rfl⟩,
    fun hΩ => ?_⟩
  have hb := (rectMapLift_props su.ext.rc (su.prep.rect φ)).2.2.2.2.2.2.2.2.1 u hu hΩ
  simp only [List.mem_append, List.mem_singleton] at hb
  rcases hb with ((((hx | hx) | hx) | hy) | hy) | hy
  · left; simp [Xb, hx]
  · left; simp only [Xb, List.mem_append]; exact Or.inl (Or.inr hx)
  · left; simp [Xb, hx]
  · right; simp [Yb, hy]
  · right; simp only [Yb, List.mem_append]; exact Or.inl (Or.inr hy)
  · right; simp [Yb, hy]

/-- A node of the annulus and of a rectangle is a label of the hole. -/
theorem AR_Ωc {φ : Fin 2} {v : ℕ} (hA : su.msA.M'.IsNode v) (hR' : (su.msR φ).M'.IsNode v) :
    v ∈ su.Ωc :=
  su.mem_Ωc.mpr (su.inOut (su.MR_in hR').1.isIn.inner (su.MA_out hA))

/-- A node of the annulus and of the rectangle of `φ` is a label of the cap of `φ`. -/
theorem AR_Λ {φ : Fin 2} {v : ℕ} (hA : su.msA.M'.IsNode v) (hR' : (su.msR φ).M'.IsNode v) :
    v ∈ su.Λ φ := by
  rcases (su.MR_in hR').2 (su.mem_Ωc.mp (su.AR_Ωc hA hR')) with h | h
  · simp only [Λ, List.mem_append]; exact Or.inl (Or.inl (Or.inl h))
  · simp only [Λ, List.mem_append]; exact Or.inl (Or.inr h)

/-- The two rectangles share no node. -/
theorem RR {v : ℕ} (h0 : (su.msR 0).M'.IsNode v) (h1 : (su.msR 1).M'.IsNode v) : False :=
  su.IsInR_disj (su.MR_in h0).1 (su.MR_in h1).1

namespace Chords

variable {su} (ch : su.Chords)

/-! ## The octagon sides of two pieces of one source are disjoint -/

/-- Two lists whose counts are those of two disjoint parts of a list without repeats share no
element. -/
theorem letter_disj_of_count {l₁ l₂ q₁ q₂ all : List ℕ} (h₁ : ∀ x, l₁.count x = q₁.count x)
    (h₂ : ∀ x, l₂.count x = q₂.count x) (hq : ∀ x, q₁.count x + q₂.count x ≤ all.count x)
    (hall : all.Nodup) : ∀ v ∈ l₂, v ∉ l₁ := fun v h2 h1 => by
  have hc := List.nodup_iff_count_le_one.mp hall v
  have := hq v
  have := List.count_pos_iff.mpr h1
  have := List.count_pos_iff.mpr h2
  rw [h₁] at *
  rw [h₂] at *
  wr_omega

theorem quad_count_02 (x : ℕ) :
    (ch.labels.quad 0).count x + (ch.labels.quad 2).count x ≤ ch.labels.all.count x := by
  rw [labels_all]
  simp only [LetterRingLabels.quad, labels, letterNext8, letterFin8, List.count_append,
    List.count_reverse, List.count_cons, List.count_nil]
  wr_omega

theorem quad_count_04 (x : ℕ) :
    (ch.labels.quad 0).count x + (ch.labels.quad 4).count x ≤ ch.labels.all.count x := by
  rw [labels_all]
  simp only [LetterRingLabels.quad, labels, letterNext8, letterFin8, List.count_append,
    List.count_reverse, List.count_cons, List.count_nil]
  wr_omega

theorem quad_count_06 (x : ℕ) :
    (ch.labels.quad 0).count x + (ch.labels.quad 6).count x ≤ ch.labels.all.count x := by
  rw [labels_all]
  simp only [LetterRingLabels.quad, labels, letterNext8, letterFin8, List.count_append,
    List.count_reverse, List.count_cons, List.count_nil]
  wr_omega

theorem quad_count_24 (x : ℕ) :
    (ch.labels.quad 2).count x + (ch.labels.quad 4).count x ≤ ch.labels.all.count x := by
  rw [labels_all]
  simp only [LetterRingLabels.quad, labels, letterNext8, letterFin8, List.count_append,
    List.count_reverse, List.count_cons, List.count_nil]
  wr_omega

theorem quad_count_26 (x : ℕ) :
    (ch.labels.quad 2).count x + (ch.labels.quad 6).count x ≤ ch.labels.all.count x := by
  rw [labels_all]
  simp only [LetterRingLabels.quad, labels, letterNext8, letterFin8, List.count_append,
    List.count_reverse, List.count_cons, List.count_nil]
  wr_omega

theorem quad_count_46 (x : ℕ) :
    (ch.labels.quad 4).count x + (ch.labels.quad 6).count x ≤ ch.labels.all.count x := by
  rw [labels_all]
  simp only [LetterRingLabels.quad, labels, letterNext8, letterFin8, List.count_append,
    List.count_reverse, List.count_cons, List.count_nil]
  wr_omega

theorem quad_count_15 (x : ℕ) :
    (ch.labels.quad 1).count x + (ch.labels.quad 5).count x ≤ ch.labels.all.count x := by
  rw [labels_all]
  simp only [LetterRingLabels.quad, labels, letterNext8, letterFin8, List.count_append,
    List.count_reverse, List.count_cons, List.count_nil]
  wr_omega

theorem quad_count_37 (x : ℕ) :
    (ch.labels.quad 3).count x + (ch.labels.quad 7).count x ≤ ch.labels.all.count x := by
  rw [labels_all]
  simp only [LetterRingLabels.quad, labels, letterNext8, letterFin8, List.count_append,
    List.count_reverse, List.count_cons, List.count_nil]
  wr_omega

/-- The eight octagon sides hold every label of the prism. -/
theorem quad_cover (x : ℕ) : ch.labels.all.count x ≤ (ch.labels.quad 0).count x +
    (ch.labels.quad 1).count x + (ch.labels.quad 2).count x + (ch.labels.quad 3).count x +
    (ch.labels.quad 4).count x + (ch.labels.quad 5).count x + (ch.labels.quad 6).count x +
    (ch.labels.quad 7).count x := by
  rw [labels_all]
  simp only [LetterRingLabels.quad, labels, letterNext8, letterFin8, List.count_append,
    List.count_reverse, List.count_cons, List.count_nil]
  wr_omega

theorem count_0 (x : ℕ) : ch.W1.ν.count x = (ch.labels.quad 0).count x := by
  obtain ⟨r, h⟩ := ch.quad0_eq
  rw [h, (List.rotate_perm _ _).count_eq]

theorem count_1 (x : ℕ) : (ch.S1 1).ν.count x = (ch.labels.quad 1).count x := by
  obtain ⟨r, h⟩ := ch.quad1_eq
  rw [h, List.count_reverse, (List.rotate_perm _ _).count_eq, (List.rotate_perm _ _).count_eq]

theorem count_2 (x : ℕ) : ch.W4.ν.count x = (ch.labels.quad 2).count x := by
  obtain ⟨r, h⟩ := ch.quad2_eq
  rw [h, (List.rotate_perm _ _).count_eq]

theorem count_3 (x : ℕ) : (ch.S1 0).ν.count x = (ch.labels.quad 3).count x := by
  obtain ⟨r, h⟩ := ch.quad3_eq
  rw [h, List.count_reverse, (List.rotate_perm _ _).count_eq, (List.rotate_perm _ _).count_eq]

theorem count_4 (x : ℕ) : ch.W3.ν.count x = (ch.labels.quad 4).count x := by
  obtain ⟨r, h⟩ := ch.quad4_eq
  rw [h, (List.rotate_perm _ _).count_eq]

theorem count_5 (x : ℕ) : (ch.S2 1).ν.count x = (ch.labels.quad 5).count x := by
  obtain ⟨r, h⟩ := ch.quad5_eq
  rw [h, List.count_reverse, (List.rotate_perm _ _).count_eq, (List.rotate_perm _ _).count_eq]

theorem count_6 (x : ℕ) : ch.W2.ν.count x = (ch.labels.quad 6).count x := by
  obtain ⟨r, h⟩ := ch.quad6_eq
  rw [h, (List.rotate_perm _ _).count_eq]

theorem count_7 (x : ℕ) : (ch.S2 0).ν.count x = (ch.labels.quad 7).count x := by
  obtain ⟨r, h⟩ := ch.quad7_eq
  rw [h, List.count_reverse, (List.rotate_perm _ _).count_eq, (List.rotate_perm _ _).count_eq]

theorem mem_quad0 {v : ℕ} : v ∈ ch.labels.quad 0 ↔ v ∈ ch.W1.ν := by
  rw [← List.count_pos_iff, ← List.count_pos_iff, count_0]

theorem mem_quad1 {v : ℕ} : v ∈ ch.labels.quad 1 ↔ v ∈ (ch.S1 1).ν := by
  rw [← List.count_pos_iff, ← List.count_pos_iff, count_1]

theorem mem_quad2 {v : ℕ} : v ∈ ch.labels.quad 2 ↔ v ∈ ch.W4.ν := by
  rw [← List.count_pos_iff, ← List.count_pos_iff, count_2]

theorem mem_quad3 {v : ℕ} : v ∈ ch.labels.quad 3 ↔ v ∈ (ch.S1 0).ν := by
  rw [← List.count_pos_iff, ← List.count_pos_iff, count_3]

theorem mem_quad4 {v : ℕ} : v ∈ ch.labels.quad 4 ↔ v ∈ ch.W3.ν := by
  rw [← List.count_pos_iff, ← List.count_pos_iff, count_4]

theorem mem_quad5 {v : ℕ} : v ∈ ch.labels.quad 5 ↔ v ∈ (ch.S2 1).ν := by
  rw [← List.count_pos_iff, ← List.count_pos_iff, count_5]

theorem mem_quad6 {v : ℕ} : v ∈ ch.labels.quad 6 ↔ v ∈ ch.W2.ν := by
  rw [← List.count_pos_iff, ← List.count_pos_iff, count_6]

theorem mem_quad7 {v : ℕ} : v ∈ ch.labels.quad 7 ↔ v ∈ (ch.S2 0).ν := by
  rw [← List.count_pos_iff, ← List.count_pos_iff, count_7]

theorem ν_disj_0_2 : ∀ v ∈ ch.W4.ν, v ∉ ch.W1.ν :=
  letter_disj_of_count ch.count_0 ch.count_2 (ch.quad_count_02) ch.labels_nodup

theorem ν_disj_0_4 : ∀ v ∈ ch.W3.ν, v ∉ ch.W1.ν :=
  letter_disj_of_count ch.count_0 ch.count_4 (ch.quad_count_04) ch.labels_nodup

theorem ν_disj_0_6 : ∀ v ∈ ch.W2.ν, v ∉ ch.W1.ν :=
  letter_disj_of_count ch.count_0 ch.count_6 (ch.quad_count_06) ch.labels_nodup

theorem ν_disj_1_5 : ∀ v ∈ (ch.S2 1).ν, v ∉ (ch.S1 1).ν :=
  letter_disj_of_count ch.count_1 ch.count_5 (ch.quad_count_15) ch.labels_nodup

theorem ν_disj_2_0 : ∀ v ∈ ch.W1.ν, v ∉ ch.W4.ν :=
  letter_disj_of_count ch.count_2 ch.count_0 (fun x => (Nat.add_comm _ _).trans_le
      (ch.quad_count_02 x)) ch.labels_nodup

theorem ν_disj_2_4 : ∀ v ∈ ch.W3.ν, v ∉ ch.W4.ν :=
  letter_disj_of_count ch.count_2 ch.count_4 (ch.quad_count_24) ch.labels_nodup

theorem ν_disj_2_6 : ∀ v ∈ ch.W2.ν, v ∉ ch.W4.ν :=
  letter_disj_of_count ch.count_2 ch.count_6 (ch.quad_count_26) ch.labels_nodup

theorem ν_disj_3_7 : ∀ v ∈ (ch.S2 0).ν, v ∉ (ch.S1 0).ν :=
  letter_disj_of_count ch.count_3 ch.count_7 (ch.quad_count_37) ch.labels_nodup

theorem ν_disj_4_0 : ∀ v ∈ ch.W1.ν, v ∉ ch.W3.ν :=
  letter_disj_of_count ch.count_4 ch.count_0 (fun x => (Nat.add_comm _ _).trans_le
      (ch.quad_count_04 x)) ch.labels_nodup

theorem ν_disj_4_2 : ∀ v ∈ ch.W4.ν, v ∉ ch.W3.ν :=
  letter_disj_of_count ch.count_4 ch.count_2 (fun x => (Nat.add_comm _ _).trans_le
      (ch.quad_count_24 x)) ch.labels_nodup

theorem ν_disj_4_6 : ∀ v ∈ ch.W2.ν, v ∉ ch.W3.ν :=
  letter_disj_of_count ch.count_4 ch.count_6 (ch.quad_count_46) ch.labels_nodup

theorem ν_disj_5_1 : ∀ v ∈ (ch.S1 1).ν, v ∉ (ch.S2 1).ν :=
  letter_disj_of_count ch.count_5 ch.count_1 (fun x => (Nat.add_comm _ _).trans_le
      (ch.quad_count_15 x)) ch.labels_nodup

theorem ν_disj_6_0 : ∀ v ∈ ch.W1.ν, v ∉ ch.W2.ν :=
  letter_disj_of_count ch.count_6 ch.count_0 (fun x => (Nat.add_comm _ _).trans_le
      (ch.quad_count_06 x)) ch.labels_nodup

theorem ν_disj_6_2 : ∀ v ∈ ch.W4.ν, v ∉ ch.W2.ν :=
  letter_disj_of_count ch.count_6 ch.count_2 (fun x => (Nat.add_comm _ _).trans_le
      (ch.quad_count_26 x)) ch.labels_nodup

theorem ν_disj_6_4 : ∀ v ∈ ch.W3.ν, v ∉ ch.W2.ν :=
  letter_disj_of_count ch.count_6 ch.count_4 (fun x => (Nat.add_comm _ _).trans_le
      (ch.quad_count_46 x)) ch.labels_nodup

theorem ν_disj_7_3 : ∀ v ∈ (ch.S1 0).ν, v ∉ (ch.S2 0).ν :=
  letter_disj_of_count ch.count_7 ch.count_3 (fun x => (Nat.add_comm _ _).trans_le
      (ch.quad_count_37 x)) ch.labels_nodup

/-- Every label of the prism is on one of the eight cuts. -/
theorem mem_cut {v : ℕ} (hv : v ∈ ch.labels.all) :
    v ∈ ch.W1.ν ∨ v ∈ (ch.S1 1).ν ∨ v ∈ ch.W4.ν ∨ v ∈ (ch.S1 0).ν ∨
    v ∈ ch.W3.ν ∨ v ∈ (ch.S2 1).ν ∨ v ∈ ch.W2.ν ∨ v ∈ (ch.S2 0).ν := by
  have h := List.count_pos_iff.mpr hv
  have hc := ch.quad_cover v
  rw [← mem_quad0, ← mem_quad1, ← mem_quad2, ← mem_quad3, ← mem_quad4, ← mem_quad5, ← mem_quad6, ←
      mem_quad7,
    ← List.count_pos_iff, ← List.count_pos_iff, ← List.count_pos_iff, ← List.count_pos_iff,
    ← List.count_pos_iff, ← List.count_pos_iff, ← List.count_pos_iff, ← List.count_pos_iff]
  wr_omega

/-! ## Nodes shared by two pieces -/

/-- A node of an annulus piece that is a node of a rectangle is on the cut. -/
theorem W_cross (W : LetterChord su.msA.M'.toNodeMap su.fa su.Ωc) {φ : Fin 2} {v : ℕ}
    (h : W.piece.IsNode v) (hR' : (su.msR φ).M'.IsNode v) : v ∈ W.ν :=
  W.mem_ν_of_Ω h (su.AR_Ωc (W.node_of_piece h) hR')

/-- A node of a piece of a rectangle that is a node of the annulus is on the cut. -/
theorem S_cross {φ : Fin 2} (Sc : LetterChord (su.msR φ).M'.toNodeMap (su.fr φ) (su.Λ φ))
    {v : ℕ} (h : Sc.piece.IsNode v) (hA : su.msA.M'.IsNode v) : v ∈ Sc.ν :=
  Sc.mem_ν_of_Ω h (su.AR_Λ hA (Sc.node_of_piece h))

theorem nodesB_0 {v : ℕ} (hv : v ∈ ch.labels.all) (h : ch.W1.piece.IsNode v) :
    v ∈ ch.W1.ν := by
  rcases ch.mem_cut hv with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
  · exact h1
  · exact W_cross ch.W1 h ((ch.S1 1).src_node_of_ν h1)
  · exact ch.W1.mem_ν_of_other ch.W4 ch.ν_disj_0_2 h h1
  · exact W_cross ch.W1 h ((ch.S1 0).src_node_of_ν h1)
  · exact ch.W1.mem_ν_of_other ch.W3 ch.ν_disj_0_4 h h1
  · exact W_cross ch.W1 h ((ch.S2 1).src_node_of_ν h1)
  · exact ch.W1.mem_ν_of_other ch.W2 ch.ν_disj_0_6 h h1
  · exact W_cross ch.W1 h ((ch.S2 0).src_node_of_ν h1)

theorem nodesB_1 {v : ℕ} (hv : v ∈ ch.labels.all) (h : (ch.S1 1).piece.IsNode v) :
    v ∈ (ch.S1 1).ν := by
  rcases ch.mem_cut hv with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
  · exact S_cross (ch.S1 1) h (ch.W1.src_node_of_ν h1)
  · exact h1
  · exact S_cross (ch.S1 1) h (ch.W4.src_node_of_ν h1)
  · exact (su.RR ((ch.S1 0).src_node_of_ν h1) ((ch.S1 1).node_of_piece h)).elim
  · exact S_cross (ch.S1 1) h (ch.W3.src_node_of_ν h1)
  · exact (ch.S1 1).mem_ν_of_other (ch.S2 1) ch.ν_disj_1_5 h h1
  · exact S_cross (ch.S1 1) h (ch.W2.src_node_of_ν h1)
  · exact (su.RR ((ch.S2 0).src_node_of_ν h1) ((ch.S1 1).node_of_piece h)).elim

theorem nodesB_2 {v : ℕ} (hv : v ∈ ch.labels.all) (h : ch.W4.piece.IsNode v) :
    v ∈ ch.W4.ν := by
  rcases ch.mem_cut hv with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
  · exact ch.W4.mem_ν_of_other ch.W1 ch.ν_disj_2_0 h h1
  · exact W_cross ch.W4 h ((ch.S1 1).src_node_of_ν h1)
  · exact h1
  · exact W_cross ch.W4 h ((ch.S1 0).src_node_of_ν h1)
  · exact ch.W4.mem_ν_of_other ch.W3 ch.ν_disj_2_4 h h1
  · exact W_cross ch.W4 h ((ch.S2 1).src_node_of_ν h1)
  · exact ch.W4.mem_ν_of_other ch.W2 ch.ν_disj_2_6 h h1
  · exact W_cross ch.W4 h ((ch.S2 0).src_node_of_ν h1)

theorem nodesB_3 {v : ℕ} (hv : v ∈ ch.labels.all) (h : (ch.S1 0).piece.IsNode v) :
    v ∈ (ch.S1 0).ν := by
  rcases ch.mem_cut hv with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
  · exact S_cross (ch.S1 0) h (ch.W1.src_node_of_ν h1)
  · exact (su.RR ((ch.S1 0).node_of_piece h) ((ch.S1 1).src_node_of_ν h1)).elim
  · exact S_cross (ch.S1 0) h (ch.W4.src_node_of_ν h1)
  · exact h1
  · exact S_cross (ch.S1 0) h (ch.W3.src_node_of_ν h1)
  · exact (su.RR ((ch.S1 0).node_of_piece h) ((ch.S2 1).src_node_of_ν h1)).elim
  · exact S_cross (ch.S1 0) h (ch.W2.src_node_of_ν h1)
  · exact (ch.S1 0).mem_ν_of_other (ch.S2 0) ch.ν_disj_3_7 h h1

theorem nodesB_4 {v : ℕ} (hv : v ∈ ch.labels.all) (h : ch.W3.piece.IsNode v) :
    v ∈ ch.W3.ν := by
  rcases ch.mem_cut hv with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
  · exact ch.W3.mem_ν_of_other ch.W1 ch.ν_disj_4_0 h h1
  · exact W_cross ch.W3 h ((ch.S1 1).src_node_of_ν h1)
  · exact ch.W3.mem_ν_of_other ch.W4 ch.ν_disj_4_2 h h1
  · exact W_cross ch.W3 h ((ch.S1 0).src_node_of_ν h1)
  · exact h1
  · exact W_cross ch.W3 h ((ch.S2 1).src_node_of_ν h1)
  · exact ch.W3.mem_ν_of_other ch.W2 ch.ν_disj_4_6 h h1
  · exact W_cross ch.W3 h ((ch.S2 0).src_node_of_ν h1)

theorem nodesB_5 {v : ℕ} (hv : v ∈ ch.labels.all) (h : (ch.S2 1).piece.IsNode v) :
    v ∈ (ch.S2 1).ν := by
  rcases ch.mem_cut hv with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
  · exact S_cross (ch.S2 1) h (ch.W1.src_node_of_ν h1)
  · exact (ch.S2 1).mem_ν_of_other (ch.S1 1) ch.ν_disj_5_1 h h1
  · exact S_cross (ch.S2 1) h (ch.W4.src_node_of_ν h1)
  · exact (su.RR ((ch.S1 0).src_node_of_ν h1) ((ch.S2 1).node_of_piece h)).elim
  · exact S_cross (ch.S2 1) h (ch.W3.src_node_of_ν h1)
  · exact h1
  · exact S_cross (ch.S2 1) h (ch.W2.src_node_of_ν h1)
  · exact (su.RR ((ch.S2 0).src_node_of_ν h1) ((ch.S2 1).node_of_piece h)).elim

theorem nodesB_6 {v : ℕ} (hv : v ∈ ch.labels.all) (h : ch.W2.piece.IsNode v) :
    v ∈ ch.W2.ν := by
  rcases ch.mem_cut hv with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
  · exact ch.W2.mem_ν_of_other ch.W1 ch.ν_disj_6_0 h h1
  · exact W_cross ch.W2 h ((ch.S1 1).src_node_of_ν h1)
  · exact ch.W2.mem_ν_of_other ch.W4 ch.ν_disj_6_2 h h1
  · exact W_cross ch.W2 h ((ch.S1 0).src_node_of_ν h1)
  · exact ch.W2.mem_ν_of_other ch.W3 ch.ν_disj_6_4 h h1
  · exact W_cross ch.W2 h ((ch.S2 1).src_node_of_ν h1)
  · exact h1
  · exact W_cross ch.W2 h ((ch.S2 0).src_node_of_ν h1)

theorem nodesB_7 {v : ℕ} (hv : v ∈ ch.labels.all) (h : (ch.S2 0).piece.IsNode v) :
    v ∈ (ch.S2 0).ν := by
  rcases ch.mem_cut hv with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
  · exact S_cross (ch.S2 0) h (ch.W1.src_node_of_ν h1)
  · exact (su.RR ((ch.S2 0).node_of_piece h) ((ch.S1 1).src_node_of_ν h1)).elim
  · exact S_cross (ch.S2 0) h (ch.W4.src_node_of_ν h1)
  · exact (ch.S2 0).mem_ν_of_other (ch.S1 0) ch.ν_disj_7_3 h h1
  · exact S_cross (ch.S2 0) h (ch.W3.src_node_of_ν h1)
  · exact (su.RR ((ch.S2 0).node_of_piece h) ((ch.S2 1).src_node_of_ν h1)).elim
  · exact S_cross (ch.S2 0) h (ch.W2.src_node_of_ν h1)
  · exact h1

/-! ## The cycle -/

/-- **The cycle of the eight pieces exists.** The skeleton comes from `LetterRingLabels.skeleton8`.
The flags of the sealing faces are read from the corners where the cuts start their octagon sides
(`quad0_eq` … `quad7_eq`). -/
theorem pieceRing_exists : Nonempty ch.PieceRing := by
  obtain ⟨B, fs, hB, hBχ, hnode, hsimple, hne, hcover, hlab, hOT, h0, h1, hq⟩ :=
    ch.labels.skeleton8 ch.labels_nodup rfl
  obtain ⟨r0, hq0⟩ := ch.quad0_eq
  obtain ⟨r1, hq1⟩ := ch.quad1_eq
  obtain ⟨r2, hq2⟩ := ch.quad2_eq
  obtain ⟨r3, hq3⟩ := ch.quad3_eq
  obtain ⟨r4, hq4⟩ := ch.quad4_eq
  obtain ⟨r5, hq5⟩ := ch.quad5_eq
  obtain ⟨r6, hq6⟩ := ch.quad6_eq
  obtain ⟨r7, hq7⟩ := ch.quad7_eq
  have e0 := ch.W1.piece_face r0
  have e1 := (ch.S1 1).piece_face_rev r1
  have e2 := ch.W4.piece_face r2
  have e3 := (ch.S1 0).piece_face_rev r3
  have e4 := ch.W3.piece_face r4
  have e5 := (ch.S2 1).piece_face_rev r5
  have e6 := ch.W2.piece_face r6
  have e7 := (ch.S2 0).piece_face_rev r7
  refine ⟨{
    B := B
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
    hB_lab := hlab
    hg_simple := ?_
    hg_labs := ?_
    hnodesB := ?_
    hnodesP := ?_
    hOT := hOT
    hg_bdry := ?_
    hB_node := hnode
    hfs0 := h0
    hfs1 := h1
    hquad := hq }⟩
  · intro i
    fin_cases i
    exacts [e0.2.2.1, e1.1, e2.2.2.1, e3.1, e4.2.2.1, e5.1, e6.2.2.1, e7.1]
  · intro i
    fin_cases i
    · exact e0.2.2.2.trans (hq0 ▸ (hq 0).symm)
    · exact e1.2.trans (hq1 ▸ (hq 1).symm)
    · exact e2.2.2.2.trans (hq2 ▸ (hq 2).symm)
    · exact e3.2.trans (hq3 ▸ (hq 3).symm)
    · exact e4.2.2.2.trans (hq4 ▸ (hq 4).symm)
    · exact e5.2.trans (hq5 ▸ (hq 5).symm)
    · exact e6.2.2.2.trans (hq6 ▸ (hq 6).symm)
    · exact e7.2.trans (hq7 ▸ (hq 7).symm)
  · intro i v hB' hP
    have hv := (hnode v).mp hB'
    refine (hq i).symm ▸ List.mem_map_of_mem ?_
    fin_cases i
    · exact ch.mem_quad0.mpr (ch.nodesB_0 hv hP)
    · exact ch.mem_quad1.mpr (ch.nodesB_1 hv hP)
    · exact ch.mem_quad2.mpr (ch.nodesB_2 hv hP)
    · exact ch.mem_quad3.mpr (ch.nodesB_3 hv hP)
    · exact ch.mem_quad4.mpr (ch.nodesB_4 hv hP)
    · exact ch.mem_quad5.mpr (ch.nodesB_5 hv hP)
    · exact ch.mem_quad6.mpr (ch.nodesB_6 hv hP)
    · exact ch.mem_quad7.mpr (ch.nodesB_7 hv hP)
  · intro i i' v hne' h h'
    refine (hq i).symm ▸ List.mem_map_of_mem ?_
    fin_cases i <;> fin_cases i'
    · exact absurd rfl hne'
    · exact ch.mem_quad0.mpr (W_cross ch.W1 h ((ch.S1 1).node_of_piece h'))
    · exact ch.mem_quad0.mpr (ch.W1.mem_ν_of_two ch.W4 ch.ν_disj_0_2 h h')
    · exact ch.mem_quad0.mpr (W_cross ch.W1 h ((ch.S1 0).node_of_piece h'))
    · exact ch.mem_quad0.mpr (ch.W1.mem_ν_of_two ch.W3 ch.ν_disj_0_4 h h')
    · exact ch.mem_quad0.mpr (W_cross ch.W1 h ((ch.S2 1).node_of_piece h'))
    · exact ch.mem_quad0.mpr (ch.W1.mem_ν_of_two ch.W2 ch.ν_disj_0_6 h h')
    · exact ch.mem_quad0.mpr (W_cross ch.W1 h ((ch.S2 0).node_of_piece h'))
    · exact ch.mem_quad1.mpr (S_cross (ch.S1 1) h (ch.W1.node_of_piece h'))
    · exact absurd rfl hne'
    · exact ch.mem_quad1.mpr (S_cross (ch.S1 1) h (ch.W4.node_of_piece h'))
    · exact (su.RR ((ch.S1 0).node_of_piece h') ((ch.S1 1).node_of_piece h)).elim
    · exact ch.mem_quad1.mpr (S_cross (ch.S1 1) h (ch.W3.node_of_piece h'))
    · exact ch.mem_quad1.mpr ((ch.S1 1).mem_ν_of_two (ch.S2 1) ch.ν_disj_1_5 h h')
    · exact ch.mem_quad1.mpr (S_cross (ch.S1 1) h (ch.W2.node_of_piece h'))
    · exact (su.RR ((ch.S2 0).node_of_piece h') ((ch.S1 1).node_of_piece h)).elim
    · exact ch.mem_quad2.mpr (ch.W4.mem_ν_of_two ch.W1 ch.ν_disj_2_0 h h')
    · exact ch.mem_quad2.mpr (W_cross ch.W4 h ((ch.S1 1).node_of_piece h'))
    · exact absurd rfl hne'
    · exact ch.mem_quad2.mpr (W_cross ch.W4 h ((ch.S1 0).node_of_piece h'))
    · exact ch.mem_quad2.mpr (ch.W4.mem_ν_of_two ch.W3 ch.ν_disj_2_4 h h')
    · exact ch.mem_quad2.mpr (W_cross ch.W4 h ((ch.S2 1).node_of_piece h'))
    · exact ch.mem_quad2.mpr (ch.W4.mem_ν_of_two ch.W2 ch.ν_disj_2_6 h h')
    · exact ch.mem_quad2.mpr (W_cross ch.W4 h ((ch.S2 0).node_of_piece h'))
    · exact ch.mem_quad3.mpr (S_cross (ch.S1 0) h (ch.W1.node_of_piece h'))
    · exact (su.RR ((ch.S1 0).node_of_piece h) ((ch.S1 1).node_of_piece h')).elim
    · exact ch.mem_quad3.mpr (S_cross (ch.S1 0) h (ch.W4.node_of_piece h'))
    · exact absurd rfl hne'
    · exact ch.mem_quad3.mpr (S_cross (ch.S1 0) h (ch.W3.node_of_piece h'))
    · exact (su.RR ((ch.S1 0).node_of_piece h) ((ch.S2 1).node_of_piece h')).elim
    · exact ch.mem_quad3.mpr (S_cross (ch.S1 0) h (ch.W2.node_of_piece h'))
    · exact ch.mem_quad3.mpr ((ch.S1 0).mem_ν_of_two (ch.S2 0) ch.ν_disj_3_7 h h')
    · exact ch.mem_quad4.mpr (ch.W3.mem_ν_of_two ch.W1 ch.ν_disj_4_0 h h')
    · exact ch.mem_quad4.mpr (W_cross ch.W3 h ((ch.S1 1).node_of_piece h'))
    · exact ch.mem_quad4.mpr (ch.W3.mem_ν_of_two ch.W4 ch.ν_disj_4_2 h h')
    · exact ch.mem_quad4.mpr (W_cross ch.W3 h ((ch.S1 0).node_of_piece h'))
    · exact absurd rfl hne'
    · exact ch.mem_quad4.mpr (W_cross ch.W3 h ((ch.S2 1).node_of_piece h'))
    · exact ch.mem_quad4.mpr (ch.W3.mem_ν_of_two ch.W2 ch.ν_disj_4_6 h h')
    · exact ch.mem_quad4.mpr (W_cross ch.W3 h ((ch.S2 0).node_of_piece h'))
    · exact ch.mem_quad5.mpr (S_cross (ch.S2 1) h (ch.W1.node_of_piece h'))
    · exact ch.mem_quad5.mpr ((ch.S2 1).mem_ν_of_two (ch.S1 1) ch.ν_disj_5_1 h h')
    · exact ch.mem_quad5.mpr (S_cross (ch.S2 1) h (ch.W4.node_of_piece h'))
    · exact (su.RR ((ch.S1 0).node_of_piece h') ((ch.S2 1).node_of_piece h)).elim
    · exact ch.mem_quad5.mpr (S_cross (ch.S2 1) h (ch.W3.node_of_piece h'))
    · exact absurd rfl hne'
    · exact ch.mem_quad5.mpr (S_cross (ch.S2 1) h (ch.W2.node_of_piece h'))
    · exact (su.RR ((ch.S2 0).node_of_piece h') ((ch.S2 1).node_of_piece h)).elim
    · exact ch.mem_quad6.mpr (ch.W2.mem_ν_of_two ch.W1 ch.ν_disj_6_0 h h')
    · exact ch.mem_quad6.mpr (W_cross ch.W2 h ((ch.S1 1).node_of_piece h'))
    · exact ch.mem_quad6.mpr (ch.W2.mem_ν_of_two ch.W4 ch.ν_disj_6_2 h h')
    · exact ch.mem_quad6.mpr (W_cross ch.W2 h ((ch.S1 0).node_of_piece h'))
    · exact ch.mem_quad6.mpr (ch.W2.mem_ν_of_two ch.W3 ch.ν_disj_6_4 h h')
    · exact ch.mem_quad6.mpr (W_cross ch.W2 h ((ch.S2 1).node_of_piece h'))
    · exact absurd rfl hne'
    · exact ch.mem_quad6.mpr (W_cross ch.W2 h ((ch.S2 0).node_of_piece h'))
    · exact ch.mem_quad7.mpr (S_cross (ch.S2 0) h (ch.W1.node_of_piece h'))
    · exact (su.RR ((ch.S2 0).node_of_piece h) ((ch.S1 1).node_of_piece h')).elim
    · exact ch.mem_quad7.mpr (S_cross (ch.S2 0) h (ch.W4.node_of_piece h'))
    · exact ch.mem_quad7.mpr ((ch.S2 0).mem_ν_of_two (ch.S1 0) ch.ν_disj_7_3 h h')
    · exact ch.mem_quad7.mpr (S_cross (ch.S2 0) h (ch.W3.node_of_piece h'))
    · exact (su.RR ((ch.S2 0).node_of_piece h) ((ch.S2 1).node_of_piece h')).elim
    · exact ch.mem_quad7.mpr (S_cross (ch.S2 0) h (ch.W2.node_of_piece h'))
    · exact absurd rfl hne'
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

end Chords

end LetterHandleSetup

end

end MinorDecomp
