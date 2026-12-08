module

public import MinorDecomp.Nest.Lemma107LetterCrossNodup
public import MinorDecomp.Nest.Lemma107LetterFar
public import MinorDecomp.Nest.Lemma107LetterSkel
import MinorDecomp.Wram.FastArithHook

/-!
# The cycle of the four pieces of a crosscap band

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) cuts the closed inside of the
extra level cycle into four pieces around the opening. Here we put them in a `LetterChordRing 4`
(`Chords.ring_exists`): the prism over a square with the labels of `Chords.labels`, the four chords
`W1, S1, W2, S2`, and the cells of the annulus and of the rectangle.

The prism needs that two pieces share only labels of the quadrilateral of the first, and that a
piece shares with the prism only labels of its quadrilateral.

* Two pieces of one source: their cuts have disjoint labels, since the quadrilaterals of pieces
  `0` and `2` hold every label of the prism once, and so do those of `1` and `3`
  (`quad02_count`). So their kept sides are disjoint (`LetterChord.kept_disj`).
* Two pieces of different sources: a node of the annulus and of the rectangle is on `Ω_g`, and on
  the rectangle it is on a boundary. A label of the hole or of the cap off a cut is on the far side
  of the cut (`LetterChord.not_kept_of_Ω`).
-/

namespace MinorDecomp

@[expose] public section

/-- The labels of a face labelled by a list: every flag of the face carries one of them. -/
theorem letterLab_of_sameFace {M : NodeMap} (hM : M.IsValid) {f : Fin M.F} {Ω : List ℕ}
    (hΩ : M.faceLabs f = Ω.map some) {z : Fin M.F} (hz : M.SameFace f z) :
    ∃ v ∈ Ω, M.lab z = some v := by
  obtain ⟨m, hm, bb, rfl⟩ := exists_letterFaceFlag hM.1 hz
  have hpos : 0 < Ω.length := by
    have := letterFaceLength_eq hΩ; wr_omega
  cases bb
  · refine ⟨_, ?_, letterLab_faceStep hM hΩ m⟩
    rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos)]
    exact List.getElem_mem _
  · refine ⟨_, ?_, letterLab_t0_faceStep hM hΩ m⟩
    rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos)]
    exact List.getElem_mem _

/-- The flags of the four pieces of a crosscap. -/
def letterCrossG {Ma Mr : NodeMap} {fa : Fin Ma.F} {fr : Fin Mr.F} {Ωa Ωr : List ℕ}
    {W1 : LetterChord Ma fa Ωa} {S1 : LetterChord Mr fr Ωr} {W2 : LetterChord Ma fa Ωa}
    {S2 : LetterChord Mr fr Ωr} (g0 : Fin W1.piece.F) (g1 : Fin S1.piece.F)
    (g2 : Fin W2.piece.F) (g3 : Fin S2.piece.F) :
    (i : Fin 4) → Fin (letterCrossCh W1 S1 W2 S2 i).piece.F
  | ⟨0, _⟩ => g0
  | ⟨1, _⟩ => g1
  | ⟨2, _⟩ => g2
  | ⟨3, _⟩ => g3

/-- **The cycle skeleton with four pieces, from its labels.** The prism over a square whose labels
are distinct is a valid sphere. Its labels are those of `L`, every flag is labelled, the opening
and the outside face are not joined by an edge, and the face of piece `i` reads quadrilateral
`i`. -/
theorem LetterRingLabels.skeleton4 (L : LetterRingLabels 4) (hL : L.all.Nodup)
    (hsc : L.sc = letterNext4) :
    ∃ (B : NodeMap) (fs : Fin 6 → Fin B.F), B.IsValid ∧ B.eulerChar = 2 ∧
      (∀ v, B.IsNode v ↔ v ∈ L.all) ∧ (∀ i, B.IsSimpleFace (fs i)) ∧
      (∀ i j, B.SameFace (fs i) (fs j) → i = j) ∧ (∀ z, ∃ i, B.SameFace (fs i) z) ∧
      (∀ z, ∃ v, B.lab z = some v) ∧
      (∀ a, B.SameFace (fs 0) a → ¬ B.SameFace (fs 1) (B.t2 a)) ∧
      B.faceLabs (fs 0) = ([L.a 0] ++ L.inI 0 ++ [L.a 1] ++ L.inI 1 ++ [L.a 2] ++ L.inI 2 ++
        [L.a 3] ++ L.inI 3).map some ∧
      B.faceLabs (fs 1) = ([L.b 0] ++ L.inO 0 ++ [L.b 1] ++ L.inO 1 ++ [L.b 2] ++ L.inO 2 ++
        [L.b 3] ++ L.inO 3).map some ∧
      ∀ i : Fin 4, B.faceLabs (fs ⟨i.1 + 2, by wr_omega⟩) = (L.quad i).map some := by
  have h4 : List.finRange 4 = [0, 1, 2, 3] := by decide
  have hall : L.all = [L.a 0, L.a 1, L.a 2, L.a 3, L.b 0, L.b 1, L.b 2, L.b 3] ++ L.inI 0 ++
      L.inI 1 ++ L.inI 2 ++ L.inI 3 ++ L.inO 0 ++ L.inO 1 ++ L.inO 2 ++ L.inO 3 ++ L.inR 0 ++
      L.inR 1 ++ L.inR 2 ++ L.inR 3 := by
    simp only [LetterRingLabels.all, h4, List.map_cons, List.map_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.append_assoc]
  have hnd := hL
  rw [hall] at hL
  obtain ⟨B, fs, hB, hBχ, hnode, hsimple, hne, hcover, h0, h1, h2, h3, h4', h5⟩ :=
    letterRing4Skeleton (L.a 0) (L.a 1) (L.a 2) (L.a 3) (L.b 0) (L.b 1) (L.b 2) (L.b 3)
      (L.inI 0) (L.inI 1) (L.inI 2) (L.inI 3) (L.inO 0) (L.inO 1) (L.inO 2) (L.inO 3)
      (L.inR 0) (L.inR 1) (L.inR 2) (L.inR 3) hL
  have hlabs : ∀ i, ∃ l : List ℕ, B.faceLabs (fs i) = l.map some := by
    intro i
    fin_cases i
    exacts [⟨_, h0⟩, ⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4'⟩, ⟨_, h5⟩]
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
      rcases hw with h | h | h | h | h | h | h | h
      exacts [⟨0, Or.inl h⟩, ⟨0, Or.inr h⟩, ⟨1, Or.inl h⟩, ⟨1, Or.inr h⟩, ⟨2, Or.inl h⟩,
        ⟨2, Or.inr h⟩, ⟨3, Or.inl h⟩, ⟨3, Or.inr h⟩]
    simp only [List.mem_append, List.mem_singleton, or_assoc] at hu
    rcases hu with h | h | h | h | h | h | h | h
    · rw [h] at hout; exact L.a_not_out hnd 0 hout
    · exact L.inI_not_out hnd h hout
    · rw [h] at hout; exact L.a_not_out hnd 1 hout
    · exact L.inI_not_out hnd h hout
    · rw [h] at hout; exact L.a_not_out hnd 2 hout
    · exact L.inI_not_out hnd h hout
    · rw [h] at hout; exact L.a_not_out hnd 3 hout
    · exact L.inI_not_out hnd h hout
  · intro i
    fin_cases i
    · rw [LetterRingLabels.quad, hsc]; exact h2
    · rw [LetterRingLabels.quad, hsc]; exact h3
    · rw [LetterRingLabels.quad, hsc]; exact h4'
    · rw [LetterRingLabels.quad, hsc]; exact h5

namespace LetterChord

variable {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (ch : LetterChord M f Ω)

/-- **A node shared with another piece of the same source is a label of the cut.** -/
theorem mem_ν_of_two (ch' : LetterChord M f Ω) (hν : ∀ v ∈ ch'.ν, v ∉ ch.ν) {v : ℕ}
    (h : ch.piece.IsNode v) (h' : ch'.piece.IsNode v) : v ∈ ch.ν := by
  rcases ch.piece_node h with h | ⟨z, hz, hlz⟩
  · exact h
  by_contra hνv
  rcases ch'.piece_node h' with h' | ⟨z', hz', hlz'⟩
  · exact ch.not_kept_of_other ch' hν h' hlz hz
  · have hz'k : onChosenSide M.toMap ch.C ch.side z' :=
      Relation.EqvGen.trans _ _ _ (ch.side_of_sameLab hνv hlz' hlz) hz
    exact ch.kept_disj ch' hν hz'k hz'

/-- A node of the piece on the cut of another chord of the same source is on its own cut. -/
theorem mem_ν_of_other (ch' : LetterChord M f Ω) (hν : ∀ v ∈ ch'.ν, v ∉ ch.ν) {v : ℕ}
    (h : ch.piece.IsNode v) (hv : v ∈ ch'.ν) : v ∈ ch.ν := by
  rcases ch.piece_node h with h | ⟨z, hz, hlz⟩
  · exact h
  · exact absurd hz (ch.not_kept_of_other ch' hν hv hlz)

end LetterChord

namespace LetterCrossSetup

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g1 g2 : ℕ} {P_paths : Fin mP → Path} {radX₀ radY₀ : Fin mP → Path}
  {radG1 : Fin g1 → Path} {radG2 : Fin g2 → Path}
  (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2)

/-! ## The nodes of the two sources -/

/-- A node of the refined annulus lies outside `C_g`. -/
theorem MA_out {v : ℕ} (h : su.msA.M'.IsNode v) :
    v ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).verts :=
  su.ext.rc.hM_out_nodes v (((letterAnnulus_props su.ext.rc su.msA).2.2.2.1 v).mp h)

/-- A node of the refined rectangle is pushed from inside `C_g`, and on `Ω_g` it is on a
boundary. -/
theorem MR_in {v : ℕ} (h : su.msR.M'.IsNode v) :
    su.IsIn v ∧ (v ∈ su.ext.rc.Ω_g → v ∈ su.Xb ∨ v ∈ su.Yb) := by
  obtain ⟨u, hu, rfl⟩ := ((letterRect_props su.ext.rc su.prep.rect su.msR).2.2.2.1 _).mp h
  have hu_lt : u < su.ext.rc.S_g.graph.n :=
    (su.ext.st.hV_sub (su.prep.rect.hV_sub_st (su.prep.rect.hnodes_sub u hu))).1
  refine ⟨⟨u, hu_lt, rfl⟩, fun hΩ => ?_⟩
  have hb := (rectMapLift_props su.ext.rc su.prep.rect).2.2.2.2.2.2.2.2.1 u hu hΩ
  simp only [List.mem_append, List.mem_singleton] at hb
  rcases hb with ((((hx | hx) | hx) | hy) | hy) | hy
  · left; simp [Xb, hx]
  · left; simp only [Xb, List.mem_append]; exact Or.inl (Or.inr hx)
  · left; simp [Xb, hx]
  · right; simp [Yb, hy]
  · right; simp only [Yb, List.mem_append, List.map_reverse, List.mem_reverse]
    exact Or.inl (Or.inr hy)
  · right; simp [Yb, hy]

/-- A node of both sources is a label of the hole. -/
theorem AR_Ωc {v : ℕ} (hA : su.msA.M'.IsNode v) (hR' : su.msR.M'.IsNode v) : v ∈ su.Ωc :=
  su.mem_Ωc.mpr (su.inOut (su.MR_in hR').1.inner (su.MA_out hA))

/-- A node of both sources is a label of the cap. -/
theorem AR_Λ {v : ℕ} (hA : su.msA.M'.IsNode v) (hR' : su.msR.M'.IsNode v) : v ∈ su.Λ := by
  rcases (su.MR_in hR').2 (su.mem_Ωc.mp (su.AR_Ωc hA hR')) with h | h
  · simp only [Λ, List.mem_append]; exact Or.inl (Or.inl (Or.inl h))
  · simp only [Λ, List.mem_append, List.mem_reverse]; exact Or.inl (Or.inr h)

namespace Chords

variable {su} (ch : su.Chords)

/-! ## The cuts of two pieces of one source are disjoint -/

/-- Quadrilaterals `0` and `2` hold disjoint parts of the labels of the prism. -/
theorem quad02_count (x : ℕ) :
    (ch.labels.quad 0).count x + (ch.labels.quad 2).count x ≤ ch.labels.all.count x := by
  rw [labels_all]
  simp only [LetterRingLabels.quad, labels, letterNext4, letterFin4, List.count_append,
    List.count_reverse, List.count_cons, List.count_nil]
  wr_omega

/-- Quadrilaterals `1` and `3` hold disjoint parts of the labels of the prism. -/
theorem quad13_count (x : ℕ) :
    (ch.labels.quad 1).count x + (ch.labels.quad 3).count x ≤ ch.labels.all.count x := by
  rw [labels_all]
  simp only [LetterRingLabels.quad, labels, letterNext4, letterFin4, List.count_append,
    List.count_reverse, List.count_cons, List.count_nil]
  wr_omega

/-- The four quadrilaterals hold every label of the prism. -/
theorem quad_cover (x : ℕ) : ch.labels.all.count x ≤ (ch.labels.quad 0).count x +
    (ch.labels.quad 1).count x + (ch.labels.quad 2).count x + (ch.labels.quad 3).count x := by
  rw [labels_all]
  simp only [LetterRingLabels.quad, labels, letterNext4, letterFin4, List.count_append,
    List.count_reverse, List.count_cons, List.count_nil]
  wr_omega

theorem count_W1 (x : ℕ) : ch.W1.ν.count x = (ch.labels.quad 0).count x := by
  obtain ⟨r, h⟩ := ch.quad0_eq
  rw [h, (List.rotate_perm _ _).count_eq]

theorem count_S1 (x : ℕ) : ch.S1.ν.count x = (ch.labels.quad 1).count x := by
  obtain ⟨r, h⟩ := ch.quad1_eq
  rw [h, (List.rotate_perm _ _).count_eq]

theorem count_W2 (x : ℕ) : ch.W2.ν.count x = (ch.labels.quad 2).count x := by
  obtain ⟨r, h⟩ := ch.quad2_eq
  rw [h, List.count_reverse, (List.rotate_perm _ _).count_eq, (List.rotate_perm _ _).count_eq]

theorem count_S2 (x : ℕ) : ch.S2.ν.count x = (ch.labels.quad 3).count x := by
  obtain ⟨r, h⟩ := ch.quad3_eq
  rw [h, List.count_reverse, (List.rotate_perm _ _).count_eq, (List.rotate_perm _ _).count_eq]

theorem W_ν_disj : ∀ v ∈ ch.W2.ν, v ∉ ch.W1.ν := fun v h2 h1 => by
  have hc := List.nodup_iff_count_le_one.mp ch.labels_nodup v
  have := ch.quad02_count v
  have := List.count_pos_iff.mpr h1
  have := List.count_pos_iff.mpr h2
  rw [count_W1] at *
  rw [count_W2] at *
  wr_omega

theorem S_ν_disj : ∀ v ∈ ch.S2.ν, v ∉ ch.S1.ν := fun v h2 h1 => by
  have hc := List.nodup_iff_count_le_one.mp ch.labels_nodup v
  have := ch.quad13_count v
  have := List.count_pos_iff.mpr h1
  have := List.count_pos_iff.mpr h2
  rw [count_S1] at *
  rw [count_S2] at *
  wr_omega

theorem mem_quad0 {v : ℕ} : v ∈ ch.labels.quad 0 ↔ v ∈ ch.W1.ν := by
  rw [← List.count_pos_iff, ← List.count_pos_iff, count_W1]

theorem mem_quad1 {v : ℕ} : v ∈ ch.labels.quad 1 ↔ v ∈ ch.S1.ν := by
  rw [← List.count_pos_iff, ← List.count_pos_iff, count_S1]

theorem mem_quad2 {v : ℕ} : v ∈ ch.labels.quad 2 ↔ v ∈ ch.W2.ν := by
  rw [← List.count_pos_iff, ← List.count_pos_iff, count_W2]

theorem mem_quad3 {v : ℕ} : v ∈ ch.labels.quad 3 ↔ v ∈ ch.S2.ν := by
  rw [← List.count_pos_iff, ← List.count_pos_iff, count_S2]

/-- Every label of the prism is on one of the four cuts. -/
theorem mem_cut {v : ℕ} (hv : v ∈ ch.labels.all) :
    v ∈ ch.W1.ν ∨ v ∈ ch.S1.ν ∨ v ∈ ch.W2.ν ∨ v ∈ ch.S2.ν := by
  have h := List.count_pos_iff.mpr hv
  have hc := ch.quad_cover v
  rw [← mem_quad0, ← mem_quad1, ← mem_quad2, ← mem_quad3, ← List.count_pos_iff,
    ← List.count_pos_iff, ← List.count_pos_iff, ← List.count_pos_iff]
  wr_omega

/-! ## Nodes shared by two pieces -/

/-- The labels of a cut of the annulus are nodes of the annulus. -/
theorem W_node {v : ℕ} (hv : v ∈ ch.W1.ν ∨ v ∈ ch.W2.ν) : su.msA.M'.IsNode v := by
  rcases hv with hv | hv
  · exact ch.W1.src_node_of_ν hv
  · exact ch.W2.src_node_of_ν hv

/-- The labels of a cut of the rectangle are nodes of the rectangle. -/
theorem S_node {v : ℕ} (hv : v ∈ ch.S1.ν ∨ v ∈ ch.S2.ν) : su.msR.M'.IsNode v := by
  rcases hv with hv | hv
  · exact ch.S1.src_node_of_ν hv
  · exact ch.S2.src_node_of_ν hv

/-- A node of an annulus piece that is a node of the rectangle is on the cut. -/
theorem W_cross (W : LetterChord su.msA.M'.toNodeMap su.fa su.Ωc) {v : ℕ}
    (h : W.piece.IsNode v) (hR' : su.msR.M'.IsNode v) : v ∈ W.ν :=
  W.mem_ν_of_Ω h (su.AR_Ωc (W.node_of_piece h) hR')

/-- A node of a rectangle piece that is a node of the annulus is on the cut. -/
theorem S_cross (Sc : LetterChord su.msR.M'.toNodeMap su.fr su.Λ) {v : ℕ}
    (h : Sc.piece.IsNode v) (hA : su.msA.M'.IsNode v) : v ∈ Sc.ν :=
  Sc.mem_ν_of_Ω h (su.AR_Λ hA (Sc.node_of_piece h))

/-- **A node of piece `W1` that is a label of the prism is on its cut.** -/
theorem W1_nodesB {v : ℕ} (hv : v ∈ ch.labels.all) (h : ch.W1.piece.IsNode v) : v ∈ ch.W1.ν := by
  rcases ch.mem_cut hv with h1 | h1 | h1 | h1
  · exact h1
  · exact W_cross ch.W1 h (ch.S_node (Or.inl h1))
  · exact ch.W1.mem_ν_of_other ch.W2 ch.W_ν_disj h h1
  · exact W_cross ch.W1 h (ch.S_node (Or.inr h1))

theorem W2_nodesB {v : ℕ} (hv : v ∈ ch.labels.all) (h : ch.W2.piece.IsNode v) : v ∈ ch.W2.ν := by
  rcases ch.mem_cut hv with h1 | h1 | h1 | h1
  · exact ch.W2.mem_ν_of_other ch.W1 (fun v h2 h1 => ch.W_ν_disj v h1 h2) h h1
  · exact W_cross ch.W2 h (ch.S_node (Or.inl h1))
  · exact h1
  · exact W_cross ch.W2 h (ch.S_node (Or.inr h1))

theorem S1_nodesB {v : ℕ} (hv : v ∈ ch.labels.all) (h : ch.S1.piece.IsNode v) : v ∈ ch.S1.ν := by
  rcases ch.mem_cut hv with h1 | h1 | h1 | h1
  · exact S_cross ch.S1 h (ch.W_node (Or.inl h1))
  · exact h1
  · exact S_cross ch.S1 h (ch.W_node (Or.inr h1))
  · exact ch.S1.mem_ν_of_other ch.S2 ch.S_ν_disj h h1

theorem S2_nodesB {v : ℕ} (hv : v ∈ ch.labels.all) (h : ch.S2.piece.IsNode v) : v ∈ ch.S2.ν := by
  rcases ch.mem_cut hv with h1 | h1 | h1 | h1
  · exact S_cross ch.S2 h (ch.W_node (Or.inl h1))
  · exact ch.S2.mem_ν_of_other ch.S1 (fun v h2 h1 => ch.S_ν_disj v h1 h2) h h1
  · exact S_cross ch.S2 h (ch.W_node (Or.inr h1))
  · exact h1

/-! ## The cycle -/

/-- The four chords, as a function on the places of the cycle. -/
abbrev crossCh := letterCrossCh ch.W1 ch.S1 ch.W2 ch.S2

/-- **The cycle of the four pieces of a crosscap band**: the prism with the labels of
`Chords.labels`, and a flag of the sealing face of each piece, with the facts that
`LetterChordRing` needs. -/
structure PieceRing where
  B : NodeMap
  fs : Fin 6 → Fin B.F
  g : (i : Fin 4) → Fin (ch.crossCh i).piece.F
  hB : B.IsValid
  hBχ : B.eulerChar = 2
  hfs_simple : ∀ i, B.IsSimpleFace (fs i)
  hfs_ne : ∀ i j, B.SameFace (fs i) (fs j) → i = j
  hfs_cover : ∀ z, ∃ i, B.SameFace (fs i) z
  hB_lab : ∀ z, ∃ v, B.lab z = some v
  hg_simple : ∀ i, (ch.crossCh i).piece.IsSimpleFace (g i)
  hg_labs : ∀ i : Fin 4,
    (ch.crossCh i).piece.faceLabs (g i) = B.faceLabs (fs ⟨i.1 + 2, by wr_omega⟩)
  hnodesB : ∀ (i : Fin 4) v, B.IsNode v → (ch.crossCh i).piece.IsNode v →
    some v ∈ B.faceLabs (fs ⟨i.1 + 2, by wr_omega⟩)
  hnodesP : ∀ (i i' : Fin 4) v, i ≠ i' → (ch.crossCh i).piece.IsNode v →
    (ch.crossCh i').piece.IsNode v → some v ∈ B.faceLabs (fs ⟨i.1 + 2, by wr_omega⟩)
  hOT : ∀ a, B.SameFace (fs 0) a → ¬ B.SameFace (fs 1) (B.t2 a)
  hg_bdry : ∀ i, (ch.crossCh i).piece.SameFace (g i) (ch.crossCh i).bdry
  hB_node : ∀ v, B.IsNode v ↔ v ∈ ch.labels.all
  hfs0 : B.faceLabs (fs 0) = ([ch.labels.a 0] ++ ch.labels.inI 0 ++ [ch.labels.a 1] ++
    ch.labels.inI 1 ++ [ch.labels.a 2] ++ ch.labels.inI 2 ++ [ch.labels.a 3] ++
    ch.labels.inI 3).map some
  hfs1 : B.faceLabs (fs 1) = ([ch.labels.b 0] ++ ch.labels.inO 0 ++ [ch.labels.b 1] ++
    ch.labels.inO 1 ++ [ch.labels.b 2] ++ ch.labels.inO 2 ++ [ch.labels.b 3] ++
    ch.labels.inO 3).map some
  hquad : ∀ i : Fin 4, B.faceLabs (fs ⟨i.1 + 2, by wr_omega⟩) = (ch.labels.quad i).map some

variable {ch} in
/-- The cycle of the four pieces as a `LetterChordRing`: the sources are the refined annulus and
the refined rectangle, in turn, with their cells. -/
def PieceRing.toChordRing (X : ch.PieceRing) : LetterChordRing 4 where
  B := X.B
  fs := X.fs
  Ms := letterCross4 su.msA.M'.toNodeMap su.msR.M'.toNodeMap
  f := letterCrossF su.fa su.fr
  Ω := letterCross4 su.Ωc su.Λ
  ch := ch.crossCh
  g := X.g
  hB := X.hB
  hBχ := X.hBχ
  hfs_simple := X.hfs_simple
  hfs_ne := X.hfs_ne
  hfs_cover := X.hfs_cover
  hB_lab := X.hB_lab
  hg_simple := X.hg_simple
  hg_labs := X.hg_labs
  hnodesB := X.hnodesB
  hnodesP := X.hnodesP
  hOT := X.hOT
  hg_bdry := X.hg_bdry
  cs := letterCross4 su.ext.rc.outerCells (liftRectCells su.ext.rc su.prep.rect)
  refs := letterCrossRefs su.msA.refs su.msR.refs

/-- **The cycle of the four pieces exists.** The skeleton comes from `LetterRingLabels.skeleton4`.
The flags of the sealing faces are read from the corners where the cuts start their
quadrilaterals (`quad0_eq` … `quad3_eq`). -/
theorem pieceRing_exists : Nonempty ch.PieceRing := by
  obtain ⟨B, fs, hB, hBχ, hnode, hsimple, hne, hcover, hlab, hOT, h0, h1, hq⟩ :=
    ch.labels.skeleton4 ch.labels_nodup rfl
  obtain ⟨r0, hq0⟩ := ch.quad0_eq
  obtain ⟨r1, hq1⟩ := ch.quad1_eq
  obtain ⟨r2, hq2⟩ := ch.quad2_eq
  obtain ⟨r3, hq3⟩ := ch.quad3_eq
  have e0 := ch.W1.piece_face r0
  have e1 := ch.S1.piece_face r1
  have e2 := ch.W2.piece_face_rev r2
  have e3 := ch.S2.piece_face_rev r3
  refine ⟨{
    B := B
    fs := fs
    g := letterCrossG (ch.W1.piece.faceStep^[r0] ch.W1.bdry)
      (ch.S1.piece.faceStep^[r1] ch.S1.bdry)
      (ch.W2.piece.t1 (ch.W2.piece.faceStep^[r2] ch.W2.bdry))
      (ch.S2.piece.t1 (ch.S2.piece.faceStep^[r3] ch.S2.bdry))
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
    exacts [e0.2.2.1, e1.2.2.1, e2.1, e3.1]
  · intro i
    fin_cases i
    · exact e0.2.2.2.trans (hq0 ▸ (hq 0).symm)
    · exact e1.2.2.2.trans (hq1 ▸ (hq 1).symm)
    · exact e2.2.trans (hq2 ▸ (hq 2).symm)
    · exact e3.2.trans (hq3 ▸ (hq 3).symm)
  · intro i v hB' hP
    have hv := (hnode v).mp hB'
    refine (hq i).symm ▸ List.mem_map_of_mem ?_
    fin_cases i
    · exact ch.mem_quad0.mpr (ch.W1_nodesB hv hP)
    · exact ch.mem_quad1.mpr (ch.S1_nodesB hv hP)
    · exact ch.mem_quad2.mpr (ch.W2_nodesB hv hP)
    · exact ch.mem_quad3.mpr (ch.S2_nodesB hv hP)
  · intro i i' v hne' h h'
    refine (hq i).symm ▸ List.mem_map_of_mem ?_
    have hW21 : ∀ v ∈ ch.W1.ν, v ∉ ch.W2.ν := fun v h1 h2 => ch.W_ν_disj v h2 h1
    have hS21 : ∀ v ∈ ch.S1.ν, v ∉ ch.S2.ν := fun v h1 h2 => ch.S_ν_disj v h2 h1
    fin_cases i <;> fin_cases i'
    · exact absurd rfl hne'
    · exact ch.mem_quad0.mpr (W_cross ch.W1 h (ch.S1.node_of_piece h'))
    · exact ch.mem_quad0.mpr (ch.W1.mem_ν_of_two ch.W2 ch.W_ν_disj h h')
    · exact ch.mem_quad0.mpr (W_cross ch.W1 h (ch.S2.node_of_piece h'))
    · exact ch.mem_quad1.mpr (S_cross ch.S1 h (ch.W1.node_of_piece h'))
    · exact absurd rfl hne'
    · exact ch.mem_quad1.mpr (S_cross ch.S1 h (ch.W2.node_of_piece h'))
    · exact ch.mem_quad1.mpr (ch.S1.mem_ν_of_two ch.S2 ch.S_ν_disj h h')
    · exact ch.mem_quad2.mpr (ch.W2.mem_ν_of_two ch.W1 hW21 h h')
    · exact ch.mem_quad2.mpr (W_cross ch.W2 h (ch.S1.node_of_piece h'))
    · exact absurd rfl hne'
    · exact ch.mem_quad2.mpr (W_cross ch.W2 h (ch.S2.node_of_piece h'))
    · exact ch.mem_quad3.mpr (S_cross ch.S2 h (ch.W1.node_of_piece h'))
    · exact ch.mem_quad3.mpr (ch.S2.mem_ν_of_two ch.S1 hS21 h h')
    · exact ch.mem_quad3.mpr (S_cross ch.S2 h (ch.W2.node_of_piece h'))
    · exact absurd rfl hne'
  · intro i
    fin_cases i
    · exact (ch.W1.piece.toMap.sameFace_faceStep_iterate _ _).symm
    · exact (ch.S1.piece.toMap.sameFace_faceStep_iterate _ _).symm
    · exact (ch.W2.piece.toMap.sameFace_t1 _).symm.trans
        (ch.W2.piece.toMap.sameFace_faceStep_iterate _ _).symm
    · exact (ch.S2.piece.toMap.sameFace_t1 _).symm.trans
        (ch.S2.piece.toMap.sameFace_faceStep_iterate _ _).symm

end Chords

end LetterCrossSetup

end

end MinorDecomp
