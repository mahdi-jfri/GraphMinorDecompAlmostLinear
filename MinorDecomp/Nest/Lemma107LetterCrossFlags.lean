module

public import MinorDecomp.Nest.Lemma107LetterCrossCov
public import MinorDecomp.Nest.Lemma107LetterTraceCycle
public import MinorDecomp.Nest.Lemma107LetterLevelSep
import all MinorDecomp.Nest.Lemma107LetterOfChords
import all MinorDecomp.Nest.Lemma107LetterRingCells
import MinorDecomp.Wram.FastArithHook

/-!
# The flags of the traces of a crosscap

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) traces each level cycle `D_l` of
a crosscap band through the cells of the child sphere, and reads the sides of the traces from the
four pieces of the cycle.

To read the sides (`LetterRingData.ring_levels_rev`), each flag of a trace must be the lift of a
flag of one piece, off the sealing face of the piece, and so must the flag across its edge. We
call such a flag a *good flag* of the piece. Here we show:

* `LetterChordRing.kept_index`: a kept cell of a source is a cell of the child sphere, and its
  chords are lifted;
* `LetterChordRing.kept_flag`: the chord of a kept cell between two terminals that are not
  consecutive nodes of the cut is a good flag;
* `LetterChordRing.pieceOf`: the piece of a good flag, which is unique;
* `Chords.PieceRing.level_trace`: the trace of each level cycle below the extra level, with at
  least four flags, all good.
-/

namespace MinorDecomp

@[expose] public section

/-! ## Good flags -/

namespace LetterChordRing

variable {k : ℕ} (X : LetterChordRing k)

/-- A flag of the child sphere is a **good flag** of piece `p` when it is the lift of a flag of the
piece that is off the sealing face, and the flag across its edge is off the sealing face too. -/
def GoodFlag (p : Fin k) (c : Fin X.toRing.fin.A.F) : Prop :=
  ∃ b, ¬ (X.toRing.P p).SameFace (X.toRing.g p) b ∧
    ¬ (X.toRing.P p).SameFace (X.toRing.g p) ((X.toRing.P p).t2 b) ∧ c = (X.toRing.lp p).f b

/-- A lift of a flag off the sealing face of piece `p` is a good flag of no other piece, since
lifted flags of different pieces are in different faces (`lp_ne_lp`). -/
theorem goodFlag_eq {p p' : Fin k} {b : Fin (X.toRing.P p).F}
    (hb : ¬ (X.toRing.P p).SameFace (X.toRing.g p) b) (h : X.GoodFlag p' ((X.toRing.lp p).f b)) :
    p' = p := by
  by_contra hne
  obtain ⟨b', hb', -, he⟩ := h
  exact X.toRing.lp_ne_lp hne hb' hb (he ▸ X.toRing.fin.A.sameFace_refl _)

/-- The piece of a flag: the piece of which it is a good flag, and `p₀` if there is none. -/
noncomputable def pieceOf (p₀ : Fin k) (c : Fin X.toRing.fin.A.F) : Fin k :=
  open Classical in if h : ∃ p, X.GoodFlag p c then h.choose else p₀

/-- A good flag is a good flag of its piece. -/
theorem goodFlag_pieceOf (p₀ : Fin k) {c : Fin X.toRing.fin.A.F} (h : ∃ p, X.GoodFlag p c) :
    X.GoodFlag (X.pieceOf p₀ c) c := by
  unfold pieceOf
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

/-! ## The cells kept by the cuts -/

/-- **A kept cell is a cell of the child sphere.** A cell `τ` of source `i` kept by its cut is
cell `t` of the child sphere, and the chords of `t` are the lifts of the chords of `τ`. -/
theorem kept_index {i : Fin k} {τ : Fin (X.cs i).length}
    (hτ : (X.ch i).KeptCell (X.refs i) τ) :
    ∃ t : Fin X.cells.length, X.cells[t] = (X.cs i)[τ] ∧
      ∀ a b, (X.cellRefs t).chord a b = (X.lift i).f ((X.refs i τ).chord a b) := by
  obtain ⟨j, hj⟩ := letterKeptAt_surj (X.ch i) (X.cs i) (X.refs i) τ hτ
  subst hj
  have hp : (i, j.1) ∈ letterCellPairs X.keptCells := (mem_letterCellPairs _).mpr j.2
  obtain ⟨m, hm, hpm⟩ := List.mem_iff_getElem.mp hp
  have hm' : m < X.cells.length := by rw [cells, letterCells_length]; exact hm
  obtain ⟨i', j', hp', -, hc, -, -, hC⟩ := X.cellRefs_spec ⟨m, hm'⟩
  have heq : (i', j'.1) = (i, j.1) := hp'.symm.trans hpm
  obtain ⟨rfl, hjj⟩ := Prod.mk.inj heq
  obtain rfl : j' = j := Fin.ext hjj
  exact ⟨⟨m, hm'⟩, hc, hC⟩

/-- A chord of a kept cell lies on the kept side of the cut. -/
theorem kept_chord_side {i : Fin k} {τ : Fin (X.cs i).length}
    (hτ : (X.ch i).KeptCell (X.refs i) τ) {a b : ℕ} (ha : a ∈ (X.cs i)[τ].ports)
    (hb : b ∈ (X.cs i)[τ].ports) (hab : a ≠ b) :
    onChosenSide (X.Ms i).toMap (X.ch i).C (X.ch i).side ((X.refs i τ).chord a b) :=
  (X.ch i).kept_of_sameFace hτ.1 ((X.refs i τ).chord_sameFace_faceA a ha b hb hab)

/-- The lift of a chord of a kept cell is off the sealing face of its piece. -/
theorem kept_lift_off {i : Fin k} {τ : Fin (X.cs i).length}
    (hτ : (X.ch i).KeptCell (X.refs i) τ) {a b : ℕ} (ha : a ∈ (X.cs i)[τ].ports)
    (hb : b ∈ (X.cs i)[τ].ports) (hab : a ≠ b) :
    ¬ (X.toRing.P i).SameFace (X.toRing.g i) ((X.ch i).lift.f ((X.refs i τ).chord a b)) :=
  fun h => X.kept_ok i (X.kept_chord_side hτ ha hb hab) (Or.inr h)

/-- **The chord of a kept cell is a good flag**, when its two terminals are not consecutive nodes of
the cut. The chord is on the kept side, and so is the flag across its edge (`kept_chord`). Both
are lifted off the sealing face (`kept_ok`), and the lift commutes with `t2` there. -/
theorem kept_flag (hon : ∀ i, (X.ch i).OnCells (X.refs i))
    (hsrc : ∀ i (j j' : Fin (X.cs i).length), j ≠ j' →
      ∀ a ∈ (X.cs i)[j].ports, ∀ b ∈ (X.cs i)[j].ports, a ≠ b →
      ∀ a' ∈ (X.cs i)[j'].ports, ∀ b' ∈ (X.cs i)[j'].ports, a' ≠ b' →
        ¬ (X.Ms i).SameEdge ((X.refs i j).chord a b) ((X.refs i j').chord a' b'))
    (hoff : ∀ i (j : Fin (X.cs i).length), ∀ a ∈ (X.cs i)[j].ports, ∀ b ∈ (X.cs i)[j].ports,
      a ≠ b → ¬ (X.Ms i).SameFace (X.f i) ((X.refs i j).chord a b) ∧
        ¬ (X.Ms i).SameFace (X.f i) ((X.Ms i).t2 ((X.refs i j).chord a b)))
    {i : Fin k} {τ : Fin (X.cs i).length} (hτ : (X.ch i).KeptCell (X.refs i) τ) {a b : ℕ}
    (ha : a ∈ (X.cs i)[τ].ports) (hb : b ∈ (X.cs i)[τ].ports) (hab : a ≠ b)
    (hstep : ¬ (X.ch i).IsStep a b) :
    X.GoodFlag i ((X.lift i).f ((X.refs i τ).chord a b)) := by
  have hx := X.kept_chord_side hτ ha hb hab
  have hx2 : onChosenSide (X.Ms i).toMap (X.ch i).C (X.ch i).side
      ((X.Ms i).t2 ((X.refs i τ).chord a b)) :=
    ((X.ch i).kept_chord (X.refs i) (hon i) (hsrc i) (hoff i) hτ ha hb hab).resolve_right hstep
  refine ⟨(X.ch i).lift.f ((X.refs i τ).chord a b), X.kept_lift_off hτ ha hb hab, ?_, rfl⟩
  change ¬ (X.ch i).piece.SameFace (X.g i) ((X.ch i).piece.t2 _)
  rw [(X.ch i).lift.t2 _ (not_not.mpr hx) (not_not.mpr hx2)]
  exact fun h => X.kept_ok i hx2 (Or.inr h)

/-- The piece of a good flag that is the chord of a kept cell of source `i` is `i`. -/
theorem pieceOf_kept (p₀ : Fin k) {i : Fin k} {τ : Fin (X.cs i).length}
    (hτ : (X.ch i).KeptCell (X.refs i) τ) {a b : ℕ} (ha : a ∈ (X.cs i)[τ].ports)
    (hb : b ∈ (X.cs i)[τ].ports) (hab : a ≠ b)
    (h : ∃ p, X.GoodFlag p ((X.lift i).f ((X.refs i τ).chord a b))) :
    X.pieceOf p₀ ((X.lift i).f ((X.refs i τ).chord a b)) = i :=
  X.goodFlag_eq (X.kept_lift_off hτ ha hb hab) (X.goodFlag_pieceOf p₀ h)

end LetterChordRing

/-! ## A vertex of a cycle in the cells lies in a cell -/

/-- A vertex of a cycle whose edges lie in cells lies in one of the cells: the edge after it joins
it to the next vertex. -/
theorem letterCycle_vert_cell {G : Graph} {cs : List Cell}
    (h_edges : ∀ c ∈ cs, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    {D : Cycle} (hD : D.IsCycleIn G) (hD_cov : ∀ e ∈ D.edges, ∃ k : Fin cs.length, e ∈ cs[k].edges)
    {v : ℕ} (hv : v ∈ D.verts) : ∃ k : Fin cs.length, v ∈ cs[k].verts := by
  obtain ⟨x, hx, rfl⟩ := List.mem_iff_getElem.mp hv
  have hxe : x < D.edges.length := by rw [hD.2.1]; exact hx
  obtain ⟨k, hk⟩ := hD_cov _ (List.getElem_mem hxe)
  obtain ⟨h, hj⟩ := hD.2.2.2.2.2 ⟨x, hxe⟩
  obtain ⟨h', hv1, hv2⟩ := h_edges _ (List.getElem_mem k.2) _ hk
  refine ⟨k, ?_⟩
  simp only [Fin.getElem_fin] at hj hv1 hv2
  rw [List.getD_eq_getElem _ _ hx] at hj
  rcases hj with ⟨he, -⟩ | ⟨-, he⟩
  · rw [← he]; exact hv1
  · rw [← he]; exact hv2

namespace LetterCrossSetup

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g1 g2 : ℕ} {P_paths : Fin mP → Path} {radX₀ radY₀ : Fin mP → Path}
  {radG1 : Fin g1 → Path} {radG2 : Fin g2 → Path}
  {su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2}

namespace Chords

variable {ch : su.Chords}

namespace PieceRing

variable (X : ch.PieceRing)

/-! ## The four cuts on their cells -/

theorem cr_hon : ∀ i, (X.toChordRing.ch i).OnCells (X.toChordRing.refs i) := fun i => by
  fin_cases i
  exacts [ch.W1_cells, ch.S1_cells, ch.W2_cells, ch.S2_cells]

theorem cr_hsrc : ∀ i (j j' : Fin (X.toChordRing.cs i).length), j ≠ j' →
    ∀ a ∈ (X.toChordRing.cs i)[j].ports, ∀ b ∈ (X.toChordRing.cs i)[j].ports, a ≠ b →
    ∀ a' ∈ (X.toChordRing.cs i)[j'].ports, ∀ b' ∈ (X.toChordRing.cs i)[j'].ports, a' ≠ b' →
      ¬ (X.toChordRing.Ms i).SameEdge ((X.toChordRing.refs i j).chord a b)
        ((X.toChordRing.refs i j').chord a' b') := fun i => by
  fin_cases i
  exacts [su.msA.chords_disjoint, su.msR.chords_disjoint, su.msA.chords_disjoint,
    su.msR.chords_disjoint]

theorem cr_hoff : ∀ i (j : Fin (X.toChordRing.cs i).length),
    ∀ a ∈ (X.toChordRing.cs i)[j].ports, ∀ b ∈ (X.toChordRing.cs i)[j].ports, a ≠ b →
      ¬ (X.toChordRing.Ms i).SameFace (X.toChordRing.f i) ((X.toChordRing.refs i j).chord a b) ∧
      ¬ (X.toChordRing.Ms i).SameFace (X.toChordRing.f i)
        ((X.toChordRing.Ms i).t2 ((X.toChordRing.refs i j).chord a b)) := fun i => by
  fin_cases i
  exacts [su.ann_chord_off, su.rect_chord_off, su.ann_chord_off, su.rect_chord_off]

/-! ## The level cycles are off the cuts -/

/-- **A level cycle below the extra level misses the nodes of the four cuts.** The cuts of `W1`
and `W2` run on their paths (`D_pathW_off`), and those of `S1` and `S2` on the paths `a*` and
`b*`, which lie strictly between the two paths of the level (`D_P_off`). -/
theorem D_off_nds (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {v : ℕ}
    (hv : v ∈ (su.cyc.D i).verts) (j : Fin 4) : v ∉ (X.toChordRing.ch j).nds := by
  obtain ⟨h1, h2, h3, h4⟩ := su.stars_between i hi
  fin_cases j
  · exact fun h => (su.D_pathW_off i hi hv).1 ((ch.W1_nds v).mp h).1
  · exact fun h => su.D_P_off i h1 h2 hv (su.rail_P _ ((ch.S1_nds v).mp h).1)
  · exact fun h => (su.D_pathW_off i hi hv).2 ((ch.W2_nds v).mp h).1
  · exact fun h => su.D_P_off i h3 h4 hv (su.rail_P _ (List.mem_reverse.mp ((ch.S2_nds v).mp h).1))

/-- A vertex of a cell of the child sphere on `Ω_g` is a node of the child sphere: it is a node
of the source of the cell, and so a terminal of the cell. -/
theorem Ω_node {t : Fin X.toChordRing.cells.length} {v : ℕ}
    (hv : v ∈ X.toChordRing.cells[t].verts) (hΩ : v ∈ su.ext.rc.Ω_g) :
    X.toChordRing.toRing.fin.A.IsNode v := by
  obtain ⟨i, τ, hτ, hc⟩ := X.toChordRing.mem_cells.mp (List.getElem_mem t.2)
  rw [Fin.getElem_fin, hc] at hv
  refine X.kept_node hτ hv ?_
  fin_cases i
  exacts [su.annNode_of_Ω hΩ, su.rectNode_of_Ω (List.getElem_mem _) hv hΩ, su.annNode_of_Ω hΩ,
    su.rectNode_of_Ω (List.getElem_mem _) hv hΩ]

/-- A vertex of a level cycle below the extra level on `Ω_g` is a node of the child sphere. -/
theorem D_Ω_node (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {v : ℕ}
    (hv : v ∈ (su.cyc.D i).verts) (hΩ : v ∈ su.ext.rc.Ω_g) :
    X.toChordRing.toRing.fin.A.IsNode v := by
  obtain ⟨t, ht⟩ := letterCycle_vert_cell X.cell_edges (su.cyc.hD_cyc i) (ch.D_cov X i hi) hv
  exact X.Ω_node ht hΩ

/-! ## The trace of a level cycle -/

/-- A flag of the trace of a level cycle is a good flag of a piece. It is the chord of a cell of
the child sphere between two vertices of the level cycle. That cell is a kept cell of a source,
and the two vertices are off the cut (`D_off_nds`), so they are not consecutive nodes of it. -/
theorem trace_good (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2)
    {Γ : List (Fin X.toChordRing.toRing.fin.A.F)}
    (hΓ : LetterTraceProps S.graph X.toChordRing.toRing.fin.A X.toChordRing.cells
      X.toChordRing.cellRefs (su.cyc.D i) Γ) :
    ∀ c ∈ Γ, ∃ q, X.toChordRing.GoodFlag q c := by
  intro c hc
  obtain ⟨t, a, ha, b, hb, hab, haD, -, -, rfl⟩ := hΓ.2.2.2.2.2.2.1 c hc
  obtain ⟨q, j, -, hkj, hcq, -, -, hC⟩ := X.toChordRing.cellRefs_spec t
  rw [hcq] at ha hb
  refine ⟨q, ?_⟩
  rw [hC]
  exact X.toChordRing.kept_flag X.cr_hon X.cr_hsrc X.cr_hoff hkj ha hb hab
    (fun h => X.D_off_nds i hi haD q (LetterChord.IsStep.mem _ h).1)

/-! ## The restriction points and first contacts of the paths of a level -/

/-- The restriction point of `radX` of a path of level `i` is on the level cycle. -/
theorem cX_D (i : Fin (3 * n + 3)) {k : Fin (8 * n)}
    (hk : k = letterRailA hn i ∨ k = letterRailB hn i) : su.cX k ∈ (su.cyc.D i).verts :=
  su.mid_vert_D i hk (Or.inl ((Path.mem_subpath_verts_iff (su.cyc.hax i k).le
    (Nat.lt_of_succ_lt (su.ext.hbX0 _)) _).mpr ⟨_, (su.cyc.hax i k).le, le_refl _, _, rfl⟩))

/-- The restriction point of `radY` of a path of level `i` is on the level cycle. -/
theorem cY_D (i : Fin (3 * n + 3)) {k : Fin (8 * n)}
    (hk : k = letterRailA hn i ∨ k = letterRailB hn i) : su.cY k ∈ (su.cyc.D i).verts :=
  su.mid_vert_D i hk (Or.inr (Or.inr ((Path.mem_subpath_verts_iff (su.cyc.hay i k).le
    (Nat.lt_of_succ_lt (su.ext.hbY0 _)) _).mpr ⟨_, (su.cyc.hay i k).le, le_refl _, _, rfl⟩)))

/-- The first contact of `radX` of a path of level `i` with `Ω_g` is on the level cycle. -/
theorem wX_D (i : Fin (3 * n + 3)) {k : Fin (8 * n)}
    (hk : k = letterRailA hn i ∨ k = letterRailB hn i) : su.wX k ∈ (su.cyc.D i).verts :=
  su.mid_vert_D i hk (Or.inl ((Path.mem_subpath_verts_iff (su.cyc.hax i k).le
    (Nat.lt_of_succ_lt (su.ext.hbX0 _)) _).mpr
      ⟨_, (su.ax_lt_fX i k).le, su.fX_le k, su.fX_lt k, rfl⟩))

/-- **The trace of a level cycle** below the extra level, in the child sphere.
It has the facts of `letterTraceCycle`, at least four flags, and all its flags are good. The four
restriction points of the two paths of the level are distinct nodes of the level cycle, so the trace
has at least four flags. -/
theorem level_trace (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) :
    ∃ Γ : List (Fin X.toChordRing.toRing.fin.A.F),
      LetterTraceProps S.graph X.toChordRing.toRing.fin.A X.toChordRing.cells
        X.toChordRing.cellRefs (su.cyc.D i) Γ ∧ 4 ≤ Γ.length ∧
      ∀ c ∈ Γ, ∃ q, X.toChordRing.GoodFlag q c := by
  obtain ⟨hA1, hA2, -, -, -, hB1, hB2, -, -, -⟩ := su.level_rails i hi
  have hAB : letterRailA hn i < letterRailB hn i := by
    rw [Fin.lt_def]; simp only [letterRailA, letterRailB]; have := i.2; wr_omega
  have hXA := su.mem_Xb_of_inX (su.cX_inX ⟨hA1, hA2⟩)
  have hXB := su.mem_Xb_of_inX (su.cX_inX ⟨hB1, hB2⟩)
  have hYA := su.mem_Yb_of_inY (su.cY_inY ⟨hA1, hA2⟩)
  have hYB := su.mem_Yb_of_inY (su.cY_inY ⟨hB1, hB2⟩)
  have hXX := su.X_order hA1 hAB hB2 (su.cX_mem_pre _) (su.cX_Ω _) (su.cX_mem_pre _) (su.cX_Ω _)
  have hYY := su.Y_order hA1 hAB hB2 (su.cY_mem_pre _) (su.cY_Ω _) (su.cY_mem_pre _) (su.cY_Ω _)
  have hnd : [su.cX (letterRailA hn i), su.cY (letterRailA hn i), su.cX (letterRailB hn i),
      su.cY (letterRailB hn i)].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    refine ⟨⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, fun h => ?_,
      not_false⟩
    · rw [h] at hXA; exact su.XY_disj hXA hYA
    · rw [h] at hXX; exact lt_irrefl _ hXX
    · rw [h] at hXA; exact su.XY_disj hXA hYB
    · rw [h] at hYA; exact su.XY_disj hXB hYA
    · rw [h] at hYY; exact lt_irrefl _ hYY
    · rw [h] at hXB; exact su.XY_disj hXB hYB
  have hl₀ : ∀ v ∈ [su.cX (letterRailA hn i), su.cY (letterRailA hn i),
      su.cX (letterRailB hn i), su.cY (letterRailB hn i)],
      v ∈ (su.cyc.D i).verts ∧ X.toChordRing.toRing.fin.A.IsNode v := by
    intro v hv
    have hvD : v ∈ (su.cyc.D i).verts ∧ v ∈ su.ext.rc.Ω_g := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      exacts [⟨cX_D i (Or.inl rfl), su.cX_Ω _⟩, ⟨cY_D i (Or.inl rfl), su.cY_Ω _⟩,
        ⟨cX_D i (Or.inr rfl), su.cX_Ω _⟩, ⟨cY_D i (Or.inr rfl), su.cY_Ω _⟩]
    exact ⟨hvD.1, X.D_Ω_node i hi hvD.1 hvD.2⟩
  obtain ⟨Γ, hΓ⟩ := letterTraceCycle X.toChordRing.toRing.fin.valid X.toChordRing.cellRefs
    X.cell_edges X.cell_edisj X.cell_np X.cell_sh (su.cyc.hD_cyc i) (ch.D_cov X i hi) hnd
    (by simp) hl₀
  exact ⟨Γ, hΓ, by simpa using hΓ.2.1 _ hnd hl₀, X.trace_good i hi hΓ⟩

end PieceRing

end Chords

end LetterCrossSetup

end

end MinorDecomp
