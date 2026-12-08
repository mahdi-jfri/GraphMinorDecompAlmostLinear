module

public import MinorDecomp.Nest.Lemma107LetterHandleCuts
import MinorDecomp.Wram.FastArithHook

/-!
# The labels of the cycle skeleton of a handle band

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) cuts the closed inside of the
extra level cycle into eight pieces around the opening of a handle. We paste them into the prism
over an octagon (`letterRing8Skeleton`). Here we choose its labels
(`LetterHandleSetup.Chords.labels`) and check that the octagon side of each piece reads the cut of
its chord (`Chords.quad0_eq`, …, `Chords.quad7_eq`).

The pieces, in the order of the cycle, are `W1`, `SB1`, `W4`, `SA1`, `W3`, `SB2`, `W2`, `SA2`,
where `SA1 = S1 0`, `SB1 = S1 1`, `SA2 = S2 0` and `SB2 = S2 1`.

* The corners on the opening are the corners of the two rectangles:
  `xR A, x1 B, y1 B, x1 A, y1 A, yR B, xR B, yR A`. The edges of the opening carry the gap `G1`,
  the left side of `B` backwards, the gap `G4`, the left side of `A` backwards, the gap `G3`, the
  right side of `B` backwards, the gap `G2`, and the right side of `A` backwards.
* Two neighboring pieces share a stretch of a boundary, from the corner of a rectangle up to the
  nearer of their two ends. Its far end is the outer corner (`b0p`, …, `b7p`).
-/

namespace MinorDecomp

@[expose] public section

/-- A function on `Fin 8` from its eight values. -/
def letterFin8 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) : Fin 8 → α
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3
  | ⟨4, _⟩ => a4
  | ⟨5, _⟩ => a5
  | ⟨6, _⟩ => a6
  | ⟨7, _⟩ => a7

/-- The next place around an octagon. -/
def letterNext8 (i : Fin 8) : Fin 8 := ⟨(i.1 + 1) % 8, Nat.mod_lt _ (by norm_num)⟩

namespace LetterHandleSetup

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g : ℕ} {P_paths : Fin 2 → Fin mP → Path} {radX₀ radY₀ : Fin 2 → Fin mP → Path}
  {radG : Fin g → Path}
  (su : LetterHandleSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG)

/-! ## The corners of the rectangles -/

/-- The corner `x1` of the rectangle of family `φ`, in `G`. -/
abbrev x1' (φ : Fin 2) : ℕ := su.ext.rc.emb.vEmb (su.prep.rect φ).x1

/-- The corner `xR` of the rectangle of family `φ`, in `G`. -/
abbrev xR' (φ : Fin 2) : ℕ := su.ext.rc.emb.vEmb (su.prep.rect φ).xR

/-- The corner `y1` of the rectangle of family `φ`, in `G`. -/
abbrev y1' (φ : Fin 2) : ℕ := su.ext.rc.emb.vEmb (su.prep.rect φ).y1

/-- The corner `yR` of the rectangle of family `φ`, in `G`. -/
abbrev yR' (φ : Fin 2) : ℕ := su.ext.rc.emb.vEmb (su.prep.rect φ).yR

theorem Xb_first (φ : Fin 2) : letterSlice (su.Xb φ) 0 1 = [su.x1' φ] := by
  simp [letterSlice, Xb]

theorem Yb_first (φ : Fin 2) : letterSlice (su.Yb φ) 0 1 = [su.yR' φ] := by
  simp [letterSlice, Yb]

theorem Xb_last (φ : Fin 2) :
    letterSlice (su.Xb φ) ((su.Xb φ).length - 1) (su.Xb φ).length = [su.xR' φ] := by
  rw [letterSlice_end (le_refl _)]
  simp [Xb]

theorem Yb_last (φ : Fin 2) :
    letterSlice (su.Yb φ) ((su.Yb φ).length - 1) (su.Yb φ).length = [su.y1' φ] := by
  rw [letterSlice_end (le_refl _)]
  simp [Yb]

/-! ## The ends on the boundaries -/

/-- The place of the first contact of `radX φ a*` on the boundary `X` of `φ`. -/
def pwA (φ : Fin 2) : ℕ := (su.Xb φ).idxOf (su.wX φ su.aS)

/-- The place of the first contact of `radX φ b*` on the boundary `X` of `φ`. -/
def pwB (φ : Fin 2) : ℕ := (su.Xb φ).idxOf (su.wX φ su.bS)

/-- The place of the restriction point of path `a*` of `φ` on the boundary `X` of `φ`. -/
def pcA (φ : Fin 2) : ℕ := (su.Xb φ).idxOf (su.cX φ su.aS)

/-- The place of the restriction point of path `b*` of `φ` on the boundary `X` of `φ`. -/
def pcB (φ : Fin 2) : ℕ := (su.Xb φ).idxOf (su.cX φ su.bS)

/-- The place of the first contact of `radY φ a*` on the boundary `Y` of `φ`. -/
def qwA (φ : Fin 2) : ℕ := (su.Yb φ).idxOf (su.wY φ su.aS)

/-- The place of the first contact of `radY φ b*` on the boundary `Y` of `φ`. -/
def qwB (φ : Fin 2) : ℕ := (su.Yb φ).idxOf (su.wY φ su.bS)

/-- The place of the restriction point of path `a*` of `φ` on the boundary `Y` of `φ`. -/
def qcA (φ : Fin 2) : ℕ := (su.Yb φ).idxOf (su.cY φ su.aS)

/-- The place of the restriction point of path `b*` of `φ` on the boundary `Y` of `φ`. -/
def qcB (φ : Fin 2) : ℕ := (su.Yb φ).idxOf (su.cY φ su.bS)

/-- **The ends sit strictly inside the boundaries.** -/
theorem ends_pos (φ : Fin 2) :
    (1 ≤ su.pwA φ ∧ su.pwA φ + 2 ≤ (su.Xb φ).length) ∧
    (1 ≤ su.pwB φ ∧ su.pwB φ + 2 ≤ (su.Xb φ).length) ∧
    (1 ≤ su.pcA φ ∧ su.pcA φ + 2 ≤ (su.Xb φ).length) ∧
    (1 ≤ su.pcB φ ∧ su.pcB φ + 2 ≤ (su.Xb φ).length) ∧
    (1 ≤ su.qwA φ ∧ su.qwA φ + 2 ≤ (su.Yb φ).length) ∧
    (1 ≤ su.qwB φ ∧ su.qwB φ + 2 ≤ (su.Yb φ).length) ∧
    (1 ≤ su.qcA φ ∧ su.qcA φ + 2 ≤ (su.Yb φ).length) ∧
    (1 ≤ su.qcB φ ∧ su.qcB φ + 2 ≤ (su.Yb φ).length) :=
  ⟨su.Xb_pos (su.wX_inX φ su.aS_inner), su.Xb_pos (su.wX_inX φ su.bS_inner),
    su.Xb_pos (su.cX_inX φ su.aS_inner), su.Xb_pos (su.cX_inX φ su.bS_inner),
    su.Yb_pos (su.wY_inY φ su.aS_inner), su.Yb_pos (su.wY_inY φ su.bS_inner),
    su.Yb_pos (su.cY_inY φ su.aS_inner), su.Yb_pos (su.cY_inY φ su.bS_inner)⟩

/-- **The ends of path `a*` come before those of path `b*` on a boundary `X`, and after them on a
boundary `Y`** (`X_order`, `Y_order`). -/
theorem ends_order (φ : Fin 2) :
    su.pwA φ < su.pwB φ ∧ su.pwA φ < su.pcB φ ∧ su.pcA φ < su.pwB φ ∧ su.pcA φ < su.pcB φ ∧
    su.qwB φ < su.qwA φ ∧ su.qwB φ < su.qcA φ ∧ su.qcB φ < su.qwA φ ∧ su.qcB φ < su.qcA φ := by
  have h1 := su.aS_inner.1
  have h2 := su.bS_inner.2
  have hab := su.aS_lt_bS
  exact ⟨su.X_order h1 hab h2 (su.wX_mem_pre _ _) (su.wX_Ω _ _) (su.wX_mem_pre _ _) (su.wX_Ω _ _),
    su.X_order h1 hab h2 (su.wX_mem_pre _ _) (su.wX_Ω _ _) (su.cX_mem_pre _ _) (su.cX_Ω _ _),
    su.X_order h1 hab h2 (su.cX_mem_pre _ _) (su.cX_Ω _ _) (su.wX_mem_pre _ _) (su.wX_Ω _ _),
    su.X_order h1 hab h2 (su.cX_mem_pre _ _) (su.cX_Ω _ _) (su.cX_mem_pre _ _) (su.cX_Ω _ _),
    su.Y_order h1 hab h2 (su.wY_mem_pre _ _) (su.wY_Ω _ _) (su.wY_mem_pre _ _) (su.wY_Ω _ _),
    su.Y_order h1 hab h2 (su.cY_mem_pre _ _) (su.cY_Ω _ _) (su.wY_mem_pre _ _) (su.wY_Ω _ _),
    su.Y_order h1 hab h2 (su.wY_mem_pre _ _) (su.wY_Ω _ _) (su.cY_mem_pre _ _) (su.cY_Ω _ _),
    su.Y_order h1 hab h2 (su.cY_mem_pre _ _) (su.cY_Ω _ _) (su.cY_mem_pre _ _) (su.cY_Ω _ _)⟩

/-! ## The outer corners -/

/-- The outer corner `b0` on the boundary `X` of `A`: the later end of path `b*`. -/
def b0p : ℕ := max (su.pwB 0) (su.pcB 0)

/-- The outer corner `b1` on the boundary `X` of `B`: the earlier end of path `a*`. -/
def b1p : ℕ := min (su.pwA 1) (su.pcA 1)

/-- The outer corner `b2` on the boundary `Y` of `B`: the later end of path `a*`. -/
def b2p : ℕ := max (su.qwA 1) (su.qcA 1)

/-- The outer corner `b3` on the boundary `X` of `A`: the earlier end of path `a*`. -/
def b3p : ℕ := min (su.pwA 0) (su.pcA 0)

/-- The outer corner `b4` on the boundary `Y` of `A`: the later end of path `a*`. -/
def b4p : ℕ := max (su.qwA 0) (su.qcA 0)

/-- The outer corner `b5` on the boundary `Y` of `B`: the earlier end of path `b*`. -/
def b5p : ℕ := min (su.qwB 1) (su.qcB 1)

/-- The outer corner `b6` on the boundary `X` of `B`: the later end of path `b*`. -/
def b6p : ℕ := max (su.pwB 1) (su.pcB 1)

/-- The outer corner `b7` on the boundary `Y` of `A`: the earlier end of path `b*`. -/
def b7p : ℕ := min (su.qwB 0) (su.qcB 0)

/-! ## The cut data of the eight pieces -/

theorem cut0 : LetterCutData (su.Xb 1) (su.Xb 0) (su.pwA 1) su.b1p (su.pwB 0) su.b0p
    (su.x1' 1) (su.xR' 0) := by
  have h0 := su.ends_pos 0
  have h1 := su.ends_pos 1
  exact ⟨by unfold b1p; wr_omega, min_le_left _ _, by wr_omega, le_max_left _ _,
    by unfold b0p; wr_omega, su.Xb_first 1, su.Xb_last 0⟩

theorem cut1 : LetterCutData (su.Xb 1) (su.Yb 1) (su.pcA 1) su.b1p (su.qcA 1) su.b2p
    (su.x1' 1) (su.y1' 1) := by
  have h1 := su.ends_pos 1
  exact ⟨by unfold b1p; wr_omega, min_le_right _ _, by wr_omega, le_max_right _ _,
    by unfold b2p; wr_omega, su.Xb_first 1, su.Yb_last 1⟩

theorem cut2 : LetterCutData (su.Xb 0) (su.Yb 1) (su.pwA 0) su.b3p (su.qwA 1) su.b2p
    (su.x1' 0) (su.y1' 1) := by
  have h0 := su.ends_pos 0
  have h1 := su.ends_pos 1
  exact ⟨by unfold b3p; wr_omega, min_le_left _ _, by wr_omega, le_max_left _ _,
    by unfold b2p; wr_omega, su.Xb_first 0, su.Yb_last 1⟩

theorem cut3 : LetterCutData (su.Xb 0) (su.Yb 0) (su.pcA 0) su.b3p (su.qcA 0) su.b4p
    (su.x1' 0) (su.y1' 0) := by
  have h0 := su.ends_pos 0
  exact ⟨by unfold b3p; wr_omega, min_le_right _ _, by wr_omega, le_max_right _ _,
    by unfold b4p; wr_omega, su.Xb_first 0, su.Yb_last 0⟩

theorem cut4 : LetterCutData (su.Yb 1) (su.Yb 0) (su.qwB 1) su.b5p (su.qwA 0) su.b4p
    (su.yR' 1) (su.y1' 0) := by
  have h0 := su.ends_pos 0
  have h1 := su.ends_pos 1
  exact ⟨by unfold b5p; wr_omega, min_le_left _ _, by wr_omega, le_max_left _ _,
    by unfold b4p; wr_omega, su.Yb_first 1, su.Yb_last 0⟩

theorem cut5 : LetterCutData (su.Yb 1) (su.Xb 1) (su.qcB 1) su.b5p (su.pcB 1) su.b6p
    (su.yR' 1) (su.xR' 1) := by
  have h1 := su.ends_pos 1
  exact ⟨by unfold b5p; wr_omega, min_le_right _ _, by wr_omega, le_max_right _ _,
    by unfold b6p; wr_omega, su.Yb_first 1, su.Xb_last 1⟩

theorem cut6 : LetterCutData (su.Yb 0) (su.Xb 1) (su.qwB 0) su.b7p (su.pwB 1) su.b6p
    (su.yR' 0) (su.xR' 1) := by
  have h0 := su.ends_pos 0
  have h1 := su.ends_pos 1
  exact ⟨by unfold b7p; wr_omega, min_le_left _ _, by wr_omega, le_max_left _ _,
    by unfold b6p; wr_omega, su.Yb_first 0, su.Xb_last 1⟩

theorem cut7 : LetterCutData (su.Yb 0) (su.Xb 0) (su.qcB 0) su.b7p (su.pcB 0) su.b0p
    (su.yR' 0) (su.xR' 0) := by
  have h0 := su.ends_pos 0
  exact ⟨by unfold b7p; wr_omega, min_le_right _ _, by wr_omega, le_max_right _ _,
    by unfold b0p; wr_omega, su.Yb_first 0, su.Xb_last 0⟩

/-- The start of a chord on a boundary, read at its place. -/
theorem getD_idxOf {l : List ℕ} {v : ℕ} (h : v ∈ l) : l.getD (l.idxOf v) 0 = v := by
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem h), List.getElem_idxOf]

/-! ## The labels of the eight cuts -/

namespace Chords

variable {su} (ch : su.Chords)

theorem W1_ν : ch.W1.ν = [(su.Xb 1).getD (su.pwA 1) 0] ++ ch.W1.mid ++
    ((su.Xb 0).drop (su.pwB 0) ++ su.prep.inG1 ++ (su.Xb 1).take (su.pwA 1)) := by
  have h0 := su.ends_pos 0
  have h1 := su.ends_pos 1
  have hmA := su.mem_Xb_of_inX (su.wX_inX 1 su.aS_inner)
  have hmB := su.mem_Xb_of_inX (su.wX_inX 0 su.bS_inner)
  refine ch.W1.ν_mid (Pre := []) (Post := su.prep.inG2 ++ su.Yb 0 ++ su.prep.inG3 ++ su.Yb 1 ++
    su.prep.inG4) (by rw [Ωc_eq]; simp only [List.append_assoc, List.nil_append]) (by wr_omega)
    (by wr_omega) ?_ ?_ ?_
  · rw [ch.W1_i₁, su.Ωc_idx_X hmA, su.offX_one]
    simp only [List.length_nil, pwA]
    wr_omega
  · rw [ch.W1_i₂, su.Ωc_idx_X hmB, su.offX_zero]
    simp only [List.length_nil, pwB]
  · simp only [ch.W1_i₁, List.getElem_idxOf]; exact (getD_idxOf hmA).symm

theorem W2_ν : ch.W2.ν = [(su.Yb 0).getD (su.qwB 0) 0] ++ ch.W2.mid ++
    ((su.Xb 1).drop (su.pwB 1) ++ su.prep.inG2 ++ (su.Yb 0).take (su.qwB 0)) := by
  have h0 := su.ends_pos 0
  have h1 := su.ends_pos 1
  have hmY := su.mem_Yb_of_inY (su.wY_inY 0 su.bS_inner)
  have hmX := su.mem_Xb_of_inX (su.wX_inX 1 su.bS_inner)
  refine ch.W2.ν_mid (Pre := su.Xb 0 ++ su.prep.inG1) (Post := su.prep.inG3 ++ su.Yb 1 ++
    su.prep.inG4) (by rw [Ωc_eq]; simp only [List.append_assoc]) (by wr_omega) (by wr_omega) ?_ ?_ ?_
  · rw [ch.W2_i₁, su.Ωc_idx_Y hmY, su.offY_zero]
    simp only [List.length_append, qwB]
  · rw [ch.W2_i₂, su.Ωc_idx_X hmX, su.offX_one]
    simp only [List.length_append, pwB]
  · simp only [ch.W2_i₁, List.getElem_idxOf]; exact (getD_idxOf hmY).symm

theorem W3_ν : ch.W3.ν = [(su.Yb 1).getD (su.qwB 1) 0] ++ ch.W3.mid ++
    ((su.Yb 0).drop (su.qwA 0) ++ su.prep.inG3 ++ (su.Yb 1).take (su.qwB 1)) := by
  have h0 := su.ends_pos 0
  have h1 := su.ends_pos 1
  have hmB := su.mem_Yb_of_inY (su.wY_inY 1 su.bS_inner)
  have hmA := su.mem_Yb_of_inY (su.wY_inY 0 su.aS_inner)
  refine ch.W3.ν_mid (Pre := su.Xb 0 ++ su.prep.inG1 ++ su.Xb 1 ++ su.prep.inG2)
    (Post := su.prep.inG4) (by rw [Ωc_eq]) (by wr_omega) (by wr_omega)
    ?_ ?_ ?_
  · rw [ch.W3_i₁, su.Ωc_idx_Y hmB, su.offY_one]
    simp only [List.length_append, qwB]
  · rw [ch.W3_i₂, su.Ωc_idx_Y hmA, su.offY_zero]
    simp only [List.length_append, qwA]
  · simp only [ch.W3_i₁, List.getElem_idxOf]; exact (getD_idxOf hmB).symm

theorem W4_ν : ch.W4.ν = [(su.Xb 0).getD (su.pwA 0) 0] ++ ch.W4.mid ++
    ((su.Yb 1).drop (su.qwA 1) ++ su.prep.inG4 ++ (su.Xb 0).take (su.pwA 0)) := by
  have h0 := su.ends_pos 0
  have h1 := su.ends_pos 1
  have hmX := su.mem_Xb_of_inX (su.wX_inX 0 su.aS_inner)
  have hmY := su.mem_Yb_of_inY (su.wY_inY 1 su.aS_inner)
  refine ch.W4.ν_wrap (Mid := su.prep.inG1 ++ su.Xb 1 ++ su.prep.inG2 ++ su.Yb 0 ++
    su.prep.inG3) (by rw [Ωc_eq]; simp only [List.append_assoc]) (by wr_omega) (by wr_omega) ?_ ?_ ?_
  · rw [ch.W4_i₁, su.Ωc_idx_X hmX, su.offX_zero]
    simp only [pwA]
    wr_omega
  · rw [ch.W4_i₂, su.Ωc_idx_Y hmY, su.offY_one]
    simp only [List.length_append, qwA]
    wr_omega
  · simp only [ch.W4_i₁, List.getElem_idxOf]; exact (getD_idxOf hmX).symm

theorem S1_ν (φ : Fin 2) : (ch.S1 φ).ν = [(su.Xb φ).getD (su.pcA φ) 0] ++ (ch.S1 φ).mid ++
    ((su.Yb φ).drop (su.qcA φ) ++ su.Ls φ ++ (su.Xb φ).take (su.pcA φ)) := by
  have h := su.ends_pos φ
  have hmX := su.mem_Xb_of_inX (su.cX_inX φ su.aS_inner)
  have hmY := su.mem_Yb_of_inY (su.cY_inY φ su.aS_inner)
  refine (ch.S1 φ).ν_wrap (Mid := su.Rs φ) rfl (by wr_omega) (by wr_omega) ?_ ?_ ?_
  · rw [ch.S1_i₁, su.Λ_idx_X hmX]
    simp only [pcA]
  · rw [ch.S1_i₂, su.Λ_idx_Y hmY]
    simp only [qcA]
  · simp only [ch.S1_i₁, List.getElem_idxOf]; exact (getD_idxOf hmX).symm

theorem S2_ν (φ : Fin 2) : (ch.S2 φ).ν = [(su.Yb φ).getD (su.qcB φ) 0] ++ (ch.S2 φ).mid ++
    ((su.Xb φ).drop (su.pcB φ) ++ su.Rs φ ++ (su.Yb φ).take (su.qcB φ)) := by
  have h := su.ends_pos φ
  have hmX := su.mem_Xb_of_inX (su.cX_inX φ su.bS_inner)
  have hmY := su.mem_Yb_of_inY (su.cY_inY φ su.bS_inner)
  refine (ch.S2 φ).ν_mid (Pre := []) (Post := su.Ls φ) (by rw [Λ, List.nil_append]) (by wr_omega)
    (by wr_omega) ?_ ?_ ?_
  · rw [ch.S2_i₁, su.Λ_idx_Y hmY]
    simp only [List.length_nil, qcB]
    wr_omega
  · rw [ch.S2_i₂, su.Λ_idx_X hmX]
    simp only [List.length_nil, pcB]
    wr_omega
  · simp only [ch.S2_i₁, List.getElem_idxOf]; exact (getD_idxOf hmY).symm

/-! ## The labels -/

/-- The outer side of a piece read forwards, from its outer corner on `Q` to the one on `P`. -/
abbrev outerF (P Q mid : List ℕ) (t bp e bq : ℕ) : List ℕ :=
  (letterSlice P (bp + 1) (t + 1) ++ mid ++ letterSlice Q e bq).reverse

/-- The outer side of a piece read backwards, from its outer corner on `P` to the one on `Q`. -/
abbrev outerB (P Q mid : List ℕ) (t bp e bq : ℕ) : List ℕ :=
  letterSlice P (bp + 1) (t + 1) ++ mid ++ letterSlice Q e bq

/-- **The labels of the cycle skeleton of a handle.** The pieces are, in turn, `W1`, `S1 1`,
`W4`, `S1 0`, `W3`, `S2 1`, `W2`, `S2 0`. -/
def labels : LetterRingLabels 8 where
  sc := letterNext8
  a := letterFin8 (su.xR' 0) (su.x1' 1) (su.y1' 1) (su.x1' 0) (su.y1' 0) (su.yR' 1) (su.xR' 1)
    (su.yR' 0)
  b := letterFin8 ((su.Xb 0).getD su.b0p 0) ((su.Xb 1).getD su.b1p 0) ((su.Yb 1).getD su.b2p 0)
    ((su.Xb 0).getD su.b3p 0) ((su.Yb 0).getD su.b4p 0) ((su.Yb 1).getD su.b5p 0)
    ((su.Xb 1).getD su.b6p 0) ((su.Yb 0).getD su.b7p 0)
  inI := letterFin8 su.prep.inG1 (su.Ls 1).reverse su.prep.inG4 (su.Ls 0).reverse su.prep.inG3
    (su.Rs 1).reverse su.prep.inG2 (su.Rs 0).reverse
  inO := letterFin8
    (outerF (su.Xb 1) (su.Xb 0) ch.W1.mid (su.pwA 1) su.b1p (su.pwB 0) su.b0p)
    (outerB (su.Xb 1) (su.Yb 1) (ch.S1 1).mid (su.pcA 1) su.b1p (su.qcA 1) su.b2p)
    (outerF (su.Xb 0) (su.Yb 1) ch.W4.mid (su.pwA 0) su.b3p (su.qwA 1) su.b2p)
    (outerB (su.Xb 0) (su.Yb 0) (ch.S1 0).mid (su.pcA 0) su.b3p (su.qcA 0) su.b4p)
    (outerF (su.Yb 1) (su.Yb 0) ch.W3.mid (su.qwB 1) su.b5p (su.qwA 0) su.b4p)
    (outerB (su.Yb 1) (su.Xb 1) (ch.S2 1).mid (su.qcB 1) su.b5p (su.pcB 1) su.b6p)
    (outerF (su.Yb 0) (su.Xb 1) ch.W2.mid (su.qwB 0) su.b7p (su.pwB 1) su.b6p)
    (outerB (su.Yb 0) (su.Xb 0) (ch.S2 0).mid (su.qcB 0) su.b7p (su.pcB 0) su.b0p)
  inR := letterFin8
    (letterSlice (su.Xb 0) (su.b0p + 1) ((su.Xb 0).length - 1)).reverse
    (letterSlice (su.Xb 1) 1 su.b1p)
    (letterSlice (su.Yb 1) (su.b2p + 1) ((su.Yb 1).length - 1)).reverse
    (letterSlice (su.Xb 0) 1 su.b3p)
    (letterSlice (su.Yb 0) (su.b4p + 1) ((su.Yb 0).length - 1)).reverse
    (letterSlice (su.Yb 1) 1 su.b5p)
    (letterSlice (su.Xb 1) (su.b6p + 1) ((su.Xb 1).length - 1)).reverse
    (letterSlice (su.Yb 0) 1 su.b7p)

/-! ## Each octagon side reads the cut of its chord -/

theorem quad0_eq : ∃ r, ch.labels.quad 0 = ch.W1.ν.rotate r := by
  rw [W1_ν]
  simpa only [LetterRingLabels.quad, labels, letterNext8, letterFin8, outerF,
    List.reverse_reverse] using su.cut0.letterCut_fwd ch.W1.mid su.prep.inG1

theorem quad1_eq : ∃ r, ch.labels.quad 1 = ((((ch.S1 1).ν).rotate r).rotate 1).reverse := by
  rw [S1_ν]
  simpa only [LetterRingLabels.quad, labels, letterNext8, letterFin8, outerB,
    List.reverse_reverse] using su.cut1.letterCut_rev (ch.S1 1).mid (su.Ls 1)

theorem quad2_eq : ∃ r, ch.labels.quad 2 = ch.W4.ν.rotate r := by
  rw [W4_ν]
  simpa only [LetterRingLabels.quad, labels, letterNext8, letterFin8, outerF,
    List.reverse_reverse] using su.cut2.letterCut_fwd ch.W4.mid su.prep.inG4

theorem quad3_eq : ∃ r, ch.labels.quad 3 = ((((ch.S1 0).ν).rotate r).rotate 1).reverse := by
  rw [S1_ν]
  simpa only [LetterRingLabels.quad, labels, letterNext8, letterFin8, outerB,
    List.reverse_reverse] using su.cut3.letterCut_rev (ch.S1 0).mid (su.Ls 0)

theorem quad4_eq : ∃ r, ch.labels.quad 4 = ch.W3.ν.rotate r := by
  rw [W3_ν]
  simpa only [LetterRingLabels.quad, labels, letterNext8, letterFin8, outerF,
    List.reverse_reverse] using su.cut4.letterCut_fwd ch.W3.mid su.prep.inG3

theorem quad5_eq : ∃ r, ch.labels.quad 5 = ((((ch.S2 1).ν).rotate r).rotate 1).reverse := by
  rw [S2_ν]
  simpa only [LetterRingLabels.quad, labels, letterNext8, letterFin8, outerB,
    List.reverse_reverse] using su.cut5.letterCut_rev (ch.S2 1).mid (su.Rs 1)

theorem quad6_eq : ∃ r, ch.labels.quad 6 = ch.W2.ν.rotate r := by
  rw [W2_ν]
  simpa only [LetterRingLabels.quad, labels, letterNext8, letterFin8, outerF,
    List.reverse_reverse] using su.cut6.letterCut_fwd ch.W2.mid su.prep.inG2

theorem quad7_eq : ∃ r, ch.labels.quad 7 = ((((ch.S2 0).ν).rotate r).rotate 1).reverse := by
  rw [S2_ν]
  simpa only [LetterRingLabels.quad, labels, letterNext8, letterFin8, outerB,
    List.reverse_reverse] using su.cut7.letterCut_rev (ch.S2 0).mid (su.Rs 0)

end Chords

end LetterHandleSetup

end

end MinorDecomp
