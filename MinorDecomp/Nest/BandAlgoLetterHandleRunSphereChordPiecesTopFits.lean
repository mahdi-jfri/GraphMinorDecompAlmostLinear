/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordPiecesTopViews
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Item 1: The Word Bounds of `lhRunBuildChordPieces`

Each call of `lhRunBuildChordPieces` (`Nest/BandAlgoLetterHandleRunSphereChordPiecesTop.lean`)
asks that its pointers and lists fit in a word. This file proves these bounds from the pure
facts of the run (`LhRunChordPiecesNeeds`) and from where the program puts its outputs: the
boundaries from `hp + 145`, the paths `W` after them, then the copied paths, the chords and the
skeleton.

The main results are `lhRunChordTop_banksValid` (the facts of `lhRunSphChordBanksSpec`),
`lhRunChordTop_railsValid` (those of `lhRunSphChordCopyRailsSpec`) and `lhRunChordTop_po_fits`
(the pointers of the chord tables fit, as `lhRunSphChordSkelSpec` and the published post ask).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

attribute [local irreducible] letterHandleCropDet letterHandleRectDet letterRefineDet
  letterHandleSphereDet

/-! ## 1. The parts of the fit facts that the calls use -/

/-- The bounds of a rectangle that the calls use. -/
public theorem lhRunChordTop_rectFits {pt : LhRunRectPtrs} {G : Graph} {rc : LetterCrossRectDet}
    {w : ℕ} (h : pt.Fits G rc w) :
    pt.pDesc + 38 < 2 ^ w ∧ G.n < 2 ^ w ∧
    pt.pRailsS + (Transaction.mk rc.rails_S).encode.length < 2 ^ w ∧
    pt.pInX + rc.inX.length < 2 ^ w ∧ pt.pInR + rc.inR.length < 2 ^ w ∧
    pt.pInY + rc.inY.length < 2 ^ w ∧ pt.pInL + rc.inL.length < 2 ^ w := by
  obtain ⟨h1, -, h3, -, h5, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h20, h21, h22, h23⟩ := h
  exact ⟨h1, by wr_omega, h5, h20, h21, h22, h23⟩

/-- The bounds of the restriction that the calls use. -/
public theorem lhRunChordTop_cropFits {pt : LhRunCropPtrs} {idx : Lemma107Idx} {w : ℕ}
    (h : pt.Fits idx w) :
    pt.pDesc + 52 < 2 ^ w ∧ pt.pOmG + (letterHandleCropDet idx).ring.Ω_g.length < 2 ^ w := by
  obtain ⟨h1, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h26, -⟩ := h
  exact ⟨h1, h26⟩

/-- The bounds of a refined map that the calls use. -/
public theorem lhRunChordTop_refFits {pt : LhRunRefOnePtrs} {G : Graph} {M0 : NodeMap}
    {cells : List Cell} {w : ℕ} (h : pt.Fits G M0 cells w) :
    pt.pDesc + 11 < 2 ^ w ∧ pt.pT0 + (letterRefineDet M0 cells).M.F < 2 ^ w ∧
    pt.pT1 + (letterRefineDet M0 cells).M.F < 2 ^ w := by
  obtain ⟨h1, h2, h3, -⟩ := h
  exact ⟨h1, h2, h3⟩

/-! ## 2. The facts of the boundaries -/

set_option maxHeartbeats 1000000 in
/-- **The facts of `lhRunSphChordBanksSpec` in the run**, with the boundaries from `hpB` and the
summary words at `pMeta` and `pMeta + 14`. -/
public theorem lhRunChordTop_banksValid {w : ℕ} (x : LhRunBuildChordPiecesInput)
    (hN : LhRunChordPiecesNeeds w x.idx x.st) (hFcr : x.pCr.Fits x.idx w)
    (hF0 : x.pRc0.Fits x.idx.S.graph (lhRcD x.idx x.st 0) w)
    (hF1 : x.pRc1.Fits x.idx.S.graph (lhRcD x.idx x.st 1) w)
    (hFrf : x.pRf.Fits x.idx (letterHandleCropDet x.idx) (lhRcD x.idx x.st) w)
    (hpB pMeta : ℕ)
    (hhp : hpB + lhRunSphChordBanksSpace (lhRcD x.idx x.st 0) (lhRcD x.idx x.st 1)
      (letterHandleCropDet x.idx).ring.Ω_g.length < 2 ^ w)
    (hpM : pMeta + 32 < 2 ^ w) (hw : 128 < 2 ^ w) :
    LhRunSphChordBanksValid w (lhRunChordTopBanksIn x hN.hole_lt) x.pCr.pDesc x.pRc0.pDesc
      x.pRc1.pDesc x.pRf.ann.pDesc hpB pMeta (pMeta + 14) := by
  obtain ⟨hR0d, hn0, -, hX0, hR0, hY0, hL0⟩ := lhRunChordTop_rectFits hF0
  obtain ⟨hR1d, -, -, hX1, hR1, hY1, hL1⟩ := lhRunChordTop_rectFits hF1
  obtain ⟨hCd, hOm⟩ := lhRunChordTop_cropFits hFcr
  obtain ⟨hAd, hT0, hT1⟩ := lhRunChordTop_refFits hFrf.1
  obtain ⟨hP1, hP2, hP3, hP4⟩ := hN.parts
  have c0 := hN.corners 0
  have c1 := hN.corners 1
  have hCL : (lhRunChordTopBanksIn x hN.hole_lt).dCr.length = 52 := rfl
  have hAL : (lhRunChordTopBanksIn x hN.hole_lt).dRfA.length = 11 := rfl
  exact
    { hdCrL := by wr_omega
      hdRc0L := rfl
      hdRc1L := rfl
      hdRfAL := by wr_omega
      hc8 := rfl
      hc12 := rfl
      hc47 := rfl
      hrf2 := rfl
      hrf3 := rfl
      hr0_5 := rfl
      hr0_6 := rfl
      hr0_7 := rfl
      hr0_8 := rfl
      hr0_9 := rfl
      hr0_10 := rfl
      hr0_11 := rfl
      hr0_12 := rfl
      hr0_34 := rfl
      hr0_35 := rfl
      hr0_36 := rfl
      hr0_37 := rfl
      hr1_5 := rfl
      hr1_6 := rfl
      hr1_7 := rfl
      hr1_8 := rfl
      hr1_9 := rfl
      hr1_10 := rfl
      hr1_11 := rfl
      hr1_12 := rfl
      hr1_34 := rfl
      hr1_35 := rfl
      hr1_36 := rfl
      hr1_37 := rfl
      hPart1 := hP1
      hPart2 := hP2
      hPart3 := hP3
      hPart4 := hP4
      hx1A := c0.1.trans hn0
      hxRA := c0.2.1.trans hn0
      hyRA := c0.2.2.1.trans hn0
      hy1A := c0.2.2.2.trans hn0
      hx1B := c1.1.trans hn0
      hxRB := c1.2.1.trans hn0
      hyRB := c1.2.2.1.trans hn0
      hy1B := c1.2.2.2.trans hn0
      hpCrop := by wr_omega
      hpRect0 := hR0d
      hpRect1 := hR1d
      hpRefA := hAd
      hpOmG := hOm
      hpT0A := hT0
      hpT1A := hT1
      hpInX0 := hX0
      hpInR0 := hR0
      hpInY0 := hY0
      hpInL0 := hL0
      hpInX1 := hX1
      hpInR1 := hR1
      hpInY1 := hY1
      hpInL1 := hL1
      hhp := hhp
      hpMeta0 := by wr_omega
      hpMeta14 := by wr_omega
      hw4 := by wr_omega }

/-- The eleven boundaries and gaps at `m` fit in a word. -/
@[expose] public def LhRunChordBanksFit (sp : LetterHandleSphereDet) (m : List ℕ) (w : ℕ) : Prop :=
  m.getD 0 0 + (sp.Xb 0).length < 2 ^ w ∧ m.getD 1 0 + (sp.Yb 0).length < 2 ^ w ∧
  m.getD 2 0 + (sp.Λ 0).length < 2 ^ w ∧
  m.getD 3 0 + (sp.Xb 1).length < 2 ^ w ∧ m.getD 4 0 + (sp.Yb 1).length < 2 ^ w ∧
  m.getD 5 0 + (sp.Λ 1).length < 2 ^ w ∧
  m.getD 6 0 + sp.Ωc.length < 2 ^ w ∧
  m.getD 7 0 + sp.inG1.length < 2 ^ w ∧ m.getD 8 0 + sp.inG2.length < 2 ^ w ∧
  m.getD 9 0 + sp.inG3.length < 2 ^ w ∧ m.getD 10 0 + sp.inG4.length < 2 ^ w

/-- The boundaries and gaps that `lhRunSphChordBanks` writes from `hpB` fit in a word. -/
public theorem lhRunChordTop_banks_fit {w : ℕ} (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (hN : LhRunChordPiecesNeeds w idx st) (hpB : ℕ)
    (hhp : hpB + lhRunSphChordBanksSpace (lhRcD idx st 0) (lhRcD idx st 1)
      (letterHandleCropDet idx).ring.Ω_g.length < 2 ^ w) :
    LhRunChordBanksFit (lhSpD idx st)
      (lhRunSphChordBanksMeta14 hpB (lhRcD idx st 0) (lhRcD idx st 1)
        (letterHandleCropDet idx).ring.Ω_g.length) w := by
  have x0 := hN.xb_len 0
  have x1 := hN.xb_len 1
  have y0 := hN.yb_len 0
  have y1 := hN.yb_len 1
  have l0 := hN.lam_len 0
  have l1 := hN.lam_len 1
  have hom := hN.om_len
  obtain ⟨g1, g2, g3, g4⟩ := hN.gap_len
  simp only [lhRunSphChordBanksSpace, lhRunSphChordBanksOneSpace, lhRunSphChordOmegaSpace]
    at hhp
  simp only [LhRunChordBanksFit, lhRunSphChordBanksMeta14, List.getD_cons_zero,
    List.getD_cons_succ, List.length_append, List.length_cons, List.length_nil,
    lhRunSphChordBanksOneSpace]
  wr_omega

/-! ## 3. The facts of the copied paths -/

/-- **The facts of `lhRunSphChordCopyRailsSpec` in the run**, with the summary words at `pOut`
and the paths copied to `h2`. -/
public theorem lhRunChordTop_railsValid {w : ℕ} (x : LhRunBuildChordPiecesInput)
    (hN : LhRunChordPiecesNeeds w x.idx x.st)
    (hF0 : x.pRc0.Fits x.idx.S.graph (lhRcD x.idx x.st 0) w)
    (hF1 : x.pRc1.Fits x.idx.S.graph (lhRcD x.idx x.st 1) w) (pOut h2 : ℕ)
    (hpO : pOut + 12 < 2 ^ w)
    (hh2 : h2 + lhRunSphChordRailsUsed (lhRunChordRails0 x.idx x.st) < 2 ^ w)
    (hw : 128 < 2 ^ w) :
    LhRunSphChordCopyRailsValid w (lhRunChordTopRailsIn x) x.pRc0.pRailsS
      x.pRc1.pRailsS pOut h2 := by
  obtain ⟨-, -, hS0, -⟩ := lhRunChordTop_rectFits hF0
  obtain ⟨-, -, hS1, -⟩ := lhRunChordTop_rectFits hF1
  have hn := hN.n_ge
  have r0 := hN.rails_len 0
  have r1 := hN.rails_len 1
  exact
    { ha0 := by show 3 * x.idx.n + 4 < (lhRcD x.idx x.st 0).rails_S.length; wr_omega
      hb0 := by show 5 * x.idx.n - 5 < (lhRcD x.idx x.st 0).rails_S.length; wr_omega
      ha1 := by show 3 * x.idx.n + 4 < (lhRcD x.idx x.st 1).rails_S.length; wr_omega
      hb1 := by show 5 * x.idx.n - 5 < (lhRcD x.idx x.st 1).rails_S.length; wr_omega
      hE0 := (hN.rails_e 0).1
      hE1 := (hN.rails_e 0).2
      hE2 := (hN.rails_e 1).1
      hE3 := (hN.rails_e 1).2
      hCap := le_refl _
      hpRails0 := hS0
      hpRails1 := hS1
      hpOut12 := hpO
      hpBuf := hh2
      hw2 := by wr_omega }

/-- The four paths copied to `pBuf` end at or before `pBuf` plus the words they use. -/
public theorem lhRunChordTop_qS_in (r : LhRunSphChordCopyRailsInput) (pBuf : ℕ) :
    LhRunPaths4In (lhRunSphChordRails4 r).1 (lhRunSphChordRails4 r).2.1
      (lhRunSphChordRails4 r).2.2.1 (lhRunSphChordRails4 r).2.2.2 (lhRunChordTopQS r pBuf)
      (pBuf + lhRunSphChordRailsUsed r) := by
  simp only [LhRunPaths4In, lhRunChordTopQS, lhRunSphChordRailsUsed, lhRunSphChordRails4,
    List.getD_cons_zero, List.getD_cons_succ]
  wr_omega

/-- Four paths that end at or before `e < 2 ^ w` fit in a word. -/
public theorem lhRunChordTop_paths4Fits {P0 P1 P2 P3 : Path} {q : List ℕ} {e w : ℕ}
    (h : LhRunPaths4In P0 P1 P2 P3 q e) (he : e < 2 ^ w) : LhRunPaths4Fits P0 P1 P2 P3 q w := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

/-! ## 4. The pointers of the chord tables -/

/-- The tables of one chord built from `a` fit in a word when its block does. -/
public theorem lhRunChordTop_chordFits {w : ℕ} (c : LhRunChordOneIn) (a : ℕ)
    (hR : LhRunChordOneRoom c) (ha : a + lhRunChordOneSpace c < 2 ^ w) :
    (lhRunChordOnePtrs c a).Fits c.pc w ∧
    lhRunChordOneSide c a + 3 * c.M.F + 1 + 4 * c.pc.piece.F < 2 ^ w ∧
    lhRunChordOneSide c a + c.pc.side.length < 2 ^ w ∧
    lhRunChordOneSide c a + 2 * c.M.F + c.pc.otn.length < 2 ^ w := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hR
  simp only [LhRunChordPtrs.Fits, lhRunChordOnePtrs, lhRunChordOneSide]
  exact ⟨⟨by wr_omega, by wr_omega⟩, by wr_omega, by wr_omega, by wr_omega⟩

/-- Each chord's block lies in the heap of the eight chords. -/
public theorem lhRunChordTop_addr_le (d : LhRunChordEightData) (hp : ℕ) :
    ∀ k < 8, d.addr hp k + d.S k ≤ hp + d.space := by
  intro k hk
  interval_cases k <;> simp [LhRunChordEightData.addr, LhRunChordEightData.space] <;> wr_omega

/-- The bounds of chord `k` of the eight chords built from `h3`, with its piece named by `pc`. -/
theorem lhRunChordTop_chordK {w : ℕ} (d : LhRunChordEightData) (h3 : ℕ)
    (hOk : d.Ok w) (hR : ∀ k < 8, LhRunChordOneRoom (d.chord k))
    (h3e : h3 + d.space < 2 ^ w) (k : ℕ) (hk : k < 8) :
    (d.ptr h3 k).Fits (d.pcs.getD k d.sp.W1) w ∧
    d.side h3 k + 3 * (d.chord k).M.F + 1 + 4 * (d.pcs.getD k d.sp.W1).piece.F < 2 ^ w ∧
    d.side h3 k + (d.pcs.getD k d.sp.W1).side.length < 2 ^ w ∧
    d.side h3 k + 2 * (d.chord k).M.F + (d.pcs.getD k d.sp.W1).otn.length < 2 ^ w := by
  rw [← (hOk k hk).2]
  exact lhRunChordTop_chordFits (d.chord k) (d.addr h3 k) (hR k hk)
    (by have := lhRunChordTop_addr_le d h3 k hk; unfold LhRunChordEightData.S at this; wr_omega)

/-- **The pointers of the chord tables of the run fit in a word**, when the boundaries at `m` fit,
the first 145 words from `hp` fit, the chords from `h3` fit and the flat list at `h4` fits. -/
public theorem lhRunChordTop_po_fits {w : ℕ} (d : LhRunChordEightData) (m : List ℕ)
    (hp h3 h4 : ℕ) (hOk : d.Ok w) (hR : ∀ k < 8, LhRunChordOneRoom (d.chord k))
    (hB : LhRunChordBanksFit d.sp m w) (hhp : hp + 145 < 2 ^ w) (h3e : h3 + d.space < 2 ^ w)
    (h4e : h4 + (lhRunSphSkelEdges d.rc d.sp).flatten.length < 2 ^ w) :
    (lhRunChordTopPo d m hp h3 h4).Fits d.rc d.sp w := by
  have c := lhRunChordTop_chordK d h3 hOk hR h3e
  unfold LhRunChordBuildPtrs.Fits
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := hB
  refine ⟨by show hp + 48 < 2 ^ w; wr_omega, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10,
    (c 0 (by decide)).1, (c 1 (by decide)).1, (c 2 (by decide)).1, (c 3 (by decide)).1,
    (c 4 (by decide)).1, (c 5 (by decide)).1, (c 6 (by decide)).1, (c 7 (by decide)).1,
    by show hp + 48 + 8 < 2 ^ w; wr_omega, by show hp + 80 + 16 < 2 ^ w; wr_omega,
    by show hp + 96 + 25 < 2 ^ w; wr_omega, h4e, by show hp + 56 + 8 < 2 ^ w; wr_omega, rfl,
    ?_, by show hp + 64 + 8 < 2 ^ w; wr_omega, rfl, ?_, by show hp + 72 + 8 < 2 ^ w; wr_omega, rfl,
    ?_⟩
  · intro i hi
    interval_cases i
    · exact (c 0 (by decide)).2.1
    · exact (c 6 (by decide)).2.1
    · exact (c 3 (by decide)).2.1
    · exact (c 4 (by decide)).2.1
    · exact (c 2 (by decide)).2.1
    · exact (c 7 (by decide)).2.1
    · exact (c 1 (by decide)).2.1
    · exact (c 5 (by decide)).2.1
  · intro i hi
    interval_cases i
    · exact (c 0 (by decide)).2.2.1
    · exact (c 6 (by decide)).2.2.1
    · exact (c 3 (by decide)).2.2.1
    · exact (c 4 (by decide)).2.2.1
    · exact (c 2 (by decide)).2.2.1
    · exact (c 7 (by decide)).2.2.1
    · exact (c 1 (by decide)).2.2.1
    · exact (c 5 (by decide)).2.2.1
  · intro i hi
    interval_cases i
    · exact (c 0 (by decide)).2.2.2
    · exact (c 6 (by decide)).2.2.2
    · exact (c 3 (by decide)).2.2.2
    · exact (c 4 (by decide)).2.2.2
    · exact (c 2 (by decide)).2.2.2
    · exact (c 7 (by decide)).2.2.2
    · exact (c 1 (by decide)).2.2.2
    · exact (c 5 (by decide)).2.2.2

end MinorDecomp
