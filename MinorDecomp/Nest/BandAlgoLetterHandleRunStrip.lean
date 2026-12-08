/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunTabs
public import MinorDecomp.Nest.BandAlgoLetterHandleCertStrip
import all MinorDecomp.Nest.BandAlgoLetterHandleCertStrip
public import MinorDecomp.Wall.StripCutsAlgoMain
import MinorDecomp.Nest.BandAlgoLetterHandleRunStripAux
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 2a Strip Call of the Handle Lemma 10.7 Program (`lhRunStrip`)

Implements and specifies Call 12 of the handle Lemma 10.7 Word-RAM program (`bandLetterHandleRun`):
between Stage (a) (`lhRunCrop`, producing `lhRunCropTabs`) and Stage (b) (`lhRunRect` /
`bandStripRect`, consuming `M_Z`, `Q_orig.encode`, and the unpacked strip hit tables of each
family).

- `lhRunStripHitMem`: unpacked memory footprint of `flatBlockHitOut` for one planar strip
  `sp : LetterStripPart`, exposing `sp.XQ`, `sp.YQ`, `sp.M_V`, `sp.M_E`, `sp.R_st.encode`, and
  the 8-word header directly for `bandStripPartTabs`.
- `lhRunStripInSz`, `lhRunStripSpace`, `lhRunStripCost`: exact input size, heap space, and
  explicit time bound (with the strip entry's cost `C idx.p * lhRunStripInSz idx` as a term).
- `lhRunStrip`: reads the 20 Stage (a) restriction pointers and lengths from the 52-word descriptor
  `LhRunCropPtrs.desc`, carves the 6-word pointer record `[mzOut, q1Out, out1Buf, q2Out, out2Buf,
  newHp]`, `M_Z`, `Q₁_orig`, `out1Buf`, `Q₂_orig`, `out2Buf`, and strip heap from `hp`, calls
  the two-family strip entry (`stripCutsTwoSpec w C`), writes the 6-word descriptor at `hp`,
  and returns `newHp`.
- `lhRunStripSpec`: preserves `lhRunInputTabs * lhRunCropTabs`, delivers a decoded strip output
  `st : LetterHandleStripOut` meeting the exact strip hypothesis of `letterHandleDet_certifies`
  (`LetterHandleStripHyp`), and owns `M_Z`, both `Q_orig.encode` buffers with their trailing
  blocks, both `lhRunStripHitMem` records, and `Assn.free newHp rem`.
- `lhRunStrip_meets`: proves `Meets` for `lhRunStrip` against `lhRunStripSpec` with cost
  `lhRunStripCost`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Unpacked memory footprint of `flatBlockHitOut` for one planar strip `sp : LetterStripPart`
(storing `sp.XQ` at `outBuf + 8`, `sp.YQ` at `outBuf + 8 + S.sites.length`, `sp.M_V`, `sp.M_E`,
`origV`, `origE`, the 8-word header, and `Assn.list rPtr sp.R_st.encode`). -/
def lhRunStripHitMem (outBuf hpEnd : ℕ) (S : Society) (sp : LetterStripPart) (rPtr : ℕ) : Assn :=
  let n := S.graph.n
  let m := S.graph.m
  let sLen := S.sites.length
  let origV := subOrigV n (markPred sp.M_V)
  let origE := maskOrigE S.graph sp.M_E
  (outBuf ↦ sp.XQ.length) * (outBuf + 1 ↦ sp.YQ.length) *
  (outBuf + 2 ↦ 1) * (outBuf + 3 ↦ origV.length) * (outBuf + 4 ↦ origE.length) *
  (outBuf + 5 ↦ rPtr) * (outBuf + 6 ↦ sp.R_st.encode.length) * (outBuf + 7 ↦ hpEnd) *
  Assn.list (outBuf + 8) sp.XQ * Assn.block (outBuf + 8 + sp.XQ.length) (sLen - sp.XQ.length) *
  Assn.list (outBuf + 8 + sLen) sp.YQ *
  Assn.block (outBuf + 8 + sLen + sp.YQ.length) (sLen - sp.YQ.length) *
  Assn.list (outBuf + 8 + 2 * sLen) sp.M_V *
  Assn.list (outBuf + 8 + 2 * sLen + n) sp.M_E *
  Assn.list (outBuf + 8 + 2 * sLen + n + m) origV *
  Assn.block (outBuf + 8 + 2 * sLen + n + m + origV.length) (n - origV.length) *
  Assn.list (outBuf + 8 + 2 * sLen + 2 * n + m) origE *
  Assn.block (outBuf + 8 + 2 * sLen + 2 * n + m + origE.length) (m - origE.length) *
  Assn.list rPtr sp.R_st.encode

/-- Input size of `stripCutsTwoSpec` on the Stage (a) restricted society and both families,
matching `stripTwoInputSize` on `letterHandleStripInput`. -/
noncomputable def lhRunStripInSz (idx : Lemma107Idx) : ℕ :=
  let cr := letterHandleCropDet idx
  let rc := cr.ring
  let r0Len := (lhRing idx (idx.c + 1)).verts.length
  stripTwoInputSize rc.S_g (cr.P_crop 0) (cr.P_crop 1) r0Len

/-- Free heap words (from `hp`) consumed by `lhRunStrip`: 6-word descriptor `[mzOut, q1Out,
out1Buf, q2Out, out2Buf, newHp]` at `hp`, `M_Z` (`ng`), `Q₁_orig` buffer (`tx1Len`), `out1Buf`,
`Q₂_orig` buffer (`tx2Len`), `out2Buf`, and `C idx.p * lhRunStripInSz idx` for `stripCutsTwo`. -/
noncomputable def lhRunStripSpace (C : ℕ → ℕ) (idx : Lemma107Idx) : ℕ :=
  let cr := letterHandleCropDet idx
  let rc := cr.ring
  let ng := rc.S_g.graph.n
  let mg := rc.S_g.graph.m
  let sLen := rc.S_g.sites.length
  let tx1Len := (cr.P_crop 0).encode.length
  let tx2Len := (cr.P_crop 1).encode.length
  6 + ng + tx1Len + flatBlockOutSpace ng mg sLen + tx2Len + flatBlockOutSpace ng mg sLen +
    C idx.p * lhRunStripInSz idx

/-- Explicit time bound of `lhRunStrip`, with the cost `C idx.p * lhRunStripInSz idx` of the
two-family strip entry as a term. -/
noncomputable def lhRunStripCost (C : ℕ → ℕ) (idx : Lemma107Idx) : ℕ :=
  C idx.p * lhRunStripInSz idx + 700

/-- Call 12 of the handle Lemma 10.7 program: reads the Stage (a) restriction pointers and lengths
from `pCropDesc`, allocates `M_Z`, `Q₁_orig`, `out1Buf`, `Q₂_orig`, `out2Buf`, and strip heap from
`hp + 6`, invokes the two-family strip entry `stripTwoP`, stores
`[mzOut, q1Out, out1Buf, q2Out, out2Buf, newHp]` at `hp .. hp + 5`, and returns `newHp`. -/
wram_def lhRunStrip (stripTwoP : ℕ) (pParam, n, pCropDesc, hp) {
  ng := mem[pCropDesc + 10]
  mg := mem[pCropDesc + 11]
  sLen := mem[pCropDesc + 12]
  x1Len := mem[pCropDesc + 13]
  y1Len := mem[pCropDesc + 14]
  tx1Len := mem[pCropDesc + 15]
  x2Len := mem[pCropDesc + 16]
  y2Len := mem[pCropDesc + 17]
  tx2Len := mem[pCropDesc + 18]
  r0Len := mem[pCropDesc + 19]
  g := mem[pCropDesc + 35]
  sp := mem[pCropDesc + 36]
  xp1 := mem[pCropDesc + 37]
  yp1 := mem[pCropDesc + 38]
  xp2 := mem[pCropDesc + 39]
  yp2 := mem[pCropDesc + 40]
  tx1 := mem[pCropDesc + 41]
  tx2 := mem[pCropDesc + 42]
  r0Ptr := mem[pCropDesc + 43]
  mci := mem[pCropDesc + 44]
  mzOut := hp + 6
  q1Out := mzOut + ng
  out1Buf := q1Out + tx1Len
  q2Out := out1Buf + 8 + 2 * sLen + 2 * ng + 2 * mg
  out2Buf := q2Out + tx2Len
  curHp := out2Buf + 8 + 2 * sLen + 2 * ng + 2 * mg
  nTarget := 8 * n
  newHp := stripTwoP(g, sp, sLen, xp1, x1Len, yp1, y1Len, tx1, tx1Len,
    xp2, x2Len, yp2, y2Len, tx2, tx2Len, r0Ptr, r0Len, mci,
    pParam, nTarget, mzOut, q1Out, out1Buf, q2Out, out2Buf, curHp)
  mem[hp] := mzOut
  mem[hp + 1] := q1Out
  mem[hp + 2] := out1Buf
  mem[hp + 3] := q2Out
  mem[hp + 4] := out2Buf
  mem[hp + 5] := newHp
  return newHp
}

/-- Specification of `lhRunStrip` (Call 12 of the handle Lemma 10.7 program).
Takes `lhRunInputTabs * lhRunCropTabs` and `Assn.free hp (lhRunStripSpace C idx + rem)` under
`Lemma107Pre wallBandStepD idx` and `idx.ℓ = .handle`. Preserves the input and restriction tables,
writes the 6-word pointer record `[mzOut, q1Out, out1Buf, q2Out, out2Buf, newHp]` at `hp`,
returns `newHp`, and produces a decoded strip output `st : LetterHandleStripOut` satisfying the
exact strip hypothesis of `letterHandleDet_certifies` (`LetterHandleStripHyp`) with the output
tables of both families in the form of `stripCutsTwoSpec`'s postcondition. -/
noncomputable def lhRunStripSpec (w : ℕ) (C : ℕ → ℕ) :
    Spec (Lemma107Idx × LhRunInputPtrs × LhRunCropPtrs × ℕ) where
  pre := fun (idx, ptIn, ptCrop, rem) args =>
    ⨆ (hp : ℕ),
      ⌜args = [idx.p, idx.n, ptCrop.pDesc, hp] ∧
        Lemma107Pre wallBandStepD idx ∧ idx.ℓ = .handle ∧
        ptIn.Fits idx w ∧ ptCrop.Fits idx w ∧
        hp + lhRunStripSpace C idx + rem < 2 ^ w⌝ *
      lhRunInputTabs idx ptIn *
      lhRunCropTabs idx ptCrop *
      Assn.free hp (lhRunStripSpace C idx + rem)
  post := fun (idx, ptIn, ptCrop, rem) args ret =>
    ⨆ (hp : ℕ) (mzOut : ℕ) (q1Out : ℕ) (out1Buf : ℕ) (q2Out : ℕ) (out2Buf : ℕ)
      (hp3 : ℕ) (newHp : ℕ) (rPtr1 : ℕ) (rPtr2 : ℕ) (st : LetterHandleStripOut),
      let cr := letterHandleCropDet idx
      let rc := cr.ring
      let ng := rc.S_g.graph.n
      let mg := rc.S_g.graph.m
      let sLen := rc.S_g.sites.length
      let tx1Len := (cr.P_crop 0).encode.length
      let tx2Len := (cr.P_crop 1).encode.length
      ⌜args = [idx.p, idx.n, ptCrop.pDesc, hp] ∧
        ret = newHp ∧
        hp + 6 < 2 ^ w ∧
        mzOut = hp + 6 ∧
        q1Out = mzOut + ng ∧
        out1Buf = q1Out + tx1Len ∧
        q2Out = out1Buf + flatBlockOutSpace ng mg sLen ∧
        out2Buf = q2Out + tx2Len ∧
        hp3 ≤ hp + lhRunStripSpace C idx ∧
        newHp ≤ hp + lhRunStripSpace C idx ∧
        mzOut + st.M_Z.length < 2 ^ w ∧
        q1Out + st.st₁.Q_orig.encode.length < 2 ^ w ∧
        out1Buf + 8 + 2 * sLen + ng + mg < 2 ^ w ∧
        q2Out + st.st₂.Q_orig.encode.length < 2 ^ w ∧
        out2Buf + 8 + 2 * sLen + ng + mg < 2 ^ w ∧
        (∃ (H : LetterHandlePre idx) (cc : LetterHandleCropCert H) (M_CI0 : List ℕ) (rem : ℕ),
          LetterHandleStripHyp (letterHandleStripInput cc M_CI0 rem) st)⌝ *
      lhRunInputTabs idx ptIn *
      lhRunCropTabs idx ptCrop *
      Assn.list hp [mzOut, q1Out, out1Buf, q2Out, out2Buf, newHp] *
      Assn.list mzOut st.M_Z *
      Assn.list q1Out st.st₁.Q_orig.encode *
      Assn.block (q1Out + st.st₁.Q_orig.encode.length) (tx1Len - st.st₁.Q_orig.encode.length) *
      lhRunStripHitMem out1Buf hp3 rc.S_g st.st₁ rPtr1 *
      Assn.list q2Out st.st₂.Q_orig.encode *
      Assn.block (q2Out + st.st₂.Q_orig.encode.length) (tx2Len - st.st₂.Q_orig.encode.length) *
      lhRunStripHitMem out2Buf newHp rc.S_g st.st₂ rPtr2 *
      Assn.free newHp rem

/-- Unpack `flatBlockHitOut` from `stripCutsTwoSpec.post` into `StripHitFacts` and
`lhRunStripHitMem`. -/
theorem lhRunStripHitOut_unpack (outBuf hpEnd : ℕ) (S : Society) (Z : Finset ℕ)
    (Q Q_orig : Transaction) (XQ YQ : List ℕ) :
    flatBlockHitOut outBuf hpEnd S Z Q XQ YQ =
      ⨆ (M_V : List ℕ) (M_E : List ℕ) (R_st : Rendition) (rPtr : ℕ),
        ⌜StripHitFacts S Z Q XQ YQ M_V M_E R_st⌝ *
        lhRunStripHitMem outBuf hpEnd S ⟨Q_orig, XQ, YQ, M_V, M_E, R_st⟩ rPtr := by
  unfold flatBlockHitOut lhRunStripHitMem
  refine iSup_congr fun M_V => iSup_congr fun M_E => iSup_congr fun R_st => iSup_congr fun rPtr => ?_
  dsimp only
  simp only [mul_assoc]
  have hpure :
      (M_V.length = S.graph.n ∧ M_E.length = S.graph.m ∧
        (∀ v < S.graph.n,
          M_V.getD v 0 ≠ 0 ↔ v ∈ (stripSubgraph (deleteVertsSociety S Z) Q XQ YQ).verts) ∧
        (∀ e < S.graph.m,
          M_E.getD e 0 ≠ 0 ↔
            ∃ (_ : edgeMissesZ S.graph Z e = true),
              delEdgeNewId S.graph Z e ∈
                (stripSubgraph (deleteVertsSociety S Z) Q XQ YQ).edges) ∧
        R_st.IsRendition (stripRenumberedSociety S.graph M_V M_E XQ YQ) ∧
        R_st.IsOrdinary ∧
        (liftRendition (subOrigV S.graph.n (markPred M_V)) (maskOrigE S.graph M_E)
          R_st).IsRenditionOn S.graph (stripSubgraph (deleteVertsSociety S Z) Q XQ YQ).verts
          {e | e < S.graph.m ∧ M_E.getD e 0 ≠ 0} (XQ ++ YQ) ∧
        (liftRendition (subOrigV S.graph.n (markPred M_V)) (maskOrigE S.graph M_E)
          R_st).IsOrdinary) =
      StripHitFacts S Z Q XQ YQ M_V M_E R_st :=
    propext ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩,
      fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩
  rw [hpure]

end

/-! ## Private Body Execution -/

private lemma lhRunStrip_inSz_eq {idx : Lemma107Idx} {H : LetterHandlePre idx}
    (cc : LetterHandleCropCert H) (M_CI0 : List ℕ) (rem : ℕ) :
    let x := letterHandleStripInput cc M_CI0 rem
    stripTwoInputSize x.S x.P₁ x.P₂ (x.C ⟨0, by simp [Wall.lemma106L]⟩).verts.length =
      lhRunStripInSz idx := by
  have hr0 := (lhRunStrip_r0Verts_eq cc).2
  change stripTwoInputSize cc.ring.rc.S_g (lhCropTx cc 0) (lhCropTx cc 1)
      (letterBandRings H.hn H.hc_room cc.ring.rc ⟨0, by simp [Wall.lemma106L]⟩).verts.length =
    lhRunStripInSz idx
  have hSg : (letterHandleCropDet idx).ring.S_g = cc.ring.rc.S_g := by
    rw [cc.hring]; exact cc.ring.hS_g_eq
  dsimp only [lhRunStripInSz]
  rw [hSg, cc.hP_crop_eq 0, cc.hP_crop_eq 1, hr0]

/-- Symbolic execution of `lhRunStrip`'s body with `x : StripCutsTwoInput`, `D : List ℕ`, and
frames `F1, F2 : Assn` kept opaque so `sep_step` never unfolds `letterHandleCropDet` or
`Lemma107Idx`. -/
private theorem lhRunStrip_body {w : ℕ} {C : ℕ → ℕ} {p : Program} {stripTwoP : ℕ}
    (hStrip : Meets w p stripTwoP (stripCutsTwoSpec w C))
    (x : StripCutsTwoInput) (n pCropDesc hp : ℕ)
    (gP spP xp1P yp1P xp2P yp2P tx1P tx2P r0P mciP : ℕ)
    (D : List ℕ) (hDL : D.length = 52)
    (hd10 : D[10]'(by wr_omega) = x.S.graph.n)
    (hd11 : D[11]'(by wr_omega) = x.S.graph.m)
    (hd12 : D[12]'(by wr_omega) = x.S.sites.length)
    (hd13 : D[13]'(by wr_omega) = x.X₁.length)
    (hd14 : D[14]'(by wr_omega) = x.Y₁.length)
    (hd15 : D[15]'(by wr_omega) = x.P₁.encode.length)
    (hd16 : D[16]'(by wr_omega) = x.X₂.length)
    (hd17 : D[17]'(by wr_omega) = x.Y₂.length)
    (hd18 : D[18]'(by wr_omega) = x.P₂.encode.length)
    (hd19 : D[19]'(by wr_omega) = (x.C ⟨0, by simp [Wall.lemma106L]⟩).verts.length)
    (hd35 : D[35]'(by wr_omega) = gP) (hd36 : D[36]'(by wr_omega) = spP)
    (hd37 : D[37]'(by wr_omega) = xp1P) (hd38 : D[38]'(by wr_omega) = yp1P)
    (hd39 : D[39]'(by wr_omega) = xp2P) (hd40 : D[40]'(by wr_omega) = yp2P)
    (hd41 : D[41]'(by wr_omega) = tx1P) (hd42 : D[42]'(by wr_omega) = tx2P)
    (hd43 : D[43]'(by wr_omega) = r0P) (hd44 : D[44]'(by wr_omega) = mciP)
    (hnTarget : x.nTarget = 8 * n)
    (hPre : StripCutsTwoPre x)
    (hFit :
      let ng := x.S.graph.n; let mg := x.S.graph.m; let sLen := x.S.sites.length
      let fb := flatBlockOutSpace ng mg sLen
      let mzOut := hp + 6
      let q1Out := mzOut + ng
      let out1Buf := q1Out + x.P₁.encode.length
      let q2Out := out1Buf + fb
      let out2Buf := q2Out + x.P₂.encode.length
      let curHp := out2Buf + fb
      StripCutsTwoFit w C x gP spP xp1P yp1P tx1P xp2P yp2P tx2P r0P mciP
        mzOut q1Out out1Buf q2Out out2Buf curHp)
    (hDescFit : pCropDesc + 52 < 2 ^ w)
    (hHpFit :
      let ng := x.S.graph.n; let mg := x.S.graph.m; let sLen := x.S.sites.length
      let fb := flatBlockOutSpace ng mg sLen
      let inSz := stripTwoInputSize x.S x.P₁ x.P₂ (x.C ⟨0, by simp [Wall.lemma106L]⟩).verts.length
      hp + (6 + ng + x.P₁.encode.length + fb + x.P₂.encode.length + fb + C x.p * inSz) + x.rem <
        2 ^ w)
    (h8n : 8 * n < 2 ^ w)
    (F1 F2 : Assn) (Q : Outcome → Regs → Assn)
    (hQ : ∀ (hp3 newHp rPtr1 rPtr2 : ℕ) (M_Z : List ℕ)
      (Q₁_orig : Transaction) (XQ₁ YQ₁ M_V₁ M_E₁ : List ℕ) (R₁ : Rendition)
      (Q₂_orig : Transaction) (XQ₂ YQ₂ M_V₂ M_E₂ : List ℕ) (R₂ : Rendition) (regs : Regs),
      let r0 : Fin (lemma106L x.p) := ⟨0, by simp [lemma106L]⟩
      let ng := x.S.graph.n; let mg := x.S.graph.m; let sLen := x.S.sites.length
      let fb := flatBlockOutSpace ng mg sLen
      let tx1Len := x.P₁.encode.length; let tx2Len := x.P₂.encode.length
      let inSz := stripTwoInputSize x.S x.P₁ x.P₂ (x.C r0).verts.length
      let mzOut := hp + 6
      let q1Out := mzOut + ng
      let out1Buf := q1Out + tx1Len
      let q2Out := out1Buf + fb
      let out2Buf := q2Out + tx2Len
      let curHp := out2Buf + fb
      let Z : Finset ℕ := stripZ x.S M_Z
      let Q₁ := canonicalLiftTx x.S.graph Z Q₁_orig
      let Q₂ := canonicalLiftTx x.S.graph Z Q₂_orig
      let sp1 : LetterStripPart := ⟨Q₁_orig, XQ₁, YQ₁, M_V₁, M_E₁, R₁⟩
      let sp2 : LetterStripPart := ⟨Q₂_orig, XQ₂, YQ₂, M_V₂, M_E₂, R₂⟩
      hp3 ≤ curHp + C x.p * inSz →
      newHp ≤ curHp + C x.p * inSz →
      StripCutsTwoPost x M_Z Q₁_orig XQ₁ YQ₁ Q₂_orig XQ₂ YQ₂ →
      StripHitFacts x.S Z Q₁ XQ₁ YQ₁ M_V₁ M_E₁ R₁ →
      StripHitFacts x.S Z Q₂ XQ₂ YQ₂ M_V₂ M_E₂ R₂ →
      F1 * Assn.list pCropDesc D *
      Assn.list gP x.S.graph.encode * Assn.list spP x.S.sites *
      Assn.list xp1P x.X₁ * Assn.list yp1P x.Y₁ * Assn.list tx1P x.P₁.encode *
      Assn.list xp2P x.X₂ * Assn.list yp2P x.Y₂ * Assn.list tx2P x.P₂.encode *
      Assn.list r0P (x.C r0).verts * Assn.list mciP x.M_CI0 * F2 *
      Assn.list hp [mzOut, q1Out, out1Buf, q2Out, out2Buf, newHp] *
      Assn.list mzOut M_Z *
      Assn.list q1Out Q₁_orig.encode *
      Assn.block (q1Out + Q₁_orig.encode.length) (tx1Len - Q₁_orig.encode.length) *
      lhRunStripHitMem out1Buf hp3 x.S sp1 rPtr1 *
      Assn.list q2Out Q₂_orig.encode *
      Assn.block (q2Out + Q₂_orig.encode.length) (tx2Len - Q₂_orig.encode.length) *
      lhRunStripHitMem out2Buf newHp x.S sp2 rPtr2 *
      Assn.free newHp x.rem * Assn.gc ≤ Q (Outcome.returned newHp) regs * Assn.gc) :
    let r0 : Fin (lemma106L x.p) := ⟨0, by simp [lemma106L]⟩
    let ng := x.S.graph.n; let mg := x.S.graph.m; let sLen := x.S.sites.length
    let fb := flatBlockOutSpace ng mg sLen
    let tx1Len := x.P₁.encode.length; let tx2Len := x.P₂.encode.length
    let inSz := stripTwoInputSize x.S x.P₁ x.P₂ (x.C r0).verts.length
    let names := ["pParam", "n", "pCropDesc", "hp",
      "ng", "mg", "sLen", "x1Len", "y1Len", "tx1Len", "x2Len", "y2Len", "tx2Len", "r0Len",
      "g", "sp", "xp1", "yp1", "xp2", "yp2", "tx1", "tx2", "r0Ptr", "mci",
      "mzOut", "q1Out", "out1Buf", "q2Out", "out2Buf", "curHp", "nTarget", "newHp"]
    let args := [x.p, n, pCropDesc, hp,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0]
    let Hs : List Assn :=
      [F1, Assn.list pCropDesc D,
       Assn.list gP x.S.graph.encode, Assn.list spP x.S.sites,
       Assn.list xp1P x.X₁, Assn.list yp1P x.Y₁, Assn.list tx1P x.P₁.encode,
       Assn.list xp2P x.X₂, Assn.list yp2P x.Y₂, Assn.list tx2P x.P₂.encode,
       Assn.list r0P (x.C r0).verts, Assn.list mciP x.M_CI0, F2,
       (hp ↦ 0), (hp + 1 ↦ 0), (hp + 2 ↦ 0), (hp + 3 ↦ 0), (hp + 4 ↦ 0), (hp + 5 ↦ 0),
       Assn.free (hp + 6) ng,
       Assn.free (hp + 6 + ng) tx1Len,
       Assn.block (hp + 6 + ng + tx1Len) fb,
       Assn.free (hp + 6 + ng + tx1Len + fb) tx2Len,
       Assn.block (hp + 6 + ng + tx1Len + fb + tx2Len) fb,
       Assn.free (hp + 6 + ng + tx1Len + fb + tx2Len + fb) (C x.p * inSz + x.rem)]
    SE w p names args (↑(C x.p * inSz + 700)) Hs (lhRunStrip stripTwoP) Q := by
  dsimp only [lhRunStrip]
  have hFB : flatBlockOutSpace x.S.graph.n x.S.graph.m x.S.sites.length =
      8 + 2 * x.S.sites.length + 2 * x.S.graph.n + 2 * x.S.graph.m := rfl
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [hd10, hd11, hd12, hd13, hd14, hd15, hd16, hd17, hd18, hd19,
    hd35, hd36, hd37, hd38, hd39, hd40, hd41, hd42, hd43, hd44]
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have eq1 : q1Out = hp + 6 + x.S.graph.n := by wr_omega
  have eob1 : out1Buf = hp + 6 + x.S.graph.n + x.P₁.encode.length := by wr_omega
  have eq2 : q2Out = hp + 6 + x.S.graph.n + x.P₁.encode.length +
      flatBlockOutSpace x.S.graph.n x.S.graph.m x.S.sites.length := by rw [hFB]; wr_omega
  have eob2 : out2Buf = hp + 6 + x.S.graph.n + x.P₁.encode.length +
      flatBlockOutSpace x.S.graph.n x.S.graph.m x.S.sites.length + x.P₂.encode.length := by wr_omega
  have ecur : curHp = hp + 6 + x.S.graph.n + x.P₁.encode.length +
      flatBlockOutSpace x.S.graph.n x.S.graph.m x.S.sites.length + x.P₂.encode.length +
      flatBlockOutSpace x.S.graph.n x.S.graph.m x.S.sites.length := by rw [hFB]; wr_omega
  have ent : 8 * n = x.nTarget := hnTarget.symm
  rw [eq1, eob1, eq2, eob2, ecur, ent]
  sep_step from x with hhp3_le hnewHp_le hPost
  sep_apply (lhRunStripHitOut_unpack (hp + 6 + x.S.graph.n + x.P₁.encode.length) hp3 x.S
    (stripZ x.S M_Z) (canonicalLiftTx x.S.graph (stripZ x.S M_Z) Q₁_orig) Q₁_orig XQ₁ YQ₁)
  rename' M_V => M_V₁, M_E => M_E₁, R_st => R₁, rPtr => rPtr1
  have hHit1 : StripHitFacts x.S (stripZ x.S M_Z)
      (canonicalLiftTx x.S.graph (stripZ x.S M_Z) Q₁_orig) XQ₁ YQ₁ M_V₁ M_E₁ R₁ := by assumption
  sep_apply (lhRunStripHitOut_unpack
    (hp + 6 + x.S.graph.n + x.P₁.encode.length +
      flatBlockOutSpace x.S.graph.n x.S.graph.m x.S.sites.length + x.P₂.encode.length)
    newHp x.S (stripZ x.S M_Z)
    (canonicalLiftTx x.S.graph (stripZ x.S M_Z) Q₂_orig) Q₂_orig XQ₂ YQ₂)
  rename' M_V => M_V₂, M_E => M_E₂, R_st => R₂, rPtr => rPtr2
  have hHit2 : StripHitFacts x.S (stripZ x.S M_Z)
      (canonicalLiftTx x.S.graph (stripZ x.S M_Z) Q₂_orig) XQ₂ YQ₂ M_V₂ M_E₂ R₂ := by assumption
  have hnewHp_lt : newHp < 2 ^ w := by wr_omega
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step
  refine le_trans ?_ (hQ hp3 newHp rPtr1 rPtr2 M_Z
    Q₁_orig XQ₁ YQ₁ M_V₁ M_E₁ R₁ Q₂_orig XQ₂ YQ₂ M_V₂ M_E₂ R₂ _
    hhp3_le hnewHp_le hPost hHit1 hHit2)
  rw [← lhRunStrip_list6]
  sep_entail

public section

/-- **Verification of `lhRunStrip`:** builds the two-family strip input directly from the
Stage (a) tables `lhRunCropTabs`, calls the two-family strip entry (`stripCutsTwoSpec w C`),
stores the 6-word pointer record `[mzOut, q1Out, out1Buf, q2Out, out2Buf, newHp]` at `hp`,
and delivers `LetterHandleStripHyp` and both unpacked `lhRunStripHitMem` records in explicit
time `C idx.p * lhRunStripInSz idx + 700`. -/
theorem lhRunStrip_meets {w : ℕ} {C : ℕ → ℕ} {p : Program} {fn stripTwoP : ℕ}
    (hproc : p.procs[fn]? = some (lhRunStrip stripTwoP))
    (hStrip : Meets w p stripTwoP (stripCutsTwoSpec w C)) :
    Meets w p fn ((lhRunStripSpec w C).withCost fun x _ => lhRunStripCost C x.1) := by
  sep_enter ⟨idx, ptIn, ptCrop, rem⟩ with hPre107 hℓ hInFit hCropFit hHpFit
  dsimp only [lhRunStripCost, lhRunStripSpace] at hHpFit ⊢
  have H : LetterHandlePre idx := letterHandlePre_of idx hℓ hPre107
  obtain ⟨cc⟩ := letterHandleCropDet_cert H
  let x := letterHandleStripInput cc (letterHandleCropDet idx).ring.mCI0 rem
  have hxPre : StripCutsTwoPre x := lhRunStrip_pre hPre107 cc rem
  have hr0 := lhRunStrip_r0Verts_eq cc
  have hinSz := lhRunStrip_inSz_eq cc (letterHandleCropDet idx).ring.mCI0 rem
  have hSg : x.S = (letterHandleCropDet idx).ring.S_g := by
    change cc.ring.rc.S_g = _; rw [cc.hring, cc.ring.hS_g_eq]
  have hX1 : x.X₁ = (letterHandleCropDet idx).X_sub 0 := (cc.hX_sub_eq 0).symm
  have hY1 : x.Y₁ = (letterHandleCropDet idx).Y_sub 0 := (cc.hY_sub_eq 0).symm
  have hP1 : x.P₁ = (letterHandleCropDet idx).P_crop 0 := (cc.hP_crop_eq 0).symm
  have hX2 : x.X₂ = (letterHandleCropDet idx).X_sub 1 := (cc.hX_sub_eq 1).symm
  have hY2 : x.Y₂ = (letterHandleCropDet idx).Y_sub 1 := (cc.hY_sub_eq 1).symm
  have hP2 : x.P₂ = (letterHandleCropDet idx).P_crop 1 := (cc.hP_crop_eq 1).symm
  have hMCI_len : (letterHandleCropDet idx).ring.mCI0.length = x.S.graph.n := by
    rw [cc.hring]; exact cc.ring.hmCI0_len
  -- Extract fit inequalities from `ptCrop.Fits idx w`.
  have hDescFit : ptCrop.pDesc + 52 < 2 ^ w := hCropFit.1
  have hSgGFit : ptCrop.pSgG + x.S.graph.encode.length < 2 ^ w := by
    rw [hSg]; exact hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSgSitesFit : ptCrop.pSgSites + x.S.sites.length < 2 ^ w := by
    rw [hSg]; exact hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hX1Fit : ptCrop.pXSubA + x.X₁.length < 2 ^ w := by
    rw [hX1]; exact hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hY1Fit : ptCrop.pYSubA + x.Y₁.length < 2 ^ w := by
    rw [hY1]; exact hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hX2Fit : ptCrop.pXSubB + x.X₂.length < 2 ^ w := by
    rw [hX2]; exact hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hY2Fit : ptCrop.pYSubB + x.Y₂.length < 2 ^ w := by
    rw [hY2]; exact hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hP1Fit : ptCrop.pPcropA + x.P₁.encode.length < 2 ^ w := by
    rw [hP1]; exact hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hP2Fit : ptCrop.pPcropB + x.P₂.encode.length < 2 ^ w := by
    rw [hP2]; exact hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR0Fit : ptCrop.pR0Verts + (x.C ⟨0, by simp [Wall.lemma106L]⟩).verts.length < 2 ^ w := by
    change ptCrop.pR0Verts +
      (letterBandRings H.hn H.hc_room cc.ring.rc ⟨0, by simp [Wall.lemma106L]⟩).verts.length < 2 ^ w
    rw [← hr0.2]
    exact hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMCIFit : ptCrop.pMCI0 + x.S.graph.n < 2 ^ w := by
    rw [← hMCI_len]
    exact hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hP1paths_fit : x.P₁.paths.length + 1 < 2 ^ w := by
    have := lhRunStrip_tx_paths_succ_le_encode x.P₁; wr_omega
  have hP2paths_fit : x.P₂.paths.length + 1 < 2 ^ w := by
    have := lhRunStrip_tx_paths_succ_le_encode x.P₂; wr_omega
  have h8n_fit : 8 * idx.n < 2 ^ w := by
    have hord : lemma106A idx.p * (8 * idx.n) ≤ x.P₁.paths.length := hxPre.holds.2.2.2.2.2.2.1
    have ha : 1 ≤ lemma106A idx.p := by dsimp only [lemma106A, lemma106B]; wr_omega
    have h1 : 1 * (8 * idx.n) ≤ lemma106A idx.p * (8 * idx.n) := Nat.mul_le_mul_right _ ha
    wr_omega
  have hHpFit_x :
      let ng := x.S.graph.n; let mg := x.S.graph.m; let sLen := x.S.sites.length
      let fb := flatBlockOutSpace ng mg sLen
      let inSz := stripTwoInputSize x.S x.P₁ x.P₂ (x.C ⟨0, by simp [Wall.lemma106L]⟩).verts.length
      hp + (6 + ng + x.P₁.encode.length + fb + x.P₂.encode.length + fb + C x.p * inSz) + x.rem <
        2 ^ w := by
    dsimp only
    have hp_eq : x.p = idx.p := rfl
    have hrem_eq : x.rem = rem := rfl
    rw [hinSz, hp_eq, hrem_eq, hSg, hP1, hP2]; exact hHpFit
  have hxFit :
      let ng := x.S.graph.n; let mg := x.S.graph.m; let sLen := x.S.sites.length
      let fb := flatBlockOutSpace ng mg sLen
      let mzOut := hp + 6
      let q1Out := mzOut + ng
      let out1Buf := q1Out + x.P₁.encode.length
      let q2Out := out1Buf + fb
      let out2Buf := q2Out + x.P₂.encode.length
      let curHp := out2Buf + fb
      StripCutsTwoFit w C x ptCrop.pSgG ptCrop.pSgSites
        ptCrop.pXSubA ptCrop.pYSubA ptCrop.pPcropA
        ptCrop.pXSubB ptCrop.pYSubB ptCrop.pPcropB
        ptCrop.pR0Verts ptCrop.pMCI0
        mzOut q1Out out1Buf q2Out out2Buf curHp := by
    refine ⟨⟨hSgGFit, hSgSitesFit, hX1Fit, hY1Fit, hP1Fit, hX2Fit, hY2Fit, hP2Fit,
      hR0Fit, hMCIFit, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
      hP1paths_fit, hP2paths_fit, by wr_omega⟩⟩
  obtain ⟨D, hDL, hD, hd10, hd11, hd12, hd13, hd14, hd15, hd16, hd17, hd18, hd19,
    hd35, hd36, hd37, hd38, hd39, hd40, hd41, hd42, hd43, hd44⟩ :=
    lhRunStrip_cropDesc_slots idx ptCrop
  have hd10' : D[10]'(by wr_omega) = x.S.graph.n := hd10.trans (by rw [hSg])
  have hd11' : D[11]'(by wr_omega) = x.S.graph.m := hd11.trans (by rw [hSg])
  have hd12' : D[12]'(by wr_omega) = x.S.sites.length := hd12.trans (by rw [hSg])
  have hd13' : D[13]'(by wr_omega) = x.X₁.length := hd13.trans (by rw [hX1])
  have hd14' : D[14]'(by wr_omega) = x.Y₁.length := hd14.trans (by rw [hY1])
  have hd15' : D[15]'(by wr_omega) = x.P₁.encode.length := hd15.trans (by rw [hP1])
  have hd16' : D[16]'(by wr_omega) = x.X₂.length := hd16.trans (by rw [hX2])
  have hd17' : D[17]'(by wr_omega) = x.Y₂.length := hd17.trans (by rw [hY2])
  have hd18' : D[18]'(by wr_omega) = x.P₂.encode.length := hd18.trans (by rw [hP2])
  have hd19' : D[19]'(by wr_omega) = (x.C ⟨0, by simp [Wall.lemma106L]⟩).verts.length :=
    hd19.trans hr0.2
  sep_apply (lhRunStrip_cropTabs_split idx ptCrop)
  sep_apply (show Assn.list ptCrop.pDesc (ptCrop.desc idx) = Assn.list ptCrop.pDesc D by
    rw [← hD])
  sep_apply (show Assn.list ptCrop.pSgG (letterHandleCropDet idx).ring.S_g.graph.encode =
      Assn.list ptCrop.pSgG x.S.graph.encode by rw [hSg])
  sep_apply (show Assn.list ptCrop.pSgSites (letterHandleCropDet idx).ring.S_g.sites =
      Assn.list ptCrop.pSgSites x.S.sites by rw [hSg])
  sep_apply (show Assn.list ptCrop.pXSubA ((letterHandleCropDet idx).X_sub 0) =
      Assn.list ptCrop.pXSubA x.X₁ by rw [hX1])
  sep_apply (show Assn.list ptCrop.pYSubA ((letterHandleCropDet idx).Y_sub 0) =
      Assn.list ptCrop.pYSubA x.Y₁ by rw [hY1])
  sep_apply (show Assn.list ptCrop.pPcropA ((letterHandleCropDet idx).P_crop 0).encode =
      Assn.list ptCrop.pPcropA x.P₁.encode by rw [hP1])
  sep_apply (show Assn.list ptCrop.pXSubB ((letterHandleCropDet idx).X_sub 1) =
      Assn.list ptCrop.pXSubB x.X₂ by rw [hX2])
  sep_apply (show Assn.list ptCrop.pYSubB ((letterHandleCropDet idx).Y_sub 1) =
      Assn.list ptCrop.pYSubB x.Y₂ by rw [hY2])
  sep_apply (show Assn.list ptCrop.pPcropB ((letterHandleCropDet idx).P_crop 1).encode =
      Assn.list ptCrop.pPcropB x.P₂.encode by rw [hP2])
  sep_apply (show Assn.list ptCrop.pR0Verts
      ((lhRing idx (idx.c + 1)).verts.map fun v => (letterHandleCropDet idx).ring.vInv.getD v 0) =
      Assn.list ptCrop.pR0Verts (x.C ⟨0, by simp [Wall.lemma106L]⟩).verts by rw [hr0.1]; rfl)
  sep_apply (lhRunStrip_free_split hp
    (letterHandleCropDet idx).ring.S_g.graph.n
    (letterHandleCropDet idx).ring.S_g.graph.m
    (letterHandleCropDet idx).ring.S_g.sites.length
    ((letterHandleCropDet idx).P_crop 0).encode.length
    ((letterHandleCropDet idx).P_crop 1).encode.length
    (C idx.p * lhRunStripInSz idx) rem)
  sep_apply (show Assn.free (hp + 6) (letterHandleCropDet idx).ring.S_g.graph.n =
      Assn.free (hp + 6) x.S.graph.n by rw [hSg])
  sep_apply (show Assn.free (hp + 6 + (letterHandleCropDet idx).ring.S_g.graph.n)
      ((letterHandleCropDet idx).P_crop 0).encode.length =
      Assn.free (hp + 6 + x.S.graph.n) x.P₁.encode.length by rw [hSg, hP1])
  sep_apply (show Assn.block (hp + 6 + (letterHandleCropDet idx).ring.S_g.graph.n +
      ((letterHandleCropDet idx).P_crop 0).encode.length)
      (flatBlockOutSpace (letterHandleCropDet idx).ring.S_g.graph.n
        (letterHandleCropDet idx).ring.S_g.graph.m (letterHandleCropDet idx).ring.S_g.sites.length) =
      Assn.block (hp + 6 + x.S.graph.n + x.P₁.encode.length)
        (flatBlockOutSpace x.S.graph.n x.S.graph.m x.S.sites.length) by rw [hSg, hP1])
  sep_apply (show Assn.free (hp + 6 + (letterHandleCropDet idx).ring.S_g.graph.n +
      ((letterHandleCropDet idx).P_crop 0).encode.length +
      flatBlockOutSpace (letterHandleCropDet idx).ring.S_g.graph.n
        (letterHandleCropDet idx).ring.S_g.graph.m (letterHandleCropDet idx).ring.S_g.sites.length)
      ((letterHandleCropDet idx).P_crop 1).encode.length =
      Assn.free (hp + 6 + x.S.graph.n + x.P₁.encode.length +
        flatBlockOutSpace x.S.graph.n x.S.graph.m x.S.sites.length)
        x.P₂.encode.length by rw [hSg, hP1, hP2])
  sep_apply (show Assn.block (hp + 6 + (letterHandleCropDet idx).ring.S_g.graph.n +
      ((letterHandleCropDet idx).P_crop 0).encode.length +
      flatBlockOutSpace (letterHandleCropDet idx).ring.S_g.graph.n
        (letterHandleCropDet idx).ring.S_g.graph.m (letterHandleCropDet idx).ring.S_g.sites.length +
      ((letterHandleCropDet idx).P_crop 1).encode.length)
      (flatBlockOutSpace (letterHandleCropDet idx).ring.S_g.graph.n
        (letterHandleCropDet idx).ring.S_g.graph.m (letterHandleCropDet idx).ring.S_g.sites.length) =
      Assn.block (hp + 6 + x.S.graph.n + x.P₁.encode.length +
        flatBlockOutSpace x.S.graph.n x.S.graph.m x.S.sites.length + x.P₂.encode.length)
        (flatBlockOutSpace x.S.graph.n x.S.graph.m x.S.sites.length) by rw [hSg, hP1, hP2])
  sep_apply (show Assn.free (hp + 6 + (letterHandleCropDet idx).ring.S_g.graph.n +
      ((letterHandleCropDet idx).P_crop 0).encode.length +
      flatBlockOutSpace (letterHandleCropDet idx).ring.S_g.graph.n
        (letterHandleCropDet idx).ring.S_g.graph.m (letterHandleCropDet idx).ring.S_g.sites.length +
      ((letterHandleCropDet idx).P_crop 1).encode.length +
      flatBlockOutSpace (letterHandleCropDet idx).ring.S_g.graph.n
        (letterHandleCropDet idx).ring.S_g.graph.m (letterHandleCropDet idx).ring.S_g.sites.length)
      (C idx.p * lhRunStripInSz idx + rem) =
      Assn.free (hp + 6 + x.S.graph.n + x.P₁.encode.length +
        flatBlockOutSpace x.S.graph.n x.S.graph.m x.S.sites.length + x.P₂.encode.length +
        flatBlockOutSpace x.S.graph.n x.S.graph.m x.S.sites.length)
      (C x.p * stripTwoInputSize x.S x.P₁ x.P₂
        (x.C ⟨0, by simp [Wall.lemma106L]⟩).verts.length + x.rem) by
    rw [hinSz, hSg, hP1, hP2]; rfl)
  have hcred : (↑(C idx.p * lhRunStripInSz idx + 700) : ℤ) =
      ↑(C x.p * stripTwoInputSize x.S x.P₁ x.P₂
        (x.C ⟨0, by simp [Wall.lemma106L]⟩).verts.length + 700) := by
    rw [hinSz]; rfl
  rw [hcred]
  refine lhRunStrip_body hStrip x idx.n ptCrop.pDesc hp
    ptCrop.pSgG ptCrop.pSgSites ptCrop.pXSubA ptCrop.pYSubA ptCrop.pXSubB ptCrop.pYSubB
    ptCrop.pPcropA ptCrop.pPcropB ptCrop.pR0Verts ptCrop.pMCI0
    D hDL hd10' hd11' hd12' hd13' hd14' hd15' hd16' hd17' hd18' hd19'
    hd35 hd36 hd37 hd38 hd39 hd40 hd41 hd42 hd43 hd44
    rfl hxPre hxFit hDescFit hHpFit_x h8n_fit
    (lhRunInputTabs idx ptIn) (lhRunStrip_cropTabsRest idx ptCrop) _ ?_
  intro hp3 newHp rPtr1 rPtr2 M_Z Q₁_orig XQ₁ YQ₁ M_V₁ M_E₁ R₁
    Q₂_orig XQ₂ YQ₂ M_V₂ M_E₂ R₂ regs
  dsimp only
  intro hhp3_le hnewHp_le hPost hHit1 hHit2
  let sp1 : LetterStripPart := ⟨Q₁_orig, XQ₁, YQ₁, M_V₁, M_E₁, R₁⟩
  let sp2 : LetterStripPart := ⟨Q₂_orig, XQ₂, YQ₂, M_V₂, M_E₂, R₂⟩
  let st : LetterHandleStripOut := ⟨M_Z, sp1, sp2⟩
  have hHyp : LetterHandleStripHyp x st := ⟨hPost, Fin.forall_fin_two.mpr ⟨hHit1, hHit2⟩⟩
  have hMZ_len : M_Z.length = (letterHandleCropDet idx).ring.S_g.graph.n := by
    rw [← hSg]; exact hPost.holds.1
  have hQ1_enc_le : Q₁_orig.encode.length ≤ ((letterHandleCropDet idx).P_crop 0).encode.length := by
    rw [← hP1]; exact hPost.holds.2.2.2.2.2.2.1
  have hQ2_enc_le : Q₂_orig.encode.length ≤ ((letterHandleCropDet idx).P_crop 1).encode.length := by
    rw [← hP2]; exact hPost.holds.2.2.2.2.2.2.2.1
  have hp_eq : x.p = idx.p := rfl
  have hhp3_bound : hp3 ≤ hp + lhRunStripSpace C idx := by
    dsimp only [lhRunStripSpace]
    rw [hinSz, hp_eq, hSg, hP1, hP2] at hhp3_le
    wr_omega
  have hnewHp_bound : newHp ≤ hp + lhRunStripSpace C idx := by
    dsimp only [lhRunStripSpace]
    rw [hinSz, hp_eq, hSg, hP1, hP2] at hnewHp_le
    wr_omega
  have hhp6 : hp + 6 < 2 ^ w := by wr_omega
  have hmz_fit : (hp + 6) + st.M_Z.length < 2 ^ w := by
    change (hp + 6) + M_Z.length < 2 ^ w; wr_omega
  have hq1_fit : (hp + 6 + (letterHandleCropDet idx).ring.S_g.graph.n) +
      st.st₁.Q_orig.encode.length < 2 ^ w := by
    change (hp + 6 + (letterHandleCropDet idx).ring.S_g.graph.n) + Q₁_orig.encode.length < 2 ^ w
    wr_omega
  have hout1_fit : (hp + 6 + (letterHandleCropDet idx).ring.S_g.graph.n +
      ((letterHandleCropDet idx).P_crop 0).encode.length) + 8 +
      2 * (letterHandleCropDet idx).ring.S_g.sites.length +
      (letterHandleCropDet idx).ring.S_g.graph.n +
      (letterHandleCropDet idx).ring.S_g.graph.m < 2 ^ w := by
    dsimp only [flatBlockOutSpace] at hHpFit; wr_omega
  have hq2_fit : (hp + 6 + (letterHandleCropDet idx).ring.S_g.graph.n +
      ((letterHandleCropDet idx).P_crop 0).encode.length +
      flatBlockOutSpace (letterHandleCropDet idx).ring.S_g.graph.n
        (letterHandleCropDet idx).ring.S_g.graph.m
        (letterHandleCropDet idx).ring.S_g.sites.length) +
      st.st₂.Q_orig.encode.length < 2 ^ w := by
    change (hp + 6 + (letterHandleCropDet idx).ring.S_g.graph.n +
      ((letterHandleCropDet idx).P_crop 0).encode.length +
      flatBlockOutSpace (letterHandleCropDet idx).ring.S_g.graph.n
        (letterHandleCropDet idx).ring.S_g.graph.m
        (letterHandleCropDet idx).ring.S_g.sites.length) + Q₂_orig.encode.length < 2 ^ w
    wr_omega
  have hout2_fit : (hp + 6 + (letterHandleCropDet idx).ring.S_g.graph.n +
      ((letterHandleCropDet idx).P_crop 0).encode.length +
      flatBlockOutSpace (letterHandleCropDet idx).ring.S_g.graph.n
        (letterHandleCropDet idx).ring.S_g.graph.m
        (letterHandleCropDet idx).ring.S_g.sites.length +
      ((letterHandleCropDet idx).P_crop 1).encode.length) + 8 +
      2 * (letterHandleCropDet idx).ring.S_g.sites.length +
      (letterHandleCropDet idx).ring.S_g.graph.n +
      (letterHandleCropDet idx).ring.S_g.graph.m < 2 ^ w := by
    dsimp only [flatBlockOutSpace] at hHpFit ⊢; wr_omega
  have hHypEx :
      ∃ (H : LetterHandlePre idx) (cc : LetterHandleCropCert H) (M_CI0 : List ℕ) (rem : ℕ),
        LetterHandleStripHyp (letterHandleStripInput cc M_CI0 rem) st :=
    ⟨H, cc, (letterHandleCropDet idx).ring.mCI0, rem, hHyp⟩
  dsimp only [Spec.withCost, lhRunStripSpec]
  rw [lhRunStrip_cropTabs_split idx ptCrop, ← hD, hSg, hX1, hY1, hP1, hX2, hY2, hP2, hr0.1]
  dsimp only [x, letterHandleStripInput]
  sep_exists hp, (hp + 6),
    (hp + 6 + (letterHandleCropDet idx).ring.S_g.graph.n),
    (hp + 6 + (letterHandleCropDet idx).ring.S_g.graph.n +
      ((letterHandleCropDet idx).P_crop 0).encode.length),
    (hp + 6 + (letterHandleCropDet idx).ring.S_g.graph.n +
      ((letterHandleCropDet idx).P_crop 0).encode.length +
      flatBlockOutSpace (letterHandleCropDet idx).ring.S_g.graph.n
        (letterHandleCropDet idx).ring.S_g.graph.m
        (letterHandleCropDet idx).ring.S_g.sites.length),
    (hp + 6 + (letterHandleCropDet idx).ring.S_g.graph.n +
      ((letterHandleCropDet idx).P_crop 0).encode.length +
      flatBlockOutSpace (letterHandleCropDet idx).ring.S_g.graph.n
        (letterHandleCropDet idx).ring.S_g.graph.m
        (letterHandleCropDet idx).ring.S_g.sites.length +
      ((letterHandleCropDet idx).P_crop 1).encode.length),
    hp3, newHp, rPtr1, rPtr2, st

end

end MinorDecomp
