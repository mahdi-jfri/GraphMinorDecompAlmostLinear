/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Folio.FolioApexExitHelpers
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Verified Post-Sweep Exit Module (`folioApexExitMod`) for the apex-or-folio step of Lemma 14.1

This file implements and verifies the two top-level post-sweep exit procedures of **the
apex-or-folio step of Lemma 14.1**, assembled on top of the helper procedures in
`MinorDecomp.Folio.FolioApexExitHelpers`:

1. **`folioApexMarkerExit` (`folioApexMarkerExitSpec`):** extracts the stopped suffix quotient, runs
   `WidthTest` and `BagQuery` (`apexGridBagFormula p`), unpacks the witness branches and suffix set
   `U_stop`, and calls `folioApexExpandApexModel` to output `1 :: M.encode`.
2. **`folioApexCompFinish` (`folioApexCompFinishSpec`):** extracts the surviving component `U_i` and
   residual subgraph `F_comp`, runs `WidthTest`, and maps bags back to `G`-vertex IDs via
   `folioApexMapTdBags`.
3. **`folioApexExitMod` (`folioApexExitMod_noRand`, `folioApexExitMod_meets`):** linkable
   deterministic Word-RAM module exporting `"folioApexMarkerExit"` and `"folioApexCompFinish"`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram MinorDecomp.Mso MinorDecomp.Dyn
open MinorDecomp.FolioApexOrder MinorDecomp.FolioApexMso MinorDecomp.FolioApexSweep MinorDecomp.FolioApexExpand MinorDecomp.FolioApexGlue

@[expose] public section

namespace FolioApexExit

/-! ## Section 4: Top-level exit procedures (`folioApexMarkerExit`, `folioApexCompFinish`) and
`folioApexExitMod` -/

/-- Workspace (in words) of Stage 1 (`folioApexMarkerQuotQuery`): quotient extraction, `WidthTest`,
tree-decomposition unpacking, and `BagQuery`. -/
def folioApexMarkerQuotQuerySpace (C_wt : ℕ → ℕ) (C_bq : ℕ × List ℕ → ℕ)
    (n₀ m₀ p kDyn : ℕ) : ℕ :=
  let N := p * p + 1
  let wtB := C_wt kDyn * (2 * n₀ + m₀ + 2)
  let bqIn := 2 * n₀ + m₀ + wtB + 2
  let bqB := 1 + C_bq (widthTestBound kDyn, (apexGridBagFormula p).encode) * bqIn
  let witCap := witnessBound N 0 (n₀ + 1) (m₀ + n₀)
  3 + folioApexExtractQuotSpace n₀ m₀ + wtB + (4 + 3 * wtB) + (m₀ + n₀) + witCap + bqB

/-- Time-credit budget of Stage 1 (`folioApexMarkerQuotQuery`). -/
def folioApexMarkerQuotQueryCost (C_wt : ℕ → ℕ) (C_bq : ℕ × List ℕ → ℕ)
    (n₀ m₀ p kDyn : ℕ) : ℕ :=
  let wtB := C_wt kDyn * (2 * n₀ + m₀ + 2)
  let bqIn := 2 * n₀ + m₀ + wtB + 2
  let bqB := 1 + C_bq (widthTestBound kDyn, (apexGridBagFormula p).encode) * bqIn
  520 * n₀ + 250 * m₀ + 125 * wtB + bqB + 700

/-- Stage 1 of marker-hit exit: compresses the stopped suffix quotient, runs `WidthTest`,
unpacks the decomposition, and runs `BagQuery` on `apexGridBagFormula p`.
Writes `(nExp, qToGAddr, outAddr)` at `(h, h + 1, h + 2)` and returns `hp4`. -/
wram_def folioApexMarkerQuotQuery (pExtQ pWt pUnpTd pBq : ℕ)
    (oS, nbS, inXP, origVP, expP, hasYP, n0, m0, p, kDyn, phiBagAddr, phiBagLen, h) {
  hp1 := pExtQ(oS, nbS, inXP, expP, hasYP, origVP, n0, m0, h + 3)
  nExp := mem[h + 3]
  mQ := mem[h + 3 + 1]
  vlAddr := h + 3 + 2 + n0
  qToGAddr := vlAddr + n0 + 1
  qAddr := qToGAddr + n0 + 1
  qEncLen := 2 + mQ + mQ
  hp2 := pWt(kDyn, qAddr, qEncLen, hp1)
  tdPtr := mem[hp1]
  tdLen := mem[hp1 + 1]
  hp3 := pUnpTd(tdPtr, tdLen, hp2)
  kBags := mem[hp2]
  boAddr := mem[hp2 + 1]
  beAddr := mem[hp2 + 2]
  teAddr := mem[hp2 + 3]
  N := p * p + 1
  elAddr := hp3
  outAddr := elAddr + mQ
  witCap := N + 1 + N * (nExp + 1) + 1
  bqHp := outAddr + witCap
  kBq := 3 * (kDyn + 1)
  hp4 := pBq(kBq, phiBagAddr, phiBagLen, nExp + 1, mQ, qAddr + 2, vlAddr, elAddr,
    kBags, boAddr, beAddr, teAddr, outAddr, bqHp)
  mem[h] := nExp
  mem[h + 1] := qToGAddr
  mem[h + 2] := outAddr
  return hp4
}

/-- Argument bundle for `folioApexMarkerQuotQuery`. -/
structure FolioApexMarkerQQArg where
  ctx : FolioApexCompCtx
  origV : List ℕ
  t : ℕ
  alive : List ℕ
  exposed : List ℕ
  hasY : List ℕ
  s : ColoredGraph (ctx.a + 1)
  r : ℕ

def folioApexMarkerQuotQuerySpec (w : ℕ) (C_wt : ℕ → ℕ) (C_bq : ℕ × List ℕ → ℕ) :
    Spec FolioApexMarkerQQArg where
  pre := fun arg args =>
    ⨆ (oS : ℕ) (nbS : ℕ) (inXP : ℕ) (origVP : ℕ) (expP : ℕ) (hasYP : ℕ) (phiBagAddr : ℕ) (h : ℕ),
    let φB := apexGridBagFormula arg.ctx.p
    let sp := folioApexMarkerQuotQuerySpace C_wt C_bq arg.ctx.n₀ arg.ctx.m₀ arg.ctx.p arg.ctx.kDyn
    let cost := folioApexMarkerQuotQueryCost C_wt C_bq arg.ctx.n₀ arg.ctx.m₀ arg.ctx.p arg.ctx.kDyn
    ⌜args = [oS, nbS, inXP, origVP, expP, hasYP,
        arg.ctx.n₀, arg.ctx.m₀, arg.ctx.p, arg.ctx.kDyn, phiBagAddr, φB.encode.length, h] ∧
      10 < 2 ^ w ∧
      FolioApexSweepInv arg.ctx arg.t arg.alive arg.exposed arg.hasY arg.s ∧
      HasApexGridMinorOff (folioApexGraphOfColored arg.s) arg.ctx.xSet arg.ctx.p ∧
      arg.origV.length = arg.ctx.n₀ ∧ (∀ v < arg.ctx.n₀, arg.origV.getD v 0 < 2 ^ w) ∧
      3 * arg.ctx.p * arg.ctx.p + 4 < 2 ^ w ∧
      widthTestBound arg.ctx.kDyn < 2 ^ w ∧
      oS + arg.ctx.n₀ + 1 < 2 ^ w ∧ nbS + start (incNbrList arg.ctx.H) arg.ctx.n₀ < 2 ^ w ∧
      inXP + arg.ctx.n₀ < 2 ^ w ∧ origVP + arg.ctx.n₀ < 2 ^ w ∧
      expP + arg.ctx.n₀ < 2 ^ w ∧ hasYP + arg.ctx.n₀ < 2 ^ w ∧
      phiBagAddr + φB.encode.length < 2 ^ w ∧
      h + sp + arg.r < 2 ^ w⌝ *
    Assn.adj oS nbS arg.ctx.n₀ (incNbrList arg.ctx.H) *
    Assn.list inXP arg.ctx.inX *
    Assn.list origVP arg.origV *
    Assn.list expP arg.exposed *
    Assn.list hasYP arg.hasY *
    Assn.list phiBagAddr φB.encode *
    Assn.free h (sp + arg.r) *
    $ (cost : ℤ)
  post := fun arg args ret =>
    ⨆ (oS : ℕ) (nbS : ℕ) (inXP : ℕ) (origVP : ℕ) (expP : ℕ) (hasYP : ℕ) (phiBagAddr : ℕ) (h : ℕ)
      (qToGAddr : ℕ) (witAddr : ℕ)
      (A : Mso.Assignment (arg.ctx.p * arg.ctx.p + 1) 0)
      (vLists : List (List ℕ)) (eLists : List (List ℕ)),
    let φB := apexGridBagFormula arg.ctx.p
    let sp := folioApexMarkerQuotQuerySpace C_wt C_bq arg.ctx.n₀ arg.ctx.m₀ arg.ctx.p arg.ctx.kDyn
    let nExp := (qVerts arg.ctx.n₀ arg.exposed).length
    let wit := encodeWitness vLists eLists
    ⌜args = [oS, nbS, inXP, origVP, expP, hasYP,
        arg.ctx.n₀, arg.ctx.m₀, arg.ctx.p, arg.ctx.kDyn, phiBagAddr, φB.encode.length, h] ∧
      h + 3 ≤ qToGAddr ∧ qToGAddr + (nExp + 1) ≤ witAddr ∧ witAddr + wit.length ≤ ret ∧
      ret ≤ h + sp ∧ nExp ≤ arg.ctx.n₀ ∧
      φB.Satisfies (folioApexQuotLabelled arg.ctx arg.exposed arg.hasY) A ∧
      IsWitnessLists A vLists eLists⌝ *
    Assn.adj oS nbS arg.ctx.n₀ (incNbrList arg.ctx.H) *
    Assn.list inXP arg.ctx.inX *
    Assn.list origVP arg.origV *
    Assn.list expP arg.exposed *
    Assn.list hasYP arg.hasY *
    Assn.list phiBagAddr φB.encode *
    (h ↦ nExp) * (h + 1 ↦ qToGAddr) * (h + 2 ↦ witAddr) *
    Assn.block (h + 3) (qToGAddr - (h + 3)) *
    Assn.list qToGAddr (folioApexQuotOrigV arg.origV arg.ctx.n₀ arg.exposed) *
    Assn.block (qToGAddr + (nExp + 1)) (witAddr - (qToGAddr + (nExp + 1))) *
    Assn.list witAddr wit *
    Assn.block (witAddr + wit.length) (ret - (witAddr + wit.length)) *
    Assn.free ret arg.r

/-- Total workspace (in words) of `folioApexMarkerExit`. -/
def folioApexMarkerExitSpace (C_wt : ℕ → ℕ) (C_bq : ℕ × List ℕ → ℕ)
    (nG n₀ m₀ p kDyn : ℕ) : ℕ :=
  let N := p * p + 1
  let wtB := C_wt kDyn * (2 * n₀ + m₀ + 2)
  let bqIn := 2 * n₀ + m₀ + wtB + 2
  let bqB := 1 + C_bq (widthTestBound kDyn, (apexGridBagFormula p).encode) * bqIn
  let witCap := witnessBound N 0 (n₀ + 1) (m₀ + n₀)
  5 + folioApexExtractQuotSpace n₀ m₀ + wtB + (4 + 3 * wtB) + (m₀ + n₀) + witCap + bqB +
    (N + 1) + (n₀ + 1) + n₀ + nG + (2 * n₀ + 4 * p * p + 6)

/-- Total time-credit budget of `folioApexMarkerExit`. -/
def folioApexMarkerExitCost (C_wt : ℕ → ℕ) (C_bq : ℕ × List ℕ → ℕ)
    (nG mG n₀ m₀ p kDyn : ℕ) : ℕ :=
  let wtB := C_wt kDyn * (2 * n₀ + m₀ + 2)
  let bqIn := 2 * n₀ + m₀ + wtB + 2
  let bqB := 1 + C_bq (widthTestBound kDyn, (apexGridBagFormula p).encode) * bqIn
  35 * nG + 220 * mG + 850 * n₀ + 250 * m₀ + 125 * wtB + bqB + 550 * p * p + 2500

/-- Full marker-hit exit procedure of the apex-or-folio step of Lemma 14.1:
calls `folioApexMarkerQuotQuery`, unpacks the witness branches, builds `U_stop`, and calls
`folioApexExpandApexModel`. Writes `(outPtr, outLen)` at `(h, h + 1)` and returns `endPtr`. -/
wram_def folioApexMarkerExit (pMqq pUnpW pSufU pExp : ℕ)
    (gPtr, oS, nbS, inXP, expOrdP, origVP, expP, hasYP, n0, m0, t, c, p, kDyn, phiBagAddr, phiBagLen, h) {
  hp4 := pMqq(oS, nbS, inXP, origVP, expP, hasYP, n0, m0, p, kDyn, phiBagAddr, phiBagLen, h + 2)
  nExp := mem[h + 2]
  qToGAddr := mem[h + 2 + 1]
  outAddr := mem[h + 2 + 2]
  N := p * p + 1
  bOff := hp4
  bVerts := bOff + N + 1
  uDst := bVerts + n0 + 1
  uLen := c - t
  brOf := uDst + uLen
  nG := mem[gPtr]
  ansOut := brOf + nG
  z1 := pUnpW(outAddr, N, bOff, bVerts)
  z2 := pSufU(expOrdP, origVP, t, c, uDst)
  endPtr := pExp(gPtr, bOff, bVerts, qToGAddr, uDst, uLen, nExp, p, brOf, ansOut)
  mem[h] := ansOut
  mem[h + 1] := endPtr - ansOut
  return endPtr
}

/-- Argument bundle for `folioApexMarkerExit`. -/
structure FolioApexMarkerExitArg where
  G : Graph
  X : List ℕ
  ctx : FolioApexCompCtx
  origV : List ℕ
  t : ℕ
  alive : List ℕ
  exposed : List ℕ
  hasY : List ℕ
  s : ColoredGraph (ctx.a + 1)
  r : ℕ

def folioApexMarkerExitSpec (w : ℕ) (C_wt : ℕ → ℕ) (C_bq : ℕ × List ℕ → ℕ) :
    Spec FolioApexMarkerExitArg where
  pre := fun arg args =>
    ⨆ (gPtr : ℕ) (oS : ℕ) (nbS : ℕ) (inXP : ℕ) (expOrdP : ℕ) (origVP : ℕ)
      (expP : ℕ) (hasYP : ℕ) (phiBagAddr : ℕ) (h : ℕ),
    let φB := apexGridBagFormula arg.ctx.p
    let sp := folioApexMarkerExitSpace C_wt C_bq arg.G.n arg.ctx.n₀ arg.ctx.m₀ arg.ctx.p arg.ctx.kDyn
    let cost := folioApexMarkerExitCost C_wt C_bq arg.G.n arg.G.m arg.ctx.n₀ arg.ctx.m₀ arg.ctx.p arg.ctx.kDyn
    ⌜args = [gPtr, oS, nbS, inXP, expOrdP, origVP, expP, hasYP,
        arg.ctx.n₀, arg.ctx.m₀, arg.t, arg.ctx.c, arg.ctx.p, arg.ctx.kDyn,
        phiBagAddr, φB.encode.length, h] ∧
      10 < 2 ^ w ∧
      FolioApexCompEmbed arg.G arg.X arg.ctx arg.origV ∧
      FolioApexSweepInv arg.ctx arg.t arg.alive arg.exposed arg.hasY arg.s ∧
      arg.t < arg.ctx.c - 1 ∧
      HasApexGridMinorOff (folioApexGraphOfColored arg.s) arg.ctx.xSet arg.ctx.p ∧
      3 * arg.ctx.p * arg.ctx.p + 4 < 2 ^ w ∧
      widthTestBound arg.ctx.kDyn < 2 ^ w ∧
      gPtr + arg.G.encode.length < 2 ^ w ∧
      oS + arg.ctx.n₀ + 1 < 2 ^ w ∧ nbS + start (incNbrList arg.ctx.H) arg.ctx.n₀ < 2 ^ w ∧
      inXP + arg.ctx.n₀ < 2 ^ w ∧ expOrdP + arg.ctx.n₀ < 2 ^ w ∧ origVP + arg.ctx.n₀ < 2 ^ w ∧
      expP + arg.ctx.n₀ < 2 ^ w ∧ hasYP + arg.ctx.n₀ < 2 ^ w ∧
      phiBagAddr + φB.encode.length < 2 ^ w ∧
      h + sp + arg.r < 2 ^ w⌝ *
    Assn.list gPtr arg.G.encode *
    Assn.adj oS nbS arg.ctx.n₀ (incNbrList arg.ctx.H) *
    Assn.list inXP arg.ctx.inX *
    Assn.list expOrdP (padList arg.ctx.n₀ arg.ctx.expOrd) *
    Assn.list origVP arg.origV *
    Assn.list expP arg.exposed *
    Assn.list hasYP arg.hasY *
    Assn.list phiBagAddr φB.encode *
    Assn.free h (sp + arg.r) *
    $ (cost : ℤ)
  post := fun arg args ret =>
    ⨆ (gPtr : ℕ) (oS : ℕ) (nbS : ℕ) (inXP : ℕ) (expOrdP : ℕ) (origVP : ℕ)
      (expP : ℕ) (hasYP : ℕ) (phiBagAddr : ℕ) (h : ℕ) (outPtr : ℕ) (M : MinorModel),
    let φB := apexGridBagFormula arg.ctx.p
    let sp := folioApexMarkerExitSpace C_wt C_bq arg.G.n arg.ctx.n₀ arg.ctx.m₀ arg.ctx.p arg.ctx.kDyn
    let out := 1 :: M.encode
    ⌜args = [gPtr, oS, nbS, inXP, expOrdP, origVP, expP, hasYP,
        arg.ctx.n₀, arg.ctx.m₀, arg.t, arg.ctx.c, arg.ctx.p, arg.ctx.kDyn,
        phiBagAddr, φB.encode.length, h] ∧
      h + 2 ≤ outPtr ∧ outPtr + out.length = ret ∧ ret ≤ h + sp ∧
      M.IsModel (apexGrid arg.ctx.p) arg.G ∧
      (∀ x < (apexGrid arg.ctx.p).n, Disjoint (M.branchSet x) (arg.X.toFinset : Set ℕ))⌝ *
    Assn.list gPtr arg.G.encode *
    Assn.adj oS nbS arg.ctx.n₀ (incNbrList arg.ctx.H) *
    Assn.list inXP arg.ctx.inX *
    Assn.list expOrdP (padList arg.ctx.n₀ arg.ctx.expOrd) *
    Assn.list origVP arg.origV *
    Assn.list expP arg.exposed *
    Assn.list hasYP arg.hasY *
    Assn.list phiBagAddr φB.encode *
    (h ↦ outPtr) * (h + 1 ↦ out.length) *
    Assn.block (h + 2) (outPtr - (h + 2)) *
    Assn.list outPtr out *
    Assn.free ret arg.r

/-- Workspace (in words) of `folioApexCompFinish`. -/
def folioApexCompFinishSpace (C_wt : ℕ → ℕ) (n₀ m₀ kDyn : ℕ) : ℕ :=
  3 + folioApexExtractCompSpace n₀ m₀ + 2 * (C_wt kDyn * (n₀ + m₀ + 1))

/-- Time-credit budget of `folioApexCompFinish`. -/
def folioApexCompFinishCost (C_wt : ℕ → ℕ) (n₀ m₀ kDyn : ℕ) : ℕ :=
  360 * n₀ + 220 * m₀ + 85 * (C_wt kDyn * (n₀ + m₀ + 1)) + 520

/-- Full component-completion exit procedure of the apex-or-folio step of Lemma 14.1:
writes `U_i` at `uDst`, compresses `F_comp`, runs `WidthTest`, maps bags via `U_i` directly to
`hp2`, writes `(U_i.length, hp2, D_i.encode.length)` at `(h, h + 1, h + 2)`, and returns `hp2 + tdLen`. -/
wram_def folioApexCompFinish (pExtC pWt pMapTd : ℕ)
    (oS, nbS, aliveP, inXP, origVP, n0, m0, kDyn, uDst, h) {
  hp1 := pExtC(oS, nbS, aliveP, inXP, origVP, n0, m0, uDst, h + 3)
  nC := mem[h + 3]
  mC := mem[h + 3 + 1]
  fAddr := h + 3 + 2 + n0 + n0
  fEncLen := 2 + mC + mC
  hp2 := pWt(kDyn, fAddr, fEncLen, hp1)
  tdPtr := mem[hp1]
  tdLen := pMapTd(tdPtr, uDst, hp2)
  mem[h] := nC
  mem[h + 1] := hp2
  mem[h + 2] := tdLen
  return hp2 + tdLen
}

/-- Argument bundle for `folioApexCompFinish`. -/
structure FolioApexCompFinishArg where
  G : Graph
  X : List ℕ
  ctx : FolioApexCompCtx
  origV : List ℕ
  alive : List ℕ
  exposed : List ℕ
  hasY : List ℕ
  s : ColoredGraph (ctx.a + 1)
  uRem : ℕ
  r : ℕ

def folioApexCompFinishSpec (w : ℕ) (C_wt : ℕ → ℕ) : Spec FolioApexCompFinishArg where
  pre := fun arg args =>
    ⨆ (oS : ℕ) (nbS : ℕ) (aliveP : ℕ) (inXP : ℕ) (origVP : ℕ) (uDst : ℕ) (h : ℕ),
    let sp := folioApexCompFinishSpace C_wt arg.ctx.n₀ arg.ctx.m₀ arg.ctx.kDyn
    let cost := folioApexCompFinishCost C_wt arg.ctx.n₀ arg.ctx.m₀ arg.ctx.kDyn
    ⌜args = [oS, nbS, aliveP, inXP, origVP, arg.ctx.n₀, arg.ctx.m₀, arg.ctx.kDyn, uDst, h] ∧
      10 < 2 ^ w ∧
      FolioApexCompEmbed arg.G arg.X arg.ctx arg.origV ∧
      FolioApexSweepInv arg.ctx (arg.ctx.c - 1) arg.alive arg.exposed arg.hasY arg.s ∧
      arg.ctx.kDyn < 2 ^ w ∧
      arg.G.n < 2 ^ w ∧
      oS + arg.ctx.n₀ + 1 < 2 ^ w ∧ nbS + start (incNbrList arg.ctx.H) arg.ctx.n₀ < 2 ^ w ∧
      aliveP + arg.ctx.n₀ < 2 ^ w ∧ inXP + arg.ctx.n₀ < 2 ^ w ∧ origVP + arg.ctx.n₀ < 2 ^ w ∧
      uDst + arg.ctx.c + arg.uRem < 2 ^ w ∧
      h + sp + arg.r < 2 ^ w⌝ *
    Assn.adj oS nbS arg.ctx.n₀ (incNbrList arg.ctx.H) *
    Assn.list aliveP arg.alive *
    Assn.list inXP arg.ctx.inX *
    Assn.list origVP arg.origV *
    Assn.free uDst (arg.ctx.c + arg.uRem) *
    Assn.free h (sp + arg.r) *
    $ (cost : ℤ)
  post := fun arg args ret =>
    ⨆ (oS : ℕ) (nbS : ℕ) (aliveP : ℕ) (inXP : ℕ) (origVP : ℕ) (uDst : ℕ) (h : ℕ)
      (tdOut : ℕ) (D_i : TreeDecomp),
    let U_i := folioApexCompU arg.origV arg.ctx arg.alive
    let C_i := (arg.ctx.disc.map fun v => arg.origV.getD v 0).toFinset
    let wtCap := C_wt arg.ctx.kDyn * (arg.ctx.n₀ + arg.ctx.m₀ + 1)
    let sp := folioApexCompFinishSpace C_wt arg.ctx.n₀ arg.ctx.m₀ arg.ctx.kDyn
    ⌜args = [oS, nbS, aliveP, inXP, origVP, arg.ctx.n₀, arg.ctx.m₀, arg.ctx.kDyn, uDst, h] ∧
      h + 3 ≤ tdOut ∧ ret = tdOut + D_i.encode.length ∧ ret ≤ h + sp ∧
      U_i.length ≤ arg.ctx.c ∧ D_i.encode.length ≤ wtCap ∧
      U_i.Nodup ∧ (∀ v ∈ U_i, v < arg.G.n) ∧ (∀ v ∈ U_i, v ∉ arg.X) ∧
      D_i.IsInducedTreeDecomp arg.G U_i.toFinset ∧
      D_i.WidthAtMost (3 * arg.ctx.kDyn + 2) ∧
      (∀ e ∈ D_i.treeEdges, e.1 < D_i.k ∧ e.2 < D_i.k) ∧
      folioOn arg.G (arg.X.toFinset ∪ U_i.toFinset) arg.X.toFinset arg.ctx.d =
        folioOn arg.G (arg.X.toFinset ∪ C_i) arg.X.toFinset arg.ctx.d⌝ *
    Assn.adj oS nbS arg.ctx.n₀ (incNbrList arg.ctx.H) *
    Assn.list aliveP arg.alive *
    Assn.list inXP arg.ctx.inX *
    Assn.list origVP arg.origV *
    Assn.list uDst U_i *
    Assn.free (uDst + U_i.length) (arg.ctx.c - U_i.length + arg.uRem) *
    (h ↦ U_i.length) * (h + 1 ↦ tdOut) * (h + 2 ↦ D_i.encode.length) *
    Assn.block (h + 3) (tdOut - (h + 3)) *
    Assn.list tdOut D_i.encode *
    Assn.free ret arg.r

/-! ### Verification of `folioApexMarkerExit` and `folioApexCompFinish` -/

private lemma exists_split_add' {A B : ℕ} (h : B ≤ A) : ∃ rem, A = B + rem :=
  ⟨A - B, (Nat.add_sub_of_le h).symm⟩

private lemma block_join_sub' {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) :
    Assn.block a (b - a) * Assn.block b (c - b) = Assn.block a (c - a) :=
  block_merge2' h1 h2

set_option maxHeartbeats 1500000 in
theorem folioApexMarkerQuotQuery_meets {w : ℕ} {C_wt : ℕ → ℕ} {C_bq : ℕ × List ℕ → ℕ}
    {prog : Program} {f pExtQ pWt pUnpTd pBq : ℕ}
    (hp : prog.procs[f]? = some (folioApexMarkerQuotQuery pExtQ pWt pUnpTd pBq))
    (hExtQ : ∀ (ctx : FolioApexCompCtx) (t : ℕ) (alive exposed hasY origV : List ℕ) (s : ColoredGraph (ctx.a + 1)),
      Meets w prog pExtQ (folioApexExtractQuotientSpec w ctx t alive exposed hasY origV s))
    (hWt : Meets w prog pWt (widthTestSpec w C_wt))
    (hUnpTd : Meets w prog pUnpTd (folioApexUnpackTdSpec w))
    (hBq : ∀ p, Meets w prog pBq (bagQueryRuntimeSpec w C_bq (apexGridBagFormula p))) :
    Meets w prog f (folioApexMarkerQuotQuerySpec w C_wt C_bq) := by
  sep_enter ⟨ctx, origV, t, alive, exposed, hasY, s, r⟩ with
    h10 hinv hApex horigLen horigW h3p hkbqW hoSF hnbSF hinXF horigVF hexpF hhasYF hphiBF hhF
  wr_set Q := folioApexQuotGraph ctx exposed hasY
  wr_set L := folioApexQuotLabelled ctx exposed hasY
  wr_set nExp := (qVerts ctx.n₀ exposed).length
  wr_set N := ctx.p * ctx.p + 1
  wr_set wtB := C_wt ctx.kDyn * (2 * ctx.n₀ + ctx.m₀ + 2)
  wr_set bqIn := 2 * ctx.n₀ + ctx.m₀ + wtB + 2
  wr_set bqB := 1 + C_bq (widthTestBound ctx.kDyn, (apexGridBagFormula ctx.p).encode) * bqIn
  wr_set witCapMax := witnessBound N 0 (ctx.n₀ + 1) (ctx.m₀ + ctx.n₀)
  wr_set sp := folioApexMarkerQuotQuerySpace C_wt C_bq ctx.n₀ ctx.m₀ ctx.p ctx.kDyn
  have hsp_def : sp = 3 + folioApexExtractQuotSpace ctx.n₀ ctx.m₀ + wtB + (4 + 3 * wtB) +
      (ctx.m₀ + ctx.n₀) + witCapMax + bqB := rfl
  have hhhF_q : h + 3 + (6 + 5 * ctx.n₀ + 2 * ctx.m₀) + wtB + (4 + 3 * wtB) +
      (ctx.m₀ + ctx.n₀) + witCapMax + bqB + r < 2 ^ w := by
    dsimp [sp, folioApexMarkerQuotQuerySpace, folioApexExtractQuotSpace, N, wtB, bqIn, bqB, witCapMax] at hhF ⊢; wr_omega
  have hnExp_le : nExp ≤ ctx.n₀ := qVerts_length_le ctx.n₀ exposed
  have hpp_w : ctx.p * ctx.p + 1 < 2 ^ w := by wr_nlinarith
  have hkbq_def : widthTestBound ctx.kDyn = 3 * (ctx.kDyn + 1) := rfl
  have hL_n : L.graph.n = nExp + 1 := rfl
  have hL_m : L.graph.m = Q.m := rfl
  have hN_le_wit : N + 1 + N * (nExp + 1) + 1 ≤ witCapMax := by
    unfold witCapMax witnessBound
    have : N * (nExp + 1) ≤ N * (ctx.n₀ + 1) := Nat.mul_le_mul_left N (by wr_omega)
    wr_omega
  have hQm_le : Q.m ≤ ctx.m₀ + ctx.n₀ := folioApexQuotGraph_m_le
  have hQs : Q.IsSimple := folioApexQuotGraph_isSimple hinv
  have hQ_enc : Q.encode.length = 2 + 2 * Q.m := graph_encode_length Q
  have hQ_sz : Q.size + 1 ≤ 2 * ctx.n₀ + ctx.m₀ + 2 := by
    unfold Graph.size; change (nExp + 1) + Q.m + 1 ≤ _; wr_omega
  have hwt_le : C_wt ctx.kDyn * (Q.size + 1) ≤ wtB := Nat.mul_le_mul_left _ hQ_sz
  -- Split 3 header cells `[h, h + 3)`
  obtain ⟨sp1, hsp1⟩ := exists_split_add' (A := sp) (B := 3) (by wr_omega)
  rw [show sp + r = 3 + (sp1 + r) by wr_omega]
  sep_apply Assn.free_add' h 3 (sp1 + r)
  -- 1. Call `folioApexExtractQuotient`
  obtain ⟨sp2, hsp2⟩ := exists_split_add' (A := sp1) (B := folioApexExtractQuotSpace ctx.n₀ ctx.m₀) (by wr_omega)
  rw [show sp1 + r = folioApexExtractQuotSpace ctx.n₀ ctx.m₀ + (sp2 + r) by wr_omega]
  have hExtQ' := hExtQ ctx t alive exposed hasY origV s
  sep_step from (sp2 + r)
  clear hExtQ hExtQ'
  wr_set hp1_0 := h + 3 + folioApexExtractQuotSpace ctx.n₀ ctx.m₀
  have hhp1_eq : hp1 = hp1_0 := by assumption
  rw [hhp1_eq]
  sep_step; sep_step -- nExp, mQ
  have hnExp_eq : nExp_1 = nExp := by assumption
  have hmQ_eq : mQ = Q.m := by assumption
  subst hnExp_eq hmQ_eq
  sep_step; sep_step; sep_step; sep_step -- vlAddr, qToGAddr, qAddr, qEncLen
  have hqEncL : qEncLen = Q.encode.length := by rw [hqEncLen, hQ_enc]; wr_omega
  rw [hqEncL]
  -- 2. Call `WidthTest` on `Q`
  wr_set wtUsed := C_wt ctx.kDyn * (Q.size + 1)
  obtain ⟨sp3, hsp3⟩ := exists_split_add' (A := sp2) (B := wtUsed) (by wr_omega)
  rw [show sp2 + r = wtUsed + (sp3 + r) by wr_omega]
  have hkDyn_w : ctx.kDyn < 2 ^ w := by unfold widthTestBound at hkbqW; wr_omega
  sep_step from (ctx.kDyn, Q, sp3 + r)
  clear hWt
  have hres_wt : WidthTestResult Q ctx.kDyn res := by assumption
  have hres_some : ∃ D : TreeDecomp, res = some D := by
    cases res with
    | none =>
      exfalso
      obtain ⟨D0, hD0, hD0w⟩ := folioApexQuotGraph_tw hinv
      obtain ⟨j, hj⟩ := hres_wt D0 hD0
      have := hD0w j; wr_omega
    | some D => exact ⟨D, rfl⟩
  obtain ⟨D, rfl⟩ := hres_some
  dsimp only [WidthTestResult, widthTestWords] at *
  obtain ⟨hD_td, hD_w⟩ := hres_wt
  sep_step; sep_step -- tdPtr, tdLen
  have hD_enc_le : D.encode.length ≤ wtB := by wr_omega
  -- 3. Call `folioApexUnpackTd`
  wr_set sTd := folioApexUnpackTdSpace D.encode.length
  have hsTd_le : sTd ≤ 4 + 3 * wtB := by unfold sTd folioApexUnpackTdSpace; wr_omega
  obtain ⟨sp4, hsp4⟩ := exists_split_add' (A := sp3) (B := sTd) (by wr_omega)
  rw [show sp3 + r = sTd + (sp4 + r) by wr_omega]
  sep_step from (D, sp4 + r)
  clear hUnpTd
  have hhp3_eq : hp3 = hp2 + sTd := by assumption
  rw [hhp3_eq]
  -- Fold dead `[hp1_0, hp2)` immediately into `Assn.block hp1_0 (hp2 - hp1_0)`
  have hfold_s2 :
      (hp1_0 ↦ p) * (hp1_0 + 1 ↦ D.encode.length) * Assn.block (hp1_0 + 2) (p - (hp1_0 + 2)) *
      Assn.list p D.encode * Assn.block (p + D.encode.length) (hp2 - (p + D.encode.length)) ≤
      Assn.block hp1_0 (hp2 - hp1_0) := by
    calc _ ≤ Assn.block hp1_0 1 * Assn.block (hp1_0 + 1) 1 * Assn.block (hp1_0 + 2) (p - (hp1_0 + 2)) *
          Assn.block p D.encode.length * Assn.block (p + D.encode.length) (hp2 - (p + D.encode.length)) := by
            repeat apply Assn.mul_le_mul_of_le
            · exact pt_le_block1' _ _
            · exact pt_le_block1' _ _
            · exact le_rfl
            · exact Assn.list_le_block rfl
            · exact le_rfl
      _ = Assn.block hp1_0 2 * Assn.block (hp1_0 + 2) (p - (hp1_0 + 2)) *
          Assn.block p D.encode.length * Assn.block (p + D.encode.length) (hp2 - (p + D.encode.length)) := by
            rw [block_merge_eq' (a := hp1_0) (n := 1) (m := 1) rfl]
      _ = Assn.block hp1_0 (p - hp1_0) * Assn.block p D.encode.length *
          Assn.block (p + D.encode.length) (hp2 - (p + D.encode.length)) := by
            rw [block_merge_eq' (a := hp1_0) (b := hp1_0 + 2) (n := 2) (m := p - (hp1_0 + 2)) rfl,
                show 2 + (p - (hp1_0 + 2)) = p - hp1_0 by wr_omega]
      _ = Assn.block hp1_0 (p + D.encode.length - hp1_0) *
          Assn.block (p + D.encode.length) (hp2 - (p + D.encode.length)) := by
            rw [block_merge_eq' (a := hp1_0) (b := p) (n := p - hp1_0) (m := D.encode.length) (by wr_omega),
                show p - hp1_0 + D.encode.length = p + D.encode.length - hp1_0 by wr_omega]
      _ = Assn.block hp1_0 (hp2 - hp1_0) := block_merge2' (by wr_omega) (by wr_omega)
  sep_apply hfold_s2
  sep_step; sep_step; sep_step; sep_step -- kBags, boAddr, beAddr, teAddr
  sep_step -- N := p * p + 1
  have hN_eq : N_1 = N := by assumption
  subst hN_eq
  sep_step; sep_step -- elAddr, outAddr
  have houtAddr_eq : outAddr = hp2 + sTd + Q.m := by assumption
  subst houtAddr_eq
  sep_step; sep_step; sep_step -- witCap, bqHp, kBq
  -- 4. Call `BagQuery`
  wr_set witCap0 := witnessBound N 0 (nExp + 1) Q.m
  have hwitCap_eq : witCap = witCap0 := by
    have hw : witCap = N + 1 + N * (nExp + 1) + 1 := by assumption
    unfold witCap0 witnessBound; wr_omega
  subst hwitCap_eq
  have hwitCap_le : witCap0 ≤ witCapMax := by
    unfold witCap0 witCapMax witnessBound
    have : N * (nExp + 1) ≤ N * (ctx.n₀ + 1) := Nat.mul_le_mul_left N (by wr_omega)
    wr_omega
  have hbqIn_le : bagQueryInputSize L D ≤ bqIn := by
    unfold bagQueryInputSize
    have hds := decompSize_le_encode_length D
    change (nExp + 1) + Q.m + decompSize D + 1 ≤ 2 * ctx.n₀ + ctx.m₀ + wtB + 2
    wr_omega
  wr_set bqUsed := 1 + C_bq (widthTestBound ctx.kDyn, (apexGridBagFormula ctx.p).encode) * bagQueryInputSize L D
  have hbqUsed_le : bqUsed ≤ bqB := Nat.add_le_add_left (Nat.mul_le_mul_left _ hbqIn_le) 1
  obtain ⟨sp5, hsp5⟩ := exists_split_add' (A := sp4) (B := Q.m + witCap0 + bqUsed) (by wr_omega)
  rw [show sp4 + r = Q.m + (witCap0 + (bqUsed + (sp5 + r))) by wr_omega]
  sep_apply Assn.free_add' (hp2 + sTd) Q.m (witCap0 + (bqUsed + (sp5 + r)))
  sep_apply Assn.free_add' (hp2 + sTd + Q.m) witCap0 (bqUsed + (sp5 + r))
  sep_apply graph_encode_split' Q (h + 3 + 2 + ctx.n₀ + (ctx.n₀ + 1) + (ctx.n₀ + 1))
  have hbqIn_assn :
      Assn.list (h + 3 + 2 + ctx.n₀ + (ctx.n₀ + 1) + (ctx.n₀ + 1) + 2) (edgeCells Q.edges) *
      Assn.list (h + 3 + 2 + ctx.n₀) (folioApexQuotVLab ctx exposed) *
      Assn.free (hp2 + sTd) Q.m *
      Assn.list (hp2 + 4) (bagOffsets D) *
      Assn.list (hp2 + 4 + D.encode.length) D.bags.flatten *
      Assn.list (hp2 + 4 + D.encode.length + D.encode.length) (edgeCells D.treeEdges) =
      bagQueryInputAssn (h + 3 + 2 + ctx.n₀ + (ctx.n₀ + 1) + (ctx.n₀ + 1) + 2)
        (h + 3 + 2 + ctx.n₀) (hp2 + sTd)
        (hp2 + 4) (hp2 + 4 + D.encode.length) (hp2 + 4 + D.encode.length + D.encode.length) L D := rfl
  sep_apply hbqIn_assn
  have hL_val : L.IsValid 2 1 := folioApexQuotLabelled_isValid hinv
  have hD_mw : Mso.WidthAtMost D (widthTestBound ctx.kDyn) := fun j => le_trans (hD_w j) (Nat.le_succ _)
  have hBq' := hBq ctx.p
  have hwit_match : witCap0 = witnessBound (ctx.p * ctx.p + 1) 0 L.graph.n L.graph.m := rfl
  sep_step from (widthTestBound ctx.kDyn, L, D, sp5 + r)
  clear hBq hBq'
  -- Unpack `bagQueryOutAssn` and rule out `hit = 0`
  have hsat_ex := folioApexQuotLabelled_sat_exists hinv hApex
  have hnot_miss : ¬ (hit = 0 ∧ ¬ ∃ A : Mso.Assignment N 0, (apexGridBagFormula ctx.p).Satisfies L A) :=
    fun h => h.2 hsat_ex
  have hout_elim : bagQueryOutAssn (apexGridBagFormula ctx.p) (hp2 + sTd + Q.m) L hit =
      ⨆ (A : Mso.Assignment N 0) (vLists : List (List ℕ)) (eLists : List (List ℕ)),
        ⌜hit = 1 ∧ (apexGridBagFormula ctx.p).Satisfies L A ∧ IsWitnessLists A vLists eLists⌝ *
        Assn.list (hp2 + sTd + Q.m) (encodeWitness vLists eLists) *
        Assn.block (hp2 + sTd + Q.m + (encodeWitness vLists eLists).length)
          (witCap0 - (encodeWitness vLists eLists).length) := by
    unfold bagQueryOutAssn; dsimp only
    rw [show (hit = 0 ∧ ¬ ∃ A : Mso.Assignment N 0, (apexGridBagFormula ctx.p).Satisfies L A) = False from
        propext ⟨hnot_miss, False.elim⟩, Assn.pure_false_mul, bot_sup_eq]
    rfl
  sep_apply hout_elim
  have hSat_A : (apexGridBagFormula ctx.p).Satisfies L A := by assumption
  have hWit_A : IsWitnessLists A vLists eLists := by assumption
  obtain ⟨hAVal, _, _, _⟩ :=
    (apexGridBagFormula_satisfies_iff hL_val (folioApexQuotLabelled_vLab_iff hinv) A).mp hSat_A
  have hwl := length_encodeWitness_le hAVal hWit_A
  -- Write `(nExp, qToGAddr, outAddr)` at `(h, h + 1, h + 2)`
  have hhdr3 : Assn.free h 3 = (h ↦ 0) * (h + 1 ↦ 0) * (h + 2 ↦ 0) := by
    simp [Assn.free, Assn.list, mul_assoc]
  sep_apply hhdr3
  sep_step; sep_step; sep_step
  rw [show sp5 + r = r + sp5 from Nat.add_comm sp5 r]
  sep_apply Assn.free_add' hp4 r sp5
  -- Unfold `bagQueryInputAssn` and fold all dead regions into the 3 postcondition blocks BEFORE `sep_run`!
  have hbqIn_unfold : bagQueryInputAssn (h + 3 + 2 + ctx.n₀ + (ctx.n₀ + 1) + (ctx.n₀ + 1) + 2)
      (h + 3 + 2 + ctx.n₀) (hp2 + sTd)
      (hp2 + 4) (hp2 + 4 + D.encode.length) (hp2 + 4 + D.encode.length + D.encode.length) L D =
      Assn.list (h + 3 + 2 + ctx.n₀ + (ctx.n₀ + 1) + (ctx.n₀ + 1) + 2) (edgeCells Q.edges) *
      Assn.list (h + 3 + 2 + ctx.n₀) (folioApexQuotVLab ctx exposed) *
      Assn.list (hp2 + sTd) (List.replicate Q.m 0) *
      Assn.list (hp2 + 4) (bagOffsets D) *
      Assn.list (hp2 + 4 + D.encode.length) D.bags.flatten *
      Assn.list (hp2 + 4 + D.encode.length + D.encode.length) (edgeCells D.treeEdges) := rfl
  sep_apply hbqIn_unfold
  wr_set vlA := h + 3 + 2 + ctx.n₀
  wr_set qToGA := vlA + ctx.n₀ + 1
  wr_set qA := qToGA + ctx.n₀ + 1
  wr_set witAddr0 := hp2 + sTd + Q.m
  have hqA_le_hp1 : qA ≤ hp1_0 := by dsimp [hp1_0, qA, qToGA, vlA, folioApexExtractQuotSpace]; wr_omega
  have hhp1_le_hp2 : hp1_0 ≤ hp2 := by wr_omega
  have hfold_s1a :
      (h + 3 ↦ nExp) * (h + 3 + 1 ↦ Q.m) * Assn.block (h + 3 + 2) ctx.n₀ *
      Assn.list vlA (folioApexQuotVLab ctx exposed) * Assn.block (vlA + (nExp + 1)) (ctx.n₀ + 1 - (nExp + 1)) ≤
      Assn.block (h + 3) (qToGA - (h + 3)) := by
    have hvl_l : (folioApexQuotVLab ctx exposed).length = nExp + 1 := by simp [folioApexQuotVLab, nExp]
    calc _ ≤ Assn.block (h + 3) 1 * Assn.block (h + 3 + 1) 1 * Assn.block (h + 3 + 2) ctx.n₀ *
          Assn.block vlA (nExp + 1) * Assn.block (vlA + (nExp + 1)) (ctx.n₀ + 1 - (nExp + 1)) := by
            repeat apply Assn.mul_le_mul_of_le
            · exact pt_le_block1' _ _
            · exact pt_le_block1' _ _
            · exact le_rfl
            · exact Assn.list_le_block hvl_l
            · exact le_rfl
      _ = Assn.block (h + 3) (2 + ctx.n₀ + (nExp + 1)) *
          Assn.block (vlA + (nExp + 1)) (ctx.n₀ + 1 - (nExp + 1)) := by
            rw [block_merge_eq' (a := h + 3) (n := 1) (m := 1) rfl,
                block_merge_eq' (a := h + 3) (n := 2) (m := ctx.n₀) (by wr_omega),
                block_merge_eq' (a := h + 3) (b := vlA) (n := 2 + ctx.n₀) (m := nExp + 1) (by dsimp [vlA]; wr_omega)]
      _ = Assn.block (h + 3) (qToGA - (h + 3)) := by
            rw [block_merge_eq' (a := h + 3) (b := vlA + (nExp + 1)) (n := 2 + ctx.n₀ + (nExp + 1))
                (m := ctx.n₀ + 1 - (nExp + 1)) (by dsimp [vlA]; wr_omega)]
            congr 1; dsimp [qToGA, vlA]; wr_omega
  have hfold_s1b :
      Assn.block (qToGA + (nExp + 1)) (ctx.n₀ + 1 - (nExp + 1)) *
      (qA ↦ Q.n) * (qA + 1 ↦ Q.m) * Assn.list (qA + 2) (edgeCells Q.edges) *
      Assn.block (qA + Q.encode.length) (2 + 2 * (ctx.m₀ + ctx.n₀) - Q.encode.length) ≤
      Assn.block (qToGA + (nExp + 1)) (hp1_0 - (qToGA + (nExp + 1))) := by
    have hqe_l : (edgeCells Q.edges).length = 2 * Q.m := by rw [length_edgeCells]; unfold Graph.m; wr_omega
    calc _ ≤ Assn.block (qToGA + (nExp + 1)) (ctx.n₀ + 1 - (nExp + 1)) *
          Assn.block qA 1 * Assn.block (qA + 1) 1 * Assn.block (qA + 2) (2 * Q.m) *
          Assn.block (qA + Q.encode.length) (2 + 2 * (ctx.m₀ + ctx.n₀) - Q.encode.length) := by
            repeat apply Assn.mul_le_mul_of_le
            · exact le_rfl
            · exact pt_le_block1' _ _
            · exact pt_le_block1' _ _
            · exact Assn.list_le_block hqe_l
            · exact le_rfl
      _ = Assn.block (qToGA + (nExp + 1)) (qA - (qToGA + (nExp + 1))) *
          Assn.block qA (hp1_0 - qA) := by
            have h1 : Assn.block (qToGA + (nExp + 1)) (ctx.n₀ + 1 - (nExp + 1)) =
                Assn.block (qToGA + (nExp + 1)) (qA - (qToGA + (nExp + 1))) := by
              congr 1; dsimp [qA]; wr_omega
            have h2 : Assn.block qA 1 * Assn.block (qA + 1) 1 * Assn.block (qA + 2) (2 * Q.m) *
                Assn.block (qA + Q.encode.length) (2 + 2 * (ctx.m₀ + ctx.n₀) - Q.encode.length) =
                Assn.block qA (hp1_0 - qA) := by
              rw [block_merge_eq' (a := qA) (n := 1) (m := 1) rfl,
                  block_merge_eq' (a := qA) (n := 2) (m := 2 * Q.m) (by wr_omega),
                  block_merge_eq' (a := qA) (b := qA + Q.encode.length) (n := 2 + 2 * Q.m)
                    (m := 2 + 2 * (ctx.m₀ + ctx.n₀) - Q.encode.length) (by wr_omega)]
              congr 1; dsimp [hp1_0, qA, qToGA, vlA, folioApexExtractQuotSpace]; wr_omega
            rw [← h1, ← h2]; ac_rfl
      _ = Assn.block (qToGA + (nExp + 1)) (hp1_0 - (qToGA + (nExp + 1))) :=
            block_merge2' (by dsimp [qA]; wr_omega) hqA_le_hp1
  have hfold_s3a :
      (hp2 ↦ D.k) * (hp2 + 1 ↦ hp2 + 4) * (hp2 + 2 ↦ hp2 + 4 + D.encode.length) *
      (hp2 + 3 ↦ hp2 + 4 + D.encode.length + D.encode.length) *
      Assn.list (hp2 + 4) (bagOffsets D) * Assn.block (hp2 + 4 + (D.k + 1)) (D.encode.length - (D.k + 1)) ≤
      Assn.block hp2 (4 + D.encode.length) := by
    calc _ ≤ Assn.block hp2 1 * Assn.block (hp2 + 1) 1 * Assn.block (hp2 + 2) 1 * Assn.block (hp2 + 3) 1 *
          Assn.block (hp2 + 4) (D.k + 1) * Assn.block (hp2 + 4 + (D.k + 1)) (D.encode.length - (D.k + 1)) := by
            repeat apply Assn.mul_le_mul_of_le
            · exact pt_le_block1' _ _
            · exact pt_le_block1' _ _
            · exact pt_le_block1' _ _
            · exact pt_le_block1' _ _
            · exact Assn.list_le_block (length_bagOffsets D)
            · exact le_rfl
      _ = Assn.block hp2 (4 + D.encode.length) := by
            rw [block_merge_eq' (a := hp2) (n := 1) (m := 1) rfl,
                block_merge_eq' (a := hp2) (n := 2) (m := 1) (by wr_omega),
                block_merge_eq' (a := hp2) (n := 3) (m := 1) (by wr_omega),
                block_merge_eq' (a := hp2) (n := 4) (m := D.k + 1) (by wr_omega),
                block_merge_eq' (a := hp2) (n := 4 + (D.k + 1)) (m := D.encode.length - (D.k + 1)) (by wr_omega)]
            congr 1; wr_omega
  have hfold_s3b :
      Assn.list (hp2 + 4 + D.encode.length) D.bags.flatten *
      Assn.block (hp2 + 4 + D.encode.length + bagTotalSize D) (D.encode.length - bagTotalSize D) *
      Assn.list (hp2 + 4 + D.encode.length + D.encode.length) (edgeCells D.treeEdges) *
      Assn.block (hp2 + 4 + D.encode.length + D.encode.length + 2 * D.treeEdges.length)
        (D.encode.length - 2 * D.treeEdges.length) *
      Assn.list (hp2 + sTd) (List.replicate Q.m 0) ≤
      Assn.block (hp2 + 4 + D.encode.length) (2 * D.encode.length + Q.m) := by
    have hte_l : (edgeCells D.treeEdges).length = 2 * D.treeEdges.length := by rw [length_edgeCells]; wr_omega
    calc _ ≤ Assn.block (hp2 + 4 + D.encode.length) (bagTotalSize D) *
          Assn.block (hp2 + 4 + D.encode.length + bagTotalSize D) (D.encode.length - bagTotalSize D) *
          Assn.block (hp2 + 4 + D.encode.length + D.encode.length) (2 * D.treeEdges.length) *
          Assn.block (hp2 + 4 + D.encode.length + D.encode.length + 2 * D.treeEdges.length)
            (D.encode.length - 2 * D.treeEdges.length) *
          Assn.block (hp2 + sTd) Q.m := by
            repeat apply Assn.mul_le_mul_of_le
            · exact Assn.list_le_block (length_flatten_bags D)
            · exact le_rfl
            · exact Assn.list_le_block hte_l
            · exact le_rfl
            · exact Assn.list_le_block List.length_replicate
      _ = Assn.block (hp2 + 4 + D.encode.length) (2 * D.encode.length) * Assn.block (hp2 + sTd) Q.m := by
            rw [block_merge_eq' (a := hp2 + 4 + D.encode.length) (n := bagTotalSize D)
                  (m := D.encode.length - bagTotalSize D) (by wr_omega),
                show bagTotalSize D + (D.encode.length - bagTotalSize D) = D.encode.length by wr_omega,
                block_merge_eq' (a := hp2 + 4 + D.encode.length) (n := D.encode.length)
                  (m := 2 * D.treeEdges.length) (by wr_omega),
                block_merge_eq' (a := hp2 + 4 + D.encode.length) (n := D.encode.length + 2 * D.treeEdges.length)
                  (m := D.encode.length - 2 * D.treeEdges.length) (by wr_omega)]
            congr 2; wr_omega
      _ = Assn.block (hp2 + 4 + D.encode.length) (2 * D.encode.length + Q.m) :=
            block_merge_eq' (a := hp2 + 4 + D.encode.length) (b := hp2 + sTd)
              (n := 2 * D.encode.length) (m := Q.m) (by dsimp [sTd, folioApexUnpackTdSpace]; wr_omega)
  have hmerge_mid :
      Assn.block (qToGA + (nExp + 1)) (hp1_0 - (qToGA + (nExp + 1))) *
      Assn.block hp1_0 (hp2 - hp1_0) *
      Assn.block hp2 (4 + D.encode.length) *
      Assn.block (hp2 + 4 + D.encode.length) (2 * D.encode.length + Q.m) =
      Assn.block (qToGA + (nExp + 1)) (witAddr0 - (qToGA + (nExp + 1))) := by
    have h1 : Assn.block hp2 (4 + D.encode.length) *
        Assn.block (hp2 + 4 + D.encode.length) (2 * D.encode.length + Q.m) =
        Assn.block hp2 (sTd + Q.m) := by
      rw [block_merge_eq' (a := hp2) (b := hp2 + 4 + D.encode.length) (n := 4 + D.encode.length)
            (m := 2 * D.encode.length + Q.m) (by wr_omega)]
      congr 1; dsimp [sTd, folioApexUnpackTdSpace]; wr_omega
    rw [mul_assoc _ (Assn.block hp2 _), h1,
        block_merge2' (by dsimp [qA] at hqA_le_hp1; wr_omega) hhp1_le_hp2,
        block_merge_eq' (a := qToGA + (nExp + 1)) (b := hp2) (n := hp2 - (qToGA + (nExp + 1)))
          (m := sTd + Q.m) (by dsimp [qA] at hqA_le_hp1; wr_omega)]
    congr 1; dsimp [witAddr0, qA] at *; wr_omega
  have hfold_tail :
      Assn.block (witAddr0 + (encodeWitness vLists eLists).length)
        (witCap0 - (encodeWitness vLists eLists).length) *
      (witAddr0 + witCap0 ↦ hit) *
      Assn.block (witAddr0 + witCap0 + 1) (hp4 - (witAddr0 + witCap0 + 1)) ≤
      Assn.block (witAddr0 + (encodeWitness vLists eLists).length)
        (hp4 - (witAddr0 + (encodeWitness vLists eLists).length)) := by
    calc _ ≤ Assn.block (witAddr0 + (encodeWitness vLists eLists).length)
            (witCap0 - (encodeWitness vLists eLists).length) *
          Assn.block (witAddr0 + witCap0) 1 *
          Assn.block (witAddr0 + witCap0 + 1) (hp4 - (witAddr0 + witCap0 + 1)) := by
            repeat apply Assn.mul_le_mul_of_le
            · exact le_rfl
            · exact pt_le_block1' _ _
            · exact le_rfl
      _ = Assn.block (witAddr0 + (encodeWitness vLists eLists).length)
            (witAddr0 + witCap0 + 1 - (witAddr0 + (encodeWitness vLists eLists).length)) *
          Assn.block (witAddr0 + witCap0 + 1) (hp4 - (witAddr0 + witCap0 + 1)) := by
            rw [block_merge_eq' (a := witAddr0 + (encodeWitness vLists eLists).length)
                  (b := witAddr0 + witCap0) (n := witCap0 - (encodeWitness vLists eLists).length) (m := 1) (by wr_omega)]
            congr 2; wr_omega
      _ = Assn.block (witAddr0 + (encodeWitness vLists eLists).length)
            (hp4 - (witAddr0 + (encodeWitness vLists eLists).length)) :=
            block_merge2' (by wr_omega) (by wr_omega)
  sep_apply hfold_s1a
  sep_apply hfold_s1b
  sep_apply hfold_s3a
  sep_apply hfold_s3b
  sep_apply hmerge_mid
  sep_apply hfold_tail
  have hqT_ge : h + 3 ≤ qToGA := by dsimp [qToGA, vlA]; wr_omega
  have hqT_le_w : qToGA + (nExp + 1) ≤ witAddr0 := by dsimp [witAddr0, qA] at *; wr_omega
  have hw_le_hp4 : witAddr0 + (encodeWitness vLists eLists).length ≤ hp4 := by dsimp [witAddr0] at *; wr_omega
  have hhp4_le_sp : hp4 ≤ h + sp := by dsimp [sp, folioApexMarkerQuotQuerySpace] at *; wr_omega
  have hqToG_eq : qToGAddr = qToGA := by dsimp [qToGA, vlA]; wr_omega
  rw [hqToG_eq]
  sep_run
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (le_iSup_of_le oS <| le_iSup_of_le nbS <| le_iSup_of_le inXP <| le_iSup_of_le origVP <|
      le_iSup_of_le expP <| le_iSup_of_le hasYP <| le_iSup_of_le phiBagAddr <| le_iSup_of_le h <|
      le_iSup_of_le qToGA <| le_iSup_of_le witAddr0 <| le_iSup_of_le A <| le_iSup_of_le vLists <|
      le_iSup_of_le eLists le_rfl) le_rfl)
  sep_entail
  unfold folioApexMarkerQuotQueryCost; dsimp only [wtB, bqB, bqIn, wtUsed, bqUsed] at *; wr_omega

private lemma folioApexExpandCost_le_marker (G : Graph) (origV U : List ℕ) (nExp n₀ p : ℕ) (B : ℕ → List ℕ)
    (hnExp : nExp ≤ n₀) (hstart : start B (p * p + 1) ≤ n₀ + 1) (hU : U.length ≤ n₀)
    (hbr : expandedBranchesEncLen origV U nExp (p * p + 1) B ≤ p * p + 2 + (nExp + 1) + U.length) :
    folioApexExpandCost G origV U nExp p B ≤
      65 * (n₀ + 1) + 55 * (p * p + 2 + (n₀ + 1) + n₀) +
      35 * G.n + 220 * G.m + 220 * (p * p + 1) + 35 * (3 * (p * p)) + 350 := by
  unfold folioApexExpandCost
  have hae : apexEdgeCount p ≤ 3 * (p * p) := by
    unfold apexEdgeCount
    have := Nat.mul_le_mul_left p (Nat.sub_le p 1)
    wr_omega
  wr_omega

private lemma folioApexMarkerExit_cost_le (C_wt : ℕ → ℕ) (C_bq : ℕ × List ℕ → ℕ)
    (nG mG n₀ m₀ p kDyn st remU expCost : ℕ)
    (hst : st ≤ n₀ + 1) (hremU : remU ≤ n₀)
    (hexp : expCost ≤ 65 * (n₀ + 1) + 55 * (p * p + 2 + (n₀ + 1) + n₀) +
      35 * nG + 220 * mG + 220 * (p * p + 1) + 35 * (3 * (p * p)) + 350) :
    folioApexMarkerQuotQueryCost C_wt C_bq n₀ m₀ p kDyn +
      (75 * (p * p + 1) + 65 * st + 60) + (55 * remU + 35) + expCost + 150 ≤
      folioApexMarkerExitCost C_wt C_bq nG mG n₀ m₀ p kDyn := by
  unfold folioApexMarkerExitCost folioApexMarkerQuotQueryCost
  dsimp only
  have h550 : 550 * p * p = 550 * (p * p) := Nat.mul_assoc ..
  wr_omega

set_option maxHeartbeats 2500000 in
theorem folioApexMarkerExit_meets {w : ℕ} {C_wt : ℕ → ℕ} {C_bq : ℕ × List ℕ → ℕ}
    {prog : Program} {f pMqq pUnpW pSufU pExp : ℕ}
    (hp : prog.procs[f]? = some (folioApexMarkerExit pMqq pUnpW pSufU pExp))
    (hMqq : Meets w prog pMqq (folioApexMarkerQuotQuerySpec w C_wt C_bq))
    (hUnpW : Meets w prog pUnpW (folioApexUnpackWitnessSpec w))
    (hSufU : Meets w prog pSufU (folioApexBuildSuffixUSpec w))
    (hExp : Meets w prog pExp (folioApexExpandApexModelSpec w)) :
    Meets w prog f (folioApexMarkerExitSpec w C_wt C_bq) := by
  sep_enter ⟨G, X, ctx, origV, t, alive, exposed, hasY, s, r⟩ with
    h10 hEmb hinv ht hApex h3p hkbqW hgF hoSF hnbSF hinXF hexpOrdF horigVF hexpF hhasYF hphiBF hhF
  wr_set Q := folioApexQuotGraph ctx exposed hasY
  wr_set L := folioApexQuotLabelled ctx exposed hasY
  wr_set nExp := (qVerts ctx.n₀ exposed).length
  wr_set N := ctx.p * ctx.p + 1
  wr_set spQQ := folioApexMarkerQuotQuerySpace C_wt C_bq ctx.n₀ ctx.m₀ ctx.p ctx.kDyn
  wr_set sp := folioApexMarkerExitSpace C_wt C_bq G.n ctx.n₀ ctx.m₀ ctx.p ctx.kDyn
  have hsp_eq : sp = 2 + spQQ + (N + 1) + (ctx.n₀ + 1) + ctx.n₀ + G.n + (2 * ctx.n₀ + 4 * ctx.p * ctx.p + 6) := by
    unfold sp spQQ folioApexMarkerExitSpace folioApexMarkerQuotQuerySpace; dsimp only [N]; wr_omega
  have horigLen : origV.length = ctx.n₀ := hEmb.horig_len
  have horigW : ∀ v < ctx.n₀, origV.getD v 0 < 2 ^ w := fun v hv => by
    have := hEmb.horig_lt v hv
    have hg0 : G.n < 2 ^ w := by
      have : 0 < G.encode.length := by rw [graph_encode_length]; wr_omega
      wr_omega
    wr_omega
  -- Split 2 header cells `[h, h + 2)` + Stage 1 space `spQQ`
  obtain ⟨sp1, hsp1⟩ := exists_split_add' (A := sp) (B := 2) (by wr_omega)
  rw [show sp + r = 2 + (sp1 + r) by wr_omega]
  sep_apply Assn.free_add' h 2 (sp1 + r)
  obtain ⟨sp2, hsp2⟩ := exists_split_add' (A := sp1) (B := spQQ) (by wr_omega)
  rw [show sp1 + r = spQQ + (sp2 + r) by wr_omega]
  -- 1. Call `folioApexMarkerQuotQuery`
  sep_step from (⟨ctx, origV, t, alive, exposed, hasY, s, sp2 + r⟩ : FolioApexMarkerQQArg)
  clear hMqq
  sep_step; sep_step; sep_step -- nExp, qToGAddr, outAddr
  have hSat_A : (apexGridBagFormula ctx.p).Satisfies L A := by assumption
  have hWit_A : IsWitnessLists A vLists eLists := by assumption
  have hhp4_le : hp4 ≤ h + 2 + spQQ := by assumption
  have hc_le : ctx.c ≤ ctx.n₀ := ctx.c_le_n0
  have ht_exp : t ≤ ctx.expOrd.length := by rw [ctx.expOrd_len]; wr_omega
  have hwit_le : witAddr + (encLists vLists ++ encLists eLists).length ≤ hp4 := by assumption
  have hL_val : L.IsValid 2 1 := folioApexQuotLabelled_isValid hinv
  have hvL_len : vLists.length = N := hWit_A.1
  let B (b : ℕ) := vLists.getD b []
  have hVQB := folioApexValidQuotientBranches_of_bagQuery hEmb hinv ht hSat_A hWit_A
  obtain ⟨hAVal, _, hADisj, _⟩ :=
    (apexGridBagFormula_satisfies_iff hL_val (folioApexQuotLabelled_vLab_iff hinv) A).mp hSat_A
  have hstart_le : start B N ≤ nExp + 1 := start_witness_le hAVal.1 hADisj hWit_A
  have hstart_le_vL : start (fun b => vLists.getD b []) vLists.length ≤ ctx.n₀ + 1 := by
    rw [hvL_len]; change start B N ≤ ctx.n₀ + 1; wr_omega
  have hstart_le_B : start B (ctx.p * ctx.p + 1) ≤ ctx.n₀ + 1 := by
    change start B N ≤ ctx.n₀ + 1; wr_omega
  wr_set U_stop := (ctx.expOrd.drop t).map fun v => origV.getD v 0
  have hU_len : U_stop.length = ctx.c - t := by simp [U_stop, ctx.expOrd_len]
  have ⟨hbr_le, hout_le⟩ := folioApexExpandOutLen_le (G := G) (origV := folioApexQuotOrigV origV ctx.n₀ exposed)
    (U := U_stop) hVQB.hB_nodup hVQB.hB_disj hstart_le
  -- 2. Allocate `bOff, bVerts, uDst, brOf, ansOut`
  sep_step -- N
  have hN_eq : N_1 = N := by assumption
  subst hN_eq
  sep_step; sep_step; sep_step; sep_step -- bOff, bVerts, uDst, uLen
  have hbrOf_lt : uDst + uLen < 2 ^ w := by wr_omega
  sep_step -- brOf := uDst + uLen
  have hg0_lt : 0 < G.encode.length := by rw [graph_encode_length]; wr_omega
  sep_step -- nG := mem[gPtr]
  have hgn_get : G.encode[0]'hg0_lt = G.n := rfl
  rw [hgn_get] at hnG; subst hnG
  have hansOut_lt : uDst + uLen + G.n < 2 ^ w := by wr_omega
  sep_step -- ansOut := brOf + nG
  wr_set outLen := folioApexExpandOutLen G (folioApexQuotOrigV origV ctx.n₀ exposed) U_stop nExp ctx.p B
  have houtLen_bound : outLen ≤ 2 * ctx.n₀ + 4 * ctx.p * ctx.p + 6 := by
    have := ctx.c_le_n0; wr_omega
  obtain ⟨sp3, hsp3⟩ := exists_split_add' (A := sp2)
    (B := (N + 1) + (ctx.n₀ + 1) + (ctx.c - t) + G.n + outLen) (by have := ctx.c_le_n0; wr_omega)
  rw [show sp2 + r = (N + 1) + ((ctx.n₀ + 1) + ((ctx.c - t) + (G.n + (outLen + (sp3 + r))))) by wr_omega]
  sep_apply Assn.free_add' hp4 (N + 1) ((ctx.n₀ + 1) + ((ctx.c - t) + (G.n + (outLen + (sp3 + r)))))
  sep_apply Assn.free_add' (hp4 + N + 1) (ctx.n₀ + 1) ((ctx.c - t) + (G.n + (outLen + (sp3 + r))))
  sep_apply Assn.free_add' (hp4 + N + 1 + (ctx.n₀ + 1)) (ctx.c - t) (G.n + (outLen + (sp3 + r)))
  sep_apply Assn.free_add' (hp4 + N + 1 + (ctx.n₀ + 1) + (ctx.c - t)) G.n (outLen + (sp3 + r))
  have hbv_eq : Assn.free (hp4 + N + 1) (ctx.n₀ + 1) =
      Assn.free (hp4 + N + 1) (start (fun b => vLists.getD b []) vLists.length + (ctx.n₀ + 1 - start B N)) := by
    congr 1; rw [hvL_len]; change ctx.n₀ + 1 = start B N + (ctx.n₀ + 1 - start B N); wr_omega
  sep_apply hbv_eq
  -- 3. Call `folioApexUnpackWitness`
  sep_step from (vLists, encLists eLists, ctx.n₀ + 1 - start B N)
  clear hUnpW
  -- 4. Call `folioApexBuildSuffixU`
  have hexpL : ctx.expOrd.length = ctx.c := ctx.expOrd_len
  have hexpLe : ctx.expOrd.length ≤ ctx.n₀ := by rw [hexpL]; exact ctx.c_le_n0
  have hexpLt : ∀ v ∈ ctx.expOrd, v < ctx.n₀ := fun v hv => by
    have hv_disc : v ∈ ctx.disc := by
      unfold FolioApexCompCtx.expOrd mkExpOrd at hv; exact List.mem_reverse.mp hv
    have hv_mem : v ∈ (Finset.range ctx.H.n).filter fun u => u ∉ inXSet ctx.inX := by
      rw [← ctx.hCovers]; exact List.mem_toFinset.mpr hv_disc
    exact Finset.mem_range.mp (Finset.mem_filter.mp hv_mem).1
  have huDst_eq : Assn.free (hp4 + N + 1 + (ctx.n₀ + 1)) (ctx.c - t) =
      Assn.free (hp4 + N + 1 + (ctx.n₀ + 1)) (ctx.expOrd.length - t) := by rw [hexpL]
  sep_apply huDst_eq
  sep_step from (ctx.n₀, ctx.expOrd, origV, t)
  clear hSufU
  -- 5. Call `folioApexExpandApexModel`
  have hogLen : (folioApexQuotOrigV origV ctx.n₀ exposed).length = nExp + 1 := by simp [folioApexQuotOrigV, nExp]
  rw [hvL_len]
  sep_step from (G, Q, X, folioApexQuotOrigV origV ctx.n₀ exposed, U_stop, nExp, ctx.p, B, sp3 + r)
  clear hExp
  -- 6. Write `(ansOut, endPtr - ansOut)` at `(h, h + 1)`
  sep_apply Assn.free_add' h 1 1
  sep_step; sep_step
  rw [show sp3 + r = r + sp3 from Nat.add_comm sp3 r]
  sep_apply Assn.free_add' endPtr r sp3
  wr_set M := expandedApexModel G (folioApexQuotOrigV origV ctx.n₀ exposed) U_stop nExp ctx.p B
  wr_set ansOut0 := hp4 + N + 1 + (ctx.n₀ + 1) + (ctx.c - t) + G.n
  -- Fold `[h + 2, hp4)` and `[hp4, ansOut0)` BEFORE `sep_run`!
  have hfold_qq :
      (h + 2 ↦ nExp) * (h + 2 + 1 ↦ qToGAddr) * (h + 2 + 2 ↦ witAddr) *
      Assn.block (h + 2 + 3) (qToGAddr - (h + 2 + 3)) *
      Assn.list qToGAddr (folioApexQuotOrigV origV ctx.n₀ exposed) *
      Assn.block (qToGAddr + (nExp + 1)) (witAddr - (qToGAddr + (nExp + 1))) *
      Assn.list witAddr (encodeWitness vLists eLists) *
      Assn.block (witAddr + (encodeWitness vLists eLists).length)
        (hp4 - (witAddr + (encodeWitness vLists eLists).length)) ≤
      Assn.block (h + 2) (hp4 - (h + 2)) := by
    calc _ ≤ Assn.block (h + 2) 1 * Assn.block (h + 2 + 1) 1 * Assn.block (h + 2 + 2) 1 *
          Assn.block (h + 2 + 3) (qToGAddr - (h + 2 + 3)) *
          Assn.block qToGAddr (nExp + 1) *
          Assn.block (qToGAddr + (nExp + 1)) (witAddr - (qToGAddr + (nExp + 1))) *
          Assn.block witAddr (encodeWitness vLists eLists).length *
          Assn.block (witAddr + (encodeWitness vLists eLists).length)
            (hp4 - (witAddr + (encodeWitness vLists eLists).length)) := by
            repeat apply Assn.mul_le_mul_of_le
            · exact pt_le_block1' _ _
            · exact pt_le_block1' _ _
            · exact pt_le_block1' _ _
            · exact le_rfl
            · exact Assn.list_le_block hogLen
            · exact le_rfl
            · exact Assn.list_le_block rfl
            · exact le_rfl
      _ = Assn.block (h + 2) (qToGAddr - (h + 2)) *
          Assn.block qToGAddr (nExp + 1) *
          Assn.block (qToGAddr + (nExp + 1)) (witAddr - (qToGAddr + (nExp + 1))) *
          Assn.block witAddr (encodeWitness vLists eLists).length *
          Assn.block (witAddr + (encodeWitness vLists eLists).length)
            (hp4 - (witAddr + (encodeWitness vLists eLists).length)) := by
            rw [block_merge_eq' (a := h + 2) (n := 1) (m := 1) rfl,
                block_merge_eq' (a := h + 2) (n := 2) (m := 1) (by wr_omega),
                block_merge_eq' (a := h + 2) (n := 3) (m := qToGAddr - (h + 2 + 3)) (by wr_omega),
                show 3 + (qToGAddr - (h + 2 + 3)) = qToGAddr - (h + 2) by wr_omega]
      _ = Assn.block (h + 2) (witAddr - (h + 2)) *
          Assn.block witAddr (encodeWitness vLists eLists).length *
          Assn.block (witAddr + (encodeWitness vLists eLists).length)
            (hp4 - (witAddr + (encodeWitness vLists eLists).length)) := by
            rw [block_merge_eq' (a := h + 2) (b := qToGAddr) (n := qToGAddr - (h + 2)) (m := nExp + 1) (by wr_omega),
                show qToGAddr - (h + 2) + (nExp + 1) = qToGAddr + (nExp + 1) - (h + 2) by wr_omega,
                block_merge2' (by wr_omega) (by wr_omega)]
      _ = Assn.block (h + 2) (hp4 - (h + 2)) := by
            rw [block_merge_eq' (a := h + 2) (b := witAddr) (n := witAddr - (h + 2))
                  (m := (encodeWitness vLists eLists).length) (by wr_omega),
                show witAddr - (h + 2) + (encodeWitness vLists eLists).length =
                  witAddr + (encodeWitness vLists eLists).length - (h + 2) by wr_omega,
                block_merge2' (by wr_omega) (by wr_omega)]
  have hfold_s5b :
      Assn.adj hp4 (hp4 + N + 1) N B *
      Assn.free (hp4 + N + 1 + start (fun b => vLists.getD b []) N) (ctx.n₀ + 1 - start B N) *
      Assn.list (hp4 + N + 1 + (ctx.n₀ + 1)) U_stop *
      Assn.block (hp4 + N + 1 + (ctx.n₀ + 1) + (ctx.c - t)) G.n ≤
      Assn.block hp4 (ansOut0 - hp4) := by
    have hadjB : Assn.adj hp4 (hp4 + N + 1) N B ≤ Assn.block hp4 (N + 1 + start B N) := by
      rw [← adj_eq hp4 (hp4 + N + 1) N B]
      calc _ ≤ Assn.block hp4 (N + 1) * Assn.block (hp4 + N + 1) (start B N) :=
            Assn.mul_le_mul_of_le (Assn.list_le_block (length_offsets N B)) (Assn.list_le_block (length_targets N B))
        _ = Assn.block hp4 (N + 1 + start B N) := block_merge_eq' (by wr_omega)
    calc _ ≤ Assn.block hp4 (N + 1 + start B N) *
          Assn.block (hp4 + N + 1 + start B N) (ctx.n₀ + 1 - start B N) *
          Assn.block (hp4 + N + 1 + (ctx.n₀ + 1)) (ctx.c - t) *
          Assn.block (hp4 + N + 1 + (ctx.n₀ + 1) + (ctx.c - t)) G.n := by
            repeat apply Assn.mul_le_mul_of_le
            · exact hadjB
            · exact free_le_block' _ _
            · exact Assn.list_le_block hU_len
            · exact le_rfl
      _ = Assn.block hp4 (ansOut0 - hp4) := by
            rw [block_merge_eq' (a := hp4) (n := N + 1 + start B N) (m := ctx.n₀ + 1 - start B N) (by wr_omega),
                block_merge_eq' (a := hp4) (n := N + 1 + start B N + (ctx.n₀ + 1 - start B N))
                  (m := ctx.c - t) (by wr_omega),
                block_merge_eq' (a := hp4) (n := N + 1 + start B N + (ctx.n₀ + 1 - start B N) + (ctx.c - t))
                  (m := G.n) (by wr_omega)]
            congr 1; dsimp [ansOut0]; wr_omega
  have h5_a : h + 2 ≤ hp4 := by wr_omega
  have h5_b : hp4 ≤ ansOut0 := by dsimp [ansOut0]; wr_omega
  sep_apply hfold_qq
  sep_apply hfold_s5b
  sep_apply block_join_sub' (a := h + 2) (b := hp4) (c := ansOut0) h5_a h5_b
  have hans_eq : ansOut = ansOut0 := by dsimp [ansOut0]; wr_omega
  have hdiff_eq : endPtr - ansOut = M.encode.length + 1 := by wr_omega
  have hpt_h0 : Assn.list h ((List.replicate 1 0).set 0 ansOut0) = (h ↦ ansOut0) := by simp [Assn.list]
  have hpt_h1 : Assn.list (h + 1) ((List.replicate 1 0).set 0 (M.encode.length + 1)) =
      (h + 1 ↦ (1 :: M.encode).length) := by simp [Assn.list]
  have hM_outLen : 1 + M.encode.length = outLen := rfl
  have hend_le : endPtr ≤ h + folioApexMarkerExitSpace C_wt C_bq G.n ctx.n₀ ctx.m₀ ctx.p ctx.kDyn := by
    change endPtr ≤ h + sp; dsimp [ansOut0] at hans_eq; wr_omega
  rw [hdiff_eq, hans_eq, hpt_h0, hpt_h1]
  sep_run
  have hstart_n0 : start B (ctx.p * ctx.p + 1) ≤ ctx.n₀ + 1 := by
    change start B N ≤ ctx.n₀ + 1; wr_omega
  have hU_n0 : U_stop.length ≤ ctx.n₀ := by have := ctx.c_le_n0; wr_omega
  have hc_exp := folioApexExpandCost_le_marker G (folioApexQuotOrigV origV ctx.n₀ exposed) U_stop nExp ctx.n₀ ctx.p B
    (by wr_omega) hstart_n0 hU_n0 hbr_le
  have hcost_tot := folioApexMarkerExit_cost_le C_wt C_bq G.n G.m ctx.n₀ ctx.m₀ ctx.p ctx.kDyn
    (start B (ctx.p * ctx.p + 1)) (ctx.c - t)
    (folioApexExpandCost G (folioApexQuotOrigV origV ctx.n₀ exposed) U_stop nExp ctx.p B)
    hstart_n0 (by have := ctx.c_le_n0; wr_omega) hc_exp
  have hcost_z : ((folioApexMarkerQuotQueryCost C_wt C_bq ctx.n₀ ctx.m₀ ctx.p ctx.kDyn +
      (75 * (ctx.p * ctx.p + 1) + 65 * start B (ctx.p * ctx.p + 1) + 60) +
      (55 * (ctx.c - t) + 35) +
      folioApexExpandCost G (folioApexQuotOrigV origV ctx.n₀ exposed) U_stop nExp ctx.p B + 150 : ℕ) : ℤ) ≤
      (folioApexMarkerExitCost C_wt C_bq G.n G.m ctx.n₀ ctx.m₀ ctx.p ctx.kDyn : ℤ) :=
    Int.ofNat_le.mpr hcost_tot
  have hst_eq : start (fun b => vLists.getD b []) (ctx.p * ctx.p + 1) =
      start B (ctx.p * ctx.p + 1) := rfl
  rw [hexpL, hst_eq]
  dsimp only [N]
  push_cast at hcost_z ⊢
  wr_linarith only [hcost_z]

set_option maxHeartbeats 1200000 in
theorem folioApexCompFinish_meets {w : ℕ} {C_wt : ℕ → ℕ}
    {prog : Program} {f pExtC pWt pMapTd : ℕ}
    (hp : prog.procs[f]? = some (folioApexCompFinish pExtC pWt pMapTd))
    (hExtC : ∀ (ctx : FolioApexCompCtx) (alive exposed hasY origV : List ℕ) (s : ColoredGraph (ctx.a + 1)),
      Meets w prog pExtC (folioApexExtractCompResSpec w ctx alive exposed hasY origV s))
    (hWt : Meets w prog pWt (widthTestSpec w C_wt))
    (hMapTd : Meets w prog pMapTd (folioApexMapTdBagsSpec w)) :
    Meets w prog f (folioApexCompFinishSpec w C_wt) := by
  sep_enter ⟨G, X, ctx, origV, alive, exposed, hasY, s, uRem, r⟩ with
    h10 hEmb hinv hkDynW hGnW hoSF hnbSF halF hinXF horigVF huDstF hhF
  wr_set F := folioApexCompResGraph ctx alive
  wr_set U_i := folioApexCompU origV ctx alive
  wr_set wtCap := C_wt ctx.kDyn * (ctx.n₀ + ctx.m₀ + 1)
  wr_set sp := folioApexCompFinishSpace C_wt ctx.n₀ ctx.m₀ ctx.kDyn
  have hsp_def : sp = 3 + folioApexExtractCompSpace ctx.n₀ ctx.m₀ + 2 * wtCap := rfl
  have hFs : F.IsSimple := folioApexCompResGraph_isSimple
  have hFn_le : F.n ≤ ctx.n₀ := (cVerts_length_le_c hinv).trans ctx.c_le_n0
  have hFm_le : F.m ≤ ctx.m₀ := folioApexCompResGraph_m_le
  have hF_enc : F.encode.length = 2 + 2 * F.m := graph_encode_length F
  have hF_sz : F.size + 1 ≤ ctx.n₀ + ctx.m₀ + 1 := by unfold Graph.size; wr_omega
  have hwt_le : C_wt ctx.kDyn * (F.size + 1) ≤ wtCap := Nat.mul_le_mul_left _ hF_sz
  have horigLen : origV.length = ctx.n₀ := hEmb.horig_len
  have hhhF : h + 3 + (4 + 2 * ctx.n₀ + 2 * ctx.m₀) + 2 * wtCap + r < 2 ^ w := by
    dsimp [sp, folioApexCompFinishSpace, folioApexExtractCompSpace] at hhF; wr_omega
  have horigW : ∀ v < ctx.n₀, origV.getD v 0 < 2 ^ w := fun v hv =>
    lt_trans (hEmb.horig_lt v hv) hGnW
  -- Reserve 3 header cells
  obtain ⟨sp1, hsp1⟩ := exists_split_add' (A := sp) (B := 3) (by wr_omega)
  rw [show sp + r = 3 + (sp1 + r) by wr_omega]
  sep_apply Assn.free_add' h 3 (sp1 + r)
  -- 1. Call `folioApexExtractCompRes`
  obtain ⟨sp2, hsp2⟩ := exists_split_add' (A := sp1) (B := folioApexExtractCompSpace ctx.n₀ ctx.m₀) (by wr_omega)
  rw [show sp1 + r = folioApexExtractCompSpace ctx.n₀ ctx.m₀ + (sp2 + r) by wr_omega]
  have hExtC' := hExtC ctx alive exposed hasY origV s
  sep_step from (uRem, sp2 + r)
  clear hExtC hExtC'
  wr_set hp1_0 := h + 3 + folioApexExtractCompSpace ctx.n₀ ctx.m₀
  have hhp1_eq : hp1 = hp1_0 := by assumption
  rw [hhp1_eq]
  sep_step; sep_step; sep_step; sep_step -- nC, mC, fAddr, fEncLen
  have hnC_eq : nC = F.n := by assumption
  have hmC_eq : mC = F.m := by assumption
  subst hnC_eq hmC_eq
  have hfEncL : fEncLen = F.encode.length := by rw [hfEncLen, hF_enc]; wr_omega
  rw [hfEncL]
  -- 2. Call `WidthTest` on `F`
  wr_set wtUsed := C_wt ctx.kDyn * (F.size + 1)
  obtain ⟨sp3, hsp3⟩ := exists_split_add' (A := sp2) (B := wtUsed) (by wr_omega)
  rw [show sp2 + r = wtUsed + (sp3 + r) by wr_omega]
  sep_step from (ctx.kDyn, F, sp3 + r)
  clear hWt
  have hres_wt : WidthTestResult F ctx.kDyn res := by assumption
  have hres_some : ∃ D_loc : TreeDecomp, res = some D_loc := by
    cases res with
    | none =>
      exfalso
      obtain ⟨D0, hD0, hD0w⟩ := folioApexCompResGraph_tw hinv
      obtain ⟨j, hj⟩ := hres_wt D0 hD0
      have := hD0w j; wr_omega
    | some D_loc => exact ⟨D_loc, rfl⟩
  obtain ⟨D_loc, rfl⟩ := hres_some
  dsimp only [WidthTestResult, widthTestWords] at *
  obtain ⟨hD_td, hD_w⟩ := hres_wt
  sep_step -- tdPtr := mem[hp1]
  have hD_enc_le : D_loc.encode.length ≤ wtCap := by wr_omega
  have hbagLt : ∀ b ∈ D_loc.bags, ∀ j ∈ b, j < U_i.length := fun b hb j hj => by
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hb
    have hj_mem : j ∈ D_loc.bag idx := by
      unfold TreeDecomp.bag; rw [List.getD_eq_getElem _ _ hidx]; exact List.mem_toFinset.mpr hj
    have hj_lt : j < F.n := hD_td.2.2.2.2.1 ⟨idx, hidx⟩ j hj_mem
    have : U_i.length = F.n := by assumption
    wr_omega
  -- 3. Call `folioApexMapTdBags` directly at `hp2`!
  have huDst_U : uDst + U_i.length < 2 ^ w := by dsimp [U_i]; wr_omega
  obtain ⟨sp4, hsp4⟩ := exists_split_add' (A := sp3) (B := D_loc.encode.length) (by wr_omega)
  rw [show sp3 + r = D_loc.encode.length + (sp4 + r) by wr_omega]
  sep_step from (D_loc, U_i, sp4 + r)
  clear hMapTd
  have htdL_eq : tdLen = D_loc.encode.length := by assumption
  subst htdL_eq
  -- Write `(nC, hp2, tdLen)` at `(h, h + 1, h + 2)`
  have hhdr3 : Assn.free h 3 = (h ↦ 0) * (h + 1 ↦ 0) * (h + 2 ↦ 0) := by
    simp [Assn.free, Assn.list, mul_assoc]
  sep_apply hhdr3
  sep_step; sep_step; sep_step
  rw [show sp4 + r = r + sp4 from Nat.add_comm sp4 r]
  sep_apply Assn.free_add' (hp2 + D_loc.encode.length) r sp4
  -- Fold `[h + 3, hp2)` BEFORE `sep_run` so `sep_run` sees only 1-to-1 matching atoms!
  have hfold_c1 :
      (h + 3 ↦ F.n) * (h + 3 + 1 ↦ F.m) * Assn.block (h + 3 + 2) (2 * ctx.n₀) *
      Assn.list (h + 3 + 2 + 2 * ctx.n₀) F.encode *
      Assn.block (h + 3 + 2 + 2 * ctx.n₀ + F.encode.length) (2 + 2 * ctx.m₀ - F.encode.length) ≤
      Assn.block (h + 3) (hp1_0 - (h + 3)) := by
    calc _ ≤ Assn.block (h + 3) 1 * Assn.block (h + 3 + 1) 1 * Assn.block (h + 3 + 2) (2 * ctx.n₀) *
          Assn.block (h + 3 + 2 + 2 * ctx.n₀) F.encode.length *
          Assn.block (h + 3 + 2 + 2 * ctx.n₀ + F.encode.length) (2 + 2 * ctx.m₀ - F.encode.length) := by
            repeat apply Assn.mul_le_mul_of_le
            · exact pt_le_block1' _ _
            · exact pt_le_block1' _ _
            · exact le_rfl
            · exact Assn.list_le_block rfl
            · exact le_rfl
      _ = Assn.block (h + 3) (2 + 2 * ctx.n₀ + F.encode.length) *
          Assn.block (h + 3 + 2 + 2 * ctx.n₀ + F.encode.length) (2 + 2 * ctx.m₀ - F.encode.length) := by
            rw [block_merge_eq' (a := h + 3) (n := 1) (m := 1) rfl,
                block_merge_eq' (a := h + 3) (n := 2) (m := 2 * ctx.n₀) (by wr_omega),
                block_merge_eq' (a := h + 3) (n := 2 + 2 * ctx.n₀) (m := F.encode.length) (by wr_omega)]
      _ = Assn.block (h + 3) (hp1_0 - (h + 3)) := by
            rw [block_merge_eq' (a := h + 3) (n := 2 + 2 * ctx.n₀ + F.encode.length)
                (m := 2 + 2 * ctx.m₀ - F.encode.length) (by wr_omega)]
            congr 1; dsimp [hp1_0, folioApexExtractCompSpace]; wr_omega
  have hfold_c2 :
      (hp1_0 ↦ p) * (hp1_0 + 1 ↦ D_loc.encode.length) * Assn.block (hp1_0 + 2) (p - (hp1_0 + 2)) *
      Assn.list p D_loc.encode * Assn.block (p + D_loc.encode.length) (hp2 - (p + D_loc.encode.length)) ≤
      Assn.block hp1_0 (hp2 - hp1_0) := by
    calc _ ≤ Assn.block hp1_0 1 * Assn.block (hp1_0 + 1) 1 * Assn.block (hp1_0 + 2) (p - (hp1_0 + 2)) *
          Assn.block p D_loc.encode.length * Assn.block (p + D_loc.encode.length) (hp2 - (p + D_loc.encode.length)) := by
            repeat apply Assn.mul_le_mul_of_le
            · exact pt_le_block1' _ _
            · exact pt_le_block1' _ _
            · exact le_rfl
            · exact Assn.list_le_block rfl
            · exact le_rfl
      _ = Assn.block hp1_0 (p - hp1_0) * Assn.block p D_loc.encode.length *
          Assn.block (p + D_loc.encode.length) (hp2 - (p + D_loc.encode.length)) := by
            rw [block_merge_eq' (a := hp1_0) (n := 1) (m := 1) rfl,
                block_merge_eq' (a := hp1_0) (b := hp1_0 + 2) (n := 1 + 1) (m := p - (hp1_0 + 2)) rfl,
                show 1 + 1 + (p - (hp1_0 + 2)) = p - hp1_0 by wr_omega]
      _ = Assn.block hp1_0 (p + D_loc.encode.length - hp1_0) *
          Assn.block (p + D_loc.encode.length) (hp2 - (p + D_loc.encode.length)) := by
            rw [block_merge_eq' (a := hp1_0) (b := p) (n := p - hp1_0) (m := D_loc.encode.length) (by wr_omega),
                show p - hp1_0 + D_loc.encode.length = p + D_loc.encode.length - hp1_0 by wr_omega]
      _ = Assn.block hp1_0 (hp2 - hp1_0) := block_merge2' (by wr_omega) (by wr_omega)
  have hc_12a : h + 3 ≤ hp1_0 := by dsimp [hp1_0]; wr_omega
  have hc_12b : hp1_0 ≤ hp2 := by wr_omega
  sep_apply hfold_c1
  sep_apply hfold_c2
  sep_apply block_join_sub' (a := h + 3) (b := hp1_0) (c := hp2) hc_12a hc_12b
  obtain ⟨hU_nd, hU_lt, hU_notX, hD_ind, hD_w3, hD_len, hD_te⟩ := folioApexMapTd_valid hEmb hinv hD_td hD_w
  have hfol : folioOn G (X.toFinset ∪ U_i.toFinset) X.toFinset ctx.d =
      folioOn G (X.toFinset ∪ (ctx.disc.map fun v => origV.getD v 0).toFinset) X.toFinset ctx.d :=
    folioApexCompU_folio_eq hEmb hinv
  wr_set D_i := folioApexMapTd U_i D_loc
  have hDi_len : D_i.encode.length = D_loc.encode.length := hD_len
  have hU_nd' : U_i.Nodup := hU_nd
  have hD_ind' : D_i.IsInducedTreeDecomp G U_i.toFinset := hD_ind
  have hD_w3' : D_i.WidthAtMost (3 * ctx.kDyn + 2) := hD_w3
  have hD_te' : ∀ e ∈ D_i.treeEdges, e.1 < D_i.k ∧ e.2 < D_i.k := hD_te
  rw [show U_i.length = F.n by assumption, show D_loc.encode.length = D_i.encode.length from hDi_len.symm]
  have hret_w : hp2 + D_i.encode.length < 2 ^ w := by rw [hDi_len]; wr_omega
  sep_run
  unfold folioApexCompFinishCost; dsimp only [D_i, U_i, wtCap] at *; wr_omega

/-! ### Linkable deterministic exit module `folioApexExitMod` -/

/-- Deterministic linkable module exporting `"folioApexMarkerExit"` and `"folioApexCompFinish"`,
parameterized by the `WidthTest`, `BagQuery`, and `folioApexExpandApexModel` procedure names. -/
public def folioApexExitMod (wtName bqName expName : String) : Module String :=
  ⟨[("folioApexExtractQuotVert", fun _ => folioApexExtractQuotVert),
    ("folioApexExtractQuotient", fun idx => folioApexExtractQuotient (idx "folioApexExtractQuotVert")),
    ("folioApexUnpackTd", fun _ => folioApexUnpackTd),
    ("folioApexUnpackWitness", fun _ => folioApexUnpackWitness),
    ("folioApexBuildSuffixU", fun _ => folioApexBuildSuffixU),
    ("folioApexMarkerQuotQuery", fun idx =>
      folioApexMarkerQuotQuery (idx "folioApexExtractQuotient") (idx wtName) (idx "folioApexUnpackTd") (idx bqName)),
    ("folioApexMarkerExit", fun idx =>
      folioApexMarkerExit (idx "folioApexMarkerQuotQuery") (idx "folioApexUnpackWitness") (idx "folioApexBuildSuffixU") (idx expName)),
    ("folioApexExtractCompVert", fun _ => folioApexExtractCompVert),
    ("folioApexExtractCompRes", fun idx => folioApexExtractCompRes (idx "folioApexExtractCompVert")),
    ("folioApexMapTdBags", fun _ => folioApexMapTdBags),
    ("folioApexCompFinish", fun idx =>
      folioApexCompFinish (idx "folioApexExtractCompRes") (idx wtName) (idx "folioApexMapTdBags"))]⟩

public theorem folioApexExitMod_noRand (wtName bqName expName : String) :
    (folioApexExitMod wtName bqName expName).NoRand := by
  unfold folioApexExitMod; wram_no_rand

public theorem folioApexExitMod_meets {w : ℕ} {C_wt : ℕ → ℕ} {C_bq : ℕ × List ℕ → ℕ}
    {prog : Program} {idx : String → ℕ} {wtName bqName expName : String}
    (h : (folioApexExitMod wtName bqName expName).Placed prog idx)
    (hWt : Meets w prog (idx wtName) (widthTestSpec w C_wt))
    (hBq : ∀ p, Meets w prog (idx bqName) (bagQueryRuntimeSpec w C_bq (apexGridBagFormula p)))
    (hExp : Meets w prog (idx expName) (folioApexExpandApexModelSpec w)) :
    Meets w prog (idx "folioApexMarkerExit") (folioApexMarkerExitSpec w C_wt C_bq) ∧
    Meets w prog (idx "folioApexCompFinish") (folioApexCompFinishSpec w C_wt) := by
  have hEQV := folioApexExtractQuotVert_meets (w := w)
    (h "folioApexExtractQuotVert" (fun _ => folioApexExtractQuotVert) (by first | mem_step | simp [folioApexExitMod]))
  have hEQ : ∀ (ctx : FolioApexCompCtx) (t : ℕ) (alive exposed hasY origV : List ℕ) (s : ColoredGraph (ctx.a + 1)),
      Meets w prog (idx "folioApexExtractQuotient") (folioApexExtractQuotientSpec w ctx t alive exposed hasY origV s) :=
    fun ctx t alive exposed hasY origV s =>
      folioApexExtractQuotient_meets (w := w)
        (h "folioApexExtractQuotient" (fun i => folioApexExtractQuotient (i "folioApexExtractQuotVert")) (by first | mem_step | simp [folioApexExitMod])) hEQV
  have hUT := folioApexUnpackTd_meets (w := w)
    (h "folioApexUnpackTd" (fun _ => folioApexUnpackTd) (by first | mem_step | simp [folioApexExitMod]))
  have hUW := folioApexUnpackWitness_meets (w := w)
    (h "folioApexUnpackWitness" (fun _ => folioApexUnpackWitness) (by first | mem_step | simp [folioApexExitMod]))
  have hSU := folioApexBuildSuffixU_meets (w := w)
    (h "folioApexBuildSuffixU" (fun _ => folioApexBuildSuffixU) (by first | mem_step | simp [folioApexExitMod]))
  have hMQQ := folioApexMarkerQuotQuery_meets (w := w)
    (h "folioApexMarkerQuotQuery" (fun i => folioApexMarkerQuotQuery (i "folioApexExtractQuotient") (i wtName) (i "folioApexUnpackTd")
      (i bqName)) (by first | mem_step | simp [folioApexExitMod]))
    hEQ hWt hUT hBq
  have hME := folioApexMarkerExit_meets (w := w)
    (h "folioApexMarkerExit" (fun i => folioApexMarkerExit (i "folioApexMarkerQuotQuery")
      (i "folioApexUnpackWitness") (i "folioApexBuildSuffixU") (i expName)) (by first | mem_step | simp [folioApexExitMod]))
    hMQQ hUW hSU hExp
  have hECV := folioApexExtractCompVert_meets (w := w)
    (h "folioApexExtractCompVert" (fun _ => folioApexExtractCompVert) (by first | mem_step | simp [folioApexExitMod]))
  have hEC : ∀ (ctx : FolioApexCompCtx) (alive exposed hasY origV : List ℕ) (s : ColoredGraph (ctx.a + 1)),
      Meets w prog (idx "folioApexExtractCompRes") (folioApexExtractCompResSpec w ctx alive exposed hasY origV s) :=
    fun ctx alive exposed hasY origV s =>
      folioApexExtractCompRes_meets (w := w)
        (h "folioApexExtractCompRes" (fun i => folioApexExtractCompRes (i "folioApexExtractCompVert")) (by first | mem_step | simp [folioApexExitMod])) hECV
  have hMT := folioApexMapTdBags_meets (w := w)
    (h "folioApexMapTdBags" (fun _ => folioApexMapTdBags) (by first | mem_step | simp [folioApexExitMod]))
  have hCF := folioApexCompFinish_meets (w := w)
    (h "folioApexCompFinish" (fun i => folioApexCompFinish (i "folioApexExtractCompRes") (i wtName) (i "folioApexMapTdBags"))
      (by first | mem_step | simp [folioApexExitMod]))
    hEC hWt hMT
  exact ⟨hME, hCF⟩

end FolioApexExit

end

end MinorDecomp
