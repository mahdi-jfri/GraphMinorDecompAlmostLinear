module

public import MinorDecomp.Wall.L131CylMasksProcs
public import MinorDecomp.Wall.Lemma131PrepDriver
public import MinorDecomp.Wall.Lemma131PeelHelpers
public import MinorDecomp.Nest.ScanAlgo
import MinorDecomp.Wram.FastArithHook

/-!
# Specification and Program of the Cycle-Mask Driver of Lemma 13.1 (`l131CylMasks`)

Defines the input structure `L131CylMasksInput`, the trace abbreviation `l131RingTraceList`, the
space and time budgets `l131CylMasksSpace` and `l131CylMasksCost`, the Word-RAM procedure
`l131CylMasks`, and its separation-logic specification `l131CylMasksSpec`, formalizing the
cycle-mask stage of the cylinder-words program of **Lemma 13.1** (`lem:wall-state`, Section 13) of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of
November 27, 2026).

Given the 12-word descriptor `[pT0, pT1, pT2, pLab, pLabC, F', pPO, pPD, pFace, pBase, pEC, pIsN]`
at `pTab` and the corresponding tables produced by `l131CylTables`, together with
`encodeCycles (List.ofFn C)` at `pC`, `l131CylMasks`:

1. Computes cycle start offsets via `l131RingStarts` into `buf[0 .. σ)` and builds the 6-word
   `TracedMapDesc` `[pIsN, pEC, pPO, pFace, pBase, pLab]` at `buf + σ`.
2. For each cycle `i < σ`:
   - traces the grounded cycle `C i` in `l131PinMap R` via `traceGndFromDesc`,
   - marks its flags on `l131PinMap R` via `markCycleFlags`,
   - floods the centre-flag side of `l131PinMap R` via `traceSideScan`,
   - extracts the `m`-word `0/1` inner-edge mask row `l131MaskRow R m (side i)` at `pOut + i * m`
     via `l131MaskRowP`,
   - zeroes its per-cycle scratch so the next cycle receives `Assn.free` scratch.
3. Zeroes the `σ + 6`-word header in `buf` so the entire scratch buffer `buf` is returned as
   `Assn.free`.

Time: `1000 * (σ + 1) * (F' + m + |encodeCycles (List.ofFn C)| + 1)`.
Memory: `l131CylMasksSpace σ encLen F' = σ + 6 + 2 * encLen + 3 * F'` free words at `buf`, returned
free on exit.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- Input bundle for `l131CylMasks`, matching the tables produced by `l131CylTablesSpec`. -/
structure L131CylMasksInput where
  /-- The society. -/
  S : Society
  /-- The cylindrical rendition of `S`. -/
  R : Rendition
  /-- `R` is a rendition of `S`. -/
  hR : R.IsRendition S
  /-- `R` is cylindrical. -/
  hCyl : R.IsCylindrical
  /-- Number of concentric grounded cycles. -/
  σ : ℕ
  /-- The `σ` grounded cycles avoiding `R.center`. -/
  C : Fin σ → Cycle
  /-- Every cycle `C i` is grounded in `R`. -/
  hG : ∀ i : Fin σ, Rendition.IsGrounded S R (C i)
  /-- Every cycle `C i` avoids the centre cell `R.center`. -/
  hAv : ∀ i : Fin σ, Rendition.AvoidsCenter R (C i)
  /-- Pointer to the 12-word descriptor `[pT0, pT1, pT2, pLab, pLabC, F', pPO, pPD, pFace, pBase, pEC, pIsN]`. -/
  pTab : ℕ
  /-- Pointers stored in the 12-word descriptor at `pTab`. -/
  (pT0 pT1 pT2 pLab pLabC pPO pPD pFace pBase pEC pIsN : ℕ)
  /-- Pointer to `encodeCycles (List.ofFn C)`. -/
  pC : ℕ
  /-- Pointer to the `σ * m`-word output buffer for the concatenated mask rows. -/
  pOut : ℕ
  /-- Pointer to the scratch buffer of size `l131CylMasksSpace σ encLen F' + rem`. -/
  buf : ℕ
  /-- Extra trailing free words after the scratch buffer. -/
  rem : ℕ

/-- Concrete traced flag list (as `ℕ`s) returned by `traceGndFromDesc` for a cycle `C` on
`l131PinMap R`. -/
def l131RingTraceList (S : Society) (R : Rendition) (C : Cycle) : List ℕ :=
  let M' := l131PinMap R
  let isNode := l131IsNodeTable R.map S.graph.n
  let eToC := edgeToCellPrefix R.cells S.graph.m R.cells.length
  let ps := nodePositionsNat isNode C.verts C.verts.length
  traceGroundedList M' R.cells (l131PinBase R) eToC C.verts C.edges ps

/-- Scratch-buffer word budget for `l131CylMasks`:
- `σ` words for cycle start offsets (`buf[0 .. σ)`),
- `6` words for the `TracedMapDesc` header (`buf + σ`),
- `2 * encLen` words for `pPos` and `pTrOut` (`traceGndFromDesc` scratch, each sized to `encLen`),
- `3 * F'` words for `pOnC` (`F'`) and `pScan` (`2 * F'`, `traceSideScan` scratch). -/
def l131CylMasksSpace (σ encLen F' : ℕ) : ℕ :=
  σ + 6 + 2 * encLen + 3 * F'

/-- Time budget for `l131CylMasks`: `1000 * (σ + 1) * (F' + m + encLen + 1)`. -/
def l131CylMasksCost (σ F' m encLen : ℕ) : ℕ :=
  1000 * (σ + 1) * (F' + m + encLen + 1)

/-- Cycle-mask driver of Lemma 13.1: writes the `σ` inner-edge mask rows `l131MaskRow R m (side i)`
at `pOut + i * m`, reusing and zeroing scratch at `buf`. -/
wram_def l131CylMasks (ringStartsP traceP markP scanP rowP : ℕ)
    (pTab, pC, σ, m, center, pOut, buf) {
  pT0 := mem[pTab + 0]
  pT1 := mem[pTab + 1]
  pT2 := mem[pTab + 2]
  pLab := mem[pTab + 3]
  fN := mem[pTab + 5]
  pPO := mem[pTab + 6]
  pFace := mem[pTab + 8]
  pBase := mem[pTab + 9]
  pEC := mem[pTab + 10]
  pIsN := mem[pTab + 11]
  s := mem[pFace + center]
  encLen := ringStartsP(pC, σ, buf)
  pTD := buf + σ
  mem[pTD + 0] := pIsN
  mem[pTD + 1] := pEC
  mem[pTD + 2] := pPO
  mem[pTD + 3] := pFace
  mem[pTD + 4] := pBase
  mem[pTD + 5] := pLab
  pPos := pTD + 6
  pTrOut := pPos + encLen
  pOnC := pTrOut + encLen
  pScan := pOnC + fN
  nZero := 3 * fN
  nHdr := σ + 6
  for i in 0 .. σ {
    st := mem[buf + i]
    len := mem[pC + st]
    pCV := pC + st + 1
    pCE := pCV + len + 1
    trLen := traceP(pCV, pCE, len, pTD, pPos, pTrOut)
    tmp := markP(pT0, pT2, pTrOut, trLen, pOnC)
    tmp := scanP(pT0, pT1, pT2, pOnC, fN, s, pScan)
    rowOut := pOut + i * m
    tmp := rowP(pTab, pScan, m, center, rowOut)
    for j in 0 .. trLen {
      mem[pPos + j] := 0
      mem[pTrOut + j] := 0
    }
    for j in 0 .. nZero {
      mem[pOnC + j] := 0
    }
  }
  for j in 0 .. nHdr {
    mem[buf + j] := 0
  }
  return 0
}

/-- Specification of `l131CylMasks`.

* **Arguments:** `[pTab, pC, σ, S.graph.m, R.center, pOut, buf]`.
* **Precondition:** the 12-word descriptor at `pTab` and the 9 read tables produced by
  `l131CylTablesSpec` (with `l131IsNodeTable R.map S.graph.n` at `pIsN`),
  `encodeCycles (List.ofFn C)` at `pC`, `σ * m` free words at `pOut`,
  `l131CylMasksSpace σ encLen F' + rem` free words at `buf`, all `< 2 ^ w` address bounds, and
  `l131CylMasksCost σ F' m encLen` time credits.
* **Postcondition:** returns `0`, preserves all read tables and `encodeCycles`, returns `buf` free,
  and produces face-side arrays `side : Fin σ → List ℕ` (each witnessing `IsFaceSideArray` from
  the centre flag `R.cells[R.center].face` relative to the traced cycle `Γ` of cycle `i`) whose
  flattened inner-edge mask rows `l131MaskRow R m (side i)` are written at `pOut`. -/
def l131CylMasksSpec (w : ℕ) : Spec L131CylMasksInput where
  pre := fun x args =>
    let M' := l131PinMap x.R
    let nC := x.R.cells.length
    let fP := fun k => (x.R.cells.getD k emptyCell).ports
    let Cs := List.ofFn x.C
    let encLen := (encodeCycles Cs).length
    ⌜args = [x.pTab, x.pC, x.σ, x.S.graph.m, x.R.center, x.pOut, x.buf] ∧
      x.pTab + 12 < 2 ^ w ∧
      x.pT0 + M'.F < 2 ^ w ∧ x.pT1 + M'.F < 2 ^ w ∧ x.pT2 + M'.F < 2 ^ w ∧
      x.pLab + M'.F < 2 ^ w ∧
      x.pPO + nC + 1 < 2 ^ w ∧ x.pFace + nC < 2 ^ w ∧ x.pBase + nC < 2 ^ w ∧
      x.pEC + x.S.graph.m < 2 ^ w ∧ x.pIsN + x.S.graph.n < 2 ^ w ∧
      x.pC + encLen < 2 ^ w ∧ x.pOut + x.σ * x.S.graph.m < 2 ^ w ∧
      x.buf + l131CylMasksSpace x.σ encLen M'.F + x.rem < 2 ^ w⌝ *
    Assn.list x.pTab [x.pT0, x.pT1, x.pT2, x.pLab, x.pLabC, M'.F,
      x.pPO, x.pPD, x.pFace, x.pBase, x.pEC, x.pIsN] *
    Assn.list x.pT0 (mapT0Table M'.toMap) *
    Assn.list x.pT1 (mapT1Table M'.toMap) *
    Assn.list x.pT2 (mapT2Table M'.toMap) *
    Assn.list x.pLab (nodeMapLabTable M') *
    Assn.list x.pPO (offsets nC fP) *
    Assn.list x.pFace (x.R.cells.map Cell.face) *
    Assn.list x.pBase ((List.range nC).map (l131PinBase x.R)) *
    Assn.list x.pEC (edgeToCellPrefix x.R.cells x.S.graph.m nC) *
    Assn.list x.pIsN (l131IsNodeTable x.R.map x.S.graph.n) *
    Assn.list x.pC (encodeCycles Cs) *
    Assn.free x.pOut (x.σ * x.S.graph.m) *
    Assn.free x.buf (l131CylMasksSpace x.σ encLen M'.F + x.rem) *
    $ (l131CylMasksCost x.σ M'.F x.S.graph.m encLen : ℤ)
  post := fun x args ret =>
    let M' := l131PinMap x.R
    let nC := x.R.cells.length
    let fP := fun k => (x.R.cells.getD k emptyCell).ports
    let Cs := List.ofFn x.C
    let encLen := (encodeCycles Cs).length
    let t0 := mapT0Table M'.toMap
    let t1 := mapT1Table M'.toMap
    let t2 := mapT2Table M'.toMap
    let s := (x.R.cells[x.R.center]'x.hCyl.1).face
    ⨆ (side : Fin x.σ → List ℕ),
      ⌜args = [x.pTab, x.pC, x.σ, x.S.graph.m, x.R.center, x.pOut, x.buf] ∧ ret = 0 ∧
        ∀ i : Fin x.σ, ∃ Γ : List (Fin M'.F),
          Γ.map Fin.val = l131RingTraceList x.S x.R (x.C i) ∧
          IsFaceSideArray M'.F t0 t1 t2 (cycleMarkArray M'.toMap Γ) s (side i)⌝ *
      Assn.list x.pTab [x.pT0, x.pT1, x.pT2, x.pLab, x.pLabC, M'.F,
        x.pPO, x.pPD, x.pFace, x.pBase, x.pEC, x.pIsN] *
      Assn.list x.pT0 t0 *
      Assn.list x.pT1 t1 *
      Assn.list x.pT2 t2 *
      Assn.list x.pLab (nodeMapLabTable M') *
      Assn.list x.pPO (offsets nC fP) *
      Assn.list x.pFace (x.R.cells.map Cell.face) *
      Assn.list x.pBase ((List.range nC).map (l131PinBase x.R)) *
      Assn.list x.pEC (edgeToCellPrefix x.R.cells x.S.graph.m nC) *
      Assn.list x.pIsN (l131IsNodeTable x.R.map x.S.graph.n) *
      Assn.list x.pC (encodeCycles Cs) *
      Assn.list x.pOut (List.flatten (List.ofFn fun i => l131MaskRow x.R x.S.graph.m (side i))) *
      Assn.free x.buf (l131CylMasksSpace x.σ encLen M'.F + x.rem)

end

end MinorDecomp.Wall
