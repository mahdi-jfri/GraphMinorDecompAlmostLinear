module

public import MinorDecomp.Wall.L131CylTablesProcs
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Driver for the Cylinder-Words Tables of Lemma 13.1 (Piece c-2)

Implements and verifies `l131CylTables`, the driver of piece c-2 of the cylinder-words program of
Lemma 13.1 (`lem:wall-state`, Section 13) of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026).

Given `R.encode` at `pR`, `S.encode` at `pS`, and
`100 * (R.encode.length + S.encode.length + 1) + rem` free words at `buf`, `l131CylTables`
bump-allocates all tables after `buf + 12`, invokes `l131UnpackMap`, `l131UnpackCells`, and
`l131RefineWithBase`, decodes `pLabC` into `pLab`, and writes the 12-word descriptor
`[pT0, pT1, pT2, pLab, pLabC, F', pPO, pPD, pFace, pBase, pEC, pIsN]` at `buf`, in time
`2000 * (R.encode.length + S.encode.length + 1)`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-! ## 1. Input, Budgets, and Deterministic Buffer Layout -/

/-- Input of `l131CylTables`: a society `S`, its cylindrical rendition `R`, the pointers `pR`, `pS`,
the table buffer `buf`, and the caller's remaining free memory `rem`. -/
structure L131CylTablesInput where
  /-- The society. -/
  S : Society
  /-- The rendition. -/
  R : Rendition
  /-- `R` is a rendition of `S`. -/
  hR : R.IsRendition S
  /-- `R` is cylindrical. -/
  hCyl : R.IsCylindrical
  /-- Pointer to `R.encode`. -/
  pR : ℕ
  /-- Pointer to `S.encode`. -/
  pS : ℕ
  /-- Start of the buffer for the 12-word descriptor and all tables. -/
  buf : ℕ
  /-- Free words reserved for the caller after the table buffer. -/
  rem : ℕ

/-- Memory budget of `l131CylTables`. -/
def l131CylTablesSpace (R : Rendition) (S : Society) : ℕ :=
  100 * (R.encode.length + S.encode.length + 1)

/-- Time budget of `l131CylTables`. -/
def l131CylTablesCost (R : Rendition) (S : Society) : ℕ :=
  2000 * (R.encode.length + S.encode.length + 1)

/-- Flag-table capacity `R.map.F + 12 * R.cells.length`. -/
def l131CylCapF (R : Rendition) : ℕ :=
  R.map.F + 12 * R.cells.length

/-- Terminal-data capacity `3 * R.cells.length + S.graph.n`. -/
def l131CylCapP (R : Rendition) (S : Society) : ℕ :=
  3 * R.cells.length + S.graph.n

/-- Deterministic bump-allocated pointers produced by `l131CylTables` starting at `buf + 12`. -/
structure L131CylTabPtrs where
  pT0 : ℕ
  pT1 : ℕ
  pT2 : ℕ
  pLabC : ℕ
  pLab : ℕ
  pPO : ℕ
  pPD : ℕ
  pFace : ℕ
  pBase : ℕ
  pEC : ℕ
  pIsN : ℕ
  pNP : ℕ
  pP0 : ℕ
  pP1 : ℕ
  pP2 : ℕ
  pTmp : ℕ
  pEnd : ℕ

/-- The bump-allocated layout of `l131CylTables` after `buf + 12`. -/
def l131CylTabPtrs (R : Rendition) (S : Society) (buf : ℕ) : L131CylTabPtrs :=
  let cap := l131CylCapF R
  let nC := R.cells.length
  let n := S.graph.n
  let m := S.graph.m
  let capP := l131CylCapP R S
  let pT0 := buf + 12
  let pT1 := pT0 + cap
  let pT2 := pT1 + cap
  let pLabC := pT2 + cap
  let pLab := pLabC + cap
  let pPO := pLab + cap
  let pPD := pPO + nC + 1
  let pFace := pPD + capP
  let pBase := pFace + nC
  let pEC := pBase + nC
  let pIsN := pEC + m
  let pNP := pIsN + n
  let pP0 := pNP + nC
  let pP1 := pP0 + nC
  let pP2 := pP1 + nC
  let pTmp := pP2 + nC
  let pEnd := pTmp + 3 * nC
  ⟨pT0, pT1, pT2, pLabC, pLab, pPO, pPD, pFace, pBase, pEC, pIsN, pNP, pP0, pP1, pP2, pTmp, pEnd⟩

/-- The 12-word descriptor `[pT0, pT1, pT2, pLab, pLabC, F', pPO, pPD, pFace, pBase, pEC, pIsN]`
written at `buf`. -/
def L131CylTabPtrs.desc (pt : L131CylTabPtrs) (F' : ℕ) : List ℕ :=
  [pt.pT0, pt.pT1, pt.pT2, pt.pLab, pt.pLabC, F', pt.pPO, pt.pPD, pt.pFace, pt.pBase, pt.pEC, pt.pIsN]

/-- Word-size fit bounds for all live output tables in `pt`. -/
def L131CylTabPtrs.Fits (pt : L131CylTabPtrs) (R : Rendition) (S : Society) (w : ℕ) : Prop :=
  let F' := (l131PinMap R).F
  let nC := R.cells.length
  pt.pT0 + F' < 2 ^ w ∧ pt.pT1 + F' < 2 ^ w ∧ pt.pT2 + F' < 2 ^ w ∧
  pt.pLab + F' < 2 ^ w ∧ pt.pLabC + F' < 2 ^ w ∧
  pt.pPO + nC + 1 < 2 ^ w ∧ pt.pPD + (R.cells.flatMap Cell.ports).length < 2 ^ w ∧
  pt.pFace + nC < 2 ^ w ∧ pt.pBase + nC < 2 ^ w ∧
  pt.pEC + S.graph.m < 2 ^ w ∧ pt.pIsN + S.graph.n < 2 ^ w

/-- The remaining cells of `[buf, buf + l131CylTablesSpace R S)` not occupied by the descriptor or
the 11 live tables (padding tails, refinement scratch, and unused buffer suffix). -/
def l131CylTablesRest (R : Rendition) (S : Society) (buf : ℕ) : Assn :=
  let pt := l131CylTabPtrs R S buf
  let cap := l131CylCapF R
  let F' := (l131PinMap R).F
  let nC := R.cells.length
  let capP := l131CylCapP R S
  let pTot := (R.cells.flatMap Cell.ports).length
  Assn.free (pt.pT0 + F') (cap - F') *
  Assn.free (pt.pT1 + F') (cap - F') *
  Assn.free (pt.pT2 + F') (cap - F') *
  Assn.free (pt.pLabC + F') (cap - F') *
  Assn.free (pt.pLab + F') (cap - F') *
  Assn.free (pt.pPD + pTot) (capP - pTot) *
  Assn.block pt.pNP (7 * nC) *
  Assn.free pt.pEnd (buf + l131CylTablesSpace R S - pt.pEnd)

/-! ## 2. Driver Procedure and Specification -/

/-- Driver procedure `l131CylTables`: bump-allocates the tables of `l131PinMap R` after `buf + 12`,
calls `unpackMapP`, `unpackCellsP`, and `refineP`, decodes `pLabC` into `pLab`, and writes the
12-word descriptor `[pT0, pT1, pT2, pLab, pLabC, F', pPO, pPD, pFace, pBase, pEC, pIsN]` at
`buf`. Returns `F' = (l131PinMap R).F`. -/
wram_def l131CylTables (unpackMapP unpackCellsP refineP : ℕ) (pR, pS, buf) {
  f0 := mem[pR + 0]
  nC := mem[pR + 1 + 4 * f0 + 1]
  n := mem[pS + 0]
  m := mem[pS + 1]
  cap := f0 + 12 * nC
  capP := 3 * nC + n
  pT0 := buf + 12
  pT1 := pT0 + cap
  pT2 := pT1 + cap
  pLabC := pT2 + cap
  pLab := pLabC + cap
  pPO := pLab + cap
  pPD := pPO + nC + 1
  pFace := pPD + capP
  pBase := pFace + nC
  pEC := pBase + nC
  pIsN := pEC + m
  pNP := pIsN + n
  pP0 := pNP + nC
  pP1 := pP0 + nC
  pP2 := pP1 + nC
  pTmp := pP2 + nC
  fRet := unpackMapP(pR, pT0, pT1, pT2, pLabC, pIsN)
  ctr := unpackCellsP(pR, pPO, pPD, pFace, pNP, pP0, pP1, pP2, pEC)
  fFin := refineP(pT0, pT1, pT2, pLabC, fRet, nC, ctr, pFace, pNP, pP0, pP1, pP2, pTmp, pBase)
  for z in 0 .. fFin {
    c := mem[pLabC + z]
    mem[pLab + z] := c - 1
  }
  mem[buf + 0] := pT0
  mem[buf + 1] := pT1
  mem[buf + 2] := pT2
  mem[buf + 3] := pLab
  mem[buf + 4] := pLabC
  mem[buf + 5] := fFin
  mem[buf + 6] := pPO
  mem[buf + 7] := pPD
  mem[buf + 8] := pFace
  mem[buf + 9] := pBase
  mem[buf + 10] := pEC
  mem[buf + 11] := pIsN
  return fFin
}

/-- Specification of `l131CylTables`.

* **Arguments:** `[pR, pS, buf]`.
* **Precondition:** `R.encode` at `pR`, `S.encode` at `pS`, `l131CylTablesSpace R S + rem` free
  words at `buf`, and `l131CylTablesCost R S` time credits, with `< 2 ^ w` address bounds.
* **Postcondition:** returns `F' = (l131PinMap R).F`; keeps `R.encode` and `S.encode`; writes the
  12-word descriptor `[pT0, pT1, pT2, pLab, pLabC, F', pPO, pPD, pFace, pBase, pEC, pIsN]` at
  `buf` and all 11 tables of `l131PinMap R` (`mapT0Table`, `mapT1Table`, `mapT2Table`,
  `nodeMapLabTable`, `List.ofFn (labCode ∘ lab)`, `offsets nC fP`, `R.cells.flatMap Cell.ports`,
  `R.cells.map Cell.face`, `(List.range nC).map (l131PinBase R)`, `edgeToCellPrefix R.cells m nC`,
  `l131IsNodeTable R.map n`), preserves the remaining buffer cells in `l131CylTablesRest R S buf`
  (reclaimable into `Assn.block buf (l131CylTablesSpace R S)` via `l131CylTables_reclaim_block`),
  and preserves `Assn.free (buf + l131CylTablesSpace R S) rem`. -/
def l131CylTablesSpec (w : ℕ) : Spec L131CylTablesInput where
  pre := fun x args =>
    ⌜args = [x.pR, x.pS, x.buf] ∧
      x.pR + x.R.encode.length < 2 ^ w ∧
      x.pS + x.S.encode.length < 2 ^ w ∧
      x.buf + l131CylTablesSpace x.R x.S + x.rem < 2 ^ w⌝ *
    Assn.list x.pR x.R.encode * Assn.list x.pS x.S.encode *
    Assn.free x.buf (l131CylTablesSpace x.R x.S + x.rem) *
    $ (l131CylTablesCost x.R x.S : ℤ)
  post := fun x args ret =>
    let M' := l131PinMap x.R
    let nC := x.R.cells.length
    let fP := fun k => (x.R.cells.getD k emptyCell).ports
    let pt := l131CylTabPtrs x.R x.S x.buf
    ⌜args = [x.pR, x.pS, x.buf] ∧ ret = M'.F ∧
      pt.Fits x.R x.S w ∧ x.buf + 12 < 2 ^ w ∧
      M'.F ≤ x.R.map.F + 12 * nC⌝ *
    Assn.list x.pR x.R.encode * Assn.list x.pS x.S.encode *
    Assn.list x.buf (pt.desc M'.F) *
    Assn.list pt.pT0 (mapT0Table M'.toMap) *
    Assn.list pt.pT1 (mapT1Table M'.toMap) *
    Assn.list pt.pT2 (mapT2Table M'.toMap) *
    Assn.list pt.pLab (nodeMapLabTable M') *
    Assn.list pt.pLabC (List.ofFn fun z => labCode (M'.lab z)) *
    Assn.list pt.pPO (offsets nC fP) *
    Assn.list pt.pPD (x.R.cells.flatMap Cell.ports) *
    Assn.list pt.pFace (x.R.cells.map Cell.face) *
    Assn.list pt.pBase ((List.range nC).map (l131PinBase x.R)) *
    Assn.list pt.pEC (edgeToCellPrefix x.R.cells x.S.graph.m nC) *
    Assn.list pt.pIsN (l131IsNodeTable x.R.map x.S.graph.n) *
    l131CylTablesRest x.R x.S x.buf *
    Assn.free (x.buf + l131CylTablesSpace x.R x.S) x.rem

end

/-! ## 3. Buffer Split, Reclaim, and Arithmetic Helpers -/

private lemma l131CylTables_used_le {S : Society} {R : Rendition}
    (hR : R.IsRendition S) (buf : ℕ) :
    (l131CylTabPtrs R S buf).pEnd ≤ buf + l131CylTablesSpace R S := by
  have hRlen := rendition_encode_length R
  have hClen := rendition_cells_encode_length R
  have hSlen := society_encode_length S
  have hnle := rendition_n_le hR
  dsimp only [l131CylTabPtrs, l131CylCapF, l131CylCapP, l131CylTablesSpace]
  wr_omega

private lemma block_merge_at (a b n₁ n₂ : ℕ) {P Q : Assn}
    (heq : a + n₁ = b) (h1 : P ≤ Assn.block a n₁) (h2 : Q ≤ Assn.block b n₂) :
    P * Q ≤ Assn.block a (n₁ + n₂) := by
  subst heq
  rw [Assn.block_add]
  exact Assn.mul_le_mul_of_le h1 h2

private lemma list_free_le_block (a : ℕ) (xs : List ℕ) (cap : ℕ) (h : xs.length ≤ cap) :
    Assn.list a xs * Assn.free (a + xs.length) (cap - xs.length) ≤ Assn.block a cap := by
  have h1 := block_merge_at a (a + xs.length) xs.length (cap - xs.length) rfl
    (Assn.list_le_block rfl) (Assn.free_le_block _ _)
  rwa [show xs.length + (cap - xs.length) = cap by wr_omega] at h1

/-- Reclaim the descriptor, all 11 live tables, and `l131CylTablesRest` into a single contiguous
`Assn.block buf (l131CylTablesSpace R S)`. -/
public lemma l131CylTables_reclaim_block {S : Society} {R : Rendition}
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (buf : ℕ) :
    let M' := l131PinMap R
    let nC := R.cells.length
    let fP := fun k => (R.cells.getD k emptyCell).ports
    let pt := l131CylTabPtrs R S buf
    Assn.list buf (pt.desc M'.F) *
    Assn.list pt.pT0 (mapT0Table M'.toMap) *
    Assn.list pt.pT1 (mapT1Table M'.toMap) *
    Assn.list pt.pT2 (mapT2Table M'.toMap) *
    Assn.list pt.pLab (nodeMapLabTable M') *
    Assn.list pt.pLabC (List.ofFn fun z => labCode (M'.lab z)) *
    Assn.list pt.pPO (offsets nC fP) *
    Assn.list pt.pPD (R.cells.flatMap Cell.ports) *
    Assn.list pt.pFace (R.cells.map Cell.face) *
    Assn.list pt.pBase ((List.range nC).map (l131PinBase R)) *
    Assn.list pt.pEC (edgeToCellPrefix R.cells S.graph.m nC) *
    Assn.list pt.pIsN (l131IsNodeTable R.map S.graph.n) *
    l131CylTablesRest R S buf ≤
      Assn.block buf (l131CylTablesSpace R S) := by
  intro M' nC fP pt
  have hF'_le : M'.F ≤ l131CylCapF R := l131PinMap_F_le R
  have hP_le : (R.cells.flatMap Cell.ports).length ≤ l131CylCapP R S :=
    rendition_ports_total_le hR hCyl
  have hend_le : pt.pEnd ≤ buf + l131CylTablesSpace R S := l131CylTables_used_le hR buf
  have hbDesc : Assn.list buf (pt.desc M'.F) ≤ Assn.block buf 12 :=
    Assn.list_le_block (by simp [L131CylTabPtrs.desc])
  have hbT0 : Assn.list pt.pT0 (mapT0Table M'.toMap) *
      Assn.free (pt.pT0 + M'.F) (l131CylCapF R - M'.F) ≤ Assn.block pt.pT0 (l131CylCapF R) := by
    simpa [mapT0Table_length] using list_free_le_block pt.pT0 (mapT0Table M'.toMap) (l131CylCapF R)
      (by rw [mapT0Table_length]; exact hF'_le)
  have hbT1 : Assn.list pt.pT1 (mapT1Table M'.toMap) *
      Assn.free (pt.pT1 + M'.F) (l131CylCapF R - M'.F) ≤ Assn.block pt.pT1 (l131CylCapF R) := by
    simpa [mapT1Table_length] using list_free_le_block pt.pT1 (mapT1Table M'.toMap) (l131CylCapF R)
      (by rw [mapT1Table_length]; exact hF'_le)
  have hbT2 : Assn.list pt.pT2 (mapT2Table M'.toMap) *
      Assn.free (pt.pT2 + M'.F) (l131CylCapF R - M'.F) ≤ Assn.block pt.pT2 (l131CylCapF R) := by
    simpa [mapT2Table_length] using list_free_le_block pt.pT2 (mapT2Table M'.toMap) (l131CylCapF R)
      (by rw [mapT2Table_length]; exact hF'_le)
  have hbLC : Assn.list pt.pLabC (List.ofFn fun z => labCode (M'.lab z)) *
      Assn.free (pt.pLabC + M'.F) (l131CylCapF R - M'.F) ≤ Assn.block pt.pLabC (l131CylCapF R) := by
    simpa [List.length_ofFn] using list_free_le_block pt.pLabC
      (List.ofFn fun z => labCode (M'.lab z)) (l131CylCapF R) (by simp [hF'_le])
  have hbL : Assn.list pt.pLab (nodeMapLabTable M') *
      Assn.free (pt.pLab + M'.F) (l131CylCapF R - M'.F) ≤ Assn.block pt.pLab (l131CylCapF R) := by
    simpa [nodeMapLabTable_length] using list_free_le_block pt.pLab (nodeMapLabTable M') (l131CylCapF R)
      (by rw [nodeMapLabTable_length]; exact hF'_le)
  have hbPO : Assn.list pt.pPO (offsets nC fP) ≤ Assn.block pt.pPO (nC + 1) :=
    Assn.list_le_block (by simp [offsets])
  have hbPD : Assn.list pt.pPD (R.cells.flatMap Cell.ports) *
      Assn.free (pt.pPD + (R.cells.flatMap Cell.ports).length)
        (l131CylCapP R S - (R.cells.flatMap Cell.ports).length) ≤ Assn.block pt.pPD (l131CylCapP R S) :=
    list_free_le_block pt.pPD (R.cells.flatMap Cell.ports) (l131CylCapP R S) hP_le
  have hbFace : Assn.list pt.pFace (R.cells.map Cell.face) ≤ Assn.block pt.pFace nC :=
    Assn.list_le_block (by simp [nC])
  have hbBase : Assn.list pt.pBase ((List.range nC).map (l131PinBase R)) ≤ Assn.block pt.pBase nC :=
    Assn.list_le_block (by simp [nC])
  have hbEC : Assn.list pt.pEC (edgeToCellPrefix R.cells S.graph.m nC) ≤ Assn.block pt.pEC S.graph.m :=
    Assn.list_le_block (edgeToCellPrefix_length _ _ _)
  have hbIsN : Assn.list pt.pIsN (l131IsNodeTable R.map S.graph.n) ≤ Assn.block pt.pIsN S.graph.n :=
    Assn.list_le_block (l131IsNodeTable_length _ _)
  have hbEnd : Assn.free pt.pEnd (buf + l131CylTablesSpace R S - pt.pEnd) ≤
      Assn.block pt.pEnd (buf + l131CylTablesSpace R S - pt.pEnd) := Assn.free_le_block _ _
  have hrearr :
      Assn.list buf (pt.desc M'.F) *
      Assn.list pt.pT0 (mapT0Table M'.toMap) *
      Assn.list pt.pT1 (mapT1Table M'.toMap) *
      Assn.list pt.pT2 (mapT2Table M'.toMap) *
      Assn.list pt.pLab (nodeMapLabTable M') *
      Assn.list pt.pLabC (List.ofFn fun z => labCode (M'.lab z)) *
      Assn.list pt.pPO (offsets nC fP) *
      Assn.list pt.pPD (R.cells.flatMap Cell.ports) *
      Assn.list pt.pFace (R.cells.map Cell.face) *
      Assn.list pt.pBase ((List.range nC).map (l131PinBase R)) *
      Assn.list pt.pEC (edgeToCellPrefix R.cells S.graph.m nC) *
      Assn.list pt.pIsN (l131IsNodeTable R.map S.graph.n) *
      l131CylTablesRest R S buf =
      Assn.list buf (pt.desc M'.F) *
      (Assn.list pt.pT0 (mapT0Table M'.toMap) * Assn.free (pt.pT0 + M'.F) (l131CylCapF R - M'.F)) *
      (Assn.list pt.pT1 (mapT1Table M'.toMap) * Assn.free (pt.pT1 + M'.F) (l131CylCapF R - M'.F)) *
      (Assn.list pt.pT2 (mapT2Table M'.toMap) * Assn.free (pt.pT2 + M'.F) (l131CylCapF R - M'.F)) *
      (Assn.list pt.pLabC (List.ofFn fun z => labCode (M'.lab z)) * Assn.free (pt.pLabC + M'.F) (l131CylCapF R - M'.F)) *
      (Assn.list pt.pLab (nodeMapLabTable M') * Assn.free (pt.pLab + M'.F) (l131CylCapF R - M'.F)) *
      Assn.list pt.pPO (offsets nC fP) *
      (Assn.list pt.pPD (R.cells.flatMap Cell.ports) *
        Assn.free (pt.pPD + (R.cells.flatMap Cell.ports).length)
          (l131CylCapP R S - (R.cells.flatMap Cell.ports).length)) *
      Assn.list pt.pFace (R.cells.map Cell.face) *
      Assn.list pt.pBase ((List.range nC).map (l131PinBase R)) *
      Assn.list pt.pEC (edgeToCellPrefix R.cells S.graph.m nC) *
      Assn.list pt.pIsN (l131IsNodeTable R.map S.graph.n) *
      Assn.block pt.pNP (7 * nC) *
      Assn.free pt.pEnd (buf + l131CylTablesSpace R S - pt.pEnd) := by
    dsimp only [l131CylTablesRest, pt, M', nC]
    ac_rfl
  rw [hrearr]
  have h1 := block_merge_at buf pt.pT0 12 (l131CylCapF R) rfl hbDesc hbT0
  have h2 := block_merge_at buf pt.pT1 (12 + l131CylCapF R) (l131CylCapF R)
    (by dsimp only [pt, l131CylTabPtrs]; wr_omega) h1 hbT1
  have h3 := block_merge_at buf pt.pT2 _ (l131CylCapF R)
    (by dsimp only [pt, l131CylTabPtrs]; wr_omega) h2 hbT2
  have h4 := block_merge_at buf pt.pLabC _ (l131CylCapF R)
    (by dsimp only [pt, l131CylTabPtrs]; wr_omega) h3 hbLC
  have h5 := block_merge_at buf pt.pLab _ (l131CylCapF R)
    (by dsimp only [pt, l131CylTabPtrs]; wr_omega) h4 hbL
  have h6 := block_merge_at buf pt.pPO _ (nC + 1)
    (by dsimp only [pt, l131CylTabPtrs]; wr_omega) h5 hbPO
  have h7 := block_merge_at buf pt.pPD _ (l131CylCapP R S)
    (by dsimp only [pt, l131CylTabPtrs]; wr_omega) h6 hbPD
  have h8 := block_merge_at buf pt.pFace _ nC
    (by dsimp only [pt, l131CylTabPtrs]; wr_omega) h7 hbFace
  have h9 := block_merge_at buf pt.pBase _ nC
    (by dsimp only [pt, l131CylTabPtrs]; wr_omega) h8 hbBase
  have h10 := block_merge_at buf pt.pEC _ S.graph.m
    (by dsimp only [pt, l131CylTabPtrs]; wr_omega) h9 hbEC
  have h11 := block_merge_at buf pt.pIsN _ S.graph.n
    (by dsimp only [pt, l131CylTabPtrs]; wr_omega) h10 hbIsN
  have h12 := block_merge_at buf pt.pNP _ (7 * nC)
    (by dsimp only [pt, l131CylTabPtrs]; wr_omega) h11 (le_refl _)
  have h13 := block_merge_at buf pt.pEnd _ (buf + l131CylTablesSpace R S - pt.pEnd)
    (by dsimp only [pt, l131CylTabPtrs]; wr_omega) h12 hbEnd
  have htot : 12 + l131CylCapF R + l131CylCapF R + l131CylCapF R + l131CylCapF R + l131CylCapF R +
      (nC + 1) + l131CylCapP R S + nC + nC + S.graph.m + S.graph.n + 7 * nC +
      (buf + l131CylTablesSpace R S - pt.pEnd) = l131CylTablesSpace R S := by
    dsimp only [pt, l131CylTabPtrs] at hend_le ⊢; wr_omega
  rwa [htot] at h13

private lemma l131CylTables_free_split {S : Society} {R : Rendition}
    (hR : R.IsRendition S) (buf rem : ℕ) :
    let pt := l131CylTabPtrs R S buf
    let cap := l131CylCapF R
    let nC := R.cells.length
    let capP := l131CylCapP R S
    Assn.free buf (l131CylTablesSpace R S + rem) =
      Assn.free buf 12 *
      Assn.free pt.pT0 cap * Assn.free pt.pT1 cap * Assn.free pt.pT2 cap *
      Assn.free pt.pLabC cap * Assn.free pt.pLab cap *
      Assn.free pt.pPO (nC + 1) * Assn.free pt.pPD capP *
      Assn.free pt.pFace nC * Assn.free pt.pBase nC *
      Assn.free pt.pEC S.graph.m * Assn.free pt.pIsN S.graph.n *
      Assn.free pt.pNP nC * Assn.free pt.pP0 nC * Assn.free pt.pP1 nC * Assn.free pt.pP2 nC *
      Assn.free pt.pTmp (3 * nC) *
      Assn.free pt.pEnd (buf + l131CylTablesSpace R S - pt.pEnd) *
      Assn.free (buf + l131CylTablesSpace R S) rem := by
  intro pt cap nC capP
  have hend_le : pt.pEnd ≤ buf + l131CylTablesSpace R S := l131CylTables_used_le hR buf
  have hrem_split : Assn.free buf (l131CylTablesSpace R S + rem) =
      Assn.free buf (l131CylTablesSpace R S) * Assn.free (buf + l131CylTablesSpace R S) rem :=
    Assn.free_add' buf (l131CylTablesSpace R S) rem
  rw [hrem_split]
  congr 1
  have h1 : l131CylTablesSpace R S = (pt.pEnd - buf) + (buf + l131CylTablesSpace R S - pt.pEnd) := by
    dsimp only [pt, l131CylTabPtrs] at hend_le ⊢; wr_omega
  have h2 : buf + (pt.pEnd - buf) = pt.pEnd := by
    dsimp only [pt, l131CylTabPtrs]; wr_omega
  conv_lhs => rw [h1, Assn.free_add', h2]
  congr 1
  have h3 : pt.pEnd - buf =
      12 + cap + cap + cap + cap + cap + (nC + 1) + capP + nC + nC +
      S.graph.m + S.graph.n + nC + nC + nC + nC + 3 * nC := by
    dsimp only [pt, l131CylTabPtrs, cap, nC, capP]; wr_omega
  rw [h3]
  repeat rw [Assn.free_add']
  dsimp only [pt, l131CylTabPtrs, cap, nC, capP]
  simp only [Nat.add_assoc]

private lemma l131CylTables_scratch_merge (R : Rendition) (S : Society) (buf : ℕ) :
    let pt := l131CylTabPtrs R S buf
    let nC := R.cells.length
    Assn.list pt.pNP (R.cells.map fun c => c.ports.length) *
    Assn.list pt.pP0 (R.cells.map fun c => cellPortCode c 0) *
    Assn.list pt.pP1 (R.cells.map fun c => cellPortCode c 1) *
    Assn.list pt.pP2 (R.cells.map fun c => cellPortCode c 2) *
    Assn.block pt.pTmp (3 * nC) ≤
      Assn.block pt.pNP (7 * nC) := by
  intro pt nC
  have h1 : Assn.list pt.pNP (R.cells.map fun c => c.ports.length) ≤ Assn.block pt.pNP nC :=
    Assn.list_le_block (by simp [nC])
  have h2 : Assn.list pt.pP0 (R.cells.map fun c => cellPortCode c 0) ≤ Assn.block pt.pP0 nC :=
    Assn.list_le_block (by simp [nC])
  have h3 : Assn.list pt.pP1 (R.cells.map fun c => cellPortCode c 1) ≤ Assn.block pt.pP1 nC :=
    Assn.list_le_block (by simp [nC])
  have h4 : Assn.list pt.pP2 (R.cells.map fun c => cellPortCode c 2) ≤ Assn.block pt.pP2 nC :=
    Assn.list_le_block (by simp [nC])
  have m1 := block_merge_at pt.pNP pt.pP0 nC nC rfl h1 h2
  have m2 := block_merge_at pt.pNP pt.pP1 (nC + nC) nC
    (by dsimp only [pt, l131CylTabPtrs]; wr_omega) m1 h3
  have m3 := block_merge_at pt.pNP pt.pP2 (nC + nC + nC) nC
    (by dsimp only [pt, l131CylTabPtrs]; wr_omega) m2 h4
  have m4 := block_merge_at pt.pNP pt.pTmp (nC + nC + nC + nC) (3 * nC)
    (by dsimp only [pt, l131CylTabPtrs]; wr_omega) m3 (le_refl _)
  rwa [show nC + nC + nC + nC + 3 * nC = 7 * nC by wr_omega] at m4

private structure L131Fit (w : ℕ) (S : Society) (R : Rendition) (buf : ℕ) : Prop where
  fits : (l131CylTabPtrs R S buf).Fits R S w
  buf12 : buf + 12 < 2 ^ w
  w4 : 4 < 2 ^ w
  w1 : 1 < 2 ^ w
  w12 : 12 < 2 ^ w
  cap4 : l131CylCapF R + 4 < 2 ^ w
  f0w : R.map.F < 2 ^ w
  nCw : R.cells.length < 2 ^ w
  nC12w : 12 * R.cells.length < 2 ^ w
  nC3w : 3 * R.cells.length < 2 ^ w
  nw : S.graph.n < 2 ^ w
  mw : S.graph.m < 2 ^ w
  capw : l131CylCapF R < 2 ^ w
  capPw : l131CylCapP R S < 2 ^ w
  pT0 : (l131CylTabPtrs R S buf).pT0 + l131CylCapF R < 2 ^ w
  pT1 : (l131CylTabPtrs R S buf).pT1 + l131CylCapF R < 2 ^ w
  pT2 : (l131CylTabPtrs R S buf).pT2 + l131CylCapF R < 2 ^ w
  pLabC : (l131CylTabPtrs R S buf).pLabC + l131CylCapF R < 2 ^ w
  pLab : (l131CylTabPtrs R S buf).pLab + l131CylCapF R < 2 ^ w
  pPO : (l131CylTabPtrs R S buf).pPO + R.cells.length + 1 < 2 ^ w
  pPD : (l131CylTabPtrs R S buf).pPD + l131CylCapP R S < 2 ^ w
  pFace : (l131CylTabPtrs R S buf).pFace + R.cells.length < 2 ^ w
  pBase : (l131CylTabPtrs R S buf).pBase + R.cells.length < 2 ^ w
  pEC : (l131CylTabPtrs R S buf).pEC + S.graph.m < 2 ^ w
  pIsN : (l131CylTabPtrs R S buf).pIsN + S.graph.n < 2 ^ w
  pNP : (l131CylTabPtrs R S buf).pNP + R.cells.length < 2 ^ w
  pP0 : (l131CylTabPtrs R S buf).pP0 + R.cells.length < 2 ^ w
  pP1 : (l131CylTabPtrs R S buf).pP1 + R.cells.length < 2 ^ w
  pP2 : (l131CylTabPtrs R S buf).pP2 + R.cells.length < 2 ^ w
  pTmp : (l131CylTabPtrs R S buf).pTmp + 3 * R.cells.length < 2 ^ w
  portsW : ∀ c ∈ R.cells, ∀ u ∈ c.ports, u + 1 < 2 ^ w
  pLe : (R.cells.flatMap Cell.ports).length ≤ l131CylCapP R S
  fPrimeLe : (l131PinMap R).F ≤ l131CylCapF R

private lemma l131CylTables_fit {w : ℕ} {S : Society} {R : Rendition}
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) {buf rem : ℕ}
    (hbuf : buf + l131CylTablesSpace R S + rem < 2 ^ w) :
    L131Fit w S R buf := by
  let pt := l131CylTabPtrs R S buf
  let cap := l131CylCapF R
  let nC := R.cells.length
  let capP := l131CylCapP R S
  have hend_le : pt.pEnd ≤ buf + l131CylTablesSpace R S := l131CylTables_used_le hR buf
  have hF'_le : (l131PinMap R).F ≤ cap := l131PinMap_F_le R
  have hP_le : (R.cells.flatMap Cell.ports).length ≤ capP := rendition_ports_total_le hR hCyl
  have hsp_ge : 100 ≤ l131CylTablesSpace R S := by dsimp only [l131CylTablesSpace]; wr_omega
  have hportsW : ∀ c ∈ R.cells, ∀ u ∈ c.ports, u + 1 < 2 ^ w := by
    intro c hc u hu
    obtain ⟨_, hpv, hvn, _⟩ := hR.2.2.2.2.1 c hc
    have hu_n : u < S.graph.n := hvn u (hpv u hu)
    have hn_le : S.graph.n ≤ R.encode.length := by
      have h1 := rendition_n_le hR
      have h2 := rendition_encode_length R
      have h3 := rendition_cells_encode_length R
      wr_omega
    dsimp only [l131CylTablesSpace] at hbuf; wr_omega
  have h0 : pt.pT0 = buf + 12 := rfl
  have h1 : pt.pT1 = pt.pT0 + cap := rfl
  have h2 : pt.pT2 = pt.pT1 + cap := rfl
  have h3 : pt.pLabC = pt.pT2 + cap := rfl
  have h4 : pt.pLab = pt.pLabC + cap := rfl
  have h5 : pt.pPO = pt.pLab + cap := rfl
  have h6 : pt.pPD = pt.pPO + nC + 1 := rfl
  have h7 : pt.pFace = pt.pPD + capP := rfl
  have h8 : pt.pBase = pt.pFace + nC := rfl
  have h9 : pt.pEC = pt.pBase + nC := rfl
  have h10 : pt.pIsN = pt.pEC + S.graph.m := rfl
  have h11 : pt.pNP = pt.pIsN + S.graph.n := rfl
  have h12 : pt.pP0 = pt.pNP + nC := rfl
  have h13 : pt.pP1 = pt.pP0 + nC := rfl
  have h14 : pt.pP2 = pt.pP1 + nC := rfl
  have h15 : pt.pTmp = pt.pP2 + nC := rfl
  have h16 : pt.pEnd = pt.pTmp + 3 * nC := rfl
  have hcap_def : cap = R.map.F + 12 * nC := rfl
  have hcapP_def : capP = 3 * nC + S.graph.n := rfl
  have hend : pt.pEnd < 2 ^ w := by wr_omega
  have hpTmp : pt.pTmp + 3 * nC < 2 ^ w := by wr_omega
  have hpP2 : pt.pP2 + nC < 2 ^ w := by wr_omega
  have hpP1 : pt.pP1 + nC < 2 ^ w := by wr_omega
  have hpP0 : pt.pP0 + nC < 2 ^ w := by wr_omega
  have hpNP : pt.pNP + nC < 2 ^ w := by wr_omega
  have hpIsN : pt.pIsN + S.graph.n < 2 ^ w := by wr_omega
  have hpEC : pt.pEC + S.graph.m < 2 ^ w := by wr_omega
  have hpBase : pt.pBase + nC < 2 ^ w := by wr_omega
  have hpFace : pt.pFace + nC < 2 ^ w := by wr_omega
  have hpPD : pt.pPD + capP < 2 ^ w := by wr_omega
  have hpPO : pt.pPO + nC + 1 < 2 ^ w := by wr_omega
  have hpLab : pt.pLab + cap < 2 ^ w := by wr_omega
  have hpLabC : pt.pLabC + cap < 2 ^ w := by wr_omega
  have hpT2 : pt.pT2 + cap < 2 ^ w := by wr_omega
  have hpT1 : pt.pT1 + cap < 2 ^ w := by wr_omega
  have hpT0 : pt.pT0 + cap < 2 ^ w := by wr_omega
  have hbuf12 : buf + 12 < 2 ^ w := by wr_omega
  have hcap4 : cap + 4 < 2 ^ w := by wr_omega
  clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 hend_le
  exact
    { fits := by
        dsimp only [L131CylTabPtrs.Fits]
        change pt.pT0 + (l131PinMap R).F < 2 ^ w ∧ pt.pT1 + (l131PinMap R).F < 2 ^ w ∧
          pt.pT2 + (l131PinMap R).F < 2 ^ w ∧ pt.pLab + (l131PinMap R).F < 2 ^ w ∧
          pt.pLabC + (l131PinMap R).F < 2 ^ w ∧ pt.pPO + nC + 1 < 2 ^ w ∧
          pt.pPD + (R.cells.flatMap Cell.ports).length < 2 ^ w ∧
          pt.pFace + nC < 2 ^ w ∧ pt.pBase + nC < 2 ^ w ∧
          pt.pEC + S.graph.m < 2 ^ w ∧ pt.pIsN + S.graph.n < 2 ^ w
        exact ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, hpPO, by wr_omega, hpFace, hpBase, hpEC, hpIsN⟩
      buf12 := hbuf12, w4 := by wr_omega, w1 := by wr_omega, w12 := by wr_omega, cap4 := hcap4
      f0w := by wr_omega, nCw := by wr_omega, nC12w := by wr_omega, nC3w := by wr_omega
      nw := by wr_omega, mw := by wr_omega, capw := by wr_omega, capPw := by wr_omega
      pT0 := hpT0, pT1 := hpT1, pT2 := hpT2, pLabC := hpLabC, pLab := hpLab
      pPO := hpPO, pPD := hpPD, pFace := hpFace, pBase := hpBase, pEC := hpEC, pIsN := hpIsN
      pNP := hpNP, pP0 := hpP0, pP1 := hpP1, pP2 := hpP2, pTmp := hpTmp
      portsW := hportsW, pLe := hP_le, fPrimeLe := hF'_le }

private lemma l131CylTables_cost_le (R : Rendition) (S : Society) :
    l131UnpackMapCost R.map.F + l131UnpackCellsCost R.encode.length +
      l131RefineWithBaseCost R.map.F R.cells.length +
      40 * (l131PinMap R).F + 400 ≤ l131CylTablesCost R S := by
  have hRlen := rendition_encode_length R
  have hClen := rendition_cells_encode_length R
  have hF'_le := l131PinMap_F_le R
  dsimp only [l131UnpackMapCost, l131UnpackCellsCost, l131RefineWithBaseCost, l131CylTablesCost]
  wr_omega

private lemma c1_list_set_pref_at' {D pref : List ℕ} {i v : ℕ}
    (hi : pref.length = i) (hlt : i < D.length) :
    (pref ++ D.drop i).set i v = (pref ++ [v]) ++ D.drop (i + 1) := by
  subst hi
  rw [List.set_append, ite_eq_right (by wr_omega), Nat.sub_self, List.append_assoc, List.singleton_append]
  congr 1
  rw [← List.cons_getElem_drop_succ (h := hlt), List.set_cons_zero]

private lemma ptr_cap (R : Rendition) : R.map.F + 12 * R.cells.length = l131CylCapF R := rfl
private lemma ptr_capP (R : Rendition) (S : Society) : 3 * R.cells.length + S.graph.n = l131CylCapP R S := rfl
private lemma ptr_pT0 (R : Rendition) (S : Society) (buf : ℕ) : buf + 12 = (l131CylTabPtrs R S buf).pT0 := rfl
private lemma ptr_pT1 (R : Rendition) (S : Society) (buf : ℕ) :
    (l131CylTabPtrs R S buf).pT0 + l131CylCapF R = (l131CylTabPtrs R S buf).pT1 := rfl
private lemma ptr_pT2 (R : Rendition) (S : Society) (buf : ℕ) :
    (l131CylTabPtrs R S buf).pT1 + l131CylCapF R = (l131CylTabPtrs R S buf).pT2 := rfl
private lemma ptr_pLabC (R : Rendition) (S : Society) (buf : ℕ) :
    (l131CylTabPtrs R S buf).pT2 + l131CylCapF R = (l131CylTabPtrs R S buf).pLabC := rfl
private lemma ptr_pLab (R : Rendition) (S : Society) (buf : ℕ) :
    (l131CylTabPtrs R S buf).pLabC + l131CylCapF R = (l131CylTabPtrs R S buf).pLab := rfl
private lemma ptr_pPO (R : Rendition) (S : Society) (buf : ℕ) :
    (l131CylTabPtrs R S buf).pLab + l131CylCapF R = (l131CylTabPtrs R S buf).pPO := rfl
private lemma ptr_pPD (R : Rendition) (S : Society) (buf : ℕ) :
    (l131CylTabPtrs R S buf).pPO + R.cells.length + 1 = (l131CylTabPtrs R S buf).pPD := rfl
private lemma ptr_pFace (R : Rendition) (S : Society) (buf : ℕ) :
    (l131CylTabPtrs R S buf).pPD + l131CylCapP R S = (l131CylTabPtrs R S buf).pFace := rfl
private lemma ptr_pBase (R : Rendition) (S : Society) (buf : ℕ) :
    (l131CylTabPtrs R S buf).pFace + R.cells.length = (l131CylTabPtrs R S buf).pBase := rfl
private lemma ptr_pEC (R : Rendition) (S : Society) (buf : ℕ) :
    (l131CylTabPtrs R S buf).pBase + R.cells.length = (l131CylTabPtrs R S buf).pEC := rfl
private lemma ptr_pIsN (R : Rendition) (S : Society) (buf : ℕ) :
    (l131CylTabPtrs R S buf).pEC + S.graph.m = (l131CylTabPtrs R S buf).pIsN := rfl
private lemma ptr_pNP (R : Rendition) (S : Society) (buf : ℕ) :
    (l131CylTabPtrs R S buf).pIsN + S.graph.n = (l131CylTabPtrs R S buf).pNP := rfl
private lemma ptr_pP0 (R : Rendition) (S : Society) (buf : ℕ) :
    (l131CylTabPtrs R S buf).pNP + R.cells.length = (l131CylTabPtrs R S buf).pP0 := rfl
private lemma ptr_pP1 (R : Rendition) (S : Society) (buf : ℕ) :
    (l131CylTabPtrs R S buf).pP0 + R.cells.length = (l131CylTabPtrs R S buf).pP1 := rfl
private lemma ptr_pP2 (R : Rendition) (S : Society) (buf : ℕ) :
    (l131CylTabPtrs R S buf).pP1 + R.cells.length = (l131CylTabPtrs R S buf).pP2 := rfl
private lemma ptr_pTmp (R : Rendition) (S : Society) (buf : ℕ) :
    (l131CylTabPtrs R S buf).pP2 + R.cells.length = (l131CylTabPtrs R S buf).pTmp := rfl
private lemma pinMap_eq (R : Rendition) : refineOrdCellsDet R.map R.cells R.center = l131PinMap R := rfl
private lemma pinBase_eq (R : Rendition) :
    ((List.range R.cells.length).map fun i => (refineOrdPrefix R.map R.cells R.center i).F) =
      (List.range R.cells.length).map (l131PinBase R) := rfl

private lemma l131CylTables_rest_eq (R : Rendition) (S : Society) (buf : ℕ) :
    let pt := l131CylTabPtrs R S buf
    let cap := l131CylCapF R
    let M' := l131PinMap R
    let nC := R.cells.length
    let capP := l131CylCapP R S
    Assn.free (pt.pT0 + M'.F) (cap - M'.F) *
    Assn.free (pt.pT1 + M'.F) (cap - M'.F) *
    Assn.free (pt.pT2 + M'.F) (cap - M'.F) *
    Assn.free (pt.pLabC + M'.F) (cap - M'.F) *
    Assn.free (pt.pLab + M'.F) (cap - M'.F) *
    Assn.free (pt.pPD + (R.cells.flatMap Cell.ports).length)
      (capP - (R.cells.flatMap Cell.ports).length) *
    Assn.block pt.pNP (7 * nC) *
    Assn.free pt.pEnd (buf + l131CylTablesSpace R S - pt.pEnd) =
    l131CylTablesRest R S buf := rfl

private lemma l131CylTables_desc_eq (pt : L131CylTabPtrs) (F' : ℕ) :
    [pt.pT0, pt.pT1, pt.pT2, pt.pLab, pt.pLabC, F',
     pt.pPO, pt.pPD, pt.pFace, pt.pBase, pt.pEC, pt.pIsN] = pt.desc F' := rfl

private def l131CellsBuf (R : Rendition) (S : Society) (buf : ℕ) : Assn :=
  let pt := l131CylTabPtrs R S buf
  let nC := R.cells.length
  let capP := l131CylCapP R S
  Assn.free pt.pPO (nC + 1) * Assn.free pt.pPD capP * Assn.free pt.pFace nC *
  Assn.free pt.pNP nC * Assn.free pt.pP0 nC * Assn.free pt.pP1 nC *
  Assn.free pt.pP2 nC * Assn.free pt.pEC S.graph.m

private def l131TailBuf (R : Rendition) (S : Society) (buf rem : ℕ) : Assn :=
  let pt := l131CylTabPtrs R S buf
  let cap := l131CylCapF R
  let nC := R.cells.length
  Assn.free buf 12 * Assn.free pt.pLab cap * Assn.free pt.pBase nC *
  Assn.free pt.pTmp (3 * nC) *
  Assn.free pt.pEnd (buf + l131CylTablesSpace R S - pt.pEnd) *
  Assn.free (buf + l131CylTablesSpace R S) rem

private def l131MapTabs (R : Rendition) (S : Society) (buf : ℕ) : Assn :=
  let pt := l131CylTabPtrs R S buf
  let cap := l131CylCapF R
  Assn.list pt.pT0 (tab cap R.map.t0N) * Assn.list pt.pT1 (tab cap R.map.t1N) *
  Assn.list pt.pT2 (tab cap R.map.t2N) * Assn.list pt.pLabC (tab cap R.map.labN)

private def l131TailHead (R : Rendition) (S : Society) (buf rem : ℕ) : Assn :=
  let pt := l131CylTabPtrs R S buf
  let cap := l131CylCapF R
  Assn.free buf 12 * Assn.free pt.pLab cap *
  Assn.free pt.pEnd (buf + l131CylTablesSpace R S - pt.pEnd) *
  Assn.free (buf + l131CylTablesSpace R S) rem

private def l131KeepA (R : Rendition) (S : Society) (pR pS buf rem : ℕ) : Assn :=
  let pt := l131CylTabPtrs R S buf
  let nC := R.cells.length
  let capP := l131CylCapP R S
  let fP := fun k => (R.cells.getD k emptyCell).ports
  Assn.list pR R.encode * Assn.list pS S.encode *
  Assn.list pt.pPO (offsets nC fP) * Assn.list pt.pPD (R.cells.flatMap Cell.ports) *
  Assn.free (pt.pPD + (R.cells.flatMap Cell.ports).length)
    (capP - (R.cells.flatMap Cell.ports).length) *
  Assn.list pt.pEC (edgeToCellPrefix R.cells S.graph.m nC) *
  Assn.list pt.pIsN (l131IsNodeTable R.map S.graph.n) *
  l131TailHead R S buf rem

private def l131KeepCore (R : Rendition) (S : Society) (pR pS buf rem : ℕ) : Assn :=
  let pt := l131CylTabPtrs R S buf
  let nC := R.cells.length
  let fP := fun k => (R.cells.getD k emptyCell).ports
  Assn.list pR R.encode * Assn.list pS S.encode *
  Assn.free buf 12 *
  Assn.list pt.pPO (offsets nC fP) * Assn.list pt.pPD (R.cells.flatMap Cell.ports) *
  Assn.list pt.pEC (edgeToCellPrefix R.cells S.graph.m nC) *
  Assn.list pt.pIsN (l131IsNodeTable R.map S.graph.n) *
  Assn.free (buf + l131CylTablesSpace R S) rem

private def l131FrameA (R : Rendition) (S : Society) (pR pS buf rem : ℕ) : Assn :=
  let pt := l131CylTabPtrs R S buf
  let nC := R.cells.length
  let M' := l131PinMap R
  l131KeepCore R S pR pS buf rem *
  Assn.list pt.pT0 (mapT0Table M'.toMap) *
  Assn.list pt.pT1 (mapT1Table M'.toMap) *
  Assn.list pt.pT2 (mapT2Table M'.toMap) *
  Assn.list pt.pFace (R.cells.map Cell.face) *
  Assn.list pt.pBase ((List.range nC).map (l131PinBase R)) *
  l131CylTablesRest R S buf

private def l131RestA (R : Rendition) (S : Society) (pR pS buf rem : ℕ) : Assn :=
  let pt := l131CylTabPtrs R S buf
  let nC := R.cells.length
  let M' := l131PinMap R
  let fP := fun k => (R.cells.getD k emptyCell).ports
  Assn.list pR R.encode * Assn.list pS S.encode *
  Assn.list pt.pT0 (mapT0Table M'.toMap) *
  Assn.list pt.pT1 (mapT1Table M'.toMap) *
  Assn.list pt.pT2 (mapT2Table M'.toMap) *
  Assn.list pt.pLab (nodeMapLabTable M') *
  Assn.list pt.pLabC (nodeMapLabCodeTable M') *
  Assn.list pt.pPO (offsets nC fP) *
  Assn.list pt.pPD (R.cells.flatMap Cell.ports) *
  Assn.list pt.pFace (R.cells.map Cell.face) *
  Assn.list pt.pBase ((List.range nC).map (l131PinBase R)) *
  Assn.list pt.pEC (edgeToCellPrefix R.cells S.graph.m nC) *
  Assn.list pt.pIsN (l131IsNodeTable R.map S.graph.n) *
  l131CylTablesRest R S buf *
  Assn.free (buf + l131CylTablesSpace R S) rem

private lemma l131CylTables_free_group {S : Society} {R : Rendition}
    (hR : R.IsRendition S) (buf rem : ℕ) :
    Assn.free buf (l131CylTablesSpace R S + rem) =
      (Assn.free (l131CylTabPtrs R S buf).pT0 (l131CylCapF R) *
       Assn.free (l131CylTabPtrs R S buf).pT1 (l131CylCapF R) *
       Assn.free (l131CylTabPtrs R S buf).pT2 (l131CylCapF R) *
       Assn.free (l131CylTabPtrs R S buf).pLabC (l131CylCapF R) *
       Assn.free (l131CylTabPtrs R S buf).pIsN S.graph.n) *
      l131CellsBuf R S buf * l131TailBuf R S buf rem := by
  dsimp only [l131CellsBuf, l131TailBuf]
  rw [l131CylTables_free_split hR buf rem]
  ac_rfl

private lemma l131CellsBuf_eq (R : Rendition) (S : Society) (buf : ℕ) :
    l131CellsBuf R S buf =
      Assn.free (l131CylTabPtrs R S buf).pPO (R.cells.length + 1) *
      Assn.free (l131CylTabPtrs R S buf).pPD (l131CylCapP R S) *
      Assn.free (l131CylTabPtrs R S buf).pFace R.cells.length *
      Assn.free (l131CylTabPtrs R S buf).pNP R.cells.length *
      Assn.free (l131CylTabPtrs R S buf).pP0 R.cells.length *
      Assn.free (l131CylTabPtrs R S buf).pP1 R.cells.length *
      Assn.free (l131CylTabPtrs R S buf).pP2 R.cells.length *
      Assn.free (l131CylTabPtrs R S buf).pEC S.graph.m := rfl

private lemma l131MapTabs_eq (R : Rendition) (S : Society) (buf : ℕ) :
    Assn.list (l131CylTabPtrs R S buf).pT0 (tab (l131CylCapF R) R.map.t0N) *
    Assn.list (l131CylTabPtrs R S buf).pT1 (tab (l131CylCapF R) R.map.t1N) *
    Assn.list (l131CylTabPtrs R S buf).pT2 (tab (l131CylCapF R) R.map.t2N) *
    Assn.list (l131CylTabPtrs R S buf).pLabC (tab (l131CylCapF R) R.map.labN) =
      l131MapTabs R S buf := rfl

private lemma l131TailBuf_split (R : Rendition) (S : Society) (buf rem : ℕ) :
    l131TailBuf R S buf rem =
      l131TailHead R S buf rem *
      Assn.free (l131CylTabPtrs R S buf).pBase R.cells.length *
      Assn.free (l131CylTabPtrs R S buf).pTmp (3 * R.cells.length) := by
  dsimp only [l131TailBuf, l131TailHead]; ac_rfl

private lemma l131KeepA_pack (R : Rendition) (S : Society) (pR pS buf rem : ℕ) :
    Assn.list pR R.encode * Assn.list pS S.encode *
    Assn.list (l131CylTabPtrs R S buf).pPO (offsets R.cells.length fun k => (R.cells.getD k emptyCell).ports) *
    Assn.list (l131CylTabPtrs R S buf).pPD (R.cells.flatMap Cell.ports) *
    Assn.free ((l131CylTabPtrs R S buf).pPD + (R.cells.flatMap Cell.ports).length)
      (l131CylCapP R S - (R.cells.flatMap Cell.ports).length) *
    Assn.list (l131CylTabPtrs R S buf).pEC (edgeToCellPrefix R.cells S.graph.m R.cells.length) *
    Assn.list (l131CylTabPtrs R S buf).pIsN (l131IsNodeTable R.map S.graph.n) *
    l131TailHead R S buf rem = l131KeepA R S pR pS buf rem := rfl

private lemma l131KeepA_unpack (R : Rendition) (S : Society) (pR pS buf rem : ℕ) :
    l131KeepA R S pR pS buf rem =
      l131KeepCore R S pR pS buf rem *
      Assn.free (l131CylTabPtrs R S buf).pLab (l131CylCapF R) *
      Assn.free ((l131CylTabPtrs R S buf).pPD + (R.cells.flatMap Cell.ports).length)
        (l131CylCapP R S - (R.cells.flatMap Cell.ports).length) *
      Assn.free (l131CylTabPtrs R S buf).pEnd (buf + l131CylTablesSpace R S - (l131CylTabPtrs R S buf).pEnd) := by
  dsimp only [l131KeepA, l131KeepCore, l131TailHead]; ac_rfl

private lemma l131FrameA_pack (R : Rendition) (S : Society) (pR pS buf rem : ℕ) :
    l131KeepCore R S pR pS buf rem *
    Assn.list (l131CylTabPtrs R S buf).pT0 (mapT0Table (l131PinMap R).toMap) *
    Assn.list (l131CylTabPtrs R S buf).pT1 (mapT1Table (l131PinMap R).toMap) *
    Assn.list (l131CylTabPtrs R S buf).pT2 (mapT2Table (l131PinMap R).toMap) *
    Assn.list (l131CylTabPtrs R S buf).pFace (R.cells.map Cell.face) *
    Assn.list (l131CylTabPtrs R S buf).pBase ((List.range R.cells.length).map (l131PinBase R)) *
    l131CylTablesRest R S buf = l131FrameA R S pR pS buf rem := rfl

private lemma l131FrameA_pull_buf (R : Rendition) (S : Society) (pR pS buf rem : ℕ) :
    l131FrameA R S pR pS buf rem *
    Assn.list (l131CylTabPtrs R S buf).pLabC (nodeMapLabCodeTable (l131PinMap R)) *
    Assn.list (l131CylTabPtrs R S buf).pLab (nodeMapLabTable (l131PinMap R)) =
      Assn.list buf [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] * l131RestA R S pR pS buf rem := by
  dsimp only [l131FrameA, l131KeepCore, l131RestA, Assn.free]; ac_rfl

private lemma l131RestA_unpack (R : Rendition) (S : Society) (pR pS buf rem : ℕ) :
    l131RestA R S pR pS buf rem =
      Assn.list pR R.encode * Assn.list pS S.encode *
      Assn.list (l131CylTabPtrs R S buf).pT0 (mapT0Table (l131PinMap R).toMap) *
      Assn.list (l131CylTabPtrs R S buf).pT1 (mapT1Table (l131PinMap R).toMap) *
      Assn.list (l131CylTabPtrs R S buf).pT2 (mapT2Table (l131PinMap R).toMap) *
      Assn.list (l131CylTabPtrs R S buf).pLab (nodeMapLabTable (l131PinMap R)) *
      Assn.list (l131CylTabPtrs R S buf).pLabC (List.ofFn fun z => labCode ((l131PinMap R).lab z)) *
      Assn.list (l131CylTabPtrs R S buf).pPO (offsets R.cells.length fun k => (R.cells.getD k emptyCell).ports) *
      Assn.list (l131CylTabPtrs R S buf).pPD (R.cells.flatMap Cell.ports) *
      Assn.list (l131CylTabPtrs R S buf).pFace (R.cells.map Cell.face) *
      Assn.list (l131CylTabPtrs R S buf).pBase ((List.range R.cells.length).map (l131PinBase R)) *
      Assn.list (l131CylTabPtrs R S buf).pEC (edgeToCellPrefix R.cells S.graph.m R.cells.length) *
      Assn.list (l131CylTabPtrs R S buf).pIsN (l131IsNodeTable R.map S.graph.n) *
      l131CylTablesRest R S buf *
      Assn.free (buf + l131CylTablesSpace R S) rem := rfl

private lemma l131CylTables_free_tail (p : ℕ) (M' : NodeMap) (cap : ℕ) (h : M'.F ≤ cap) :
    Assn.free p cap =
      Assn.list p ((nodeMapLabTable M').take 0 ++ (List.replicate M'.F 0).drop 0) *
      Assn.free (p + M'.F) (cap - M'.F) := by
  have h1 : cap = M'.F + (cap - M'.F) := by wr_omega
  conv_lhs => rw [h1, Assn.free_add']
  simp [Assn.free]

/-! ## 4. Main Verification Theorem `l131CylTables_meets` -/

attribute [local irreducible] l131CylTabPtrs l131CylCapF l131CylCapP l131CylTablesSpace l131CylTablesCost
  l131PinMap l131CylTablesRest l131CellsBuf l131TailBuf l131MapTabs l131TailHead l131KeepA l131KeepCore
  l131FrameA l131RestA in
set_option maxHeartbeats 800000 in
/-- `l131CylTables` meets `l131CylTablesSpec` in `2000 * (R.encode.length + S.encode.length + 1)`
steps and `100 * (R.encode.length + S.encode.length + 1)` words of space. -/
public theorem l131CylTables_meets {w : ℕ} {p : Program} {fn unpackMapP unpackCellsP refineP : ℕ}
    (hp : p.procs[fn]? = some (l131CylTables unpackMapP unpackCellsP refineP))
    (hMap : Meets w p unpackMapP ((l131UnpackMapSpec w).withCost fun x _ => l131UnpackMapCost x.1.map.F))
    (hCells : Meets w p unpackCellsP
      ((l131UnpackCellsSpec w).withCost fun x _ => l131UnpackCellsCost x.1.encode.length))
    (hRef : Meets w p refineP
      ((l131RefineWithBaseSpec w).withCost fun x _ => l131RefineWithBaseCost x.M.F x.cells.length)) :
    Meets w p fn (l131CylTablesSpec w) := by
  sep_enter ⟨S, R, hR, hCyl, pR, pS, buf, rem⟩ with hpR hpS hbuf
  have hF : L131Fit w S R buf := l131CylTables_fit hR hCyl hbuf
  have hcost_le : l131UnpackMapCost R.map.F + l131UnpackCellsCost R.encode.length +
      l131RefineWithBaseCost R.map.F R.cells.length + 40 * (l131PinMap R).F + 400 ≤
      l131CylTablesCost R S := l131CylTables_cost_le R S
  -- Step 1: read sizes and compute all bump pointers with a tiny context (only 3 live atoms)
  have hRpos0 : 0 < R.encode.length := by have := rendition_encode_length R; wr_omega
  have hRpos4 : 4 * R.map.F + 2 < R.encode.length := by have := rendition_encode_length R; wr_omega
  have hSpos0 : 0 < S.encode.length := by have := society_encode_length S; wr_omega
  have hSpos1 : 1 < S.encode.length := by have := society_encode_length S; wr_omega
  have hnC_get' : R.encode[4 * R.map.F + 2]'hRpos4 = R.cells.length := by
    have := (rendition_encode_map_getElem R).2.2.2.2.1; convert this using 2; wr_omega
  have hw1 := hF.w1; have hw4 := hF.w4; have hw12 := hF.w12
  have h12nC : 12 * R.cells.length < 2 ^ w := hF.nC12w
  have h3nC : 3 * R.cells.length < 2 ^ w := hF.nC3w
  have hcap_w : R.map.F + 12 * R.cells.length < 2 ^ w := by rw [ptr_cap]; exact hF.capw
  have hcapP_w : 3 * R.cells.length + S.graph.n < 2 ^ w := by rw [ptr_capP]; exact hF.capPw
  have hbuf12 := hF.buf12
  have h4F0 : 4 * R.map.F < 2 ^ w := by wr_omega
  have h14F0 : 1 + 4 * R.map.F < 2 ^ w := by wr_omega
  have h14F01 : 1 + 4 * R.map.F + 1 < 2 ^ w := by wr_omega
  sep_step; subst f0; rw [(rendition_encode_map_getElem R).2.1]
  sep_step; subst nC; rw [hnC_get']
  sep_step; subst n; rw [society_encode_getElem_zero S]
  sep_step; subst m; rw [society_encode_getElem_one S]
  sep_step; (try subst cap); rw [ptr_cap R]
  sep_step; (try subst capP); rw [ptr_capP R S]
  sep_step; rw [ptr_pT0 R S buf]
  · have h := hF.pT0; sep_step; (try subst pT1); rw [ptr_pT1 R S buf]; clear h
    have h := hF.pT1; sep_step; (try subst pT2); rw [ptr_pT2 R S buf]; clear h
    have h := hF.pT2; sep_step; (try subst pLabC); rw [ptr_pLabC R S buf]; clear h
    have h := hF.pLabC; sep_step; (try subst pLab); rw [ptr_pLab R S buf]; clear h
    have h := hF.pLab; sep_step; (try subst pPO); rw [ptr_pPO R S buf]; clear h
    have h := hF.pPO; have h' : (l131CylTabPtrs R S buf).pPO + R.cells.length < 2 ^ w := by wr_omega
    sep_step; (try subst pPD); rw [ptr_pPD R S buf]; clear h h'
    have h := hF.pPD; sep_step; (try subst pFace); rw [ptr_pFace R S buf]; clear h
    have h := hF.pFace; sep_step; (try subst pBase); rw [ptr_pBase R S buf]; clear h
    have h := hF.pBase; sep_step; (try subst pEC); rw [ptr_pEC R S buf]; clear h
    have h := hF.pEC; sep_step; (try subst pIsN); rw [ptr_pIsN R S buf]; clear h
    have h := hF.pIsN; sep_step; (try subst pNP); rw [ptr_pNP R S buf]; clear h
    have h := hF.pNP; sep_step; (try subst pP0); rw [ptr_pP0 R S buf]; clear h
    have h := hF.pP0; sep_step; (try subst pP1); rw [ptr_pP1 R S buf]; clear h
    have h := hF.pP1; sep_step; (try subst pP2); rw [ptr_pP2 R S buf]; clear h
    have h := hF.pP2; sep_step; (try subst pTmp); rw [ptr_pTmp R S buf]; clear h
    clear hRpos0 hRpos4 hSpos0 hSpos1 hnC_get' hw12 h12nC h3nC hcap_w hcapP_w h4F0 h14F0 h14F01
    -- Step 2: split buffer into 3 groups and call unpackMapP
    sep_apply (l131CylTables_free_group hR buf rem)
    have hF0_cap : R.map.F ≤ l131CylCapF R := by rw [← ptr_cap R]; wr_omega
    have hNodeLt : ∀ v, R.map.IsNode v → v < S.graph.n := hR.2.2.1
    have hpT0 := hF.pT0; have hpT1 := hF.pT1; have hpT2 := hF.pT2
    have hpLC := hF.pLabC; have hpIsN := hF.pIsN
    sep_step from (R, l131CylCapF R, S.graph.n)
    try subst fRet
    clear hMap hF0_cap hNodeLt hpT0 hpT1 hpT2 hpLC hpIsN
    -- Step 3: pack map output, unpack l131CellsBuf, and call unpackCellsP
    sep_apply (l131MapTabs_eq R S buf)
    sep_apply (l131CellsBuf_eq R S buf)
    have hP_le : (R.cells.flatMap Cell.ports).length ≤ l131CylCapP R S := hF.pLe
    have hcellsP : ∀ c ∈ R.cells, (∀ u ∈ c.ports, u + 1 < 2 ^ w) ∧ (∀ e ∈ c.edges, e < S.graph.m) :=
      fun c hc => ⟨hF.portsW c hc, (rendition_edgeToCell_spec hR).1 c hc⟩
    have hpPO := hF.pPO; have hpPD := hF.pPD; have hpFace := hF.pFace
    have hpNP := hF.pNP; have hpP0 := hF.pP0; have hpP1 := hF.pP1; have hpP2 := hF.pP2; have hpEC := hF.pEC
    sep_step from (R, l131CylCapP R S, S.graph.m)
    clear hCells hP_le hcellsP hpPO hpPD hpEC
    -- Step 4: pack untouched cell outputs, unpack l131MapTabs + pBase + pTmp, call refineP
    sep_apply (l131TailBuf_split R S buf rem)
    sep_apply (l131KeepA_pack R S pR pS buf rem)
    sep_apply (l131MapTabs_eq R S buf).symm
    obtain ⟨hMv, hord, hdist⟩ := rendition_refine_preconds hR hCyl
    have hcap_ref : R.map.F + 12 * R.cells.length ≤ l131CylCapF R := by rw [ptr_cap R]
    have hcap4 := hF.cap4; have hpBase := hF.pBase; have hpTmp := hF.pTmp
    sep_step from (⟨R.map, l131CylCapF R, R.cells, R.center⟩ : RectRefineOrdCellsInput)
    try subst fFin
    clear hRef hMv hord hdist hcap_ref hcap4 hpFace hpNP hpP0 hpP1 hpP2 hpBase hpTmp
    rw [pinMap_eq R, pinBase_eq R]
    -- Step 5: split refined map tables, merge scratch into l131CylTablesRest, decode pLabC -> pLab
    have hF'_le : (l131PinMap R).F ≤ l131CylCapF R := hF.fPrimeLe
    sep_apply (assn_tab_t0N_split (l131CylTabPtrs R S buf).pT0 (l131PinMap R).toMap hF'_le)
    sep_apply (assn_tab_t1N_split (l131CylTabPtrs R S buf).pT1 (l131PinMap R).toMap hF'_le)
    sep_apply (assn_tab_t2N_split (l131CylTabPtrs R S buf).pT2 (l131PinMap R).toMap hF'_le)
    sep_apply (assn_tab_labN_split (l131CylTabPtrs R S buf).pLabC (l131PinMap R) hF'_le)
    sep_apply (l131CylTables_scratch_merge R S buf)
    sep_apply (l131KeepA_unpack R S pR pS buf rem)
    sep_apply (l131CylTables_free_tail (l131CylTabPtrs R S buf).pLab (l131PinMap R) (l131CylCapF R) hF'_le)
    sep_apply (l131CylTables_rest_eq R S buf)
    sep_apply (l131FrameA_pack R S pR pS buf rem)
    let DL := List.replicate (l131PinMap R).F 0
    have hLC_len : (nodeMapLabCodeTable (l131PinMap R)).length = (l131PinMap R).F :=
      nodeMapLabCodeTable_length _
    have hL_len : (nodeMapLabTable (l131PinMap R)).length = (l131PinMap R).F :=
      nodeMapLabTable_length _
    let pt := l131CylTabPtrs R S buf
    sep_for (fun z (c_z : ℕ) =>
      ⟨[pR, pS, buf, R.map.F, R.cells.length, S.graph.n, S.graph.m, l131CylCapF R, l131CylCapP R S,
        pt.pT0, pt.pT1, pt.pT2, pt.pLabC, pt.pLab, pt.pPO, pt.pPD, pt.pFace, pt.pBase, pt.pEC,
        pt.pIsN, pt.pNP, pt.pP0, pt.pP1, pt.pP2, pt.pTmp, R.map.F, R.center, (l131PinMap R).F,
        z, c_z],
       z ≤ (l131PinMap R).F,
       25 * ((l131PinMap R).F - z) + 120,
       [l131FrameA R S pR pS buf rem,
        Assn.list pt.pLabC (nodeMapLabCodeTable (l131PinMap R)),
        Assn.list pt.pLab ((nodeMapLabTable (l131PinMap R)).take z ++ DL.drop z)]⟩) with c_z
    · have hz : z < (l131PinMap R).F := by wr_omega
      have hcur_l : ((nodeMapLabTable (l131PinMap R)).take z ++ DL.drop z).length = (l131PinMap R).F := by
        simp [DL, hL_len]; wr_omega
      have hgetC : (nodeMapLabCodeTable (l131PinMap R))[z]'(by rw [hLC_len]; exact hz) =
          labCode ((l131PinMap R).lab ⟨z, hz⟩) := by simp [nodeMapLabCodeTable]
      have hgetL : (nodeMapLabTable (l131PinMap R))[z]'(by rw [hL_len]; exact hz) =
          labCode ((l131PinMap R).lab ⟨z, hz⟩) - 1 := by
        simp [nodeMapLabTable, labCode_sub_one]
      have hsetL : ((nodeMapLabTable (l131PinMap R)).take z ++ DL.drop z).set z
            (labCode ((l131PinMap R).lab ⟨z, hz⟩) - 1) =
          (nodeMapLabTable (l131PinMap R)).take (z + 1) ++ DL.drop (z + 1) := by
        have h1 := c1_list_set_pref_at' (D := DL) (pref := (nodeMapLabTable (l131PinMap R)).take z)
          (i := z) (v := labCode ((l131PinMap R).lab ⟨z, hz⟩) - 1)
          (by simp [hL_len]; wr_omega) (by simp [DL]; wr_omega)
        rw [h1]; congr 1; rw [← hgetL, List.take_succ_eq_append_getElem]
      sep_step; subst c; rw [hgetC]
      sep_step
    · have hL_fin : (nodeMapLabTable (l131PinMap R)).take (l131PinMap R).F ++ DL.drop (l131PinMap R).F =
          nodeMapLabTable (l131PinMap R) := by simp [DL, hL_len]
      rw [hL_fin]
      sep_apply (l131FrameA_pull_buf R S pR pS buf rem)
      sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
      sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
      have hdesc_fold : Assn.list buf [pt.pT0, pt.pT1, pt.pT2, pt.pLab, pt.pLabC, (l131PinMap R).F,
          pt.pPO, pt.pPD, pt.pFace, pt.pBase, pt.pEC, pt.pIsN] =
          Assn.list buf (pt.desc (l131PinMap R).F) :=
        congrArg (Assn.list buf) (l131CylTables_desc_eq pt (l131PinMap R).F)
      sep_apply hdesc_fold
      sep_apply (l131RestA_unpack R S pR pS buf rem)
      have hFits := hF.fits
      have hF'_le' : (l131PinMap R).F ≤ R.map.F + 12 * R.cells.length := by rw [ptr_cap R]; exact hF'_le
      sep_step

end MinorDecomp.Wall
