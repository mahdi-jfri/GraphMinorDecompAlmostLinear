module

public import MinorDecomp.Wall.L131CylEmitFixed
import WordRAM.Sep.Tactic
import WordRAM.Sep.Bridge
import MinorDecomp.Wram.FastArithHook

/-!
# Cylinder-Words Emitter Driver for Piece c-4 of Lemma 13.1

This file implements and verifies the top-level Word-RAM emitter `l131CylEmit` for piece c-4 of the
cylinder-words program of Lemma 13.1 (`lem:wall-state`, Section 13) of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026).

Given the table descriptor `pTab` and live tables produced by `l131CylTables`
(`Wall/L131CylTables.lean`), together with `S.encode`, `R.encode`, `encodeCycles (List.ofFn C)`,
`Transaction.encode ⟨List.ofFn P⟩`, and the flattened `σ` edge masks `masks`, `l131CylEmit` writes
`encParts (l131CylPartsForm S R σ C P masks)` into `hp`, returning `hp + L` in linear time at most
`1000 * (l131CylEmitLen x + (l131PinMap R).F + 1)`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-! ## 1. Driver Procedure and Specification -/

/-- Driver procedure `l131CylEmit`: reads dimensions from `pS`, `pR`, and `pTab`, delegates fixed
parts 0–8 to `parts04P`/`parts58P`, emits cycles, paths, masks, and chords via
`pairFieldP`/`masksP`/`chordsP`, writes the final sentinel offset, and returns `hp + L`. -/
wram_def l131CylEmit
    (rendLenP parts04P parts58P pairFieldP masksP chordsP : ℕ)
    (pTab, pS, pR, pC, pP, pMask, σ, hp) {
  m := mem[pS + 1]
  f0 := mem[pR + 0]
  outer := mem[pR + 1 + 4 * f0]
  nC := mem[pR + 1 + 4 * f0 + 1]
  rLen := rendLenP(pR)
  ctr := mem[pR + rLen - 1]
  pFace := mem[pTab + 8]
  ctrFace := mem[pFace + ctr]
  pos := parts04P(pTab, pS, pR, σ, hp, m, nC, rLen)
  pos := parts58P(pTab, nC, outer, ctr, ctrFace, hp, pos)
  j := 9
  pos := pairFieldP(pC, σ, 0, hp, pos, hp, j)
  j := j + σ
  pos := pairFieldP(pC, σ, 1, hp, pos, hp, j)
  j := j + σ
  pos := pairFieldP(pP, σ, 0, hp, pos, hp, j)
  j := j + σ
  pos := pairFieldP(pP, σ, 1, hp, pos, hp, j)
  j := j + σ
  pos := masksP(pMask, σ, m, hp, pos, hp, j)
  j := j + σ
  pos := chordsP(pTab, nC, ctr, hp, pos, hp, j)
  j := j + nC
  mem[hp + j + 1] := pos
  res := hp + pos
  return res
}

/-- Specification of `l131CylEmit`.

* **Arguments:** `[x.pTab, x.pS, x.pR, x.pC, x.pP, x.pMask, x.σ, x.hp]`.
* **Precondition:** the table descriptor and live map/cell tables produced by `l131CylTablesSpec` at
  `x.pTab`, `S.encode` at `x.pS`, `R.encode` at `x.pR`, `encodeCycles (List.ofFn x.C)` at `x.pC`,
  `Transaction.encode ⟨List.ofFn x.P⟩` at `x.pP`, `List.flatten (List.ofFn x.masks)` at `x.pMask`
  (with every mask of length `x.S.graph.m`), `Assn.free x.hp (L + x.rem)`, and `l131CylEmitCost x`
  time credits, with `< 2 ^ w` address bounds.
* **Postcondition:** returns `x.hp + L`, keeps every input unchanged, writes
  `encParts (l131CylPartsForm x.S x.R x.σ x.C x.P x.masks)` at `x.hp`, and preserves
  `Assn.free (x.hp + L) x.rem`. -/
def l131CylEmitSpec (w : ℕ) : Spec L131CylEmitInput where
  pre := fun x args =>
    let M' := l131PinMap x.R
    let nC := x.R.cells.length
    let fP := fun k => (x.R.cells.getD k emptyCell).ports
    let pt := l131CylTabPtrs x.R x.S x.pTab
    let ps := l131CylPartsForm x.S x.R x.σ x.C x.P x.masks
    let L := (encParts ps).length
    ⌜args = [x.pTab, x.pS, x.pR, x.pC, x.pP, x.pMask, x.σ, x.hp] ∧
      (∀ i : Fin x.σ, (x.masks i).length = x.S.graph.m) ∧
      pt.Fits x.R x.S w ∧
      x.pTab + 12 < 2 ^ w ∧
      x.pS + x.S.encode.length < 2 ^ w ∧
      x.pR + x.R.encode.length < 2 ^ w ∧
      x.pC + (encodeCycles (List.ofFn x.C)).length < 2 ^ w ∧
      x.pP + (Transaction.encode ⟨List.ofFn x.P⟩).length < 2 ^ w ∧
      x.pMask + (List.flatten (List.ofFn x.masks)).length < 2 ^ w ∧
      x.hp + L + x.rem < 2 ^ w⌝ *
    Assn.list x.pTab (pt.desc M'.F) *
    Assn.list pt.pT0 (mapT0Table M'.toMap) *
    Assn.list pt.pT1 (mapT1Table M'.toMap) *
    Assn.list pt.pT2 (mapT2Table M'.toMap) *
    Assn.list pt.pLab (nodeMapLabTable M') *
    Assn.list pt.pLabC (List.ofFn fun z => labCode (M'.lab z)) *
    Assn.list pt.pPO (offsets nC fP) *
    Assn.list pt.pPD (x.R.cells.flatMap Cell.ports) *
    Assn.list pt.pFace (x.R.cells.map Cell.face) *
    Assn.list pt.pBase ((List.range nC).map (l131PinBase x.R)) *
    Assn.list x.pS x.S.encode *
    Assn.list x.pR x.R.encode *
    Assn.list x.pC (encodeCycles (List.ofFn x.C)) *
    Assn.list x.pP (Transaction.encode ⟨List.ofFn x.P⟩) *
    Assn.list x.pMask (List.flatten (List.ofFn x.masks)) *
    Assn.free x.hp (L + x.rem) *
    $ (l131CylEmitCost x : ℤ)
  post := fun x args ret =>
    let M' := l131PinMap x.R
    let nC := x.R.cells.length
    let fP := fun k => (x.R.cells.getD k emptyCell).ports
    let pt := l131CylTabPtrs x.R x.S x.pTab
    let ps := l131CylPartsForm x.S x.R x.σ x.C x.P x.masks
    let L := (encParts ps).length
    ⌜args = [x.pTab, x.pS, x.pR, x.pC, x.pP, x.pMask, x.σ, x.hp] ∧ ret = x.hp + L⌝ *
    Assn.list x.pTab (pt.desc M'.F) *
    Assn.list pt.pT0 (mapT0Table M'.toMap) *
    Assn.list pt.pT1 (mapT1Table M'.toMap) *
    Assn.list pt.pT2 (mapT2Table M'.toMap) *
    Assn.list pt.pLab (nodeMapLabTable M') *
    Assn.list pt.pLabC (List.ofFn fun z => labCode (M'.lab z)) *
    Assn.list pt.pPO (offsets nC fP) *
    Assn.list pt.pPD (x.R.cells.flatMap Cell.ports) *
    Assn.list pt.pFace (x.R.cells.map Cell.face) *
    Assn.list pt.pBase ((List.range nC).map (l131PinBase x.R)) *
    Assn.list x.pS x.S.encode *
    Assn.list x.pR x.R.encode *
    Assn.list x.pC (encodeCycles (List.ofFn x.C)) *
    Assn.list x.pP (Transaction.encode ⟨List.ofFn x.P⟩) *
    Assn.list x.pMask (List.flatten (List.ofFn x.masks)) *
    Assn.list x.hp (encParts ps) *
    Assn.free (x.hp + L) x.rem

end

/-! ## 2. Abstract Parts Bundle, Cost Budget, and Frame Definitions -/

private structure L131PartsFacts (x : L131CylEmitInput) (ps : List (List ℕ)) : Prop where
  hlen : ps.length = 9 + 5 * x.σ + x.R.cells.length
  hL_ge : 23 + 5 * x.σ + x.R.cells.length ≤ (encParts ps).length
  hp0 : ps.getD 0 [] = [x.σ, x.σ, x.R.cells.length]
  hp1 : ps.getD 1 [] = x.S.graph.encode
  hp2 : ps.getD 2 [] = x.S.sites
  hp3 : ps.getD 3 [] = x.R.encode
  hp4 : ps.getD 4 [] = (l131PinMap x.R).encode
  hp5 : ps.getD 5 [] = [x.R.outer, (x.R.cells.getD x.R.center emptyCell).face]
  hp6 : ps.getD 6 [] = List.ofFn (fun i : Fin x.R.cells.length => l131PinShrunk x.R false i)
  hp7 : ps.getD 7 [] = List.ofFn (fun i : Fin x.R.cells.length => l131PinShrunk x.R true i)
  hp8 : ps.getD 8 [] = List.replicate x.R.cells.length 0
  hbCv : ∀ i (hi : i < x.σ), ps.getD (9 + i) [] = (x.C ⟨i, hi⟩).verts
  hbCe : ∀ i (hi : i < x.σ), ps.getD (9 + x.σ + i) [] = (x.C ⟨i, hi⟩).edges
  hbPv : ∀ i (hi : i < x.σ), ps.getD (9 + 2 * x.σ + i) [] = (x.P ⟨i, hi⟩).verts
  hbPe : ∀ i (hi : i < x.σ), ps.getD (9 + 3 * x.σ + i) [] = (x.P ⟨i, hi⟩).edges
  hbM : ∀ i : Fin x.σ, ps.getD (9 + 4 * x.σ + i.1) [] = x.masks i
  hbCh : ∀ i : Fin x.R.cells.length, ps.getD (9 + 5 * x.σ + i.1) [] = l131PinChordWords x.R i

private lemma l131CylPartsForm_facts (x : L131CylEmitInput) :
    L131PartsFacts x (l131CylPartsForm x.S x.R x.σ x.C x.P x.masks) := by
  let nC := x.R.cells.length
  let l0 : List (List ℕ) :=
    [[x.σ, x.σ, nC], x.S.graph.encode, x.S.sites, x.R.encode, (l131PinMap x.R).encode,
     [x.R.outer, (x.R.cells.getD x.R.center emptyCell).face],
     List.ofFn (fun i : Fin nC => l131PinShrunk x.R false i),
     List.ofFn (fun i : Fin nC => l131PinShrunk x.R true i),
     List.replicate nC 0]
  let l1 := List.ofFn (fun i => (x.C i).verts)
  let l2 := List.ofFn (fun i => (x.C i).edges)
  let l3 := List.ofFn (fun k => (x.P k).verts)
  let l4 := List.ofFn (fun k => (x.P k).edges)
  let l5 := List.ofFn x.masks
  let l6 := List.ofFn (fun i : Fin nC => l131PinChordWords x.R i)
  have hps : l131CylPartsForm x.S x.R x.σ x.C x.P x.masks = l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 := rfl
  have hl0 : l0.length = 9 := rfl
  have hl1 : l1.length = x.σ := List.length_ofFn
  have hl2 : l2.length = x.σ := List.length_ofFn
  have hl3 : l3.length = x.σ := List.length_ofFn
  have hl4 : l4.length = x.σ := List.length_ofFn
  have hl5 : l5.length = x.σ := List.length_ofFn
  have hl6 : l6.length = nC := List.length_ofFn
  have hlen : (l131CylPartsForm x.S x.R x.σ x.C x.P x.masks).length = 9 + 5 * x.σ + nC :=
    l131CylPartsForm_length x.S x.R x.σ x.C x.P x.masks
  have hpref : ∀ j (hj : j < 9), (l131CylPartsForm x.S x.R x.σ x.C x.P x.masks).getD j [] = l0[j]'(by wr_omega) := by
    intro j hj
    rw [List.getD_eq_getElem _ [] (by wr_omega)]
    simp only [hps, List.append_assoc]
    rw [List.getElem_append_left (by wr_omega)]
  refine ⟨hlen, l131CylPartsForm_encParts_ge x.S x.R x.σ x.C x.P x.masks,
    hpref 0 (by wr_omega), hpref 1 (by wr_omega), hpref 2 (by wr_omega), hpref 3 (by wr_omega),
    hpref 4 (by wr_omega), hpref 5 (by wr_omega), hpref 6 (by wr_omega), hpref 7 (by wr_omega),
    hpref 8 (by wr_omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [List.getD_eq_getElem _ [] (by wr_omega)]
    simp only [hps, List.append_assoc]
    rw [List.getElem_append_right (by wr_omega), List.getElem_append_left (by wr_omega)]
    simp [l1, hl0]
  · intro i hi
    rw [List.getD_eq_getElem _ [] (by wr_omega)]
    have hsp : l131CylPartsForm x.S x.R x.σ x.C x.P x.masks =
        (l0 ++ l1) ++ (l2 ++ (l3 ++ l4 ++ l5 ++ l6)) := by simp [hps, List.append_assoc]
    simp only [hsp]
    rw [List.getElem_append_right (by simp [hl0, hl1]),
        List.getElem_append_left (by simp [hl0, hl1, hl2]; wr_omega)]
    simp [l2, hl0, hl1]
  · intro i hi
    rw [List.getD_eq_getElem _ [] (by wr_omega)]
    have hsp : l131CylPartsForm x.S x.R x.σ x.C x.P x.masks =
        (l0 ++ l1 ++ l2) ++ (l3 ++ (l4 ++ l5 ++ l6)) := by simp [hps, List.append_assoc]
    simp only [hsp]
    rw [List.getElem_append_right (by simp [hl0, hl1, hl2]; wr_omega),
        List.getElem_append_left (by simp [hl0, hl1, hl2, hl3]; wr_omega)]
    simp only [l3, List.getElem_ofFn, List.length_append, hl0, hl1, hl2]
    congr 2; apply Fin.ext; dsimp only; wr_omega
  · intro i hi
    rw [List.getD_eq_getElem _ [] (by wr_omega)]
    have hsp : l131CylPartsForm x.S x.R x.σ x.C x.P x.masks =
        (l0 ++ l1 ++ l2 ++ l3) ++ (l4 ++ (l5 ++ l6)) := by simp [hps, List.append_assoc]
    simp only [hsp]
    rw [List.getElem_append_right (by simp [hl0, hl1, hl2, hl3]; wr_omega),
        List.getElem_append_left (by simp [hl0, hl1, hl2, hl3, hl4]; wr_omega)]
    simp only [l4, List.getElem_ofFn, List.length_append, hl0, hl1, hl2, hl3]
    congr 2; apply Fin.ext; dsimp only; wr_omega
  · intro i
    rw [List.getD_eq_getElem _ [] (by wr_omega)]
    have hsp : l131CylPartsForm x.S x.R x.σ x.C x.P x.masks =
        (l0 ++ l1 ++ l2 ++ l3 ++ l4) ++ (l5 ++ l6) := by simp [hps, List.append_assoc]
    simp only [hsp]
    rw [List.getElem_append_right (by simp [hl0, hl1, hl2, hl3, hl4]; wr_omega),
        List.getElem_append_left (by simp [hl0, hl1, hl2, hl3, hl4, hl5]; wr_omega)]
    simp only [l5, List.getElem_ofFn, List.length_append, hl0, hl1, hl2, hl3, hl4]
    congr 1; apply Fin.ext; dsimp only; wr_omega
  · intro i
    rw [List.getD_eq_getElem _ [] (by wr_omega)]
    have hsp : l131CylPartsForm x.S x.R x.σ x.C x.P x.masks =
        (l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5) ++ l6 := by simp [hps, List.append_assoc]
    simp only [hsp]
    rw [List.getElem_append_right (by simp [hl0, hl1, hl2, hl3, hl4, hl5]; wr_omega)]
    simp only [l6, List.getElem_ofFn, List.length_append, hl0, hl1, hl2, hl3, hl4, hl5]
    congr 1; apply Fin.ext; dsimp only; wr_omega

private structure L131EmitFits (x : L131CylEmitInput) (ps : List (List ℕ)) (w : ℕ) : Prop where
  hm : ∀ i : Fin x.σ, (x.masks i).length = x.S.graph.m
  hpt : (l131CylTabPtrs x.R x.S x.pTab).Fits x.R x.S w
  hpTab : x.pTab + 12 < 2 ^ w
  hpS : x.pS + x.S.encode.length < 2 ^ w
  hpR : x.pR + x.R.encode.length < 2 ^ w
  hpC : x.pC + (encodeCycles (List.ofFn x.C)).length < 2 ^ w
  hpP : x.pP + (Transaction.encode ⟨List.ofFn x.P⟩).length < 2 ^ w
  hpMask : x.pMask + (List.flatten (List.ofFn x.masks)).length < 2 ^ w
  hhp : x.hp + (encParts ps).length + x.rem < 2 ^ w

private def l131EmitMapTabs (R : Rendition) (pt : L131CylTabPtrs) : Assn :=
  let M' := l131PinMap R
  Assn.list pt.pT0 (mapT0Table M'.toMap) *
  Assn.list pt.pT1 (mapT1Table M'.toMap) *
  Assn.list pt.pT2 (mapT2Table M'.toMap) *
  Assn.list pt.pLabC (List.ofFn fun z => labCode (M'.lab z))

private def l131EmitCellCore (R : Rendition) (pt : L131CylTabPtrs) : Assn :=
  let nC := R.cells.length
  let fP := fun k => (R.cells.getD k emptyCell).ports
  Assn.list pt.pPO (offsets nC fP) *
  Assn.list pt.pBase ((List.range nC).map (l131PinBase R))

private def l131EmitCellRest (R : Rendition) (pt : L131CylTabPtrs) : Assn :=
  let M' := l131PinMap R
  Assn.list pt.pPD (R.cells.flatMap Cell.ports) *
  Assn.list pt.pLab (nodeMapLabTable M')

private def l131EmitBulkIn (x : L131CylEmitInput) : Assn :=
  Assn.list x.pC (encodeCycles (List.ofFn x.C)) *
  Assn.list x.pP (Transaction.encode ⟨List.ofFn x.P⟩) *
  Assn.list x.pMask (List.flatten (List.ofFn x.masks))

private def l131EmitFixedIn (x : L131CylEmitInput) : Assn :=
  Assn.list x.pS x.S.encode * Assn.list x.pR x.R.encode

private lemma l131Emit_cost_budget (x : L131CylEmitInput)
    (hm : ∀ i : Fin x.σ, (x.masks i).length = x.S.graph.m) :
    let nC := x.R.cells.length
    let encC := (encodeCycles (List.ofFn x.C)).length
    let encP := (Transaction.encode ⟨List.ofFn x.P⟩).length
    l131RendLenCost nC +
      l131EmitParts0to4Cost x.S x.R +
      l131EmitParts5to8Cost nC +
      2 * l131EmitPairItemsFieldCost encC x.σ +
      2 * l131EmitPairItemsFieldCost encP x.σ +
      l131EmitMasksCost x.σ x.S.graph.m +
      l131EmitChordsCost nC + 400 ≤ l131CylEmitCost x := by
  intro nC encC encP
  dsimp only [l131RendLenCost, l131EmitParts0to4Cost, l131EmitParts5to8Cost, l131EmitCopyCost,
    l131EmitNodeMapCodesCost, l131EmitShrunkCost, l131EmitPairItemsFieldCost, l131EmitMasksCost,
    l131EmitChordsCost, l131CylEmitCost, l131CylEmitLen]
  have hS_len : x.S.encode.length = 3 + 2 * x.S.graph.m + x.S.sites.length :=
    society_encode_length x.S
  have hR_len : 4 * nC + 4 ≤ x.R.encode.length := by
    have h1 := rendition_encode_length x.R
    have h2 := rendition_cells_encode_length x.R
    wr_omega
  have hM_len : (List.flatten (List.ofFn x.masks)).length = x.σ * x.S.graph.m :=
    flatten_ofFn_masks_length x.masks hm
  have hEncC_ge : 2 * x.σ + 1 ≤ encC := by
    have hlen : ∀ l : List Cycle, 2 * l.length + 1 ≤ (encodeCycles l).length := by
      intro l; unfold encodeCycles; rw [List.length_cons]
      induction l with
      | nil => simp
      | cons c cs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Cycle.encode, encList] at ih ⊢
        wr_omega
    simpa [encC, List.length_ofFn] using hlen (List.ofFn x.C)
  have hP_ge : 1 ≤ encP := by simp [encP, Transaction.encode]
  have hmask_mul : (35 * x.S.graph.m + 90) * x.σ = 35 * (x.σ * x.S.graph.m) + 90 * x.σ := by ring
  dsimp only [encC, encP] at hEncC_ge hP_ge ⊢
  rw [hmask_mul, ← hM_len]
  wr_omega

private def l131CylEmitAuxSpec (w : ℕ) : Spec (L131CylEmitInput × List (List ℕ)) where
  pre := fun (x, ps) args =>
    let M' := l131PinMap x.R
    let nC := x.R.cells.length
    let fP := fun k => (x.R.cells.getD k emptyCell).ports
    let pt := l131CylTabPtrs x.R x.S x.pTab
    let L := (encParts ps).length
    ⌜L131PartsFacts x ps⌝ *
    (⌜args = [x.pTab, x.pS, x.pR, x.pC, x.pP, x.pMask, x.σ, x.hp] ∧
      (∀ i : Fin x.σ, (x.masks i).length = x.S.graph.m) ∧
      pt.Fits x.R x.S w ∧
      x.pTab + 12 < 2 ^ w ∧
      x.pS + x.S.encode.length < 2 ^ w ∧
      x.pR + x.R.encode.length < 2 ^ w ∧
      x.pC + (encodeCycles (List.ofFn x.C)).length < 2 ^ w ∧
      x.pP + (Transaction.encode ⟨List.ofFn x.P⟩).length < 2 ^ w ∧
      x.pMask + (List.flatten (List.ofFn x.masks)).length < 2 ^ w ∧
      x.hp + L + x.rem < 2 ^ w⌝ *
    Assn.list x.pTab (pt.desc M'.F) *
    Assn.list pt.pT0 (mapT0Table M'.toMap) *
    Assn.list pt.pT1 (mapT1Table M'.toMap) *
    Assn.list pt.pT2 (mapT2Table M'.toMap) *
    Assn.list pt.pLab (nodeMapLabTable M') *
    Assn.list pt.pLabC (List.ofFn fun z => labCode (M'.lab z)) *
    Assn.list pt.pPO (offsets nC fP) *
    Assn.list pt.pPD (x.R.cells.flatMap Cell.ports) *
    Assn.list pt.pFace (x.R.cells.map Cell.face) *
    Assn.list pt.pBase ((List.range nC).map (l131PinBase x.R)) *
    Assn.list x.pS x.S.encode *
    Assn.list x.pR x.R.encode *
    Assn.list x.pC (encodeCycles (List.ofFn x.C)) *
    Assn.list x.pP (Transaction.encode ⟨List.ofFn x.P⟩) *
    Assn.list x.pMask (List.flatten (List.ofFn x.masks)) *
    Assn.free x.hp (L + x.rem) *
    $ (l131CylEmitCost x : ℤ))
  post := fun (x, ps) args ret =>
    let M' := l131PinMap x.R
    let nC := x.R.cells.length
    let fP := fun k => (x.R.cells.getD k emptyCell).ports
    let pt := l131CylTabPtrs x.R x.S x.pTab
    let L := (encParts ps).length
    ⌜args = [x.pTab, x.pS, x.pR, x.pC, x.pP, x.pMask, x.σ, x.hp] ∧ ret = x.hp + L⌝ *
    Assn.list x.pTab (pt.desc M'.F) *
    Assn.list pt.pT0 (mapT0Table M'.toMap) *
    Assn.list pt.pT1 (mapT1Table M'.toMap) *
    Assn.list pt.pT2 (mapT2Table M'.toMap) *
    Assn.list pt.pLab (nodeMapLabTable M') *
    Assn.list pt.pLabC (List.ofFn fun z => labCode (M'.lab z)) *
    Assn.list pt.pPO (offsets nC fP) *
    Assn.list pt.pPD (x.R.cells.flatMap Cell.ports) *
    Assn.list pt.pFace (x.R.cells.map Cell.face) *
    Assn.list pt.pBase ((List.range nC).map (l131PinBase x.R)) *
    Assn.list x.pS x.S.encode *
    Assn.list x.pR x.R.encode *
    Assn.list x.pC (encodeCycles (List.ofFn x.C)) *
    Assn.list x.pP (Transaction.encode ⟨List.ofFn x.P⟩) *
    Assn.list x.pMask (List.flatten (List.ofFn x.masks)) *
    Assn.list x.hp (encParts ps) *
    Assn.free (x.hp + L) x.rem

attribute [local irreducible]
  l131EmitMapTabs l131EmitCellCore l131EmitCellRest l131EmitBulkIn l131EmitFixedIn

/-! ## 3. Verification of `l131CylEmit` -/

set_option maxHeartbeats 400000 in
private theorem l131CylEmit_meets_aux {w : ℕ} {p : Program}
    {f rendLenP parts04P parts58P pairFieldP masksP chordsP : ℕ}
    (hp : p.procs[f]? = some (l131CylEmit rendLenP parts04P parts58P pairFieldP masksP chordsP))
    (hRendLen : Meets w p rendLenP ((l131RendLenSpec w).withCost fun R _ => l131RendLenCost R.cells.length))
    (hParts04 : Meets w p parts04P ((l131EmitParts0to4Spec w).withCost fun x _ => l131EmitParts0to4Cost x.1 x.2.1))
    (hParts58 : Meets w p parts58P ((l131EmitParts5to8Spec w).withCost fun x _ => l131EmitParts5to8Cost x.2.1.cells.length))
    (hPair : Meets w p pairFieldP ((l131EmitPairItemsFieldSpec w).withCost fun x _ =>
      l131EmitPairItemsFieldCost (l131PairEnc x.1).length x.1.length))
    (hMasks : Meets w p masksP ((l131EmitMasksSpec w).withCost fun x _ => l131EmitMasksCost x.1 x.2.2.1))
    (hChords : Meets w p chordsP ((l131EmitChordsSpec w).withCost fun x _ => l131EmitChordsCost x.2.1.cells.length)) :
    Meets w p f (l131CylEmitAuxSpec w) := by
  sep_enter ⟨x, ps⟩ with hPF hm hptFits hpTab hpS hpR hpC hpP hpMask hhp
  have hFits : L131EmitFits x ps w := ⟨hm, hptFits, hpTab, hpS, hpR, hpC, hpP, hpMask, hhp⟩
  clear hm hptFits hpTab hpS hpR hpC hpP hpMask hhp
  let pt := l131CylTabPtrs x.R x.S x.pTab
  let M' := l131PinMap x.R
  let nC := x.R.cells.length
  let fP := fun k => (x.R.cells.getD k emptyCell).ports
  let L := (encParts ps).length
  have hps_len : ps.length = 9 + 5 * x.σ + nC := hPF.hlen
  have hL_ge : 23 + 5 * x.σ + nC ≤ L := hPF.hL_ge
  have hhp_w : x.hp + L + x.rem < 2 ^ w := hFits.hhp
  have hw23 : 23 < 2 ^ w := by wr_omega
  have hw12 : 12 < 2 ^ w := by wr_omega
  have hw4 : 4 < 2 ^ w := by wr_omega
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hFoldInit :
      Assn.list pt.pLab (nodeMapLabTable M') * Assn.list pt.pPO (offsets nC fP) *
      Assn.list pt.pPD (x.R.cells.flatMap Cell.ports) *
      Assn.list pt.pBase ((List.range nC).map (l131PinBase x.R)) *
      Assn.list x.pC (encodeCycles (List.ofFn x.C)) *
      Assn.list x.pP (Transaction.encode ⟨List.ofFn x.P⟩) *
      Assn.list x.pMask (List.flatten (List.ofFn x.masks)) =
      l131EmitCellCore x.R pt * l131EmitCellRest x.R pt * l131EmitBulkIn x := by
    unfold l131EmitCellCore l131EmitCellRest l131EmitBulkIn; dsimp only; ac_rfl
  sep_apply hFoldInit
  -- Preamble reads from pS, pR, pTab
  have hS_len := society_encode_length x.S
  have hS_m : x.S.encode[1]'(by wr_omega) = x.S.graph.m := society_encode_getElem_one x.S
  obtain ⟨hRlen, hF0_get, _, hOuter_get, hnC_get, hCtr_get⟩ := rendition_encode_map_getElem x.R
  have hOuter_get' : x.R.encode[4 * x.R.map.F + 1]'(by wr_omega) = x.R.outer := by
    convert hOuter_get using 2; wr_omega
  have hnC_get' : x.R.encode[4 * x.R.map.F + 2]'(by wr_omega) = x.R.cells.length := by
    convert hnC_get using 2; wr_omega
  have hCtr_lt : x.R.center < nC := x.hCyl.1
  have hCtrFace : (x.R.cells.map Cell.face)[x.R.center]'(by simp; exact hCtr_lt) =
      (x.R.cells.getD x.R.center emptyCell).face := by
    rw [List.getElem_map, List.getD_eq_getElem _ _ hCtr_lt]
  have hCtr_idx : x.R.encode.length - 1 = 1 + 4 * x.R.map.F + 2 + (x.R.cells.flatMap Cell.encode).length := by
    wr_omega
  have hCtr_get' : x.R.encode[x.R.encode.length - 1]'(by wr_omega) = x.R.center := by
    simp only [hCtr_idx]; exact hCtr_get
  have hdesc_l : ((l131CylTabPtrs x.R x.S x.pTab).desc (l131PinMap x.R).F).length = 12 := rfl
  have hdesc8 : ((l131CylTabPtrs x.R x.S x.pTab).desc (l131PinMap x.R).F)[8]'(by wr_omega) = pt.pFace := rfl
  have hFace_l : (x.R.cells.map Cell.face).length = x.R.cells.length := by simp
  have hpS_w : x.pS + x.S.encode.length < 2 ^ w := hFits.hpS
  have hpR_w : x.pR + x.R.encode.length < 2 ^ w := hFits.hpR
  have hpTab_w : x.pTab + 12 < 2 ^ w := hFits.hpTab
  have hpFace_w : pt.pFace + nC < 2 ^ w := hFits.hpt.2.2.2.2.2.2.2.1
  have hInitBuf := assn_encParts_init x.hp ps x.rem
  sep_apply hInitBuf
  sep_step; subst m; rw [hS_m]
  sep_step; subst f0; rw [hF0_get]
  sep_step; subst outer; rw [hOuter_get']
  sep_step; subst nC_1; rw [hnC_get']
  sep_step from x.R
  subst rLen
  sep_step; subst ctr; rw [hCtr_get']
  sep_step; subst pFace; rw [hdesc8]
  sep_step; subst ctrFace; rw [hCtrFace]
  clear hS_len hS_m hRlen hF0_get hOuter_get hOuter_get' hnC_get hnC_get' hCtr_get hCtr_get'
    hCtr_idx hCtrFace hdesc_l hdesc8 hFace_l hpFace_w hInitBuf
  -- Parts 0..4
  have hp0 := hPF.hp0; have hp1 := hPF.hp1; have hp2 := hPF.hp2
  have hp3 := hPF.hp3; have hp4 := hPF.hp4; have hpt := hFits.hpt
  sep_step from (x.S, x.R, x.σ, pt, ps)
  clear hp0 hp1 hp2 hp3 hp4
  -- Fold pT0..pLabC and pS, pR while we emit parts 5..8 and bulk parts
  have hFoldMapFix :
      Assn.list pt.pT0 (mapT0Table M'.toMap) * Assn.list pt.pT1 (mapT1Table M'.toMap) *
      Assn.list pt.pT2 (mapT2Table M'.toMap) *
      Assn.list pt.pLabC (List.ofFn fun z => labCode (M'.lab z)) *
      Assn.list x.pS x.S.encode * Assn.list x.pR x.R.encode =
      l131EmitMapTabs x.R pt * l131EmitFixedIn x := by
    unfold l131EmitMapTabs l131EmitFixedIn; dsimp only; ac_rfl
  sep_apply hFoldMapFix
  -- Parts 5..8
  have hUnfoldCore : l131EmitCellCore x.R pt =
      Assn.list pt.pPO (offsets nC fP) * Assn.list pt.pBase ((List.range nC).map (l131PinBase x.R)) := by
    unfold l131EmitCellCore; rfl
  sep_apply hUnfoldCore
  have hxR := x.hR; have hxCyl := x.hCyl
  have hp5 := hPF.hp5; have hp6 := hPF.hp6; have hp7 := hPF.hp7; have hp8 := hPF.hp8
  sep_step from (x.S, x.R, pt, ps)
  clear hp5 hp6 hp7 hp8
  sep_apply hUnfoldCore.symm
  -- Bulk parts 9 .. 9 + 5σ - 1
  let xsC : List (List ℕ × List ℕ) := List.ofFn fun i => ((x.C i).verts, (x.C i).edges)
  let xsP : List (List ℕ × List ℕ) := List.ofFn fun k => ((x.P k).verts, (x.P k).edges)
  have hxsC_len : xsC.length = x.σ := List.length_ofFn
  have hxsP_len : xsP.length = x.σ := List.length_ofFn
  have hEncC : encodeCycles (List.ofFn x.C) = l131PairEnc xsC := encodeCycles_eq_l131PairEnc x.σ x.C
  have hEncP : Transaction.encode ⟨List.ofFn x.P⟩ = l131PairEnc xsP :=
    transaction_encode_eq_l131PairEnc x.σ x.P
  have hUnfoldBulk : l131EmitBulkIn x =
      Assn.list x.pC (l131PairEnc xsC) * Assn.list x.pP (l131PairEnc xsP) *
      Assn.list x.pMask (List.flatten (List.ofFn x.masks)) := by
    unfold l131EmitBulkIn; rw [hEncC, hEncP]
  have hpC_w : x.pC + (l131PairEnc xsC).length < 2 ^ w := by rw [← hEncC]; exact hFits.hpC
  have hpP_w : x.pP + (l131PairEnc xsP).length < 2 ^ w := by rw [← hEncP]; exact hFits.hpP
  have hpMask_w : x.pMask + x.σ * x.S.graph.m < 2 ^ w := by
    rw [← flatten_ofFn_masks_length x.masks hFits.hm]; exact hFits.hpMask
  sep_apply hUnfoldBulk
  sep_step
  -- C.verts (j = 9)
  have hCv : ∀ i (hi : i < xsC.length), ps.getD (9 + i) [] = if false then (xsC[i]'hi).2 else (xsC[i]'hi).1 := by
    intro i hi; simp only [xsC, List.getElem_ofFn, Bool.false_eq_true, ↓reduceIte]; exact hPF.hbCv i (by wr_omega)
  sep_step from (xsC, false, ps, 9)
  subst pos; rw [hxsC_len]
  clear hCv
  sep_step; (try subst j)
  -- C.edges (j = 9 + σ)
  have hCe : ∀ i (hi : i < xsC.length), ps.getD (9 + x.σ + i) [] = if true then (xsC[i]'hi).2 else (xsC[i]'hi).1 := by
    intro i hi; simp only [xsC, List.getElem_ofFn, ↓reduceIte]; exact hPF.hbCe i (by wr_omega)
  sep_step from (xsC, true, ps, 9 + x.σ)
  subst pos; rw [hxsC_len]
  clear hCe
  sep_step; (try subst j)
  rw [show 9 + x.σ + x.σ = 9 + 2 * x.σ by wr_omega]
  -- P.verts (j = 9 + 2σ)
  have hPv : ∀ i (hi : i < xsP.length), ps.getD (9 + 2 * x.σ + i) [] = if false then (xsP[i]'hi).2 else (xsP[i]'hi).1 := by
    intro i hi; simp only [xsP, List.getElem_ofFn, Bool.false_eq_true, ↓reduceIte]; exact hPF.hbPv i (by wr_omega)
  sep_step from (xsP, false, ps, 9 + 2 * x.σ)
  subst pos; rw [hxsP_len]
  clear hPv
  sep_step; (try subst j)
  rw [show 9 + 2 * x.σ + x.σ = 9 + 3 * x.σ by wr_omega]
  -- P.edges (j = 9 + 3σ)
  have hPe : ∀ i (hi : i < xsP.length), ps.getD (9 + 3 * x.σ + i) [] = if true then (xsP[i]'hi).2 else (xsP[i]'hi).1 := by
    intro i hi; simp only [xsP, List.getElem_ofFn, ↓reduceIte]; exact hPF.hbPe i (by wr_omega)
  sep_step from (xsP, true, ps, 9 + 3 * x.σ)
  subst pos; rw [hxsP_len]
  clear hPe
  sep_step; (try subst j)
  rw [show 9 + 3 * x.σ + x.σ = 9 + 4 * x.σ by wr_omega]
  -- Masks (j = 9 + 4σ)
  have hm := hFits.hm; have hM := hPF.hbM
  sep_step from (⟨x.σ, x.masks, x.S.graph.m, ps, 9 + 4 * x.σ⟩ :
      Σ σ : ℕ, (Fin σ → List ℕ) × ℕ × List (List ℕ) × ℕ)
  subst pos
  clear hM
  sep_step; (try subst j)
  rw [show 9 + 4 * x.σ + x.σ = 9 + 5 * x.σ by wr_omega]
  sep_apply hUnfoldBulk.symm
  -- Chords (j = 9 + 5σ)
  have hUnfoldCellRest : l131EmitCellRest x.R pt =
      Assn.list pt.pPD (x.R.cells.flatMap Cell.ports) * Assn.list pt.pLab (nodeMapLabTable M') := by
    unfold l131EmitCellRest; rfl
  sep_apply hUnfoldCore; sep_apply hUnfoldCellRest
  have hCh := hPF.hbCh
  sep_step from (x.S, x.R, pt, ps, 9 + 5 * x.σ)
  subst pos
  clear hCh
  sep_step; (try subst j)
  -- Final sentinel slot
  have hfin_j : 9 + 5 * x.σ + x.R.cells.length = ps.length := hps_len.symm
  rw [hfin_j]
  have hhdr_fin : (l131EncHdrPref ps ps.length).length = ps.length + 2 := l131EncHdrPref_length ps (Nat.le_succ _)
  have hfin_hdr : (l131EncHdrPref ps ps.length).set (ps.length + 1) (partStart ps ps.length) =
      l131EncHdrPref ps (ps.length + 1) := l131EncHdrPref_set_step ps le_rfl
  have hfin_pos : partStart ps ps.length = L := partStart_full ps
  sep_step; rw [hfin_hdr]
  have hFinish := assn_encParts_finish x.hp ps
  sep_apply hFinish
  rw [hfin_pos]
  -- Unfold frame bundles to match postcondition
  have hUnfoldAll :
      l131EmitFixedIn x * l131EmitMapTabs x.R pt * l131EmitBulkIn x =
      Assn.list x.pS x.S.encode * Assn.list x.pR x.R.encode *
      Assn.list pt.pT0 (mapT0Table M'.toMap) * Assn.list pt.pT1 (mapT1Table M'.toMap) *
      Assn.list pt.pT2 (mapT2Table M'.toMap) *
      Assn.list pt.pLabC (List.ofFn fun z => labCode (M'.lab z)) *
      Assn.list x.pC (encodeCycles (List.ofFn x.C)) *
      Assn.list x.pP (Transaction.encode ⟨List.ofFn x.P⟩) *
      Assn.list x.pMask (List.flatten (List.ofFn x.masks)) := by
    unfold l131EmitFixedIn l131EmitMapTabs l131EmitBulkIn; dsimp only; ac_rfl
  sep_apply hUnfoldAll
  sep_step
  sep_step
  · have hbud := l131Emit_cost_budget x hm
    dsimp only [nC, xsC, xsP] at hbud ⊢
    rw [← hEncC, ← hEncP]
    wr_omega

/-- `l131CylEmit` meets `l131CylEmitSpec`. -/
public theorem l131CylEmit_meets {w : ℕ} {p : Program}
    {f rendLenP parts04P parts58P pairFieldP masksP chordsP : ℕ}
    (hp : p.procs[f]? = some (l131CylEmit rendLenP parts04P parts58P pairFieldP masksP chordsP))
    (hRendLen : Meets w p rendLenP ((l131RendLenSpec w).withCost fun R _ => l131RendLenCost R.cells.length))
    (hParts04 : Meets w p parts04P ((l131EmitParts0to4Spec w).withCost fun x _ => l131EmitParts0to4Cost x.1 x.2.1))
    (hParts58 : Meets w p parts58P ((l131EmitParts5to8Spec w).withCost fun x _ => l131EmitParts5to8Cost x.2.1.cells.length))
    (hPair : Meets w p pairFieldP ((l131EmitPairItemsFieldSpec w).withCost fun x _ =>
      l131EmitPairItemsFieldCost (l131PairEnc x.1).length x.1.length))
    (hMasks : Meets w p masksP ((l131EmitMasksSpec w).withCost fun x _ => l131EmitMasksCost x.1 x.2.2.1))
    (hChords : Meets w p chordsP ((l131EmitChordsSpec w).withCost fun x _ => l131EmitChordsCost x.2.1.cells.length)) :
    Meets w p f (l131CylEmitSpec w) :=
  Meets.weaken (l131CylEmit_meets_aux hp hRendLen hParts04 hParts58 hPair hMasks hChords)
    fun x _ _ _ _ _ hpre =>
      ⟨(x, l131CylPartsForm x.S x.R x.σ x.C x.P x.masks),
       Assn.pure_mul_apply.mpr ⟨l131CylPartsForm_facts x, hpre⟩,
       fun _ => Assn.le_mul_gc _⟩

end MinorDecomp.Wall
