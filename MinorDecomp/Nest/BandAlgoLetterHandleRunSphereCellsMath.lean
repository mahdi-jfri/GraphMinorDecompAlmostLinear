/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereCellsA
public import MinorDecomp.Nest.BandAlgoGlueMap

/-!
# Stage (d), Part 3b (Math): Sphere Cell Collector Data, Layout, and Block Lemmas
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Input index for `lhRunSphereCells`. -/
structure LhRunSphCellsInput where
  srcA : LhRunSphSrcCells
  srcR0 : LhRunSphSrcCells
  srcR1 : LhRunSphSrcCells
  ptA : LhRunSphSrcPtrs
  ptR0 : LhRunSphSrcPtrs
  ptR1 : LhRunSphSrcPtrs
  sidePtrs : List ℕ
  mpPtrs : List ℕ
  sides : List (List ℕ)
  mps : List (List ℕ)
  mG : ℕ
  rem : ℕ

/-- Source cell table for piece index `i < 8` (`[A, R1, A, R0, A, R1, A, R0]`). -/
def lhRunSphSrcAt (x : LhRunSphCellsInput) (i : ℕ) : LhRunSphSrcCells :=
  if i % 2 = 0 then x.srcA else if i % 4 = 1 then x.srcR1 else x.srcR0

/-- Source pointer record for piece index `i < 8`. -/
def lhRunSphPtAt (x : LhRunSphCellsInput) (i : ℕ) : LhRunSphSrcPtrs :=
  if i % 2 = 0 then x.ptA else if i % 4 = 1 then x.ptR1 else x.ptR0

/-- Accumulated piece-cell records after processing the first `k` pieces (`0 ≤ k ≤ 8`). -/
def lhRunSphCellsRecsPref (x : LhRunSphCellsInput) : ℕ → List (Cell × ℕ × ℕ × List ℕ)
  | 0 => []
  | k + 1 =>
    let s := lhRunSphSrcAt x k
    lcPieceRecPref (lhRunSphCellsRecsPref x k) s.cells s.fAs s.fBs
      (x.sides.getD k []) (x.mps.getD k []) s.srcCh s.cells.length

/-- Full accumulated piece-cell records across all 8 pieces. -/
def lhRunSphCellsRecs (x : LhRunSphCellsInput) : List (Cell × ℕ × ℕ × List ℕ) :=
  lhRunSphCellsRecsPref x 8

/-- Capacity upper bounds for the 8-piece cell collector. -/
def lhRunSphCapN (x : LhRunSphCellsInput) : ℕ :=
  4 * x.srcA.cells.length + 2 * x.srcR0.cells.length + 2 * x.srcR1.cells.length

def lhRunSphCapP (x : LhRunSphCellsInput) : ℕ :=
  4 * (x.srcA.cells.map Cell.ports).flatten.length +
  2 * (x.srcR0.cells.map Cell.ports).flatten.length +
  2 * (x.srcR1.cells.map Cell.ports).flatten.length

def lhRunSphCapV (x : LhRunSphCellsInput) : ℕ :=
  4 * (x.srcA.cells.map Cell.verts).flatten.length +
  2 * (x.srcR0.cells.map Cell.verts).flatten.length +
  2 * (x.srcR1.cells.map Cell.verts).flatten.length

def lhRunSphCapE (x : LhRunSphCellsInput) : ℕ :=
  4 * (x.srcA.cells.map Cell.edges).flatten.length +
  2 * (x.srcR0.cells.map Cell.edges).flatten.length +
  2 * (x.srcR1.cells.map Cell.edges).flatten.length

/-- Exact bump space consumed by `lhRunSphereCells`. -/
def lhRunSphCellsSpace (capN capP capV capE mG : ℕ) : ℕ :=
  26 + 17 * capN + capP + capV + capE + mG

/-- Deterministic output buffer pointers carved from `hp`. -/
def lhRunSphCellsQPtrs (hp capN capP capV capE : ℕ) : LhRunSphQPtrs where
  qFace := hp + 23
  qNp := hp + 23 + capN
  qFA := hp + 23 + 2 * capN
  qFB := hp + 23 + 3 * capN
  qCh := hp + 23 + 4 * capN
  qPF := hp + 23 + 14 * capN
  qPO := hp + 23 + 14 * capN + capP
  qVF := hp + 24 + 15 * capN + capP
  qVO := hp + 24 + 15 * capN + capP + capV
  qEF := hp + 25 + 16 * capN + capP + capV
  qEO := hp + 25 + 16 * capN + capP + capV + capE

/-- Pointer to `lcEdgeCellTabDet` carved from `hp`. -/
def lhRunSphCellsEdgePtr (hp capN capP capV capE : ℕ) : ℕ :=
  hp + 26 + 17 * capN + capP + capV + capE

/-- Exact kept output tables matching `lhRunSphereTabs`. -/
def lhRunSphCellsKeepAssn (O : List (Cell × ℕ × ℕ × List ℕ)) (mG hp capN capP capV capE : ℕ) :
    Assn :=
  let q := lhRunSphCellsQPtrs hp capN capP capV capE
  let cells := O.map (·.1)
  let ops := cells.map Cell.ports
  let ovs := cells.map Cell.verts
  let oes := cells.map Cell.edges
  Assn.list q.qFace (cells.map Cell.face) *
  Assn.list q.qNp (cells.map fun c => c.ports.length) *
  Assn.list q.qPF ops.flatten * Assn.list q.qPO (csrListOffs ops) *
  Assn.list q.qVF ovs.flatten * Assn.list q.qVO (csrListOffs ovs) *
  Assn.list q.qEF oes.flatten * Assn.list q.qEO (csrListOffs oes) *
  Assn.list q.qFA (O.map (·.2.1)) * Assn.list q.qFB (O.map (·.2.2.1)) *
  Assn.list q.qCh (O.map (·.2.2.2)).flatten *
  Assn.list (lhRunSphCellsEdgePtr hp capN capP capV capE) (lcEdgeCellTabDet cells mG)

/-- Padding / header blocks for `lhRunSphereCells` (`keep * pad ≤ Assn.block hp space`). -/
def lhRunSphCellsPadAssn (O : List (Cell × ℕ × ℕ × List ℕ)) (hp capN capP capV capE : ℕ) : Assn :=
  let q := lhRunSphCellsQPtrs hp capN capP capV capE
  let ops := O.map fun r => r.1.ports
  let ovs := O.map fun r => r.1.verts
  let oes := O.map fun r => r.1.edges
  let och := (O.map (·.2.2.2)).flatten
  Assn.block hp 23 *
  Assn.block (q.qFace + O.length) (capN - O.length) *
  Assn.block (q.qNp + O.length) (capN - O.length) *
  Assn.block (q.qFA + O.length) (capN - O.length) *
  Assn.block (q.qFB + O.length) (capN - O.length) *
  Assn.block (q.qCh + och.length) (10 * capN - och.length) *
  Assn.block (q.qPF + ops.flatten.length) (capP - ops.flatten.length) *
  Assn.block (q.qPO + (O.length + 1)) (capN - O.length) *
  Assn.block (q.qVF + ovs.flatten.length) (capV - ovs.flatten.length) *
  Assn.block (q.qVO + (O.length + 1)) (capN - O.length) *
  Assn.block (q.qEF + oes.flatten.length) (capE - oes.flatten.length) *
  Assn.block (q.qEO + (O.length + 1)) (capN - O.length)

/-- Linear cost bound for `lhRunSphereCells`. -/
def lhRunSphCellsCost (x : LhRunSphCellsInput) : ℕ :=
  800 * lhRunSphCapN x + 120 * (lhRunSphCapP x + lhRunSphCapV x + lhRunSphCapE x) + 12000

/-- Precondition bundle for `lhRunSphereCells`. -/
structure LhRunSphCellsValid (w : ℕ) (x : LhRunSphCellsInput)
    (pSrcA pSrcR0 pSrcR1 pSides pLifted hp pOut : ℕ) : Prop where
  hSP8 : x.sidePtrs.length = 8
  hMP8 : x.mpPtrs.length = 8
  hS8 : x.sides.length = 8
  hM8 : x.mps.length = 8
  hfA : ∀ i < 8, (lhRunSphSrcAt x i).fAs.length = (lhRunSphSrcAt x i).cells.length ∧
    (lhRunSphSrcAt x i).fBs.length = (lhRunSphSrcAt x i).cells.length ∧
    (lhRunSphSrcAt x i).srcCh.length = 10 * (lhRunSphSrcAt x i).cells.length
  hfB : ∀ i < 8, ∀ k < (lhRunSphSrcAt x i).cells.length,
    (lhRunSphSrcAt x i).fAs.getD k 0 < (x.sides.getD i []).length ∧
    (lhRunSphSrcAt x i).fBs.getD k 0 < (x.sides.getD i []).length ∧
    (lhRunSphSrcAt x i).fAs.getD k 0 < (x.mps.getD i []).length ∧
    (lhRunSphSrcAt x i).fBs.getD k 0 < (x.mps.getD i []).length
  hchB : ∀ i < 8, ∀ k < (lhRunSphSrcAt x i).cells.length, ∀ s, 4 ≤ s → s < 10 →
    (lhRunSphSrcAt x i).srcCh.getD (10 * k + s) 0 < (x.mps.getD i []).length
  hFitsA : x.ptA.Fits x.srcA w
  hFitsR0 : x.ptR0.Fits x.srcR0 w
  hFitsR1 : x.ptR1.Fits x.srcR1 w
  hpSrcA : pSrcA + 11 < 2 ^ w
  hpSrcR0 : pSrcR0 + 11 < 2 ^ w
  hpSrcR1 : pSrcR1 + 11 < 2 ^ w
  hpSides : pSides + 8 < 2 ^ w
  hpLifted : pLifted + 8 < 2 ^ w
  hSideFit : ∀ i < 8, x.sidePtrs.getD i 0 + (x.sides.getD i []).length < 2 ^ w
  hMpFit : ∀ i < 8, x.mpPtrs.getD i 0 + (x.mps.getD i []).length < 2 ^ w
  hhpFit : hp + lhRunSphCellsSpace (lhRunSphCapN x) (lhRunSphCapP x)
    (lhRunSphCapV x) (lhRunSphCapE x) x.mG + x.rem < 2 ^ w
  hpOut : pOut + 4 < 2 ^ w
  hw10 : 10 < 2 ^ w

end


public lemma lhRunSphCellsRecsPref_chords (x : LhRunSphCellsInput) (k : ℕ) :
    ∀ r ∈ lhRunSphCellsRecsPref x k, r.2.2.2.length = 10 := by
  induction k with
  | zero => intro r hr; simp [lhRunSphCellsRecsPref] at hr
  | succ k ih =>
    intro r hr
    simp only [lhRunSphCellsRecsPref, lcPieceRecPref, List.mem_append, List.mem_filterMap] at hr
    rcases hr with hr | ⟨j, _, hj⟩
    · exact ih r hr
    · unfold lcPieceCellRec at hj; split_ifs at hj; cases hj; rfl

public lemma lhRunSphCellsRecsPref_len_le (x : LhRunSphCellsInput) (k : ℕ) :
    (lhRunSphCellsRecsPref x k).length ≤
      ((List.range k).map fun i => (lhRunSphSrcAt x i).cells.length).sum := by
  induction k with
  | zero => simp [lhRunSphCellsRecsPref]
  | succ k ih =>
    simp only [lhRunSphCellsRecsPref, List.range_succ, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton]
    have h := lcPieceRecPref_length_le (lhRunSphCellsRecsPref x k) (lhRunSphSrcAt x k).cells
      (lhRunSphSrcAt x k).fAs (lhRunSphSrcAt x k).fBs (x.sides.getD k []) (x.mps.getD k [])
      (lhRunSphSrcAt x k).srcCh (lhRunSphSrcAt x k).cells.length
    wr_omega

public lemma lhRunSphCellsRecsPref_flat_le (x : LhRunSphCellsInput) (f : Cell → List ℕ) (k : ℕ) :
    ((lhRunSphCellsRecsPref x k).map fun r => f r.1).flatten.length ≤
      ((List.range k).map fun i => ((lhRunSphSrcAt x i).cells.map f).flatten.length).sum := by
  induction k with
  | zero => simp [lhRunSphCellsRecsPref]
  | succ k ih =>
    simp only [lhRunSphCellsRecsPref, List.range_succ, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton]
    have h := lcPieceRecPref_flat_le (lhRunSphCellsRecsPref x k) (lhRunSphSrcAt x k).cells
      (lhRunSphSrcAt x k).fAs (lhRunSphSrcAt x k).fBs (x.sides.getD k []) (x.mps.getD k [])
      (lhRunSphSrcAt x k).srcCh f (lhRunSphSrcAt x k).cells.length le_rfl
    rw [List.take_of_length_le (by simp)] at h
    wr_omega

public lemma lhRunSph_sum_range8_srcAt (fA fR0 fR1 : ℕ) :
    ((List.range 8).map fun i => if i % 2 = 0 then fA else if i % 4 = 1 then fR1 else fR0).sum =
      4 * fA + 2 * fR0 + 2 * fR1 := by
  simp only [List.range_succ, List.range_zero, List.map_append, List.map_singleton,
    List.map_nil, List.sum_append, List.sum_singleton, List.sum_nil]
  norm_num; wr_omega

public lemma lhRunSph_sum_range_mono {f : ℕ → ℕ} {a b : ℕ} (h : a ≤ b) :
    ((List.range a).map f).sum ≤ ((List.range b).map f).sum := by
  induction b with
  | zero =>
    have ha : a = 0 := by wr_omega
    subst ha; exact le_rfl
  | succ b ih =>
    by_cases ha : a = b + 1
    · subst ha; exact le_rfl
    · have h1 := ih (by wr_omega)
      simp only [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton]
      wr_omega

public lemma lhRun_pad_set_sentinel (yss : List (List ℕ)) {capN : ℕ} (hle : yss.length ≤ capN) :
    (lcOffsPref yss ++ List.replicate (capN + 1 - yss.length) 0).set yss.length yss.flatten.length =
      csrListOffs yss ++ List.replicate (capN - yss.length) 0 := by
  have h1 : capN + 1 - yss.length = 1 + (capN - yss.length) := by wr_omega
  rw [h1, List.replicate_add, List.replicate_one, List.set_append]
  simp only [lcOffsPref_length, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, List.cons_append,
    List.nil_append, List.set_cons_zero, csrListOffs_eq_lcOffsPref, List.append_assoc]

private lemma lhRun_edgeCellTabDet_len (cells : List Cell) (mG : ℕ) :
    (lcEdgeCellTabDet cells mG).length = mG := by
  unfold lcEdgeCellTabDet
  suffices ∀ (xs : List ℕ) (acc : List ℕ),
      (xs.foldl (fun a k => (cells.getD k emptyCell).edges.foldl
        (fun b e => if e < b.length then b.set e k else b) a) acc).length = acc.length by
    simpa using this (List.range cells.length) (List.replicate mG 0)
  intro xs
  induction xs with
  | nil => intro acc; rfl
  | cons k ks ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih]
    exact lcSetFold_length (cells.getD k emptyCell).edges k acc

public lemma lhRunSphCells_keep_pad_le (O : List (Cell × ℕ × ℕ × List ℕ))
    (mG hp capN capP capV capE : ℕ)
    (hch : ∀ r ∈ O, r.2.2.2.length = 10)
    (hN : O.length ≤ capN)
    (hP : (O.map fun r => r.1.ports).flatten.length ≤ capP)
    (hV : (O.map fun r => r.1.verts).flatten.length ≤ capV)
    (hE : (O.map fun r => r.1.edges).flatten.length ≤ capE) :
    lhRunSphCellsKeepAssn O mG hp capN capP capV capE *
      lhRunSphCellsPadAssn O hp capN capP capV capE ≤
      Assn.block hp (lhRunSphCellsSpace capN capP capV capE mG) := by
  unfold lhRunSphCellsKeepAssn lhRunSphCellsPadAssn lhRunSphCellsQPtrs lhRunSphCellsEdgePtr
    lhRunSphCellsSpace
  dsimp only
  wr_set cells := O.map (·.1)
  wr_set ops := cells.map Cell.ports
  wr_set ovs := cells.map Cell.verts
  wr_set oes := cells.map Cell.edges
  wr_set och := (O.map (·.2.2.2)).flatten
  have hops_eq : ops = O.map fun r => r.1.ports := by simp [ops, cells]
  have hovs_eq : ovs = O.map fun r => r.1.verts := by simp [ovs, cells]
  have hoes_eq : oes = O.map fun r => r.1.edges := by simp [oes, cells]
  have hcellsL : cells.length = O.length := by simp [cells]
  have hochL : och.length = 10 * O.length := by
    rw [List.length_flatten, List.map_map]
    have hm : O.map (List.length ∘ fun r => r.2.2.2) = List.replicate O.length 10 := by
      apply List.ext_getElem (by simp); intro i hi _; simp [hch _ (List.getElem_mem _)]
    rw [hm, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
  have hPair : ∀ (p a b : ℕ) (xs : List ℕ), xs.length = a → a ≤ b →
      Assn.list p xs * Assn.block (p + a) (b - a) ≤ Assn.block p b := by
    intro p a b xs hl hab
    have h1 : Assn.list p xs ≤ Assn.block p a := Assn.list_le_block hl
    have h2 : Assn.block p a * Assn.block (p + a) (b - a) = Assn.block p b := by
      rw [lhRunSph_block_add_eq rfl]; congr 1; wr_omega
    rw [← h2]; gcongr
  have b1 := hPair (hp + 23) O.length capN (cells.map Cell.face) (by simp [cells]) hN
  have b2 := hPair (hp + 23 + capN) O.length capN (cells.map fun c => c.ports.length) (by simp [cells]) hN
  have b3 := hPair (hp + 23 + 2 * capN) O.length capN (O.map (·.2.1)) (by simp) hN
  have b4 := hPair (hp + 23 + 3 * capN) O.length capN (O.map (·.2.2.1)) (by simp) hN
  have b5 := hPair (hp + 23 + 4 * capN) och.length (10 * capN) och rfl (by wr_omega)
  have b6 := hPair (hp + 23 + 14 * capN) ops.flatten.length capP ops.flatten rfl (by rw [hops_eq]; exact hP)
  have b7 := hPair (hp + 23 + 14 * capN + capP) (O.length + 1) (capN + 1) (csrListOffs ops)
    (by simp [csrListOffs, ops, cells]) (by wr_omega)
  have b8 := hPair (hp + 24 + 15 * capN + capP) ovs.flatten.length capV ovs.flatten rfl
    (by rw [hovs_eq]; exact hV)
  have b9 := hPair (hp + 24 + 15 * capN + capP + capV) (O.length + 1) (capN + 1) (csrListOffs ovs)
    (by simp [csrListOffs, ovs, cells]) (by wr_omega)
  have b10 := hPair (hp + 25 + 16 * capN + capP + capV) oes.flatten.length capE oes.flatten rfl
    (by rw [hoes_eq]; exact hE)
  have b11 := hPair (hp + 25 + 16 * capN + capP + capV + capE) (O.length + 1) (capN + 1)
    (csrListOffs oes) (by simp [csrListOffs, oes, cells]) (by wr_omega)
  have b12 : Assn.list (hp + 26 + 17 * capN + capP + capV + capE) (lcEdgeCellTabDet cells mG) ≤
      Assn.block (hp + 26 + 17 * capN + capP + capV + capE) mG :=
    Assn.list_le_block (lhRun_edgeCellTabDet_len cells mG)
  have hall : Assn.block hp 23 *
      Assn.block (hp + 23) capN * Assn.block (hp + 23 + capN) capN *
      Assn.block (hp + 23 + 2 * capN) capN * Assn.block (hp + 23 + 3 * capN) capN *
      Assn.block (hp + 23 + 4 * capN) (10 * capN) *
      Assn.block (hp + 23 + 14 * capN) capP *
      Assn.block (hp + 23 + 14 * capN + capP) (capN + 1) *
      Assn.block (hp + 24 + 15 * capN + capP) capV *
      Assn.block (hp + 24 + 15 * capN + capP + capV) (capN + 1) *
      Assn.block (hp + 25 + 16 * capN + capP + capV) capE *
      Assn.block (hp + 25 + 16 * capN + capP + capV + capE) (capN + 1) *
      Assn.block (hp + 26 + 17 * capN + capP + capV + capE) mG =
      Assn.block hp (26 + 17 * capN + capP + capV + capE + mG) := by
    rw [lhRunSph_block_add_eq (by wr_omega), lhRunSph_block_add_eq (by wr_omega),
      lhRunSph_block_add_eq (by wr_omega), lhRunSph_block_add_eq (by wr_omega),
      lhRunSph_block_add_eq (by wr_omega), lhRunSph_block_add_eq (by wr_omega),
      lhRunSph_block_add_eq (by wr_omega), lhRunSph_block_add_eq (by wr_omega),
      lhRunSph_block_add_eq (by wr_omega), lhRunSph_block_add_eq (by wr_omega),
      lhRunSph_block_add_eq (by wr_omega), lhRunSph_block_add_eq (by wr_omega)]
    congr 1; wr_omega
  have hsub : capN + 1 - (O.length + 1) = capN - O.length := by wr_omega
  rw [hsub] at b7 b9 b11
  rw [← hops_eq, ← hovs_eq, ← hoes_eq]
  rw [← hall]
  calc _ = Assn.block hp 23 *
        (Assn.list (hp + 23) (cells.map Cell.face) * Assn.block (hp + 23 + O.length) (capN - O.length)) *
        (Assn.list (hp + 23 + capN) (cells.map fun c => c.ports.length) *
          Assn.block (hp + 23 + capN + O.length) (capN - O.length)) *
        (Assn.list (hp + 23 + 2 * capN) (O.map (·.2.1)) *
          Assn.block (hp + 23 + 2 * capN + O.length) (capN - O.length)) *
        (Assn.list (hp + 23 + 3 * capN) (O.map (·.2.2.1)) *
          Assn.block (hp + 23 + 3 * capN + O.length) (capN - O.length)) *
        (Assn.list (hp + 23 + 4 * capN) och *
          Assn.block (hp + 23 + 4 * capN + och.length) (10 * capN - och.length)) *
        (Assn.list (hp + 23 + 14 * capN) ops.flatten *
          Assn.block (hp + 23 + 14 * capN + ops.flatten.length) (capP - ops.flatten.length)) *
        (Assn.list (hp + 23 + 14 * capN + capP) (csrListOffs ops) *
          Assn.block (hp + 23 + 14 * capN + capP + (O.length + 1)) (capN - O.length)) *
        (Assn.list (hp + 24 + 15 * capN + capP) ovs.flatten *
          Assn.block (hp + 24 + 15 * capN + capP + ovs.flatten.length) (capV - ovs.flatten.length)) *
        (Assn.list (hp + 24 + 15 * capN + capP + capV) (csrListOffs ovs) *
          Assn.block (hp + 24 + 15 * capN + capP + capV + (O.length + 1)) (capN - O.length)) *
        (Assn.list (hp + 25 + 16 * capN + capP + capV) oes.flatten *
          Assn.block (hp + 25 + 16 * capN + capP + capV + oes.flatten.length) (capE - oes.flatten.length)) *
        (Assn.list (hp + 25 + 16 * capN + capP + capV + capE) (csrListOffs oes) *
          Assn.block (hp + 25 + 16 * capN + capP + capV + capE + (O.length + 1)) (capN - O.length)) *
        Assn.list (hp + 26 + 17 * capN + capP + capV + capE) (lcEdgeCellTabDet cells mG) := by ac_rfl
    _ ≤ _ := by gcongr

public lemma lhRunSphOutAssn_nil (hp capN capP capV capE : ℕ) :
    let q := lhRunSphCellsQPtrs hp capN capP capV capE
    Assn.free q.qFace capN * Assn.free q.qNp capN * Assn.free q.qFA capN *
    Assn.free q.qFB capN * Assn.free q.qCh (10 * capN) *
    Assn.free q.qPF capP * Assn.free q.qPO (capN + 1) *
    Assn.free q.qVF capV * Assn.free q.qVO (capN + 1) *
    Assn.free q.qEF capE * Assn.free q.qEO (capN + 1) =
    lhRunSphOutAssn [] capN capP capV capE q := by
  have hnil : lcOffsPref [] = [] := List.eq_nil_of_length_eq_zero (lcOffsPref_length [])
  simp only [lhRunSphOutAssn, List.map_nil, List.flatten_nil, List.length_nil, Nat.sub_zero,
    List.nil_append, hnil, Assn.free]

public lemma lhRunSph_free_split_cells (hp capN capP capV capE mG rem : ℕ) :
    let q := lhRunSphCellsQPtrs hp capN capP capV capE
    let sp := lhRunSphCellsSpace capN capP capV capE mG
    Assn.free hp (sp + rem) =
      Assn.free hp 8 * Assn.free (hp + 8) 4 * Assn.free (hp + 12) 11 *
      lhRunSphOutAssn [] capN capP capV capE q *
      Assn.free (lhRunSphCellsEdgePtr hp capN capP capV capE) mG *
      Assn.free (hp + sp) rem := by
  intro q sp
  rw [← lhRunSphOutAssn_nil hp capN capP capV capE]
  dsimp only [q, sp, lhRunSphCellsQPtrs, lhRunSphCellsEdgePtr, lhRunSphCellsSpace]
  have peel : ∀ (p a b : ℕ), Assn.free p (a + b) = Assn.free p a * Assn.free (p + a) b :=
    lhRunSph_free_peel
  calc Assn.free hp (26 + 17 * capN + capP + capV + capE + mG + rem)
      = Assn.free hp (8 + (4 + (11 + (capN + (capN + (capN + (capN + (10 * capN +
          (capP + ((capN + 1) + (capV + ((capN + 1) + (capE + ((capN + 1) +
            (mG + rem))))))))))))))) := by congr 1; wr_omega
    _ = _ := by
      rw [peel hp 8, peel (hp + 8) 4, show hp + 8 + 4 = hp + 12 by wr_omega,
        peel (hp + 12) 11, show hp + 12 + 11 = hp + 23 by wr_omega,
        peel (hp + 23) capN,
        peel (hp + 23 + capN) capN, show hp + 23 + capN + capN = hp + 23 + 2 * capN by wr_omega,
        peel (hp + 23 + 2 * capN) capN, show hp + 23 + 2 * capN + capN = hp + 23 + 3 * capN by wr_omega,
        peel (hp + 23 + 3 * capN) capN, show hp + 23 + 3 * capN + capN = hp + 23 + 4 * capN by wr_omega,
        peel (hp + 23 + 4 * capN) (10 * capN),
        show hp + 23 + 4 * capN + 10 * capN = hp + 23 + 14 * capN by wr_omega,
        peel (hp + 23 + 14 * capN) capP,
        peel (hp + 23 + 14 * capN + capP) (capN + 1),
        show hp + 23 + 14 * capN + capP + (capN + 1) = hp + 24 + 15 * capN + capP by wr_omega,
        peel (hp + 24 + 15 * capN + capP) capV,
        peel (hp + 24 + 15 * capN + capP + capV) (capN + 1),
        show hp + 24 + 15 * capN + capP + capV + (capN + 1) =
          hp + 25 + 16 * capN + capP + capV by wr_omega,
        peel (hp + 25 + 16 * capN + capP + capV) capE,
        peel (hp + 25 + 16 * capN + capP + capV + capE) (capN + 1),
        show hp + 25 + 16 * capN + capP + capV + capE + (capN + 1) =
          hp + 26 + 17 * capN + capP + capV + capE by wr_omega,
        peel (hp + 26 + 17 * capN + capP + capV + capE) mG,
        show hp + 26 + 17 * capN + capP + capV + capE + mG =
          hp + (26 + 17 * capN + capP + capV + capE + mG) by wr_omega]
      ac_rfl

public lemma lhRunSph_src_cost_sum (x : LhRunSphCellsInput) (k : ℕ) (hk : k ≤ 8) :
    ((List.range (8 - k)).map fun j => lhRunSphCellsOneCost (lhRunSphSrcAt x (k + j))).sum ≤
      640 * lhRunSphCapN x + 50 * (lhRunSphCapP x + lhRunSphCapV x + lhRunSphCapE x) + 7200 := by
  have hle : ((List.range (8 - k)).map fun j => lhRunSphCellsOneCost (lhRunSphSrcAt x (k + j))).sum ≤
      ((List.range 8).map fun i => lhRunSphCellsOneCost (lhRunSphSrcAt x i)).sum := by
    have h1 : List.range 8 = List.range k ++ (List.range (8 - k)).map (k + ·) := by
      apply List.ext_getElem (by simp; wr_omega)
      intro t ht1 ht2
      by_cases htk : t < k
      · rw [List.getElem_append_left (by simp; wr_omega)]; simp
      · rw [List.getElem_append_right (by simp; wr_omega)]; simp; wr_omega
    rw [h1, List.map_append, List.sum_append, List.map_map]
    have hcomp : (List.range (8 - k)).map
        ((fun i => lhRunSphCellsOneCost (lhRunSphSrcAt x i)) ∘ (k + ·)) =
        (List.range (8 - k)).map (fun j => lhRunSphCellsOneCost (lhRunSphSrcAt x (k + j))) := rfl
    rw [hcomp]; wr_omega
  refine le_trans hle ?_
  have h8 : ((List.range 8).map fun i => lhRunSphCellsOneCost (lhRunSphSrcAt x i)).sum =
      4 * lhRunSphCellsOneCost x.srcA + 2 * lhRunSphCellsOneCost x.srcR0 +
      2 * lhRunSphCellsOneCost x.srcR1 := by
    have heq : (fun i => lhRunSphCellsOneCost (lhRunSphSrcAt x i)) =
        (fun i => if i % 2 = 0 then lhRunSphCellsOneCost x.srcA
          else if i % 4 = 1 then lhRunSphCellsOneCost x.srcR1
          else lhRunSphCellsOneCost x.srcR0) := by
      funext i; unfold lhRunSphSrcAt; split_ifs <;> rfl
    rw [heq]; exact lhRunSph_sum_range8_srcAt _ _ _
  rw [h8]
  unfold lhRunSphCellsOneCost lhRunSphCapN lhRunSphCapP lhRunSphCapV lhRunSphCapE
  wr_omega

end MinorDecomp
