/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoStripRectRunSizes
public import MinorDecomp.Nest.BandAlgoStripRectRunHelp
public import MinorDecomp.Nest.BandAlgoGlueStripDecode
public import MinorDecomp.Nest.BandAlgoCropMain
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The decoding of a strip: `bandStripRectDecode`

The first part of `bandStripRect` reads the strip. It calls `lcDecodeStrip`, which writes the
deleted vertices `Zl` and their mask, the places `selAll` of the paths in the restricted paths, the
paths in `G`, the society vertices between the paths on both boundaries, the tables of the strip
society, the two paths pulled to the strip society, and the ends of the two paths. Then it writes
the society vertices of the strip society: the boundaries `XQ` and `YQd` read through the new
numbers of the vertices.

The words from `b` are split into slots of `S = 8 * x.unit` words, and each table goes into a slot
(`bandStripRectDecodeSpec` lists them). Most of the work of the proof is to show that each table
fits in its slot, and that the tables of `lcDecodeStrip` are the fields of `x.rect`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Decode the strip into the slots of `S` words from `b`, and write the society vertices of the
strip society in slot `24`. Return the number of deleted vertices. -/
wram_def bandStripRectDecode (decode mapSlice : ℕ)
    (pMZ, nG, pMV, pME, mG, pKeptV, pKeptE, gn, pQOrig, n8, pXQ, nX, pYQd, nY, pPcrop, b, S) {
  r := decode(pMZ, nG, pMV, pME, mG, pKeptV, pKeptE, gn,
    pQOrig, n8, pXQ, nX, pYQd, nY, pPcrop, b + 6 * S,
    b + 8 * S, b + 9 * S, b, b + S, b + 10 * S, b + 11 * S, b + 12 * S, b + 13 * S,
    b + 14 * S, b + 15 * S, b + 16 * S, b + 17 * S, b + 3 * S, b + 18 * S, b + 2 * S,
    b + 19 * S, b + 20 * S, b + 21 * S, b + 22 * S, b + 23 * S, b + 4 * S, b + 5 * S)
  t := mapSlice(pXQ, 0, nX, b + 11 * S, b + 24 * S)
  t := mapSlice(pYQd, 0, nY, b + 11 * S, b + 24 * S + nX)
  return r
}

/-- The input of `lcDecodeStrip` for the strip of `x`, with the vertices of `G` as the range of
the mask of `Zl`. -/
def BandStripRectInput.decIn (x : BandStripRectInput) : DecodeStripInput :=
  ⟨x.Sg.graph.n, x.Sg.graph.m, x.G.n, x.M_Z, x.sp.M_V, x.sp.M_E, x.keptV, x.keptE,
    x.sp.Q_orig.paths, 8 * x.n, x.sp.XQ, x.YQd, x.P_crop.paths⟩

/-- The cost of `bandStripRectDecode`. -/
def bandStripRectDecodeCost (x : BandStripRectInput) : ℕ :=
  lcDecodeStripCost x.decIn + cropMapIdxSliceCost x.sp.XQ.length +
    cropMapIdxSliceCost x.YQd.length + 200

/-- **The spec of `bandStripRectDecode`.** The pre owns the tables of the strip that the decoding
reads and `25` free slots of `S = 8 * x.unit` words from `b`. The post owns, in the slots, the
deleted vertices `Zl` (slot `0`) and their mask (slot `1`), the places of the paths (slot `2`), the
paths in `G` (slot `3`), the society vertices between the paths (slots `4`, `5`), the vertices and
edges of the strip society as vertices and edges of `G` (slots `14`, `15`), the two paths in the
strip society (slots `19` to `22`), the ends of the paths and their places on the boundaries (slot
`23`), and the society vertices of the strip society (slot `24`). -/
def bandStripRectDecodeSpec (w : ℕ) : Spec BandStripRectInput where
  pre := fun x args =>
    let S := 8 * x.unit
    ⨆ (pMZ : ℕ) (pMV : ℕ) (pME : ℕ) (pKeptV : ℕ) (pKeptE : ℕ) (pQOrig : ℕ) (pXQ : ℕ)
      (pYQd : ℕ) (pPcrop : ℕ) (b : ℕ),
      ⌜args = [pMZ, x.Sg.graph.n, pMV, pME, x.Sg.graph.m, pKeptV, pKeptE, x.G.n, pQOrig,
          8 * x.n, pXQ, x.sp.XQ.length, pYQd, x.YQd.length, pPcrop, b, S] ∧
        BandStripFacts x ∧
        pMZ + x.M_Z.length < 2 ^ w ∧ pMV + x.sp.M_V.length < 2 ^ w ∧
        pME + x.sp.M_E.length < 2 ^ w ∧ pKeptV + x.keptV.length < 2 ^ w ∧
        pKeptE + x.keptE.length < 2 ^ w ∧ pQOrig + x.sp.Q_orig.encode.length < 2 ^ w ∧
        pXQ + x.sp.XQ.length < 2 ^ w ∧ pYQd + x.YQd.length < 2 ^ w ∧
        pPcrop + x.P_crop.encode.length < 2 ^ w ∧ b + 25 * S < 2 ^ w⌝ *
      Assn.list pMZ x.M_Z * Assn.list pMV x.sp.M_V * Assn.list pME x.sp.M_E *
      Assn.list pKeptV x.keptV * Assn.list pKeptE x.keptE *
      Assn.list pQOrig x.sp.Q_orig.encode * Assn.list pXQ x.sp.XQ * Assn.list pYQd x.YQd *
      Assn.list pPcrop x.P_crop.encode * Assn.free b (25 * S)
  post := fun x args ret =>
    let S := 8 * x.unit
    ⨆ (pMZ : ℕ) (pMV : ℕ) (pME : ℕ) (pKeptV : ℕ) (pKeptE : ℕ) (pQOrig : ℕ) (pXQ : ℕ)
      (pYQd : ℕ) (pPcrop : ℕ) (b : ℕ),
      ⌜args = [pMZ, x.Sg.graph.n, pMV, pME, x.Sg.graph.m, pKeptV, pKeptE, x.G.n, pQOrig,
          8 * x.n, pXQ, x.sp.XQ.length, pYQd, x.YQd.length, pPcrop, b, S] ∧
        ret = x.rect.Zl.length⌝ *
      Assn.list pMZ x.M_Z * Assn.list pMV x.sp.M_V * Assn.list pME x.sp.M_E *
      Assn.list pKeptV x.keptV * Assn.list pKeptE x.keptE *
      Assn.list pQOrig x.sp.Q_orig.encode * Assn.list pXQ x.sp.XQ * Assn.list pYQd x.YQd *
      Assn.list pPcrop x.P_crop.encode *
      Assn.list b x.rect.Zl * Assn.list (b + S) (markListMask x.G.n x.rect.Zl) *
      Assn.list (b + 2 * S) x.rect.selAll *
      Assn.list (b + 3 * S) (Transaction.mk x.rect.rails_S).encode *
      Assn.list (b + 4 * S) x.rect.inX * Assn.list (b + 5 * S) x.rect.inY *
      Assn.list (b + 14 * S) (x.origV.map (x.keptV.getD · 0)) *
      Assn.list (b + 15 * S) (x.origE.map (x.keptE.getD · 0)) *
      Assn.list (b + 19 * S) x.pullR.verts * Assn.list (b + 20 * S) x.pullR.edges *
      Assn.list (b + 21 * S) x.pullL.verts * Assn.list (b + 22 * S) x.pullL.edges *
      Assn.list (b + 23 * S) [x.rect.x1, x.rect.xR, x.rect.yR, x.rect.y1, x.i1, x.iR, x.jR, x.j1] *
      Assn.list (b + 24 * S) x.Sst.sites

end

namespace BandStripRectInput

variable {x : BandStripRectInput}

/-- The oriented paths of `lcDecodeStrip` are the paths of the program, as a transaction. -/
theorem orient_tx_eq (h : BandStripFacts x) :
    lcOrientTxDet x.sp.Q_orig.paths 0 (8 * x.n) (markListMask x.Sg.graph.n x.sp.XQ) =
      ⟨x.railsG⟩ := by
  rw [← orient_eq h]

/-- The oriented paths that `lcDecodeStrip` computes, as it computes them. -/
abbrev decRG (x : BandStripRectInput) : Transaction :=
  lcOrientTxDet x.sp.Q_orig.paths 0 (8 * x.n) (markListMask x.Sg.graph.n x.sp.XQ)

/-- The sizes of `x` that a slot holds: each is at most the unit. -/
theorem unit_ge :
    x.Sg.graph.n + x.Sg.graph.m + x.sp.XQ.length + x.YQd.length +
      x.sp.Q_orig.encode.length + x.G.n + x.G.m + x.n + 16 ≤ x.unit := by
  unfold unit; wr_omega

end BandStripRectInput

open BandStripRectInput in
set_option maxHeartbeats 4000000 in
public theorem bandStripRectDecode_meets {w : ℕ} {p : Program} {fn decode mapSlice : ℕ}
    (hp : p.procs[fn]? = some (bandStripRectDecode decode mapSlice))
    (hD : Meets w p decode ((lcDecodeStripSpec w).withCost fun x _ => lcDecodeStripCost x))
    (hM : Meets w p mapSlice ((cropMapIdxSliceSpec w).withCost fun x _ =>
      cropMapIdxSliceCost x.len)) :
    Meets w p fn ((bandStripRectDecodeSpec w).withCost fun x _ => bandStripRectDecodeCost x) := by
  sep_enter x with h hpMZ hpMV hpME hpKV hpKE hpQ hpX hpY hpC hb
  dsimp only [bandStripRectDecodeCost, BandStripRectInput.decIn] at *
  -- The sizes of the input, and the facts of the strip.
  have hU := unit_ge (x := x)
  wr_set S := 8 * x.unit with hS
  have hn := h.hn
  have hMZ := h.hMZ_len
  have hMV := h.hMV_len
  have hME := h.hME_len
  have hKV := h.hkeptV_len
  have hKE := h.hkeptE_len
  have hQL := h.hQ_len
  have hor := orient_tx_eq h
  have horP := orient_eq h
  obtain ⟨hi1R, hiR, hjR1, hj1⟩ := banks_of h
  have hmk := marks_of h
  have hbk := banks_marked h
  -- The slots.
  have hsplit : Assn.free b (25 * S) =
      Assn.free b S * Assn.free (b + S) S * Assn.free (b + 2 * S) S * Assn.free (b + 3 * S) S *
      Assn.free (b + 4 * S) S * Assn.free (b + 5 * S) S * Assn.free (b + 6 * S) S *
      Assn.free (b + 7 * S) S * Assn.free (b + 8 * S) S * Assn.free (b + 9 * S) S * Assn.free (b + 10 * S) S *
      Assn.free (b + 11 * S) S * Assn.free (b + 12 * S) S * Assn.free (b + 13 * S) S *
      Assn.free (b + 14 * S) S * Assn.free (b + 15 * S) S * Assn.free (b + 16 * S) S *
      Assn.free (b + 17 * S) S * Assn.free (b + 18 * S) S * Assn.free (b + 19 * S) S *
      Assn.free (b + 20 * S) S * Assn.free (b + 21 * S) S * Assn.free (b + 22 * S) S *
      Assn.free (b + 23 * S) S * Assn.free (b + 24 * S) S := by
    rw [show Assn.free b (25 * S) = Assn.free (b + 0 * S) (25 * S) by simp]
    conv_lhs => rw [bandRect_free_slots, bandRect_free_slots, bandRect_free_slots, bandRect_free_slots,
      bandRect_free_slots, bandRect_free_slots, bandRect_free_slots, bandRect_free_slots,
      bandRect_free_slots, bandRect_free_slots, bandRect_free_slots, bandRect_free_slots,
      bandRect_free_slots, bandRect_free_slots, bandRect_free_slots, bandRect_free_slots,
      bandRect_free_slots, bandRect_free_slots, bandRect_free_slots, bandRect_free_slots,
      bandRect_free_slots, bandRect_free_slots, bandRect_free_slots, bandRect_free_slots]
    simp only [Nat.reduceAdd, zero_mul, add_zero, one_mul, mul_assoc]
  sep_apply hsplit
  sep_apply (show Assn.free (b + 6 * S) S * Assn.free (b + 7 * S) S = Assn.free (b + 6 * S) (2 * S) by
    rw [two_mul, Assn.free_add']; congr 2; ring)
  -- The sizes of the tables of `lcDecodeStrip`.
  have hRGlen : x.decRG.encode.length = x.sp.Q_orig.encode.length := by
    unfold decRG; rw [hor]; exact railsG_encode_length h
  have hcropLen : (lcCropTxDet x.decRG.paths 0 (8 * x.n) (List.replicate (8 * x.n) 0)
      (List.replicate (8 * x.n) 0) x.keptV x.keptE).encode.length =
        x.sp.Q_orig.encode.length := by
    unfold decRG; rw [horP, crop_eq h]; exact rails_S_encode_length h
  have hRv := rail_verts_le h (8 * x.n - 2) (by wr_omega)
  have hLv := rail_verts_le h 1 (by wr_omega)
  have hRv' : (x.decRG.paths.getD (8 * x.n - 2) ⟨[], []⟩).verts.length +
      (x.decRG.paths.getD (8 * x.n - 2) ⟨[], []⟩).edges.length + 2 ≤
        x.sp.Q_orig.encode.length := by
    unfold decRG; rw [horP]; exact hRv
  have hLv' : (x.decRG.paths.getD 1 ⟨[], []⟩).verts.length +
      (x.decRG.paths.getD 1 ⟨[], []⟩).edges.length + 2 ≤ x.sp.Q_orig.encode.length := by
    unfold decRG; rw [horP]; exact hLv
  dsimp only [i1, iR, jR, j1, rail1, railR] at hi1R hiR hjR1 hj1
  have hiB : x.sp.XQ.idxOf (x.decRG.paths.getD 1 ⟨[], []⟩).first + 1 +
      (x.sp.XQ.idxOf (x.decRG.paths.getD (8 * x.n - 2) ⟨[], []⟩).first -
        x.sp.XQ.idxOf (x.decRG.paths.getD 1 ⟨[], []⟩).first - 1) ≤ x.sp.XQ.length := by
    unfold decRG; rw [horP]; wr_omega
  have hjB : x.YQd.idxOf (x.decRG.paths.getD (8 * x.n - 2) ⟨[], []⟩).last + 1 +
      (x.YQd.idxOf (x.decRG.paths.getD 1 ⟨[], []⟩).last -
        x.YQd.idxOf (x.decRG.paths.getD (8 * x.n - 2) ⟨[], []⟩).last - 1) ≤ x.YQd.length := by
    unfold decRG; rw [horP]; wr_omega
  have hiX : x.sp.XQ.idxOf (x.decRG.paths.getD (8 * x.n - 2) ⟨[], []⟩).first -
      x.sp.XQ.idxOf (x.decRG.paths.getD 1 ⟨[], []⟩).first - 1 ≤ x.sp.XQ.length := by wr_omega
  have hjY : x.YQd.idxOf (x.decRG.paths.getD 1 ⟨[], []⟩).last -
      x.YQd.idxOf (x.decRG.paths.getD (8 * x.n - 2) ⟨[], []⟩).last - 1 ≤ x.YQd.length := by
    wr_omega
  obtain ⟨hm1V, hm1E, hmRV, hmRE⟩ := hmk
  have hr1V : ∀ v ∈ (x.decRG.paths.getD 1 ⟨[], []⟩).verts, x.sp.M_V.getD v 0 ≠ 0 := by
    unfold decRG; rw [horP]; exact hm1V
  have hr1E : ∀ e ∈ (x.decRG.paths.getD 1 ⟨[], []⟩).edges, x.sp.M_E.getD e 0 ≠ 0 := by
    unfold decRG; rw [horP]; exact hm1E
  have hrRV : ∀ v ∈ (x.decRG.paths.getD (8 * x.n - 2) ⟨[], []⟩).verts,
      x.sp.M_V.getD v 0 ≠ 0 := by
    unfold decRG; rw [horP]; exact hmRV
  have hrRE : ∀ e ∈ (x.decRG.paths.getD (8 * x.n - 2) ⟨[], []⟩).edges,
      x.sp.M_E.getD e 0 ≠ 0 := by
    unfold decRG; rw [horP]; exact hmRE
  have hZl := bandRect_ascCompactList_length_le x.M_Z x.Sg.graph.n
  have hEl := bandRect_ascCompactList_length_le x.sp.M_E x.Sg.graph.m
  have hVl := subOrigV_length_le x.Sg.graph.n (markPred x.sp.M_V)
  have hQok : ∀ j < 8 * x.n, let P := x.sp.Q_orig.paths.getD j ⟨[], []⟩
      P.edges.length + 1 = P.verts.length ∧ 1 < P.verts.length ∧
        (∀ v ∈ P.verts, v < x.Sg.graph.n) ∧ (∀ e ∈ P.edges, e < x.Sg.graph.m) := by
    intro j hj
    have hj' : j < x.sp.Q_orig.paths.length := by wr_omega
    dsimp only
    rw [List.getD_eq_getElem _ _ hj']
    exact h.hQ _ (List.getElem_mem hj')
  have hXkv : ∀ u ∈ x.sp.XQ, u < x.keptV.length := fun u hu => by
    have := (hbk u (List.mem_append_left _ hu)).1; wr_omega
  have hYkv : ∀ u ∈ x.YQd, u < x.keptV.length := fun u hu => by
    have := (hbk u (List.mem_append_right _ hu)).1; wr_omega
  have hPc := h.hP_crop
  have hPcL : x.P_crop.paths.length + 1 < 2 ^ w := by
    have h1 := paths_length_le_encode x.P_crop.paths
    have : x.P_crop.paths.length + 1 ≤ x.P_crop.encode.length := by
      simp only [Transaction.encode, List.length_cons]; wr_omega
    wr_omega
  -- The free words of each table.
  sep_apply (bandRect_free_take b S (ascCompactList x.Sg.graph.n x.M_Z).length (by wr_omega))
  sep_apply (bandRect_free_take (b + S) S x.G.n (by wr_omega))
  sep_apply (bandRect_free_take (b + 2 * S) S (8 * x.n) (by wr_omega))
  sep_apply (bandRect_free_take (b + 3 * S) S (lcCropTxDet x.decRG.paths 0 (8 * x.n)
    (List.replicate (8 * x.n) 0) (List.replicate (8 * x.n) 0) x.keptV x.keptE).encode.length
    (by wr_omega))
  sep_apply (bandRect_free_take (b + 4 * S) S
    (x.sp.XQ.idxOf (x.decRG.paths.getD (8 * x.n - 2) ⟨[], []⟩).first -
      x.sp.XQ.idxOf (x.decRG.paths.getD 1 ⟨[], []⟩).first - 1) (by wr_omega))
  sep_apply (bandRect_free_take (b + 5 * S) S
    (x.YQd.idxOf (x.decRG.paths.getD 1 ⟨[], []⟩).last -
      x.YQd.idxOf (x.decRG.paths.getD (8 * x.n - 2) ⟨[], []⟩).last - 1) (by wr_omega))
  sep_apply (bandRect_free_take (b + 6 * S) (2 * S) (8 * x.n + 8 * x.n) (by wr_omega))
  sep_apply (bandRect_free_take (b + 8 * S) S x.Sg.graph.n (by wr_omega))
  sep_apply (bandRect_free_take (b + 9 * S) S x.Sg.graph.n (by wr_omega))
  sep_apply (bandRect_free_take (b + 10 * S) S x.Sg.graph.n (by wr_omega))
  sep_apply (bandRect_free_take (b + 11 * S) S x.Sg.graph.n (by wr_omega))
  sep_apply (bandRect_free_take (b + 12 * S) S x.Sg.graph.m (by wr_omega))
  sep_apply (bandRect_free_take (b + 13 * S) S x.Sg.graph.m (by wr_omega))
  sep_apply (bandRect_free_take (b + 14 * S) S
    (subOrigV x.Sg.graph.n (markPred x.sp.M_V)).length (by wr_omega))
  sep_apply (bandRect_free_take (b + 15 * S) S
    (ascCompactList x.Sg.graph.m x.sp.M_E).length (by wr_omega))
  sep_apply (bandRect_free_take (b + 16 * S) S x.Sg.graph.n (by wr_omega))
  sep_apply (bandRect_free_take (b + 17 * S) S x.decRG.encode.length (by wr_omega))
  sep_apply (bandRect_free_take (b + 18 * S) S x.Sg.graph.n (by wr_omega))
  sep_apply (bandRect_free_take (b + 19 * S) S
    (x.decRG.paths.getD (8 * x.n - 2) ⟨[], []⟩).verts.length (by wr_omega))
  sep_apply (bandRect_free_take (b + 20 * S) S
    (x.decRG.paths.getD (8 * x.n - 2) ⟨[], []⟩).edges.length (by wr_omega))
  sep_apply (bandRect_free_take (b + 21 * S) S
    (x.decRG.paths.getD 1 ⟨[], []⟩).verts.length (by wr_omega))
  sep_apply (bandRect_free_take (b + 22 * S) S
    (x.decRG.paths.getD 1 ⟨[], []⟩).edges.length (by wr_omega))
  sep_apply (bandRect_free_take (b + 23 * S) S 8 (by wr_omega))
  simp only [decRG] at *
  sep_step from (⟨x.Sg.graph.n, x.Sg.graph.m, x.G.n, x.M_Z, x.sp.M_V, x.sp.M_E, x.keptV, x.keptE,
    x.sp.Q_orig.paths, 8 * x.n, x.sp.XQ, x.YQd, x.P_crop.paths⟩ : DecodeStripInput)
  -- The society vertices of the strip society.
  sep_apply (bandRect_free_take (b + 24 * S) S x.sp.XQ.length (by wr_omega))
  sep_apply (bandRect_free_take (b + 24 * S + x.sp.XQ.length) (S - x.sp.XQ.length) x.YQd.length
    (by wr_omega))
  have hvL := h_2
  have hvEq := h_3
  have hvX : ∀ v ∈ (x.sp.XQ.drop 0).take x.sp.XQ.length, v < vInv.length := by
    intro v hv
    simp only [List.drop_zero, List.take_length] at hv
    rw [hvL]; exact (hbk v (List.mem_append_left _ hv)).1
  have hvY : ∀ v ∈ (x.YQd.drop 0).take x.YQd.length, v < vInv.length := by
    intro v hv
    simp only [List.drop_zero, List.take_length] at hv
    rw [hvL]; exact (hbk v (List.mem_append_right _ hv)).1
  sep_step from (⟨x.sp.XQ, 0, x.sp.XQ.length, vInv⟩ : MapIdxSliceInput)
  sep_step from (⟨x.YQd, 0, x.YQd.length, vInv⟩ : MapIdxSliceInput)
  have hsites : ((x.sp.XQ.drop 0).take x.sp.XQ.length).map (vInv.getD · 0) ++
      ((x.YQd.drop 0).take x.YQd.length).map (vInv.getD · 0) = x.Sst.sites := by
    rw [sites_eq h]
    simp only [List.drop_zero, List.take_length, List.map_append]
    have hv : ∀ v ∈ x.sp.XQ ++ x.YQd, vInv.getD v 0 = x.vInvT.getD v 0 := fun v hv =>
      hvEq v (hbk v hv).1 (hbk v hv).2
    congr 1
    · exact List.map_congr_left fun v hm => hv v (List.mem_append_left _ hm)
    · exact List.map_congr_left fun v hm => hv v (List.mem_append_right _ hm)
  have hlenX : (((x.sp.XQ.drop 0).take x.sp.XQ.length).map (vInv.getD · 0)).length =
      x.sp.XQ.length := by simp
  sep_apply (show Assn.list (b + 24 * S) (((x.sp.XQ.drop 0).take x.sp.XQ.length).map (vInv.getD · 0)) *
      Assn.list (b + 24 * S + x.sp.XQ.length) (((x.YQd.drop 0).take x.YQd.length).map (vInv.getD · 0)) =
      Assn.list (b + 24 * S) x.Sst.sites by
    rw [← hsites, Assn.list_append, hlenX])
  -- The tables of `lcDecodeStrip` are the fields of the rectangle.
  rw [horP]
  rw [congrArg Transaction.paths (crop_eq h), crop_eq h]
  rw [← rect_Zl] at hr ⊢
  rw [show List.map (fun P => List.idxOf P.first (List.map Path.first x.P_crop.paths)) x.railsG =
    x.rect.selAll by rw [rect_selAll, rect_rails_g]]
  rw [show subOrigV x.Sg.graph.n (markPred x.sp.M_V) = x.origV from rfl,
    show ascCompactList x.Sg.graph.m x.sp.M_E = x.origE by rw [origE, maskOrigE_eq_ascCompact]]
  rw [show x.railsG.getD 1 ⟨[], []⟩ = x.rail1 from rfl,
    show x.railsG.getD (8 * x.n - 2) ⟨[], []⟩ = x.railR from rfl]
  rw [show x.sp.XQ.idxOf x.rail1.first = x.i1 from rfl,
    show x.sp.XQ.idxOf x.railR.first = x.iR from rfl,
    show x.YQd.idxOf x.railR.last = x.jR from rfl,
    show x.YQd.idxOf x.rail1.last = x.j1 from rfl]
  rw [← rect_inX, ← rect_inY]
  rw [show pullPath (fun u => (ascInvTable x.Sg.graph.n x.origV).getD u 0)
      (fun e => (ascInvTable x.Sg.graph.m x.origE).getD e 0) x.railR = x.pullR from rfl,
    show (pullPath (fun u => (ascInvTable x.Sg.graph.n x.origV).getD u 0)
      (fun e => (ascInvTable x.Sg.graph.m x.origE).getD e 0) x.rail1).reverse = x.pullL from rfl]
  obtain ⟨hc1, hc2, hc3, hc4⟩ := rect_corners x
  rw [← hc1, ← hc2, ← hc3, ← hc4]
  sep_run

end MinorDecomp
