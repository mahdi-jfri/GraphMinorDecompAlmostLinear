/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunTabs2
public import MinorDecomp.Nest.BandAlgoGlueStrip
public import MinorDecomp.Nest.BandAlgoPasteSkelMath
public import MinorDecomp.Nest.BandAlgoLayersOutProcs
import MinorDecomp.Surface.PasteScan
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook
set_option fastArith false

/-!
# General Word-RAM Primitives for Stages (d)–(f) (`BandAlgoLetterCrossRunSphereHelpers`)

Small verified Word-RAM helper procedures shared across Stages (d), (e), and (f) of the crosscap
Lemma 10.7 run:

1. `lcRunRange`: writes `List.range k` into `pOut` in `O(k + 1)` time.
2. `lcRunRailOffs`: scans `(Transaction.mk Ps).encode` once and writes the start word offset of
   each path `k < Ps.length` into `pOut` in `O(Ps.length + 1)` time.
3. `lcRunMidPath`: constructs `lcMidPath radX ax bx mid radY ay by_` in `(pOutV, pOutE)` via six
   calls to `lcCopyRevSlice` in `O((bx - ax) + |mid.edges| + (by_ - ay) + 1)` time.
4. `lcRunWriteRing4Base` and `lcRunWriteCrossBase`: emit the constant base-map tables
   `(letterRing4BaseT1, letterRing4BaseVCls)` and `(crosscapBaseT1, crosscapBaseVCls)` in `O(1)`
   time via `lcWrite10`.
5. `lcRunUnpackGraphEdges`: unpacks `G.encode` into `(graphEdgeU G, graphEdgeV G)` in `O(G.m + 1)`
   time for `layerOutMasks`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

end

/-! ## 1. `lcRunRange`: write `List.range k` -/

@[expose] public section

/-- Write `[0, 1, ..., k - 1]` into `pOut[0 .. k)` in `O(k + 1)` time. -/
wram_def lcRunRange (k, pOut) {
  for i in 0 .. k {
    mem[pOut + i] := i
  }
  return 0
}

/-- Specification of `lcRunRange`. -/
def lcRunRangeSpec (w : ℕ) : Spec ℕ where
  pre := fun k args =>
    ⨆ (pOut : ℕ),
      ⌜args = [k, pOut] ∧ pOut + k < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.free pOut k
  post := fun k args ret =>
    ⨆ (pOut : ℕ),
      ⌜args = [k, pOut] ∧ ret = 0⌝ *
      Assn.list pOut (List.range k)

/-- Cost of `lcRunRange`: `O(k + 1)`. -/
def lcRunRangeCost (k : ℕ) : ℕ := 35 * k + 25

end

public theorem lcRunRange_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lcRunRange) :
    Meets w p fn ((lcRunRangeSpec w).withCost fun k _ => lcRunRangeCost k) := by
  sep_enter k with hpO hw1
  dsimp only [lcRunRangeCost]
  sep_apply (show Assn.free pOut k = Assn.list pOut (List.range 0 ++ List.replicate (k - 0) 0) by
    simp [Assn.free])
  sep_for (fun i =>
    ⟨[k, pOut, i], i ≤ k, 25 * (k - i) + 4,
     [Assn.list pOut (List.range i ++ List.replicate (k - i) 0)]⟩)
  · have hi : i < k := by wr_omega
    have hset : (List.range i ++ List.replicate (k - i) 0).set i i =
        List.range (i + 1) ++ List.replicate (k - (i + 1)) 0 := by
      have h := surf_set_acc (List.range i) (show 0 < k - i by wr_omega) i
      rw [List.length_range] at h
      rw [h, List.range_succ, show k - i - 1 = k - (i + 1) by wr_omega]
    sep_run
  · sep_apply (show Assn.list pOut (List.range k ++ List.replicate (k - k) 0) =
      Assn.list pOut (List.range k) by simp)
    sep_run

/-! ## 2. `lcRunRailOffs`: path start offsets in a transaction -/

@[expose] public section

/-- Word offset of path `k` in `(Transaction.mk Ps).encode`. -/
def lcRunTxPathOffs (Ps : List Path) : List ℕ :=
  (List.range Ps.length).map fun k => 1 + ((Ps.take k).flatMap Path.encode).length

/-- Scan `(Transaction.mk Ps).encode` once and write `lcRunTxPathOffs Ps` into `pOut`. -/
wram_def lcRunRailOffs (pL, K, pOut) {
  q := 1
  for i in 0 .. K {
    mem[pOut + i] := q
    n1 := mem[pL + q]
    n2 := mem[pL + q + 1 + n1]
    q := q + 2 + n1 + n2
  }
  return q
}

/-- Specification of `lcRunRailOffs`. -/
def lcRunRailOffsSpec (w : ℕ) : Spec (List Path) where
  pre := fun Ps args =>
    ⨆ (pL : ℕ) (pOut : ℕ),
      ⌜args = [pL, Ps.length, pOut] ∧
        pL + (Transaction.mk Ps).encode.length < 2 ^ w ∧
        pOut + Ps.length < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pL (Transaction.mk Ps).encode *
      Assn.free pOut Ps.length
  post := fun Ps args ret =>
    ⨆ (pL : ℕ) (pOut : ℕ),
      ⌜args = [pL, Ps.length, pOut] ∧ ret = (Transaction.mk Ps).encode.length⌝ *
      Assn.list pL (Transaction.mk Ps).encode *
      Assn.list pOut (lcRunTxPathOffs Ps)

/-- Cost of `lcRunRailOffs`: `O(|Ps| + 1)`. -/
def lcRunRailOffsCost (K : ℕ) : ℕ := 55 * K + 30

end

public theorem lcRunRailOffs_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lcRunRailOffs) :
    Meets w p fn ((lcRunRailOffsSpec w).withCost fun Ps _ => lcRunRailOffsCost Ps.length) := by
  sep_enter Ps with hpL hpO hw2
  dsimp only [lcRunRailOffsCost]
  wr_set E := (Transaction.mk Ps).encode with hE
  have hEL : E.length = 1 + (Ps.flatMap Path.encode).length := by
    simp only [hE, Transaction.encode, List.length_cons]; wr_omega
  wr_set offs := lcRunTxPathOffs Ps with hoffs
  have hoffsL : offs.length = Ps.length := by simp [offs, lcRunTxPathOffs]
  sep_apply (show Assn.free pOut Ps.length = Assn.list pOut (offs.take 0 ++ List.replicate (Ps.length - 0) 0) by
    simp [Assn.free])
  sep_step
  sep_for (fun i (st : ℕ × ℕ) =>
    ⟨[pL, Ps.length, pOut, 1 + ((Ps.take i).flatMap Path.encode).length, i, st.1, st.2],
     i ≤ Ps.length, 45 * (Ps.length - i) + 4,
     [Assn.list pL E,
      Assn.list pOut (offs.take i ++ List.replicate (Ps.length - i) 0)]⟩) with ⟨n10, n20⟩
  · have hi : i < Ps.length := by wr_omega
    have hpre := glue_path_prefix hi
    obtain ⟨e0, e1, eL, -, -⟩ := glue_path_encode_fields Ps[i]
    have h1 := glue_path_flatMap_take_succ Ps hi
    have hle : ((Ps.take (i + 1)).flatMap Path.encode).length ≤ (Ps.flatMap Path.encode).length := by
      have hsp := (List.take_append_drop (i + 1) Ps).symm
      calc ((Ps.take (i + 1)).flatMap Path.encode).length
          ≤ ((Ps.take (i + 1)).flatMap Path.encode).length +
              ((Ps.drop (i + 1)).flatMap Path.encode).length := Nat.le_add_right _ _
        _ = ((Ps.take (i + 1)).flatMap Path.encode ++
              (Ps.drop (i + 1)).flatMap Path.encode).length := (List.length_append).symm
        _ = (Ps.flatMap Path.encode).length := by rw [← List.flatMap_append, ← hsp]
    have hoff_i : offs[i]'(by wr_omega) = 1 + ((Ps.take i).flatMap Path.encode).length := by
      simp [offs, lcRunTxPathOffs]
    have hset : (offs.take i ++ List.replicate (Ps.length - i) 0).set i
        (1 + ((Ps.take i).flatMap Path.encode).length) =
        offs.take (i + 1) ++ List.replicate (Ps.length - (i + 1)) 0 := by
      have h := surf_set_acc (offs.take i) (show 0 < Ps.length - i by wr_omega)
        (1 + ((Ps.take i).flatMap Path.encode).length)
      rw [List.length_take_of_le (by wr_omega)] at h
      rw [h, ← hoff_i, List.take_succ_eq_append_getElem (by wr_omega),
        show Ps.length - i - 1 = Ps.length - (i + 1) by wr_omega]
    obtain ⟨rest, hrest⟩ := hpre
    have hEd : ∀ d (hd : d < Ps[i].encode.length),
        E[1 + ((Ps.take i).flatMap Path.encode).length + d]'(by wr_omega) = Ps[i].encode.getD d 0 := by
      intro d hd
      have hdDrop : d < (E.drop (1 + ((Ps.take i).flatMap Path.encode).length)).length := by
        rw [List.length_drop]; wr_omega
      rw [← List.getElem_drop (i := 1 + ((Ps.take i).flatMap Path.encode).length) (j := d) (h := hdDrop)]
      have h1' : (E.drop (1 + ((Ps.take i).flatMap Path.encode).length))[d]'hdDrop =
          (Ps[i].encode ++ rest)[d]'(by rw [List.length_append]; wr_omega) := by simp only [hE, hrest]
      rw [h1', List.getElem_append_left hd, List.getD_eq_getElem _ _ hd]
    have hEn1 : E[1 + ((Ps.take i).flatMap Path.encode).length]'(by wr_omega) = Ps[i].verts.length := by
      simpa using (hEd 0 (by wr_omega)).trans e0
    have hEn2 : E[1 + ((Ps.take i).flatMap Path.encode).length + 1 + Ps[i].verts.length]'(by wr_omega) =
        Ps[i].edges.length := by
      have h := (hEd (1 + Ps[i].verts.length) (by wr_omega)).trans e1
      convert h using 2; wr_omega
    sep_step
    sep_step; rw [hEn1] at hn1; subst n1
    sep_step
    have hn2' : n2 = Ps[i].edges.length := by
      rw [hn2]
      convert hEn2 using 2; wr_omega
    subst hn2'
    sep_run
  · sep_apply (show Assn.list pOut (offs.take Ps.length ++ List.replicate (Ps.length - Ps.length) 0) =
      Assn.list pOut offs by
      rw [Nat.sub_self, List.replicate_zero, List.append_nil, ← hoffsL, List.take_length])
    rw [List.take_length]
    sep_run
    exact hEL.symm

/-! ## 3. `lcRunMidPath`: build `lcMidPath radX ax bx mid radY ay by_` -/

private lemma subpath_verts_eq_slice (P : Path) {lo hi : ℕ}
    (hle : lo ≤ hi) (hlt : hi < P.verts.length) :
    (P.subpath lo hi).verts = (P.verts.drop lo).take (hi - lo + 1) := by
  apply List.ext_getElem
  · simp [Path.subpath]; wr_omega
  · intro i h1 h2
    simp only [Path.subpath, List.getElem_map, List.getElem_range, List.getElem_take,
      List.getElem_drop]
    exact List.getD_eq_getElem _ _ (by simp [Path.subpath] at h1; wr_omega)

private lemma subpath_edges_eq_slice (P : Path) {lo hi : ℕ}
    (hle : lo ≤ hi) (hlt : hi ≤ P.edges.length) :
    (P.subpath lo hi).edges = (P.edges.drop lo).take (hi - lo) := by
  apply List.ext_getElem
  · simp [Path.subpath]; wr_omega
  · intro i h1 h2
    simp only [Path.subpath, List.getElem_map, List.getElem_range, List.getElem_take,
      List.getElem_drop]
    exact List.getD_eq_getElem _ _ (by simp [Path.subpath] at h1; wr_omega)

private lemma list_reverse_tail_eq_take_reverse (L : List ℕ) {lo hi : ℕ}
    (hle : lo ≤ hi) (hlt : hi < L.length) :
    ((L.drop lo).take (hi - lo + 1)).reverse.tail = ((L.drop lo).take (hi - lo)).reverse := by
  have htake : (L.drop lo).take (hi - lo + 1) =
      (L.drop lo).take (hi - lo) ++ [L[hi]'hlt] := by
    rw [List.take_succ_eq_append_getElem (by simp; wr_omega)]
    simp [show lo + (hi - lo) = hi by wr_omega]
  rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append, List.tail_cons]

@[expose] public section

/-- Input of `lcRunMidPath`. -/
structure LcRunMidPathInput where
  radX : Path
  ax : ℕ
  bx : ℕ
  mid : Path
  radY : Path
  ay : ℕ
  by_ : ℕ
  capV : ℕ
  capE : ℕ

/-- Write `lcMidPath radX ax bx mid radY ay by_` into `(pOutV, pOutE)` via six calls to
`lcCopyRevSlice`, returning its edge count (`|verts| = ret + 1`). -/
wram_def lcRunMidPath (copyRev : ℕ)
    (pRXV, pRXE, ax, bx, pMidV, pMidE, lm, pRYV, pRYE, ay, by_, pOutV, pOutE) {
  lx := bx - ax
  ly := by_ - ay
  r0 := copyRev(pRXV, ax, lx + 1, pOutV, 0, 0)
  r1 := copyRev(pMidV, 1, lm, pOutV, lx + 1, 0)
  r2 := copyRev(pRYV, ay, ly, pOutV, lx + 1 + lm, 1)
  r3 := copyRev(pRXE, ax, lx, pOutE, 0, 0)
  r4 := copyRev(pMidE, 0, lm, pOutE, lx, 0)
  r5 := copyRev(pRYE, ay, ly, pOutE, lx + lm, 1)
  return lx + lm + ly
}

/-- Specification of `lcRunMidPath`. -/
def lcRunMidPathSpec (w : ℕ) : Spec LcRunMidPathInput where
  pre := fun x args =>
    ⨆ (pRXV : ℕ) (pRXE : ℕ) (pMidV : ℕ) (pMidE : ℕ) (pRYV : ℕ) (pRYE : ℕ)
      (pOutV : ℕ) (pOutE : ℕ),
      let lx := x.bx - x.ax
      let lm := x.mid.edges.length
      let ly := x.by_ - x.ay
      ⌜args = [pRXV, pRXE, x.ax, x.bx, pMidV, pMidE, lm, pRYV, pRYE, x.ay, x.by_, pOutV, pOutE] ∧
        x.ax ≤ x.bx ∧ x.bx < x.radX.verts.length ∧ x.bx ≤ x.radX.edges.length ∧
        lm + 1 = x.mid.verts.length ∧
        x.ay ≤ x.by_ ∧ x.by_ < x.radY.verts.length ∧ x.by_ ≤ x.radY.edges.length ∧
        lx + lm + ly + 1 ≤ x.capV ∧ lx + lm + ly ≤ x.capE ∧
        pRXV + x.radX.verts.length < 2 ^ w ∧ pRXE + x.radX.edges.length < 2 ^ w ∧
        pMidV + x.mid.verts.length < 2 ^ w ∧ pMidE + lm < 2 ^ w ∧
        pRYV + x.radY.verts.length < 2 ^ w ∧ pRYE + x.radY.edges.length < 2 ^ w ∧
        pOutV + x.capV < 2 ^ w ∧ pOutE + x.capE < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pRXV x.radX.verts * Assn.list pRXE x.radX.edges *
      Assn.list pMidV x.mid.verts * Assn.list pMidE x.mid.edges *
      Assn.list pRYV x.radY.verts * Assn.list pRYE x.radY.edges *
      Assn.free pOutV x.capV * Assn.free pOutE x.capE
  post := fun x args ret =>
    ⨆ (pRXV : ℕ) (pRXE : ℕ) (pMidV : ℕ) (pMidE : ℕ) (pRYV : ℕ) (pRYE : ℕ)
      (pOutV : ℕ) (pOutE : ℕ),
      let P := lcMidPath x.radX x.ax x.bx x.mid x.radY x.ay x.by_
      ⌜args = [pRXV, pRXE, x.ax, x.bx, pMidV, pMidE, x.mid.edges.length,
          pRYV, pRYE, x.ay, x.by_, pOutV, pOutE] ∧
        ret = P.edges.length ∧ P.edges.length + 1 = P.verts.length⌝ *
      Assn.list pRXV x.radX.verts * Assn.list pRXE x.radX.edges *
      Assn.list pMidV x.mid.verts * Assn.list pMidE x.mid.edges *
      Assn.list pRYV x.radY.verts * Assn.list pRYE x.radY.edges *
      Assn.list pOutV P.verts * Assn.free (pOutV + P.verts.length) (x.capV - P.verts.length) *
      Assn.list pOutE P.edges * Assn.free (pOutE + P.edges.length) (x.capE - P.edges.length)

/-- Cost of `lcRunMidPath`. -/
def lcRunMidPathCost (x : LcRunMidPathInput) : ℕ :=
  140 * ((x.bx - x.ax) + x.mid.edges.length + (x.by_ - x.ay)) + 360

end

private lemma lcRun_patch_pref (A B : List ℕ) (n m k : ℕ) (hA : A.length = n) (_hB : B.length = m) :
    (A ++ List.replicate k 0).take n ++ B ++ (A ++ List.replicate k 0).drop (n + m) =
      (A ++ B) ++ List.replicate (k - m) 0 := by
  have h1 : (A ++ List.replicate k 0).take n = A := by rw [← hA, List.take_left]
  have h2 : (A ++ List.replicate k 0).drop (n + m) = List.replicate (k - m) 0 := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by wr_omega), List.nil_append, hA,
      Nat.add_sub_cancel_left, List.drop_replicate]
  rw [h1, h2]

set_option maxHeartbeats 1200000 in
public theorem lcRunMidPath_meets {w : ℕ} {p : Program} {fn copyRev : ℕ}
    (hp : p.procs[fn]? = some (lcRunMidPath copyRev))
    (hcr : Meets w p copyRev ((lcCopyRevSliceSpec w).withCost fun x _ => lcCopyRevSliceCost x.len)) :
    Meets w p fn ((lcRunMidPathSpec w).withCost fun x _ => lcRunMidPathCost x) := by
  sep_enter x with hax hbxV hbxE hmidL hay hbyV hbyE hcapV hcapE hpRXV hpRXE hpMV hpME
    hpRYV hpRYE hpOV hpOE hw1
  rcases x with ⟨radX, ax, bx, mid, radY, ay, by_, capV, capE⟩
  dsimp only [lcRunMidPathCost] at *
  wr_set lx := bx - ax
  wr_set lm := mid.edges.length
  wr_set ly := by_ - ay
  wr_set sxV := (radX.verts.drop ax).take (lx + 1) with hsxV
  wr_set smV := (mid.verts.drop 1).take lm with hsmV
  wr_set syV := ((radY.verts.drop ay).take ly).reverse with hsyV
  wr_set sxE := (radX.edges.drop ax).take lx with hsxE
  wr_set smE := (mid.edges.drop 0).take lm with hsmE
  wr_set syE := ((radY.edges.drop ay).take ly).reverse with hsyE
  have hsxVL : sxV.length = lx + 1 := by simp [sxV]; wr_omega
  have hsmVL : smV.length = lm := by simp [smV]; wr_omega
  have hsyVL : syV.length = ly := by simp [syV]; wr_omega
  have hsxEL : sxE.length = lx := by simp [sxE]; wr_omega
  have hsmEL : smE.length = lm := by simp [smE]; wr_omega
  have hsyEL : syE.length = ly := by simp [syE]; wr_omega
  have hPV : (lcMidPath radX ax bx mid radY ay by_).verts = sxV ++ smV ++ syV := by
    simp only [lcMidPath, Path.append, Path.reverse]
    rw [subpath_verts_eq_slice radX hax hbxV, subpath_verts_eq_slice radY hay hbyV,
      list_reverse_tail_eq_take_reverse radY.verts hay hbyV]
    have hmt : mid.verts.tail = smV := by
      simp only [smV, List.drop_one]
      rw [List.take_of_length_le (by simp; wr_omega)]
    rw [hmt]
  have hPE : (lcMidPath radX ax bx mid radY ay by_).edges = sxE ++ smE ++ syE := by
    simp only [lcMidPath, Path.append, Path.reverse]
    rw [subpath_edges_eq_slice radX hax hbxE, subpath_edges_eq_slice radY hay hbyE]
    have hme : mid.edges = smE := by simp [smE, lm]
    rw [hme]
  have hPVL : (lcMidPath radX ax bx mid radY ay by_).verts.length = lx + 1 + lm + ly := by
    rw [hPV]; simp [hsxVL, hsmVL, hsyVL]; wr_omega
  have hPEL : (lcMidPath radX ax bx mid radY ay by_).edges.length = lx + lm + ly := by
    rw [hPE]; simp [hsxEL, hsmEL, hsyEL]; wr_omega
  sep_apply (show Assn.free pOutV capV = Assn.list pOutV (List.replicate capV 0) by simp [Assn.free])
  sep_apply (show Assn.free pOutE capE = Assn.list pOutE (List.replicate capE 0) by simp [Assn.free])
  sep_step; sep_step
  sep_step from (⟨radX.verts, ax, lx + 1, List.replicate capV 0, 0, 0⟩ : CopyRevSliceInput)
  simp only [↓reduceIte, ← hsxV, List.take_zero, List.nil_append, Nat.zero_add, List.drop_replicate]
  have hv1L : (sxV ++ List.replicate (capV - (lx + 1)) 0).length = capV := by simp [hsxVL]; wr_omega
  sep_step from (⟨mid.verts, 1, lm, sxV ++ List.replicate (capV - (lx + 1)) 0, lx + 1, 0⟩ :
    CopyRevSliceInput)
  simp only [↓reduceIte, ← hsmV]
  rw [lcRun_patch_pref sxV smV (lx + 1) lm (capV - (lx + 1)) hsxVL hsmVL]
  have hv2L : ((sxV ++ smV) ++ List.replicate (capV - (lx + 1) - lm) 0).length = capV := by
    simp [hsxVL, hsmVL]; wr_omega
  sep_step from (⟨radY.verts, ay, ly, (sxV ++ smV) ++ List.replicate (capV - (lx + 1) - lm) 0,
    lx + 1 + lm, 1⟩ : CopyRevSliceInput)
  simp only [show (1 : ℕ) ≠ 0 by wr_omega, ↓reduceIte, ← hsyV]
  rw [lcRun_patch_pref (sxV ++ smV) syV (lx + 1 + lm) ly _ (by simp [hsxVL, hsmVL]) hsyVL,
    ← hPV, show capV - (lx + 1) - lm - ly = capV - (lcMidPath radX ax bx mid radY ay by_).verts.length by
      wr_omega]
  sep_apply (show Assn.list pOutV ((lcMidPath radX ax bx mid radY ay by_).verts ++
      List.replicate (capV - (lcMidPath radX ax bx mid radY ay by_).verts.length) 0) =
      Assn.list pOutV (lcMidPath radX ax bx mid radY ay by_).verts *
      Assn.free (pOutV + (lcMidPath radX ax bx mid radY ay by_).verts.length)
        (capV - (lcMidPath radX ax bx mid radY ay by_).verts.length) by
    rw [Assn.list_append]; rfl)
  sep_step from (⟨radX.edges, ax, lx, List.replicate capE 0, 0, 0⟩ : CopyRevSliceInput)
  simp only [↓reduceIte, ← hsxE, List.take_zero, List.nil_append, Nat.zero_add, List.drop_replicate]
  have he1L : (sxE ++ List.replicate (capE - lx) 0).length = capE := by simp [hsxEL]; wr_omega
  sep_step from (⟨mid.edges, 0, lm, sxE ++ List.replicate (capE - lx) 0, lx, 0⟩ : CopyRevSliceInput)
  simp only [↓reduceIte, ← hsmE]
  rw [lcRun_patch_pref sxE smE lx lm (capE - lx) hsxEL hsmEL]
  have he2L : ((sxE ++ smE) ++ List.replicate (capE - lx - lm) 0).length = capE := by
    simp [hsxEL, hsmEL]; wr_omega
  sep_step from (⟨radY.edges, ay, ly, (sxE ++ smE) ++ List.replicate (capE - lx - lm) 0,
    lx + lm, 1⟩ : CopyRevSliceInput)
  simp only [show (1 : ℕ) ≠ 0 by wr_omega, ↓reduceIte, ← hsyE]
  rw [lcRun_patch_pref (sxE ++ smE) syE (lx + lm) ly _ (by simp [hsxEL, hsmEL]) hsyEL,
    ← hPE, show capE - lx - lm - ly = capE - (lcMidPath radX ax bx mid radY ay by_).edges.length by
      wr_omega]
  sep_apply (show Assn.list pOutE ((lcMidPath radX ax bx mid radY ay by_).edges ++
      List.replicate (capE - (lcMidPath radX ax bx mid radY ay by_).edges.length) 0) =
      Assn.list pOutE (lcMidPath radX ax bx mid radY ay by_).edges *
      Assn.free (pOutE + (lcMidPath radX ax bx mid radY ay by_).edges.length)
        (capE - (lcMidPath radX ax bx mid radY ay by_).edges.length) by
    rw [Assn.list_append]; rfl)
  dsimp only [lcCopyRevSliceCost]
  sep_run

/-! ## 4. `lcRunWriteRing4Base` and `lcRunWriteCrossBase` -/

@[expose] public section

/-- Write the 48-word `letterRing4BaseT1` at `pT1` and 48-word `letterRing4BaseVCls` at `pVCls`. -/
wram_def lcRunWriteRing4Base (write10 : ℕ) (pT1, pVCls) {
  r := write10(pT1, 0, 13, 4, 32, 38, 1, 8, 36, 42, 5, 12)
  r := write10(pT1, 10, 40, 46, 9, 0, 44, 34, 29, 20, 33, 39)
  r := write10(pT1, 20, 17, 24, 37, 43, 21, 28, 41, 47, 25, 16)
  r := write10(pT1, 30, 45, 35, 2, 18, 15, 31, 6, 22, 3, 19)
  mem[pT1 + 40] := 10; mem[pT1 + 41] := 26; mem[pT1 + 42] := 7; mem[pT1 + 43] := 23
  mem[pT1 + 44] := 14; mem[pT1 + 45] := 30; mem[pT1 + 46] := 11; mem[pT1 + 47] := 27
  r := write10(pVCls, 0, 0, 1, 0, 1, 1, 2, 1, 2, 2, 3)
  r := write10(pVCls, 10, 2, 3, 3, 0, 3, 0, 4, 5, 4, 5)
  r := write10(pVCls, 20, 5, 6, 5, 6, 6, 7, 6, 7, 7, 4)
  r := write10(pVCls, 30, 7, 4, 0, 4, 0, 4, 1, 5, 1, 5)
  mem[pVCls + 40] := 2; mem[pVCls + 41] := 6; mem[pVCls + 42] := 2; mem[pVCls + 43] := 6
  mem[pVCls + 44] := 3; mem[pVCls + 45] := 7; mem[pVCls + 46] := 3; mem[pVCls + 47] := 7
  return 0
}

def lcRunWriteRing4BaseSpec (w : ℕ) : Spec Unit where
  pre := fun _ args =>
    ⨆ (pT1 : ℕ) (pVCls : ℕ),
      ⌜args = [pT1, pVCls] ∧ pT1 + 48 < 2 ^ w ∧ pVCls + 48 < 2 ^ w ∧ 48 < 2 ^ w⌝ *
      Assn.free pT1 48 * Assn.free pVCls 48
  post := fun _ args ret =>
    ⨆ (pT1 : ℕ) (pVCls : ℕ),
      ⌜args = [pT1, pVCls] ∧ ret = 0⌝ *
      Assn.list pT1 letterRing4BaseT1 * Assn.list pVCls letterRing4BaseVCls

def lcRunWriteRing4BaseCost : ℕ := 2400

/-- Write the 24-word `crosscapBaseT1` at `pT1` and 24-word `crosscapBaseVCls` at `pVCls`. -/
wram_def lcRunWriteCrossBase (write10 : ℕ) (pT1, pVCls) {
  r := write10(pT1, 0, 13, 4, 23, 18, 1, 8, 16, 20, 5, 12)
  r := write10(pT1, 10, 22, 19, 9, 0, 17, 21, 6, 14, 3, 11)
  mem[pT1 + 20] := 7; mem[pT1 + 21] := 15; mem[pT1 + 22] := 10; mem[pT1 + 23] := 2
  r := write10(pVCls, 0, 0, 1, 0, 1, 1, 2, 1, 2, 2, 3)
  r := write10(pVCls, 10, 2, 3, 3, 0, 3, 0, 1, 3, 1, 3)
  mem[pVCls + 20] := 2; mem[pVCls + 21] := 0; mem[pVCls + 22] := 2; mem[pVCls + 23] := 0
  return 0
}

def lcRunWriteCrossBaseSpec (w : ℕ) : Spec Unit where
  pre := fun _ args =>
    ⨆ (pT1 : ℕ) (pVCls : ℕ),
      ⌜args = [pT1, pVCls] ∧ pT1 + 24 < 2 ^ w ∧ pVCls + 24 < 2 ^ w ∧ 24 < 2 ^ w⌝ *
      Assn.free pT1 24 * Assn.free pVCls 24
  post := fun _ args ret =>
    ⨆ (pT1 : ℕ) (pVCls : ℕ),
      ⌜args = [pT1, pVCls] ∧ ret = 0⌝ *
      Assn.list pT1 crosscapBaseT1 * Assn.list pVCls crosscapBaseVCls

def lcRunWriteCrossBaseCost : ℕ := 1400

end

set_option maxHeartbeats 1200000 in
public theorem lcRunWriteRing4Base_meets {w : ℕ} {p : Program} {fn write10 : ℕ}
    (hp : p.procs[fn]? = some (lcRunWriteRing4Base write10))
    (hw10 : Meets w p write10 ((lcWrite10Spec w).withCost fun _ _ => lcWrite10Cost)) :
    Meets w p fn ((lcRunWriteRing4BaseSpec w).withCost fun _ _ => lcRunWriteRing4BaseCost) := by
  sep_enter _ with hp1 hp2 hw48
  dsimp only [lcRunWriteRing4BaseCost]
  sep_apply (show Assn.free pT1 48 = Assn.list pT1 ([] ++ List.replicate 48 0) from rfl)
  sep_apply (show Assn.free pVCls 48 = Assn.list pVCls ([] ++ List.replicate 48 0) from rfl)
  sep_step from (⟨[], 48, 13, 4, 32, 38, 1, 8, 36, 42, 5, 12⟩ : Write10Input)
  sep_step from (⟨[13, 4, 32, 38, 1, 8, 36, 42, 5, 12], 38,
    40, 46, 9, 0, 44, 34, 29, 20, 33, 39⟩ : Write10Input)
  sep_step from (⟨[13, 4, 32, 38, 1, 8, 36, 42, 5, 12] ++ [40, 46, 9, 0, 44, 34, 29, 20, 33, 39],
    28, 17, 24, 37, 43, 21, 28, 41, 47, 25, 16⟩ : Write10Input)
  sep_step from (⟨[13, 4, 32, 38, 1, 8, 36, 42, 5, 12] ++ [40, 46, 9, 0, 44, 34, 29, 20, 33, 39] ++
    [17, 24, 37, 43, 21, 28, 41, 47, 25, 16], 18,
    45, 35, 2, 18, 15, 31, 6, 22, 3, 19⟩ : Write10Input)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step from (⟨[], 48, 0, 1, 0, 1, 1, 2, 1, 2, 2, 3⟩ : Write10Input)
  sep_step from (⟨[0, 1, 0, 1, 1, 2, 1, 2, 2, 3], 38, 2, 3, 3, 0, 3, 0, 4, 5, 4, 5⟩ : Write10Input)
  sep_step from (⟨[0, 1, 0, 1, 1, 2, 1, 2, 2, 3] ++ [2, 3, 3, 0, 3, 0, 4, 5, 4, 5], 28,
    5, 6, 5, 6, 6, 7, 6, 7, 7, 4⟩ : Write10Input)
  sep_step from (⟨[0, 1, 0, 1, 1, 2, 1, 2, 2, 3] ++ [2, 3, 3, 0, 3, 0, 4, 5, 4, 5] ++
    [5, 6, 5, 6, 6, 7, 6, 7, 7, 4], 18, 7, 4, 0, 4, 0, 4, 1, 5, 1, 5⟩ : Write10Input)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  dsimp only [lcWrite10Cost]
  sep_run

set_option maxHeartbeats 800000 in
public theorem lcRunWriteCrossBase_meets {w : ℕ} {p : Program} {fn write10 : ℕ}
    (hp : p.procs[fn]? = some (lcRunWriteCrossBase write10))
    (hw10 : Meets w p write10 ((lcWrite10Spec w).withCost fun _ _ => lcWrite10Cost)) :
    Meets w p fn ((lcRunWriteCrossBaseSpec w).withCost fun _ _ => lcRunWriteCrossBaseCost) := by
  sep_enter _ with hp1 hp2 hw24
  dsimp only [lcRunWriteCrossBaseCost]
  sep_apply (show Assn.free pT1 24 = Assn.list pT1 ([] ++ List.replicate 24 0) from rfl)
  sep_apply (show Assn.free pVCls 24 = Assn.list pVCls ([] ++ List.replicate 24 0) from rfl)
  sep_step from (⟨[], 24, 13, 4, 23, 18, 1, 8, 16, 20, 5, 12⟩ : Write10Input)
  sep_step from (⟨[13, 4, 23, 18, 1, 8, 16, 20, 5, 12], 14,
    22, 19, 9, 0, 17, 21, 6, 14, 3, 11⟩ : Write10Input)
  sep_step; sep_step; sep_step; sep_step
  sep_step from (⟨[], 24, 0, 1, 0, 1, 1, 2, 1, 2, 2, 3⟩ : Write10Input)
  sep_step from (⟨[0, 1, 0, 1, 1, 2, 1, 2, 2, 3], 14,
    2, 3, 3, 0, 3, 0, 1, 3, 1, 3⟩ : Write10Input)
  sep_step; sep_step; sep_step; sep_step
  dsimp only [lcWrite10Cost]
  sep_run

/-! ## 5. `lcRunUnpackGraphEdges`: extract `graphEdgeU G` and `graphEdgeV G` from `G.encode` -/

private lemma graph_encode_getElem_u (G : Graph) {e : ℕ} (he : e < G.m) :
    G.encode[2 * e + 2]'(by
      have h : G.encode.length = 2 + 2 * G.m := by
        unfold Graph.encode encPairs Graph.m
        simp only [List.length_cons]
        have hfl : (G.edges.flatMap fun p => [p.1, p.2]).length = 2 * G.edges.length := by
          induction G.edges with | nil => simp | cons a tl _ => simp; wr_omega
        wr_omega
      wr_omega) = (G.edge ⟨e, he⟩).1 := by
  have hfl : ∀ (es : List (ℕ × ℕ)) (i : ℕ) (hi : i < es.length),
      (es.flatMap fun p => [p.1, p.2])[2 * i]'(by
        have : (es.flatMap fun p => [p.1, p.2]).length = 2 * es.length := by
          induction es with | nil => simp | cons a tl _ => simp; wr_omega
        wr_omega) = (es[i]'hi).1 := by
    intro es
    induction es with
    | nil => intro i hi; simp at hi
    | cons a tl ih =>
      intro i hi
      cases i with
      | zero => simp
      | succ j =>
        have hj : j < tl.length := by simp at hi; wr_omega
        simpa [Nat.mul_succ, Nat.add_assoc] using ih j hj
  simpa [Graph.encode, encPairs, Graph.edge] using hfl G.edges e he

private lemma graph_encode_getElem_v (G : Graph) {e : ℕ} (he : e < G.m) :
    G.encode[2 * e + 3]'(by
      have h : G.encode.length = 2 + 2 * G.m := by
        unfold Graph.encode encPairs Graph.m
        simp only [List.length_cons]
        have hfl : (G.edges.flatMap fun p => [p.1, p.2]).length = 2 * G.edges.length := by
          induction G.edges with | nil => simp | cons a tl _ => simp; wr_omega
        wr_omega
      wr_omega) = (G.edge ⟨e, he⟩).2 := by
  have hfl : ∀ (es : List (ℕ × ℕ)) (i : ℕ) (hi : i < es.length),
      (es.flatMap fun p => [p.1, p.2])[2 * i + 1]'(by
        have : (es.flatMap fun p => [p.1, p.2]).length = 2 * es.length := by
          induction es with | nil => simp | cons a tl _ => simp; wr_omega
        wr_omega) = (es[i]'hi).2 := by
    intro es
    induction es with
    | nil => intro i hi; simp at hi
    | cons a tl ih =>
      intro i hi
      cases i with
      | zero => simp
      | succ j =>
        have hj : j < tl.length := by simp at hi; wr_omega
        simpa [Nat.mul_succ, Nat.add_assoc] using ih j hj
  simpa [Graph.encode, encPairs, Graph.edge, Nat.add_assoc] using hfl G.edges e he

@[expose] public section

/-- Extract `graphEdgeU G` and `graphEdgeV G` from `G.encode` at `pG` in `O(G.m + 1)` time. -/
wram_def lcRunUnpackGraphEdges (pG, m, pEU, pEV) {
  for e in 0 .. m {
    u := mem[pG + 2 + 2 * e]
    v := mem[pG + 2 + 2 * e + 1]
    mem[pEU + e] := u
    mem[pEV + e] := v
  }
  return 0
}

/-- Specification of `lcRunUnpackGraphEdges`. -/
def lcRunUnpackGraphEdgesSpec (w : ℕ) : Spec Graph where
  pre := fun G args =>
    ⨆ (pG : ℕ) (pEU : ℕ) (pEV : ℕ),
      ⌜args = [pG, G.m, pEU, pEV] ∧
        pG + G.encode.length < 2 ^ w ∧ pEU + G.m < 2 ^ w ∧ pEV + G.m < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pG G.encode * Assn.free pEU G.m * Assn.free pEV G.m
  post := fun G args ret =>
    ⨆ (pG : ℕ) (pEU : ℕ) (pEV : ℕ),
      ⌜args = [pG, G.m, pEU, pEV] ∧ ret = 0⌝ *
      Assn.list pG G.encode * Assn.list pEU (graphEdgeU G) * Assn.list pEV (graphEdgeV G)

/-- Cost of `lcRunUnpackGraphEdges`: `O(G.m + 1)`. -/
def lcRunUnpackGraphEdgesCost (m : ℕ) : ℕ := 65 * m + 30

end

public theorem lcRunUnpackGraphEdges_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lcRunUnpackGraphEdges) :
    Meets w p fn ((lcRunUnpackGraphEdgesSpec w).withCost fun G _ => lcRunUnpackGraphEdgesCost G.m) := by
  sep_enter G with hpG hpU hpV hw2
  dsimp only [lcRunUnpackGraphEdgesCost]
  have hGL : G.encode.length = 2 + 2 * G.m := by
    unfold Graph.encode encPairs Graph.m
    simp only [List.length_cons]
    have hfl : (G.edges.flatMap fun p => [p.1, p.2]).length = 2 * G.edges.length := by
      induction G.edges with | nil => simp | cons a tl _ => simp; wr_omega
    wr_omega
  have hUL : (graphEdgeU G).length = G.m := by simp [graphEdgeU]
  have hVL : (graphEdgeV G).length = G.m := by simp [graphEdgeV]
  sep_apply (show Assn.free pEU G.m = Assn.list pEU ((graphEdgeU G).take 0 ++ List.replicate (G.m - 0) 0) by
    simp [Assn.free])
  sep_apply (show Assn.free pEV G.m = Assn.list pEV ((graphEdgeV G).take 0 ++ List.replicate (G.m - 0) 0) by
    simp [Assn.free])
  sep_for (fun e (st : ℕ × ℕ) =>
    ⟨[pG, G.m, pEU, pEV, e, st.1, st.2], e ≤ G.m, 55 * (G.m - e) + 4,
     [Assn.list pG G.encode,
      Assn.list pEU ((graphEdgeU G).take e ++ List.replicate (G.m - e) 0),
      Assn.list pEV ((graphEdgeV G).take e ++ List.replicate (G.m - e) 0)]⟩) with ⟨u0, v0⟩
  · have he : e < G.m := by wr_omega
    have hgu := graph_encode_getElem_u G he
    have hgv := graph_encode_getElem_v G he
    have hEu : (graphEdgeU G)[e]'(by wr_omega) = (G.edge ⟨e, he⟩).1 := by simp [graphEdgeU]
    have hEv : (graphEdgeV G)[e]'(by wr_omega) = (G.edge ⟨e, he⟩).2 := by simp [graphEdgeV]
    have hsetU : ((graphEdgeU G).take e ++ List.replicate (G.m - e) 0).set e (G.edge ⟨e, he⟩).1 =
        (graphEdgeU G).take (e + 1) ++ List.replicate (G.m - (e + 1)) 0 := by
      have h := surf_set_acc ((graphEdgeU G).take e) (show 0 < G.m - e by wr_omega) (G.edge ⟨e, he⟩).1
      rw [List.length_take_of_le (by wr_omega)] at h
      rw [h, ← hEu, List.take_succ_eq_append_getElem (by wr_omega), show G.m - e - 1 = G.m - (e + 1) by wr_omega]
    have hsetV : ((graphEdgeV G).take e ++ List.replicate (G.m - e) 0).set e (G.edge ⟨e, he⟩).2 =
        (graphEdgeV G).take (e + 1) ++ List.replicate (G.m - (e + 1)) 0 := by
      have h := surf_set_acc ((graphEdgeV G).take e) (show 0 < G.m - e by wr_omega) (G.edge ⟨e, he⟩).2
      rw [List.length_take_of_le (by wr_omega)] at h
      rw [h, ← hEv, List.take_succ_eq_append_getElem (by wr_omega), show G.m - e - 1 = G.m - (e + 1) by wr_omega]
    sep_step; rw [hgu] at hu; subst u
    sep_step; rw [hgv] at hv; subst v
    sep_run
  · sep_apply (show Assn.list pEU ((graphEdgeU G).take G.m ++ List.replicate (G.m - G.m) 0) =
      Assn.list pEU (graphEdgeU G) by rw [Nat.sub_self, List.replicate_zero, List.append_nil, ← hUL, List.take_length])
    sep_apply (show Assn.list pEV ((graphEdgeV G).take G.m ++ List.replicate (G.m - G.m) 0) =
      Assn.list pEV (graphEdgeV G) by rw [Nat.sub_self, List.replicate_zero, List.append_nil, ← hVL, List.take_length])
    sep_run

end MinorDecomp
