/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueStrip
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereBase1
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Part 4c: On-the-Fly Cycle Splicing (`lhRunSpliceSeg` & `lhRunSplice8`)

Splices 8 paths (each optionally reversed on the fly when `rev = 1`) directly into `(pOutV, pOutE)`
using `lcCopyRevSlice`, producing `gluePathsToCycle` (`= spliceCycleDet`) without allocating
intermediate reversed copies or segment-CSR scratch buffers.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Orient a path forward (`rev = 0`) or reversed (`rev ≠ 0`). -/
def lhRunOrientPath (P : Path) (rev : ℕ) : Path :=
  if rev = 0 then P else P.reverse

/-- Input index for `lhRunSpliceSeg`. -/
structure LhRunSpliceSegInput where
  P : Path
  rev : ℕ
  prefV : List ℕ
  prefE : List ℕ
  cap : ℕ

/-- Cost of `lhRunSpliceSeg`. -/
def lhRunSpliceSegCost (lenE : ℕ) : ℕ :=
  130 * lenE + 200

/-- Append one (optionally reversed) path's `dropLast` vertices and edges into `(pOutV, pOutE)` at
offset `off`, returning `off + lenE`. -/
wram_def lhRunSpliceSeg (copyP : ℕ) (pV, pE, lenE, rev, pOutV, pOutE, off) {
  d0 := copyP(pV, rev, lenE, pOutV, off, rev)
  d1 := copyP(pE, 0, lenE, pOutE, off, rev)
  return off + lenE
}

/-- Specification of `lhRunSpliceSeg`. -/
def lhRunSpliceSegSpec (w : ℕ) : Spec LhRunSpliceSegInput where
  pre := fun x args =>
    ⨆ (pV : ℕ) (pE : ℕ) (pOutV : ℕ) (pOutE : ℕ),
      let L := x.P.edges.length
      ⌜args = [pV, pE, L, x.rev, pOutV, pOutE, x.prefV.length] ∧
        (x.rev = 0 ∨ x.rev = 1) ∧
        L + 1 = x.P.verts.length ∧
        x.prefE.length = x.prefV.length ∧
        x.prefV.length + L ≤ x.cap ∧
        pV + x.P.verts.length < 2 ^ w ∧ pE + L < 2 ^ w ∧
        pOutV + x.cap < 2 ^ w ∧ pOutE + x.cap < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pV x.P.verts *
      Assn.list pE x.P.edges *
      Assn.list pOutV (x.prefV ++ List.replicate (x.cap - x.prefV.length) 0) *
      Assn.list pOutE (x.prefE ++ List.replicate (x.cap - x.prefE.length) 0)
  post := fun x args ret =>
    ⨆ (pV : ℕ) (pE : ℕ) (pOutV : ℕ) (pOutE : ℕ),
      let Q := lhRunOrientPath x.P x.rev
      let nV := x.prefV ++ Q.verts.dropLast
      let nE := x.prefE ++ Q.edges
      ⌜args = [pV, pE, x.P.edges.length, x.rev, pOutV, pOutE, x.prefV.length] ∧
        ret = nV.length ∧ nE.length = nV.length⌝ *
      Assn.list pV x.P.verts *
      Assn.list pE x.P.edges *
      Assn.list pOutV (nV ++ List.replicate (x.cap - nV.length) 0) *
      Assn.list pOutE (nE ++ List.replicate (x.cap - nE.length) 0)

/-- Input index for `lhRunSplice8`. -/
structure LhRunSplice8Input where
  segs : List Path
  revs : List ℕ
  segVPtrs : List ℕ
  segEPtrs : List ℕ
  cap : ℕ

/-- Cost of `lhRunSplice8`. -/
def lhRunSplice8Cost (totE : ℕ) : ℕ :=
  130 * totE + 2600

/-- Precondition bundle for `lhRunSplice8`. -/
structure LhRunSplice8Valid (w : ℕ) (x : LhRunSplice8Input)
    (pSegVP pSegEP pSegLen pSegRev pOutV pOutE : ℕ) : Prop where
  hS8 : x.segs.length = 8
  hR8 : x.revs.length = 8
  hVP8 : x.segVPtrs.length = 8
  hEP8 : x.segEPtrs.length = 8
  hRev01 : ∀ j < 8, x.revs.getD j 0 = 0 ∨ x.revs.getD j 0 = 1
  hSegEL : ∀ j < 8, (x.segs.getD j ⟨[], []⟩).edges.length + 1 =
    (x.segs.getD j ⟨[], []⟩).verts.length
  hTotLe : (x.segs.map fun P => P.edges.length).sum ≤ x.cap
  hpSegVP : pSegVP + 8 < 2 ^ w
  hpSegEP : pSegEP + 8 < 2 ^ w
  hpSegLen : pSegLen + 8 < 2 ^ w
  hpSegRev : pSegRev + 8 < 2 ^ w
  hVFit : ∀ j < 8, x.segVPtrs.getD j 0 + (x.segs.getD j ⟨[], []⟩).verts.length < 2 ^ w
  hEFit : ∀ j < 8, x.segEPtrs.getD j 0 + (x.segs.getD j ⟨[], []⟩).edges.length < 2 ^ w
  hpOutV : pOutV + x.cap < 2 ^ w
  hpOutE : pOutE + x.cap < 2 ^ w
  hw1 : 1 < 2 ^ w

/-- Splice 8 (optionally reversed) paths into `(pOutV, pOutE)`, returning `C.edges.length`. -/
wram_def lhRunSplice8 (spliceSegP : ℕ) (pSegVP, pSegEP, pSegLen, pSegRev, pOutV, pOutE) {
  off := 0
  for j in 0 .. 8 {
    pV := mem[pSegVP + j]
    pE := mem[pSegEP + j]
    lenE := mem[pSegLen + j]
    rev := mem[pSegRev + j]
    off := spliceSegP(pV, pE, lenE, rev, pOutV, pOutE, off)
    d := 0
  }
  return off
}

/-- Specification of `lhRunSplice8`. -/
def lhRunSplice8Spec (w : ℕ) : Spec LhRunSplice8Input where
  pre := fun x args =>
    ⨆ (pSegVP : ℕ) (pSegEP : ℕ) (pSegLen : ℕ) (pSegRev : ℕ) (pOutV : ℕ) (pOutE : ℕ),
      ⌜args = [pSegVP, pSegEP, pSegLen, pSegRev, pOutV, pOutE] ∧
        LhRunSplice8Valid w x pSegVP pSegEP pSegLen pSegRev pOutV pOutE⌝ *
      Assn.list pSegVP x.segVPtrs *
      Assn.list pSegEP x.segEPtrs *
      Assn.list pSegLen (x.segs.map fun P => P.edges.length) *
      Assn.list pSegRev x.revs *
      lhRunListArrAssn x.segVPtrs (x.segs.map Path.verts) *
      lhRunListArrAssn x.segEPtrs (x.segs.map Path.edges) *
      Assn.free pOutV x.cap *
      Assn.free pOutE x.cap
  post := fun x args ret =>
    ⨆ (pSegVP : ℕ) (pSegEP : ℕ) (pSegLen : ℕ) (pSegRev : ℕ) (pOutV : ℕ) (pOutE : ℕ),
      let C := gluePathsToCycle (List.zipWith lhRunOrientPath x.segs x.revs)
      ⌜args = [pSegVP, pSegEP, pSegLen, pSegRev, pOutV, pOutE] ∧
        ret = C.edges.length ∧ C.verts.length = C.edges.length ∧ C.edges.length ≤ x.cap⌝ *
      Assn.list pSegVP x.segVPtrs *
      Assn.list pSegEP x.segEPtrs *
      Assn.list pSegLen (x.segs.map fun P => P.edges.length) *
      Assn.list pSegRev x.revs *
      lhRunListArrAssn x.segVPtrs (x.segs.map Path.verts) *
      lhRunListArrAssn x.segEPtrs (x.segs.map Path.edges) *
      Assn.list pOutV (C.verts ++ List.replicate (x.cap - C.verts.length) 0) *
      Assn.list pOutE (C.edges ++ List.replicate (x.cap - C.edges.length) 0)

end

private lemma lhRun_dropLast_orient (P : Path) (rev : ℕ) (hrev : rev = 0 ∨ rev = 1)
    (hL : P.edges.length + 1 = P.verts.length) :
    (if rev = 0 then (P.verts.drop rev).take P.edges.length
     else ((P.verts.drop rev).take P.edges.length).reverse) =
      (lhRunOrientPath P rev).verts.dropLast := by
  rcases hrev with rfl | rfl
  · simp only [lhRunOrientPath, ↓reduceIte, List.drop_zero, List.dropLast_eq_take]
    congr 1; wr_omega
  · simp only [lhRunOrientPath, one_ne_zero, ↓reduceIte, Path.reverse]
    cases hvs : P.verts with
    | nil => rw [hvs] at hL; simp at hL
    | cons a rest =>
      rw [hvs] at hL; simp only [List.length_cons] at hL
      have hrl : rest.length = P.edges.length := by wr_omega
      simp only [List.drop_succ_cons, List.drop_zero, List.reverse_cons, List.dropLast_concat]
      rw [← hrl, List.take_length]

private lemma lhRun_edges_orient (P : Path) (rev : ℕ) (hrev : rev = 0 ∨ rev = 1) :
    (if rev = 0 then (P.edges.drop 0).take P.edges.length
     else ((P.edges.drop 0).take P.edges.length).reverse) =
      (lhRunOrientPath P rev).edges := by
  rcases hrev with rfl | rfl <;> simp [lhRunOrientPath, Path.reverse]

private lemma lhRun_orient_lens (P : Path) (rev : ℕ)
    (hL : P.edges.length + 1 = P.verts.length) :
    (lhRunOrientPath P rev).verts.dropLast.length = P.edges.length ∧
    (lhRunOrientPath P rev).edges.length = P.edges.length := by
  unfold lhRunOrientPath
  split_ifs <;> simp [Path.reverse] <;> wr_omega

private lemma lhRun_pad_splice_eq (pref seg : List ℕ) (cap : ℕ)
    (_hle : pref.length + seg.length ≤ cap) :
    (pref ++ List.replicate (cap - pref.length) 0).take pref.length ++ seg ++
      (pref ++ List.replicate (cap - pref.length) 0).drop (pref.length + seg.length) =
    (pref ++ seg) ++ List.replicate (cap - (pref ++ seg).length) 0 := by
  have h1 : (pref ++ List.replicate (cap - pref.length) 0).drop (pref.length + seg.length) =
      (List.replicate (cap - pref.length) 0).drop seg.length := by
    rw [List.drop_append, List.drop_of_length_le (by wr_omega), List.nil_append]
    congr 1; wr_omega
  rw [List.take_left, h1, List.drop_replicate, List.length_append, List.append_assoc,
    show cap - pref.length - seg.length = cap - (pref.length + seg.length) by wr_omega,
    List.append_assoc]

set_option maxHeartbeats 600000 in
/-- Verification of `lhRunSpliceSeg`. -/
public theorem lhRunSpliceSeg_meets {w : ℕ} {p : Program} {fn copyP : ℕ}
    (hfn : p.procs[fn]? = some (lhRunSpliceSeg copyP))
    (hCopy : Meets w p copyP ((lcCopyRevSliceSpec w).withCost fun x _ => lcCopyRevSliceCost x.len)) :
    Meets w p fn ((lhRunSpliceSegSpec w).withCost fun x _ =>
      lhRunSpliceSegCost x.P.edges.length) := by
  sep_enter x with hrev hL hPE hFit hpV hpE hpOV hpOE hw1
  rcases x with ⟨P, rev, prefV, prefE, cap⟩
  dsimp only [lhRunSpliceSegCost] at *
  wr_set L := P.edges.length
  wr_set dstV := prefV ++ List.replicate (cap - prefV.length) 0
  wr_set dstE := prefE ++ List.replicate (cap - prefE.length) 0
  have hdVL : dstV.length = cap := by simp [dstV]; wr_omega
  have hdEL : dstE.length = cap := by simp [dstE]; wr_omega
  sep_step from (⟨P.verts, rev, L, dstV, prefV.length, rev⟩ : CopyRevSliceInput)
  sep_step from (⟨P.edges, 0, L, dstE, prefV.length, rev⟩ : CopyRevSliceInput)
  have hQlens := lhRun_orient_lens P rev hL
  have hVeq : dstV.take prefV.length ++
      (if rev = 0 then (P.verts.drop rev).take L else ((P.verts.drop rev).take L).reverse) ++
      dstV.drop (prefV.length + L) =
      (prefV ++ (lhRunOrientPath P rev).verts.dropLast) ++
        List.replicate (cap - (prefV ++ (lhRunOrientPath P rev).verts.dropLast).length) 0 := by
    rw [lhRun_dropLast_orient P rev hrev hL]
    simpa [dstV, hQlens.1] using
      lhRun_pad_splice_eq prefV (lhRunOrientPath P rev).verts.dropLast cap (by wr_omega)
  have hEeq : dstE.take prefV.length ++
      (if rev = 0 then (P.edges.drop 0).take L else ((P.edges.drop 0).take L).reverse) ++
      dstE.drop (prefV.length + L) =
      (prefE ++ (lhRunOrientPath P rev).edges) ++
        List.replicate (cap - (prefE ++ (lhRunOrientPath P rev).edges).length) 0 := by
    rw [lhRun_edges_orient P rev hrev, ← hPE]
    simpa [dstE, hQlens.2] using
      lhRun_pad_splice_eq prefE (lhRunOrientPath P rev).edges cap (by wr_omega)
  sep_apply (show Assn.list pOutV _ =
      Assn.list pOutV ((prefV ++ (lhRunOrientPath P rev).verts.dropLast) ++
        List.replicate (cap - (prefV ++ (lhRunOrientPath P rev).verts.dropLast).length) 0) from
    congrArg (Assn.list pOutV) hVeq)
  sep_apply (show Assn.list pOutE _ =
      Assn.list pOutE ((prefE ++ (lhRunOrientPath P rev).edges) ++
        List.replicate (cap - (prefE ++ (lhRunOrientPath P rev).edges).length) 0) from
    congrArg (Assn.list pOutE) hEeq)
  sep_step
  dsimp only [lcCopyRevSliceCost]; wr_omega

set_option maxHeartbeats 800000 in
/-- Verification of `lhRunSplice8`. -/
public theorem lhRunSplice8_meets {w : ℕ} {p : Program} {fn spliceSegP : ℕ}
    (hfn : p.procs[fn]? = some (lhRunSplice8 spliceSegP))
    (hSeg : Meets w p spliceSegP ((lhRunSpliceSegSpec w).withCost fun x _ =>
      lhRunSpliceSegCost x.P.edges.length)) :
    Meets w p fn ((lhRunSplice8Spec w).withCost fun x _ =>
      lhRunSplice8Cost (x.segs.map fun P => P.edges.length).sum) := by
  sep_enter x with hVal
  rcases x with ⟨segs, revs, segVPtrs, segEPtrs, cap⟩
  obtain ⟨hS8, hR8, hVP8, hEP8, hRev01, hSegEL, hTotLe, hpSegVP, hpSegEP, hpSegLen, hpSegRev,
    hVFit, hEFit, hpOutV, hpOutE, hw1⟩ := hVal
  change segs.length = 8 at hS8
  change revs.length = 8 at hR8
  change segVPtrs.length = 8 at hVP8
  change segEPtrs.length = 8 at hEP8
  dsimp only [lhRunSplice8Cost] at *
  let ori : List Path := List.zipWith lhRunOrientPath segs revs
  have horiL : ori.length = 8 := by simp [ori, hS8, hR8]
  let prefV (j : ℕ) : List ℕ := (ori.take j).flatMap fun Q => Q.verts.dropLast
  let prefE (j : ℕ) : List ℕ := (ori.take j).flatMap Path.edges
  have hPrefLen : ∀ j ≤ 8, (prefV j).length = ((segs.take j).map fun P => P.edges.length).sum ∧
      (prefE j).length = (prefV j).length := by
    intro j hj
    induction j with
    | zero => simp [prefV, prefE]
    | succ k ih =>
      obtain ⟨ihV, ihE⟩ := ih (by wr_omega)
      have hk : k < 8 := by wr_omega
      have htkO : ori.take (k + 1) = ori.take k ++ [ori[k]'(by wr_omega)] :=
        List.take_succ_eq_append_getElem (by wr_omega)
      have htkS : segs.take (k + 1) = segs.take k ++ [segs[k]'(by wr_omega)] :=
        List.take_succ_eq_append_getElem (by wr_omega)
      have horiK : ori[k]'(by wr_omega) = lhRunOrientPath (segs[k]'(by wr_omega)) (revs[k]'(by wr_omega)) := by
        simp [ori]
      have hQL := lhRun_orient_lens (segs[k]'(by wr_omega)) (revs[k]'(by wr_omega)) (by
        have h := hSegEL k hk
        rwa [List.getD_eq_getElem segs ⟨[], []⟩ (by wr_omega)] at h)
      simp only [prefV, prefE, htkO, htkS, List.flatMap_append, List.flatMap_singleton,
        List.length_append, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, horiK, hQL.1, hQL.2] at ihV ihE ⊢
      exact ⟨by wr_omega, by wr_omega⟩
  sep_apply (show Assn.free pOutV cap = Assn.list pOutV (prefV 0 ++ List.replicate (cap - (prefV 0).length) 0) by
    simp [prefV, Assn.free])
  sep_apply (show Assn.free pOutE cap = Assn.list pOutE (prefE 0 ++ List.replicate (cap - (prefE 0).length) 0) by
    simp [prefE, Assn.free])
  sep_step
  let remCost (j : ℕ) : ℕ :=
    130 * ((segs.drop j).map fun P => P.edges.length).sum + 280 * (8 - j) + 40
  sep_for (fun j (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pSegVP, pSegEP, pSegLen, pSegRev, pOutV, pOutE, (prefV j).length, j,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
     j ≤ 8, remCost j,
     [Assn.list pSegVP segVPtrs, Assn.list pSegEP segEPtrs,
      Assn.list pSegLen (segs.map fun P => P.edges.length),
      Assn.list pSegRev revs,
      lhRunListArrAssn segVPtrs (segs.map Path.verts),
      lhRunListArrAssn segEPtrs (segs.map Path.edges),
      Assn.list pOutV (prefV j ++ List.replicate (cap - (prefV j).length) 0),
      Assn.list pOutE (prefE j ++ List.replicate (cap - (prefE j).length) 0)]⟩)
    with ⟨pV0, pE0, l0, r0, d0⟩
  · have hj : j < 8 := by wr_omega
    have hVSplit := lhRunListArrAssn_split segVPtrs (segs.map Path.verts) (i := j)
      (by simp [hS8]; wr_omega) (by simp [hVP8, hS8])
    have hESplit := lhRunListArrAssn_split segEPtrs (segs.map Path.edges) (i := j)
      (by simp [hS8]; wr_omega) (by simp [hEP8, hS8])
    sep_apply hVSplit; sep_apply hESplit
    sep_step; sep_step; sep_step; sep_step
    subst_vars
    have hPeq : segs[j]'(by wr_omega) = segs.getD j ⟨[], []⟩ := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hReq : revs[j]'(by wr_omega) = revs.getD j 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hVPeq : segVPtrs[j]'(by wr_omega) = segVPtrs.getD j 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hEPeq : segEPtrs[j]'(by wr_omega) = segEPtrs.getD j 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hPL := hPrefLen j (by wr_omega)
    have hPL1 := hPrefLen (j + 1) (by wr_omega)
    have hSumStep : ((segs.take (j + 1)).map fun P => P.edges.length).sum =
        ((segs.take j).map fun P => P.edges.length).sum + (segs[j]'(by wr_omega)).edges.length := by
      rw [List.take_succ_eq_append_getElem (by wr_omega), List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton]
    have hSumLe : ((segs.take (j + 1)).map fun P => P.edges.length).sum ≤
        (segs.map fun P => P.edges.length).sum := by
      conv_rhs => rw [← List.take_append_drop (j + 1) segs]
      rw [List.map_append, List.sum_append]; wr_omega
    have hFitJ : (prefV j).length + (segs[j]'(by wr_omega)).edges.length ≤ cap := by wr_omega
    have hDropStep : ((segs.drop j).map fun P => P.edges.length).sum =
        (segs[j]'(by wr_omega)).edges.length + ((segs.drop (j + 1)).map fun P => P.edges.length).sum := by
      rw [List.drop_eq_getElem_cons (by wr_omega), List.map_cons, List.sum_cons]
    have hRevJ : revs[j]'(by wr_omega) = 0 ∨ revs[j]'(by wr_omega) = 1 := by rw [hReq]; exact hRev01 j hj
    have hELJ : (segs[j]'(by wr_omega)).edges.length + 1 = (segs[j]'(by wr_omega)).verts.length := by
      rw [hPeq]; exact hSegEL j hj
    have hVFitJ : segVPtrs[j]'(by wr_omega) + (segs[j]'(by wr_omega)).verts.length < 2 ^ w := by
      rw [hVPeq, hPeq]; exact hVFit j hj
    have hEFitJ : segEPtrs[j]'(by wr_omega) + (segs[j]'(by wr_omega)).edges.length < 2 ^ w := by
      rw [hEPeq, hPeq]; exact hEFit j hj
    have hPVnext : prefV j ++ (lhRunOrientPath (segs[j]'(by wr_omega)) (revs[j]'(by wr_omega))).verts.dropLast =
        prefV (j + 1) := by
      simp only [prefV, List.take_succ_eq_append_getElem (by wr_omega : j < ori.length),
        List.flatMap_append, List.flatMap_singleton, ori, List.getElem_zipWith]
    have hPEnext : prefE j ++ (lhRunOrientPath (segs[j]'(by wr_omega)) (revs[j]'(by wr_omega))).edges =
        prefE (j + 1) := by
      simp only [prefE, List.take_succ_eq_append_getElem (by wr_omega : j < ori.length),
        List.flatMap_append, List.flatMap_singleton, ori, List.getElem_zipWith]
    sep_step from (⟨segs[j]'(by wr_omega), revs[j]'(by wr_omega), prefV j, prefE j, cap⟩ : LhRunSpliceSegInput)
    subst_vars
    sep_apply (show Assn.list pOutV _ =
        Assn.list pOutV (prefV (j + 1) ++ List.replicate (cap - (prefV (j + 1)).length) 0) by
      rw [hPVnext])
    sep_apply (show Assn.list pOutE _ =
        Assn.list pOutE (prefE (j + 1) ++ List.replicate (cap - (prefE (j + 1)).length) 0) by
      rw [hPEnext])
    sep_apply hVSplit.symm
    sep_apply hESplit.symm
    sep_step
    · dsimp only [remCost, lhRunSpliceSegCost]; rw [hDropStep]; wr_omega
    · rw [hPVnext]
  · have hPV8 : prefV 8 = (gluePathsToCycle ori).verts := by
      simp [prefV, gluePathsToCycle, List.take_of_length_le (by wr_omega : ori.length ≤ 8)]
    have hPE8 : prefE 8 = (gluePathsToCycle ori).edges := by
      simp [prefE, gluePathsToCycle, List.take_of_length_le (by wr_omega : ori.length ≤ 8)]
    have hL8 := hPrefLen 8 le_rfl
    rw [List.take_of_length_le (by wr_omega : segs.length ≤ 8)] at hL8
    rw [hPV8, hPE8] at hL8 ⊢
    sep_step
    all_goals (dsimp only [remCost, ori] at *; try wr_omega)
  · dsimp only [remCost]; simp only [List.drop_zero]; wr_omega

end MinorDecomp
