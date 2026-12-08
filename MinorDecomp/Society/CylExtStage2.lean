module

public import MinorDecomp.Society.CylExtStage1
public import MinorDecomp.Society.CylExtEmit
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 8.1 (`Cylinder`) — Exterior cylindrical rendition Stage 2 & top-level builder

This file implements Stage 2 of the exterior cylindrical rendition builder for **Lemma 8.1
(`Cylinder`)** (`lem:promised-cylinder`) of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026), and composes it
with `cylExtStage1` (`MinorDecomp/Society/CylExtStage1.lean`) to obtain `cylBuildExteriorRendition`:

1. `cylExtEmitRecs2` & `cylExtRecs2`: build `C_ext`, `origE = cylExtNonLoopIds`, and radix-sort
   `cylRecs2Sorted`.
2. `cylExtListsA` & `cylExtLists`: extract `ds = diskParDarts`, `ls = diskLoopDarts`, and
   `parEnter`.
3. `cylExtEmitWrap`: expand `P_0` into `P_fin`, emit `R_T.map.encode ++ [R_T.outer]` and all cells
   (`c_H`, 2-terminal digons, 1-terminal monogons, `center := 0`) producing exact `R_T.encode`.
4. `cylExtStage2A`, `cylExtStage2Core`, `cylExtStage2`: drive Stage 2 from `cylExtStage1OutAssn`
   using one static linear scratch region `cylExtStage2Space`.
5. `cylBuildExteriorRendition`: compose `cylExtStage1` and `cylExtStage2` in linear time and space,
   emitting a valid depth-`≤ d` cylindrical rendition `R_T` of `(T, Ω_T)` and collapsing all
   scratch into `Assn.block`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Planarity

namespace MinorDecomp

section

private lemma free_split_s2 (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  change Assn.list a (List.replicate (m + n) 0) =
    Assn.list a (List.replicate m 0) * Assn.list (a + m) (List.replicate n 0)
  rw [List.replicate_add, Assn.list_append, List.length_replicate]

private lemma block_merge_s2 {a b n m : ℕ} (h : a + n = b) :
    Assn.block a n * Assn.block b m = Assn.block a (n + m) := by
  subst h; exact (Assn.block_add a n m).symm

private lemma ptsto_le_block_s2 {a v : ℕ} : (a ↦ v) ≤ Assn.block a 1 := by
  have h : (a ↦ v) = Assn.list a [v] := by simp [Assn.list]
  rw [h]; exact Assn.list_le_block rfl

private lemma graph_encode_len_s2 (G : Graph) : G.encode.length = 2 + 2 * G.m := by
  have h := graph_encode_length G; wr_omega

/-! ## Pure encoding & bound lemmas connecting `cylPlan` to `cylExpandAndMap` / `cylEmitAllCells` -/

/-- Exact equality between `(cylOutputRendition ...).encode` and the concatenation of the words
emitted by `cylExpandAndMap` and `cylEmitAllCells`. -/
theorem cylOutputRendition_encode_eq (T : Graph) (ehMark vOld vNew : List ℕ)
    (P_0 : PosRot) (evOut : Bool) (dOut : ℕ) (evIn : Bool) (dIn : ℕ)
    (A_pad : RimAnswer) (pad : ℕ) :
    let nExt := vOld.length
    let A := unpadRimAnswer T.m pad A_pad
    let plan := cylPlan T ehMark vOld vNew nExt P_0
    let R := cylOutputRendition nExt (fun i => vOld.getD i 0) P_0 plan evOut dOut evIn dIn A
    let C_ext := cylExtNonLoopGraph T ehMark vNew nExt
    let origE := cylExtNonLoopIds T ehMark T.m
    let recs2 := cylRecs2Sorted nExt P_0 C_ext
    let ds := cylScanDarts recs2 0 ++ (List.range nExt).map (bufDart P_0)
    let P_fin := diskFinalRot P_0 nExt plan
    let nm := P_fin.toNodeMap (fun u => if u < vOld.length then some (vOld.getD u 0) else none)
    let outerFl := if evOut then 2 * PosRot.parEnter P_0.m ds dOut
                   else 2 * P_fin.prevDart (PosRot.parEnter P_0.m ds (P_0.nextDart dOut)) + 1
    let innerFl := if evIn then 2 * PosRot.parEnter P_0.m ds dIn
                   else 2 * P_fin.prevDart (PosRot.parEnter P_0.m ds (P_0.nextDart dIn)) + 1
    let nC2 := (cylScanDarts recs2 0).length
    let nC10 := (cylLoopCellsEnc T ehMark (P_0.m + ds.length) T.m).2
    let body := cylEmitCellsBody
      ⟨A_pad, A_pad.insideEdges.filter (· < T.m), innerFl, recs2, vOld, origE, T, ehMark, P_0.m, P_0.m + ds.length⟩
    R.encode = nm.encode ++ [outerFl] ++ ((1 + nC2 + nC10) :: body ++ [0]) := by
  dsimp only
  wr_set nExt := vOld.length
  wr_set A := unpadRimAnswer T.m pad A_pad
  wr_set plan := cylPlan T ehMark vOld vNew nExt P_0
  wr_set C_ext := cylExtNonLoopGraph T ehMark vNew nExt
  wr_set origE := cylExtNonLoopIds T ehMark T.m
  wr_set recs2 := cylRecs2Sorted nExt P_0 C_ext
  have hds_eq : diskParDarts P_0 nExt plan = cylScanDarts recs2 0 ++ (List.range nExt).map (bufDart P_0) := by
    unfold diskParDarts; dsimp only [plan, cylPlan]
    rw [cylScanCells2_map_snd]
  have hout_eq : diskOuterFlag P_0 nExt plan evOut dOut =
      (if evOut then 2 * PosRot.parEnter P_0.m (cylScanDarts recs2 0 ++ (List.range nExt).map (bufDart P_0)) dOut
       else 2 * (diskFinalRot P_0 nExt plan).prevDart
         (PosRot.parEnter P_0.m (cylScanDarts recs2 0 ++ (List.range nExt).map (bufDart P_0)) (P_0.nextDart dOut)) + 1) := by
    unfold diskOuterFlag; rw [hds_eq]
  have hin_eq : diskOuterFlag P_0 nExt plan evIn dIn =
      (if evIn then 2 * PosRot.parEnter P_0.m (cylScanDarts recs2 0 ++ (List.range nExt).map (bufDart P_0)) dIn
       else 2 * (diskFinalRot P_0 nExt plan).prevDart
         (PosRot.parEnter P_0.m (cylScanDarts recs2 0 ++ (List.range nExt).map (bufDart P_0)) (P_0.nextDart dIn)) + 1) := by
    unfold diskOuterFlag; rw [hds_eq]
  have hc2_len : plan.cells2.length = (cylScanDarts recs2 0).length := by
    dsimp only [plan, cylPlan]; exact cylScanCells2_length vOld origE recs2 0
  have hc10_len : plan.cells10.length = (cylLoopCellsEnc T ehMark (P_0.m + (diskParDarts P_0 nExt plan).length) T.m).2 := by
    dsimp only [plan, cylPlan]; exact (cylLoopCellsEnc_cnt_eq T ehMark vNew _ T.m).symm
  have hdig_enc : (plan.cells2.zipIdx.map fun p =>
      ({ p.1.1 with face := 4 * (P_0.m + p.2) } : Cell)).flatMap Cell.encode =
      cylDigonCellsEnc vOld origE P_0.m recs2 0 := by
    dsimp only [plan, cylPlan]
    exact cylDigonCellsEnc_eq_flatMap vOld origE P_0.m recs2 0 0
  have hloop_enc : (plan.cells10.zipIdx.map fun p =>
      ({ p.1.1 with face := 4 * (P_0.m + (diskParDarts P_0 nExt plan).length + p.2) + 2 } : Cell)).flatMap Cell.encode =
      (cylLoopCellsEnc T ehMark (P_0.m + (diskParDarts P_0 nExt plan).length) T.m).1 := by
    rw [hds_eq]
    dsimp only [plan, cylPlan]
    exact cylLoopCellsEnc_eq_flatMap T ehMark vNew _ T.m
  unfold cylOutputRendition Rendition.encode cylEmitCellsBody
  rw [← hout_eq, ← hin_eq, ← hds_eq]
  have h30 : plan.cells3 = [] := rfl
  simp only [diskOutputCells, h30, List.map_nil, List.nil_append, List.flatMap_cons,
    List.flatMap_append, List.length_cons, List.length_append, List.length_map, List.length_zipIdx,
    List.cons_append, List.append_assoc]
  rw [← hc2_len, ← hc10_len]
  have hA_c : Cell.mk A.rim A.insideVerts A.insideEdges (diskOuterFlag P_0 nExt plan evIn dIn) =
      Cell.mk A_pad.rim A_pad.insideVerts (A_pad.insideEdges.filter (· < T.m)) (diskOuterFlag P_0 nExt plan evIn dIn) := rfl
  rw [hA_c]
  have hd_eq : (plan.cells2.zipIdx.map fun p =>
      Cell.mk p.1.1.ports p.1.1.verts p.1.1.edges (4 * (P_0.m + p.2))).flatMap Cell.encode =
      cylDigonCellsEnc vOld origE P_0.m recs2 0 := hdig_enc
  have hl_eq : (plan.cells10.zipIdx.map fun p =>
      Cell.mk p.1.1.ports p.1.1.verts p.1.1.edges (4 * (P_0.m + (diskParDarts P_0 nExt plan).length + p.2) + 2)).flatMap Cell.encode =
      (cylLoopCellsEnc T ehMark (P_0.m + (diskParDarts P_0 nExt plan).length) T.m).1 := hloop_enc
  rw [hd_eq, hl_eq]
  have hcnt : plan.cells2.length + plan.cells10.length + 1 =
      1 + plan.cells2.length + plan.cells10.length := by wr_omega
  rw [hcnt]

/-- Key-range and record-tag properties of `cylRecs2Raw` and `cylRecs2Sorted` needed by Stage 2. -/
private lemma cylRecs2_props {T : Graph} {ehMark vNew : List ℕ} {P_0 : PosRot}
    (hP0 : P_0.IsValid)
    (hCext_lt : ∀ j < T.m, ehMark.getD j 0 = 0 →
      (T.edges.getD j (0, 0)).1 ≠ (T.edges.getD j (0, 0)).2 →
      vNew.getD (T.edges.getD j (0, 0)).1 0 < P_0.n ∧ vNew.getD (T.edges.getD j (0, 0)).2 0 < P_0.n) :
    let C_ext := cylExtNonLoopGraph T ehMark vNew P_0.n
    let raw2 := cylRecs2Raw P_0 C_ext
    let recs2S := cylRecs2Sorted P_0.n P_0 C_ext
    Uniform 3 raw2 ∧
    (∀ r ∈ raw2, r.getD 0 0 < P_0.n ∧ r.getD 1 0 < P_0.n) ∧
    (∀ r ∈ raw2, r.getD 2 0 % 3 ≠ 0 → r.getD 2 0 / 3 < C_ext.m) ∧
    Uniform 3 recs2S ∧
    recs2S.Perm raw2 ∧
    recs2S.length = raw2.length ∧
    raw2.length ≤ 2 * P_0.m + C_ext.m := by
  dsimp only
  wr_set C_ext := cylExtNonLoopGraph T ehMark vNew P_0.n
  wr_set raw2 := cylRecs2Raw P_0 C_ext
  wr_set recs2S := cylRecs2Sorted P_0.n P_0 C_ext
  have hC_val : C_ext.IsValid := by
    intro e he
    simp only [C_ext, cylExtNonLoopGraph, extNonLoopEdgesPrefix, List.mem_filterMap, List.mem_range] at he
    obtain ⟨j, hj, hsome⟩ := he
    split_ifs at hsome with hm hne
    injection hsome with hEq; subst hEq
    exact hCext_lt j hj hm hne
  have hd_U := uniform_dart2RecsPrefix P_0 (2 * P_0.m)
  have he_U := uniform_edge2RecsPrefix C_ext C_ext.m
  have hraw_U : Uniform 3 raw2 := fun r hr => by
    rcases List.mem_append.mp hr with h1 | h2
    · exact hd_U r h1
    · exact he_U r h2
  have hraw_keys : ∀ r ∈ raw2, r.getD 0 0 < P_0.n ∧ r.getD 1 0 < P_0.n := by
    intro r hr
    rcases List.mem_append.mp hr with h1 | h2
    · simp only [dart2RecsPrefix, List.mem_flatMap, List.mem_range] at h1
      obtain ⟨d, hd, hde⟩ := h1; split_ifs at hde
      · simp only [List.mem_singleton] at hde; subst hde
        exact ⟨P_0.origin_lt hP0 hd, P_0.origin_lt hP0 (twin_lt hd)⟩
      · simp at hde
    · simp only [edge2RecsPrefix, List.mem_flatMap, List.mem_range] at h2
      obtain ⟨j, hj, hje⟩ := h2
      have hmem : C_ext.edges.getD j (0, 0) ∈ C_ext.edges := by
        rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
      have hev := hC_val _ hmem
      split_ifs at hje
      · simp at hje
      · simp only [List.mem_singleton] at hje; subst hje; exact ⟨hev.2, hev.1⟩
      · simp only [List.mem_singleton] at hje; subst hje; exact ⟨hev.1, hev.2⟩
  have hraw_tag : ∀ r ∈ raw2, r.getD 2 0 % 3 ≠ 0 → r.getD 2 0 / 3 < C_ext.m := by
    intro r hr hne
    rcases List.mem_append.mp hr with h1 | h2
    · simp only [dart2RecsPrefix, List.mem_flatMap, List.mem_range] at h1
      obtain ⟨d, _, hde⟩ := h1; split_ifs at hde
      · simp only [List.mem_singleton] at hde; subst hde; simp at hne
      · simp at hde
    · simp only [edge2RecsPrefix, List.mem_flatMap, List.mem_range] at h2
      obtain ⟨j, hj, hje⟩ := h2
      split_ifs at hje
      · simp at hje
      · simp only [List.mem_singleton] at hje; subst hje; simp; wr_omega
      · simp only [List.mem_singleton] at hje; subst hje; simp; wr_omega
  have hp1 : (countSortList P_0.n 1 raw2).Perm raw2 :=
    countSortList_perm (fun r hr => (hraw_keys r hr).2)
  have hp2 : recs2S.Perm raw2 :=
    (countSortList_perm (fun r hr => (hraw_keys r (hp1.subset hr)).1)).trans hp1
  have hs_U : Uniform 3 recs2S := fun r hr => hraw_U r (hp2.subset hr)
  have hlen_le : raw2.length ≤ 2 * P_0.m + C_ext.m := by
    unfold raw2 cylRecs2Raw; rw [List.length_append]
    have h1 := length_dart2RecsPrefix_le P_0 (2 * P_0.m)
    have h2 := length_edge2RecsPrefix_le C_ext C_ext.m
    wr_omega
  exact ⟨hraw_U, hraw_keys, hraw_tag, hs_U, hp2, hp2.length_eq, hlen_le⟩

/-! ## Section 1: `cylExtEmitRecs2` and `cylExtRecs2` -/

/-- Build `C_ext` and `origE`, emit dart records and exterior edge records into `dstRecs`,
collapse `outG` into `Assn.block`, and return `n2 = (cylRecs2Raw P_0 C_ext).length`. -/
wram_def cylExtEmitRecs2 (buildExtP dart2P edge2P : ℕ)
    (tPtr, ehPtr, vnPtr, p0Orig, nExt, m0, dstRecs, outG, outOE) {
  cM := buildExtP(tPtr, ehPtr, vnPtr, nExt, outG, outOE)
  nD := dart2P(p0Orig, m0, dstRecs)
  nE := edge2P(outG, cM, dstRecs + 3 * nD)
  return nD + nE
}

/-- Bundled read-only inputs for `cylExtEmitRecs2` and `cylExtRecs2`. -/
def cylRecs2RoAssn (tPtr ehPtr vnPtr p0Orig : ℕ)
    (T : Graph) (ehMark vNew : List ℕ) (P_0 : PosRot) : Assn :=
  Assn.list tPtr T.encode * Assn.list ehPtr ehMark * Assn.list vnPtr vNew *
    Assn.list p0Orig (posRotOrigList P_0)

def cylExtEmitRecs2Spec (w : ℕ) : Spec (Graph × List ℕ × List ℕ × PosRot) where
  pre := fun (T, ehMark, vNew, P_0) args =>
    ⨆ (tPtr : ℕ) (ehPtr : ℕ) (vnPtr : ℕ) (p0Orig : ℕ) (dstRecs : ℕ) (outG : ℕ) (outOE : ℕ),
    ⌜args = [tPtr, ehPtr, vnPtr, p0Orig, P_0.n, P_0.m, dstRecs, outG, outOE] ∧
      T.IsValid ∧ ehMark.length = T.m ∧ vNew.length = T.n ∧ P_0.IsValid ∧
      tPtr + T.encode.length < 2 ^ w ∧ ehPtr + T.m < 2 ^ w ∧ vnPtr + T.n < 2 ^ w ∧
      p0Orig + 2 * P_0.m < 2 ^ w ∧
      dstRecs + 6 * P_0.m + 3 * T.m + 3 < 2 ^ w ∧
      outG + 2 + 2 * T.m < 2 ^ w ∧ outOE + T.m < 2 ^ w ∧
      6 * P_0.m + 3 * T.m + 3 < 2 ^ w ∧ P_0.n < 2 ^ w ∧ 3 < 2 ^ w⌝ *
    cylRecs2RoAssn tPtr ehPtr vnPtr p0Orig T ehMark vNew P_0 *
    Assn.free dstRecs (6 * P_0.m + 3 * T.m) *
    Assn.free outG (2 + 2 * T.m) * Assn.free outOE T.m
  post := fun (T, ehMark, vNew, P_0) args v =>
    ⨆ (tPtr : ℕ) (ehPtr : ℕ) (vnPtr : ℕ) (p0Orig : ℕ) (dstRecs : ℕ) (outG : ℕ) (outOE : ℕ),
    let C_ext := cylExtNonLoopGraph T ehMark vNew P_0.n
    let raw2 := cylRecs2Raw P_0 C_ext
    let origE := cylExtNonLoopIds T ehMark T.m
    ⌜args = [tPtr, ehPtr, vnPtr, p0Orig, P_0.n, P_0.m, dstRecs, outG, outOE] ∧
      v = raw2.length ∧ raw2.length ≤ 2 * P_0.m + T.m⌝ *
    cylRecs2RoAssn tPtr ehPtr vnPtr p0Orig T ehMark vNew P_0 *
    Assn.list dstRecs raw2.flatten *
    Assn.free (dstRecs + 3 * raw2.length) (6 * P_0.m + 3 * T.m - 3 * raw2.length) *
    Assn.block outG (2 + 2 * T.m) *
    Assn.list outOE origE * Assn.free (outOE + origE.length) (T.m - origE.length)

theorem cylExtEmitRecs2_meets {w : ℕ} {p : Program} {f buildExtP dart2P edge2P : ℕ}
    (hp : p.procs[f]? = some (cylExtEmitRecs2 buildExtP dart2P edge2P))
    (hbuild : Meets w p buildExtP ((cylBuildExtNonLoopsSpec w).withCost fun x _ => 125 * x.1.m + 55))
    (hdart2 : Meets w p dart2P ((emitDart2RecsSpec w).withCost fun P_0 _ => 240 * P_0.m + 40))
    (hedge2 : Meets w p edge2P ((emitEdge2RecsSpec w).withCost fun C_B _ => 140 * C_B.m + 40)) :
    Meets w p f ((cylExtEmitRecs2Spec w).withCost fun x _ => 275 * x.1.m + 250 * x.2.2.2.m + 260) := by
  sep_enter ⟨T, ehMark, vNew, P_0⟩ with
    hT hehL hvnL hP0 htFit hehFit hvnFit hpO hdstFit houtG houtOE hcap hnExt hw3
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (cylExtEmitRecs2Spec w).post (T, ehMark, vNew, P_0)
        [tPtr, ehPtr, vnPtr, p0Orig, P_0.n, P_0.m, dstRecs, outG, outOE] o.value) = postFn
  sep_apply (show cylRecs2RoAssn tPtr ehPtr vnPtr p0Orig T ehMark vNew P_0 =
      Assn.list tPtr T.encode * Assn.list ehPtr ehMark * Assn.list vnPtr vNew *
      Assn.list p0Orig (posRotOrigList P_0) from rfl)
  sep_apply (free_split_s2 dstRecs (6 * P_0.m) (3 * T.m))
  sep_step from (T, ehMark, vNew, P_0.n) with hCm_le horigE_len -- cM := buildExtP(...)
  wr_set C_ext := cylExtNonLoopGraph T ehMark vNew P_0.n
  wr_set origE := cylExtNonLoopIds T ehMark T.m
  sep_step from P_0 with hd_le hnD -- nD := dart2P(...)
  subst hnD
  wr_set dRecs := dart2RecsPrefix P_0 (2 * P_0.m)
  have hd_U := uniform_dart2RecsPrefix P_0 (2 * P_0.m)
  have hd_fl : dRecs.flatten.length = 3 * dRecs.length := by
    dsimp only [dRecs]; rw [hd_U.length_flatten]; wr_omega
  have hre_dst :
      Assn.free (dstRecs + 3 * dRecs.length) (6 * P_0.m - 3 * dRecs.length) *
      Assn.free (dstRecs + 6 * P_0.m) (3 * T.m) =
      Assn.free (dstRecs + 3 * dRecs.length) (3 * C_ext.m) *
      Assn.free (dstRecs + 3 * dRecs.length + 3 * C_ext.m) (6 * P_0.m + 3 * T.m - 3 * dRecs.length - 3 * C_ext.m) := by
    have ha : dstRecs + 3 * dRecs.length + (6 * P_0.m - 3 * dRecs.length) = dstRecs + 6 * P_0.m := by wr_omega
    rw [← ha, ← free_split_s2,
      show 6 * P_0.m - 3 * dRecs.length + 3 * T.m =
        3 * C_ext.m + (6 * P_0.m + 3 * T.m - 3 * dRecs.length - 3 * C_ext.m) by wr_omega, free_split_s2]
  sep_apply hre_dst
  sep_step from C_ext with he_le hnE -- nE := edge2P(...)
  subst hnE
  wr_set eRecs := edge2RecsPrefix C_ext C_ext.m
  wr_set raw2 := cylRecs2Raw P_0 C_ext
  have hraw_len : raw2.length = dRecs.length + eRecs.length := by simp [raw2, cylRecs2Raw, dRecs, eRecs]
  have hcat : Assn.list dstRecs dRecs.flatten * Assn.list (dstRecs + 3 * dRecs.length) eRecs.flatten =
      Assn.list dstRecs raw2.flatten := by
    rw [← hd_fl, ← Assn.list_append]; congr 1
    exact List.flatten_append.symm
  have htail_dst :
      Assn.free (dstRecs + 3 * dRecs.length + 3 * eRecs.length) (3 * C_ext.m - 3 * eRecs.length) *
      Assn.free (dstRecs + 3 * dRecs.length + 3 * C_ext.m) (6 * P_0.m + 3 * T.m - 3 * dRecs.length - 3 * C_ext.m) =
      Assn.free (dstRecs + 3 * raw2.length) (6 * P_0.m + 3 * T.m - 3 * raw2.length) := by
    have ha : dstRecs + 3 * dRecs.length + 3 * eRecs.length + (3 * C_ext.m - 3 * eRecs.length) =
        dstRecs + 3 * dRecs.length + 3 * C_ext.m := by wr_omega
    rw [← ha, ← free_split_s2,
      show dstRecs + 3 * dRecs.length + 3 * eRecs.length = dstRecs + 3 * raw2.length by wr_omega,
      show 3 * C_ext.m - 3 * eRecs.length + (6 * P_0.m + 3 * T.m - 3 * dRecs.length - 3 * C_ext.m) =
        6 * P_0.m + 3 * T.m - 3 * raw2.length by wr_omega]
  have houtG_blk :
      Assn.list outG C_ext.encode * Assn.free (outG + C_ext.encode.length) (2 * T.m - 2 * C_ext.m) ≤
      Assn.block outG (2 + 2 * T.m) := by
    have hCe := graph_encode_len_s2 C_ext
    calc _ ≤ Assn.block outG C_ext.encode.length * Assn.block (outG + C_ext.encode.length) (2 * T.m - 2 * C_ext.m) :=
        Assn.mul_le_mul_of_le (Assn.list_le_block rfl) (Assn.free_le_block _ _)
      _ = Assn.block outG (2 + 2 * T.m) := by rw [block_merge_s2 rfl]; congr 1; wr_omega
  sep_apply hcat
  sep_apply htail_dst
  sep_apply houtG_blk
  sep_apply (show Assn.free (outOE + C_ext.m) (T.m - C_ext.m) = Assn.free (outOE + origE.length) (T.m - origE.length) by
    rw [horigE_len])
  sep_apply (show Assn.list tPtr T.encode * Assn.list ehPtr ehMark * Assn.list vnPtr vNew *
      Assn.list p0Orig (posRotOrigList P_0) = cylRecs2RoAssn tPtr ehPtr vnPtr p0Orig T ehMark vNew P_0 from rfl)
  have hraw_le' : (cylRecs2Raw P_0 (cylExtNonLoopGraph T ehMark vNew P_0.n)).length ≤ 2 * P_0.m + T.m := by
    change raw2.length ≤ 2 * P_0.m + T.m; wr_omega
  have hret_eq : dRecs.length + eRecs.length = (cylRecs2Raw P_0 (cylExtNonLoopGraph T ehMark vNew P_0.n)).length :=
    hraw_len.symm
  subst hPost
  sep_step -- return nD + nE

/-- Scratch space (in words) used by `cylExtRecs2`. -/
def cylExtRecs2ScrSpace (nExt m0 tM : ℕ) : ℕ :=
  2 + 5 * tM + 6 * m0 + nExt

/-- Build and radix-sort `cylRecs2Sorted` at `dstRecs` and `origE` at `outOE`, collapsing all
sorting scratch `scr` into `Assn.block`, returning `n2 = recs2S.length`. -/
wram_def cylExtRecs2 (emitRecs2P sort2P : ℕ)
    (tPtr, ehPtr, vnPtr, p0Orig, nExt, m0, tM, dstRecs, outOE, scr) {
  outG := scr
  bufB := outG + 2 + tM + tM
  cnt := bufB + 6 * m0 + 3 * tM
  n2 := emitRecs2P(tPtr, ehPtr, vnPtr, p0Orig, nExt, m0, dstRecs, outG, outOE)
  x := sort2P(dstRecs, bufB, cnt, n2, nExt)
  return n2
}

def cylExtRecs2Spec (w : ℕ) : Spec (Graph × List ℕ × List ℕ × PosRot) where
  pre := fun (T, ehMark, vNew, P_0) args =>
    ⨆ (tPtr : ℕ) (ehPtr : ℕ) (vnPtr : ℕ) (p0Orig : ℕ) (dstRecs : ℕ) (outOE : ℕ) (scr : ℕ),
    ⌜args = [tPtr, ehPtr, vnPtr, p0Orig, P_0.n, P_0.m, T.m, dstRecs, outOE, scr] ∧
      T.IsValid ∧ ehMark.length = T.m ∧ vNew.length = T.n ∧ P_0.IsValid ∧
      (∀ j < T.m, ehMark.getD j 0 = 0 → (T.edges.getD j (0, 0)).1 ≠ (T.edges.getD j (0, 0)).2 →
        vNew.getD (T.edges.getD j (0, 0)).1 0 < P_0.n ∧ vNew.getD (T.edges.getD j (0, 0)).2 0 < P_0.n) ∧
      tPtr + T.encode.length < 2 ^ w ∧ ehPtr + T.m < 2 ^ w ∧ vnPtr + T.n < 2 ^ w ∧
      p0Orig + 2 * P_0.m < 2 ^ w ∧
      dstRecs + 6 * P_0.m + 3 * T.m + 3 < 2 ^ w ∧ outOE + T.m < 2 ^ w ∧
      scr + cylExtRecs2ScrSpace P_0.n P_0.m T.m < 2 ^ w ∧
      6 * P_0.m + 3 * T.m + 3 < 2 ^ w ∧ P_0.n < 2 ^ w ∧ 6 < 2 ^ w⌝ *
    cylRecs2RoAssn tPtr ehPtr vnPtr p0Orig T ehMark vNew P_0 *
    Assn.free dstRecs (6 * P_0.m + 3 * T.m) * Assn.free outOE T.m *
    Assn.free scr (cylExtRecs2ScrSpace P_0.n P_0.m T.m)
  post := fun (T, ehMark, vNew, P_0) args v =>
    ⨆ (tPtr : ℕ) (ehPtr : ℕ) (vnPtr : ℕ) (p0Orig : ℕ) (dstRecs : ℕ) (outOE : ℕ) (scr : ℕ),
    let C_ext := cylExtNonLoopGraph T ehMark vNew P_0.n
    let recs2S := cylRecs2Sorted P_0.n P_0 C_ext
    let origE := cylExtNonLoopIds T ehMark T.m
    ⌜args = [tPtr, ehPtr, vnPtr, p0Orig, P_0.n, P_0.m, T.m, dstRecs, outOE, scr] ∧
      v = recs2S.length ∧ recs2S.length ≤ 2 * P_0.m + T.m⌝ *
    cylRecs2RoAssn tPtr ehPtr vnPtr p0Orig T ehMark vNew P_0 *
    Assn.list dstRecs recs2S.flatten *
    Assn.block (dstRecs + 3 * recs2S.length) (6 * P_0.m + 3 * T.m - 3 * recs2S.length) *
    Assn.list outOE origE *
    Assn.block (outOE + origE.length) (T.m - origE.length) *
    Assn.block scr (cylExtRecs2ScrSpace P_0.n P_0.m T.m)

section
attribute [local irreducible] cylRecs2RoAssn

theorem cylExtRecs2_meets {w : ℕ} {p : Program} {f emitRecs2P sort2P : ℕ}
    (hp : p.procs[f]? = some (cylExtRecs2 emitRecs2P sort2P))
    (hemit : Meets w p emitRecs2P ((cylExtEmitRecs2Spec w).withCost fun x _ => 275 * x.1.m + 250 * x.2.2.2.m + 260))
    (hsort2 : Meets w p sort2P ((sortRecs2Spec w).withCost fun x _ => 2 * countSortRecCost x.1 3 x.2.length + 40)) :
    Meets w p f ((cylExtRecs2Spec w).withCost fun x _ =>
      200 * x.2.2.2.n + 1800 * x.2.2.2.m + 1050 * x.1.m + 1100) := by
  sep_enter ⟨T, ehMark, vNew, P_0⟩ with
    hT hehL hvnL hP0 hCext_lt htFit hehFit hvnFit hpO hdstFit houtOE hscrFit hcap hnExt hw6
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (cylExtRecs2Spec w).post (T, ehMark, vNew, P_0)
        [tPtr, ehPtr, vnPtr, p0Orig, P_0.n, P_0.m, T.m, dstRecs, outOE, scr] o.value) = postFn
  have hscr_u : scr + (2 + 5 * T.m + 6 * P_0.m + P_0.n) < 2 ^ w := hscrFit
  wr_set bufBP := scr + 2 + T.m + T.m
  wr_set cntP := bufBP + 6 * P_0.m + 3 * T.m
  have hscr_sp : Assn.free scr (cylExtRecs2ScrSpace P_0.n P_0.m T.m) =
      Assn.free scr (2 + 2 * T.m) * Assn.free bufBP (6 * P_0.m + 3 * T.m) * Assn.free cntP P_0.n := by
    have h1 : cylExtRecs2ScrSpace P_0.n P_0.m T.m = (2 + 2 * T.m) + ((6 * P_0.m + 3 * T.m) + P_0.n) := by
      unfold cylExtRecs2ScrSpace; wr_omega
    rw [h1, free_split_s2 scr (2 + 2 * T.m), free_split_s2 (scr + (2 + 2 * T.m)) (6 * P_0.m + 3 * T.m)]
    have ha1 : scr + (2 + 2 * T.m) = bufBP := by dsimp only [bufBP]; wr_omega
    have ha2 : bufBP + (6 * P_0.m + 3 * T.m) = cntP := by dsimp only [cntP]; wr_omega
    rw [ha1, ha2]; ac_rfl
  sep_apply hscr_sp
  sep_step -- outG
  sep_step; have hbufB_eq : bufB = bufBP := by dsimp only [bufBP]; wr_omega
  sep_step; have hcnt_eq : cnt = cntP := by dsimp only [cntP, bufBP]; wr_omega
  rw [hbufB_eq, hcnt_eq]
  sep_step from (T, ehMark, vNew, P_0) with hraw_le hn2 -- n2 := emitRecs2P(...)
  subst hn2
  wr_set C_ext := cylExtNonLoopGraph T ehMark vNew P_0.n
  wr_set raw2 := cylRecs2Raw P_0 C_ext
  wr_set recs2S := cylRecs2Sorted P_0.n P_0 C_ext
  wr_set origE := cylExtNonLoopIds T ehMark T.m
  have ⟨hraw_U, hraw_keys, _, _, _, hlen_eq, _⟩ := cylRecs2_props hP0 hCext_lt
  have hbufB_sp : Assn.free bufBP (6 * P_0.m + 3 * T.m) =
      Assn.free bufBP (3 * raw2.length) * Assn.free (bufBP + 3 * raw2.length) (6 * P_0.m + 3 * T.m - 3 * raw2.length) := by
    rw [← free_split_s2, Nat.add_sub_of_le (by wr_omega)]
  sep_apply hbufB_sp
  sep_step from (P_0.n, raw2) -- x := sort2P(...)
  have hscr_col :
      Assn.block scr (2 + 2 * T.m) *
      Assn.block bufBP (3 * raw2.length) *
      Assn.free (bufBP + 3 * raw2.length) (6 * P_0.m + 3 * T.m - 3 * raw2.length) *
      Assn.block cntP P_0.n ≤
      Assn.block scr (cylExtRecs2ScrSpace P_0.n P_0.m T.m) := by
    calc _ ≤ Assn.block scr (2 + 2 * T.m) * Assn.block bufBP (3 * raw2.length) *
          Assn.block (bufBP + 3 * raw2.length) (6 * P_0.m + 3 * T.m - 3 * raw2.length) *
          Assn.block cntP P_0.n :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl (Assn.free_le_block _ _)) le_rfl
      _ = Assn.block scr (cylExtRecs2ScrSpace P_0.n P_0.m T.m) := by
        rw [block_merge_s2 (by dsimp only [bufBP]; wr_omega), block_merge_s2 (by wr_omega),
          block_merge_s2 (by dsimp only [cntP, bufBP]; wr_omega)]
        congr 1; unfold cylExtRecs2ScrSpace; wr_omega
  sep_apply hscr_col
  sep_apply (Assn.free_le_block (dstRecs + 3 * raw2.length) (6 * P_0.m + 3 * T.m - 3 * raw2.length))
  sep_apply (Assn.free_le_block (outOE + origE.length) (T.m - origE.length))
  sep_apply (show Assn.block (dstRecs + 3 * raw2.length) (6 * P_0.m + 3 * T.m - 3 * raw2.length) =
      Assn.block (dstRecs + 3 * recs2S.length) (6 * P_0.m + 3 * T.m - 3 * recs2S.length) by rw [hlen_eq])
  have hraw_le' : raw2.length ≤ 2 * P_0.m + T.m := hraw_le
  have hcost : 275 * T.m + 250 * P_0.m + 260 + (2 * countSortRecCost P_0.n 3 raw2.length + 40) + 120 ≤
      200 * P_0.n + 1800 * P_0.m + 1050 * T.m + 1100 := by
    unfold countSortRecCost; wr_omega
  have hrecs_le' : (cylRecs2Sorted P_0.n P_0 (cylExtNonLoopGraph T ehMark vNew P_0.n)).length ≤ 2 * P_0.m + T.m := by
    change recs2S.length ≤ 2 * P_0.m + T.m; rw [hlen_eq]; exact hraw_le
  have hn2_eq' : raw2.length = (cylRecs2Sorted P_0.n P_0 (cylExtNonLoopGraph T ehMark vNew P_0.n)).length :=
    hlen_eq.symm
  subst hPost
  sep_step -- return n2

end

/-! ## Section 2: `cylExtListsA` and `cylExtLists` -/

/-- Extract `cylScanDarts recs2 0` and append `(List.range nExt).map (bufDart P_0)` into `dsPtr`,
returning `nC2 = (cylScanDarts recs2 0).length`. -/
wram_def cylExtListsA (ext2P appBufP : ℕ) (rp2, n2, p0Off, p0Rot, nExt, dsPtr) {
  nC2 := ext2P(rp2, n2, dsPtr)
  x := appBufP(p0Off, p0Rot, nExt, dsPtr + nC2)
  return nC2
}

def cylExtListsASpec (w : ℕ) : Spec (PosRot × List (List ℕ)) where
  pre := fun (P_0, recs2) args => ⨆ (rp2 : ℕ) (p0Off : ℕ) (p0Rot : ℕ) (dsPtr : ℕ),
    ⌜args = [rp2, recs2.length, p0Off, p0Rot, P_0.n, dsPtr] ∧
      P_0.IsValid ∧ Uniform 3 recs2 ∧
      rp2 + 3 * recs2.length + 3 < 2 ^ w ∧
      p0Off + P_0.n + 1 < 2 ^ w ∧ p0Rot + 2 * P_0.m < 2 ^ w ∧
      dsPtr + recs2.length + P_0.n < 2 ^ w ∧ 3 < 2 ^ w⌝ *
    Assn.list rp2 recs2.flatten * Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten *
    Assn.free dsPtr (recs2.length + P_0.n)
  post := fun (P_0, recs2) args v => ⨆ (rp2 : ℕ) (p0Off : ℕ) (p0Rot : ℕ) (dsPtr : ℕ),
    let c2 := cylScanDarts recs2 0
    let ds := c2 ++ (List.range P_0.n).map (bufDart P_0)
    ⌜args = [rp2, recs2.length, p0Off, p0Rot, P_0.n, dsPtr] ∧ v = c2.length ∧ c2.length ≤ recs2.length⌝ *
    Assn.list rp2 recs2.flatten * Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten *
    Assn.list dsPtr ds * Assn.block (dsPtr + ds.length) (recs2.length - c2.length)

theorem cylExtListsA_meets {w : ℕ} {p : Program} {f ext2P appBufP : ℕ}
    (hp : p.procs[f]? = some (cylExtListsA ext2P appBufP))
    (hext2 : Meets w p ext2P ((cylExtractC2DartsSpec w).withCost fun recs _ => 80 * recs.length + 35))
    (happ : Meets w p appBufP ((appendBufDartsSpec w).withCost fun P_0 _ => 70 * P_0.n + 30)) :
    Meets w p f ((cylExtListsASpec w).withCost fun x _ => 80 * x.2.length + 70 * x.1.n + 120) := by
  sep_enter ⟨P_0, recs2⟩ with hP0 hU hrp hpO hpR hds hw3
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (cylExtListsASpec w).post (P_0, recs2) [rp2, recs2.length, p0Off, p0Rot, P_0.n, dsPtr] o.value) = postFn
  sep_apply (free_split_s2 dsPtr recs2.length P_0.n)
  sep_step from recs2 with hc2_le -- nC2 := ext2P(...)
  wr_set c2 := cylScanDarts recs2 0
  have hre : Assn.free (dsPtr + c2.length) (recs2.length - c2.length) * Assn.free (dsPtr + recs2.length) P_0.n =
      Assn.free (dsPtr + c2.length) P_0.n * Assn.free (dsPtr + c2.length + P_0.n) (recs2.length - c2.length) := by
    have ha : dsPtr + c2.length + (recs2.length - c2.length) = dsPtr + recs2.length := by wr_omega
    rw [← ha, ← free_split_s2, Nat.add_comm (recs2.length - c2.length) P_0.n, free_split_s2]
  sep_apply hre
  sep_step from P_0 -- x := appBufP(...)
  have hcat : Assn.list dsPtr c2 * Assn.list (dsPtr + c2.length) ((List.range P_0.n).map (bufDart P_0)) =
      Assn.list dsPtr (c2 ++ (List.range P_0.n).map (bufDart P_0)) := (Assn.list_append ..).symm
  have hds_len : (c2 ++ (List.range P_0.n).map (bufDart P_0)).length = c2.length + P_0.n := by simp
  sep_apply hcat
  sep_apply (Assn.free_le_block (dsPtr + c2.length + P_0.n) (recs2.length - c2.length))
  sep_apply (show Assn.block (dsPtr + c2.length + P_0.n) (recs2.length - c2.length) =
      Assn.block (dsPtr + (c2 ++ (List.range P_0.n).map (bufDart P_0)).length) (recs2.length - c2.length) by
    rw [hds_len, Nat.add_assoc])
  subst hPost
  sep_step -- return nC2

/-- Extract `ds`, `ls`, and `parEnt`, storing `[nC2, nC10]` at `cntSlot[0..1]`. -/
wram_def cylExtLists (listsAP extLoopP parEntP : ℕ)
    (tPtr, ehPtr, vnPtr, p0Off, p0Rot, nExt, m0, rp2, n2, dsPtr, lsPtr, parEntPtr, cntSlot) {
  nC2 := listsAP(rp2, n2, p0Off, p0Rot, nExt, dsPtr)
  nC10 := extLoopP(tPtr, ehPtr, vnPtr, p0Off, p0Rot, lsPtr)
  x := parEntP(dsPtr, nC2 + nExt, m0, parEntPtr)
  mem[cntSlot] := nC2
  mem[cntSlot + 1] := nC10
  return 0
}

/-- Bundled read-only inputs for `cylExtLists`. -/
def cylListsRoAssn (tPtr ehPtr vnPtr rp2 p0Off p0Rot : ℕ)
    (T : Graph) (ehMark vNew : List ℕ) (recs2 : List (List ℕ)) (P_0 : PosRot) : Assn :=
  Assn.list tPtr T.encode * Assn.list ehPtr ehMark * Assn.list vnPtr vNew *
    Assn.list rp2 recs2.flatten * Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten

def cylExtListsSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ × PosRot × List (List ℕ)) where
  pre := fun (T, ehMark, vNew, P_0, recs2) args =>
    ⨆ (tPtr : ℕ) (ehPtr : ℕ) (vnPtr : ℕ) (p0Off : ℕ) (p0Rot : ℕ) (rp2 : ℕ)
      (dsPtr : ℕ) (lsPtr : ℕ) (parEntPtr : ℕ) (cntSlot : ℕ),
    ⌜args = [tPtr, ehPtr, vnPtr, p0Off, p0Rot, P_0.n, P_0.m, rp2, recs2.length, dsPtr, lsPtr, parEntPtr, cntSlot] ∧
      T.IsValid ∧ ehMark.length = T.m ∧ vNew.length = T.n ∧ P_0.IsValid ∧ Uniform 3 recs2 ∧
      (∀ d ∈ cylScanDarts recs2 0, d < 2 * P_0.m) ∧
      (∀ j < T.m, ehMark.getD j 0 = 0 → (T.edges.getD j (0, 0)).1 = (T.edges.getD j (0, 0)).2 →
        vNew.getD (T.edges.getD j (0, 0)).1 0 < P_0.n) ∧
      tPtr + T.encode.length < 2 ^ w ∧ ehPtr + T.m < 2 ^ w ∧ vnPtr + T.n < 2 ^ w ∧
      p0Off + P_0.n + 1 < 2 ^ w ∧ p0Rot + 2 * P_0.m < 2 ^ w ∧ rp2 + 3 * recs2.length + 3 < 2 ^ w ∧
      dsPtr + recs2.length + P_0.n < 2 ^ w ∧ lsPtr + T.m < 2 ^ w ∧
      parEntPtr + 2 * P_0.m < 2 ^ w ∧ cntSlot + 2 < 2 ^ w ∧
      2 * (P_0.m + recs2.length + P_0.n) + 2 < 2 ^ w ∧ 3 < 2 ^ w⌝ *
    cylListsRoAssn tPtr ehPtr vnPtr rp2 p0Off p0Rot T ehMark vNew recs2 P_0 *
    Assn.free dsPtr (recs2.length + P_0.n) * Assn.free lsPtr T.m *
    Assn.free parEntPtr (2 * P_0.m) * (cntSlot ↦ 0) * (cntSlot + 1 ↦ 0)
  post := fun (T, ehMark, vNew, P_0, recs2) args v =>
    ⨆ (tPtr : ℕ) (ehPtr : ℕ) (vnPtr : ℕ) (p0Off : ℕ) (p0Rot : ℕ) (rp2 : ℕ)
      (dsPtr : ℕ) (lsPtr : ℕ) (parEntPtr : ℕ) (cntSlot : ℕ),
    let c2 := cylScanDarts recs2 0
    let ds := c2 ++ (List.range P_0.n).map (bufDart P_0)
    let ls := (cylScanLoops T ehMark vNew T.m).map fun p => bufDart P_0 p.2
    ⌜args = [tPtr, ehPtr, vnPtr, p0Off, p0Rot, P_0.n, P_0.m, rp2, recs2.length, dsPtr, lsPtr, parEntPtr, cntSlot] ∧
      v = 0 ∧ c2.length ≤ recs2.length ∧ ls.length ≤ T.m⌝ *
    cylListsRoAssn tPtr ehPtr vnPtr rp2 p0Off p0Rot T ehMark vNew recs2 P_0 *
    Assn.list dsPtr ds * Assn.block (dsPtr + ds.length) (recs2.length - c2.length) *
    Assn.list lsPtr ls * Assn.block (lsPtr + ls.length) (T.m - ls.length) *
    Assn.list parEntPtr ((List.range (2 * P_0.m)).map (PosRot.parEnter P_0.m ds)) *
    (cntSlot ↦ c2.length) * (cntSlot + 1 ↦ ls.length)

theorem cylExtLists_meets {w : ℕ} {p : Program} {f listsAP extLoopP parEntP : ℕ}
    (hp : p.procs[f]? = some (cylExtLists listsAP extLoopP parEntP))
    (hlistsA : Meets w p listsAP ((cylExtListsASpec w).withCost fun x _ => 80 * x.2.length + 70 * x.1.n + 120))
    (hextL : Meets w p extLoopP ((cylExtractLoopDartsSpec w).withCost fun x _ => 125 * x.1.m + 45))
    (hparE : Meets w p parEntP ((computeParEnterSpec w).withCost fun x _ => 60 * x.1 + 70 * x.2.length + 50)) :
    Meets w p f ((cylExtListsSpec w).withCost fun x _ =>
      160 * x.2.2.2.2.length + 145 * x.2.2.2.1.n + 60 * x.2.2.2.1.m + 125 * x.1.m + 320) := by
  sep_enter ⟨T, ehMark, vNew, P_0, recs2⟩ with
    hT hehL hvnL hP0 hU hc2_lt hloop_lt htFit hehFit hvnFit hpO hpR hrp hds hls hparE hcnt h2m hw3
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (cylExtListsSpec w).post (T, ehMark, vNew, P_0, recs2)
        [tPtr, ehPtr, vnPtr, p0Off, p0Rot, P_0.n, P_0.m, rp2, recs2.length, dsPtr, lsPtr, parEntPtr, cntSlot] o.value) = postFn
  sep_apply (show cylListsRoAssn tPtr ehPtr vnPtr rp2 p0Off p0Rot T ehMark vNew recs2 P_0 =
      Assn.list tPtr T.encode * Assn.list ehPtr ehMark * Assn.list vnPtr vNew *
      Assn.list rp2 recs2.flatten * Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten from rfl)
  sep_step from (P_0, recs2) with hc2_le -- nC2 := listsAP(...)
  wr_set c2 := cylScanDarts recs2 0
  wr_set ds := c2 ++ (List.range P_0.n).map (bufDart P_0)
  have hds_len : ds.length = c2.length + P_0.n := by simp [ds]
  have hds_lt : ∀ d ∈ ds, d < 2 * P_0.m := by
    intro d hd
    rcases List.mem_append.mp hd with h1 | h2
    · exact hc2_lt d h1
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h2
      have hu_lt : u < P_0.n := List.mem_range.mp hu
      have hpos := hP0.deg_pos u hu_lt
      have hmem : bufDart P_0 u ∈ P_0.rot.getD u [] := by
        unfold bufDart; rw [List.getD_eq_getElem _ _ hpos]; exact List.getElem_mem hpos
      exact (hP0.rot_mem u hu_lt _ hmem).1
  sep_step from (T, ehMark, vNew, P_0) with hls_le -- nC10 := extLoopP(...)
  wr_set ls := (cylScanLoops T ehMark vNew T.m).map fun p => bufDart P_0 p.2
  sep_step from (P_0.m, ds) -- x := parEntP(...)
  sep_step -- mem[cntSlot] := nC2
  sep_step -- mem[cntSlot + 1] := nC10
  sep_apply (Assn.free_le_block (lsPtr + ls.length) (T.m - ls.length))
  sep_apply (show Assn.list tPtr T.encode * Assn.list ehPtr ehMark * Assn.list vnPtr vNew *
      Assn.list rp2 recs2.flatten * Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten =
      cylListsRoAssn tPtr ehPtr vnPtr rp2 p0Off p0Rot T ehMark vNew recs2 P_0 from rfl)
  subst hPost
  sep_step -- return 0

/-! ## Section 3: Pure helpers for `cylExtStage2` -/

private lemma parEnter_lt_aux (m0 : ℕ) (ds' : List ℕ) (z : ℕ)
    (hds' : ∀ d ∈ ds', d < 2 * m0) (hz : z < 2 * m0) :
    PosRot.parEnter m0 ds' z < 2 * (m0 + ds'.length) := by
  induction ds' generalizing m0 z with
  | nil => simpa [PosRot.parEnter] using hz
  | cons d tl ih =>
    unfold PosRot.parEnter
    have hd0 := hds' d List.mem_cons_self
    have htl : ∀ y ∈ tl, y < 2 * (m0 + 1) := fun y hy => by have := hds' y (List.mem_cons_of_mem _ hy); wr_omega
    have h1 : (if z = twin d then 2 * m0 + 1 else z) < 2 * (m0 + 1) := by split_ifs <;> wr_omega
    have := ih (m0 + 1) _ htl h1; simp only [List.length_cons]; wr_omega

private lemma cylInnerFl_lt {P_0 P_fin : PosRot} {ds ls : List ℕ} {dIn : ℕ} {evIn : Bool}
    (hP0 : P_0.IsValid) (hPfin : P_fin.IsValid) (hPfinM : P_fin.m = P_0.m + ds.length + ls.length)
    (hds : ∀ d ∈ ds, d < 2 * P_0.m) (hdIn : dIn < 2 * P_0.m) :
    (if evIn then 2 * PosRot.parEnter P_0.m ds dIn
     else 2 * P_fin.prevDart (PosRot.parEnter P_0.m ds (P_0.nextDart dIn)) + 1) < 4 * P_fin.m := by
  split_ifs
  · have := parEnter_lt_aux P_0.m ds dIn hds hdIn; wr_omega
  · have h1 := parEnter_lt_aux P_0.m ds (P_0.nextDart dIn) hds (P_0.nextDart_lt hP0 hdIn)
    have h1' : PosRot.parEnter P_0.m ds (P_0.nextDart dIn) < 2 * P_fin.m := by rw [hPfinM]; wr_omega
    have hpr := P_fin.prevDart_lt hPfin h1'
    wr_omega

/-! ## Section 4: `cylExtStage2A`, pointer-table Stage-2 drivers, and `cylBuildExteriorRendition` -/

/-- Total Stage-2 scratch space (in words) parameterized only by `(tN, tM, capE)`. -/
def cylExtStage2Space (tN tM capE : ℕ) : ℕ :=
  18 + tM + (6 * capE + 3 * tM) + (2 * capE + tM + tN) + tM + (2 * capE) +
    cylExtRecs2ScrSpace tN capE tM + diskExpandSpace tN capE (2 * capE + tM + tN) tM

/-- Upper bound on the output rendition encoding length emitted by `cylBuildExteriorRendition`. -/
def cylExtOutCap (tN tM omLen cLen wLen ehLen : ℕ) : ℕ :=
  16 * ((tM + 2 * omLen + 2 * cLen) + tN + 2 * tM) + 10 * tM + cLen + wLen + ehLen + 12

/-- Total scratch space (in words) used by `cylBuildExteriorRendition` (Stage 1 + Stage 2). -/
def cylExtScrSpace (tN tM omLen cLen ehLen : ℕ) : ℕ :=
  cylExtStage1Space tN tM omLen cLen ehLen +
    cylExtStage2Space tN tM (tM + 2 * omLen + 2 * cLen)

/-- Stage-2 part A: run `cylExtRecs2` and `cylExtLists`, returning `n2 = recs2S.length`. -/
wram_def cylExtStage2A (recs2P listsP : ℕ)
    (tPtr, ehPtr, vnPtr, p0Off, p0Rot, p0Orig, nExt, m0, tM,
     rp2, oePtr, dsPtr, lsPtr, parEntPtr, recsScr, cntSlot) {
  n2 := recs2P(tPtr, ehPtr, vnPtr, p0Orig, nExt, m0, tM, rp2, oePtr, recsScr)
  x := listsP(tPtr, ehPtr, vnPtr, p0Off, p0Rot, nExt, m0, rp2, n2, dsPtr, lsPtr, parEntPtr, cntSlot)
  return n2
}

/-- Bundled read-only arrays for `cylExtStage2A`. -/
def cylS2ARoAssn (tPtr ehPtr vnPtr p0Off p0Rot p0Orig : ℕ)
    (T : Graph) (ehMark vNew : List ℕ) (P_0 : PosRot) : Assn :=
  cylRecs2RoAssn tPtr ehPtr vnPtr p0Orig T ehMark vNew P_0 *
    Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten

def cylExtStage2ASpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ × PosRot × ℕ × ℕ) where
  pre := fun (T, ehMark, vNew, P_0, tN, capE) args =>
    ⨆ (tPtr : ℕ) (ehPtr : ℕ) (vnPtr : ℕ) (p0Off : ℕ) (p0Rot : ℕ) (p0Orig : ℕ)
      (rp2 : ℕ) (oePtr : ℕ) (dsPtr : ℕ) (lsPtr : ℕ) (parEntPtr : ℕ) (recsScr : ℕ) (cntSlot : ℕ),
    let C_ext := cylExtNonLoopGraph T ehMark vNew P_0.n
    let recs2S := cylRecs2Sorted P_0.n P_0 C_ext
    ⌜args = [tPtr, ehPtr, vnPtr, p0Off, p0Rot, p0Orig, P_0.n, P_0.m, T.m,
             rp2, oePtr, dsPtr, lsPtr, parEntPtr, recsScr, cntSlot] ∧
      T.IsValid ∧ ehMark.length = T.m ∧ vNew.length = T.n ∧ P_0.IsValid ∧
      P_0.n ≤ tN ∧ P_0.m ≤ capE ∧
      (∀ j < T.m, ehMark.getD j 0 = 0 → (T.edges.getD j (0, 0)).1 ≠ (T.edges.getD j (0, 0)).2 →
        vNew.getD (T.edges.getD j (0, 0)).1 0 < P_0.n ∧ vNew.getD (T.edges.getD j (0, 0)).2 0 < P_0.n) ∧
      (∀ j < T.m, ehMark.getD j 0 = 0 → (T.edges.getD j (0, 0)).1 = (T.edges.getD j (0, 0)).2 →
        vNew.getD (T.edges.getD j (0, 0)).1 0 < P_0.n) ∧
      (∀ d ∈ cylScanDarts recs2S 0, d < 2 * P_0.m) ∧
      tPtr + T.encode.length < 2 ^ w ∧ ehPtr + T.m < 2 ^ w ∧ vnPtr + T.n < 2 ^ w ∧
      p0Off + P_0.n + 1 < 2 ^ w ∧ p0Rot + 2 * P_0.m < 2 ^ w ∧ p0Orig + 2 * P_0.m < 2 ^ w ∧
      rp2 + 6 * capE + 3 * T.m + 3 < 2 ^ w ∧ oePtr + T.m < 2 ^ w ∧
      dsPtr + 2 * capE + T.m + tN < 2 ^ w ∧ lsPtr + T.m < 2 ^ w ∧
      parEntPtr + 2 * capE < 2 ^ w ∧
      recsScr + cylExtRecs2ScrSpace tN capE T.m < 2 ^ w ∧ cntSlot + 2 < 2 ^ w ∧
      6 * capE + 3 * T.m + 2 * tN + 3 < 2 ^ w ∧ 6 < 2 ^ w⌝ *
    cylS2ARoAssn tPtr ehPtr vnPtr p0Off p0Rot p0Orig T ehMark vNew P_0 *
    Assn.free rp2 (6 * capE + 3 * T.m) * Assn.free oePtr T.m *
    Assn.free dsPtr (2 * capE + T.m + tN) * Assn.free lsPtr T.m *
    Assn.free parEntPtr (2 * capE) * Assn.free recsScr (cylExtRecs2ScrSpace tN capE T.m) *
    (cntSlot ↦ 0) * (cntSlot + 1 ↦ 0)
  post := fun (T, ehMark, vNew, P_0, tN, capE) args v =>
    ⨆ (tPtr : ℕ) (ehPtr : ℕ) (vnPtr : ℕ) (p0Off : ℕ) (p0Rot : ℕ) (p0Orig : ℕ)
      (rp2 : ℕ) (oePtr : ℕ) (dsPtr : ℕ) (lsPtr : ℕ) (parEntPtr : ℕ) (recsScr : ℕ) (cntSlot : ℕ),
    let C_ext := cylExtNonLoopGraph T ehMark vNew P_0.n
    let recs2S := cylRecs2Sorted P_0.n P_0 C_ext
    let origE := cylExtNonLoopIds T ehMark T.m
    let c2 := cylScanDarts recs2S 0
    let ds := c2 ++ (List.range P_0.n).map (bufDart P_0)
    let ls := (cylScanLoops T ehMark vNew T.m).map fun p => bufDart P_0 p.2
    ⌜args = [tPtr, ehPtr, vnPtr, p0Off, p0Rot, p0Orig, P_0.n, P_0.m, T.m,
             rp2, oePtr, dsPtr, lsPtr, parEntPtr, recsScr, cntSlot] ∧
      v = recs2S.length ∧ recs2S.length ≤ 2 * P_0.m + T.m ∧ c2.length ≤ recs2S.length ∧ ls.length ≤ T.m⌝ *
    cylS2ARoAssn tPtr ehPtr vnPtr p0Off p0Rot p0Orig T ehMark vNew P_0 *
    Assn.list rp2 recs2S.flatten * Assn.block (rp2 + 3 * recs2S.length) (6 * capE + 3 * T.m - 3 * recs2S.length) *
    Assn.list oePtr origE * Assn.block (oePtr + origE.length) (T.m - origE.length) *
    Assn.list dsPtr ds * Assn.block (dsPtr + ds.length) (2 * capE + T.m + tN - ds.length) *
    Assn.list lsPtr ls * Assn.block (lsPtr + ls.length) (T.m - ls.length) *
    Assn.list parEntPtr ((List.range (2 * P_0.m)).map (PosRot.parEnter P_0.m ds)) *
    Assn.block (parEntPtr + 2 * P_0.m) (2 * capE - 2 * P_0.m) *
    Assn.block recsScr (cylExtRecs2ScrSpace tN capE T.m) *
    (cntSlot ↦ c2.length) * (cntSlot + 1 ↦ ls.length)

section
attribute [local irreducible] cylRecs2RoAssn cylListsRoAssn cylS2ARoAssn

private lemma cylS2A_to_lists (tPtr ehPtr vnPtr p0Off p0Rot p0Orig rp2 : ℕ)
    (T : Graph) (ehMark vNew : List ℕ) (P_0 : PosRot) (recs2 : List (List ℕ)) :
    cylRecs2RoAssn tPtr ehPtr vnPtr p0Orig T ehMark vNew P_0 *
    Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten * Assn.list rp2 recs2.flatten =
    cylListsRoAssn tPtr ehPtr vnPtr rp2 p0Off p0Rot T ehMark vNew recs2 P_0 *
    Assn.list p0Orig (posRotOrigList P_0) := by
  unfold cylRecs2RoAssn cylListsRoAssn; ac_rfl

theorem cylExtStage2A_meets {w : ℕ} {p : Program} {f recs2P listsP : ℕ}
    (hp : p.procs[f]? = some (cylExtStage2A recs2P listsP))
    (hrecs2 : Meets w p recs2P ((cylExtRecs2Spec w).withCost fun x _ =>
      200 * x.2.2.2.n + 1800 * x.2.2.2.m + 1050 * x.1.m + 1100))
    (hlists : Meets w p listsP ((cylExtListsSpec w).withCost fun x _ =>
      160 * x.2.2.2.2.length + 145 * x.2.2.2.1.n + 60 * x.2.2.2.1.m + 125 * x.1.m + 320)) :
    Meets w p f ((cylExtStage2ASpec w).withCost fun x _ =>
      400 * x.2.2.2.1.n + 2300 * x.2.2.2.1.m + 1350 * x.1.m + 1600) := by
  sep_enter ⟨T, ehMark, vNew, P_0, tN, capE⟩ with
    hT hehL hvnL hP0 hPn_le hPm_le hCext_lt hloop_lt hc2_lt htFit hehFit hvnFit hpO hpR hpG
    hrp hoe hds hls hparE hrecsScr hcnt hcap hw6
  wr_set C_ext := cylExtNonLoopGraph T ehMark vNew P_0.n
  wr_set recs2S := cylRecs2Sorted P_0.n P_0 C_ext
  wr_set origE := cylExtNonLoopIds T ehMark T.m
  wr_set c2 := cylScanDarts recs2S 0
  wr_set ds := c2 ++ (List.range P_0.n).map (bufDart P_0)
  wr_set ls := (cylScanLoops T ehMark vNew T.m).map fun p => bufDart P_0 p.2
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (cylExtStage2ASpec w).post (T, ehMark, vNew, P_0, tN, capE)
        [tPtr, ehPtr, vnPtr, p0Off, p0Rot, p0Orig, P_0.n, P_0.m, T.m,
         rp2, oePtr, dsPtr, lsPtr, parEntPtr, recsScr, cntSlot] o.value) = postFn
  have hrecsScr_le : cylExtRecs2ScrSpace P_0.n P_0.m T.m ≤ cylExtRecs2ScrSpace tN capE T.m := by
    unfold cylExtRecs2ScrSpace; wr_omega
  sep_apply (show cylS2ARoAssn tPtr ehPtr vnPtr p0Off p0Rot p0Orig T ehMark vNew P_0 =
      cylRecs2RoAssn tPtr ehPtr vnPtr p0Orig T ehMark vNew P_0 *
      Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten by
    unfold cylS2ARoAssn; rfl)
  sep_apply (show Assn.free rp2 (6 * capE + 3 * T.m) =
      Assn.free rp2 (6 * P_0.m + 3 * T.m) * Assn.free (rp2 + (6 * P_0.m + 3 * T.m)) (6 * capE - 6 * P_0.m) by
    rw [← free_split_s2]; congr 1; wr_omega)
  sep_apply (show Assn.free recsScr (cylExtRecs2ScrSpace tN capE T.m) =
      Assn.free recsScr (cylExtRecs2ScrSpace P_0.n P_0.m T.m) *
      Assn.free (recsScr + cylExtRecs2ScrSpace P_0.n P_0.m T.m)
        (cylExtRecs2ScrSpace tN capE T.m - cylExtRecs2ScrSpace P_0.n P_0.m T.m) by
    rw [← free_split_s2, Nat.add_sub_of_le hrecsScr_le])
  have hrecsScr_fit : recsScr + cylExtRecs2ScrSpace P_0.n P_0.m T.m < 2 ^ w := by wr_omega
  sep_step from (T, ehMark, vNew, P_0) with h2_le hn2 -- n2 := recs2P(...)
  subst hn2
  have h2_le' : recs2S.length ≤ 2 * P_0.m + T.m := h2_le
  have ⟨_, _, _, hs_U, _, _, _⟩ := cylRecs2_props hP0 hCext_lt
  sep_apply (cylS2A_to_lists tPtr ehPtr vnPtr p0Off p0Rot p0Orig rp2 T ehMark vNew P_0 recs2S)
  sep_apply (show Assn.free dsPtr (2 * capE + T.m + tN) =
      Assn.free dsPtr (recs2S.length + P_0.n) *
      Assn.free (dsPtr + (recs2S.length + P_0.n)) (2 * capE + T.m + tN - (recs2S.length + P_0.n)) by
    rw [← free_split_s2, Nat.add_sub_of_le (by wr_omega)])
  sep_apply (show Assn.free parEntPtr (2 * capE) =
      Assn.free parEntPtr (2 * P_0.m) * Assn.free (parEntPtr + 2 * P_0.m) (2 * capE - 2 * P_0.m) by
    rw [← free_split_s2, Nat.add_sub_of_le (by wr_omega)])
  sep_step from (T, ehMark, vNew, P_0, recs2S) with hc2_le hls_le -- x := listsP(...)
  sep_apply (cylS2A_to_lists tPtr ehPtr vnPtr p0Off p0Rot p0Orig rp2 T ehMark vNew P_0 recs2S).symm
  sep_apply (show cylRecs2RoAssn tPtr ehPtr vnPtr p0Orig T ehMark vNew P_0 *
      Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten =
      cylS2ARoAssn tPtr ehPtr vnPtr p0Off p0Rot p0Orig T ehMark vNew P_0 by
    unfold cylS2ARoAssn; rfl)
  sep_apply (show Assn.block (rp2 + 3 * recs2S.length) (6 * P_0.m + 3 * T.m - 3 * recs2S.length) *
      Assn.free (rp2 + (6 * P_0.m + 3 * T.m)) (6 * capE - 6 * P_0.m) ≤
      Assn.block (rp2 + 3 * recs2S.length) (6 * capE + 3 * T.m - 3 * recs2S.length) by
    calc _ ≤ _ := Assn.mul_le_mul_of_le le_rfl (Assn.free_le_block _ _)
      _ = _ := by rw [block_merge_s2 (by wr_omega)]; congr 1; wr_omega)
  have hds_len : ds.length = c2.length + P_0.n := by simp [ds]
  have hc2_le' : c2.length ≤ recs2S.length := hc2_le
  sep_apply (show Assn.block (dsPtr + ds.length) (recs2S.length - c2.length) *
      Assn.free (dsPtr + (recs2S.length + P_0.n)) (2 * capE + T.m + tN - (recs2S.length + P_0.n)) ≤
      Assn.block (dsPtr + ds.length) (2 * capE + T.m + tN - ds.length) by
    calc _ ≤ _ := Assn.mul_le_mul_of_le le_rfl (Assn.free_le_block _ _)
      _ = _ := by rw [block_merge_s2 (by wr_omega)]; congr 1; wr_omega)
  sep_apply (Assn.free_le_block (parEntPtr + 2 * P_0.m) (2 * capE - 2 * P_0.m))
  sep_apply (show Assn.block recsScr (cylExtRecs2ScrSpace P_0.n P_0.m T.m) *
      Assn.free (recsScr + cylExtRecs2ScrSpace P_0.n P_0.m T.m)
        (cylExtRecs2ScrSpace tN capE T.m - cylExtRecs2ScrSpace P_0.n P_0.m T.m) ≤
      Assn.block recsScr (cylExtRecs2ScrSpace tN capE T.m) by
    calc _ ≤ _ := Assn.mul_le_mul_of_le le_rfl (Assn.free_le_block _ _)
      _ = _ := by rw [block_merge_s2 rfl, Nat.add_sub_of_le hrecsScr_le])
  have hrecs_le' : (cylRecs2Sorted P_0.n P_0 (cylExtNonLoopGraph T ehMark vNew P_0.n)).length ≤ 2 * P_0.m + T.m :=
    h2_le
  subst hPost
  sep_step -- return n2

end

/-- Parameter bundle for Stage 2 (`cylExtStage2`). -/
structure CylStage2CoreData where
  T : Graph
  Ω_T : List ℕ
  d : ℕ
  pad : ℕ
  A_pad : RimAnswer
  P_0 : PosRot
  dOut : ℕ
  evOut : Bool
  dIn : ℕ
  evIn : Bool

/-- Pure math preconditions for Stage 2. -/
private lemma cylS2Core_math_facts {w : ℕ} (x : CylStage2CoreData)
    (hS : (Society.mk x.T x.Ω_T).IsValid) (hΩ4 : 4 ≤ x.Ω_T.length)
    (hA_pad : x.A_pad.IsValid (padLoops x.T x.Ω_T x.pad) x.Ω_T x.d)
    (hP0_props : CylP0Props x.T x.Ω_T x.d (unpadRimAnswer x.T.m x.pad x.A_pad)
      (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length
      (fun i => (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).getD i 0)
      (fun u => (cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n).getD u 0) x.P_0)
    (hrims : ∃ hd_out : x.dOut < 2 * x.P_0.m, ∃ hd_in : x.dIn < 2 * x.P_0.m,
      let f_out : Fin x.P_0.toMap.F :=
        if x.evOut then ⟨2 * x.dOut, by dsimp [PosRot.toMap]; wr_omega⟩
        else ⟨2 * x.dOut + 1, by dsimp [PosRot.toMap]; wr_omega⟩
      let f_in : Fin x.P_0.toMap.F :=
        if x.evIn then ⟨2 * x.dIn, by dsimp [PosRot.toMap]; wr_omega⟩
        else ⟨2 * x.dIn + 1, by dsimp [PosRot.toMap]; wr_omega⟩
      x.P_0.toMap.faceLength f_out = x.Ω_T.length ∧
      (∀ i : Fin x.Ω_T.length,
        (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).getD
          (x.P_0.origin ((x.P_0.toMap.faceStep^[i.1] f_out).1 / 2)) 0 = x.Ω_T[i]) ∧
      x.P_0.toMap.faceLength f_in = (unpadRimAnswer x.T.m x.pad x.A_pad).rim.length ∧
      (∀ i : Fin (unpadRimAnswer x.T.m x.pad x.A_pad).rim.length,
        (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).getD
          (x.P_0.origin ((x.P_0.toMap.faceStep^[i.1] f_in).1 / 2)) 0 =
          (unpadRimAnswer x.T.m x.pad x.A_pad).rim[i]) ∧
      ¬ x.P_0.toMap.SameFace f_out f_in)
    (hTnW : x.T.n + 1 < 2 ^ w) :
    let A := unpadRimAnswer x.T.m x.pad x.A_pad
    let ehMark := markLtPrefix x.T.m x.A_pad.insideEdges x.A_pad.insideEdges.length
    let vOld := cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n
    let vNew := cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n
    let plan := cylPlan x.T ehMark vOld vNew vOld.length x.P_0
    let R := cylOutputRendition vOld.length (fun i => vOld.getD i 0) x.P_0 plan x.evOut x.dOut x.evIn x.dIn A
    let C_ext := cylExtNonLoopGraph x.T ehMark vNew vOld.length
    let recs2S := cylRecs2Sorted vOld.length x.P_0 C_ext
    let ds := diskParDarts x.P_0 vOld.length plan
    let ls := diskLoopDarts x.P_0 plan
    vOld.length ≤ x.T.n ∧ vNew.length = x.T.n ∧ ehMark.length = x.T.m ∧
    x.P_0.IsValid ∧ x.P_0.n = vOld.length ∧
    R.IsRendition ⟨x.T, x.Ω_T⟩ ∧ R.IsCylindrical ∧ R.DepthAtMost ⟨x.T, x.Ω_T⟩ x.d ∧
    (∀ d ∈ ds, d < 2 * x.P_0.m) ∧ (∀ l ∈ ls, l < 2 * x.P_0.m) ∧
    (diskFinalRot x.P_0 vOld.length plan).IsValid ∧
    (diskFinalRot x.P_0 vOld.length plan).n = vOld.length ∧
    (diskFinalRot x.P_0 vOld.length plan).m = x.P_0.m + ds.length + ls.length ∧
    (∀ u < vOld.length, (diskFinalRot x.P_0 vOld.length plan).rot.getD u [] =
      (x.P_0.rot.getD u []).flatMap (dartExpList x.P_0.m ds ls)) ∧
    R.encode.length ≤ 1 + 16 * (x.P_0.m + vOld.length + 2 * x.T.m) + 10 * x.T.m +
      A.rim.length + A.insideVerts.length + A.insideEdges.length + 10 ∧
    ds = cylScanDarts recs2S 0 ++ (List.range x.P_0.n).map (bufDart x.P_0) ∧
    (∀ d ∈ cylScanDarts recs2S 0, d < 2 * x.P_0.m) ∧
    (∀ j < x.T.m, ehMark.getD j 0 = 0 → (x.T.edges.getD j (0, 0)).1 ≠ (x.T.edges.getD j (0, 0)).2 →
      vNew.getD (x.T.edges.getD j (0, 0)).1 0 < x.P_0.n ∧ vNew.getD (x.T.edges.getD j (0, 0)).2 0 < x.P_0.n) ∧
    (∀ j < x.T.m, ehMark.getD j 0 = 0 → (x.T.edges.getD j (0, 0)).1 = (x.T.edges.getD j (0, 0)).2 →
      vNew.getD (x.T.edges.getD j (0, 0)).1 0 < x.P_0.n) ∧
    (∀ v ∈ vOld, v + 1 < 2 ^ w) ∧
    x.dOut < 2 * x.P_0.m ∧ x.dIn < 2 * x.P_0.m := by
  dsimp only
  wr_set A := unpadRimAnswer x.T.m x.pad x.A_pad
  have hA : A.IsValid x.T x.Ω_T x.d := unpadRimAnswer_isValid hS hΩ4 hA_pad
  wr_set ehLen := x.A_pad.insideEdges.length
  wr_set ehMark := markLtPrefix x.T.m x.A_pad.insideEdges ehLen
  wr_set vOld := cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n
  wr_set vNew := cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n
  have ⟨hvo_le, hvn_len, hvOld_mem, hvNew_vOld, hvOld_vNew⟩ := cylCompact_ext_props (T := x.T) (A := A)
  have hehL : ehMark.length = x.T.m := length_markLtPrefix ..
  have hehMark : ∀ j < x.T.m, ehMark.getD j 0 = 0 ↔ j ∉ A.insideEdges := fun j hj => by
    simp only [ehMark, markLtPrefix, ehLen, List.take_length, A, unpadRimAnswer]
    rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
    simp only [List.mem_filter, decide_eq_true_eq, hj, and_true]; split_ifs with h <;> simp [h]
  obtain ⟨hd_out, hd_in, hf_out_len, hf_out_v, hf_in_len, hf_in_v, hf_ne⟩ := hrims
  have hP0 := hP0_props.1
  have hP0n : x.P_0.n = vOld.length := hP0_props.2.2.2.1
  have hPV := cylPlan_valid hS hΩ4 hA hvOld_mem hvNew_vOld hvOld_vNew hehMark hP0_props
    hd_out ⟨hf_out_len, hf_out_v⟩ hd_in ⟨hf_in_len, hf_in_v⟩ hf_ne
  obtain ⟨hR_rend, hR_cyl, hR_dep, hds_lt, hls_lt, hPfin_val, hPfin_n, hPfin_m, hPfin_rot, hR_enc_le⟩ := hPV
  have hds_eq : diskParDarts x.P_0 vOld.length (cylPlan x.T ehMark vOld vNew vOld.length x.P_0) =
      cylScanDarts (cylRecs2Sorted vOld.length x.P_0 (cylExtNonLoopGraph x.T ehMark vNew vOld.length)) 0 ++
        (List.range x.P_0.n).map (bufDart x.P_0) := by
    unfold diskParDarts cylPlan; dsimp only; rw [cylScanCells2_map_snd, hP0n]
  have hds_lt' : ∀ d ∈ diskParDarts x.P_0 vOld.length (cylPlan x.T ehMark vOld vNew vOld.length x.P_0),
      d < 2 * x.P_0.m := hds_lt
  have hc2_lt : ∀ d ∈ cylScanDarts (cylRecs2Sorted vOld.length x.P_0 (cylExtNonLoopGraph x.T ehMark vNew vOld.length)) 0,
      d < 2 * x.P_0.m := fun d hd => hds_lt' d (by rw [hds_eq]; exact List.mem_append_left _ hd)
  have hedge_ext : ∀ j (hj : j < x.T.m), ehMark.getD j 0 = 0 →
      vNew.getD (x.T.edges.getD j (0, 0)).1 0 < x.P_0.n ∧ vNew.getD (x.T.edges.getD j (0, 0)).2 0 < x.P_0.n := by
    intro j hj hmk0
    have hj_not := (hehMark j hj).mp hmk0
    have hlt := hS.1 _ (List.getElem_mem hj)
    rw [List.getD_eq_getElem _ _ hj]
    have hm1 : (x.T.edges[j]'hj).1 ∈ cylExtVerts x.T A := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hlt.1, fun h => ?_⟩
      obtain ⟨hW, hnC⟩ := Finset.mem_sdiff.mp h
      exact hj_not (List.mem_toFinset.mp (hA.2.2.2.2.2.2.2.2.2.2.1 ⟨j, hj⟩
        (Or.inl ⟨hW, fun hc => hnC (List.mem_toFinset.mpr hc)⟩)))
    have hm2 : (x.T.edges[j]'hj).2 ∈ cylExtVerts x.T A := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hlt.2, fun h => ?_⟩
      obtain ⟨hW, hnC⟩ := Finset.mem_sdiff.mp h
      exact hj_not (List.mem_toFinset.mp (hA.2.2.2.2.2.2.2.2.2.2.1 ⟨j, hj⟩
        (Or.inr ⟨hW, fun hc => hnC (List.mem_toFinset.mpr hc)⟩)))
    rw [hP0n]; exact ⟨(hvOld_vNew _ hm1).1, (hvOld_vNew _ hm2).1⟩
  have hovW : ∀ v ∈ vOld, v + 1 < 2 ^ w := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    have hm : vOld.getD i 0 ∈ cylExtVerts x.T A := hvOld_mem i hi
    rw [List.getD_eq_getElem _ _ hi] at hm
    have hv_lt : vOld[i]'hi < x.T.n := Finset.mem_range.mp (Finset.mem_sdiff.mp hm).1
    wr_omega
  exact ⟨hvo_le, hvn_len, hehL, hP0, hP0n, hR_rend, hR_cyl, hR_dep, hds_lt, hls_lt,
    hPfin_val, hPfin_n, hPfin_m, hPfin_rot, hR_enc_le, hds_eq, hc2_lt,
    fun j hj hm _ => hedge_ext j hj hm, fun j hj hm _ => (hedge_ext j hj hm).1, hovW, hd_out, hd_in⟩

/-! ### Pointer-table helpers `cylExtS2InitA`, `cylExtS2InitB`, `cylExtS2RunA`, `cylExtS2RunB`, `cylExtS2RunC` -/

/-- The 7 Stage-1 pointers stored at `s2Scr[0..6]`. -/
def cylS2Ptrs1 (s1Scr tN tM omLen cLen ehLen nExt mExt : ℕ) : List ℕ :=
  let prepBuf := s1Scr + 8
  let ehPtr := prepBuf + ehLen
  let ovPtr := ehPtr + tM
  let vnPtr := ovPtr + tN
  let p0Buf := prepBuf + cylExtPrepSpace tN tM omLen cLen ehLen
  let p0Off := p0Buf + 2 * mExt
  let p0Rot := p0Off + nExt + 1
  let p0Next := p0Rot + 2 * mExt
  let p0Orig := p0Next + 4 * mExt
  [ehPtr, ovPtr, vnPtr, p0Off, p0Rot, p0Next, p0Orig]

/-- The 7 Stage-2 buffer pointers stored at `s2Scr[7..13]`. -/
def cylS2Ptrs2 (s2Scr tN tM capE : ℕ) : List ℕ :=
  let oePtr := s2Scr + 18
  let rp2 := oePtr + tM
  let dsPtr := rp2 + 6 * capE + 3 * tM
  let lsPtr := dsPtr + 2 * capE + tM + tN
  let parEntPtr := lsPtr + tM
  let recsScr := parEntPtr + 2 * capE
  let expScr := recsScr + cylExtRecs2ScrSpace tN capE tM
  [oePtr, rp2, dsPtr, lsPtr, parEntPtr, recsScr, expScr]

/-- Write the 7 Stage-1 pointers `cylS2Ptrs1` into `s2Scr[0..6]`. -/
wram_def cylExtS2InitA (readEhP : ℕ) (tPtr, aPtr, omLen, s1Scr, s2Scr) {
  tN := mem[tPtr]
  tM := mem[tPtr + 1]
  cLen := mem[aPtr]
  ehLen := readEhP(aPtr)
  nExt := mem[s1Scr + 1]
  mExt := mem[s1Scr + 2]
  prepBuf := s1Scr + 8
  ehPtr := prepBuf + ehLen
  ovPtr := ehPtr + tM
  vnPtr := ovPtr + tN
  p0Buf := prepBuf + ehLen + 3 * tM + 3 * tN + 4 * omLen + 4 * cLen + 2
  p0Off := p0Buf + 2 * mExt
  p0Rot := p0Off + nExt + 1
  p0Next := p0Rot + 2 * mExt
  p0Orig := p0Next + 4 * mExt
  mem[s2Scr] := ehPtr
  mem[s2Scr + 1] := ovPtr
  mem[s2Scr + 2] := vnPtr
  mem[s2Scr + 3] := p0Off
  mem[s2Scr + 4] := p0Rot
  mem[s2Scr + 5] := p0Next
  mem[s2Scr + 6] := p0Orig
  return 0
}

def cylExtS2InitASpec (w : ℕ) : Spec (Graph × List ℕ × RimAnswer × ℕ × ℕ) where
  pre := fun (T, Ω_T, A_pad, nExt, mExt) args =>
    ⨆ (tPtr : ℕ) (aPtr : ℕ) (s1Scr : ℕ) (s2Scr : ℕ),
    let capE := T.m + 2 * Ω_T.length + 2 * A_pad.rim.length
    ⌜args = [tPtr, aPtr, Ω_T.length, s1Scr, s2Scr] ∧
      nExt ≤ T.n ∧ mExt ≤ capE ∧
      tPtr + T.encode.length < 2 ^ w ∧ aPtr + A_pad.encode.length < 2 ^ w ∧
      s1Scr + cylExtStage1Space T.n T.m Ω_T.length A_pad.rim.length A_pad.insideEdges.length < 2 ^ w ∧
      s2Scr + 7 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list tPtr T.encode * Assn.list aPtr A_pad.encode *
    (s1Scr + 1 ↦ nExt) * (s1Scr + 2 ↦ mExt) * Assn.free s2Scr 7
  post := fun (T, Ω_T, A_pad, nExt, mExt) args v =>
    ⨆ (tPtr : ℕ) (aPtr : ℕ) (s1Scr : ℕ) (s2Scr : ℕ),
    ⌜args = [tPtr, aPtr, Ω_T.length, s1Scr, s2Scr] ∧ v = 0⌝ *
    Assn.list tPtr T.encode * Assn.list aPtr A_pad.encode *
    (s1Scr + 1 ↦ nExt) * (s1Scr + 2 ↦ mExt) *
    Assn.list s2Scr (cylS2Ptrs1 s1Scr T.n T.m Ω_T.length A_pad.rim.length A_pad.insideEdges.length nExt mExt)

theorem cylExtS2InitA_meets {w : ℕ} {p : Program} {f readEhP : ℕ}
    (hp : p.procs[f]? = some (cylExtS2InitA readEhP))
    (hreadEh : Meets w p readEhP ((cylReadEhLenSpec w).withCost fun _ _ => 50)) :
    Meets w p f ((cylExtS2InitASpec w).withCost fun _ _ => 220) := by
  sep_enter ⟨T, Ω_T, A_pad, nExt, mExt⟩ with hnExt hmExt htFit haFit hs1Fit hs2Fit hw1
  wr_set ehLen := A_pad.insideEdges.length
  wr_set capE := T.m + 2 * Ω_T.length + 2 * A_pad.rim.length
  have hs1_u : s1Scr + (8 + (ehLen + T.m + 3 * T.n + (2 + 2 * T.m + 4 * Ω_T.length + 4 * A_pad.rim.length)) +
      (2 * T.n + 11 * capE + 5) +
      ((T.n + 3 + 4 * capE) + (2 + 3 * capE + (T.n + 2)) + (T.n + 3 + 4 * capE) + 64 * (T.n + 2 + capE + 2)) +
      2 * capE) < 2 ^ w := hs1Fit
  sep_apply Wram.list_encode_eq tPtr T
  sep_step; sep_step -- tN, tM
  sep_apply (Wram.list_encode_eq tPtr T).symm
  have hA_cons : Assn.list aPtr A_pad.encode =
      (aPtr ↦ A_pad.rim.length) * Assn.list (aPtr + 1)
        (A_pad.rim ++ encList A_pad.rimEdges ++ encList A_pad.insideVerts ++ encList A_pad.insideEdges) := by
    unfold RimAnswer.encode encList; simp [Assn.list_cons, List.cons_append]
  sep_apply hA_cons
  sep_step -- cLen
  sep_apply hA_cons.symm
  sep_step from A_pad -- ehLen := readEhP(aPtr)
  sep_step; sep_step -- nExt, mExt
  sep_step; sep_step; sep_step; sep_step -- prepBuf, ehPtr, ovPtr, vnPtr
  sep_step; sep_step; sep_step; sep_step; sep_step -- p0Buf, p0Off, p0Rot, p0Next, p0Orig
  sep_apply (show Assn.free s2Scr 7 = (s2Scr ↦ 0) * (s2Scr + 1 ↦ 0) * (s2Scr + 2 ↦ 0) *
      (s2Scr + 3 ↦ 0) * (s2Scr + 4 ↦ 0) * (s2Scr + 5 ↦ 0) * (s2Scr + 6 ↦ 0) by
    simp [Assn.free, Assn.list]; ac_rfl)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (show (s2Scr ↦ ehPtr) * (s2Scr + 1 ↦ ehPtr + T.m) * (s2Scr + 2 ↦ vnPtr) *
      (s2Scr + 3 ↦ p0Off) * (s2Scr + 4 ↦ p0Rot) * (s2Scr + 5 ↦ p0Next) * (s2Scr + 6 ↦ p0Orig) =
      Assn.list s2Scr (cylS2Ptrs1 s1Scr T.n T.m Ω_T.length A_pad.rim.length ehLen nExt mExt) by
    unfold cylS2Ptrs1 cylExtPrepSpace cylExtRawCap
    simp only [Assn.list_cons, Assn.list_nil, mul_one]
    have e0 : ehPtr = s1Scr + 8 + ehLen := by wr_omega
    have e1 : ehPtr + T.m = s1Scr + 8 + ehLen + T.m := by wr_omega
    have e2 : vnPtr = s1Scr + 8 + ehLen + T.m + T.n := by wr_omega
    have e3 : p0Off = s1Scr + 8 + (ehLen + T.m + 3 * T.n + (2 + 2 * T.m + 4 * Ω_T.length + 4 * A_pad.rim.length)) + 2 * mExt := by wr_omega
    have e4 : p0Rot = s1Scr + 8 + (ehLen + T.m + 3 * T.n + (2 + 2 * T.m + 4 * Ω_T.length + 4 * A_pad.rim.length)) + 2 * mExt + nExt + 1 := by wr_omega
    have e5 : p0Next = s1Scr + 8 + (ehLen + T.m + 3 * T.n + (2 + 2 * T.m + 4 * Ω_T.length + 4 * A_pad.rim.length)) + 2 * mExt + nExt + 1 + 2 * mExt := by wr_omega
    have e6 : p0Orig = s1Scr + 8 + (ehLen + T.m + 3 * T.n + (2 + 2 * T.m + 4 * Ω_T.length + 4 * A_pad.rim.length)) + 2 * mExt + nExt + 1 + 2 * mExt + 4 * mExt := by wr_omega
    rw [e0, e2, e3, e4, e5, e6]; simp only [Nat.add_assoc]; ac_rfl)
  sep_step -- return 0

/-- Write the 7 Stage-2 buffer pointers `cylS2Ptrs2` into `s2Scr[7..13]`. -/
wram_def cylExtS2InitB (tPtr, aPtr, omLen, s2Scr) {
  tN := mem[tPtr]
  tM := mem[tPtr + 1]
  cLen := mem[aPtr]
  capE := tM + 2 * omLen + 2 * cLen
  oePtr := s2Scr + 18
  rp2 := oePtr + tM
  dsPtr := rp2 + 6 * capE + 3 * tM
  lsPtr := dsPtr + 2 * capE + tM + tN
  parEntPtr := lsPtr + tM
  recsScr := parEntPtr + 2 * capE
  expScr := recsScr + 2 + 5 * tM + 6 * capE + tN
  mem[s2Scr + 7] := oePtr
  mem[s2Scr + 8] := rp2
  mem[s2Scr + 9] := dsPtr
  mem[s2Scr + 10] := lsPtr
  mem[s2Scr + 11] := parEntPtr
  mem[s2Scr + 12] := recsScr
  mem[s2Scr + 13] := expScr
  return 0
}

def cylExtS2InitBSpec (w : ℕ) : Spec (Graph × List ℕ × RimAnswer) where
  pre := fun (T, Ω_T, A_pad) args =>
    ⨆ (tPtr : ℕ) (aPtr : ℕ) (s2Scr : ℕ),
    let capE := T.m + 2 * Ω_T.length + 2 * A_pad.rim.length
    ⌜args = [tPtr, aPtr, Ω_T.length, s2Scr] ∧
      tPtr + T.encode.length < 2 ^ w ∧ aPtr + A_pad.encode.length < 2 ^ w ∧
      s2Scr + cylExtStage2Space T.n T.m capE + 4 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list tPtr T.encode * Assn.list aPtr A_pad.encode * Assn.free (s2Scr + 7) 7
  post := fun (T, Ω_T, A_pad) args v =>
    ⨆ (tPtr : ℕ) (aPtr : ℕ) (s2Scr : ℕ),
    let capE := T.m + 2 * Ω_T.length + 2 * A_pad.rim.length
    ⌜args = [tPtr, aPtr, Ω_T.length, s2Scr] ∧ v = 0⌝ *
    Assn.list tPtr T.encode * Assn.list aPtr A_pad.encode *
    Assn.list (s2Scr + 7) (cylS2Ptrs2 s2Scr T.n T.m capE)

theorem cylExtS2InitB_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some cylExtS2InitB) :
    Meets w p f ((cylExtS2InitBSpec w).withCost fun _ _ => 180) := by
  sep_enter ⟨T, Ω_T, A_pad⟩ with htFit haFit hs2Fit hw1
  wr_set capE := T.m + 2 * Ω_T.length + 2 * A_pad.rim.length
  have hs2_u : s2Scr + (18 + T.m + (6 * capE + 3 * T.m) + (2 * capE + T.m + T.n) + T.m + 2 * capE +
      (2 + 5 * T.m + 6 * capE + T.n) + (T.n + 14 * capE + 14 * (2 * capE + T.m + T.n) + 11 * T.m + 4)) + 4 < 2 ^ w := hs2Fit
  sep_apply Wram.list_encode_eq tPtr T
  sep_step; sep_step -- tN, tM
  sep_apply (Wram.list_encode_eq tPtr T).symm
  have hA_cons : Assn.list aPtr A_pad.encode =
      (aPtr ↦ A_pad.rim.length) * Assn.list (aPtr + 1)
        (A_pad.rim ++ encList A_pad.rimEdges ++ encList A_pad.insideVerts ++ encList A_pad.insideEdges) := by
    unfold RimAnswer.encode encList; simp [Assn.list_cons, List.cons_append]
  sep_apply hA_cons
  sep_step -- cLen
  sep_apply hA_cons.symm
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (show Assn.free (s2Scr + 7) 7 = (s2Scr + 7 ↦ 0) * (s2Scr + 8 ↦ 0) * (s2Scr + 9 ↦ 0) *
      (s2Scr + 10 ↦ 0) * (s2Scr + 11 ↦ 0) * (s2Scr + 12 ↦ 0) * (s2Scr + 13 ↦ 0) by
    simp [Assn.free, Assn.list, Nat.add_assoc]; ac_rfl)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (show (s2Scr + 7 ↦ s2Scr + 18) * (s2Scr + 8 ↦ rp2) * (s2Scr + 9 ↦ dsPtr) *
      (s2Scr + 10 ↦ lsPtr) * (s2Scr + 11 ↦ parEntPtr) * (s2Scr + 12 ↦ recsScr) * (s2Scr + 13 ↦ expScr) =
      Assn.list (s2Scr + 7) (cylS2Ptrs2 s2Scr T.n T.m capE) by
    unfold cylS2Ptrs2 cylExtRecs2ScrSpace
    simp only [Assn.list_cons, Assn.list_nil, mul_one]
    have e1 : rp2 = s2Scr + 18 + T.m := by wr_omega
    have e2 : dsPtr = s2Scr + 18 + T.m + 6 * capE + 3 * T.m := by wr_omega
    have e3 : lsPtr = s2Scr + 18 + T.m + 6 * capE + 3 * T.m + 2 * capE + T.m + T.n := by wr_omega
    have e4 : parEntPtr = s2Scr + 18 + T.m + 6 * capE + 3 * T.m + 2 * capE + T.m + T.n + T.m := by wr_omega
    have e5 : recsScr = s2Scr + 18 + T.m + 6 * capE + 3 * T.m + 2 * capE + T.m + T.n + T.m + 2 * capE := by wr_omega
    have e6 : expScr = s2Scr + 18 + T.m + 6 * capE + 3 * T.m + 2 * capE + T.m + T.n + T.m + 2 * capE + (2 + 5 * T.m + 6 * capE + T.n) := by wr_omega
    rw [e1, e2, e3, e4, e5, e6]; simp only [Nat.add_assoc]; ac_rfl)
  sep_step -- return 0

private lemma cylS2Ptrs1_list_eq (s1Scr s2Scr tN tM omLen cLen ehLen nExt mExt : ℕ) :
    let prepBuf := s1Scr + 8
    let ehPtr := prepBuf + ehLen
    let ovPtr := ehPtr + tM
    let vnPtr := ovPtr + tN
    let p0Buf := prepBuf + cylExtPrepSpace tN tM omLen cLen ehLen
    let p0Off := p0Buf + 2 * mExt
    let p0Rot := p0Off + nExt + 1
    let p0Next := p0Rot + 2 * mExt
    let p0Orig := p0Next + 4 * mExt
    Assn.list s2Scr (cylS2Ptrs1 s1Scr tN tM omLen cLen ehLen nExt mExt) =
      (s2Scr ↦ ehPtr) * (s2Scr + 1 ↦ ovPtr) * (s2Scr + 2 ↦ vnPtr) *
      (s2Scr + 3 ↦ p0Off) * (s2Scr + 4 ↦ p0Rot) * (s2Scr + 5 ↦ p0Next) * (s2Scr + 6 ↦ p0Orig) := by
  dsimp only; unfold cylS2Ptrs1
  simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc]; ac_rfl

private lemma cylS2Ptrs2_list_eq (s2Scr tN tM capE : ℕ) :
    let oePtr := s2Scr + 18
    let rp2 := oePtr + tM
    let dsPtr := rp2 + 6 * capE + 3 * tM
    let lsPtr := dsPtr + 2 * capE + tM + tN
    let parEntPtr := lsPtr + tM
    let recsScr := parEntPtr + 2 * capE
    let expScr := recsScr + cylExtRecs2ScrSpace tN capE tM
    Assn.list (s2Scr + 7) (cylS2Ptrs2 s2Scr tN tM capE) =
      (s2Scr + 7 ↦ oePtr) * (s2Scr + 8 ↦ rp2) * (s2Scr + 9 ↦ dsPtr) *
      (s2Scr + 10 ↦ lsPtr) * (s2Scr + 11 ↦ parEntPtr) * (s2Scr + 12 ↦ recsScr) * (s2Scr + 13 ↦ expScr) := by
  dsimp only; unfold cylS2Ptrs2
  simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc]; ac_rfl

/-- Stage-2 runner A: load pointers from `s2Scr[0..13]`, run `cylExtStage2A`, store `n2` at `s2Scr[14]`. -/
wram_def cylExtS2RunA (stage2AP : ℕ) (tPtr, s1Scr, s2Scr) {
  tM := mem[tPtr + 1]
  nExt := mem[s1Scr + 1]
  m0 := mem[s1Scr + 3]
  ehPtr := mem[s2Scr]
  vnPtr := mem[s2Scr + 2]
  p0Off := mem[s2Scr + 3]
  p0Rot := mem[s2Scr + 4]
  p0Orig := mem[s2Scr + 6]
  oePtr := mem[s2Scr + 7]
  rp2 := mem[s2Scr + 8]
  dsPtr := mem[s2Scr + 9]
  lsPtr := mem[s2Scr + 10]
  parEntPtr := mem[s2Scr + 11]
  recsScr := mem[s2Scr + 12]
  n2 := stage2AP(tPtr, ehPtr, vnPtr, p0Off, p0Rot, p0Orig, nExt, m0, tM,
    rp2, oePtr, dsPtr, lsPtr, parEntPtr, recsScr, s2Scr + 15)
  mem[s2Scr + 14] := n2
  return 0
}

def cylExtS2RunASpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ × PosRot × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (T, ehMark, vNew, P_0, tN, capE, omLen, cLen, ehLen, mExt) args =>
    ⨆ (tPtr : ℕ) (s1Scr : ℕ) (s2Scr : ℕ),
    let prepBuf := s1Scr + 8
    let ehPtr := prepBuf + ehLen
    let vnPtr := ehPtr + T.m + tN
    let p0Buf := prepBuf + cylExtPrepSpace tN T.m omLen cLen ehLen
    let p0Off := p0Buf + 2 * mExt
    let p0Rot := p0Off + P_0.n + 1
    let p0Orig := p0Rot + 6 * mExt
    let oePtr := s2Scr + 18
    let rp2 := oePtr + T.m
    let dsPtr := rp2 + 6 * capE + 3 * T.m
    let lsPtr := dsPtr + 2 * capE + T.m + tN
    let parEntPtr := lsPtr + T.m
    let recsScr := parEntPtr + 2 * capE
    let C_ext := cylExtNonLoopGraph T ehMark vNew P_0.n
    let recs2S := cylRecs2Sorted P_0.n P_0 C_ext
    ⌜args = [tPtr, s1Scr, s2Scr] ∧
      T.IsValid ∧ ehMark.length = T.m ∧ vNew.length = T.n ∧ P_0.IsValid ∧
      P_0.n ≤ tN ∧ P_0.m ≤ capE ∧ T.n = tN ∧
      (∀ j < T.m, ehMark.getD j 0 = 0 → (T.edges.getD j (0, 0)).1 ≠ (T.edges.getD j (0, 0)).2 →
        vNew.getD (T.edges.getD j (0, 0)).1 0 < P_0.n ∧ vNew.getD (T.edges.getD j (0, 0)).2 0 < P_0.n) ∧
      (∀ j < T.m, ehMark.getD j 0 = 0 → (T.edges.getD j (0, 0)).1 = (T.edges.getD j (0, 0)).2 →
        vNew.getD (T.edges.getD j (0, 0)).1 0 < P_0.n) ∧
      (∀ d ∈ cylScanDarts recs2S 0, d < 2 * P_0.m) ∧
      tPtr + T.encode.length < 2 ^ w ∧ ehPtr + T.m < 2 ^ w ∧ vnPtr + T.n < 2 ^ w ∧
      p0Off + P_0.n + 1 < 2 ^ w ∧ p0Rot + 2 * P_0.m < 2 ^ w ∧ p0Orig + 2 * P_0.m < 2 ^ w ∧
      s1Scr + 4 < 2 ^ w ∧ s2Scr + cylExtStage2Space tN T.m capE + 4 < 2 ^ w ∧
      6 * capE + 3 * T.m + 2 * tN + 3 < 2 ^ w ∧ 6 < 2 ^ w⌝ *
    (s1Scr + 1 ↦ P_0.n) * (s1Scr + 3 ↦ P_0.m) *
    Assn.list s2Scr (cylS2Ptrs1 s1Scr tN T.m omLen cLen ehLen P_0.n mExt) *
    Assn.list (s2Scr + 7) (cylS2Ptrs2 s2Scr tN T.m capE) *
    (s2Scr + 14 ↦ 0) * (s2Scr + 15 ↦ 0) * (s2Scr + 16 ↦ 0) *
    cylS2ARoAssn tPtr ehPtr vnPtr p0Off p0Rot p0Orig T ehMark vNew P_0 *
    Assn.free oePtr T.m * Assn.free rp2 (6 * capE + 3 * T.m) *
    Assn.free dsPtr (2 * capE + T.m + tN) * Assn.free lsPtr T.m *
    Assn.free parEntPtr (2 * capE) * Assn.free recsScr (cylExtRecs2ScrSpace tN capE T.m)
  post := fun (T, ehMark, vNew, P_0, tN, capE, omLen, cLen, ehLen, mExt) args v =>
    ⨆ (tPtr : ℕ) (s1Scr : ℕ) (s2Scr : ℕ),
    let prepBuf := s1Scr + 8
    let ehPtr := prepBuf + ehLen
    let vnPtr := ehPtr + T.m + tN
    let p0Buf := prepBuf + cylExtPrepSpace tN T.m omLen cLen ehLen
    let p0Off := p0Buf + 2 * mExt
    let p0Rot := p0Off + P_0.n + 1
    let p0Orig := p0Rot + 6 * mExt
    let oePtr := s2Scr + 18
    let rp2 := oePtr + T.m
    let dsPtr := rp2 + 6 * capE + 3 * T.m
    let lsPtr := dsPtr + 2 * capE + T.m + tN
    let parEntPtr := lsPtr + T.m
    let recsScr := parEntPtr + 2 * capE
    let C_ext := cylExtNonLoopGraph T ehMark vNew P_0.n
    let recs2S := cylRecs2Sorted P_0.n P_0 C_ext
    let origE := cylExtNonLoopIds T ehMark T.m
    let c2 := cylScanDarts recs2S 0
    let ds := c2 ++ (List.range P_0.n).map (bufDart P_0)
    let ls := (cylScanLoops T ehMark vNew T.m).map fun p => bufDart P_0 p.2
    ⌜args = [tPtr, s1Scr, s2Scr] ∧ v = 0 ∧
      recs2S.length ≤ 2 * P_0.m + T.m ∧ c2.length ≤ recs2S.length ∧ ls.length ≤ T.m⌝ *
    (s1Scr + 1 ↦ P_0.n) * (s1Scr + 3 ↦ P_0.m) *
    Assn.list s2Scr (cylS2Ptrs1 s1Scr tN T.m omLen cLen ehLen P_0.n mExt) *
    Assn.list (s2Scr + 7) (cylS2Ptrs2 s2Scr tN T.m capE) *
    (s2Scr + 14 ↦ recs2S.length) * (s2Scr + 15 ↦ c2.length) * (s2Scr + 16 ↦ ls.length) *
    cylS2ARoAssn tPtr ehPtr vnPtr p0Off p0Rot p0Orig T ehMark vNew P_0 *
    Assn.list oePtr origE * Assn.block (oePtr + origE.length) (T.m - origE.length) *
    Assn.list rp2 recs2S.flatten * Assn.block (rp2 + 3 * recs2S.length) (6 * capE + 3 * T.m - 3 * recs2S.length) *
    Assn.list dsPtr ds * Assn.block (dsPtr + ds.length) (2 * capE + T.m + tN - ds.length) *
    Assn.list lsPtr ls * Assn.block (lsPtr + ls.length) (T.m - ls.length) *
    Assn.list parEntPtr ((List.range (2 * P_0.m)).map (PosRot.parEnter P_0.m ds)) *
    Assn.block (parEntPtr + 2 * P_0.m) (2 * capE - 2 * P_0.m) *
    Assn.block recsScr (cylExtRecs2ScrSpace tN capE T.m)

section
attribute [local irreducible] cylRecs2RoAssn cylS2ARoAssn

private lemma cylS2ARo_pull_T (tPtr ehPtr vnPtr p0Off p0Rot p0Orig : ℕ)
    (T : Graph) (ehMark vNew : List ℕ) (P_0 : PosRot) :
    cylS2ARoAssn tPtr ehPtr vnPtr p0Off p0Rot p0Orig T ehMark vNew P_0 =
      Assn.list tPtr T.encode *
      (Assn.list ehPtr ehMark * Assn.list vnPtr vNew * Assn.list p0Orig (posRotOrigList P_0) *
       Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten) := by
  unfold cylS2ARoAssn cylRecs2RoAssn; simp only [mul_assoc]

theorem cylExtS2RunA_meets {w : ℕ} {p : Program} {f stage2AP : ℕ}
    (hp : p.procs[f]? = some (cylExtS2RunA stage2AP))
    (h2A : Meets w p stage2AP ((cylExtStage2ASpec w).withCost fun x _ =>
      400 * x.2.2.2.1.n + 2300 * x.2.2.2.1.m + 1350 * x.1.m + 1600)) :
    Meets w p f ((cylExtS2RunASpec w).withCost fun x _ =>
      400 * x.2.2.2.1.n + 2300 * x.2.2.2.1.m + 1350 * x.1.m + 1850) := by
  sep_enter ⟨T, ehMark, vNew, P_0, tN, capE, omLen, cLen, ehLen, mExt⟩ with
    hT hehL hvnL hP0 hPn_le hPm_le hTnEq hCext_lt hloop_lt hc2_lt
    htFit hehFit hvnFit hpO hpR hpG hs1Fit hs2Fit hcap hw6
  wr_set prepBuf := s1Scr + 8
  wr_set ehPtr := prepBuf + ehLen
  wr_set vnPtr := ehPtr + T.m + tN
  wr_set p0Buf := prepBuf + cylExtPrepSpace tN T.m omLen cLen ehLen
  wr_set p0Off := p0Buf + 2 * mExt
  wr_set p0Rot := p0Off + P_0.n + 1
  wr_set p0Orig := p0Rot + 6 * mExt
  wr_set oePtr := s2Scr + 18
  wr_set rp2 := oePtr + T.m
  wr_set dsPtr := rp2 + 6 * capE + 3 * T.m
  wr_set lsPtr := dsPtr + 2 * capE + T.m + tN
  wr_set parEntPtr := lsPtr + T.m
  wr_set recsScr := parEntPtr + 2 * capE
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (cylExtS2RunASpec w).post (T, ehMark, vNew, P_0, tN, capE, omLen, cLen, ehLen, mExt)
        [tPtr, s1Scr, s2Scr] o.value) = postFn
  have hs2_u : s2Scr + (18 + T.m + (6 * capE + 3 * T.m) + (2 * capE + T.m + tN) + T.m + 2 * capE +
      (2 + 5 * T.m + 6 * capE + tN) + (tN + 14 * capE + 14 * (2 * capE + T.m + tN) + 11 * T.m + 4)) + 4 < 2 ^ w := hs2Fit
  sep_apply (cylS2ARo_pull_T tPtr ehPtr vnPtr p0Off p0Rot p0Orig T ehMark vNew P_0)
  sep_apply Wram.list_encode_eq tPtr T
  sep_step -- tM
  sep_apply (Wram.list_encode_eq tPtr T).symm
  sep_apply (cylS2ARo_pull_T tPtr ehPtr vnPtr p0Off p0Rot p0Orig T ehMark vNew P_0).symm
  sep_step; sep_step -- nExt, m0
  sep_apply (cylS2Ptrs1_list_eq s1Scr s2Scr tN T.m omLen cLen ehLen P_0.n mExt)
  sep_apply (cylS2Ptrs2_list_eq s2Scr tN T.m capE)
  sep_step; sep_step; sep_step; sep_step; sep_step -- ehPtr, vnPtr, p0Off, p0Rot, p0Orig
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step -- oePtr..recsScr
  sep_apply (cylS2Ptrs1_list_eq s1Scr s2Scr tN T.m omLen cLen ehLen P_0.n mExt).symm
  sep_apply (cylS2Ptrs2_list_eq s2Scr tN T.m capE).symm
  have hp_eq : p0Off + P_0.n + 1 + 2 * mExt + 4 * mExt = p0Orig := by dsimp only [p0Orig, p0Rot]; wr_omega
  rw [hp_eq] at hp0Orig_1
  have hrc_eq : cylExtRecs2ScrSpace tN capE T.m = 2 + 5 * T.m + 6 * capE + tN := rfl
  sep_step from (T, ehMark, vNew, P_0, tN, capE) with h2_le hc2_le hls_le hn2 -- n2 := stage2AP(...)
  subst hn2
  sep_step -- mem[s2Scr + 14] := n2
  subst hPost
  sep_step -- return 0

end

/-- Stage-2 runner B: load pointers from `s1Scr`/`s2Scr`, run `cylExpandAndMap`, return `cntPtr`. -/
wram_def cylExtS2RunB (expMapP : ℕ) (s1Scr, s2Scr, outPtr) {
  nExt := mem[s1Scr + 1]
  m0 := mem[s1Scr + 3]
  rOut := mem[s1Scr + 4]
  rIn := mem[s1Scr + 5]
  ovPtr := mem[s2Scr + 1]
  p0Off := mem[s2Scr + 3]
  p0Rot := mem[s2Scr + 4]
  p0Next := mem[s2Scr + 5]
  dsPtr := mem[s2Scr + 9]
  lsPtr := mem[s2Scr + 10]
  parEntPtr := mem[s2Scr + 11]
  expScr := mem[s2Scr + 13]
  nC2 := mem[s2Scr + 15]
  nC10 := mem[s2Scr + 16]
  dOut := rOut / 2
  evOut := rOut % 2
  dIn := rIn / 2
  evIn := rIn % 2
  dsLen := nC2 + nExt
  cntPtr := expMapP(p0Off, p0Rot, p0Next, nExt, m0, dOut, evOut, dIn, evIn, ovPtr,
    dsPtr, dsLen, lsPtr, nC10, parEntPtr, expScr, outPtr, s2Scr + 17)
  return cntPtr
}

/-- Input bundle for `cylExtS2RunBSpec`. -/
structure CylS2RunBData where
  P_0 : PosRot
  ds : List ℕ
  ls : List ℕ
  P_fin : PosRot
  vOld : List ℕ
  dOut : ℕ
  evOut : Bool
  dIn : ℕ
  evIn : Bool
  tN : ℕ
  tM : ℕ
  capE : ℕ
  omLen : ℕ
  cLen : ℕ
  ehLen : ℕ
  mExt : ℕ
  nC2 : ℕ

def cylExtS2RunBSpec (w : ℕ) : Spec CylS2RunBData where
  pre := fun x args =>
    ⨆ (s1Scr : ℕ) (s2Scr : ℕ) (outPtr : ℕ),
    let prepBuf := s1Scr + 8
    let ovPtr := prepBuf + x.ehLen + x.tM
    let p0Buf := prepBuf + cylExtPrepSpace x.tN x.tM x.omLen x.cLen x.ehLen
    let p0Off := p0Buf + 2 * x.mExt
    let p0Rot := p0Off + x.P_0.n + 1
    let p0Next := p0Rot + 2 * x.mExt
    let oePtr := s2Scr + 18
    let rp2 := oePtr + x.tM
    let dsPtr := rp2 + 6 * x.capE + 3 * x.tM
    let lsPtr := dsPtr + 2 * x.capE + x.tM + x.tN
    let parEntPtr := lsPtr + x.tM
    let recsScr := parEntPtr + 2 * x.capE
    let expScr := recsScr + cylExtRecs2ScrSpace x.tN x.capE x.tM
    ⌜args = [s1Scr, s2Scr, outPtr] ∧
      x.P_0.IsValid ∧ x.P_fin.IsValid ∧ x.P_0.n = x.vOld.length ∧
      x.P_fin.n = x.P_0.n ∧ x.P_fin.m = x.P_0.m + x.ds.length + x.ls.length ∧
      x.ds.length = x.nC2 + x.P_0.n ∧
      x.dOut < 2 * x.P_0.m ∧ x.dIn < 2 * x.P_0.m ∧
      (∀ d ∈ x.ds, d < 2 * x.P_0.m) ∧ (∀ d ∈ x.ls, d < 2 * x.P_0.m) ∧
      (∀ u < x.P_0.n, x.P_fin.rot.getD u [] = (x.P_0.rot.getD u []).flatMap (dartExpList x.P_0.m x.ds x.ls)) ∧
      (∀ v ∈ x.vOld, v + 1 < 2 ^ w) ∧
      s1Scr + 6 < 2 ^ w ∧ s2Scr + 18 < 2 ^ w ∧
      p0Off + x.P_0.n + 1 < 2 ^ w ∧ p0Rot + 2 * x.P_0.m < 2 ^ w ∧ p0Next + 2 * x.P_0.m < 2 ^ w ∧
      ovPtr + x.P_0.n < 2 ^ w ∧ dsPtr + x.ds.length < 2 ^ w ∧ lsPtr + x.ls.length < 2 ^ w ∧
      parEntPtr + 2 * x.P_0.m < 2 ^ w ∧
      expScr + diskExpandSpace x.P_0.n x.P_0.m x.ds.length x.ls.length < 2 ^ w ∧
      outPtr + (2 + 16 * (x.P_0.m + x.ds.length + x.ls.length)) + 1 < 2 ^ w ∧
      4 * (x.P_0.m + x.ds.length + x.ls.length) + 4 < 2 ^ w ∧ 9 < 2 ^ w⌝ *
    (s1Scr + 1 ↦ x.P_0.n) * (s1Scr + 3 ↦ x.P_0.m) *
    (s1Scr + 4 ↦ 2 * x.dOut + x.evOut.toNat) * (s1Scr + 5 ↦ 2 * x.dIn + x.evIn.toNat) *
    Assn.list s2Scr (cylS2Ptrs1 s1Scr x.tN x.tM x.omLen x.cLen x.ehLen x.P_0.n x.mExt) *
    Assn.list (s2Scr + 7) (cylS2Ptrs2 s2Scr x.tN x.tM x.capE) *
    (s2Scr + 15 ↦ x.nC2) * (s2Scr + 16 ↦ x.ls.length) * (s2Scr + 17 ↦ 0) *
    cylExpRoA p0Off p0Rot dsPtr lsPtr x.P_0 x.ds x.ls *
    cylExpRoB p0Next ovPtr parEntPtr x.P_0 x.vOld x.ds *
    Assn.free expScr (diskExpandSpace x.P_0.n x.P_0.m x.ds.length x.ls.length) *
    Assn.free outPtr (2 + 16 * (x.P_0.m + x.ds.length + x.ls.length))
  post := fun x args v =>
    ⨆ (s1Scr : ℕ) (s2Scr : ℕ) (outPtr : ℕ),
    let prepBuf := s1Scr + 8
    let ovPtr := prepBuf + x.ehLen + x.tM
    let p0Buf := prepBuf + cylExtPrepSpace x.tN x.tM x.omLen x.cLen x.ehLen
    let p0Off := p0Buf + 2 * x.mExt
    let p0Rot := p0Off + x.P_0.n + 1
    let p0Next := p0Rot + 2 * x.mExt
    let oePtr := s2Scr + 18
    let rp2 := oePtr + x.tM
    let dsPtr := rp2 + 6 * x.capE + 3 * x.tM
    let lsPtr := dsPtr + 2 * x.capE + x.tM + x.tN
    let parEntPtr := lsPtr + x.tM
    let recsScr := parEntPtr + 2 * x.capE
    let expScr := recsScr + cylExtRecs2ScrSpace x.tN x.capE x.tM
    let nm := x.P_fin.toNodeMap (fun u => if u < x.P_0.n then some (x.vOld.getD u 0) else none)
    let outerFl := if x.evOut then 2 * PosRot.parEnter x.P_0.m x.ds x.dOut
                   else 2 * x.P_fin.prevDart (PosRot.parEnter x.P_0.m x.ds (x.P_0.nextDart x.dOut)) + 1
    let innerFl := if x.evIn then 2 * PosRot.parEnter x.P_0.m x.ds x.dIn
                   else 2 * x.P_fin.prevDart (PosRot.parEnter x.P_0.m x.ds (x.P_0.nextDart x.dIn)) + 1
    ⌜args = [s1Scr, s2Scr, outPtr] ∧ v = outPtr + nm.encode.length + 1⌝ *
    (s1Scr + 1 ↦ x.P_0.n) * (s1Scr + 3 ↦ x.P_0.m) *
    (s1Scr + 4 ↦ 2 * x.dOut + x.evOut.toNat) * (s1Scr + 5 ↦ 2 * x.dIn + x.evIn.toNat) *
    Assn.list s2Scr (cylS2Ptrs1 s1Scr x.tN x.tM x.omLen x.cLen x.ehLen x.P_0.n x.mExt) *
    Assn.list (s2Scr + 7) (cylS2Ptrs2 s2Scr x.tN x.tM x.capE) *
    (s2Scr + 15 ↦ x.nC2) * (s2Scr + 16 ↦ x.ls.length) * (s2Scr + 17 ↦ innerFl) *
    cylExpRoA p0Off p0Rot dsPtr lsPtr x.P_0 x.ds x.ls *
    cylExpRoB p0Next ovPtr parEntPtr x.P_0 x.vOld x.ds *
    Assn.block expScr (diskExpandSpace x.P_0.n x.P_0.m x.ds.length x.ls.length) *
    Assn.list outPtr nm.encode * (outPtr + nm.encode.length ↦ outerFl)

section
attribute [local irreducible] cylExpRoA cylExpRoB

theorem cylExtS2RunB_meets {w : ℕ} {p : Program} {f expMapP : ℕ}
    (hp : p.procs[f]? = some (cylExtS2RunB expMapP))
    (hexpM : Meets w p expMapP ((cylExpandAndMapSpec w).withCost fun x _ =>
      250 * x.P_0.n + 3800 * x.P_0.m + 2400 * x.ds.length + 2000 * x.ls.length + 2500)) :
    Meets w p f ((cylExtS2RunBSpec w).withCost fun x _ =>
      250 * x.P_0.n + 3800 * x.P_0.m + 2400 * x.ds.length + 2000 * x.ls.length + 2750) := by
  sep_enter x with
    hP0 hPfin hP0n hPfinN hPfinM hdsL hdOut_lt hdIn_lt hds hls hrot hovW
    hs1Fit hs2Fit hpO hpR hpN hovFit hdsFit hlsFit hparE hexpFit houtFit h4mP hw9
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (cylExtS2RunBSpec w).post x [s1Scr, s2Scr, outPtr] o.value) = postFn
  sep_step; sep_step; sep_step; sep_step -- nExt, m0, rOut, rIn
  subst hrOut hrIn
  sep_apply (cylS2Ptrs1_list_eq s1Scr s2Scr x.tN x.tM x.omLen x.cLen x.ehLen x.P_0.n x.mExt)
  sep_apply (cylS2Ptrs2_list_eq s2Scr x.tN x.tM x.capE)
  sep_step; sep_step; sep_step; sep_step -- ovPtr, p0Off, p0Rot, p0Next
  sep_step; sep_step; sep_step; sep_step -- dsPtr, lsPtr, parEntPtr, expScr
  sep_apply (cylS2Ptrs1_list_eq s1Scr s2Scr x.tN x.tM x.omLen x.cLen x.ehLen x.P_0.n x.mExt).symm
  sep_apply (cylS2Ptrs2_list_eq s2Scr x.tN x.tM x.capE).symm
  sep_step; sep_step -- nC2, nC10
  have hdO_eq : (2 * x.dOut + x.evOut.toNat) / 2 = x.dOut := by cases x.evOut <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> wr_omega
  have heO_eq : (2 * x.dOut + x.evOut.toNat) % 2 = x.evOut.toNat := by cases x.evOut <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> wr_omega
  have hdI_eq : (2 * x.dIn + x.evIn.toNat) / 2 = x.dIn := by cases x.evIn <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> wr_omega
  have heI_eq : (2 * x.dIn + x.evIn.toNat) % 2 = x.evIn.toNat := by cases x.evIn <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> wr_omega
  sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [hdO_eq, heO_eq, hdI_eq, heI_eq] at *
  sep_step from ⟨x.P_0, x.ds, x.ls, x.P_fin, x.vOld, x.dOut, x.evOut, x.dIn, x.evIn⟩ -- cntPtr := expMapP(...)
  have hnm_eq : (x.P_fin.toNodeMap fun u => if u < x.vOld.length then some (x.vOld.getD u 0) else none) =
      (x.P_fin.toNodeMap fun u => if u < x.P_0.n then some (x.vOld.getD u 0) else none) := by rw [hP0n]
  sep_apply (congrArg (Assn.list outPtr) (congrArg NodeMap.encode hnm_eq))
  sep_apply (congrArg (fun l => outPtr + l ↦
    if x.evOut = true then 2 * PosRot.parEnter x.P_0.m x.ds x.dOut
    else 2 * x.P_fin.prevDart (PosRot.parEnter x.P_0.m x.ds (x.P_0.nextDart x.dOut)) + 1)
    (congrArg (fun m : NodeMap => m.encode.length) hnm_eq))
  subst hPost
  sep_step -- return cntPtr

end

/-- Stage-2 runner C: load pointers from `s1Scr`/`s2Scr`, run `cylEmitAllCells`, return `endP`. -/
wram_def cylExtS2RunC (emitCellsP : ℕ) (tPtr, aPtr, s1Scr, s2Scr, cntPtr) {
  ehFLen := mem[s1Scr]
  nExt := mem[s1Scr + 1]
  m0 := mem[s1Scr + 3]
  ehPtr := mem[s2Scr]
  ovPtr := mem[s2Scr + 1]
  oePtr := mem[s2Scr + 7]
  rp2 := mem[s2Scr + 8]
  n2 := mem[s2Scr + 14]
  nC2 := mem[s2Scr + 15]
  nC10 := mem[s2Scr + 16]
  fIn := mem[s2Scr + 17]
  endP := emitCellsP(aPtr, s1Scr + 8, ehFLen, fIn, rp2, n2, ovPtr, oePtr, tPtr, ehPtr,
    m0, m0 + nC2 + nExt, nC2, nC10, cntPtr)
  return endP
}

/-- Input bundle for `cylExtS2RunCSpec`. -/
structure CylS2RunCData where
  A_pad : RimAnswer
  ehFilt : List ℕ
  fIn : ℕ
  recs2 : List (List ℕ)
  vOld : List ℕ
  origE : List ℕ
  T : Graph
  ehMark : List ℕ
  m0 : ℕ
  tN : ℕ
  capE : ℕ
  omLen : ℕ
  mExt : ℕ
  nC10 : ℕ

def cylExtS2RunCSpec (w : ℕ) : Spec CylS2RunCData where
  pre := fun x args =>
    ⨆ (tPtr : ℕ) (aPtr : ℕ) (s1Scr : ℕ) (s2Scr : ℕ) (cntPtr : ℕ),
    let prepBuf := s1Scr + 8
    let ehPtr := prepBuf + x.A_pad.insideEdges.length
    let ovPtr := ehPtr + x.T.m
    let oePtr := s2Scr + 18
    let rp2 := oePtr + x.T.m
    let nC2 := (cylScanDarts x.recs2 0).length
    let m1 := x.m0 + nC2 + x.vOld.length
    let eData : CylEmitCellsData := ⟨x.A_pad, x.ehFilt, x.fIn, x.recs2, x.vOld, x.origE, x.T, x.ehMark, x.m0, m1⟩
    let body := cylEmitCellsBody eData
    ⌜args = [tPtr, aPtr, s1Scr, s2Scr, cntPtr] ∧
      x.T.IsValid ∧ x.ehMark.length = x.T.m ∧ Uniform 3 x.recs2 ∧
      x.nC10 = (cylLoopCellsEnc x.T x.ehMark m1 x.T.m).2 ∧
      (∀ r ∈ x.recs2, r.getD 0 0 < x.vOld.length ∧ r.getD 1 0 < x.vOld.length) ∧
      (∀ r ∈ x.recs2, r.getD 2 0 % 3 ≠ 0 → r.getD 2 0 / 3 < x.origE.length) ∧
      s1Scr + 8 + x.ehFilt.length < 2 ^ w ∧ s2Scr + 18 < 2 ^ w ∧
      aPtr + x.A_pad.encode.length < 2 ^ w ∧ rp2 + 3 * x.recs2.length + 3 < 2 ^ w ∧
      ovPtr + x.vOld.length < 2 ^ w ∧ oePtr + x.origE.length < 2 ^ w ∧
      tPtr + x.T.encode.length < 2 ^ w ∧ ehPtr + x.T.m < 2 ^ w ∧
      cntPtr + 2 + body.length + 1 < 2 ^ w ∧
      4 * (x.m0 + x.recs2.length) + 4 < 2 ^ w ∧
      4 * (m1 + x.T.m) + 4 < 2 ^ w ∧
      1 + nC2 + x.nC10 < 2 ^ w ∧ x.fIn < 2 ^ w ∧ 9 < 2 ^ w⌝ *
    (s1Scr ↦ x.ehFilt.length) * (s1Scr + 1 ↦ x.vOld.length) * (s1Scr + 3 ↦ x.m0) *
    Assn.list s2Scr (cylS2Ptrs1 s1Scr x.tN x.T.m x.omLen x.A_pad.rim.length x.A_pad.insideEdges.length x.vOld.length x.mExt) *
    Assn.list (s2Scr + 7) (cylS2Ptrs2 s2Scr x.tN x.T.m x.capE) *
    (s2Scr + 14 ↦ x.recs2.length) * (s2Scr + 15 ↦ nC2) * (s2Scr + 16 ↦ x.nC10) * (s2Scr + 17 ↦ x.fIn) *
    Assn.list aPtr x.A_pad.encode * Assn.list prepBuf x.ehFilt *
    cylDigLoopRoAssn rp2 ovPtr oePtr tPtr ehPtr x.recs2 x.vOld x.origE x.T x.ehMark *
    Assn.free cntPtr (2 + body.length)
  post := fun x args v =>
    ⨆ (tPtr : ℕ) (aPtr : ℕ) (s1Scr : ℕ) (s2Scr : ℕ) (cntPtr : ℕ),
    let prepBuf := s1Scr + 8
    let ehPtr := prepBuf + x.A_pad.insideEdges.length
    let ovPtr := ehPtr + x.T.m
    let oePtr := s2Scr + 18
    let rp2 := oePtr + x.T.m
    let nC2 := (cylScanDarts x.recs2 0).length
    let m1 := x.m0 + nC2 + x.vOld.length
    let eData : CylEmitCellsData := ⟨x.A_pad, x.ehFilt, x.fIn, x.recs2, x.vOld, x.origE, x.T, x.ehMark, x.m0, m1⟩
    let body := cylEmitCellsBody eData
    ⌜args = [tPtr, aPtr, s1Scr, s2Scr, cntPtr] ∧ v = cntPtr + 2 + body.length⌝ *
    (s1Scr ↦ x.ehFilt.length) * (s1Scr + 1 ↦ x.vOld.length) * (s1Scr + 3 ↦ x.m0) *
    Assn.list s2Scr (cylS2Ptrs1 s1Scr x.tN x.T.m x.omLen x.A_pad.rim.length x.A_pad.insideEdges.length x.vOld.length x.mExt) *
    Assn.list (s2Scr + 7) (cylS2Ptrs2 s2Scr x.tN x.T.m x.capE) *
    (s2Scr + 14 ↦ x.recs2.length) * (s2Scr + 15 ↦ nC2) * (s2Scr + 16 ↦ x.nC10) * (s2Scr + 17 ↦ x.fIn) *
    Assn.list aPtr x.A_pad.encode * Assn.list prepBuf x.ehFilt *
    cylDigLoopRoAssn rp2 ovPtr oePtr tPtr ehPtr x.recs2 x.vOld x.origE x.T x.ehMark *
    Assn.list cntPtr ((1 + nC2 + x.nC10) :: body ++ [0])

section
attribute [local irreducible] cylDigLoopRoAssn

theorem cylExtS2RunC_meets {w : ℕ} {p : Program} {f emitCellsP : ℕ}
    (hp : p.procs[f]? = some (cylExtS2RunC emitCellsP))
    (hemitC : Meets w p emitCellsP ((cylEmitAllCellsSpec w).withCost fun x _ =>
      40 * (x.A_pad.rim.length + x.A_pad.insideVerts.length + x.ehFilt.length) +
        220 * x.recs2.length + 210 * x.T.m + 400)) :
    Meets w p f ((cylExtS2RunCSpec w).withCost fun x _ =>
      40 * (x.A_pad.rim.length + x.A_pad.insideVerts.length + x.ehFilt.length) +
        220 * x.recs2.length + 210 * x.T.m + 600) := by
  sep_enter x with
    hT hehL hU hnC10 hkeys htagE hs1Fit hs2Fit haFit hrp hov hoe htFit hehFit hcntFit h4m0 h4m1 hnC hfIn hw9
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (cylExtS2RunCSpec w).post x [tPtr, aPtr, s1Scr, s2Scr, cntPtr] o.value) = postFn
  sep_step; sep_step; sep_step -- ehFLen, nExt, m0
  sep_apply (cylS2Ptrs1_list_eq s1Scr s2Scr x.tN x.T.m x.omLen x.A_pad.rim.length x.A_pad.insideEdges.length x.vOld.length x.mExt)
  sep_apply (cylS2Ptrs2_list_eq s2Scr x.tN x.T.m x.capE)
  sep_step; sep_step; sep_step; sep_step -- ehPtr, ovPtr, oePtr, rp2
  sep_apply (cylS2Ptrs1_list_eq s1Scr s2Scr x.tN x.T.m x.omLen x.A_pad.rim.length x.A_pad.insideEdges.length x.vOld.length x.mExt).symm
  sep_apply (cylS2Ptrs2_list_eq s2Scr x.tN x.T.m x.capE).symm
  sep_step; sep_step; sep_step; sep_step -- n2, nC2, nC10, fIn
  subst hehFLen hnExt hehPtr hovPtr hrp2 hn2 hnC2
  let eData : CylEmitCellsData := ⟨x.A_pad, x.ehFilt, x.fIn, x.recs2, x.vOld, x.origE, x.T, x.ehMark,
    x.m0, x.m0 + (cylScanDarts x.recs2 0).length + x.vOld.length⟩
  sep_step from eData -- endP := emitCellsP(...)
  · subst hPost
    sep_apply (congrArg (fun k => Assn.list cntPtr ((1 + (cylScanDarts x.recs2 0).length + k) :: cylEmitCellsBody eData ++ [0])) hnC10.symm)
    sep_step -- return endP
    all_goals (dsimp only [eData] at *; wr_omega)
  all_goals (dsimp only [eData]; try rw [← hnC10]; wr_omega)

end

/-! ### Top-level Stage 2 `cylExtStage2` (5 tiny calls!) -/

/-- Stage-2 driver: initialize pointer table at `s2Scr[0..13]`, run `cylExtS2RunA`, `cylExtS2RunB`,
and `cylExtS2RunC`, returning `outPtr + R_T.encode.length`. -/
wram_def cylExtStage2 (initAP initBP runAP runBP runCP : ℕ) (tPtr, aPtr, omPtr, omLen, s1Scr, s2Scr, outPtr) {
  u := initAP(tPtr, aPtr, omLen, s1Scr, s2Scr)
  u := initBP(tPtr, aPtr, omLen, s2Scr)
  u := runAP(tPtr, s1Scr, s2Scr)
  cntPtr := runBP(s1Scr, s2Scr, outPtr)
  endP := runCP(tPtr, aPtr, s1Scr, s2Scr, cntPtr)
  return endP
}

/-- Bundled Stage-1 frame atoms held across Stage 2 (excludes the 6 slots `s1Scr[0..5]` and the
read-only arrays passed to `RunA`/`RunB`/`RunC`). -/
private def cylS2KeepAssn (s1Scr omPtr : ℕ) (T : Graph) (Ω_T : List ℕ) (A_pad : RimAnswer)
    (mExt : ℕ) (P_0 : PosRot) : Assn :=
  let ehLen := A_pad.insideEdges.length
  let ehFilt := A_pad.insideEdges.filter (· < T.m)
  let vMark := extMarksList T.n A_pad.insideVerts A_pad.rim
  let vOld := cylCompactOld vMark T.n
  let capE := T.m + 2 * Ω_T.length + 2 * A_pad.rim.length
  let prepBuf := s1Scr + 8
  let p0Buf := prepBuf + cylExtPrepSpace T.n T.m Ω_T.length A_pad.rim.length ehLen
  let planScr := p0Buf + p0BufSpace T.n capE
  ⌜P_0.n = vOld.length ∧ P_0.m ≤ mExt⌝ *
  Assn.list omPtr Ω_T *
  Assn.block (s1Scr + 6) 2 *
  Assn.block (prepBuf + ehFilt.length) (ehLen - ehFilt.length) *
  Assn.block (prepBuf + ehLen + T.m + vOld.length) (T.n - vOld.length) *
  Assn.block (prepBuf + ehLen + T.m + 2 * T.n) (T.n + cylExtRawCap T.m Ω_T.length A_pad.rim.length) *
  Assn.list p0Buf (edgeCells P_0.ends) *
  Assn.block (p0Buf + 2 * P_0.m) (2 * mExt - 2 * P_0.m) *
  Assn.block (p0Buf + 2 * mExt + vOld.length + 1 + 2 * P_0.m) (2 * mExt - 2 * P_0.m) *
  Assn.block (p0Buf + 4 * mExt + vOld.length + 1 + 2 * P_0.m) (2 * mExt - 2 * P_0.m) *
  Assn.list (p0Buf + 6 * mExt + vOld.length + 1) (posRotPrevList P_0) *
  Assn.block (p0Buf + 6 * mExt + vOld.length + 1 + 2 * P_0.m) (2 * mExt - 2 * P_0.m) *
  Assn.block (p0Buf + 8 * mExt + vOld.length + 1 + 2 * P_0.m) (2 * mExt - 2 * P_0.m) *
  Assn.block (p0Buf + 10 * mExt + vOld.length + 1) (vOld.length + mExt + 4) *
  Assn.block (p0Buf + p0BufSpace vOld.length mExt) (p0BufSpace T.n capE - p0BufSpace vOld.length mExt) *
  Assn.block planScr (cylPlanarAScrSpace T.n capE + 2 * capE)

private lemma cylS2_unpack_all (tPtr omPtr aPtr s1Scr : ℕ) (T : Graph) (Ω_T : List ℕ) (A_pad : RimAnswer)
    (mExt : ℕ) (P_0 : PosRot) (dOut : ℕ) (evOut : Bool) (dIn : ℕ) (evIn : Bool) :
    let ehLen := A_pad.insideEdges.length
    let ehFilt := A_pad.insideEdges.filter (· < T.m)
    let ehMark := markLtPrefix T.m A_pad.insideEdges ehLen
    let vMark := extMarksList T.n A_pad.insideVerts A_pad.rim
    let vOld := cylCompactOld vMark T.n
    let vNew := cylCompactNew vMark T.n T.n
    let prepBuf := s1Scr + 8
    let p0Buf := prepBuf + cylExtPrepSpace T.n T.m Ω_T.length A_pad.rim.length ehLen
    cylExtInputAssn tPtr omPtr aPtr T Ω_T A_pad *
    cylExtStage1OutAssn s1Scr T Ω_T A_pad mExt P_0 dOut evOut dIn evIn =
      cylS2KeepAssn s1Scr omPtr T Ω_T A_pad mExt P_0 *
      (s1Scr ↦ ehFilt.length) * (s1Scr + 1 ↦ vOld.length) * (s1Scr + 2 ↦ mExt) *
      (s1Scr + 3 ↦ P_0.m) * (s1Scr + 4 ↦ 2 * dOut + evOut.toNat) * (s1Scr + 5 ↦ 2 * dIn + evIn.toNat) *
      Assn.list tPtr T.encode * Assn.list aPtr A_pad.encode * Assn.list prepBuf ehFilt *
      Assn.list (prepBuf + ehLen) ehMark * Assn.list (prepBuf + ehLen + T.m) vOld *
      Assn.list (prepBuf + ehLen + T.m + T.n) vNew *
      Assn.list (p0Buf + 2 * mExt) (posRotOffsets P_0) *
      Assn.list (p0Buf + 2 * mExt + vOld.length + 1) P_0.rot.flatten *
      Assn.list (p0Buf + 4 * mExt + vOld.length + 1) (posRotNextList P_0) *
      Assn.list (p0Buf + 8 * mExt + vOld.length + 1) (posRotOrigList P_0) := by
  dsimp only
  wr_set ehLen := A_pad.insideEdges.length
  wr_set ehFilt := A_pad.insideEdges.filter (· < T.m)
  wr_set ehMark := markLtPrefix T.m A_pad.insideEdges ehLen
  wr_set vMark := extMarksList T.n A_pad.insideVerts A_pad.rim
  wr_set vOld := cylCompactOld vMark T.n
  wr_set vNew := cylCompactNew vMark T.n T.n
  wr_set capE := T.m + 2 * Ω_T.length + 2 * A_pad.rim.length
  wr_set prepBuf := s1Scr + 8
  wr_set p0Buf := prepBuf + cylExtPrepSpace T.n T.m Ω_T.length A_pad.rim.length ehLen
  wr_set planScr := p0Buf + p0BufSpace T.n capE
  wr_set gSlots := (s1Scr ↦ ehFilt.length) * (s1Scr + 1 ↦ vOld.length) * (s1Scr + 2 ↦ mExt) *
    (s1Scr + 3 ↦ P_0.m) * (s1Scr + 4 ↦ 2 * dOut + evOut.toNat) * (s1Scr + 5 ↦ 2 * dIn + evIn.toNat)
  wr_set gP0Rest :=
    Assn.list p0Buf (edgeCells P_0.ends) *
    Assn.block (p0Buf + 2 * P_0.m) (2 * mExt - 2 * P_0.m) *
    Assn.block (p0Buf + 2 * mExt + vOld.length + 1 + 2 * P_0.m) (2 * mExt - 2 * P_0.m) *
    Assn.block (p0Buf + 4 * mExt + vOld.length + 1 + 2 * P_0.m) (2 * mExt - 2 * P_0.m) *
    Assn.list (p0Buf + 6 * mExt + vOld.length + 1) (posRotPrevList P_0) *
    Assn.block (p0Buf + 6 * mExt + vOld.length + 1 + 2 * P_0.m) (2 * mExt - 2 * P_0.m) *
    Assn.block (p0Buf + 8 * mExt + vOld.length + 1 + 2 * P_0.m) (2 * mExt - 2 * P_0.m) *
    Assn.block (p0Buf + 10 * mExt + vOld.length + 1) (vOld.length + mExt + 4)
  wr_set gP0Ro := Assn.list (p0Buf + 2 * mExt) (posRotOffsets P_0) *
    Assn.list (p0Buf + 2 * mExt + vOld.length + 1) P_0.rot.flatten *
    Assn.list (p0Buf + 4 * mExt + vOld.length + 1) (posRotNextList P_0) *
    Assn.list (p0Buf + 8 * mExt + vOld.length + 1) (posRotOrigList P_0)
  have hp0_sp : posRotBufAssn p0Buf vOld.length mExt P_0 =
      ⌜P_0.n = vOld.length ∧ P_0.m ≤ mExt⌝ * gP0Rest * gP0Ro := by
    unfold posRotBufAssn; dsimp only [gP0Rest, gP0Ro]
    have h1 : ∀ p a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Assn,
        p * a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12 =
        p * (a1 * a2 * a5 * a7 * a8 * a9 * a11 * a12) * (a3 * a4 * a6 * a10) := by
      intro p a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
      have hA : p * a1 * a2 * a3 * a4 * a5 * a6 = p * (a1 * a2 * a5) * (a3 * a4 * a6) := by ac_rfl
      have hB : a7 * a8 * a9 * a10 * a11 * a12 = (a7 * a8 * a9 * a11 * a12) * a10 := by ac_rfl
      rw [hA, show p * (a1 * a2 * a5) * (a3 * a4 * a6) * a7 * a8 * a9 * a10 * a11 * a12 =
          p * (a1 * a2 * a5) * (a3 * a4 * a6) * (a7 * a8 * a9 * a10 * a11 * a12) by simp only [mul_assoc],
        hB]
      ac_rfl
    exact h1 _ _ _ _ _ _ _ _ _ _ _ _ _
  wr_set gPrepRo := Assn.list prepBuf ehFilt * Assn.list (prepBuf + ehLen) ehMark *
    Assn.list (prepBuf + ehLen + T.m) vOld * Assn.list (prepBuf + ehLen + T.m + T.n) vNew
  wr_set gPrepBlk := Assn.block (prepBuf + ehFilt.length) (ehLen - ehFilt.length) *
    Assn.block (prepBuf + ehLen + T.m + vOld.length) (T.n - vOld.length) *
    Assn.block (prepBuf + ehLen + T.m + 2 * T.n) (T.n + cylExtRawCap T.m Ω_T.length A_pad.rim.length)
  wr_set gTail := Assn.block (p0Buf + p0BufSpace vOld.length mExt) (p0BufSpace T.n capE - p0BufSpace vOld.length mExt) *
    Assn.block planScr (cylPlanarAScrSpace T.n capE + 2 * capE)
  have hs1_eq : cylExtStage1OutAssn s1Scr T Ω_T A_pad mExt P_0 dOut evOut dIn evIn =
      gSlots * Assn.block (s1Scr + 6) 2 * gPrepRo * gPrepBlk * posRotBufAssn p0Buf vOld.length mExt P_0 * gTail := by
    unfold cylExtStage1OutAssn
    dsimp only [gSlots, gPrepRo, gPrepBlk, gTail, ehLen, ehFilt, ehMark, vMark, vOld, vNew, capE, prepBuf, p0Buf, planScr]
    have h1 : ∀ s b6 a1 a2 a3 a4 a5 a6 a7 p0 b1 b2 : Assn,
        s * b6 * a1 * a2 * a3 * a4 * a5 * a6 * a7 * p0 * b1 * b2 =
        s * b6 * (a1 * a3 * a4 * a6) * (a2 * a5 * a7) * p0 * (b1 * b2) := by
      intro s b6 a1 a2 a3 a4 a5 a6 a7 p0 b1 b2
      have hA : (s * b6) * a1 * a2 * a3 * a4 * a5 * a6 * a7 =
          (s * b6) * (a1 * a3 * a4 * a6) * (a2 * a5 * a7) := by ac_rfl
      rw [hA, mul_assoc]
    exact h1 _ _ _ _ _ _ _ _ _ _ _ _
  have hkeep_eq : cylS2KeepAssn s1Scr omPtr T Ω_T A_pad mExt P_0 =
      ⌜P_0.n = vOld.length ∧ P_0.m ≤ mExt⌝ * Assn.list omPtr Ω_T * Assn.block (s1Scr + 6) 2 *
      gPrepBlk * gP0Rest * gTail := by
    unfold cylS2KeepAssn
    dsimp only [gPrepBlk, gP0Rest, gTail, ehLen, ehFilt, vMark, vOld, capE, prepBuf, p0Buf, planScr]
    simp only [mul_assoc]
  have hrhs_eq :
      cylS2KeepAssn s1Scr omPtr T Ω_T A_pad mExt P_0 *
      (s1Scr ↦ ehFilt.length) * (s1Scr + 1 ↦ vOld.length) * (s1Scr + 2 ↦ mExt) *
      (s1Scr + 3 ↦ P_0.m) * (s1Scr + 4 ↦ 2 * dOut + evOut.toNat) * (s1Scr + 5 ↦ 2 * dIn + evIn.toNat) *
      Assn.list tPtr T.encode * Assn.list aPtr A_pad.encode * Assn.list prepBuf ehFilt *
      Assn.list (prepBuf + ehLen) ehMark * Assn.list (prepBuf + ehLen + T.m) vOld *
      Assn.list (prepBuf + ehLen + T.m + T.n) vNew *
      Assn.list (p0Buf + 2 * mExt) (posRotOffsets P_0) *
      Assn.list (p0Buf + 2 * mExt + vOld.length + 1) P_0.rot.flatten *
      Assn.list (p0Buf + 4 * mExt + vOld.length + 1) (posRotNextList P_0) *
      Assn.list (p0Buf + 8 * mExt + vOld.length + 1) (posRotOrigList P_0) =
      cylS2KeepAssn s1Scr omPtr T Ω_T A_pad mExt P_0 * gSlots *
      Assn.list tPtr T.encode * Assn.list aPtr A_pad.encode * gPrepRo * gP0Ro := by
    dsimp only [gSlots, gPrepRo, gP0Ro]; simp only [mul_assoc]
  rw [hs1_eq, hp0_sp, hrhs_eq, hkeep_eq]
  unfold cylExtInputAssn
  have hfin : ∀ t om a s b6 pr pb pp p0r p0o tl : Assn,
      (t * om * a) * (s * b6 * pr * pb * (pp * p0r * p0o) * tl) =
      (pp * om * b6 * pb * p0r * tl) * s * t * a * pr * p0o := by
    intro t om a s b6 pr pb pp p0r p0o tl
    have hA : (t * om * a) * (s * b6 * pr * pb) = (om * b6 * pb) * (s * t * a * pr) := by ac_rfl
    have hB : (pp * p0r * p0o) * tl = (pp * p0r * tl) * p0o := by ac_rfl
    rw [show (t * om * a) * (s * b6 * pr * pb * (pp * p0r * p0o) * tl) =
        ((t * om * a) * (s * b6 * pr * pb)) * ((pp * p0r * p0o) * tl) by simp only [mul_assoc],
      hA, hB]
    ac_rfl
  exact hfin _ _ _ _ _ _ _ _ _ _ _

private lemma cylS2_split_scr (s2Scr tN tM capE : ℕ) :
    let oePtr := s2Scr + 18
    let rp2 := oePtr + tM
    let dsPtr := rp2 + 6 * capE + 3 * tM
    let lsPtr := dsPtr + 2 * capE + tM + tN
    let parEntPtr := lsPtr + tM
    let recsScr := parEntPtr + 2 * capE
    let expScr := recsScr + cylExtRecs2ScrSpace tN capE tM
    Assn.free s2Scr (cylExtStage2Space tN tM capE) =
      Assn.free s2Scr 7 * Assn.free (s2Scr + 7) 7 *
      (s2Scr + 14 ↦ 0) * (s2Scr + 15 ↦ 0) * (s2Scr + 16 ↦ 0) * (s2Scr + 17 ↦ 0) *
      Assn.free oePtr tM * Assn.free rp2 (6 * capE + 3 * tM) *
      Assn.free dsPtr (2 * capE + tM + tN) * Assn.free lsPtr tM *
      Assn.free parEntPtr (2 * capE) * Assn.free recsScr (cylExtRecs2ScrSpace tN capE tM) *
      Assn.free expScr (diskExpandSpace tN capE (2 * capE + tM + tN) tM) := by
  dsimp only
  have h1 : cylExtStage2Space tN tM capE =
      7 + (7 + (4 + (tM + ((6 * capE + 3 * tM) + ((2 * capE + tM + tN) +
        (tM + (2 * capE + (cylExtRecs2ScrSpace tN capE tM +
          diskExpandSpace tN capE (2 * capE + tM + tN) tM)))))))) := by
    unfold cylExtStage2Space; wr_omega
  have h4 : Assn.free (s2Scr + 14) 4 =
      (s2Scr + 14 ↦ 0) * (s2Scr + 15 ↦ 0) * (s2Scr + 16 ↦ 0) * (s2Scr + 17 ↦ 0) := by
    simp [Assn.free, Assn.list, Nat.add_assoc]; ac_rfl
  rw [h1,
    free_split_s2 s2Scr 7,
    free_split_s2 (s2Scr + 7) 7,
    show s2Scr + 7 + 7 = s2Scr + 14 by wr_omega,
    free_split_s2 (s2Scr + 14) 4, h4,
    show s2Scr + 14 + 4 = s2Scr + 18 by wr_omega,
    free_split_s2 (s2Scr + 18) tM,
    free_split_s2 (s2Scr + 18 + tM) (6 * capE + 3 * tM),
    free_split_s2 (s2Scr + 18 + tM + (6 * capE + 3 * tM)) (2 * capE + tM + tN),
    free_split_s2 (s2Scr + 18 + tM + (6 * capE + 3 * tM) + (2 * capE + tM + tN)) tM,
    free_split_s2 (s2Scr + 18 + tM + (6 * capE + 3 * tM) + (2 * capE + tM + tN) + tM) (2 * capE),
    free_split_s2 (s2Scr + 18 + tM + (6 * capE + 3 * tM) + (2 * capE + tM + tN) + tM + 2 * capE)
      (cylExtRecs2ScrSpace tN capE tM)]
  have ha2 : s2Scr + 18 + tM + (6 * capE + 3 * tM) = s2Scr + 18 + tM + 6 * capE + 3 * tM := by wr_omega
  have ha3 : s2Scr + 18 + tM + 6 * capE + 3 * tM + (2 * capE + tM + tN) =
      s2Scr + 18 + tM + 6 * capE + 3 * tM + 2 * capE + tM + tN := by wr_omega
  rw [ha2, ha3]
  simp only [mul_assoc]

private lemma cylS2_collapse_scr {s1Scr s2Scr tN tM capE omLen cLen ehLen mExt fIn : ℕ}
    {T : Graph} {ehMark vOld vNew : List ℕ} {P_0 : PosRot}
    (hPn_le : P_0.n ≤ tN) (hPm_le : P_0.m ≤ capE) (hPn_ov : P_0.n = vOld.length)
    (h2_le : (cylRecs2Sorted P_0.n P_0 (cylExtNonLoopGraph T ehMark vNew P_0.n)).length ≤ 2 * P_0.m + T.m)
    (hT_m : T.m = tM)
    (hc2_le : (cylScanDarts (cylRecs2Sorted P_0.n P_0 (cylExtNonLoopGraph T ehMark vNew P_0.n)) 0).length ≤
      (cylRecs2Sorted P_0.n P_0 (cylExtNonLoopGraph T ehMark vNew P_0.n)).length)
    (hls_le : ((cylScanLoops T ehMark vNew T.m).map fun p => bufDart P_0 p.2).length ≤ T.m)
    (horigE_le : (cylExtNonLoopIds T ehMark T.m).length ≤ T.m)
    (hU : Uniform 3 (cylRecs2Sorted P_0.n P_0 (cylExtNonLoopGraph T ehMark vNew P_0.n))) :
    let oePtr := s2Scr + 18
    let rp2 := oePtr + tM
    let dsPtr := rp2 + 6 * capE + 3 * tM
    let lsPtr := dsPtr + 2 * capE + tM + tN
    let parEntPtr := lsPtr + tM
    let recsScr := parEntPtr + 2 * capE
    let expScr := recsScr + cylExtRecs2ScrSpace tN capE tM
    let C_ext := cylExtNonLoopGraph T ehMark vNew P_0.n
    let recs2S := cylRecs2Sorted P_0.n P_0 C_ext
    let origE := cylExtNonLoopIds T ehMark T.m
    let c2 := cylScanDarts recs2S 0
    let ds := c2 ++ (List.range P_0.n).map (bufDart P_0)
    let ls := (cylScanLoops T ehMark vNew T.m).map fun p => bufDart P_0 p.2
    Assn.list s2Scr (cylS2Ptrs1 s1Scr tN tM omLen cLen ehLen P_0.n mExt) *
    Assn.list (s2Scr + 7) (cylS2Ptrs2 s2Scr tN tM capE) *
    (s2Scr + 14 ↦ recs2S.length) * (s2Scr + 15 ↦ c2.length) * (s2Scr + 16 ↦ ls.length) * (s2Scr + 17 ↦ fIn) *
    Assn.list oePtr origE * Assn.block (oePtr + origE.length) (tM - origE.length) *
    Assn.list rp2 recs2S.flatten * Assn.block (rp2 + 3 * recs2S.length) (6 * capE + 3 * tM - 3 * recs2S.length) *
    Assn.list dsPtr ds * Assn.block (dsPtr + ds.length) (2 * capE + tM + tN - ds.length) *
    Assn.list lsPtr ls * Assn.block (lsPtr + ls.length) (tM - ls.length) *
    Assn.list parEntPtr ((List.range (2 * P_0.m)).map (PosRot.parEnter P_0.m ds)) *
    Assn.block (parEntPtr + 2 * P_0.m) (2 * capE - 2 * P_0.m) *
    Assn.block recsScr (cylExtRecs2ScrSpace tN capE tM) *
    Assn.block expScr (diskExpandSpace P_0.n P_0.m ds.length ls.length) *
    Assn.free (expScr + diskExpandSpace P_0.n P_0.m ds.length ls.length)
      (diskExpandSpace tN capE (2 * capE + tM + tN) tM - diskExpandSpace P_0.n P_0.m ds.length ls.length) ≤
    Assn.block s2Scr (cylExtStage2Space tN tM capE) := by
  dsimp only
  subst hT_m
  wr_set C_ext := cylExtNonLoopGraph T ehMark vNew P_0.n
  wr_set recs2S := cylRecs2Sorted P_0.n P_0 C_ext
  wr_set origE := cylExtNonLoopIds T ehMark T.m
  wr_set c2 := cylScanDarts recs2S 0
  wr_set ds := c2 ++ (List.range P_0.n).map (bufDart P_0)
  wr_set ls := (cylScanLoops T ehMark vNew T.m).map fun p => bufDart P_0 p.2
  have hfl : recs2S.flatten.length = 3 * recs2S.length := by have := hU.length_flatten; wr_omega
  have hds_len : ds.length = c2.length + P_0.n := by simp [ds]
  have hexp_le : diskExpandSpace P_0.n P_0.m ds.length ls.length ≤
      diskExpandSpace tN capE (2 * capE + T.m + tN) T.m := by
    unfold diskExpandSpace; wr_omega
  have b0 : Assn.list s2Scr (cylS2Ptrs1 s1Scr tN T.m omLen cLen ehLen P_0.n mExt) *
      Assn.list (s2Scr + 7) (cylS2Ptrs2 s2Scr tN T.m capE) *
      (s2Scr + 14 ↦ recs2S.length) * (s2Scr + 15 ↦ c2.length) * (s2Scr + 16 ↦ ls.length) * (s2Scr + 17 ↦ fIn) ≤
      Assn.block s2Scr 18 := by
    calc _ ≤ Assn.block s2Scr 7 * Assn.block (s2Scr + 7) 7 *
          Assn.block (s2Scr + 14) 1 * Assn.block (s2Scr + 15) 1 * Assn.block (s2Scr + 16) 1 * Assn.block (s2Scr + 17) 1 :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le (Assn.list_le_block rfl) (Assn.list_le_block rfl))
          ptsto_le_block_s2) ptsto_le_block_s2) ptsto_le_block_s2) ptsto_le_block_s2
      _ = Assn.block s2Scr 18 := by
        rw [block_merge_s2 rfl, block_merge_s2 (by wr_omega), block_merge_s2 (by wr_omega),
          block_merge_s2 (by wr_omega), block_merge_s2 (by wr_omega)]
  have b1 : Assn.list (s2Scr + 18) origE * Assn.block (s2Scr + 18 + origE.length) (T.m - origE.length) ≤
      Assn.block (s2Scr + 18) T.m := by
    calc _ ≤ Assn.block (s2Scr + 18) origE.length * Assn.block (s2Scr + 18 + origE.length) (T.m - origE.length) :=
        Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl
      _ = _ := by rw [block_merge_s2 rfl, Nat.add_sub_of_le horigE_le]
  have b2 : Assn.list (s2Scr + 18 + T.m) recs2S.flatten *
      Assn.block (s2Scr + 18 + T.m + 3 * recs2S.length) (6 * capE + 3 * T.m - 3 * recs2S.length) ≤
      Assn.block (s2Scr + 18 + T.m) (6 * capE + 3 * T.m) := by
    calc _ ≤ Assn.block (s2Scr + 18 + T.m) (3 * recs2S.length) *
          Assn.block (s2Scr + 18 + T.m + 3 * recs2S.length) (6 * capE + 3 * T.m - 3 * recs2S.length) :=
        Assn.mul_le_mul_of_le (Assn.list_le_block hfl) le_rfl
      _ = _ := by rw [block_merge_s2 rfl]; congr 1; wr_omega
  have b3 : Assn.list (s2Scr + 18 + T.m + 6 * capE + 3 * T.m) ds *
      Assn.block (s2Scr + 18 + T.m + 6 * capE + 3 * T.m + ds.length) (2 * capE + T.m + tN - ds.length) ≤
      Assn.block (s2Scr + 18 + T.m + 6 * capE + 3 * T.m) (2 * capE + T.m + tN) := by
    calc _ ≤ Assn.block _ ds.length * Assn.block _ (2 * capE + T.m + tN - ds.length) :=
        Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl
      _ = _ := by rw [block_merge_s2 rfl]; congr 1; wr_omega
  have b4 : Assn.list (s2Scr + 18 + T.m + 6 * capE + 3 * T.m + 2 * capE + T.m + tN) ls *
      Assn.block (s2Scr + 18 + T.m + 6 * capE + 3 * T.m + 2 * capE + T.m + tN + ls.length) (T.m - ls.length) ≤
      Assn.block (s2Scr + 18 + T.m + 6 * capE + 3 * T.m + 2 * capE + T.m + tN) T.m := by
    calc _ ≤ Assn.block _ ls.length * Assn.block _ (T.m - ls.length) :=
        Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl
      _ = _ := by rw [block_merge_s2 rfl, Nat.add_sub_of_le hls_le]
  have b5 : Assn.list (s2Scr + 18 + T.m + 6 * capE + 3 * T.m + 2 * capE + T.m + tN + T.m)
        ((List.range (2 * P_0.m)).map (PosRot.parEnter P_0.m ds)) *
      Assn.block (s2Scr + 18 + T.m + 6 * capE + 3 * T.m + 2 * capE + T.m + tN + T.m + 2 * P_0.m) (2 * capE - 2 * P_0.m) ≤
      Assn.block (s2Scr + 18 + T.m + 6 * capE + 3 * T.m + 2 * capE + T.m + tN + T.m) (2 * capE) := by
    calc _ ≤ Assn.block _ (2 * P_0.m) * Assn.block _ (2 * capE - 2 * P_0.m) :=
        Assn.mul_le_mul_of_le (Assn.list_le_block (by simp)) le_rfl
      _ = _ := by rw [block_merge_s2 rfl]; congr 1; wr_omega
  wr_set expAddr := s2Scr + 18 + T.m + 6 * capE + 3 * T.m + 2 * capE + T.m + tN + T.m + 2 * capE +
      cylExtRecs2ScrSpace tN capE T.m
  have b6 : Assn.block expAddr (diskExpandSpace P_0.n P_0.m ds.length ls.length) *
      Assn.free (expAddr + diskExpandSpace P_0.n P_0.m ds.length ls.length)
        (diskExpandSpace tN capE (2 * capE + T.m + tN) T.m - diskExpandSpace P_0.n P_0.m ds.length ls.length) ≤
      Assn.block expAddr (diskExpandSpace tN capE (2 * capE + T.m + tN) T.m) := by
    calc _ ≤ Assn.block expAddr (diskExpandSpace P_0.n P_0.m ds.length ls.length) *
          Assn.block (expAddr + diskExpandSpace P_0.n P_0.m ds.length ls.length)
            (diskExpandSpace tN capE (2 * capE + T.m + tN) T.m - diskExpandSpace P_0.n P_0.m ds.length ls.length) :=
        Assn.mul_le_mul_of_le le_rfl (Assn.free_le_block _ _)
      _ = _ := by rw [block_merge_s2 rfl, Nat.add_sub_of_le hexp_le]
  have hgroup : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 : Assn,
      a0 * a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12 * a13 * a14 * a15 * a16 * a17 * a18 =
      (a0 * a1 * a2 * a3 * a4 * a5) * (a6 * a7) * (a8 * a9) * (a10 * a11) * (a12 * a13) * (a14 * a15) * a16 * (a17 * a18) := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18; simp only [mul_assoc]
  rw [hgroup]
  calc _ ≤ Assn.block s2Scr 18 * Assn.block (s2Scr + 18) T.m *
        Assn.block (s2Scr + 18 + T.m) (6 * capE + 3 * T.m) *
        Assn.block (s2Scr + 18 + T.m + 6 * capE + 3 * T.m) (2 * capE + T.m + tN) *
        Assn.block (s2Scr + 18 + T.m + 6 * capE + 3 * T.m + 2 * capE + T.m + tN) T.m *
        Assn.block (s2Scr + 18 + T.m + 6 * capE + 3 * T.m + 2 * capE + T.m + tN + T.m) (2 * capE) *
        Assn.block (s2Scr + 18 + T.m + 6 * capE + 3 * T.m + 2 * capE + T.m + tN + T.m + 2 * capE)
          (cylExtRecs2ScrSpace tN capE T.m) *
        Assn.block expAddr (diskExpandSpace tN capE (2 * capE + T.m + tN) T.m) :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le b0 b1) b2) b3) b4) b5) le_rfl) b6
    _ = Assn.block s2Scr (cylExtStage2Space tN T.m capE) := by
      rw [block_merge_s2 rfl, block_merge_s2 (by wr_omega), block_merge_s2 (by wr_omega),
        block_merge_s2 (by wr_omega), block_merge_s2 (by wr_omega), block_merge_s2 (by wr_omega),
        block_merge_s2 (by wr_omega)]
      congr 1

def cylExtStage2Spec (w : ℕ) : Spec (CylStage2CoreData × ℕ) where
  pre := fun (x, mExt) args =>
    ⨆ (tPtr : ℕ) (aPtr : ℕ) (omPtr : ℕ) (s1Scr : ℕ) (s2Scr : ℕ) (outPtr : ℕ),
    let A := unpadRimAnswer x.T.m x.pad x.A_pad
    let vOld := cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n
    let vNew := cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n
    let capE := x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length
    let outCap := cylExtOutCap x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length x.A_pad.insideVerts.length x.A_pad.insideEdges.length
    ⌜args = [tPtr, aPtr, omPtr, x.Ω_T.length, s1Scr, s2Scr, outPtr] ∧
      (Society.mk x.T x.Ω_T).IsValid ∧ 4 ≤ x.Ω_T.length ∧
      x.A_pad.IsValid (padLoops x.T x.Ω_T x.pad) x.Ω_T x.d ∧
      x.P_0.m ≤ mExt ∧ mExt ≤ capE ∧
      CylP0Props x.T x.Ω_T x.d A vOld.length (fun i => vOld.getD i 0) (fun u => vNew.getD u 0) x.P_0 ∧
      (∃ hd_out : x.dOut < 2 * x.P_0.m, ∃ hd_in : x.dIn < 2 * x.P_0.m,
        let f_out : Fin x.P_0.toMap.F :=
          if x.evOut then ⟨2 * x.dOut, by dsimp [PosRot.toMap]; wr_omega⟩
          else ⟨2 * x.dOut + 1, by dsimp [PosRot.toMap]; wr_omega⟩
        let f_in : Fin x.P_0.toMap.F :=
          if x.evIn then ⟨2 * x.dIn, by dsimp [PosRot.toMap]; wr_omega⟩
          else ⟨2 * x.dIn + 1, by dsimp [PosRot.toMap]; wr_omega⟩
        x.P_0.toMap.faceLength f_out = x.Ω_T.length ∧
        (∀ i : Fin x.Ω_T.length, vOld.getD (x.P_0.origin ((x.P_0.toMap.faceStep^[i.1] f_out).1 / 2)) 0 = x.Ω_T[i]) ∧
        x.P_0.toMap.faceLength f_in = A.rim.length ∧
        (∀ i : Fin A.rim.length, vOld.getD (x.P_0.origin ((x.P_0.toMap.faceStep^[i.1] f_in).1 / 2)) 0 = A.rim[i]) ∧
        ¬ x.P_0.toMap.SameFace f_out f_in) ∧
      tPtr + x.T.encode.length < 2 ^ w ∧ aPtr + x.A_pad.encode.length < 2 ^ w ∧
      omPtr + x.Ω_T.length < 2 ^ w ∧
      s1Scr + cylExtStage1Space x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length x.A_pad.insideEdges.length < 2 ^ w ∧
      s2Scr + cylExtStage2Space x.T.n x.T.m capE + 4 < 2 ^ w ∧
      outPtr + outCap + 2 < 2 ^ w ∧
      16 * capE + 16 * x.T.m + 8 * x.T.n + 16 < 2 ^ w ∧ 9 < 2 ^ w⌝ *
    cylExtInputAssn tPtr omPtr aPtr x.T x.Ω_T x.A_pad *
    cylExtStage1OutAssn s1Scr x.T x.Ω_T x.A_pad mExt x.P_0 x.dOut x.evOut x.dIn x.evIn *
    Assn.free s2Scr (cylExtStage2Space x.T.n x.T.m capE) * Assn.free outPtr outCap
  post := fun (x, mExt) args v =>
    ⨆ (tPtr : ℕ) (aPtr : ℕ) (omPtr : ℕ) (s1Scr : ℕ) (s2Scr : ℕ) (outPtr : ℕ) (R : Rendition),
    let capE := x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length
    let outCap := cylExtOutCap x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length x.A_pad.insideVerts.length x.A_pad.insideEdges.length
    ⌜args = [tPtr, aPtr, omPtr, x.Ω_T.length, s1Scr, s2Scr, outPtr] ∧
      v = outPtr + R.encode.length ∧ R.encode.length ≤ outCap ∧
      R.IsRendition ⟨x.T, x.Ω_T⟩ ∧ R.IsCylindrical ∧ R.DepthAtMost ⟨x.T, x.Ω_T⟩ x.d⌝ *
    cylExtInputAssn tPtr omPtr aPtr x.T x.Ω_T x.A_pad *
    cylExtStage1OutAssn s1Scr x.T x.Ω_T x.A_pad mExt x.P_0 x.dOut x.evOut x.dIn x.evIn *
    Assn.block s2Scr (cylExtStage2Space x.T.n x.T.m capE) *
    Assn.list outPtr R.encode * Assn.block (outPtr + R.encode.length) (outCap - R.encode.length)

section
attribute [local irreducible] cylS2KeepAssn cylExtInputAssn cylExtStage1OutAssn
  cylS2ARoAssn cylRecs2RoAssn cylExpRoA cylExpRoB cylDigLoopRoAssn

/-- Opaque bundle holding unused Stage-2A outputs during `RunB` and `RunC` to keep `sep_frame` tiny. -/
private def cylS2MidBlkAssn (s2Scr tN tM capE : ℕ) (T : Graph) (ehMark vNew : List ℕ) (P_0 : PosRot) : Assn :=
  let oePtr := s2Scr + 18
  let rp2 := oePtr + tM
  let dsPtr := rp2 + 6 * capE + 3 * tM
  let lsPtr := dsPtr + 2 * capE + tM + tN
  let parEntPtr := lsPtr + tM
  let recsScr := parEntPtr + 2 * capE
  let expScr := recsScr + cylExtRecs2ScrSpace tN capE tM
  let C_ext := cylExtNonLoopGraph T ehMark vNew P_0.n
  let recs2S := cylRecs2Sorted P_0.n P_0 C_ext
  let origE := cylExtNonLoopIds T ehMark T.m
  let c2 := cylScanDarts recs2S 0
  let ds := c2 ++ (List.range P_0.n).map (bufDart P_0)
  let ls := (cylScanLoops T ehMark vNew T.m).map fun p => bufDart P_0 p.2
  Assn.block (oePtr + origE.length) (tM - origE.length) *
  Assn.block (rp2 + 3 * recs2S.length) (6 * capE + 3 * tM - 3 * recs2S.length) *
  Assn.block (dsPtr + ds.length) (2 * capE + tM + tN - ds.length) *
  Assn.block (lsPtr + ls.length) (tM - ls.length) *
  Assn.block (parEntPtr + 2 * P_0.m) (2 * capE - 2 * P_0.m) *
  Assn.block recsScr (cylExtRecs2ScrSpace tN capE tM) *
  Assn.free (expScr + diskExpandSpace P_0.n P_0.m ds.length ls.length)
    (diskExpandSpace tN capE (2 * capE + tM + tN) tM - diskExpandSpace P_0.n P_0.m ds.length ls.length)

attribute [local irreducible] cylS2MidBlkAssn

private lemma cylS2_pack_runA (tPtr ehPtr vnPtr p0Off p0Rot p0Orig : ℕ)
    (T : Graph) (ehMark vNew : List ℕ) (P_0 : PosRot) :
    Assn.list tPtr T.encode * Assn.list ehPtr ehMark * Assn.list vnPtr vNew *
    Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten *
    Assn.list p0Orig (posRotOrigList P_0) =
    cylS2ARoAssn tPtr ehPtr vnPtr p0Off p0Rot p0Orig T ehMark vNew P_0 := by
  unfold cylS2ARoAssn cylRecs2RoAssn; ac_rfl

private lemma cylS2_pack_expA (p0Off p0Rot dsPtr lsPtr : ℕ) (P_0 : PosRot) (ds ls : List ℕ) :
    Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten *
    Assn.list dsPtr ds * Assn.list lsPtr ls =
    cylExpRoA p0Off p0Rot dsPtr lsPtr P_0 ds ls := by
  unfold cylExpRoA; rfl

private lemma cylS2_pack_expB (p0Next ovPtr parEntPtr : ℕ) (P_0 : PosRot) (vOld ds : List ℕ) :
    Assn.list p0Next (posRotNextList P_0) * Assn.list ovPtr vOld *
    Assn.list parEntPtr ((List.range (2 * P_0.m)).map (PosRot.parEnter P_0.m ds)) =
    cylExpRoB p0Next ovPtr parEntPtr P_0 vOld ds := by
  unfold cylExpRoB; rfl

private lemma cylS2_pack_dig (rp2 ovPtr oePtr tPtr ehPtr : ℕ)
    (recs2 : List (List ℕ)) (vOld origE : List ℕ) (T : Graph) (ehMark : List ℕ) :
    Assn.list rp2 recs2.flatten * Assn.list ovPtr vOld * Assn.list oePtr origE *
    Assn.list tPtr T.encode * Assn.list ehPtr ehMark =
    cylDigLoopRoAssn rp2 ovPtr oePtr tPtr ehPtr recs2 vOld origE T ehMark := by
  unfold cylDigLoopRoAssn; rfl

private lemma cylS2_pack_midBlk (s2Scr tN tM capE : ℕ) (T : Graph) (ehMark vNew : List ℕ) (P_0 : PosRot) :
    let oePtr := s2Scr + 18
    let rp2 := oePtr + tM
    let dsPtr := rp2 + 6 * capE + 3 * tM
    let lsPtr := dsPtr + 2 * capE + tM + tN
    let parEntPtr := lsPtr + tM
    let recsScr := parEntPtr + 2 * capE
    let expScr := recsScr + cylExtRecs2ScrSpace tN capE tM
    let C_ext := cylExtNonLoopGraph T ehMark vNew P_0.n
    let recs2S := cylRecs2Sorted P_0.n P_0 C_ext
    let origE := cylExtNonLoopIds T ehMark T.m
    let c2 := cylScanDarts recs2S 0
    let ds := c2 ++ (List.range P_0.n).map (bufDart P_0)
    let ls := (cylScanLoops T ehMark vNew T.m).map fun p => bufDart P_0 p.2
    Assn.block (oePtr + origE.length) (tM - origE.length) *
    Assn.block (rp2 + 3 * recs2S.length) (6 * capE + 3 * tM - 3 * recs2S.length) *
    Assn.block (dsPtr + ds.length) (2 * capE + tM + tN - ds.length) *
    Assn.block (lsPtr + ls.length) (tM - ls.length) *
    Assn.block (parEntPtr + 2 * P_0.m) (2 * capE - 2 * P_0.m) *
    Assn.block recsScr (cylExtRecs2ScrSpace tN capE tM) *
    Assn.free (expScr + diskExpandSpace P_0.n P_0.m ds.length ls.length)
      (diskExpandSpace tN capE (2 * capE + tM + tN) tM - diskExpandSpace P_0.n P_0.m ds.length ls.length) =
    cylS2MidBlkAssn s2Scr tN tM capE T ehMark vNew P_0 := by
  unfold cylS2MidBlkAssn; rfl

private lemma cylS2_collapse_from_mid {s1Scr s2Scr tN tM capE omLen cLen ehLen mExt fIn : ℕ}
    {T : Graph} {ehMark vOld vNew : List ℕ} {P_0 : PosRot}
    (hPn_le : P_0.n ≤ tN) (hPm_le : P_0.m ≤ capE) (hPn_ov : P_0.n = vOld.length)
    (h2_le : (cylRecs2Sorted P_0.n P_0 (cylExtNonLoopGraph T ehMark vNew P_0.n)).length ≤ 2 * P_0.m + T.m)
    (hT_m : T.m = tM)
    (hc2_le : (cylScanDarts (cylRecs2Sorted P_0.n P_0 (cylExtNonLoopGraph T ehMark vNew P_0.n)) 0).length ≤
      (cylRecs2Sorted P_0.n P_0 (cylExtNonLoopGraph T ehMark vNew P_0.n)).length)
    (hls_le : ((cylScanLoops T ehMark vNew T.m).map fun p => bufDart P_0 p.2).length ≤ T.m)
    (horigE_le : (cylExtNonLoopIds T ehMark T.m).length ≤ T.m)
    (hU : Uniform 3 (cylRecs2Sorted P_0.n P_0 (cylExtNonLoopGraph T ehMark vNew P_0.n))) :
    let oePtr := s2Scr + 18
    let rp2 := oePtr + tM
    let dsPtr := rp2 + 6 * capE + 3 * tM
    let lsPtr := dsPtr + 2 * capE + tM + tN
    let parEntPtr := lsPtr + tM
    let recsScr := parEntPtr + 2 * capE
    let expScr := recsScr + cylExtRecs2ScrSpace tN capE tM
    let C_ext := cylExtNonLoopGraph T ehMark vNew P_0.n
    let recs2S := cylRecs2Sorted P_0.n P_0 C_ext
    let origE := cylExtNonLoopIds T ehMark T.m
    let c2 := cylScanDarts recs2S 0
    let ds := c2 ++ (List.range P_0.n).map (bufDart P_0)
    let ls := (cylScanLoops T ehMark vNew T.m).map fun p => bufDart P_0 p.2
    Assn.list s2Scr (cylS2Ptrs1 s1Scr tN tM omLen cLen ehLen P_0.n mExt) *
    Assn.list (s2Scr + 7) (cylS2Ptrs2 s2Scr tN tM capE) *
    (s2Scr + 14 ↦ recs2S.length) * (s2Scr + 15 ↦ c2.length) * (s2Scr + 16 ↦ ls.length) * (s2Scr + 17 ↦ fIn) *
    Assn.list oePtr origE * Assn.list rp2 recs2S.flatten *
    Assn.list dsPtr ds * Assn.list lsPtr ls *
    Assn.list parEntPtr ((List.range (2 * P_0.m)).map (PosRot.parEnter P_0.m ds)) *
    Assn.block expScr (diskExpandSpace P_0.n P_0.m ds.length ls.length) *
    cylS2MidBlkAssn s2Scr tN tM capE T ehMark vNew P_0 ≤
    Assn.block s2Scr (cylExtStage2Space tN tM capE) := by
  dsimp only
  unfold cylS2MidBlkAssn
  dsimp only
  have hperm : ∀ h0 h1 h2 h3 h4 h5 l1 l2 l3 l4 l5 be b1 b2 b3 b4 b5 br bf : Assn,
      h0 * h1 * h2 * h3 * h4 * h5 * l1 * l2 * l3 * l4 * l5 * be * (b1 * b2 * b3 * b4 * b5 * br * bf) =
      h0 * h1 * h2 * h3 * h4 * h5 * l1 * b1 * l2 * b2 * l3 * b3 * l4 * b4 * l5 * b5 * br * be * bf := by
    intro h0 h1 h2 h3 h4 h5 l1 l2 l3 l4 l5 be b1 b2 b3 b4 b5 br bf
    have hH : h0 * h1 * h2 * h3 * h4 * h5 * l1 * l2 * l3 * l4 * l5 * be =
        (h0 * h1 * h2 * h3 * h4 * h5) * (l1 * l2 * l3 * l4 * l5) * be := by simp only [mul_assoc]
    have hM : (l1 * l2 * l3 * l4 * l5) * (b1 * b2 * b3 * b4 * b5) =
        l1 * b1 * l2 * b2 * l3 * b3 * l4 * b4 * l5 * b5 := by
      have hA : (l1 * l2) * (b1 * b2) = l1 * b1 * l2 * b2 := by ac_rfl
      have hB : (l3 * l4 * l5) * (b3 * b4 * b5) = l3 * b3 * l4 * b4 * l5 * b5 := by ac_rfl
      rw [show l1 * l2 * l3 * l4 * l5 = (l1 * l2) * (l3 * l4 * l5) by simp only [mul_assoc],
        show b1 * b2 * b3 * b4 * b5 = (b1 * b2) * (b3 * b4 * b5) by simp only [mul_assoc],
        show ((l1 * l2) * (l3 * l4 * l5)) * ((b1 * b2) * (b3 * b4 * b5)) =
          ((l1 * l2) * (b1 * b2)) * ((l3 * l4 * l5) * (b3 * b4 * b5)) by ac_rfl,
        hA, hB]
      simp only [mul_assoc]
    rw [hH, show (b1 * b2 * b3 * b4 * b5 * br * bf) = (b1 * b2 * b3 * b4 * b5) * (br * bf) by simp only [mul_assoc],
      show ((h0 * h1 * h2 * h3 * h4 * h5) * (l1 * l2 * l3 * l4 * l5) * be) * ((b1 * b2 * b3 * b4 * b5) * (br * bf)) =
        (h0 * h1 * h2 * h3 * h4 * h5) * ((l1 * l2 * l3 * l4 * l5) * (b1 * b2 * b3 * b4 * b5)) * (br * be * bf) by ac_rfl,
      hM]
    simp only [mul_assoc]
  rw [hperm]
  exact cylS2_collapse_scr hPn_le hPm_le hPn_ov h2_le hT_m hc2_le hls_le horigE_le hU

/-- Opaque frame held during `initAP` and `initBP`. -/
private def cylS2FrameInit (omPtr s1Scr s2Scr outPtr : ℕ) (x : CylStage2CoreData) (mExt : ℕ) : Assn :=
  let ehLen := x.A_pad.insideEdges.length
  let ehFilt := x.A_pad.insideEdges.filter (· < x.T.m)
  let ehMark := markLtPrefix x.T.m x.A_pad.insideEdges ehLen
  let vOld := cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n
  let vNew := cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n
  let capE := x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length
  let outCap := cylExtOutCap x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length x.A_pad.insideVerts.length ehLen
  let prepBuf := s1Scr + 8
  let p0Buf := prepBuf + cylExtPrepSpace x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length ehLen
  let oePtr := s2Scr + 18
  let rp2 := oePtr + x.T.m
  let dsPtr := rp2 + 6 * capE + 3 * x.T.m
  let lsPtr := dsPtr + 2 * capE + x.T.m + x.T.n
  let parEntPtr := lsPtr + x.T.m
  let recsScr := parEntPtr + 2 * capE
  let expScr := recsScr + cylExtRecs2ScrSpace x.T.n capE x.T.m
  cylS2KeepAssn s1Scr omPtr x.T x.Ω_T x.A_pad mExt x.P_0 *
  (s1Scr ↦ ehFilt.length) * (s1Scr + 3 ↦ x.P_0.m) *
  (s1Scr + 4 ↦ 2 * x.dOut + x.evOut.toNat) * (s1Scr + 5 ↦ 2 * x.dIn + x.evIn.toNat) *
  Assn.list prepBuf ehFilt * Assn.list (prepBuf + ehLen) ehMark *
  Assn.list (prepBuf + ehLen + x.T.m) vOld * Assn.list (prepBuf + ehLen + x.T.m + x.T.n) vNew *
  Assn.list (p0Buf + 2 * mExt) (posRotOffsets x.P_0) *
  Assn.list (p0Buf + 2 * mExt + vOld.length + 1) x.P_0.rot.flatten *
  Assn.list (p0Buf + 4 * mExt + vOld.length + 1) (posRotNextList x.P_0) *
  Assn.list (p0Buf + 8 * mExt + vOld.length + 1) (posRotOrigList x.P_0) *
  (s2Scr + 14 ↦ 0) * (s2Scr + 15 ↦ 0) * (s2Scr + 16 ↦ 0) * (s2Scr + 17 ↦ 0) *
  Assn.free oePtr x.T.m * Assn.free rp2 (6 * capE + 3 * x.T.m) *
  Assn.free dsPtr (2 * capE + x.T.m + x.T.n) * Assn.free lsPtr x.T.m *
  Assn.free parEntPtr (2 * capE) * Assn.free recsScr (cylExtRecs2ScrSpace x.T.n capE x.T.m) *
  Assn.free expScr (diskExpandSpace x.T.n capE (2 * capE + x.T.m + x.T.n) x.T.m) *
  Assn.free outPtr outCap

/-- Opaque frame held during `runAP`. -/
private def cylS2FrameA (aPtr omPtr s1Scr s2Scr outPtr : ℕ) (x : CylStage2CoreData) (mExt : ℕ) : Assn :=
  let ehLen := x.A_pad.insideEdges.length
  let ehFilt := x.A_pad.insideEdges.filter (· < x.T.m)
  let vOld := cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n
  let capE := x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length
  let outCap := cylExtOutCap x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length x.A_pad.insideVerts.length ehLen
  let prepBuf := s1Scr + 8
  let p0Buf := prepBuf + cylExtPrepSpace x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length ehLen
  let oePtr := s2Scr + 18
  let rp2 := oePtr + x.T.m
  let dsPtr := rp2 + 6 * capE + 3 * x.T.m
  let lsPtr := dsPtr + 2 * capE + x.T.m + x.T.n
  let parEntPtr := lsPtr + x.T.m
  let recsScr := parEntPtr + 2 * capE
  let expScr := recsScr + cylExtRecs2ScrSpace x.T.n capE x.T.m
  cylS2KeepAssn s1Scr omPtr x.T x.Ω_T x.A_pad mExt x.P_0 *
  (s1Scr ↦ ehFilt.length) * (s1Scr + 2 ↦ mExt) *
  (s1Scr + 4 ↦ 2 * x.dOut + x.evOut.toNat) * (s1Scr + 5 ↦ 2 * x.dIn + x.evIn.toNat) *
  Assn.list aPtr x.A_pad.encode * Assn.list prepBuf ehFilt *
  Assn.list (prepBuf + ehLen + x.T.m) vOld *
  Assn.list (p0Buf + 4 * mExt + vOld.length + 1) (posRotNextList x.P_0) *
  (s2Scr + 17 ↦ 0) *
  Assn.free expScr (diskExpandSpace x.T.n capE (2 * capE + x.T.m + x.T.n) x.T.m) *
  Assn.free outPtr outCap

/-- Opaque frame held during `runBP`. -/
private def cylS2FrameB (tPtr aPtr omPtr s1Scr s2Scr outPtr : ℕ) (x : CylStage2CoreData) (mExt : ℕ) : Assn :=
  let ehLen := x.A_pad.insideEdges.length
  let ehFilt := x.A_pad.insideEdges.filter (· < x.T.m)
  let ehMark := markLtPrefix x.T.m x.A_pad.insideEdges ehLen
  let vOld := cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n
  let vNew := cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n
  let capE := x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length
  let outCap := cylExtOutCap x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length x.A_pad.insideVerts.length ehLen
  let prepBuf := s1Scr + 8
  let p0Buf := prepBuf + cylExtPrepSpace x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length ehLen
  let oePtr := s2Scr + 18
  let rp2 := oePtr + x.T.m
  let C_ext := cylExtNonLoopGraph x.T ehMark vNew vOld.length
  let recs2S := cylRecs2Sorted vOld.length x.P_0 C_ext
  let origE := cylExtNonLoopIds x.T ehMark x.T.m
  let plan := cylPlan x.T ehMark vOld vNew vOld.length x.P_0
  let ds := diskParDarts x.P_0 vOld.length plan
  let P_fin := diskFinalRot x.P_0 vOld.length plan
  let nm := P_fin.toNodeMap (fun u => if u < vOld.length then some (vOld.getD u 0) else none)
  let innerFl := if x.evIn then 2 * PosRot.parEnter x.P_0.m ds x.dIn
                 else 2 * P_fin.prevDart (PosRot.parEnter x.P_0.m ds (x.P_0.nextDart x.dIn)) + 1
  let body := cylEmitCellsBody
    ⟨x.A_pad, ehFilt, innerFl, recs2S, vOld, origE, x.T, ehMark, x.P_0.m, x.P_0.m + ds.length⟩
  let R := cylOutputRendition vOld.length (fun i => vOld.getD i 0) x.P_0 plan x.evOut x.dOut x.evIn x.dIn
    (unpadRimAnswer x.T.m x.pad x.A_pad)
  cylS2KeepAssn s1Scr omPtr x.T x.Ω_T x.A_pad mExt x.P_0 *
  cylS2MidBlkAssn s2Scr x.T.n x.T.m capE x.T ehMark vNew x.P_0 *
  (s1Scr ↦ ehFilt.length) * (s1Scr + 2 ↦ mExt) * (s2Scr + 14 ↦ recs2S.length) *
  Assn.list tPtr x.T.encode * Assn.list aPtr x.A_pad.encode * Assn.list prepBuf ehFilt *
  Assn.list (prepBuf + ehLen) ehMark * Assn.list (prepBuf + ehLen + x.T.m + x.T.n) vNew *
  Assn.list (p0Buf + 8 * mExt + vOld.length + 1) (posRotOrigList x.P_0) *
  Assn.list oePtr origE * Assn.list rp2 recs2S.flatten *
  Assn.free (outPtr + nm.encode.length + 1) (2 + body.length) *
  Assn.free (outPtr + R.encode.length) (outCap - R.encode.length)

/-- Opaque frame held during `runCP`. -/
private def cylS2FrameC (omPtr s1Scr s2Scr outPtr : ℕ) (x : CylStage2CoreData) (mExt : ℕ) : Assn :=
  let ehLen := x.A_pad.insideEdges.length
  let ehMark := markLtPrefix x.T.m x.A_pad.insideEdges ehLen
  let vOld := cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n
  let vNew := cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n
  let capE := x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length
  let outCap := cylExtOutCap x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length x.A_pad.insideVerts.length ehLen
  let prepBuf := s1Scr + 8
  let p0Buf := prepBuf + cylExtPrepSpace x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length ehLen
  let p0Off := p0Buf + 2 * mExt
  let p0Rot := p0Off + x.P_0.n + 1
  let oePtr := s2Scr + 18
  let rp2 := oePtr + x.T.m
  let dsPtr := rp2 + 6 * capE + 3 * x.T.m
  let lsPtr := dsPtr + 2 * capE + x.T.m + x.T.n
  let parEntPtr := lsPtr + x.T.m
  let recsScr := parEntPtr + 2 * capE
  let expScr := recsScr + cylExtRecs2ScrSpace x.T.n capE x.T.m
  let plan := cylPlan x.T ehMark vOld vNew vOld.length x.P_0
  let ds := diskParDarts x.P_0 vOld.length plan
  let ls := diskLoopDarts x.P_0 plan
  let P_fin := diskFinalRot x.P_0 vOld.length plan
  let nm := P_fin.toNodeMap (fun u => if u < vOld.length then some (vOld.getD u 0) else none)
  let outerFl := if x.evOut then 2 * PosRot.parEnter x.P_0.m ds x.dOut
                 else 2 * P_fin.prevDart (PosRot.parEnter x.P_0.m ds (x.P_0.nextDart x.dOut)) + 1
  let R := cylOutputRendition vOld.length (fun i => vOld.getD i 0) x.P_0 plan x.evOut x.dOut x.evIn x.dIn
    (unpadRimAnswer x.T.m x.pad x.A_pad)
  cylS2KeepAssn s1Scr omPtr x.T x.Ω_T x.A_pad mExt x.P_0 *
  cylS2MidBlkAssn s2Scr x.T.n x.T.m capE x.T ehMark vNew x.P_0 *
  (s1Scr + 2 ↦ mExt) * (s1Scr + 4 ↦ 2 * x.dOut + x.evOut.toNat) * (s1Scr + 5 ↦ 2 * x.dIn + x.evIn.toNat) *
  Assn.list (prepBuf + ehLen + x.T.m + x.T.n) vNew *
  Assn.list (p0Buf + 4 * mExt + vOld.length + 1) (posRotNextList x.P_0) *
  Assn.list (p0Buf + 8 * mExt + vOld.length + 1) (posRotOrigList x.P_0) *
  cylExpRoA p0Off p0Rot dsPtr lsPtr x.P_0 ds ls *
  Assn.list parEntPtr ((List.range (2 * x.P_0.m)).map (PosRot.parEnter x.P_0.m ds)) *
  Assn.block expScr (diskExpandSpace x.P_0.n x.P_0.m ds.length ls.length) *
  Assn.list outPtr nm.encode * (outPtr + nm.encode.length ↦ outerFl) *
  Assn.free (outPtr + R.encode.length) (outCap - R.encode.length)

private lemma cylS2_enter_init (tPtr aPtr omPtr s1Scr s2Scr outPtr : ℕ) (x : CylStage2CoreData) (mExt : ℕ) :
    let ehLen := x.A_pad.insideEdges.length
    let vOld := cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n
    let capE := x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length
    let outCap := cylExtOutCap x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length x.A_pad.insideVerts.length ehLen
    cylExtInputAssn tPtr omPtr aPtr x.T x.Ω_T x.A_pad *
    cylExtStage1OutAssn s1Scr x.T x.Ω_T x.A_pad mExt x.P_0 x.dOut x.evOut x.dIn x.evIn *
    Assn.free s2Scr (cylExtStage2Space x.T.n x.T.m capE) * Assn.free outPtr outCap =
      cylS2FrameInit omPtr s1Scr s2Scr outPtr x mExt *
      Assn.list tPtr x.T.encode * Assn.list aPtr x.A_pad.encode *
      (s1Scr + 1 ↦ vOld.length) * (s1Scr + 2 ↦ mExt) *
      Assn.free s2Scr 7 * Assn.free (s2Scr + 7) 7 := by
  dsimp only
  have hu := cylS2_unpack_all tPtr omPtr aPtr s1Scr x.T x.Ω_T x.A_pad mExt x.P_0 x.dOut x.evOut x.dIn x.evIn
  have hs := cylS2_split_scr s2Scr x.T.n x.T.m (x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length)
  dsimp only at hu hs
  rw [hu, hs]; unfold cylS2FrameInit; dsimp only
  -- Group into two manageable chunks
  wr_set X1 := cylS2KeepAssn s1Scr omPtr x.T x.Ω_T x.A_pad mExt x.P_0 *
    (s1Scr ↦ (x.A_pad.insideEdges.filter (· < x.T.m)).length)
  wr_set X2 := (s1Scr + 3 ↦ x.P_0.m) *
    (s1Scr + 4 ↦ 2 * x.dOut + x.evOut.toNat) * (s1Scr + 5 ↦ 2 * x.dIn + x.evIn.toNat)
  wr_set X3 := Assn.list (s1Scr + 8) (x.A_pad.insideEdges.filter (· < x.T.m)) *
    Assn.list (s1Scr + 8 + x.A_pad.insideEdges.length) (markLtPrefix x.T.m x.A_pad.insideEdges x.A_pad.insideEdges.length) *
    Assn.list (s1Scr + 8 + x.A_pad.insideEdges.length + x.T.m) (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n) *
    Assn.list (s1Scr + 8 + x.A_pad.insideEdges.length + x.T.m + x.T.n) (cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n)
  wr_set X4 := Assn.list (s1Scr + 8 + cylExtPrepSpace x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length x.A_pad.insideEdges.length + 2 * mExt) (posRotOffsets x.P_0) *
    Assn.list (s1Scr + 8 + cylExtPrepSpace x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length x.A_pad.insideEdges.length + 2 * mExt + (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length + 1) x.P_0.rot.flatten *
    Assn.list (s1Scr + 8 + cylExtPrepSpace x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length x.A_pad.insideEdges.length + 4 * mExt + (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length + 1) (posRotNextList x.P_0) *
    Assn.list (s1Scr + 8 + cylExtPrepSpace x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length x.A_pad.insideEdges.length + 8 * mExt + (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length + 1) (posRotOrigList x.P_0)
  wr_set capE := x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length
  wr_set X5 := (s2Scr + 14 ↦ 0) * (s2Scr + 15 ↦ 0) * (s2Scr + 16 ↦ 0) * (s2Scr + 17 ↦ 0) *
    Assn.free (s2Scr + 18) x.T.m * Assn.free (s2Scr + 18 + x.T.m) (6 * capE + 3 * x.T.m) *
    Assn.free (s2Scr + 18 + x.T.m + 6 * capE + 3 * x.T.m) (2 * capE + x.T.m + x.T.n) *
    Assn.free (s2Scr + 18 + x.T.m + 6 * capE + 3 * x.T.m + 2 * capE + x.T.m + x.T.n) x.T.m *
    Assn.free (s2Scr + 18 + x.T.m + 6 * capE + 3 * x.T.m + 2 * capE + x.T.m + x.T.n + x.T.m) (2 * capE) *
    Assn.free (s2Scr + 18 + x.T.m + 6 * capE + 3 * x.T.m + 2 * capE + x.T.m + x.T.n + x.T.m + 2 * capE) (cylExtRecs2ScrSpace x.T.n capE x.T.m) *
    Assn.free (s2Scr + 18 + x.T.m + 6 * capE + 3 * x.T.m + 2 * capE + x.T.m + x.T.n + x.T.m + 2 * capE + cylExtRecs2ScrSpace x.T.n capE x.T.m) (diskExpandSpace x.T.n capE (2 * capE + x.T.m + x.T.n) x.T.m)
  have hL : ∀ p1 p2 aT aA f0 f1 fo : Assn,
      (X1 * p1 * p2 * X2 * aT * aA * X3 * X4) * (f0 * f1 * X5) * fo =
      (X1 * X2 * X3 * X4 * X5 * fo) * aT * aA * p1 * p2 * f0 * f1 := by
    intro p1 p2 aT aA f0 f1 fo; ac_rfl
  simpa only [X1, X2, X3, X4, X5, capE, mul_assoc] using hL _ _ _ _ _ _ _

private lemma cylS2_init_to_A {tPtr aPtr omPtr s1Scr s2Scr outPtr : ℕ} {x : CylStage2CoreData} {mExt : ℕ}
    (hP0n : x.P_0.n = (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length) :
    let ehLen := x.A_pad.insideEdges.length
    let ehMark := markLtPrefix x.T.m x.A_pad.insideEdges ehLen
    let vOld := cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n
    let vNew := cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n
    let capE := x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length
    let prepBuf := s1Scr + 8
    let ehPtr := prepBuf + ehLen
    let vnPtr := ehPtr + x.T.m + x.T.n
    let p0Buf := prepBuf + cylExtPrepSpace x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length ehLen
    let p0Off := p0Buf + 2 * mExt
    let p0Rot := p0Off + x.P_0.n + 1
    let p0Orig := p0Rot + 6 * mExt
    let oePtr := s2Scr + 18
    let rp2 := oePtr + x.T.m
    let dsPtr := rp2 + 6 * capE + 3 * x.T.m
    let lsPtr := dsPtr + 2 * capE + x.T.m + x.T.n
    let parEntPtr := lsPtr + x.T.m
    let recsScr := parEntPtr + 2 * capE
    cylS2FrameInit omPtr s1Scr s2Scr outPtr x mExt *
    Assn.list tPtr x.T.encode * Assn.list aPtr x.A_pad.encode *
    (s1Scr + 1 ↦ vOld.length) * (s1Scr + 2 ↦ mExt) *
    Assn.list s2Scr (cylS2Ptrs1 s1Scr x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length ehLen vOld.length mExt) *
    Assn.list (s2Scr + 7) (cylS2Ptrs2 s2Scr x.T.n x.T.m capE) =
      cylS2FrameA aPtr omPtr s1Scr s2Scr outPtr x mExt *
      (s1Scr + 1 ↦ x.P_0.n) * (s1Scr + 3 ↦ x.P_0.m) *
      Assn.list s2Scr (cylS2Ptrs1 s1Scr x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length ehLen x.P_0.n mExt) *
      Assn.list (s2Scr + 7) (cylS2Ptrs2 s2Scr x.T.n x.T.m capE) *
      (s2Scr + 14 ↦ 0) * (s2Scr + 15 ↦ 0) * (s2Scr + 16 ↦ 0) *
      cylS2ARoAssn tPtr ehPtr vnPtr p0Off p0Rot p0Orig x.T ehMark vNew x.P_0 *
      Assn.free oePtr x.T.m * Assn.free rp2 (6 * capE + 3 * x.T.m) *
      Assn.free dsPtr (2 * capE + x.T.m + x.T.n) * Assn.free lsPtr x.T.m *
      Assn.free parEntPtr (2 * capE) * Assn.free recsScr (cylExtRecs2ScrSpace x.T.n capE x.T.m) := by
  dsimp only
  unfold cylS2FrameInit cylS2FrameA; dsimp only
  have hOrig : s1Scr + 8 + cylExtPrepSpace x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length x.A_pad.insideEdges.length +
      8 * mExt + (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length + 1 =
      s1Scr + 8 + cylExtPrepSpace x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length x.A_pad.insideEdges.length +
      2 * mExt + x.P_0.n + 1 + 6 * mExt := by rw [hP0n]; wr_omega
  rw [hOrig, ← hP0n, ← cylS2_pack_runA]
  wr_set G1 := cylS2KeepAssn s1Scr omPtr x.T x.Ω_T x.A_pad mExt x.P_0 *
    (s1Scr ↦ (x.A_pad.insideEdges.filter (· < x.T.m)).length)
  wr_set G2 := (s1Scr + 4 ↦ 2 * x.dOut + x.evOut.toNat) * (s1Scr + 5 ↦ 2 * x.dIn + x.evIn.toNat)
  wr_set G3 := Assn.free (s2Scr + 18) x.T.m *
    Assn.free (s2Scr + 18 + x.T.m) (6 * (x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length) + 3 * x.T.m) *
    Assn.free (s2Scr + 18 + x.T.m + 6 * (x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length) + 3 * x.T.m)
      (2 * (x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length) + x.T.m + x.T.n) *
    Assn.free (s2Scr + 18 + x.T.m + 6 * (x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length) + 3 * x.T.m +
      2 * (x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length) + x.T.m + x.T.n) x.T.m *
    Assn.free (s2Scr + 18 + x.T.m + 6 * (x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length) + 3 * x.T.m +
      2 * (x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length) + x.T.m + x.T.n + x.T.m)
      (2 * (x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length)) *
    Assn.free (s2Scr + 18 + x.T.m + 6 * (x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length) + 3 * x.T.m +
      2 * (x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length) + x.T.m + x.T.n + x.T.m +
      2 * (x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length))
      (cylExtRecs2ScrSpace x.T.n (x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length) x.T.m)
  wr_set G4 := (s2Scr + 17 ↦ 0) *
    Assn.free (s2Scr + 18 + x.T.m + 6 * (x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length) + 3 * x.T.m +
      2 * (x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length) + x.T.m + x.T.n + x.T.m +
      2 * (x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length) +
      cylExtRecs2ScrSpace x.T.n (x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length) x.T.m)
      (diskExpandSpace x.T.n (x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length)
        (2 * (x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length) + x.T.m + x.T.n) x.T.m) *
    Assn.free outPtr (cylExtOutCap x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length x.A_pad.insideVerts.length x.A_pad.insideEdges.length)
  wr_set Z3 := (s2Scr + 14 ↦ 0) * (s2Scr + 15 ↦ 0) * (s2Scr + 16 ↦ 0)
  wr_set s3 := (s1Scr + 3 ↦ x.P_0.m)
  wr_set aEf := Assn.list (s1Scr + 8) (x.A_pad.insideEdges.filter (· < x.T.m))
  wr_set aEm := Assn.list (s1Scr + 8 + x.A_pad.insideEdges.length) (markLtPrefix x.T.m x.A_pad.insideEdges x.A_pad.insideEdges.length)
  wr_set aVo := Assn.list (s1Scr + 8 + x.A_pad.insideEdges.length + x.T.m) (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n)
  wr_set aVn := Assn.list (s1Scr + 8 + x.A_pad.insideEdges.length + x.T.m + x.T.n) (cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n)
  wr_set aPo := Assn.list (s1Scr + 8 + cylExtPrepSpace x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length x.A_pad.insideEdges.length + 2 * mExt) (posRotOffsets x.P_0)
  wr_set aPr := Assn.list (s1Scr + 8 + cylExtPrepSpace x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length x.A_pad.insideEdges.length + 2 * mExt + x.P_0.n + 1) x.P_0.rot.flatten
  wr_set aPn := Assn.list (s1Scr + 8 + cylExtPrepSpace x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length x.A_pad.insideEdges.length + 4 * mExt + x.P_0.n + 1) (posRotNextList x.P_0)
  wr_set aPg := Assn.list (s1Scr + 8 + cylExtPrepSpace x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length x.A_pad.insideEdges.length + 2 * mExt + x.P_0.n + 1 + 6 * mExt) (posRotOrigList x.P_0)
  wr_set aT := Assn.list tPtr x.T.encode
  wr_set aA := Assn.list aPtr x.A_pad.encode
  wr_set s1 := (s1Scr + 1 ↦ x.P_0.n)
  wr_set s2 := (s1Scr + 2 ↦ mExt)
  wr_set p1 := Assn.list s2Scr (cylS2Ptrs1 s1Scr x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length x.A_pad.insideEdges.length x.P_0.n mExt)
  wr_set p2 := Assn.list (s2Scr + 7) (cylS2Ptrs2 s2Scr x.T.n x.T.m (x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length))
  wr_set fEx := Assn.free (s2Scr + 18 + x.T.m + 6 * (x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length) + 3 * x.T.m +
      2 * (x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length) + x.T.m + x.T.n + x.T.m +
      2 * (x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length) +
      cylExtRecs2ScrSpace x.T.n (x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length) x.T.m)
      (diskExpandSpace x.T.n (x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length)
        (2 * (x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length) + x.T.m + x.T.n) x.T.m)
  wr_set fOut := Assn.free outPtr (cylExtOutCap x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length x.A_pad.insideVerts.length x.A_pad.insideEdges.length)
  have h1 : (G1 * s3 * G2 * aEf * aEm * aVo * aVn * aPo * aPr * aPn * aPg * Z3 * (s2Scr + 17 ↦ 0) * G3 * fEx * fOut) *
      aT * aA * s1 * s2 * p1 * p2 =
      (G1 * s2 * G2 * aA * aEf * aVo * aPn * G4) * s1 * s3 * p1 * p2 * Z3 *
      (aT * aEm * aVn * aPo * aPr * aPg) * G3 := by
    have hA : G1 * s3 * G2 * aEf * aEm * aVo * aVn * aPo * aPr * aPn * aPg =
        (G1 * G2 * aEf * aVo * aPn) * (s3 * aEm * aVn * aPo * aPr * aPg) := by ac_rfl
    have hB : (s2Scr + 17 ↦ 0) * G3 * fEx * fOut = G3 * G4 := by dsimp only [G4, fEx, fOut]; ac_rfl
    rw [show (G1 * s3 * G2 * aEf * aEm * aVo * aVn * aPo * aPr * aPn * aPg) * Z3 * (s2Scr + 17 ↦ 0) * G3 * fEx * fOut =
        (G1 * s3 * G2 * aEf * aEm * aVo * aVn * aPo * aPr * aPn * aPg) * Z3 * ((s2Scr + 17 ↦ 0) * G3 * fEx * fOut) by
          simp only [mul_assoc],
      hA, hB]
    ac_rfl
  simpa only [G1, G2, G3, G4, Z3, s3, aEf, aEm, aVo, aVn, aPo, aPr, aPn, aPg, aT, aA, s1, s2, p1, p2, fEx, fOut, mul_assoc] using h1

private lemma cylS2_A_to_B {tPtr aPtr omPtr s1Scr s2Scr outPtr : ℕ} {x : CylStage2CoreData} {mExt : ℕ}
    (hP0n : x.P_0.n = (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length)
    (hds_eq : diskParDarts x.P_0 (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length
        (cylPlan x.T (markLtPrefix x.T.m x.A_pad.insideEdges x.A_pad.insideEdges.length)
          (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n)
          (cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n)
          (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length x.P_0) =
      cylScanDarts (cylRecs2Sorted x.P_0.n x.P_0 (cylExtNonLoopGraph x.T
        (markLtPrefix x.T.m x.A_pad.insideEdges x.A_pad.insideEdges.length)
        (cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n) x.P_0.n)) 0 ++
        (List.range x.P_0.n).map (bufDart x.P_0))
    (hnm_len : ((diskFinalRot x.P_0 (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length
        (cylPlan x.T (markLtPrefix x.T.m x.A_pad.insideEdges x.A_pad.insideEdges.length)
          (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n)
          (cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n)
          (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length x.P_0)).toNodeMap
        (fun u => if u < (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length
          then some ((cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).getD u 0) else none)).encode.length + 1 =
      2 + 16 * (x.P_0.m +
        (diskParDarts x.P_0 (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length
          (cylPlan x.T (markLtPrefix x.T.m x.A_pad.insideEdges x.A_pad.insideEdges.length)
            (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n)
            (cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n)
            (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length x.P_0)).length +
        (diskLoopDarts x.P_0
          (cylPlan x.T (markLtPrefix x.T.m x.A_pad.insideEdges x.A_pad.insideEdges.length)
            (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n)
            (cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n)
            (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length x.P_0)).length))
    (hexp_le : diskExpandSpace x.P_0.n x.P_0.m
        (diskParDarts x.P_0 (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length
          (cylPlan x.T (markLtPrefix x.T.m x.A_pad.insideEdges x.A_pad.insideEdges.length)
            (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n)
            (cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n)
            (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length x.P_0)).length
        (diskLoopDarts x.P_0
          (cylPlan x.T (markLtPrefix x.T.m x.A_pad.insideEdges x.A_pad.insideEdges.length)
            (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n)
            (cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n)
            (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length x.P_0)).length ≤
      diskExpandSpace x.T.n (x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length)
        (2 * (x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length) + x.T.m + x.T.n) x.T.m)
    (hR_len : (cylOutputRendition (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length
        (fun i => (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).getD i 0) x.P_0
        (cylPlan x.T (markLtPrefix x.T.m x.A_pad.insideEdges x.A_pad.insideEdges.length)
          (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n)
          (cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n)
          (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length x.P_0)
        x.evOut x.dOut x.evIn x.dIn (unpadRimAnswer x.T.m x.pad x.A_pad)).encode.length =
      (2 + 16 * (x.P_0.m +
        (diskParDarts x.P_0 (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length
          (cylPlan x.T (markLtPrefix x.T.m x.A_pad.insideEdges x.A_pad.insideEdges.length)
            (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n)
            (cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n)
            (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length x.P_0)).length +
        (diskLoopDarts x.P_0
          (cylPlan x.T (markLtPrefix x.T.m x.A_pad.insideEdges x.A_pad.insideEdges.length)
            (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n)
            (cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n)
            (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length x.P_0)).length)) +
      (2 + (cylEmitCellsBody ⟨x.A_pad, x.A_pad.insideEdges.filter (· < x.T.m),
        if x.evIn then 2 * PosRot.parEnter x.P_0.m
            (diskParDarts x.P_0 (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length
              (cylPlan x.T (markLtPrefix x.T.m x.A_pad.insideEdges x.A_pad.insideEdges.length)
                (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n)
                (cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n)
                (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length x.P_0)) x.dIn
          else 2 * (diskFinalRot x.P_0 (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length
              (cylPlan x.T (markLtPrefix x.T.m x.A_pad.insideEdges x.A_pad.insideEdges.length)
                (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n)
                (cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n)
                (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length x.P_0)).prevDart
            (PosRot.parEnter x.P_0.m
              (diskParDarts x.P_0 (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length
                (cylPlan x.T (markLtPrefix x.T.m x.A_pad.insideEdges x.A_pad.insideEdges.length)
                  (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n)
                  (cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n)
                  (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length x.P_0))
              (x.P_0.nextDart x.dIn)) + 1,
        cylRecs2Sorted (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length x.P_0
          (cylExtNonLoopGraph x.T (markLtPrefix x.T.m x.A_pad.insideEdges x.A_pad.insideEdges.length)
            (cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n)
            (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length),
        cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n,
        cylExtNonLoopIds x.T (markLtPrefix x.T.m x.A_pad.insideEdges x.A_pad.insideEdges.length) x.T.m,
        x.T, markLtPrefix x.T.m x.A_pad.insideEdges x.A_pad.insideEdges.length, x.P_0.m,
        x.P_0.m + (diskParDarts x.P_0 (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length
          (cylPlan x.T (markLtPrefix x.T.m x.A_pad.insideEdges x.A_pad.insideEdges.length)
            (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n)
            (cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n)
            (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length x.P_0)).length⟩).length))
    (hR_le : (cylOutputRendition (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length
        (fun i => (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).getD i 0) x.P_0
        (cylPlan x.T (markLtPrefix x.T.m x.A_pad.insideEdges x.A_pad.insideEdges.length)
          (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n)
          (cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n)
          (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length x.P_0)
        x.evOut x.dOut x.evIn x.dIn (unpadRimAnswer x.T.m x.pad x.A_pad)).encode.length ≤
      cylExtOutCap x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length x.A_pad.insideVerts.length x.A_pad.insideEdges.length) :
    let ehLen := x.A_pad.insideEdges.length
    let ehMark := markLtPrefix x.T.m x.A_pad.insideEdges ehLen
    let vOld := cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n
    let vNew := cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n
    let capE := x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length
    let prepBuf := s1Scr + 8
    let ehPtr := prepBuf + ehLen
    let ovPtr := ehPtr + x.T.m
    let vnPtr := ovPtr + x.T.n
    let p0Buf := prepBuf + cylExtPrepSpace x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length ehLen
    let p0Off := p0Buf + 2 * mExt
    let p0Rot := p0Off + x.P_0.n + 1
    let p0Next := p0Rot + 2 * mExt
    let p0Orig := p0Rot + 6 * mExt
    let oePtr := s2Scr + 18
    let rp2 := oePtr + x.T.m
    let dsPtr := rp2 + 6 * capE + 3 * x.T.m
    let lsPtr := dsPtr + 2 * capE + x.T.m + x.T.n
    let parEntPtr := lsPtr + x.T.m
    let recsScr := parEntPtr + 2 * capE
    let expScr := recsScr + cylExtRecs2ScrSpace x.T.n capE x.T.m
    let C_extP := cylExtNonLoopGraph x.T ehMark vNew x.P_0.n
    let recs2P := cylRecs2Sorted x.P_0.n x.P_0 C_extP
    let origE := cylExtNonLoopIds x.T ehMark x.T.m
    let c2P := cylScanDarts recs2P 0
    let dsP := c2P ++ (List.range x.P_0.n).map (bufDart x.P_0)
    let lsP := (cylScanLoops x.T ehMark vNew x.T.m).map fun p => bufDart x.P_0 p.2
    let plan := cylPlan x.T ehMark vOld vNew vOld.length x.P_0
    let ds := diskParDarts x.P_0 vOld.length plan
    let ls := diskLoopDarts x.P_0 plan
    let recs2S := cylRecs2Sorted vOld.length x.P_0 (cylExtNonLoopGraph x.T ehMark vNew vOld.length)
    cylS2FrameA aPtr omPtr s1Scr s2Scr outPtr x mExt *
    (s1Scr + 1 ↦ x.P_0.n) * (s1Scr + 3 ↦ x.P_0.m) *
    Assn.list s2Scr (cylS2Ptrs1 s1Scr x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length ehLen x.P_0.n mExt) *
    Assn.list (s2Scr + 7) (cylS2Ptrs2 s2Scr x.T.n x.T.m capE) *
    (s2Scr + 14 ↦ recs2P.length) * (s2Scr + 15 ↦ c2P.length) * (s2Scr + 16 ↦ lsP.length) *
    cylS2ARoAssn tPtr ehPtr vnPtr p0Off p0Rot p0Orig x.T ehMark vNew x.P_0 *
    Assn.list oePtr origE * Assn.block (oePtr + origE.length) (x.T.m - origE.length) *
    Assn.list rp2 recs2P.flatten * Assn.block (rp2 + 3 * recs2P.length) (6 * capE + 3 * x.T.m - 3 * recs2P.length) *
    Assn.list dsPtr dsP * Assn.block (dsPtr + dsP.length) (2 * capE + x.T.m + x.T.n - dsP.length) *
    Assn.list lsPtr lsP * Assn.block (lsPtr + lsP.length) (x.T.m - lsP.length) *
    Assn.list parEntPtr ((List.range (2 * x.P_0.m)).map (PosRot.parEnter x.P_0.m dsP)) *
    Assn.block (parEntPtr + 2 * x.P_0.m) (2 * capE - 2 * x.P_0.m) *
    Assn.block recsScr (cylExtRecs2ScrSpace x.T.n capE x.T.m) =
      cylS2FrameB tPtr aPtr omPtr s1Scr s2Scr outPtr x mExt *
      (s1Scr + 1 ↦ x.P_0.n) * (s1Scr + 3 ↦ x.P_0.m) *
      (s1Scr + 4 ↦ 2 * x.dOut + x.evOut.toNat) * (s1Scr + 5 ↦ 2 * x.dIn + x.evIn.toNat) *
      Assn.list s2Scr (cylS2Ptrs1 s1Scr x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length ehLen x.P_0.n mExt) *
      Assn.list (s2Scr + 7) (cylS2Ptrs2 s2Scr x.T.n x.T.m capE) *
      (s2Scr + 15 ↦ (cylScanDarts recs2S 0).length) * (s2Scr + 16 ↦ ls.length) * (s2Scr + 17 ↦ 0) *
      cylExpRoA p0Off p0Rot dsPtr lsPtr x.P_0 ds ls *
      cylExpRoB p0Next ovPtr parEntPtr x.P_0 vOld ds *
      Assn.free expScr (diskExpandSpace x.P_0.n x.P_0.m ds.length ls.length) *
      Assn.free outPtr (2 + 16 * (x.P_0.m + ds.length + ls.length)) := by
  dsimp only
  unfold cylS2FrameA cylS2FrameB; dsimp only
  wr_set ehLen := x.A_pad.insideEdges.length
  wr_set ehFilt := x.A_pad.insideEdges.filter (· < x.T.m)
  wr_set ehMark := markLtPrefix x.T.m x.A_pad.insideEdges ehLen
  wr_set vOld := cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n
  wr_set vNew := cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n
  wr_set capE := x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length
  wr_set outCap := cylExtOutCap x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length x.A_pad.insideVerts.length ehLen
  wr_set plan := cylPlan x.T ehMark vOld vNew vOld.length x.P_0
  wr_set ds := diskParDarts x.P_0 vOld.length plan
  wr_set ls := diskLoopDarts x.P_0 plan
  wr_set P_fin := diskFinalRot x.P_0 vOld.length plan
  wr_set nm := P_fin.toNodeMap (fun u => if u < vOld.length then some (vOld.getD u 0) else none)
  wr_set recs2S := cylRecs2Sorted vOld.length x.P_0 (cylExtNonLoopGraph x.T ehMark vNew vOld.length)
  wr_set origE := cylExtNonLoopIds x.T ehMark x.T.m
  wr_set innerFl := if x.evIn then 2 * PosRot.parEnter x.P_0.m ds x.dIn
                    else 2 * P_fin.prevDart (PosRot.parEnter x.P_0.m ds (x.P_0.nextDart x.dIn)) + 1
  wr_set body := cylEmitCellsBody ⟨x.A_pad, ehFilt, innerFl, recs2S, vOld, origE, x.T, ehMark, x.P_0.m, x.P_0.m + ds.length⟩
  wr_set R := cylOutputRendition vOld.length (fun i => vOld.getD i 0) x.P_0 plan x.evOut x.dOut x.evIn x.dIn
    (unpadRimAnswer x.T.m x.pad x.A_pad)
  wr_set expScr := s2Scr + 18 + x.T.m + 6 * capE + 3 * x.T.m + 2 * capE + x.T.m + x.T.n + x.T.m + 2 * capE +
      cylExtRecs2ScrSpace x.T.n capE x.T.m
  have hfex : Assn.free expScr (diskExpandSpace x.T.n capE (2 * capE + x.T.m + x.T.n) x.T.m) =
      Assn.free expScr (diskExpandSpace x.P_0.n x.P_0.m ds.length ls.length) *
      Assn.free (expScr + diskExpandSpace x.P_0.n x.P_0.m ds.length ls.length)
        (diskExpandSpace x.T.n capE (2 * capE + x.T.m + x.T.n) x.T.m -
          diskExpandSpace x.P_0.n x.P_0.m ds.length ls.length) := by
    rw [← free_split_s2, Nat.add_sub_of_le hexp_le]
  have hfout : Assn.free outPtr outCap =
      Assn.free outPtr (2 + 16 * (x.P_0.m + ds.length + ls.length)) *
      Assn.free (outPtr + nm.encode.length + 1) (2 + body.length) *
      Assn.free (outPtr + R.encode.length) (outCap - R.encode.length) := by
    have h1 : outPtr + (2 + 16 * (x.P_0.m + ds.length + ls.length)) = outPtr + nm.encode.length + 1 := by wr_omega
    rw [← h1, ← free_split_s2, ← hR_len, ← free_split_s2, Nat.add_sub_of_le hR_le]
  have hmid := cylS2_pack_midBlk s2Scr x.T.n x.T.m capE x.T ehMark vNew x.P_0
  dsimp only at hmid
  have hNext : s1Scr + 8 + cylExtPrepSpace x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length ehLen + 4 * mExt +
      vOld.length + 1 =
      s1Scr + 8 + cylExtPrepSpace x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length ehLen + 2 * mExt +
      x.P_0.n + 1 + 2 * mExt := by rw [hP0n]; wr_omega
  have hOrig : s1Scr + 8 + cylExtPrepSpace x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length ehLen + 2 * mExt +
      x.P_0.n + 1 + 6 * mExt =
      s1Scr + 8 + cylExtPrepSpace x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length ehLen + 8 * mExt +
      vOld.length + 1 := by rw [hP0n]; wr_omega
  rw [hfex, hfout, ← cylS2_pack_runA, ← cylS2_pack_expA, ← cylS2_pack_expB, ← hmid, hNext, hOrig]
  have hls_eq : ls = (cylScanLoops x.T ehMark vNew x.T.m).map fun p => bufDart x.P_0 p.2 := rfl
  rw [← hds_eq, ← hls_eq]
  have hrecEq : cylRecs2Sorted x.P_0.n x.P_0 (cylExtNonLoopGraph x.T ehMark vNew x.P_0.n) = recs2S := by
    rw [hP0n]
  rw [hrecEq]
  wr_set K0 := cylS2KeepAssn s1Scr omPtr x.T x.Ω_T x.A_pad mExt x.P_0
  wr_set G0 := (s1Scr ↦ ehFilt.length) * (s1Scr + 2 ↦ mExt)
  wr_set G1 := (s1Scr + 4 ↦ 2 * x.dOut + x.evOut.toNat) * (s1Scr + 5 ↦ 2 * x.dIn + x.evIn.toNat)
  wr_set G2a := (s1Scr + 1 ↦ x.P_0.n) * (s1Scr + 3 ↦ x.P_0.m)
  wr_set G2b := Assn.list s2Scr (cylS2Ptrs1 s1Scr x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length ehLen x.P_0.n mExt) *
    Assn.list (s2Scr + 7) (cylS2Ptrs2 s2Scr x.T.n x.T.m capE)
  have hP : ∀ aA aEf aVo aPn z17 fex1 fex2 fo1 fo2 fo3 q14 q15 q16 aT aEm aVn aPo aPr aPg
      loe boe lrp brp lds bds lls bls lpe bpe brc : Assn,
      (K0 * G0 * G1 * aA * aEf * aVo * aPn * z17 * (fex1 * fex2) * (fo1 * fo2 * fo3)) *
      G2a * G2b * q14 * q15 * q16 * (aT * aEm * aVn * aPo * aPr * aPg) *
      loe * boe * lrp * brp * lds * bds * lls * bls * lpe * bpe * brc =
      (K0 * (boe * brp * bds * bls * bpe * brc * fex2) * G0 * q14 * aT * aA * aEf * aEm * aVn * aPg * loe * lrp * fo2 * fo3) *
      G2a * G1 * G2b * q15 * q16 * z17 * (aPo * aPr * lds * lls) * (aPn * aVo * lpe) * fex1 * fo1 := by
    intro aA aEf aVo aPn z17 fex1 fex2 fo1 fo2 fo3 q14 q15 q16 aT aEm aVn aPo aPr aPg
      loe boe lrp brp lds bds lls bls lpe bpe brc
    have h1 : K0 * G0 * G1 * aA * aEf * aVo * aPn * z17 * (fex1 * fex2) * (fo1 * fo2 * fo3) =
        (K0 * G0 * aA * aEf * fo2 * fo3) * (G1 * z17 * fex1 * fo1) * (aVo * aPn) * fex2 := by ac_rfl
    have h2 : loe * boe * lrp * brp * lds * bds * lls * bls * lpe * bpe * brc =
        (boe * brp * bds * bls * bpe * brc) * (loe * lrp) * (lds * lls) * lpe := by ac_rfl
    have h3 : aT * aEm * aVn * aPo * aPr * aPg = (aT * aEm * aVn * aPg) * (aPo * aPr) := by ac_rfl
    rw [h1, h3,
      show (((K0 * G0 * aA * aEf * fo2 * fo3) * (G1 * z17 * fex1 * fo1) * (aVo * aPn) * fex2) *
          G2a * G2b * q14 * q15 * q16 * ((aT * aEm * aVn * aPg) * (aPo * aPr))) *
          loe * boe * lrp * brp * lds * bds * lls * bls * lpe * bpe * brc =
        (((K0 * G0 * aA * aEf * fo2 * fo3) * (G1 * z17 * fex1 * fo1) * (aVo * aPn) * fex2) *
          G2a * G2b * q14 * q15 * q16 * ((aT * aEm * aVn * aPg) * (aPo * aPr))) *
          (loe * boe * lrp * brp * lds * bds * lls * bls * lpe * bpe * brc) by simp only [mul_assoc],
      h2]
    ac_rfl
  have hInst := hP
    (Assn.list aPtr x.A_pad.encode)
    (Assn.list (s1Scr + 8) ehFilt)
    (Assn.list (s1Scr + 8 + ehLen + x.T.m) vOld)
    (Assn.list (s1Scr + 8 + cylExtPrepSpace x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length ehLen + 2 * mExt + x.P_0.n + 1 + 2 * mExt) (posRotNextList x.P_0))
    (s2Scr + 17 ↦ 0)
    (Assn.free expScr (diskExpandSpace x.P_0.n x.P_0.m ds.length ls.length))
    (Assn.free (expScr + diskExpandSpace x.P_0.n x.P_0.m ds.length ls.length) (diskExpandSpace x.T.n capE (2 * capE + x.T.m + x.T.n) x.T.m - diskExpandSpace x.P_0.n x.P_0.m ds.length ls.length))
    (Assn.free outPtr (2 + 16 * (x.P_0.m + ds.length + ls.length)))
    (Assn.free (outPtr + nm.encode.length + 1) (2 + body.length))
    (Assn.free (outPtr + R.encode.length) (outCap - R.encode.length))
    (s2Scr + 14 ↦ recs2S.length)
    (s2Scr + 15 ↦ (cylScanDarts recs2S 0).length)
    (s2Scr + 16 ↦ ls.length)
    (Assn.list tPtr x.T.encode)
    (Assn.list (s1Scr + 8 + ehLen) ehMark)
    (Assn.list (s1Scr + 8 + ehLen + x.T.m + x.T.n) vNew)
    (Assn.list (s1Scr + 8 + cylExtPrepSpace x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length ehLen + 2 * mExt) (posRotOffsets x.P_0))
    (Assn.list (s1Scr + 8 + cylExtPrepSpace x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length ehLen + 2 * mExt + x.P_0.n + 1) x.P_0.rot.flatten)
    (Assn.list (s1Scr + 8 + cylExtPrepSpace x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length ehLen + 8 * mExt + vOld.length + 1) (posRotOrigList x.P_0))
    (Assn.list (s2Scr + 18) origE)
    (Assn.block (s2Scr + 18 + origE.length) (x.T.m - origE.length))
    (Assn.list (s2Scr + 18 + x.T.m) recs2S.flatten)
    (Assn.block (s2Scr + 18 + x.T.m + 3 * recs2S.length) (6 * capE + 3 * x.T.m - 3 * recs2S.length))
    (Assn.list (s2Scr + 18 + x.T.m + 6 * capE + 3 * x.T.m) ds)
    (Assn.block (s2Scr + 18 + x.T.m + 6 * capE + 3 * x.T.m + ds.length) (2 * capE + x.T.m + x.T.n - ds.length))
    (Assn.list (s2Scr + 18 + x.T.m + 6 * capE + 3 * x.T.m + 2 * capE + x.T.m + x.T.n) ls)
    (Assn.block (s2Scr + 18 + x.T.m + 6 * capE + 3 * x.T.m + 2 * capE + x.T.m + x.T.n + ls.length) (x.T.m - ls.length))
    (Assn.list (s2Scr + 18 + x.T.m + 6 * capE + 3 * x.T.m + 2 * capE + x.T.m + x.T.n + x.T.m) ((List.range (2 * x.P_0.m)).map (PosRot.parEnter x.P_0.m ds)))
    (Assn.block (s2Scr + 18 + x.T.m + 6 * capE + 3 * x.T.m + 2 * capE + x.T.m + x.T.n + x.T.m + 2 * x.P_0.m) (2 * capE - 2 * x.P_0.m))
    (Assn.block (s2Scr + 18 + x.T.m + 6 * capE + 3 * x.T.m + 2 * capE + x.T.m + x.T.n + x.T.m + 2 * capE) (cylExtRecs2ScrSpace x.T.n capE x.T.m))
  simpa only [K0, G0, G1, G2a, G2b, mul_assoc] using hInst

private lemma cylS2_B_to_C {tPtr aPtr omPtr s1Scr s2Scr outPtr : ℕ} {x : CylStage2CoreData} {mExt : ℕ}
    (hP0n : x.P_0.n = (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length) :
    let ehLen := x.A_pad.insideEdges.length
    let ehFilt := x.A_pad.insideEdges.filter (· < x.T.m)
    let ehMark := markLtPrefix x.T.m x.A_pad.insideEdges ehLen
    let vOld := cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n
    let vNew := cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n
    let capE := x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length
    let prepBuf := s1Scr + 8
    let ehPtr := prepBuf + ehLen
    let ovPtr := ehPtr + x.T.m
    let p0Buf := prepBuf + cylExtPrepSpace x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length ehLen
    let p0Off := p0Buf + 2 * mExt
    let p0Rot := p0Off + x.P_0.n + 1
    let p0Next := p0Rot + 2 * mExt
    let oePtr := s2Scr + 18
    let rp2 := oePtr + x.T.m
    let dsPtr := rp2 + 6 * capE + 3 * x.T.m
    let lsPtr := dsPtr + 2 * capE + x.T.m + x.T.n
    let parEntPtr := lsPtr + x.T.m
    let recsScr := parEntPtr + 2 * capE
    let expScr := recsScr + cylExtRecs2ScrSpace x.T.n capE x.T.m
    let plan := cylPlan x.T ehMark vOld vNew vOld.length x.P_0
    let ds := diskParDarts x.P_0 vOld.length plan
    let ls := diskLoopDarts x.P_0 plan
    let P_fin := diskFinalRot x.P_0 vOld.length plan
    let recs2S := cylRecs2Sorted vOld.length x.P_0 (cylExtNonLoopGraph x.T ehMark vNew vOld.length)
    let origE := cylExtNonLoopIds x.T ehMark x.T.m
    let nmP := P_fin.toNodeMap (fun u => if u < x.P_0.n then some (vOld.getD u 0) else none)
    let outerFl := if x.evOut then 2 * PosRot.parEnter x.P_0.m ds x.dOut
                   else 2 * P_fin.prevDart (PosRot.parEnter x.P_0.m ds (x.P_0.nextDart x.dOut)) + 1
    let innerFl := if x.evIn then 2 * PosRot.parEnter x.P_0.m ds x.dIn
                   else 2 * P_fin.prevDart (PosRot.parEnter x.P_0.m ds (x.P_0.nextDart x.dIn)) + 1
    let body := cylEmitCellsBody ⟨x.A_pad, ehFilt, innerFl, recs2S, vOld, origE, x.T, ehMark, x.P_0.m, x.P_0.m + ds.length⟩
    let nm := P_fin.toNodeMap (fun u => if u < vOld.length then some (vOld.getD u 0) else none)
    cylS2FrameB tPtr aPtr omPtr s1Scr s2Scr outPtr x mExt *
    (s1Scr + 1 ↦ x.P_0.n) * (s1Scr + 3 ↦ x.P_0.m) *
    (s1Scr + 4 ↦ 2 * x.dOut + x.evOut.toNat) * (s1Scr + 5 ↦ 2 * x.dIn + x.evIn.toNat) *
    Assn.list s2Scr (cylS2Ptrs1 s1Scr x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length ehLen x.P_0.n mExt) *
    Assn.list (s2Scr + 7) (cylS2Ptrs2 s2Scr x.T.n x.T.m capE) *
    (s2Scr + 15 ↦ (cylScanDarts recs2S 0).length) * (s2Scr + 16 ↦ ls.length) * (s2Scr + 17 ↦ innerFl) *
    cylExpRoA p0Off p0Rot dsPtr lsPtr x.P_0 ds ls *
    cylExpRoB p0Next ovPtr parEntPtr x.P_0 vOld ds *
    Assn.block expScr (diskExpandSpace x.P_0.n x.P_0.m ds.length ls.length) *
    Assn.list outPtr nmP.encode * (outPtr + nmP.encode.length ↦ outerFl) =
      cylS2FrameC omPtr s1Scr s2Scr outPtr x mExt *
      (s1Scr ↦ ehFilt.length) * (s1Scr + 1 ↦ vOld.length) * (s1Scr + 3 ↦ x.P_0.m) *
      Assn.list s2Scr (cylS2Ptrs1 s1Scr x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length ehLen vOld.length mExt) *
      Assn.list (s2Scr + 7) (cylS2Ptrs2 s2Scr x.T.n x.T.m capE) *
      (s2Scr + 14 ↦ recs2S.length) * (s2Scr + 15 ↦ (cylScanDarts recs2S 0).length) *
      (s2Scr + 16 ↦ ls.length) * (s2Scr + 17 ↦ innerFl) *
      Assn.list aPtr x.A_pad.encode * Assn.list prepBuf ehFilt *
      cylDigLoopRoAssn rp2 ovPtr oePtr tPtr ehPtr recs2S vOld origE x.T ehMark *
      Assn.free (outPtr + nm.encode.length + 1) (2 + body.length) := by
  dsimp only
  unfold cylS2FrameB cylS2FrameC; dsimp only
  have hNext : s1Scr + 8 + cylExtPrepSpace x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length x.A_pad.insideEdges.length +
      2 * mExt + x.P_0.n + 1 + 2 * mExt =
      s1Scr + 8 + cylExtPrepSpace x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length x.A_pad.insideEdges.length +
      4 * mExt + (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length + 1 := by
    rw [hP0n]; wr_omega
  rw [← cylS2_pack_expB, ← cylS2_pack_dig, hNext, hP0n]
  wr_set ehLen := x.A_pad.insideEdges.length
  wr_set ehFilt := x.A_pad.insideEdges.filter (· < x.T.m)
  wr_set ehMark := markLtPrefix x.T.m x.A_pad.insideEdges ehLen
  wr_set vOld := cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n
  wr_set vNew := cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n
  wr_set capE := x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length
  wr_set outCap := cylExtOutCap x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length x.A_pad.insideVerts.length ehLen
  wr_set plan := cylPlan x.T ehMark vOld vNew vOld.length x.P_0
  wr_set ds := diskParDarts x.P_0 vOld.length plan
  wr_set ls := diskLoopDarts x.P_0 plan
  wr_set P_fin := diskFinalRot x.P_0 vOld.length plan
  wr_set recs2S := cylRecs2Sorted vOld.length x.P_0 (cylExtNonLoopGraph x.T ehMark vNew vOld.length)
  wr_set origE := cylExtNonLoopIds x.T ehMark x.T.m
  wr_set nm := P_fin.toNodeMap (fun u => if u < vOld.length then some (vOld.getD u 0) else none)
  wr_set outerFl := if x.evOut then 2 * PosRot.parEnter x.P_0.m ds x.dOut
                    else 2 * P_fin.prevDart (PosRot.parEnter x.P_0.m ds (x.P_0.nextDart x.dOut)) + 1
  wr_set innerFl := if x.evIn then 2 * PosRot.parEnter x.P_0.m ds x.dIn
                    else 2 * P_fin.prevDart (PosRot.parEnter x.P_0.m ds (x.P_0.nextDart x.dIn)) + 1
  wr_set body := cylEmitCellsBody ⟨x.A_pad, ehFilt, innerFl, recs2S, vOld, origE, x.T, ehMark, x.P_0.m, x.P_0.m + ds.length⟩
  wr_set R := cylOutputRendition vOld.length (fun i => vOld.getD i 0) x.P_0 plan x.evOut x.dOut x.evIn x.dIn
    (unpadRimAnswer x.T.m x.pad x.A_pad)
  wr_set KM := cylS2KeepAssn s1Scr omPtr x.T x.Ω_T x.A_pad mExt x.P_0 *
    cylS2MidBlkAssn s2Scr x.T.n x.T.m capE x.T ehMark vNew x.P_0
  wr_set H1 := (s1Scr + 4 ↦ 2 * x.dOut + x.evOut.toNat) * (s1Scr + 5 ↦ 2 * x.dIn + x.evIn.toNat)
  wr_set H2a := (s1Scr + 1 ↦ vOld.length) * (s1Scr + 3 ↦ x.P_0.m)
  wr_set H2b := Assn.list s2Scr (cylS2Ptrs1 s1Scr x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length ehLen vOld.length mExt) *
    Assn.list (s2Scr + 7) (cylS2Ptrs2 s2Scr x.T.n x.T.m capE)
  wr_set Q3 := (s2Scr + 15 ↦ (cylScanDarts recs2S 0).length) * (s2Scr + 16 ↦ ls.length) * (s2Scr + 17 ↦ innerFl)
  have hP : ∀ s0 s2 q14 aT aA aEf aEm aVn aPg loe lrp fo2 fo3 eA aPn aVo lpe bex lnm pO : Assn,
      (KM * s0 * s2 * q14 * aT * aA * aEf * aEm * aVn * aPg * loe * lrp * fo2 * fo3) *
      H2a * H1 * H2b * Q3 * eA * (aPn * aVo * lpe) * bex * lnm * pO =
      (KM * s2 * H1 * aVn * aPn * aPg * eA * lpe * bex * lnm * pO * fo3) *
      s0 * H2a * H2b * q14 * Q3 * aA * aEf * (lrp * aVo * loe * aT * aEm) * fo2 := by
    intro s0 s2 q14 aT aA aEf aEm aVn aPg loe lrp fo2 fo3 eA aPn aVo lpe bex lnm pO
    have h1 : KM * s0 * s2 * q14 * aT * aA * aEf * aEm * aVn * aPg * loe * lrp * fo2 * fo3 =
        (KM * s2 * aVn * aPg * fo3) * (s0 * q14 * aA * aEf * fo2) * (lrp * loe * aT * aEm) := by ac_rfl
    rw [h1]; ac_rfl
  have hInst := hP
    (s1Scr ↦ ehFilt.length)
    (s1Scr + 2 ↦ mExt)
    (s2Scr + 14 ↦ recs2S.length)
    (Assn.list tPtr x.T.encode)
    (Assn.list aPtr x.A_pad.encode)
    (Assn.list (s1Scr + 8) ehFilt)
    (Assn.list (s1Scr + 8 + ehLen) ehMark)
    (Assn.list (s1Scr + 8 + ehLen + x.T.m + x.T.n) vNew)
    (Assn.list (s1Scr + 8 + cylExtPrepSpace x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length ehLen + 8 * mExt + vOld.length + 1) (posRotOrigList x.P_0))
    (Assn.list (s2Scr + 18) origE)
    (Assn.list (s2Scr + 18 + x.T.m) recs2S.flatten)
    (Assn.free (outPtr + nm.encode.length + 1) (2 + body.length))
    (Assn.free (outPtr + R.encode.length) (outCap - R.encode.length))
    (cylExpRoA (s1Scr + 8 + cylExtPrepSpace x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length ehLen + 2 * mExt)
      (s1Scr + 8 + cylExtPrepSpace x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length ehLen + 2 * mExt + vOld.length + 1)
      (s2Scr + 18 + x.T.m + 6 * capE + 3 * x.T.m)
      (s2Scr + 18 + x.T.m + 6 * capE + 3 * x.T.m + 2 * capE + x.T.m + x.T.n) x.P_0 ds ls)
    (Assn.list (s1Scr + 8 + cylExtPrepSpace x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length ehLen + 4 * mExt + vOld.length + 1) (posRotNextList x.P_0))
    (Assn.list (s1Scr + 8 + ehLen + x.T.m) vOld)
    (Assn.list (s2Scr + 18 + x.T.m + 6 * capE + 3 * x.T.m + 2 * capE + x.T.m + x.T.n + x.T.m) ((List.range (2 * x.P_0.m)).map (PosRot.parEnter x.P_0.m ds)))
    (Assn.block (s2Scr + 18 + x.T.m + 6 * capE + 3 * x.T.m + 2 * capE + x.T.m + x.T.n + x.T.m + 2 * capE + cylExtRecs2ScrSpace x.T.n capE x.T.m) (diskExpandSpace vOld.length x.P_0.m ds.length ls.length))
    (Assn.list outPtr nm.encode)
    (outPtr + nm.encode.length ↦ outerFl)
  simpa only [KM, H1, H2a, H2b, Q3, mul_assoc] using hInst

private lemma cylS2_C_to_exit {tPtr aPtr omPtr s1Scr s2Scr outPtr : ℕ} {x : CylStage2CoreData} {mExt : ℕ}
    (hvo_le : (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length ≤ x.T.n)
    (hPm_le : x.P_0.m ≤ x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length)
    (hP0n : x.P_0.n = (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length)
    (h2_le : (cylRecs2Sorted x.P_0.n x.P_0 (cylExtNonLoopGraph x.T
      (markLtPrefix x.T.m x.A_pad.insideEdges x.A_pad.insideEdges.length)
      (cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n) x.P_0.n)).length ≤
      2 * x.P_0.m + x.T.m)
    (hc2_le : (cylScanDarts (cylRecs2Sorted x.P_0.n x.P_0 (cylExtNonLoopGraph x.T
      (markLtPrefix x.T.m x.A_pad.insideEdges x.A_pad.insideEdges.length)
      (cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n) x.P_0.n)) 0).length ≤
      (cylRecs2Sorted x.P_0.n x.P_0 (cylExtNonLoopGraph x.T
        (markLtPrefix x.T.m x.A_pad.insideEdges x.A_pad.insideEdges.length)
        (cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n) x.P_0.n)).length)
    (hls_le : ((cylScanLoops x.T (markLtPrefix x.T.m x.A_pad.insideEdges x.A_pad.insideEdges.length)
      (cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n) x.T.m).map
        fun p => bufDart x.P_0 p.2).length ≤ x.T.m)
    (horigE_le : (cylExtNonLoopIds x.T (markLtPrefix x.T.m x.A_pad.insideEdges x.A_pad.insideEdges.length) x.T.m).length ≤ x.T.m)
    (hs_U : Uniform 3 (cylRecs2Sorted x.P_0.n x.P_0 (cylExtNonLoopGraph x.T
      (markLtPrefix x.T.m x.A_pad.insideEdges x.A_pad.insideEdges.length)
      (cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n) x.P_0.n)))
    (hds_eq : diskParDarts x.P_0 (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length
        (cylPlan x.T (markLtPrefix x.T.m x.A_pad.insideEdges x.A_pad.insideEdges.length)
          (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n)
          (cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n)
          (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length x.P_0) =
      cylScanDarts (cylRecs2Sorted x.P_0.n x.P_0 (cylExtNonLoopGraph x.T
        (markLtPrefix x.T.m x.A_pad.insideEdges x.A_pad.insideEdges.length)
        (cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n) x.P_0.n)) 0 ++
        (List.range x.P_0.n).map (bufDart x.P_0))
    (hm1_eq : x.P_0.m + (cylScanDarts (cylRecs2Sorted
        (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length x.P_0
        (cylExtNonLoopGraph x.T (markLtPrefix x.T.m x.A_pad.insideEdges x.A_pad.insideEdges.length)
          (cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n)
          (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length)) 0).length +
        (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length =
      x.P_0.m + (diskParDarts x.P_0 (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length
        (cylPlan x.T (markLtPrefix x.T.m x.A_pad.insideEdges x.A_pad.insideEdges.length)
          (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n)
          (cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n)
          (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length x.P_0)).length)
    (hls_len_eq : (diskLoopDarts x.P_0
        (cylPlan x.T (markLtPrefix x.T.m x.A_pad.insideEdges x.A_pad.insideEdges.length)
          (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n)
          (cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n)
          (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length x.P_0)).length =
      (cylLoopCellsEnc x.T (markLtPrefix x.T.m x.A_pad.insideEdges x.A_pad.insideEdges.length)
        (x.P_0.m + (diskParDarts x.P_0 (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length
          (cylPlan x.T (markLtPrefix x.T.m x.A_pad.insideEdges x.A_pad.insideEdges.length)
            (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n)
            (cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n)
            (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length x.P_0)).length) x.T.m).2) :
    let ehLen := x.A_pad.insideEdges.length
    let ehFilt := x.A_pad.insideEdges.filter (· < x.T.m)
    let ehMark := markLtPrefix x.T.m x.A_pad.insideEdges ehLen
    let vOld := cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n
    let vNew := cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n
    let capE := x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length
    let outCap := cylExtOutCap x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length x.A_pad.insideVerts.length ehLen
    let prepBuf := s1Scr + 8
    let ehPtr := prepBuf + ehLen
    let ovPtr := ehPtr + x.T.m
    let oePtr := s2Scr + 18
    let rp2 := oePtr + x.T.m
    let plan := cylPlan x.T ehMark vOld vNew vOld.length x.P_0
    let ds := diskParDarts x.P_0 vOld.length plan
    let ls := diskLoopDarts x.P_0 plan
    let P_fin := diskFinalRot x.P_0 vOld.length plan
    let recs2S := cylRecs2Sorted vOld.length x.P_0 (cylExtNonLoopGraph x.T ehMark vNew vOld.length)
    let origE := cylExtNonLoopIds x.T ehMark x.T.m
    let nm := P_fin.toNodeMap (fun u => if u < vOld.length then some (vOld.getD u 0) else none)
    let innerFl := if x.evIn then 2 * PosRot.parEnter x.P_0.m ds x.dIn
                   else 2 * P_fin.prevDart (PosRot.parEnter x.P_0.m ds (x.P_0.nextDart x.dIn)) + 1
    let bodyC := cylEmitCellsBody ⟨x.A_pad, ehFilt, innerFl, recs2S, vOld, origE, x.T, ehMark, x.P_0.m,
        x.P_0.m + (cylScanDarts recs2S 0).length + vOld.length⟩
    let R := cylOutputRendition vOld.length (fun i => vOld.getD i 0) x.P_0 plan x.evOut x.dOut x.evIn x.dIn
      (unpadRimAnswer x.T.m x.pad x.A_pad)
    cylS2FrameC omPtr s1Scr s2Scr outPtr x mExt *
    (s1Scr ↦ ehFilt.length) * (s1Scr + 1 ↦ vOld.length) * (s1Scr + 3 ↦ x.P_0.m) *
    Assn.list s2Scr (cylS2Ptrs1 s1Scr x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length ehLen vOld.length mExt) *
    Assn.list (s2Scr + 7) (cylS2Ptrs2 s2Scr x.T.n x.T.m capE) *
    (s2Scr + 14 ↦ recs2S.length) * (s2Scr + 15 ↦ (cylScanDarts recs2S 0).length) *
    (s2Scr + 16 ↦ ls.length) * (s2Scr + 17 ↦ innerFl) *
    Assn.list aPtr x.A_pad.encode * Assn.list prepBuf ehFilt *
    cylDigLoopRoAssn rp2 ovPtr oePtr tPtr ehPtr recs2S vOld origE x.T ehMark *
    Assn.list (outPtr + nm.encode.length + 1) ((1 + (cylScanDarts recs2S 0).length + ls.length) :: bodyC ++ [0]) ≤
      cylExtInputAssn tPtr omPtr aPtr x.T x.Ω_T x.A_pad *
      cylExtStage1OutAssn s1Scr x.T x.Ω_T x.A_pad mExt x.P_0 x.dOut x.evOut x.dIn x.evIn *
      Assn.block s2Scr (cylExtStage2Space x.T.n x.T.m capE) *
      Assn.list outPtr R.encode * Assn.block (outPtr + R.encode.length) (outCap - R.encode.length) := by
  dsimp only
  unfold cylS2FrameC; dsimp only
  wr_set ehLen := x.A_pad.insideEdges.length
  wr_set ehFilt := x.A_pad.insideEdges.filter (· < x.T.m)
  wr_set ehMark := markLtPrefix x.T.m x.A_pad.insideEdges ehLen
  wr_set vOld := cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n
  wr_set vNew := cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n
  wr_set capE := x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length
  wr_set outCap := cylExtOutCap x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length x.A_pad.insideVerts.length ehLen
  wr_set plan := cylPlan x.T ehMark vOld vNew vOld.length x.P_0
  wr_set ds := diskParDarts x.P_0 vOld.length plan
  wr_set ls := diskLoopDarts x.P_0 plan
  wr_set P_fin := diskFinalRot x.P_0 vOld.length plan
  wr_set recs2S := cylRecs2Sorted vOld.length x.P_0 (cylExtNonLoopGraph x.T ehMark vNew vOld.length)
  wr_set origE := cylExtNonLoopIds x.T ehMark x.T.m
  wr_set nm := P_fin.toNodeMap (fun u => if u < vOld.length then some (vOld.getD u 0) else none)
  wr_set outerFl := if x.evOut then 2 * PosRot.parEnter x.P_0.m ds x.dOut
                    else 2 * P_fin.prevDart (PosRot.parEnter x.P_0.m ds (x.P_0.nextDart x.dOut)) + 1
  wr_set innerFl := if x.evIn then 2 * PosRot.parEnter x.P_0.m ds x.dIn
                    else 2 * P_fin.prevDart (PosRot.parEnter x.P_0.m ds (x.P_0.nextDart x.dIn)) + 1
  wr_set R := cylOutputRendition vOld.length (fun i => vOld.getD i 0) x.P_0 plan x.evOut x.dOut x.evIn x.dIn
    (unpadRimAnswer x.T.m x.pad x.A_pad)
  have hu := cylS2_unpack_all tPtr omPtr aPtr s1Scr x.T x.Ω_T x.A_pad mExt x.P_0 x.dOut x.evOut x.dIn x.evIn
  dsimp only at hu
  have hcol := cylS2_collapse_from_mid (s1Scr := s1Scr) (s2Scr := s2Scr) (tN := x.T.n) (tM := x.T.m)
    (capE := capE) (omLen := x.Ω_T.length) (cLen := x.A_pad.rim.length) (ehLen := ehLen) (mExt := mExt) (fIn := innerFl)
    (T := x.T) (ehMark := ehMark) (vOld := vOld) (vNew := vNew) (P_0 := x.P_0)
    (by wr_omega) hPm_le hP0n h2_le rfl hc2_le hls_le horigE_le hs_U
  dsimp only at hcol
  have hls_eq : ls = (cylScanLoops x.T ehMark vNew x.T.m).map fun p => bufDart x.P_0 p.2 := rfl
  rw [← hds_eq, ← hls_eq] at hcol
  have hR_eq := cylOutputRendition_encode_eq x.T ehMark vOld vNew x.P_0 x.evOut x.dOut x.evIn x.dIn x.A_pad x.pad
  dsimp only at hR_eq
  have hds_v : ds = cylScanDarts recs2S 0 ++ (List.range vOld.length).map (bufDart x.P_0) := by
    simpa only [hP0n] using hds_eq
  rw [← hds_v] at hR_eq
  have hmerge_R : Assn.list outPtr nm.encode * (outPtr + nm.encode.length ↦ outerFl) *
      Assn.list (outPtr + nm.encode.length + 1)
        ((1 + (cylScanDarts recs2S 0).length + ls.length) ::
          cylEmitCellsBody ⟨x.A_pad, ehFilt, innerFl, recs2S, vOld, origE, x.T, ehMark, x.P_0.m,
            x.P_0.m + (cylScanDarts recs2S 0).length + vOld.length⟩ ++ [0]) =
      Assn.list outPtr R.encode := by
    dsimp only [R, nm, outerFl, innerFl, recs2S, ehFilt, ehMark, vOld, vNew, origE, ds, ls, plan, P_fin] at hm1_eq hls_len_eq hR_eq ⊢
    rw [hm1_eq, hls_len_eq, hR_eq]
    conv_rhs => rw [Assn.list_append, Assn.list_append, Assn.list_cons, Assn.list_nil, mul_one,
      List.length_append, List.length_singleton, ← Nat.add_assoc]
  rw [← cylS2_pack_expA, ← cylS2_pack_dig]
  have hrecEq : recs2S = cylRecs2Sorted x.P_0.n x.P_0 (cylExtNonLoopGraph x.T ehMark vNew x.P_0.n) := by
    rw [hP0n]
  have hS1 :
      (cylS2KeepAssn s1Scr omPtr x.T x.Ω_T x.A_pad mExt x.P_0 *
        cylS2MidBlkAssn s2Scr x.T.n x.T.m capE x.T ehMark vNew x.P_0 *
        (s1Scr + 2 ↦ mExt) * (s1Scr + 4 ↦ 2 * x.dOut + x.evOut.toNat) * (s1Scr + 5 ↦ 2 * x.dIn + x.evIn.toNat) *
        Assn.list (s1Scr + 8 + ehLen + x.T.m + x.T.n) vNew *
        Assn.list (s1Scr + 8 + cylExtPrepSpace x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length ehLen + 4 * mExt + vOld.length + 1) (posRotNextList x.P_0) *
        Assn.list (s1Scr + 8 + cylExtPrepSpace x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length ehLen + 8 * mExt + vOld.length + 1) (posRotOrigList x.P_0) *
        (Assn.list (s1Scr + 8 + cylExtPrepSpace x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length ehLen + 2 * mExt) (posRotOffsets x.P_0) *
          Assn.list (s1Scr + 8 + cylExtPrepSpace x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length ehLen + 2 * mExt + x.P_0.n + 1) x.P_0.rot.flatten *
          Assn.list (s2Scr + 18 + x.T.m + 6 * capE + 3 * x.T.m) ds *
          Assn.list (s2Scr + 18 + x.T.m + 6 * capE + 3 * x.T.m + 2 * capE + x.T.m + x.T.n) ls) *
        Assn.list (s2Scr + 18 + x.T.m + 6 * capE + 3 * x.T.m + 2 * capE + x.T.m + x.T.n + x.T.m) ((List.range (2 * x.P_0.m)).map (PosRot.parEnter x.P_0.m ds)) *
        Assn.block (s2Scr + 18 + x.T.m + 6 * capE + 3 * x.T.m + 2 * capE + x.T.m + x.T.n + x.T.m + 2 * capE + cylExtRecs2ScrSpace x.T.n capE x.T.m) (diskExpandSpace x.P_0.n x.P_0.m ds.length ls.length) *
        Assn.list outPtr nm.encode * (outPtr + nm.encode.length ↦ outerFl) *
        Assn.free (outPtr + R.encode.length) (outCap - R.encode.length)) *
      (s1Scr ↦ ehFilt.length) * (s1Scr + 1 ↦ vOld.length) * (s1Scr + 3 ↦ x.P_0.m) *
      Assn.list s2Scr (cylS2Ptrs1 s1Scr x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length ehLen vOld.length mExt) *
      Assn.list (s2Scr + 7) (cylS2Ptrs2 s2Scr x.T.n x.T.m capE) *
      (s2Scr + 14 ↦ recs2S.length) * (s2Scr + 15 ↦ (cylScanDarts recs2S 0).length) *
      (s2Scr + 16 ↦ ls.length) * (s2Scr + 17 ↦ innerFl) *
      Assn.list aPtr x.A_pad.encode * Assn.list (s1Scr + 8) ehFilt *
      (Assn.list (s2Scr + 18 + x.T.m) recs2S.flatten * Assn.list (s1Scr + 8 + ehLen + x.T.m) vOld *
        Assn.list (s2Scr + 18) origE * Assn.list tPtr x.T.encode * Assn.list (s1Scr + 8 + ehLen) ehMark) *
      Assn.list (outPtr + nm.encode.length + 1) ((1 + (cylScanDarts recs2S 0).length + ls.length) ::
        cylEmitCellsBody ⟨x.A_pad, ehFilt, innerFl, recs2S, vOld, origE, x.T, ehMark, x.P_0.m,
          x.P_0.m + (cylScanDarts recs2S 0).length + vOld.length⟩ ++ [0]) =
      (cylExtInputAssn tPtr omPtr aPtr x.T x.Ω_T x.A_pad *
        cylExtStage1OutAssn s1Scr x.T x.Ω_T x.A_pad mExt x.P_0 x.dOut x.evOut x.dIn x.evIn) *
      (Assn.list s2Scr (cylS2Ptrs1 s1Scr x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length ehLen x.P_0.n mExt) *
        Assn.list (s2Scr + 7) (cylS2Ptrs2 s2Scr x.T.n x.T.m capE) *
        (s2Scr + 14 ↦ (cylRecs2Sorted x.P_0.n x.P_0 (cylExtNonLoopGraph x.T ehMark vNew x.P_0.n)).length) *
        (s2Scr + 15 ↦ (cylScanDarts (cylRecs2Sorted x.P_0.n x.P_0 (cylExtNonLoopGraph x.T ehMark vNew x.P_0.n)) 0).length) *
        (s2Scr + 16 ↦ ls.length) * (s2Scr + 17 ↦ innerFl) *
        Assn.list (s2Scr + 18) origE *
        Assn.list (s2Scr + 18 + x.T.m) (cylRecs2Sorted x.P_0.n x.P_0 (cylExtNonLoopGraph x.T ehMark vNew x.P_0.n)).flatten *
        Assn.list (s2Scr + 18 + x.T.m + 6 * capE + 3 * x.T.m) ds *
        Assn.list (s2Scr + 18 + x.T.m + 6 * capE + 3 * x.T.m + 2 * capE + x.T.m + x.T.n) ls *
        Assn.list (s2Scr + 18 + x.T.m + 6 * capE + 3 * x.T.m + 2 * capE + x.T.m + x.T.n + x.T.m) ((List.range (2 * x.P_0.m)).map (PosRot.parEnter x.P_0.m ds)) *
        Assn.block (s2Scr + 18 + x.T.m + 6 * capE + 3 * x.T.m + 2 * capE + x.T.m + x.T.n + x.T.m + 2 * capE + cylExtRecs2ScrSpace x.T.n capE x.T.m) (diskExpandSpace x.P_0.n x.P_0.m ds.length ls.length) *
        cylS2MidBlkAssn s2Scr x.T.n x.T.m capE x.T ehMark vNew x.P_0) *
      (Assn.list outPtr nm.encode * (outPtr + nm.encode.length ↦ outerFl) *
        Assn.list (outPtr + nm.encode.length + 1) ((1 + (cylScanDarts recs2S 0).length + ls.length) ::
          cylEmitCellsBody ⟨x.A_pad, ehFilt, innerFl, recs2S, vOld, origE, x.T, ehMark, x.P_0.m,
            x.P_0.m + (cylScanDarts recs2S 0).length + vOld.length⟩ ++ [0])) *
      Assn.free (outPtr + R.encode.length) (outCap - R.encode.length) := by
    rw [hu, ← hrecEq, hP0n]
    wr_set S1_rest := (s1Scr + 4 ↦ 2 * x.dOut + x.evOut.toNat) * (s1Scr + 5 ↦ 2 * x.dIn + x.evIn.toNat)
    wr_set S2_hdr := Assn.list s2Scr (cylS2Ptrs1 s1Scr x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length ehLen vOld.length mExt) *
      Assn.list (s2Scr + 7) (cylS2Ptrs2 s2Scr x.T.n x.T.m capE) *
      (s2Scr + 14 ↦ recs2S.length) * (s2Scr + 15 ↦ (cylScanDarts recs2S 0).length) *
      (s2Scr + 16 ↦ ls.length) * (s2Scr + 17 ↦ innerFl)
    wr_set S2_arr := Assn.list (s2Scr + 18 + x.T.m + 6 * capE + 3 * x.T.m) ds *
      Assn.list (s2Scr + 18 + x.T.m + 6 * capE + 3 * x.T.m + 2 * capE + x.T.m + x.T.n) ls
    have hP : ∀ K MB s2 aVn aPn aPg aPo aPr lpe bex lnm pO fo3 s0 s1 s3 aA aEf lrp aVo loe aT aEm lC : Assn,
        (K * MB * s2 * S1_rest * aVn * aPn * aPg * (aPo * aPr * S2_arr) * lpe * bex * lnm * pO * fo3) *
        s0 * s1 * s3 * S2_hdr * aA * aEf * (lrp * aVo * loe * aT * aEm) * lC =
        (K * s0 * s1 * s2 * s3 * S1_rest * aT * aA * aEf * aEm * aVo * aVn * aPo * aPr * aPn * aPg) *
        (S2_hdr * loe * lrp * S2_arr * lpe * bex * MB) * (lnm * pO * lC) * fo3 := by
      intro K MB s2 aVn aPn aPg aPo aPr lpe bex lnm pO fo3 s0 s1 s3 aA aEf lrp aVo loe aT aEm lC
      have h1 : K * MB * s2 * S1_rest * aVn * aPn * aPg * (aPo * aPr * S2_arr) * lpe * bex * lnm * pO * fo3 =
          (K * s2 * S1_rest * aVn * aPo * aPr * aPn * aPg) * (S2_arr * lpe * bex * MB) * (lnm * pO) * fo3 := by ac_rfl
      have h2 : s0 * s1 * s3 * S2_hdr * aA * aEf * (lrp * aVo * loe * aT * aEm) * lC =
          (s0 * s1 * s3 * aT * aA * aEf * aEm * aVo) * (S2_hdr * loe * lrp) * lC := by ac_rfl
      rw [h1, show (K * s2 * S1_rest * aVn * aPo * aPr * aPn * aPg) * (S2_arr * lpe * bex * MB) * (lnm * pO) * fo3 *
          s0 * s1 * s3 * S2_hdr * aA * aEf * (lrp * aVo * loe * aT * aEm) * lC =
          ((K * s2 * S1_rest * aVn * aPo * aPr * aPn * aPg) * (S2_arr * lpe * bex * MB) * (lnm * pO) * fo3) *
          (s0 * s1 * s3 * S2_hdr * aA * aEf * (lrp * aVo * loe * aT * aEm) * lC) by simp only [mul_assoc],
        h2]
      ac_rfl
    simpa only [S1_rest, S2_hdr, S2_arr, mul_assoc] using
      hP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  rw [hS1, hmerge_R]
  have hle : _ ≤ (cylExtInputAssn tPtr omPtr aPtr x.T x.Ω_T x.A_pad *
      cylExtStage1OutAssn s1Scr x.T x.Ω_T x.A_pad mExt x.P_0 x.dOut x.evOut x.dIn x.evIn) *
      Assn.block s2Scr (cylExtStage2Space x.T.n x.T.m capE) *
      Assn.list outPtr R.encode *
      Assn.block (outPtr + R.encode.length) (outCap - R.encode.length) :=
    Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hcol) le_rfl)
      (Assn.free_le_block _ _)
  simpa only [mul_assoc] using hle

/-- All pure mathematical and length facts needed inside `cylExtStage2_meets`, factored out so
`cylExtStage2_meets` can keep all pure functions `local irreducible` during `sep_step`. -/
private lemma cylExtStage2_prep {w : ℕ} (x : CylStage2CoreData) (mExt : ℕ)
    (hS : (Society.mk x.T x.Ω_T).IsValid) (hΩ4 : 4 ≤ x.Ω_T.length)
    (hA_pad : x.A_pad.IsValid (padLoops x.T x.Ω_T x.pad) x.Ω_T x.d)
    (hPm_le : x.P_0.m ≤ mExt) (hmExt_le : mExt ≤ x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length)
    (hP0_props : CylP0Props x.T x.Ω_T x.d (unpadRimAnswer x.T.m x.pad x.A_pad)
      (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).length
      (fun i => (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).getD i 0)
      (fun u => (cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n).getD u 0) x.P_0)
    (hrims : ∃ hd_out : x.dOut < 2 * x.P_0.m, ∃ hd_in : x.dIn < 2 * x.P_0.m,
      let f_out : Fin x.P_0.toMap.F :=
        if x.evOut then ⟨2 * x.dOut, by dsimp [PosRot.toMap]; wr_omega⟩
        else ⟨2 * x.dOut + 1, by dsimp [PosRot.toMap]; wr_omega⟩
      let f_in : Fin x.P_0.toMap.F :=
        if x.evIn then ⟨2 * x.dIn, by dsimp [PosRot.toMap]; wr_omega⟩
        else ⟨2 * x.dIn + 1, by dsimp [PosRot.toMap]; wr_omega⟩
      x.P_0.toMap.faceLength f_out = x.Ω_T.length ∧
      (∀ i : Fin x.Ω_T.length,
        (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).getD
          (x.P_0.origin ((x.P_0.toMap.faceStep^[i.1] f_out).1 / 2)) 0 = x.Ω_T[i]) ∧
      x.P_0.toMap.faceLength f_in = (unpadRimAnswer x.T.m x.pad x.A_pad).rim.length ∧
      (∀ i : Fin (unpadRimAnswer x.T.m x.pad x.A_pad).rim.length,
        (cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n).getD
          (x.P_0.origin ((x.P_0.toMap.faceStep^[i.1] f_in).1 / 2)) 0 =
          (unpadRimAnswer x.T.m x.pad x.A_pad).rim[i]) ∧
      ¬ x.P_0.toMap.SameFace f_out f_in)
    (hTnW : x.T.n + 1 < 2 ^ w) :
    let ehLen := x.A_pad.insideEdges.length
    let ehFilt := x.A_pad.insideEdges.filter (· < x.T.m)
    let ehMark := markLtPrefix x.T.m x.A_pad.insideEdges ehLen
    let vOld := cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n
    let vNew := cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n
    let outCap := cylExtOutCap x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length x.A_pad.insideVerts.length ehLen
    let plan := cylPlan x.T ehMark vOld vNew vOld.length x.P_0
    let R := cylOutputRendition vOld.length (fun i => vOld.getD i 0) x.P_0 plan x.evOut x.dOut x.evIn x.dIn
      (unpadRimAnswer x.T.m x.pad x.A_pad)
    let recs2S := cylRecs2Sorted vOld.length x.P_0 (cylExtNonLoopGraph x.T ehMark vNew vOld.length)
    let origE := cylExtNonLoopIds x.T ehMark x.T.m
    let ds := diskParDarts x.P_0 vOld.length plan
    let ls := diskLoopDarts x.P_0 plan
    let P_fin := diskFinalRot x.P_0 vOld.length plan
    let nm := P_fin.toNodeMap (fun u => if u < vOld.length then some (vOld.getD u 0) else none)
    let innerFl := if x.evIn then 2 * PosRot.parEnter x.P_0.m ds x.dIn
                   else 2 * P_fin.prevDart (PosRot.parEnter x.P_0.m ds (x.P_0.nextDart x.dIn)) + 1
    let body := cylEmitCellsBody ⟨x.A_pad, ehFilt, innerFl, recs2S, vOld, origE, x.T, ehMark, x.P_0.m, x.P_0.m + ds.length⟩
    vOld.length ≤ x.T.n ∧ vNew.length = x.T.n ∧ ehMark.length = x.T.m ∧ ehFilt.length ≤ ehLen ∧
    origE.length ≤ x.T.m ∧ x.P_0.IsValid ∧ x.P_0.n = vOld.length ∧
    R.IsRendition ⟨x.T, x.Ω_T⟩ ∧ R.IsCylindrical ∧ R.DepthAtMost ⟨x.T, x.Ω_T⟩ x.d ∧
    (∀ d ∈ ds, d < 2 * x.P_0.m) ∧ (∀ l ∈ ls, l < 2 * x.P_0.m) ∧
    P_fin.IsValid ∧ P_fin.n = vOld.length ∧ P_fin.m = x.P_0.m + ds.length + ls.length ∧
    (∀ u < vOld.length, P_fin.rot.getD u [] = (x.P_0.rot.getD u []).flatMap (dartExpList x.P_0.m ds ls)) ∧
    ds = cylScanDarts (cylRecs2Sorted x.P_0.n x.P_0 (cylExtNonLoopGraph x.T ehMark vNew x.P_0.n)) 0 ++
      (List.range x.P_0.n).map (bufDart x.P_0) ∧
    ds.length = (cylScanDarts recs2S 0).length + x.P_0.n ∧
    ls.length = (cylLoopCellsEnc x.T ehMark (x.P_0.m + ds.length) x.T.m).2 ∧
    nm.encode.length = 1 + 16 * P_fin.m ∧
    R.encode.length = (2 + 16 * (x.P_0.m + ds.length + ls.length)) + (2 + body.length) ∧
    R.encode.length ≤ outCap ∧
    innerFl < 4 * P_fin.m ∧
    Uniform 3 (cylRecs2Sorted x.P_0.n x.P_0 (cylExtNonLoopGraph x.T ehMark vNew x.P_0.n)) ∧
    Uniform 3 recs2S ∧
    (∀ r ∈ recs2S, r.getD 0 0 < vOld.length ∧ r.getD 1 0 < vOld.length) ∧
    (∀ r ∈ recs2S, r.getD 2 0 % 3 ≠ 0 → r.getD 2 0 / 3 < origE.length) ∧
    (∀ d ∈ cylScanDarts (cylRecs2Sorted x.P_0.n x.P_0 (cylExtNonLoopGraph x.T ehMark vNew x.P_0.n)) 0, d < 2 * x.P_0.m) ∧
    (∀ j < x.T.m, ehMark.getD j 0 = 0 → (x.T.edges.getD j (0, 0)).1 ≠ (x.T.edges.getD j (0, 0)).2 →
      vNew.getD (x.T.edges.getD j (0, 0)).1 0 < x.P_0.n ∧ vNew.getD (x.T.edges.getD j (0, 0)).2 0 < x.P_0.n) ∧
    (∀ j < x.T.m, ehMark.getD j 0 = 0 → (x.T.edges.getD j (0, 0)).1 = (x.T.edges.getD j (0, 0)).2 →
      vNew.getD (x.T.edges.getD j (0, 0)).1 0 < x.P_0.n) ∧
    (∀ v ∈ vOld, v + 1 < 2 ^ w) ∧ x.dOut < 2 * x.P_0.m ∧ x.dIn < 2 * x.P_0.m ∧
    recs2S.length = (cylRecs2Sorted x.P_0.n x.P_0 (cylExtNonLoopGraph x.T ehMark vNew x.P_0.n)).length ∧
    (cylScanDarts recs2S 0).length = (cylScanDarts (cylRecs2Sorted x.P_0.n x.P_0 (cylExtNonLoopGraph x.T ehMark vNew x.P_0.n)) 0).length ∧
    ls.length = ((cylScanLoops x.T ehMark vNew x.T.m).map fun p => bufDart x.P_0 p.2).length := by
  dsimp only
  wr_set A := unpadRimAnswer x.T.m x.pad x.A_pad
  wr_set ehLen := x.A_pad.insideEdges.length
  wr_set ehFilt := x.A_pad.insideEdges.filter (· < x.T.m)
  wr_set ehMark := markLtPrefix x.T.m x.A_pad.insideEdges ehLen
  wr_set vOld := cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n
  wr_set vNew := cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n
  wr_set capE := x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length
  wr_set outCap := cylExtOutCap x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length x.A_pad.insideVerts.length ehLen
  have ⟨hvo_le, hvn_len, hehL, hP0, hP0n, hR_rend, hR_cyl, hR_dep, hds_lt, hls_lt,
      hPfin_val, hPfin_n, hPfin_m, hPfin_rot, hR_enc_le, hds_eq, hc2_lt, hCext_lt, hloop_lt, hovW, hd_out, hd_in⟩ :=
    cylS2Core_math_facts (w := w) x hS hΩ4 hA_pad hP0_props hrims hTnW
  wr_set plan := cylPlan x.T ehMark vOld vNew vOld.length x.P_0
  wr_set R := cylOutputRendition vOld.length (fun i => vOld.getD i 0) x.P_0 plan x.evOut x.dOut x.evIn x.dIn A
  wr_set recs2S := cylRecs2Sorted vOld.length x.P_0 (cylExtNonLoopGraph x.T ehMark vNew vOld.length)
  wr_set origE := cylExtNonLoopIds x.T ehMark x.T.m
  wr_set ds := diskParDarts x.P_0 vOld.length plan
  wr_set ls := diskLoopDarts x.P_0 plan
  wr_set P_fin := diskFinalRot x.P_0 vOld.length plan
  wr_set nm := P_fin.toNodeMap (fun u => if u < vOld.length then some (vOld.getD u 0) else none)
  wr_set innerFl := if x.evIn then 2 * PosRot.parEnter x.P_0.m ds x.dIn
                    else 2 * P_fin.prevDart (PosRot.parEnter x.P_0.m ds (x.P_0.nextDart x.dIn)) + 1
  wr_set body := cylEmitCellsBody ⟨x.A_pad, ehFilt, innerFl, recs2S, vOld, origE, x.T, ehMark, x.P_0.m, x.P_0.m + ds.length⟩
  have hfl_le : ehFilt.length ≤ ehLen := List.length_filter_le ..
  have horigE_le : origE.length ≤ x.T.m := cylExtNonLoopIds_length_le ..
  have ⟨_, hraw_keys, hraw_tag, hs_U, hp2, _, _⟩ := cylRecs2_props hP0 hCext_lt
  have hds_v : ds = cylScanDarts recs2S 0 ++ (List.range vOld.length).map (bufDart x.P_0) := by
    rw [← hP0n]; exact hds_eq
  have hds_eq' : ds = cylScanDarts (cylRecs2Sorted x.P_0.n x.P_0 (cylExtNonLoopGraph x.T ehMark vNew x.P_0.n)) 0 ++
      (List.range x.P_0.n).map (bufDart x.P_0) := by rw [hP0n]; exact hds_v
  have hds_len : ds.length = (cylScanDarts recs2S 0).length + x.P_0.n := by rw [hds_eq, hP0n]; simp
  have hls_len_eq : ls.length = (cylLoopCellsEnc x.T ehMark (x.P_0.m + ds.length) x.T.m).2 := by
    unfold ls diskLoopDarts; dsimp only [plan, cylPlan]
    rw [List.length_map, cylLoopCellsEnc_cnt_eq x.T ehMark vNew]
  have hR_eq := cylOutputRendition_encode_eq x.T ehMark vOld vNew x.P_0 x.evOut x.dOut x.evIn x.dIn x.A_pad x.pad
  dsimp only at hR_eq; rw [← hds_v] at hR_eq
  have hnm_len : nm.encode.length = 1 + 16 * P_fin.m := posRot_toNodeMap_encode_length ..
  have hR_len : R.encode.length = (2 + 16 * (x.P_0.m + ds.length + ls.length)) + (2 + body.length) := by
    have h1 := congrArg List.length hR_eq
    simp only [List.length_append, List.length_cons, List.length_nil] at h1
    change R.encode.length = nm.encode.length + 1 + (body.length + 1 + 1) at h1
    rw [hnm_len, hPfin_m] at h1; wr_omega
  have hR_le_out : R.encode.length ≤ outCap := by
    have hA_ie : A.insideEdges.length ≤ ehLen := List.length_filter_le ..
    have hA_r : A.rim.length = x.A_pad.rim.length := rfl
    have hA_w : A.insideVerts.length = x.A_pad.insideVerts.length := rfl
    have h1 : R.encode.length ≤ 1 + 16 * (x.P_0.m + vOld.length + 2 * x.T.m) + 10 * x.T.m +
        A.rim.length + A.insideVerts.length + A.insideEdges.length + 10 := hR_enc_le
    have h2 : outCap = 16 * capE + 16 * x.T.n + 42 * x.T.m +
        x.A_pad.rim.length + x.A_pad.insideVerts.length + ehLen + 12 := by
      unfold outCap cylExtOutCap; dsimp only [capE]; wr_omega
    wr_linarith only [h1, h2, hA_ie, hA_r, hA_w, hPm_le, hmExt_le, hvo_le]
  have hfl_in_lt : innerFl < 4 * P_fin.m := cylInnerFl_lt hP0 hPfin_val hPfin_m hds_lt hd_in
  have hrecEq' : recs2S = cylRecs2Sorted x.P_0.n x.P_0 (cylExtNonLoopGraph x.T ehMark vNew x.P_0.n) := by
    dsimp only [recs2S]; rw [hP0n]
  refine ⟨hvo_le, hvn_len, hehL, hfl_le, horigE_le, hP0, hP0n, hR_rend, hR_cyl, hR_dep, hds_lt, hls_lt,
    hPfin_val, hPfin_n, hPfin_m, hPfin_rot, hds_eq', hds_len, hls_len_eq, hnm_len, hR_len, hR_le_out,
    hfl_in_lt, hs_U, ?_, ?_, ?_, ?_, hCext_lt, hloop_lt, hovW, hd_out, hd_in, ?_, ?_, rfl⟩
  · rw [hrecEq']; exact hs_U
  · intro r hr; rw [hrecEq'] at hr; rw [← hP0n]; exact hraw_keys r (hp2.subset hr)
  · intro r hr hne; rw [hrecEq'] at hr
    rw [length_cylExtNonLoopIds_eq x.T ehMark vNew x.T.m]; exact hraw_tag r (hp2.subset hr) hne
  · rw [← hrecEq']; exact hc2_lt
  · rw [hrecEq']
  · rw [hrecEq']

attribute [local irreducible] cylS2FrameInit cylS2FrameA cylS2FrameB cylS2FrameC
  cylS2Ptrs1 cylS2Ptrs2 cylEmitCellsBody
  cylRecs2Sorted cylScanDarts diskParDarts diskLoopDarts diskFinalRot
  cylPlan cylOutputRendition cylExtNonLoopGraph cylExtNonLoopIds cylScanLoops
  cylCompactOld cylCompactNew markLtPrefix

private lemma cylExtStage2_stepB {w : ℕ} {p : Program} {runBP : ℕ}
    (hrunB : Meets w p runBP ((cylExtS2RunBSpec w).withCost fun x _ =>
      250 * x.P_0.n + 3800 * x.P_0.m + 2400 * x.ds.length + 2000 * x.ls.length + 2750))
    {frameB : Assn} {y : CylS2RunBData}
    {tPtr aPtr omPtr s1Scr s2Scr outPtr uVal : ℕ} {nextStmt : Stmt} {c : ℤ}
    {postFn : Outcome → Regs → Assn}
    (hP0 : y.P_0.IsValid) (hPfin : y.P_fin.IsValid)
    (hP0n : y.P_0.n = y.vOld.length) (hPfinN : y.P_fin.n = y.P_0.n)
    (hPfinM : y.P_fin.m = y.P_0.m + y.ds.length + y.ls.length)
    (hdsL : y.ds.length = y.nC2 + y.P_0.n)
    (hdOut_lt : y.dOut < 2 * y.P_0.m) (hdIn_lt : y.dIn < 2 * y.P_0.m)
    (hds : ∀ d ∈ y.ds, d < 2 * y.P_0.m) (hls : ∀ d ∈ y.ls, d < 2 * y.P_0.m)
    (hrot : ∀ u < y.P_0.n, y.P_fin.rot.getD u [] =
      (y.P_0.rot.getD u []).flatMap (dartExpList y.P_0.m y.ds y.ls))
    (hovW : ∀ v ∈ y.vOld, v + 1 < 2 ^ w)
    (hs1Fit : s1Scr + 6 < 2 ^ w) (hs2Fit : s2Scr + 18 < 2 ^ w)
    (hpO : s1Scr + 8 + cylExtPrepSpace y.tN y.tM y.omLen y.cLen y.ehLen + 2 * y.mExt + y.P_0.n + 1 < 2 ^ w)
    (hpR : s1Scr + 8 + cylExtPrepSpace y.tN y.tM y.omLen y.cLen y.ehLen + 2 * y.mExt + y.P_0.n + 1 + 2 * y.P_0.m < 2 ^ w)
    (hpN : s1Scr + 8 + cylExtPrepSpace y.tN y.tM y.omLen y.cLen y.ehLen + 2 * y.mExt + y.P_0.n + 1 + 2 * y.mExt + 2 * y.P_0.m < 2 ^ w)
    (hovFit : s1Scr + 8 + y.ehLen + y.tM + y.P_0.n < 2 ^ w)
    (hdsFit : s2Scr + 18 + y.tM + 6 * y.capE + 3 * y.tM + y.ds.length < 2 ^ w)
    (hlsFit : s2Scr + 18 + y.tM + 6 * y.capE + 3 * y.tM + 2 * y.capE + y.tM + y.tN + y.ls.length < 2 ^ w)
    (hparE : s2Scr + 18 + y.tM + 6 * y.capE + 3 * y.tM + 2 * y.capE + y.tM + y.tN + y.tM + 2 * y.P_0.m < 2 ^ w)
    (hexpFit : s2Scr + 18 + y.tM + 6 * y.capE + 3 * y.tM + 2 * y.capE + y.tM + y.tN + y.tM + 2 * y.capE +
      cylExtRecs2ScrSpace y.tN y.capE y.tM + diskExpandSpace y.P_0.n y.P_0.m y.ds.length y.ls.length < 2 ^ w)
    (houtFit : outPtr + (2 + 16 * (y.P_0.m + y.ds.length + y.ls.length)) + 1 < 2 ^ w)
    (h4mP : 4 * (y.P_0.m + y.ds.length + y.ls.length) + 4 < 2 ^ w)
    (hw9 : 9 < 2 ^ w)
    (hCont : ∀ cntPtr (c' : ℤ),
      cntPtr = outPtr + (y.P_fin.toNodeMap fun u => if u < y.P_0.n then some (y.vOld.getD u 0) else none).encode.length + 1 →
      c - (250 * y.P_0.n + 3800 * y.P_0.m + 2400 * y.ds.length + 2000 * y.ls.length + 2760 : ℕ) ≤ c' →
      SE w p ["tPtr", "aPtr", "omPtr", "omLen", "s1Scr", "s2Scr", "outPtr", "u", "cntPtr", "endP"]
        [tPtr, aPtr, omPtr, y.omLen, s1Scr, s2Scr, outPtr, uVal, cntPtr, 0] c'
        [frameB,
         (s1Scr + 1 ↦ y.P_0.n), (s1Scr + 3 ↦ y.P_0.m),
         (s1Scr + 4 ↦ 2 * y.dOut + y.evOut.toNat), (s1Scr + 5 ↦ 2 * y.dIn + y.evIn.toNat),
         Assn.list s2Scr (cylS2Ptrs1 s1Scr y.tN y.tM y.omLen y.cLen y.ehLen y.P_0.n y.mExt),
         Assn.list (s2Scr + 7) (cylS2Ptrs2 s2Scr y.tN y.tM y.capE),
         (s2Scr + 15 ↦ y.nC2), (s2Scr + 16 ↦ y.ls.length),
         (s2Scr + 17 ↦ if y.evIn then 2 * PosRot.parEnter y.P_0.m y.ds y.dIn
           else 2 * y.P_fin.prevDart (PosRot.parEnter y.P_0.m y.ds (y.P_0.nextDart y.dIn)) + 1),
         cylExpRoA (s1Scr + 8 + cylExtPrepSpace y.tN y.tM y.omLen y.cLen y.ehLen + 2 * y.mExt)
           (s1Scr + 8 + cylExtPrepSpace y.tN y.tM y.omLen y.cLen y.ehLen + 2 * y.mExt + y.P_0.n + 1)
           (s2Scr + 18 + y.tM + 6 * y.capE + 3 * y.tM)
           (s2Scr + 18 + y.tM + 6 * y.capE + 3 * y.tM + 2 * y.capE + y.tM + y.tN) y.P_0 y.ds y.ls,
         cylExpRoB (s1Scr + 8 + cylExtPrepSpace y.tN y.tM y.omLen y.cLen y.ehLen + 2 * y.mExt + y.P_0.n + 1 + 2 * y.mExt)
           (s1Scr + 8 + y.ehLen + y.tM)
           (s2Scr + 18 + y.tM + 6 * y.capE + 3 * y.tM + 2 * y.capE + y.tM + y.tN + y.tM) y.P_0 y.vOld y.ds,
         Assn.block (s2Scr + 18 + y.tM + 6 * y.capE + 3 * y.tM + 2 * y.capE + y.tM + y.tN + y.tM + 2 * y.capE +
           cylExtRecs2ScrSpace y.tN y.capE y.tM) (diskExpandSpace y.P_0.n y.P_0.m y.ds.length y.ls.length),
         Assn.list outPtr (y.P_fin.toNodeMap fun u => if u < y.P_0.n then some (y.vOld.getD u 0) else none).encode,
         (outPtr + (y.P_fin.toNodeMap fun u => if u < y.P_0.n then some (y.vOld.getD u 0) else none).encode.length ↦
           if y.evOut then 2 * PosRot.parEnter y.P_0.m y.ds y.dOut
           else 2 * y.P_fin.prevDart (PosRot.parEnter y.P_0.m y.ds (y.P_0.nextDart y.dOut)) + 1)]
        nextStmt postFn) :
    SE w p ["tPtr", "aPtr", "omPtr", "omLen", "s1Scr", "s2Scr", "outPtr", "u", "cntPtr", "endP"]
      [tPtr, aPtr, omPtr, y.omLen, s1Scr, s2Scr, outPtr, uVal, 0, 0] c
      [frameB,
       (s1Scr + 1 ↦ y.P_0.n), (s1Scr + 3 ↦ y.P_0.m),
       (s1Scr + 4 ↦ 2 * y.dOut + y.evOut.toNat), (s1Scr + 5 ↦ 2 * y.dIn + y.evIn.toNat),
       Assn.list s2Scr (cylS2Ptrs1 s1Scr y.tN y.tM y.omLen y.cLen y.ehLen y.P_0.n y.mExt),
       Assn.list (s2Scr + 7) (cylS2Ptrs2 s2Scr y.tN y.tM y.capE),
       (s2Scr + 15 ↦ y.nC2), (s2Scr + 16 ↦ y.ls.length), (s2Scr + 17 ↦ 0),
       cylExpRoA (s1Scr + 8 + cylExtPrepSpace y.tN y.tM y.omLen y.cLen y.ehLen + 2 * y.mExt)
         (s1Scr + 8 + cylExtPrepSpace y.tN y.tM y.omLen y.cLen y.ehLen + 2 * y.mExt + y.P_0.n + 1)
         (s2Scr + 18 + y.tM + 6 * y.capE + 3 * y.tM)
         (s2Scr + 18 + y.tM + 6 * y.capE + 3 * y.tM + 2 * y.capE + y.tM + y.tN) y.P_0 y.ds y.ls,
       cylExpRoB (s1Scr + 8 + cylExtPrepSpace y.tN y.tM y.omLen y.cLen y.ehLen + 2 * y.mExt + y.P_0.n + 1 + 2 * y.mExt)
         (s1Scr + 8 + y.ehLen + y.tM)
         (s2Scr + 18 + y.tM + 6 * y.capE + 3 * y.tM + 2 * y.capE + y.tM + y.tN + y.tM) y.P_0 y.vOld y.ds,
       Assn.free (s2Scr + 18 + y.tM + 6 * y.capE + 3 * y.tM + 2 * y.capE + y.tM + y.tN + y.tM + 2 * y.capE +
         cylExtRecs2ScrSpace y.tN y.capE y.tM) (diskExpandSpace y.P_0.n y.P_0.m y.ds.length y.ls.length),
       Assn.free outPtr (2 + 16 * (y.P_0.m + y.ds.length + y.ls.length))]
      (Stmt.seq (Stmt.call 8 runBP [Expr.reg 4, Expr.reg 5, Expr.reg 6]) nextStmt) postFn := by
  sep_step from y
  exact hCont cntPtr _ (by wr_omega) (by wr_omega)

private lemma cylExtStage2_stepC {w : ℕ} {p : Program} {runCP : ℕ}
    (hrunC : Meets w p runCP ((cylExtS2RunCSpec w).withCost fun x _ =>
      40 * (x.A_pad.rim.length + x.A_pad.insideVerts.length + x.ehFilt.length) +
        220 * x.recs2.length + 210 * x.T.m + 600))
    {frameC : Assn} {y : CylS2RunCData}
    {tPtr aPtr omPtr s1Scr s2Scr outPtr uVal cntPtr : ℕ} {c : ℤ}
    {postFn : Outcome → Regs → Assn}
    (hT : y.T.IsValid) (hehL : y.ehMark.length = y.T.m) (hU : Uniform 3 y.recs2)
    (hnC10 : y.nC10 = (cylLoopCellsEnc y.T y.ehMark (y.m0 + (cylScanDarts y.recs2 0).length + y.vOld.length) y.T.m).2)
    (hkeys : ∀ r ∈ y.recs2, r.getD 0 0 < y.vOld.length ∧ r.getD 1 0 < y.vOld.length)
    (htagE : ∀ r ∈ y.recs2, r.getD 2 0 % 3 ≠ 0 → r.getD 2 0 / 3 < y.origE.length)
    (hs1Fit : s1Scr + 8 + y.ehFilt.length < 2 ^ w) (hs2Fit : s2Scr + 18 < 2 ^ w)
    (haFit : aPtr + y.A_pad.encode.length < 2 ^ w)
    (hrp : s2Scr + 18 + y.T.m + 3 * y.recs2.length + 3 < 2 ^ w)
    (hov : s1Scr + 8 + y.A_pad.insideEdges.length + y.T.m + y.vOld.length < 2 ^ w)
    (hoe : s2Scr + 18 + y.origE.length < 2 ^ w)
    (htFit : tPtr + y.T.encode.length < 2 ^ w)
    (hehFit : s1Scr + 8 + y.A_pad.insideEdges.length + y.T.m < 2 ^ w)
    (hcntFit : cntPtr + 2 + (cylEmitCellsBody ⟨y.A_pad, y.ehFilt, y.fIn, y.recs2, y.vOld, y.origE, y.T, y.ehMark, y.m0,
      y.m0 + (cylScanDarts y.recs2 0).length + y.vOld.length⟩).length + 1 < 2 ^ w)
    (h4m0 : 4 * (y.m0 + y.recs2.length) + 4 < 2 ^ w)
    (h4m1 : 4 * (y.m0 + (cylScanDarts y.recs2 0).length + y.vOld.length + y.T.m) + 4 < 2 ^ w)
    (hnC : 1 + (cylScanDarts y.recs2 0).length + y.nC10 < 2 ^ w)
    (_hfIn : y.fIn < 2 ^ w) (hw9 : 9 < 2 ^ w)
    (hRet : ∀ endP (c' : ℤ),
      endP = cntPtr + 2 + (cylEmitCellsBody ⟨y.A_pad, y.ehFilt, y.fIn, y.recs2, y.vOld, y.origE, y.T, y.ehMark, y.m0,
        y.m0 + (cylScanDarts y.recs2 0).length + y.vOld.length⟩).length →
      c - (40 * (y.A_pad.rim.length + y.A_pad.insideVerts.length + y.ehFilt.length) +
        220 * y.recs2.length + 210 * y.T.m + 610 : ℕ) ≤ c' →
      SE w p ["tPtr", "aPtr", "omPtr", "omLen", "s1Scr", "s2Scr", "outPtr", "u", "cntPtr", "endP"]
        [tPtr, aPtr, omPtr, y.omLen, s1Scr, s2Scr, outPtr, uVal, cntPtr, endP] c'
        [frameC,
         (s1Scr ↦ y.ehFilt.length), (s1Scr + 1 ↦ y.vOld.length), (s1Scr + 3 ↦ y.m0),
         Assn.list s2Scr (cylS2Ptrs1 s1Scr y.tN y.T.m y.omLen y.A_pad.rim.length y.A_pad.insideEdges.length y.vOld.length y.mExt),
         Assn.list (s2Scr + 7) (cylS2Ptrs2 s2Scr y.tN y.T.m y.capE),
         (s2Scr + 14 ↦ y.recs2.length), (s2Scr + 15 ↦ (cylScanDarts y.recs2 0).length),
         (s2Scr + 16 ↦ y.nC10), (s2Scr + 17 ↦ y.fIn),
         Assn.list aPtr y.A_pad.encode, Assn.list (s1Scr + 8) y.ehFilt,
         cylDigLoopRoAssn (s2Scr + 18 + y.T.m) (s1Scr + 8 + y.A_pad.insideEdges.length + y.T.m)
           (s2Scr + 18) tPtr (s1Scr + 8 + y.A_pad.insideEdges.length) y.recs2 y.vOld y.origE y.T y.ehMark,
         Assn.list cntPtr ((1 + (cylScanDarts y.recs2 0).length + y.nC10) ::
           cylEmitCellsBody ⟨y.A_pad, y.ehFilt, y.fIn, y.recs2, y.vOld, y.origE, y.T, y.ehMark, y.m0,
             y.m0 + (cylScanDarts y.recs2 0).length + y.vOld.length⟩ ++ [0])]
        (Stmt.ret (Expr.reg 9)) postFn) :
    SE w p ["tPtr", "aPtr", "omPtr", "omLen", "s1Scr", "s2Scr", "outPtr", "u", "cntPtr", "endP"]
      [tPtr, aPtr, omPtr, y.omLen, s1Scr, s2Scr, outPtr, uVal, cntPtr, 0] c
      [frameC,
       (s1Scr ↦ y.ehFilt.length), (s1Scr + 1 ↦ y.vOld.length), (s1Scr + 3 ↦ y.m0),
       Assn.list s2Scr (cylS2Ptrs1 s1Scr y.tN y.T.m y.omLen y.A_pad.rim.length y.A_pad.insideEdges.length y.vOld.length y.mExt),
       Assn.list (s2Scr + 7) (cylS2Ptrs2 s2Scr y.tN y.T.m y.capE),
       (s2Scr + 14 ↦ y.recs2.length), (s2Scr + 15 ↦ (cylScanDarts y.recs2 0).length),
       (s2Scr + 16 ↦ y.nC10), (s2Scr + 17 ↦ y.fIn),
       Assn.list aPtr y.A_pad.encode, Assn.list (s1Scr + 8) y.ehFilt,
       cylDigLoopRoAssn (s2Scr + 18 + y.T.m) (s1Scr + 8 + y.A_pad.insideEdges.length + y.T.m)
         (s2Scr + 18) tPtr (s1Scr + 8 + y.A_pad.insideEdges.length) y.recs2 y.vOld y.origE y.T y.ehMark,
       Assn.free cntPtr (2 + (cylEmitCellsBody ⟨y.A_pad, y.ehFilt, y.fIn, y.recs2, y.vOld, y.origE, y.T, y.ehMark, y.m0,
         y.m0 + (cylScanDarts y.recs2 0).length + y.vOld.length⟩).length)]
      (Stmt.seq (Stmt.call 9 runCP [Expr.reg 0, Expr.reg 1, Expr.reg 4, Expr.reg 5, Expr.reg 8])
        (Stmt.ret (Expr.reg 9))) postFn := by
  sep_step from y
  exact hRet endP _ (by wr_omega) (by wr_omega)

theorem cylExtStage2_meets {w : ℕ} {p : Program} {f initAP initBP runAP runBP runCP : ℕ}
    (hp : p.procs[f]? = some (cylExtStage2 initAP initBP runAP runBP runCP))
    (hinitA : Meets w p initAP ((cylExtS2InitASpec w).withCost fun _ _ => 220))
    (hinitB : Meets w p initBP ((cylExtS2InitBSpec w).withCost fun _ _ => 180))
    (hrunA : Meets w p runAP ((cylExtS2RunASpec w).withCost fun x _ =>
      400 * x.2.2.2.1.n + 2300 * x.2.2.2.1.m + 1350 * x.1.m + 1850))
    (hrunB : Meets w p runBP ((cylExtS2RunBSpec w).withCost fun x _ =>
      250 * x.P_0.n + 3800 * x.P_0.m + 2400 * x.ds.length + 2000 * x.ls.length + 2750))
    (hrunC : Meets w p runCP ((cylExtS2RunCSpec w).withCost fun x _ =>
      40 * (x.A_pad.rim.length + x.A_pad.insideVerts.length + x.ehFilt.length) +
        220 * x.recs2.length + 210 * x.T.m + 600)) :
    Meets w p f ((cylExtStage2Spec w).withCost fun xm _ =>
      let x := xm.1
      let capE := x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length
      3200 * x.T.n + 11500 * capE + 6300 * x.T.m +
        40 * (x.A_pad.rim.length + x.A_pad.insideVerts.length + x.A_pad.insideEdges.length) + 6200) := by
  sep_enter ⟨x, mExt⟩ with
    hS hΩ4 hA_pad hPm_le hmExt_le hP0_props hrims htFit haFit homFit hs1Fit hs2Fit houtFit hcap hw9
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (cylExtStage2Spec w).post (x, mExt) [tPtr, aPtr, omPtr, x.Ω_T.length, s1Scr, s2Scr, outPtr] o.value) = postFn
  let ehLen := x.A_pad.insideEdges.length
  let ehFilt := x.A_pad.insideEdges.filter (· < x.T.m)
  let ehMark := markLtPrefix x.T.m x.A_pad.insideEdges ehLen
  let vOld := cylCompactOld (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n
  let vNew := cylCompactNew (extMarksList x.T.n x.A_pad.insideVerts x.A_pad.rim) x.T.n x.T.n
  let capE := x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length
  let plan := cylPlan x.T ehMark vOld vNew vOld.length x.P_0
  let ds := diskParDarts x.P_0 vOld.length plan
  let ls := diskLoopDarts x.P_0 plan
  let P_fin := diskFinalRot x.P_0 vOld.length plan
  let recs2S := cylRecs2Sorted vOld.length x.P_0 (cylExtNonLoopGraph x.T ehMark vNew vOld.length)
  let origE := cylExtNonLoopIds x.T ehMark x.T.m
  let nm := P_fin.toNodeMap (fun u => if u < vOld.length then some (vOld.getD u 0) else none)
  let innerFl := if x.evIn then 2 * PosRot.parEnter x.P_0.m ds x.dIn
                 else 2 * P_fin.prevDart (PosRot.parEnter x.P_0.m ds (x.P_0.nextDart x.dIn)) + 1
  have ⟨hvo_le, hvn_len, hehL, hfl_le, horigE_le, hP0, hP0n, hR_rend, hR_cyl, hR_dep, hds_lt, hls_lt,
      hPfin_val, hPfin_n, hPfin_m, hPfin_rot, hds_eq', hds_len, hls_len_eq, hnm_len, hR_len, hR_le_out,
      hfl_in_lt, hs_U, hs_U', hrecs_keys, hrecs_tag, hc2_lt', hCext_lt, hloop_lt, hovW, hd_out, hd_in,
      hrecLenEq, hc2LenEq, hlsLenEq⟩ :=
    cylExtStage2_prep (w := w) x mExt hS hΩ4 hA_pad hPm_le hmExt_le hP0_props hrims (by wr_omega)
  have hs1_u : s1Scr + (8 + (ehLen + x.T.m + 3 * x.T.n + (2 + 2 * x.T.m + 4 * x.Ω_T.length + 4 * x.A_pad.rim.length)) +
      (2 * x.T.n + 11 * capE + 5) +
      ((x.T.n + 3 + 4 * capE) + (2 + 3 * capE + (x.T.n + 2)) + (x.T.n + 3 + 4 * capE) + 64 * (x.T.n + 2 + capE + 2)) +
      2 * capE) < 2 ^ w := hs1Fit
  have hs2_u : s2Scr + (18 + x.T.m + (6 * capE + 3 * x.T.m) + (2 * capE + x.T.m + x.T.n) + x.T.m + 2 * capE +
      (2 + 5 * x.T.m + 6 * capE + x.T.n) + (x.T.n + 14 * capE + 14 * (2 * capE + x.T.m + x.T.n) + 11 * x.T.m + 4)) + 4 < 2 ^ w := hs2Fit
  have hprep_eq : cylExtPrepSpace x.T.n x.T.m x.Ω_T.length x.A_pad.rim.length ehLen =
      ehLen + x.T.m + 3 * x.T.n + (2 + 2 * x.T.m + 4 * x.Ω_T.length + 4 * x.A_pad.rim.length) := rfl
  have hrc_eq : cylExtRecs2ScrSpace x.T.n capE x.T.m = 2 + 5 * x.T.m + 6 * capE + x.T.n := rfl
  sep_apply (cylS2_enter_init tPtr aPtr omPtr s1Scr s2Scr outPtr x mExt)
  sep_step from (x.T, x.Ω_T, x.A_pad, vOld.length, mExt) -- u := initAP(...)
  sep_step from (x.T, x.Ω_T, x.A_pad) -- u := initBP(...)
  sep_apply (cylS2_init_to_A (tPtr := tPtr) (aPtr := aPtr) (omPtr := omPtr) (s1Scr := s1Scr)
    (s2Scr := s2Scr) (outPtr := outPtr) hP0n)
  sep_step from (x.T, ehMark, vNew, x.P_0, x.T.n, capE, x.Ω_T.length, x.A_pad.rim.length, ehLen, mExt)
    with h2_le hc2_le hls_le -- u := runAP(...)
  have hds_le_cap : ds.length ≤ 2 * capE + x.T.m + x.T.n := by
    dsimp only [ds, plan, ehMark, vOld, vNew, ehLen, capE] at h2_le hc2_le ⊢
    rw [hds_len, hc2LenEq]; wr_omega
  have hls_le_tM : ls.length ≤ x.T.m := by
    dsimp only [ls, plan, ehMark, vOld, vNew, ehLen] at hls_le ⊢
    rw [hlsLenEq]; exact hls_le
  have hrec2_le : recs2S.length ≤ 2 * capE + x.T.m := by
    dsimp only [recs2S, ehMark, vOld, vNew, ehLen, capE] at h2_le ⊢
    rw [hrecLenEq]; wr_omega
  have hscan2_le : (cylScanDarts recs2S 0).length ≤ 2 * capE + x.T.m := by
    dsimp only [recs2S, ehMark, vOld, vNew, ehLen, capE] at h2_le hc2_le ⊢
    rw [hc2LenEq]; wr_omega
  have hexp_le : diskExpandSpace x.P_0.n x.P_0.m ds.length ls.length ≤
      diskExpandSpace x.T.n capE (2 * capE + x.T.m + x.T.n) x.T.m := by
    unfold diskExpandSpace; wr_omega
  have hexp_u : diskExpandSpace x.T.n capE (2 * capE + x.T.m + x.T.n) x.T.m =
      x.T.n + 14 * capE + 14 * (2 * capE + x.T.m + x.T.n) + 11 * x.T.m + 4 := rfl
  have hnm_plus1 : nm.encode.length + 1 = 2 + 16 * (x.P_0.m + ds.length + ls.length) := by
    dsimp only [nm, P_fin, ds, ls, plan, ehMark, vOld, vNew, ehLen]
    rw [hnm_len, hPfin_m]; wr_omega
  have hout_nm : outPtr + (2 + 16 * (x.P_0.m + ds.length + ls.length)) + 1 < 2 ^ w := by
    have h1 := hR_len; have h2 := hR_le_out; have h3 := hPfin_m
    dsimp only [ds, ls, plan, ehMark, vOld, vNew, ehLen] at *; wr_omega
  sep_apply (cylS2_A_to_B (tPtr := tPtr) (aPtr := aPtr) (omPtr := omPtr) (s1Scr := s1Scr)
    (s2Scr := s2Scr) (outPtr := outPtr) hP0n hds_eq' hnm_plus1 hexp_le hR_len hR_le_out)
  let rbData : CylS2RunBData := ⟨x.P_0, ds, ls, P_fin, vOld, x.dOut, x.evOut, x.dIn, x.evIn,
    x.T.n, x.T.m, capE, x.Ω_T.length, x.A_pad.rim.length, ehLen, mExt, (cylScanDarts recs2S 0).length⟩
  refine cylExtStage2_stepB hrunB (y := rbData) hP0 hPfin_val hP0n
    (by dsimp only [rbData]; rw [hPfin_n, ← hP0n]) hPfin_m
    (by dsimp only [rbData, ds, plan, recs2S, ehMark, vOld, vNew, ehLen]; rw [hds_len, hP0n])
    hd_out hd_in hds_lt hls_lt
    (by intro u hu; dsimp only [rbData] at hu ⊢; rw [hP0n] at hu; exact hPfin_rot u hu) hovW
    (by wr_omega) (by wr_omega)
    (by dsimp only [rbData]; wr_omega) (by dsimp only [rbData]; wr_omega)
    (by dsimp only [rbData]; wr_omega) (by dsimp only [rbData]; wr_omega)
    (by dsimp only [rbData]; wr_omega) (by dsimp only [rbData]; wr_omega)
    (by dsimp only [rbData]; wr_omega) (by dsimp only [rbData]; wr_omega)
    hout_nm (by dsimp only [rbData]; wr_omega) hw9 ?_
  · intro cntPtr c1 hcntPtr hc1
    sep_apply (cylS2_B_to_C (tPtr := tPtr) (aPtr := aPtr) (omPtr := omPtr) (s1Scr := s1Scr)
      (s2Scr := s2Scr) (outPtr := outPtr) hP0n)
    have hcnt_eq : cntPtr = outPtr + nm.encode.length + 1 := by
      dsimp only [rbData, nm, P_fin, plan, ehMark, vOld, vNew, ehLen] at hcntPtr ⊢
      rw [hcntPtr, hP0n]
    rw [hcnt_eq]
    have hm1_eq : x.P_0.m + (cylScanDarts recs2S 0).length + vOld.length = x.P_0.m + ds.length := by
      dsimp only [recs2S, ds, plan, ehMark, vOld, vNew, ehLen]; rw [hds_len]; wr_omega
    sep_apply (congrArg (fun m => Assn.free (outPtr + nm.encode.length + 1)
      (2 + (cylEmitCellsBody ⟨x.A_pad, ehFilt, innerFl, recs2S, vOld, origE, x.T, ehMark, x.P_0.m, m⟩).length)) hm1_eq.symm)
    let rcData : CylS2RunCData := ⟨x.A_pad, ehFilt, innerFl, recs2S, vOld, origE, x.T, ehMark,
      x.P_0.m, x.T.n, capE, x.Ω_T.length, mExt, ls.length⟩
    refine cylExtStage2_stepC hrunC (y := rcData) hS.1 hehL hs_U'
      (by dsimp only [rcData]; rw [hm1_eq]; exact hls_len_eq)
      hrecs_keys hrecs_tag
      (by dsimp only [rcData, ehFilt]; wr_omega) (by wr_omega) haFit
      (by dsimp only [rcData]; wr_omega) (by dsimp only [rcData]; wr_omega)
      (by dsimp only [rcData, origE, ehMark, ehLen]; wr_omega) htFit (by dsimp only [rcData]; wr_omega)
      (by dsimp only [rcData]; rw [hm1_eq]; have := hR_len; have := hR_le_out; have := hnm_len; dsimp only [nm, P_fin, ds, plan, ehMark, vOld, vNew, ehLen, ehFilt, innerFl, recs2S, origE] at *; wr_omega)
      (by dsimp only [rcData]; wr_omega) (by dsimp only [rcData]; wr_omega)
      (by dsimp only [rcData]; wr_omega)
      (by dsimp only [rcData]; have := hfl_in_lt; have := hPfin_m; dsimp only [innerFl, P_fin, ds, ls, plan, ehMark, vOld, vNew, ehLen] at *; wr_omega)
      hw9 ?_
    · intro endP c2 hendP hc2
      sep_apply (cylS2_C_to_exit (tPtr := tPtr) (aPtr := aPtr) (omPtr := omPtr) (s1Scr := s1Scr)
        (s2Scr := s2Scr) (outPtr := outPtr) hvo_le (by wr_omega) hP0n h2_le hc2_le hls_le horigE_le hs_U hds_eq' hm1_eq hls_len_eq)
      subst hPost
      have hend_eq : endP = outPtr + (cylOutputRendition vOld.length (fun i => vOld.getD i 0) x.P_0 plan
          x.evOut x.dOut x.evIn x.dIn (unpadRimAnswer x.T.m x.pad x.A_pad)).encode.length := by
        dsimp only [rcData] at hendP; rw [hendP, hm1_eq]
        dsimp only [nm, P_fin, ds, plan, ehMark, vOld, vNew, ehLen, ehFilt, innerFl, recs2S, origE]
        rw [hR_len, hnm_len]; wr_omega
      have hc2_ok : (10 : ℤ) ≤ c2 := by
        dsimp only [rbData, rcData] at hc1 hc2
        have h1 : ehFilt.length ≤ x.A_pad.insideEdges.length := hfl_le
        wr_omega
      sep_step -- return endP
  all_goals exact hS.1

end

/-! ## Section 5: Top-level `cylBuildExteriorRendition` (Stage 1 + Stage 2) -/

/-- Build a valid depth-`≤ d` cylindrical rendition `R_T` of `(T, Ω_T)` from `(T, Ω_T, A_pad)`
using one linear scratch buffer `scr` (`cylExtScrSpace`) and output buffer `outPtr` (`cylExtOutCap`),
collapsing all scratch into `Assn.block` and returning `outPtr + R_T.encode.length`. -/
wram_def cylBuildExteriorRendition (readEhP stage1P stage2P : ℕ) (tPtr, aPtr, omPtr, omLen, scr, outPtr) {
  tN := mem[tPtr]
  tM := mem[tPtr + 1]
  cLen := mem[aPtr]
  ehLen := readEhP(aPtr)
  capE := tM + 2 * omLen + 2 * cLen
  s2Scr := scr + 8 + ehLen + 3 * tM + 3 * tN + 4 * omLen + 4 * cLen + 2 +
    (2 * tN + 11 * capE + 5) + (3 * tN + 11 * capE + 10 + 64 * (tN + capE + 4)) + 2 * capE
  x := stage1P(tPtr, aPtr, omPtr, omLen, scr)
  endP := stage2P(tPtr, aPtr, omPtr, omLen, scr, s2Scr, outPtr)
  return endP
}

def cylBuildExteriorRenditionSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ × ℕ × RimAnswer) where
  pre := fun (T, Ω_T, d, pad, A_pad) args => ⨆ (tPtr : ℕ) (aPtr : ℕ) (omPtr : ℕ) (scr : ℕ) (outPtr : ℕ),
    let capE := T.m + 2 * Ω_T.length + 2 * A_pad.rim.length
    let scrSp := cylExtScrSpace T.n T.m Ω_T.length A_pad.rim.length A_pad.insideEdges.length
    let outCap := cylExtOutCap T.n T.m Ω_T.length A_pad.rim.length A_pad.insideVerts.length A_pad.insideEdges.length
    ⌜args = [tPtr, aPtr, omPtr, Ω_T.length, scr, outPtr] ∧
      (Society.mk T Ω_T).IsValid ∧ 4 ≤ Ω_T.length ∧ FourNeighbourOff T Ω_T ∧
      A_pad.IsValid (padLoops T Ω_T pad) Ω_T d ∧
      tPtr + T.encode.length < 2 ^ w ∧ aPtr + A_pad.encode.length < 2 ^ w ∧
      omPtr + Ω_T.length < 2 ^ w ∧
      scr + scrSp + 4 < 2 ^ w ∧ outPtr + outCap + 2 < 2 ^ w ∧
      16 * capE + 16 * T.m + 8 * T.n + 16 < 2 ^ w ∧ 9 < 2 ^ w⌝ *
    Assn.list tPtr T.encode * Assn.list omPtr Ω_T * Assn.list aPtr A_pad.encode *
    Assn.free scr scrSp * Assn.free outPtr outCap
  post := fun (T, Ω_T, d, _, A_pad) args v =>
    ⨆ (tPtr : ℕ) (aPtr : ℕ) (omPtr : ℕ) (scr : ℕ) (outPtr : ℕ) (R : Rendition),
    let scrSp := cylExtScrSpace T.n T.m Ω_T.length A_pad.rim.length A_pad.insideEdges.length
    let outCap := cylExtOutCap T.n T.m Ω_T.length A_pad.rim.length A_pad.insideVerts.length A_pad.insideEdges.length
    ⌜args = [tPtr, aPtr, omPtr, Ω_T.length, scr, outPtr] ∧
      v = outPtr + R.encode.length ∧ R.encode.length ≤ outCap ∧
      R.IsRendition ⟨T, Ω_T⟩ ∧ R.IsCylindrical ∧ R.DepthAtMost ⟨T, Ω_T⟩ d⌝ *
    Assn.list tPtr T.encode * Assn.list omPtr Ω_T * Assn.list aPtr A_pad.encode *
    Assn.block scr scrSp *
    Assn.list outPtr R.encode * Assn.block (outPtr + R.encode.length) (outCap - R.encode.length)

section
attribute [local irreducible] cylExtStage1OutAssn

theorem cylBuildExteriorRendition_meets {w : ℕ} {p : Program} {f readEhP stage1P stage2P : ℕ}
    (hp : p.procs[f]? = some (cylBuildExteriorRendition readEhP stage1P stage2P))
    (hreadEh : Meets w p readEhP ((cylReadEhLenSpec w).withCost fun _ _ => 50))
    (hstage1 : Meets w p stage1P ((cylExtStage1Spec w).withCost fun x _ =>
      let (T, Ω_T, _, _, A_pad) := x
      10300 * (T.n + T.m + 2 * Ω_T.length + 2 * A_pad.rim.length + 3) +
        50 * A_pad.insideVerts.length + 70 * A_pad.insideEdges.length + 3200))
    (hstage2 : Meets w p stage2P ((cylExtStage2Spec w).withCost fun xm _ =>
      let x := xm.1
      let capE := x.T.m + 2 * x.Ω_T.length + 2 * x.A_pad.rim.length
      3200 * x.T.n + 11500 * capE + 6300 * x.T.m +
        40 * (x.A_pad.rim.length + x.A_pad.insideVerts.length + x.A_pad.insideEdges.length) + 6200)) :
    Meets w p f ((cylBuildExteriorRenditionSpec w).withCost fun x _ =>
      let (T, Ω_T, _, _, A_pad) := x
      let capE := T.m + 2 * Ω_T.length + 2 * A_pad.rim.length
      13500 * T.n + 21800 * capE + 6300 * T.m +
        110 * (A_pad.rim.length + A_pad.insideVerts.length + A_pad.insideEdges.length) + 41000) := by
  sep_enter ⟨T, Ω_T, d, pad, A_pad⟩ with hS hΩ4 h4n hA_pad htFit haFit homFit hscrFit houtFit hcap hw9
  wr_set ehLen := A_pad.insideEdges.length
  wr_set capE := T.m + 2 * Ω_T.length + 2 * A_pad.rim.length
  wr_set s1Sp := cylExtStage1Space T.n T.m Ω_T.length A_pad.rim.length ehLen
  wr_set s2Sp := cylExtStage2Space T.n T.m capE
  wr_set s2Ptr := scr + s1Sp
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (cylBuildExteriorRenditionSpec w).post (T, Ω_T, d, pad, A_pad)
        [tPtr, aPtr, omPtr, Ω_T.length, scr, outPtr] o.value) = postFn
  have hs1_eq : s1Sp = 8 + (ehLen + T.m + 3 * T.n + (2 + 2 * T.m + 4 * Ω_T.length + 4 * A_pad.rim.length)) +
      (2 * T.n + 11 * capE + 5) +
      ((T.n + 3 + 4 * capE) + (2 + 3 * capE + (T.n + 2)) + (T.n + 3 + 4 * capE) + 64 * (T.n + 2 + capE + 2)) +
      2 * capE := by
    dsimp only [s1Sp, capE]; unfold cylExtStage1Space cylExtPrepSpace cylExtRawCap p0BufSpace cylPlanarAScrSpace planaritySpace
    rfl
  have hscr_sp : cylExtScrSpace T.n T.m Ω_T.length A_pad.rim.length ehLen = s1Sp + s2Sp := rfl
  have hscr_lt : scr + s1Sp + s2Sp + 4 < 2 ^ w := by rw [hscr_sp] at hscrFit; wr_omega
  sep_apply Wram.list_encode_eq tPtr T
  sep_step; sep_step -- tN, tM
  sep_apply (Wram.list_encode_eq tPtr T).symm
  have hA_cons : Assn.list aPtr A_pad.encode =
      (aPtr ↦ A_pad.rim.length) * Assn.list (aPtr + 1)
        (A_pad.rim ++ encList A_pad.rimEdges ++ encList A_pad.insideVerts ++ encList A_pad.insideEdges) := by
    unfold RimAnswer.encode encList; simp [Assn.list_cons, List.cons_append]
  sep_apply hA_cons
  sep_step -- cLen
  sep_apply hA_cons.symm
  sep_step from A_pad -- ehLen := readEhP(aPtr)
  sep_step; have hcapE_eq : capE_1 = capE := by dsimp only [capE]; wr_omega
  sep_step; have hs2_eq : s2Scr = s2Ptr := by dsimp only [s2Ptr]; wr_omega
  rw [hcapE_eq, hs2_eq]
  sep_apply (show Assn.free scr (cylExtScrSpace T.n T.m Ω_T.length A_pad.rim.length ehLen) =
      Assn.free scr s1Sp * Assn.free s2Ptr s2Sp by rw [hscr_sp, free_split_s2])
  sep_apply (show Assn.list tPtr T.encode * Assn.list omPtr Ω_T * Assn.list aPtr A_pad.encode =
      cylExtInputAssn tPtr omPtr aPtr T Ω_T A_pad from rfl)
  sep_step from (T, Ω_T, d, pad, A_pad) with hm0_le hmExt_le hP0_props hrims -- x := stage1P(...)
  sep_step from (⟨T, Ω_T, d, pad, A_pad, P_0, d_out, ev_out, d_in, ev_in⟩, mExt)
    with hR_le hR_rend hR_cyl hR_dep -- endP := stage2P(...)
  sep_apply (show cylExtInputAssn tPtr omPtr aPtr T Ω_T A_pad =
      Assn.list tPtr T.encode * Assn.list omPtr Ω_T * Assn.list aPtr A_pad.encode from rfl)
  have hs1_blk := cylExtStage1OutAssn_le_block (scr := scr) (T := T) (Ω_T := Ω_T) (A_pad := A_pad)
    (mExt := mExt) (P_0 := P_0) (d_out := d_out) (ev_out := ev_out) (d_in := d_in) (ev_in := ev_in)
    hP0_props.1 hP0_props.2.2.2.1 hm0_le hmExt_le
  sep_apply (show cylExtStage1OutAssn scr T Ω_T A_pad mExt P_0 d_out ev_out d_in ev_in *
      Assn.block s2Ptr s2Sp ≤ Assn.block scr (cylExtScrSpace T.n T.m Ω_T.length A_pad.rim.length ehLen) by
    calc _ ≤ Assn.block scr s1Sp * Assn.block s2Ptr s2Sp := Assn.mul_le_mul_of_le hs1_blk le_rfl
      _ = _ := by rw [block_merge_s2 rfl, hscr_sp])
  subst hPost
  sep_step -- return endP

end

end

end MinorDecomp
