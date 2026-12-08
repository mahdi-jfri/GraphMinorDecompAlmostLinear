/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLayersOutProcs
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereBase1
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Item 1f-c: Radial Cuts and Cycle Contact Indices (`lhRunSphChordPathsWCutsPos`)

1-callee helper (`layerFindCut`) that:
1. Computes the 8 radial cut indices `f[j] = bandCutDet rad[j] omMask` into `pOutF[0..7]`.
2. Scatters `C.verts`'s indices into the zeroed `N`-word scratch array `pMask`, gathers the
   cycle positions `pos[j] = C.verts.idxOf conts[j]` for the 8 contacts into `pOutPos[0..7]`,
   and restores `pMask` to all zeros, in `80 * flatRadV + 80 * lenC + 1600` steps.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Input index for `lhRunSphChordPathsWCutsPos`. -/
structure LhRunSphChordPathsWCutsPosInput where
  ciVerts : List ℕ
  N : ℕ
  omMask : List ℕ
  rads : List Path
  radVPtrs : List ℕ
  conts : List ℕ

/-- Linear cost bound for `lhRunSphChordPathsWCutsPos`. -/
def lhRunSphChordPathsWCutsPosCost (ciLen flatRadVLen : ℕ) : ℕ :=
  80 * flatRadVLen + 80 * ciLen + 1600

/-- Precondition bundle for `lhRunSphChordPathsWCutsPos`. -/
structure LhRunSphChordPathsWCutsPosValid (w : ℕ) (x : LhRunSphChordPathsWCutsPosInput)
    (pCV pMask pOmMask pRadVP pRadVL pCont pOutF pOutPos : ℕ) : Prop where
  hNodup : x.ciVerts.Nodup
  hCiLt : ∀ v ∈ x.ciVerts, v < x.N
  hR8 : x.rads.length = 8
  hRP8 : x.radVPtrs.length = 8
  hC8 : x.conts.length = 8
  hCMem : ∀ j < 8, x.conts.getD j 0 ∈ x.ciVerts
  hRadOmLt : ∀ j < 8, ∀ v ∈ (x.rads.getD j ⟨[], []⟩).verts, v < x.omMask.length
  hpCV : pCV + x.ciVerts.length < 2 ^ w
  hpMask : pMask + x.N < 2 ^ w
  hpOmMask : pOmMask + x.omMask.length < 2 ^ w
  hpRadVP : pRadVP + 8 < 2 ^ w
  hpRadVL : pRadVL + 8 < 2 ^ w
  hRadFit : ∀ j < 8, x.radVPtrs.getD j 0 + (x.rads.getD j ⟨[], []⟩).verts.length < 2 ^ w
  hpCont : pCont + 8 < 2 ^ w
  hpOutF : pOutF + 8 < 2 ^ w
  hpOutPos : pOutPos + 8 < 2 ^ w
  hw8 : 8 < 2 ^ w

/-- Compute 8 radial cut indices via `layerFindCut` and 8 cycle contact positions via `pMask`. -/
wram_def lhRunSphChordPathsWCutsPos (findCutP : ℕ)
    (pCV, lenC, pMask, pOmMask, pRadVP, pRadVL, pCont, pOutF, pOutPos) {
  for j in 0 .. 8 {
    pV := mem[pRadVP + j]
    lV := mem[pRadVL + j]
    fj := findCutP(pV, lV, pOmMask)
    mem[pOutF + j] := fj
  }
  for d in 0 .. lenC {
    v := mem[pCV + d]
    mem[pMask + v] := d
  }
  for j in 0 .. 8 {
    u := mem[pCont + j]
    k := mem[pMask + u]
    mem[pOutPos + j] := k
  }
  for d in 0 .. lenC {
    v := mem[pCV + d]
    mem[pMask + v] := 0
  }
  return 0
}

/-- Specification of `lhRunSphChordPathsWCutsPos`. -/
def lhRunSphChordPathsWCutsPosSpec (w : ℕ) : Spec LhRunSphChordPathsWCutsPosInput where
  pre := fun x args =>
    ⨆ (pCV : ℕ) (pMask : ℕ) (pOmMask : ℕ) (pRadVP : ℕ) (pRadVL : ℕ)
      (pCont : ℕ) (pOutF : ℕ) (pOutPos : ℕ),
      ⌜args = [pCV, x.ciVerts.length, pMask, pOmMask, pRadVP, pRadVL, pCont, pOutF, pOutPos] ∧
        LhRunSphChordPathsWCutsPosValid w x pCV pMask pOmMask pRadVP pRadVL pCont pOutF pOutPos⌝ *
      Assn.list pCV x.ciVerts *
      Assn.list pMask (List.replicate x.N 0) *
      Assn.list pOmMask x.omMask *
      Assn.list pRadVP x.radVPtrs *
      Assn.list pRadVL ((x.rads.map Path.verts).map List.length) *
      lhRunListArrAssn x.radVPtrs (x.rads.map Path.verts) *
      Assn.list pCont x.conts *
      Assn.free pOutF 8 *
      Assn.free pOutPos 8
  post := fun x args ret =>
    ⨆ (pCV : ℕ) (pMask : ℕ) (pOmMask : ℕ) (pRadVP : ℕ) (pRadVL : ℕ)
      (pCont : ℕ) (pOutF : ℕ) (pOutPos : ℕ),
      let fs := x.rads.map fun P => bandCutDet P x.omMask
      let pos := x.conts.map fun u => x.ciVerts.idxOf u
      ⌜args = [pCV, x.ciVerts.length, pMask, pOmMask, pRadVP, pRadVL, pCont, pOutF, pOutPos] ∧
        ret = 0⌝ *
      Assn.list pCV x.ciVerts *
      Assn.list pMask (List.replicate x.N 0) *
      Assn.list pOmMask x.omMask *
      Assn.list pRadVP x.radVPtrs *
      Assn.list pRadVL ((x.rads.map Path.verts).map List.length) *
      lhRunListArrAssn x.radVPtrs (x.rads.map Path.verts) *
      Assn.list pCont x.conts *
      Assn.list pOutF fs *
      Assn.list pOutPos pos

end

private def scatterIdx (N : ℕ) (vs : List ℕ) (k : ℕ) : List ℕ :=
  (List.range k).foldl (fun m d => m.set (vs.getD d 0) d) (List.replicate N 0)

private def clearIdx (m vs : List ℕ) (k : ℕ) : List ℕ :=
  (List.range k).foldl (fun acc d => acc.set (vs.getD d 0) 0) m

private lemma scatterIdx_succ (N : ℕ) (vs : List ℕ) (k : ℕ) :
    scatterIdx N vs (k + 1) = (scatterIdx N vs k).set (vs.getD k 0) k := by
  simp [scatterIdx, List.range_succ]

private lemma scatterIdx_length (N : ℕ) (vs : List ℕ) (k : ℕ) :
    (scatterIdx N vs k).length = N := by
  induction k with
  | zero => simp [scatterIdx]
  | succ k ih => rw [scatterIdx_succ, List.length_set, ih]

private lemma scatterIdx_getElem_of_nodup (N : ℕ) (vs : List ℕ) (hnd : vs.Nodup)
    (hlt : ∀ v ∈ vs, v < N) :
    ∀ k ≤ vs.length, ∀ u (hu : u < N),
      (scatterIdx N vs k)[u]'(by rw [scatterIdx_length]; exact hu) =
        if u ∈ vs.take k then vs.idxOf u else 0 := by
  intro k hk
  induction k with
  | zero => intro u hu; simp [scatterIdx]
  | succ k ih =>
    intro u hu
    have hkLt : k < vs.length := by wr_omega
    have hvkEq : vs.getD k 0 = vs[k]'hkLt := List.getD_eq_getElem vs 0 hkLt
    have hvkLt : vs[k]'hkLt < N := hlt _ (List.getElem_mem hkLt)
    have htake : vs.take (k + 1) = vs.take k ++ [vs[k]'hkLt] :=
      List.take_succ_eq_append_getElem hkLt
    simp only [scatterIdx_succ, hvkEq]
    by_cases heq : vs[k]'hkLt = u
    · subst heq
      simp only [List.getElem_set_self, htake, List.mem_append, List.mem_singleton, or_true,
        ↓reduceIte, hnd.idxOf_getElem k hkLt]
    · have hne : u ≠ vs[k]'hkLt := Ne.symm heq
      simp only [List.getElem_set_ne heq, ih (by wr_omega) u hu, htake, List.mem_append,
        List.mem_singleton, hne, or_false]

private lemma clearIdx_succ (m vs : List ℕ) (k : ℕ) :
    clearIdx m vs (k + 1) = (clearIdx m vs k).set (vs.getD k 0) 0 := by
  simp [clearIdx, List.range_succ]

private lemma clearIdx_length (m vs : List ℕ) (k : ℕ) :
    (clearIdx m vs k).length = m.length := by
  induction k with
  | zero => rfl
  | succ k ih => rw [clearIdx_succ, List.length_set, ih]

private lemma clearIdx_full_eq_replicate (N : ℕ) (vs : List ℕ) (hnd : vs.Nodup)
    (hlt : ∀ v ∈ vs, v < N) :
    clearIdx (scatterIdx N vs vs.length) vs vs.length = List.replicate N 0 := by
  have hspec : ∀ k ≤ vs.length, ∀ u (hu : u < N),
      (clearIdx (scatterIdx N vs vs.length) vs k)[u]'(by rw [clearIdx_length, scatterIdx_length]; exact hu) =
        if u ∈ vs.take k then 0 else if u ∈ vs then vs.idxOf u else 0 := by
    intro k hk
    induction k with
    | zero =>
      intro u hu
      simpa [clearIdx, List.take_length] using
        scatterIdx_getElem_of_nodup N vs hnd hlt vs.length le_rfl u hu
    | succ k ih =>
      intro u hu
      have hkLt : k < vs.length := by wr_omega
      have hvkEq : vs.getD k 0 = vs[k]'hkLt := List.getD_eq_getElem vs 0 hkLt
      have htake : vs.take (k + 1) = vs.take k ++ [vs[k]'hkLt] :=
        List.take_succ_eq_append_getElem hkLt
      simp only [clearIdx_succ, hvkEq]
      by_cases heq : vs[k]'hkLt = u
      · subst heq
        simp only [List.getElem_set_self, htake, List.mem_append, List.mem_singleton, or_true,
          ↓reduceIte]
      · have hne : u ≠ vs[k]'hkLt := Ne.symm heq
        simp only [List.getElem_set_ne heq, ih (by wr_omega) u hu, htake, List.mem_append,
          List.mem_singleton, hne, or_false]
  apply List.ext_getElem
  · rw [clearIdx_length, scatterIdx_length, List.length_replicate]
  · intro u h1 h2
    have hu : u < N := by simpa [List.length_replicate] using h2
    rw [hspec vs.length le_rfl u hu, List.take_length, List.getElem_replicate]
    split_ifs <;> rfl

public section

set_option maxHeartbeats 1200000 in
/-- Correctness and linear cost of `lhRunSphChordPathsWCutsPos`. -/
theorem lhRunSphChordPathsWCutsPos_meets {w : ℕ} {p : Program} {fn findCutP : ℕ}
    (hfn : p.procs[fn]? = some (lhRunSphChordPathsWCutsPos findCutP))
    (hCut : Meets w p findCutP ((layerFindCutSpec w).withCost fun x _ =>
      80 * x.1.verts.length + 50)) :
    Meets w p fn ((lhRunSphChordPathsWCutsPosSpec w).withCost fun x _ =>
      lhRunSphChordPathsWCutsPosCost x.ciVerts.length (x.rads.map Path.verts).flatten.length) := by
  sep_enter x with hV
  rcases x with ⟨ciVerts, N, omMask, rads, radVP, conts⟩
  rcases hV with ⟨hNodup, hCiLt, hR8, hRP8, hC8, hCMem, hRadOmLt,
    hpCV, hpMask, hpOmM, hpRVP, hpRVL, hRadFit, hpCont, hpOutF, hpOutPos, hw8⟩
  dsimp only [lhRunSphChordPathsWCutsPosCost] at *
  wr_set L := ciVerts.length with hL
  wr_set radVs := rads.map Path.verts
  have hRV8 : radVs.length = 8 := by simp [radVs, hR8]
  wr_set fs := rads.map fun P => bandCutDet P omMask
  wr_set pos := conts.map fun u => ciVerts.idxOf u
  let prefF (j : ℕ) : List ℕ := fs.take j ++ List.replicate (8 - j) 0
  let prefP (j : ℕ) : List ℕ := pos.take j ++ List.replicate (8 - j) 0
  sep_apply (show Assn.free pOutF 8 = Assn.list pOutF (prefF 0) from rfl)
  sep_apply (show Assn.free pOutPos 8 = Assn.list pOutPos (prefP 0) from rfl)
  -- Loop 1: for j in 0 .. 8 (layerFindCut)
  let rem1 (j : ℕ) : ℕ :=
    80 * (radVs.drop j).flatten.length + 120 * (8 - j) + 80 * L + 540
  sep_for (fun j (st : ℕ × ℕ × ℕ) =>
    ⟨[pCV, L, pMask, pOmMask, pRadVP, pRadVL, pCont, pOutF, pOutPos,
      j, st.1, st.2.1, st.2.2, 0, 0, 0, 0],
     j ≤ 8, rem1 j,
     [Assn.list pCV ciVerts, Assn.list pMask (List.replicate N 0),
      Assn.list pOmMask omMask, Assn.list pRadVP radVP,
      Assn.list pRadVL (radVs.map List.length),
      lhRunListArrAssn radVP radVs, Assn.list pCont conts,
      Assn.list pOutF (prefF j), Assn.list pOutPos (prefP 0)]⟩)
    with ⟨pV0, lV0, fj0⟩
  · have hj : j < 8 := by wr_omega
    have hSplit := lhRunListArrAssn_split radVP radVs (i := j) (by wr_omega) (by wr_omega)
    sep_apply hSplit
    sep_step; sep_step
    have hPeq : rads[j]'(by wr_omega) = rads.getD j ⟨[], []⟩ :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hVeq : radVs[j]'(by wr_omega) = (rads[j]'(by wr_omega)).verts := by simp [radVs]
    have hpVeq : radVP[j]'(by wr_omega) = radVP.getD j 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hRadOmJ : ∀ v ∈ (rads[j]'(by wr_omega)).verts, v < omMask.length := by
      rw [hPeq]; exact hRadOmLt j hj
    have hRadFitJ : radVP[j]'(by wr_omega) + (rads[j]'(by wr_omega)).verts.length < 2 ^ w := by
      rw [hpVeq, hPeq]; exact hRadFit j hj
    sep_apply (show Assn.list (radVP.getD j 0) (radVs[j]'(by wr_omega)) =
        Assn.list (radVP[j]'(by wr_omega)) (rads[j]'(by wr_omega)).verts by rw [hpVeq, hVeq])
    have hlVeq : lV = (rads[j]'(by wr_omega)).verts.length := by rw [hlV]; simp [radVs]
    have hpfL : (prefF j).length = 8 := by simp [prefF, fs, hR8]; wr_omega
    sep_step from (rads[j]'(by wr_omega), omMask)
    subst hfj
    sep_apply (show Assn.list (radVP[j]'(by wr_omega)) (rads[j]'(by wr_omega)).verts =
        Assn.list (radVP.getD j 0) (radVs[j]'(by wr_omega)) by rw [hpVeq, hVeq])
    sep_apply hSplit.symm
    have hSetF : (prefF j).set j (bandCutDet (rads[j]'(by wr_omega)) omMask) = prefF (j + 1) := by
      dsimp only [prefF]
      have hsub : 8 - j = 1 + (8 - (j + 1)) := by wr_omega
      have htlen : (fs.take j).length = j := by simp [fs, hR8]; wr_omega
      rw [hsub, List.replicate_add, List.replicate_one, List.set_append]
      simp only [htlen, lt_self_iff_false, ↓reduceIte, Nat.sub_self, List.cons_append,
        List.nil_append, List.set_cons_zero]
      rw [List.take_succ_eq_append_getElem (by simp [fs, hR8]; wr_omega)]
      simp [fs, List.append_assoc]
    have hDrop : (radVs.drop j).flatten.length =
        (rads[j]'(by wr_omega)).verts.length + (radVs.drop (j + 1)).flatten.length := by
      rw [List.drop_eq_getElem_cons (by wr_omega), List.flatten_cons, List.length_append]
      simp [radVs]
    sep_step
    dsimp only [rem1]; wr_omega
  · have hpf8 : prefF 8 = fs := by simp [prefF, fs, hR8]
    rw [hpf8]
    -- Loop 2: scatter cycle indices into pMask
    sep_apply (show Assn.list pMask (List.replicate N 0) = Assn.list pMask (scatterIdx N ciVerts 0) from rfl)
    sep_for (fun d (v0 : ℕ) =>
      ⟨[pCV, L, pMask, pOmMask, pRadVP, pRadVL, pCont, pOutF, pOutPos,
        8, pV0, lV0, fj0, d, v0, 0, 0],
       d ≤ L, 25 * (L - d) + 40 * L + 480,
       [Assn.list pCV ciVerts, Assn.list pMask (scatterIdx N ciVerts d),
        Assn.list pOmMask omMask, Assn.list pRadVP radVP,
        Assn.list pRadVL (radVs.map List.length),
        lhRunListArrAssn radVP radVs, Assn.list pCont conts,
        Assn.list pOutF fs, Assn.list pOutPos (prefP 0)]⟩)
      with v0
    · have hd : d < L := by wr_omega
      have hvdLt : ciVerts[d]'hd < N := hCiLt _ (List.getElem_mem hd)
      have hScL : (scatterIdx N ciVerts d).length = N := scatterIdx_length N ciVerts d
      sep_step; sep_step
      have hScS : (scatterIdx N ciVerts d).set (ciVerts[d]'hd) d =
          scatterIdx N ciVerts (d + 1) := by
        rw [scatterIdx_succ, List.getD_eq_getElem ciVerts 0 hd]
      rw [hScS]
    · -- Loop 3: gather 8 contact indices from pMask
      sep_for (fun j (st : ℕ × ℕ) =>
        ⟨[pCV, L, pMask, pOmMask, pRadVP, pRadVL, pCont, pOutF, pOutPos,
          j, pV0, lV0, fj0, L, v0, st.1, st.2],
         j ≤ 8, 35 * (8 - j) + 40 * L + 100,
         [Assn.list pCV ciVerts, Assn.list pMask (scatterIdx N ciVerts L),
          Assn.list pOmMask omMask, Assn.list pRadVP radVP,
          Assn.list pRadVL (radVs.map List.length),
          lhRunListArrAssn radVP radVs, Assn.list pCont conts,
          Assn.list pOutF fs, Assn.list pOutPos (prefP j)]⟩)
        with ⟨u0, k0⟩
      · have hj : j < 8 := by wr_omega
        have huMem : conts[j]'(by wr_omega) ∈ ciVerts := by
          rw [← List.getD_eq_getElem conts 0 (by wr_omega)]; exact hCMem j hj
        have huLt : conts[j]'(by wr_omega) < N := hCiLt _ huMem
        have hScL : (scatterIdx N ciVerts L).length = N := scatterIdx_length N ciVerts L
        have hScU : (scatterIdx N ciVerts L)[conts[j]'(by wr_omega)]'(by wr_omega) =
            ciVerts.idxOf (conts[j]'(by wr_omega)) := by
          have h := scatterIdx_getElem_of_nodup N ciVerts hNodup hCiLt L le_rfl
            (conts[j]'(by wr_omega)) huLt
          simpa [L, List.take_length, huMem] using h
        have hppL : (prefP j).length = 8 := by simp [prefP, pos, hC8]; wr_omega
        sep_step; sep_step; sep_step
        have hSetP : (prefP j).set j (ciVerts.idxOf (conts[j]'(by wr_omega))) = prefP (j + 1) := by
          dsimp only [prefP]
          have hsub : 8 - j = 1 + (8 - (j + 1)) := by wr_omega
          have htlen : (pos.take j).length = j := by simp [pos, hC8]; wr_omega
          rw [hsub, List.replicate_add, List.replicate_one, List.set_append]
          simp only [htlen, lt_self_iff_false, ↓reduceIte, Nat.sub_self, List.cons_append,
            List.nil_append, List.set_cons_zero]
          rw [List.take_succ_eq_append_getElem (by simp [pos, hC8]; wr_omega)]
          simp [pos, List.append_assoc]
        rw [hk, hScU, hSetP]
      · have hpp8 : prefP 8 = pos := by simp [prefP, pos, hC8]
        rw [hpp8]
        -- Loop 4: clear pMask back to all zeros
        sep_apply (show Assn.list pMask (scatterIdx N ciVerts L) =
            Assn.list pMask (clearIdx (scatterIdx N ciVerts L) ciVerts 0) from rfl)
        sep_for (fun d (v1 : ℕ) =>
          ⟨[pCV, L, pMask, pOmMask, pRadVP, pRadVL, pCont, pOutF, pOutPos,
            8, pV0, lV0, fj0, d, v1, u0, k0],
           d ≤ L, 25 * (L - d) + 20,
           [Assn.list pCV ciVerts, Assn.list pMask (clearIdx (scatterIdx N ciVerts L) ciVerts d),
            Assn.list pOmMask omMask, Assn.list pRadVP radVP,
            Assn.list pRadVL (radVs.map List.length),
            lhRunListArrAssn radVP radVs, Assn.list pCont conts,
            Assn.list pOutF fs, Assn.list pOutPos pos]⟩)
          with v1
        · have hd : d < L := by wr_omega
          have hvdLt : ciVerts[d]'hd < N := hCiLt _ (List.getElem_mem hd)
          have hClL : (clearIdx (scatterIdx N ciVerts L) ciVerts d).length = N := by
            rw [clearIdx_length, scatterIdx_length]
          sep_step; sep_step
          have hClS : (clearIdx (scatterIdx N ciVerts L) ciVerts d).set (ciVerts[d]'hd) 0 =
              clearIdx (scatterIdx N ciVerts L) ciVerts (d + 1) := by
            rw [clearIdx_succ, List.getD_eq_getElem ciVerts 0 hd]
          rw [hClS]
        · have hClr : clearIdx (scatterIdx N ciVerts L) ciVerts L = List.replicate N 0 :=
            clearIdx_full_eq_replicate N ciVerts hNodup hCiLt
          rw [hClr]
          sep_step
    · dsimp only [rem1]; wr_omega
  · dsimp only [rem1]; simp only [List.drop_zero]; wr_omega

end

end MinorDecomp
