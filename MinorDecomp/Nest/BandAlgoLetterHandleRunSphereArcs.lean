/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueChordsArc
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSpherePrims
import WordRAM.Sep.Tactic

/-!
# Stage (d) Level-Cycle Helpers (`BandAlgoLetterHandleRunSphereArcs`)

Verified linear-time Word-RAM procedures used inside the Stage (d) level loop (`lhRunSphereLoop`):

1. `lhRunHasAny6` / `lhRunHasAny6_meets`: returns `1` if `arr` contains any element of a 6-word
   avoided list `av` at `pAv`, else `0`, in `O(|arr| + 1)`.
2. `lhRunCycleArc6` / `lhRunCycleArc6_meets`: computes `lcCycleArcAvoiding C u v av` for a 6-word
   list `av` into `(pOutV, pOutE)` in `O(|C.verts| + 1)`.
3. `lhRunMidPath` / `lhRunMidPath_meets`: computes `lcMidPath radX ax bx mid radY ay by_` into
   `(pOutV, pOutE)` using 6 calls to `lcCopyRevSlice` in `O(|P.edges| + 1)`.
4. `lhRunTxOffs` / `lhRunTxOffs_meets`: scans `(Transaction.mk paths).encode` in `O(|paths| + 1)`
   to record the start offset of each encoded path.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest

/-! ## 1. `lhRunHasAny6` -/

@[expose] public section

/-- Return `1` if `arr` contains any of the 6 words stored at `pAv`, else `0`. -/
wram_def lhRunHasAny6 (pArr, len, pAv) {
  a0 := mem[pAv + 0]
  a1 := mem[pAv + 1]
  a2 := mem[pAv + 2]
  a3 := mem[pAv + 3]
  a4 := mem[pAv + 4]
  a5 := mem[pAv + 5]
  bad := 0
  for d in 0 .. len {
    x := mem[pArr + d]
    if x == a0 {
      bad := 1
    } else {
      if x == a1 {
        bad := 1
      } else {
        if x == a2 {
          bad := 1
        } else {
          if x == a3 {
            bad := 1
          } else {
            if x == a4 {
              bad := 1
            } else {
              if x == a5 {
                bad := 1
              }
            }
          }
        }
      }
    }
  }
  return bad
}

/-- Specification of `lhRunHasAny6`. -/
def lhRunHasAny6Spec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun ⟨arr, av⟩ args =>
    ⨆ (pArr : ℕ) (pAv : ℕ),
      ⌜args = [pArr, arr.length, pAv] ∧ av.length = 6 ∧
        pArr + arr.length < 2 ^ w ∧ pAv + 6 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pArr arr * Assn.list pAv av
  post := fun ⟨arr, av⟩ args ret =>
    ⨆ (pArr : ℕ) (pAv : ℕ),
      ⌜args = [pArr, arr.length, pAv] ∧
        ret = if arr.any (fun z => decide (z ∈ av)) then 1 else 0⌝ *
      Assn.list pArr arr * Assn.list pAv av

/-- Cost of `lhRunHasAny6`: `O(|arr| + 1)`. -/
def lhRunHasAny6Cost (len : ℕ) : ℕ := 160 * len + 80

/-! ## 2. `lhRunCycleArc6` -/

/-- Extract `lcCycleArcAvoiding C u v av` (for `|av| = 6`) into `(pOutV, pOutE)` in
`O(|C.verts| + 1)`. -/
wram_def lhRunCycleArc6 (findIdx copyFwd copyBwd hasAny6 : ℕ)
    (pCV, pCE, L, u, v, pAv, pOutV, pOutE) {
  iu := findIdx(pCV, L, u)
  iv := findIdx(pCV, L, v)
  if iv < iu {
    fwd := iv + L - iu
  } else {
    fwd := iv - iu
  }
  r0 := copyFwd(pCV, L, iu, fwd + 1, pOutV)
  bad := hasAny6(pOutV, fwd + 1, pAv)
  if bad == 0 {
    r1 := copyFwd(pCE, L, iu, fwd, pOutE)
    return fwd
  } else {
    bwd := L - fwd
    r2 := copyBwd(pCV, L, iu, bwd + 1, pOutV)
    if iu == 0 {
      r3 := copyBwd(pCE, L, L - 1, bwd, pOutE)
      return bwd
    } else {
      r3 := copyBwd(pCE, L, iu - 1, bwd, pOutE)
      return bwd
    }
  }
}

/-- Input of `lhRunCycleArc6`. -/
structure LhRunCycleArc6Input where
  C : Cycle
  u : ℕ
  v : ℕ
  av : List ℕ

/-- Specification of `lhRunCycleArc6`: writes `arc := lcCycleArcAvoiding C u v av` into
`(pOutV, pOutE)` and returns `arc.edges.length`. -/
def lhRunCycleArc6Spec (w : ℕ) : Spec LhRunCycleArc6Input where
  pre := fun x args =>
    ⨆ (pCV : ℕ) (pCE : ℕ) (pAv : ℕ) (pOutV : ℕ) (pOutE : ℕ),
      let L := x.C.verts.length
      ⌜args = [pCV, pCE, L, x.u, x.v, pAv, pOutV, pOutE] ∧
        x.C.edges.length = L ∧ 0 < L ∧ x.u ∈ x.C.verts ∧ x.v ∈ x.C.verts ∧ x.av.length = 6 ∧
        pCV + L < 2 ^ w ∧ pCE + L < 2 ^ w ∧ pAv + 6 < 2 ^ w ∧
        pOutV + L + 1 < 2 ^ w ∧ pOutE + L < 2 ^ w ∧
        2 * L + 2 < 2 ^ w ∧ x.u < 2 ^ w ∧ x.v < 2 ^ w⌝ *
      Assn.list pCV x.C.verts * Assn.list pCE x.C.edges * Assn.list pAv x.av *
      Assn.free pOutV (L + 1) * Assn.free pOutE L
  post := fun x args ret =>
    ⨆ (pCV : ℕ) (pCE : ℕ) (pAv : ℕ) (pOutV : ℕ) (pOutE : ℕ),
      let L := x.C.verts.length
      let arc := lcCycleArcAvoiding x.C x.u x.v x.av
      ⌜args = [pCV, pCE, L, x.u, x.v, pAv, pOutV, pOutE] ∧
        ret = arc.edges.length ∧ arc.edges.length + 1 = arc.verts.length ∧
        arc.edges.length ≤ L⌝ *
      Assn.list pCV x.C.verts * Assn.list pCE x.C.edges * Assn.list pAv x.av *
      Assn.list pOutV arc.verts * Assn.block (pOutV + arc.verts.length) (L + 1 - arc.verts.length) *
      Assn.list pOutE arc.edges * Assn.block (pOutE + arc.edges.length) (L - arc.edges.length)

/-- Cost of `lhRunCycleArc6`: `O(|C.verts| + 1)`. -/
def lhRunCycleArc6Cost (L : ℕ) : ℕ := 860 * L + 560

/-! ## 3. `lhRunMidPath` -/

/-- Build `lcMidPath radX ax bx mid radY ay by_` into `(pOutV, pOutE)` using 6 calls to
`lcCopyRevSlice`, returning its edge count (`|verts| = ret + 1`). -/
wram_def lhRunMidPath (copyRev : ℕ)
    (pRXV, pRXE, ax, bx, pMV, pME, lm, pRYV, pRYE, ay, by_, pOutV, pOutE) {
  l1 := bx - ax
  l2 := by_ - ay
  r0 := copyRev(pRXV, ax, l1 + 1, pOutV, 0, 0)
  r1 := copyRev(pMV, 1, lm, pOutV, l1 + 1, 0)
  r2 := copyRev(pRYV, ay, l2, pOutV, l1 + 1 + lm, 1)
  r3 := copyRev(pRXE, ax, l1, pOutE, 0, 0)
  r4 := copyRev(pME, 0, lm, pOutE, l1, 0)
  r5 := copyRev(pRYE, ay, l2, pOutE, l1 + lm, 1)
  return l1 + lm + l2
}

/-- Input of `lhRunMidPath`. -/
structure LhRunMidPathInput where
  radX : Path
  ax : ℕ
  bx : ℕ
  mid : Path
  radY : Path
  ay : ℕ
  by_ : ℕ
  capV : ℕ
  capE : ℕ

/-- Specification of `lhRunMidPath`: writes `P := lcMidPath radX ax bx mid radY ay by_` into
`(pOutV, pOutE)` and returns `P.edges.length`. -/
def lhRunMidPathSpec (w : ℕ) : Spec LhRunMidPathInput where
  pre := fun x args =>
    ⨆ (pRXV : ℕ) (pRXE : ℕ) (pMV : ℕ) (pME : ℕ) (pRYV : ℕ) (pRYE : ℕ)
      (pOutV : ℕ) (pOutE : ℕ),
      let l1 := x.bx - x.ax
      let lm := x.mid.edges.length
      let l2 := x.by_ - x.ay
      ⌜args = [pRXV, pRXE, x.ax, x.bx, pMV, pME, lm, pRYV, pRYE, x.ay, x.by_, pOutV, pOutE] ∧
        x.ax ≤ x.bx ∧ x.bx < x.radX.verts.length ∧ x.bx ≤ x.radX.edges.length ∧
        lm + 1 = x.mid.verts.length ∧
        x.ay ≤ x.by_ ∧ x.by_ < x.radY.verts.length ∧ x.by_ ≤ x.radY.edges.length ∧
        l1 + lm + l2 + 1 ≤ x.capV ∧ l1 + lm + l2 ≤ x.capE ∧
        pRXV + x.radX.verts.length < 2 ^ w ∧ pRXE + x.radX.edges.length < 2 ^ w ∧
        pMV + x.mid.verts.length < 2 ^ w ∧ pME + lm < 2 ^ w ∧
        pRYV + x.radY.verts.length < 2 ^ w ∧ pRYE + x.radY.edges.length < 2 ^ w ∧
        pOutV + x.capV < 2 ^ w ∧ pOutE + x.capE < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pRXV x.radX.verts * Assn.list pRXE x.radX.edges *
      Assn.list pMV x.mid.verts * Assn.list pME x.mid.edges *
      Assn.list pRYV x.radY.verts * Assn.list pRYE x.radY.edges *
      Assn.free pOutV x.capV * Assn.free pOutE x.capE
  post := fun x args ret =>
    ⨆ (pRXV : ℕ) (pRXE : ℕ) (pMV : ℕ) (pME : ℕ) (pRYV : ℕ) (pRYE : ℕ)
      (pOutV : ℕ) (pOutE : ℕ),
      let P := lcMidPath x.radX x.ax x.bx x.mid x.radY x.ay x.by_
      ⌜args = [pRXV, pRXE, x.ax, x.bx, pMV, pME, x.mid.edges.length,
          pRYV, pRYE, x.ay, x.by_, pOutV, pOutE] ∧
        ret = P.edges.length ∧ P.edges.length + 1 = P.verts.length ∧
        P.edges.length = (x.bx - x.ax) + x.mid.edges.length + (x.by_ - x.ay)⌝ *
      Assn.list pRXV x.radX.verts * Assn.list pRXE x.radX.edges *
      Assn.list pMV x.mid.verts * Assn.list pME x.mid.edges *
      Assn.list pRYV x.radY.verts * Assn.list pRYE x.radY.edges *
      Assn.list pOutV P.verts * Assn.free (pOutV + P.verts.length) (x.capV - P.verts.length) *
      Assn.list pOutE P.edges * Assn.free (pOutE + P.edges.length) (x.capE - P.edges.length)

/-- Cost of `lhRunMidPath`: `O(|P.edges| + 1)`. -/
def lhRunMidPathCost (x : LhRunMidPathInput) : ℕ :=
  140 * ((x.bx - x.ax) + x.mid.edges.length + (x.by_ - x.ay)) + 360

/-! ## 4. `lhRunTxOffs` -/

/-- Exact start offset of path `k` inside `(Transaction.mk paths).encode`. -/
def lhRunTxOff (paths : List Path) (k : ℕ) : ℕ :=
  1 + ((paths.take k).flatMap Path.encode).length

/-- Exact list of path start offsets in `(Transaction.mk paths).encode`. -/
def lhRunTxOffsList (paths : List Path) : List ℕ :=
  (List.range paths.length).map (lhRunTxOff paths)

/-- Scan `(Transaction.mk paths).encode` at `pEnc` and record the start offset of each of its
`cnt` encoded paths in `pOffs[0..cnt-1]`. Returns the total length of `enc`. -/
wram_def lhRunTxOffs (pEnc, cnt, pOffs) {
  pos := 1
  for k in 0 .. cnt {
    mem[pOffs + k] := pos
    lv := mem[pEnc + pos]
    le := mem[pEnc + pos + 1 + lv]
    pos := pos + 2 + lv + le
  }
  return pos
}

/-- Specification of `lhRunTxOffs`. -/
def lhRunTxOffsSpec (w : ℕ) : Spec (List Path) where
  pre := fun paths args =>
    ⨆ (pEnc : ℕ) (pOffs : ℕ),
      let enc := (Transaction.mk paths).encode
      ⌜args = [pEnc, paths.length, pOffs] ∧
        pEnc + enc.length < 2 ^ w ∧ pOffs + paths.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pEnc enc * Assn.free pOffs paths.length
  post := fun paths args ret =>
    ⨆ (pEnc : ℕ) (pOffs : ℕ),
      let enc := (Transaction.mk paths).encode
      ⌜args = [pEnc, paths.length, pOffs] ∧ ret = enc.length⌝ *
      Assn.list pEnc enc * Assn.list pOffs (lhRunTxOffsList paths)

/-- Cost of `lhRunTxOffs`: `O(|paths| + 1)`. -/
def lhRunTxOffsCost (cnt : ℕ) : ℕ := 80 * cnt + 35

end

/-! ## 5. Helper Lemmas and Proofs -/

private lemma glue_list_pad_block (p : ℕ) (xs rest : List ℕ) :
    Assn.list p (xs ++ rest) ≤ Assn.list p xs * Assn.block (p + xs.length) rest.length := by
  rw [Assn.list_append]
  exact mul_le_mul_right (Assn.list_le_block rfl) _

private lemma glue_list_pad_free (p : ℕ) (xs : List ℕ) (r : ℕ) :
    Assn.list p (xs ++ List.replicate r 0) = Assn.list p xs * Assn.free (p + xs.length) r := by
  rw [Assn.list_append]; rfl

private lemma list_mem_6 (av : List ℕ) (h6 : av.length = 6) (z : ℕ) :
    (z ∈ av) ↔
      (z = av[0]'(by wr_omega) ∨ z = av[1]'(by wr_omega) ∨ z = av[2]'(by wr_omega) ∨
       z = av[3]'(by wr_omega) ∨ z = av[4]'(by wr_omega) ∨ z = av[5]'(by wr_omega)) := by
  rcases av with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    (try simp at h6)
  simp

public theorem lhRunHasAny6_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lhRunHasAny6) :
    Meets w p fn ((lhRunHasAny6Spec w).withCost fun x _ => lhRunHasAny6Cost x.1.length) := by
  sep_enter ⟨arr, av⟩ with hav6 hpA hpAv hw
  dsimp only [lhRunHasAny6Cost] at *
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_for (fun d (x0 : ℕ) =>
    ⟨[pArr, arr.length, pAv, av[0]'(by wr_omega), av[1]'(by wr_omega), av[2]'(by wr_omega),
      av[3]'(by wr_omega), av[4]'(by wr_omega), av[5]'(by wr_omega),
      if (arr.take d).any (fun z => decide (z ∈ av)) then 1 else 0, d, x0],
     d ≤ arr.length, 140 * (arr.length - d) + 20,
     [Assn.list pArr arr, Assn.list pAv av]⟩) with x0
  · wr_set bPrev := (arr.take d).any (fun z => decide (z ∈ av))
    wr_set v := arr[d]'(by wr_omega)
    have htakeS : (arr.take (d + 1)).any (fun z => decide (z ∈ av)) =
        (bPrev || decide (v ∈ av)) := by
      rw [List.take_succ_eq_append_getElem (by wr_omega), List.any_append]; simp [bPrev, v]
    have hmem : decide (v ∈ av) =
        (decide (v = av[0]'(by wr_omega)) || decide (v = av[1]'(by wr_omega)) ||
         decide (v = av[2]'(by wr_omega)) || decide (v = av[3]'(by wr_omega)) ||
         decide (v = av[4]'(by wr_omega)) || decide (v = av[5]'(by wr_omega))) := by
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.or_eq_true, list_mem_6 av hav6 v]
      tauto
    sep_step
    sep_step
    · sep_step; rw [htakeS, hmem]; cases bPrev <;> simp_all [v]
    · sep_step
      · sep_step; rw [htakeS, hmem]; cases bPrev <;> simp_all [v]
      · sep_step
        · sep_step; rw [htakeS, hmem]; cases bPrev <;> simp_all [v]
        · sep_step
          · sep_step; rw [htakeS, hmem]; cases bPrev <;> simp_all [v]
          · sep_step
            · sep_step; rw [htakeS, hmem]; cases bPrev <;> simp_all [v]
            · sep_step
              · sep_step; rw [htakeS, hmem]; cases bPrev <;> simp_all [v]
              · sep_step; rw [htakeS, hmem]; cases bPrev <;> simp_all [v]
  · sep_run

private lemma lhRun_bwd_verts_eq {C : Cycle} {iu iv : ℕ}
    (hiu : iu < C.verts.length) (hiv : iv < C.verts.length) :
    let L := C.verts.length
    let fwd := if iu ≤ iv then iv - iu else iv + L - iu
    let bwd := L - fwd
    ((List.range (bwd + 1)).map fun d => C.verts.getD ((iv + d) % L) 0).reverse =
      (List.range (bwd + 1)).map fun d => C.verts.getD ((iu + L - d) % L) 0 := by
  intro L fwd bwd
  apply List.ext_getElem
  · simp
  · intro d h1 h2
    simp only [List.length_reverse, List.length_map, List.length_range] at h1 h2
    rw [List.getElem_reverse]
    simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
    congr 1
    have hb : iv + (bwd - d) = (iu + L - d) ∨
        iv + (bwd - d) = (iu + L - d) + L ∨
        iv + (bwd - d) + L = (iu + L - d) := by
      by_cases hle : iu ≤ iv
      · have hf : fwd = iv - iu := ite_eq_left hle
        have hbw : bwd = L - (iv - iu) := by simp [bwd, hf]
        wr_omega
      · have hf : fwd = iv + L - iu := ite_eq_right hle
        have hbw : bwd = L - (iv + L - iu) := by simp [bwd, hf]
        wr_omega
    rcases hb with h | h | h
    · rw [Nat.add_sub_cancel, h]
    · rw [Nat.add_sub_cancel, h, Nat.add_mod_right]
    · rw [Nat.add_sub_cancel, ← h, Nat.add_mod_right]

private lemma lhRun_bwd_edges_eq {C : Cycle} {iu iv : ℕ}
    (hiu : iu < C.verts.length) (hiv : iv < C.verts.length) :
    let L := C.verts.length
    let fwd := if iu ≤ iv then iv - iu else iv + L - iu
    let bwd := L - fwd
    let stE := if iu = 0 then L - 1 else iu - 1
    ((List.range bwd).map fun d => C.edges.getD ((iv + d) % L) 0).reverse =
      (List.range bwd).map fun d => C.edges.getD ((stE + L - d) % L) 0 := by
  intro L fwd bwd stE
  apply List.ext_getElem
  · simp
  · intro d h1 h2
    simp only [List.length_reverse, List.length_map, List.length_range] at h1 h2
    rw [List.getElem_reverse]
    simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
    congr 1
    have hb : iv + (bwd - 1 - d) = (stE + L - d) ∨
        iv + (bwd - 1 - d) = (stE + L - d) + L ∨
        iv + (bwd - 1 - d) + L = (stE + L - d) := by
      by_cases hle : iu ≤ iv
      · have hf : fwd = iv - iu := ite_eq_left hle
        have hbw : bwd = L - (iv - iu) := by simp [bwd, hf]
        by_cases hz : iu = 0
        · have hs : stE = L - 1 := ite_eq_left hz; wr_omega
        · have hs : stE = iu - 1 := ite_eq_right hz; wr_omega
      · have hf : fwd = iv + L - iu := ite_eq_right hle
        have hbw : bwd = L - (iv + L - iu) := by simp [bwd, hf]
        by_cases hz : iu = 0
        · have hs : stE = L - 1 := ite_eq_left hz; wr_omega
        · have hs : stE = iu - 1 := ite_eq_right hz; wr_omega
    rcases hb with h | h | h
    · rw [h]
    · rw [h, Nat.add_mod_right]
    · rw [← h, Nat.add_mod_right]

set_option maxHeartbeats 2000000 in
public theorem lhRunCycleArc6_meets {w : ℕ} {p : Program}
    {fn findIdx copyFwd copyBwd hasAny6 : ℕ}
    (hp : p.procs[fn]? = some (lhRunCycleArc6 findIdx copyFwd copyBwd hasAny6))
    (hfi : Meets w p findIdx ((cropFindIdxSpec w).withCost fun x _ => cropFindIdxCost x.1.length))
    (hcf : Meets w p copyFwd ((lcCopyModFwdSpec w).withCost fun x _ => lcCopyModFwdCost x.2.2.1))
    (hcb : Meets w p copyBwd ((lcCopyModBwdSpec w).withCost fun x _ => lcCopyModBwdCost x.2.2.1))
    (hha : Meets w p hasAny6 ((lhRunHasAny6Spec w).withCost fun x _ => lhRunHasAny6Cost x.1.length)) :
    Meets w p fn ((lhRunCycleArc6Spec w).withCost fun x _ =>
      lhRunCycleArc6Cost x.C.verts.length) := by
  sep_enter x with hEL hLpos hu hv hav6 hpCV hpCE hpAv hpOV hpOE h2L huw hvw
  rcases x with ⟨C, u, v, av⟩
  dsimp only [lhRunCycleArc6Cost] at *
  wr_set L := C.verts.length with hL
  wr_set iu := C.verts.idxOf u with hiu
  wr_set iv := C.verts.idxOf v with hiv
  have hiuL : iu < L := List.idxOf_lt_length_of_mem hu
  have hivL : iv < L := List.idxOf_lt_length_of_mem hv
  wr_set fwd := if iu ≤ iv then iv - iu else iv + L - iu with hfwd
  have hfwdL : fwd < L := by simp only [fwd]; split_ifs <;> wr_omega
  wr_set bwd := L - fwd with hbwd
  wr_set pFwdV : List ℕ := (List.range (fwd + 1)).map fun d => C.verts.getD ((iu + d) % L) 0
  wr_set pFwdE : List ℕ := (List.range fwd).map fun d => C.edges.getD ((iu + d) % L) 0
  wr_set pBwdV : List ℕ := ((List.range (bwd + 1)).map fun d => C.verts.getD ((iv + d) % L) 0).reverse
  wr_set pBwdE : List ℕ := ((List.range bwd).map fun d => C.edges.getD ((iv + d) % L) 0).reverse
  have hpFwdVL : pFwdV.length = fwd + 1 := by simp [pFwdV]
  have hpFwdEL : pFwdE.length = fwd := by simp [pFwdE]
  have hpBwdVL : pBwdV.length = bwd + 1 := by simp [pBwdV]
  have hpBwdEL : pBwdE.length = bwd := by simp [pBwdE]
  have hBwdVeq : pBwdV = (List.range (bwd + 1)).map fun d => C.verts.getD ((iu + L - d) % L) 0 :=
    lhRun_bwd_verts_eq hiuL hivL
  have hBwdEeq : pBwdE = (List.range bwd).map fun d =>
      C.edges.getD (((if iu = 0 then L - 1 else iu - 1) + L - d) % L) 0 :=
    lhRun_bwd_edges_eq hiuL hivL
  sep_apply (show Assn.free pOutV (L + 1) = Assn.list pOutV (List.replicate (L + 1) 0) by
    simp [Assn.free])
  sep_apply (show Assn.free pOutE L = Assn.list pOutE (List.replicate L 0) by
    simp [Assn.free])
  sep_step from (C.verts, u)
  rw [← hiu] at hiu_1; subst hiu_1
  sep_step from (C.verts, v)
  rw [← hiv] at hiv_1; subst hiv_1
  sep_step
  · have hfwd_eq : iv + L - iu = fwd := by simp only [fwd, ite_eq_right (by wr_omega : ¬ iu ≤ iv)]
    sep_step
    rw [hfwd_eq] at hfwd_1; subst hfwd_1
    sep_step from (C.verts, iu, fwd + 1, List.replicate (L + 1) 0)
    sep_apply (Assn.list_append pOutV pFwdV ((List.replicate (L + 1) 0).drop (fwd + 1)))
    have hpOV_fwd : pOutV + pFwdV.length < 2 ^ w := by wr_omega
    sep_step from (pFwdV, av)
    wr_set isBad := pFwdV.any (fun z => decide (z ∈ av)) with hisBad
    sep_step
    · have hbadF : isBad = false := by
        cases hb : isBad with
        | false => rfl
        | true => rw [hb] at hbad; simp at hbad; wr_omega
      have harc : lcCycleArcAvoiding C u v av = Path.mk pFwdV pFwdE := by
        unfold lcCycleArcAvoiding; dsimp only
        rw [← hL, ← hiu, ← hiv, ← hfwd]
        change (if isBad then _ else Path.mk pFwdV pFwdE) = Path.mk pFwdV pFwdE
        rw [hbadF]; rfl
      sep_step from (C.edges, iu, fwd, List.replicate L 0)
      rw [hEL]
      sep_apply (Assn.list_le_block (a := pOutV + pFwdV.length)
        (l := (List.replicate (L + 1) 0).drop (fwd + 1)) (by simp))
      sep_apply (glue_list_pad_block pOutE pFwdE ((List.replicate L 0).drop fwd))
      simp only [List.length_drop, List.length_replicate, hpFwdVL, hpFwdEL]
      dsimp only [cropFindIdxCost, lcCopyModFwdCost, lhRunHasAny6Cost]
      sep_step; simp only [harc, hpFwdVL, hpFwdEL, ← hL]; sep_entail
      exact lcCycleArcAvoiding_edges_le hu hv
    · have hbadT : isBad = true := by
        cases hb : isBad with
        | true => rfl
        | false => rw [hb] at hbad; simp at hbad; wr_omega
      have harc : lcCycleArcAvoiding C u v av = Path.mk pBwdV pBwdE := by
        unfold lcCycleArcAvoiding; dsimp only
        rw [← hL, ← hiu, ← hiv, ← hfwd, ← hbwd]
        change (if isBad then Path.mk pBwdV pBwdE else _) = Path.mk pBwdV pBwdE
        rw [hbadT]; rfl
      sep_apply (Assn.list_append pOutV pFwdV ((List.replicate (L + 1) 0).drop (fwd + 1))).symm
      sep_step
      sep_step from (C.verts, iu, bwd + 1, pFwdV ++ (List.replicate (L + 1) 0).drop (fwd + 1))
      sep_step
      have hstE : (if iu = 0 then L - 1 else iu - 1) = iu - 1 := ite_eq_right (by wr_omega)
      sep_step from (C.edges, iu - 1, bwd, List.replicate L 0)
      have hOutV_eq : (List.range (bwd + 1)).map
          (fun d => C.verts.getD ((iu + C.verts.length - d) % C.verts.length) 0) = pBwdV := by
        rw [hBwdVeq]
      have hOutE_eq : (List.range bwd).map
          (fun d => C.edges.getD ((iu - 1 + C.edges.length - d) % C.edges.length) 0) = pBwdE := by
        rw [hBwdEeq, hstE, hEL]
      rw [hOutV_eq, hOutE_eq]
      let restV : List ℕ := List.drop (bwd + 1) (pFwdV ++ List.drop (fwd + 1) (List.replicate (L + 1) 0))
      sep_apply (glue_list_pad_block pOutV pBwdV restV)
      sep_apply (glue_list_pad_block pOutE pBwdE (List.drop bwd (List.replicate L 0)))
      simp only [restV, List.length_drop, List.length_append, List.length_replicate,
        hpFwdVL, hpBwdVL, hpBwdEL, show fwd + 1 + (L + 1 - (fwd + 1)) = L + 1 by wr_omega]
      dsimp only [cropFindIdxCost, lcCopyModFwdCost, lcCopyModBwdCost, lhRunHasAny6Cost]
      sep_step; simp only [harc, hpBwdVL, hpBwdEL, ← hL]; sep_entail
      exact lcCycleArcAvoiding_edges_le hu hv
  · have hfwd_eq : iv - iu = fwd := by simp only [fwd, ite_eq_left (by wr_omega : iu ≤ iv)]
    sep_step
    rw [hfwd_eq]
    sep_step from (C.verts, iu, fwd + 1, List.replicate (L + 1) 0)
    sep_apply (Assn.list_append pOutV pFwdV ((List.replicate (L + 1) 0).drop (fwd + 1)))
    have hpOV_fwd : pOutV + pFwdV.length < 2 ^ w := by wr_omega
    sep_step from (pFwdV, av)
    wr_set isBad := pFwdV.any (fun z => decide (z ∈ av)) with hisBad
    sep_step
    · have hbadF : isBad = false := by
        cases hb : isBad with
        | false => rfl
        | true => rw [hb] at hbad; simp at hbad; wr_omega
      have harc : lcCycleArcAvoiding C u v av = Path.mk pFwdV pFwdE := by
        unfold lcCycleArcAvoiding; dsimp only
        rw [← hL, ← hiu, ← hiv, ← hfwd]
        change (if isBad then _ else Path.mk pFwdV pFwdE) = Path.mk pFwdV pFwdE
        rw [hbadF]; rfl
      sep_step from (C.edges, iu, fwd, List.replicate L 0)
      rw [hEL]
      sep_apply (Assn.list_le_block (a := pOutV + pFwdV.length)
        (l := (List.replicate (L + 1) 0).drop (fwd + 1)) (by simp))
      sep_apply (glue_list_pad_block pOutE pFwdE ((List.replicate L 0).drop fwd))
      simp only [List.length_drop, List.length_replicate, hpFwdVL, hpFwdEL]
      dsimp only [cropFindIdxCost, lcCopyModFwdCost, lhRunHasAny6Cost]
      sep_step; simp only [harc, hpFwdVL, hpFwdEL, ← hL]; sep_entail
      exact lcCycleArcAvoiding_edges_le hu hv
    · have hbadT : isBad = true := by
        cases hb : isBad with
        | true => rfl
        | false => rw [hb] at hbad; simp at hbad; wr_omega
      have harc : lcCycleArcAvoiding C u v av = Path.mk pBwdV pBwdE := by
        unfold lcCycleArcAvoiding; dsimp only
        rw [← hL, ← hiu, ← hiv, ← hfwd, ← hbwd]
        change (if isBad then Path.mk pBwdV pBwdE else _) = Path.mk pBwdV pBwdE
        rw [hbadT]; rfl
      sep_apply (Assn.list_append pOutV pFwdV ((List.replicate (L + 1) 0).drop (fwd + 1))).symm
      sep_step
      sep_step from (C.verts, iu, bwd + 1, pFwdV ++ (List.replicate (L + 1) 0).drop (fwd + 1))
      sep_step
      · have hstE : (if iu = 0 then L - 1 else iu - 1) = L - 1 := ite_eq_left hcond_2
        sep_step from (C.edges, L - 1, bwd, List.replicate L 0)
        have hOutV_eq : (List.range (bwd + 1)).map
            (fun d => C.verts.getD ((iu + C.verts.length - d) % C.verts.length) 0) = pBwdV := by
          rw [hBwdVeq]
        have hOutE_eq : (List.range bwd).map
            (fun d => C.edges.getD ((L - 1 + C.edges.length - d) % C.edges.length) 0) = pBwdE := by
          rw [hBwdEeq, hstE, hEL]
        rw [hOutV_eq, hOutE_eq]
        let restV : List ℕ := List.drop (bwd + 1) (pFwdV ++ List.drop (fwd + 1) (List.replicate (L + 1) 0))
        sep_apply (glue_list_pad_block pOutV pBwdV restV)
        sep_apply (glue_list_pad_block pOutE pBwdE (List.drop bwd (List.replicate L 0)))
        simp only [restV, List.length_drop, List.length_append, List.length_replicate,
          hpFwdVL, hpBwdVL, hpBwdEL, show fwd + 1 + (L + 1 - (fwd + 1)) = L + 1 by wr_omega]
        dsimp only [cropFindIdxCost, lcCopyModFwdCost, lcCopyModBwdCost, lhRunHasAny6Cost]
        sep_step; simp only [harc, hpBwdVL, hpBwdEL, ← hL]; sep_entail
        exact lcCycleArcAvoiding_edges_le hu hv
      · have hstE : (if iu = 0 then L - 1 else iu - 1) = iu - 1 := ite_eq_right hcond_2
        sep_step from (C.edges, iu - 1, bwd, List.replicate L 0)
        have hOutV_eq : (List.range (bwd + 1)).map
            (fun d => C.verts.getD ((iu + C.verts.length - d) % C.verts.length) 0) = pBwdV := by
          rw [hBwdVeq]
        have hOutE_eq : (List.range bwd).map
            (fun d => C.edges.getD ((iu - 1 + C.edges.length - d) % C.edges.length) 0) = pBwdE := by
          rw [hBwdEeq, hstE, hEL]
        rw [hOutV_eq, hOutE_eq]
        let restV : List ℕ := List.drop (bwd + 1) (pFwdV ++ List.drop (fwd + 1) (List.replicate (L + 1) 0))
        sep_apply (glue_list_pad_block pOutV pBwdV restV)
        sep_apply (glue_list_pad_block pOutE pBwdE (List.drop bwd (List.replicate L 0)))
        simp only [restV, List.length_drop, List.length_append, List.length_replicate,
          hpFwdVL, hpBwdVL, hpBwdEL, show fwd + 1 + (L + 1 - (fwd + 1)) = L + 1 by wr_omega]
        dsimp only [cropFindIdxCost, lcCopyModFwdCost, lcCopyModBwdCost, lhRunHasAny6Cost]
        sep_step; simp only [harc, hpBwdVL, hpBwdEL, ← hL]; sep_entail
        exact lcCycleArcAvoiding_edges_le hu hv

set_option maxHeartbeats 1200000 in
public theorem lhRunMidPath_meets {w : ℕ} {p : Program} {fn copyRev : ℕ}
    (hp : p.procs[fn]? = some (lhRunMidPath copyRev))
    (hcr : Meets w p copyRev ((lcCopyRevSliceSpec w).withCost fun x _ => lcCopyRevSliceCost x.len)) :
    Meets w p fn ((lhRunMidPathSpec w).withCost fun x _ => lhRunMidPathCost x) := by
  sep_enter x with hax hbxV hbxE hmid hay hbyV hbyE hcapV hcapE hpRXV hpRXE hpMV hpME hpRYV hpRYE hpOV hpOE hw
  rcases x with ⟨radX, ax, bx, mid, radY, ay, by_, capV, capE⟩
  dsimp only [lhRunMidPathCost] at *
  wr_set l1 := bx - ax
  wr_set lm := mid.edges.length
  wr_set l2 := by_ - ay
  wr_set P := lcMidPath radX ax bx mid radY ay by_ with hP
  have hPV : P.verts =
      (radX.subpath ax bx).verts ++ mid.verts.tail ++ (radY.subpath ay by_).verts.reverse.tail := by
    simp [P, lcMidPath, Path.append, Path.reverse]
  have hPE : P.edges =
      (radX.subpath ax bx).edges ++ mid.edges ++ (radY.subpath ay by_).edges.reverse := by
    simp [P, lcMidPath, Path.append, Path.reverse]
  have hPVL : P.verts.length = l1 + lm + l2 + 1 := by
    rw [hPV]; simp [Path.subpath, l1, lm, l2]; wr_omega
  have hPEL : P.edges.length = l1 + lm + l2 := by
    rw [hPE]; simp [Path.subpath, l1, lm, l2]; wr_omega
  have hV1 : (radX.verts.drop ax).take (l1 + 1) = (radX.subpath ax bx).verts :=
    (lcSubpath_verts_eq_slice hax hbxV).symm
  have hV2 : (mid.verts.drop 1).take lm = mid.verts.tail := by
    apply List.ext_getElem
    · simp; wr_omega
    · intro i h1 h2; simp
  have hV3 : ((radY.verts.drop ay).take l2).reverse = (radY.subpath ay by_).verts.reverse.tail := by
    rw [lcReverse_tail_eq_take_reverse (by simp [Path.subpath]),
      lcSubpath_verts_eq_slice hay hbyV]
    congr 1
    apply List.ext_getElem
    · simp [l2]; wr_omega
    · intro i h1 h2; simp
  have hE1 : (radX.edges.drop ax).take l1 = (radX.subpath ax bx).edges :=
    (lcSubpath_edges_eq_slice hax hbxE).symm
  have hE2 : (mid.edges.drop 0).take lm = mid.edges := by simp [lm]
  have hE3 : ((radY.edges.drop ay).take l2).reverse = (radY.subpath ay by_).edges.reverse := by
    rw [lcSubpath_edges_eq_slice hay hbyE]
  sep_apply (show Assn.free pOutV capV = Assn.list pOutV (List.replicate capV 0) by
    simp [Assn.free])
  sep_apply (show Assn.free pOutE capE = Assn.list pOutE (List.replicate capE 0) by
    simp [Assn.free])
  sep_step; sep_step
  -- Vertices: 3 calls
  sep_step from (⟨radX.verts, ax, l1 + 1, List.replicate capV 0, 0, 0⟩ : CopyRevSliceInput)
  simp only [↓reduceIte, hV1]
  have hlenV1 : (radX.subpath ax bx).verts.length = l1 + 1 := by simp [Path.subpath, l1]
  rw [glue_list_patch_zero _ (l1 + 1) capV hlenV1]
  sep_step from (⟨mid.verts, 1, lm,
    (radX.subpath ax bx).verts ++ List.replicate (capV - (l1 + 1)) 0, l1 + 1, 0⟩ :
    CopyRevSliceInput)
  simp only [↓reduceIte, hV2]
  have hlenMT : mid.verts.tail.length = lm := by simp; wr_omega
  rw [glue_list_patch_prefix _ mid.verts.tail (l1 + 1) lm (capV - (l1 + 1)) hlenV1 hlenMT]
  have hlenV2 : ((radX.subpath ax bx).verts ++ mid.verts.tail).length = l1 + 1 + lm := by
    simp [hlenV1]; wr_omega
  sep_step from (⟨radY.verts, ay, l2,
    ((radX.subpath ax bx).verts ++ mid.verts.tail) ++ List.replicate (capV - (l1 + 1) - lm) 0,
    l1 + 1 + lm, 1⟩ : CopyRevSliceInput)
  simp only [show (1 : ℕ) ≠ 0 by wr_omega, ↓reduceIte, hV3]
  have hlenR2V : (radY.subpath ay by_).verts.reverse.tail.length = l2 := by simp [Path.subpath, l2]
  rw [glue_list_patch_prefix _ (radY.subpath ay by_).verts.reverse.tail (l1 + 1 + lm) l2 _ hlenV2 hlenR2V, ← hPV]
  -- Edges: 3 calls
  sep_step from (⟨radX.edges, ax, l1, List.replicate capE 0, 0, 0⟩ : CopyRevSliceInput)
  simp only [↓reduceIte, hE1]
  have hlenE1 : (radX.subpath ax bx).edges.length = l1 := by simp [Path.subpath, l1]
  rw [glue_list_patch_zero _ l1 capE hlenE1]
  sep_step from (⟨mid.edges, 0, lm,
    (radX.subpath ax bx).edges ++ List.replicate (capE - l1) 0, l1, 0⟩ : CopyRevSliceInput)
  simp only [↓reduceIte, hE2]
  have hlenME : mid.edges.length = lm := rfl
  rw [glue_list_patch_prefix _ mid.edges l1 lm (capE - l1) hlenE1 hlenME]
  have hlenE2 : ((radX.subpath ax bx).edges ++ mid.edges).length = l1 + lm := by
    simp [hlenE1, hlenME]
  sep_step from (⟨radY.edges, ay, l2,
    ((radX.subpath ax bx).edges ++ mid.edges) ++ List.replicate (capE - l1 - lm) 0,
    l1 + lm, 1⟩ : CopyRevSliceInput)
  simp only [show (1 : ℕ) ≠ 0 by wr_omega, ↓reduceIte, hE3]
  have hlenR2E : (radY.subpath ay by_).edges.reverse.length = l2 := by simp [Path.subpath, l2]
  rw [glue_list_patch_prefix _ (radY.subpath ay by_).edges.reverse (l1 + lm) l2 _ hlenE2 hlenR2E, ← hPE]
  sep_apply (glue_list_pad_free pOutV P.verts _)
  sep_apply (glue_list_pad_free pOutE P.edges _)
  rw [show capV - (l1 + 1) - lm - l2 = capV - P.verts.length by wr_omega,
    show capE - l1 - lm - l2 = capE - P.edges.length by wr_omega]
  dsimp only [lcCopyRevSliceCost]
  sep_run <;> simp only [← hP, hPEL, hPVL, l1, lm, l2]

/-! ## 6. `lhRunTxOffs_meets` and Slice Splitting -/

private lemma tx_encode_split_at (paths : List Path) (k : ℕ) (hk : k < paths.length) :
    (Transaction.mk paths).encode =
      (paths.length :: (paths.take k).flatMap Path.encode) ++
        Path.encode (paths[k]'hk) ++
        ((paths.drop (k + 1)).flatMap Path.encode) := by
  have hsplit : paths = paths.take k ++ [paths[k]'hk] ++ paths.drop (k + 1) := by
    have h1 := (List.take_append_drop k paths).symm
    have h2 : paths.drop k = paths[k]'hk :: paths.drop (k + 1) := List.drop_eq_getElem_cons hk
    rw [h2] at h1; simpa only [List.append_assoc, List.cons_append, List.nil_append] using h1
  unfold Transaction.encode
  have hfm : paths.flatMap Path.encode =
      (paths.take k).flatMap Path.encode ++ Path.encode (paths[k]'hk) ++
        (paths.drop (k + 1)).flatMap Path.encode := by
    have h1 := congrArg (List.flatMap Path.encode) hsplit
    rw [List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil] at h1
    exact h1
  rw [hfm]
  simp only [List.cons_append, List.append_assoc]

private lemma path_encode_def (P : Path) :
    Path.encode P = [P.verts.length] ++ P.verts ++ [P.edges.length] ++ P.edges := by
  simp [Path.encode, encList, List.append_assoc]

public theorem lhRunTxOff_succ (paths : List Path) (k : ℕ) (hk : k < paths.length) :
    lhRunTxOff paths (k + 1) =
      lhRunTxOff paths k + 2 + (paths[k]'hk).verts.length + (paths[k]'hk).edges.length := by
  unfold lhRunTxOff
  rw [List.take_succ_eq_append_getElem hk, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.length_append, path_encode_def]
  simp; wr_omega

public theorem lhRunTxOff_end (paths : List Path) :
    lhRunTxOff paths paths.length = (Transaction.mk paths).encode.length := by
  unfold lhRunTxOff Transaction.encode
  simp; wr_omega

public theorem lhRunTxOff_getElem_lens (paths : List Path) (k : ℕ) (hk : k < paths.length) :
    let enc := (Transaction.mk paths).encode
    let pos := lhRunTxOff paths k
    pos < enc.length ∧
    enc[pos]'(by
      have h1 := tx_encode_split_at paths k hk
      dsimp only [enc, pos]; rw [h1, path_encode_def]; simp [lhRunTxOff]; wr_omega) = (paths[k]'hk).verts.length ∧
    pos + 1 + (paths[k]'hk).verts.length < enc.length ∧
    enc[pos + 1 + (paths[k]'hk).verts.length]'(by
      have h1 := tx_encode_split_at paths k hk
      dsimp only [enc, pos]; rw [h1, path_encode_def]; simp [lhRunTxOff]; wr_omega) = (paths[k]'hk).edges.length := by
  intro enc pos
  have h1 : enc = (paths.length :: (paths.take k).flatMap Path.encode) ++
      ([((paths[k]'hk).verts.length)] ++ (paths[k]'hk).verts ++
       [((paths[k]'hk).edges.length)] ++ (paths[k]'hk).edges) ++
      ((paths.drop (k + 1)).flatMap Path.encode) := by
    simpa [enc, path_encode_def] using tx_encode_split_at paths k hk
  have hprefL : (paths.length :: (paths.take k).flatMap Path.encode).length = pos := by
    simp [pos, lhRunTxOff]; wr_omega
  refine ⟨by rw [h1]; simp only [List.length_append, List.length_cons, List.length_nil, hprefL]; wr_omega,
    ?_,
    by rw [h1]; simp only [List.length_append, List.length_cons, List.length_nil, hprefL]; wr_omega, ?_⟩
  · conv_lhs => simp only [h1]
    rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hprefL]; wr_omega),
      List.getElem_append_right (by wr_omega)]
    simp [hprefL]
  · conv_lhs => simp only [h1]
    rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hprefL]; wr_omega),
      List.getElem_append_right (by wr_omega)]
    simp only [hprefL,
      show pos + 1 + (paths[k]'hk).verts.length - pos = 1 + (paths[k]'hk).verts.length by wr_omega]
    rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_right (by simp)]
    simp

private lemma txOffs_pref_step (paths : List Path) (k : ℕ) (hk : k < paths.length) :
    let pref (j : ℕ) := (List.range j).map (lhRunTxOff paths) ++ List.replicate (paths.length - j) 0
    (pref k).set k (lhRunTxOff paths k) = pref (k + 1) := by
  intro pref
  apply List.ext_getElem
  · simp [pref]; wr_omega
  · intro i h1 h2
    by_cases hi : i < k
    · rw [List.getElem_set_ne (by wr_omega)]
      simp only [pref]
      rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega)]
      simp
    · by_cases heq : i = k
      · subst heq
        rw [List.getElem_set_self]
        simp only [pref]
        rw [List.getElem_append_left (by simp)]
        simp
      · rw [List.getElem_set_ne (by wr_omega)]
        simp only [pref]
        rw [List.getElem_append_right (by simp; wr_omega),
          List.getElem_append_right (by simp; wr_omega)]
        simp

public theorem lhRunTxOffs_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lhRunTxOffs) :
    Meets w p fn ((lhRunTxOffsSpec w).withCost fun paths _ => lhRunTxOffsCost paths.length) := by
  sep_enter paths with hpE hpO hw
  dsimp only [lhRunTxOffsCost] at *
  wr_set enc := (Transaction.mk paths).encode with henc
  sep_apply (show Assn.free pOffs paths.length = Assn.list pOffs (List.replicate paths.length 0) by
    simp [Assn.free])
  sep_step
  sep_for (fun k (st0 : ℕ × ℕ) =>
    ⟨[pEnc, paths.length, pOffs, lhRunTxOff paths k, k, st0.1, st0.2],
     k ≤ paths.length, 65 * (paths.length - k) + 15,
     [Assn.list pEnc enc,
      Assn.list pOffs ((List.range k).map (lhRunTxOff paths) ++
        List.replicate (paths.length - k) 0)]⟩) with ⟨lv0, le0⟩
  · have hgl := lhRunTxOff_getElem_lens paths k (by wr_omega)
    have hsucc := lhRunTxOff_succ paths k (by wr_omega)
    have hend : lhRunTxOff paths (k + 1) ≤ enc.length := by
      have h1 : lhRunTxOff paths (k + 1) ≤ lhRunTxOff paths paths.length := by
        unfold lhRunTxOff
        have hsub : (paths.take (k + 1)).length ≤ paths.length := by simp
        have hsp : paths = paths.take (k + 1) ++ paths.drop (k + 1) :=
          (List.take_append_drop (k + 1) paths).symm
        conv_rhs => rw [List.take_length, hsp, List.flatMap_append, List.length_append]
        wr_omega
      rw [lhRunTxOff_end] at h1; exact h1
    sep_step
    rw [txOffs_pref_step paths k (by wr_omega)]
    sep_step
    rw [hgl.2.1] at hlv; subst hlv
    sep_step
    have hle_eq : le = (paths[k]'(by wr_omega)).edges.length := by
      rw [hle]
      have hidx : lhRunTxOff paths k + (paths[k]'(by wr_omega)).verts.length + 1 =
          lhRunTxOff paths k + 1 + (paths[k]'(by wr_omega)).verts.length := by wr_omega
      simp only [hidx]; exact hgl.2.2.2
    subst hle_eq
    sep_step
  · rw [lhRunTxOff_end, Nat.sub_self, List.replicate_zero, List.append_nil]
    sep_run

end MinorDecomp
