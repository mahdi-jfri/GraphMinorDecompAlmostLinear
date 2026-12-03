/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueChords
import WordRAM.Sep.Tactic

/-!
# Glue Procedures for Chord Pieces: Cycle Arcs and Path Joining

Continuation of `MinorDecomp.Nest.BandAlgoGlueChords`:

1. `lcCopyModFwd`, `lcCopyModBwd`, `lcHasEither`, `lcCycleArcAvoidingProc` /
   `lcCycleArcAvoiding_meets`: extract `lcCycleArcAvoiding C u v [a0, a1]` in `O(|C.verts| + 1)`
   without integer division.
2. `lcChordPathJoin` / `lcChordPathJoin_meets`: join two radial subpaths and an avoiding cycle arc
   into `((r1.subpath a1 f1).reverse.append arc.reverse).append (r2.subpath a2 f2)` (`pathW1`,
   `pathW2`) in linear time via `lcCopyRevSlice`.
-/

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std Nest

/-! ## 4. `lcCycleArcAvoidingProc` and Modular Arc Helpers -/

@[expose] public section

/-- Copy `cnt` cyclic elements forward starting at `st` modulo `L = |src|` (`st < L`, `cnt ≤ L`). -/
wram_def lcCopyModFwd (pSrc, L, st, cnt, pDst) {
  for d in 0 .. cnt {
    pos := st + d
    if pos < L {
      idx := pos
    } else {
      idx := pos - L
    }
    v := mem[pSrc + idx]
    mem[pDst + d] := v
  }
  return cnt
}

/-- Specification of `lcCopyModFwd`. -/
def lcCopyModFwdSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × List ℕ) where
  pre := fun ⟨src, st, cnt, dst⟩ args =>
    ⨆ (pSrc : ℕ) (pDst : ℕ),
      ⌜args = [pSrc, src.length, st, cnt, pDst] ∧
        0 < src.length ∧ st < src.length ∧ cnt ≤ src.length ∧ cnt ≤ dst.length ∧
        pSrc + src.length < 2 ^ w ∧ pDst + dst.length < 2 ^ w ∧ 2 * src.length < 2 ^ w⌝ *
      Assn.list pSrc src * Assn.list pDst dst
  post := fun ⟨src, st, cnt, dst⟩ args ret =>
    ⨆ (pSrc : ℕ) (pDst : ℕ),
      let out := (List.range cnt).map fun d => src.getD ((st + d) % src.length) 0
      ⌜args = [pSrc, src.length, st, cnt, pDst] ∧ ret = cnt⌝ *
      Assn.list pSrc src * Assn.list pDst (out ++ dst.drop cnt)

/-- Cost of `lcCopyModFwd`: `O(cnt + 1)`. -/
def lcCopyModFwdCost (cnt : ℕ) : ℕ := 80 * cnt + 40

/-- Copy `cnt` cyclic elements backward starting at `st` modulo `L = |src|` (`st < L`,
`cnt ≤ L + 1`): entry `d` is `src[(st + L - d) % L]`. -/
wram_def lcCopyModBwd (pSrc, L, st, cnt, pDst) {
  for d in 0 .. cnt {
    if st < d {
      idx := st + L - d
    } else {
      idx := st - d
    }
    v := mem[pSrc + idx]
    mem[pDst + d] := v
  }
  return cnt
}

/-- Specification of `lcCopyModBwd`. -/
def lcCopyModBwdSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × List ℕ) where
  pre := fun ⟨src, st, cnt, dst⟩ args =>
    ⨆ (pSrc : ℕ) (pDst : ℕ),
      ⌜args = [pSrc, src.length, st, cnt, pDst] ∧
        0 < src.length ∧ st < src.length ∧ cnt ≤ src.length + 1 ∧ cnt ≤ dst.length ∧
        pSrc + src.length < 2 ^ w ∧ pDst + dst.length < 2 ^ w ∧ 2 * src.length + 2 < 2 ^ w⌝ *
      Assn.list pSrc src * Assn.list pDst dst
  post := fun ⟨src, st, cnt, dst⟩ args ret =>
    ⨆ (pSrc : ℕ) (pDst : ℕ),
      let out := (List.range cnt).map fun d => src.getD ((st + src.length - d) % src.length) 0
      ⌜args = [pSrc, src.length, st, cnt, pDst] ∧ ret = cnt⌝ *
      Assn.list pSrc src * Assn.list pDst (out ++ dst.drop cnt)

/-- Cost of `lcCopyModBwd`: `O(cnt + 1)`. -/
def lcCopyModBwdCost (cnt : ℕ) : ℕ := 80 * cnt + 40

/-- Return `1` if `arr` contains `a0` or `a1`, else `0`. -/
wram_def lcHasEither (pArr, len, a0, a1) {
  bad := 0
  for d in 0 .. len {
    x := mem[pArr + d]
    if x == a0 {
      bad := 1
    } else {
      if x == a1 {
        bad := 1
      }
    }
  }
  return bad
}

/-- Specification of `lcHasEither`. -/
def lcHasEitherSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun ⟨arr, a0, a1⟩ args =>
    ⨆ (pArr : ℕ),
      ⌜args = [pArr, arr.length, a0, a1] ∧
        pArr + arr.length < 2 ^ w ∧ a0 < 2 ^ w ∧ a1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pArr arr
  post := fun ⟨arr, a0, a1⟩ args ret =>
    ⨆ (pArr : ℕ),
      ⌜args = [pArr, arr.length, a0, a1] ∧
        ret = if arr.any (fun z => decide (z ∈ [a0, a1])) then 1 else 0⌝ *
      Assn.list pArr arr

/-- Cost of `lcHasEither`: `O(|arr| + 1)`. -/
def lcHasEitherCost (len : ℕ) : ℕ := 70 * len + 40

/-- Extract `lcCycleArcAvoiding C u v [a0, a1]` into `(pOutV, pOutE)` in `O(|C.verts| + 1)`. -/
wram_def lcCycleArcAvoidingProc (findIdx copyFwd copyBwd hasEither : ℕ)
    (pCV, pCE, L, u, v, a0, a1, pOutV, pOutE) {
  iu := findIdx(pCV, L, u)
  iv := findIdx(pCV, L, v)
  if iv < iu {
    fwd := iv + L - iu
  } else {
    fwd := iv - iu
  }
  r0 := copyFwd(pCV, L, iu, fwd + 1, pOutV)
  bad := hasEither(pOutV, fwd + 1, a0, a1)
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

/-- Input of `lcCycleArcAvoidingProc`. -/
structure CycleArcInput where
  C : Cycle
  u : ℕ
  v : ℕ
  a0 : ℕ
  a1 : ℕ

/-- Specification of `lcCycleArcAvoidingProc`: writes `arc := lcCycleArcAvoiding C u v [a0, a1]`
to `(pOutV, pOutE)` and returns `arc.edges.length`. -/
def lcCycleArcAvoidingSpec (w : ℕ) : Spec CycleArcInput where
  pre := fun x args =>
    ⨆ (pCV : ℕ) (pCE : ℕ) (pOutV : ℕ) (pOutE : ℕ),
      let L := x.C.verts.length
      ⌜args = [pCV, pCE, L, x.u, x.v, x.a0, x.a1, pOutV, pOutE] ∧
        x.C.edges.length = L ∧ 0 < L ∧ x.u ∈ x.C.verts ∧ x.v ∈ x.C.verts ∧
        pCV + L < 2 ^ w ∧ pCE + L < 2 ^ w ∧
        pOutV + L + 1 < 2 ^ w ∧ pOutE + L < 2 ^ w ∧
        2 * L + 2 < 2 ^ w ∧ x.u < 2 ^ w ∧ x.v < 2 ^ w ∧ x.a0 < 2 ^ w ∧ x.a1 < 2 ^ w⌝ *
      Assn.list pCV x.C.verts * Assn.list pCE x.C.edges *
      Assn.free pOutV (L + 1) * Assn.free pOutE L
  post := fun x args ret =>
    ⨆ (pCV : ℕ) (pCE : ℕ) (pOutV : ℕ) (pOutE : ℕ),
      let L := x.C.verts.length
      let arc := lcCycleArcAvoiding x.C x.u x.v [x.a0, x.a1]
      ⌜args = [pCV, pCE, L, x.u, x.v, x.a0, x.a1, pOutV, pOutE] ∧
        ret = arc.edges.length ∧ arc.edges.length + 1 = arc.verts.length ∧
        arc.edges.length ≤ L⌝ *
      Assn.list pCV x.C.verts * Assn.list pCE x.C.edges *
      Assn.list pOutV arc.verts * Assn.block (pOutV + arc.verts.length) (L + 1 - arc.verts.length) *
      Assn.list pOutE arc.edges * Assn.block (pOutE + arc.edges.length) (L - arc.edges.length)

/-- Cost of `lcCycleArcAvoidingProc`: `O(|C.verts| + 1)`. -/
def lcCycleArcAvoidingCost (L : ℕ) : ℕ := 680 * L + 440

end

private lemma list_set_drop_step (pref dst : List ℕ) (d v : ℕ)
    (hpref : pref.length = d) (hd : d < dst.length) :
    (pref ++ dst.drop d).set d v = (pref ++ [v]) ++ dst.drop (d + 1) := by
  apply List.ext_getElem
  · simp; wr_omega
  · intro i h1 h2
    by_cases hi : i < d
    · rw [List.getElem_set_ne (by wr_omega), List.getElem_append_left (by wr_omega),
        List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by wr_omega)]
    · by_cases heq : i = d
      · subst heq
        rw [List.getElem_set_self, List.getElem_append_left (by simp; wr_omega),
          List.getElem_append_right (by wr_omega)]
        simp [hpref]
      · rw [List.getElem_set_ne (by wr_omega), List.getElem_append_right (by wr_omega),
          List.getElem_append_right (by simp; wr_omega), List.getElem_drop, List.getElem_drop]
        congr 1; simp [hpref]; wr_omega

private lemma glue_list_pad_block (p : ℕ) (xs rest : List ℕ) :
    Assn.list p (xs ++ rest) ≤ Assn.list p xs * Assn.block (p + xs.length) rest.length := by
  rw [Assn.list_append]
  exact mul_le_mul_right (Assn.list_le_block rfl) _

private lemma glue_list_pad_free (p : ℕ) (xs : List ℕ) (r : ℕ) :
    Assn.list p (xs ++ List.replicate r 0) = Assn.list p xs * Assn.free (p + xs.length) r := by
  rw [Assn.list_append]; rfl

public theorem lcCopyModFwd_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lcCopyModFwd) :
    Meets w p fn ((lcCopyModFwdSpec w).withCost fun x _ => lcCopyModFwdCost x.2.2.1) := by
  sep_enter ⟨src, st, cnt, dst⟩ with hLpos hst hcnt hcap hpS hpD h2L
  dsimp only [lcCopyModFwdCost] at *
  wr_set L := src.length with hL
  sep_for (fun d (st0 : ℕ × ℕ × ℕ) =>
    let pref := (List.range d).map fun k => src.getD ((st + k) % L) 0
    ⟨[pSrc, L, st, cnt, pDst, d, st0.1, st0.2.1, st0.2.2],
     d ≤ cnt, 60 * (cnt - d) + 15,
     [Assn.list pSrc src, Assn.list pDst (pref ++ dst.drop d)]⟩) with ⟨pos0, idx0, v0⟩
  · wr_set pref := (List.range d).map fun k => src.getD ((st + k) % L) 0
    have hdstL : (pref ++ dst.drop d).length = dst.length := by simp [pref]; wr_omega
    have hprefS : (List.range (d + 1)).map (fun k => src.getD ((st + k) % L) 0) =
        pref ++ [src.getD ((st + d) % L) 0] := by
      rw [List.range_succ, List.map_append]; rfl
    sep_step
    sep_step
    · have hmod : (st + d) % L = st + d := Nat.mod_eq_of_lt (by wr_omega)
      have hgv : src[st + d]'(by wr_omega) = src.getD ((st + d) % L) 0 := by
        rw [hmod, List.getD_eq_getElem _ _ (by wr_omega)]
      sep_step
      sep_step
      sep_step
      rw [list_set_drop_step pref dst d _ (by simp [pref]) (by wr_omega), hv, hgv, ← hprefS]
    · have hmod : (st + d) % L = st + d - L := by
        have h1 : st + d = (st + d - L) + L := by wr_omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
      have hgv : src[st + d - L]'(by wr_omega) = src.getD ((st + d) % L) 0 := by
        rw [hmod, List.getD_eq_getElem _ _ (by wr_omega)]
      sep_step
      subst hidx
      sep_step
      sep_step
      rw [list_set_drop_step pref dst d _ (by simp [pref]) (by wr_omega), hv, hgv, ← hprefS]
  · sep_run

public theorem lcCopyModBwd_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lcCopyModBwd) :
    Meets w p fn ((lcCopyModBwdSpec w).withCost fun x _ => lcCopyModBwdCost x.2.2.1) := by
  sep_enter ⟨src, st, cnt, dst⟩ with hLpos hst hcnt hcap hpS hpD h2L
  dsimp only [lcCopyModBwdCost] at *
  wr_set L := src.length with hL
  sep_for (fun d (st0 : ℕ × ℕ) =>
    let pref := (List.range d).map fun k => src.getD ((st + L - k) % L) 0
    ⟨[pSrc, L, st, cnt, pDst, d, st0.1, st0.2],
     d ≤ cnt, 60 * (cnt - d) + 15,
     [Assn.list pSrc src, Assn.list pDst (pref ++ dst.drop d)]⟩) with ⟨idx0, v0⟩
  · wr_set pref := (List.range d).map fun k => src.getD ((st + L - k) % L) 0
    have hdstL : (pref ++ dst.drop d).length = dst.length := by simp [pref]; wr_omega
    have hprefS : (List.range (d + 1)).map (fun k => src.getD ((st + L - k) % L) 0) =
        pref ++ [src.getD ((st + L - d) % L) 0] := by
      rw [List.range_succ, List.map_append]; rfl
    sep_step
    · have hmod : (st + L - d) % L = st + L - d := Nat.mod_eq_of_lt (by wr_omega)
      have hgv : src[st + L - d]'(by wr_omega) = src.getD ((st + L - d) % L) 0 := by
        rw [hmod, List.getD_eq_getElem _ _ (by wr_omega)]
      sep_step
      subst hidx
      sep_step
      sep_step
      rw [list_set_drop_step pref dst d _ (by simp [pref]) (by wr_omega), hv, hgv, ← hprefS]
    · have hmod : (st + L - d) % L = st - d := by
        have h1 : st + L - d = (st - d) + L := by wr_omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
      have hgv : src[st - d]'(by wr_omega) = src.getD ((st + L - d) % L) 0 := by
        rw [hmod, List.getD_eq_getElem _ _ (by wr_omega)]
      sep_step
      sep_step
      sep_step
      rw [list_set_drop_step pref dst d _ (by simp [pref]) (by wr_omega), hv, hgv, ← hprefS]
  · sep_run

public theorem lcHasEither_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lcHasEither) :
    Meets w p fn ((lcHasEitherSpec w).withCost fun x _ => lcHasEitherCost x.1.length) := by
  sep_enter ⟨arr, a0, a1⟩ with hpA ha0 ha1 hw
  dsimp only [lcHasEitherCost] at *
  sep_step
  sep_for (fun d (x0 : ℕ) =>
    ⟨[pArr, arr.length, a0, a1,
      if (arr.take d).any (fun z => decide (z ∈ [a0, a1])) then 1 else 0, d, x0],
     d ≤ arr.length, 50 * (arr.length - d) + 15,
     [Assn.list pArr arr]⟩) with x0
  · have htakeS : (arr.take (d + 1)).any (fun z => decide (z ∈ [a0, a1])) =
        ((arr.take d).any (fun z => decide (z ∈ [a0, a1])) ||
          decide (arr[d]'(by wr_omega) ∈ [a0, a1])) := by
      rw [List.take_succ_eq_append_getElem (by wr_omega), List.any_append]; simp
    sep_step
    sep_step
    · sep_step
      rw [htakeS, show decide (arr[d]'(by wr_omega) ∈ [a0, a1]) = true by simp [hcond],
        Bool.or_true]; simp
    · sep_step
      · sep_step
        rw [htakeS, show decide (arr[d]'(by wr_omega) ∈ [a0, a1]) = true by simp [hcond_1],
          Bool.or_true]; simp
      · sep_step
        rw [htakeS, show decide (arr[d]'(by wr_omega) ∈ [a0, a1]) = false by simp [hcond, hcond_1],
          Bool.or_false]
  · rw [List.take_length]
    sep_run

private lemma bwd_verts_eq_copyModBwd {C : Cycle} {iu iv : ℕ}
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
    rw [show bwd + 1 - 1 - d = bwd - d by wr_omega]
    congr 1
    have hb : iv + (bwd - d) = (iu + L - d) ∨ iv + (bwd - d) = (iu + L - d) + L ∨
        iv + (bwd - d) + L = (iu + L - d) := by
      by_cases hle : iu ≤ iv
      · have hf : fwd = iv - iu := ite_eq_left hle
        have hbw : bwd = L - (iv - iu) := by simp [bwd, hf]
        wr_omega
      · have hf : fwd = iv + L - iu := ite_eq_right hle
        have hbw : bwd = L - (iv + L - iu) := by simp [bwd, hf]
        wr_omega
    rcases hb with h | h | h
    · rw [h]
    · rw [h, Nat.add_mod_right]
    · rw [← h, Nat.add_mod_right]

private lemma bwd_edges_eq_copyModBwd {C : Cycle} {iu iv : ℕ}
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
public theorem lcCycleArcAvoiding_meets {w : ℕ} {p : Program}
    {fn findIdx copyFwd copyBwd hasEither : ℕ}
    (hp : p.procs[fn]? = some (lcCycleArcAvoidingProc findIdx copyFwd copyBwd hasEither))
    (hfi : Meets w p findIdx ((cropFindIdxSpec w).withCost fun x _ => cropFindIdxCost x.1.length))
    (hcf : Meets w p copyFwd ((lcCopyModFwdSpec w).withCost fun x _ => lcCopyModFwdCost x.2.2.1))
    (hcb : Meets w p copyBwd ((lcCopyModBwdSpec w).withCost fun x _ => lcCopyModBwdCost x.2.2.1))
    (hhe : Meets w p hasEither ((lcHasEitherSpec w).withCost fun x _ => lcHasEitherCost x.1.length)) :
    Meets w p fn ((lcCycleArcAvoidingSpec w).withCost fun x _ =>
      lcCycleArcAvoidingCost x.C.verts.length) := by
  sep_enter x with hEL hLpos hu hv hpCV hpCE hpOV hpOE h2L huw hvw ha0w ha1w
  rcases x with ⟨C, u, v, a0, a1⟩
  dsimp only [lcCycleArcAvoidingCost] at *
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
    bwd_verts_eq_copyModBwd hiuL hivL
  have hBwdEeq : pBwdE = (List.range bwd).map fun d =>
      C.edges.getD (((if iu = 0 then L - 1 else iu - 1) + L - d) % L) 0 :=
    bwd_edges_eq_copyModBwd hiuL hivL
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
    sep_step from (pFwdV, a0, a1)
    wr_set isBad := pFwdV.any (fun z => decide (z ∈ [a0, a1])) with hisBad
    sep_step
    · have hbadF : isBad = false := by
        cases hb : isBad with
        | false => rfl
        | true => rw [hb] at hbad; simp at hbad; wr_omega
      have harc : lcCycleArcAvoiding C u v [a0, a1] = Path.mk pFwdV pFwdE := by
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
      dsimp only [cropFindIdxCost, lcCopyModFwdCost, lcHasEitherCost]
      sep_step; simp only [harc, hpFwdVL, hpFwdEL, ← hL]; sep_entail
      exact lcCycleArcAvoiding_edges_le hu hv
    · have hbadT : isBad = true := by
        cases hb : isBad with
        | true => rfl
        | false => rw [hb] at hbad; simp at hbad; wr_omega
      have harc : lcCycleArcAvoiding C u v [a0, a1] = Path.mk pBwdV pBwdE := by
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
      dsimp only [cropFindIdxCost, lcCopyModFwdCost, lcCopyModBwdCost, lcHasEitherCost]
      sep_step; simp only [harc, hpBwdVL, hpBwdEL, ← hL]; sep_entail
      exact lcCycleArcAvoiding_edges_le hu hv
  · have hfwd_eq : iv - iu = fwd := by simp only [fwd, ite_eq_left (by wr_omega : iu ≤ iv)]
    sep_step
    rw [hfwd_eq]
    sep_step from (C.verts, iu, fwd + 1, List.replicate (L + 1) 0)
    sep_apply (Assn.list_append pOutV pFwdV ((List.replicate (L + 1) 0).drop (fwd + 1)))
    have hpOV_fwd : pOutV + pFwdV.length < 2 ^ w := by wr_omega
    sep_step from (pFwdV, a0, a1)
    wr_set isBad := pFwdV.any (fun z => decide (z ∈ [a0, a1])) with hisBad
    sep_step
    · have hbadF : isBad = false := by
        cases hb : isBad with
        | false => rfl
        | true => rw [hb] at hbad; simp at hbad; wr_omega
      have harc : lcCycleArcAvoiding C u v [a0, a1] = Path.mk pFwdV pFwdE := by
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
      dsimp only [cropFindIdxCost, lcCopyModFwdCost, lcHasEitherCost]
      sep_step; simp only [harc, hpFwdVL, hpFwdEL, ← hL]; sep_entail
      exact lcCycleArcAvoiding_edges_le hu hv
    · have hbadT : isBad = true := by
        cases hb : isBad with
        | true => rfl
        | false => rw [hb] at hbad; simp at hbad; wr_omega
      have harc : lcCycleArcAvoiding C u v [a0, a1] = Path.mk pBwdV pBwdE := by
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
        dsimp only [cropFindIdxCost, lcCopyModFwdCost, lcCopyModBwdCost, lcHasEitherCost]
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
        dsimp only [cropFindIdxCost, lcCopyModFwdCost, lcCopyModBwdCost, lcHasEitherCost]
        sep_step; simp only [harc, hpBwdVL, hpBwdEL, ← hL]; sep_entail
        exact lcCycleArcAvoiding_edges_le hu hv

/-! ## 5. `lcChordPathJoin` -/

@[expose] public section

/-- Join `((r1.subpath a1 f1).reverse.append arc.reverse).append (r2.subpath a2 f2)` into
`(pOutV, pOutE)` using `lcCopyRevSlice`, returning the joined path's edge count (`|verts| = ret + 1`). -/
wram_def lcChordPathJoin (copyRev : ℕ)
    (pR1V, pR1E, a1, f1, pArcV, pArcE, la, pR2V, pR2E, a2, f2, pOutV, pOutE) {
  l1 := f1 - a1
  l2 := f2 - a2
  r0 := copyRev(pR1V, a1, l1 + 1, pOutV, 0, 1)
  r1 := copyRev(pArcV, 0, la, pOutV, l1 + 1, 1)
  r2 := copyRev(pR2V, a2 + 1, l2, pOutV, l1 + 1 + la, 0)
  r3 := copyRev(pR1E, a1, l1, pOutE, 0, 1)
  r4 := copyRev(pArcE, 0, la, pOutE, l1, 1)
  r5 := copyRev(pR2E, a2, l2, pOutE, l1 + la, 0)
  return l1 + la + l2
}

/-- Input of `lcChordPathJoin`. -/
structure ChordPathJoinInput where
  r1 : Path
  a1 : ℕ
  f1 : ℕ
  arc : Path
  r2 : Path
  a2 : ℕ
  f2 : ℕ
  capV : ℕ
  capE : ℕ

/-- Specification of `lcChordPathJoin`: writes `lcChordPathDet r1 a1 f1 arc r2 a2 f2` to
`(pOutV, pOutE)` and returns its edge count. -/
def lcChordPathJoinSpec (w : ℕ) : Spec ChordPathJoinInput where
  pre := fun x args =>
    ⨆ (pR1V : ℕ) (pR1E : ℕ) (pArcV : ℕ) (pArcE : ℕ) (pR2V : ℕ) (pR2E : ℕ)
      (pOutV : ℕ) (pOutE : ℕ),
      let l1 := x.f1 - x.a1
      let la := x.arc.edges.length
      let l2 := x.f2 - x.a2
      ⌜args = [pR1V, pR1E, x.a1, x.f1, pArcV, pArcE, la, pR2V, pR2E, x.a2, x.f2, pOutV, pOutE] ∧
        x.a1 ≤ x.f1 ∧ x.f1 < x.r1.verts.length ∧ x.f1 ≤ x.r1.edges.length ∧
        la + 1 = x.arc.verts.length ∧
        x.a2 ≤ x.f2 ∧ x.f2 < x.r2.verts.length ∧ x.f2 ≤ x.r2.edges.length ∧
        l1 + la + l2 + 1 ≤ x.capV ∧ l1 + la + l2 ≤ x.capE ∧
        pR1V + x.r1.verts.length < 2 ^ w ∧ pR1E + x.r1.edges.length < 2 ^ w ∧
        pArcV + x.arc.verts.length < 2 ^ w ∧ pArcE + la < 2 ^ w ∧
        pR2V + x.r2.verts.length < 2 ^ w ∧ pR2E + x.r2.edges.length < 2 ^ w ∧
        pOutV + x.capV < 2 ^ w ∧ pOutE + x.capE < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pR1V x.r1.verts * Assn.list pR1E x.r1.edges *
      Assn.list pArcV x.arc.verts * Assn.list pArcE x.arc.edges *
      Assn.list pR2V x.r2.verts * Assn.list pR2E x.r2.edges *
      Assn.free pOutV x.capV * Assn.free pOutE x.capE
  post := fun x args ret =>
    ⨆ (pR1V : ℕ) (pR1E : ℕ) (pArcV : ℕ) (pArcE : ℕ) (pR2V : ℕ) (pR2E : ℕ)
      (pOutV : ℕ) (pOutE : ℕ),
      let P := lcChordPathDet x.r1 x.a1 x.f1 x.arc x.r2 x.a2 x.f2
      ⌜args = [pR1V, pR1E, x.a1, x.f1, pArcV, pArcE, x.arc.edges.length,
          pR2V, pR2E, x.a2, x.f2, pOutV, pOutE] ∧
        ret = P.edges.length ∧ P.edges.length + 1 = P.verts.length⌝ *
      Assn.list pR1V x.r1.verts * Assn.list pR1E x.r1.edges *
      Assn.list pArcV x.arc.verts * Assn.list pArcE x.arc.edges *
      Assn.list pR2V x.r2.verts * Assn.list pR2E x.r2.edges *
      Assn.list pOutV P.verts * Assn.free (pOutV + P.verts.length) (x.capV - P.verts.length) *
      Assn.list pOutE P.edges * Assn.free (pOutE + P.edges.length) (x.capE - P.edges.length)

/-- Cost of `lcChordPathJoin`: `O((f1 - a1) + |arc.edges| + (f2 - a2) + 1)`. -/
def lcChordPathJoinCost (x : ChordPathJoinInput) : ℕ :=
  140 * ((x.f1 - x.a1) + x.arc.edges.length + (x.f2 - x.a2)) + 360

end


set_option maxHeartbeats 1200000 in
public theorem lcChordPathJoin_meets {w : ℕ} {p : Program} {fn copyRev : ℕ}
    (hp : p.procs[fn]? = some (lcChordPathJoin copyRev))
    (hcr : Meets w p copyRev ((lcCopyRevSliceSpec w).withCost fun x _ => lcCopyRevSliceCost x.len)) :
    Meets w p fn ((lcChordPathJoinSpec w).withCost fun x _ => lcChordPathJoinCost x) := by
  sep_enter x with ha1 hf1V hf1E harc ha2 hf2V hf2E hcapV hcapE hp1V hp1E hpAV hpAE hp2V hp2E hpOV hpOE hw
  rcases x with ⟨r1, a1, f1, arc, r2, a2, f2, capV, capE⟩
  dsimp only [lcChordPathJoinCost] at *
  wr_set l1 := f1 - a1
  wr_set la := arc.edges.length
  wr_set l2 := f2 - a2
  wr_set P := lcChordPathDet r1 a1 f1 arc r2 a2 f2 with hP
  have hPVL : P.verts.length = l1 + la + l2 + 1 := lcChordPathDet_verts_length harc
  have hPEL : P.edges.length = l1 + la + l2 := lcChordPathDet_edges_length r1 arc r2 a1 f1 a2 f2
  have hV1 : ((r1.verts.drop a1).take (l1 + 1)).reverse = (r1.subpath a1 f1).verts.reverse := by
    rw [lcSubpath_verts_eq_slice ha1 hf1V]
  have hV2 : ((arc.verts.drop 0).take la).reverse = arc.verts.reverse.tail := by
    rw [List.drop_zero, lcReverse_tail_eq_take_reverse (by wr_omega)]
    congr 2; wr_omega
  have hV3 : (r2.verts.drop (a2 + 1)).take l2 = (r2.subpath a2 f2).verts.tail :=
    (lcSubpath_verts_tail_eq_slice ha2 hf2V).symm
  have hE1 : ((r1.edges.drop a1).take l1).reverse = (r1.subpath a1 f1).edges.reverse := by
    rw [lcSubpath_edges_eq_slice ha1 hf1E]
  have hE2 : ((arc.edges.drop 0).take la).reverse = arc.edges.reverse := by
    simp [la]
  have hE3 : (r2.edges.drop a2).take l2 = (r2.subpath a2 f2).edges :=
    (lcSubpath_edges_eq_slice ha2 hf2E).symm
  have hPV : P.verts =
      (r1.subpath a1 f1).verts.reverse ++ arc.verts.reverse.tail ++ (r2.subpath a2 f2).verts.tail := by
    simp [P, lcChordPathDet, Path.append, Path.reverse]
  have hPE : P.edges =
      (r1.subpath a1 f1).edges.reverse ++ arc.edges.reverse ++ (r2.subpath a2 f2).edges := by
    simp [P, lcChordPathDet, Path.append, Path.reverse]
  sep_apply (show Assn.free pOutV capV = Assn.list pOutV (List.replicate capV 0) by
    simp [Assn.free])
  sep_apply (show Assn.free pOutE capE = Assn.list pOutE (List.replicate capE 0) by
    simp [Assn.free])
  sep_step; sep_step
  -- Vertices: 3 calls
  sep_step from (⟨r1.verts, a1, l1 + 1, List.replicate capV 0, 0, 1⟩ : CopyRevSliceInput)
  simp only [show (1 : ℕ) ≠ 0 by wr_omega, ↓reduceIte, hV1]
  have hlenV1 : (r1.subpath a1 f1).verts.reverse.length = l1 + 1 := by simp [Path.subpath, l1]
  rw [glue_list_patch_zero _ (l1 + 1) capV hlenV1]
  sep_step from (⟨arc.verts, 0, la,
    (r1.subpath a1 f1).verts.reverse ++ List.replicate (capV - (l1 + 1)) 0, l1 + 1, 1⟩ :
    CopyRevSliceInput)
  simp only [show (1 : ℕ) ≠ 0 by wr_omega, ↓reduceIte, hV2]
  have hlenAT : arc.verts.reverse.tail.length = la := by simp; wr_omega
  rw [glue_list_patch_prefix _ arc.verts.reverse.tail (l1 + 1) la (capV - (l1 + 1)) hlenV1 hlenAT]
  have hlenV2 : ((r1.subpath a1 f1).verts.reverse ++ arc.verts.reverse.tail).length = l1 + 1 + la := by
    simp [hlenV1]; wr_omega
  sep_step from (⟨r2.verts, a2 + 1, l2,
    ((r1.subpath a1 f1).verts.reverse ++ arc.verts.reverse.tail) ++
      List.replicate (capV - (l1 + 1) - la) 0,
    l1 + 1 + la, 0⟩ : CopyRevSliceInput)
  simp only [↓reduceIte, hV3]
  have hlenR2V : (r2.subpath a2 f2).verts.tail.length = l2 := by simp [Path.subpath, l2]
  rw [glue_list_patch_prefix _ (r2.subpath a2 f2).verts.tail (l1 + 1 + la) l2 _ hlenV2 hlenR2V, ← hPV]
  -- Edges: 3 calls
  sep_step from (⟨r1.edges, a1, l1, List.replicate capE 0, 0, 1⟩ : CopyRevSliceInput)
  simp only [show (1 : ℕ) ≠ 0 by wr_omega, ↓reduceIte, hE1]
  have hlenE1 : (r1.subpath a1 f1).edges.reverse.length = l1 := by simp [Path.subpath, l1]
  rw [glue_list_patch_zero _ l1 capE hlenE1]
  sep_step from (⟨arc.edges, 0, la,
    (r1.subpath a1 f1).edges.reverse ++ List.replicate (capE - l1) 0, l1, 1⟩ :
    CopyRevSliceInput)
  simp only [show (1 : ℕ) ≠ 0 by wr_omega, ↓reduceIte, hE2]
  have hlenAE : arc.edges.reverse.length = la := by simp [la]
  rw [glue_list_patch_prefix _ arc.edges.reverse l1 la (capE - l1) hlenE1 hlenAE]
  have hlenE2 : ((r1.subpath a1 f1).edges.reverse ++ arc.edges.reverse).length = l1 + la := by
    simp [hlenE1, hlenAE]
  sep_step from (⟨r2.edges, a2, l2,
    ((r1.subpath a1 f1).edges.reverse ++ arc.edges.reverse) ++
      List.replicate (capE - l1 - la) 0,
    l1 + la, 0⟩ : CopyRevSliceInput)
  simp only [↓reduceIte, hE3]
  have hlenR2E : (r2.subpath a2 f2).edges.length = l2 := by simp [Path.subpath, l2]
  rw [glue_list_patch_prefix _ (r2.subpath a2 f2).edges (l1 + la) l2 _ hlenE2 hlenR2E, ← hPE]
  -- Convert padding tails back to Assn.free
  sep_apply (glue_list_pad_free pOutV P.verts _)
  sep_apply (glue_list_pad_free pOutE P.edges _)
  rw [show capV - (l1 + 1) - la - l2 = capV - P.verts.length by wr_omega,
    show capE - l1 - la - l2 = capE - P.edges.length by wr_omega]
  dsimp only [lcCopyRevSliceCost]
  sep_run <;> simp only [← hP, hPEL, hPVL, l1, la, l2]

end MinorDecomp
