/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueStrip
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Glue procedures of the band programs: strip decode (part 2)

Provides the remaining building blocks for `lcDecodeStrip`, on top of
`BandAlgoGlueStrip.lean`:
1. `lcMapRevSlice`: maps a slice `(src.drop off).take len` through `tbl`, forwards (`rev = 0`) or
   reversed (`rev ≠ 0`).
2. `lcPullTxPath`: pulls path `k` of a transaction through `(vInv, eInv)` forwards or reversed
   (`pullSt (rails_g[8n - 2])` and `(pullSt (rails_g[1])).reverse`).
3. `lcStripTables`: computes `Zl`, `zMask`, `origV`, `vInv`, `embV`, `origE`, `eInv`, `embE`
   via `"bc.ascCompact"`, `"bc.mapIdxSlice"` and `lcSetSlice`.
4. `lcStripEnds`: computes `[x1, xR, yR, y1, i1, iR, jR, j1]`, `inX`, `inY` from `rails_g`,
   `rails_S`, `XQ`, `YQd`, `keptV`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

public section

private theorem list_getElem_last (vs : List ℕ) (h : 0 < vs.length) :
    vs[vs.length - 1]'(by wr_omega) = vs.getLastD 0 := by
  cases vs with
  | nil => simp at h
  | cons a as =>
    induction as generalizing a with
    | nil => rfl
    | cons b bs ih => simpa using ih b

/-- For a nonempty path, `P.encode.getD P.verts.length 0 = P.last`. -/
theorem glue_path_encode_last {P : Path} (h : 0 < P.verts.length) :
    P.encode.getD P.verts.length 0 = P.last := by
  rcases P with ⟨vs, es⟩
  dsimp only [Path.last] at *
  have hE : (Path.mk vs es).encode = (vs.length :: vs) ++ (es.length :: es) := by
    simp [Path.encode, encList]
  rw [hE, List.getD_eq_getElem _ _ (by simp), List.getElem_append_left (by simp)]
  have hget : (vs.length :: vs)[vs.length]'(by simp) = vs[vs.length - 1]'(by wr_omega) := by
    cases vs with
    | nil => simp at h
    | cons a as => simp
  rw [hget]
  exact list_getElem_last vs h

/-- Pulling a path through a table that agrees with `ascInvTable` on marked vertices/edges. -/
theorem pullPath_congr {vInv vInv' eInv eInv' : ℕ → ℕ} {P : Path}
    (hv : ∀ v ∈ P.verts, vInv v = vInv' v) (he : ∀ e ∈ P.edges, eInv e = eInv' e) :
    pullPath vInv eInv P = pullPath vInv' eInv' P := by
  unfold pullPath
  congr 1
  · exact List.map_congr_left hv
  · exact List.map_congr_left he

end

/-! ## 1. `lcMapRevSlice`: map a slice through a table, forwards or reversed -/

@[expose] public section

/-- Map `(src.drop off).take len` through `tbl` into `pOut`, forwards if `rev = 0` and reversed
otherwise. -/
wram_def lcMapRevSlice (pSrc, off, len, pTbl, pOut, rev) {
  for i in 0 .. len {
    if rev == 0 {
      v := mem[pSrc + off + i]
      nv := mem[pTbl + v]
      mem[pOut + i] := nv
    } else {
      j := len - 1 - i
      v := mem[pSrc + off + j]
      nv := mem[pTbl + v]
      mem[pOut + i] := nv
    }
  }
  return len
}

/-- Input of `lcMapRevSlice`. -/
structure MapRevSliceInput where
  src : List ℕ
  off : ℕ
  len : ℕ
  tbl : List ℕ
  rev : ℕ

/-- The post owns `((src.drop off).take len).map (tbl.getD · 0)` (reversed if `rev ≠ 0`). -/
def lcMapRevSliceSpec (w : ℕ) : Spec MapRevSliceInput where
  pre := fun x args =>
    ⨆ (pSrc : ℕ) (pTbl : ℕ) (pOut : ℕ),
      ⌜args = [pSrc, x.off, x.len, pTbl, pOut, x.rev] ∧
        x.off + x.len ≤ x.src.length ∧
        (∀ v ∈ (x.src.drop x.off).take x.len, v < x.tbl.length) ∧
        pSrc + x.src.length < 2 ^ w ∧ pTbl + x.tbl.length < 2 ^ w ∧
        pOut + x.len < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pSrc x.src * Assn.list pTbl x.tbl * Assn.free pOut x.len
  post := fun x args ret =>
    ⨆ (pSrc : ℕ) (pTbl : ℕ) (pOut : ℕ),
      let Y := ((x.src.drop x.off).take x.len).map (x.tbl.getD · 0)
      ⌜args = [pSrc, x.off, x.len, pTbl, pOut, x.rev] ∧ ret = x.len⌝ *
      Assn.list pSrc x.src * Assn.list pTbl x.tbl *
      Assn.list pOut (if x.rev = 0 then Y else Y.reverse)

/-- Cost of `lcMapRevSlice`: `O(len + 1)`. -/
def lcMapRevSliceCost (len : ℕ) : ℕ := 85 * len + 30

end

public theorem lcMapRevSlice_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lcMapRevSlice) :
    Meets w p fn ((lcMapRevSliceSpec w).withCost fun x _ => lcMapRevSliceCost x.len) := by
  sep_enter x with hle hlt hpS hpT hpO hw
  rcases x with ⟨S, off, len, T, rev⟩
  dsimp only [lcMapRevSliceCost] at *
  wr_set sl := (S.drop off).take len with hsl
  wr_set Y := sl.map (T.getD · 0) with hY
  wr_set X := if rev = 0 then Y else Y.reverse with hX
  have hslL : sl.length = len := by simp [sl]; wr_omega
  have hYL : Y.length = len := by simp [Y, hslL]
  have hXL : X.length = len := by simp only [X]; split_ifs <;> simp [hYL]
  let g : ℕ → ℕ := fun i => X.getD i 0
  sep_apply (show Assn.free pOut len = Assn.list pOut (glueTabPref len 0 g) by
    rw [glueTabPref_zero]; rfl)
  sep_for (fun i (st : ℕ × ℕ × ℕ) =>
    ⟨[pSrc, off, len, pTbl, pOut, rev, i, st.1, st.2.1, st.2.2],
     i ≤ len, 65 * (len - i) + 4,
     [Assn.list pSrc S, Assn.list pTbl T, Assn.list pOut (glueTabPref len i g)]⟩)
    with ⟨v0, nv0, j0⟩
  · have hi : i < len := by wr_omega
    have hPL := glueTabPref_length g (le_of_lt hi)
    sep_step
    · have hsi : S[off + i]'(by wr_omega) < T.length := hlt _ (by
        rw [List.mem_iff_getElem]
        exact ⟨i, by wr_omega, by simp [sl, List.getElem_take, List.getElem_drop]⟩)
      sep_step; subst hv
      sep_step
      have hset := glueTabPref_set_of g hi (v := T[S[off + i]'(by wr_omega)]'hsi) (by
        show _ = X.getD i 0
        rw [List.getD_eq_getElem _ _ (by wr_omega)]
        simp only [X, hcond, ↓reduceIte, Y, List.getElem_map, sl, List.getElem_take,
          List.getElem_drop]
        exact (List.getD_eq_getElem T 0 hsi).symm)
      sep_step
    · have hri : len - 1 - i < len := by wr_omega
      have hsi : S[off + (len - 1 - i)]'(by wr_omega) < T.length := hlt _ (by
        rw [List.mem_iff_getElem]
        exact ⟨len - 1 - i, by wr_omega, by simp [sl, List.getElem_take, List.getElem_drop]⟩)
      sep_step; subst hj
      sep_step; subst hv
      sep_step
      have hset := glueTabPref_set_of g hi (v := T[S[off + (len - 1 - i)]'(by wr_omega)]'hsi) (by
        show _ = X.getD i 0
        rw [List.getD_eq_getElem _ _ (by wr_omega)]
        simp only [X, hcond, ↓reduceIte, List.getElem_reverse, hYL, Y, List.getElem_map,
          sl, List.getElem_take, List.getElem_drop]
        exact (List.getD_eq_getElem T 0 hsi).symm)
      sep_step
  · have hfin : glueTabPref len len g = X := by
      rw [glueTabPref_self, show len = X.length from hXL.symm, glue_tab_getD]
    rw [hfin]
    sep_run

/-! ## 2. `lcPullTxPath`: pull one path of a transaction through `(vInv, eInv)` -/

@[expose] public section

/-- Pull path `k` of the transaction at `pTx` through `pVInv` and `pEInv`, writing its vertices
to `pOutV` and edges to `pOutE` (reversed when `rev ≠ 0`). Return the number of vertices. -/
wram_def lcPullTxPath (txOff mapRev : ℕ) (pTx, k, rev, pVInv, pEInv, pOutV, pOutE) {
  q := txOff(pTx, k)
  nv := mem[pTx + q]
  ne := mem[pTx + q + 1 + nv]
  r1 := mapRev(pTx, q + 1, nv, pVInv, pOutV, rev)
  r2 := mapRev(pTx, q + 2 + nv, ne, pEInv, pOutE, rev)
  return nv
}

/-- Input of `lcPullTxPath`. -/
structure PullTxPathInput where
  Ps : List Path
  k : ℕ
  rev : ℕ
  vInv : List ℕ
  eInv : List ℕ

/-- The post owns `(if rev = 0 then P' else P'.reverse).verts` at `pOutV` and `.edges` at `pOutE`,
where `P' = pullPath (vInv.getD · 0) (eInv.getD · 0) (Ps.getD k ⟨[], []⟩)`. -/
def lcPullTxPathSpec (w : ℕ) : Spec PullTxPathInput where
  pre := fun x args =>
    ⨆ (pTx : ℕ) (pVInv : ℕ) (pEInv : ℕ) (pOutV : ℕ) (pOutE : ℕ),
      let P := x.Ps.getD x.k ⟨[], []⟩
      ⌜args = [pTx, x.k, x.rev, pVInv, pEInv, pOutV, pOutE] ∧
        x.k < x.Ps.length ∧
        (∀ v ∈ P.verts, v < x.vInv.length) ∧
        (∀ e ∈ P.edges, e < x.eInv.length) ∧
        pTx + (Transaction.mk x.Ps).encode.length < 2 ^ w ∧
        pVInv + x.vInv.length < 2 ^ w ∧ pEInv + x.eInv.length < 2 ^ w ∧
        pOutV + P.verts.length < 2 ^ w ∧ pOutE + P.edges.length < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pTx (Transaction.mk x.Ps).encode *
      Assn.list pVInv x.vInv * Assn.list pEInv x.eInv *
      Assn.free pOutV P.verts.length * Assn.free pOutE P.edges.length
  post := fun x args ret =>
    ⨆ (pTx : ℕ) (pVInv : ℕ) (pEInv : ℕ) (pOutV : ℕ) (pOutE : ℕ),
      let P := x.Ps.getD x.k ⟨[], []⟩
      let Q := pullPath (x.vInv.getD · 0) (x.eInv.getD · 0) P
      let R := if x.rev = 0 then Q else Q.reverse
      ⌜args = [pTx, x.k, x.rev, pVInv, pEInv, pOutV, pOutE] ∧ ret = P.verts.length⌝ *
      Assn.list pTx (Transaction.mk x.Ps).encode *
      Assn.list pVInv x.vInv * Assn.list pEInv x.eInv *
      Assn.list pOutV R.verts * Assn.list pOutE R.edges

/-- Cost of `lcPullTxPath`: `O(k + |Ps[k].encode| + 1)`. -/
def lcPullTxPathCost (x : PullTxPathInput) : ℕ :=
  50 * x.k + 85 * (x.Ps.getD x.k ⟨[], []⟩).encode.length + 130

end

public theorem lcPullTxPath_meets {w : ℕ} {p : Program} {fn txOff mapRev : ℕ}
    (hp : p.procs[fn]? = some (lcPullTxPath txOff mapRev))
    (hoff : Meets w p txOff ((lcTxPathOffSpec w).withCost fun x _ => lcTxPathOffCost x.2))
    (hmr : Meets w p mapRev ((lcMapRevSliceSpec w).withCost fun x _ => lcMapRevSliceCost x.len)) :
    Meets w p fn ((lcPullTxPathSpec w).withCost fun x _ => lcPullTxPathCost x) := by
  sep_enter x with hk hvL heL hpT hpV hpE hpOV hpOE hw
  rcases x with ⟨Ps, k, rev, vInv, eInv⟩
  dsimp only [lcPullTxPathCost] at *
  have hEL : (Transaction.mk Ps).encode.length = 1 + (Ps.flatMap Path.encode).length := by
    simp only [Transaction.encode, List.length_cons]; wr_omega
  have hPk : Ps.getD k ⟨[], []⟩ = Ps[k] := List.getD_eq_getElem _ _ hk
  rw [hPk] at hvL heL hpOV hpOE ⊢
  have hpre := glue_path_prefix hk
  obtain ⟨e0, e1, eL, sV, sE⟩ := glue_path_encode_fields Ps[k]
  have h1 := glue_path_flatMap_take_succ Ps hk
  have h2 := glue_path_flatMap_take_le Ps (k + 1)
  have rd : ∀ (a i' : ℕ) (ha : a < (Transaction.mk Ps).encode.length), i' < Ps[k].encode.length →
      a = 1 + ((Ps.take k).flatMap Path.encode).length + i' →
      (Transaction.mk Ps).encode[a] = Ps[k].encode.getD i' 0 := by
    rintro a i' ha hi' rfl
    rw [← List.getD_eq_getElem _ 0 ha]; exact glue_prefix_getD hpre hi'
  have sl : ∀ (a i' n : ℕ), i' + n ≤ Ps[k].encode.length →
      a = 1 + ((Ps.take k).flatMap Path.encode).length + i' →
      ((Transaction.mk Ps).encode.drop a).take n = (Ps[k].encode.drop i').take n := by
    rintro a i' n h rfl; exact glue_prefix_slice hpre h
  sep_step from (Ps, k)
  have hq' : q = 1 + ((Ps.take k).flatMap Path.encode).length := by assumption
  subst hq'
  sep_step
  have hnv' : nv = Ps[k].verts.length :=
    hnv.trans ((rd _ 0 _ (by wr_omega) (by wr_omega)).trans e0)
  subst hnv'
  sep_step
  have hne' : ne = Ps[k].edges.length :=
    hne.trans ((rd _ (1 + Ps[k].verts.length) _ (by wr_omega) (by wr_omega)).trans e1)
  subst hne'
  wr_set P0 := (Ps.take k).flatMap Path.encode with hP0
  have hsv : ((Transaction.mk Ps).encode.drop (1 + P0.length + 1)).take Ps[k].verts.length =
      Ps[k].verts := by
    rw [sl _ (1 + 0) _ (by wr_omega) (by wr_omega), sV 0 _ (by wr_omega), List.drop_zero, List.take_length]
  have hse : ((Transaction.mk Ps).encode.drop (1 + P0.length + 2 + Ps[k].verts.length)).take
      Ps[k].edges.length = Ps[k].edges := by
    rw [sl _ (2 + Ps[k].verts.length + 0) _ (by wr_omega) (by wr_omega), sE 0 _ (by wr_omega),
      List.drop_zero, List.take_length]
  have hv_mem : ∀ v ∈ ((Transaction.mk Ps).encode.drop (1 + P0.length + 1)).take Ps[k].verts.length,
      v < vInv.length := by
    rw [hsv]; exact hvL
  have he_mem : ∀ e ∈ ((Transaction.mk Ps).encode.drop (1 + P0.length + 2 + Ps[k].verts.length)).take
      Ps[k].edges.length, e < eInv.length := by
    rw [hse]; exact heL
  sep_step from (⟨(Transaction.mk Ps).encode, 1 + P0.length + 1, Ps[k].verts.length, vInv, rev⟩ :
    MapRevSliceInput)
  sep_step from (⟨(Transaction.mk Ps).encode, 1 + P0.length + 2 + Ps[k].verts.length,
    Ps[k].edges.length, eInv, rev⟩ : MapRevSliceInput)
  rw [hsv, hse]
  have hRV : (if rev = 0 then Ps[k].verts.map (vInv.getD · 0)
      else (Ps[k].verts.map (vInv.getD · 0)).reverse) =
      (if rev = 0 then pullPath (vInv.getD · 0) (eInv.getD · 0) Ps[k]
        else (pullPath (vInv.getD · 0) (eInv.getD · 0) Ps[k]).reverse).verts := by
    split_ifs <;> rfl
  have hRE : (if rev = 0 then Ps[k].edges.map (eInv.getD · 0)
      else (Ps[k].edges.map (eInv.getD · 0)).reverse) =
      (if rev = 0 then pullPath (vInv.getD · 0) (eInv.getD · 0) Ps[k]
        else (pullPath (vInv.getD · 0) (eInv.getD · 0) Ps[k]).reverse).edges := by
    split_ifs <;> rfl
  rw [hRV, hRE]
  dsimp only [lcTxPathOffCost, lcMapRevSliceCost]
  sep_run

/-! ## 3. `lcStripTables`: `Zl`, `zMask`, `origV`, `vInv`, `embV`, `origE`, `eInv`, `embE` -/

@[expose] public section

/-- Compact `M_Z`, `M_V`, `M_E` and lift through `keptV`, `keptE` to produce `Zl`, `zMask`,
`origV`, `vInv`, `embV`, `origE`, `eInv`, `embE`. Return `Zl.length`. -/
wram_def lcStripTables (ascCompact mapSlice setSlice : ℕ)
    (pMZ, nG, pMV, pME, mG, pKeptV, pKeptE, nBig,
     pOrigZ, pZInv, pZl, pZMask, pOrigV, pVInv, pOrigE, pEInv, pEmbV, pEmbE) {
  nz := ascCompact(pMZ, nG, pOrigZ, pZInv)
  r1 := mapSlice(pOrigZ, 0, nz, pKeptV, pZl)
  r2 := setSlice(pZl, 0, nz, pZMask, nBig, 1)
  nV := ascCompact(pMV, nG, pOrigV, pVInv)
  r3 := mapSlice(pOrigV, 0, nV, pKeptV, pEmbV)
  nE := ascCompact(pME, mG, pOrigE, pEInv)
  r4 := mapSlice(pOrigE, 0, nE, pKeptE, pEmbE)
  return nz
}

/-- Input of `lcStripTables`. -/
structure StripTablesInput where
  nG : ℕ
  mG : ℕ
  nBig : ℕ
  M_Z : List ℕ
  M_V : List ℕ
  M_E : List ℕ
  keptV : List ℕ
  keptE : List ℕ

/-- The post owns `Zl`, `zMask = markListMask nBig Zl`, `origV = subOrigV nG (markPred M_V)`,
`origE = ascCompactList mG M_E`, inverse tables `vInv` / `eInv` agreeing with `ascInvTable` on
marked entries, and the embedding tables `embV = origV.map (keptV.getD · 0)` and
`embE = origE.map (keptE.getD · 0)`. -/
def lcStripTablesSpec (w : ℕ) : Spec StripTablesInput where
  pre := fun x args =>
    ⨆ (pMZ : ℕ) (pMV : ℕ) (pME : ℕ) (pKeptV : ℕ) (pKeptE : ℕ)
      (pOrigZ : ℕ) (pZInv : ℕ) (pZl : ℕ) (pZMask : ℕ)
      (pOrigV : ℕ) (pVInv : ℕ) (pOrigE : ℕ) (pEInv : ℕ) (pEmbV : ℕ) (pEmbE : ℕ),
      let origZ := ascCompactList x.nG x.M_Z
      let origV := subOrigV x.nG (markPred x.M_V)
      let origE := ascCompactList x.mG x.M_E
      ⌜args = [pMZ, x.nG, pMV, pME, x.mG, pKeptV, pKeptE, x.nBig,
          pOrigZ, pZInv, pZl, pZMask, pOrigV, pVInv, pOrigE, pEInv, pEmbV, pEmbE] ∧
        x.M_Z.length = x.nG ∧ x.M_V.length = x.nG ∧ x.M_E.length = x.mG ∧
        x.nG ≤ x.keptV.length ∧ x.mG ≤ x.keptE.length ∧
        pMZ + x.nG < 2 ^ w ∧ pMV + x.nG < 2 ^ w ∧ pME + x.mG < 2 ^ w ∧
        pKeptV + x.keptV.length < 2 ^ w ∧ pKeptE + x.keptE.length < 2 ^ w ∧
        pOrigZ + x.nG < 2 ^ w ∧ pZInv + x.nG < 2 ^ w ∧ pZl + origZ.length < 2 ^ w ∧
        pZMask + x.nBig < 2 ^ w ∧ pOrigV + x.nG < 2 ^ w ∧ pVInv + x.nG < 2 ^ w ∧
        pOrigE + x.mG < 2 ^ w ∧ pEInv + x.mG < 2 ^ w ∧
        pEmbV + origV.length < 2 ^ w ∧ pEmbE + origE.length < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pMZ x.M_Z * Assn.list pMV x.M_V * Assn.list pME x.M_E *
      Assn.list pKeptV x.keptV * Assn.list pKeptE x.keptE *
      Assn.free pOrigZ x.nG * Assn.free pZInv x.nG * Assn.free pZl origZ.length *
      Assn.free pZMask x.nBig * Assn.free pOrigV x.nG * Assn.free pVInv x.nG *
      Assn.free pOrigE x.mG * Assn.free pEInv x.mG *
      Assn.free pEmbV origV.length * Assn.free pEmbE origE.length
  post := fun x args ret =>
    ⨆ (pMZ : ℕ) (pMV : ℕ) (pME : ℕ) (pKeptV : ℕ) (pKeptE : ℕ)
      (pOrigZ : ℕ) (pZInv : ℕ) (pZl : ℕ) (pZMask : ℕ)
      (pOrigV : ℕ) (pVInv : ℕ) (pOrigE : ℕ) (pEInv : ℕ) (pEmbV : ℕ) (pEmbE : ℕ)
      (vInv : List ℕ) (eInv : List ℕ),
      let origZ := ascCompactList x.nG x.M_Z
      let Zl := origZ.map (x.keptV.getD · 0)
      let origV := subOrigV x.nG (markPred x.M_V)
      let origE := ascCompactList x.mG x.M_E
      ⌜args = [pMZ, x.nG, pMV, pME, x.mG, pKeptV, pKeptE, x.nBig,
          pOrigZ, pZInv, pZl, pZMask, pOrigV, pVInv, pOrigE, pEInv, pEmbV, pEmbE] ∧
        ret = Zl.length ∧
        vInv.length = x.nG ∧
        (∀ i < x.nG, x.M_V.getD i 0 ≠ 0 → vInv.getD i 0 = (ascInvTable x.nG origV).getD i 0) ∧
        eInv.length = x.mG ∧
        (∀ i < x.mG, x.M_E.getD i 0 ≠ 0 → eInv.getD i 0 = (ascInvTable x.mG origE).getD i 0)⌝ *
      Assn.list pMZ x.M_Z * Assn.list pMV x.M_V * Assn.list pME x.M_E *
      Assn.list pKeptV x.keptV * Assn.list pKeptE x.keptE *
      Assn.list pZl Zl * Assn.list pZMask (markListMask x.nBig Zl) *
      Assn.list pOrigV origV * Assn.list pVInv vInv *
      Assn.list pOrigE origE * Assn.list pEInv eInv *
      Assn.list pEmbV (origV.map (x.keptV.getD · 0)) *
      Assn.list pEmbE (origE.map (x.keptE.getD · 0))

/-- Cost of `lcStripTables`: `O(nG + mG + 1)`. -/
def lcStripTablesCost (x : StripTablesInput) : ℕ :=
  600 * x.nG + 300 * x.mG + 420

end

set_option maxHeartbeats 4000000 in
public theorem lcStripTables_meets {w : ℕ} {p : Program}
    {fn ascCompact mapSlice setSlice : ℕ}
    (hp : p.procs[fn]? = some (lcStripTables ascCompact mapSlice setSlice))
    (hasc : Meets w p ascCompact ((cropAscCompactSpec w).withCost fun x _ => cropAscCompactCost x.1))
    (hmap : Meets w p mapSlice ((cropMapIdxSliceSpec w).withCost fun x _ => cropMapIdxSliceCost x.len))
    (hset : Meets w p setSlice ((lcSetSliceSpec w).withCost fun x _ => 55 * x.2.2.1 + 30)) :
    Meets w p fn ((lcStripTablesSpec w).withCost fun x _ => lcStripTablesCost x) := by
  sep_enter x with hMZL hMVL hMEL hKV hKE hpMZ hpMV hpME hpKV hpKE hpOZ hpZI hpZl hpZM
    hpOV hpVI hpOE hpEI hpEV hpEE hw
  rcases x with ⟨nG, mG, nBig, M_Z, M_V, M_E, keptV, keptE⟩
  dsimp only [lcStripTablesCost] at *
  wr_set origZ := ascCompactList nG M_Z with horigZ
  wr_set origV := subOrigV nG (markPred M_V) with horigV
  wr_set origE := ascCompactList mG M_E with horigE
  have hOV_eq : origV = ascCompactList nG M_V := subOrigV_markPred_eq_ascCompact nG M_V
  have hOZL : origZ.length ≤ nG := by
    simpa [origZ, ascCompactList] using List.length_filter_le (fun i => M_Z.getD i 0 != 0) (List.range nG)
  have hOVL : origV.length ≤ nG := by
    rw [hOV_eq]
    simpa [ascCompactList] using List.length_filter_le (fun i => M_V.getD i 0 != 0) (List.range nG)
  have hOEL : origE.length ≤ mG := by
    simpa [origE, ascCompactList] using List.length_filter_le (fun i => M_E.getD i 0 != 0) (List.range mG)
  have hOZ_lt : ∀ v ∈ origZ, v < keptV.length := fun v hv => by
    have := ((mem_ascCompactList nG M_Z v).mp hv).1; wr_omega
  have hOV_lt : ∀ v ∈ origV, v < keptV.length := fun v hv => by
    rw [hOV_eq] at hv; have := ((mem_ascCompactList nG M_V v).mp hv).1; wr_omega
  have hOE_lt : ∀ e ∈ origE, e < keptE.length := fun e he => by
    have := ((mem_ascCompactList mG M_E e).mp he).1; wr_omega
  sep_step from (nG, M_Z)
  rename' inv => zInv
  have hnz' : nz = origZ.length := by assumption
  subst hnz'
  have hz_mem : ∀ v ∈ (origZ.drop 0).take origZ.length, v < keptV.length := by
    rw [List.drop_zero, List.take_length]; exact hOZ_lt
  sep_step from (⟨origZ, 0, origZ.length, keptV⟩ : MapIdxSliceInput)
  rw [List.drop_zero, List.take_length]
  wr_set Zl := origZ.map (keptV.getD · 0) with hZl
  have hZlL : Zl.length = origZ.length := by simp [Zl]
  sep_apply (show Assn.free pZMask nBig = Assn.list pZMask (List.replicate nBig 0) by rfl)
  sep_step from (Zl, 0, origZ.length, List.replicate nBig 0, 1)
  rw [List.drop_zero, show origZ.length = Zl.length from hZlL.symm, List.take_length,
    lcSetFold_markListMask]
  sep_step from (nG, M_V)
  rename' inv => vInv
  have hnV' : nV = (ascCompactList nG M_V).length := by assumption
  have hvInvL : vInv.length = nG := by assumption
  have hvInvG : ∀ i < nG, M_V.getD i 0 ≠ 0 → vInv.getD i 0 = (ascCompactList nG M_V).idxOf i := by
    assumption
  rw [← hOV_eq] at hnV'
  subst hnV'
  have hv_mem : ∀ v ∈ (origV.drop 0).take origV.length, v < keptV.length := by
    rw [List.drop_zero, List.take_length]; exact hOV_lt
  sep_apply (show Assn.list pOrigV (ascCompactList nG M_V) = Assn.list pOrigV origV by rw [hOV_eq])
  sep_step from (⟨origV, 0, origV.length, keptV⟩ : MapIdxSliceInput)
  rw [List.drop_zero, List.take_length]
  sep_step from (mG, M_E)
  rename' inv => eInv
  have hnE' : nE = origE.length := by assumption
  have heInvL : eInv.length = mG := by assumption
  have heInvG : ∀ i < mG, M_E.getD i 0 ≠ 0 → eInv.getD i 0 = origE.idxOf i := by assumption
  subst hnE'
  have he_mem : ∀ e ∈ (origE.drop 0).take origE.length, e < keptE.length := by
    rw [List.drop_zero, List.take_length]; exact hOE_lt
  sep_step from (⟨origE, 0, origE.length, keptE⟩ : MapIdxSliceInput)
  rw [List.drop_zero, List.take_length]
  have hvInvTab : ∀ i < nG, M_V.getD i 0 ≠ 0 →
      vInv.getD i 0 = (ascInvTable nG origV).getD i 0 := fun i hi hm => by
    rw [hvInvG i hi hm, ascInvTable_getD_eq_idxOf origV hi, hOV_eq]
  have heInvTab : ∀ i < mG, M_E.getD i 0 ≠ 0 →
      eInv.getD i 0 = (ascInvTable mG origE).getD i 0 := fun i hi hm => by
    rw [heInvG i hi hm, ascInvTable_getD_eq_idxOf origE hi]
  dsimp only [cropAscCompactCost, cropMapIdxSliceCost]
  sep_run

/-! ## 4. `lcStripEnds`: `(x1, xR, yR, y1, i1, iR, jR, j1, inX, inY)` -/

@[expose] public section

/-- Compute `(x1, xR, yR, y1, i1, iR, jR, j1)` (written to the 8-word array at `pEnds`) and
`inX`, `inY` (written to `pInX`, `pInY`) from `rails_g`, `rails_S`, `XQ`, `YQd`, `keptV`. -/
wram_def lcStripEnds (txOff findIdx mapSlice : ℕ)
    (pRailsG, pRailsS, n8, pXQ, nX, pYQd, nY, pKeptV, pEnds, pInX, pInY) {
  qg1 := txOff(pRailsG, 1)
  nvg1 := mem[pRailsG + qg1]
  g1f := mem[pRailsG + qg1 + 1]
  g1l := mem[pRailsG + qg1 + nvg1]
  qgR := txOff(pRailsG, n8 - 2)
  nvgR := mem[pRailsG + qgR]
  gRf := mem[pRailsG + qgR + 1]
  gRl := mem[pRailsG + qgR + nvgR]
  qs1 := txOff(pRailsS, 1)
  nvs1 := mem[pRailsS + qs1]
  x1 := mem[pRailsS + qs1 + 1]
  y1 := mem[pRailsS + qs1 + nvs1]
  qsR := txOff(pRailsS, n8 - 2)
  nvsR := mem[pRailsS + qsR]
  xR := mem[pRailsS + qsR + 1]
  yR := mem[pRailsS + qsR + nvsR]
  i1 := findIdx(pXQ, nX, g1f)
  iR := findIdx(pXQ, nX, gRf)
  jR := findIdx(pYQd, nY, gRl)
  j1 := findIdx(pYQd, nY, g1l)
  mem[pEnds + 0] := x1
  mem[pEnds + 1] := xR
  mem[pEnds + 2] := yR
  mem[pEnds + 3] := y1
  mem[pEnds + 4] := i1
  mem[pEnds + 5] := iR
  mem[pEnds + 6] := jR
  mem[pEnds + 7] := j1
  r1 := mapSlice(pXQ, i1 + 1, iR - i1 - 1, pKeptV, pInX)
  r2 := mapSlice(pYQd, jR + 1, j1 - jR - 1, pKeptV, pInY)
  return 0
}

/-- Input of `lcStripEnds`. -/
structure StripEndsInput where
  railsG : List Path
  railsS : List Path
  n8 : ℕ
  XQ : List ℕ
  YQd : List ℕ
  keptV : List ℕ

/-- The post owns `[x1, xR, yR, y1, i1, iR, jR, j1]` at `pEnds`, `inX` at `pInX`, and `inY` at
`pInY`, matching `letterStripRectDet`. -/
def lcStripEndsSpec (w : ℕ) : Spec StripEndsInput where
  pre := fun x args =>
    ⨆ (pRailsG : ℕ) (pRailsS : ℕ) (pXQ : ℕ) (pYQd : ℕ) (pKeptV : ℕ)
      (pEnds : ℕ) (pInX : ℕ) (pInY : ℕ),
      let r1 := x.railsG.getD 1 ⟨[], []⟩
      let rR := x.railsG.getD (x.n8 - 2) ⟨[], []⟩
      let s1 := x.railsS.getD 1 ⟨[], []⟩
      let sR := x.railsS.getD (x.n8 - 2) ⟨[], []⟩
      let i1 := x.XQ.idxOf r1.first
      let iR := x.XQ.idxOf rR.first
      let jR := x.YQd.idxOf rR.last
      let j1 := x.YQd.idxOf r1.last
      ⌜args = [pRailsG, pRailsS, x.n8, pXQ, x.XQ.length, pYQd, x.YQd.length, pKeptV,
          pEnds, pInX, pInY] ∧
        3 ≤ x.n8 ∧ x.n8 ≤ x.railsG.length ∧ x.n8 ≤ x.railsS.length ∧
        0 < r1.verts.length ∧ 0 < rR.verts.length ∧
        0 < s1.verts.length ∧ 0 < sR.verts.length ∧
        i1 + 1 + (iR - i1 - 1) ≤ x.XQ.length ∧ jR + 1 + (j1 - jR - 1) ≤ x.YQd.length ∧
        (∀ u ∈ x.XQ, u < x.keptV.length) ∧ (∀ u ∈ x.YQd, u < x.keptV.length) ∧
        pRailsG + (Transaction.mk x.railsG).encode.length < 2 ^ w ∧
        pRailsS + (Transaction.mk x.railsS).encode.length < 2 ^ w ∧
        pXQ + x.XQ.length < 2 ^ w ∧ pYQd + x.YQd.length < 2 ^ w ∧
        pKeptV + x.keptV.length < 2 ^ w ∧ pEnds + 8 < 2 ^ w ∧
        pInX + (iR - i1 - 1) < 2 ^ w ∧ pInY + (j1 - jR - 1) < 2 ^ w ∧ 8 < 2 ^ w⌝ *
      Assn.list pRailsG (Transaction.mk x.railsG).encode *
      Assn.list pRailsS (Transaction.mk x.railsS).encode *
      Assn.list pXQ x.XQ * Assn.list pYQd x.YQd * Assn.list pKeptV x.keptV *
      Assn.free pEnds 8 * Assn.free pInX (iR - i1 - 1) * Assn.free pInY (j1 - jR - 1)
  post := fun x args ret =>
    ⨆ (pRailsG : ℕ) (pRailsS : ℕ) (pXQ : ℕ) (pYQd : ℕ) (pKeptV : ℕ)
      (pEnds : ℕ) (pInX : ℕ) (pInY : ℕ),
      let r1 := x.railsG.getD 1 ⟨[], []⟩
      let rR := x.railsG.getD (x.n8 - 2) ⟨[], []⟩
      let s1 := x.railsS.getD 1 ⟨[], []⟩
      let sR := x.railsS.getD (x.n8 - 2) ⟨[], []⟩
      let i1 := x.XQ.idxOf r1.first
      let iR := x.XQ.idxOf rR.first
      let jR := x.YQd.idxOf rR.last
      let j1 := x.YQd.idxOf r1.last
      let inX := ((x.XQ.drop (i1 + 1)).take (iR - i1 - 1)).map (x.keptV.getD · 0)
      let inY := ((x.YQd.drop (jR + 1)).take (j1 - jR - 1)).map (x.keptV.getD · 0)
      ⌜args = [pRailsG, pRailsS, x.n8, pXQ, x.XQ.length, pYQd, x.YQd.length, pKeptV,
          pEnds, pInX, pInY] ∧ ret = 0⌝ *
      Assn.list pRailsG (Transaction.mk x.railsG).encode *
      Assn.list pRailsS (Transaction.mk x.railsS).encode *
      Assn.list pXQ x.XQ * Assn.list pYQd x.YQd * Assn.list pKeptV x.keptV *
      Assn.list pEnds [s1.first, sR.first, sR.last, s1.last, i1, iR, jR, j1] *
      Assn.list pInX inX * Assn.list pInY inY

/-- Cost of `lcStripEnds`: `O(n8 + |XQ| + |YQd| + 1)`. -/
def lcStripEndsCost (x : StripEndsInput) : ℕ :=
  200 * x.n8 + 340 * x.XQ.length + 340 * x.YQd.length + 500

end

private lemma list_set8 (a0 a1 a2 a3 a4 a5 a6 a7 : ℕ) :
    ((((((((List.replicate 8 0).set 0 a0).set 1 a1).set 2 a2).set 3 a3).set 4 a4).set 5 a5).set 6 a6).set 7 a7 =
      [a0, a1, a2, a3, a4, a5, a6, a7] := rfl

set_option maxHeartbeats 4000000 in
public theorem lcStripEnds_meets {w : ℕ} {p : Program} {fn txOff findIdx mapSlice : ℕ}
    (hp : p.procs[fn]? = some (lcStripEnds txOff findIdx mapSlice))
    (hoff : Meets w p txOff ((lcTxPathOffSpec w).withCost fun x _ => lcTxPathOffCost x.2))
    (hfind : Meets w p findIdx ((cropFindIdxSpec w).withCost fun x _ => cropFindIdxCost x.1.length))
    (hmap : Meets w p mapSlice ((cropMapIdxSliceSpec w).withCost fun x _ => cropMapIdxSliceCost x.len)) :
    Meets w p fn ((lcStripEndsSpec w).withCost fun x _ => lcStripEndsCost x) := by
  sep_enter x with hn8 hGL hSL hr1p hrRp hs1p hsRp hiB hjB hXkv hYkv hpG hpS hpXQ hpYQ
    hpKV hpEn hpIX hpIY hw
  rcases x with ⟨rG, rS, n8, XQ, YQd, keptV⟩
  dsimp only [lcStripEndsCost] at *
  have h1G : 1 < rG.length := by wr_omega
  have hRG : n8 - 2 < rG.length := by wr_omega
  have h1S : 1 < rS.length := by wr_omega
  have hRS : n8 - 2 < rS.length := by wr_omega
  have hr1_eq : rG.getD 1 ⟨[], []⟩ = rG[1] := List.getD_eq_getElem _ _ h1G
  have hrR_eq : rG.getD (n8 - 2) ⟨[], []⟩ = rG[n8 - 2] := List.getD_eq_getElem _ _ hRG
  have hs1_eq : rS.getD 1 ⟨[], []⟩ = rS[1] := List.getD_eq_getElem _ _ h1S
  have hsR_eq : rS.getD (n8 - 2) ⟨[], []⟩ = rS[n8 - 2] := List.getD_eq_getElem _ _ hRS
  rw [hr1_eq] at hr1p hiB hjB hpIX hpIY
  rw [hrR_eq] at hrRp hiB hjB hpIX hpIY
  rw [hs1_eq] at hs1p
  rw [hsR_eq] at hsRp
  have hEGL : (Transaction.mk rG).encode.length = 1 + (rG.flatMap Path.encode).length := by
    simp only [Transaction.encode, List.length_cons]; wr_omega
  have hESL : (Transaction.mk rS).encode.length = 1 + (rS.flatMap Path.encode).length := by
    simp only [Transaction.encode, List.length_cons]; wr_omega
  have hread : ∀ (Ps : List Path) (k : ℕ) (hk : k < Ps.length) (hv : 0 < Ps[k].verts.length),
      let E := (Transaction.mk Ps).encode
      let q := 1 + ((Ps.take k).flatMap Path.encode).length
      q + Ps[k].encode.length ≤ E.length ∧
      E.getD q 0 = Ps[k].verts.length ∧
      E.getD (q + 1) 0 = Ps[k].first ∧
      E.getD (q + Ps[k].verts.length) 0 = Ps[k].last := by
    intro Ps k hk hv E q
    have hpre := glue_path_prefix hk
    obtain ⟨e0, -, eL, -, -⟩ := glue_path_encode_fields Ps[k]
    have h1 := glue_path_flatMap_take_succ Ps hk
    have h2 := glue_path_flatMap_take_le Ps (k + 1)
    have hL : E.length = 1 + (Ps.flatMap Path.encode).length := by
      simp only [E, Transaction.encode, List.length_cons]; wr_omega
    refine ⟨by wr_omega, ?_, ?_, ?_⟩
    · simpa [E, q] using (glue_prefix_getD hpre (i := 0) (by wr_omega)).trans e0
    · exact (glue_prefix_getD hpre (i := 1) (by wr_omega)).trans (glue_path_encode_first hv)
    · exact (glue_prefix_getD hpre (i := Ps[k].verts.length) (by wr_omega)).trans
        (glue_path_encode_last hv)
  obtain ⟨hg1B, hg1v, hg1f, hg1l⟩ := hread rG 1 h1G hr1p
  obtain ⟨hgRB, hgRv, hgRf, hgRl⟩ := hread rG (n8 - 2) hRG hrRp
  obtain ⟨hs1B, hs1v, hs1f, hs1l⟩ := hread rS 1 h1S hs1p
  obtain ⟨hsRB, hsRv, hsRf, hsRl⟩ := hread rS (n8 - 2) hRS hsRp
  have hELg1 := (glue_path_encode_fields rG[1]).2.2.1
  have hELgR := (glue_path_encode_fields rG[n8 - 2]).2.2.1
  have hELs1 := (glue_path_encode_fields rS[1]).2.2.1
  have hELsR := (glue_path_encode_fields rS[n8 - 2]).2.2.1
  sep_step from (rG, 1)
  have hqg1' : qg1 = 1 + ((rG.take 1).flatMap Path.encode).length := by assumption
  subst hqg1'
  sep_step
  have hnvg1' : nvg1 = rG[1].verts.length := by
    rw [hnvg1, ← List.getD_eq_getElem _ 0]; exact hg1v
  subst hnvg1'
  sep_step
  have hg1f' : g1f = rG[1].first := by
    rw [hg1f_1, ← List.getD_eq_getElem _ 0, ← hg1f]; congr 1; wr_omega
  subst hg1f'
  sep_step
  have hg1l' : g1l = rG[1].last := by
    rw [hg1l_1, ← List.getD_eq_getElem _ 0, ← hg1l]; congr 1; wr_omega
  subst hg1l'
  sep_step from (rG, n8 - 2)
  have hqgR' : qgR = 1 + ((rG.take (n8 - 2)).flatMap Path.encode).length := by assumption
  subst hqgR'
  sep_step
  have hnvgR' : nvgR = rG[n8 - 2].verts.length := by
    rw [hnvgR, ← List.getD_eq_getElem _ 0]; exact hgRv
  subst hnvgR'
  sep_step
  have hgRf' : gRf = rG[n8 - 2].first := by
    rw [hgRf_1, ← List.getD_eq_getElem _ 0, ← hgRf]; congr 1; wr_omega
  subst hgRf'
  sep_step
  have hgRl' : gRl = rG[n8 - 2].last := by
    rw [hgRl_1, ← List.getD_eq_getElem _ 0, ← hgRl]; congr 1; wr_omega
  subst hgRl'
  sep_step from (rS, 1)
  have hqs1' : qs1 = 1 + ((rS.take 1).flatMap Path.encode).length := by assumption
  subst hqs1'
  sep_step
  have hnvs1' : nvs1 = rS[1].verts.length := by
    rw [hnvs1, ← List.getD_eq_getElem _ 0]; exact hs1v
  subst hnvs1'
  sep_step
  have hx1' : x1 = rS[1].first := by
    rw [hx1, ← List.getD_eq_getElem _ 0, ← hs1f]; congr 1; wr_omega
  subst hx1'
  sep_step
  have hy1' : y1 = rS[1].last := by
    rw [hy1, ← List.getD_eq_getElem _ 0, ← hs1l]; congr 1; wr_omega
  subst hy1'
  sep_step from (rS, n8 - 2)
  have hqsR' : qsR = 1 + ((rS.take (n8 - 2)).flatMap Path.encode).length := by assumption
  subst hqsR'
  sep_step
  have hnvsR' : nvsR = rS[n8 - 2].verts.length := by
    rw [hnvsR, ← List.getD_eq_getElem _ 0]; exact hsRv
  subst hnvsR'
  sep_step
  have hxR' : xR = rS[n8 - 2].first := by
    rw [hxR, ← List.getD_eq_getElem _ 0, ← hsRf]; congr 1; wr_omega
  subst hxR'
  sep_step
  have hyR' : yR = rS[n8 - 2].last := by
    rw [hyR, ← List.getD_eq_getElem _ 0, ← hsRl]; congr 1; wr_omega
  subst hyR'
  sep_words
  sep_step from (XQ, rG[1].first)
  have hi1' : i1 = XQ.idxOf rG[1].first := by assumption
  subst hi1'
  sep_step from (XQ, rG[n8 - 2].first)
  have hiR' : iR = XQ.idxOf rG[n8 - 2].first := by assumption
  subst hiR'
  sep_step from (YQd, rG[n8 - 2].last)
  have hjR' : jR = YQd.idxOf rG[n8 - 2].last := by assumption
  subst hjR'
  sep_step from (YQd, rG[1].last)
  have hj1' : j1 = YQd.idxOf rG[1].last := by assumption
  subst hj1'
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  rw [list_set8]
  have hX_mem : ∀ u ∈ (XQ.drop (XQ.idxOf rG[1].first + 1)).take
      (XQ.idxOf rG[n8 - 2].first - XQ.idxOf rG[1].first - 1), u < keptV.length := fun u hu =>
    hXkv u (List.mem_of_mem_drop (List.mem_of_mem_take hu))
  have hY_mem : ∀ u ∈ (YQd.drop (YQd.idxOf rG[n8 - 2].last + 1)).take
      (YQd.idxOf rG[1].last - YQd.idxOf rG[n8 - 2].last - 1), u < keptV.length := fun u hu =>
    hYkv u (List.mem_of_mem_drop (List.mem_of_mem_take hu))
  sep_step from (⟨XQ, XQ.idxOf rG[1].first + 1,
    XQ.idxOf rG[n8 - 2].first - XQ.idxOf rG[1].first - 1, keptV⟩ : MapIdxSliceInput)
  sep_step from (⟨YQd, YQd.idxOf rG[n8 - 2].last + 1,
    YQd.idxOf rG[1].last - YQd.idxOf rG[n8 - 2].last - 1, keptV⟩ : MapIdxSliceInput)
  dsimp only [lcTxPathOffCost, cropFindIdxCost, cropMapIdxSliceCost]
  sep_run

end MinorDecomp
