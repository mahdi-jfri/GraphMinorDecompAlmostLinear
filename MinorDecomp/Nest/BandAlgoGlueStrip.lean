/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueOuter
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Glue procedures of the band programs: strip decode (part 1)

The strip decode stage (`letterStripRectDet` / `letterCrossRectDet`) turns the flat-strip output
into oriented paths `rails_g`, lifted paths `rails_S`, the selection indices `selAll`, the
compacted strip vertex/edge tables, and the pulled-back boundary paths `1` and `8n - 2`.

This first file provides the pure bridge lemmas and the four transaction-level primitives:
1. `lcTxPathOff (pL, k)`: returns `1 + ((Ps.take k).flatMap Path.encode).length`, the word offset
   of path `k` in `Transaction.encode`.
2. `lcCopyRevSlice (pSrc, off, len, pDst, dOff, rev)`: copies a slice of length `len` either
   forwards (`rev = 0`) or reversed (`rev ≠ 0`).
3. `lcOrientTx (copyRev) (pL, s, r, pMask, pOut)`: writes the words of `lcOrientTxDet`, reversing
   path `s + j` unless its first vertex is marked `1` in `mask`. On paths whose edges miss the
   deleted vertices `Z_g` with `mask = markListMask n XQ`, this agrees with `orientRail` of
   `letterStripRectDet`.
4. `lcSelAll (pCrop, pRails, nr, pTab, pOut)`: writes `rails.map fun P => (crop.map Path.first).idxOf P.first`
   in linear time using a zero scratch table `pTab` of length `n`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

public section

/-! ## Bridge lemmas for strip decode -/

/-- `subOrigV` with `markPred` is `ascCompactList`. -/
theorem subOrigV_markPred_eq_ascCompact (n : ℕ) (M : List ℕ) :
    subOrigV n (markPred M) = ascCompactList n M := by
  unfold subOrigV ascCompactList markPred
  refine List.filter_congr fun i _ => ?_
  cases M.getD i 0 <;> rfl

/-- `maskOrigE` is `ascCompactList G.m M_E`. -/
theorem maskOrigE_eq_ascCompact (G : Graph) (M_E : List ℕ) :
    maskOrigE G M_E = ascCompactList G.m M_E := by
  unfold maskOrigE ascCompactList
  refine List.filter_congr fun i _ => ?_
  cases M_E.getD i 0 <;> rfl

/-- On `i < N`, `ascInvTable N kept` stores `kept.idxOf i`. -/
theorem ascInvTable_getD_eq_idxOf {N i : ℕ} (kept : List ℕ) (hi : i < N) :
    (ascInvTable N kept).getD i 0 = kept.idxOf i := by
  rw [List.getD_eq_getElem _ _ (by simp [ascInvTable]; exact hi)]
  simp [ascInvTable]

/-- With zero bounds (`bA = bB = 0`), `cropLinkagePathDet` pulls the whole path through
`(vInv, eInv)`. -/
theorem cropLinkagePathDet_zero_eq_pullPath (vInv eInv : List ℕ) (Q : Path)
    (hE : Q.edges.length + 1 = Q.verts.length) (hne : 0 < Q.verts.length) :
    cropLinkagePathDet 0 0 vInv eInv Q =
      pullPath (fun u => vInv.getD u 0) (fun e => eInv.getD e 0) Q := by
  have hv := lcCropPath_verts 0 0 vInv eInv Q (by wr_omega)
  have he := lcCropPath_edges 0 0 vInv eInv Q hE (by wr_omega)
  cases hc : cropLinkagePathDet 0 0 vInv eInv Q with
  | mk cv ce =>
    rw [hc] at hv he
    dsimp only at hv he
    simp only [pullPath, Path.mk.injEq]
    constructor
    · rw [hv, List.drop_zero, Nat.sub_zero, Nat.sub_zero, List.take_length]
    · rw [he, List.drop_zero, Nat.sub_zero, Nat.sub_zero, show Q.verts.length - 1 = Q.edges.length by wr_omega,
        List.take_length]

/-- Orient a path `P`: keep `P` if `mask[P.first] = 1`, else reverse `P`. -/
@[expose] def lcOrientPathDet (mask : List ℕ) (P : Path) : Path :=
  if mask.getD P.first 0 = 1 then P else P.reverse

/-- Orient `r` paths starting at `s` of `Ps` according to `mask`. -/
@[expose] def lcOrientTxDet (Ps : List Path) (s r : ℕ) (mask : List ℕ) : Transaction :=
  ⟨(List.range r).map fun j => lcOrientPathDet mask (Ps.getD (s + j) ⟨[], []⟩)⟩

/-- On a path whose edges are in `G` and miss `Z_g`, and whose first vertex is `< n`,
`lcOrientPathDet (markListMask n XQ)` matches `orientRail` of `letterStripRectDet`. -/
theorem lcOrientPathDet_eq_orientRail (G : Graph) (Z_g : Finset ℕ) (XQ : List ℕ) (P : Path)
    (hfirst : P.first < G.n)
    (he : ∀ e ∈ P.edges, e < G.m ∧ edgeMissesZ G Z_g e = true) :
    lcOrientPathDet (markListMask G.n XQ) P =
      (let P_fix : Path := ⟨P.verts, P.edges.map fun e => (delEdgeOrig G Z_g).getD (delEdgeNewId G Z_g e) 0⟩
       if P_fix.first ∈ XQ then P_fix else P_fix.reverse) := by
  have hmap : P.edges.map (fun e => (delEdgeOrig G Z_g).getD (delEdgeNewId G Z_g e) 0) = P.edges := by
    conv_rhs => rw [← List.map_id P.edges]
    refine List.map_congr_left fun e hem => ?_
    obtain ⟨hlt, hmiss⟩ := he e hem
    exact delEdgeOrig_getD_delEdgeNewId hlt hmiss
  have hPfix : (⟨P.verts, P.edges.map fun e => (delEdgeOrig G Z_g).getD (delEdgeNewId G Z_g e) 0⟩ : Path) = P := by
    cases P; simp only [Path.mk.injEq, true_and]; exact hmap
  dsimp only
  rw [hPfix]
  unfold lcOrientPathDet
  have hmask : (markListMask G.n XQ).getD P.first 0 = if P.first ∈ XQ then 1 else 0 := by
    rw [List.getD_eq_getElem _ _ (by simp [markListMask]; exact hfirst)]
    simp [markListMask]
  rw [hmask]
  by_cases hmem : P.first ∈ XQ <;> simp [hmem]

/-- A path's `first` vertex is `P.encode.getD 1 0` when `0 < P.verts.length`. -/
theorem glue_path_encode_first {P : Path} (h : 0 < P.verts.length) :
    P.encode.getD 1 0 = P.first := by
  cases hv : P.verts with
  | nil => simp [hv] at h
  | cons v vs => simp [Path.encode, encList, Path.first, hv]

/-- `P.reverse` has the same `encode.length` as `P`. -/
theorem glue_path_reverse_encode_length (P : Path) :
    P.reverse.encode.length = P.encode.length := by
  simp [Path.encode, encList, Path.reverse]

/-- `lcOrientPathDet` preserves `encode.length`. -/
theorem lcOrientPathDet_encode_length (mask : List ℕ) (P : Path) :
    (lcOrientPathDet mask P).encode.length = P.encode.length := by
  unfold lcOrientPathDet
  split_ifs
  · rfl
  · exact glue_path_reverse_encode_length P

end

/-! ## 1. `lcTxPathOff`: word offset of path `k` in a transaction -/

@[expose] public section

/-- Return the word offset `1 + ((Ps.take k).flatMap Path.encode).length` of path `k` in the
encoded transaction at `pL`. -/
wram_def lcTxPathOff (pL, k) {
  q := 1
  for i in 0 .. k {
    n1 := mem[pL + q]
    n2 := mem[pL + q + 1 + n1]
    q := q + 2 + n1 + n2
  }
  return q
}

/-- Specification of `lcTxPathOff`: skips the first `k` paths of `Ps`. -/
def lcTxPathOffSpec (w : ℕ) : Spec (List Path × ℕ) where
  pre := fun ⟨Ps, k⟩ args =>
    ⨆ (pL : ℕ),
      ⌜args = [pL, k] ∧ k ≤ Ps.length ∧
        pL + (Transaction.mk Ps).encode.length < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pL (Transaction.mk Ps).encode
  post := fun ⟨Ps, k⟩ args ret =>
    ⨆ (pL : ℕ),
      ⌜args = [pL, k] ∧ ret = 1 + ((Ps.take k).flatMap Path.encode).length⌝ *
      Assn.list pL (Transaction.mk Ps).encode

/-- Cost of `lcTxPathOff`: `O(k + 1)`. -/
def lcTxPathOffCost (k : ℕ) : ℕ := 50 * k + 25

end

public theorem lcTxPathOff_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lcTxPathOff) :
    Meets w p fn ((lcTxPathOffSpec w).withCost fun x _ => lcTxPathOffCost x.2) := by
  sep_enter ⟨Ps, k⟩ with hk hpL hw
  dsimp only [lcTxPathOffCost]
  wr_set E := (Transaction.mk Ps).encode with hE
  have hEL : E.length = 1 + (Ps.flatMap Path.encode).length := by
    simp only [hE, Transaction.encode, List.length_cons]; wr_omega
  sep_step
  sep_for (fun i (st : ℕ × ℕ) =>
    ⟨[pL, k, 1 + ((Ps.take i).flatMap Path.encode).length, i, st.1, st.2],
     i ≤ k, 35 * (k - i) + 4,
     [Assn.list pL E]⟩) with ⟨n10, n20⟩
  · have hi : i < Ps.length := by wr_omega
    have hpre := glue_path_prefix hi
    obtain ⟨e0, e1, eL, -, -⟩ := glue_path_encode_fields Ps[i]
    have h1 := glue_path_flatMap_take_succ Ps hi
    have h2 := glue_path_flatMap_take_le Ps (i + 1)
    have rd : ∀ (a j : ℕ) (ha : a < E.length), j < Ps[i].encode.length →
        a = 1 + ((Ps.take i).flatMap Path.encode).length + j → E[a] = Ps[i].encode.getD j 0 := by
      rintro a j ha hj rfl; rw [← List.getD_eq_getElem _ 0 ha]; exact glue_prefix_getD hpre hj
    sep_step
    have hn1' : n1 = Ps[i].verts.length :=
      hn1.trans ((rd _ 0 _ (by wr_omega) (by wr_omega)).trans e0)
    subst hn1'
    sep_step
    have hn2' : n2 = Ps[i].edges.length :=
      hn2.trans ((rd _ (1 + Ps[i].verts.length) _ (by wr_omega) (by wr_omega)).trans e1)
    subst hn2'
    sep_step
  · sep_run

/-! ## 2. `lcCopyRevSlice`: copy a slice forwards or reversed into a destination list -/

@[expose] public section

/-- Copy `len` words starting at `pSrc + off` to `pDst + dOff`, forwards when `rev = 0` and
reversed otherwise. -/
wram_def lcCopyRevSlice (pSrc, off, len, pDst, dOff, rev) {
  for i in 0 .. len {
    if rev == 0 {
      v := mem[pSrc + off + i]
      mem[pDst + dOff + i] := v
    } else {
      j := len - 1 - i
      v := mem[pSrc + off + j]
      mem[pDst + dOff + i] := v
    }
  }
  return 0
}

/-- Input of `lcCopyRevSlice`. -/
structure CopyRevSliceInput where
  src : List ℕ
  off : ℕ
  len : ℕ
  dst : List ℕ
  dOff : ℕ
  rev : ℕ

/-- The post owns `dst` with its window `[dOff, dOff + len)` replaced by the slice (reversed if
`rev ≠ 0`). -/
def lcCopyRevSliceSpec (w : ℕ) : Spec CopyRevSliceInput where
  pre := fun x args =>
    ⨆ (pSrc : ℕ) (pDst : ℕ),
      ⌜args = [pSrc, x.off, x.len, pDst, x.dOff, x.rev] ∧
        x.off + x.len ≤ x.src.length ∧ x.dOff + x.len ≤ x.dst.length ∧
        pSrc + x.src.length < 2 ^ w ∧ pDst + x.dst.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pSrc x.src * Assn.list pDst x.dst
  post := fun x args ret =>
    let sl := (x.src.drop x.off).take x.len
    let X := if x.rev = 0 then sl else sl.reverse
    ⨆ (pSrc : ℕ) (pDst : ℕ),
      ⌜args = [pSrc, x.off, x.len, pDst, x.dOff, x.rev] ∧ ret = 0⌝ *
      Assn.list pSrc x.src *
      Assn.list pDst (x.dst.take x.dOff ++ X ++ x.dst.drop (x.dOff + x.len))

/-- Cost of `lcCopyRevSlice`: `O(len + 1)`. -/
def lcCopyRevSliceCost (len : ℕ) : ℕ := 60 * len + 25

end

public theorem lcCopyRevSlice_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lcCopyRevSlice) :
    Meets w p fn ((lcCopyRevSliceSpec w).withCost fun x _ => lcCopyRevSliceCost x.len) := by
  sep_enter x with hsL hdL hpS hpD hw
  rcases x with ⟨S, off, len, D, dOff, rev⟩
  dsimp only [lcCopyRevSliceCost] at *
  wr_set sl := (S.drop off).take len with hsl
  wr_set X := if rev = 0 then sl else sl.reverse with hX
  have hslL : sl.length = len := by simp [sl]; wr_omega
  have hXL : X.length = len := by
    simp only [X]; split_ifs <;> simp [hslL]
  sep_apply (show Assn.list pDst D = Assn.list pDst (D.take dOff ++ X.take 0 ++ D.drop (dOff + 0))
    by simp)
  sep_for (fun i (st : ℕ × ℕ) =>
    ⟨[pSrc, off, len, pDst, dOff, rev, i, st.1, st.2], i ≤ len, 45 * (len - i) + 4,
     [Assn.list pSrc S, Assn.list pDst (D.take dOff ++ X.take i ++ D.drop (dOff + i))]⟩)
    with ⟨v0, j0⟩
  · have hi : i < len := by wr_omega
    sep_step
    · sep_step
      have hXi : X[i]'(by wr_omega) = S[off + i]'(by wr_omega) := by
        simp [X, hcond, sl, List.getElem_take, List.getElem_drop]
      have hset := glue_window_set D X (o := dOff) (i := i) (by wr_omega) (by wr_omega)
      rw [hXi] at hset
      sep_step
    · sep_step
      subst hj
      sep_step
      have hXi : X[i]'(by wr_omega) = S[off + (len - 1 - i)]'(by wr_omega) := by
        simp only [X, hcond, ↓reduceIte, List.getElem_reverse, hslL, sl, List.getElem_take,
          List.getElem_drop]
      have hset := glue_window_set D X (o := dOff) (i := i) (by wr_omega) (by wr_omega)
      rw [hXi] at hset
      sep_step
  · rw [List.take_of_length_le (le_of_eq hXL)]
    sep_run

/-! ## 3. `lcOrientTx`: orient `r` paths of a transaction according to a mask -/

@[expose] public section

/-- Skip the first `s` paths of the transaction at `pL`, then copy the next `r` paths to `pOut`,
reversing each path whose first vertex is not marked `1` in `pMask`. Return the number of words
written. -/
wram_def lcOrientTx (copyRev : ℕ) (pL, s, r, pMask, pOut) {
  q := 1
  for k in 0 .. s {
    n1 := mem[pL + q]
    n2 := mem[pL + q + 1 + n1]
    q := q + 2 + n1 + n2
  }
  mem[pOut + 0] := r
  o := 1
  for j in 0 .. r {
    nv := mem[pL + q]
    ne := mem[pL + q + 1 + nv]
    v0 := mem[pL + q + 1]
    mk := mem[pMask + v0]
    rev := 1 - mk
    mem[pOut + o] := nv
    t := copyRev(pL, q + 1, nv, pOut, o + 1, rev)
    mem[pOut + o + 1 + nv] := ne
    t := copyRev(pL, q + 2 + nv, ne, pOut, o + 2 + nv, rev)
    o := o + 2 + nv + ne
    q := q + 2 + nv + ne
  }
  return o
}

/-- Input of `lcOrientTx`. -/
structure OrientTxInput where
  Ps : List Path
  s : ℕ
  r : ℕ
  mask : List ℕ

/-- The post owns `(lcOrientTxDet Ps s r mask).encode`. -/
def lcOrientTxSpec (w : ℕ) : Spec OrientTxInput where
  pre := fun x args =>
    let C := lcOrientTxDet x.Ps x.s x.r x.mask
    ⨆ (pL : ℕ) (pMask : ℕ) (pOut : ℕ),
      ⌜args = [pL, x.s, x.r, pMask, pOut] ∧
        x.s + x.r ≤ x.Ps.length ∧
        (∀ j < x.r, 0 < (x.Ps.getD (x.s + j) ⟨[], []⟩).verts.length ∧
          (x.Ps.getD (x.s + j) ⟨[], []⟩).first < x.mask.length) ∧
        (∀ v ∈ x.mask, v = 0 ∨ v = 1) ∧
        pL + (Transaction.mk x.Ps).encode.length < 2 ^ w ∧
        pMask + x.mask.length < 2 ^ w ∧
        pOut + C.encode.length < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pL (Transaction.mk x.Ps).encode *
      Assn.list pMask x.mask *
      Assn.free pOut C.encode.length
  post := fun x args ret =>
    let C := lcOrientTxDet x.Ps x.s x.r x.mask
    ⨆ (pL : ℕ) (pMask : ℕ) (pOut : ℕ),
      ⌜args = [pL, x.s, x.r, pMask, pOut] ∧ ret = C.encode.length⌝ *
      Assn.list pL (Transaction.mk x.Ps).encode *
      Assn.list pMask x.mask *
      Assn.list pOut C.encode

/-- Cost of `lcOrientTx`: `O(s + r + |words of the transaction|)`. -/
def lcOrientTxCost (x : OrientTxInput) : ℕ :=
  50 * x.s + 170 * x.r + 130 * (Transaction.mk x.Ps).encode.length + 60

end

set_option maxHeartbeats 4000000 in
public theorem lcOrientTx_meets {w : ℕ} {p : Program} {fn copyRev : ℕ}
    (hp : p.procs[fn]? = some (lcOrientTx copyRev))
    (hcr : Meets w p copyRev ((lcCopyRevSliceSpec w).withCost fun x _ => lcCopyRevSliceCost x.len)) :
    Meets w p fn ((lcOrientTxSpec w).withCost fun x _ => lcOrientTxCost x) := by
  sep_enter x with hsr hok h01 hpL hpM hpO hw
  rcases x with ⟨Ps, s, r, mask⟩
  dsimp only [lcOrientTxCost] at *
  wr_set E := (Transaction.mk Ps).encode with hE
  have hEL : E.length = 1 + (Ps.flatMap Path.encode).length := by
    simp only [hE, Transaction.encode, List.length_cons]; wr_omega
  sep_step
  sep_for (fun k (st : ℕ × ℕ) =>
    ⟨[pL, s, r, pMask, pOut, 1 + ((Ps.take k).flatMap Path.encode).length, k,
      st.1, st.2, 0, 0, 0, 0, 0, 0, 0, 0],
     k ≤ s, 35 * (s - k) + 170 * r + 130 * E.length + 30,
     [Assn.list pL E, Assn.list pMask mask,
      Assn.free pOut (lcOrientTxDet Ps s r mask).encode.length]⟩) with ⟨n10, n20⟩
  · have hk : k < Ps.length := by wr_omega
    have hpre := glue_path_prefix hk
    obtain ⟨e0, e1, eL, -, -⟩ := glue_path_encode_fields Ps[k]
    have h1 := glue_path_flatMap_take_succ Ps hk
    have h2 := glue_path_flatMap_take_le Ps (k + 1)
    have rd : ∀ (a j : ℕ) (ha : a < E.length), j < Ps[k].encode.length →
        a = 1 + ((Ps.take k).flatMap Path.encode).length + j → E[a] = Ps[k].encode.getD j 0 := by
      rintro a j ha hj rfl; rw [← List.getD_eq_getElem _ 0 ha]; exact glue_prefix_getD hpre hj
    sep_step
    have hn1' : n1 = Ps[k].verts.length :=
      hn1.trans ((rd _ 0 _ (by wr_omega) (by wr_omega)).trans e0)
    subst hn1'
    sep_step
    have hn2' : n2 = Ps[k].edges.length :=
      hn2.trans ((rd _ (1 + Ps[k].verts.length) _ (by wr_omega) (by wr_omega)).trans e1)
    subst hn2'
    sep_step
  · wr_set C := lcOrientTxDet Ps s r mask with hC
    wr_set Cs := C.paths with hCs
    have hCsL : Cs.length = r := by simp [Cs, C, lcOrientTxDet]
    have hNL : C.encode.length = 1 + (Cs.flatMap Path.encode).length := by
      simp only [Transaction.encode, List.length_cons, Cs]; wr_omega
    have hCj : ∀ j (hj : j < Cs.length), Cs[j] = lcOrientPathDet mask Ps[s + j] := by
      intro j hj
      simp [Cs, C, lcOrientTxDet, List.getElem?_eq_getElem (show s + j < Ps.length by wr_omega)]
    have hN0 : (List.replicate C.encode.length 0).set 0 r =
        (r :: (Cs.take 0).flatMap Path.encode) ++
          List.replicate (C.encode.length - (1 + ((Cs.take 0).flatMap Path.encode).length)) 0 := by
      obtain ⟨n, hn⟩ : ∃ n, C.encode.length = n + 1 := ⟨C.encode.length - 1, by wr_omega⟩
      rw [hn, List.replicate_succ]; simp
    sep_step
    rw [hN0]
    sep_step
    sep_for (fun j (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      ⟨[pL, s, r, pMask, pOut,
        1 + ((Ps.take (s + j)).flatMap Path.encode).length, s, n10, n20,
        1 + ((Cs.take j).flatMap Path.encode).length, j,
        st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2],
       j ≤ r, 130 * (E.length - (1 + ((Ps.take (s + j)).flatMap Path.encode).length)) +
         150 * (r - j) + 5,
       [Assn.list pL E, Assn.list pMask mask,
        Assn.list pOut ((r :: (Cs.take j).flatMap Path.encode) ++
          List.replicate (C.encode.length - (1 + ((Cs.take j).flatMap Path.encode).length)) 0)]⟩)
      with ⟨nv0, ne0, v00, mk0, rev0, t0⟩
    · have hj : j < r := by wr_omega
      have hjP : s + j < Ps.length := by wr_omega
      have hjC : j < Cs.length := by wr_omega
      obtain ⟨hQv, hQf⟩ : 0 < Ps[s + j].verts.length ∧ Ps[s + j].first < mask.length := by
        have := hok j hj; rwa [List.getD_eq_getElem _ _ hjP] at this
      have hpre := glue_path_prefix hjP
      obtain ⟨e0, e1, eL, sV, sE⟩ := glue_path_encode_fields Ps[s + j]
      have h1 := glue_path_flatMap_take_succ Ps hjP
      have h2 := glue_path_flatMap_take_le Ps (s + j + 1)
      have hc1 := glue_path_flatMap_take_succ Cs hjC
      have hc2 := glue_path_flatMap_take_le Cs (j + 1)
      have hfst := glue_path_encode_first hQv
      have rd : ∀ (a i' : ℕ) (ha : a < E.length), i' < Ps[s + j].encode.length →
          a = 1 + ((Ps.take (s + j)).flatMap Path.encode).length + i' →
          E[a] = Ps[s + j].encode.getD i' 0 := by
        rintro a i' ha hi' rfl
        rw [← List.getD_eq_getElem _ 0 ha]; exact glue_prefix_getD hpre hi'
      have sl : ∀ (a i' n : ℕ), i' + n ≤ Ps[s + j].encode.length →
          a = 1 + ((Ps.take (s + j)).flatMap Path.encode).length + i' →
          (E.drop a).take n = (Ps[s + j].encode.drop i').take n := by
        rintro a i' n h rfl; exact glue_prefix_slice hpre h
      sep_step
      have hnv' : nv = Ps[s + j].verts.length :=
        hnv.trans ((rd _ 0 _ (by wr_omega) (by wr_omega)).trans e0)
      subst hnv'
      sep_step
      have hne' : ne = Ps[s + j].edges.length :=
        hne.trans ((rd _ (1 + Ps[s + j].verts.length) _ (by wr_omega) (by wr_omega)).trans e1)
      subst hne'
      sep_step
      have hv0' : v0 = Ps[s + j].first :=
        hv0.trans ((rd _ 1 _ (by wr_omega) (by wr_omega)).trans hfst)
      subst hv0'
      sep_step
      have hmk_get : mk = mask.getD Ps[s + j].first 0 := by
        rw [hmk, List.getD_eq_getElem _ _ hQf]
      have hmk01 : mk = 0 ∨ mk = 1 := h01 _ (by rw [hmk]; exact List.getElem_mem _)
      sep_step
      wr_set X := (Cs.take j).flatMap Path.encode with hX
      wr_set P0 := (Ps.take (s + j)).flatMap Path.encode with hP0
      wr_set Q := Ps[s + j] with hQ
      wr_set Cj := lcOrientPathDet mask Q with hCjd
      have hCjeq : Cs[j] = Cj := hCj j hjC
      have hCjeqL : Cs[j].encode.length = Cj.encode.length := by rw [hCjeq]
      have hCjL : Cj.encode.length = 2 + Q.verts.length + Q.edges.length := by
        rw [lcOrientPathDet_encode_length]; exact eL
      have hOL : C.encode.length ≥ 1 + X.length + Cj.encode.length := by
        rw [← hCjeq]; wr_omega
      have hrev_iff : (1 - mk = 0) ↔ (mask.getD Q.first 0 = 1) := by wr_omega
      have hCjV : Cj.verts = if 1 - mk = 0 then Q.verts else Q.verts.reverse := by
        simp only [Cj, lcOrientPathDet, Path.reverse]
        by_cases h : 1 - mk = 0
        · simp only [h, hrev_iff.mp h, ↓reduceIte]
        · have h' : mask.getD Q.first 0 ≠ 1 := fun hc => h (hrev_iff.mpr hc)
          simp only [h, h', ↓reduceIte]
      have hCjE : Cj.edges = if 1 - mk = 0 then Q.edges else Q.edges.reverse := by
        simp only [Cj, lcOrientPathDet, Path.reverse]
        by_cases h : 1 - mk = 0
        · simp only [h, hrev_iff.mp h, ↓reduceIte]
        · have h' : mask.getD Q.first 0 ≠ 1 := fun hc => h (hrev_iff.mpr hc)
          simp only [h, h', ↓reduceIte]
      have hCjVL : Cj.verts.length = Q.verts.length := by
        rw [hCjV]; split_ifs <;> simp
      have hCjEL : Cj.edges.length = Q.edges.length := by
        rw [hCjE]; split_ifs <;> simp
      sep_step
      rw [glue_set_after (m := C.encode.length - (1 + X.length)) (o := 1 + X.length) (r :: X)
        Q.verts.length (by wr_omega) (by simp; wr_omega)]
      have hsv : (E.drop (1 + P0.length + 1)).take Q.verts.length = Q.verts := by
        rw [sl _ (1 + 0) _ (by wr_omega) (by wr_omega), sV 0 _ (by wr_omega), List.drop_zero,
          List.take_length]
      sep_step from (⟨E, 1 + P0.length + 1, Q.verts.length,
        ((r :: X) ++ [Q.verts.length]) ++
          List.replicate (C.encode.length - (1 + X.length) - 1) 0,
        1 + X.length + 1, 1 - mk⟩ : CopyRevSliceInput)
      rw [hsv, ← hCjV, glue_copy_after_of ((r :: X) ++ [Q.verts.length]) Cj.verts
        (t := 1 + X.length + 1) (n := Q.verts.length) (by simp; wr_omega) (by wr_omega)]
      sep_step
      rw [glue_set_after (m := C.encode.length - (1 + X.length) - 1 - Cj.verts.length)
        (o := X.length + Q.verts.length + 2)
        ((r :: X) ++ [Q.verts.length] ++ Cj.verts) Q.edges.length
        (by wr_omega) (by simp; wr_omega)]
      have hse : (E.drop (1 + P0.length + 2 + Q.verts.length)).take Q.edges.length = Q.edges := by
        rw [sl _ (2 + Q.verts.length + 0) _ (by wr_omega) (by wr_omega), sE 0 _ (by wr_omega),
          List.drop_zero, List.take_length]
      sep_step from (⟨E, 1 + P0.length + 2 + Q.verts.length, Q.edges.length,
        ((r :: X) ++ [Q.verts.length] ++ Cj.verts ++ [Q.edges.length]) ++
          List.replicate (C.encode.length - (1 + X.length) - 1 - Cj.verts.length - 1) 0,
        1 + X.length + 2 + Q.verts.length, 1 - mk⟩ : CopyRevSliceInput)
      rw [hse, ← hCjE, glue_copy_after_of
        ((r :: X) ++ [Q.verts.length] ++ Cj.verts ++ [Q.edges.length]) Cj.edges
        (t := 1 + X.length + 2 + Q.verts.length) (n := Q.edges.length)
        (by simp; wr_omega) (by wr_omega),
        glue_out_path_step (r :: X) Cj (m' := C.encode.length -
          (1 + ((Cs.take (j + 1)).flatMap Path.encode).length)) (by wr_omega) (by wr_omega) (by wr_omega),
        show (r :: X) ++ Cj.encode = r :: (Cs.take (j + 1)).flatMap Path.encode by
          rw [glue_path_flatMap_take_succ_eq Cs hjC, hCjeq]; rfl]
      have h1' : ((Ps.take (s + (j + 1))).flatMap Path.encode).length =
          P0.length + Q.encode.length := by
        rw [show s + (j + 1) = s + j + 1 by wr_omega]; exact h1
      have h2' : ((Ps.take (s + (j + 1))).flatMap Path.encode).length ≤
          (Ps.flatMap Path.encode).length := by
        rw [show s + (j + 1) = s + j + 1 by wr_omega]; exact h2
      dsimp only [lcCopyRevSliceCost]
      sep_step
      sep_step
    · have hfin : (r :: (Cs.take r).flatMap Path.encode) ++ List.replicate (C.encode.length -
          (1 + ((Cs.take r).flatMap Path.encode).length)) 0 = C.encode := by
        rw [List.take_of_length_le (by wr_omega),
          show C.encode.length - (1 + (Cs.flatMap Path.encode).length) = 0 by wr_omega,
          List.replicate_zero, List.append_nil]
        show r :: Cs.flatMap Path.encode = C.paths.length :: C.paths.flatMap Path.encode
        rw [← hCs, hCsL]
      have ho : 1 + ((Cs.take r).flatMap Path.encode).length = C.encode.length := by
        rw [List.take_of_length_le (by wr_omega)]; wr_omega
      have hle := glue_path_flatMap_take_le Ps (s + r)
      rw [hfin]
      sep_run

/-! ## 4. `lcSelAll`: first-endpoint index lookup of paths in `P_crop` -/

public section

/-- Table of length `n` storing `j + 1` at `v` for the first `j < k` with `(crop[j]).first = v`,
or `0` if none. -/
@[expose] def lcFirstIdxTab (n : ℕ) (crop : List Path) (k : ℕ) : List ℕ :=
  (List.range k).foldl (fun acc j =>
    let v := (crop.getD j ⟨[], []⟩).first
    if v < acc.length then if acc.getD v 0 = 0 then acc.set v (j + 1) else acc else acc)
    (List.replicate n 0)

theorem lcFirstIdxTab_length (n : ℕ) (crop : List Path) (k : ℕ) :
    (lcFirstIdxTab n crop k).length = n := by
  induction k with
  | zero => simp [lcFirstIdxTab]
  | succ k ih =>
    rw [lcFirstIdxTab, List.range_succ, List.foldl_append, ← lcFirstIdxTab]
    simp only [List.foldl_cons, List.foldl_nil]
    split_ifs <;> simp [ih]

theorem lcFirstIdxTab_succ (n : ℕ) (crop : List Path) (k : ℕ) :
    lcFirstIdxTab n crop (k + 1) =
      let acc := lcFirstIdxTab n crop k
      let v := (crop.getD k ⟨[], []⟩).first
      if v < acc.length then if acc.getD v 0 = 0 then acc.set v (k + 1) else acc else acc := by
  rw [lcFirstIdxTab, List.range_succ, List.foldl_append, ← lcFirstIdxTab]
  rfl

/-- At `v < n`, `lcFirstIdxTab n crop k` holds `idx + 1` where `idx = ((crop.take k).map Path.first).idxOf v`
if `idx < k` (when `k ≤ crop.length`), and `0` otherwise. -/
theorem lcFirstIdxTab_getD (n : ℕ) (crop : List Path) (k : ℕ) (hk : k ≤ crop.length)
    (v : ℕ) (hv : v < n) :
    (lcFirstIdxTab n crop k).getD v 0 =
      let idx := ((crop.take k).map Path.first).idxOf v
      if idx < k then idx + 1 else 0 := by
  induction k with
  | zero =>
    rw [List.getD_eq_getElem _ _ (by simp [lcFirstIdxTab]; exact hv)]
    simp [lcFirstIdxTab]
  | succ k ih =>
    have ih := ih (by wr_omega)
    have hk' : k < crop.length := by wr_omega
    have hL : (lcFirstIdxTab n crop k).length = n := lcFirstIdxTab_length n crop k
    have htake : (crop.take (k + 1)).map Path.first =
        (crop.take k).map Path.first ++ [crop[k].first] := by
      rw [List.take_succ_eq_append_getElem hk', List.map_append]; simp
    have hlen_t : ((crop.take k).map Path.first).length = k := by simp; wr_omega
    rw [lcFirstIdxTab_succ, htake]
    dsimp only
    rw [List.getD_eq_getElem _ _ hk']
    have hidx_eq : ((crop.take k).map Path.first ++ [crop[k].first]).idxOf v =
        if v ∈ (crop.take k).map Path.first then ((crop.take k).map Path.first).idxOf v
        else if crop[k].first = v then k else k + 1 := by
      by_cases hm : v ∈ (crop.take k).map Path.first
      · rw [List.idxOf_append_of_mem hm]; simp only [hm, ↓reduceIte]
      · simp only [hm, ↓reduceIte, List.idxOf_append_of_notMem hm, hlen_t]
        by_cases heq : crop[k].first = v
        · simp [heq]
        · simp [heq]
    rw [hidx_eq]
    by_cases hm : v ∈ (crop.take k).map Path.first
    · have hlt : ((crop.take k).map Path.first).idxOf v < k := by
        have := List.idxOf_lt_length_iff.mpr hm; wr_omega
      have hne0 : (lcFirstIdxTab n crop k).getD v 0 ≠ 0 := by
        rw [ih]; dsimp only; simp only [hlt, ↓reduceIte]; wr_omega
      have hlt1 : ((crop.take k).map Path.first).idxOf v < k + 1 := by wr_omega
      simp only [hm, ↓reduceIte, hlt1]
      split_ifs with h1 h2
      · by_cases hv' : crop[k].first = v
        · rw [hv'] at h2; exact absurd h2 hne0
        · rw [List.getD_eq_getElem _ _ (by simp [hL]; exact hv), List.getElem_set_ne hv',
            ← List.getD_eq_getElem _ _ (by wr_omega), ih]
          dsimp only; simp only [hlt, ↓reduceIte]
      · rw [ih]; dsimp only; simp only [hlt, ↓reduceIte]
      · rw [ih]; dsimp only; simp only [hlt, ↓reduceIte]
    · have hge : ((crop.take k).map Path.first).idxOf v = k := by
        have hle := List.idxOf_le_length (l := (crop.take k).map Path.first) (a := v)
        have hnot : ¬ ((crop.take k).map Path.first).idxOf v < ((crop.take k).map Path.first).length :=
          fun h => hm (List.idxOf_lt_length_iff.mp h)
        wr_omega
      have heq0 : (lcFirstIdxTab n crop k).getD v 0 = 0 := by
        rw [ih]; dsimp only; simp only [hge, Nat.lt_irrefl, ↓reduceIte]
      simp only [hm, ↓reduceIte]
      by_cases heq : crop[k].first = v
      · subst heq
        simp only [hL, hv, ↓reduceIte, heq0]
        rw [List.getD_eq_getElem _ _ (by simp [hL]; exact hv), List.getElem_set_self]
        simp
      · simp only [heq, ↓reduceIte, Nat.lt_irrefl]
        split_ifs with h1 h2
        · rw [List.getD_eq_getElem _ _ (by simp [hL]; exact hv), List.getElem_set_ne heq,
            ← List.getD_eq_getElem _ _ (by wr_omega), heq0]
        · exact heq0
        · exact heq0

/-- Reading `lcFirstIdxTab n crop crop.length` at `v < n` gives `(crop.map Path.first).idxOf v`. -/
theorem lcFirstIdxTab_lookup (n : ℕ) (crop : List Path) {v : ℕ} (hv : v < n) :
    (let t := (lcFirstIdxTab n crop crop.length).getD v 0
     if t = 0 then crop.length else t - 1) = (crop.map Path.first).idxOf v := by
  have h := lcFirstIdxTab_getD n crop crop.length le_rfl v hv
  rw [List.take_length] at h
  dsimp only at h ⊢
  rw [h]
  by_cases hlt : (crop.map Path.first).idxOf v < crop.length
  · simp [hlt]
  · have hle : (crop.map Path.first).idxOf v ≤ crop.length := by
      have := List.idxOf_le_length (l := crop.map Path.first) (a := v)
      simpa using this
    simp [hlt]; wr_omega

end

@[expose] public section

/-- Compute `selAll = rails.map fun P => (crop.map Path.first).idxOf P.first` from the encoded
transactions at `pCrop` and `pRails`, using a zero scratch table `pTab` of length `n`. -/
wram_def lcSelAll (pCrop, pRails, pTab, pOut) {
  r0 := mem[pCrop + 0]
  q := 1
  for j in 0 .. r0 {
    nv := mem[pCrop + q]
    ne := mem[pCrop + q + 1 + nv]
    v0 := mem[pCrop + q + 1]
    cur := mem[pTab + v0]
    if cur == 0 {
      mem[pTab + v0] := j + 1
    }
    q := q + 2 + nv + ne
  }
  nr := mem[pRails + 0]
  q2 := 1
  for k in 0 .. nr {
    nv2 := mem[pRails + q2]
    ne2 := mem[pRails + q2 + 1 + nv2]
    v1 := mem[pRails + q2 + 1]
    t := mem[pTab + v1]
    if t == 0 {
      mem[pOut + k] := r0
    } else {
      mem[pOut + k] := t - 1
    }
    q2 := q2 + 2 + nv2 + ne2
  }
  return nr
}

/-- Input of `lcSelAll`: vertex bound `n`, restricted paths `crop`, and paths `rails`. -/
structure SelAllInput where
  n : ℕ
  crop : List Path
  rails : List Path

/-- Specification of `lcSelAll`: writes `rails.map fun P => (crop.map Path.first).idxOf P.first`. -/
def lcSelAllSpec (w : ℕ) : Spec SelAllInput where
  pre := fun x args =>
    ⨆ (pCrop : ℕ) (pRails : ℕ) (pTab : ℕ) (pOut : ℕ),
      ⌜args = [pCrop, pRails, pTab, pOut] ∧
        (∀ P ∈ x.crop, 0 < P.verts.length ∧ P.first < x.n) ∧
        (∀ P ∈ x.rails, 0 < P.verts.length ∧ P.first < x.n) ∧
        pCrop + (Transaction.mk x.crop).encode.length < 2 ^ w ∧
        pRails + (Transaction.mk x.rails).encode.length < 2 ^ w ∧
        pTab + x.n < 2 ^ w ∧ pOut + x.rails.length < 2 ^ w ∧
        x.crop.length + 1 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pCrop (Transaction.mk x.crop).encode *
      Assn.list pRails (Transaction.mk x.rails).encode *
      Assn.free pTab x.n * Assn.free pOut x.rails.length
  post := fun x args ret =>
    ⨆ (pCrop : ℕ) (pRails : ℕ) (pTab : ℕ) (pOut : ℕ),
      ⌜args = [pCrop, pRails, pTab, pOut] ∧ ret = x.rails.length⌝ *
      Assn.list pCrop (Transaction.mk x.crop).encode *
      Assn.list pRails (Transaction.mk x.rails).encode *
      Assn.list pTab (lcFirstIdxTab x.n x.crop x.crop.length) *
      Assn.list pOut (x.rails.map fun P => (x.crop.map Path.first).idxOf P.first)

/-- Cost of `lcSelAll`: `O(|crop| + |rails| + 1)`. -/
def lcSelAllCost (x : SelAllInput) : ℕ :=
  100 * x.crop.length + 100 * x.rails.length + 60

end

set_option maxHeartbeats 4000000 in
public theorem lcSelAll_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lcSelAll) :
    Meets w p fn ((lcSelAllSpec w).withCost fun x _ => lcSelAllCost x) := by
  sep_enter x with hcrop hrails hpC hpR hpT hpO hr0fit hw
  rcases x with ⟨n, crop, rails⟩
  dsimp only [lcSelAllCost] at *
  wr_set EC := (Transaction.mk crop).encode with hEC
  wr_set ER := (Transaction.mk rails).encode with hER
  have hECL : EC.length = 1 + (crop.flatMap Path.encode).length := by
    simp only [hEC, Transaction.encode, List.length_cons]; wr_omega
  have hERL : ER.length = 1 + (rails.flatMap Path.encode).length := by
    simp only [hER, Transaction.encode, List.length_cons]; wr_omega
  have hEC0 : EC[0]'(by wr_omega) = crop.length := rfl
  have hER0 : ER[0]'(by wr_omega) = rails.length := rfl
  sep_apply (show Assn.free pTab n = Assn.list pTab (lcFirstIdxTab n crop 0) by rfl)
  sep_step
  sep_step
  sep_for (fun j (st : ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pCrop, pRails, pTab, pOut, crop.length,
      1 + ((crop.take j).flatMap Path.encode).length, j,
      st.1, st.2.1, st.2.2.1, st.2.2.2, 0, 0, 0, 0, 0, 0, 0],
     j ≤ crop.length, 85 * (crop.length - j) + 100 * rails.length + 40,
     [Assn.list pCrop EC, Assn.list pRails ER,
      Assn.list pTab (lcFirstIdxTab n crop j), Assn.free pOut rails.length]⟩)
    with ⟨nv0, ne0, v00, cur0⟩
  · have hj : j < crop.length := by wr_omega
    obtain ⟨hQv, hQf⟩ := hcrop _ (List.getElem_mem hj)
    have hpre := glue_path_prefix hj
    obtain ⟨e0, e1, eL, -, -⟩ := glue_path_encode_fields crop[j]
    have h1 := glue_path_flatMap_take_succ crop hj
    have h2 := glue_path_flatMap_take_le crop (j + 1)
    have hfst := glue_path_encode_first hQv
    have hTL := lcFirstIdxTab_length n crop j
    have rd : ∀ (a i' : ℕ) (ha : a < EC.length), i' < crop[j].encode.length →
        a = 1 + ((crop.take j).flatMap Path.encode).length + i' →
        EC[a] = crop[j].encode.getD i' 0 := by
      rintro a i' ha hi' rfl
      rw [← List.getD_eq_getElem _ 0 ha]; exact glue_prefix_getD hpre hi'
    sep_step
    have hnv' : nv = crop[j].verts.length :=
      hnv.trans ((rd _ 0 _ (by wr_omega) (by wr_omega)).trans e0)
    subst hnv'
    sep_step
    have hne' : ne = crop[j].edges.length :=
      hne.trans ((rd _ (1 + crop[j].verts.length) _ (by wr_omega) (by wr_omega)).trans e1)
    subst hne'
    sep_step
    have hv0' : v0 = crop[j].first :=
      hv0.trans ((rd _ 1 _ (by wr_omega) (by wr_omega)).trans hfst)
    subst hv0'
    sep_step
    have hcur_get : cur = (lcFirstIdxTab n crop j).getD crop[j].first 0 := by
      rw [hcur, List.getD_eq_getElem _ _ (by wr_omega)]
    sep_step
    · sep_step
      have hsucc : (lcFirstIdxTab n crop j).set crop[j].first (j + 1) =
          lcFirstIdxTab n crop (j + 1) := by
        rw [lcFirstIdxTab_succ]
        dsimp only
        rw [List.getD_eq_getElem _ _ hj, hTL, ← hcur_get]
        simp only [hQf, hcond, ↓reduceIte]
      rw [hsucc]
      sep_step
    · have hsucc : lcFirstIdxTab n crop j = lcFirstIdxTab n crop (j + 1) := by
        rw [lcFirstIdxTab_succ]
        dsimp only
        rw [List.getD_eq_getElem _ _ hj, hTL, ← hcur_get]
        simp only [hQf, hcond, ↓reduceIte]
      rw [hsucc]
      sep_step
      sep_step
  · wr_set ans := rails.map fun P => (crop.map Path.first).idxOf P.first with hans
    have hansL : ans.length = rails.length := by simp [ans]
    let g : ℕ → ℕ := fun k => ans.getD k 0
    sep_apply (show Assn.free pOut rails.length = Assn.list pOut (glueTabPref rails.length 0 g) by
      rw [glueTabPref_zero]; rfl)
    sep_step
    sep_step
    sep_for (fun k (st : ℕ × ℕ × ℕ × ℕ) =>
      ⟨[pCrop, pRails, pTab, pOut, crop.length,
        1 + ((crop.take crop.length).flatMap Path.encode).length, crop.length,
        nv0, ne0, v00, cur0, rails.length,
        1 + ((rails.take k).flatMap Path.encode).length, k,
        st.1, st.2.1, st.2.2.1, st.2.2.2],
       k ≤ rails.length, 85 * (rails.length - k) + 6,
       [Assn.list pCrop EC, Assn.list pRails ER,
        Assn.list pTab (lcFirstIdxTab n crop crop.length),
        Assn.list pOut (glueTabPref rails.length k g)]⟩)
      with ⟨nv20, ne20, v10, t0⟩
    · have hk : k < rails.length := by wr_omega
      obtain ⟨hQv, hQf⟩ := hrails _ (List.getElem_mem hk)
      have hpre := glue_path_prefix hk
      obtain ⟨e0, e1, eL, -, -⟩ := glue_path_encode_fields rails[k]
      have h1 := glue_path_flatMap_take_succ rails hk
      have h2 := glue_path_flatMap_take_le rails (k + 1)
      have hfst := glue_path_encode_first hQv
      have hTL := lcFirstIdxTab_length n crop crop.length
      have hPL := glueTabPref_length g (le_of_lt hk)
      have rd : ∀ (a i' : ℕ) (ha : a < ER.length), i' < rails[k].encode.length →
          a = 1 + ((rails.take k).flatMap Path.encode).length + i' →
          ER[a] = rails[k].encode.getD i' 0 := by
        rintro a i' ha hi' rfl
        rw [← List.getD_eq_getElem _ 0 ha]; exact glue_prefix_getD hpre hi'
      sep_step
      have hnv2' : nv2 = rails[k].verts.length :=
        hnv2.trans ((rd _ 0 _ (by wr_omega) (by wr_omega)).trans e0)
      subst hnv2'
      sep_step
      have hne2' : ne2 = rails[k].edges.length :=
        hne2.trans ((rd _ (1 + rails[k].verts.length) _ (by wr_omega) (by wr_omega)).trans e1)
      subst hne2'
      sep_step
      have hv1' : v1 = rails[k].first :=
        hv1.trans ((rd _ 1 _ (by wr_omega) (by wr_omega)).trans hfst)
      subst hv1'
      sep_step
      have ht_get : t = (lcFirstIdxTab n crop crop.length).getD rails[k].first 0 := by
        rw [ht, List.getD_eq_getElem _ _ (by wr_omega)]
      have hlook := lcFirstIdxTab_lookup n crop hQf
      dsimp only at hlook
      rw [← ht_get] at hlook
      have hgk : g k = (crop.map Path.first).idxOf rails[k].first := by
        show ans.getD k 0 = _
        rw [List.getD_eq_getElem _ _ (by wr_omega)]
        simp [ans]
      sep_step
      · sep_step
        have hval : crop.length = g k := by rw [hgk, ← hlook]; simp only [hcond, ↓reduceIte]
        rw [hval, glueTabPref_set g hk]
        sep_step
      · sep_step
        have hval : t - 1 = g k := by rw [hgk, ← hlook]; simp only [hcond, ↓reduceIte]
        rw [hval, glueTabPref_set g hk]
        sep_step
    · rw [hER0, glueTabPref_self, show rails.length = ans.length from hansL.symm, glue_tab_getD]
      sep_run

end MinorDecomp
