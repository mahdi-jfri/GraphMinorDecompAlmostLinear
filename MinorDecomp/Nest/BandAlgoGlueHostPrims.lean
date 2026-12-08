/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoCropMain
public import MinorDecomp.Nest.BandAlgoGlueHost
public import MinorDecomp.Nest.BandAlgoLetterHandleDet
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Glue procedures of the band programs: shared host list and flag primitives

Low-level linear-time primitives used by the crosscap host (`BandAlgoGlueHostLists`), handle host
(`BandAlgoGlueHandle`), and handle chord-piece (`BandAlgoGlueHandle2`) glue procedures:

1. `lcCopyRevOff`: copy a slice in reverse into a destination buffer (`O(len + 1)`).
2. `lcWriteBankSeg`: write `lcBankSeg bank u v` (= `letterSeg bank u v`) into a buffer
   (`O(|bank| + 1)`).
3. `lcWriteHostSide`: write `(lcBankSeg b1 u end ++ nds.reverse.dropLast ++ lcBankSeg b2 start v).tail`
   into a zero-padded output buffer (`O(|b1| + |nds| + |b2| + 1)`).
4. `lcFaceStepPow`: iterate `M.faceStep` `k` times from flag `f` (`O(k + 1)`).
5. `lcFindFaceRotProc`: compute `lcFindFaceRot M f len target` (`O(len + 1)`).
6. `lcAlignFlagProc`: compute `lcAlignFlag M z a b` (`O(M.F + 1)`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

/-! ## Pure list and map helper lemmas -/

public section

theorem lcBankSeg_length_le (bank : List ℕ) (u v : ℕ) :
    (lcBankSeg bank u v).length ≤ bank.length := by
  unfold lcBankSeg; dsimp only
  split_ifs <;> simp

theorem lcBankSeg_length_eq (bank : List ℕ) {u v : ℕ}
    (hu : bank.idxOf u < bank.length) (hv : bank.idxOf v < bank.length) :
    (lcBankSeg bank u v).length =
      if bank.idxOf v < bank.idxOf u then bank.idxOf u - bank.idxOf v
      else bank.idxOf v - bank.idxOf u := by
  unfold lcBankSeg; dsimp only
  split_ifs <;> simp <;> wr_omega

theorem reverse_dropLast_eq_drop_one_reverse (l : List ℕ) :
    l.reverse.dropLast = (l.drop 1).reverse := by
  cases l with
  | nil => rfl
  | cons a as => simp

theorem getLastD_eq_getElem_sub_one {l : List ℕ} (hl : 0 < l.length) :
    l.getLastD 0 = l[l.length - 1]'(by wr_omega) := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
  simp [List.getElem?_eq_getElem (show l.length - 1 < l.length by wr_omega)]

theorem labN_eq_succ_iff (M : NodeMap) (z : Fin M.F) (v : ℕ) :
    M.labN z.1 = v + 1 ↔ M.lab z = some v := by
  simp only [NodeMap.labN, z.2, ↓reduceDIte]
  cases h : M.lab z with
  | none => simp [labCode]
  | some w => simp [labCode]

theorem lcFindFaceRot_le (M : NodeMap) (f : Fin M.F) (len target : ℕ) :
    lcFindFaceRot M f len target ≤ len := by
  unfold lcFindFaceRot
  cases h : (List.range len).find? (fun r => M.lab (M.faceStep^[r] f) == some target) with
  | none => simp
  | some r =>
    have hr := List.mem_of_find?_eq_some h
    rw [List.mem_range] at hr
    simp; wr_omega

/-- Helper definition for the side list of a host skeleton edge. -/
@[expose] def lcHostSide (bank1 : List ℕ) (u : ℕ) (nds : List ℕ) (bank2 : List ℕ) (v : ℕ) :
    List ℕ :=
  (lcBankSeg bank1 u (nds.getLastD 0) ++ nds.reverse.dropLast ++
    lcBankSeg bank2 (nds.getD 0 0) v).tail

theorem lcHostSide_length_le (bank1 : List ℕ) (u : ℕ) (nds : List ℕ) (bank2 : List ℕ) (v : ℕ) :
    (lcHostSide bank1 u nds bank2 v).length ≤
      (lcBankSeg bank1 u (nds.getLastD 0)).length + (nds.length - 1) +
        (lcBankSeg bank2 (nds.getD 0 0) v).length := by
  unfold lcHostSide
  rw [reverse_dropLast_eq_drop_one_reverse]
  simp; wr_omega

end

/-! ## 1. `lcCopyRevOff`: reverse-copy a slice into a buffer -/

@[expose] public section

/-- Copy `len` words from `src + srcOff` in reverse order into `dst + dstOff`. -/
wram_def lcCopyRevOff (src, srcOff, dst, dstOff, len) {
  for i in 0 .. len {
    j := srcOff + (len - 1 - i)
    v := mem[src + j]
    mem[dst + dstOff + i] := v
  }
  return 0
}

/-- Specification of `lcCopyRevOff`: writes `((S.drop srcOff).take len).reverse` at `dstOff`. -/
def lcCopyRevOffSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × List ℕ × ℕ) where
  pre := fun (S, srcOff, len, D, dstOff) args =>
    ⨆ (src : ℕ) (dst : ℕ),
      ⌜args = [src, srcOff, dst, dstOff, len] ∧
        srcOff + len ≤ S.length ∧ dstOff + len ≤ D.length ∧
        src + S.length < 2 ^ w ∧ dst + D.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list src S * Assn.list dst D
  post := fun (S, srcOff, len, D, dstOff) args ret =>
    ⨆ (src : ℕ) (dst : ℕ),
      ⌜args = [src, srcOff, dst, dstOff, len] ∧ ret = 0⌝ *
      Assn.list src S *
      Assn.list dst (D.take dstOff ++ ((S.drop srcOff).take len).reverse ++ D.drop (dstOff + len))

/-- Cost of `lcCopyRevOff`: `O(len + 1)`. -/
def lcCopyRevOffCost (len : ℕ) : ℕ := 60 * len + 25

end

set_option maxHeartbeats 400000 in
public theorem lcCopyRevOff_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lcCopyRevOff) :
    Meets w p fn ((lcCopyRevOffSpec w).withCost fun x _ => lcCopyRevOffCost x.2.2.1) := by
  sep_enter ⟨S, srcOff, len, D, dstOff⟩ with hsL hdL hpS hpD hw1
  dsimp only [lcCopyRevOffCost]
  wr_set X := ((S.drop srcOff).take len).reverse with hX
  have hXL : X.length = len := by simp [X]; wr_omega
  sep_apply (show Assn.list dst D =
      Assn.list dst (D.take dstOff ++ X.take 0 ++ D.drop (dstOff + 0)) by simp)
  sep_for (fun i (st : ℕ × ℕ) =>
    ⟨[src, srcOff, dst, dstOff, len, i, st.1, st.2], i ≤ len, 45 * (len - i) + 4,
     [Assn.list src S, Assn.list dst (D.take dstOff ++ X.take i ++ D.drop (dstOff + i))]⟩)
    with ⟨j0, v0⟩
  · have hi : i < len := by wr_omega
    have hXi : X[i]'(by wr_omega) = S[srcOff + (len - 1 - i)]'(by wr_omega) := by
      simp only [X, List.getElem_reverse, List.getElem_take, List.getElem_drop,
        List.length_take, List.length_drop]
      congr 1; wr_omega
    have hset := glue_window_set D X (o := dstOff) (i := i) (by wr_omega) (by wr_omega)
    rw [hXi] at hset
    sep_step
    subst hj
    sep_step
    sep_step
  · have hXtake : X.take len = X := List.take_of_length_le (by wr_omega)
    rw [hXtake]
    sep_run

/-! ## 2. `lcWriteBankSeg`: write `lcBankSeg bank u v` -/

@[expose] public section

/-- Write `lcBankSeg bank u v` into `pDst + dOff` and return its length. -/
wram_def lcWriteBankSeg (findIdxP copyOffP copyRevOffP : ℕ) (pBank, lenB, u, v, pDst, dOff) {
  iu := findIdxP(pBank, lenB, u)
  iv := findIdxP(pBank, lenB, v)
  if iv < iu {
    len := iu - iv
    r := copyRevOffP(pBank, iv + 1, pDst, dOff, len)
    return len
  } else {
    len := iv - iu
    r := copyOffP(pBank, iu, pDst, dOff, len)
    return len
  }
}

/-- Input of `lcWriteBankSeg`. -/
structure WriteBankSegInput where
  bank : List ℕ
  u : ℕ
  v : ℕ
  dst : List ℕ
  dOff : ℕ

/-- Specification of `lcWriteBankSeg`: writes `lcBankSeg bank u v` at `dOff` and returns its
length. -/
def lcWriteBankSegSpec (w : ℕ) : Spec WriteBankSegInput where
  pre := fun x args =>
    ⨆ (pBank : ℕ) (pDst : ℕ),
      ⌜args = [pBank, x.bank.length, x.u, x.v, pDst, x.dOff] ∧
        x.bank.idxOf x.u < x.bank.length ∧ x.bank.idxOf x.v < x.bank.length ∧
        x.dOff + (lcBankSeg x.bank x.u x.v).length ≤ x.dst.length ∧
        pBank + x.bank.length < 2 ^ w ∧ pDst + x.dst.length < 2 ^ w ∧
        x.u < 2 ^ w ∧ x.v < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pBank x.bank * Assn.list pDst x.dst
  post := fun x args ret =>
    let seg := lcBankSeg x.bank x.u x.v
    ⨆ (pBank : ℕ) (pDst : ℕ),
      ⌜args = [pBank, x.bank.length, x.u, x.v, pDst, x.dOff] ∧ ret = seg.length⌝ *
      Assn.list pBank x.bank *
      Assn.list pDst (x.dst.take x.dOff ++ seg ++ x.dst.drop (x.dOff + seg.length))

/-- Cost of `lcWriteBankSeg`: `O(|bank| + 1)`. -/
def lcWriteBankSegCost (lenB : ℕ) : ℕ := 320 * lenB + 160

end

set_option maxHeartbeats 600000 in
public theorem lcWriteBankSeg_meets {w : ℕ} {p : Program} {fn findIdxP copyOffP copyRevOffP : ℕ}
    (hp : p.procs[fn]? = some (lcWriteBankSeg findIdxP copyOffP copyRevOffP))
    (hfi : Meets w p findIdxP ((cropFindIdxSpec w).withCost fun x _ => cropFindIdxCost x.1.length))
    (hcp : Meets w p copyOffP ((layerCopyOffSpec w).withCost fun x _ => 45 * x.2.2.1 + 20))
    (hcr : Meets w p copyRevOffP ((lcCopyRevOffSpec w).withCost fun x _ => lcCopyRevOffCost x.2.2.1)) :
    Meets w p fn ((lcWriteBankSegSpec w).withCost fun x _ => lcWriteBankSegCost x.bank.length) := by
  sep_enter x with hu hv hroom hpB hpD huW hvW hw1
  rcases x with ⟨bank, u, v, dst, dOff⟩
  dsimp only [lcWriteBankSegCost] at *
  have hsegL := lcBankSeg_length_eq bank hu hv
  sep_step from (bank, u)
  sep_step from (bank, v)
  sep_step
  · have hseg : lcBankSeg bank u v =
        ((bank.drop (bank.idxOf v + 1)).take (bank.idxOf u - bank.idxOf v)).reverse := by
      unfold lcBankSeg; simp [show ¬ bank.idxOf u ≤ bank.idxOf v by wr_omega]
    have hlen : (lcBankSeg bank u v).length = bank.idxOf u - bank.idxOf v := by
      rw [hsegL]; simp [hcond]
    sep_step; subst hlen_1
    sep_step from (bank, bank.idxOf v + 1, bank.idxOf u - bank.idxOf v, dst, dOff)
    rw [← hseg, ← hlen]
    sep_run
    dsimp only [cropFindIdxCost, lcCopyRevOffCost]; wr_omega
  · have hseg : lcBankSeg bank u v =
        (bank.drop (bank.idxOf u)).take (bank.idxOf v - bank.idxOf u) := by
      unfold lcBankSeg; simp [show bank.idxOf u ≤ bank.idxOf v by wr_omega]
    have hlen : (lcBankSeg bank u v).length = bank.idxOf v - bank.idxOf u := by
      rw [hsegL]; simp [show ¬ bank.idxOf v < bank.idxOf u by wr_omega]
    sep_step; subst hlen_1
    sep_step from (bank, bank.idxOf u, bank.idxOf v - bank.idxOf u, dst, dOff)
    rw [← hseg, ← hlen]
    sep_run
    dsimp only [cropFindIdxCost]; wr_omega

/-! ## 3. `lcWriteHostSide`: write a host skeleton side edge list -/

private theorem shift_tail_step (pref X : List ℕ) (m : ℕ) {j : ℕ}
    (hj : j < X.length - 1) :
    let dOff := pref.length
    let cur := pref ++ (X.tail.take j ++ X.drop j) ++ List.replicate m 0
    cur.set (dOff + j) (cur[dOff + j + 1]'(by simp [cur]; wr_omega)) =
      pref ++ (X.tail.take (j + 1) ++ X.drop (j + 1)) ++ List.replicate m 0 := by
  intro dOff cur
  have hL1 : (X.tail.take j).length = j := by simp; wr_omega
  have hXpos : 0 < X.length := by wr_omega
  have hXtl : X.tail.length = X.length - 1 := by simp
  have hget : cur[dOff + j + 1]'(by simp [cur]; wr_omega) = X.tail[j]'(by wr_omega) := by
    simp only [cur, dOff]
    rw [List.getElem_append_left (by simp; wr_omega)]
    rw [List.getElem_append_right (by wr_omega)]
    simp only [show pref.length + j + 1 - pref.length = j + 1 by wr_omega]
    rw [List.getElem_append_right (by wr_omega)]
    simp only [hL1, show j + 1 - j = 1 by wr_omega, List.getElem_drop, List.getElem_tail]
  rw [hget]
  simp only [cur, dOff]
  rw [List.append_assoc, List.set_append_right _ _ (by wr_omega),
    show pref.length + j - pref.length = j by wr_omega]
  rw [List.set_append_left _ _ (by simp; wr_omega)]
  rw [List.set_append_right _ _ (by wr_omega), hL1, Nat.sub_self]
  rw [List.drop_eq_getElem_cons (by wr_omega), List.set_cons_zero,
    List.take_succ_eq_append_getElem (by wr_omega)]
  simp only [List.append_assoc, List.singleton_append]

private theorem shift_tail_clear_last (pref X : List ℕ) (m : ℕ) (hX : 0 < X.length) :
    (pref ++ (X.tail.take (X.length - 1) ++ X.drop (X.length - 1)) ++ List.replicate m 0).set
        (pref.length + (X.length - 1)) 0 =
      pref ++ X.tail ++ List.replicate (m + 1) 0 := by
  have htl : X.tail.take (X.length - 1) = X.tail := List.take_of_length_le (by simp)
  have hdr : X.drop (X.length - 1) = [X[X.length - 1]'(by wr_omega)] := by
    rw [List.drop_eq_getElem_cons (by wr_omega), show X.length - 1 + 1 = X.length by wr_omega,
      List.drop_length]
  rw [htl, hdr, List.append_assoc, List.set_append_right _ _ (by wr_omega),
    show pref.length + (X.length - 1) - pref.length = X.length - 1 by wr_omega]
  rw [List.append_assoc, List.set_append_right _ _ (by simp)]
  simp only [List.length_tail, Nat.sub_self, List.cons_append, List.nil_append, List.set_cons_zero,
    ← List.append_assoc]
  rw [List.append_assoc, List.replicate_succ, List.append_assoc]

@[expose] public section

/-- Write `lcHostSide bank1 u nds bank2 v` at `pDst + dOff` inside a zero-padded buffer and return
its length. -/
wram_def lcWriteHostSide (bankSegP copyRevOffP : ℕ)
    (pB1, len1, u, pNds, lenNds, pB2, len2, v, pDst, dOff) {
  nStart := mem[pNds + 0]
  nEnd := mem[pNds + (lenNds - 1)]
  l1 := bankSegP(pB1, len1, u, nEnd, pDst, dOff)
  l2 := lenNds - 1
  r := copyRevOffP(pNds, 1, pDst, dOff + l1, l2)
  l3 := bankSegP(pB2, len2, nStart, v, pDst, dOff + l1 + l2)
  tot := l1 + l2 + l3
  if 0 < tot {
    t1 := tot - 1
    for j in 0 .. t1 {
      x := mem[pDst + (dOff + j + 1)]
      mem[pDst + (dOff + j)] := x
    }
    mem[pDst + (dOff + t1)] := 0
    return t1
  } else {
    return 0
  }
}

/-- Input of `lcWriteHostSide`: two boundaries, two endpoints, chord node list, already-written
prefix, and remaining zero room `mF`. -/
structure WriteHostSideInput where
  bank1 : List ℕ
  u : ℕ
  nds : List ℕ
  bank2 : List ℕ
  v : ℕ
  pref : List ℕ
  mF : ℕ

/-- Specification of `lcWriteHostSide`: appends `lcHostSide` to `pref` inside the zero-padded
output buffer and returns its length. -/
def lcWriteHostSideSpec (w : ℕ) : Spec WriteHostSideInput where
  pre := fun x args =>
    let rawLen := (lcBankSeg x.bank1 x.u (x.nds.getLastD 0)).length + (x.nds.length - 1) +
      (lcBankSeg x.bank2 (x.nds.getD 0 0) x.v).length
    ⨆ (pB1 : ℕ) (pNds : ℕ) (pB2 : ℕ) (pDst : ℕ),
      ⌜args = [pB1, x.bank1.length, x.u, pNds, x.nds.length, pB2, x.bank2.length, x.v, pDst,
          x.pref.length] ∧
        0 < x.nds.length ∧
        x.bank1.idxOf x.u < x.bank1.length ∧
        x.bank1.idxOf (x.nds.getLastD 0) < x.bank1.length ∧
        x.bank2.idxOf (x.nds.getD 0 0) < x.bank2.length ∧
        x.bank2.idxOf x.v < x.bank2.length ∧
        rawLen ≤ x.mF ∧
        pB1 + x.bank1.length < 2 ^ w ∧ pNds + x.nds.length < 2 ^ w ∧
        pB2 + x.bank2.length < 2 ^ w ∧ pDst + x.pref.length + x.mF < 2 ^ w ∧
        x.u < 2 ^ w ∧ x.v < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pB1 x.bank1 * Assn.list pNds x.nds * Assn.list pB2 x.bank2 *
      Assn.list pDst (x.pref ++ List.replicate x.mF 0)
  post := fun x args ret =>
    let side := lcHostSide x.bank1 x.u x.nds x.bank2 x.v
    ⨆ (pB1 : ℕ) (pNds : ℕ) (pB2 : ℕ) (pDst : ℕ),
      ⌜args = [pB1, x.bank1.length, x.u, pNds, x.nds.length, pB2, x.bank2.length, x.v, pDst,
          x.pref.length] ∧ ret = side.length⌝ *
      Assn.list pB1 x.bank1 * Assn.list pNds x.nds * Assn.list pB2 x.bank2 *
      Assn.list pDst ((x.pref ++ side) ++ List.replicate (x.mF - side.length) 0)

/-- Cost of `lcWriteHostSide`: `O(|bank1| + |nds| + |bank2| + 1)`. -/
def lcWriteHostSideCost (len1 lenNds len2 : ℕ) : ℕ :=
  400 * len1 + 140 * lenNds + 400 * len2 + 500

end

set_option maxHeartbeats 800000 in
public theorem lcWriteHostSide_meets {w : ℕ} {p : Program} {fn bankSegP copyRevOffP : ℕ}
    (hp : p.procs[fn]? = some (lcWriteHostSide bankSegP copyRevOffP))
    (hbs : Meets w p bankSegP ((lcWriteBankSegSpec w).withCost fun x _ =>
      lcWriteBankSegCost x.bank.length))
    (hcr : Meets w p copyRevOffP ((lcCopyRevOffSpec w).withCost fun x _ => lcCopyRevOffCost x.2.2.1)) :
    Meets w p fn ((lcWriteHostSideSpec w).withCost fun x _ =>
      lcWriteHostSideCost x.bank1.length x.nds.length x.bank2.length) := by
  sep_enter x with hnds hu1 he1 hs2 hv2 hroom hpB1 hpN hpB2 hpD huW hvW hw1
  rcases x with ⟨b1, u, nds, b2, v, pref, mF⟩
  dsimp only [lcWriteHostSideCost] at *
  have hst : nds[0]'(by wr_omega) = nds.getD 0 0 := (List.getD_eq_getElem nds 0 (by wr_omega)).symm
  have hen : nds[nds.length - 1]'(by wr_omega) = nds.getLastD 0 := (getLastD_eq_getElem_sub_one hnds).symm
  wr_set A := lcBankSeg b1 u (nds.getLastD 0) with hA
  wr_set B := nds.reverse.dropLast with hB
  wr_set C := lcBankSeg b2 (nds.getD 0 0) v with hC
  have hBrev : B = ((nds.drop 1).take (nds.length - 1)).reverse := by
    rw [hB, reverse_dropLast_eq_drop_one_reverse, List.take_of_length_le (by simp)]
  have hBL : B.length = nds.length - 1 := by rw [hB, reverse_dropLast_eq_drop_one_reverse]; simp
  have hAL : A.length ≤ b1.length := lcBankSeg_length_le _ _ _
  have hCL : C.length ≤ b2.length := lcBankSeg_length_le _ _ _
  sep_step
  sep_step
  have hnE : nEnd = nds.getLastD 0 := by
    have : nds[nds.length - 1]'(by wr_omega) = nds.getLastD 0 := hen
    rw [← this]; exact hnEnd
  have hnS : nds[0]'(by wr_omega) = nds.getD 0 0 := hst
  have hrm1 : pref.length + (lcBankSeg b1 u (nds.getLastD 0)).length ≤
      (pref ++ List.replicate mF 0).length := by rw [← hA]; simp; wr_omega
  sep_step from ⟨b1, u, nds.getLastD 0, pref ++ List.replicate mF 0, pref.length⟩
  rw [← hA] at hl1; subst hl1
  rw [glue_copy_after_of pref A rfl rfl]
  have hl2_fit : pref.length + A.length < 2 ^ w := by wr_omega
  have hrm2 : pref.length + A.length + (nds.length - 1) ≤
      ((pref ++ A) ++ List.replicate (mF - A.length) 0).length := by simp; wr_omega
  sep_step
  sep_step from (nds, 1, nds.length - 1, (pref ++ A) ++ List.replicate (mF - A.length) 0,
    pref.length + A.length)
  rw [← hBrev, glue_copy_after_of (pref ++ A) B (by simp) hBL.symm]
  rw [Nat.sub_sub]
  have hl3_fit : pref.length + A.length + (nds.length - 1) < 2 ^ w := by wr_omega
  have hrm3 : pref.length + A.length + B.length + (lcBankSeg b2 (nds.getD 0 0) v).length ≤
      (((pref ++ A) ++ B) ++ List.replicate (mF - (A.length + B.length)) 0).length := by
    rw [← hC]; simp; wr_omega
  sep_step from ⟨b2, nds.getD 0 0, v, ((pref ++ A) ++ B) ++ List.replicate (mF - (A.length + B.length)) 0,
    pref.length + A.length + B.length⟩
  rw [← hC] at hl3; subst hl3
  rw [glue_copy_after_of ((pref ++ A) ++ B) C (by simp; wr_omega) rfl, Nat.sub_sub]
  wr_set X := A ++ B ++ C with hX
  have hXL : X.length = A.length + B.length + C.length := by simp [X]; wr_omega
  have hbuf : ((pref ++ A) ++ B) ++ C = pref ++ X := by simp [X, List.append_assoc]
  rw [hbuf, ← hXL]
  sep_step; subst htot
  sep_step
  · sep_step; subst ht1
    sep_apply (show Assn.list pDst (pref ++ X ++ List.replicate (mF - X.length) 0) =
        Assn.list pDst (pref ++ (X.tail.take 0 ++ X.drop 0) ++ List.replicate (mF - X.length) 0) by
      simp)
    sep_for (fun j (x0 : ℕ) =>
      ⟨[pB1, b1.length, u, pNds, nds.length, pB2, b2.length, v, pDst, pref.length,
        nds[0]'(by wr_omega), nEnd, A.length, B.length, 0, C.length, X.length, X.length - 1, j, x0],
       j ≤ X.length - 1, 55 * (X.length - 1 - j) + 20,
       [Assn.list pB1 b1, Assn.list pNds nds, Assn.list pB2 b2,
        Assn.list pDst (pref ++ (X.tail.take j ++ X.drop j) ++ List.replicate (mF - X.length) 0)]⟩)
      with x0
    · have hj : j < X.length - 1 := by wr_omega
      have hcurL : (pref ++ (X.tail.take j ++ X.drop j) ++ List.replicate (mF - X.length) 0).length =
          pref.length + mF := by simp; wr_omega
      have hstStep := shift_tail_step pref X (mF - X.length) hj
      sep_step
      sep_step
    · have hteq : A.length + l2 + C.length = X.length := by wr_omega
      rw [hteq]
      have hlastL : (pref ++ (X.tail.take (X.length - 1) ++ X.drop (X.length - 1)) ++
          List.replicate (mF - X.length) 0).length = pref.length + mF := by simp; wr_omega
      sep_step
      rw [shift_tail_clear_last pref X (mF - X.length) (by wr_omega)]
      have hsub : mF - X.length + 1 = mF - X.tail.length := by simp; wr_omega
      have hret : X.length - 1 = (lcHostSide b1 u nds b2 v).length := by
        simp [lcHostSide, X, hA, hB, hC]
      rw [hsub]
      sep_run
    · dsimp only [lcWriteBankSegCost, lcCopyRevOffCost]; wr_omega
  · have hXnil : X = [] := List.eq_nil_of_length_eq_zero (by wr_omega)
    have hside : lcHostSide b1 u nds b2 v = [] := by
      unfold lcHostSide; rw [← hA, ← hB, ← hC, ← hX, hXnil]; rfl
    have hret0 : (0 : ℕ) = (lcHostSide b1 u nds b2 v).length := by rw [hside]; rfl
    sep_apply (show Assn.list pDst (pref ++ X ++ List.replicate (mF - X.length) 0) =
        Assn.list pDst ((pref ++ lcHostSide b1 u nds b2 v) ++
          List.replicate (mF - (lcHostSide b1 u nds b2 v).length) 0) by
      rw [hXnil, hside])
    dsimp only [lcWriteBankSegCost, lcCopyRevOffCost]
    sep_step

/-! ## 4. `lcFaceStepPow`: iterate `M.faceStep` -/

@[expose] public section

/-- Return `(M.faceStep^[k] ⟨f, hf⟩).1` by iterating `t1 (t0 cur)` `k` times. -/
wram_def lcFaceStepPow (pT0, pT1, f, k) {
  cur := f
  for i in 0 .. k {
    t := mem[pT0 + cur]
    cur := mem[pT1 + t]
  }
  return cur
}

/-- Specification of `lcFaceStepPow`. -/
def lcFaceStepPowSpec (w : ℕ) : Spec (Σ M : NodeMap, ℕ × Fin M.F × ℕ) where
  pre := fun ⟨M, cap, f, k⟩ args =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ),
      ⌜args = [pT0, pT1, f.1, k] ∧ M.F ≤ cap ∧
        pT0 + cap < 2 ^ w ∧ pT1 + cap < 2 ^ w ∧ k < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pT0 (tab cap M.t0N) * Assn.list pT1 (tab cap M.t1N)
  post := fun ⟨M, cap, f, k⟩ args ret =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ),
      ⌜args = [pT0, pT1, f.1, k] ∧ ret = (M.faceStep^[k] f).1⌝ *
      Assn.list pT0 (tab cap M.t0N) * Assn.list pT1 (tab cap M.t1N)

/-- Cost of `lcFaceStepPow`: `O(k + 1)`. -/
def lcFaceStepPowCost (k : ℕ) : ℕ := 45 * k + 20

end

private theorem faceStep_val_eq (M : NodeMap) (z : Fin M.F) :
    M.t1N (M.t0N z.1) = (M.faceStep z).1 := by
  have ht0 : M.t0N z.1 = (M.t0 z).1 := by simp [Map.t0N, z.2]
  have ht1 : M.t1N (M.t0 z).1 = (M.t1 (M.t0 z)).1 := by simp [Map.t1N, (M.t0 z).2]
  rw [ht0, ht1]; rfl

public theorem lcFaceStepPow_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lcFaceStepPow) :
    Meets w p fn ((lcFaceStepPowSpec w).withCost fun x _ => lcFaceStepPowCost x.2.2.2) := by
  sep_enter ⟨M, cap, f, k⟩ with hcap hp0 hp1 hkW hw1
  dsimp only [lcFaceStepPowCost]
  sep_step
  sep_for (fun i (t0 : ℕ) =>
    ⟨[pT0, pT1, f.1, k, (M.faceStep^[i] f).1, i, t0], i ≤ k, 35 * (k - i) + 4,
     [Assn.list pT0 (tab cap M.t0N), Assn.list pT1 (tab cap M.t1N)]⟩) with t0
  · have hi : i < k := by wr_omega
    have hcurF : (M.faceStep^[i] f).1 < M.F := (M.faceStep^[i] f).2
    have hget0 : (tab cap M.t0N)[(M.faceStep^[i] f).1]'(by simp; wr_omega) =
        M.t0N (M.faceStep^[i] f).1 := by simp
    have ht0lt : M.t0N (M.faceStep^[i] f).1 < M.F := by
      simp [Map.t0N, hcurF]
    have hget1 : (tab cap M.t1N)[M.t0N (M.faceStep^[i] f).1]'(by simp; wr_omega) =
        M.t1N (M.t0N (M.faceStep^[i] f).1) := by simp
    sep_step; rw [hget0] at ht; subst ht
    sep_step
    rw [hget1, faceStep_val_eq M (M.faceStep^[i] f), ← Function.iterate_succ_apply' M.faceStep i f]
  · sep_run

/-! ## 5. `lcFindFaceRotProc`: compute `lcFindFaceRot` -/

private def findRotPref (M : NodeMap) (f : Fin M.F) (target k : ℕ) : Bool × ℕ :=
  match (List.range k).find? (fun r => M.lab (M.faceStep^[r] f) == some target) with
  | none => (false, 0)
  | some r => (true, r)

private theorem findRotPref_succ (M : NodeMap) (f : Fin M.F) (target k : ℕ) :
    findRotPref M f target (k + 1) =
      if (findRotPref M f target k).1 then findRotPref M f target k
      else if M.lab (M.faceStep^[k] f) = some target then (true, k) else (false, 0) := by
  unfold findRotPref
  rw [List.range_succ, List.find?_append]
  cases h : (List.range k).find? (fun r => M.lab (M.faceStep^[r] f) == some target) with
  | some r => simp
  | none =>
    simp only [Option.none_or, List.find?_cons, List.find?_nil, Bool.false_eq_true, ↓reduceIte]
    by_cases hlab : M.lab (M.faceStep^[k] f) = some target
    · simp [hlab]
    · have hb : (M.lab (M.faceStep^[k] f) == some target) = false := beq_false_of_ne hlab
      simp [hb, hlab]

private theorem findRotPref_snd_eq (M : NodeMap) (f : Fin M.F) (target len : ℕ) :
    (findRotPref M f target len).2 = lcFindFaceRot M f len target := by
  unfold findRotPref lcFindFaceRot
  cases (List.range len).find? (fun r => M.lab (M.faceStep^[r] f) == some target) <;> rfl

@[expose] public section

/-- Scan `len` steps of `M.faceStep` from `f` and return `lcFindFaceRot M f len target`. -/
wram_def lcFindFaceRotProc (pT0, pT1, pLb, f, len, target) {
  cur := f
  found := 0
  ans := 0
  want := target + 1
  for r in 0 .. len {
    if found == 0 {
      lb := mem[pLb + cur]
      if lb == want {
        found := 1
        ans := r
      }
    }
    t := mem[pT0 + cur]
    cur := mem[pT1 + t]
  }
  return ans
}

/-- Specification of `lcFindFaceRotProc`. -/
def lcFindFaceRotProcSpec (w : ℕ) : Spec (Σ M : NodeMap, ℕ × Fin M.F × ℕ × ℕ) where
  pre := fun ⟨M, cap, f, len, target⟩ args =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pLb : ℕ),
      ⌜args = [pT0, pT1, pLb, f.1, len, target] ∧ M.F ≤ cap ∧
        pT0 + cap < 2 ^ w ∧ pT1 + cap < 2 ^ w ∧ pLb + cap < 2 ^ w ∧
        len < 2 ^ w ∧ target + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pT0 (tab cap M.t0N) * Assn.list pT1 (tab cap M.t1N) *
      Assn.list pLb (tab cap M.labN)
  post := fun ⟨M, cap, f, len, target⟩ args ret =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pLb : ℕ),
      ⌜args = [pT0, pT1, pLb, f.1, len, target] ∧ ret = lcFindFaceRot M f len target⌝ *
      Assn.list pT0 (tab cap M.t0N) * Assn.list pT1 (tab cap M.t1N) *
      Assn.list pLb (tab cap M.labN)

/-- Cost of `lcFindFaceRotProc`: `O(len + 1)`. -/
def lcFindFaceRotProcCost (len : ℕ) : ℕ := 90 * len + 30

end

set_option maxHeartbeats 600000 in
public theorem lcFindFaceRotProc_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lcFindFaceRotProc) :
    Meets w p fn ((lcFindFaceRotProcSpec w).withCost fun x _ => lcFindFaceRotProcCost x.2.2.2.1) := by
  sep_enter ⟨M, cap, f, len, target⟩ with hcap hp0 hp1 hpL hlenW htW hw1
  dsimp only [lcFindFaceRotProcCost]
  sep_step
  sep_step
  sep_step
  sep_step
  sep_for (fun r (st : ℕ × ℕ) =>
    let fr := findRotPref M f target r
    ⟨[pT0, pT1, pLb, f.1, len, target, (M.faceStep^[r] f).1, fr.1.toNat, fr.2, target + 1,
      r, st.1, st.2],
     r ≤ len, 75 * (len - r) + 4,
     [Assn.list pT0 (tab cap M.t0N), Assn.list pT1 (tab cap M.t1N),
      Assn.list pLb (tab cap M.labN)]⟩) with ⟨lb0, t0⟩
  · have hr : r < len := by wr_omega
    have hcurF : (M.faceStep^[r] f).1 < M.F := (M.faceStep^[r] f).2
    have hgetL : (tab cap M.labN)[(M.faceStep^[r] f).1]'(by simp; wr_omega) =
        M.labN (M.faceStep^[r] f).1 := by simp
    have hget0 : (tab cap M.t0N)[(M.faceStep^[r] f).1]'(by simp; wr_omega) =
        M.t0N (M.faceStep^[r] f).1 := by simp
    have ht0lt : M.t0N (M.faceStep^[r] f).1 < M.F := by simp [Map.t0N, hcurF]
    have hget1 : (tab cap M.t1N)[M.t0N (M.faceStep^[r] f).1]'(by simp; wr_omega) =
        M.t1N (M.t0N (M.faceStep^[r] f).1) := by simp
    have hstepF : M.t1N (M.t0N (M.faceStep^[r] f).1) = (M.faceStep^[r + 1] f).1 := by
      rw [faceStep_val_eq, ← Function.iterate_succ_apply' M.faceStep r f]
    sep_step
    · have hfFalse : (findRotPref M f target r).1 = false := by
        cases h : (findRotPref M f target r).1 <;> simp_all
      sep_step
      sep_step; rw [hgetL] at hlb; subst hlb
      sep_step
      · have hlab : M.lab (M.faceStep^[r] f) = some target :=
          (labN_eq_succ_iff M _ target).mp hcond_1
        have hfrS : findRotPref M f target (r + 1) = (true, r) := by
          rw [findRotPref_succ, hfFalse]; simp [hlab]
        sep_step; sep_step; sep_step
        sep_step; rw [hget0] at ht; subst ht
        sep_step
      · have hlab : M.lab (M.faceStep^[r] f) ≠ some target :=
          fun h => hcond_1 ((labN_eq_succ_iff M _ target).mpr h)
        have hfrS : findRotPref M f target (r + 1) = (false, 0) := by
          rw [findRotPref_succ, hfFalse]; simp [hlab]
        have hfr0 : (findRotPref M f target r).2 = 0 := by
          unfold findRotPref at hfFalse ⊢
          cases h : (List.range r).find? (fun r => M.lab (M.faceStep^[r] f) == some target) <;>
            simp_all
        sep_step
        sep_step; rw [hget0] at ht; subst ht
        sep_step
    · have hfTrue : (findRotPref M f target r).1 = true := by
        cases h : (findRotPref M f target r).1 <;> simp_all
      have hfrS : findRotPref M f target (r + 1) = findRotPref M f target r := by
        rw [findRotPref_succ, hfTrue]; simp
      sep_step
      sep_step; rw [hget0] at ht; subst ht
      sep_step
  · rw [findRotPref_snd_eq]
    sep_run

/-! ## 6. `lcAlignFlagProc`: compute `lcAlignFlag` -/

@[expose] public section

/-- Return `lcAlignFlag M z a b` in `O(M.F + 1)` time. -/
wram_def lcAlignFlagProc (findRotP facePowP : ℕ) (pT0, pT1, pLb, F, z, a, b) {
  r := findRotP(pT0, pT1, pLb, z, F, a)
  y := facePowP(pT0, pT1, z, r)
  t := mem[pT0 + y]
  ny := mem[pT1 + t]
  lb := mem[pLb + ny]
  if lb == b + 1 {
    return y
  } else {
    ty := mem[pT1 + y]
    return ty
  }
}

/-- Specification of `lcAlignFlagProc`. -/
def lcAlignFlagProcSpec (w : ℕ) : Spec (Σ M : NodeMap, ℕ × Fin M.F × ℕ × ℕ) where
  pre := fun ⟨M, cap, z, a, b⟩ args =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pLb : ℕ),
      ⌜args = [pT0, pT1, pLb, M.F, z.1, a, b] ∧ M.F ≤ cap ∧
        pT0 + cap < 2 ^ w ∧ pT1 + cap < 2 ^ w ∧ pLb + cap < 2 ^ w ∧
        a + 1 < 2 ^ w ∧ b + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pT0 (tab cap M.t0N) * Assn.list pT1 (tab cap M.t1N) *
      Assn.list pLb (tab cap M.labN)
  post := fun ⟨M, cap, z, a, b⟩ args ret =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pLb : ℕ),
      ⌜args = [pT0, pT1, pLb, M.F, z.1, a, b] ∧ ret = lcAlignFlag M z a b⌝ *
      Assn.list pT0 (tab cap M.t0N) * Assn.list pT1 (tab cap M.t1N) *
      Assn.list pLb (tab cap M.labN)

/-- Cost of `lcAlignFlagProc`: `O(M.F + 1)`. -/
def lcAlignFlagProcCost (F : ℕ) : ℕ := 150 * F + 90

end

set_option maxHeartbeats 600000 in
public theorem lcAlignFlagProc_meets {w : ℕ} {p : Program} {fn findRotP facePowP : ℕ}
    (hp : p.procs[fn]? = some (lcAlignFlagProc findRotP facePowP))
    (hfr : Meets w p findRotP ((lcFindFaceRotProcSpec w).withCost fun x _ =>
      lcFindFaceRotProcCost x.2.2.2.1))
    (hfp : Meets w p facePowP ((lcFaceStepPowSpec w).withCost fun x _ =>
      lcFaceStepPowCost x.2.2.2)) :
    Meets w p fn ((lcAlignFlagProcSpec w).withCost fun x _ => lcAlignFlagProcCost x.1.F) := by
  sep_enter ⟨M, cap, z, a, b⟩ with hcap hp0 hp1 hpL haW hbW hw1
  dsimp only [lcAlignFlagProcCost]
  have hrotLe : lcFindFaceRot M z M.F a ≤ M.F := lcFindFaceRot_le M z M.F a
  sep_step from ⟨M, cap, z, M.F, a⟩
  sep_step from ⟨M, cap, z, lcFindFaceRot M z M.F a⟩
  subst hy
  wr_set yF : Fin M.F := M.faceStep^[lcFindFaceRot M z M.F a] z with hyF
  have hget0 : (tab cap M.t0N)[yF.1]'(by simp; have := yF.2; wr_omega) = M.t0N yF.1 := by simp
  have ht0lt : M.t0N yF.1 < M.F := by simp [Map.t0N, yF.2]
  have hget1 : (tab cap M.t1N)[M.t0N yF.1]'(by simp; wr_omega) = (M.faceStep yF).1 := by
    simp [faceStep_val_eq]
  have hgetL : (tab cap M.labN)[(M.faceStep yF).1]'(by simp; have := (M.faceStep yF).2; wr_omega) =
      M.labN (M.faceStep yF).1 := by simp
  have hgetT1 : (tab cap M.t1N)[yF.1]'(by simp; have := yF.2; wr_omega) = (M.t1 yF).1 := by
    simp [Map.t1N, yF.2]
  sep_step; rw [hget0] at ht; subst ht
  sep_step; rw [hget1] at hny; subst hny
  sep_step; rw [hgetL] at hlb; subst hlb
  sep_step
  · have hlab : M.lab (M.faceStep yF) = some b := (labN_eq_succ_iff M _ b).mp hcond
    have hret : yF.1 = lcAlignFlag M z a b := by simp [lcAlignFlag, ← hyF, hlab]
    sep_run
    dsimp only [lcFindFaceRotProcCost, lcFaceStepPowCost]; wr_omega
  · have hlab : M.lab (M.faceStep yF) ≠ some b :=
      fun h => hcond ((labN_eq_succ_iff M _ b).mpr h)
    have hret : (M.t1 yF).1 = lcAlignFlag M z a b := by simp [lcAlignFlag, ← hyF, hlab]
    sep_step; rw [hgetT1] at hty; subst hty
    sep_run
    dsimp only [lcFindFaceRotProcCost, lcFaceStepPowCost]; wr_omega

end MinorDecomp
