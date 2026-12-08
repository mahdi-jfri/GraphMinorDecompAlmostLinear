/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereLevelPrepA
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Item 1e-i: Single Path Copier (`lhRunSphChordCopyRail1`)

3-call helper calling `lcTxPathOff` and `lcCopyRevSlice` (twice) to copy path `k` out of an
encoded transaction `(Transaction.mk paths).encode` into `pBuf`, forward when `rev = 0` and
reversed (`Path.reverse`) otherwise, returning `P.verts.length` with zero dropped cells.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Input index for `lhRunSphChordCopyRail1`. -/
structure LhRunSphChordCopyRail1Input where
  paths : List Path
  k : ℕ
  rev : ℕ
  cap : ℕ

/-- The extracted path (reversed iff `x.rev ≠ 0`). -/
def lhRunSphChordCopyRail1Out (x : LhRunSphChordCopyRail1Input) : Path :=
  let P := x.paths.getD x.k ⟨[], []⟩
  if x.rev = 0 then P else P.reverse

/-- Linear cost bound for `lhRunSphChordCopyRail1`. -/
def lhRunSphChordCopyRail1Cost (k lenV : ℕ) : ℕ :=
  lcTxPathOffCost k + 120 * lenV + 200

/-- Copy path `k` of `(Transaction.mk paths).encode` at `pEnc` into `pBuf` (reversed iff `rev ≠ 0`),
returning `verts.length`. -/
wram_def lhRunSphChordCopyRail1 (txOffP copyRevP : ℕ) (pEnc, k, rev, pBuf) {
  pos := txOffP(pEnc, k)
  lv := mem[pEnc + pos]
  le := mem[pEnc + pos + 1 + lv]
  d0 := copyRevP(pEnc, pos + 1, lv, pBuf, 0, rev)
  d1 := copyRevP(pEnc, pos + 2 + lv, le, pBuf + lv, 0, rev)
  return lv
}

/-- Specification of `lhRunSphChordCopyRail1`. -/
def lhRunSphChordCopyRail1Spec (w : ℕ) : Spec LhRunSphChordCopyRail1Input where
  pre := fun x args =>
    ⨆ (pEnc : ℕ) (pBuf : ℕ),
      let enc := (Transaction.mk x.paths).encode
      let P := x.paths.getD x.k ⟨[], []⟩
      ⌜args = [pEnc, x.k, x.rev, pBuf] ∧
        x.k < x.paths.length ∧
        P.edges.length ≤ P.verts.length ∧
        P.verts.length + P.edges.length ≤ x.cap ∧
        x.rev < 2 ^ w ∧
        pEnc + enc.length < 2 ^ w ∧
        pBuf + x.cap < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pEnc enc *
      Assn.free pBuf x.cap
  post := fun x args ret =>
    ⨆ (pEnc : ℕ) (pBuf : ℕ),
      let enc := (Transaction.mk x.paths).encode
      let Q := lhRunSphChordCopyRail1Out x
      let used := Q.verts.length + Q.edges.length
      ⌜args = [pEnc, x.k, x.rev, pBuf] ∧ ret = Q.verts.length⌝ *
      Assn.list pEnc enc *
      Assn.list pBuf Q.verts *
      Assn.list (pBuf + Q.verts.length) Q.edges *
      Assn.free (pBuf + used) (x.cap - used)

end

private lemma txEncode_split_cr1 (paths : List Path) {k : ℕ} (hk : k < paths.length) :
    let enc := (Transaction.mk paths).encode
    let pos := lhRunTxOff paths k
    let P := paths.getD k ⟨[], []⟩
    pos + (2 + P.verts.length + P.edges.length) ≤ enc.length ∧
    enc.getD pos 0 = P.verts.length ∧
    enc.getD (pos + 1 + P.verts.length) 0 = P.edges.length ∧
    (enc.drop (pos + 1)).take P.verts.length = P.verts ∧
    (enc.drop (pos + 2 + P.verts.length)).take P.edges.length = P.edges := by
  dsimp only
  wr_set P := paths[k]'hk
  have hPeq : paths.getD k ⟨[], []⟩ = P := List.getD_eq_getElem paths ⟨[], []⟩ hk
  rw [hPeq]
  have hsplit : paths = paths.take k ++ P :: paths.drop (k + 1) := by
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  have hflat : paths.flatMap Path.encode =
      (paths.take k).flatMap Path.encode ++ P.encode ++ (paths.drop (k + 1)).flatMap Path.encode := by
    conv_lhs => rw [hsplit]
    simp [List.flatMap_append, List.flatMap_cons, List.append_assoc]
  wr_set pref := paths.length :: (paths.take k).flatMap Path.encode
  have hprefL : pref.length = lhRunTxOff paths k := by
    simp [pref, lhRunTxOff]; wr_omega
  have henc : (Transaction.mk paths).encode =
      pref ++ P.encode ++ (paths.drop (k + 1)).flatMap Path.encode := by
    simp [Transaction.encode, hflat, pref, List.cons_append]
  have hPenc : P.encode = (P.verts.length :: P.verts) ++ (P.edges.length :: P.edges) := by
    simp [Path.encode, encList]
  have hPencL : P.encode.length = 2 + P.verts.length + P.edges.length := by
    rw [hPenc]; simp; wr_omega
  have hlenLe : lhRunTxOff paths k + (2 + P.verts.length + P.edges.length) ≤
      (Transaction.mk paths).encode.length := by
    rw [henc, List.length_append, List.length_append, hprefL, hPencL]; wr_omega
  have hdropPref : ∀ d, ((Transaction.mk paths).encode).drop (lhRunTxOff paths k + d) =
      (P.encode ++ (paths.drop (k + 1)).flatMap Path.encode).drop d := by
    intro d
    rw [henc, List.append_assoc, List.drop_append,
      List.drop_of_length_le (by wr_omega : pref.length ≤ lhRunTxOff paths k + d),
      List.nil_append, hprefL, Nat.add_sub_cancel_left]
  refine ⟨hlenLe, ?_, ?_, ?_, ?_⟩
  · rw [henc, List.append_assoc, List.getD_append_right _ _ _ _ (by wr_omega), hprefL, Nat.sub_self,
      List.getD_append _ _ _ _ (by rw [hPencL]; wr_omega), hPenc]
    rfl
  · rw [henc, List.append_assoc, List.getD_append_right _ _ _ _ (by wr_omega), hprefL,
      show lhRunTxOff paths k + 1 + P.verts.length - lhRunTxOff paths k = 1 + P.verts.length by wr_omega,
      List.getD_append _ _ _ _ (by rw [hPencL]; wr_omega), hPenc,
      List.getD_append_right _ _ _ _ (by simp)]
    simp [show 1 + P.verts.length - (P.verts.length + 1) = 0 by wr_omega]
  · rw [hdropPref 1, hPenc, List.append_assoc, List.cons_append, List.drop_succ_cons,
      List.drop_zero, List.take_append_of_le_length le_rfl, List.take_length]
  · rw [show lhRunTxOff paths k + 2 + P.verts.length =
        lhRunTxOff paths k + (1 + P.verts.length + 1) by wr_omega,
      hdropPref (1 + P.verts.length + 1), hPenc, List.append_assoc, List.drop_append,
      List.drop_of_length_le (by simp), List.nil_append,
      show 1 + P.verts.length + 1 - (P.verts.length :: P.verts).length = 1 by simp,
      List.cons_append, List.drop_succ_cons, List.drop_zero,
      List.take_append_of_le_length le_rfl, List.take_length]

public section

set_option maxHeartbeats 800000 in
/-- Correctness and linear cost of `lhRunSphChordCopyRail1`. -/
theorem lhRunSphChordCopyRail1_meets {w : ℕ} {p : Program} {fn txOffP copyRevP : ℕ}
    (hfn : p.procs[fn]? = some (lhRunSphChordCopyRail1 txOffP copyRevP))
    (hOff : Meets w p txOffP ((lcTxPathOffSpec w).withCost fun x _ => lcTxPathOffCost x.2))
    (hCopy : Meets w p copyRevP ((lcCopyRevSliceSpec w).withCost fun x _ => lcCopyRevSliceCost x.len)) :
    Meets w p fn ((lhRunSphChordCopyRail1Spec w).withCost fun x _ =>
      lhRunSphChordCopyRail1Cost x.k (x.paths.getD x.k ⟨[], []⟩).verts.length) := by
  sep_enter x with hk hEL hcap hrev hpEnc hpBuf hw2
  rcases x with ⟨paths, k, rev, cap⟩
  dsimp only [lhRunSphChordCopyRail1Cost] at *
  wr_set P := paths.getD k ⟨[], []⟩
  wr_set enc := (Transaction.mk paths).encode
  wr_set pos0 := lhRunTxOff paths k
  have hTx := txEncode_split_cr1 paths hk
  dsimp only at hTx
  have hPosLt : pos0 < enc.length := by dsimp only [enc, pos0, P] at *; wr_omega
  have hLeLt : pos0 + 1 + P.verts.length < enc.length := by dsimp only [enc, pos0, P] at *; wr_omega
  have hEncPos : enc[pos0]'hPosLt = P.verts.length := by
    rw [← List.getD_eq_getElem enc 0 hPosLt]; exact hTx.2.1
  have hEncLe : enc[pos0 + 1 + P.verts.length]'hLeLt = P.edges.length := by
    rw [← List.getD_eq_getElem enc 0 hLeLt]; exact hTx.2.2.1
  have hEncLe' : enc[pos0 + P.verts.length + 1]'(by wr_omega) = P.edges.length := by
    convert hEncLe using 2; wr_omega
  have hFreeSp : Assn.free pBuf cap =
      Assn.list pBuf (List.replicate P.verts.length 0) *
      Assn.list (pBuf + P.verts.length) (List.replicate P.edges.length 0) *
      Assn.free (pBuf + (P.verts.length + P.edges.length)) (cap - (P.verts.length + P.edges.length)) := by
    conv_lhs =>
      rw [show cap = P.verts.length + (P.edges.length + (cap - (P.verts.length + P.edges.length))) by wr_omega]
    rw [lhRunSph_free_peel pBuf P.verts.length,
      lhRunSph_free_peel (pBuf + P.verts.length) P.edges.length, ← mul_assoc, Nat.add_assoc]
    rfl
  sep_apply hFreeSp
  -- Call 1: lcTxPathOff
  sep_step from (paths, k)
  have hposEq : pos = pos0 := hpos
  rw [hposEq]
  -- Load lv, le
  sep_step
  have hlv' : lv = P.verts.length := hlv.trans hEncPos
  rw [hlv']
  have hLeLt' : pos0 + P.verts.length + 1 < (Transaction.mk paths).encode.length := by
    change pos0 + P.verts.length + 1 < enc.length; wr_omega
  sep_step
  have hle' : le = P.edges.length := hle.trans hEncLe'
  rw [hle']
  have hLenBound : pos0 + 2 + P.verts.length + P.edges.length ≤ enc.length := by
    have := hTx.1; dsimp only [enc, pos0, P] at *; wr_omega
  have hSliceV : (enc.drop (pos0 + 1)).take P.verts.length = P.verts := hTx.2.2.2.1
  have hSliceE : (enc.drop (pos0 + 2 + P.verts.length)).take P.edges.length = P.edges := hTx.2.2.2.2
  -- Call 2: copy verts
  sep_step from (⟨enc, pos0 + 1, P.verts.length, List.replicate P.verts.length 0, 0, rev⟩ :
    CopyRevSliceInput)
  simp only [hSliceV, List.take_zero, List.nil_append, Nat.zero_add,
    List.drop_replicate, Nat.sub_self, List.replicate_zero, List.append_nil]
  -- Call 3: copy edges
  sep_step from (⟨enc, pos0 + 2 + P.verts.length, P.edges.length,
    List.replicate P.edges.length 0, 0, rev⟩ : CopyRevSliceInput)
  simp only [hSliceE, List.take_zero, List.nil_append, Nat.zero_add,
    List.drop_replicate, Nat.sub_self, List.replicate_zero, List.append_nil]
  -- Unify `if rev = 0 then P.verts else P.verts.reverse` with `Q.verts`
  wr_set Q := lhRunSphChordCopyRail1Out ⟨paths, k, rev, cap⟩
  have hQV : (if rev = 0 then P.verts else P.verts.reverse) = Q.verts := by
    dsimp only [Q, lhRunSphChordCopyRail1Out, P]; split_ifs <;> rfl
  have hQE : (if rev = 0 then P.edges else P.edges.reverse) = Q.edges := by
    dsimp only [Q, lhRunSphChordCopyRail1Out, P]; split_ifs <;> rfl
  have hQVL : Q.verts.length = P.verts.length := by rw [← hQV]; split_ifs <;> simp
  have hQEL : Q.edges.length = P.edges.length := by rw [← hQE]; split_ifs <;> simp
  rw [hQV, hQE, ← hQVL, ← hQEL]
  sep_step
  dsimp only [lcCopyRevSliceCost] at *; wr_omega

end

end MinorDecomp
