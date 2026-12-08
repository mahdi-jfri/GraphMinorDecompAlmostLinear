/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoCropProcs
public import MinorDecomp.Nest.BandAlgoGlueStrip
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereArcs
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Part 4g-i: Read-Only Copy Primitives (`lhRunCopyEncPart` & `lhRunCopyTxPath`)

Two tiny 2-call helpers that copy one part out of an `encParts` array or one path `(verts, edges)`
out of a `Transaction.encode` array into fresh free buffers without splitting or mutating the
read-only source array:
- `lhRunCopyEncPart`: calls `cropReadPartMeta` + `lcCopyRevSlice` (`rev = 0`).
- `lhRunCopyTxPath`: reads the precomputed `lhRunTxOffs` offset and calls `lcCopyRevSlice` twice.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ## 1. `lhRunCopyEncPart` -/

/-- Input index for `lhRunCopyEncPart`. -/
structure LhRunCopyEncPartInput where
  ls : List (List ℕ)
  idx : ℕ
  cap : ℕ

/-- Linear cost bound for `lhRunCopyEncPart`. -/
def lhRunCopyEncPartCost (len : ℕ) : ℕ :=
  65 * len + 180

/-- Copy part `idx` of `encParts ls` at `pEnc` into `pDst`, using 2-word scratch `pTmp2`,
returning `(ls.getD idx []).length`. -/
wram_def lhRunCopyEncPart (readMetaP copyRevP : ℕ) (pEnc, idx, pDst, pTmp2) {
  len := readMetaP(pEnc, idx, pTmp2)
  st := mem[pTmp2 + 0]
  d := copyRevP(pEnc, st, len, pDst, 0, 0)
  return len
}

/-- Specification of `lhRunCopyEncPart`. -/
def lhRunCopyEncPartSpec (w : ℕ) : Spec LhRunCopyEncPartInput where
  pre := fun x args =>
    ⨆ (pEnc : ℕ) (pDst : ℕ) (pTmp2 : ℕ),
      let part := x.ls.getD x.idx []
      ⌜args = [pEnc, x.idx, pDst, pTmp2] ∧
        x.idx < x.ls.length ∧ part.length ≤ x.cap ∧
        pEnc + (encParts x.ls).length < 2 ^ w ∧
        pDst + x.cap < 2 ^ w ∧ pTmp2 + 2 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pEnc (encParts x.ls) *
      Assn.free pDst x.cap *
      Assn.free pTmp2 2
  post := fun x args ret =>
    ⨆ (pEnc : ℕ) (pDst : ℕ) (pTmp2 : ℕ),
      let part := x.ls.getD x.idx []
      ⌜args = [pEnc, x.idx, pDst, pTmp2] ∧ ret = part.length⌝ *
      Assn.list pEnc (encParts x.ls) *
      Assn.list pDst part * Assn.free (pDst + part.length) (x.cap - part.length) *
      Assn.block pTmp2 2

/-! ## 2. `lhRunCopyTxPath` -/

/-- Input index for `lhRunCopyTxPath`. -/
structure LhRunCopyTxPathInput where
  paths : List Path
  k : ℕ
  cap : ℕ

/-- Linear cost bound for `lhRunCopyTxPath`. -/
def lhRunCopyTxPathCost (lenE : ℕ) : ℕ :=
  130 * lenE + 260

/-- Copy path `k` of `(Transaction.mk paths).encode` at `pEnc` (with offset table `pOffs`) tightly
into `pDst` (`verts` at `pDst`, `edges` at `pDst + lv`), returning `le` (`edges.length`). -/
wram_def lhRunCopyTxPath (copyRevP : ℕ) (pEnc, pOffs, k, pDst) {
  pos := mem[pOffs + k]
  lv := mem[pEnc + pos]
  le := mem[pEnc + pos + 1 + lv]
  d0 := copyRevP(pEnc, pos + 1, lv, pDst, 0, 0)
  d1 := copyRevP(pEnc, pos + 2 + lv, le, pDst + lv, 0, 0)
  return le
}

/-- Specification of `lhRunCopyTxPath`. -/
def lhRunCopyTxPathSpec (w : ℕ) : Spec LhRunCopyTxPathInput where
  pre := fun x args =>
    ⨆ (pEnc : ℕ) (pOffs : ℕ) (pDst : ℕ),
      let enc := (Transaction.mk x.paths).encode
      let P := x.paths.getD x.k ⟨[], []⟩
      ⌜args = [pEnc, pOffs, x.k, pDst] ∧
        x.k < x.paths.length ∧
        P.edges.length + 1 = P.verts.length ∧
        P.verts.length + P.edges.length ≤ x.cap ∧
        pEnc + enc.length < 2 ^ w ∧
        pOffs + x.paths.length < 2 ^ w ∧
        pDst + x.cap < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pEnc enc *
      Assn.list pOffs (lhRunTxOffsList x.paths) *
      Assn.free pDst x.cap
  post := fun x args ret =>
    ⨆ (pEnc : ℕ) (pOffs : ℕ) (pDst : ℕ),
      let enc := (Transaction.mk x.paths).encode
      let P := x.paths.getD x.k ⟨[], []⟩
      let used := P.verts.length + P.edges.length
      ⌜args = [pEnc, pOffs, x.k, pDst] ∧ ret = P.edges.length⌝ *
      Assn.list pEnc enc *
      Assn.list pOffs (lhRunTxOffsList x.paths) *
      Assn.list pDst P.verts *
      Assn.list (pDst + P.verts.length) P.edges *
      Assn.free (pDst + used) (x.cap - used)

end

/-! ## 3. Helper Lemmas and Proofs -/

private lemma lhRun_txEncode_split (paths : List Path) {k : ℕ} (hk : k < paths.length) :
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

set_option maxHeartbeats 600000 in
/-- Verification of `lhRunCopyEncPart`. -/
public theorem lhRunCopyEncPart_meets {w : ℕ} {p : Program} {fn readMetaP copyRevP : ℕ}
    (hfn : p.procs[fn]? = some (lhRunCopyEncPart readMetaP copyRevP))
    (hMeta : Meets w p readMetaP ((cropReadPartMetaSpec w).withCost fun _ _ => cropReadPartMetaCost))
    (hCopy : Meets w p copyRevP ((lcCopyRevSliceSpec w).withCost fun x _ => lcCopyRevSliceCost x.len)) :
    Meets w p fn ((lhRunCopyEncPartSpec w).withCost fun x _ =>
      lhRunCopyEncPartCost (x.ls.getD x.idx []).length) := by
  sep_enter x with hidx hcap hpEnc hpDst hpTmp hw1
  rcases x with ⟨ls, idx, cap⟩
  dsimp only [lhRunCopyEncPartCost] at *
  wr_set part := ls.getD idx []
  have hLe : partStart ls idx + part.length ≤ (encParts ls).length := partStart_add_le ls hidx
  have hDT : ((encParts ls).drop (partStart ls idx)).take part.length = part := encParts_drop_take ls hidx
  sep_step from (ls, idx)
  sep_step
  dsimp only [List.getElem_cons_zero] at hst
  subst hlen; subst hst
  sep_apply (show Assn.free pDst cap = Assn.list pDst (List.replicate cap 0) by rfl)
  sep_step from (⟨encParts ls, partStart ls idx, part.length, List.replicate cap 0, 0, 0⟩ :
    CopyRevSliceInput)
  simp only [↓reduceIte, hDT, List.take_zero, List.nil_append, Nat.zero_add, List.drop_replicate]
  sep_apply (show Assn.list pDst (part ++ List.replicate (cap - part.length) 0) =
      Assn.list pDst part * Assn.free (pDst + part.length) (cap - part.length) by
    rw [Assn.list_append]; rfl)
  sep_apply (Assn.list_le_block rfl :
    Assn.list pTmp2 [partStart ls idx, part.length] ≤ Assn.block pTmp2 2)
  sep_step
  dsimp only [cropReadPartMetaCost, lcCopyRevSliceCost] at *; wr_omega

set_option maxHeartbeats 600000 in
/-- Verification of `lhRunCopyTxPath`. -/
public theorem lhRunCopyTxPath_meets {w : ℕ} {p : Program} {fn copyRevP : ℕ}
    (hfn : p.procs[fn]? = some (lhRunCopyTxPath copyRevP))
    (hCopy : Meets w p copyRevP ((lcCopyRevSliceSpec w).withCost fun x _ => lcCopyRevSliceCost x.len)) :
    Meets w p fn ((lhRunCopyTxPathSpec w).withCost fun x _ =>
      lhRunCopyTxPathCost (x.paths.getD x.k ⟨[], []⟩).edges.length) := by
  sep_enter x with hk hEL hcap hpEnc hpOffs hpDst hw1
  rcases x with ⟨paths, k, cap⟩
  dsimp only [lhRunCopyTxPathCost] at *
  wr_set P := paths.getD k ⟨[], []⟩
  wr_set enc := (Transaction.mk paths).encode
  wr_set pos0 := lhRunTxOff paths k
  have hTx := lhRun_txEncode_split paths hk
  dsimp only at hTx
  have hOffLen : (lhRunTxOffsList paths).length = paths.length := by simp [lhRunTxOffsList]
  have hOffK : (lhRunTxOffsList paths)[k]'(by wr_omega) = pos0 := by
    simp [lhRunTxOffsList, pos0]
  have hPosLt : pos0 < enc.length := by dsimp only [enc, pos0, P] at *; wr_omega
  have hLeLt : pos0 + 1 + P.verts.length < enc.length := by dsimp only [enc, pos0, P] at *; wr_omega
  have hEncPos : enc[pos0]'hPosLt = P.verts.length := by
    rw [← List.getD_eq_getElem enc 0 hPosLt]; exact hTx.2.1
  have hEncLe : enc[pos0 + 1 + P.verts.length]'hLeLt = P.edges.length := by
    rw [← List.getD_eq_getElem enc 0 hLeLt]; exact hTx.2.2.1
  have hFreeSp : Assn.free pDst cap =
      Assn.list pDst (List.replicate P.verts.length 0) *
      Assn.list (pDst + P.verts.length) (List.replicate P.edges.length 0) *
      Assn.free (pDst + (P.verts.length + P.edges.length)) (cap - (P.verts.length + P.edges.length)) := by
    conv_lhs =>
      rw [show cap = P.verts.length + (P.edges.length + (cap - (P.verts.length + P.edges.length))) by wr_omega]
    rw [lhRunSph_free_peel pDst P.verts.length,
      lhRunSph_free_peel (pDst + P.verts.length) P.edges.length, ← mul_assoc, Nat.add_assoc]
    rfl
  sep_apply hFreeSp
  have hEncLe' : enc[pos0 + P.verts.length + 1]'(by wr_omega) = P.edges.length := by
    convert hEncLe using 2; wr_omega
  sep_step; rw [hOffK] at hpos; subst hpos
  sep_step; simp only [hEncPos] at *
  sep_step; simp only [hEncLe'] at *
  subst_vars
  have hLenBound : pos0 + 2 + P.verts.length + P.edges.length ≤ enc.length := by
    have := hTx.1; dsimp only [enc, pos0, P] at *; wr_omega
  have hSliceV : (enc.drop (pos0 + 1)).take P.verts.length = P.verts := hTx.2.2.2.1
  have hSliceE : (enc.drop (pos0 + 2 + P.verts.length)).take P.edges.length = P.edges := hTx.2.2.2.2
  sep_step from (⟨enc, pos0 + 1, P.verts.length, List.replicate P.verts.length 0, 0, 0⟩ :
    CopyRevSliceInput)
  simp only [↓reduceIte, hSliceV, List.take_zero, List.nil_append, Nat.zero_add,
    List.drop_replicate, Nat.sub_self, List.replicate_zero, List.append_nil]
  sep_step from (⟨enc, pos0 + 2 + P.verts.length, P.edges.length, List.replicate P.edges.length 0, 0, 0⟩ :
    CopyRevSliceInput)
  simp only [↓reduceIte, hSliceE, List.take_zero, List.nil_append, Nat.zero_add,
    List.drop_replicate, Nat.sub_self, List.replicate_zero, List.append_nil]
  sep_step
  dsimp only [lcCopyRevSliceCost] at *; wr_omega

end MinorDecomp
