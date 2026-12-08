module

public import MinorDecomp.Folio.GenericFolioMatchedStep
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 2b of `[KPS, Lemma 8.1]`: `gfAssembleMatched` loop driver

This file verifies `gfAssembleMatched` as a 1-call `for` loop over `gfAssembleMatchedStep`
(`MinorDecomp.Folio.GenericFolioMatchedStep`).
-/

namespace MinorDecomp

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

/-- Phase 2a: process the `k` matched paths from `winFlow`, writing slots `0 .. k - 1` of
`(namesA, slotToT, cVOff, cVBuf, cTOff, cTBuf)` and marking matched branches in `matched`. -/
wram_def gfAssembleMatched (fillP stepP : ℕ)
    (k, K, brId, vOff, vBuf, teOff, teBuf, winFlow,
     matched, slotToT, namesA, cVOff, cVBuf, cTOff, cTBuf, outMeta) {
  x := fillP(matched, K, 0)
  mem[outMeta] := 0
  mem[outMeta + 1] := 0
  fOff := 2
  for r in 0 .. k {
    fOff := stepP(r, fOff, brId, vOff, vBuf, teOff, teBuf, winFlow,
      matched, slotToT, namesA, cVOff, cVBuf, cTOff, cTBuf, outMeta)
  }
  return 0
}

set_option maxHeartbeats 400000 in
theorem gfAssembleMatched_meets {w : ℕ} {p : Program} {f fillP stepP : ℕ}
    (hp : p.procs[f]? = some (gfAssembleMatched fillP stepP))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hstep : Meets w p stepP ((gfAssembleMatchedStepSpec w).withCost fun inp _ =>
      110 * assmStepLen inp + 350)) :
    Meets w p f ((gfAssembleMatchedSpec w).withCost fun x _ =>
      gfAssembleMatchedCost x.1.n x.2.2.2.2.1.length) := by
  sep_enter ⟨G, M, h, X, W, ps, vL, teL, vTail, teTail, om0⟩
    with hG hMod hWnd hWlt hWdisjX hps hvL_spec hk_le hmatched0 hslot0 hnames0
      hcVOff0 hcVBuf0 hcTOff0 hcTBuf0 hom0 hwin_w hn_w hW_w hout_fit hw1
  have hom_eq : om0 = [om0.getD 0 0, om0.getD 1 0] := by
    cases hc : om0 with
    | nil => rw [hc] at hom0; simp at hom0
    | cons a rest =>
      cases hr : rest with
      | nil => rw [hc, hr] at hom0; simp at hom0
      | cons b tl =>
        cases htl : tl with
        | nil => rfl
        | cons c u => rw [hc, hr, htl] at hom0; simp at hom0
  sep_step from (matched0, 0)
  rw [hmatched0]
  sep_apply (congrArg (Assn.list outMeta) hom_eq)
  sep_step; sep_step -- mem[outMeta] := 0, mem[outMeta + 1] := 0
  sep_step -- fOff := 2
  have hom_zero : (([om0.getD 0 0, om0.getD 1 0].set 0 0).set 1 0) = [0, 0] := rfl
  sep_apply (congrArg (Assn.list outMeta) hom_zero)
  sep_for (fun r (st : List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) =>
    ⟨[ps.length, W.length, brIdA, vOffA, vBufA, teOffA, teBufA, winFlow,
      matchedA, slotA, namesA, cVOffA, cVBufA, cTOffA, cTBufA, outMeta,
      0, st.2.2.2.2.2.2.2.1, r],
     assmMatchInv G M W ps vL teL names0 cVOff0 cVBuf0 cTOff0 cTBuf0 r
       st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2.1 st.2.2.2.2.2.2.1
       st.2.2.2.2.2.2.2.1 st.2.2.2.2.2.2.2.2.1 st.2.2.2.2.2.2.2.2.2,
     110 * (G.n - st.2.2.2.2.2.2.2.2.1) + 375 * (ps.length - r) + 40,
     [Assn.list brIdA (brIdArray M W W.length G.n),
      Assn.list vOffA (offsets W.length vL),
      Assn.list vBufA (targets W.length vL ++ vTail),
      Assn.list teOffA (offsets W.length teL),
      Assn.list teBufA (targets W.length teL ++ teTail),
      Assn.list winFlow (0 :: ps.length :: ps.flatMap Path.encode),
      Assn.list matchedA st.1,
      Assn.list slotA st.2.1,
      Assn.list namesA st.2.2.1,
      Assn.list cVOffA st.2.2.2.1,
      Assn.list cVBufA st.2.2.2.2.1,
      Assn.list cTOffA st.2.2.2.2.2.1,
      Assn.list cTBufA st.2.2.2.2.2.2.1,
      Assn.list outMeta [st.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2]]⟩) with ⟨matchedArr, slotArr, namesArr, cVOffArr, cVBufArr, cTOffArr, cTBufArr, fOff, cvPos, ctPos⟩
  · sep_step from (AssmStepInput.mk G M h X W ps vL teL vTail teTail names0 cVOff0 cVBuf0 cTOff0 cTBuf0
      r matchedArr slotArr namesArr cVOffArr cVBufArr cTOffArr cTBufArr fOff cvPos ctPos)
  · rcases hinv with ⟨cVLs, cTLs, _, hmatched_len, hslot_len, hnames_len, hcVLs_len, hcTLs_len,
      hfOff_eq, hcvPos_eq, hctPos_eq, hnames_eq, hcVOff_eq, hcVBuf_eq, hcTOff_eq, hcTBuf_eq,
      hcv_le, hct_le, hdone, hslot_nd, hmatched_1, hmatched_0⟩
    have hnames_fin : namesArr = ps.map Path.first := by
      rw [hnames_eq, List.take_length, List.drop_eq_nil_of_le (by wr_omega), List.append_nil]
    sep_apply (congrArg (Assn.list namesA) hnames_fin)
    sep_apply (congrArg (Assn.list cVOffA) hcVOff_eq)
    sep_apply (congrArg (Assn.list cVBufA) hcVBuf_eq)
    sep_apply (congrArg (Assn.list cTOffA) hcTOff_eq)
    sep_apply (congrArg (Assn.list cTBufA) hcTBuf_eq)
    sep_apply (congrArg (Assn.list outMeta) (show [cvPos, ctPos] = [cVLs.flatten.length, cTLs.flatten.length] by rw [hcvPos_eq, hctPos_eq]))
    refine SE.ret (EvalsTo.const (by wr_omega)) (by rfl : (((Expr.const 0).size + 1 : ℕ) : ℤ) = 2) (c' := _) rfl ?_
    sep_exists brIdA, vOffA, vBufA, teOffA, teBufA, winFlow,
      matchedA, slotA, namesA, cVOffA, cVBufA, cTOffA, cTBufA, outMeta,
      matchedArr, slotArr, cVLs, cTLs,
      cVOff0.drop ps.length, cVBuf0.drop cVLs.flatten.length,
      cTOff0.drop ps.length, cTBuf0.drop cTLs.flatten.length
  · unfold gfAssembleMatchedCost; push_cast; wr_omega
  · refine ⟨[], [], Nat.zero_le _, by simp, hslot0, hnames0, rfl, rfl, (pathEncOff_zero ps).symm, rfl, rfl,
      by simp, by simp [listOffsets], by simp, by simp [listOffsets], by simp,
      by simp, by simp, fun _ hi => by wr_omega, by simp,
      fun t ht => by rw [List.getD_eq_getElem _ _ (by simp [ht]), List.getElem_replicate]; simp,
      fun t ht => by rw [List.getD_eq_getElem _ _ (by simp [ht]), List.getElem_replicate]; simp⟩

/-- Phase 2b: append the `K - k` unmatched branches (`matched[t] == 0`) into slots `k .. K - 1`
and write final sentinels `cVOff[K]`, `cTOff[K]`. -/
wram_def gfAssembleUnmatched (copySliceP : ℕ)
    (k, K, vOff, vBuf, teOff, teBuf, matched, slotToT, cVOff, cVBuf, cTOff, cTBuf, cvPos, ctPos) {
  slot := k
  for t in 0 .. K {
    if mem[matched + t] == 0 {
      mem[cVOff + slot] := cvPos
      mem[cTOff + slot] := ctPos
      mem[slotToT + slot] := t
      vLo := mem[vOff + t]
      vLen := mem[vOff + t + 1] - vLo
      x := copySliceP(vBuf, vLo, cVBuf, cvPos, vLen)
      cvPos := cvPos + vLen
      tLo := mem[teOff + t]
      tLen := mem[teOff + t + 1] - tLo
      x := copySliceP(teBuf, tLo, cTBuf, ctPos, tLen)
      ctPos := ctPos + tLen
      slot := slot + 1
    }
  }
  mem[cVOff + K] := cvPos
  mem[cTOff + K] := ctPos
  return 0
}

/-- Phase 2 top-level clique assembly: calls `gfAssembleMatched`, `gfAssembleUnmatched`, and
`gfFillJoinMat` to populate `(namesA, cVOff, cVBuf, cTOff, cTBuf, joinMat)` representing a
complete verified `CliqueData G X.toFinset k δ`. -/
wram_def gfAssembleClique (assmMatchP assmUnmP fillJmP : ℕ)
    (avail, wBuf, clEdges, h, k, K, brId, vOff, vBuf, teOff, teBuf, winFlow,
     matched, slotToT, namesA, cVOff, cVBuf, cTOff, cTBuf, joinMat, outMeta) {
  x := assmMatchP(k, K, brId, vOff, vBuf, teOff, teBuf, winFlow,
                  matched, slotToT, namesA, cVOff, cVBuf, cTOff, cTBuf, outMeta)
  cvPos := mem[outMeta]
  ctPos := mem[outMeta + 1]
  x := assmUnmP(k, K, vOff, vBuf, teOff, teBuf, matched, slotToT,
                cVOff, cVBuf, cTOff, cTBuf, cvPos, ctPos)
  x := fillJmP(avail, wBuf, slotToT, clEdges, h, K, joinMat)
  return 0
}

/-- Specification of `gfAssembleUnmatched`. -/
def gfAssembleUnmatchedSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × (ℕ → List ℕ) × (ℕ → List ℕ) × List ℕ × List ℕ × List ℕ × List ℕ ×
          List (List ℕ) × List (List ℕ)) where
  pre := fun (n, k, K, vL, teL, vTail, teTail, matched, slot1, cVLs0, cTLs0) args =>
    ⨆ (vOffA : ℕ) (vBufA : ℕ) (teOffA : ℕ) (teBufA : ℕ) (matchedA : ℕ) (slotA : ℕ)
      (cVOffA : ℕ) (cVBufA : ℕ) (cTOffA : ℕ) (cTBufA : ℕ)
      (cVOffTail : List ℕ) (cVBufTail : List ℕ) (cTOffTail : List ℕ) (cTBufTail : List ℕ),
    ⌜args = [k, K, vOffA, vBufA, teOffA, teBufA, matchedA, slotA,
             cVOffA, cVBufA, cTOffA, cTBufA, cVLs0.flatten.length, cTLs0.flatten.length] ∧
      k ≤ K ∧ matched.length = K ∧ slot1.length = K ∧
      cVLs0.length = k ∧ cTLs0.length = k ∧
      cVOffTail.length = K + 1 - k ∧ cVBufTail.length = n - cVLs0.flatten.length ∧
      cTOffTail.length = K + 1 - k ∧ cTBufTail.length = n - cTLs0.flatten.length ∧
      (slot1.take k).Nodup ∧ (∀ x ∈ slot1.take k, x < K) ∧
      (∀ t < K, matched.getD t 0 = 0 ↔ t ∉ slot1.take k) ∧
      (∀ t < K, (teL t).length ≤ (vL t).length) ∧
      cVLs0.flatten.length + (((List.range K).filter fun t => matched.getD t 0 == 0).map fun t => (vL t).length).sum ≤ n ∧
      cTLs0.flatten.length ≤ cVLs0.flatten.length ∧
      n < 2 ^ w ∧ K < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list vOffA (offsets K vL) *
      Assn.list vBufA (targets K vL ++ vTail) *
      Assn.list teOffA (offsets K teL) *
      Assn.list teBufA (targets K teL ++ teTail) *
      Assn.list matchedA matched *
      Assn.list slotA slot1 *
      Assn.list cVOffA (listOffsets cVLs0 ++ cVOffTail) *
      Assn.list cVBufA (cVLs0.flatten ++ cVBufTail) *
      Assn.list cTOffA (listOffsets cTLs0 ++ cTOffTail) *
      Assn.list cTBufA (cTLs0.flatten ++ cTBufTail)
  post := fun (n, k, K, vL, teL, vTail, teTail, matched, slot1, cVLs0, cTLs0) args r =>
    let unm := (List.range K).filter fun t => matched.getD t 0 == 0
    let cVLs := cVLs0 ++ unm.map vL
    let cTLs := cTLs0 ++ unm.map teL
    ⨆ (vOffA : ℕ) (vBufA : ℕ) (teOffA : ℕ) (teBufA : ℕ) (matchedA : ℕ) (slotA : ℕ)
      (cVOffA : ℕ) (cVBufA : ℕ) (cTOffA : ℕ) (cTBufA : ℕ)
      (cVFn : ℕ → List ℕ) (cTFn : ℕ → List ℕ)
      (cVTailOut : List ℕ) (cTTailOut : List ℕ),
    ⌜args = [k, K, vOffA, vBufA, teOffA, teBufA, matchedA, slotA,
             cVOffA, cVBufA, cTOffA, cTBufA, cVLs0.flatten.length, cTLs0.flatten.length] ∧ r = 0 ∧
      unm.length = K - k ∧
      (∀ i < K, cVFn i = cVLs.getD i []) ∧ (∀ i < K, cTFn i = cTLs.getD i []) ∧
      start cVFn K = cVLs.flatten.length ∧ start cTFn K = cTLs.flatten.length ∧
      cVLs.flatten.length ≤ n ∧ cTLs.flatten.length ≤ n ∧
      cVTailOut.length = n - cVLs.flatten.length ∧
      cTTailOut.length = n - cTLs.flatten.length⌝ *
      Assn.list vOffA (offsets K vL) *
      Assn.list vBufA (targets K vL ++ vTail) *
      Assn.list teOffA (offsets K teL) *
      Assn.list teBufA (targets K teL ++ teTail) *
      Assn.list matchedA matched *
      Assn.list slotA (slot1.take k ++ unm) *
      Assn.list cVOffA (offsets K cVFn) *
      Assn.list cVBufA (targets K cVFn ++ cVTailOut) *
      Assn.list cTOffA (offsets K cTFn) *
      Assn.list cTBufA (targets K cTFn ++ cTTailOut)

/-- Explicit linear step cost of `gfAssembleUnmatched`: `O(n + K + 1)`. -/
def gfAssembleUnmatchedCost (n K : ℕ) : ℕ :=
  65 * n + 140 * K + 120


end

end MinorDecomp
