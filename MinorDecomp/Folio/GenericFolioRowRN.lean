module

public import MinorDecomp.Folio.GenericFolioRowStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Runtime row-table single-`rN` inner loop (`gfGenRowTableRN`)

This file verifies `gfGenRowTableRN` as a 1-call `while` loop over `gfGenRowTableStep`
(`MinorDecomp.Folio.GenericFolioRowStep`).
-/

namespace MinorDecomp

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

/-- Single-`rN` helper for `gfGenRowTable`: generates all canonical rows of order `rN`, appending
their flat encodings to `tbl` starting at `outMeta[0]` and updating `outMeta[0..1]`. -/
wram_def gfGenRowTableRN (fillP fillPairsP rowStepP : ℕ)
    (k, δ, rN, tbl, assign, constBuf, pairsU, pairsV, eBits, tmpMeta, outMeta) {
  E := fillPairsP(rN, pairsU, pairsV)
  x := fillP(assign, k, 0)
  hasA := 1
  while hasA == 1 {
    hasA := rowStepP(k, δ, rN, E, tbl, assign, constBuf, pairsU, pairsV, eBits, tmpMeta, outMeta)
  }
  return 0
}

/-- Specification of `gfGenRowTableRN`. -/
def gfGenRowTableRNSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (k, δ, rN) args =>
    let K := k + δ
    let rTbl := rowTable k δ
    let specsP := rowSpecsPrefix k δ rN
    let wordsP := specsP.flatMap RowSpec.encodeFlat
    ⨆ (tbl : ℕ) (assignA : ℕ) (cbA : ℕ) (pUA : ℕ) (pVA : ℕ) (ebA : ℕ) (tmA : ℕ) (outMeta : ℕ),
    ⌜args = [k, δ, rN, tbl, assignA, cbA, pUA, pVA, ebA, tmA, outMeta] ∧
      rN ≤ K ∧
      tbl + rTbl.length < 2 ^ w ∧
      assignA + k < 2 ^ w ∧
      cbA + (2 * K + 2) < 2 ^ w ∧
      pUA + K * K < 2 ^ w ∧
      pVA + K * K < 2 ^ w ∧
      ebA + K * K < 2 ^ w ∧
      tmA + 2 < 2 ^ w ∧
      outMeta + 2 < 2 ^ w ∧
      (allCanonicalRowSpecs k δ).length + 2 ^ (K * K) + 2 < 2 ^ w ∧
      K * K + 4 * K + 10 < 2 ^ w⌝ *
    Assn.list tbl (wordsP ++ List.replicate (rTbl.length - wordsP.length) 0) *
    Assn.block assignA k *
    Assn.block cbA (2 * K + 2) *
    Assn.block pUA (K * K) *
    Assn.block pVA (K * K) *
    Assn.block ebA (K * K) *
    Assn.block tmA 2 *
    Assn.list outMeta [wordsP.length, specsP.length]
  post := fun (k, δ, rN) args res =>
    let K := k + δ
    let rTbl := rowTable k δ
    let specsN := rowSpecsPrefix k δ (rN + 1)
    let wordsN := specsN.flatMap RowSpec.encodeFlat
    ⨆ (tbl : ℕ) (assignA : ℕ) (cbA : ℕ) (pUA : ℕ) (pVA : ℕ) (ebA : ℕ) (tmA : ℕ) (outMeta : ℕ),
    ⌜args = [k, δ, rN, tbl, assignA, cbA, pUA, pVA, ebA, tmA, outMeta] ∧ res = 0⌝ *
    Assn.list tbl (wordsN ++ List.replicate (rTbl.length - wordsN.length) 0) *
    Assn.block assignA k *
    Assn.block cbA (2 * K + 2) *
    Assn.block pUA (K * K) *
    Assn.block pVA (K * K) *
    Assn.block ebA (K * K) *
    Assn.block tmA 2 *
    Assn.list outMeta [wordsN.length, specsN.length]

/-- Computable step cost of `gfGenRowTableRN` for one `rN ≤ k + δ`. -/
def gfGenRowTableRNCost (k δ : ℕ) : ℕ :=
  let K := k + δ
  (K + 1) ^ k *
    (gfBuildConstBufCost k δ + gfEmitEdgeSubsetsCost (K * K) (2 * K + 2) + gfOdomNextCost k + 120) +
  (gfFillPairsCost K + 20 * k + 110)

set_option maxHeartbeats 500000 in
theorem gfGenRowTableRN_meets {w : ℕ} {prog : Program}
    {f fillP fillPairsP rowStepP : ℕ}
    (hp : prog.procs[f]? = some (gfGenRowTableRN fillP fillPairsP rowStepP))
    (hfill : Meets w prog fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hfillP : Meets w prog fillPairsP ((gfFillPairsSpec w).withCost fun x _ => gfFillPairsCost x.1))
    (hstep : Meets w prog rowStepP ((gfGenRowTableStepSpec w).withCost fun inp _ =>
      gfGenRowTableStepCost inp.k inp.δ)) :
    Meets w prog f ((gfGenRowTableRNSpec w).withCost fun x _ => gfGenRowTableRNCost x.1 x.2.1) := by
  sep_enter ⟨k, δ, rN⟩ with hrN_le htblW hassW hcbW hpUW hpVW hebW htmW homW hnrW hKW
  wr_set K := k + δ
  wr_set rTbl := rowTable k δ
  wr_set specsP := rowSpecsPrefix k δ rN
  wr_set wordsP := specsP.flatMap RowSpec.encodeFlat
  have h1w : 1 < 2 ^ w := by wr_omega
  have hps_le : (allPairs rN).length ≤ K * K := le_trans (allPairs_length_le rN) (Nat.mul_le_mul hrN_le hrN_le)
  wr_set allAs := allLists (rN + 1) k
  have hallAs_len : allAs.length = (rN + 1) ^ k := allLists_length (rN + 1) k
  have hallAs_pos : 0 < allAs.length := by rw [hallAs_len]; exact Nat.pos_of_ne_zero (by positivity)
  have hheadA : allAs[0]'hallAs_pos = List.replicate k 0 := by
    have hh := allLists_head (base := rN + 1) (len := k) (by wr_omega)
    rw [head?_eq_getElem?_zero, List.getElem?_eq_getElem hallAs_pos] at hh
    exact Option.some.inj hh
  sep_step from (rN, K * K) -- E := fillPairsP(rN, pairsU, pairsV)
  refine se_unpack_block (pre := [Assn.list tbl (wordsP ++ List.replicate (rTbl.length - wordsP.length) 0)])
    (post := [Assn.block cbA (2 * K + 2), Assn.block ebA (K * K), Assn.block tmA 2,
      Assn.list outMeta [wordsP.length, specsP.length],
      Assn.list pUA ((allPairs rN).map Prod.fst), Assn.block (pUA + (allPairs rN).length) (K * K - (allPairs rN).length),
      Assn.list pVA ((allPairs rN).map Prod.snd), Assn.block (pVA + (allPairs rN).length) (K * K - (allPairs rN).length)])
    fun ass0 hass0L => ?_
  sep_step from (ass0, 0) -- fillP(assign, k, 0)
  rw [hass0L]
  sep_step -- hasA := 1
  sep_while
    (fun (st : ℕ × ℕ × List ℕ) =>
      let aIdx := st.1; let hasA := st.2.1; let aL := st.2.2
      let curSpecs := specsP ++ (allAs.take aIdx).flatMap (rowSpecsForAssign k δ rN hrN_le)
      let curWords := curSpecs.flatMap RowSpec.encodeFlat
      ⟨[k, δ, rN, tbl, assignA, cbA, pUA, pVA, ebA, tmA, outMeta,
        (allPairs rN).length, 0, hasA],
       aIdx ≤ allAs.length ∧
         (hasA = 1 → ∃ hi : aIdx < allAs.length, aL = allAs[aIdx]'hi) ∧
         (hasA ≠ 1 → aIdx = allAs.length ∧ aL.length = k),
       (allAs.length - aIdx) * (gfGenRowTableStepCost k δ + 30) + 30,
       [Assn.list tbl (curWords ++ List.replicate (rTbl.length - curWords.length) 0),
        Assn.list assignA aL,
        Assn.block cbA (2 * K + 2),
        Assn.list pUA ((allPairs rN).map Prod.fst),
        Assn.block (pUA + (allPairs rN).length) (K * K - (allPairs rN).length),
        Assn.list pVA ((allPairs rN).map Prod.snd),
        Assn.block (pVA + (allPairs rN).length) (K * K - (allPairs rN).length),
        Assn.block ebA (K * K),
        Assn.block tmA 2,
        Assn.list outMeta [curWords.length, curSpecs.length]]⟩)
    (fun st => if st.2.1 = 1 then allAs.length - st.1 + 1 else 0)
    from (0, 1, List.replicate k 0)
    with ⟨aIdx, hasA, aL⟩
  · obtain ⟨ha_lt, ha_eq⟩ := (by assumption : hasA = 1 → ∃ hi : aIdx < allAs.length, aL = allAs[aIdx]'hi) (by wr_omega)
    subst ha_eq
    sep_step from (⟨k, δ, rN, aIdx, hrN_le, ha_lt⟩ : RowStepInput)
    · rcases (by assumption : (hasA_1 = 1 ∧ _) ∨ (hasA_1 = 0 ∧ _)) with ⟨rfl, hi, rfl⟩ | ⟨rfl, heq, rfl⟩
      · simp [show hasA = 1 by wr_omega]; dsimp only [allAs] at hi ⊢; wr_omega
      · simp [show hasA = 1 by wr_omega]
    · rcases (by assumption : (hasA_1 = 1 ∧ _) ∨ (hasA_1 = 0 ∧ _)) with ⟨rfl, hi, rfl⟩ | ⟨rfl, heq, rfl⟩
      · exact fun _ => ⟨hi, rfl⟩
      · intro h; wr_omega
    · rcases (by assumption : (hasA_1 = 1 ∧ _) ∨ (hasA_1 = 0 ∧ _)) with ⟨rfl, hi, rfl⟩ | ⟨rfl, heq, rfl⟩
      · intro h; exact absurd rfl h
      · intro _; exact ⟨heq, (allLists_mem_info (List.getElem_mem ha_lt)).1⟩
  have ⟨ha_eq, ha_len⟩ := (by assumption : hasA ≠ 1 → aIdx = allAs.length ∧ aL.length = k) (by wr_omega)
  subst aIdx
  have hspecs_next : specsP ++ (allAs.take allAs.length).flatMap (rowSpecsForAssign k δ rN hrN_le) =
      rowSpecsPrefix k δ (rN + 1) := by
    rw [List.take_of_length_le le_rfl, rowSpecsPrefix_succ k δ rN hrN_le]
  sep_apply (congrArg (fun s => Assn.list tbl (s.flatMap RowSpec.encodeFlat ++ List.replicate (rTbl.length - (s.flatMap RowSpec.encodeFlat).length) 0)) hspecs_next)
  sep_apply (congrArg (fun s => Assn.list outMeta [(s.flatMap RowSpec.encodeFlat).length, s.length]) hspecs_next)
  sep_apply (Assn.list_le_block (a := assignA) ha_len)
  have hpU_repack : Assn.list pUA ((allPairs rN).map Prod.fst) * Assn.block (pUA + (allPairs rN).length) (K * K - (allPairs rN).length) ≤
      Assn.block pUA (K * K) := by
    calc _ ≤ Assn.block pUA (allPairs rN).length * Assn.block (pUA + (allPairs rN).length) (K * K - (allPairs rN).length) :=
          Assn.mul_le_mul_of_le (Assn.list_le_block (List.length_map ..)) le_rfl
      _ = Assn.block pUA (K * K) := by rw [← Assn.block_add, Nat.add_sub_of_le hps_le]
  have hpV_repack : Assn.list pVA ((allPairs rN).map Prod.snd) * Assn.block (pVA + (allPairs rN).length) (K * K - (allPairs rN).length) ≤
      Assn.block pVA (K * K) := by
    calc _ ≤ Assn.block pVA (allPairs rN).length * Assn.block (pVA + (allPairs rN).length) (K * K - (allPairs rN).length) :=
          Assn.mul_le_mul_of_le (Assn.list_le_block (List.length_map ..)) le_rfl
      _ = Assn.block pVA (K * K) := by rw [← Assn.block_add, Nat.add_sub_of_le hps_le]
  sep_apply hpU_repack; sep_apply hpV_repack
  sep_step -- return 0
  · simp [wordsP]
  · simp [specsP, wordsP]
  · unfold gfGenRowTableRNCost gfGenRowTableStepCost
    have hpow : allAs.length ≤ (K + 1) ^ k := by rw [hallAs_len]; exact Nat.pow_le_pow_left (by wr_omega) k
    have hfp : gfFillPairsCost rN ≤ gfFillPairsCost K := by
      unfold gfFillPairsCost
      have hsq : rN * rN ≤ K * K := Nat.mul_le_mul hrN_le hrN_le
      have h40 : 40 * rN * rN ≤ 40 * K * K := by wr_nlinarith
      wr_omega
    have hmul : allAs.length * (gfBuildConstBufCost k δ + gfEmitEdgeSubsetsCost (K * K) (2 * K + 2) + gfOdomNextCost k + 90 + 30) ≤
        (K + 1) ^ k * (gfBuildConstBufCost k δ + gfEmitEdgeSubsetsCost (K * K) (2 * K + 2) + gfOdomNextCost k + 120) := by
      have : gfBuildConstBufCost k δ + gfEmitEdgeSubsetsCost (K * K) (2 * K + 2) + gfOdomNextCost k + 90 + 30 =
          gfBuildConstBufCost k δ + gfEmitEdgeSubsetsCost (K * K) (2 * K + 2) + gfOdomNextCost k + 120 := by wr_omega
      rw [this]; exact Nat.mul_le_mul_right _ hpow
    dsimp only [K] at hfp hmul ⊢
    have hmulZ : (allAs.length : ℤ) * ((gfBuildConstBufCost k δ : ℤ) + (gfEmitEdgeSubsetsCost ((k + δ) * (k + δ)) (2 * (k + δ) + 2) : ℤ) + (gfOdomNextCost k : ℤ) + 90 + 30) ≤
        ((k + δ + 1 : ℕ) : ℤ) ^ k * ((gfBuildConstBufCost k δ : ℤ) + (gfEmitEdgeSubsetsCost ((k + δ) * (k + δ)) (2 * (k + δ) + 2) : ℤ) + (gfOdomNextCost k : ℤ) + 120) := by
      exact_mod_cast hmul
    have hfpZ : (gfFillPairsCost rN : ℤ) ≤ (gfFillPairsCost (k + δ) : ℤ) := by exact_mod_cast hfp
    push_cast at hmulZ ⊢; wr_linarith
  · exact fun _ => ⟨hallAs_pos, hheadA.symm⟩
  · exact Nat.mul_le_mul hrN_le hrN_le

end

end MinorDecomp
