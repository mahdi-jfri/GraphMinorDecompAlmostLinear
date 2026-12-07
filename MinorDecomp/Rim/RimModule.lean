module

public import MinorDecomp.Rim.RimPhases
import WordRAM.Module

/-!
# Full Theorem 9.1 Word-RAM module (`FindRimContract` from sub-contracts)

This file assembles the complete Word-RAM implementation of Theorem 9.1 (Section 2, "Module
contracts"; Section 9) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026), and proves:

```lean
public theorem findRimContract_of_contracts :
    DynMSO2Contract → WidthTestContract → BagQueryContract → FindRimContract
```
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram MinorDecomp.Mso MinorDecomp.Dyn

/-! ## Part 4: Top-level `findRimEntry` and verification -/

@[expose] public section

/-- Top-level Word-RAM procedure of `FindRim` (Theorem 9.1, Section 9): one deterministic procedure
for all `(d, b)` and societies `(J, Ω)`. -/
wram_def findRimEntry
    (paramP forcP prepP sqEmitP sweepP postWtP permEmitP bqP traceP : ℕ)
    (d, b, a, sLen, h) {
  -- 1. Compute parameters `p, ng, kMiss, kDyn, kBq`
  p := paramP(d, b)
  hg := 8 * p * p + 2 * p + 5
  tg := 2 * p * (hg + 2)
  ng := tg * tg
  kMiss := forcP(ng)
  kDyn := kMiss + 1
  kBq := 3 * (kDyn + 1)
  nJ := mem[a]
  -- 2. Phase A (`rimPrep`)
  hpA := prepP(a, h + 2)
  f0Ptr := mem[h + 2]
  oS := mem[h + 2 + 1]
  nbS := mem[h + 2 + 2]
  ordPtr := mem[h + 2 + 3]
  lastPosPtr := mem[h + 2 + 4]
  n0 := mem[h + 2 + 5]
  m0 := mem[h + 2 + 6]
  -- 3. Emit `squareGridDynFormula p`
  hpPhi1 := sqEmitP(hpA, p)
  phi1Len := hpPhi1 - hpA
  -- 4. Clearing sweep
  hpSw := sweepP(oS, nbS, ordPtr, lastPosPtr, n0, kDyn, hpA, phi1Len, hpPhi1)
  -- 5. Phase B (`rimPostWidth`)
  hpB := postWtP(a, f0Ptr, oS, nbS, hpPhi1, kDyn, hpSw)
  kBags := mem[hpSw]
  boAddr := mem[hpSw + 1]
  beAddr := mem[hpSw + 2]
  teAddr := mem[hpSw + 3]
  mSurv := mem[hpSw + 4]
  eAddr := mem[hpSw + 5]
  vlAddr := mem[hpSw + 6]
  elAddr := mem[hpSw + 7]
  origAddr := mem[hpSw + 8]
  -- 6. Emit `permittedPairFormula d`
  hpPhi2 := permEmitP(hpB, d)
  phi2Len := hpPhi2 - hpB
  -- 7. Reserve witness buffer and call `BagQuery`
  mL := mSurv + nJ
  bqOutSz := 5 + (nJ + 2) + mL + mL
  bqHp := hpPhi2 + bqOutSz
  hpBq := bqP(kBq, hpB, phi2Len, nJ + 2, mL, eAddr, vlAddr, elAddr, kBags, boAddr, beAddr, teAddr, hpPhi2, bqHp)
  -- 8. Retrace boundary cycle and write `(outPtr, outLen)` header
  outLen := traceP(f0Ptr, origAddr, hpPhi2, nJ, hpBq)
  outPtr := hpBq + 5 * nJ
  mem[h] := outPtr
  mem[h + 1] := outLen
  return hpBq + 8 * nJ + m0 + 4
}

end

private lemma rimParamOverhead_bounds (d b : ℕ) :
    let p := rimParam d b
    let ng := rimGridN d b
    let k_dyn := rimKDyn d b
    let k_bq := rimKBq d b
    1 ≤ p ∧
    b ≤ p ∧
    p ≤ ng ∧
    3 * (2 * d + 1) + 1 ≤ rimParamOverhead d b ∧
    d + 2 ≤ rimParamOverhead d b ∧
    hParam p ≤ ng ∧
    2 * p * (hParam p + 2) ≤ ng ∧
    0 < ng ∧
    15 * ng ≤ rimParamOverhead d b ∧
    rimKMiss d b ≤ k_bq ∧
    k_dyn ≤ k_bq ∧
    k_bq ≤ rimParamOverhead d b ∧
    rimPermLen d ≤ emitPermittedPairCost d ∧
    squareEmitLenBound p + emitPermittedPairCost d + 1150 * ng + squareEmitCost p + 5000 ≤
      rimParamOverhead d b := by
  intro p ng k_dyn k_bq
  have hp1 : 1 ≤ p := by unfold p rimParam; wr_omega
  have hbp : b ≤ p := by unfold p rimParam; wr_omega
  have h3d : 3 * (2 * d + 1) + 1 ≤ emitPermittedPairCost d := by unfold emitPermittedPairCost; wr_omega
  have hperm : rimPermLen d ≤ emitPermittedPairCost d := by unfold rimPermLen emitPermittedPairCost; wr_omega
  have hhp5 : 5 ≤ hParam p := hParam_ge_five p
  have hhtg : hParam p ≤ 2 * p * (hParam p + 2) := by
    have : hParam p + 2 ≤ 2 * p * (hParam p + 2) := Nat.le_mul_of_pos_left _ (by wr_omega)
    wr_omega
  have hptg : p ≤ 2 * p * (hParam p + 2) := by
    have : p ≤ p * (hParam p + 2) := Nat.le_mul_of_pos_right _ (by wr_omega)
    have : p * (hParam p + 2) ≤ 2 * p * (hParam p + 2) := Nat.mul_le_mul_right _ (by wr_omega)
    wr_omega
  have htg_ng : 2 * p * (hParam p + 2) ≤ ng := by
    unfold ng rimGridN; rw [sq]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by wr_omega) (by wr_omega))
  have hng_pos : 0 < ng := by wr_omega
  have hkm_kbq : rimKMiss d b ≤ k_bq := by unfold k_bq rimKBq widthTestBound rimKDyn; wr_omega
  have hkd_kbq : k_dyn ≤ k_bq := by unfold k_bq rimKBq widthTestBound; wr_omega
  unfold rimParamOverhead
  refine ⟨hp1, hbp, le_trans hptg htg_ng, by wr_omega, by wr_omega, le_trans hhtg htg_ng, htg_ng, hng_pos,
    by dsimp only [ng]; wr_omega, hkm_kbq, hkd_kbq, by dsimp only [k_bq]; wr_omega, hperm,
    by dsimp only [p, ng]; wr_omega⟩

private lemma block_merge_eight {a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℕ}
    (h1 : a0 ≤ a1) (h2 : a1 ≤ a2) (h3 : a2 ≤ a3) (h4 : a3 ≤ a4)
    (h5 : a4 ≤ a5) (h6 : a5 ≤ a6) (h7 : a6 ≤ a7) (h8 : a7 ≤ a8) :
    Assn.block a0 (a1 - a0) * Assn.block a1 (a2 - a1) * Assn.block a2 (a3 - a2) *
      Assn.block a3 (a4 - a3) * Assn.block a4 (a5 - a4) * Assn.block a5 (a6 - a5) *
      Assn.block a6 (a7 - a6) * Assn.block a7 (a8 - a7) =
    Assn.block a0 (a8 - a0) := by
  rw [block_merge2 h1 h2, block_merge2 (le_trans h1 h2) h3,
      block_merge2 (le_trans (le_trans h1 h2) h3) h4,
      block_merge2 (le_trans (le_trans (le_trans h1 h2) h3) h4) h5,
      block_merge2 (le_trans (le_trans (le_trans (le_trans h1 h2) h3) h4) h5) h6,
      block_merge2 (le_trans (le_trans (le_trans (le_trans (le_trans h1 h2) h3) h4) h5) h6) h7,
      block_merge2 (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans h1 h2) h3) h4) h5) h6) h7) h8]

private lemma exists_split_add_m {A B : ℕ} (h : B ≤ A) : ∃ rem, A = B + rem :=
  ⟨A - B, (Nat.add_sub_of_le h).symm⟩

private lemma finish_with_gc_m {A B : Assn} {c : ℤ} {a n : ℕ}
    (hAB : A ≤ B * Assn.free a n) (hc : 0 ≤ c) :
    $ c * A ≤ B * Assn.gc := by
  calc $ c * A ≤ $ c * (B * Assn.free a n) := Assn.mul_le_mul_of_le le_rfl hAB
    _ = B * (Assn.free a n * $ c) := by ac_rfl
    _ ≤ B * Assn.gc :=
        Assn.mul_le_mul_of_le le_rfl ((Assn.noDebt_free a n).mul (Assn.noDebt_credits hc))

private def rimPrepGaps3 (f0Ptr oS nbS ordPtr lastPosPtr : ℕ) (F₀ F₀_simp : Graph) : Assn :=
  Assn.block (f0Ptr + F₀.encode.length) (oS - (f0Ptr + F₀.encode.length)) *
  Assn.block (nbS + 2 * F₀_simp.m) (ordPtr - (nbS + 2 * F₀_simp.m)) *
  Assn.block (ordPtr + F₀.n) (lastPosPtr - (ordPtr + F₀.n))

private lemma rimPrepGapAssn_split (h f0Ptr oS nbS ordPtr lastPosPtr endA : ℕ) (F₀ F₀_simp : Graph) :
    rimPrepGapAssn h f0Ptr oS nbS ordPtr lastPosPtr endA F₀ F₀_simp =
      (h ↦ f0Ptr) * (h + 1 ↦ oS) * (h + 2 ↦ nbS) * (h + 3 ↦ ordPtr) *
      (h + 4 ↦ lastPosPtr) * (h + 5 ↦ F₀.n) * (h + 6 ↦ F₀.m) *
      rimPrepGaps3 f0Ptr oS nbS ordPtr lastPosPtr F₀ F₀_simp *
      ⌜f0Ptr = h + 7 ∧ f0Ptr + F₀.encode.length ≤ oS ∧ nbS = oS + F₀.n + 1 ∧
        nbS + 2 * F₀_simp.m ≤ ordPtr ∧ ordPtr + F₀.n ≤ lastPosPtr ∧ endA = lastPosPtr + F₀.n⌝ := by
  unfold rimPrepGapAssn rimPrepGaps3; ac_rfl

private lemma rimPrep_block_of_gaps3
    {h f0Ptr oS nbS ordPtr lastPosPtr endA : ℕ} {F₀ F₀_simp : Graph} {ord lastPos : List ℕ}
    (hg1 : f0Ptr = h + 7) (hg2 : f0Ptr + F₀.encode.length ≤ oS) (hg3 : nbS = oS + F₀.n + 1)
    (hg4 : nbS + 2 * F₀_simp.m ≤ ordPtr) (hg5 : ordPtr + F₀.n ≤ lastPosPtr) (hg6 : endA = lastPosPtr + F₀.n)
    (hFn : F₀_simp.n = F₀.n) (hFs : F₀_simp.IsValid)
    (hord : ord.length = F₀.n) (hlp : lastPos.length = F₀.n) :
    Assn.block h 7 *
      rimPrepGaps3 f0Ptr oS nbS ordPtr lastPosPtr F₀ F₀_simp *
      Assn.list f0Ptr F₀.encode *
      Assn.adj oS nbS F₀.n (incNbrList F₀_simp) *
      Assn.list ordPtr ord *
      Assn.list lastPosPtr lastPos ≤
    Assn.block h (endA - h) := by
  unfold rimPrepGaps3
  have hf0 : Assn.list f0Ptr F₀.encode ≤ Assn.block f0Ptr F₀.encode.length := Assn.list_le_block rfl
  have hadj : Assn.adj oS nbS F₀.n (incNbrList F₀_simp) ≤ Assn.block oS (nbS + 2 * F₀_simp.m - oS) := by
    rw [← adj_eq oS nbS F₀.n (incNbrList F₀_simp)]
    have h1 : Assn.list oS (offsets F₀.n (incNbrList F₀_simp)) ≤ Assn.block oS (F₀.n + 1) :=
      Assn.list_le_block (length_offsets F₀.n (incNbrList F₀_simp))
    have h2 : Assn.list nbS (targets F₀.n (incNbrList F₀_simp)) ≤ Assn.block nbS (2 * F₀_simp.m) :=
      Assn.list_le_block (by rw [← hFn, length_targets_incNbrList hFs]; wr_omega)
    calc _ ≤ Assn.block oS (F₀.n + 1) * Assn.block nbS (2 * F₀_simp.m) := Assn.mul_le_mul_of_le h1 h2
      _ = Assn.block oS (nbS + 2 * F₀_simp.m - oS) := by
        rw [hg3, show oS + F₀.n + 1 = oS + (F₀.n + 1) by wr_omega, ← Assn.block_add]; congr 1; wr_omega
  have hordB : Assn.list ordPtr ord ≤ Assn.block ordPtr F₀.n := Assn.list_le_block hord
  have hlpB : Assn.list lastPosPtr lastPos ≤ Assn.block lastPosPtr F₀.n := Assn.list_le_block hlp
  calc _ = Assn.block h 7 * Assn.list f0Ptr F₀.encode *
            Assn.block (f0Ptr + F₀.encode.length) (oS - (f0Ptr + F₀.encode.length)) *
            Assn.adj oS nbS F₀.n (incNbrList F₀_simp) *
            Assn.block (nbS + 2 * F₀_simp.m) (ordPtr - (nbS + 2 * F₀_simp.m)) *
            Assn.list ordPtr ord *
            Assn.block (ordPtr + F₀.n) (lastPosPtr - (ordPtr + F₀.n)) *
            Assn.list lastPosPtr lastPos := by ac_rfl
    _ ≤ Assn.block h 7 * Assn.block f0Ptr F₀.encode.length *
        Assn.block (f0Ptr + F₀.encode.length) (oS - (f0Ptr + F₀.encode.length)) *
        Assn.block oS (nbS + 2 * F₀_simp.m - oS) *
        Assn.block (nbS + 2 * F₀_simp.m) (ordPtr - (nbS + 2 * F₀_simp.m)) *
        Assn.block ordPtr F₀.n *
        Assn.block (ordPtr + F₀.n) (lastPosPtr - (ordPtr + F₀.n)) *
        Assn.block lastPosPtr F₀.n :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le le_rfl hf0) le_rfl) hadj) le_rfl) hordB) le_rfl) hlpB
    _ = Assn.block h (endA - h) := by
      have hm1 : Assn.block h 7 * Assn.block f0Ptr F₀.encode.length = Assn.block h (f0Ptr + F₀.encode.length - h) := by
        rw [hg1, ← Assn.block_add]; congr 1; wr_omega
      rw [hm1, block_merge2 (by wr_omega) hg2,
          block_merge2 (by wr_omega) (by wr_omega),
          block_merge2 (by wr_omega) hg4,
          block_merge_eq (by wr_omega),
          show ordPtr - h + F₀.n = ordPtr + F₀.n - h by wr_omega,
          block_merge2 (by wr_omega) hg5,
          block_merge_eq (by wr_omega)]
      congr 1; wr_omega

private def rimPostWidthGaps8 (h boAddr beAddr teAddr mSurv eAddr vlAddr elAddr origAddr endB : ℕ)
    (L : LabelledGraph) (D' : TreeDecomp) : Assn :=
  Assn.block (h + 9) (boAddr - (h + 9)) *
  Assn.block (boAddr + (D'.k + 1)) (beAddr - (boAddr + (D'.k + 1))) *
  Assn.block (beAddr + bagTotalSize D') (teAddr - (beAddr + bagTotalSize D')) *
  Assn.block (teAddr + 2 * D'.treeEdges.length) (eAddr - (teAddr + 2 * D'.treeEdges.length)) *
  Assn.block (eAddr + 2 * L.graph.m) (vlAddr - (eAddr + 2 * L.graph.m)) *
  Assn.block (vlAddr + L.graph.n) (elAddr - (vlAddr + L.graph.n)) *
  Assn.block (elAddr + L.graph.m) (origAddr - (elAddr + L.graph.m)) *
  Assn.block (origAddr + mSurv) (endB - (origAddr + mSurv))

private lemma rimPostWidthGapAssn_split
    (h kBags boAddr beAddr teAddr mSurv eAddr vlAddr elAddr origAddr endB : ℕ)
    (L : LabelledGraph) (D' : TreeDecomp) :
    rimPostWidthGapAssn h kBags boAddr beAddr teAddr mSurv eAddr vlAddr elAddr origAddr endB L D' =
      (h ↦ kBags) * (h + 1 ↦ boAddr) * (h + 2 ↦ beAddr) * (h + 3 ↦ teAddr) *
      (h + 4 ↦ mSurv) * (h + 5 ↦ eAddr) * (h + 6 ↦ vlAddr) * (h + 7 ↦ elAddr) * (h + 8 ↦ origAddr) *
      rimPostWidthGaps8 h boAddr beAddr teAddr mSurv eAddr vlAddr elAddr origAddr endB L D' *
      ⌜h + 9 ≤ boAddr ∧ boAddr + (D'.k + 1) ≤ beAddr ∧ beAddr + bagTotalSize D' ≤ teAddr ∧
        teAddr + 2 * D'.treeEdges.length ≤ eAddr ∧ eAddr + 2 * L.graph.m ≤ vlAddr ∧
        vlAddr + L.graph.n ≤ elAddr ∧ elAddr + L.graph.m ≤ origAddr ∧ origAddr + mSurv ≤ endB⌝ := by
  unfold rimPostWidthGapAssn rimPostWidthGaps8; ac_rfl

private lemma rimPostWidth_block_of_gaps8
    {h kBags boAddr beAddr teAddr mSurv eAddr vlAddr elAddr origAddr endB : ℕ}
    {L : LabelledGraph} {D' : TreeDecomp} {origList : List ℕ}
    (h1 : h + 9 ≤ boAddr) (h2 : boAddr + (D'.k + 1) ≤ beAddr) (h3 : beAddr + bagTotalSize D' ≤ teAddr)
    (h4 : teAddr + 2 * D'.treeEdges.length ≤ eAddr) (h5 : eAddr + 2 * L.graph.m ≤ vlAddr)
    (h6 : vlAddr + L.graph.n ≤ elAddr) (h7 : elAddr + L.graph.m ≤ origAddr) (h8 : origAddr + mSurv ≤ endB)
    (hL_vl : L.vLabel.length = L.graph.n) (hL_el : L.eLabel.length = L.graph.m)
    (horig : origList.length = mSurv) :
    (h ↦ kBags) * (h + 1 ↦ boAddr) * (h + 2 ↦ beAddr) * (h + 3 ↦ teAddr) *
      (h + 4 ↦ mSurv) * (h + 5 ↦ eAddr) * (h + 6 ↦ vlAddr) * (h + 7 ↦ elAddr) * (h + 8 ↦ origAddr) *
      rimPostWidthGaps8 h boAddr beAddr teAddr mSurv eAddr vlAddr elAddr origAddr endB L D' *
      bagQueryInputAssn eAddr vlAddr elAddr boAddr beAddr teAddr L D' *
      Assn.list origAddr origList ≤
    Assn.block h (endB - h) := by
  have hhdr : (h ↦ kBags) * (h + 1 ↦ boAddr) * (h + 2 ↦ beAddr) * (h + 3 ↦ teAddr) *
      (h + 4 ↦ mSurv) * (h + 5 ↦ eAddr) * (h + 6 ↦ vlAddr) * (h + 7 ↦ elAddr) * (h + 8 ↦ origAddr) ≤
      Assn.block h 9 := by
    calc _ ≤ Assn.block h 1 * Assn.block (h + 1) 1 * Assn.block (h + 2) 1 *
          Assn.block (h + 3) 1 * Assn.block (h + 4) 1 * Assn.block (h + 5) 1 *
          Assn.block (h + 6) 1 * Assn.block (h + 7) 1 * Assn.block (h + 8) 1 :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
            (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (pt_le_block1 _ _) (pt_le_block1 _ _))
              (pt_le_block1 _ _)) (pt_le_block1 _ _)) (pt_le_block1 _ _)) (pt_le_block1 _ _))
          (pt_le_block1 _ _)) (pt_le_block1 _ _)) (pt_le_block1 _ _)
      _ = Assn.block h 9 := by simp only [block_merge_len]
  unfold rimPostWidthGaps8 bagQueryInputAssn
  have hbo : Assn.list boAddr (bagOffsets D') ≤ Assn.block boAddr (D'.k + 1) :=
    Assn.list_le_block (length_bagOffsets D')
  have hbe : Assn.list beAddr D'.bags.flatten ≤ Assn.block beAddr (bagTotalSize D') :=
    Assn.list_le_block (length_flatten_bags D')
  have hte : Assn.list teAddr (edgeCells D'.treeEdges) ≤ Assn.block teAddr (2 * D'.treeEdges.length) :=
    Assn.list_le_block (by rw [length_edgeCells]; wr_omega)
  have he : Assn.list eAddr (edgeCells L.graph.edges) ≤ Assn.block eAddr (2 * L.graph.m) :=
    Assn.list_le_block (by rw [length_edgeCells]; change L.graph.m + L.graph.m = 2 * L.graph.m; wr_omega)
  have hvl : Assn.list vlAddr L.vLabel ≤ Assn.block vlAddr L.graph.n := Assn.list_le_block hL_vl
  have hel : Assn.list elAddr L.eLabel ≤ Assn.block elAddr L.graph.m := Assn.list_le_block hL_el
  have ho : Assn.list origAddr origList ≤ Assn.block origAddr mSurv := Assn.list_le_block horig
  calc _ = ((h ↦ kBags) * (h + 1 ↦ boAddr) * (h + 2 ↦ beAddr) * (h + 3 ↦ teAddr) *
            (h + 4 ↦ mSurv) * (h + 5 ↦ eAddr) * (h + 6 ↦ vlAddr) * (h + 7 ↦ elAddr) * (h + 8 ↦ origAddr)) *
            Assn.block (h + 9) (boAddr - (h + 9)) *
            Assn.list boAddr (bagOffsets D') *
            Assn.block (boAddr + (D'.k + 1)) (beAddr - (boAddr + (D'.k + 1))) *
            Assn.list beAddr D'.bags.flatten *
            Assn.block (beAddr + bagTotalSize D') (teAddr - (beAddr + bagTotalSize D')) *
            Assn.list teAddr (edgeCells D'.treeEdges) *
            Assn.block (teAddr + 2 * D'.treeEdges.length) (eAddr - (teAddr + 2 * D'.treeEdges.length)) *
            Assn.list eAddr (edgeCells L.graph.edges) *
            Assn.block (eAddr + 2 * L.graph.m) (vlAddr - (eAddr + 2 * L.graph.m)) *
            Assn.list vlAddr L.vLabel *
            Assn.block (vlAddr + L.graph.n) (elAddr - (vlAddr + L.graph.n)) *
            Assn.list elAddr L.eLabel *
            Assn.block (elAddr + L.graph.m) (origAddr - (elAddr + L.graph.m)) *
            Assn.list origAddr origList *
            Assn.block (origAddr + mSurv) (endB - (origAddr + mSurv)) := by ac_rfl
    _ ≤ Assn.block h 9 *
        Assn.block (h + 9) (boAddr - (h + 9)) *
        Assn.block boAddr (D'.k + 1) *
        Assn.block (boAddr + (D'.k + 1)) (beAddr - (boAddr + (D'.k + 1))) *
        Assn.block beAddr (bagTotalSize D') *
        Assn.block (beAddr + bagTotalSize D') (teAddr - (beAddr + bagTotalSize D')) *
        Assn.block teAddr (2 * D'.treeEdges.length) *
        Assn.block (teAddr + 2 * D'.treeEdges.length) (eAddr - (teAddr + 2 * D'.treeEdges.length)) *
        Assn.block eAddr (2 * L.graph.m) *
        Assn.block (eAddr + 2 * L.graph.m) (vlAddr - (eAddr + 2 * L.graph.m)) *
        Assn.block vlAddr L.graph.n *
        Assn.block (vlAddr + L.graph.n) (elAddr - (vlAddr + L.graph.n)) *
        Assn.block elAddr L.graph.m *
        Assn.block (elAddr + L.graph.m) (origAddr - (elAddr + L.graph.m)) *
        Assn.block origAddr mSurv *
        Assn.block (origAddr + mSurv) (endB - (origAddr + mSurv)) :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
            (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
              (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
                hhdr le_rfl) hbo) le_rfl) hbe) le_rfl) hte) le_rfl) he) le_rfl) hvl) le_rfl) hel) le_rfl) ho) le_rfl
    _ = Assn.block h (endB - h) := by
      rw [block_merge_le (by wr_omega) h1,
          block_merge_eq (by wr_omega),
          block_merge_le (by wr_omega) h2,
          block_merge_eq (by wr_omega),
          block_merge_le (by wr_omega) h3,
          block_merge_eq (by wr_omega),
          block_merge_le (by wr_omega) h4,
          block_merge_eq (by wr_omega),
          block_merge_le (by wr_omega) h5,
          block_merge_eq (by wr_omega),
          block_merge_le (by wr_omega) h6,
          block_merge_eq (by wr_omega),
          block_merge_le (by wr_omega) h7,
          block_merge_eq (by wr_omega),
          block_merge_le (by wr_omega) h8]

private structure BqCallArg where
  k : ℕ
  L : LabelledGraph
  D : TreeDecomp
  φ2 : List ℕ
  outSz : ℕ
  bqBud : ℕ
  nL : ℕ
  phiAddr : ℕ
  eAddr : ℕ
  vlAddr : ℕ
  elAddr : ℕ
  boAddr : ℕ
  beAddr : ℕ
  teAddr : ℕ
  outAddr : ℕ
  hp : ℕ
  r : ℕ

private def bagQueryOpaqueSpec (w : ℕ) (C_bq : ℕ × List ℕ → ℕ) (d : ℕ) : Spec BqCallArg where
  pre := fun x args =>
    ⌜args = [x.k, x.phiAddr, x.φ2.length, x.nL, x.L.graph.m, x.eAddr, x.vlAddr, x.elAddr,
        x.D.k, x.boAddr, x.beAddr, x.teAddr, x.outAddr, x.hp] ∧
      (permittedPairFormula d).encode = x.φ2 ∧
      witnessBound 1 2 x.L.graph.n x.L.graph.m = x.outSz ∧
      1 + C_bq (x.k, x.φ2) * bagQueryInputSize x.L x.D = x.bqBud ∧
      x.L.graph.n = x.nL ∧
      x.L.IsValid 7 4 ∧
      x.D.IsTreeDecomposition x.L.graph ∧
      Mso.WidthAtMost x.D x.k ∧
      x.phiAddr + x.φ2.length < 2 ^ w ∧
      x.eAddr + 2 * x.L.graph.m < 2 ^ w ∧
      x.vlAddr + x.L.graph.n < 2 ^ w ∧
      x.elAddr + x.L.graph.m < 2 ^ w ∧
      x.boAddr + (x.D.k + 1) < 2 ^ w ∧
      x.beAddr + bagTotalSize x.D < 2 ^ w ∧
      x.teAddr + 2 * x.D.treeEdges.length < 2 ^ w ∧
      x.outAddr + x.outSz < 2 ^ w ∧
      x.hp + x.bqBud + x.r < 2 ^ w⌝ *
    Assn.list x.phiAddr x.φ2 *
    bagQueryInputAssn x.eAddr x.vlAddr x.elAddr x.boAddr x.beAddr x.teAddr x.L x.D *
    Assn.free x.outAddr x.outSz *
    Assn.free x.hp (x.bqBud + x.r) *
    $ (x.bqBud : ℤ)
  post := fun x args v => ⨆ (hit : ℕ),
    ⌜args = [x.k, x.phiAddr, x.φ2.length, x.nL, x.L.graph.m, x.eAddr, x.vlAddr, x.elAddr,
        x.D.k, x.boAddr, x.beAddr, x.teAddr, x.outAddr, x.hp] ∧
      x.hp + 1 ≤ v ∧ v ≤ x.hp + x.bqBud⌝ *
    Assn.list x.phiAddr x.φ2 *
    bagQueryInputAssn x.eAddr x.vlAddr x.elAddr x.boAddr x.beAddr x.teAddr x.L x.D *
    (x.hp ↦ hit) *
    bagQueryOutAssn (permittedPairFormula d) x.outAddr x.L hit *
    Assn.block (x.hp + 1) (v - (x.hp + 1)) *
    Assn.free v x.r

private lemma bagQueryOpaque_of_runtime {w : ℕ} {P : Program} {bqP : ℕ}
    {C_bq : ℕ × List ℕ → ℕ} {d : ℕ}
    (hBq : Meets w P bqP (bagQueryRuntimeSpec w C_bq (permittedPairFormula d))) :
    Meets w P bqP (bagQueryOpaqueSpec w C_bq d) := by
  obtain ⟨body, hbody, htri⟩ := hBq
  refine ⟨body, hbody, fun x args => ?_⟩
  let φP : Prop :=
    args = [x.k, x.phiAddr, x.φ2.length, x.nL, x.L.graph.m, x.eAddr, x.vlAddr, x.elAddr,
        x.D.k, x.boAddr, x.beAddr, x.teAddr, x.outAddr, x.hp] ∧
      (permittedPairFormula d).encode = x.φ2 ∧
      witnessBound 1 2 x.L.graph.n x.L.graph.m = x.outSz ∧
      1 + C_bq (x.k, x.φ2) * bagQueryInputSize x.L x.D = x.bqBud ∧
      x.L.graph.n = x.nL ∧
      x.L.IsValid 7 4 ∧
      x.D.IsTreeDecomposition x.L.graph ∧
      Mso.WidthAtMost x.D x.k ∧
      x.phiAddr + x.φ2.length < 2 ^ w ∧
      x.eAddr + 2 * x.L.graph.m < 2 ^ w ∧
      x.vlAddr + x.L.graph.n < 2 ^ w ∧
      x.elAddr + x.L.graph.m < 2 ^ w ∧
      x.boAddr + (x.D.k + 1) < 2 ^ w ∧
      x.beAddr + bagTotalSize x.D < 2 ^ w ∧
      x.teAddr + 2 * x.D.treeEdges.length < 2 ^ w ∧
      x.outAddr + x.outSz < 2 ^ w ∧
      x.hp + x.bqBud + x.r < 2 ^ w
  let Pbody : Regs → Assn := fun ρ =>
    ⌜ρ = argRegs args⌝ *
    Assn.list x.phiAddr x.φ2 *
    bagQueryInputAssn x.eAddr x.vlAddr x.elAddr x.boAddr x.beAddr x.teAddr x.L x.D *
    Assn.free x.outAddr x.outSz *
    Assn.free x.hp (x.bqBud + x.r) *
    $ (x.bqBud : ℤ)
  refine (Tri.pure_pre (φ := φP) (P := Pbody) fun hp => ?_).mono_pre (fun ρ => ?_)
  · obtain ⟨hargs, hφ2, houtSz, hbqBud, hnL, hLval, hDtd, hDwb, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp
    refine (htri (x.k, x.L, x.D, x.r) args).conseq (fun ρ => ?_) (fun o _ => ?_)
    · dsimp only [Pbody, bagQueryRuntimeSpec]
      refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl
        (Assn.le_iSup_of x.phiAddr (Assn.le_iSup_of x.eAddr
        (Assn.le_iSup_of x.vlAddr (Assn.le_iSup_of x.elAddr (Assn.le_iSup_of x.boAddr
        (Assn.le_iSup_of x.beAddr (Assn.le_iSup_of x.teAddr (Assn.le_iSup_of x.outAddr
        (Assn.le_iSup_of x.hp le_rfl)))))))))) le_rfl)
      have hp' : args = [x.k, x.phiAddr, (permittedPairFormula d).encode.length, x.L.graph.n, x.L.graph.m,
            x.eAddr, x.vlAddr, x.elAddr, x.D.k, x.boAddr, x.beAddr, x.teAddr, x.outAddr, x.hp] ∧
          x.L.IsValid 7 4 ∧ x.D.IsTreeDecomposition x.L.graph ∧ Mso.WidthAtMost x.D x.k ∧
          x.phiAddr + (permittedPairFormula d).encode.length < 2 ^ w ∧
          x.eAddr + 2 * x.L.graph.m < 2 ^ w ∧ x.vlAddr + x.L.graph.n < 2 ^ w ∧
          x.elAddr + x.L.graph.m < 2 ^ w ∧ x.boAddr + (x.D.k + 1) < 2 ^ w ∧
          x.beAddr + bagTotalSize x.D < 2 ^ w ∧ x.teAddr + 2 * x.D.treeEdges.length < 2 ^ w ∧
          x.outAddr + witnessBound 1 2 x.L.graph.n x.L.graph.m < 2 ^ w ∧
          x.hp + (1 + C_bq (x.k, (permittedPairFormula d).encode) * bagQueryInputSize x.L x.D) + x.r < 2 ^ w := by
        rw [hφ2, houtSz, hbqBud]
        exact ⟨by rw [hnL]; exact hargs, hLval, hDtd, hDwb, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      rw [Assn.pure_of_holds hp', one_mul, hφ2, houtSz, hbqBud]
      calc _ = _ * 1 := (mul_one _).symm
        _ ≤ _ * Assn.gc := Assn.mul_le_mul_of_le (le_of_eq (by ac_rfl)) Assn.one_le_gc
    · dsimp only [bagQueryRuntimeSpec, bagQueryOpaqueSpec]
      refine iSup_le fun phiAddr => iSup_le fun eAddr => iSup_le fun vlAddr =>
        iSup_le fun elAddr => iSup_le fun boAddr => iSup_le fun beAddr =>
        iSup_le fun teAddr => iSup_le fun outAddr => iSup_le fun hpAddr =>
        iSup_le fun hit => ?_
      by_cases hq : args = [x.k, phiAddr, (permittedPairFormula d).encode.length, x.L.graph.n, x.L.graph.m,
            eAddr, vlAddr, elAddr, x.D.k, boAddr, beAddr, teAddr, outAddr, hpAddr] ∧
          hpAddr + 1 ≤ o.value ∧
          o.value ≤ hpAddr + (1 + C_bq (x.k, (permittedPairFormula d).encode) * bagQueryInputSize x.L x.D)
      · rw [Assn.pure_of_holds hq, one_mul]
        obtain ⟨hargs', hlo, hhi⟩ := hq
        rw [hargs] at hargs'
        simp only [List.cons.injEq] at hargs'
        obtain ⟨_, rfl, _, _, _, rfl, rfl, rfl, _, rfl, rfl, rfl, rfl, rfl, _⟩ := hargs'
        rw [hφ2, hbqBud] at hhi
        rw [hφ2]
        refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of hit le_rfl) le_rfl)
        rw [Assn.pure_of_holds ⟨hargs, hlo, hhi⟩, one_mul]
        calc _ = _ * 1 := (mul_one _).symm
          _ ≤ _ * Assn.gc := Assn.mul_le_mul_of_le le_rfl Assn.one_le_gc
      · rw [show (args = [x.k, phiAddr, (permittedPairFormula d).encode.length, x.L.graph.n, x.L.graph.m,
              eAddr, vlAddr, elAddr, x.D.k, boAddr, beAddr, teAddr, outAddr, hpAddr] ∧
            hpAddr + 1 ≤ o.value ∧
            o.value ≤ hpAddr + (1 + C_bq (x.k, (permittedPairFormula d).encode) * bagQueryInputSize x.L x.D)) = False
            from propext ⟨hq, False.elim⟩, Assn.pure_false_mul]
        simp [Assn.bot_mul]
  · dsimp only [φP, Pbody, bagQueryOpaqueSpec]; exact le_of_eq (by ac_rfl)

set_option maxHeartbeats 2000000 in
private theorem findRimEntry_meets_aux {w : ℕ}
    {c_dyn : ℕ × ℕ × List ℕ → ℕ} {C_wt : ℕ → ℕ} {C_bq : ℕ × List ℕ → ℕ}
    (T_rim : ℕ × ℕ → ℕ → ℕ)
    (hT_eq : T_rim = rimBudget c_dyn C_wt C_bq)
    {P : Program} {f paramP forcP prepP sqEmitP sweepP postWtP permEmitP bqP traceP : ℕ}
    (hp : P.procs[f]? = some (findRimEntry paramP forcP prepP sqEmitP sweepP postWtP permEmitP bqP traceP))
    (hPar : Meets w P paramP (rimParamProcSpec w))
    (hForc : Meets w P forcP (uncappedForcingBoundSpec w))
    (hPrep : ∀ d b, Meets w P prepP (rimPrepSpec w d b))
    (hSq : Meets w P sqEmitP (emitSquareGridDynSpec w))
    (hSweep : ∀ d b, Meets w P sweepP (clearingSweepSpec w d b
      (c_dyn (rimKDyn d b, 1, (squareGridDynFormula (rimParam d b)).encode))))
    (hPostWt : Meets w P postWtP (rimPostWidthSpec w C_wt))
    (hPerm : Meets w P permEmitP (emitPermittedPairSpec w))
    (hBq : ∀ d, Meets w P bqP (bagQueryRuntimeSpec w C_bq (permittedPairFormula d)))
    (hTrace : Meets w P traceP (traceRimAnswerSpec w)) :
    Meets w P f (findRimSpec w T_rim) := by
  sep_enter ⟨d, b, ⟨J, Ω⟩, r⟩ with hH haF hhF
  wr_set N := (Society.mk J Ω).size
  wr_set F₀ := rimAugGraph J Ω
  -- Abstract parameter & formula terms as opaque free variables so `whnf`/`isDefEq` never unfolds
  -- `rimParam`, `max`, `rimGridN`, `planarForcingBound`, `squareGridDynFormula`, or `permittedPairFormula`!
  obtain ⟨p, hp_def⟩ : ∃ p, rimParam d b = p := ⟨_, rfl⟩
  obtain ⟨ng, hng_def⟩ : ∃ ng, rimGridN d b = ng := ⟨_, rfl⟩
  have hng_formula : (2 * p * (hParam p + 2)) ^ 2 = ng := by rw [← hp_def]; exact hng_def
  obtain ⟨k_miss, hkm_def⟩ : ∃ k, planarForcingBound ng = k := ⟨_, rfl⟩
  have hkm_eq_rim : rimKMiss d b = k_miss := by unfold rimKMiss; rw [hng_def, hkm_def]
  wr_set k_dyn := k_miss + 1
  have hk_dyn_def : k_dyn = k_miss + 1 := rfl
  have hkd_eq_rim : rimKDyn d b = k_dyn := by unfold rimKDyn; rw [hkm_eq_rim]
  wr_set k_bq := 3 * (k_dyn + 1)
  have hk_bq_def : k_bq = 3 * (k_dyn + 1) := rfl
  have hkb_eq_rim : rimKBq d b = k_bq := by unfold rimKBq widthTestBound; rw [hkd_eq_rim]
  obtain ⟨φ1, hφ1_def⟩ : ∃ φ1, (squareGridDynFormula p).encode = φ1 := ⟨_, rfl⟩
  obtain ⟨φ2, hφ2_def⟩ : ∃ φ2, (permittedPairFormula d).encode = φ2 := ⟨_, rfl⟩
  have hφ1_raw : (squareGridDynFormula (rimParam d b)).encode = φ1 := by rw [hp_def, hφ1_def]
  wr_set c0 := c_dyn (k_dyn, 1, φ1)
  wr_set cwt := C_wt k_dyn
  wr_set cbq := C_bq (k_bq, φ2)
  wr_set wtB := cwt * (4 * N + 2)
  wr_set bqIn := 5 * N + 2 * wtB + 5
  wr_set bqB := cbq * bqIn
  obtain ⟨bqOut, hbqOut_def⟩ : ∃ x, witnessBound 1 2 (N + 2) (4 * N) = x := ⟨_, rfl⟩
  obtain ⟨ovh, hovh_def⟩ : ∃ o, rimParamOverhead d b = o := ⟨_, rfl⟩
  obtain ⟨swSp, hswSp_def⟩ : ∃ s, clearingSweepSpace c0 (N + 1) (3 * N) = s := ⟨_, rfl⟩
  obtain ⟨swCost, hswCost_def⟩ : ∃ s, clearingSweepCost c0 (N + 1) (3 * N) = s := ⟨_, rfl⟩
  wr_set linW := 8000 * (N + 1) + 125 * wtB + 5000
  have hlinW_def : linW = 8000 * (N + 1) + 125 * wtB + 5000 := rfl
  have hT_split : T_rim (d, b) N = ovh + swSp + swCost + 2 * wtB + 2 * bqB + bqOut + linW := by
    rw [hT_eq]; unfold rimBudget; dsimp only
    rw [hovh_def, hkd_eq_rim, hkb_eq_rim, hφ1_raw, hφ2_def, hswSp_def, hswCost_def, hbqOut_def]
  -- Extract all parameter bounds while `ovh` is known, then clear `hT_eq`!
  obtain ⟨hp1, hbp, hp_ng, h3d, hd2, hhp_ng, htg_ng, hng_pos, h15ng, hkm_kbq, hkd_kbq, hkbq_ovh, hperm_le, hovh_sum⟩ :=
    rimParamOverhead_bounds d b
  rw [hp_def] at hp1 hbp hp_ng hhp_ng htg_ng hovh_sum
  rw [hng_def] at hp_ng hhp_ng htg_ng hng_pos h15ng hovh_sum
  rw [hkm_eq_rim] at hkm_kbq
  rw [hkd_eq_rim] at hkd_kbq
  rw [hkb_eq_rim] at hkm_kbq hkd_kbq hkbq_ovh
  rw [hovh_def] at h3d hd2 h15ng hkbq_ovh hovh_sum
  have hφ1_le : φ1.length ≤ squareEmitLenBound p := by rw [← hφ1_def]; exact squareGridDynFormula_encode_length_le p
  have hφ2_len : φ2.length = rimPermLen d := by rw [← hφ2_def]; exact rimPermLen_eq d
  clear hT_eq
  -- Basic society and graph size bounds
  have hS : (Society.mk J Ω).IsValid := hH.1
  have hOm_le : Ω.length ≤ J.n := sites_length_le_n hS
  have hN_eq : N = J.n + J.m := rfl
  have hF0_n : F₀.n = J.n + 1 := rimAugGraph_n J Ω
  have hF0_m : F₀.m = J.m + 2 * Ω.length := by rw [rimAugGraph_m]; wr_linarith only
  have hF0m_le : F₀.m ≤ 3 * N := by wr_linarith only [hF0_m, hOm_le, hN_eq]
  have hF0_enc : F₀.encode.length = 2 + 2 * F₀.m := graph_encode_length F₀
  have hT_ge_5000 : 5000 ≤ T_rim (d, b) N := by wr_linarith only [hT_split, hlinW_def]
  have hw32 : 32 < 2 ^ w := by wr_linarith only [hhF, hT_ge_5000]
  have hw1 : 1 < 2 ^ w := by wr_linarith only [hw32]
  have hw2 : 2 < 2 ^ w := by wr_linarith only [hw32]
  have hw3 : 3 < 2 ^ w := by wr_linarith only [hw32]
  have hw4 : 4 < 2 ^ w := by wr_linarith only [hw32]
  have hw5 : 5 < 2 ^ w := by wr_linarith only [hw32]
  have hw6 : 6 < 2 ^ w := by wr_linarith only [hw32]
  have hw7 : 7 < 2 ^ w := by wr_linarith only [hw32]
  have hw8 : 8 < 2 ^ w := by wr_linarith only [hw32]
  have hhp2_lt : h + 2 < 2 ^ w := by wr_linarith only [hhF, hT_ge_5000]
  -- Instantiate parameter-indexed callees
  have hPrep' := hPrep d b
  have hSweep' := hSweep d b
  rw [hkd_eq_rim, hφ1_raw] at hSweep'
  have hBq' := bagQueryOpaque_of_runtime (hBq d)
  clear hPrep hSweep hBq
  -- 1. Compute `p, hg, tg, ng, kMiss, kDyn, kBq, nJ`
  have h3d_lt : 3 * (2 * d + 1) + 1 < 2 ^ w := by wr_linarith only [hhF, hT_split, h3d]
  have hb_lt : b < 2 ^ w := by wr_linarith only [hhF, hT_split, hbp, hp_ng, h15ng]
  sep_step from (d, b)
  clear hPar h3d_lt hb_lt
  rw [hp_def]
  have h8pp_lt : 8 * p * p + 2 * p + 5 < 2 ^ w := by
    have : 8 * p * p + 2 * p + 5 = hParam p := rfl
    wr_linarith only [this, hhF, hT_split, hhp_ng, h15ng]
  have h8pp0_lt : 8 * p * p < 2 ^ w := by wr_linarith only [h8pp_lt]
  have h8pp2p_lt : 8 * p * p + 2 * p < 2 ^ w := by wr_linarith only [h8pp_lt]
  have h8p_lt : 8 * p < 2 ^ w := by
    have : 8 * p ≤ 8 * p * p := Nat.le_mul_of_pos_right _ hp1
    wr_linarith only [this, h8pp0_lt]
  have h2p_lt : 2 * p < 2 ^ w := by wr_linarith only [h8p_lt]
  have hhg2_lt : hParam p + 2 < 2 ^ w := by
    have h1 : hParam p + 2 ≤ 2 * p * (hParam p + 2) := Nat.le_mul_of_pos_left _ (by wr_linarith only [hp1])
    wr_linarith only [h1, hhF, hT_split, htg_ng, h15ng]
  have htg_lt : 2 * p * (hParam p + 2) < 2 ^ w := by wr_linarith only [hhF, hT_split, htg_ng, h15ng]
  sep_step
  have hhg_eq : hg = hParam p := by unfold hParam; wr_linarith only [hhg]
  rw [hhg_eq]
  sep_step
  have htg_eq : tg = 2 * p * (hParam p + 2) := htg
  have hng_eq : tg * tg = ng := by rw [htg_eq, ← hng_formula]; ring
  have hng_lt : tg * tg < 2 ^ w := by rw [hng_eq]; wr_linarith only [hhF, hT_split, h15ng]
  sep_step
  rw [hng_eq]
  have h15ng_lt : 15 * ng < 2 ^ w := by wr_linarith only [hhF, hT_split, h15ng]
  have hpf_lt : planarForcingBound ng < 2 ^ w := by rw [hkm_def]; wr_linarith only [hhF, hT_split, hkm_kbq, hkbq_ovh]
  sep_step from ng
  clear hForc h15ng_lt hpf_lt h8pp_lt h8pp0_lt h8pp2p_lt h8p_lt h2p_lt hhg2_lt htg_lt hng_lt
  rw [hkm_def]
  have hkd_lt : k_miss + 1 < 2 ^ w := by wr_linarith only [hhF, hT_split, hkd_kbq, hkbq_ovh, hk_dyn_def]
  have hkd1_lt : k_miss + 1 + 1 < 2 ^ w := by wr_linarith only [hhF, hT_split, hkd_kbq, hkbq_ovh, hk_dyn_def, hk_bq_def]
  have hkbq_lt : 3 * (k_miss + 1 + 1) < 2 ^ w := by wr_linarith only [hhF, hT_split, hkbq_ovh, hk_dyn_def, hk_bq_def]
  sep_step; sep_step
  clear hkd_lt hkd1_lt hkbq_lt
  have hkb_eq : kBq = k_bq := hkBq
  rw [hkb_eq]
  have ha0 : 0 < (Society.mk J Ω).encode.length := by rw [society_encode_length]; wr_linarith only
  sep_step
  rw [society_encode_get0 (Society.mk J Ω)] at hnJ; subst hnJ
  -- Reserve 2-word header `[h, h + 2)` (kept packed until the 2 final stores)
  have hT_space_lb : 2 + (48 * N + 23) + φ1.length + swSp + (46 * N + 4 * wtB + 27) +
      φ2.length + bqOut + (1 + bqB) + (11 * N + 4) ≤ T_rim (d, b) N := by
    wr_linarith only [hT_split, hlinW_def, hovh_sum, hφ1_le, hφ2_len, hperm_le]
  obtain ⟨sp0, hsp0⟩ := exists_split_add_m (A := T_rim (d, b) N) (B := 2) (by wr_linarith only [hT_ge_5000])
  rw [show T_rim (d, b) N + r = 2 + (sp0 + r) by wr_linarith only [hsp0]]
  sep_apply Assn.free_add' h 2 (sp0 + r)
  -- 2. Phase A: `hpA := prepP(a, h + 2)`
  wr_set sPrep := rimPrepSpace J.n J.m Ω.length
  have hsPrep_le : sPrep ≤ 48 * N + 23 := by unfold sPrep rimPrepSpace; dsimp only; wr_linarith only [hOm_le, hN_eq]
  obtain ⟨remA, hremA⟩ := exists_split_add_m (A := sp0) (B := sPrep) (by wr_linarith only [hT_space_lb, hsp0, hsPrep_le])
  have hremA_lb : φ1.length + swSp + (46 * N + 4 * wtB + 27) + φ2.length + bqOut + (1 + bqB) + (11 * N + 4) ≤ remA := by
    wr_linarith only [hT_space_lb, hsp0, hremA, hsPrep_le]
  rw [show sp0 + r = sPrep + (remA + r) by wr_linarith only [hremA]]
  have hprep_fit : h + 2 + rimPrepSpace J.n J.m Ω.length + (remA + r) < 2 ^ w := by
    wr_linarith only [hhF, hsp0, hremA]
  sep_step from (Society.mk J Ω, remA + r)
  clear hPrep' hprep_fit
  have hhpA_lo : h + 2 + 7 ≤ hpA := by assumption
  have hhpA_hi : hpA ≤ h + 2 + sPrep := by assumption
  have hhpA_tot : hpA + remA ≤ h + T_rim (d, b) N := by wr_linarith only [hsp0, hremA, hhpA_hi]
  have hF0s_n : F₀_simp.n = F₀.n := by assumption
  have hF0s_m : F₀_simp.m ≤ F₀.m := by assumption
  -- Read 7-word header from `rimPrepGapAssn`, then fold header into `Assn.block (h + 2) 7`
  sep_apply rimPrepGapAssn_split (h + 2) f0Ptr oS nbS ordPtr lastPosPtr hpA F₀ F₀_simp
  have hgA1 : f0Ptr = h + 2 + 7 := by assumption
  have hgA2 : f0Ptr + F₀.encode.length ≤ oS := by assumption
  have hgA3 : nbS = oS + F₀.n + 1 := by assumption
  have hgA4 : nbS + 2 * F₀_simp.m ≤ ordPtr := by assumption
  have hgA5 : ordPtr + F₀.n ≤ lastPosPtr := by assumption
  have hgA6 : hpA = lastPosPtr + F₀.n := by assumption
  have hldA1 : h + 2 + 1 < 2 ^ w := by wr_linarith only [hhF, hT_ge_5000]
  have hldA2 : h + 2 + 2 < 2 ^ w := by wr_linarith only [hhF, hT_ge_5000]
  have hldA3 : h + 2 + 3 < 2 ^ w := by wr_linarith only [hhF, hT_ge_5000]
  have hldA4 : h + 2 + 4 < 2 ^ w := by wr_linarith only [hhF, hT_ge_5000]
  have hldA5 : h + 2 + 5 < 2 ^ w := by wr_linarith only [hhF, hT_ge_5000]
  have hldA6 : h + 2 + 6 < 2 ^ w := by wr_linarith only [hhF, hT_ge_5000]
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  clear hldA1 hldA2 hldA3 hldA4 hldA5 hldA6
  sep_apply pt_le_block1 (h + 2) f0Ptr
  sep_apply pt_le_block1 (h + 2 + 1) oS
  sep_apply block_merge_len (h + 2) 1 1
  sep_apply pt_le_block1 (h + 2 + 2) nbS
  sep_apply block_merge_len (h + 2) 2 1
  sep_apply pt_le_block1 (h + 2 + 3) ordPtr
  sep_apply block_merge_len (h + 2) 3 1
  sep_apply pt_le_block1 (h + 2 + 4) lastPosPtr
  sep_apply block_merge_len (h + 2) 4 1
  sep_apply pt_le_block1 (h + 2 + 5) F₀.n
  sep_apply block_merge_len (h + 2) 5 1
  sep_apply pt_le_block1 (h + 2 + 6) F₀.m
  sep_apply block_merge_len (h + 2) 6 1
  -- 3. Emit `φ1 = (squareGridDynFormula p).encode` at `hpA`
  obtain ⟨remPhi1, hremPhi1⟩ := exists_split_add_m (A := remA) (B := φ1.length)
    (by wr_linarith only [hremA_lb])
  have hremPhi1_lb : swSp + (46 * N + 4 * wtB + 27) + φ2.length + bqOut + (1 + bqB) + (11 * N + 4) ≤ remPhi1 := by
    wr_linarith only [hremA_lb, hremPhi1]
  have hhpPhi1_tot : hpA + φ1.length + remPhi1 ≤ h + T_rim (d, b) N := by
    wr_linarith only [hhpA_tot, hremPhi1]
  rw [show remA + r = φ1.length + (remPhi1 + r) by wr_linarith only [hremPhi1]]
  have hsq_fit : hpA + squareEmitLenBound p < 2 ^ w := by
    have : squareEmitLenBound p ≤ remA := by wr_linarith only [hT_split, hlinW_def, hovh_sum, hsp0, hremA, hsPrep_le]
    wr_linarith only [hhF, hhpA_tot, this]
  rw [← hφ1_def]
  sep_step from (hpA, p, remPhi1 + r)
  clear hSq hsq_fit
  rw [hφ1_def] at hhpPhi1 ⊢
  have hhpPhi1_eq : hpPhi1 = hpA + φ1.length := hhpPhi1
  rw [hhpPhi1_eq]
  have hhpPhi1_lt : hpA + φ1.length < 2 ^ w := by wr_linarith only [hhF, hhpPhi1_tot]
  sep_step
  clear hhpPhi1_lt
  have hphi1Len_eq : phi1Len = (squareGridDynFormula (rimParam d b)).encode.length := by
    rw [hphi1Len, Nat.add_sub_cancel_left, hφ1_raw]
  rw [hphi1Len_eq]
  -- 4. Clearing sweep at `hpPhi1`
  wr_set sSw := clearingSweepSpace c0 F₀_simp.n F₀_simp.m
  have hsSw_le : sSw ≤ swSp := by
    rw [← hswSp_def]; exact clearingSweepSpace_mono (by wr_linarith only [hF0s_n, hF0_n, hN_eq]) (by wr_linarith only [hF0s_m, hF0m_le])
  have hcSw_le : clearingSweepCost c0 F₀_simp.n F₀_simp.m ≤ swCost := by
    rw [← hswCost_def]; exact clearingSweepCost_mono (by wr_linarith only [hF0s_n, hF0_n, hN_eq]) (by wr_linarith only [hF0s_m, hF0m_le])
  obtain ⟨remSw, hremSw⟩ := exists_split_add_m (A := remPhi1) (B := sSw)
    (by wr_linarith only [hremPhi1_lb, hsSw_le])
  have hremSw_lb : (46 * N + 4 * wtB + 27) + φ2.length + bqOut + (1 + bqB) + (11 * N + 4) ≤ remSw := by
    wr_linarith only [hremPhi1_lb, hremSw, hsSw_le]
  rw [show remPhi1 + r = sSw + (remSw + r) by wr_linarith only [hremSw]]
  have hhpA_lt : hpA < 2 ^ w := by wr_linarith only [hhF, hhpA_tot]
  have hsw_oS : oS + F₀_simp.n + 1 < 2 ^ w := by wr_linarith only [hhpA_lt, hgA3, hgA4, hgA5, hgA6, hF0s_n]
  have hsw_nbS : nbS + 2 * F₀_simp.m < 2 ^ w := by wr_linarith only [hhpA_lt, hgA4, hgA5, hgA6]
  have hsw_ord : ordPtr + F₀_simp.n < 2 ^ w := by wr_linarith only [hhpA_lt, hgA5, hgA6, hF0s_n]
  have hsw_lp : lastPosPtr + F₀_simp.n < 2 ^ w := by wr_linarith only [hhpA_lt, hgA6, hF0s_n]
  have hsw_phi : hpA + (squareGridDynFormula (rimParam d b)).encode.length < 2 ^ w := by
    rw [hφ1_raw]; wr_linarith only [hhF, hhpPhi1_tot]
  have hsw_fit : hpA + φ1.length + clearingSweepSpace c0 F₀_simp.n F₀_simp.m + (remSw + r) < 2 ^ w := by
    wr_linarith only [hhF, hhpPhi1_tot, hremSw]
  have hkd_raw : planarForcingBound ((2 * rimParam d b * (hParam (rimParam d b) + 2)) ^ 2) + 1 = k_dyn := by
    rw [hp_def, hng_formula, hkm_def]
  have hsw_kd : planarForcingBound ((2 * rimParam d b * (hParam (rimParam d b) + 2)) ^ 2) + 1 < 2 ^ w := by
    rw [hkd_raw]; wr_linarith only [hhF, hT_split, hkd_kbq, hkbq_ovh]
  have hsw_m2 : 2 * F₀_simp.m + 1 < 2 ^ w := by wr_linarith only [hhF, hT_split, hlinW_def, hF0s_m, hF0m_le]
  sep_apply (show Assn.adj oS nbS F₀.n (incNbrList F₀_simp) = Assn.adj oS nbS F₀_simp.n (incNbrList F₀_simp) by rw [hF0s_n])
  sep_apply (show Assn.list hpA φ1 = Assn.list hpA (squareGridDynFormula (rimParam d b)).encode by rw [hφ1_raw])
  sep_step from (SweepArg.mk J Ω d b F₀_simp ord pos lastPos oS nbS ordPtr lastPosPtr hpA (hpA + φ1.length) (remSw + r))
  clear hSweep' hsw_oS hsw_nbS hsw_ord hsw_lp hsw_phi hsw_fit hsw_kd hsw_m2
  rw [hφ1_raw]
  sep_apply (show Assn.adj oS nbS F₀_simp.n (incNbrList F₀_simp) = Assn.adj oS nbS F₀.n (incNbrList F₀_simp) by rw [hF0s_n])
  have hhpSw_lo : hpA + φ1.length + F₀_simp.n ≤ hpSw := by assumption
  have hhpSw_hi : hpSw ≤ hpA + φ1.length + sSw := by assumption
  have hhpSw_tot : hpSw + remSw ≤ h + T_rim (d, b) N := by wr_linarith only [hhpPhi1_tot, hremSw, hhpSw_hi]
  have hal_len : alive.length = F₀.n := by rwa [← hF0s_n]
  have hal_bin : ∀ x < F₀.n, alive.getD x 0 = 0 ∨ alive.getD x 0 = 1 := by rwa [← hF0s_n]
  have hcle_raw : ∃ xs, IsClearingSequence J Ω d b xs (aliveFinset alive F₀_simp.n) := by assumption
  have hcle : ∃ xs, IsClearingSequence J Ω d b xs (aliveFinset alive F₀.n) := by rw [← hF0s_n]; exact hcle_raw
  have htw_raw : ∀ (F_simp : Graph), F_simp.n = F₀.n → F_simp.IsValid →
      F_simp.adj = (residualGraph F₀ (aliveFinset alive F₀_simp.n)).adj →
      ∃ D, TreeDecomp.IsTreeDecomposition F_simp D ∧
        D.WidthAtMost (planarForcingBound ((2 * rimParam d b * (hParam (rimParam d b) + 2)) ^ 2) + 1) := by
    assumption
  have htw_cert : ∀ (F_simp : Graph), F_simp.n = F₀.n → F_simp.IsValid →
      F_simp.adj = (residualGraph F₀ (aliveFinset alive F₀.n)).adj →
      ∃ D, TreeDecomp.IsTreeDecomposition F_simp D ∧ D.WidthAtMost k_dyn := by
    intro G hGn hGv hGa; rw [← hF0s_n] at hGa; rw [← hkd_raw]; exact htw_raw G hGn hGv hGa
  -- 5. Phase B (`rimPostWidth`) at `hpSw`
  wr_set sPostWt := rimPostWidthSpace J.n F₀.m wtB
  have hsPostWt_le : sPostWt ≤ 46 * N + 4 * wtB + 27 := by
    unfold sPostWt rimPostWidthSpace; wr_linarith only [hF0m_le, hN_eq]
  obtain ⟨remB, hremB⟩ := exists_split_add_m (A := remSw) (B := sPostWt)
    (by wr_linarith only [hremSw_lb, hsPostWt_le])
  have hremB_lb : φ2.length + bqOut + (1 + bqB) + (11 * N + 4) ≤ remB := by
    wr_linarith only [hremSw_lb, hremB, hsPostWt_le]
  rw [show remSw + r = sPostWt + (remB + r) by wr_linarith only [hremB]]
  have hpw_f0 : f0Ptr + F₀.encode.length < 2 ^ w := by wr_linarith only [hhpA_lt, hgA2, hgA3, hgA4, hgA5, hgA6]
  have hpw_oS : oS + F₀.n + 1 < 2 ^ w := by wr_linarith only [hhpA_lt, hgA3, hgA4, hgA5, hgA6]
  have hpw_nbS : nbS + 2 * F₀_simp.m < 2 ^ w := by wr_linarith only [hhpA_lt, hgA4, hgA5, hgA6]
  have hpw_al : hpA + φ1.length + F₀.n < 2 ^ w := by wr_linarith only [hhF, hhpSw_tot, hhpSw_lo, hF0s_n]
  have hpw_kd : k_dyn < 2 ^ w := by wr_linarith only [hhF, hT_split, hkd_kbq, hkbq_ovh]
  have hpw_fit : hpSw + rimPostWidthSpace J.n F₀.m wtB + (remB + r) < 2 ^ w := by
    wr_linarith only [hhF, hhpSw_tot, hremB]
  have hpw_m2 : 2 * F₀_simp.m + 1 < 2 ^ w := by wr_linarith only [hhF, hT_split, hlinW_def, hF0s_m, hF0m_le]
  sep_step from (⟨Society.mk J Ω, F₀_simp, alive, k_dyn, remB + r⟩ : PostWidthArg)
  clear hPostWt hpw_oS hpw_nbS hpw_al hpw_kd hpw_fit hpw_m2 htw_raw htw_cert hcle_raw
  have hhpB_lo : hpSw + 9 ≤ hpB := by assumption
  have hhpB_hi : hpB ≤ hpSw + sPostWt := by assumption
  have hhpB_tot : hpB + remB ≤ h + T_rim (d, b) N := by wr_linarith only [hhpSw_tot, hremB, hhpB_hi]
  -- Read 9-word header from `rimPostWidthGapAssn`
  wr_set V_F := aliveFinset alive F₀.n
  wr_set L := rimQueryLabelled J Ω V_F
  wr_set surv := survivingRimEdges J Ω V_F
  have hsurv_le : surv.length ≤ F₀.m := by assumption
  have hLm_eq : L.graph.m = surv.length + J.n := by assumption
  have hbqIn_le : bagQueryInputSize L D' ≤ bqIn := by assumption
  sep_apply rimPostWidthGapAssn_split hpSw D'.k boAddr beAddr teAddr surv.length eAddr vlAddr elAddr origAddr hpB L D'
  have hgB1 : hpSw + 9 ≤ boAddr := by assumption
  have hgB2 : boAddr + (D'.k + 1) ≤ beAddr := by assumption
  have hgB3 : beAddr + bagTotalSize D' ≤ teAddr := by assumption
  have hgB4 : teAddr + 2 * D'.treeEdges.length ≤ eAddr := by assumption
  have hgB5 : eAddr + 2 * L.graph.m ≤ vlAddr := by assumption
  have hgB6 : vlAddr + L.graph.n ≤ elAddr := by assumption
  have hgB7 : elAddr + L.graph.m ≤ origAddr := by assumption
  have hgB8 : origAddr + surv.length ≤ hpB := by assumption
  have hhpB_lt : hpB < 2 ^ w := by wr_linarith only [hhF, hhpB_tot]
  have hhpSw_lt : hpSw < 2 ^ w := by wr_linarith only [hhpB_lo, hhpB_lt]
  have hldB1 : hpSw + 1 < 2 ^ w := by wr_linarith only [hhpB_lo, hhpB_lt]
  have hldB2 : hpSw + 2 < 2 ^ w := by wr_linarith only [hhpB_lo, hhpB_lt]
  have hldB3 : hpSw + 3 < 2 ^ w := by wr_linarith only [hhpB_lo, hhpB_lt]
  have hldB4 : hpSw + 4 < 2 ^ w := by wr_linarith only [hhpB_lo, hhpB_lt]
  have hldB5 : hpSw + 5 < 2 ^ w := by wr_linarith only [hhpB_lo, hhpB_lt]
  have hldB6 : hpSw + 6 < 2 ^ w := by wr_linarith only [hhpB_lo, hhpB_lt]
  have hldB7 : hpSw + 7 < 2 ^ w := by wr_linarith only [hhpB_lo, hhpB_lt]
  have hldB8 : hpSw + 8 < 2 ^ w := by wr_linarith only [hhpB_lo, hhpB_lt]
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  clear hldB1 hldB2 hldB3 hldB4 hldB5 hldB6 hldB7 hldB8
  -- 6. Emit `φ2 = (permittedPairFormula d).encode` at `hpB`
  obtain ⟨remPhi2, hremPhi2⟩ := exists_split_add_m (A := remB) (B := φ2.length)
    (by wr_linarith only [hremB_lb])
  have hremPhi2_lb : bqOut + (1 + bqB) + (11 * N + 4) ≤ remPhi2 := by
    wr_linarith only [hremB_lb, hremPhi2]
  have hhpPhi2_tot : hpB + φ2.length + remPhi2 ≤ h + T_rim (d, b) N := by
    wr_linarith only [hhpB_tot, hremPhi2]
  rw [show remB + r = φ2.length + (remPhi2 + r) by wr_linarith only [hremPhi2]]
  have hperm_fit : hpB + (permittedPairFormula d).encode.length < 2 ^ w := by
    rw [hφ2_def]; wr_linarith only [hhF, hhpPhi2_tot]
  have hd2_lt : d + 2 < 2 ^ w := by wr_linarith only [hhF, hT_split, hd2]
  rw [← hφ2_def]
  sep_step from (hpB, d, remPhi2 + r)
  clear hPerm hperm_fit hd2_lt
  rw [hφ2_def] at hhpPhi2 ⊢
  have hhpPhi2_eq : hpPhi2 = hpB + φ2.length := hhpPhi2
  rw [hhpPhi2_eq]
  have hhpPhi2_lt : hpB + φ2.length < 2 ^ w := by wr_linarith only [hhF, hhpPhi2_tot]
  sep_step
  clear hhpPhi2_lt
  have hphi2Len_eq : phi2Len = φ2.length := by
    rw [hphi2Len, Nat.add_sub_cancel_left]
  -- 7. Reserve witness output buffer `bqOut` and call `BagQuery`
  have hLn_eq : L.graph.n = J.n + 2 := by simp [L, rimQueryLabelled]
  have hmL_lt : mSurv + J.n < 2 ^ w := by rw [hmSurv]; wr_linarith only [hhF, hT_split, hlinW_def, hsurv_le, hF0m_le, hN_eq]
  obtain ⟨outSz, houtSz_def⟩ : ∃ x, witnessBound 1 2 L.graph.n L.graph.m = x := ⟨_, rfl⟩
  have hbqOut_actual : outSz = 5 + (J.n + 2) + (surv.length + J.n) + (surv.length + J.n) := by
    rw [← houtSz_def]; unfold witnessBound; rw [hLn_eq, hLm_eq]; wr_linarith only
  have hbqOut_val : bqOut = 5 + (N + 2) + 8 * N := by
    rw [← hbqOut_def]; unfold witnessBound; wr_linarith only
  have hbqOut_le' : 5 + (J.n + 2) + (surv.length + J.n) + (surv.length + J.n) ≤ bqOut := by
    wr_linarith only [hbqOut_val, hsurv_le, hF0m_le, hN_eq]
  have hbqOut_le : outSz ≤ bqOut := by rw [hbqOut_actual]; exact hbqOut_le'
  have hbqBud_le : C_bq (k_bq, φ2) * bagQueryInputSize L D' ≤ bqB :=
    Nat.mul_le_mul_left cbq hbqIn_le
  have hbqOutSz_lt : 5 + (J.n + 2) + (surv.length + J.n) + (surv.length + J.n) < 2 ^ w := by
    wr_linarith only [hhF, hT_split, hbqOut_le']
  have hbqHp_lt : hpB + φ2.length + (5 + (J.n + 2) + (surv.length + J.n) + (surv.length + J.n)) < 2 ^ w := by
    wr_linarith only [hhF, hhpPhi2_tot, hremPhi2_lb, hbqOut_le']
  have hJn2_lt : J.n + 2 < 2 ^ w := by wr_linarith only [hbqOutSz_lt]
  have h5Jn2_lt : 5 + (J.n + 2) < 2 ^ w := by wr_linarith only [hbqOutSz_lt]
  sep_step
  have hmL_val : mL = surv.length + J.n := by rw [hmL, hmSurv]
  have h5Jn2mL_lt : 5 + (J.n + 2) + mL < 2 ^ w := by wr_linarith only [hmL_val, hbqOutSz_lt]
  have hbqOutSz_lt' : 5 + (J.n + 2) + mL + mL < 2 ^ w := by wr_linarith only [hmL_val, hbqOutSz_lt]
  sep_step
  have hbqHp_lt' : hpB + φ2.length + bqOutSz < 2 ^ w := by wr_linarith only [hmL_val, hbqOutSz, hbqHp_lt]
  sep_step
  clear h5Jn2_lt h5Jn2mL_lt hbqOutSz_lt hbqOutSz_lt' hbqHp_lt hbqHp_lt' hmL_lt
  have hbqOutSz_eq : bqOutSz = outSz := by wr_linarith only [hbqOutSz, hmL_val, hbqOut_actual]
  have hmL_eq : mL = L.graph.m := by rw [hLm_eq]; exact hmL_val
  rw [hbqOutSz_eq] at hbqHp ⊢
  rw [hbqHp, hmL_eq, hphi2Len_eq]
  wr_set bqBud := 1 + C_bq (k_bq, φ2) * bagQueryInputSize L D'
  have hbqBud_def : bqBud = 1 + C_bq (k_bq, φ2) * bagQueryInputSize L D' := rfl
  obtain ⟨remBq1, hremBq1⟩ := exists_split_add_m (A := remPhi2) (B := outSz)
    (by wr_linarith only [hremPhi2_lb, hbqOut_le])
  have hremBq1_lb : (1 + bqB) + (11 * N + 4) ≤ remBq1 := by
    wr_linarith only [hremPhi2_lb, hremBq1, hbqOut_le]
  have hhpBq1_tot : hpB + φ2.length + outSz + remBq1 ≤ h + T_rim (d, b) N := by
    wr_linarith only [hhpPhi2_tot, hremBq1]
  obtain ⟨remBq, hremBq⟩ := exists_split_add_m (A := remBq1) (B := bqBud)
    (by wr_linarith only [hremBq1_lb, hbqBud_le, hbqBud_def])
  have hremBq_lb : 11 * N + 4 ≤ remBq := by
    wr_linarith only [hremBq1_lb, hremBq, hbqBud_le, hbqBud_def]
  rw [show remPhi2 + r = outSz + (bqBud + (remBq + r)) by wr_linarith only [hremBq1, hremBq]]
  sep_apply Assn.free_add' (hpB + φ2.length) outSz (bqBud + (remBq + r))
  have hL_val : L.IsValid 7 4 := rimQuery_isValid hS V_F
  have hD'_wbq : Mso.WidthAtMost D' k_bq := by assumption
  have hbq_phi : hpB + φ2.length < 2 ^ w := by wr_linarith only [hhF, hhpPhi2_tot]
  have horig_le : origAddr ≤ hpB := le_trans (Nat.le_add_right _ _) hgB8
  have hel_le : elAddr + L.graph.m ≤ hpB := le_trans hgB7 horig_le
  have hvl_le : vlAddr + L.graph.n ≤ hpB := le_trans hgB6 (le_trans (Nat.le_add_right _ _) hel_le)
  have he_le : eAddr + 2 * L.graph.m ≤ hpB := le_trans hgB5 (le_trans (Nat.le_add_right _ _) hvl_le)
  have hte_le : teAddr + 2 * D'.treeEdges.length ≤ hpB := le_trans hgB4 (le_trans (Nat.le_add_right _ _) he_le)
  have hbe_le : beAddr + bagTotalSize D' ≤ hpB := le_trans hgB3 (le_trans (Nat.le_add_right _ _) hte_le)
  have hbo_le : boAddr + (D'.k + 1) ≤ hpB := le_trans hgB2 (le_trans (Nat.le_add_right _ _) hbe_le)
  have hbq_e : eAddr + 2 * L.graph.m < 2 ^ w := lt_of_le_of_lt he_le hhpB_lt
  have hbq_vl : vlAddr + L.graph.n < 2 ^ w := lt_of_le_of_lt hvl_le hhpB_lt
  have hbq_el : elAddr + L.graph.m < 2 ^ w := lt_of_le_of_lt hel_le hhpB_lt
  have hbq_bo : boAddr + (D'.k + 1) < 2 ^ w := lt_of_le_of_lt hbo_le hhpB_lt
  have hbq_be : beAddr + bagTotalSize D' < 2 ^ w := lt_of_le_of_lt hbe_le hhpB_lt
  have hbq_te : teAddr + 2 * D'.treeEdges.length < 2 ^ w := lt_of_le_of_lt hte_le hhpB_lt
  clear horig_le hel_le hvl_le he_le hte_le hbe_le hbo_le
  have hbq_out : hpB + φ2.length + outSz < 2 ^ w := by wr_linarith only [hhF, hhpBq1_tot]
  have hbq_hp : hpB + φ2.length + outSz + bqBud + (remBq + r) < 2 ^ w := by
    wr_linarith only [hhF, hhpBq1_tot, hremBq]
  have hbqBud_symm : 1 + C_bq (k_bq, φ2) * bagQueryInputSize L D' = bqBud := rfl
  sep_step from (BqCallArg.mk k_bq L D' φ2 outSz bqBud (J.n + 2)
    hpB eAddr vlAddr elAddr boAddr beAddr teAddr (hpB + φ2.length) (hpB + φ2.length + outSz) (remBq + r))
  clear hBq' hD'_wbq hbq_phi hbq_e hbq_vl hbq_el hbq_bo hbq_be hbq_te hbq_out hbq_hp hJn2_lt hbqBud_symm
  have hhpBq_lo : hpB + φ2.length + outSz + 1 ≤ hpBq := by assumption
  have hhpBq_hi : hpBq ≤ hpB + φ2.length + outSz + bqBud := by assumption
  have hhpBq_tot : hpBq + remBq ≤ h + T_rim (d, b) N := by wr_linarith only [hhpBq1_tot, hremBq, hhpBq_hi]
  -- Rule out miss (`hit = 0`) using `theorem_9_1_clearing_sequence`!
  obtain ⟨xs, hseq⟩ := hcle
  have h71 := theorem_9_1_clearing_sequence hH hseq
  obtain ⟨hVF_sub, _, _, hex_sat, _, hdecode⟩ := h71
  sep_apply bagQueryOutAssn_of_exists hex_sat
  sep_apply (show Assn.block (hpB + φ2.length + (encodeWitness vLists eLists).length)
      (witnessBound 1 2 L.graph.n L.graph.m - (encodeWitness vLists eLists).length) =
    Assn.block (hpB + φ2.length + (encodeWitness vLists eLists).length)
      (outSz - (encodeWitness vLists eLists).length) by rw [houtSz_def])
  have hsat : (permittedPairFormula d).Satisfies L A_mso := by assumption
  have hwl : IsWitnessLists A_mso vLists eLists := by assumption
  have hdec := hdecode A_mso hsat
  obtain ⟨hA_val, hA_e0, hA_e1, _, _, _, _⟩ := (permittedPairFormula_sat_iff hS hVF_sub d A_mso).mp hsat
  have hencW_le : (encodeWitness vLists eLists).length ≤ outSz := by
    rw [← houtSz_def]; exact length_encodeWitness_le hA_val hwl
  -- 8. Call `traceRimAnswer` at `hpBq`
  wr_set sTrace := traceRimSpace J.n F₀.m
  have hsTrace_le : sTrace ≤ 11 * N + 4 := by unfold sTrace traceRimSpace; wr_linarith only [hF0m_le, hN_eq]
  obtain ⟨remTr, hremTr⟩ := exists_split_add_m (A := remBq) (B := sTrace)
    (by wr_linarith only [hremBq_lb, hsTrace_le])
  have hhpTr_tot : hpBq + sTrace + remTr ≤ h + T_rim (d, b) N := by wr_linarith only [hhpBq_tot, hremTr]
  rw [show remBq + r = sTrace + (remTr + r) by wr_linarith only [hremTr]]
  have htr_orig : origAddr + surv.length < 2 ^ w := by wr_linarith only [hhpB_lt, hgB8]
  have htr_enc : hpB + φ2.length + (encodeWitness vLists eLists).length < 2 ^ w := by
    wr_linarith only [hhF, hhpBq1_tot, hencW_le]
  have htr_fit : hpBq + traceRimSpace J.n F₀.m + (remTr + r) < 2 ^ w := by
    wr_linarith only [hhF, hhpTr_tot]
  sep_step from (⟨Society.mk J Ω, V_F, d, A_mso, vLists, eLists, remTr + r⟩ : TraceRimArg)
  clear hTrace htr_orig htr_enc htr_fit hpw_f0
  -- Unpack `Assn.free h 2` right before the 2 final stores
  have hhdr2 : Assn.free h 2 = (h ↦ 0) * (h + 1 ↦ 0) := by
    simp only [Assn.free, List.replicate, Assn.list_cons, Assn.list_nil, mul_one]
  sep_apply hhdr2
  -- `outPtr := hpBq + 5 * nJ; mem[h] := outPtr; mem[h + 1] := outLen; return hpBq + 8 * nJ + m0 + 4`
  have h5nJ_lt : 5 * J.n < 2 ^ w := by wr_linarith only [hhF, hT_split, hlinW_def, hN_eq]
  have h8nJ_lt : 8 * J.n < 2 ^ w := by wr_linarith only [hhF, hT_split, hlinW_def, hN_eq]
  have hret_eq : hpBq + 8 * J.n + F₀.m + 4 = hpBq + sTrace := by
    dsimp only [sTrace, traceRimSpace]; wr_linarith only
  have hret_lt : hpBq + 8 * J.n + F₀.m + 4 < 2 ^ w := by
    wr_linarith only [hret_eq, hhF, hhpTr_tot]
  have hret_lt1 : hpBq + 8 * J.n < 2 ^ w := by wr_linarith only [hret_lt]
  have hret_lt2 : hpBq + 8 * J.n + F₀.m < 2 ^ w := by wr_linarith only [hret_lt]
  have houtPtr_lt : hpBq + 5 * J.n < 2 ^ w := by wr_linarith only [hret_lt]
  have hh1_lt : h + 1 < 2 ^ w := by wr_linarith only [hhF, hT_ge_5000]
  have hA_len_le : 5 * J.n + A.encode.length ≤ sTrace := by assumption
  have hAlen_lt : A.encode.length < 2 ^ w := by wr_linarith only [hA_len_le, hret_eq, hret_lt]
  sep_step; rw [houtPtr]
  sep_step; sep_step
  clear h5nJ_lt houtPtr_lt hh1_lt hAlen_lt
  -- Split trailing `Assn.free (hpBq + sTrace) (remTr + r)` into `Assn.free (hpBq + sTrace) r * Assn.free _ remTr`
  rw [show remTr + r = r + remTr from Nat.add_comm remTr r]
  sep_apply Assn.free_add' (hpBq + sTrace) r remTr
  -- Pre-prove final postcondition inequalities so `sep_run` discharges them by `assumption`
  have hfin1 : h + 2 ≤ hpBq + 5 * J.n := by wr_linarith only [hhpA_lo, hhpSw_lo, hhpB_lo, hhpBq_lo]
  have hfin2 : hpBq + 5 * J.n + A.encode.length ≤ hpBq + 8 * J.n + F₀.m + 4 := by
    wr_linarith only [hA_len_le, hret_eq]
  have hfin3 : hpBq + 8 * J.n + F₀.m + 4 ≤ h + T_rim (d, b) N := by
    wr_linarith only [hhpTr_tot, hret_eq]
  sep_run
  -- Collapse ALL 8 contiguous regions in `[h + 2, hpBq + 5 * J.n)` after `sep_run`
  have hL_vl : L.vLabel.length = L.graph.n := by simp [L, rimQueryLabelled]
  have hL_el : L.eLabel.length = L.graph.m := hL_val.2.2.1
  have hRDO_A : RevDistOrder F₀_simp (outerHub J) ord pos lastPos := by assumption
  have hF0s_val : F₀_simp.IsValid := (‹F₀_simp.IsSimple›).1
  have hR1 := rimPrep_block_of_gaps3 (h := h + 2) (f0Ptr := f0Ptr) (oS := oS) (nbS := nbS)
    (ordPtr := ordPtr) (lastPosPtr := lastPosPtr) (endA := hpA) (F₀ := F₀) (F₀_simp := F₀_simp)
    (ord := ord) (lastPos := lastPos) hgA1 hgA2 hgA3 hgA4 hgA5 hgA6 hF0s_n hF0s_val
    (hRDO_A.ord_len.trans hF0s_n) (hRDO_A.lastPos_len.trans hF0s_n)
  have hreg2 : Assn.list hpA φ1 ≤ Assn.block hpA ((hpA + φ1.length) - hpA) := by
    rw [Nat.add_sub_cancel_left]; exact Assn.list_le_block rfl
  have hreg3 : Assn.list (hpA + φ1.length) alive *
      Assn.block (hpA + φ1.length + F₀_simp.n) (hpSw - (hpA + φ1.length + F₀_simp.n)) ≤
      Assn.block (hpA + φ1.length) (hpSw - (hpA + φ1.length)) := by
    calc _ ≤ Assn.block (hpA + φ1.length) F₀_simp.n *
          Assn.block (hpA + φ1.length + F₀_simp.n) (hpSw - (hpA + φ1.length + F₀_simp.n)) :=
        Assn.mul_le_mul_of_le (Assn.list_le_block (by assumption)) le_rfl
      _ = Assn.block (hpA + φ1.length) (hpSw - (hpA + φ1.length)) :=
        block_merge_le rfl hhpSw_lo
  have hR4 := rimPostWidth_block_of_gaps8 (h := hpSw) (kBags := D'.k) (boAddr := boAddr)
    (beAddr := beAddr) (teAddr := teAddr) (mSurv := surv.length) (eAddr := eAddr) (vlAddr := vlAddr)
    (elAddr := elAddr) (origAddr := origAddr) (endB := hpB) (L := L) (D' := D')
    (origList := surv.map Fin.val) hgB1 hgB2 hgB3 hgB4 hgB5 hgB6 hgB7 hgB8 hL_vl hL_el (by simp [surv])
  have hreg5 : Assn.list hpB φ2 ≤ Assn.block hpB ((hpB + φ2.length) - hpB) := by
    rw [Nat.add_sub_cancel_left]; exact Assn.list_le_block rfl
  have hreg6 : Assn.list (hpB + φ2.length) (encodeWitness vLists eLists) *
      Assn.block (hpB + φ2.length + (encodeWitness vLists eLists).length)
        (outSz - (encodeWitness vLists eLists).length) ≤
      Assn.block (hpB + φ2.length) ((hpB + φ2.length + outSz) - (hpB + φ2.length)) := by
    calc _ ≤ Assn.block (hpB + φ2.length) (encodeWitness vLists eLists).length *
          Assn.block (hpB + φ2.length + (encodeWitness vLists eLists).length)
            (outSz - (encodeWitness vLists eLists).length) :=
        Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl
      _ = Assn.block (hpB + φ2.length) ((hpB + φ2.length + outSz) - (hpB + φ2.length)) := by
        rw [block_merge_len, Nat.add_sub_of_le hencW_le, Nat.add_sub_cancel_left]
  have hreg7 : (hpB + φ2.length + outSz ↦ hit) *
      Assn.block (hpB + φ2.length + outSz + 1) (hpBq - (hpB + φ2.length + outSz + 1)) ≤
      Assn.block (hpB + φ2.length + outSz) (hpBq - (hpB + φ2.length + outSz)) := by
    calc _ ≤ Assn.block (hpB + φ2.length + outSz) 1 *
          Assn.block (hpB + φ2.length + outSz + 1) (hpBq - (hpB + φ2.length + outSz + 1)) :=
        Assn.mul_le_mul_of_le (pt_le_block1 _ _) le_rfl
      _ = Assn.block (hpB + φ2.length + outSz) (hpBq - (hpB + φ2.length + outSz)) :=
        block_merge_le rfl hhpBq_lo
  have hreg_all := block_merge_eight
    (a0 := h + 2) (a1 := hpA) (a2 := hpA + φ1.length) (a3 := hpSw) (a4 := hpB)
    (a5 := hpB + φ2.length) (a6 := hpB + φ2.length + outSz) (a7 := hpBq) (a8 := hpBq + 5 * J.n)
    (by wr_linarith only [hhpA_lo]) (by wr_linarith only) (by wr_linarith only [hhpSw_lo])
    (by wr_linarith only [hhpB_lo]) (by wr_linarith only) (by wr_linarith only)
    (by wr_linarith only [hhpBq_lo]) (by wr_linarith only)
  rw [Nat.add_sub_cancel_left hpBq (5 * J.n)] at hreg_all
  -- Credits bounds
  have hcr_prep : rimPrepCost J.n J.m Ω.length ≤ 2985 * N + 1715 := by
    unfold rimPrepCost; dsimp only; wr_linarith only [hOm_le, hN_eq]
  have hcr_postWt : rimPostWidthCost J.n F₀.m Ω.length wtB ≤ 3140 * N + 121 * wtB + 1300 := by
    unfold rimPostWidthCost; wr_linarith only [hF0m_le, hOm_le, hN_eq]
  have hcr_trace : traceRimCost J.n F₀.m ≤ 800 * N + 500 := by
    unfold traceRimCost; wr_linarith only [hF0m_le, hN_eq]
  rw [hret_eq,
      show hpBq + sTrace - (hpBq + 5 * J.n + A.encode.length) = sTrace - 5 * J.n - A.encode.length by
        rw [Nat.sub_sub, Nat.add_assoc, Nat.add_sub_add_left]]
  refine finish_with_gc_m (a := hpBq + sTrace + r) (n := remTr) ?_ ?_
  · have h18 :
        (Assn.block (h + 2) 7 * rimPrepGaps3 f0Ptr oS nbS ordPtr lastPosPtr F₀ F₀_simp *
          Assn.list f0Ptr F₀.encode * Assn.adj oS nbS F₀.n (incNbrList F₀_simp) *
          Assn.list ordPtr ord * Assn.list lastPosPtr lastPos) *
        Assn.list hpA φ1 *
        (Assn.list (hpA + φ1.length) alive *
          Assn.block (hpA + φ1.length + F₀_simp.n) (hpSw - (hpA + φ1.length + F₀_simp.n))) *
        ((hpSw ↦ D'.k) * (hpSw + 1 ↦ boAddr) * (hpSw + 2 ↦ beAddr) * (hpSw + 3 ↦ teAddr) *
          (hpSw + 4 ↦ surv.length) * (hpSw + 5 ↦ eAddr) * (hpSw + 6 ↦ vlAddr) * (hpSw + 7 ↦ elAddr) *
          (hpSw + 8 ↦ origAddr) *
          rimPostWidthGaps8 hpSw boAddr beAddr teAddr surv.length eAddr vlAddr elAddr origAddr hpB L D' *
          bagQueryInputAssn eAddr vlAddr elAddr boAddr beAddr teAddr L D' *
          Assn.list origAddr (surv.map Fin.val)) *
        Assn.list hpB φ2 *
        (Assn.list (hpB + φ2.length) (encodeWitness vLists eLists) *
          Assn.block (hpB + φ2.length + (encodeWitness vLists eLists).length)
            (outSz - (encodeWitness vLists eLists).length)) *
        ((hpB + φ2.length + outSz ↦ hit) *
          Assn.block (hpB + φ2.length + outSz + 1) (hpBq - (hpB + φ2.length + outSz + 1))) *
        Assn.block hpBq (5 * J.n) ≤
        Assn.block (h + 2) (hpBq + 5 * J.n - (h + 2)) := by
      calc _ ≤ Assn.block (h + 2) (hpA - (h + 2)) *
            Assn.block hpA ((hpA + φ1.length) - hpA) *
            Assn.block (hpA + φ1.length) (hpSw - (hpA + φ1.length)) *
            Assn.block hpSw (hpB - hpSw) *
            Assn.block hpB ((hpB + φ2.length) - hpB) *
            Assn.block (hpB + φ2.length) ((hpB + φ2.length + outSz) - (hpB + φ2.length)) *
            Assn.block (hpB + φ2.length + outSz) (hpBq - (hpB + φ2.length + outSz)) *
            Assn.block hpBq (5 * J.n) :=
          Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
            (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
              (Assn.mul_le_mul_of_le hR1 hreg2) hreg3) hR4) hreg5) hreg6) hreg7) le_rfl
        _ = Assn.block (h + 2) (hpBq + 5 * J.n - (h + 2)) := hreg_all
    calc _ ≤ (Assn.block (hpBq + 5 * J.n + A.encode.length) (sTrace - 5 * J.n - A.encode.length) *
              Assn.free (hpBq + sTrace + r) remTr) * _ := by sep_entail
      _ ≤ _ * Assn.block (h + 2) (hpBq + 5 * J.n - (h + 2)) := Assn.mul_le_mul_of_le le_rfl h18
      _ ≤ _ := by sep_entail
  · have hT_z : (T_rim (d, b) N : ℤ) =
        (ovh : ℤ) + (swSp : ℤ) + (swCost : ℤ) + 2 * (wtB : ℤ) + 2 * (bqB : ℤ) + (bqOut : ℤ) +
          (8000 * ((N : ℤ) + 1) + 125 * (wtB : ℤ) + 5000) := by
      have : T_rim (d, b) N = ovh + swSp + swCost + 2 * wtB + 2 * bqB + bqOut + (8000 * (N + 1) + 125 * wtB + 5000) := hT_split
      exact_mod_cast this
    have hovh_z : (squareEmitLenBound p : ℤ) + (emitPermittedPairCost d : ℤ) +
        1150 * (ng : ℤ) + (squareEmitCost p : ℤ) + 5000 ≤ (ovh : ℤ) := by
      exact_mod_cast hovh_sum
    have hprep_z : (rimPrepCost J.n J.m Ω.length : ℤ) ≤ 2985 * (N : ℤ) + 1715 := by exact_mod_cast hcr_prep
    have hsw_z : (clearingSweepCost c0 F₀_simp.n F₀_simp.m : ℤ) ≤ (swCost : ℤ) := by exact_mod_cast hcSw_le
    have hpw_z : (rimPostWidthCost J.n F₀.m Ω.length wtB : ℤ) ≤ 3140 * (N : ℤ) + 121 * (wtB : ℤ) + 1300 := by
      exact_mod_cast hcr_postWt
    have hbq_z : (bqBud : ℤ) ≤ 1 + (bqB : ℤ) := by
      have : bqBud ≤ 1 + bqB := Nat.add_le_add_left hbqBud_le 1
      exact_mod_cast this
    have htr_z : (traceRimCost J.n F₀.m : ℤ) ≤ 800 * (N : ℤ) + 500 := by exact_mod_cast hcr_trace
    push_cast
    wr_linarith only [hT_z, hovh_z, hprep_z, hsw_z, hpw_z, hbq_z, htr_z]

/-- Verified specification of `findRimEntry` (Theorem 9.1). -/
public theorem findRimEntry_meets {w : ℕ}
    {c_dyn : ℕ × ℕ × List ℕ → ℕ} {C_wt : ℕ → ℕ} {C_bq : ℕ × List ℕ → ℕ}
    {P : Program} {f paramP forcP prepP sqEmitP sweepP postWtP permEmitP bqP traceP : ℕ}
    (hp : P.procs[f]? = some (findRimEntry paramP forcP prepP sqEmitP sweepP postWtP permEmitP bqP traceP))
    (hPar : Meets w P paramP (rimParamProcSpec w))
    (hForc : Meets w P forcP (uncappedForcingBoundSpec w))
    (hPrep : ∀ d b, Meets w P prepP (rimPrepSpec w d b))
    (hSq : Meets w P sqEmitP (emitSquareGridDynSpec w))
    (hSweep : ∀ d b, Meets w P sweepP (clearingSweepSpec w d b
      (c_dyn (rimKDyn d b, 1, (squareGridDynFormula (rimParam d b)).encode))))
    (hPostWt : Meets w P postWtP (rimPostWidthSpec w C_wt))
    (hPerm : Meets w P permEmitP (emitPermittedPairSpec w))
    (hBq : ∀ d, Meets w P bqP (bagQueryRuntimeSpec w C_bq (permittedPairFormula d)))
    (hTrace : Meets w P traceP (traceRimAnswerSpec w)) :
    Meets w P f (findRimSpec w (rimBudget c_dyn C_wt C_bq)) :=
  findRimEntry_meets_aux (rimBudget c_dyn C_wt C_bq) rfl hp hPar hForc hPrep hSq hSweep
    hPostWt hPerm hBq hTrace

/-! ## Part 5: Collision-free module linking and `findRimContract_of_contracts` -/

@[expose] public section

/-- Combined standard + preprocessing module (`arrayMod`, `incMod`, `simpleShadowMod`, `bfsMod`,
`sweepPrepMod`), sharing `prefixSums` inside the `"std:"` namespace. -/
def rimStdPrepMod : Module String :=
  ⟨arrayMod.procs ++ incMod.procs ++ simpleShadowMod.procs ++ bfsMod.procs ++ sweepPrepMod.procs⟩

/-- Top-level `FindRim` driver procedures (`rimPrep`, `rimPostWidth`, `findRimEntry`). -/
def rimDriverMod (wtEntry bqEntry : String) : Module String :=
  ⟨[("rimPrep", fun idx =>
      rimPrep (idx "std:buildRimAug") (idx "std:incBuild") (idx "std:simpleShadow")
        (idx "std:bfs") (idx "std:revDistOrder") (idx "std:computeLastPos")),
    ("rimPostWidth", fun idx =>
      rimPostWidth (idx "post:extractResidual") (idx "std:incBuild") (idx "std:simpleShadow")
        (idx ("wt:" ++ wtEntry)) (idx "post:extendTreeDecomp") (idx "post:buildRimQuery")),
    ("findRimEntry", fun idx =>
      findRimEntry (idx "rimParamProc") (idx "uncappedForcingBound") (idx "rimPrep")
        (idx "sqe:emitSquareGridDyn") (idx "clearingSweep") (idx "rimPostWidth")
        (idx "pe:emitPermittedPair") (idx ("bq:" ++ bqEntry)) (idx "post:traceRimAnswer"))]⟩

/-- Complete deterministic Word-RAM module for `FindRim`, parameterized by the sub-modules and
entry-point names of `DynMSO2Contract`, `WidthTestContract`, and `BagQueryContract`. -/
def findRimMod
    (m_dyn : Module String) (dynInit dynAdd dynDel dynFlip dynQuery dynFits : String)
    (m_wt : Module String) (wtEntry wtFits : String)
    (m_bq : Module String) (bqEntry bqFits : String) : Module String :=
  ⟨(rimDriverMod wtEntry bqEntry).procs ++
   (sweepLoopMod ("dyn:" ++ dynInit) ("dyn:" ++ dynAdd) ("dyn:" ++ dynDel)
      ("dyn:" ++ dynFlip) ("dyn:" ++ dynQuery)).procs ++
   (rimFitsMod "sqe:emitSquareGridDyn" "pe:emitPermittedPair"
      ("dyn:" ++ dynFits) ("wt:" ++ wtFits) ("bq:" ++ bqFits)).procs ++
   (renameModule ("dyn:" ++ ·) m_dyn).procs ++
   (renameModule ("wt:" ++ ·) m_wt).procs ++
   (renameModule ("bq:" ++ ·) m_bq).procs ++
   (renameModule ("std:" ++ ·) rimStdPrepMod).procs ++
   (renameModule ("sqe:" ++ ·) squareEmitMod).procs ++
   (renameModule ("pe:" ++ ·) permittedEmitMod).procs ++
   (renameModule ("post:" ++ ·) rimPostMod).procs⟩

end

private theorem prefix_injective (pfx : String) : Function.Injective (pfx ++ ·) := by
  intro x y h
  have hl := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at hl
  exact String.toList_inj.mp (List.append_cancel_left hl)

private theorem prefix_disjoint {p1 p2 : String}
    (hne : ∀ a b : String, p1 ++ a ≠ p2 ++ b)
    {m1 m2 : Module String} :
    ∀ x ∈ (renameModule (p1 ++ ·) m1).names, ∀ y ∈ (renameModule (p2 ++ ·) m2).names, x ≠ y := by
  intro x hx y hy
  rw [renameModule_names] at hx hy
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
  exact hne a b

private theorem no_colon_ne_prefix {s pfx : String} (hs : ':' ∉ s.toList) (hp : ':' ∈ pfx.toList)
    (b : String) : s ≠ pfx ++ b := by
  intro heq
  have hl := congrArg String.toList heq
  rw [String.toList_append] at hl
  exact hs (hl ▸ List.mem_append_left _ hp)

private theorem rimStdPrepMod_noRand : rimStdPrepMod.NoRand := by
  intro q hq idx
  simp only [rimStdPrepMod, List.mem_append] at hq
  rcases hq with (((hq | hq) | hq) | hq) | hq
  · simp only [arrayMod, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wram_no_rand
  · exact incMod_noRand q hq idx
  · exact simpleShadowMod_noRand q hq idx
  · simp only [bfsMod, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> wram_no_rand
  · exact sweepPrepMod_noRand q hq idx

private theorem rimStdPrepMod_names_nodup : rimStdPrepMod.names.Nodup := by
  change (["copy", "copyDown", "fill", "equal", "reverse", "sum", "argmax", "prefixSums",
    "copySlice", "incCount", "incFill", "incBuild", "shadowScan", "simpleShadow",
    "bfsScan", "bfs", "buildRimAug", "revDistOrder", "computeLastPos"] : List String).Nodup
  decide

private theorem rimDriverMod_noRand (wtEntry bqEntry : String) :
    (rimDriverMod wtEntry bqEntry).NoRand := by
  unfold rimDriverMod; wram_no_rand

private theorem findRimMod_noRand
    {m_dyn m_wt m_bq : Module String}
    (hdyn : m_dyn.NoRand) (hwt : m_wt.NoRand) (hbq : m_bq.NoRand)
    (dynInit dynAdd dynDel dynFlip dynQuery dynFits wtEntry wtFits bqEntry bqFits : String) :
    (findRimMod m_dyn dynInit dynAdd dynDel dynFlip dynQuery dynFits
      m_wt wtEntry wtFits m_bq bqEntry bqFits).NoRand := by
  intro q hq idx
  simp only [findRimMod, List.mem_append] at hq
  rcases hq with ((((((((hq | hq) | hq) | hq) | hq) | hq) | hq) | hq) | hq) | hq
  · exact rimDriverMod_noRand wtEntry bqEntry q hq idx
  · exact sweepLoopMod_noRand _ _ _ _ _ q hq idx
  · exact rimFitsMod_noRand _ _ _ _ _ q hq idx
  · exact renameModule_noRand _ hdyn q hq idx
  · exact renameModule_noRand _ hwt q hq idx
  · exact renameModule_noRand _ hbq q hq idx
  · exact renameModule_noRand _ rimStdPrepMod_noRand q hq idx
  · exact renameModule_noRand _ squareEmitMod_noRand q hq idx
  · exact renameModule_noRand _ permittedEmitMod_noRand q hq idx
  · exact renameModule_noRand _ rimPostMod_noRand q hq idx

private theorem prefix_ne_of_first_two {p1 p2 : String}
    (h : p1.toList.take 2 ≠ p2.toList.take 2) (h1 : 2 ≤ p1.toList.length) (h2 : 2 ≤ p2.toList.length)
    (a b : String) : p1 ++ a ≠ p2 ++ b := by
  intro heq
  have hl := congrArg (fun s => s.toList.take 2) heq
  rw [String.toList_append, String.toList_append, List.take_append_of_le_length h1,
      List.take_append_of_le_length h2] at hl
  exact h hl

private theorem findRimMod_names_nodup
    {m_dyn m_wt m_bq : Module String}
    (hdyn : m_dyn.names.Nodup) (hwt : m_wt.names.Nodup) (hbq : m_bq.names.Nodup)
    (dynInit dynAdd dynDel dynFlip dynQuery dynFits wtEntry wtFits bqEntry bqFits : String) :
    (findRimMod m_dyn dynInit dynAdd dynDel dynFlip dynQuery dynFits
      m_wt wtEntry wtFits m_bq bqEntry bqFits).names.Nodup := by
  let topNames : List String :=
    ["rimPrep", "rimPostWidth", "findRimEntry",
     "sweepDelete", "sweepExpose", "clearingSweep",
     "rimParamProc", "uncappedMulPow", "uncappedForcingBound",
     "forcingMulPow", "cappedForcingBound", "findRimFits"]
  have htop_nd : topNames.Nodup := by decide
  have htop_nc : ∀ s ∈ topNames, ':' ∉ s.toList := by decide
  have hdyn_nd := renameModule_names_nodup (prefix_injective "dyn:") hdyn
  have hwt_nd := renameModule_names_nodup (prefix_injective "wt:") hwt
  have hbq_nd := renameModule_names_nodup (prefix_injective "bq:") hbq
  have hstd_nd := renameModule_names_nodup (prefix_injective "std:") rimStdPrepMod_names_nodup
  have hsqe_nd := renameModule_names_nodup (prefix_injective "sqe:") squareEmitMod_names_nodup
  have hpe_nd := renameModule_names_nodup (prefix_injective "pe:") permittedEmitMod_names_nodup
  have hpost_nd := renameModule_names_nodup (prefix_injective "post:") rimPostMod_names_nodup
  have hmap_eq : (findRimMod m_dyn dynInit dynAdd dynDel dynFlip dynQuery dynFits
      m_wt wtEntry wtFits m_bq bqEntry bqFits).names =
      topNames ++
      (renameModule ("dyn:" ++ ·) m_dyn).names ++
      (renameModule ("wt:" ++ ·) m_wt).names ++
      (renameModule ("bq:" ++ ·) m_bq).names ++
      (renameModule ("std:" ++ ·) rimStdPrepMod).names ++
      (renameModule ("sqe:" ++ ·) squareEmitMod).names ++
      (renameModule ("pe:" ++ ·) permittedEmitMod).names ++
      (renameModule ("post:" ++ ·) rimPostMod).names := by
    simp [findRimMod, Module.names, rimDriverMod, sweepLoopMod, rimFitsMod, topNames, List.append_assoc]
  rw [hmap_eq]
  -- Pairwise disjointness via `List.nodup_append`
  have hdisj_top : ∀ (pfx : String) (_ : ':' ∈ pfx.toList) (m : Module String),
      ∀ x ∈ topNames, ∀ y ∈ (renameModule (pfx ++ ·) m).names, x ≠ y := by
    intro pfx hp m x hx y hy
    rw [renameModule_names] at hy
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    exact no_colon_ne_prefix (htop_nc x hx) hp b
  have hdisj_pfx : ∀ (p1 p2 : String) (_ : p1.toList.take 2 ≠ p2.toList.take 2)
      (_ : 2 ≤ p1.toList.length) (_ : 2 ≤ p2.toList.length) (m1 m2 : Module String),
      ∀ x ∈ (renameModule (p1 ++ ·) m1).names, ∀ y ∈ (renameModule (p2 ++ ·) m2).names, x ≠ y := by
    intro p1 p2 hne h1 h2 m1 m2
    exact prefix_disjoint (prefix_ne_of_first_two hne h1 h2)
  repeat rw [List.nodup_append]
  refine ⟨⟨⟨⟨⟨⟨⟨htop_nd, hdyn_nd, hdisj_top "dyn:" (by decide) _⟩,
      hwt_nd, fun x hx y hy => by
        rcases List.mem_append.mp hx with hx | hx
        · exact hdisj_top "wt:" (by decide) _ x hx y hy
        · exact hdisj_pfx "dyn:" "wt:" (by decide) (by decide) (by decide) _ _ x hx y hy⟩,
      hbq_nd, fun x hx y hy => by
        rcases List.mem_append.mp hx with hx | hx
        · rcases List.mem_append.mp hx with hx | hx
          · exact hdisj_top "bq:" (by decide) _ x hx y hy
          · exact hdisj_pfx "dyn:" "bq:" (by decide) (by decide) (by decide) _ _ x hx y hy
        · exact hdisj_pfx "wt:" "bq:" (by decide) (by decide) (by decide) _ _ x hx y hy⟩,
      hstd_nd, fun x hx y hy => by
        rcases List.mem_append.mp hx with hx | hx
        · rcases List.mem_append.mp hx with hx | hx
          · rcases List.mem_append.mp hx with hx | hx
            · exact hdisj_top "std:" (by decide) _ x hx y hy
            · exact hdisj_pfx "dyn:" "std:" (by decide) (by decide) (by decide) _ _ x hx y hy
          · exact hdisj_pfx "wt:" "std:" (by decide) (by decide) (by decide) _ _ x hx y hy
        · exact hdisj_pfx "bq:" "std:" (by decide) (by decide) (by decide) _ _ x hx y hy⟩,
      hsqe_nd, fun x hx y hy => by
        rcases List.mem_append.mp hx with hx | hx
        · rcases List.mem_append.mp hx with hx | hx
          · rcases List.mem_append.mp hx with hx | hx
            · rcases List.mem_append.mp hx with hx | hx
              · exact hdisj_top "sqe:" (by decide) _ x hx y hy
              · exact hdisj_pfx "dyn:" "sqe:" (by decide) (by decide) (by decide) _ _ x hx y hy
            · exact hdisj_pfx "wt:" "sqe:" (by decide) (by decide) (by decide) _ _ x hx y hy
          · exact hdisj_pfx "bq:" "sqe:" (by decide) (by decide) (by decide) _ _ x hx y hy
        · exact hdisj_pfx "std:" "sqe:" (by decide) (by decide) (by decide) _ _ x hx y hy⟩,
      hpe_nd, fun x hx y hy => by
        rcases List.mem_append.mp hx with hx | hx
        · rcases List.mem_append.mp hx with hx | hx
          · rcases List.mem_append.mp hx with hx | hx
            · rcases List.mem_append.mp hx with hx | hx
              · rcases List.mem_append.mp hx with hx | hx
                · exact hdisj_top "pe:" (by decide) _ x hx y hy
                · exact hdisj_pfx "dyn:" "pe:" (by decide) (by decide) (by decide) _ _ x hx y hy
              · exact hdisj_pfx "wt:" "pe:" (by decide) (by decide) (by decide) _ _ x hx y hy
            · exact hdisj_pfx "bq:" "pe:" (by decide) (by decide) (by decide) _ _ x hx y hy
          · exact hdisj_pfx "std:" "pe:" (by decide) (by decide) (by decide) _ _ x hx y hy
        · exact hdisj_pfx "sqe:" "pe:" (by decide) (by decide) (by decide) _ _ x hx y hy⟩,
      hpost_nd, fun x hx y hy => by
        rcases List.mem_append.mp hx with hx | hx
        · rcases List.mem_append.mp hx with hx | hx
          · rcases List.mem_append.mp hx with hx | hx
            · rcases List.mem_append.mp hx with hx | hx
              · rcases List.mem_append.mp hx with hx | hx
                · rcases List.mem_append.mp hx with hx | hx
                  · exact hdisj_top "post:" (by decide) _ x hx y hy
                  · exact hdisj_pfx "dyn:" "post:" (by decide) (by decide) (by decide) _ _ x hx y hy
                · exact hdisj_pfx "wt:" "post:" (by decide) (by decide) (by decide) _ _ x hx y hy
              · exact hdisj_pfx "bq:" "post:" (by decide) (by decide) (by decide) _ _ x hx y hy
            · exact hdisj_pfx "std:" "post:" (by decide) (by decide) (by decide) _ _ x hx y hy
          · exact hdisj_pfx "sqe:" "post:" (by decide) (by decide) (by decide) _ _ x hx y hy
        · exact hdisj_pfx "pe:" "post:" (by decide) (by decide) (by decide) _ _ x hx y hy⟩

/-- **Theorem 9.1 (Finding a vortex boundary, Section 9; Section 2,
"Module contracts"):** given the module contracts of the dynamic
bounded-treewidth MSO₂ structure (`DynMSO2Contract`), the linear-time width test
(`WidthTestContract`), and the bounded-width MSO₂ witness query (`BagQueryContract`), constructs
one deterministic Word-RAM module satisfying `FindRimContract`. -/
public theorem findRimContract_of_contracts :
    DynMSO2Contract → WidthTestContract → BagQueryContract → FindRimContract := by
  rintro hDynC hWtC hBqC
  obtain ⟨c_dyn, θ_dyn, e_dyn, d_dyn, dT_dyn, T_dyn, hc_dyn, hθ_dyn, hT_dyn, hT_dyn_poly, hbd_dyn,
    m_dyn, dynInit, dynAdd, dynDel, dynFlip, dynQuery, dynFits,
    hnr_dyn, hnd_dyn, _, _, _, _, _, _, hmeets_dyn⟩ := hDynC
  obtain ⟨C_wt, θ_wt, e_wt, d_wt, dT_wt, T_wt, hC_wt, hθ_wt, hT_wt, hT_wt_poly, hbd_wt,
    m_wt, wtEntry, wtFits, hnr_wt, hnd_wt, _, _, hmeets_wt⟩ := hWtC
  obtain ⟨C_bq, θ_bq, e_bq, d_bq, dT_bq, T_bq, hC_bq, hθ_bq, hT_bq, hT_bq_poly, hbd_bq,
    m_bq, bqEntry, bqFits, hnr_bq, hnd_bq, _, _, hmeets_bq⟩ := hBqC
  refine ⟨rimBudget c_dyn C_wt C_bq,
    rimThreshold θ_dyn θ_wt θ_bq,
    rimBudgetExp e_dyn e_wt e_bq,
    rimFitsDegree d_dyn d_wt d_bq,
    rimFitsDegree dT_dyn dT_wt dT_bq + 2,
    rimFitsCost T_dyn T_wt T_bq,
    rimBudget_almostLinear hc_dyn hC_wt hC_bq,
    rimThreshold_computable hθ_dyn hθ_wt hθ_bq,
    rimFitsCost_almostLinear hT_dyn hT_wt hT_bq,
    rimFitsCost_le_fitsSpace2 hT_dyn_poly hT_wt_poly hT_bq_poly,
    rimBudget_le_pow hbd_dyn hbd_wt hbd_bq,
    findRimMod m_dyn dynInit dynAdd dynDel dynFlip dynQuery dynFits
      m_wt wtEntry wtFits m_bq bqEntry bqFits,
    "findRimEntry", "findRimFits",
    findRimMod_noRand hnr_dyn hnr_wt hnr_bq
      dynInit dynAdd dynDel dynFlip dynQuery dynFits wtEntry wtFits bqEntry bqFits,
    findRimMod_names_nodup hnd_dyn hnd_wt hnd_bq
      dynInit dynAdd dynDel dynFlip dynQuery dynFits wtEntry wtFits bqEntry bqFits,
    ?_, ?_, ?_⟩
  · simp [findRimMod, rimDriverMod, Module.names]
  · simp [findRimMod, rimFitsMod, Module.names]
  · intro w P idx hPl
    -- Extract `Placed` for every constituent module
    have hPl_drv : (rimDriverMod wtEntry bqEntry).Placed P idx :=
      fun n b hb => hPl n b (by simp [findRimMod, hb])
    have hPl_sw : (sweepLoopMod ("dyn:" ++ dynInit) ("dyn:" ++ dynAdd) ("dyn:" ++ dynDel)
        ("dyn:" ++ dynFlip) ("dyn:" ++ dynQuery)).Placed P idx :=
      fun n b hb => hPl n b (by simp [findRimMod, hb])
    have hPl_fits : (rimFitsMod "sqe:emitSquareGridDyn" "pe:emitPermittedPair"
        ("dyn:" ++ dynFits) ("wt:" ++ wtFits) ("bq:" ++ bqFits)).Placed P idx :=
      fun n b hb => hPl n b (by simp [findRimMod, hb])
    have hPl_dyn : m_dyn.Placed P (idx ∘ ("dyn:" ++ ·)) :=
      placed_of_renameModule (fun n b hb => hPl n b (by simp [findRimMod, hb]))
    have hPl_wt : m_wt.Placed P (idx ∘ ("wt:" ++ ·)) :=
      placed_of_renameModule (fun n b hb => hPl n b (by simp [findRimMod, hb]))
    have hPl_bq : m_bq.Placed P (idx ∘ ("bq:" ++ ·)) :=
      placed_of_renameModule (fun n b hb => hPl n b (by simp [findRimMod, hb]))
    have hPl_std : rimStdPrepMod.Placed P (idx ∘ ("std:" ++ ·)) :=
      placed_of_renameModule (fun n b hb => hPl n b (by simp [findRimMod, hb]))
    have hPl_sqe : squareEmitMod.Placed P (idx ∘ ("sqe:" ++ ·)) :=
      placed_of_renameModule (fun n b hb => hPl n b (by simp [findRimMod, hb]))
    have hPl_pe : permittedEmitMod.Placed P (idx ∘ ("pe:" ++ ·)) :=
      placed_of_renameModule (fun n b hb => hPl n b (by simp [findRimMod, hb]))
    have hPl_post : rimPostMod.Placed P (idx ∘ ("post:" ++ ·)) :=
      placed_of_renameModule (fun n b hb => hPl n b (by simp [findRimMod, hb]))
    -- Unpack contract specs
    obtain ⟨hDyn_ops, hDyn_fits⟩ := hmeets_dyn w P (idx ∘ ("dyn:" ++ ·)) hPl_dyn
    obtain ⟨hWt_entry, hWt_fits⟩ := hmeets_wt w P (idx ∘ ("wt:" ++ ·)) hPl_wt
    obtain ⟨hBq_entry, hBq_fits⟩ := hmeets_bq w P (idx ∘ ("bq:" ++ ·)) hPl_bq
    -- Unpack standard + emitter + post-sweep modules
    have hPl_arr : arrayMod.Placed P (idx ∘ ("std:" ++ ·)) :=
      fun n b hb => hPl_std n b (by simp [rimStdPrepMod, hb])
    have hPl_inc : incMod.Placed P (idx ∘ ("std:" ++ ·)) :=
      fun n b hb => hPl_std n b (by simp [rimStdPrepMod, hb])
    have hPl_sh : simpleShadowMod.Placed P (idx ∘ ("std:" ++ ·)) :=
      fun n b hb => hPl_std n b (by simp [rimStdPrepMod, hb])
    have hPl_bfs : bfsMod.Placed P (idx ∘ ("std:" ++ ·)) :=
      fun n b hb => hPl_std n b (by simp [rimStdPrepMod, hb])
    have hPl_swp : sweepPrepMod.Placed P (idx ∘ ("std:" ++ ·)) :=
      fun n b hb => hPl_std n b (by simp [rimStdPrepMod, hb])
    obtain ⟨hAug, hRev, hLP⟩ := sweepPrepMod_meets (w := w) hPl_swp hPl_arr
    have hInc : 1 < 2 ^ w → Meets w P (idx "std:incBuild")
        ((incBuildSpec w).withCost fun x _ => incBuildCost x.1.n x.1.m) := fun hw =>
      incBuild_meets hw
        (hPl_inc.get (n := "incBuild") (b := fun j => incBuild (j "incCount") (j "prefixSums") (j "incFill"))
          (by simp [incMod]))
        (incCount_meets hw (hPl_inc.get (n := "incCount") (b := fun _ => incCount) (by simp [incMod])))
        (prefixSums_meets (arrayMod_get hPl_arr (by simp [arrayMod])))
        (incFill_meets hw (hPl_inc.get (n := "incFill") (b := fun _ => incFill) (by simp [incMod])))
    have hShad : 1 < 2 ^ w → Meets w P (idx "std:simpleShadow")
        ((simpleShadowSpec w).withCost fun x _ => simpleShadowCost x.1.n x.1.m) := fun hw =>
      simpleShadow_meets hw
        (hPl_sh.get (n := "simpleShadow") (b := fun j => simpleShadow (j "shadowScan"))
          (by simp [simpleShadowMod]))
        (shadowScan_meets hw (hPl_sh.get (n := "shadowScan") (b := fun _ => shadowScan)
          (by simp [simpleShadowMod])))
    have hBfs : Meets w P (idx "std:bfs") ((bfsSpec w).withCost fun x _ => bfsCost x.1 (start x.2.1 x.1)) :=
      bfs_meets
        (hPl_bfs.get (n := "bfs") (b := fun j => bfs (j "bfsScan")) (by simp [bfsMod]))
        (bfsScan_meets (hPl_bfs.get (n := "bfsScan") (b := fun _ => bfsScan) (by simp [bfsMod])))
    have hSq := squareEmitMod_meets (w := w) hPl_sqe
    have hPerm := permittedEmitMod_meets (w := w) hPl_pe
    obtain ⟨hExt, hTd, hBQ, hTrace⟩ := rimPostMod_meets (w := w) hPl_post
    obtain ⟨hPar, hForc, hFits⟩ := rimFitsMod_meets hPl_fits hSq hPerm hDyn_fits hWt_fits hBq_fits
    -- Assemble `rimPrep`, `clearingSweep`, `rimPostWidth`, and `findRimEntry`
    have hPrep : ∀ d b, Meets w P (idx "rimPrep") (rimPrepSpec w d b) := fun d b =>
      rimPrep_meets
        (hPl_drv.get (n := "rimPrep") (b := fun j =>
          rimPrep (j "std:buildRimAug") (j "std:incBuild") (j "std:simpleShadow")
            (j "std:bfs") (j "std:revDistOrder") (j "std:computeLastPos")) (by simp [rimDriverMod]))
        hAug hInc hShad hBfs hRev hLP
    have hSweep : ∀ d b, Meets w P (idx "clearingSweep") (clearingSweepSpec w d b
        (c_dyn (rimKDyn d b, 1, (squareGridDynFormula (rimParam d b)).encode))) := fun d b => by
      obtain ⟨Rep, _, hRep_blk, hI, hA, hD, hF, hQ⟩ :=
        hDyn_ops (rimKDyn d b) 1 (squareGridDynFormula (rimParam d b))
          (squareGridDynFormula_isOneFreeVertex (rimParam d b))
      exact sweepLoopMod_meets hRep_blk hPl_sw hI hA hD hF hQ
    have hPostWt : Meets w P (idx "rimPostWidth") (rimPostWidthSpec w C_wt) :=
      rimPostWidth_meets
        (hPl_drv.get (n := "rimPostWidth") (b := fun j =>
          rimPostWidth (j "post:extractResidual") (j "std:incBuild") (j "std:simpleShadow")
            (j ("wt:" ++ wtEntry)) (j "post:extendTreeDecomp") (j "post:buildRimQuery"))
          (by simp [rimDriverMod]))
        hExt hInc hShad hWt_entry hTd hBQ
    have hEntry := findRimEntry_meets
      (hPl_drv.get (n := "findRimEntry") (b := fun j =>
        findRimEntry (j "rimParamProc") (j "uncappedForcingBound") (j "rimPrep")
          (j "sqe:emitSquareGridDyn") (j "clearingSweep") (j "rimPostWidth")
          (j "pe:emitPermittedPair") (j ("bq:" ++ bqEntry)) (j "post:traceRimAnswer"))
        (by simp [rimDriverMod]))
      hPar hForc hPrep hSq hSweep hPostWt hPerm (fun d => hBq_entry 7 4 1 2 (permittedPairFormula d)) hTrace
    exact ⟨hEntry, hFits⟩

end MinorDecomp
