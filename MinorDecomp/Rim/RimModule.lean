module

public import MinorDecomp.Rim.RimPhases
public import MinorDecomp.Rim.RimFits
import WordRAM.Module
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.BlockLayout
import MinorDecomp.Wram.PackAtom
import MinorDecomp.Wram.LinkAuto
import MinorDecomp.Wram.StdLink
import MinorDecomp.Wram.FastArithHook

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
    (kMissP prepP sqEmitP sweepP postWtP permEmitP bqP traceP : ℕ)
    (d, b, a, sLen, h) {
  -- 1. Compute `kMiss, kDyn, kBq, nJ`
  hp0 := kMissP(d, b, h + 2)
  kMiss := mem[h + 2]
  kDyn := kMiss + 1
  kBq := 3 * (kDyn + 1)
  nJ := mem[a]
  -- 2. Phase A (`rimPrep`)
  hpA := prepP(a, hp0)
  f0Ptr := mem[hp0]
  oS := mem[hp0 + 1]
  nbS := mem[hp0 + 2]
  ordPtr := mem[hp0 + 3]
  lastPosPtr := mem[hp0 + 4]
  n0 := mem[hp0 + 5]
  m0 := mem[hp0 + 6]
  -- 3. Emit `squareGridDynFormula (rimParam d b)`
  hpPhi1 := sqEmitP(d, b, hpA)
  phi1Ptr := mem[hpA]
  phi1Len := mem[hpA + 1]
  -- 4. Clearing sweep
  hpSw := sweepP(oS, nbS, ordPtr, lastPosPtr, n0, kDyn, phi1Ptr, phi1Len, hpPhi1)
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
  hpPhi2 := permEmitP(d, b, hpB)
  phi2Ptr := mem[hpB]
  phi2Len := mem[hpB + 1]
  -- 7. Reserve witness buffer and call `BagQuery`
  mL := mSurv + nJ
  bqOutSz := 5 + (nJ + 2) + mL + mL
  bqHp := hpPhi2 + bqOutSz
  hpBq := bqP(kBq, phi2Ptr, phi2Len, nJ + 2, mL, eAddr, vlAddr, elAddr, kBags, boAddr, beAddr, teAddr, hpPhi2, bqHp)
  -- 8. Retrace boundary cycle and write `(outPtr, outLen)` header
  outLen := traceP(f0Ptr, origAddr, hpPhi2, nJ, hpBq)
  outPtr := hpBq + 5 * nJ
  mem[h] := outPtr
  mem[h + 1] := outLen
  return hpBq + 8 * nJ + m0 + 4
}

end

private lemma eval2_to_block {hp val v : ℕ} (h1 : hp + 1 ≤ v) :
    (hp ↦ val) * Assn.block (hp + 1) (v - (hp + 1)) ≤ Assn.block hp (v - hp) := by
  calc _ ≤ Assn.block hp 1 * Assn.block (hp + 1) (v - (hp + 1)) :=
        Assn.mul_le_mul_of_le (pts_le_block _ _) le_rfl
    _ = Assn.block hp (v - hp) := block_merge_le rfl h1

private lemma emitList2_to_block {hp outPtr v : ℕ} {xs : List ℕ}
    (h1 : hp + 2 ≤ outPtr) (h2 : outPtr + xs.length ≤ v) :
    (hp ↦ outPtr) * (hp + 1 ↦ xs.length) *
      Assn.block (hp + 2) (outPtr - (hp + 2)) *
      Assn.list outPtr xs *
      Assn.block (outPtr + xs.length) (v - (outPtr + xs.length)) ≤
    Assn.block hp (v - hp) := by
  have hhdr : (hp ↦ outPtr) * (hp + 1 ↦ xs.length) ≤ Assn.block hp 2 := by
    calc _ ≤ Assn.block hp 1 * Assn.block (hp + 1) 1 :=
          Assn.mul_le_mul_of_le (pts_le_block _ _) (pts_le_block _ _)
      _ = Assn.block hp 2 := by simp only [block_merge_len]
  have hxs : Assn.list outPtr xs ≤ Assn.block outPtr ((outPtr + xs.length) - outPtr) := by
    rw [Nat.add_sub_cancel_left]; exact Assn.list_le_block rfl
  calc _ ≤ Assn.block hp 2 * Assn.block (hp + 2) (outPtr - (hp + 2)) *
        Assn.block outPtr ((outPtr + xs.length) - outPtr) *
        Assn.block (outPtr + xs.length) (v - (outPtr + xs.length)) :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le hhdr le_rfl) hxs) le_rfl
    _ = Assn.block hp (v - hp) := by
      rw [block_merge_le rfl h1,
          block_merge2 (le_trans (Nat.le_add_right _ _) h1) (Nat.le_add_right _ _),
          block_merge2 (le_trans (le_trans (Nat.le_add_right _ _) h1) (Nat.le_add_right _ _)) h2]

private lemma rimParamOverhead_bounds (T_km T_sq T_perm : ℕ × ℕ → ℕ) (d b : ℕ) :
    let k_dyn := rimKDyn d b
    let k_bq := rimKBq d b
    rimKMiss d b ≤ k_bq ∧
    k_dyn ≤ k_bq ∧
    k_bq ≤ rimParamOverhead T_km T_sq T_perm d b ∧
    T_km (d, b) + T_sq (d, b) + T_perm (d, b) + 5000 ≤ rimParamOverhead T_km T_sq T_perm d b := by
  intro k_dyn k_bq
  have hkm : rimKMiss d b ≤ k_bq := by unfold k_bq rimKBq widthTestBound rimKDyn; wr_omega
  have hkd : k_dyn ≤ k_bq := by unfold k_bq rimKBq widthTestBound; wr_omega
  unfold rimParamOverhead
  exact ⟨hkm, hkd, by wr_omega, by wr_omega⟩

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

private lemma hdr7_le_block (h v0 v1 v2 v3 v4 v5 v6 : ℕ) :
    (h ↦ v0) * (h + 1 ↦ v1) * (h + 2 ↦ v2) * (h + 3 ↦ v3) *
    (h + 4 ↦ v4) * (h + 5 ↦ v5) * (h + 6 ↦ v6) ≤ Assn.block h 7 := by
  calc _ ≤ Assn.block h 1 * Assn.block (h + 1) 1 * Assn.block (h + 2) 1 *
        Assn.block (h + 3) 1 * Assn.block (h + 4) 1 * Assn.block (h + 5) 1 *
        Assn.block (h + 6) 1 :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le (pts_le_block _ _) (pts_le_block _ _))
          (pts_le_block _ _)) (pts_le_block _ _)) (pts_le_block _ _))
        (pts_le_block _ _)) (pts_le_block _ _)
    _ = Assn.block h 7 := by simp only [block_merge_len]

private lemma hdr9_le_block (h v0 v1 v2 v3 v4 v5 v6 v7 v8 : ℕ) :
    (h ↦ v0) * (h + 1 ↦ v1) * (h + 2 ↦ v2) * (h + 3 ↦ v3) *
    (h + 4 ↦ v4) * (h + 5 ↦ v5) * (h + 6 ↦ v6) * (h + 7 ↦ v7) * (h + 8 ↦ v8) ≤
    Assn.block h 9 := by
  calc _ ≤ Assn.block h 1 * Assn.block (h + 1) 1 * Assn.block (h + 2) 1 *
        Assn.block (h + 3) 1 * Assn.block (h + 4) 1 * Assn.block (h + 5) 1 *
        Assn.block (h + 6) 1 * Assn.block (h + 7) 1 * Assn.block (h + 8) 1 :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (pts_le_block _ _) (pts_le_block _ _))
            (pts_le_block _ _)) (pts_le_block _ _)) (pts_le_block _ _)) (pts_le_block _ _))
        (pts_le_block _ _)) (pts_le_block _ _)) (pts_le_block _ _)
    _ = Assn.block h 9 := by simp only [block_merge_len]

private lemma rimPrep_tail_block
    {f0Ptr oS nbS ordPtr lastPosPtr endA endPhi1 endSw : ℕ} {F₀ F₀_simp : Graph} {ord lastPos alive : List ℕ}
    (hg2 : f0Ptr + F₀.encode.length ≤ oS) (hg3 : nbS = oS + F₀.n + 1)
    (hg4 : nbS + 2 * F₀_simp.m ≤ ordPtr) (hg5 : ordPtr + F₀.n ≤ lastPosPtr) (hg6 : endA = lastPosPtr + F₀.n)
    (hphi1_lo : endA ≤ endPhi1)
    (hsw_lo : endPhi1 + F₀_simp.n ≤ endSw)
    (hFn : F₀_simp.n = F₀.n) (hFs : F₀_simp.IsValid)
    (hord : ord.length = F₀.n) (hlp : lastPos.length = F₀.n) (hal : alive.length = F₀_simp.n) :
    rimPrepGaps3 f0Ptr oS nbS ordPtr lastPosPtr F₀ F₀_simp *
      Assn.adj oS nbS F₀.n (incNbrList F₀_simp) *
      Assn.list ordPtr ord *
      Assn.list lastPosPtr lastPos *
      Assn.block endA (endPhi1 - endA) *
      Assn.list endPhi1 alive *
      Assn.block (endPhi1 + F₀_simp.n) (endSw - (endPhi1 + F₀_simp.n)) ≤
    Assn.block (f0Ptr + F₀.encode.length) (endSw - (f0Ptr + F₀.encode.length)) := by
  unfold rimPrepGaps3
  have hadj : Assn.adj oS nbS F₀.n (incNbrList F₀_simp) ≤ Assn.block oS (nbS + 2 * F₀_simp.m - oS) := by
    rw [← adj_eq oS nbS F₀.n (incNbrList F₀_simp)]
    have h1 : Assn.list oS (offsets F₀.n (incNbrList F₀_simp)) ≤ Assn.block oS (F₀.n + 1) :=
      Assn.list_le_block (length_offsets F₀.n (incNbrList F₀_simp))
    have h2 : Assn.list nbS (targets F₀.n (incNbrList F₀_simp)) ≤ Assn.block nbS (2 * F₀_simp.m) :=
      Assn.list_le_block (by rw [← hFn, length_targets_incNbrList hFs]; omega)
    calc _ ≤ Assn.block oS (F₀.n + 1) * Assn.block nbS (2 * F₀_simp.m) := Assn.mul_le_mul_of_le h1 h2
      _ = Assn.block oS (nbS + 2 * F₀_simp.m - oS) := by
        rw [hg3, Nat.add_assoc, ← Assn.block_add]; congr 1; omega
  have hordB : Assn.list ordPtr ord ≤ Assn.block ordPtr (ordPtr + F₀.n - ordPtr) := by
    rw [Nat.add_sub_cancel_left]; exact Assn.list_le_block hord
  have hlpB : Assn.list lastPosPtr lastPos ≤ Assn.block lastPosPtr (endA - lastPosPtr) := by
    rw [hg6, Nat.add_sub_cancel_left]; exact Assn.list_le_block hlp
  have halB : Assn.list endPhi1 alive ≤
      Assn.block endPhi1 ((endPhi1 + F₀_simp.n) - endPhi1) := by
    rw [Nat.add_sub_cancel_left]; exact Assn.list_le_block hal
  have h_os_le : oS ≤ nbS + 2 * F₀_simp.m := by omega
  calc _ = Assn.block (f0Ptr + F₀.encode.length) (oS - (f0Ptr + F₀.encode.length)) *
            Assn.adj oS nbS F₀.n (incNbrList F₀_simp) *
            Assn.block (nbS + 2 * F₀_simp.m) (ordPtr - (nbS + 2 * F₀_simp.m)) *
            Assn.list ordPtr ord *
            Assn.block (ordPtr + F₀.n) (lastPosPtr - (ordPtr + F₀.n)) *
            Assn.list lastPosPtr lastPos *
            Assn.block endA (endPhi1 - endA) *
            Assn.list endPhi1 alive *
            Assn.block (endPhi1 + F₀_simp.n) (endSw - (endPhi1 + F₀_simp.n)) := by ac_rfl
    _ ≤ Assn.block (f0Ptr + F₀.encode.length) (oS - (f0Ptr + F₀.encode.length)) *
        Assn.block oS (nbS + 2 * F₀_simp.m - oS) *
        Assn.block (nbS + 2 * F₀_simp.m) (ordPtr - (nbS + 2 * F₀_simp.m)) *
        Assn.block ordPtr (ordPtr + F₀.n - ordPtr) *
        Assn.block (ordPtr + F₀.n) (lastPosPtr - (ordPtr + F₀.n)) *
        Assn.block lastPosPtr (endA - lastPosPtr) *
        Assn.block endA (endPhi1 - endA) *
        Assn.block endPhi1 ((endPhi1 + F₀_simp.n) - endPhi1) *
        Assn.block (endPhi1 + F₀_simp.n) (endSw - (endPhi1 + F₀_simp.n)) :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hadj) le_rfl) hordB) le_rfl) hlpB)
        le_rfl) halB) le_rfl
    _ = Assn.block (f0Ptr + F₀.encode.length) (endSw - (f0Ptr + F₀.encode.length)) := by
      have h01 := block_merge_sub8
        (a0 := f0Ptr + F₀.encode.length) (a1 := oS) (a2 := nbS + 2 * F₀_simp.m)
        (a3 := ordPtr) (a4 := ordPtr + F₀.n) (a5 := lastPosPtr) (a6 := endA)
        (a7 := endPhi1) (a8 := endPhi1 + F₀_simp.n)
        hg2 h_os_le hg4 (Nat.le_add_right _ _) hg5
        (hg6 ▸ Nat.le_add_right _ _) hphi1_lo (Nat.le_add_right _ _)
      rw [h01]
      exact block_merge2 (by omega) hsw_lo

private def rimPostWidthGaps7 (h boAddr beAddr teAddr eAddr vlAddr elAddr origAddr : ℕ)
    (L : LabelledGraph) (D' : TreeDecomp) : Assn :=
  Assn.block (h + 9) (boAddr - (h + 9)) *
  Assn.block (boAddr + (D'.k + 1)) (beAddr - (boAddr + (D'.k + 1))) *
  Assn.block (beAddr + bagTotalSize D') (teAddr - (beAddr + bagTotalSize D')) *
  Assn.block (teAddr + 2 * D'.treeEdges.length) (eAddr - (teAddr + 2 * D'.treeEdges.length)) *
  Assn.block (eAddr + 2 * L.graph.m) (vlAddr - (eAddr + 2 * L.graph.m)) *
  Assn.block (vlAddr + L.graph.n) (elAddr - (vlAddr + L.graph.n)) *
  Assn.block (elAddr + L.graph.m) (origAddr - (elAddr + L.graph.m))

private lemma rimPostWidthGapAssn_split
    (h kBags boAddr beAddr teAddr mSurv eAddr vlAddr elAddr origAddr endB : ℕ)
    (L : LabelledGraph) (D' : TreeDecomp) :
    rimPostWidthGapAssn h kBags boAddr beAddr teAddr mSurv eAddr vlAddr elAddr origAddr endB L D' =
      (h ↦ kBags) * (h + 1 ↦ boAddr) * (h + 2 ↦ beAddr) * (h + 3 ↦ teAddr) *
      (h + 4 ↦ mSurv) * (h + 5 ↦ eAddr) * (h + 6 ↦ vlAddr) * (h + 7 ↦ elAddr) * (h + 8 ↦ origAddr) *
      rimPostWidthGaps7 h boAddr beAddr teAddr eAddr vlAddr elAddr origAddr L D' *
      Assn.block (origAddr + mSurv) (endB - (origAddr + mSurv)) *
      ⌜h + 9 ≤ boAddr ∧ boAddr + (D'.k + 1) ≤ beAddr ∧ beAddr + bagTotalSize D' ≤ teAddr ∧
        teAddr + 2 * D'.treeEdges.length ≤ eAddr ∧ eAddr + 2 * L.graph.m ≤ vlAddr ∧
        vlAddr + L.graph.n ≤ elAddr ∧ elAddr + L.graph.m ≤ origAddr ∧ origAddr + mSurv ≤ endB⌝ := by
  unfold rimPostWidthGapAssn rimPostWidthGaps7; ac_rfl

private lemma rimPostWidth_prefix_block
    {h boAddr beAddr teAddr eAddr vlAddr elAddr origAddr : ℕ}
    {L : LabelledGraph} {D' : TreeDecomp}
    (h1 : h + 9 ≤ boAddr) (h2 : boAddr + (D'.k + 1) ≤ beAddr) (h3 : beAddr + bagTotalSize D' ≤ teAddr)
    (h4 : teAddr + 2 * D'.treeEdges.length ≤ eAddr) (h5 : eAddr + 2 * L.graph.m ≤ vlAddr)
    (h6 : vlAddr + L.graph.n ≤ elAddr) (h7 : elAddr + L.graph.m ≤ origAddr)
    (hL_vl : L.vLabel.length = L.graph.n) (hL_el : L.eLabel.length = L.graph.m) :
    Assn.block h 9 *
      rimPostWidthGaps7 h boAddr beAddr teAddr eAddr vlAddr elAddr origAddr L D' *
      bagQueryInputAssn eAddr vlAddr elAddr boAddr beAddr teAddr L D' ≤
    Assn.block h (origAddr - h) := by
  unfold rimPostWidthGaps7 bagQueryInputAssn
  have hbo : Assn.list boAddr (bagOffsets D') ≤ Assn.block boAddr (D'.k + 1) :=
    Assn.list_le_block (length_bagOffsets D')
  have hbe : Assn.list beAddr D'.bags.flatten ≤ Assn.block beAddr (bagTotalSize D') :=
    Assn.list_le_block (length_flatten_bags D')
  have hte : Assn.list teAddr (edgeCells D'.treeEdges) ≤ Assn.block teAddr (2 * D'.treeEdges.length) :=
    Assn.list_le_block (by rw [length_edgeCells]; omega)
  have he : Assn.list eAddr (edgeCells L.graph.edges) ≤ Assn.block eAddr (2 * L.graph.m) :=
    Assn.list_le_block (by rw [length_edgeCells]; change L.graph.m + L.graph.m = 2 * L.graph.m; omega)
  have hvl : Assn.list vlAddr L.vLabel ≤ Assn.block vlAddr L.graph.n := Assn.list_le_block hL_vl
  have hel : Assn.list elAddr L.eLabel ≤ Assn.block elAddr L.graph.m := Assn.list_le_block hL_el
  calc _ = Assn.block h 9 *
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
            Assn.block (elAddr + L.graph.m) (origAddr - (elAddr + L.graph.m)) := by ac_rfl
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
        Assn.block (elAddr + L.graph.m) (origAddr - (elAddr + L.graph.m)) :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
            (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
              (Assn.mul_le_mul_of_le le_rfl le_rfl) hbo) le_rfl) hbe) le_rfl) hte) le_rfl) he)
        le_rfl) hvl) le_rfl) hel) le_rfl
    _ = Assn.block h (origAddr - h) := by
      have p1 : Assn.block h 9 * Assn.block (h + 9) (boAddr - (h + 9)) = Assn.block h (boAddr - h) :=
        block_merge_le rfl h1
      have p2 : Assn.block boAddr (D'.k + 1) * Assn.block (boAddr + (D'.k + 1)) (beAddr - (boAddr + (D'.k + 1))) =
          Assn.block boAddr (beAddr - boAddr) := block_merge_le rfl h2
      have p3 : Assn.block beAddr (bagTotalSize D') * Assn.block (beAddr + bagTotalSize D') (teAddr - (beAddr + bagTotalSize D')) =
          Assn.block beAddr (teAddr - beAddr) := block_merge_le rfl h3
      have p4 : Assn.block teAddr (2 * D'.treeEdges.length) * Assn.block (teAddr + 2 * D'.treeEdges.length) (eAddr - (teAddr + 2 * D'.treeEdges.length)) =
          Assn.block teAddr (eAddr - teAddr) := block_merge_le rfl h4
      have p5 : Assn.block eAddr (2 * L.graph.m) * Assn.block (eAddr + 2 * L.graph.m) (vlAddr - (eAddr + 2 * L.graph.m)) =
          Assn.block eAddr (vlAddr - eAddr) := block_merge_le rfl h5
      have p6 : Assn.block vlAddr L.graph.n * Assn.block (vlAddr + L.graph.n) (elAddr - (vlAddr + L.graph.n)) =
          Assn.block vlAddr (elAddr - vlAddr) := block_merge_le rfl h6
      have p7 : Assn.block elAddr L.graph.m * Assn.block (elAddr + L.graph.m) (origAddr - (elAddr + L.graph.m)) =
          Assn.block elAddr (origAddr - elAddr) := block_merge_le rfl h7
      have q1 : h ≤ boAddr := le_trans (Nat.le_add_right _ _) h1
      have q2 : boAddr ≤ beAddr := le_trans (Nat.le_add_right _ _) h2
      have q3 : beAddr ≤ teAddr := le_trans (Nat.le_add_right _ _) h3
      have q4 : teAddr ≤ eAddr := le_trans (Nat.le_add_right _ _) h4
      have q5 : eAddr ≤ vlAddr := le_trans (Nat.le_add_right _ _) h5
      have q6 : vlAddr ≤ elAddr := le_trans (Nat.le_add_right _ _) h6
      have q7 : elAddr ≤ origAddr := le_trans (Nat.le_add_right _ _) h7
      rw [p1, mul_assoc (Assn.block h (boAddr - h)), p2, block_merge2 q1 q2,
          mul_assoc (Assn.block h (beAddr - h)), p3, block_merge2 (le_trans q1 q2) q3,
          mul_assoc (Assn.block h (teAddr - h)), p4, block_merge2 (le_trans (le_trans q1 q2) q3) q4,
          mul_assoc (Assn.block h (eAddr - h)), p5, block_merge2 (le_trans (le_trans (le_trans q1 q2) q3) q4) q5,
          mul_assoc (Assn.block h (vlAddr - h)), p6, block_merge2 (le_trans (le_trans (le_trans (le_trans q1 q2) q3) q4) q5) q6,
          mul_assoc (Assn.block h (elAddr - h)), p7, block_merge2 (le_trans (le_trans (le_trans (le_trans (le_trans q1 q2) q3) q4) q5) q6) q7]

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

private lemma rim_budget_extract {N ovh swSp swCost wtB bqB bqOut linW T_val h r W tKm tSq tPerm : ℕ}
    (hT : T_val = ovh + swSp + swCost + 2 * wtB + 2 * bqB + bqOut + linW)
    (hlin : linW = 8000 * (N + 1) + 125 * wtB + 5000)
    (hovh : tKm + tSq + tPerm + 5000 ≤ ovh)
    (hhF : h + T_val + r < W) :
    5000 ≤ T_val ∧
    h + T_val < W ∧
    ovh < W ∧
    bqOut < W ∧
    8000 * (N + 1) < W ∧
    2 + tKm + (48 * N + 23) + tSq + swSp + (46 * N + 4 * wtB + 27) + tPerm + bqOut + (1 + bqB) + (11 * N + 4) ≤ T_val := by
  omega

private lemma rim_credits_ok {N ovh swSp swCost wtB bqB bqOut T_val
    tKm tSq tPerm cPrep cSw cPost cBq cTr : ℕ}
    (hT : T_val = ovh + swSp + swCost + 2 * wtB + 2 * bqB + bqOut + (8000 * (N + 1) + 125 * wtB + 5000))
    (hovh : tKm + tSq + tPerm + 5000 ≤ ovh)
    (hprep : cPrep ≤ 2985 * N + 1715) (hsw : cSw ≤ swCost)
    (hpost : cPost ≤ 3140 * N + 121 * wtB + 1300) (hbq : cBq ≤ 1 + bqB)
    (htr : cTr ≤ 800 * N + 500) :
    0 ≤ (T_val : ℤ) - (tKm : ℤ) - (cPrep : ℤ) - (tSq : ℤ) - (cSw : ℤ) -
      (cPost : ℤ) - (tPerm : ℤ) - (cBq : ℤ) - (cTr : ℤ) - 1000 := by
  omega

private lemma rim_after_bq_collapse
    {f0End hpSw boAddr beAddr teAddr eAddr vlAddr elAddr origAddr mSurv hpB hpPhi2 : ℕ}
    {L : LabelledGraph} {D' : TreeDecomp}
    (h0 : f0End ≤ hpSw)
    (h1 : hpSw + 9 ≤ boAddr) (h2 : boAddr + (D'.k + 1) ≤ beAddr) (h3 : beAddr + bagTotalSize D' ≤ teAddr)
    (h4 : teAddr + 2 * D'.treeEdges.length ≤ eAddr) (h5 : eAddr + 2 * L.graph.m ≤ vlAddr)
    (h6 : vlAddr + L.graph.n ≤ elAddr) (h7 : elAddr + L.graph.m ≤ origAddr)
    (h8 : origAddr + mSurv ≤ hpB) (h9 : hpB ≤ hpPhi2)
    (hL_vl : L.vLabel.length = L.graph.n) (hL_el : L.eLabel.length = L.graph.m) :
    Assn.block hpSw 9 *
      Assn.block f0End (hpSw - f0End) *
      rimPostWidthGaps7 hpSw boAddr beAddr teAddr eAddr vlAddr elAddr origAddr L D' *
      Assn.block (origAddr + mSurv) (hpB - (origAddr + mSurv)) *
      bagQueryInputAssn eAddr vlAddr elAddr boAddr beAddr teAddr L D' *
      Assn.block hpB (hpPhi2 - hpB) ≤
    Assn.block f0End (origAddr - f0End) *
      Assn.block (origAddr + mSurv) (hpPhi2 - (origAddr + mSurv)) := by
  have hpre := rimPostWidth_prefix_block h1 h2 h3 h4 h5 h6 h7 hL_vl hL_el
  have hsw_orig : hpSw ≤ origAddr := by
    exact le_trans (Nat.le_add_right _ _) (le_trans h1 (le_trans (Nat.le_add_right _ _)
      (le_trans h2 (le_trans (Nat.le_add_right _ _) (le_trans h3 (le_trans (Nat.le_add_right _ _)
        (le_trans h4 (le_trans (Nat.le_add_right _ _) (le_trans h5 (le_trans (Nat.le_add_right _ _)
          (le_trans h6 (le_trans (Nat.le_add_right _ _) h7))))))))))))
  have hleft : Assn.block f0End (hpSw - f0End) *
      (Assn.block hpSw 9 * rimPostWidthGaps7 hpSw boAddr beAddr teAddr eAddr vlAddr elAddr origAddr L D' *
       bagQueryInputAssn eAddr vlAddr elAddr boAddr beAddr teAddr L D') ≤
      Assn.block f0End (origAddr - f0End) := by
    calc _ ≤ Assn.block f0End (hpSw - f0End) * Assn.block hpSw (origAddr - hpSw) :=
          Assn.mul_le_mul_of_le le_rfl hpre
      _ = Assn.block f0End (origAddr - f0End) := block_merge2 h0 hsw_orig
  have hright : Assn.block (origAddr + mSurv) (hpB - (origAddr + mSurv)) * Assn.block hpB (hpPhi2 - hpB) =
      Assn.block (origAddr + mSurv) (hpPhi2 - (origAddr + mSurv)) :=
    block_merge2 h8 h9
  calc _ = (Assn.block f0End (hpSw - f0End) *
            (Assn.block hpSw 9 * rimPostWidthGaps7 hpSw boAddr beAddr teAddr eAddr vlAddr elAddr origAddr L D' *
             bagQueryInputAssn eAddr vlAddr elAddr boAddr beAddr teAddr L D')) *
           (Assn.block (origAddr + mSurv) (hpB - (origAddr + mSurv)) * Assn.block hpB (hpPhi2 - hpB)) := by ac_rfl
    _ ≤ _ := Assn.mul_le_mul_of_le hleft (le_of_eq hright)

private lemma rim_wtail_bq_collapse {base encLen outSz hit hpBq : ℕ}
    (henc : encLen ≤ outSz) (hlo : base + outSz + 1 ≤ hpBq) :
    Assn.block (base + encLen) (outSz - encLen) * (base + outSz ↦ hit) *
      Assn.block (base + outSz + 1) (hpBq - (base + outSz + 1)) ≤
    Assn.block (base + encLen) (hpBq - (base + encLen)) := by
  have h1 : Assn.block (base + encLen) (outSz - encLen) =
      Assn.block (base + encLen) ((base + outSz) - (base + encLen)) := by
    congr 1; exact (Nat.add_sub_add_left base outSz encLen).symm
  calc _ ≤ Assn.block (base + encLen) ((base + outSz) - (base + encLen)) *
        (Assn.block (base + outSz) 1 * Assn.block (base + outSz + 1) (hpBq - (base + outSz + 1))) := by
        rw [mul_assoc, ← h1]
        exact Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le (pts_le_block _ _) le_rfl)
    _ = _ := by
        rw [block_merge_le rfl hlo]
        exact block_merge2 (Nat.add_le_add_left henc base) (le_trans (Nat.le_add_right _ _) hlo)

private lemma rimPrepSpace_le_48 (jn jm ol : ℕ) (h : ol ≤ jn) :
    rimPrepSpace jn jm ol ≤ 48 * (jn + jm) + 23 := by
  unfold rimPrepSpace; dsimp only; omega

private lemma rimPostWidthSpace_le_46 (jn m0 wtb n : ℕ) (h1 : jn ≤ n) (h2 : m0 ≤ 3 * n) :
    rimPostWidthSpace jn m0 wtb ≤ 46 * n + 4 * wtb + 27 := by
  unfold rimPostWidthSpace; omega

private lemma traceRimSpace_le_11 (jn m0 n : ℕ) (h1 : jn ≤ n) (h2 : m0 ≤ 3 * n) :
    traceRimSpace jn m0 ≤ 11 * n + 4 := by
  unfold traceRimSpace; omega

private lemma rimPrepCost_le_2985 (jn jm ol : ℕ) (h : ol ≤ jn) :
    rimPrepCost jn jm ol ≤ 2985 * (jn + jm) + 1715 := by
  unfold rimPrepCost; dsimp only; omega

private lemma rimPostWidthCost_le_3140 (jn m0 ol wtb n : ℕ) (h1 : jn ≤ n) (h2 : m0 ≤ 3 * n) (h3 : ol ≤ jn) :
    rimPostWidthCost jn m0 ol wtb ≤ 3140 * n + 121 * wtb + 1300 := by
  unfold rimPostWidthCost; omega

private lemma traceRimCost_le_800 (jn m0 n : ℕ) (h1 : jn ≤ n) (h2 : m0 ≤ 3 * n) :
    traceRimCost jn m0 ≤ 800 * n + 500 := by
  unfold traceRimCost; omega

private lemma witnessBound_rim_actual (a b : ℕ) :
    witnessBound 1 2 a b = 5 + a + b + b := by
  unfold witnessBound; omega

private lemma witnessBound_rim_val (n : ℕ) :
    witnessBound 1 2 (n + 2) (4 * n) = 5 + (n + 2) + 8 * n := by
  unfold witnessBound; omega

private lemma bqOut_le_bound (jn sl n : ℕ) (h1 : jn ≤ n) (h2 : sl ≤ 3 * n) :
    5 + (jn + 2) + (sl + jn) + (sl + jn) ≤ 5 + (n + 2) + 8 * n := by
  omega

private lemma f0m_le_3N (jm ol jn : ℕ) (h : ol ≤ jn) : jm + 2 * ol ≤ 3 * (jn + jm) := by omega

private lemma two_m_succ_le_8000 (m n : ℕ) (h : m ≤ 3 * n) : 2 * m + 1 ≤ 8000 * (n + 1) := by omega

set_option maxHeartbeats 400000 in
private theorem findRimEntry_meets_aux {w : ℕ}
    {T_km T_sq T_perm : ℕ × ℕ → ℕ}
    {c_dyn : ℕ × ℕ × List ℕ → ℕ} {C_wt : ℕ → ℕ} {C_bq : ℕ × List ℕ → ℕ}
    (T_rim : ℕ × ℕ → ℕ → ℕ)
    (hT_eq : T_rim = rimBudget T_km T_sq T_perm c_dyn C_wt C_bq)
    {P : Program} {f kMissP prepP sqEmitP sweepP postWtP permEmitP bqP traceP : ℕ}
    (hp : P.procs[f]? = some (findRimEntry kMissP prepP sqEmitP sweepP postWtP permEmitP bqP traceP))
    (hKm : Meets w P kMissP (ceEval2Spec w (fun q => rimKMiss q.1 q.2) T_km))
    (hPrep : ∀ d b, Meets w P prepP (rimPrepSpec w d b))
    (hSq : Meets w P sqEmitP (ceEmitList2Spec w (fun q => (squareGridDynFormula (rimParam q.1 q.2)).encode) T_sq))
    (hSweep : ∀ d b, Meets w P sweepP (clearingSweepSpec w d b
      (c_dyn (rimKDyn d b, 1, (squareGridDynFormula (rimParam d b)).encode))))
    (hPostWt : Meets w P postWtP (rimPostWidthSpec w C_wt))
    (hPerm : Meets w P permEmitP (ceEmitList2Spec w (fun q => (permittedPairFormula q.1).encode) T_perm))
    (hBq : ∀ d, Meets w P bqP (bagQueryRuntimeSpec w C_bq (permittedPairFormula d)))
    (hTrace : Meets w P traceP (traceRimAnswerSpec w)) :
    Meets w P f (findRimSpec w T_rim) := by
  sep_enter ⟨d, b, ⟨J, Ω⟩, r⟩ with hH haF hhF
  wr_set N := (Society.mk J Ω).size
  wr_set F₀ := rimAugGraph J Ω
  obtain ⟨k_miss, hkm_def⟩ : ∃ k, rimKMiss d b = k := ⟨_, rfl⟩
  wr_set k_dyn := k_miss + 1
  have hkd_eq_rim : rimKDyn d b = k_dyn := by unfold rimKDyn; rw [hkm_def]
  wr_set k_bq := 3 * (k_dyn + 1)
  have hkb_eq_rim : rimKBq d b = k_bq := by unfold rimKBq widthTestBound; rw [hkd_eq_rim]
  obtain ⟨φ1, hφ1_raw⟩ : ∃ φ1, (squareGridDynFormula (rimParam d b)).encode = φ1 := ⟨_, rfl⟩
  obtain ⟨φ2, hφ2_def⟩ : ∃ φ2, (permittedPairFormula d).encode = φ2 := ⟨_, rfl⟩
  wr_set c0 := c_dyn (k_dyn, 1, φ1)
  wr_set cwt := C_wt k_dyn
  wr_set cbq := C_bq (k_bq, φ2)
  wr_set wtB := cwt * (4 * N + 2)
  wr_set bqIn := 5 * N + 2 * wtB + 5
  wr_set bqB := cbq * bqIn
  obtain ⟨bqOut, hbqOut_def⟩ : ∃ x, witnessBound 1 2 (N + 2) (4 * N) = x := ⟨_, rfl⟩
  obtain ⟨ovh, hovh_def⟩ : ∃ o, rimParamOverhead T_km T_sq T_perm d b = o := ⟨_, rfl⟩
  obtain ⟨swSp, hswSp_def⟩ : ∃ s, clearingSweepSpace c0 (N + 1) (3 * N) = s := ⟨_, rfl⟩
  obtain ⟨swCost, hswCost_def⟩ : ∃ s, clearingSweepCost c0 (N + 1) (3 * N) = s := ⟨_, rfl⟩
  wr_set linW := 8000 * (N + 1) + 125 * wtB + 5000
  have hlinW_def : linW = 8000 * (N + 1) + 125 * wtB + 5000 := rfl
  have hT_split : T_rim (d, b) N = ovh + swSp + swCost + 2 * wtB + 2 * bqB + bqOut + linW := by
    rw [hT_eq]; unfold rimBudget; dsimp only
    rw [hovh_def, hkd_eq_rim, hkb_eq_rim, hφ1_raw, hφ2_def, hswSp_def, hswCost_def, hbqOut_def]
  obtain ⟨hkm_kbq, hkd_kbq, hkbq_ovh, hovh_sum⟩ := rimParamOverhead_bounds T_km T_sq T_perm d b
  rw [hkm_def] at hkm_kbq
  rw [hkd_eq_rim] at hkd_kbq
  rw [hkb_eq_rim] at hkm_kbq hkd_kbq hkbq_ovh
  rw [hovh_def] at hkbq_ovh hovh_sum
  clear hT_eq
  have hS : (Society.mk J Ω).IsValid := hH.1
  have hOm_le : Ω.length ≤ J.n := sites_length_le_n hS
  have hN_eq : N = J.n + J.m := rfl
  have hJn_le_N : J.n ≤ N := Nat.le_add_right _ _
  have hF0_n : F₀.n = J.n + 1 := rimAugGraph_n J Ω
  have hF0_m : F₀.m = J.m + 2 * Ω.length := by rw [rimAugGraph_m, Nat.two_mul, Nat.add_assoc]
  have hF0m_le : F₀.m ≤ 3 * N := by
    rw [hF0_m, hN_eq]; exact f0m_le_3N J.m Ω.length J.n hOm_le
  have hF0_enc : F₀.encode.length = 2 + 2 * F₀.m := graph_encode_length F₀
  obtain ⟨hT_ge_5000, hT_lt, hovh_lt, hbqOut_lt, h8000N_lt, hT_space_lb⟩ :=
    rim_budget_extract hT_split hlinW_def hovh_sum hhF
  have hW5000 : 5000 < 2 ^ w := lt_of_le_of_lt (le_trans hT_ge_5000 (Nat.le_add_left _ _)) hT_lt
  have hw32 : 32 < 2 ^ w := lt_trans (by decide) hW5000
  have hw1 : 1 < 2 ^ w := lt_trans (by decide) hw32
  have hw2 : 2 < 2 ^ w := lt_trans (by decide) hw32
  have hw3 : 3 < 2 ^ w := lt_trans (by decide) hw32
  have hw4 : 4 < 2 ^ w := lt_trans (by decide) hw32
  have hw5 : 5 < 2 ^ w := lt_trans (by decide) hw32
  have hw6 : 6 < 2 ^ w := lt_trans (by decide) hw32
  have hw7 : 7 < 2 ^ w := lt_trans (by decide) hw32
  have hw8 : 8 < 2 ^ w := lt_trans (by decide) hw32
  have hhp2_lt : h + 2 < 2 ^ w := lt_of_le_of_lt (Nat.add_le_add_left (le_trans (by decide) hT_ge_5000) h) hT_lt
  have hPrep' := hPrep d b
  have hSweep' := hSweep d b
  rw [hkd_eq_rim, hφ1_raw] at hSweep'
  have hBq' := bagQueryOpaque_of_runtime (hBq d)
  clear hPrep hSweep hBq
  -- Reserve 2-word header `[h, h + 2)`
  obtain ⟨sp0, hsp0⟩ := exists_split_add (A := T_rim (d, b) N) (B := 2) (le_trans (by decide) hT_ge_5000)
  rw [show T_rim (d, b) N + r = 2 + (sp0 + r) by rw [hsp0, Nat.add_assoc]]
  sep_apply Assn.free_add' h 2 (sp0 + r)
  have hsp0_lb : T_km (d, b) + ((48 * N + 23) + (T_sq (d, b) + (swSp + ((46 * N + 4 * wtB + 27) +
      (T_perm (d, b) + (bqOut + ((1 + bqB) + (11 * N + 4)))))))) ≤ sp0 := by
    refine split_rem_lb_eq ?_ hsp0
    simpa only [Nat.add_assoc] using hT_space_lb
  -- 1. Compute `kMiss, kDyn, kBq, nJ` via `kMissP(d, b, h + 2)`
  obtain ⟨rem0, hrem0⟩ := exists_split_add (A := sp0) (B := T_km (d, b))
    (le_trans (Nat.le_add_right _ _) hsp0_lb)
  have hrem0_lb : (48 * N + 23) + (T_sq (d, b) + (swSp + ((46 * N + 4 * wtB + 27) +
      (T_perm (d, b) + (bqOut + ((1 + bqB) + (11 * N + 4))))))) ≤ rem0 :=
    split_rem_lb_eq hsp0_lb hrem0
  rw [show sp0 + r = T_km (d, b) + (rem0 + r) by rw [hrem0, Nat.add_assoc]]
  have hkm_fit : h + 2 + T_km (d, b) + (rem0 + r) < 2 ^ w := by
    have : h + 2 + T_km (d, b) + (rem0 + r) = h + T_rim (d, b) N + r := by
      rw [hsp0, hrem0]; ac_rfl
    exact this ▸ hhF
  sep_step from (d, b, rem0 + r)
  clear hKm hkm_fit
  have hhp0_lo : h + 2 + 1 ≤ hp0 := by assumption
  have hhp0_hi : hp0 ≤ h + 2 + T_km (d, b) := by assumption
  have hhp0_tot : hp0 + rem0 ≤ h + T_rim (d, b) N := by
    refine tot_of_hi hhp0_hi ?_
    rw [← hrem0, Nat.add_assoc, ← hsp0]
  rw [hkm_def]
  sep_step
  sep_apply eval2_to_block hhp0_lo
  have hkbq_ovh_lt : k_bq < 2 ^ w := lt_of_le_of_lt hkbq_ovh hovh_lt
  have hkbq_lt : 3 * (k_miss + 1 + 1) < 2 ^ w := hkbq_ovh_lt
  have hkd1_lt : k_miss + 1 + 1 < 2 ^ w := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)) hkbq_lt
  have hkd_lt : k_miss + 1 < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hkd1_lt
  sep_step; sep_step
  clear hkd_lt hkd1_lt hkbq_lt
  have hkb_eq : kBq = k_bq := hkBq
  rw [hkb_eq]
  have ha0 : 0 < (Society.mk J Ω).encode.length := by
    rw [society_encode_length]; exact Nat.add_pos_left (Nat.add_pos_left (by decide) _) _
  sep_step
  rw [society_encode_get0 (Society.mk J Ω)] at hnJ; subst hnJ
  -- 2. Phase A: `hpA := prepP(a, hp0)`
  wr_set sPrep := rimPrepSpace J.n J.m Ω.length
  have hsPrep_le : sPrep ≤ 48 * N + 23 := rimPrepSpace_le_48 J.n J.m Ω.length hOm_le
  obtain ⟨remA, hremA⟩ := exists_split_add (A := rem0) (B := sPrep)
    (le_trans hsPrep_le (le_trans (Nat.le_add_right _ _) hrem0_lb))
  have hremA_lb : T_sq (d, b) + (swSp + ((46 * N + 4 * wtB + 27) +
      (T_perm (d, b) + (bqOut + ((1 + bqB) + (11 * N + 4)))))) ≤ remA :=
    split_rem_lb hrem0_lb hremA hsPrep_le
  rw [show rem0 + r = sPrep + (remA + r) by rw [hremA, Nat.add_assoc]]
  have hprep_fit : hp0 + rimPrepSpace J.n J.m Ω.length + (remA + r) < 2 ^ w := by
    have h1 : hp0 + sPrep + remA ≤ h + T_rim (d, b) N := by
      rw [Nat.add_assoc, ← hremA]; exact hhp0_tot
    exact lt_of_le_of_lt (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right h1 r) hhF
  sep_step from (Society.mk J Ω, remA + r)
  clear hPrep' hprep_fit
  have hhpA_lo : hp0 + 7 ≤ hpA := by assumption
  have hhpA_hi : hpA ≤ hp0 + sPrep := by assumption
  have hhpA_tot : hpA + remA ≤ h + T_rim (d, b) N :=
    tot_of_hi hhpA_hi (hremA ▸ hhp0_tot)
  have hF0s_n : F₀_simp.n = F₀.n := by assumption
  have hF0s_m : F₀_simp.m ≤ F₀.m := by assumption
  sep_apply rimPrepGapAssn_split hp0 f0Ptr oS nbS ordPtr lastPosPtr hpA F₀ F₀_simp
  have hgA1 : f0Ptr = hp0 + 7 := by assumption
  have hgA2 : f0Ptr + F₀.encode.length ≤ oS := by assumption
  have hgA3 : nbS = oS + F₀.n + 1 := by assumption
  have hgA4 : nbS + 2 * F₀_simp.m ≤ ordPtr := by assumption
  have hgA5 : ordPtr + F₀.n ≤ lastPosPtr := by assumption
  have hgA6 : hpA = lastPosPtr + F₀.n := by assumption
  obtain ⟨F_keepA, hF_keepA⟩ := pack_exists (Assn.free h 2 * rimPrepGaps3 f0Ptr oS nbS ordPtr lastPosPtr F₀ F₀_simp)
  obtain ⟨F_f0a, hF_f0a⟩ := pack_exists (Assn.list a (Society.mk J Ω).encode * Assn.list f0Ptr F₀.encode)
  obtain ⟨F_swIn, hF_swIn⟩ := pack_exists (Assn.adj oS nbS F₀.n (incNbrList F₀_simp) * Assn.list ordPtr ord * Assn.list lastPosPtr lastPos)
  sep_apply hF_keepA
  sep_apply hF_f0a
  sep_apply hF_swIn
  have hhpA_lt : hpA < 2 ^ w := lt_of_le_of_lt (le_trans (Nat.le_add_right _ _) hhpA_tot) hT_lt
  have hldA6 : hp0 + 6 < 2 ^ w := lt_of_le_of_lt (le_trans (Nat.add_le_add_left (by decide : 6 ≤ 7) _) hhpA_lo) hhpA_lt
  have hldA5 : hp0 + 5 < 2 ^ w := lt_trans (Nat.add_lt_add_left (by decide) _) hldA6
  have hldA4 : hp0 + 4 < 2 ^ w := lt_trans (Nat.add_lt_add_left (by decide) _) hldA6
  have hldA3 : hp0 + 3 < 2 ^ w := lt_trans (Nat.add_lt_add_left (by decide) _) hldA6
  have hldA2 : hp0 + 2 < 2 ^ w := lt_trans (Nat.add_lt_add_left (by decide) _) hldA6
  have hldA1 : hp0 + 1 < 2 ^ w := lt_trans (Nat.add_lt_add_left (by decide) _) hldA6
  have hhp0_lt : hp0 < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hldA6
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  clear hldA1 hldA2 hldA3 hldA4 hldA5 hldA6
  sep_apply hdr7_le_block hp0 f0Ptr oS nbS ordPtr lastPosPtr F₀.n F₀.m
  have hmerge_f0 : Assn.block (h + 2) (hp0 - (h + 2)) * Assn.block hp0 7 =
      Assn.block (h + 2) (f0Ptr - (h + 2)) := by
    rw [show Assn.block hp0 7 = Assn.block hp0 (f0Ptr - hp0) by rw [hgA1, Nat.add_sub_cancel_left]]
    exact block_merge2 (le_trans (Nat.le_add_right _ _) hhp0_lo) (hgA1 ▸ Nat.le_add_right _ _)
  sep_apply hmerge_f0
  obtain ⟨F_preSw, hF_preSw⟩ := pack_exists (Assn.block (h + 2) (f0Ptr - (h + 2)) * packAssn F_keepA * packAssn F_f0a)
  sep_apply hF_preSw
  -- 3. Emit `φ1 = (squareGridDynFormula (rimParam d b)).encode` at `hpA`
  obtain ⟨remPhi1, hremPhi1⟩ := exists_split_add (A := remA) (B := T_sq (d, b))
    (le_trans (Nat.le_add_right _ _) hremA_lb)
  have hremPhi1_lb : swSp + ((46 * N + 4 * wtB + 27) +
      (T_perm (d, b) + (bqOut + ((1 + bqB) + (11 * N + 4))))) ≤ remPhi1 :=
    split_rem_lb_eq hremA_lb hremPhi1
  rw [show remA + r = T_sq (d, b) + (remPhi1 + r) by rw [hremPhi1, Nat.add_assoc]]
  have hsq_fit : hpA + T_sq (d, b) + (remPhi1 + r) < 2 ^ w := by
    have h1 : hpA + T_sq (d, b) + remPhi1 ≤ h + T_rim (d, b) N := by
      rw [Nat.add_assoc, ← hremPhi1]; exact hhpA_tot
    exact lt_of_le_of_lt (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right h1 r) hhF
  sep_step from (d, b, remPhi1 + r)
  clear hSq hsq_fit
  have hphi1_lo : hpA + 2 ≤ outPtr := by assumption
  have hphi1_hi : outPtr + (squareGridDynFormula (rimParam d b)).encode.length ≤ hpPhi1 := by assumption
  have hhpPhi1_hi : hpPhi1 ≤ hpA + T_sq (d, b) := by assumption
  have hhpPhi1_tot : hpPhi1 + remPhi1 ≤ h + T_rim (d, b) N :=
    tot_of_hi hhpPhi1_hi (hremPhi1 ▸ hhpA_tot)
  have hhpPhi1_lo : hpA ≤ hpPhi1 :=
    le_trans (Nat.le_add_right _ _) (le_trans hphi1_lo (le_trans (Nat.le_add_right _ _) hphi1_hi))
  have hhpPhi1_lt : hpPhi1 < 2 ^ w := lt_of_le_of_lt (le_trans (Nat.le_add_right _ _) hhpPhi1_tot) hT_lt
  have hhpA1_lt : hpA + 1 < 2 ^ w :=
    lt_of_le_of_lt (le_trans (Nat.add_le_add_left (by decide : 1 ≤ 2) _) (le_trans hphi1_lo (le_trans (Nat.le_add_right _ _) hphi1_hi))) hhpPhi1_lt
  sep_step; sep_step
  clear hhpA1_lt
  rw [hphi1Len]
  -- 4. Clearing sweep at `hpPhi1`
  sep_apply hF_swIn.symm; clear hF_swIn
  wr_set sSw := clearingSweepSpace c0 F₀_simp.n F₀_simp.m
  have hF0s_n_le : F₀_simp.n ≤ N + 1 := by rw [hF0s_n, hF0_n]; exact Nat.add_le_add_right hJn_le_N 1
  have hsSw_le : sSw ≤ swSp := by
    rw [← hswSp_def]; exact clearingSweepSpace_mono hF0s_n_le (le_trans hF0s_m hF0m_le)
  have hcSw_le : clearingSweepCost c0 F₀_simp.n F₀_simp.m ≤ swCost := by
    rw [← hswCost_def]; exact clearingSweepCost_mono hF0s_n_le (le_trans hF0s_m hF0m_le)
  obtain ⟨remSw, hremSw⟩ := exists_split_add (A := remPhi1) (B := sSw)
    (le_trans hsSw_le (le_trans (Nat.le_add_right _ _) hremPhi1_lb))
  have hremSw_lb : (46 * N + 4 * wtB + 27) + (T_perm (d, b) + (bqOut + ((1 + bqB) + (11 * N + 4)))) ≤ remSw :=
    split_rem_lb hremPhi1_lb hremSw hsSw_le
  rw [show remPhi1 + r = sSw + (remSw + r) by rw [hremSw, Nat.add_assoc]]
  have hsw_lp : lastPosPtr + F₀_simp.n < 2 ^ w := by rw [hF0s_n, ← hgA6]; exact hhpA_lt
  have hsw_ord : ordPtr + F₀_simp.n < 2 ^ w := lt_of_le_of_lt (by rw [hF0s_n]; exact le_trans hgA5 (Nat.le_add_right _ _)) hsw_lp
  have hsw_nbS : nbS + 2 * F₀_simp.m < 2 ^ w := lt_of_le_of_lt (le_trans hgA4 (Nat.le_add_right _ _)) hsw_ord
  have hsw_oS : oS + F₀_simp.n + 1 < 2 ^ w := lt_of_le_of_lt (by rw [hF0s_n, ← hgA3]; exact Nat.le_add_right _ _) hsw_nbS
  have hsw_phi : outPtr + (squareGridDynFormula (rimParam d b)).encode.length < 2 ^ w :=
    lt_of_le_of_lt hphi1_hi hhpPhi1_lt
  have hsw_fit : hpPhi1 + clearingSweepSpace c0 F₀_simp.n F₀_simp.m + (remSw + r) < 2 ^ w := by
    have h1 : hpPhi1 + sSw + remSw ≤ h + T_rim (d, b) N := by
      rw [Nat.add_assoc, ← hremSw]; exact hhpPhi1_tot
    exact lt_of_le_of_lt (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right h1 r) hhF
  have hkd_raw : planarForcingBound ((2 * rimParam d b * (hParam (rimParam d b) + 2)) ^ 2) + 1 = k_dyn :=
    hkd_eq_rim
  have hsw_kd : planarForcingBound ((2 * rimParam d b * (hParam (rimParam d b) + 2)) ^ 2) + 1 < 2 ^ w :=
    hkd_raw ▸ lt_of_le_of_lt hkd_kbq hkbq_ovh_lt
  have hsw_m2 : 2 * F₀_simp.m + 1 < 2 ^ w :=
    lt_of_le_of_lt (two_m_succ_le_8000 F₀_simp.m N (le_trans hF0s_m hF0m_le)) h8000N_lt
  sep_apply (show Assn.adj oS nbS F₀.n (incNbrList F₀_simp) = Assn.adj oS nbS F₀_simp.n (incNbrList F₀_simp) by rw [hF0s_n])
  sep_step from (SweepArg.mk J Ω d b F₀_simp ord pos lastPos oS nbS ordPtr lastPosPtr outPtr hpPhi1 (remSw + r))
  clear hSweep' hsw_oS hsw_nbS hsw_ord hsw_lp hsw_phi hsw_fit hsw_kd hsw_m2
  sep_apply (show Assn.adj oS nbS F₀_simp.n (incNbrList F₀_simp) = Assn.adj oS nbS F₀.n (incNbrList F₀_simp) by rw [hF0s_n])
  sep_apply emitList2_to_block hphi1_lo hphi1_hi
  have hhpSw_lo : hpPhi1 + F₀_simp.n ≤ hpSw := by assumption
  have hhpSw_hi : hpSw ≤ hpPhi1 + sSw := by assumption
  have hhpSw_tot : hpSw + remSw ≤ h + T_rim (d, b) N :=
    tot_of_hi hhpSw_hi (hremSw ▸ hhpPhi1_tot)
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
  sep_apply hF_preSw.symm; clear hF_preSw
  sep_apply hF_f0a.symm; clear hF_f0a
  obtain ⟨F_deadSw, hF_deadSw⟩ := pack_exists (Assn.block (h + 2) (f0Ptr - (h + 2)) * packAssn F_keepA * Assn.list ordPtr ord *
      Assn.list lastPosPtr lastPos * Assn.block hpA (hpPhi1 - hpA) *
      Assn.block (hpPhi1 + F₀_simp.n) (hpSw - (hpPhi1 + F₀_simp.n)))
  sep_apply hF_deadSw
  wr_set sPostWt := rimPostWidthSpace J.n F₀.m wtB
  have hsPostWt_le : sPostWt ≤ 46 * N + 4 * wtB + 27 :=
    rimPostWidthSpace_le_46 J.n F₀.m wtB N hJn_le_N hF0m_le
  obtain ⟨remB, hremB⟩ := exists_split_add (A := remSw) (B := sPostWt)
    (le_trans hsPostWt_le (le_trans (Nat.le_add_right _ _) hremSw_lb))
  have hremB_lb : T_perm (d, b) + (bqOut + ((1 + bqB) + (11 * N + 4))) ≤ remB :=
    split_rem_lb hremSw_lb hremB hsPostWt_le
  rw [show remSw + r = sPostWt + (remB + r) by rw [hremB, Nat.add_assoc]]
  have hpw_lp : lastPosPtr + F₀.n < 2 ^ w := hgA6 ▸ hhpA_lt
  have hpw_ord : ordPtr + F₀.n < 2 ^ w := lt_of_le_of_lt (le_trans hgA5 (Nat.le_add_right _ _)) hpw_lp
  have hpw_nbS : nbS + 2 * F₀_simp.m < 2 ^ w := lt_of_le_of_lt (le_trans hgA4 (Nat.le_add_right _ _)) hpw_ord
  have hpw_oS : oS + F₀.n + 1 < 2 ^ w := lt_of_le_of_lt (hgA3 ▸ Nat.le_add_right _ _) hpw_nbS
  have hpw_f0 : f0Ptr + F₀.encode.length < 2 ^ w := lt_of_le_of_lt (le_trans hgA2 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) hpw_oS
  clear hpw_lp hpw_ord
  have hpw_al : hpPhi1 + F₀.n < 2 ^ w :=
    lt_of_le_of_lt (by rw [← hF0s_n]; exact le_trans hhpSw_lo (le_trans (Nat.le_add_right _ _) hhpSw_tot)) hT_lt
  have hpw_kd : k_dyn < 2 ^ w := lt_of_le_of_lt hkd_kbq hkbq_ovh_lt
  have hpw_fit : hpSw + rimPostWidthSpace J.n F₀.m wtB + (remB + r) < 2 ^ w := by
    have h1 : hpSw + sPostWt + remB ≤ h + T_rim (d, b) N := by
      rw [Nat.add_assoc, ← hremB]; exact hhpSw_tot
    exact lt_of_le_of_lt (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right h1 r) hhF
  have hpw_m2 : 2 * F₀_simp.m + 1 < 2 ^ w :=
    lt_of_le_of_lt (two_m_succ_le_8000 F₀_simp.m N (le_trans hF0s_m hF0m_le)) h8000N_lt
  sep_step from (⟨Society.mk J Ω, F₀_simp, alive, k_dyn, remB + r⟩ : PostWidthArg)
  clear hPostWt hpw_oS hpw_nbS hpw_al hpw_kd hpw_fit hpw_m2 htw_raw htw_cert hcle_raw
  have hhpB_lo : hpSw + 9 ≤ hpB := by assumption
  have hhpB_hi : hpB ≤ hpSw + sPostWt := by assumption
  have hhpB_tot : hpB + remB ≤ h + T_rim (d, b) N :=
    tot_of_hi hhpB_hi (hremB ▸ hhpSw_tot)
  sep_apply hF_deadSw.symm; clear hF_deadSw
  sep_apply hF_keepA.symm; clear hF_keepA
  have hRDO_A : RevDistOrder F₀_simp (outerHub J) ord pos lastPos := by assumption
  have hF0s_val : F₀_simp.IsValid := (‹F₀_simp.IsSimple›).1
  sep_apply rimPrep_tail_block hgA2 hgA3 hgA4 hgA5 hgA6 hhpPhi1_lo hhpSw_lo hF0s_n hF0s_val
    (hRDO_A.ord_len.trans hF0s_n) (hRDO_A.lastPos_len.trans hF0s_n) (by rwa [hF0s_n])
  clear hRDO_A hF0s_val
  obtain ⟨F_keepEnd, hF_keepEnd⟩ := pack_exists (Assn.list a (Society.mk J Ω).encode * Assn.free h 2)
  obtain ⟨F_blk7, hF_blk7⟩ := pack_exists (Assn.block (h + 2) (f0Ptr - (h + 2)))
  sep_apply hF_keepEnd
  sep_apply hF_blk7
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
  obtain ⟨F_trLists, hF_trLists⟩ := pack_exists (Assn.list f0Ptr F₀.encode * Assn.list origAddr (surv.map Fin.val))
  sep_apply hF_trLists
  obtain ⟨F_bqSave, hF_bqSave⟩ := pack_exists (packAssn F_keepEnd * packAssn F_blk7 * packAssn F_trLists *
      Assn.block (f0Ptr + F₀.encode.length) (hpSw - (f0Ptr + F₀.encode.length)) *
      rimPostWidthGaps7 hpSw boAddr beAddr teAddr eAddr vlAddr elAddr origAddr L D' *
      Assn.block (origAddr + surv.length) (hpB - (origAddr + surv.length)))
  sep_apply hF_bqSave
  have hhpB_lt : hpB < 2 ^ w := lt_of_le_of_lt (le_trans (Nat.le_add_right _ _) hhpB_tot) hT_lt
  have hldB8 : hpSw + 8 < 2 ^ w := lt_of_le_of_lt (le_trans (Nat.add_le_add_left (by decide : 8 ≤ 9) _) hhpB_lo) hhpB_lt
  have hldB7 : hpSw + 7 < 2 ^ w := lt_trans (Nat.add_lt_add_left (by decide) _) hldB8
  have hldB6 : hpSw + 6 < 2 ^ w := lt_trans (Nat.add_lt_add_left (by decide) _) hldB8
  have hldB5 : hpSw + 5 < 2 ^ w := lt_trans (Nat.add_lt_add_left (by decide) _) hldB8
  have hldB4 : hpSw + 4 < 2 ^ w := lt_trans (Nat.add_lt_add_left (by decide) _) hldB8
  have hldB3 : hpSw + 3 < 2 ^ w := lt_trans (Nat.add_lt_add_left (by decide) _) hldB8
  have hldB2 : hpSw + 2 < 2 ^ w := lt_trans (Nat.add_lt_add_left (by decide) _) hldB8
  have hldB1 : hpSw + 1 < 2 ^ w := lt_trans (Nat.add_lt_add_left (by decide) _) hldB8
  have hhpSw_lt : hpSw < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hldB8
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  clear hldB1 hldB2 hldB3 hldB4 hldB5 hldB6 hldB7 hldB8
  sep_apply hdr9_le_block hpSw D'.k boAddr beAddr teAddr surv.length eAddr vlAddr elAddr origAddr
  obtain ⟨F_bqSave2, hF_bqSave2⟩ := pack_exists (Assn.block hpSw 9 * packAssn F_bqSave)
  sep_apply hF_bqSave2
  -- 6. Emit `φ2 = (permittedPairFormula d).encode` at `hpB`
  obtain ⟨remPhi2, hremPhi2⟩ := exists_split_add (A := remB) (B := T_perm (d, b))
    (le_trans (Nat.le_add_right _ _) hremB_lb)
  have hremPhi2_lb : bqOut + ((1 + bqB) + (11 * N + 4)) ≤ remPhi2 :=
    split_rem_lb_eq hremB_lb hremPhi2
  rw [show remB + r = T_perm (d, b) + (remPhi2 + r) by rw [hremPhi2, Nat.add_assoc]]
  have hperm_fit : hpB + T_perm (d, b) + (remPhi2 + r) < 2 ^ w := by
    have h1 : hpB + T_perm (d, b) + remPhi2 ≤ h + T_rim (d, b) N := by
      rw [Nat.add_assoc, ← hremPhi2]; exact hhpB_tot
    exact lt_of_le_of_lt (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right h1 r) hhF
  sep_step from (d, b, remPhi2 + r)
  clear hPerm hperm_fit
  rw [hφ2_def]
  have hphi2_lo : hpB + 2 ≤ outPtr_1 := by assumption
  have hphi2_hi : outPtr_1 + φ2.length ≤ hpPhi2 := by rw [← hφ2_def]; assumption
  have hhpPhi2_hi : hpPhi2 ≤ hpB + T_perm (d, b) := by assumption
  have hhpPhi2_tot : hpPhi2 + remPhi2 ≤ h + T_rim (d, b) N :=
    tot_of_hi hhpPhi2_hi (hremPhi2 ▸ hhpB_tot)
  have hhpPhi2_lo : hpB ≤ hpPhi2 :=
    le_trans (Nat.le_add_right _ _) (le_trans hphi2_lo (le_trans (Nat.le_add_right _ _) hphi2_hi))
  have hhpPhi2_lt : hpPhi2 < 2 ^ w := lt_of_le_of_lt (le_trans (Nat.le_add_right _ _) hhpPhi2_tot) hT_lt
  have hhpB1_lt : hpB + 1 < 2 ^ w :=
    lt_of_le_of_lt (le_trans (Nat.add_le_add_left (by decide : 1 ≤ 2) _) (le_trans hphi2_lo (le_trans (Nat.le_add_right _ _) hphi2_hi))) hhpPhi2_lt
  sep_step; sep_step
  clear hhpB1_lt
  -- 7. Reserve witness output buffer `bqOut` and call `BagQuery`
  have hLn_eq : L.graph.n = J.n + 2 := by simp [L, rimQueryLabelled]
  obtain ⟨outSz, houtSz_def⟩ : ∃ x, witnessBound 1 2 L.graph.n L.graph.m = x := ⟨_, rfl⟩
  have hbqOut_actual : outSz = 5 + (J.n + 2) + (surv.length + J.n) + (surv.length + J.n) := by
    rw [← houtSz_def, hLn_eq, hLm_eq]; exact witnessBound_rim_actual _ _
  have hbqOut_val : bqOut = 5 + (N + 2) + 8 * N := by
    rw [← hbqOut_def]; exact witnessBound_rim_val N
  have hbqOut_le' : 5 + (J.n + 2) + (surv.length + J.n) + (surv.length + J.n) ≤ bqOut :=
    hbqOut_val.symm ▸ bqOut_le_bound J.n surv.length N hJn_le_N (le_trans hsurv_le hF0m_le)
  have hbqOut_le : outSz ≤ bqOut := hbqOut_actual ▸ hbqOut_le'
  have hbqBud_le : C_bq (k_bq, φ2) * bagQueryInputSize L D' ≤ bqB :=
    Nat.mul_le_mul_left cbq hbqIn_le
  have hbqOutSz_lt : 5 + (J.n + 2) + (surv.length + J.n) + (surv.length + J.n) < 2 ^ w :=
    lt_of_le_of_lt hbqOut_le' hbqOut_lt
  have hmL_lt : mSurv + J.n < 2 ^ w := by rw [hmSurv]; exact lt_of_le_of_lt (Nat.le_add_left _ _) hbqOutSz_lt
  have hbqHp_lt : hpPhi2 + (5 + (J.n + 2) + (surv.length + J.n) + (surv.length + J.n)) < 2 ^ w :=
    lt_of_le_of_lt (le_trans (Nat.add_le_add_left (le_trans hbqOut_le' (le_trans (Nat.le_add_right _ _) hremPhi2_lb)) _) hhpPhi2_tot) hT_lt
  have h5Jn2_lt : 5 + (J.n + 2) < 2 ^ w :=
    lt_of_le_of_lt (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hbqOutSz_lt
  have hJn2_lt : J.n + 2 < 2 ^ w := lt_of_le_of_lt (Nat.le_add_left _ _) h5Jn2_lt
  sep_step
  have hmL_val : mL = surv.length + J.n := by rw [hmL, hmSurv]
  have hbqOutSz_lt' : 5 + (J.n + 2) + mL + mL < 2 ^ w := by rw [hmL_val]; exact hbqOutSz_lt
  have h5Jn2mL_lt : 5 + (J.n + 2) + mL < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hbqOutSz_lt'
  sep_step
  have hbqHp_lt' : hpPhi2 + bqOutSz < 2 ^ w := by rw [hbqOutSz, hmL_val]; exact hbqHp_lt
  sep_step
  clear h5Jn2_lt h5Jn2mL_lt hbqOutSz_lt hbqOutSz_lt' hbqHp_lt hbqHp_lt' hmL_lt
  have hbqOutSz_eq : bqOutSz = outSz := by rw [hbqOutSz, hmL_val, hbqOut_actual]
  have hmL_eq : mL = L.graph.m := by rw [hLm_eq]; exact hmL_val
  rw [hbqOutSz_eq, hmL_eq]
  wr_set bqBud := 1 + C_bq (k_bq, φ2) * bagQueryInputSize L D'
  have hbqBud_def : bqBud = 1 + C_bq (k_bq, φ2) * bagQueryInputSize L D' := rfl
  obtain ⟨remBq1, hremBq1⟩ := exists_split_add (A := remPhi2) (B := outSz)
    (le_trans hbqOut_le (le_trans (Nat.le_add_right _ _) hremPhi2_lb))
  have hremBq1_lb : (1 + bqB) + (11 * N + 4) ≤ remBq1 :=
    split_rem_lb hremPhi2_lb hremBq1 hbqOut_le
  have hhpBq1_tot : hpPhi2 + outSz + remBq1 ≤ h + T_rim (d, b) N := by
    rw [Nat.add_assoc, ← hremBq1]; exact hhpPhi2_tot
  obtain ⟨remBq, hremBq⟩ := exists_split_add (A := remBq1) (B := bqBud)
    (le_trans (Nat.add_le_add_left hbqBud_le 1) (le_trans (Nat.le_add_right _ _) hremBq1_lb))
  have hremBq_lb : 11 * N + 4 ≤ remBq :=
    split_rem_lb hremBq1_lb hremBq (Nat.add_le_add_left hbqBud_le 1)
  rw [show remPhi2 + r = outSz + (bqBud + (remBq + r)) by rw [hremBq1, hremBq, Nat.add_assoc, Nat.add_assoc]]
  sep_apply Assn.free_add' hpPhi2 outSz (bqBud + (remBq + r))
  have hL_val : L.IsValid 7 4 := rimQuery_isValid hS V_F
  have hD'_wbq : Mso.WidthAtMost D' k_bq := by assumption
  have hbq_phi : outPtr_1 + φ2.length < 2 ^ w := lt_of_le_of_lt hphi2_hi hhpPhi2_lt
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
  have hbq_out : hpPhi2 + outSz < 2 ^ w := lt_of_le_of_lt (le_trans (Nat.le_add_right _ _) hhpBq1_tot) hT_lt
  have hbq_hp : hpPhi2 + outSz + bqBud + (remBq + r) < 2 ^ w := by
    have h1 : hpPhi2 + outSz + bqBud + remBq ≤ h + T_rim (d, b) N := by
      rw [Nat.add_assoc (hpPhi2 + outSz), ← hremBq]; exact hhpBq1_tot
    exact lt_of_le_of_lt (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right h1 r) hhF
  have hbqBud_symm : 1 + C_bq (k_bq, φ2) * bagQueryInputSize L D' = bqBud := rfl
  sep_step from (BqCallArg.mk k_bq L D' φ2 outSz bqBud (J.n + 2)
    outPtr_1 eAddr vlAddr elAddr boAddr beAddr teAddr hpPhi2 (hpPhi2 + outSz) (remBq + r))
  clear hBq' hD'_wbq hbq_phi hbq_e hbq_vl hbq_el hbq_bo hbq_be hbq_te hbq_out hbq_hp hJn2_lt hbqBud_symm
  sep_apply emitList2_to_block hphi2_lo hphi2_hi
  have hhpBq_lo : hpPhi2 + outSz + 1 ≤ hpBq := by assumption
  have hhpBq_hi : hpBq ≤ hpPhi2 + outSz + bqBud := by assumption
  have hhpBq_tot : hpBq + remBq ≤ h + T_rim (d, b) N :=
    tot_of_hi hhpBq_hi (hremBq ▸ hhpBq1_tot)
  obtain ⟨xs, hseq⟩ := hcle
  have h71 := theorem_9_1_clearing_sequence hH hseq
  obtain ⟨hVF_sub, _, _, hex_sat, _, hdecode⟩ := h71
  sep_apply bagQueryOutAssn_of_exists hex_sat
  sep_apply (show Assn.block (hpPhi2 + (encodeWitness vLists eLists).length)
      (witnessBound 1 2 L.graph.n L.graph.m - (encodeWitness vLists eLists).length) =
    Assn.block (hpPhi2 + (encodeWitness vLists eLists).length)
      (outSz - (encodeWitness vLists eLists).length) by rw [houtSz_def])
  have hsat : (permittedPairFormula d).Satisfies L A_mso := by assumption
  have hwl : IsWitnessLists A_mso vLists eLists := by assumption
  have hdec := hdecode A_mso hsat
  obtain ⟨hA_val, hA_e0, hA_e1, _, _, _, _⟩ := (permittedPairFormula_sat_iff hS hVF_sub d A_mso).mp hsat
  have hencW_le : (encodeWitness vLists eLists).length ≤ outSz := by
    rw [← houtSz_def]; exact length_encodeWitness_le hA_val hwl
  sep_apply rim_wtail_bq_collapse (base := hpPhi2) (encLen := (encodeWitness vLists eLists).length)
    (outSz := outSz) (hit := hit) (hpBq := hpBq) hencW_le hhpBq_lo
  obtain ⟨F_wtail, hF_wtail⟩ := pack_exists (Assn.block (hpPhi2 + (encodeWitness vLists eLists).length)
      (hpBq - (hpPhi2 + (encodeWitness vLists eLists).length)))
  sep_apply hF_wtail
  sep_apply hF_bqSave2.symm; clear hF_bqSave2
  sep_apply hF_bqSave.symm; clear hF_bqSave
  have hL_vl : L.vLabel.length = L.graph.n := by simp [L, rimQueryLabelled]
  have hL_el : L.eLabel.length = L.graph.m := hL_val.2.2.1
  have h_f0end_hpSw : f0Ptr + F₀.encode.length ≤ hpSw :=
    le_trans hgA2 (le_trans (le_trans (Nat.le_add_right oS F₀.n) (Nat.le_add_right (oS + F₀.n) 1))
      (le_trans (hgA3.symm ▸ Nat.le_add_right nbS (2 * F₀_simp.m)) (le_trans hgA4
        (le_trans (Nat.le_add_right ordPtr F₀.n) (le_trans hgA5
          (le_trans (hgA6.symm ▸ Nat.le_add_right lastPosPtr F₀.n)
            (le_trans hhpPhi1_lo
              (le_trans (Nat.le_add_right hpPhi1 F₀_simp.n) hhpSw_lo))))))))
  sep_apply rim_after_bq_collapse h_f0end_hpSw hgB1 hgB2 hgB3 hgB4 hgB5 hgB6 hgB7 hgB8 hhpPhi2_lo hL_vl hL_el
  obtain ⟨F_tr, hF_tr⟩ := pack_exists (packAssn F_keepEnd * packAssn F_blk7 *
      Assn.block (f0Ptr + F₀.encode.length) (origAddr - (f0Ptr + F₀.encode.length)) *
      Assn.block (origAddr + surv.length) (hpPhi2 - (origAddr + surv.length)) *
      packAssn F_wtail)
  sep_apply hF_tr
  sep_apply hF_trLists.symm; clear hF_trLists
  -- 8. Call `traceRimAnswer` at `hpBq`
  wr_set sTrace := traceRimSpace J.n F₀.m
  have hsTrace_le : sTrace ≤ 11 * N + 4 := traceRimSpace_le_11 J.n F₀.m N hJn_le_N hF0m_le
  obtain ⟨remTr, hremTr⟩ := exists_split_add (A := remBq) (B := sTrace)
    (le_trans hsTrace_le hremBq_lb)
  have hhpTr_tot : hpBq + sTrace + remTr ≤ h + T_rim (d, b) N := by
    rw [Nat.add_assoc, ← hremTr]; exact hhpBq_tot
  rw [show remBq + r = sTrace + (remTr + r) by rw [hremTr, Nat.add_assoc]]
  have htr_orig : origAddr + surv.length < 2 ^ w := lt_of_le_of_lt hgB8 hhpB_lt
  have htr_enc : hpPhi2 + (encodeWitness vLists eLists).length < 2 ^ w :=
    lt_of_le_of_lt (le_trans (Nat.add_le_add_left hencW_le _) (le_trans (Nat.le_add_right _ _) hhpBq1_tot)) hT_lt
  have htr_fit : hpBq + traceRimSpace J.n F₀.m + (remTr + r) < 2 ^ w := by
    have h1 : hpBq + sTrace + remTr ≤ h + T_rim (d, b) N := hhpTr_tot
    exact lt_of_le_of_lt (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right h1 r) hhF
  sep_step from (⟨Society.mk J Ω, V_F, d, A_mso, vLists, eLists, remTr + r⟩ : TraceRimArg)
  clear hTrace htr_orig htr_enc htr_fit hpw_f0
  obtain ⟨F_trOut, hF_trOut⟩ := pack_exists (Assn.list (hpBq + 5 * J.n) A.encode *
      Assn.block (hpBq + 5 * J.n + A.encode.length) (traceRimSpace J.n F₀.m - 5 * J.n - A.encode.length))
  sep_apply hF_trOut
  sep_apply hF_tr.symm; clear hF_tr
  sep_apply hF_blk7.symm; clear hF_blk7
  sep_apply hF_wtail.symm; clear hF_wtail
  have h_hpSw_orig : hpSw ≤ origAddr :=
    le_trans (Nat.le_add_right _ _) (le_trans hgB1 (le_trans (Nat.le_add_right _ _)
      (le_trans hgB2 (le_trans (Nat.le_add_right _ _) (le_trans hgB3 (le_trans (Nat.le_add_right _ _)
        (le_trans hgB4 (le_trans (Nat.le_add_right _ _) (le_trans hgB5 (le_trans (Nat.le_add_right _ _)
          (le_trans hgB6 (le_trans (Nat.le_add_right _ _) hgB7))))))))))))
  have h_all_pre :
      Assn.block (h + 2) (f0Ptr - (h + 2)) *
      Assn.block (f0Ptr + F₀.encode.length) (origAddr - (f0Ptr + F₀.encode.length)) *
      Assn.block (origAddr + surv.length) (hpPhi2 - (origAddr + surv.length)) *
      Assn.block (hpPhi2 + (encodeWitness vLists eLists).length)
        (hpBq - (hpPhi2 + (encodeWitness vLists eLists).length)) *
      Assn.list f0Ptr F₀.encode *
      Assn.list origAddr (surv.map Fin.val) *
      Assn.list hpPhi2 (encodeWitness vLists eLists) *
      Assn.block hpBq (5 * J.n) ≤
      Assn.block (h + 2) (hpBq + 5 * J.n - (h + 2)) := by
    have h1 : Assn.list f0Ptr F₀.encode ≤ Assn.block f0Ptr ((f0Ptr + F₀.encode.length) - f0Ptr) := by
      rw [Nat.add_sub_cancel_left]; exact Assn.list_le_block rfl
    have h3 : Assn.list origAddr (surv.map Fin.val) ≤ Assn.block origAddr ((origAddr + surv.length) - origAddr) := by
      rw [Nat.add_sub_cancel_left]; exact Assn.list_le_block (by simp)
    have h5 : Assn.list hpPhi2 (encodeWitness vLists eLists) ≤
        Assn.block hpPhi2 ((hpPhi2 + (encodeWitness vLists eLists).length) - hpPhi2) := by
      rw [Nat.add_sub_cancel_left]; exact Assn.list_le_block rfl
    have h7 : Assn.block hpBq (5 * J.n) = Assn.block hpBq ((hpBq + 5 * J.n) - hpBq) := by
      rw [Nat.add_sub_cancel_left]
    calc _ = Assn.block (h + 2) (f0Ptr - (h + 2)) * Assn.list f0Ptr F₀.encode *
            Assn.block (f0Ptr + F₀.encode.length) (origAddr - (f0Ptr + F₀.encode.length)) *
            Assn.list origAddr (surv.map Fin.val) *
            Assn.block (origAddr + surv.length) (hpPhi2 - (origAddr + surv.length)) *
            Assn.list hpPhi2 (encodeWitness vLists eLists) *
            Assn.block (hpPhi2 + (encodeWitness vLists eLists).length)
              (hpBq - (hpPhi2 + (encodeWitness vLists eLists).length)) *
            Assn.block hpBq (5 * J.n) := by ac_rfl
      _ ≤ Assn.block (h + 2) (f0Ptr - (h + 2)) *
          Assn.block f0Ptr ((f0Ptr + F₀.encode.length) - f0Ptr) *
          Assn.block (f0Ptr + F₀.encode.length) (origAddr - (f0Ptr + F₀.encode.length)) *
          Assn.block origAddr ((origAddr + surv.length) - origAddr) *
          Assn.block (origAddr + surv.length) (hpPhi2 - (origAddr + surv.length)) *
          Assn.block hpPhi2 ((hpPhi2 + (encodeWitness vLists eLists).length) - hpPhi2) *
          Assn.block (hpPhi2 + (encodeWitness vLists eLists).length)
            (hpBq - (hpPhi2 + (encodeWitness vLists eLists).length)) *
          Assn.block hpBq ((hpBq + 5 * J.n) - hpBq) := by
          rw [h7]
          exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
            (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
              (Assn.mul_le_mul_of_le le_rfl h1) le_rfl) h3) le_rfl) h5) le_rfl) le_rfl
      _ = Assn.block (h + 2) (hpBq + 5 * J.n - (h + 2)) :=
        block_merge_sub8
          (le_trans (le_trans (Nat.le_add_right _ _) hhp0_lo) (hgA1 ▸ Nat.le_add_right _ _))
          (Nat.le_add_right _ _)
          (le_trans h_f0end_hpSw h_hpSw_orig)
          (Nat.le_add_right _ _)
          (le_trans hgB8 hhpPhi2_lo)
          (Nat.le_add_right _ _)
          (le_trans (Nat.add_le_add_left hencW_le _) (le_trans (Nat.le_add_right _ _) hhpBq_lo))
          (Nat.le_add_right _ _)
  sep_apply h_all_pre; clear h_all_pre
  sep_apply hF_trOut.symm; clear hF_trOut
  sep_apply hF_keepEnd.symm; clear hF_keepEnd
  have hhdr2 : Assn.free h 2 = (h ↦ 0) * (h + 1 ↦ 0) := by
    simp only [Assn.free, List.replicate, Assn.list_cons, Assn.list_nil, mul_one]
  sep_apply hhdr2
  have hret_eq : hpBq + 8 * J.n + (rimAugGraph J Ω).m + 4 = hpBq + sTrace := by
    change hpBq + 8 * J.n + F₀.m + 4 = hpBq + (8 * J.n + F₀.m + 4); ac_rfl
  have hret_lt : hpBq + 8 * J.n + F₀.m + 4 < 2 ^ w :=
    lt_of_le_of_lt (hret_eq ▸ le_trans (Nat.le_add_right _ _) hhpTr_tot) hT_lt
  have hret_lt2 : hpBq + 8 * J.n + F₀.m < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hret_lt
  have hret_lt1 : hpBq + 8 * J.n < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hret_lt2
  have h8nJ_lt : 8 * J.n < 2 ^ w := lt_of_le_of_lt (Nat.le_add_left _ _) hret_lt1
  have h5nJ_lt : 5 * J.n < 2 ^ w := lt_of_le_of_lt (Nat.mul_le_mul_right J.n (by decide : 5 ≤ 8)) h8nJ_lt
  have houtPtr_lt : hpBq + 5 * J.n < 2 ^ w := lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right J.n (by decide : 5 ≤ 8)) hpBq) hret_lt1
  have hh1_lt : h + 1 < 2 ^ w := lt_trans (Nat.add_lt_add_left (by decide : 1 < 2) h) hhp2_lt
  have hA_len_le : 5 * J.n + A.encode.length ≤ sTrace := by assumption
  have hAlen_lt : A.encode.length < 2 ^ w :=
    lt_of_le_of_lt (le_trans (Nat.le_add_left _ _) (le_trans hA_len_le (Nat.le_add_left _ _))) (hret_eq ▸ hret_lt)
  sep_step; rw [houtPtr_2]
  sep_step; sep_step
  clear h5nJ_lt houtPtr_lt hh1_lt hAlen_lt
  rw [show remTr + r = r + remTr from Nat.add_comm remTr r]
  sep_apply Assn.free_add' (hpBq + traceRimSpace J.n F₀.m) r remTr
  have hfin1 : h + 2 ≤ hpBq + 5 * J.n :=
    le_trans (Nat.le_add_right _ _) (le_trans hhp0_lo (le_trans (Nat.le_add_right _ _)
      (le_trans hhpA_lo (le_trans hhpPhi1_lo (le_trans (Nat.le_add_right _ _)
        (le_trans hhpSw_lo (le_trans (Nat.le_add_right _ _)
          (le_trans hhpB_lo (le_trans hhpPhi2_lo (le_trans (Nat.le_add_right _ _)
            (le_trans (Nat.le_add_right _ _) (le_trans hhpBq_lo (Nat.le_add_right _ _)))))))))))))
  have hfin2 : hpBq + 5 * J.n + A.encode.length ≤ hpBq + 8 * J.n + F₀.m + 4 := by
    rw [show hpBq + 8 * J.n + F₀.m + 4 = hpBq + sTrace from hret_eq, Nat.add_assoc]
    exact Nat.add_le_add_left hA_len_le hpBq
  have hfin3 : hpBq + 8 * J.n + F₀.m + 4 ≤ h + T_rim (d, b) N :=
    hret_eq ▸ le_trans (Nat.le_add_right _ _) hhpTr_tot
  sep_run
  have hcr_prep : rimPrepCost J.n J.m Ω.length ≤ 2985 * N + 1715 :=
    rimPrepCost_le_2985 J.n J.m Ω.length hOm_le
  have hcr_postWt : rimPostWidthCost J.n F₀.m Ω.length wtB ≤ 3140 * N + 121 * wtB + 1300 :=
    rimPostWidthCost_le_3140 J.n F₀.m Ω.length wtB N hJn_le_N hF0m_le hOm_le
  have hcr_trace : traceRimCost J.n F₀.m ≤ 800 * N + 500 :=
    traceRimCost_le_800 J.n F₀.m N hJn_le_N hF0m_le
  rw [show hpBq + 8 * J.n + (rimAugGraph J Ω).m + 4 = hpBq + traceRimSpace J.n F₀.m from hret_eq,
      show hpBq + traceRimSpace J.n F₀.m - (hpBq + 5 * J.n + A.encode.length) =
        traceRimSpace J.n F₀.m - 5 * J.n - A.encode.length by
        rw [Nat.sub_sub, Nat.add_assoc, Nat.add_sub_add_left]]
  refine finish_with_gc_free (a := hpBq + traceRimSpace J.n F₀.m + r) (n := remTr) (by sep_entail) ?_
  · have hok := rim_credits_ok (hlinW_def ▸ hT_split) hovh_sum hcr_prep hcSw_le hcr_postWt
      (Nat.add_le_add_left hbqBud_le 1) hcr_trace
    dsimp only [c0, F₀, wtB, cwt, N, bqBud] at hok
    wr_linarith only [hok]

/-- Verified specification of `findRimEntry` (Theorem 9.1). -/
public theorem findRimEntry_meets {w : ℕ}
    {T_km T_sq T_perm : ℕ × ℕ → ℕ}
    {c_dyn : ℕ × ℕ × List ℕ → ℕ} {C_wt : ℕ → ℕ} {C_bq : ℕ × List ℕ → ℕ}
    {P : Program} {f kMissP prepP sqEmitP sweepP postWtP permEmitP bqP traceP : ℕ}
    (hp : P.procs[f]? = some (findRimEntry kMissP prepP sqEmitP sweepP postWtP permEmitP bqP traceP))
    (hKm : Meets w P kMissP (ceEval2Spec w (fun q => rimKMiss q.1 q.2) T_km))
    (hPrep : ∀ d b, Meets w P prepP (rimPrepSpec w d b))
    (hSq : Meets w P sqEmitP (ceEmitList2Spec w (fun q => (squareGridDynFormula (rimParam q.1 q.2)).encode) T_sq))
    (hSweep : ∀ d b, Meets w P sweepP (clearingSweepSpec w d b
      (c_dyn (rimKDyn d b, 1, (squareGridDynFormula (rimParam d b)).encode))))
    (hPostWt : Meets w P postWtP (rimPostWidthSpec w C_wt))
    (hPerm : Meets w P permEmitP (ceEmitList2Spec w (fun q => (permittedPairFormula q.1).encode) T_perm))
    (hBq : ∀ d, Meets w P bqP (bagQueryRuntimeSpec w C_bq (permittedPairFormula d)))
    (hTrace : Meets w P traceP (traceRimAnswerSpec w)) :
    Meets w P f (findRimSpec w (rimBudget T_km T_sq T_perm c_dyn C_wt C_bq)) :=
  findRimEntry_meets_aux (rimBudget T_km T_sq T_perm c_dyn C_wt C_bq) rfl hp hKm hPrep hSq hSweep
    hPostWt hPerm hBq hTrace

/-! ## Part 5: Collision-free module linking and `findRimContract_of_contracts` -/

@[expose] public section

/-- Combined standard + preprocessing module (`arrayMod`, `incMod`, `simpleShadowMod`, `bfsMod`,
`sweepPrepMod`), sharing `prefixSums` inside the `"std:"` namespace. -/
def rimStdPrepMod : Module String :=
  ⟨arrayMod.procs ++ incMod.procs ++ simpleShadowMod.procs ++ bfsMod.procs ++ sweepPrepMod.procs⟩

/-- Top-level `FindRim` driver procedures (`rimPrep`, `rimPostWidth`, `findRimEntry`). -/
def rimDriverMod (kmEnt sqEnt permEnt wtEntry bqEntry : String) : Module String :=
  ⟨[("rimPrep", fun idx =>
      rimPrep (idx "std:buildRimAug") (idx "std:incBuild") (idx "std:simpleShadow")
        (idx "std:bfs") (idx "std:revDistOrder") (idx "std:computeLastPos")),
    ("rimPostWidth", fun idx =>
      rimPostWidth (idx "pos:extractResidual") (idx "std:incBuild") (idx "std:simpleShadow")
        (idx ("wt:" ++ wtEntry)) (idx "pos:extendTreeDecomp") (idx "pos:buildRimQuery")),
    ("findRimEntry", fun idx =>
      findRimEntry (idx ("km:" ++ kmEnt)) (idx "rimPrep")
        (idx ("sqe:" ++ sqEnt)) (idx "clearingSweep") (idx "rimPostWidth")
        (idx ("pe:" ++ permEnt)) (idx ("bq:" ++ bqEntry)) (idx "pos:traceRimAnswer"))]⟩

/-- Complete deterministic Word-RAM module for `FindRim`. -/
def findRimMod
    (m_dyn : Module String) (dynInit dynAdd dynDel dynFlip dynQuery : String)
    (m_wt : Module String) (wtEntry : String)
    (m_bq : Module String) (bqEntry : String)
    (m_km : Module String) (kmEnt : String)
    (m_sq : Module String) (sqEnt : String)
    (m_perm : Module String) (permEnt : String)
    (m_fits : Module String) : Module String :=
  ⟨(rimDriverMod kmEnt sqEnt permEnt wtEntry bqEntry).procs ++
   (sweepLoopMod ("dyn:" ++ dynInit) ("dyn:" ++ dynAdd) ("dyn:" ++ dynDel)
      ("dyn:" ++ dynFlip) ("dyn:" ++ dynQuery)).procs ++
   (renameModule ("dyn:" ++ ·) m_dyn).procs ++
   (renameModule ("wt:" ++ ·) m_wt).procs ++
   (renameModule ("bq:" ++ ·) m_bq).procs ++
   (renameModule ("std:" ++ ·) rimStdPrepMod).procs ++
   (renameModule ("km:" ++ ·) m_km).procs ++
   (renameModule ("sqe:" ++ ·) m_sq).procs ++
   (renameModule ("pe:" ++ ·) m_perm).procs ++
   (renameModule ("pos:" ++ ·) rimPostMod).procs ++
   (renameModule ("fit:" ++ ·) m_fits).procs⟩

end

private theorem prefix_injective (pfx : String) : Function.Injective (pfx ++ ·) := by
  intro x y h
  have hl := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at hl
  exact String.toList_inj.mp (List.append_cancel_left hl)

private theorem no_colon_ne_prefix {s pfx : String} (hs : ':' ∉ s.toList) (hp : ':' ∈ pfx.toList)
    (b : String) : s ≠ pfx ++ b := by
  intro heq
  have hl := congrArg String.toList heq
  rw [String.toList_append] at hl
  exact hs (hl ▸ List.mem_append_left _ hp)

private theorem prefix_ne_of_first_two {p1 p2 : String}
    (h : p1.toList.take 2 ≠ p2.toList.take 2) (h1 : 2 ≤ p1.toList.length) (h2 : 2 ≤ p2.toList.length)
    (a b : String) : p1 ++ a ≠ p2 ++ b := by
  intro heq
  have hl := congrArg (fun s => s.toList.take 2) heq
  rw [String.toList_append, String.toList_append, List.take_append_of_le_length h1,
      List.take_append_of_le_length h2] at hl
  exact h hl

private theorem nodup_prefixed_chain (top : List String) (htop_nd : top.Nodup)
    (htop_nc : ∀ s ∈ top, ':' ∉ s.toList)
    (ms : List (String × Module String))
    (hms_nd : ∀ p ∈ ms, p.2.names.Nodup)
    (hms_col : ∀ p ∈ ms, ':' ∈ p.1.toList ∧ 2 ≤ p.1.toList.length)
    (hms_pfx : (ms.map fun p => p.1.toList.take 2).Nodup) :
    (top ++ (ms.flatMap fun p => (renameModule (p.1 ++ ·) p.2).names)).Nodup := by
  have hflat : (ms.flatMap fun p => (renameModule (p.1 ++ ·) p.2).names).Nodup := by
    induction ms with
    | nil => simp
    | cons a tl ih =>
      simp only [List.flatMap_cons, List.map_cons, List.nodup_cons] at hms_pfx ⊢
      rw [List.nodup_append]
      refine ⟨renameModule_names_nodup (prefix_injective a.1) (hms_nd a (by simp)),
        ih (fun p hp => hms_nd p (by simp [hp])) (fun p hp => hms_col p (by simp [hp])) hms_pfx.2,
        fun x hx y hy => ?_⟩
      rw [renameModule_names] at hx
      obtain ⟨sx, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨p, hp, hy'⟩ := List.mem_flatMap.mp hy
      rw [renameModule_names] at hy'
      obtain ⟨sy, _, rfl⟩ := List.mem_map.mp hy'
      have hne : a.1.toList.take 2 ≠ p.1.toList.take 2 := fun hEq =>
        hms_pfx.1 (hEq ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
      exact prefix_ne_of_first_two hne (hms_col a (by simp)).2 (hms_col p (by simp [hp])).2 sx sy
  rw [List.nodup_append]
  refine ⟨htop_nd, hflat, fun x hx y hy => ?_⟩
  obtain ⟨p, hp, hy'⟩ := List.mem_flatMap.mp hy
  rw [renameModule_names] at hy'
  obtain ⟨sy, _, rfl⟩ := List.mem_map.mp hy'
  exact no_colon_ne_prefix (htop_nc x hx) (hms_col p hp).1 sy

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

private theorem rimDriverMod_noRand (kmEnt sqEnt permEnt wtEntry bqEntry : String) :
    (rimDriverMod kmEnt sqEnt permEnt wtEntry bqEntry).NoRand := by
  unfold rimDriverMod; wram_no_rand

private theorem findRimMod_noRand
    {m_dyn m_wt m_bq m_km m_sq m_perm m_fits : Module String}
    (hdyn : m_dyn.NoRand) (hwt : m_wt.NoRand) (hbq : m_bq.NoRand)
    (hkm : m_km.NoRand) (hsq : m_sq.NoRand) (hperm : m_perm.NoRand) (hfits : m_fits.NoRand)
    (dynInit dynAdd dynDel dynFlip dynQuery wtEntry bqEntry kmEnt sqEnt permEnt : String) :
    (findRimMod m_dyn dynInit dynAdd dynDel dynFlip dynQuery
      m_wt wtEntry m_bq bqEntry m_km kmEnt m_sq sqEnt m_perm permEnt m_fits).NoRand := by
  intro q hq idx
  simp only [findRimMod, List.mem_append] at hq
  rcases hq with (((((((((hq | hq) | hq) | hq) | hq) | hq) | hq) | hq) | hq) | hq) | hq
  · exact rimDriverMod_noRand kmEnt sqEnt permEnt wtEntry bqEntry q hq idx
  · exact sweepLoopMod_noRand _ _ _ _ _ q hq idx
  · exact renameModule_noRand _ hdyn q hq idx
  · exact renameModule_noRand _ hwt q hq idx
  · exact renameModule_noRand _ hbq q hq idx
  · exact renameModule_noRand _ rimStdPrepMod_noRand q hq idx
  · exact renameModule_noRand _ hkm q hq idx
  · exact renameModule_noRand _ hsq q hq idx
  · exact renameModule_noRand _ hperm q hq idx
  · exact renameModule_noRand _ rimPostMod_noRand q hq idx
  · exact renameModule_noRand _ hfits q hq idx

private theorem findRimMod_names_nodup
    {m_dyn m_wt m_bq m_km m_sq m_perm m_fits : Module String}
    (hdyn : m_dyn.names.Nodup) (hwt : m_wt.names.Nodup) (hbq : m_bq.names.Nodup)
    (hkm : m_km.names.Nodup) (hsq : m_sq.names.Nodup) (hperm : m_perm.names.Nodup)
    (hfits : m_fits.names.Nodup)
    (dynInit dynAdd dynDel dynFlip dynQuery wtEntry bqEntry kmEnt sqEnt permEnt : String) :
    (findRimMod m_dyn dynInit dynAdd dynDel dynFlip dynQuery
      m_wt wtEntry m_bq bqEntry m_km kmEnt m_sq sqEnt m_perm permEnt m_fits).names.Nodup := by
  let topNames : List String :=
    ["rimPrep", "rimPostWidth", "findRimEntry", "sweepDelete", "sweepExpose", "clearingSweep"]
  let ms : List (String × Module String) :=
    [("dyn:", m_dyn), ("wt:", m_wt), ("bq:", m_bq), ("std:", rimStdPrepMod),
     ("km:", m_km), ("sqe:", m_sq), ("pe:", m_perm), ("pos:", rimPostMod), ("fit:", m_fits)]
  have hmap_eq : (findRimMod m_dyn dynInit dynAdd dynDel dynFlip dynQuery
      m_wt wtEntry m_bq bqEntry m_km kmEnt m_sq sqEnt m_perm permEnt m_fits).names =
      topNames ++ (ms.flatMap fun p => (renameModule (p.1 ++ ·) p.2).names) := by
    simp [findRimMod, Module.names, rimDriverMod, sweepLoopMod, topNames, ms, List.append_assoc]
  rw [hmap_eq]
  refine nodup_prefixed_chain topNames (by decide) (by decide) ms ?_ ?_
    (by simp only [ms, List.map_cons, List.map_nil]; decide)
  · intro p hp
    simp only [ms, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hdyn
    · exact hwt
    · exact hbq
    · exact rimStdPrepMod_names_nodup
    · exact hkm
    · exact hsq
    · exact hperm
    · exact rimPostMod_names_nodup
    · exact hfits
  · intro p hp
    simp only [ms, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)

/-- **Theorem 9.1 (Finding a vortex boundary, Section 9; Section 2,
"Module contracts"):** given the module contracts of the dynamic
bounded-treewidth MSO₂ structure (`DynMSO2Contract`), the linear-time width test
(`WidthTestContract`), and the bounded-width MSO₂ witness query (`BagQueryContract`), constructs
one deterministic Word-RAM module satisfying `FindRimContract`. -/
public theorem findRimContract_of_contracts :
    DynMSO2Contract → WidthTestContract → BagQueryContract → FindRimContract := by
  rintro hDynC hWtC hBqC
  obtain ⟨c_dyn, θ_dyn, e_dyn, _, _, _, hc_dyn, hθ_dyn, _, _, hbd_dyn,
    m_dyn, dynInit, dynAdd, dynDel, dynFlip, dynQuery, _,
    hnr_dyn, hnd_dyn, _, _, _, _, _, _, hmeets_dyn⟩ := hDynC
  obtain ⟨C_wt, θ_wt, e_wt, _, _, _, hC_wt, hθ_wt, _, _, hbd_wt,
    m_wt, wtEntry, _, hnr_wt, hnd_wt, _, _, hmeets_wt⟩ := hWtC
  obtain ⟨C_bq, θ_bq, e_bq, _, _, _, hC_bq, hθ_bq, _, _, hbd_bq,
    m_bq, bqEntry, _, hnr_bq, hnd_bq, _, _, hmeets_bq⟩ := hBqC
  obtain ⟨T_km, m_km, kmEnt, hT_km, hnr_km, hnd_km, _, hmeets_km⟩ :=
    ceEval2_of_computable primrec_rimKMiss.to_comp
  obtain ⟨T_sq, m_sq, sqEnt, hT_sq, hnr_sq, hnd_sq, _, hmeets_sq⟩ :=
    ceEmitList2_of_computable (primrec_squareGridDynFormula_encode.comp primrec_rimParam).to_comp
  obtain ⟨T_perm, m_perm, permEnt, hT_perm, hnr_perm, hnd_perm, _, hmeets_perm⟩ :=
    ceEmitList2_of_computable (primrec_permittedPairFormula_encode.comp Primrec.fst).to_comp
  obtain ⟨θ_rim, dT_rim, T_fits, hθ_rim, hT_fits, hT_fits_poly, hθ_ge,
    m_fits, fitsEnt, hnr_fits, hnd_fits, hmem_fits, hmeets_fits⟩ :=
    codeEval_fitsEntry2 (rimThreshold_computable hT_km hT_sq hT_perm hθ_dyn hθ_wt hθ_bq)
  refine ⟨rimBudget T_km T_sq T_perm c_dyn C_wt C_bq,
    θ_rim,
    rimBudgetExp e_dyn e_wt e_bq,
    5, dT_rim, T_fits,
    rimBudget_almostLinear hT_km hT_sq hT_perm hc_dyn hC_wt hC_bq,
    hθ_rim, hT_fits, hT_fits_poly,
    fun d b N hN => rimBudget_le_pow hbd_dyn hbd_wt hbd_bq d b N (le_trans (hθ_ge (d, b)) hN),
    findRimMod m_dyn dynInit dynAdd dynDel dynFlip dynQuery
      m_wt wtEntry m_bq bqEntry m_km kmEnt m_sq sqEnt m_perm permEnt m_fits,
    "findRimEntry", "fit:" ++ fitsEnt,
    findRimMod_noRand hnr_dyn hnr_wt hnr_bq hnr_km hnr_sq hnr_perm hnr_fits
      dynInit dynAdd dynDel dynFlip dynQuery wtEntry bqEntry kmEnt sqEnt permEnt,
    findRimMod_names_nodup hnd_dyn hnd_wt hnd_bq hnd_km hnd_sq hnd_perm hnd_fits
      dynInit dynAdd dynDel dynFlip dynQuery wtEntry bqEntry kmEnt sqEnt permEnt,
    ?_, ?_, ?_⟩
  · simp [findRimMod, rimDriverMod, Module.names]
  · simp only [findRimMod, Module.names, List.map_append, List.mem_append]
    right
    change "fit:" ++ fitsEnt ∈ (renameModule ("fit:" ++ ·) m_fits).names
    rw [renameModule_names]
    exact List.mem_map.mpr ⟨fitsEnt, hmem_fits, rfl⟩
  · intro w P idx hPl
    obtain ⟨h10, hPl_fits'⟩ := placed_append_split hPl
    obtain ⟨h9, hPl_post'⟩ := placed_append_split h10
    obtain ⟨h8, hPl_pe'⟩ := placed_append_split h9
    obtain ⟨h7, hPl_sqe'⟩ := placed_append_split h8
    obtain ⟨h6, hPl_km'⟩ := placed_append_split h7
    obtain ⟨h5, hPl_std'⟩ := placed_append_split h6
    obtain ⟨h4, hPl_bq'⟩ := placed_append_split h5
    obtain ⟨h3, hPl_wt'⟩ := placed_append_split h4
    obtain ⟨h2, hPl_dyn'⟩ := placed_append_split h3
    obtain ⟨hPl_drv, hPl_sw⟩ := placed_append_split h2
    have hPl_fits : m_fits.Placed P (idx ∘ ("fit:" ++ ·)) := placed_of_renameModule hPl_fits'
    have hPl_post : rimPostMod.Placed P (idx ∘ ("pos:" ++ ·)) := placed_of_renameModule hPl_post'
    have hPl_pe : m_perm.Placed P (idx ∘ ("pe:" ++ ·)) := placed_of_renameModule hPl_pe'
    have hPl_sqe : m_sq.Placed P (idx ∘ ("sqe:" ++ ·)) := placed_of_renameModule hPl_sqe'
    have hPl_km : m_km.Placed P (idx ∘ ("km:" ++ ·)) := placed_of_renameModule hPl_km'
    have hPl_std : rimStdPrepMod.Placed P (idx ∘ ("std:" ++ ·)) := placed_of_renameModule hPl_std'
    have hPl_bq : m_bq.Placed P (idx ∘ ("bq:" ++ ·)) := placed_of_renameModule hPl_bq'
    have hPl_wt : m_wt.Placed P (idx ∘ ("wt:" ++ ·)) := placed_of_renameModule hPl_wt'
    have hPl_dyn : m_dyn.Placed P (idx ∘ ("dyn:" ++ ·)) := placed_of_renameModule hPl_dyn'
    obtain ⟨hDyn_ops, _⟩ := hmeets_dyn w P (idx ∘ ("dyn:" ++ ·)) hPl_dyn
    obtain ⟨hWt_entry, _⟩ := hmeets_wt w P (idx ∘ ("wt:" ++ ·)) hPl_wt
    obtain ⟨hBq_entry, _⟩ := hmeets_bq w P (idx ∘ ("bq:" ++ ·)) hPl_bq
    obtain ⟨hs4, hPl_swp⟩ := placed_append_split hPl_std
    obtain ⟨hs3, hPl_bfs⟩ := placed_append_split hs4
    obtain ⟨hs2, hPl_sh⟩ := placed_append_split hs3
    obtain ⟨hPl_arr, hPl_inc⟩ := placed_append_split hs2
    obtain ⟨hAug, hRev, hLP⟩ := sweepPrepMod_meets (w := w) hPl_swp hPl_arr
    have hInc : 1 < 2 ^ w → _ := fun hw => incMod_incBuild_meets hw hPl_arr hPl_inc
    have hShad : 1 < 2 ^ w → _ := fun hw => simpleShadowMod_simpleShadow_meets hw hPl_sh
    have hBfs := bfsMod_bfs_meets (w := w) hPl_bfs
    have hKm := hmeets_km w P (idx ∘ ("km:" ++ ·)) hPl_km
    have hSq := hmeets_sq w P (idx ∘ ("sqe:" ++ ·)) hPl_sqe
    have hPerm := hmeets_perm w P (idx ∘ ("pe:" ++ ·)) hPl_pe
    have hFits := hmeets_fits w P (idx ∘ ("fit:" ++ ·)) hPl_fits
    obtain ⟨hExt, hTd, hBQ, hTrace⟩ := rimPostMod_meets (w := w) hPl_post
    have hPrep : ∀ d b, Meets w P (idx "rimPrep") (rimPrepSpec w d b) := fun d b =>
      rimPrep_meets (get_proc hPl_drv "rimPrep") hAug hInc hShad hBfs hRev hLP
    have hSweep : ∀ d b, Meets w P (idx "clearingSweep") (clearingSweepSpec w d b
        (c_dyn (rimKDyn d b, 1, (squareGridDynFormula (rimParam d b)).encode))) := fun d b => by
      obtain ⟨Rep, _, hRep_blk, hI, hA, hD, hF, hQ⟩ :=
        hDyn_ops (rimKDyn d b) 1 (squareGridDynFormula (rimParam d b))
          (squareGridDynFormula_isOneFreeVertex (rimParam d b))
      exact sweepLoopMod_meets hRep_blk hPl_sw hI hA hD hF hQ
    have hPostWt : Meets w P (idx "rimPostWidth") (rimPostWidthSpec w C_wt) :=
      rimPostWidth_meets (get_proc hPl_drv "rimPostWidth") hExt hInc hShad hWt_entry hTd hBQ
    have hEntry := findRimEntry_meets (get_proc hPl_drv "findRimEntry")
      hKm hPrep hSq hSweep hPostWt hPerm (fun d => hBq_entry 7 4 1 2 (permittedPairFormula d)) hTrace
    exact ⟨hEntry, hFits⟩

end MinorDecomp
