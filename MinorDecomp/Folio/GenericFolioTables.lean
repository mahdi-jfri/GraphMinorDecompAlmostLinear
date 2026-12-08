module

public import MinorDecomp.Folio.GenericFolioRowRN
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Runtime canonical row-table generator (`gfGenRowTable`) and `gfTablesMod`

This file builds on `MinorDecomp.Folio.GenericFolioRowRN` to verify `gfGenRowTable`,
`gfTablesMod`, and the primitive-recursive table-size bounds for `[KPS, Lemma 8.1]`.
-/

namespace MinorDecomp

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

/-- Top-level runtime canonical row table generator: writes `rowTable k δ` at `tbl` using
`gfRowGenScratch k δ = 3 * (k + δ)^2 + 2 * (k + δ) + k + 4` words of scratch at `scratch`,
writes `[(rowTable k δ).length, (allCanonicalRowSpecs k δ).length]` to `outMeta[0..1]`,
and returns `0`. -/
wram_def gfGenRowTable (rowRNP : ℕ)
    (k, δ, tbl, scratch, outMeta) {
  K := k + δ
  assign := scratch
  constBuf := assign + k
  pairsU := constBuf + (2 * K + 2)
  pairsV := pairsU + K * K
  eBits := pairsV + K * K
  tmpMeta := eBits + K * K
  mem[outMeta] := 0
  mem[outMeta + 1] := 0
  for rN in 0 .. K + 1 {
    x := rowRNP(k, δ, rN, tbl, assign, constBuf, pairsU, pairsV, eBits, tmpMeta, outMeta)
  }
  return 0
}

/-- Scratch words needed by `gfGenRowTable k δ` (`O((k + δ)^2)`). -/
def gfRowGenScratch (k δ : ℕ) : ℕ :=
  let K := k + δ
  k + (2 * K + 2) + K * K + K * K + K * K + 2

def gfGenRowTableSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (k, δ) args => ⨆ (tbl : ℕ) (scratch : ℕ) (outMeta : ℕ),
    let K := k + δ
    ⌜args = [k, δ, tbl, scratch, outMeta] ∧
      tbl + (rowTable k δ).length < 2 ^ w ∧
      scratch + gfRowGenScratch k δ < 2 ^ w ∧
      outMeta + 2 < 2 ^ w ∧
      (allCanonicalRowSpecs k δ).length + 2 ^ (K * K) + 2 < 2 ^ w ∧
      K * K + 4 * K + 10 < 2 ^ w⌝ *
    Assn.free tbl (rowTable k δ).length *
    Assn.free scratch (gfRowGenScratch k δ) *
    Assn.block outMeta 2
  post := fun (k, δ) args res => ⨆ (tbl : ℕ) (scratch : ℕ) (outMeta : ℕ),
    ⌜args = [k, δ, tbl, scratch, outMeta] ∧ res = 0⌝ *
    Assn.list tbl (rowTable k δ) *
    Assn.block scratch (gfRowGenScratch k δ) *
    Assn.list outMeta [(rowTable k δ).length, (allCanonicalRowSpecs k δ).length]

/-- Computable step cost of `gfGenRowTable k δ` (independent of `G`). -/
def gfGenRowTableCost (k δ : ℕ) : ℕ :=
  let K := k + δ
  (K + 1) * (K + 1) ^ k *
    (gfBuildConstBufCost k δ + gfEmitEdgeSubsetsCost (K * K) (2 * K + 2) + gfOdomNextCost k + 120) +
  (K + 1) * (gfFillPairsCost K + 20 * k + 150) + 200

private lemma free_split_rowGenScratch (k δ scratch : ℕ) :
    let K := k + δ
    let p1 := scratch + k
    let p2 := p1 + (2 * K + 2)
    let p3 := p2 + K * K
    let p4 := p3 + K * K
    let p5 := p4 + K * K
    Assn.free scratch (gfRowGenScratch k δ) =
      Assn.free scratch k * Assn.free p1 (2 * K + 2) *
      Assn.free p2 (K * K) * Assn.free p3 (K * K) *
      Assn.free p4 (K * K) * Assn.free p5 2 := by
  dsimp only [gfRowGenScratch]
  wr_set K := k + δ
  have hsum : k + (2 * K + 2) + K * K + K * K + K * K + 2 =
      k + ((2 * K + 2) + (K * K + (K * K + (K * K + 2)))) := by wr_omega
  rw [hsum, Assn.free_add, Assn.free_add, Assn.free_add, Assn.free_add, Assn.free_add]
  change Assn.free scratch k * (Assn.free (scratch + k) (2 * K + 2) *
    (Assn.free (scratch + k + (2 * K + 2)) (K * K) *
      (Assn.free (scratch + k + (2 * K + 2) + K * K) (K * K) *
        (Assn.free (scratch + k + (2 * K + 2) + K * K + K * K) (K * K) *
          Assn.free (scratch + k + (2 * K + 2) + K * K + K * K + K * K) 2)))) = _
  ac_rfl

private lemma repack_rowGenScratch (k δ scratch : ℕ) :
    let K := k + δ
    let p1 := scratch + k
    let p2 := p1 + (2 * K + 2)
    let p3 := p2 + K * K
    let p4 := p3 + K * K
    let p5 := p4 + K * K
    Assn.block scratch k * Assn.block p1 (2 * K + 2) *
    Assn.block p2 (K * K) * Assn.block p3 (K * K) *
    Assn.block p4 (K * K) * Assn.block p5 2 =
      Assn.block scratch (gfRowGenScratch k δ) := by
  dsimp only [gfRowGenScratch]
  wr_set K := k + δ
  rw [show k + (2 * K + 2) + K * K + K * K + K * K + 2 =
    k + ((2 * K + 2) + (K * K + (K * K + (K * K + 2)))) by wr_omega]
  repeat rw [Assn.block_add]
  simp only [Nat.add_assoc]; ac_rfl

set_option maxHeartbeats 400000 in
theorem gfGenRowTable_meets {w : ℕ} {prog : Program} {f rowRNP : ℕ}
    (hp : prog.procs[f]? = some (gfGenRowTable rowRNP))
    (hrowRN : Meets w prog rowRNP ((gfGenRowTableRNSpec w).withCost fun x _ =>
      gfGenRowTableRNCost x.1 x.2.1)) :
    Meets w prog f ((gfGenRowTableSpec w).withCost fun x _ => gfGenRowTableCost x.1 x.2) := by
  sep_enter ⟨k, δ⟩ with htblW hscrW homW hnrW hKW
  wr_set K := k + δ
  wr_set rTbl := rowTable k δ
  have h1w : 1 < 2 ^ w := by wr_omega
  have h2w : 2 < 2 ^ w := by wr_omega
  have hK2_w : (k + δ) * (k + δ) < 2 ^ w := by dsimp only [K] at hKW; wr_omega
  have hp1_w : scratch + k < 2 ^ w := by unfold gfRowGenScratch at hscrW; dsimp only at hscrW; wr_omega
  have hp2_w : scratch + k + (2 * K + 2) < 2 ^ w := by unfold gfRowGenScratch at hscrW; dsimp only [K] at hscrW ⊢; wr_omega
  have hp3_w : scratch + k + (2 * K + 2) + K * K < 2 ^ w := by unfold gfRowGenScratch at hscrW; dsimp only [K] at hscrW ⊢; wr_omega
  have hp4_w : scratch + k + (2 * K + 2) + K * K + K * K < 2 ^ w := by unfold gfRowGenScratch at hscrW; dsimp only [K] at hscrW ⊢; wr_omega
  have hp5_w : scratch + k + (2 * K + 2) + K * K + K * K + K * K < 2 ^ w := by unfold gfRowGenScratch at hscrW; dsimp only [K] at hscrW ⊢; wr_omega
  sep_apply free_split_rowGenScratch k δ scratch
  sep_step -- K := k + δ
  sep_step -- assign
  sep_step -- constBuf
  sep_step -- pairsU
  subst pairsU
  sep_step -- pairsV
  subst pairsV
  sep_step -- eBits
  subst eBits
  sep_step -- tmpMeta
  subst tmpMeta
  wr_set assignA := scratch
  wr_set cbA := assignA + k
  wr_set pUA := cbA + (2 * K + 2)
  wr_set pVA := pUA + K * K
  wr_set ebA := pVA + K * K
  wr_set tmA := ebA + K * K
  have htmW : tmA + 2 < 2 ^ w := by
    unfold gfRowGenScratch at hscrW
    dsimp only [K, assignA, cbA, pUA, pVA, ebA, tmA] at hscrW ⊢
    wr_omega
  refine se_unpack_block (pre := [Assn.free tbl rTbl.length, Assn.free assignA k,
      Assn.free cbA (2 * K + 2), Assn.free pUA (K * K), Assn.free pVA (K * K),
      Assn.free ebA (K * K), Assn.free tmA 2]) (post := []) fun om0 hom0 => ?_
  rcases om0 with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩ <;> simp at hom0
  sep_step -- mem[outMeta] := 0
  sep_step -- mem[outMeta + 1] := 0
  have hom_zero : (([v0, v1].set 0 0).set 1 0) =
      [((rowSpecsPrefix k δ 0).flatMap RowSpec.encodeFlat).length, (rowSpecsPrefix k δ 0).length] := by
    simp [rowSpecsPrefix, List.set]
  sep_apply (congrArg (Assn.list outMeta) hom_zero)
  have htbl0_sp : Assn.free tbl rTbl.length =
      Assn.list tbl ((rowSpecsPrefix k δ 0).flatMap RowSpec.encodeFlat ++
        List.replicate (rTbl.length - ((rowSpecsPrefix k δ 0).flatMap RowSpec.encodeFlat).length) 0) := by
    simp [rowSpecsPrefix, Assn.free]
  sep_apply htbl0_sp
  sep_apply (Assn.free_le_block assignA k)
  sep_apply (Assn.free_le_block cbA (2 * K + 2))
  sep_apply (Assn.free_le_block pUA (K * K))
  sep_apply (Assn.free_le_block pVA (K * K))
  sep_apply (Assn.free_le_block ebA (K * K))
  sep_apply (Assn.free_le_block tmA 2)
  sep_for fun rN =>
    let specsP := rowSpecsPrefix k δ rN
    let wordsP := specsP.flatMap RowSpec.encodeFlat
    ⟨[k, δ, tbl, scratch, outMeta, K, assignA, cbA, pUA, pVA, ebA, tmA, rN, 0],
     True,
     (K + 1 - rN) * (gfGenRowTableRNCost k δ + 25) + 30,
     [Assn.list tbl (wordsP ++ List.replicate (rTbl.length - wordsP.length) 0),
      Assn.block assignA k,
      Assn.block cbA (2 * K + 2),
      Assn.block pUA (K * K),
      Assn.block pVA (K * K),
      Assn.block ebA (K * K),
      Assn.block tmA 2,
      Assn.list outMeta [wordsP.length, specsP.length]]⟩
  · sep_step from (k, δ, rN)
  have hfull_specs : rowSpecsPrefix k δ (K + 1) = allCanonicalRowSpecs k δ := rowSpecsPrefix_full k δ
  have hfull_words : (rowSpecsPrefix k δ (K + 1)).flatMap RowSpec.encodeFlat = rTbl := by
    rw [hfull_specs]; rfl
  sep_apply (congrArg (Assn.list tbl) (show (rowSpecsPrefix k δ (K + 1)).flatMap RowSpec.encodeFlat ++
      List.replicate (rTbl.length - ((rowSpecsPrefix k δ (K + 1)).flatMap RowSpec.encodeFlat).length) 0 = rTbl by
    rw [hfull_words]; simp))
  sep_apply (congrArg (Assn.list outMeta) (show [((rowSpecsPrefix k δ (K + 1)).flatMap RowSpec.encodeFlat).length,
      (rowSpecsPrefix k δ (K + 1)).length] = [rTbl.length, (allCanonicalRowSpecs k δ).length] by
    rw [hfull_words, hfull_specs]))
  sep_apply (repack_rowGenScratch k δ scratch)
  sep_step -- return 0
  unfold gfGenRowTableCost gfGenRowTableRNCost; dsimp only [K]; simp only [Nat.sub_zero]
  push_cast; ring_nf; wr_linarith

/-! ## Section 5: Deterministic module `gfTablesMod` and primitive-recursive bounds -/

/-- Deterministic parameter-free module bundling the runtime table generators for `[KPS, Lemma 8.1]`. -/
def gfTablesMod : Module String :=
  ⟨[("gfNextComb", fun _ => gfNextComb),
    ("gfGenSubTable", fun idx => gfGenSubTable (idx "copySlice") (idx "gfNextComb")),
    ("gfOdomNext", fun _ => gfOdomNext),
    ("gfFillPairs", fun _ => gfFillPairs),
    ("gfBuildConstBuf", fun _ => gfBuildConstBuf),
    ("gfEmitEdgeSubsets", fun idx => gfEmitEdgeSubsets (idx "copySlice") (idx "fill") (idx "gfOdomNext")),
    ("gfGenRowTableStep", fun idx => gfGenRowTableStep (idx "gfOdomNext")
      (idx "gfBuildConstBuf") (idx "gfEmitEdgeSubsets")),
    ("gfGenRowTableRN", fun idx => gfGenRowTableRN (idx "fill")
      (idx "gfFillPairs") (idx "gfGenRowTableStep")),
    ("gfGenRowTable", fun idx => gfGenRowTable (idx "gfGenRowTableRN"))]⟩

theorem gfTablesMod_noRand : gfTablesMod.NoRand := by
  unfold gfTablesMod; wram_no_rand

/-- Primitive recursion of natural-number exponentiation `(a, b) ↦ a ^ b`. -/
theorem primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

/-- Closed-form computable upper bound on `(subsetsOfSize (2 * k + δ) (k + δ)).length`. -/
def gfNumSubBound (k δ : ℕ) : ℕ :=
  2 ^ (2 * k + δ)

/-- Closed-form computable upper bound on `(allCanonicalRowSpecs k δ).length`. -/
def gfNumRowsBound (k δ : ℕ) : ℕ :=
  (k + δ + 1) * (k + δ + 1) ^ k * 2 ^ ((k + δ) * (k + δ))

/-- Closed-form computable upper bound on `(rowTable k δ).length`. -/
def gfRowTblBound (k δ : ℕ) : ℕ :=
  gfNumRowsBound k δ * (2 * (k + δ) * (k + δ) + 2 * (k + δ) + 2)

theorem subsetsOfSize_length_le_bound (k δ : ℕ) :
    (subsetsOfSize (2 * k + δ) (k + δ)).length ≤ gfNumSubBound k δ :=
  subsetsOfSize_length_le (2 * k + δ) (k + δ)

theorem allCanonicalRowSpecs_length_le_bound (k δ : ℕ) :
    (allCanonicalRowSpecs k δ).length ≤ gfNumRowsBound k δ :=
  allCanonicalRowSpecs_length_le k δ

theorem rowTable_length_le_bound (k δ : ℕ) :
    (rowTable k δ).length ≤ gfRowTblBound k δ :=
  rowTable_length_le k δ

theorem primrec_gfNumSubBound : Primrec₂ gfNumSubBound := by
  unfold gfNumSubBound
  exact primrec_nat_pow.comp (Primrec.const 2)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) Primrec.snd)

theorem primrec_gfNumRowsBound : Primrec₂ gfNumRowsBound := by
  unfold gfNumRowsBound
  have hK : Primrec₂ (fun k δ : ℕ => k + δ) := Primrec.nat_add
  have hK1 : Primrec₂ (fun k δ : ℕ => k + δ + 1) := Primrec.nat_add.comp hK (Primrec.const 1)
  have hpow1 : Primrec₂ (fun k δ : ℕ => (k + δ + 1) ^ k) := primrec_nat_pow.comp hK1 Primrec.fst
  have hK2 : Primrec₂ (fun k δ : ℕ => (k + δ) * (k + δ)) := Primrec.nat_mul.comp hK hK
  have hpow2 : Primrec₂ (fun k δ : ℕ => 2 ^ ((k + δ) * (k + δ))) := primrec_nat_pow.comp (Primrec.const 2) hK2
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp hK1 hpow1) hpow2

theorem primrec_gfRowTblBound : Primrec₂ gfRowTblBound := by
  unfold gfRowTblBound
  have hK : Primrec₂ (fun k δ : ℕ => k + δ) := Primrec.nat_add
  have hK2 : Primrec₂ (fun k δ : ℕ => (k + δ) * (k + δ)) := Primrec.nat_mul.comp hK hK
  have h2K2 : Primrec₂ (fun k δ : ℕ => 2 * (k + δ) * (k + δ)) :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hK) hK
  have h2K : Primrec₂ (fun k δ : ℕ => 2 * (k + δ)) := Primrec.nat_mul.comp (Primrec.const 2) hK
  exact Primrec.nat_mul.comp primrec_gfNumRowsBound
    (Primrec.nat_add.comp (Primrec.nat_add.comp h2K2 h2K) (Primrec.const 2))

theorem primrec_gfGenRowTableCost : Primrec₂ gfGenRowTableCost := by
  unfold gfGenRowTableCost gfBuildConstBufCost gfEmitEdgeSubsetsCost gfOdomNextCost gfFillPairsCost
  have hK : Primrec₂ (fun k δ : ℕ => k + δ) := Primrec.nat_add
  have hK1 : Primrec₂ (fun k δ : ℕ => k + δ + 1) := Primrec.nat_add.comp hK (Primrec.const 1)
  have hK2 : Primrec₂ (fun k δ : ℕ => (k + δ) * (k + δ)) := Primrec.nat_mul.comp hK hK
  have h2K2 : Primrec₂ (fun k δ : ℕ => 2 * (k + δ) + 2) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hK) (Primrec.const 2)
  have hbuild : Primrec₂ (fun k δ : ℕ => (k + δ + 1) * (100 * k + 160) + 100) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp hK1
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 100) Primrec.fst) (Primrec.const 160)))
      (Primrec.const 100)
  have hemit : Primrec₂ (fun k δ : ℕ => 2 ^ ((k + δ) * (k + δ)) * (30 * (2 * (k + δ) + 2) + 210 * ((k + δ) * (k + δ)) + 240) + 30 * ((k + δ) * (k + δ)) + 120) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (primrec_nat_pow.comp (Primrec.const 2) hK2)
          (Primrec.nat_add.comp
            (Primrec.nat_add.comp
              (Primrec.nat_mul.comp (Primrec.const 30) h2K2)
              (Primrec.nat_mul.comp (Primrec.const 210) hK2))
            (Primrec.const 240)))
        (Primrec.nat_mul.comp (Primrec.const 30) hK2))
      (Primrec.const 120)
  have hodom : Primrec₂ (fun k _ : ℕ => 70 * k + 70) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 70) Primrec.fst) (Primrec.const 70)
  have hfillP : Primrec₂ (fun k δ : ℕ => 40 * (k + δ) * (k + δ) + 35 * (k + δ) + 80) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 40) hK) hK)
        (Primrec.nat_mul.comp (Primrec.const 35) hK))
      (Primrec.const 80)
  have hpow : Primrec₂ (fun k δ : ℕ => (k + δ + 1) ^ k) := primrec_nat_pow.comp hK1 Primrec.fst
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp hK1 hpow)
        (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp hbuild hemit) hodom) (Primrec.const 120)))
      (Primrec.nat_mul.comp hK1
        (Primrec.nat_add.comp (Primrec.nat_add.comp hfillP (Primrec.nat_mul.comp (Primrec.const 20) Primrec.fst)) (Primrec.const 150))))
    (Primrec.const 200)

end

end MinorDecomp
