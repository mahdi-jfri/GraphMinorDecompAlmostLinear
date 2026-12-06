module

public import MinorDecomp.Drivers.SmallDecompMinorSearch
public import MinorDecomp.Drivers.DecomposeMain
public import MinorDecomp.Drivers.WidthModule
import Mathlib.Computability.Primrec.List
import WordRAM.Sep.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Verified small-input decomposition module and `SmallDecompositionContract`

This file constructs the single deterministic word-RAM module `smallDecompBundle` and proves
`smallDecompositionContract_of_contracts : SplitContract → RootedMinorContract → LeanContract →
SmallDecompositionContract`, removing `SmallDecompositionContract` from `theorem_2_1_of_contracts`.

For any simple pair `(H, G)` on input `H.encode ++ G.encode`, `smallDecompEntry(a, len, h)` runs in
fixed polynomial workspace `smallDecompositionSpace d H G = (H.size + G.size + 2) ^ (d + 1)` and
computable time `T_sm H.encode G.size`, preserving 100% of its `Assn.block` prefix and trailing
`Assn.free v r`:
1. If `H.n = 0`, emit `[0, 0, 0]` (`emptyTarget_answer`).
2. Test planarity of `H` via `smallPlanarTest` (Wagner's theorem via `K_5` and `K_{3,3}`,
   preserving 100% of its `Assn.block` workspace).
3. Run the capped threshold testers (`rmFits`, and `cappedForcingBound` + `wtFits` in the planar
   branch or `spFits` in the non-planar branch).
4. **Above threshold (`ok ≠ 0`):** run `decomposeQuery`; on a hit write the minor model via
   `writeUnrootedAnswer`, and on a miss run `decomposePlanar` (planar `H`) or `spBound` +
   `runGrowForest` (non-planar `H`), all preserving full `Assn.block` ownership.
5. **Below threshold (`ok = 0`):** `G.n ≤ G.size ≤ θ_tot H.encode ≤ β_sm H.encode`, so call
   `smallMinorFallback` (exhaustive deduplicated `H`-minor search in `O(H.size + G.size)` space,
   emitting `0 :: M.encode` on hit or the single-bag trivial decomposition on miss).
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

/-! ## Elementary helper lemmas -/

/-- Every `AlmostLinear` bound is dominated by a `Computable₂` quadratic function. -/
theorem almostLinear_le_quad {α : Type*} [Primcodable α] {T : α → ℕ → ℕ}
    (h : AlmostLinear T) :
    ∃ B : α → ℕ → ℕ, Computable₂ B ∧ ∀ p N, T p N ≤ B p N := by
  obtain ⟨C, hC, hbd⟩ := h
  refine ⟨fun p N => C p 0 * ((N + 2) * (N + 2)), ?_, fun p N => ?_⟩
  · have hC0 : Computable₂ (fun (p : α) (_ : ℕ) => C p 0) :=
      hC.comp Computable.fst (Computable.const 0)
    have hN2 : Computable₂ (fun (_ : α) (N : ℕ) => N + 2) :=
      Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 2)
    exact Primrec.nat_mul.to_comp.comp hC0 (Primrec.nat_mul.to_comp.comp hN2 hN2)
  · have h0 := hbd p N 0
    simp only [Nat.cast_zero, zero_add, div_one] at h0
    have hr : ((N : ℝ) + 2) ^ ((1 : ℝ) + 1) = ((((N + 2) * (N + 2) : ℕ) : ℝ)) := by
      rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, sq]
      push_cast; rfl
    rw [hr] at h0
    exact_mod_cast h0

/-- Polynomial space bound for `runGrowForest` when `R` and `splitSpaceCoeff` are bounded by
`(G.size + 2) ^ d_sp`. -/
theorem growForest_poly_space_le {R d_sp : ℕ} {G : Graph}
    (hR : R ≤ (G.size + 2) ^ d_sp) :
    let B := G.size + 2
    6 + 2 * growForestHeapBudget R (B ^ d_sp) G ≤ B ^ (2 * d_sp + 16) ∧
    growForestSpace R (B ^ d_sp) G ≤ B ^ (2 * d_sp + 17) := by
  intro B
  have hB2 : 2 ≤ B := by dsimp only [B]; wr_omega
  have hBpos : 0 < B := by wr_omega
  have hBd : 1 ≤ B ^ d_sp := Nat.one_le_pow _ _ hBpos
  have hR' : R ≤ B ^ d_sp := hR
  have hsc : growSpaceCoeff R (B ^ d_sp) ≤ B ^ (d_sp + 8) := by
    unfold growSpaceCoeff
    have h1 : 17 * (6 * R + 1) + 20 + 2 * B ^ d_sp ≤ 141 * B ^ d_sp := by wr_omega
    have h2 : 141 ≤ B ^ 8 :=
      (by decide : 141 ≤ 2 ^ 8).trans (Nat.pow_le_pow_left hB2 8)
    calc 17 * (6 * R + 1) + 20 + 2 * B ^ d_sp
        ≤ 141 * B ^ d_sp := h1
      _ ≤ B ^ 8 * B ^ d_sp := Nat.mul_le_mul_right _ h2
      _ = B ^ (d_sp + 8) := by rw [← Nat.pow_add, Nat.add_comm 8]
  have hrank : growCreditRank (G.n * (3 * R)) + 1 ≤ B ^ (d_sp + 5) := by
    have h1 := growCreditRank_add_one_le (G.n * (3 * R))
    have hlog : Nat.log 2 (G.n * (3 * R)) ≤ G.n * (3 * R) := Nat.log_le_self 2 _
    have hGn : G.n ≤ B := by dsimp only [B, Graph.size]; wr_omega
    have hprod : G.n * (3 * R) ≤ 3 * B ^ (d_sp + 1) := by
      have : G.n * R ≤ B * B ^ d_sp := Nat.mul_le_mul hGn hR'
      rw [pow_succ']
      wr_nlinarith
    have hBd1 : 1 ≤ B ^ (d_sp + 1) := Nat.one_le_pow _ _ hBpos
    have hlin : 3 * (Nat.log 2 (G.n * (3 * R)) + 1) ≤ 12 * B ^ (d_sp + 1) := by wr_nlinarith
    have h12 : 12 ≤ B ^ 4 :=
      (by decide : 12 ≤ 2 ^ 4).trans (Nat.pow_le_pow_left hB2 4)
    calc growCreditRank (G.n * (3 * R)) + 1
        ≤ 12 * B ^ (d_sp + 1) := h1.trans hlin
      _ ≤ B ^ 4 * B ^ (d_sp + 1) := Nat.mul_le_mul_right _ h12
      _ = B ^ (d_sp + 5) := by rw [← Nat.pow_add, show 4 + (d_sp + 1) = d_sp + 5 by wr_omega]
  have hbud : growForestHeapBudget R (B ^ d_sp) G ≤ B ^ (2 * d_sp + 14) := by
    unfold growForestHeapBudget
    have hsz : G.size ≤ B := by dsimp only [B]; wr_omega
    calc growSpaceCoeff R (B ^ d_sp) * G.size * (growCreditRank (G.n * (3 * R)) + 1)
        ≤ B ^ (d_sp + 8) * B * B ^ (d_sp + 5) :=
          Nat.mul_le_mul (Nat.mul_le_mul hsc hsz) hrank
      _ = B ^ (2 * d_sp + 14) := by
          rw [← pow_succ, ← Nat.pow_add, show d_sp + 8 + 1 + (d_sp + 5) = 2 * d_sp + 14 by wr_omega]
  have h6_2 : 6 + 2 * growForestHeapBudget R (B ^ d_sp) G ≤ B ^ (2 * d_sp + 16) := by
    have h6 : 6 ≤ 2 * B ^ (2 * d_sp + 14) := by
      have : 4 ≤ B ^ (2 * d_sp + 14) :=
        (by decide : 4 ≤ 2 ^ 2).trans
          ((Nat.pow_le_pow_left hB2 2).trans (Nat.pow_le_pow_right hBpos (by wr_omega)))
      wr_omega
    have h4 : 4 ≤ B ^ 2 := (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left hB2 2)
    calc 6 + 2 * growForestHeapBudget R (B ^ d_sp) G
        ≤ 4 * B ^ (2 * d_sp + 14) := by wr_omega
      _ ≤ B ^ 2 * B ^ (2 * d_sp + 14) := Nat.mul_le_mul_right _ h4
      _ = B ^ (2 * d_sp + 16) := by
          rw [← Nat.pow_add, show 2 + (2 * d_sp + 14) = 2 * d_sp + 16 by wr_omega]
  have hsp : growForestSpace R (B ^ d_sp) G ≤ B ^ (2 * d_sp + 17) := by
    unfold growForestSpace
    have h16 : 16 * G.n + 12 * G.m + 40 ≤ 56 * B := by
      dsimp only [B, Graph.size]; wr_omega
    have h56 : 56 * B ≤ B ^ (2 * d_sp + 14) := by
      have h64 : 56 ≤ B ^ 6 := (by decide : 56 ≤ 2 ^ 6).trans (Nat.pow_le_pow_left hB2 6)
      calc 56 * B ≤ B ^ 6 * B := Nat.mul_le_mul_right B h64
        _ = B ^ 7 := by rw [← pow_succ]
        _ ≤ B ^ (2 * d_sp + 14) := Nat.pow_le_pow_right hBpos (by wr_omega)
    have h8 : 8 ≤ B ^ 3 := (by decide : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left hB2 3)
    calc 16 * G.n + 12 * G.m + 3 * growForestHeapBudget R (B ^ d_sp) G + 40
        ≤ 4 * B ^ (2 * d_sp + 14) := by wr_omega
      _ ≤ 8 * B ^ (2 * d_sp + 14) := by wr_omega
      _ ≤ B ^ 3 * B ^ (2 * d_sp + 14) := Nat.mul_le_mul_right _ h8
      _ = B ^ (2 * d_sp + 17) := by
          rw [← Nat.pow_add, show 3 + (2 * d_sp + 14) = 2 * d_sp + 17 by wr_omega]
  exact ⟨h6_2, hsp⟩

/-- Merge a prefix block with a threshold-tester output `(b ↦ x) * Assn.block (b + 1) (c - (b + 1))`. -/
private theorem merge_prefix_fits {a b c x : ℕ} (hab : a ≤ b) (hbc : b + 1 ≤ c) :
    Assn.block a (b - a) * (b ↦ x) * Assn.block (b + 1) (c - (b + 1)) ≤ Assn.block a (c - a) := by
  have h1 : (b ↦ x) ≤ Assn.block b 1 := pt_le_block b x
  calc Assn.block a (b - a) * (b ↦ x) * Assn.block (b + 1) (c - (b + 1))
      ≤ Assn.block a (b - a) * Assn.block b 1 * Assn.block (b + 1) (c - (b + 1)) := by gcongr
    _ = Assn.block a (c - a) := by
        rw [block_merge_eq (by wr_omega), block_merge_eq (by wr_omega)]
        exact congrArg (Assn.block a) (by wr_omega)

/-- Merge a prefix block with a header-and-body block `(b ↦ p) * (b + 1 ↦ q) * Assn.block (b + 2) (c - (b + 2))`. -/
private theorem merge_prefix_hdr2 {a b c p q : ℕ} (hab : a ≤ b) (hbc : b + 2 ≤ c) :
    Assn.block a (b - a) * (b ↦ p) * (b + 1 ↦ q) * Assn.block (b + 2) (c - (b + 2)) ≤
      Assn.block a (c - a) := by
  have h1 : (b ↦ p) ≤ Assn.block b 1 := pt_le_block b p
  have h2 : (b + 1 ↦ q) ≤ Assn.block (b + 1) 1 := pt_le_block (b + 1) q
  calc Assn.block a (b - a) * (b ↦ p) * (b + 1 ↦ q) * Assn.block (b + 2) (c - (b + 2))
      ≤ Assn.block a (b - a) * Assn.block b 1 * Assn.block (b + 1) 1 *
          Assn.block (b + 2) (c - (b + 2)) := by gcongr
    _ = Assn.block a (c - a) := by
        rw [block_merge_eq (by wr_omega), block_merge_eq (by wr_omega), block_merge_eq (by wr_omega)]
        exact congrArg (Assn.block a) (by wr_omega)

/-- Merge a prefix block with the output of `testUnrooted` (`[h3, v)`). -/
private theorem merge_prefix_query {a h3 outPtr v : ℕ} {rowsList words : List ℕ}
    (ha : a ≤ h3) (hlo : h3 + rowsList.length + 2 ≤ outPtr)
    (hhi : outPtr + words.length ≤ v) :
    Assn.block a (h3 - a) * Assn.list h3 rowsList *
      (h3 + rowsList.length ↦ outPtr) * (h3 + rowsList.length + 1 ↦ words.length) *
      Assn.block (h3 + rowsList.length + 2) (outPtr - (h3 + rowsList.length + 2)) *
      Assn.list outPtr words *
      Assn.block (outPtr + words.length) (v - (outPtr + words.length)) ≤
      Assn.block a (v - a) := by
  have h1 : Assn.list h3 rowsList ≤ Assn.block h3 rowsList.length := Assn.list_le_block rfl
  have h2 : (h3 + rowsList.length ↦ outPtr) * (h3 + rowsList.length + 1 ↦ words.length) *
      Assn.block (h3 + rowsList.length + 2) (outPtr - (h3 + rowsList.length + 2)) *
      Assn.list outPtr words *
      Assn.block (outPtr + words.length) (v - (outPtr + words.length)) ≤
      Assn.block (h3 + rowsList.length) (v - (h3 + rowsList.length)) :=
    headerOut_le_block hlo hhi
  have hrearr :
      Assn.block a (h3 - a) * Assn.list h3 rowsList *
        (h3 + rowsList.length ↦ outPtr) * (h3 + rowsList.length + 1 ↦ words.length) *
        Assn.block (h3 + rowsList.length + 2) (outPtr - (h3 + rowsList.length + 2)) *
        Assn.list outPtr words *
        Assn.block (outPtr + words.length) (v - (outPtr + words.length)) =
      Assn.block a (h3 - a) * Assn.list h3 rowsList *
        ((h3 + rowsList.length ↦ outPtr) * (h3 + rowsList.length + 1 ↦ words.length) *
          Assn.block (h3 + rowsList.length + 2) (outPtr - (h3 + rowsList.length + 2)) *
          Assn.list outPtr words *
          Assn.block (outPtr + words.length) (v - (outPtr + words.length))) := by ac_rfl
  rw [hrearr]
  calc _ ≤ Assn.block a (h3 - a) * Assn.block h3 rowsList.length *
            Assn.block (h3 + rowsList.length) (v - (h3 + rowsList.length)) := by gcongr
    _ = Assn.block a (v - a) := by
        rw [block_merge_eq (by wr_omega), block_merge_eq (by wr_omega)]
        exact congrArg (Assn.block a) (by wr_omega)

/-! ## Bounds: exponent `d`, structural bound `β_sm`, and computable time `T_sm` -/

/-- Base exponent ensuring every single stage of `smallDecompEntry` fits in `(H.size + G.size + 2) ^ d0`. -/
def smallDecompStageExp (d_sp dF_sp d_wt dF_wt d_rm dF_rm : ℕ) : ℕ :=
  max (3 * (dF_rm + 1))
    (max (2 * (dF_wt + 1))
      (max (2 * (dF_sp + 1))
        (max (3 * d_rm)
          (max (d_wt + 4)
            (max (2 * d_sp + 17) 8)))))

/-- Fixed polynomial space exponent `d` for `smallDecompositionSpace d H G = (H.size + G.size + 2) ^ (d + 1)`. -/
def smallDecompExp (d_sp dF_sp d_wt dF_wt d_rm dF_rm : ℕ) : ℕ :=
  smallDecompStageExp d_sp dF_sp d_wt dF_wt d_rm dF_rm + 3

/-- Combined threshold for `(H, G)` below which `smallMinorFallback` is invoked. -/
def smallDecompThreshold (θ_rm : ℕ × ℕ → ℕ) (θ_wt : ℕ → ℕ) (θ_sp : List ℕ → ℕ)
    (t : List ℕ) : ℕ :=
  let hn := t.getD 0 0
  let k := planarForcingBound hn
  max (θ_rm (0, hn)) (max (max k (θ_wt k)) (θ_sp t))

/-- Structural bound `β_sm` of the small-input module: dominates the planar width bound,
`Split`/`Grow`, and the combined threshold so that below threshold `G.n ≤ G.size ≤ β_sm H.encode`. -/
def smallDecompBeta (R β_sp : List ℕ → ℕ) (θ_rm : ℕ × ℕ → ℕ) (θ_wt : ℕ → ℕ)
    (θ_sp : List ℕ → ℕ) (t : List ℕ) : ℕ :=
  max (max (6 * R t) (β_sp t))
    (max (widthTestBound (planarForcingBound (t.getD 0 0)))
      (smallDecompThreshold θ_rm θ_wt θ_sp t))

/-- Computable upper bound on `smallDecompEntry` step count as a function of `(H.encode, G.size)`. -/
def smallDecompTime
    (R L : List ℕ → ℕ) (C_wt : ℕ → ℕ)
    (B_frm B_rm : ℕ × ℕ → ℕ → ℕ) (B_fwt : ℕ → ℕ → ℕ)
    (B_fsp B_bsp B_sp : List ℕ → ℕ → ℕ)
    (t : List ℕ) (N : ℕ) : ℕ :=
  let hn := t.getD 0 0
  let hsz := encodedTargetSize t
  let rows := t.length + hn + 2
  let k := planarForcingBound hn
  let rH := R t
  let lH := L t
  let splitTC := B_sp t N
  let gfTimeBound :=
    growTimeCoeff rH splitTC * N * (3 * (N * (3 * rH) + 1)) +
      (178 * (6 * rH + 1) + 217 * growOutputCoeff rH lH + 2500) * (N + 1) + 2000
  smallPlanarTestTime hsz +
    B_frm (0, hn) (N + rows) +
    (1150 * hn + 200) + B_fwt k N +
    B_fsp t N +
    (B_rm (0, hn) (N + rows) + 17 * t.length + 200) +
    (100 * B_rm (0, hn) (N + rows) + 200) +
    (18 * C_wt k + 160) * (N + 1) +
    B_bsp t N + gfTimeBound +
    smallMinorFallbackTime hsz N + 2000

/-! ## Computability proofs for `smallDecompBeta` and `smallDecompTime` -/

private theorem computable_targetN_sm : Computable (fun t : List ℕ => t.getD 0 0) :=
  (Primrec.list_getD 0).to_comp.comp Computable.id (Computable.const 0)

theorem computable_smallDecompBeta {R β_sp : List ℕ → ℕ} {θ_rm : ℕ × ℕ → ℕ}
    {θ_wt : ℕ → ℕ} {θ_sp : List ℕ → ℕ}
    (hR : Computable R) (hβ : Computable β_sp) (hθrm : Computable θ_rm)
    (hθwt : Computable θ_wt) (hθsp : Computable θ_sp) :
    Computable (smallDecompBeta R β_sp θ_rm θ_wt θ_sp) := by
  unfold smallDecompBeta smallDecompThreshold
  have hk : Computable (fun t : List ℕ => planarForcingBound (t.getD 0 0)) :=
    computable_planarForcingBound.comp computable_targetN_sm
  have hwtb : Computable (fun t : List ℕ => widthTestBound (planarForcingBound (t.getD 0 0))) := by
    unfold widthTestBound
    exact Primrec.nat_mul.to_comp.comp (Computable.const 3)
      (Primrec.nat_add.to_comp.comp hk (Computable.const 1))
  have hthr : Computable (fun t : List ℕ =>
      max (θ_rm (0, t.getD 0 0))
        (max (max (planarForcingBound (t.getD 0 0)) (θ_wt (planarForcingBound (t.getD 0 0)))) (θ_sp t))) :=
    Primrec.nat_max.to_comp.comp
      (hθrm.comp (Computable.pair (Computable.const 0) computable_targetN_sm))
      (Primrec.nat_max.to_comp.comp
        (Primrec.nat_max.to_comp.comp hk (hθwt.comp hk)) hθsp)
  exact Primrec.nat_max.to_comp.comp
    (Primrec.nat_max.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 6) hR) hβ)
    (Primrec.nat_max.to_comp.comp hwtb hthr)

private theorem computable₂_checkMinorCandCost :
    Computable₂ (fun hs gs => checkMinorCandCost hs gs) := by
  unfold checkMinorCandCost checkTaggedMinorCost parseMinorBranchesCost
    checkMinorConnectivityCost minorWordBound
  have h1 : Computable₂ (fun (hs _ : ℕ) => hs) := Computable.fst
  have h2 : Computable₂ (fun (_ gs : ℕ) => gs) := Computable.snd
  have hconst : ∀ c : ℕ, Computable₂ (fun (_ _ : ℕ) => c) := fun c => Computable.const c
  have hadd : ∀ {f g : ℕ → ℕ → ℕ}, Computable₂ f → Computable₂ g →
      Computable₂ (fun a b => f a b + g a b) :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have hmul : ∀ {f g : ℕ → ℕ → ℕ}, Computable₂ f → Computable₂ g →
      Computable₂ (fun a b => f a b * g a b) :=
    fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
  have hlim : Computable₂ (fun hs gs => 2 * (hs + gs) + 3) :=
    hadd (hmul (hconst 2) (hadd h1 h2)) (hconst 3)
  have h14g20 : Computable₂ (fun hs gs => 14 * gs + 20) :=
    hadd (hmul (hconst 14) h2) (hconst 20)
  have hparse : Computable₂ (fun hs gs => 80 * (hs + (2 * (hs + gs) + 3)) + 180) :=
    hadd (hmul (hconst 80) (hadd h1 hlim)) (hconst 180)
  have hconn : Computable₂ (fun hs gs =>
      (hs + 1) * (14 * gs + 180) + (110 * gs + 220) * gs + 200) :=
    hadd (hadd
      (hmul (hadd h1 (hconst 1)) (hadd (hmul (hconst 14) h2) (hconst 180)))
      (hmul (hadd (hmul (hconst 110) h2) (hconst 220)) h2))
      (hconst 200)
  have hedge : Computable₂ (fun hs gs => 150 * hs + 80) :=
    hadd (hmul (hconst 150) h1) (hconst 80)
  exact hadd (hadd (hadd (hadd (hadd h14g20 hparse) hconn) hedge) (hconst 120)) (hconst 120)

private theorem computable₂_hasMinorSearchTime :
    Computable₂ (fun hs gs => hasMinorSearchTime hs gs) := by
  unfold hasMinorSearchTime scanFirstAnswerCost scanDepthRoundCost minorWordBound minorDigitBase
  have h1 : Computable₂ (fun (hs _ : ℕ) => hs) := Computable.fst
  have h2 : Computable₂ (fun (_ gs : ℕ) => gs) := Computable.snd
  have hconst : ∀ c : ℕ, Computable₂ (fun (_ _ : ℕ) => c) := fun c => Computable.const c
  have hadd : ∀ {f g : ℕ → ℕ → ℕ}, Computable₂ f → Computable₂ g →
      Computable₂ (fun a b => f a b + g a b) :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have hmul : ∀ {f g : ℕ → ℕ → ℕ}, Computable₂ f → Computable₂ g →
      Computable₂ (fun a b => f a b * g a b) :=
    fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
  have hpow : ∀ {f g : ℕ → ℕ → ℕ}, Computable₂ f → Computable₂ g →
      Computable₂ (fun a b => f a b ^ g a b) :=
    fun hf hg => (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
  have hlim : Computable₂ (fun hs gs => 2 * (hs + gs) + 3) :=
    hadd (hmul (hconst 2) (hadd h1 h2)) (hconst 3)
  have hbase : Computable₂ (fun hs gs => hs + gs + 2) :=
    hadd (hadd h1 h2) (hconst 2)
  have hstep : Computable₂ (fun hs gs =>
      checkMinorCandCost hs gs + 70 * (2 * (hs + gs) + 3) + 160) :=
    hadd (hadd computable₂_checkMinorCandCost (hmul (hconst 70) hlim)) (hconst 160)
  have hround : Computable₂ (fun hs gs =>
      (checkMinorCandCost hs gs + 70 * (2 * (hs + gs) + 3) + 160) *
        (hs + gs + 2) ^ (2 * (hs + gs) + 3) +
        14 * (2 * (hs + gs) + 3) + 200) :=
    hadd (hadd (hmul hstep (hpow hbase hlim)) (hmul (hconst 14) hlim)) (hconst 200)
  have hfirst : Computable₂ (fun hs gs =>
      (((checkMinorCandCost hs gs + 70 * (2 * (hs + gs) + 3) + 160) *
        (hs + gs + 2) ^ (2 * (hs + gs) + 3) +
        14 * (2 * (hs + gs) + 3) + 200) + 15) *
        ((2 * (hs + gs) + 3) + 1) + 60) :=
    hadd (hmul (hadd hround (hconst 15)) (hadd hlim (hconst 1))) (hconst 60)
  exact hadd hfirst (hconst 250)

theorem computable₂_smallDecompTime
    {R L : List ℕ → ℕ} {C_wt : ℕ → ℕ}
    {B_frm B_rm : ℕ × ℕ → ℕ → ℕ} {B_fwt : ℕ → ℕ → ℕ}
    {B_fsp B_bsp B_sp : List ℕ → ℕ → ℕ}
    (hR : Computable R) (hL : Computable L) (hCwt : Computable C_wt)
    (hBfrm : Computable₂ B_frm) (hBrm : Computable₂ B_rm) (hBfwt : Computable₂ B_fwt)
    (hBfsp : Computable₂ B_fsp) (hBbsp : Computable₂ B_bsp) (hBsp : Computable₂ B_sp) :
    Computable₂ (smallDecompTime R L C_wt B_frm B_rm B_fwt B_fsp B_bsp B_sp) := by
  unfold smallDecompTime
  have hconst : ∀ c : ℕ, Computable₂ (fun (_ : List ℕ) (_ : ℕ) => c) := fun c => Computable.const c
  have hadd : ∀ {f g : List ℕ → ℕ → ℕ}, Computable₂ f → Computable₂ g →
      Computable₂ (fun a b => f a b + g a b) :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have hmul : ∀ {f g : List ℕ → ℕ → ℕ}, Computable₂ f → Computable₂ g →
      Computable₂ (fun a b => f a b * g a b) :=
    fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
  have hN : Computable₂ (fun (_ : List ℕ) (N : ℕ) => N) := Computable.snd
  have hhn : Computable₂ (fun (t : List ℕ) (_ : ℕ) => t.getD 0 0) :=
    computable_targetN_sm.comp Computable.fst
  have hhsz : Computable₂ (fun (t : List ℕ) (_ : ℕ) => encodedTargetSize t) :=
    computable_encodedTargetSize.comp Computable.fst
  have hlen : Computable₂ (fun (t : List ℕ) (_ : ℕ) => t.length) :=
    Primrec.list_length.to_comp.comp Computable.fst
  have hrows : Computable₂ (fun (t : List ℕ) (_ : ℕ) => t.length + t.getD 0 0 + 2) :=
    hadd (hadd hlen hhn) (hconst 2)
  have hk : Computable₂ (fun (t : List ℕ) (_ : ℕ) => planarForcingBound (t.getD 0 0)) :=
    computable_planarForcingBound.comp hhn
  have hRt : Computable₂ (fun (t : List ℕ) (_ : ℕ) => R t) := hR.comp Computable.fst
  have hLt : Computable₂ (fun (t : List ℕ) (_ : ℕ) => L t) := hL.comp Computable.fst
  have hpair : Computable₂ (fun (t : List ℕ) (_ : ℕ) => (0, t.getD 0 0)) :=
    Computable.pair (Computable.const 0) hhn
  have hNrows : Computable₂ (fun (t : List ℕ) (N : ℕ) => N + (t.length + t.getD 0 0 + 2)) :=
    hadd hN hrows
  have hplanT : Computable₂ (fun (t : List ℕ) (_ : ℕ) => smallPlanarTestTime (encodedTargetSize t)) := by
    unfold smallPlanarTestTime
    have hms : Computable₂ (fun (t : List ℕ) (_ : ℕ) => hasMinorSearchTime 15 (encodedTargetSize t)) :=
      computable₂_hasMinorSearchTime.comp (hconst 15) hhsz
    exact hadd (hmul (hconst 2) hms) (hconst 400)
  have hfbT : Computable₂ (fun (t : List ℕ) (N : ℕ) => smallMinorFallbackTime (encodedTargetSize t) N) := by
    unfold smallMinorFallbackTime
    have hms : Computable₂ (fun (t : List ℕ) (N : ℕ) => hasMinorSearchTime (encodedTargetSize t) N) :=
      computable₂_hasMinorSearchTime.comp hhsz hN
    exact hadd (hadd hms (hmul (hconst 25) hN)) (hconst 200)
  have hBfrm' : Computable₂ (fun (t : List ℕ) (N : ℕ) => B_frm (0, t.getD 0 0) (N + (t.length + t.getD 0 0 + 2))) :=
    hBfrm.comp hpair hNrows
  have hBrm' : Computable₂ (fun (t : List ℕ) (N : ℕ) => B_rm (0, t.getD 0 0) (N + (t.length + t.getD 0 0 + 2))) :=
    hBrm.comp hpair hNrows
  have hBfwt' : Computable₂ (fun (t : List ℕ) (N : ℕ) => B_fwt (planarForcingBound (t.getD 0 0)) N) :=
    hBfwt.comp hk hN
  have hCwt' : Computable₂ (fun (t : List ℕ) (_ : ℕ) => C_wt (planarForcingBound (t.getD 0 0))) :=
    hCwt.comp hk
  have h6R1 : Computable₂ (fun (t : List ℕ) (_ : ℕ) => 6 * R t + 1) :=
    hadd (hmul (hconst 6) hRt) (hconst 1)
  have hgfCoeff : Computable₂ (fun (t : List ℕ) (N : ℕ) => growTimeCoeff (R t) (B_sp t N)) := by
    unfold growTimeCoeff
    exact hadd (hadd (hmul (hconst 428) hBsp)
      (hmul (hadd (hmul (hconst 178) h6R1) (hconst 2400)) h6R1))
      (hconst 3010)
  have houtCoeff : Computable₂ (fun (t : List ℕ) (_ : ℕ) => growOutputCoeff (R t) (L t)) := by
    unfold growOutputCoeff
    exact hadd (hmul (hadd hLt (hconst 1))
      (hadd (hadd (hmul (hmul (hconst 36) hRt) hRt) (hmul (hconst 6) hRt))
        (hconst 6))) (hconst 10)
  have hgfT : Computable₂ (fun (t : List ℕ) (N : ℕ) =>
      growTimeCoeff (R t) (B_sp t N) * N * (3 * (N * (3 * R t) + 1)) +
        (178 * (6 * R t + 1) + 217 * growOutputCoeff (R t) (L t) + 2500) * (N + 1) + 2000) :=
    hadd (hadd
      (hmul (hmul hgfCoeff hN) (hmul (hconst 3) (hadd (hmul hN (hmul (hconst 3) hRt)) (hconst 1))))
      (hmul (hadd (hadd (hmul (hconst 178) h6R1) (hmul (hconst 217) houtCoeff)) (hconst 2500))
        (hadd hN (hconst 1))))
      (hconst 2000)
  exact hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd
    hplanT hBfrm')
    (hadd (hmul (hconst 1150) hhn) (hconst 200)))
    hBfwt')
    hBfsp)
    (hadd (hadd hBrm' (hmul (hconst 17) hlen)) (hconst 200)))
    (hadd (hmul (hconst 100) hBrm') (hconst 200)))
    (hmul (hadd (hmul (hconst 18) hCwt') (hconst 160)) (hadd hN (hconst 1))))
    hBbsp)
    hgfT)
    hfbT)
    (hconst 2000)

/-! ## Procedure 1: Planar branch of `smallDecompEntry` -/

/-- Planar branch (`H.EmbedsIn 2 True`, `0 < H.n`) of `smallDecompEntry`. -/
wram_def smallDecompPlanar (forcingBoundP wtFitsP fallbackP queryP writeMinorP planDecompP : ℕ)
    (a, hlen, g, glen, hn, hsz, gsz, rows, rmOk, h, h2) {
  k := forcingBoundP(hn, gsz)
  if k {
    h3 := wtFitsP(k, gsz, h2)
    wtOk := mem[h2]
    ok := rmOk * wtOk
    if ok {
      v := queryP(a, h3)
      qh := h3 + rows
      qOut := mem[qh]
      qLen := mem[qh + 1]
      if qLen {
        ansLen := writeMinorP(qOut + hlen + hn + 1, v)
        mem[h] := v
        mem[h + 1] := ansLen
        return v + ansLen
      } else {
        v2 := planDecompP(k, g, glen, v)
        outPtr := mem[v]
        outLen := mem[v + 1]
        mem[h] := outPtr
        mem[h + 1] := outLen
        return v2
      }
    } else {
      v := fallbackP(a, g, h3)
      outPtr := mem[h3]
      outLen := mem[h3 + 1]
      mem[h] := outPtr
      mem[h + 1] := outLen
      sp := hsz + hsz + gsz + gsz + gsz + gsz + gsz + 15
      return h3 + sp
    }
  } else {
    v := fallbackP(a, g, h2)
    outPtr := mem[h2]
    outLen := mem[h2 + 1]
    mem[h] := outPtr
    mem[h + 1] := outLen
    sp := hsz + hsz + gsz + gsz + gsz + gsz + gsz + 15
    return h2 + sp
  }
}

def smallDecompPlanarSpec (w dF_wt : ℕ) (β : List ℕ → ℕ)
    (θ_rm : ℕ × ℕ → ℕ) (T_rm : ℕ × ℕ → ℕ → ℕ)
    (C_wt θ_wt : ℕ → ℕ) (T_fwt : ℕ → ℕ → ℕ) :
    Spec (Graph × Graph × ℕ × ℕ × ℕ) where
  pre := fun (H, G, bud, r, hEndLim) args =>
    ⨆ (a : ℕ) (h : ℕ) (h2 : ℕ) (rmOk : ℕ),
    let rows := H.encode.length + H.n + 2
    let k := planarForcingBound H.n
    let wtFitsSp := if k ≤ G.size then fitsSpace dF_wt k G.size else 0
    let rmBud := T_rm (0, H.n) (G.size + rows)
    let plBud := C_wt k * (G.size + 1) + decomposePlanarOutputSpace C_wt k G.size
    let need := wtFitsSp +
      if θ_rm (0, H.n) ≤ G.size + rows ∧ k ≤ G.size ∧ θ_wt k ≤ G.size
      then rows + rmBud + max rmBud plBud
      else smallMinorFallbackSpace H.size G.size + 1
    let timeBud := (1150 * H.n + 110) + T_fwt k G.size +
      (rmBud + 17 * H.encode.length + 150) + (100 * rmBud + 150) +
      (18 * C_wt k + 160) * (G.size + 1) + smallMinorFallbackTime H.size G.size + 400
    ⌜args = [a, H.encode.length, a + H.encode.length, G.encode.length, H.n, H.size, G.size,
        rows, rmOk, h, h2] ∧
      H.IsSimple ∧ 0 < H.n ∧ H.EmbedsIn 2 True ∧ G.IsSimple ∧
      rmOk = (if θ_rm (0, H.n) ≤ G.size + rows then 1 else 0) ∧
      widthTestBound k ≤ β H.encode ∧
      (¬ (θ_rm (0, H.n) ≤ G.size + rows ∧ k ≤ G.size ∧ θ_wt k ≤ G.size) → G.n ≤ β H.encode) ∧
      15 * H.n < 2 ^ w ∧ 15 < 2 ^ w ∧
      a + (H.encode ++ G.encode).length < 2 ^ w ∧
      h + 2 ≤ h2 ∧ need ≤ bud ∧ h2 + bud ≤ hEndLim ∧ h2 + bud + r < 2 ^ w⌝ *
    Assn.list a (H.encode ++ G.encode) *
    (h ↦ 0) * (h + 1 ↦ 0) * Assn.block (h + 2) (h2 - (h + 2)) *
    Assn.free h2 (bud + r) * $ (timeBud : ℤ)
  post := fun (H, G, _, r, hEndLim) args v =>
    ⨆ (a : ℕ) (h : ℕ) (h2 : ℕ) (rmOk : ℕ) (p : ℕ) (out : List ℕ),
    let rows := H.encode.length + H.n + 2
    ⌜args = [a, H.encode.length, a + H.encode.length, G.encode.length, H.n, H.size, G.size,
        rows, rmOk, h, h2] ∧
      h + 2 ≤ p ∧ p + out.length ≤ v ∧ v ≤ hEndLim ∧
      IsDecompositionAnswer H G (β H.encode) out⌝ *
    Assn.list a (H.encode ++ G.encode) *
    (h ↦ p) * (h + 1 ↦ out.length) * Assn.block (h + 2) (p - (h + 2)) *
    Assn.list p out * Assn.block (p + out.length) (v - (p + out.length)) * Assn.free v r

set_option maxHeartbeats 800000 in
theorem smallDecompPlanar_meets {w dF_wt : ℕ} {p : Program}
    {f forcingBoundP wtFitsP fallbackP queryP writeMinorP planDecompP : ℕ}
    {β : List ℕ → ℕ} {θ_rm : ℕ × ℕ → ℕ} {T_rm : ℕ × ℕ → ℕ → ℕ}
    {C_wt θ_wt : ℕ → ℕ} {T_fwt : ℕ → ℕ → ℕ}
    (hp : p.procs[f]? = some (smallDecompPlanar forcingBoundP wtFitsP fallbackP queryP writeMinorP planDecompP))
    (hfb : Meets w p forcingBoundP ((cappedForcingBoundSpec w).withCost fun x _ => 1150 * x.1 + 110))
    (hwtFits : Meets w p wtFitsP (thresholdFitsSpec w θ_wt dF_wt T_fwt))
    (hfall : Meets w p fallbackP (smallMinorFallbackSpec w))
    (hq : Meets w p queryP (decomposeQuerySpec w T_rm))
    (hwr : Meets w p writeMinorP ((writeUnrootedAnswerSpec w).withCost fun W _ => 100 * W.encode.length + 150))
    (hpl : Meets w p planDecompP ((decomposePlanarSpec w C_wt).withCost fun (H, G, _) _ =>
      (18 * C_wt (planarForcingBound H.n) + 160) * (G.size + 1))) :
    Meets w p f (smallDecompPlanarSpec w dF_wt β θ_rm T_rm C_wt θ_wt T_fwt) := by
  sep_enter ⟨H, G, bud, r, hEndLim⟩ with hH hHn_pos hHplan hG hrmOk hβ_wt hβ_fb
    h15H hw15 ha_fit hh2_ge hneed_le hbud_lim hbud_fit
  let K := planarForcingBound H.n
  let rows := H.encode.length + H.n + 2
  let rmBud := T_rm (0, H.n) (G.size + rows)
  let plBud := C_wt K * (G.size + 1) + decomposePlanarOutputSpace C_wt K G.size
  have hrows_eq : (encodeConcreteRows [unrootedRow H]).length = rows := unrootedAllowed_length H
  have hK_pos : 0 < K := planarForcingBound_pos H.n
  have hGsz_lt : G.size < 2 ^ w := by
    have hfb_ge : G.size ≤ smallMinorFallbackSpace H.size G.size := by
      unfold smallMinorFallbackSpace hasMinorSearchSpace; wr_omega
    have hG_le_bud : G.size ≤ bud := by
      by_cases hc : θ_rm (0, H.n) ≤ G.size + rows ∧ K ≤ G.size ∧ θ_wt K ≤ G.size
      · have h1 : rows + rmBud + max rmBud plBud ≤ bud := by
          dsimp only [K, rows, rmBud, plBud] at hneed_le hc ⊢
          rw [ite_eq_left hc] at hneed_le; wr_omega
        have h2 : G.size ≤ plBud := by
          have : 2 * (G.size + 1) ≤ (2 * C_wt K + 2) * (G.size + 1) :=
            Nat.mul_le_mul_right _ (by wr_omega)
          dsimp only [plBud, decomposePlanarOutputSpace]; wr_omega
        wr_omega
      · have h1 : smallMinorFallbackSpace H.size G.size + 1 ≤ bud := by
          dsimp only [K, rows] at hneed_le hc ⊢
          rw [ite_eq_right hc] at hneed_le; wr_omega
        wr_omega
    wr_omega
  sep_step from (H.n, G.size)
  have hk_def : k = if K ≤ G.size then K else 0 := by assumption
  sep_step
  · -- `k ≠ 0`, so `K ≤ G.size` and `k = K`.
    have hK_le : K ≤ G.size := by
      by_contra hlt; exact hcond (hk_def.trans (ite_eq_right hlt))
    have hk_eq : k = K := hk_def.trans (ite_eq_left hK_le)
    rw [hk_eq]
    have hwtSp : (if K ≤ G.size then fitsSpace dF_wt K G.size else 0) = fitsSpace dF_wt K G.size :=
      ite_eq_left hK_le
    have hbud_ge_wt : fitsSpace dF_wt K G.size ≤ bud := by
      dsimp only [K] at hneed_le hwtSp ⊢; rw [hwtSp] at hneed_le; wr_omega
    have hsp_split : bud + r = fitsSpace dF_wt K G.size + ((bud - fitsSpace dF_wt K G.size) + r) := by
      wr_omega
    sep_apply (congrArg (Assn.free h2) hsp_split)
    sep_step from (K, G.size, (bud - fitsSpace dF_wt K G.size) + r) with hh3_lo hh3_hi
    sep_step
    sep_apply merge_prefix_fits hh2_ge hh3_lo
    have hok_lt : rmOk * wtOk < 2 ^ w := by rw [hrmOk, hwtOk]; split_ifs <;> wr_omega
    sep_step
    sep_step
    · -- `ok ≠ 0`: above threshold!
      have hrm_ok : θ_rm (0, H.n) ≤ G.size + rows := by
        by_contra hnot
        have h1 : rmOk = 0 := hrmOk.trans (ite_eq_right hnot)
        rw [h1] at hcond_1; simp at hcond_1
      have hwt_ok : θ_wt K ≤ G.size := by
        by_contra hnot
        have h1 : wtOk = 0 := hwtOk.trans (ite_eq_right hnot)
        rw [h1] at hcond_1; simp at hcond_1
      have hall : θ_rm (0, H.n) ≤ G.size + rows ∧ K ≤ G.size ∧ θ_wt K ≤ G.size :=
        ⟨hrm_ok, hK_le, hwt_ok⟩
      have hrem_need : rows + rmBud + max rmBud plBud ≤ bud - fitsSpace dF_wt K G.size := by
        dsimp only [K, rows, rmBud, plBud] at hneed_le hall hwtSp ⊢
        rw [hwtSp, ite_eq_left hall] at hneed_le; wr_omega
      let tailR := (bud - fitsSpace dF_wt K G.size) - (rows + rmBud + max rmBud plBud)
      have hfree_q : (bud - fitsSpace dF_wt K G.size) + r =
          (encodeConcreteRows [unrootedRow H]).length +
            (T_rm (0, H.n) (G.size + (encodeConcreteRows [unrootedRow H]).length) +
              (max rmBud plBud + tailR + r)) := by
        rw [hrows_eq]; dsimp only [rmBud, tailR]; wr_omega
      sep_apply (congrArg (Assn.free h3) hfree_q)
      have hq_fit : h3 + (encodeConcreteRows [unrootedRow H]).length +
          T_rm (0, H.n) (G.size + (encodeConcreteRows [unrootedRow H]).length) +
          (max rmBud plBud + tailR + r) < 2 ^ w := by
        rw [hrows_eq]; dsimp only [rmBud, tailR]; wr_omega
      sep_step from (H, G, max rmBud plBud + tailR + r) with hq_lo hq_hi hq_vle hq_res
      rw [hrows_eq] at hq_lo hq_vle ⊢
      iterate 3 sep_step
      sep_step
      · -- Hit (`qLen ≠ 0`): `res = some (unrootedRow H, W)`.
        cases hres_eq : res with
        | none =>
          simp only [hres_eq, rootedQueryWords, List.length_nil] at hqLen
          exact (hcond_2 hqLen).elim
        | some rwPair =>
          obtain ⟨Rrow, W⟩ := rwPair
          rw [hres_eq] at hq_res hq_hi hqLen
          have hR_eq : Rrow = unrootedRow H := List.mem_singleton.mp hq_res.1
          subst hR_eq
          have hW_valid : W.IsValid G [] (unrootedRow H) := hq_res.2
          have hModel : (MinorModel.mk W.branches W.joinEdges).IsModel H G :=
            unrootedWitness_isModel hH hW_valid
          have hW_words : rootedQueryWords (some (unrootedRow H, W)) = (unrootedRow H).encode ++ W.encode := rfl
          have hrow_len : (unrootedRow H).encode.length = H.encode.length + H.n + 1 := unrootedRow_encode_length H
          have hW_len_le : W.encode.length ≤ rmBud := by
            simp only [rootedQueryWords, List.length_append] at hq_hi
            wr_omega
          obtain ⟨hwords_le_W, _⟩ := unrootedHit_length_le hW_valid
          let outWords := 0 :: (MinorModel.mk W.branches W.joinEdges).encode
          have hbr_len : (encLists W.branches).length + (encList W.joinEdges).length + 1 = outWords.length := by
            simp only [outWords, MinorModel.encode, List.length_cons, List.length_append]
          have hout_le_max : outWords.length ≤ max rmBud plBud :=
            (hwords_le_W.trans hW_len_le).trans (le_max_left _ _)
          have hfree_wr : max rmBud plBud + tailR + r =
              1 + ((encLists W.branches).length + ((encList W.joinEdges).length +
                (r + (max rmBud plBud - outWords.length + tailR)))) := by wr_omega
          sep_apply (congrArg (Assn.free v) hfree_wr)
          sep_apply Assn.free_add' v 1 _
          sep_apply (show Assn.free v 1 = (v ↦ 0) by simp [Assn.free_succ])
          sep_apply Assn.free_add' (v + 1) (encLists W.branches).length _
          sep_apply Assn.free_add' (v + 1 + (encLists W.branches).length) (encList W.joinEdges).length _
          sep_apply Assn.free_add' (v + 1 + (encLists W.branches).length + (encList W.joinEdges).length) r _
          sep_apply (show Assn.free (v + 1) (encLists W.branches).length =
              Assn.list (v + 1) (List.replicate (encLists W.branches).length 0) from rfl)
          sep_apply (show Assn.free (v + 1 + (encLists W.branches).length) (encList W.joinEdges).length =
              Assn.list (v + 1 + (encLists W.branches).length) (List.replicate (encList W.joinEdges).length 0) from rfl)
          rw [hW_words]
          sep_apply Assn.list_append outPtr (unrootedRow H).encode W.encode
          have hW_addr : outPtr + (unrootedRow H).encode.length = outPtr + H.encode.length + H.n + 1 := by wr_omega
          rw [hW_addr]
          have hW_fit : outPtr + H.encode.length + H.n + 1 + W.encode.length < 2 ^ w := by
            rw [hW_words, List.length_append, hrow_len] at hq_hi; wr_omega
          have hv_out_fit : v + 1 + (encLists W.branches).length + (encList W.joinEdges).length < 2 ^ w := by
            wr_omega
          sep_step from W
          rw [← hW_addr]
          sep_apply (Assn.list_append outPtr (unrootedRow H).encode W.encode).symm
          rw [← hW_words]
          sep_apply merge_prefix_query (by wr_omega : h + 2 ≤ h3) (hrows_eq ▸ hq_lo) hq_hi
          sep_apply (Assn.list_append a H.encode G.encode).symm
          iterate 2 sep_step
          have hans : IsDecompositionAnswer H G (β H.encode) outWords :=
            Or.inl ⟨⟨W.branches, W.joinEdges⟩, hModel, rfl⟩
          have hv_end : v + outWords.length ≤ hEndLim := by wr_omega
          have hfree_v_addr : v + 1 + (encLists W.branches).length + (encList W.joinEdges).length =
              v + outWords.length := by wr_omega
          rw [hfree_v_addr, hansLen]
          sep_run
          simp only [Nat.sub_self, Assn.block_zero, outWords, List.length_cons]
          sep_entail
          dsimp only [K, rows, rmBud] at hW_len_le ⊢
          have hpl_nn : (0 : ℤ) ≤ (18 * ↑(C_wt (planarForcingBound H.n)) + 160) * (↑G.size + 1) := by
            positivity
          push_cast; wr_omega
      · -- Miss (`qLen = 0`): `res = none`, run `planDecompP(K, g, glen, v)`.
        have hres_none : res = none :=
          (rootedQueryWords_length_eq_zero_iff res).mp (hqLen.symm.trans hcond_2)
        have hnoMinor : ¬ H.HasMinor G := (unrootedQuery_correct hH hq_res).1 hres_none
        sep_apply merge_prefix_query (by wr_omega : h + 2 ≤ h3) (hrows_eq ▸ hq_lo) hq_hi
        have hfree_pl : max rmBud plBud + tailR + r =
            plBud + (max rmBud plBud - plBud + tailR + r) := by
          have : plBud ≤ max rmBud plBud := le_max_right _ _; wr_omega
        sep_apply (congrArg (Assn.free v) hfree_pl)
        have hpl_fit : v + plBud + (max rmBud plBud - plBud + tailR + r) < 2 ^ w := by
          have : plBud ≤ max rmBud plBud := le_max_right _ _; wr_omega
        sep_step from (H, G, max rmBud plBud - plBud + tailR + r) with hpl_lo hpl_wle hpl_ans hpl_vle
        iterate 4 sep_step
        sep_apply merge_prefix_hdr2 (by wr_omega) hpl_lo
        sep_apply (Assn.list_append a H.encode G.encode).symm
        let capPl := decomposePlanarOutputSpace C_wt K G.size
        have htail_pl : capPl - words.length + (max rmBud plBud - plBud + tailR + r) =
            r + (capPl - words.length + (max rmBud plBud - plBud + tailR)) := by wr_omega
        sep_apply (congrArg (Assn.free (out + words.length)) htail_pl)
        sep_apply Assn.free_add' (out + words.length) r _
        have hans : IsDecompositionAnswer H G (β H.encode) words := hpl_ans.mono hβ_wt
        have hv2_end : out + words.length ≤ hEndLim := by
          have : plBud ≤ max rmBud plBud := le_max_right _ _
          dsimp only [plBud, capPl, K, rows, rmBud] at *
          wr_omega
        sep_run
        rw [hv2, Nat.sub_self, Assn.block_zero]
        sep_entail
        dsimp only [K, rows, rmBud] at *
        push_cast; wr_omega
    · -- `ok = 0`: below threshold → call `fallbackP(a, g, h3)`.
      have hnot_all : ¬ (θ_rm (0, H.n) ≤ G.size + rows ∧ K ≤ G.size ∧ θ_wt K ≤ G.size) := by
        rintro ⟨h1, _, h3_ok⟩
        have hrm1 : rmOk = 1 := hrmOk.trans (ite_eq_left h1)
        have hwt1 : wtOk = 1 := hwtOk.trans (ite_eq_left h3_ok)
        rw [hrm1, hwt1] at hcond_1; wr_omega
      have hGn_le_β : G.n ≤ β H.encode := hβ_fb hnot_all
      let sp := smallMinorFallbackSpace H.size G.size
      have hsp_le : sp + 1 ≤ bud - fitsSpace dF_wt K G.size := by
        dsimp only [K, rows, sp] at hneed_le hnot_all hwtSp ⊢
        rw [hwtSp, ite_eq_right hnot_all] at hneed_le; wr_omega
      have hfree_fb : (bud - fitsSpace dF_wt K G.size) + r =
          sp + (r + (bud - fitsSpace dF_wt K G.size - sp)) := by wr_omega
      sep_apply (congrArg (Assn.free h3) hfree_fb)
      sep_apply Assn.free_add' h3 sp _
      sep_apply Assn.free_add' (h3 + sp) r _
      sep_apply free_le_block h3 sp
      sep_apply Assn.list_append a H.encode G.encode
      have hfb_fit : h3 + sp + 1 < 2 ^ w := by wr_omega
      have hsp_val : H.size + H.size + G.size + G.size + G.size + G.size + G.size + 15 = sp := by
        dsimp only [sp, smallMinorFallbackSpace, hasMinorSearchSpace]; wr_omega
      sep_step from (H, G, β H.encode) with hfb_lo hfb_ans hfb_vle
      iterate 5 sep_step
      sep_apply merge_prefix_hdr2 (by wr_omega) hfb_lo
      sep_apply (Assn.list_append a H.encode G.encode).symm
      have hsp_end : h3 + sp ≤ hEndLim := by wr_omega
      rw [hsp_1, hsp_val]
      sep_run
      dsimp only [K, rows, rmBud] at *
      have hpl_nn : (0 : ℤ) ≤ (18 * ↑(C_wt (planarForcingBound H.n)) + 160) * (↑G.size + 1) := by
        positivity
      push_cast; wr_omega
  · -- `k = 0`: `¬ (K ≤ G.size)` → immediately call `fallbackP(a, g, h2)`.
    have hK_gt : ¬ K ≤ G.size := by
      intro hle; have h1 := hk_def.trans (ite_eq_left hle); wr_omega
    have hnot_all : ¬ (θ_rm (0, H.n) ≤ G.size + rows ∧ K ≤ G.size ∧ θ_wt K ≤ G.size) :=
      fun h => hK_gt h.2.1
    have hGn_le_β : G.n ≤ β H.encode := hβ_fb hnot_all
    have hwtSp : (if K ≤ G.size then fitsSpace dF_wt K G.size else 0) = 0 := ite_eq_right hK_gt
    let sp := smallMinorFallbackSpace H.size G.size
    have hsp_le : sp + 1 ≤ bud := by
      dsimp only [K, rows, sp] at hneed_le hnot_all hwtSp ⊢
      rw [hwtSp, ite_eq_right hnot_all] at hneed_le; wr_omega
    have hfree_fb : bud + r = sp + (r + (bud - sp)) := by wr_omega
    sep_apply (congrArg (Assn.free h2) hfree_fb)
    sep_apply Assn.free_add' h2 sp _
    sep_apply Assn.free_add' (h2 + sp) r _
    sep_apply free_le_block h2 sp
    sep_apply Assn.list_append a H.encode G.encode
    have hfb_fit : h2 + sp + 1 < 2 ^ w := by wr_omega
    have hsp_val : H.size + H.size + G.size + G.size + G.size + G.size + G.size + 15 = sp := by
      dsimp only [sp, smallMinorFallbackSpace, hasMinorSearchSpace]; wr_omega
    sep_step from (H, G, β H.encode) with hfb_lo hfb_ans hfb_vle
    iterate 5 sep_step
    sep_apply merge_prefix_hdr2 hh2_ge hfb_lo
    sep_apply (Assn.list_append a H.encode G.encode).symm
    have hsp_end : h2 + sp ≤ hEndLim := by wr_omega
    rw [hsp_1, hsp_val]
    sep_run

/-! ## Procedure 2: Non-planar branch of `smallDecompEntry` -/

/-- Non-planar branch (`¬ H.EmbedsIn 2 True`, `0 < H.n`) of `smallDecompEntry`. -/
wram_def smallDecompNonPlanar (spFitsP fallbackP queryP writeMinorP spBoundP growForestP : ℕ)
    (a, hlen, g, glen, hn, hsz, gsz, rows, rmOk, h, h2) {
  h3 := spFitsP(a, hlen, gsz, h2)
  spOk := mem[h2]
  ok := rmOk * spOk
  if ok {
    v := queryP(a, h3)
    qh := h3 + rows
    qOut := mem[qh]
    qLen := mem[qh + 1]
    if qLen {
      ansLen := writeMinorP(qOut + hlen + hn + 1, v)
      mem[h] := v
      mem[h + 1] := ansLen
      return v + ansLen
    } else {
      v2 := spBoundP(a, hlen, gsz, v)
      R := mem[v]
      v3 := growForestP(a, hlen, g, R, v2)
      outPtr := mem[v2]
      outLen := mem[v2 + 1]
      mem[h] := outPtr
      mem[h + 1] := outLen
      return v3
    }
  } else {
    v := fallbackP(a, g, h3)
    outPtr := mem[h3]
    outLen := mem[h3 + 1]
    mem[h] := outPtr
    mem[h + 1] := outLen
    sp := hsz + hsz + gsz + gsz + gsz + gsz + gsz + 15
    return h3 + sp
  }
}

def smallDecompNonPlanarSpec (w dF_sp splitSpaceCoeff splitTimeCoeff : ℕ)
    (β R β_sp L : List ℕ → ℕ)
    (θ_rm : ℕ × ℕ → ℕ) (T_rm : ℕ × ℕ → ℕ → ℕ)
    (θ_sp : List ℕ → ℕ) (T_sp T_fsp T_bsp : List ℕ → ℕ → ℕ) :
    Spec (Graph × Graph × ℕ × ℕ × ℕ) where
  pre := fun (H, G, bud, r, hEndLim) args =>
    ⨆ (a : ℕ) (h : ℕ) (h2 : ℕ) (rmOk : ℕ),
    let rows := H.encode.length + H.n + 2
    let spFitsSp := fitsSpace dF_sp H.encode.length G.size
    let rmBud := T_rm (0, H.n) (G.size + rows)
    let grBud := T_bsp H.encode G.size + growForestSpace (R H.encode) splitSpaceCoeff G
    let need := spFitsSp +
      if θ_rm (0, H.n) ≤ G.size + rows ∧ θ_sp H.encode ≤ G.size
      then rows + rmBud + max rmBud grBud
      else smallMinorFallbackSpace H.size G.size + 1
    let timeBud := T_fsp H.encode G.size +
      (rmBud + 17 * H.encode.length + 150) + (100 * rmBud + 150) +
      T_bsp H.encode G.size + growForestTime (R H.encode) (L H.encode) splitTimeCoeff G +
      smallMinorFallbackTime H.size G.size + 400
    ⌜args = [a, H.encode.length, a + H.encode.length, G.encode.length, H.n, H.size, G.size,
        rows, rmOk, h, h2] ∧
      H.IsSimple ∧ 0 < H.n ∧ ¬ H.EmbedsIn 2 True ∧ G.IsSimple ∧
      rmOk = (if θ_rm (0, H.n) ≤ G.size + rows then 1 else 0) ∧
      max (6 * R H.encode) (β_sp H.encode) ≤ β H.encode ∧
      (¬ (θ_rm (0, H.n) ≤ G.size + rows ∧ θ_sp H.encode ≤ G.size) → G.n ≤ β H.encode) ∧
      (θ_sp H.encode ≤ G.size →
        4 * R H.encode < 2 ^ w ∧ G.n * (10 * R H.encode) < 2 ^ w ∧
        R H.encode < 2 ^ w ∧ β_sp H.encode < 2 ^ w ∧
        (∀ n ≤ G.size, ∀ u m, 0 < u → n ≤ (6 * R H.encode + 1) * (u + m) →
          T_sp H.encode n ≤ splitSpaceCoeff * (u + m)) ∧
        (∀ n ≤ G.size, ∀ u m, 0 < u → n ≤ (6 * R H.encode + 1) * (u + m) →
          T_sp H.encode n ≤ splitTimeCoeff * (u + m))) ∧
      15 < 2 ^ w ∧
      a + (H.encode ++ G.encode).length < 2 ^ w ∧
      h + 2 ≤ h2 ∧ need ≤ bud ∧ h2 + bud ≤ hEndLim ∧ h2 + bud + r < 2 ^ w⌝ *
    Assn.list a (H.encode ++ G.encode) *
    (h ↦ 0) * (h + 1 ↦ 0) * Assn.block (h + 2) (h2 - (h + 2)) *
    Assn.free h2 (bud + r) * $ (timeBud : ℤ)
  post := fun (H, G, _, r, hEndLim) args v =>
    ⨆ (a : ℕ) (h : ℕ) (h2 : ℕ) (rmOk : ℕ) (p : ℕ) (out : List ℕ),
    let rows := H.encode.length + H.n + 2
    ⌜args = [a, H.encode.length, a + H.encode.length, G.encode.length, H.n, H.size, G.size,
        rows, rmOk, h, h2] ∧
      h + 2 ≤ p ∧ p + out.length ≤ v ∧ v ≤ hEndLim ∧
      IsDecompositionAnswer H G (β H.encode) out⌝ *
    Assn.list a (H.encode ++ G.encode) *
    (h ↦ p) * (h + 1 ↦ out.length) * Assn.block (h + 2) (p - (h + 2)) *
    Assn.list p out * Assn.block (p + out.length) (v - (p + out.length)) * Assn.free v r

set_option maxHeartbeats 800000 in
theorem smallDecompNonPlanar_meets {w dF_sp splitSpaceCoeff splitTimeCoeff : ℕ} {p : Program}
    {f spFitsP fallbackP queryP writeMinorP spBoundP growForestP : ℕ}
    {β R β_sp L : List ℕ → ℕ} {θ_rm : ℕ × ℕ → ℕ} {T_rm : ℕ × ℕ → ℕ → ℕ}
    {θ_sp : List ℕ → ℕ} {T_sp T_fsp T_bsp : List ℕ → ℕ → ℕ}
    (hp : p.procs[f]? = some (smallDecompNonPlanar spFitsP fallbackP queryP writeMinorP spBoundP growForestP))
    (hspFits : Meets w p spFitsP (splitFitsSpec w θ_sp dF_sp T_fsp))
    (hfall : Meets w p fallbackP (smallMinorFallbackSpec w))
    (hq : Meets w p queryP (decomposeQuerySpec w T_rm))
    (hwr : Meets w p writeMinorP ((writeUnrootedAnswerSpec w).withCost fun W _ => 100 * W.encode.length + 150))
    (hspBound : Meets w p spBoundP (splitBoundSpec w R β_sp T_bsp))
    (hgf : Meets w p growForestP (runGrowForestSpec w R β_sp L T_sp splitSpaceCoeff splitTimeCoeff)) :
    Meets w p f (smallDecompNonPlanarSpec w dF_sp splitSpaceCoeff splitTimeCoeff
      β R β_sp L θ_rm T_rm θ_sp T_sp T_fsp T_bsp) := by
  sep_enter ⟨H, G, bud, r, hEndLim⟩ with hH hHn_pos hHnp hG hrmOk hβ_gr hβ_fb
    hgr_cond hw15 ha_fit hh2_ge hneed_le hbud_lim hbud_fit
  let rows := H.encode.length + H.n + 2
  let spFitsSp := fitsSpace dF_sp H.encode.length G.size
  let rmBud := T_rm (0, H.n) (G.size + rows)
  let grBud := T_bsp H.encode G.size + growForestSpace (R H.encode) splitSpaceCoeff G
  have hrows_eq : (encodeConcreteRows [unrootedRow H]).length = rows := unrootedAllowed_length H
  have hbud_ge_sp : spFitsSp ≤ bud := by
    dsimp only [spFitsSp] at hneed_le ⊢; wr_omega
  have hsp_split : bud + r = spFitsSp + ((bud - spFitsSp) + r) := by wr_omega
  sep_apply (congrArg (Assn.free h2) hsp_split)
  sep_apply Assn.list_append a H.encode G.encode
  have hHfit : a + H.encode.length < 2 ^ w := by
    rw [List.length_append] at ha_fit; wr_omega
  sep_step from (H, G.size, (bud - spFitsSp) + r) with hh3_lo hh3_hi
  sep_apply (Assn.list_append a H.encode G.encode).symm
  sep_step
  sep_apply merge_prefix_fits hh2_ge hh3_lo
  have hok_lt : rmOk * spOk < 2 ^ w := by rw [hrmOk, hspOk]; split_ifs <;> wr_omega
  sep_step
  sep_step
  · -- `ok ≠ 0`: above threshold!
    have hrm_ok : θ_rm (0, H.n) ≤ G.size + rows := by
      by_contra hnot
      have h1 : rmOk = 0 := hrmOk.trans (ite_eq_right hnot)
      rw [h1] at hcond; simp at hcond
    have hsp_ok : θ_sp H.encode ≤ G.size := by
      by_contra hnot
      have h1 : spOk = 0 := hspOk.trans (ite_eq_right hnot)
      rw [h1] at hcond; simp at hcond
    have hall : θ_rm (0, H.n) ≤ G.size + rows ∧ θ_sp H.encode ≤ G.size := ⟨hrm_ok, hsp_ok⟩
    have hrem_need : rows + rmBud + max rmBud grBud ≤ bud - spFitsSp := by
      dsimp only [rows, spFitsSp, rmBud, grBud] at hneed_le hall ⊢
      rw [ite_eq_left hall] at hneed_le; wr_omega
    let tailR := (bud - spFitsSp) - (rows + rmBud + max rmBud grBud)
    have hfree_q : (bud - spFitsSp) + r =
        (encodeConcreteRows [unrootedRow H]).length +
          (T_rm (0, H.n) (G.size + (encodeConcreteRows [unrootedRow H]).length) +
            (max rmBud grBud + tailR + r)) := by
      rw [hrows_eq]; dsimp only [rmBud, tailR]; wr_omega
    sep_apply (congrArg (Assn.free h3) hfree_q)
    have hq_fit : h3 + (encodeConcreteRows [unrootedRow H]).length +
        T_rm (0, H.n) (G.size + (encodeConcreteRows [unrootedRow H]).length) +
        (max rmBud grBud + tailR + r) < 2 ^ w := by
      rw [hrows_eq]; dsimp only [rmBud, tailR]; wr_omega
    sep_step from (H, G, max rmBud grBud + tailR + r) with hq_lo hq_hi hq_vle hq_res
    rw [hrows_eq] at hq_lo hq_vle ⊢
    iterate 3 sep_step
    sep_step
    · -- Hit (`qLen ≠ 0`).
      cases hres_eq : res with
      | none =>
        simp only [hres_eq, rootedQueryWords, List.length_nil] at hqLen
        exact (hcond_1 hqLen).elim
      | some rwPair =>
        obtain ⟨Rrow, W⟩ := rwPair
        rw [hres_eq] at hq_res hq_hi hqLen
        have hR_eq : Rrow = unrootedRow H := List.mem_singleton.mp hq_res.1
        subst hR_eq
        have hW_valid : W.IsValid G [] (unrootedRow H) := hq_res.2
        have hModel : (MinorModel.mk W.branches W.joinEdges).IsModel H G :=
          unrootedWitness_isModel hH hW_valid
        have hW_words : rootedQueryWords (some (unrootedRow H, W)) = (unrootedRow H).encode ++ W.encode := rfl
        have hrow_len : (unrootedRow H).encode.length = H.encode.length + H.n + 1 := unrootedRow_encode_length H
        have hW_len_le : W.encode.length ≤ rmBud := by
          simp only [rootedQueryWords, List.length_append] at hq_hi
          wr_omega
        obtain ⟨hwords_le_W, _⟩ := unrootedHit_length_le hW_valid
        let outWords := 0 :: (MinorModel.mk W.branches W.joinEdges).encode
        have hbr_len : (encLists W.branches).length + (encList W.joinEdges).length + 1 = outWords.length := by
          simp only [outWords, MinorModel.encode, List.length_cons, List.length_append]
        have hout_le_max : outWords.length ≤ max rmBud grBud :=
          (hwords_le_W.trans hW_len_le).trans (le_max_left _ _)
        have hfree_wr : max rmBud grBud + tailR + r =
            1 + ((encLists W.branches).length + ((encList W.joinEdges).length +
              (r + (max rmBud grBud - outWords.length + tailR)))) := by wr_omega
        sep_apply (congrArg (Assn.free v) hfree_wr)
        sep_apply Assn.free_add' v 1 _
        sep_apply (show Assn.free v 1 = (v ↦ 0) by simp [Assn.free_succ])
        sep_apply Assn.free_add' (v + 1) (encLists W.branches).length _
        sep_apply Assn.free_add' (v + 1 + (encLists W.branches).length) (encList W.joinEdges).length _
        sep_apply Assn.free_add' (v + 1 + (encLists W.branches).length + (encList W.joinEdges).length) r _
        sep_apply (show Assn.free (v + 1) (encLists W.branches).length =
            Assn.list (v + 1) (List.replicate (encLists W.branches).length 0) from rfl)
        sep_apply (show Assn.free (v + 1 + (encLists W.branches).length) (encList W.joinEdges).length =
            Assn.list (v + 1 + (encLists W.branches).length) (List.replicate (encList W.joinEdges).length 0) from rfl)
        rw [hW_words]
        sep_apply Assn.list_append outPtr (unrootedRow H).encode W.encode
        have hW_addr : outPtr + (unrootedRow H).encode.length = outPtr + H.encode.length + H.n + 1 := by wr_omega
        rw [hW_addr]
        have hW_fit : outPtr + H.encode.length + H.n + 1 + W.encode.length < 2 ^ w := by
          rw [hW_words, List.length_append, hrow_len] at hq_hi; wr_omega
        have hv_out_fit : v + 1 + (encLists W.branches).length + (encList W.joinEdges).length < 2 ^ w := by
          wr_omega
        sep_step from W
        rw [← hW_addr]
        sep_apply (Assn.list_append outPtr (unrootedRow H).encode W.encode).symm
        rw [← hW_words]
        sep_apply merge_prefix_query (by wr_omega : h + 2 ≤ h3) (hrows_eq ▸ hq_lo) hq_hi
        sep_apply (Assn.list_append a H.encode G.encode).symm
        iterate 2 sep_step
        have hans : IsDecompositionAnswer H G (β H.encode) outWords :=
          Or.inl ⟨⟨W.branches, W.joinEdges⟩, hModel, rfl⟩
        have hv_end : v + outWords.length ≤ hEndLim := by wr_omega
        have hfree_v_addr : v + 1 + (encLists W.branches).length + (encList W.joinEdges).length =
            v + outWords.length := by wr_omega
        rw [hfree_v_addr, hansLen]
        sep_run
        simp only [Nat.sub_self, Assn.block_zero, outWords, List.length_cons]
        sep_entail
        dsimp only [rows, rmBud] at hW_len_le ⊢
        push_cast; wr_omega
    · -- Miss (`qLen = 0`): run `spBoundP` then `growForestP`.
      have hres_none : res = none :=
        (rootedQueryWords_length_eq_zero_iff res).mp (hqLen.symm.trans hcond_1)
      have hnoMinor : ¬ H.HasMinor G := (unrootedQuery_correct hH hq_res).1 hres_none
      obtain ⟨h4R, h10R, hRlt, hβsp_lt, hspS, hspT⟩ := hgr_cond hsp_ok
      sep_apply merge_prefix_query (by wr_omega : h + 2 ≤ h3) (hrows_eq ▸ hq_lo) hq_hi
      have hfree_gr : max rmBud grBud + tailR + r =
          T_bsp H.encode G.size +
            (growForestSpace (R H.encode) splitSpaceCoeff G +
              (r + (max rmBud grBud - grBud + tailR))) := by
        have : grBud ≤ max rmBud grBud := le_max_right _ _
        dsimp only [grBud] at this ⊢; wr_omega
      sep_apply (congrArg (Assn.free v) hfree_gr)
      have hspb_fit : v + T_bsp H.encode G.size +
          (growForestSpace (R H.encode) splitSpaceCoeff G +
            (r + (max rmBud grBud - grBud + tailR))) < 2 ^ w := by
        have : grBud ≤ max rmBud grBud := le_max_right _ _
        dsimp only [grBud] at this ⊢; wr_omega
      sep_step from (H, G.size,
          growForestSpace (R H.encode) splitSpaceCoeff G +
            (r + (max rmBud grBud - grBud + tailR))) with hv2_lo hv2_hi
      sep_step
      sep_apply merge_prefix_hdr2 (by wr_omega) hv2_lo
      have hGfit : a + H.encode.length + G.encode.length < 2 ^ w := by
        rw [List.length_append] at ha_fit; wr_omega
      have hgf_fit : v2 + growForestSpace (R H.encode) splitSpaceCoeff G +
          (r + (max rmBud grBud - grBud + tailR)) < 2 ^ w := by
        have : grBud ≤ max rmBud grBud := le_max_right _ _
        dsimp only [grBud] at this ⊢; wr_omega
      sep_step from (H, G, r + (max rmBud grBud - grBud + tailR)) with
        hgf_eq hgf_lo hgf_sc hgf_lin hgf_ans hgf_vle
      iterate 4 sep_step
      sep_apply merge_prefix_hdr2 (by wr_omega) hgf_lo
      sep_apply (Assn.list_append a H.encode G.encode).symm
      sep_apply Assn.free_add' (out + words.length) r (max rmBud grBud - grBud + tailR)
      have hans : IsDecompositionAnswer H G (β H.encode) words := hgf_ans.mono hβ_gr
      have hv3_end : out + words.length ≤ hEndLim := by
        have : grBud ≤ max rmBud grBud := le_max_right _ _
        dsimp only [grBud] at this ⊢; wr_omega
      sep_run
      rw [hv3, Nat.sub_self, Assn.block_zero]
      sep_entail
      dsimp only [rows, rmBud] at *
      push_cast; wr_omega
  · -- `ok = 0`: below threshold → `fallbackP(a, g, h3)`.
    have hnot_all : ¬ (θ_rm (0, H.n) ≤ G.size + rows ∧ θ_sp H.encode ≤ G.size) := by
      rintro ⟨h1, h2_ok⟩
      have hrm1 : rmOk = 1 := hrmOk.trans (ite_eq_left h1)
      have hsp1 : spOk = 1 := hspOk.trans (ite_eq_left h2_ok)
      rw [hrm1, hsp1] at hcond; wr_omega
    have hGn_le_β : G.n ≤ β H.encode := hβ_fb hnot_all
    let sp := smallMinorFallbackSpace H.size G.size
    have hsp_le : sp + 1 ≤ bud - spFitsSp := by
      dsimp only [rows, spFitsSp, sp] at hneed_le hnot_all ⊢
      rw [ite_eq_right hnot_all] at hneed_le; wr_omega
    have hfree_fb : (bud - spFitsSp) + r = sp + (r + (bud - spFitsSp - sp)) := by wr_omega
    sep_apply (congrArg (Assn.free h3) hfree_fb)
    sep_apply Assn.free_add' h3 sp _
    sep_apply Assn.free_add' (h3 + sp) r _
    sep_apply free_le_block h3 sp
    sep_apply Assn.list_append a H.encode G.encode
    have hfb_fit : h3 + sp + 1 < 2 ^ w := by wr_omega
    have hsp_val : H.size + H.size + G.size + G.size + G.size + G.size + G.size + 15 = sp := by
      dsimp only [sp, smallMinorFallbackSpace, hasMinorSearchSpace]; wr_omega
    sep_step from (H, G, β H.encode) with hfb_lo hfb_ans hfb_vle
    iterate 5 sep_step
    sep_apply merge_prefix_hdr2 (by wr_omega) hfb_lo
    sep_apply (Assn.list_append a H.encode G.encode).symm
    have hsp_end : h3 + sp ≤ hEndLim := by wr_omega
    rw [hsp_1, hsp_val]
    sep_run

/-! ## Procedure 3: Top-level `smallDecompEntry` matching `smallDecompositionSpec` -/

/-- Entry procedure for `SmallDecompositionContract`: handles `H.n = 0`, Wagner planarity test,
`RootedMinor` threshold test, and dispatches to `smallDecompPlanar` or `smallDecompNonPlanar`. -/
wram_def smallDecompEntry (planarP rmFitsP planarBrP nonPlanarBrP : ℕ) (a, len, h) {
  hn := mem[a]
  if hn {
    hm := mem[a + 1]
    hlen := 2 + hm + hm
    g := a + hlen
    gn := mem[g]
    gm := mem[g + 1]
    glen := 2 + gm + gm
    hsz := hn + hm
    gsz := gn + gm
    isPlanar := planarP(a, h + 2)
    h1 := h + 61 + hsz + hsz + hsz + hsz
    rows := hlen + hn + 2
    h2 := rmFitsP(0, hn, gsz + rows, h1)
    rmOk := mem[h1]
    if isPlanar {
      v := planarBrP(a, hlen, g, glen, hn, hsz, gsz, rows, rmOk, h, h2)
      return v
    } else {
      v := nonPlanarBrP(a, hlen, g, glen, hn, hsz, gsz, rows, rmOk, h, h2)
      return v
    }
  } else {
    mem[h + 2] := 0
    mem[h + 3] := 0
    mem[h + 4] := 0
    mem[h] := h + 2
    mem[h + 1] := 3
    return h + 5
  }
}

/-! ## Polynomial budget arithmetic for `smallDecompEntry` -/

private theorem smallDecomp_poly_bounds
    {d_sp dF_sp d_wt dF_wt d_rm dF_rm : ℕ}
    {R β_sp : List ℕ → ℕ} {T_sp T_bsp : List ℕ → ℕ → ℕ} {θ_sp : List ℕ → ℕ}
    {C_wt θ_wt : ℕ → ℕ} {θ_rm : ℕ × ℕ → ℕ} {T_rm : ℕ × ℕ → ℕ → ℕ}
    (hSp_poly : ∀ target N, θ_sp target ≤ N →
      R target ≤ (N + 2) ^ d_sp ∧ β_sp target ≤ (N + 2) ^ d_sp ∧
      (∀ n ≤ N, T_sp target n ≤ (N + 2) ^ d_sp) ∧ T_bsp target N ≤ (N + 2) ^ d_sp)
    (hWT_poly : ∀ k N, θ_wt k ≤ N → C_wt k * (N + 1) ≤ (N + 2) ^ d_wt)
    (hRM_poly : ∀ a d N, θ_rm (a, d) ≤ N → T_rm (a, d) N ≤ (N + 2) ^ d_rm)
    (H G : Graph) :
    let budget := smallDecompositionSpace (smallDecompExp d_sp dF_sp d_wt dF_wt d_rm dF_rm) H G
    let rows := H.encode.length + H.n + 2
    let k := planarForcingBound H.n
    61 < budget ∧
    15 * H.n < budget ∧
    2 + smallPlanarTestSpace H.size + fitsSpace2 dF_rm 0 H.n (G.size + rows) +
      (if k ≤ G.size then fitsSpace dF_wt k G.size else 0) +
      (if θ_rm (0, H.n) ≤ G.size + rows ∧ k ≤ G.size ∧ θ_wt k ≤ G.size
       then rows + T_rm (0, H.n) (G.size + rows) +
         max (T_rm (0, H.n) (G.size + rows))
           (C_wt k * (G.size + 1) + decomposePlanarOutputSpace C_wt k G.size)
       else smallMinorFallbackSpace H.size G.size + 1) ≤ budget ∧
    2 + smallPlanarTestSpace H.size + fitsSpace2 dF_rm 0 H.n (G.size + rows) +
      fitsSpace dF_sp H.encode.length G.size +
      (if θ_rm (0, H.n) ≤ G.size + rows ∧ θ_sp H.encode ≤ G.size
       then rows + T_rm (0, H.n) (G.size + rows) +
         max (T_rm (0, H.n) (G.size + rows))
           (T_bsp H.encode G.size + growForestSpace (R H.encode) ((G.size + 2) ^ d_sp) G)
       else smallMinorFallbackSpace H.size G.size + 1) ≤ budget ∧
    (θ_sp H.encode ≤ G.size →
      4 * R H.encode < budget ∧ G.n * (10 * R H.encode) < budget ∧
      R H.encode < budget ∧ β_sp H.encode < budget) := by
  intro budget rows k
  let B := H.size + G.size + 2
  let d0 := smallDecompStageExp d_sp dF_sp d_wt dF_wt d_rm dF_rm
  have hB2 : 2 ≤ B := by dsimp only [B]; wr_omega
  have hBpos : 0 < B := by wr_omega
  have hd0_ge8 : 8 ≤ d0 := by
    dsimp only [d0, smallDecompStageExp]
    exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))))
  have hbud_eq : budget = B ^ (d0 + 4) := rfl
  have hbud_ge : 16 * B ^ d0 ≤ budget := by
    rw [hbud_eq]
    have h16 : 16 ≤ B ^ 4 := (by decide : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_left hB2 4)
    calc 16 * B ^ d0 ≤ B ^ 4 * B ^ d0 := Nat.mul_le_mul_right _ h16
      _ = B ^ (d0 + 4) := by rw [← Nat.pow_add, Nat.add_comm 4]
  have hBd0_pos : 1 ≤ B ^ d0 := Nat.one_le_pow _ _ hBpos
  have hrows_le : rows ≤ 2 * B := by
    have := graph_encode_length H
    dsimp only [rows, B, Graph.size]; wr_omega
  have hHenc_le : H.encode.length ≤ 2 * B := by
    have := graph_encode_length H
    dsimp only [B, Graph.size]; wr_omega
  -- Stage bounds, each `≤ B ^ d0`:
  have h2_le : 2 ≤ B ^ d0 :=
    (by wr_omega : 2 ≤ B).trans (Nat.le_self_pow (by wr_omega) B)
  have hplan_le : smallPlanarTestSpace H.size ≤ B ^ d0 := by
    have h1 : smallPlanarTestSpace H.size ≤ 64 * B := by
      unfold smallPlanarTestSpace hasMinorSearchSpace; dsimp only [B]; wr_omega
    have h64 : 64 ≤ B ^ 6 := (by decide : 64 ≤ 2 ^ 6).trans (Nat.pow_le_pow_left hB2 6)
    calc smallPlanarTestSpace H.size ≤ 64 * B := h1
      _ ≤ B ^ 6 * B := Nat.mul_le_mul_right B h64
      _ = B ^ 7 := by rw [← pow_succ]
      _ ≤ B ^ d0 := Nat.pow_le_pow_right hBpos (by wr_omega)
  have hrmFits_le : fitsSpace2 dF_rm 0 H.n (G.size + rows) ≤ B ^ d0 := by
    unfold fitsSpace2
    have hbase : 0 + H.n + (G.size + rows) + 2 ≤ B ^ 3 := by
      have h1 : 0 + H.n + (G.size + rows) + 2 ≤ 4 * B := by
        dsimp only [B, Graph.size] at hrows_le ⊢; wr_omega
      have h4 : 4 ≤ B ^ 2 := (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left hB2 2)
      calc 0 + H.n + (G.size + rows) + 2 ≤ 4 * B := h1
        _ ≤ B ^ 2 * B := Nat.mul_le_mul_right B h4
        _ = B ^ 3 := by ring
    calc (0 + H.n + (G.size + rows) + 2) ^ (dF_rm + 1)
        ≤ (B ^ 3) ^ (dF_rm + 1) := Nat.pow_le_pow_left hbase _
      _ = B ^ (3 * (dF_rm + 1)) := (pow_mul B 3 _).symm
      _ ≤ B ^ d0 := Nat.pow_le_pow_right hBpos (le_max_left _ _)
  have hwtFits_le : (if k ≤ G.size then fitsSpace dF_wt k G.size else 0) ≤ B ^ d0 := by
    split_ifs with hk
    · unfold fitsSpace
      have hbase : k + G.size + 2 ≤ B ^ 2 := by
        have h1 : k + G.size + 2 ≤ 2 * B := by dsimp only [B]; wr_omega
        calc k + G.size + 2 ≤ 2 * B := h1
          _ ≤ B * B := Nat.mul_le_mul_right B hB2
          _ = B ^ 2 := (sq B).symm
      calc (k + G.size + 2) ^ (dF_wt + 1)
          ≤ (B ^ 2) ^ (dF_wt + 1) := Nat.pow_le_pow_left hbase _
        _ = B ^ (2 * (dF_wt + 1)) := (pow_mul B 2 _).symm
        _ ≤ B ^ d0 := Nat.pow_le_pow_right hBpos
            (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact Nat.zero_le _
  have hspFits_le : fitsSpace dF_sp H.encode.length G.size ≤ B ^ d0 := by
    unfold fitsSpace
    have hbase : H.encode.length + G.size + 2 ≤ B ^ 2 := by
      have h1 : H.encode.length + G.size + 2 ≤ 3 * B := by dsimp only [B]; wr_omega
      have h2 : H.encode.length + G.size + 2 ≤ 2 * B + G.size + 2 := by wr_omega
      -- Actually `H.encode.length = 2 + 2 * H.m ≤ 2 * H.size + 2`, so `H.encode.length + G.size + 2 ≤ 2 * B`!
      have hlenH := graph_encode_length H
      have htight : H.encode.length + G.size + 2 ≤ 2 * B := by dsimp only [B, Graph.size]; wr_omega
      calc H.encode.length + G.size + 2 ≤ 2 * B := htight
        _ ≤ B * B := Nat.mul_le_mul_right B hB2
        _ = B ^ 2 := (sq B).symm
    calc (H.encode.length + G.size + 2) ^ (dF_sp + 1)
        ≤ (B ^ 2) ^ (dF_sp + 1) := Nat.pow_le_pow_left hbase _
      _ = B ^ (2 * (dF_sp + 1)) := (pow_mul B 2 _).symm
      _ ≤ B ^ d0 := Nat.pow_le_pow_right hBpos
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hfb_le : smallMinorFallbackSpace H.size G.size + 1 ≤ B ^ d0 := by
    have h1 : smallMinorFallbackSpace H.size G.size + 1 ≤ 16 * B := by
      unfold smallMinorFallbackSpace hasMinorSearchSpace; dsimp only [B]; wr_omega
    have h16 : 16 ≤ B ^ 4 := (by decide : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_left hB2 4)
    calc smallMinorFallbackSpace H.size G.size + 1 ≤ 16 * B := h1
      _ ≤ B ^ 4 * B := Nat.mul_le_mul_right B h16
      _ = B ^ 5 := by rw [← pow_succ]
      _ ≤ B ^ d0 := Nat.pow_le_pow_right hBpos (by wr_omega)
  have hrm_le : θ_rm (0, H.n) ≤ G.size + rows → T_rm (0, H.n) (G.size + rows) ≤ B ^ d0 := by
    intro hthr
    have h1 := hRM_poly 0 H.n (G.size + rows) hthr
    have hbase : G.size + rows + 2 ≤ B ^ 3 := by
      have h2 : G.size + rows + 2 ≤ 3 * B := by dsimp only [B]; wr_omega
      have h4 : 4 ≤ B ^ 2 := (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left hB2 2)
      calc G.size + rows + 2 ≤ 3 * B := h2
        _ ≤ B ^ 2 * B := Nat.mul_le_mul_right B (by wr_omega)
        _ = B ^ 3 := by ring
    calc T_rm (0, H.n) (G.size + rows) ≤ (G.size + rows + 2) ^ d_rm := h1
      _ ≤ (B ^ 3) ^ d_rm := Nat.pow_le_pow_left hbase _
      _ = B ^ (3 * d_rm) := (pow_mul B 3 _).symm
      _ ≤ B ^ d0 := Nat.pow_le_pow_right hBpos
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hpl_le : θ_wt k ≤ G.size →
      C_wt k * (G.size + 1) + decomposePlanarOutputSpace C_wt k G.size ≤ B ^ d0 := by
    intro hthr
    have h1 : C_wt k * (G.size + 1) ≤ B ^ d_wt :=
      (hWT_poly k G.size hthr).trans (Nat.pow_le_pow_left (by dsimp only [B]; wr_omega) d_wt)
    have h2 : C_wt k * (G.size + 1) + decomposePlanarOutputSpace C_wt k G.size =
        3 * (C_wt k * (G.size + 1)) + 2 * (G.size + 1) := by
      unfold decomposePlanarOutputSpace; ring
    have hG1 : G.size + 1 ≤ B ^ (d_wt + 1) := by
      have hG1' : G.size + 1 ≤ B := by dsimp only [B]; wr_omega
      exact hG1'.trans (Nat.le_self_pow (by wr_omega) B)
    have hBdwt : B ^ d_wt ≤ B ^ (d_wt + 1) := Nat.pow_le_pow_right hBpos (by wr_omega)
    have h8 : 8 ≤ B ^ 3 := (by decide : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left hB2 3)
    calc C_wt k * (G.size + 1) + decomposePlanarOutputSpace C_wt k G.size
        = 3 * (C_wt k * (G.size + 1)) + 2 * (G.size + 1) := h2
      _ ≤ 5 * B ^ (d_wt + 1) := by wr_omega
      _ ≤ B ^ 3 * B ^ (d_wt + 1) := Nat.mul_le_mul_right _ (by wr_omega)
      _ = B ^ (d_wt + 4) := by rw [← Nat.pow_add, show 3 + (d_wt + 1) = d_wt + 4 by wr_omega]
      _ ≤ B ^ d0 := Nat.pow_le_pow_right hBpos
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
  have hgr_le : θ_sp H.encode ≤ G.size →
      T_bsp H.encode G.size + growForestSpace (R H.encode) ((G.size + 2) ^ d_sp) G ≤ 2 * B ^ d0 := by
    intro hthr
    obtain ⟨hR_bd, _, _, hTbsp_bd⟩ := hSp_poly H.encode G.size hthr
    have hB_ge_G : G.size + 2 ≤ B := by dsimp only [B]; wr_omega
    have hgf_bd := (growForest_poly_space_le (G := G) hR_bd).2
    have h2dsp : 2 * d_sp + 17 ≤ d0 := by
      dsimp only [d0, smallDecompStageExp]
      exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))))
    have h1 : T_bsp H.encode G.size ≤ B ^ d0 :=
      hTbsp_bd.trans ((Nat.pow_le_pow_left hB_ge_G d_sp).trans (Nat.pow_le_pow_right hBpos (by wr_omega)))
    have h2 : growForestSpace (R H.encode) ((G.size + 2) ^ d_sp) G ≤ B ^ d0 :=
      hgf_bd.trans ((Nat.pow_le_pow_left hB_ge_G _).trans (Nat.pow_le_pow_right hBpos h2dsp))
    wr_omega
  have hrows_bd : rows ≤ B ^ d0 := by
    have h2B : 2 * B ≤ B ^ 2 := by wr_nlinarith
    exact (hrows_le.trans h2B).trans (Nat.pow_le_pow_right hBpos (by wr_omega))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : 61 < B ^ 8 := (by decide : 61 < 2 ^ 8).trans_le (Nat.pow_le_pow_left hB2 8)
    have : B ^ 8 ≤ B ^ d0 := Nat.pow_le_pow_right hBpos hd0_ge8
    wr_omega
  · have h1 : 15 * H.n < 16 * B := by dsimp only [B, Graph.size]; wr_omega
    have h2 : 16 * B ≤ B ^ 5 := by
      have : 16 ≤ B ^ 4 := (by decide : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_left hB2 4)
      calc 16 * B ≤ B ^ 4 * B := Nat.mul_le_mul_right B this
        _ = B ^ 5 := by rw [← pow_succ]
    have h3 : B ^ 5 ≤ B ^ d0 := Nat.pow_le_pow_right hBpos (by wr_omega)
    wr_omega
  · by_cases hk : k ≤ G.size <;>
      by_cases hc : θ_rm (0, H.n) ≤ G.size + rows ∧ k ≤ G.size ∧ θ_wt k ≤ G.size
    · rw [ite_eq_left hk, ite_eq_left hc]
      have := hwtFits_le; rw [ite_eq_left hk] at this
      have := hrm_le hc.1; have := hpl_le hc.2.2; wr_omega
    · rw [ite_eq_left hk, ite_eq_right hc]
      have := hwtFits_le; rw [ite_eq_left hk] at this; wr_omega
    · exact absurd hc.2.1 hk
    · rw [ite_eq_right hk, ite_eq_right hc]; wr_omega
  · split_ifs with hc
    · have := hrm_le hc.1; have := hgr_le hc.2; wr_omega
    · wr_omega
  · intro hthr
    obtain ⟨hR_bd, hβ_bd, _, _⟩ := hSp_poly H.encode G.size hthr
    have hB_ge_G : G.size + 2 ≤ B := by dsimp only [B]; wr_omega
    have h2dsp : 2 * d_sp + 17 ≤ d0 := by
      dsimp only [d0, smallDecompStageExp]
      exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))))
    have hR_B : R H.encode ≤ B ^ d_sp := hR_bd.trans (Nat.pow_le_pow_left hB_ge_G d_sp)
    have hβ_B : β_sp H.encode ≤ B ^ d_sp := hβ_bd.trans (Nat.pow_le_pow_left hB_ge_G d_sp)
    have h10 : 10 * G.n ≤ B ^ 5 := by
      have : 10 * G.n ≤ 16 * B := by dsimp only [B, Graph.size]; wr_omega
      have h16 : 16 ≤ B ^ 4 := (by decide : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_left hB2 4)
      calc 10 * G.n ≤ 16 * B := this
        _ ≤ B ^ 4 * B := Nat.mul_le_mul_right B h16
        _ = B ^ 5 := by rw [← pow_succ]
    have h10R_le : G.n * (10 * R H.encode) ≤ B ^ d0 := by
      calc G.n * (10 * R H.encode) = (10 * G.n) * R H.encode := by ring
        _ ≤ B ^ 5 * B ^ d_sp := Nat.mul_le_mul h10 hR_B
        _ = B ^ (5 + d_sp) := (Nat.pow_add B 5 d_sp).symm
        _ ≤ B ^ d0 := Nat.pow_le_pow_right hBpos (by wr_omega)
    have h4R_le : 4 * R H.encode ≤ B ^ d0 := by
      have h4 : 4 ≤ B ^ 2 := (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left hB2 2)
      calc 4 * R H.encode ≤ B ^ 2 * B ^ d_sp := Nat.mul_le_mul h4 hR_B
        _ = B ^ (2 + d_sp) := (Nat.pow_add B 2 d_sp).symm
        _ ≤ B ^ d0 := Nat.pow_le_pow_right hBpos (by wr_omega)
    have hβ_le : β_sp H.encode ≤ B ^ d0 := hβ_B.trans (Nat.pow_le_pow_right hBpos (by wr_omega))
    wr_omega

set_option maxHeartbeats 800000 in
theorem smallDecompEntry_meets
    {w d_sp dF_sp d_wt dF_wt d_rm dF_rm : ℕ} {p : Program}
    {f planarP rmFitsP planarBrP nonPlanarBrP : ℕ}
    {R β_sp L θ_sp : List ℕ → ℕ} {T_sp T_fsp T_bsp : List ℕ → ℕ → ℕ}
    {C_wt θ_wt : ℕ → ℕ} {T_fwt : ℕ → ℕ → ℕ}
    {θ_rm : ℕ × ℕ → ℕ} {T_rm T_frm : ℕ × ℕ → ℕ → ℕ}
    {B_frm B_rm : ℕ × ℕ → ℕ → ℕ} {B_fwt : ℕ → ℕ → ℕ}
    {B_fsp B_bsp B_sp : List ℕ → ℕ → ℕ}
    (hSp_poly : ∀ target N, θ_sp target ≤ N →
      R target ≤ (N + 2) ^ d_sp ∧ β_sp target ≤ (N + 2) ^ d_sp ∧
      (∀ n ≤ N, T_sp target n ≤ (N + 2) ^ d_sp) ∧ T_bsp target N ≤ (N + 2) ^ d_sp)
    (hWT_poly : ∀ k N, θ_wt k ≤ N → C_wt k * (N + 1) ≤ (N + 2) ^ d_wt)
    (hRM_poly : ∀ a d N, θ_rm (a, d) ≤ N → T_rm (a, d) N ≤ (N + 2) ^ d_rm)
    (hBfrm : ∀ x N, T_frm x N ≤ B_frm x N)
    (hBrm : ∀ x N, T_rm x N ≤ B_rm x N)
    (hBfwt : ∀ k N, T_fwt k N ≤ B_fwt k N)
    (hBfsp : ∀ t N, T_fsp t N ≤ B_fsp t N)
    (hBbsp : ∀ t N, T_bsp t N ≤ B_bsp t N)
    (hBsp : ∀ t N, ∀ n ≤ N, T_sp t n ≤ B_sp t N)
    (hp : p.procs[f]? = some (smallDecompEntry planarP rmFitsP planarBrP nonPlanarBrP))
    (hplT : Meets w p planarP (smallPlanarTestSpec w))
    (hrmF : Meets w p rmFitsP (thresholdFitsSpec2 w θ_rm dF_rm T_frm))
    (hplBr : Meets w p planarBrP (smallDecompPlanarSpec w dF_wt
      (smallDecompBeta R β_sp θ_rm θ_wt θ_sp) θ_rm T_rm C_wt θ_wt T_fwt))
    (hnpBr : ∀ splitSpaceCoeff splitTimeCoeff,
      Meets w p nonPlanarBrP (smallDecompNonPlanarSpec w dF_sp splitSpaceCoeff splitTimeCoeff
        (smallDecompBeta R β_sp θ_rm θ_wt θ_sp) R β_sp L θ_rm T_rm θ_sp T_sp T_fsp T_bsp)) :
    Meets w p f (smallDecompositionSpec w
      (smallDecompExp d_sp dF_sp d_wt dF_wt d_rm dF_rm)
      (smallDecompBeta R β_sp θ_rm θ_wt θ_sp)
      (smallDecompTime R L C_wt B_frm B_rm B_fwt B_fsp B_bsp B_sp)) := by
  sep_enter ⟨H, G, r⟩ with hH hG ha_fit hbud_fit
  let d := smallDecompExp d_sp dF_sp d_wt dF_wt d_rm dF_rm
  let budget := smallDecompositionSpace d H G
  let β := smallDecompBeta R β_sp θ_rm θ_wt θ_sp
  let T := smallDecompTime R L C_wt B_frm B_rm B_fwt B_fsp B_bsp B_sp
  obtain ⟨h61, h15H, hpl_bud, hnp_bud, hsp_words⟩ :=
    smallDecomp_poly_bounds hSp_poly hWT_poly hRM_poly H G
  change 61 < budget at h61
  change 15 * H.n < budget at h15H
  change _ ≤ budget at hpl_bud
  change _ ≤ budget at hnp_bud
  change _ → 4 * R H.encode < budget ∧ G.n * (10 * R H.encode) < budget ∧
    R H.encode < budget ∧ β_sp H.encode < budget at hsp_words
  change h + budget + r < 2 ^ w at hbud_fit
  have hw61 : 61 < 2 ^ w := by wr_omega
  have hHenc_len : H.encode.length = 2 + H.m + H.m := by rw [graph_encode_length]; wr_omega
  have hGenc_len : G.encode.length = 2 + G.m + G.m := by rw [graph_encode_length]; wr_omega
  have hinp_pos : 0 < (H.encode ++ G.encode).length := by rw [List.length_append, hHenc_len]; wr_omega
  have hH0 : (H.encode ++ G.encode)[0]'hinp_pos = H.n := by
    rw [List.getElem_append_left (by wr_omega)]; rfl
  sep_step
  rw [hH0] at hhn
  subst hhn
  sep_step
  · -- `H.n ≠ 0`
    have hHn_pos : 0 < H.n := Nat.pos_of_ne_zero hcond
    have hinp_gt1 : 1 < (H.encode ++ G.encode).length := by rw [List.length_append, hHenc_len]; wr_omega
    have hH1 : (H.encode ++ G.encode)[1]'hinp_gt1 = H.m := by
      rw [List.getElem_append_left (by wr_omega)]; rfl
    have hG0_lt : H.encode.length < (H.encode ++ G.encode).length := by
      rw [List.length_append, hGenc_len]; wr_omega
    have hG0 : (H.encode ++ G.encode)[H.encode.length]'hG0_lt = G.n := by
      rw [List.getElem_append_right le_rfl]; simp [Graph.encode]
    have hG1_lt : H.encode.length + 1 < (H.encode ++ G.encode).length := by
      rw [List.length_append, hGenc_len]; wr_omega
    have hG1 : (H.encode ++ G.encode)[H.encode.length + 1]'hG1_lt = G.m := by
      rw [List.getElem_append_right (by wr_omega)]
      simp [Graph.encode, encPairs]; rfl
    have hlen_lt : H.encode.length < 2 ^ w := by rw [List.length_append] at ha_fit; wr_omega
    have hglen_lt : G.encode.length < 2 ^ w := by rw [List.length_append] at ha_fit; wr_omega
    have hHsz_lt : H.size < 2 ^ w := by
      have : H.size ≤ smallPlanarTestSpace H.size := by
        unfold smallPlanarTestSpace hasMinorSearchSpace; wr_omega
      wr_omega
    have hGsz_lt : G.size < 2 ^ w := by
      have : G.size ≤ smallMinorFallbackSpace H.size G.size := by
        unfold smallMinorFallbackSpace hasMinorSearchSpace; wr_omega
      have : G.size ≤ budget := by
        by_cases hc : θ_rm (0, H.n) ≤ G.size + (H.encode.length + H.n + 2) ∧
            planarForcingBound H.n ≤ G.size ∧ θ_wt (planarForcingBound H.n) ≤ G.size
        · rw [ite_eq_left hc] at hpl_bud
          have : 2 * (G.size + 1) ≤ decomposePlanarOutputSpace C_wt (planarForcingBound H.n) G.size := by
            unfold decomposePlanarOutputSpace; exact Nat.mul_le_mul_right _ (by wr_omega)
          wr_omega
        · rw [ite_eq_right hc] at hpl_bud; wr_omega
      wr_omega
    have hHnm_lt : H.n + H.m < 2 ^ w := hHsz_lt
    have hGnm_lt : G.n + G.m < 2 ^ w := hGsz_lt
    sep_step; rw [hH1] at hhm
    sep_step; have hhlen_eq : hlen = H.encode.length := by wr_omega
    rw [hhlen_eq]
    sep_step; rw [hg]
    sep_step; rw [hG0] at hgn
    sep_step; rw [hG1] at hgm
    sep_step; have hglen_eq : glen = G.encode.length := by wr_omega
    rw [hglen_eq]
    sep_step; have hhsz_eq : hsz = H.size := by dsimp only [Graph.size]; wr_omega
    rw [hhsz_eq]
    sep_step; rw [hgn, hgm, show G.n + G.m = G.size from rfl]
    -- Split `Assn.free h (budget + r)` for `(h, h+1)`, `smallPlanarTest`, `rmFits`, and the branch.
    let planSp := smallPlanarTestSpace H.size
    let rows := H.encode.length + H.n + 2
    let rmFitsSp := fitsSpace2 dF_rm 0 H.n (G.size + rows)
    have hpre_le : 2 + planSp + rmFitsSp ≤ budget := by
      dsimp only [planSp, rows, rmFitsSp] at *; wr_omega
    let budRem := budget - (2 + planSp + rmFitsSp)
    have hfree_split : budget + r = 2 + (planSp + (rmFitsSp + (budRem + r))) := by wr_omega
    sep_apply (congrArg (Assn.free h) hfree_split)
    sep_apply Assn.free_add' h 2 _
    sep_apply (show Assn.free h 2 = (h ↦ 0) * (h + 1 ↦ 0) by simp [Assn.free_succ])
    sep_apply Assn.free_add' (h + 2) planSp _
    sep_apply free_le_block (h + 2) planSp
    sep_apply Assn.list_append a H.encode G.encode
    have hHfit : a + H.encode.length < 2 ^ w := by rw [List.length_append] at ha_fit; wr_omega
    have hrmFits_pos : 2 ≤ rmFitsSp := by
      unfold rmFitsSp fitsSpace2
      exact (by wr_omega : 2 ≤ 0 + H.n + (G.size + rows) + 2).trans (Nat.le_self_pow (by wr_omega) _)
    have hplT_fit : h + 2 + planSp + 1 < 2 ^ w := by wr_omega
    sep_step from H with hpl_01 hpl_iff
    have hh1_val : h + 61 + H.size + H.size + H.size + H.size = h + 2 + planSp := by
      dsimp only [planSp, smallPlanarTestSpace, hasMinorSearchSpace, minorWordBound]; wr_omega
    sep_step; rw [hh1, hh1_val]
    have hGrows_lt : G.size + rows < 2 ^ w := by
      have : G.size + rows ≤ rmFitsSp := by
        unfold rmFitsSp fitsSpace2
        exact (by wr_omega : G.size + rows ≤ 0 + H.n + (G.size + rows) + 2).trans (Nat.le_self_pow (by wr_omega) _)
      wr_omega
    sep_step
    rw [hrows_1]
    have hrm_fit : h + 2 + planSp + rmFitsSp + (budRem + r) < 2 ^ w := by wr_omega
    sep_step from (0, H.n, G.size + rows, budRem + r) with hh2_lo hh2_hi
    sep_step
    sep_apply merge_prefix_fits (by wr_omega : h + 2 ≤ h + 2 + planSp) hh2_lo
    sep_apply (Assn.list_append a H.encode G.encode).symm
    have hh2_end : h2 + budRem ≤ h + budget := by wr_omega
    have hh2_fit : h2 + budRem + r < 2 ^ w := by wr_omega
    have hHenc_sz : encodedTargetSize H.encode = H.size := encodedTargetSize_encode H
    have hHenc_0 : H.encode.getD 0 0 = H.n := rfl
    sep_step
    · -- Planar branch: `isPlanar ≠ 0`, so `isPlanar = 1` and `H.EmbedsIn 2 True`.
      have hHplan : H.EmbedsIn 2 True := hpl_iff.mp (by wr_omega)
      have hβ_wt : widthTestBound (planarForcingBound H.n) ≤ β H.encode := by
        dsimp only [β, smallDecompBeta]; rw [hHenc_0]
        exact le_trans (le_max_left _ _) (le_max_right _ _)
      have hβ_fb : ¬ (θ_rm (0, H.n) ≤ G.size + rows ∧ planarForcingBound H.n ≤ G.size ∧
          θ_wt (planarForcingBound H.n) ≤ G.size) → G.n ≤ β H.encode := by
        intro hnot
        have hGn_le : G.n ≤ G.size := Nat.le_add_right _ _
        have hthr_le : smallDecompThreshold θ_rm θ_wt θ_sp H.encode ≤ β H.encode := by
          dsimp only [β, smallDecompBeta]
          exact le_trans (le_max_right _ _) (le_max_right _ _)
        dsimp only [smallDecompThreshold] at hthr_le
        rw [hHenc_0] at hthr_le
        by_contra hgt
        apply hnot
        refine ⟨?_, ?_, ?_⟩ <;> wr_omega
      have hneed_pl : (if planarForcingBound H.n ≤ G.size
            then fitsSpace dF_wt (planarForcingBound H.n) G.size else 0) +
          (if θ_rm (0, H.n) ≤ G.size + rows ∧ planarForcingBound H.n ≤ G.size ∧
              θ_wt (planarForcingBound H.n) ≤ G.size
           then rows + T_rm (0, H.n) (G.size + rows) +
             max (T_rm (0, H.n) (G.size + rows))
               (C_wt (planarForcingBound H.n) * (G.size + 1) +
                 decomposePlanarOutputSpace C_wt (planarForcingBound H.n) G.size)
           else smallMinorFallbackSpace H.size G.size + 1) ≤ budRem := by
        dsimp only [budRem, planSp, rows, rmFitsSp] at *; wr_omega
      sep_step from (H, G, budRem, r, h + budget)
      sep_run
      have hT_ge : smallPlanarTestTime H.size + T_frm (0, H.n) (G.size + rows) +
          ((1150 * H.n + 110) + T_fwt (planarForcingBound H.n) G.size +
            (T_rm (0, H.n) (G.size + rows) + 17 * H.encode.length + 150) +
            (100 * T_rm (0, H.n) (G.size + rows) + 150) +
            (18 * C_wt (planarForcingBound H.n) + 160) * (G.size + 1) +
            smallMinorFallbackTime H.size G.size + 400) + 200 ≤ T H.encode G.size := by
        dsimp only [T, smallDecompTime]
        rw [hHenc_0, hHenc_sz]
        have := hBfrm (0, H.n) (G.size + rows)
        have := hBrm (0, H.n) (G.size + rows)
        have := hBfwt (planarForcingBound H.n) G.size
        dsimp only [rows] at *
        wr_omega
      have hcast := Int.ofNat_le.mpr hT_ge
      push_cast at hcast ⊢
      wr_linarith
    · -- Non-planar branch: `isPlanar = 0`, so `¬ H.EmbedsIn 2 True`.
      have hHnp : ¬ H.EmbedsIn 2 True := fun hp' => by
        have := hpl_iff.mpr hp'; wr_omega
      have hβ_gr : max (6 * R H.encode) (β_sp H.encode) ≤ β H.encode := by
        dsimp only [β, smallDecompBeta]; exact le_max_left _ _
      have hβ_fb : ¬ (θ_rm (0, H.n) ≤ G.size + rows ∧ θ_sp H.encode ≤ G.size) →
          G.n ≤ β H.encode := by
        intro hnot
        have hGn_le : G.n ≤ G.size := Nat.le_add_right _ _
        have hthr_le : smallDecompThreshold θ_rm θ_wt θ_sp H.encode ≤ β H.encode := by
          dsimp only [β, smallDecompBeta]
          exact le_trans (le_max_right _ _) (le_max_right _ _)
        dsimp only [smallDecompThreshold] at hthr_le
        rw [hHenc_0] at hthr_le
        by_contra hgt
        apply hnot
        refine ⟨?_, ?_⟩ <;> wr_omega
      let spSC := (G.size + 2) ^ d_sp
      let spTC := B_sp H.encode G.size
      have hnpBr_inst := hnpBr spSC spTC
      have hgr_cond : θ_sp H.encode ≤ G.size →
          4 * R H.encode < 2 ^ w ∧ G.n * (10 * R H.encode) < 2 ^ w ∧
          R H.encode < 2 ^ w ∧ β_sp H.encode < 2 ^ w ∧
          (∀ n ≤ G.size, ∀ u m, 0 < u → n ≤ (6 * R H.encode + 1) * (u + m) →
            T_sp H.encode n ≤ spSC * (u + m)) ∧
          (∀ n ≤ G.size, ∀ u m, 0 < u → n ≤ (6 * R H.encode + 1) * (u + m) →
            T_sp H.encode n ≤ spTC * (u + m)) := by
        intro hthr
        obtain ⟨h4R, h10R, hRlt, hβlt⟩ := hsp_words hthr
        obtain ⟨_, _, hTsp_poly, _⟩ := hSp_poly H.encode G.size hthr
        refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, ?_, ?_⟩
        · intro n hn u m hu _
          exact (hTsp_poly n hn).trans (Nat.le_mul_of_pos_right _ (by wr_omega))
        · intro n hn u m hu _
          exact (hBsp H.encode G.size n hn).trans (Nat.le_mul_of_pos_right _ (by wr_omega))
      have hneed_np : fitsSpace dF_sp H.encode.length G.size +
          (if θ_rm (0, H.n) ≤ G.size + rows ∧ θ_sp H.encode ≤ G.size
           then rows + T_rm (0, H.n) (G.size + rows) +
             max (T_rm (0, H.n) (G.size + rows))
               (T_bsp H.encode G.size + growForestSpace (R H.encode) spSC G)
           else smallMinorFallbackSpace H.size G.size + 1) ≤ budRem := by
        dsimp only [budRem, planSp, rows, rmFitsSp, spSC] at *; wr_omega
      sep_step from (H, G, budRem, r, h + budget)
      sep_run
      have hrank_le : growCreditRank (G.n * (3 * R H.encode)) + 1 ≤
          3 * (G.size * (3 * R H.encode) + 1) := by
        have h1 := growCreditRank_add_one_le (G.n * (3 * R H.encode))
        have h2 : Nat.log 2 (G.n * (3 * R H.encode)) ≤ G.n * (3 * R H.encode) := Nat.log_le_self 2 _
        have h3 : G.n ≤ G.size := Nat.le_add_right _ _
        have h4 : G.n * (3 * R H.encode) ≤ G.size * (3 * R H.encode) := Nat.mul_le_mul_right _ h3
        wr_omega
      have hgf_time_le : growForestTime (R H.encode) (L H.encode) spTC G ≤
          growTimeCoeff (R H.encode) spTC * G.size * (3 * (G.size * (3 * R H.encode) + 1)) +
            (178 * (6 * R H.encode + 1) + 217 * growOutputCoeff (R H.encode) (L H.encode) + 2500) *
              (G.size + 1) + 2000 := by
        unfold growForestTime
        have := Nat.mul_le_mul_left (growTimeCoeff (R H.encode) spTC * G.size) hrank_le
        wr_omega
      have hT_ge : smallPlanarTestTime H.size + T_frm (0, H.n) (G.size + rows) +
          (T_fsp H.encode G.size +
            (T_rm (0, H.n) (G.size + rows) + 17 * H.encode.length + 150) +
            (100 * T_rm (0, H.n) (G.size + rows) + 150) +
            T_bsp H.encode G.size + growForestTime (R H.encode) (L H.encode) spTC G +
            smallMinorFallbackTime H.size G.size + 400) + 200 ≤ T H.encode G.size := by
        dsimp only [T, smallDecompTime]
        rw [hHenc_0, hHenc_sz]
        have := hBfrm (0, H.n) (G.size + rows)
        have := hBrm (0, H.n) (G.size + rows)
        have := hBfsp H.encode G.size
        have := hBbsp H.encode G.size
        dsimp only [rows, spTC] at *
        wr_omega
      have hcast := Int.ofNat_le.mpr hT_ge
      push_cast at hcast ⊢
      wr_linarith
  · -- `H.n = 0`: write `[0, 0, 0]` at `h + 2`, store `(h + 2, 3)` at `(h, h + 1)`, return `h + 5`.
    have hHn0 : H.n = 0 := hcond
    have hbud_ge5 : 5 ≤ budget := by wr_omega
    have hfree_split : budget + r = 2 + (3 + (r + (budget - 5))) := by wr_omega
    sep_apply (congrArg (Assn.free h) hfree_split)
    sep_apply Assn.free_add' h 2 _
    sep_apply (show Assn.free h 2 = (h ↦ 0) * (h + 1 ↦ 0) by simp [Assn.free_succ])
    sep_apply Assn.free_add' (h + 2) 3 _
    sep_apply (show Assn.free (h + 2) 3 = (h + 2 ↦ 0) * (h + 3 ↦ 0) * (h + 4 ↦ 0) by
      simp [Assn.free_succ, mul_assoc])
    sep_apply Assn.free_add' (h + 2 + 3) r (budget - 5)
    iterate 5 sep_step
    sep_apply (show (h + 2 ↦ 0) * (h + 3 ↦ 0) * (h + 4 ↦ 0) = Assn.list (h + 2) [0, 0, 0] by
      simp [Assn.list_cons, mul_assoc])
    have hans0 : IsDecompositionAnswer H G (β H.encode) [0, 0, 0] := emptyTarget_answer hH hHn0
    have htime0 : 200 ≤ T H.encode G.size := by
      dsimp only [T, smallDecompTime]; wr_omega
    sep_run
    · simp only [Nat.sub_self, List.length_cons, List.length_nil, Nat.zero_add,
        show h + 5 - (h + 2 + 3) = 0 by wr_omega, Assn.block_zero]
      sep_entail
      dsimp only [T] at htime0
      wr_omega
    · dsimp only [budget, d] at hbud_ge5; wr_omega

/-! ## Bundled deterministic module and `smallDecompositionContract_of_contracts` -/

/-- Driver module for `SmallDecompositionContract` (internal helpers prefixed `"sd:"`). -/
def smallDecompDriverMod (rmQuery rmFits wtEntry wtFits _spEntry spFits spBound : String) :
    Module String :=
  ⟨[("sd:entry", fun i => smallDecompEntry (i "sm:planarTest") (i ("rm:" ++ rmFits))
      (i "sd:planar") (i "sd:nonPlanar")),
    ("sd:planar", fun i => smallDecompPlanar (i "sd:forcingBound") (i ("wt:" ++ wtFits))
      (i "sm:fallback") (i "sd:query") (i "sd:writeMinor") (i "sd:planDecomp")),
    ("sd:nonPlanar", fun i => smallDecompNonPlanar (i ("sp:" ++ spFits)) (i "sm:fallback")
      (i "sd:query") (i "sd:writeMinor") (i ("sp:" ++ spBound)) (i "growForest")),
    ("sd:copy", fun _ => WordRAM.Std.copy),
    ("sd:forcingPow", fun _ => forcingMulPow),
    ("sd:forcingBound", fun i => cappedForcingBound (i "sd:forcingPow")),
    ("sd:prepareUnrooted", fun i => prepareUnrooted (i "sd:copy")),
    ("sd:testUnrooted", fun i => testUnrooted (i "sd:prepareUnrooted") (i ("rm:" ++ rmQuery))),
    ("sd:query", fun i => decomposeQuery (i "sd:testUnrooted")),
    ("sd:skipLists", fun i => skipEncodedLists (i "sd:skipLists")),
    ("sd:writeMinor", fun i => writeUnrootedAnswer (i "sd:skipLists") (i "sd:copy")),
    ("sd:writePlanar", fun i => writePlanarAnswer (i "sd:copy")),
    ("sd:planDecomp", fun i => decomposePlanar (i ("wt:" ++ wtEntry)) (i "sd:writePlanar"))]⟩

theorem smallDecompDriverMod_noRand (rmQuery rmFits wtEntry wtFits spEntry spFits spBound : String) :
    (smallDecompDriverMod rmQuery rmFits wtEntry wtFits spEntry spFits spBound).NoRand := by
  unfold smallDecompDriverMod
  wram_no_rand

/-- Complete list of sub-modules forming the `SmallDecompositionContract` bundle. -/
def smallDecompMods (rmQuery rmFits wtEntry wtFits spEntry spFits spBound : String)
    (mRM mWT mSp : Module String) : List (Module String) :=
  smallDecompDriverMod rmQuery rmFits wtEntry wtFits spEntry spFits spBound ::
  smallMinorMod ::
  smallMinorCheckMod ::
  growForestModules ("sp:" ++ spEntry) ++
  [renameModule ("rm:" ++ ·) mRM,
   renameModule ("wt:" ++ ·) mWT,
   renameModule ("sp:" ++ ·) mSp]

/-- Single bundled deterministic `Module String` satisfying `SmallDecompositionContract`. -/
def smallDecompBundle (rmQuery rmFits wtEntry wtFits spEntry spFits spBound : String)
    (mRM mWT mSp : Module String) : Module String :=
  ⟨linkProcs (smallDecompMods rmQuery rmFits wtEntry wtFits spEntry spFits spBound mRM mWT mSp)⟩

private lemma sd_prefix_injective (p : String) : Function.Injective (p ++ ·) := by
  intro a b h
  have hl : (p ++ a).toList = (p ++ b).toList := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at hl
  exact String.toList_inj.mp (List.append_cancel_left hl)

private lemma sd_prefix_ne_two {p q : String} (hpq : p.toList.take 2 ≠ q.toList.take 2)
    (hp2 : p.toList.length ≥ 2) (hq2 : q.toList.length ≥ 2)
    (a b : String) : p ++ a ≠ q ++ b := by
  intro h
  have hl := congrArg (fun s => s.toList.take 2) h
  rw [String.toList_append, String.toList_append, List.take_append_of_le_length hp2,
    List.take_append_of_le_length hq2] at hl
  exact hpq hl

private lemma sd_linkNames_append (ms₁ ms₂ : List (Module String)) :
    linkNames (ms₁ ++ ms₂) = linkNames ms₁ ++ linkNames ms₂ := by
  unfold linkNames
  induction ms₁ with
  | nil => simp [linkProcs]
  | cons m ms ih =>
    simp only [List.cons_append, linkProcs_cons, List.map_append, List.append_assoc, ih]

private lemma sd_mem_prefixed_of_ne_take3 {l l' : List String} {p : String}
    (hp : p.toList.length = 3)
    (h : ∀ s ∈ l, s.toList.take 3 ≠ p.toList) :
    ∀ x ∈ l, ∀ y ∈ List.map (p ++ ·) l', x ≠ y := by
  intro x hx y hy heq
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
  have h1 := h x hx
  rw [heq, String.toList_append, List.take_append_of_le_length (by wr_omega),
    List.take_of_length_le (by wr_omega)] at h1
  exact h1 rfl

theorem smallDecompBundle_names_nodup
    (rmQuery rmFits wtEntry wtFits spEntry spFits spBound : String)
    {mRM mWT mSp : Module String}
    (hRM : mRM.names.Nodup) (hWT : mWT.names.Nodup) (hSp : mSp.names.Nodup) :
    (smallDecompBundle rmQuery rmFits wtEntry wtFits spEntry spFits spBound mRM mWT mSp).names.Nodup := by
  change (linkNames (smallDecompMods rmQuery rmFits wtEntry wtFits spEntry spFits spBound mRM mWT mSp)).Nodup
  let baseMods := smallDecompDriverMod rmQuery rmFits wtEntry wtFits spEntry spFits spBound ::
    smallMinorMod :: smallMinorCheckMod :: growForestModules ("sp:" ++ spEntry)
  have hbase_eq : linkNames baseMods =
      ["sd:entry", "sd:planar", "sd:nonPlanar", "sd:copy", "sd:forcingPow", "sd:forcingBound",
        "sd:prepareUnrooted", "sd:testUnrooted", "sd:query", "sd:skipLists", "sd:writeMinor",
        "sd:writePlanar", "sd:planDecomp"] ++
      ["sm:advanceDigit", "sm:checkCand", "sm:scanDepth", "sm:scanFirst", "sm:hasMinor",
        "sm:writeK5", "sm:writeK33", "sm:planarTest", "sm:writeTriv", "sm:fallback"] ++
      ["sm:scanBranch", "sm:parseBranches", "sm:relaxBranch", "sm:checkReach",
        "sm:checkConn", "sm:pairMatch", "sm:checkEdges", "sm:checkMinor"] ++
      growForestModule.names ++
      ["grow", "grow.splitSetup", "grow.split", "grow.weights", "grow.setup",
        "grow.mark", "grow.markList", "grow.buckets", "grow.bucket",
        "grow.vertexPairs", "grow.edgePairs", "grow.emit", "grow.saveRecord",
        "grow.appendRecord", "grow.openFrame", "grow.scan", "grow.traverseAt"] ++
      growTraversalModule.names ++ growChildModule.names ++ growNodeModule.names ++
      growDrawingModule.names ++ incMod.names ++ compOffMod.names ++ adjMod.names ++
      arrayMod.names := by
    simp only [baseMods, linkNames, linkProcs_cons, List.map_append]
    rw [show (linkProcs (growForestModules ("sp:" ++ spEntry))).map Prod.fst =
        linkNames (growForestModules ("sp:" ++ spEntry)) from rfl, growForestModules_names]
    simp only [smallDecompDriverMod, smallMinorMod, smallMinorCheckMod, List.map_cons,
      List.map_nil, List.append_assoc]
  have hbase_nd : (linkNames baseMods).Nodup := by
    rw [hbase_eq, growChildModule_names, growNodeModule_names, growDrawingModule_names]
    exact nodup_of_check (by decide)
  have hbase_no_pref : ∀ p ∈ (["rm:", "wt:", "sp:"] : List String),
      ∀ s ∈ linkNames baseMods, s.toList.take 3 ≠ p.toList := by
    rw [hbase_eq, growChildModule_names, growNodeModule_names, growDrawingModule_names]
    decide +kernel
  have hln : linkNames (smallDecompMods rmQuery rmFits wtEntry wtFits spEntry spFits spBound mRM mWT mSp) =
      linkNames baseMods ++
      (mRM.names.map ("rm:" ++ ·) ++ (mWT.names.map ("wt:" ++ ·) ++ mSp.names.map ("sp:" ++ ·))) := by
    have hmods_eq : smallDecompMods rmQuery rmFits wtEntry wtFits spEntry spFits spBound mRM mWT mSp =
        baseMods ++ [renameModule ("rm:" ++ ·) mRM, renameModule ("wt:" ++ ·) mWT,
          renameModule ("sp:" ++ ·) mSp] := by
      simp only [smallDecompMods, baseMods, List.cons_append]
    rw [hmods_eq, sd_linkNames_append]
    congr 1
    simp only [linkNames, linkProcs_cons, linkProcs_nil, List.append_nil, List.map_append,
      renameModule, WordRAM.Module.names, List.map_map]
    rfl
  rw [hln]
  have hrm_nd : (mRM.names.map ("rm:" ++ ·)).Nodup := hRM.map (sd_prefix_injective "rm:")
  have hwt_nd : (mWT.names.map ("wt:" ++ ·)).Nodup := hWT.map (sd_prefix_injective "wt:")
  have hsp_nd : (mSp.names.map ("sp:" ++ ·)).Nodup := hSp.map (sd_prefix_injective "sp:")
  have hwt_sp : (mWT.names.map ("wt:" ++ ·) ++ mSp.names.map ("sp:" ++ ·)).Nodup :=
    List.nodup_append.mpr ⟨hwt_nd, hsp_nd, fun x hx y hy => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      exact sd_prefix_ne_two (by decide) (by decide) (by decide) a b⟩
  have hrm_rest : (mRM.names.map ("rm:" ++ ·) ++
      (mWT.names.map ("wt:" ++ ·) ++ mSp.names.map ("sp:" ++ ·))).Nodup :=
    List.nodup_append.mpr ⟨hrm_nd, hwt_sp, fun x hx y hy => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      rcases List.mem_append.mp hy with hy | hy <;> obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      · exact sd_prefix_ne_two (by decide) (by decide) (by decide) a b
      · exact sd_prefix_ne_two (by decide) (by decide) (by decide) a b⟩
  refine List.nodup_append.mpr ⟨hbase_nd, hrm_rest, fun x hx y hy => ?_⟩
  rcases List.mem_append.mp hy with hy | hy
  · exact sd_mem_prefixed_of_ne_take3 (p := "rm:") (by decide) (hbase_no_pref "rm:" (by simp)) x hx y hy
  · rcases List.mem_append.mp hy with hy | hy
    · exact sd_mem_prefixed_of_ne_take3 (p := "wt:") (by decide) (hbase_no_pref "wt:" (by simp)) x hx y hy
    · exact sd_mem_prefixed_of_ne_take3 (p := "sp:") (by decide) (hbase_no_pref "sp:" (by simp)) x hx y hy

theorem smallDecompBundle_noRand
    (rmQuery rmFits wtEntry wtFits spEntry spFits spBound : String)
    {mRM mWT mSp : Module String}
    (hRM : mRM.NoRand) (hWT : mWT.NoRand) (hSp : mSp.NoRand) :
    (smallDecompBundle rmQuery rmFits wtEntry wtFits spEntry spFits spBound mRM mWT mSp).NoRand := by
  intro p hp idx
  have hmem : ∃ m ∈ smallDecompMods rmQuery rmFits wtEntry wtFits spEntry spFits spBound mRM mWT mSp,
      p ∈ m.procs := by
    have haux : ∀ ms : List (Module String), p ∈ linkProcs ms → ∃ m ∈ ms, p ∈ m.procs := by
      intro ms h
      induction ms with
      | nil => simp [linkProcs] at h
      | cons m ms ih =>
        rw [linkProcs_cons] at h
        rcases List.mem_append.mp h with hm | hms
        · exact ⟨m, List.mem_cons_self, hm⟩
        · obtain ⟨m', hm', hp'⟩ := ih hms
          exact ⟨m', List.mem_cons_of_mem _ hm', hp'⟩
    exact haux _ hp
  obtain ⟨m, hm, hpm⟩ := hmem
  unfold smallDecompMods at hm
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hm
  rcases hm with (rfl | rfl | rfl | hm) | rfl | rfl | rfl
  · exact smallDecompDriverMod_noRand _ _ _ _ _ _ _ p hpm idx
  · exact smallMinorMod_noRand p hpm idx
  · exact smallMinorCheckMod_noRand p hpm idx
  · exact growForestModules_noRand ("sp:" ++ spEntry) m hm p hpm idx
  · exact renameModule_noRand ("rm:" ++ ·) hRM p hpm idx
  · exact renameModule_noRand ("wt:" ++ ·) hWT p hpm idx
  · exact renameModule_noRand ("sp:" ++ ·) hSp p hpm idx

private theorem placed_mem_of_bundle {ms : List (WordRAM.Module String)} {P : Program} {idx : String → ℕ}
    (hpl : (WordRAM.Module.mk (linkProcs ms)).Placed P idx) {m : WordRAM.Module String} (hm : m ∈ ms) :
    m.Placed P idx := by
  intro name body hmem
  apply hpl name body
  have haux : ∀ l : List (WordRAM.Module String), m ∈ l → (name, body) ∈ m.procs →
      (name, body) ∈ linkProcs l := by
    intro l hml hpm
    induction l with
    | nil => cases hml
    | cons a as ih =>
      rw [linkProcs_cons]
      rcases List.mem_cons.mp hml with rfl | has
      · exact List.mem_append_left _ hpm
      · exact List.mem_append_right _ (ih has)
  exact haux ms hm hmem

/-- `SmallDecompositionContract` proved from `SplitContract`, `WidthTestContract`, and
`RootedMinorContract`. -/
theorem smallDecompositionContract_of_widthContract
    (hSp : SplitContract)
    (hWT : WidthTestContract)
    (hRM : RootedMinorContract) :
    SmallDecompositionContract := by
  obtain ⟨R, β_sp, L, θ_sp, d_sp, dF_sp, T_sp, T_fsp, T_bsp,
    hR_comp, hβsp_comp, hL_comp, hθsp_comp, hTsp_al, hTfsp_al, hTbsp_al,
    hR_pos, hSp_poly, mSp, spEntry, spFits, spBound,
    hSp_nr, hSp_nd, _, _, _, hSp_meets⟩ := hSp
  obtain ⟨C_wt, θ_wt, d_wt, dF_wt, T_fwt,
    hCwt_comp, hθwt_comp, hTfwt_al, hWT_poly,
    mWT, wtEntry, wtFits, hWT_nr, hWT_nd, _, _, hWT_meets⟩ := hWT
  obtain ⟨T_rm, _, _, θ_rm, d_rm, dF_rm, T_frm,
    hTrm_al, _, _, hθrm_comp, hTfrm_al, hRM_poly,
    mRM, _, rmQuery, _, _, rmFits,
    hRM_nr, hRM_nd, _, _, _, _, _, hRM_meets⟩ := hRM
  obtain ⟨B_frm, hBfrm_comp, hBfrm_le⟩ := almostLinear_le_quad hTfrm_al
  obtain ⟨B_rm, hBrm_comp, hBrm_le⟩ := almostLinear_le_quad hTrm_al
  obtain ⟨B_fwt, hBfwt_comp, hBfwt_le⟩ := almostLinear_le_quad hTfwt_al
  obtain ⟨B_fsp, hBfsp_comp, hBfsp_le⟩ := almostLinear_le_quad hTfsp_al
  obtain ⟨B_bsp, hBbsp_comp, hBbsp_le⟩ := almostLinear_le_quad hTbsp_al
  obtain ⟨B_sp0, hBsp0_comp, hBsp0_le⟩ := almostLinear_le_quad hTsp_al
  obtain ⟨C_sp, hCsp_comp, hCsp_bd⟩ := hTsp_al
  let B_sp : List ℕ → ℕ → ℕ := fun t N => C_sp t 0 * ((N + 2) * (N + 2))
  have hBsp_comp : Computable₂ B_sp :=
    have hN2 : Computable₂ (fun (_ : List ℕ) (N : ℕ) => N + 2) :=
      Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 2)
    Primrec.nat_mul.to_comp.comp
      (hCsp_comp.comp Computable.fst (Computable.const 0))
      (Primrec.nat_mul.to_comp.comp hN2 hN2)
  have hBsp_le : ∀ t N, ∀ n ≤ N, T_sp t n ≤ B_sp t N := by
    intro t N n hn
    have h0 := hCsp_bd t n 0
    simp only [Nat.cast_zero, zero_add, div_one] at h0
    have hr : ((n : ℝ) + 2) ^ ((1 : ℝ) + 1) = ((((n + 2) * (n + 2) : ℕ) : ℝ)) := by
      rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, sq]
      push_cast; rfl
    rw [hr] at h0
    have hnat : T_sp t n ≤ C_sp t 0 * ((n + 2) * (n + 2)) := by exact_mod_cast h0
    exact hnat.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by wr_omega) (by wr_omega)))
  let d := smallDecompExp d_sp dF_sp d_wt dF_wt d_rm dF_rm
  let β := smallDecompBeta R β_sp θ_rm θ_wt θ_sp
  let T := smallDecompTime R L C_wt B_frm B_rm B_fwt B_fsp B_bsp B_sp
  let mBundle := smallDecompBundle rmQuery rmFits wtEntry wtFits spEntry spFits spBound mRM mWT mSp
  refine ⟨β, d, T,
    computable_smallDecompBeta hR_comp hβsp_comp hθrm_comp hθwt_comp hθsp_comp,
    computable₂_smallDecompTime hR_comp hL_comp hCwt_comp hBfrm_comp hBrm_comp hBfwt_comp
      hBfsp_comp hBbsp_comp hBsp_comp,
    mBundle, "sd:entry",
    smallDecompBundle_noRand rmQuery rmFits wtEntry wtFits spEntry spFits spBound hRM_nr hWT_nr hSp_nr,
    smallDecompBundle_names_nodup rmQuery rmFits wtEntry wtFits spEntry spFits spBound hRM_nd hWT_nd hSp_nd,
    by
      unfold mBundle smallDecompBundle smallDecompMods smallDecompDriverMod
      simp [WordRAM.Module.names, linkProcs_cons],
    fun w P idx hpl => ?_⟩
  have hpl_drv : (smallDecompDriverMod rmQuery rmFits wtEntry wtFits spEntry spFits spBound).Placed P idx :=
    placed_mem_of_bundle hpl (by simp [smallDecompMods])
  have hpl_sm : smallMinorMod.Placed P idx :=
    placed_mem_of_bundle hpl (by simp [smallDecompMods])
  have hpl_chk : smallMinorCheckMod.Placed P idx :=
    placed_mem_of_bundle hpl (by simp [smallDecompMods])
  have hpl_gr : ∀ m ∈ growForestModules ("sp:" ++ spEntry), m.Placed P idx :=
    fun m hm => placed_mem_of_bundle hpl (by simp [smallDecompMods]; exact Or.inr (Or.inr (Or.inr (Or.inl hm))))
  have hpl_arr : arrayMod.Placed P idx :=
    hpl_gr arrayMod (by simp [growForestModules, growProcedureModules])
  have hpl_rm : mRM.Placed P (idx ∘ ("rm:" ++ ·)) :=
    placed_of_renameModule (placed_mem_of_bundle hpl (by simp [smallDecompMods]))
  have hpl_wt : mWT.Placed P (idx ∘ ("wt:" ++ ·)) :=
    placed_of_renameModule (placed_mem_of_bundle hpl (by simp [smallDecompMods]))
  have hpl_sp : mSp.Placed P (idx ∘ ("sp:" ++ ·)) :=
    placed_of_renameModule (placed_mem_of_bundle hpl (by simp [smallDecompMods]))
  obtain ⟨hplanT_m, hfall_m⟩ := smallMinorMod_placed_meets (w := w) hpl_sm hpl_chk hpl_arr
  obtain ⟨_, hrmQ_m, _, _, hrmF_m⟩ := hRM_meets w P (idx ∘ ("rm:" ++ ·)) hpl_rm
  obtain ⟨hwtE_m, hwtF_m⟩ := hWT_meets w P (idx ∘ ("wt:" ++ ·)) hpl_wt
  obtain ⟨hspE_m, hspF_m, hspB_m⟩ := hSp_meets w P (idx ∘ ("sp:" ++ ·)) hpl_sp
  have hfb_m := cappedForcingBound_meets (w := w)
    (hpl_drv "sd:forcingBound" (fun i => cappedForcingBound (i "sd:forcingPow"))
      (by simp [smallDecompDriverMod]))
    (hpl_drv "sd:forcingPow" (fun _ => forcingMulPow) (by simp [smallDecompDriverMod]))
  have hprep_m := prepareUnrooted_meets (w := w)
    (hpl_drv "sd:prepareUnrooted" (fun i => prepareUnrooted (i "sd:copy"))
      (by simp [smallDecompDriverMod]))
    (hpl_drv "sd:copy" (fun _ => WordRAM.Std.copy) (by simp [smallDecompDriverMod]))
  have htest_m := testUnrooted_meets
    (hpl_drv "sd:testUnrooted" (fun i => testUnrooted (i "sd:prepareUnrooted") (i ("rm:" ++ rmQuery)))
      (by simp [smallDecompDriverMod])) hprep_m hrmQ_m
  have hq_m := decomposeQuery_meets
    (hpl_drv "sd:query" (fun i => decomposeQuery (i "sd:testUnrooted"))
      (by simp [smallDecompDriverMod])) htest_m
  have hwr_m := writeUnrootedAnswer_meets (w := w)
    (hpl_drv "sd:writeMinor" (fun i => writeUnrootedAnswer (i "sd:skipLists") (i "sd:copy"))
      (by simp [smallDecompDriverMod]))
    (hpl_drv "sd:skipLists" (fun i => skipEncodedLists (i "sd:skipLists"))
      (by simp [smallDecompDriverMod]))
    (hpl_drv "sd:copy" (fun _ => WordRAM.Std.copy) (by simp [smallDecompDriverMod]))
  have hwp_m := writePlanarAnswer_meets (w := w)
    (hpl_drv "sd:writePlanar" (fun i => writePlanarAnswer (i "sd:copy"))
      (by simp [smallDecompDriverMod]))
    (hpl_drv "sd:copy" (fun _ => WordRAM.Std.copy) (by simp [smallDecompDriverMod]))
  have hpd_m := decomposePlanar_meets
    (hpl_drv "sd:planDecomp" (fun i => decomposePlanar (i ("wt:" ++ wtEntry)) (i "sd:writePlanar"))
      (by simp [smallDecompDriverMod])) hwtE_m hwp_m
  have hplBr_m := smallDecompPlanar_meets (β := β) (θ_rm := θ_rm)
    (hpl_drv "sd:planar" (fun i => smallDecompPlanar (i "sd:forcingBound") (i ("wt:" ++ wtFits))
      (i "sm:fallback") (i "sd:query") (i "sd:writeMinor") (i "sd:planDecomp"))
      (by simp [smallDecompDriverMod]))
    hfb_m hwtF_m hfall_m hq_m hwr_m hpd_m
  have hnpBr_m : ∀ sc tc,
      Meets w P (idx "sd:nonPlanar") (smallDecompNonPlanarSpec w dF_sp sc tc β R β_sp L
        θ_rm T_rm θ_sp T_sp T_fsp T_bsp) := fun sc tc =>
    smallDecompNonPlanar_meets
      (hpl_drv "sd:nonPlanar" (fun i => smallDecompNonPlanar (i ("sp:" ++ spFits)) (i "sm:fallback")
        (i "sd:query") (i "sd:writeMinor") (i ("sp:" ++ spBound)) (i "growForest"))
        (by simp [smallDecompDriverMod]))
      hspF_m hfall_m hq_m hwr_m hspB_m
      (runGrowForest_meets (w := w) (p := P) (idx := idx) (splitEntry := "sp:" ++ spEntry)
        (splitSpaceCoeff := sc) (splitTimeCoeff := tc) hR_pos hpl_gr hspE_m)
  exact smallDecompEntry_meets
    hSp_poly hWT_poly (fun a d N h => (hRM_poly a d N h).1 N le_rfl)
    hBfrm_le hBrm_le hBfwt_le hBfsp_le hBbsp_le hBsp_le
    (hpl_drv "sd:entry" (fun i => smallDecompEntry (i "sm:planarTest") (i ("rm:" ++ rmFits))
      (i "sd:planar") (i "sd:nonPlanar")) (by simp [smallDecompDriverMod]))
    hplanT_m hrmF_m hplBr_m hnpBr_m

/-- **Main result:** `SmallDecompositionContract` follows from `SplitContract`,
`RootedMinorContract`, and `LeanContract`. -/
theorem smallDecompositionContract_of_contracts
    (hSp : SplitContract)
    (hRM : RootedMinorContract)
    (hLean : LeanContract) :
    SmallDecompositionContract :=
  smallDecompositionContract_of_widthContract hSp (widthTestContract_of_leanContract hLean) hRM

end MinorDecomp
