module

public import MinorDecomp.Drivers.SplitPrefix
public import MinorDecomp.Drivers.SplitCentroidAlgo
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Top-level balanced split procedure for Lemma 5.1 (`SplitMain`)

Assembles the deterministic Word-RAM entry procedure `splitMain` meeting
`splitSpec w (splitROf P.σ P.Q) (splitBetaOf P.σ P.Q) (splitLinFactorOf P.σ P.Q) (splitMainBudget P)`:

1. `splitMainBack`: extracts a weighted centroid bag via `splitFindCentroid` and delegates to
   `splitMainDispatch`.
2. `splitMain`: handles `J.n = 0` via `splitZeroCase`, otherwise chains `splitMainPrefix` and
   `splitMainBack`, merging all scratch into contiguous blocks.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std Wram
open scoped BigOperators

/-! ## 1. `splitMainBack`: centroid extraction + small/large dispatch -/

/-- Back-half helper for `splitMain`: extracts a weighted centroid bag via `splitFindCentroid`
and delegates to `splitMainDispatch`. -/
wram_def splitMainBack (centroidP dispatchP : ℕ)
    (aPtr, hLen, jPtr, jLen, xPtr, xLen, wtPtr, sVal, qVal, rVal, dPtr, dLen, resPtr, leanEnd) {
  n := mem[jPtr]
  bagPtr := leanEnd
  centWork := bagPtr + n
  bLen := centroidP(n, dPtr, dLen, wtPtr, bagPtr, centWork)
  centSp := 2 * n + 10 * dLen + 1
  branchHp := centWork + centSp
  v := dispatchP(aPtr, hLen, jPtr, jLen, xPtr, xLen, wtPtr, bagPtr, bLen, sVal, qVal, rVal, resPtr, branchHp)
  return v
}

/-- Input bundle for `splitMainBack`. -/
structure SplitMainBackInput where
  H : Graph
  J : Graph
  X : List ℕ
  weights : List ℕ
  D : TreeDecomp
  r : ℕ

/-- Space budget of `splitMainBack`. -/
def splitMainBackSpace (P : SplitBudgetParams) (target : List ℕ) (N : ℕ) : ℕ :=
  let leanBudMax := splitLeanBudMax P target N
  N + (2 * N + 10 * leanBudMax + 1) + splitMainDispSpace P target N

/-- Time budget of `splitMainBack`. -/
def splitMainBackCost (P : SplitBudgetParams) (target : List ℕ) (N : ℕ) : ℕ :=
  let leanBudMax := splitLeanBudMax P target N
  (2 * N + 10 * leanBudMax + 1) + P.K_cent * (N + leanBudMax + 1) +
    splitMainDispCost P target N + 80

/-- Specification of `splitMainBack` over opaque parameter and budget functions. -/
def splitMainBackSpec (w : ℕ) (σ Q h0F R0F β0F L0F : List ℕ → ℕ)
    (leanBudF backBudF : List ℕ → ℕ → ℕ) : Spec SplitMainBackInput where
  pre := fun s args =>
    ⨆ (aPtr : ℕ) (jPtr : ℕ) (xPtr : ℕ) (wtPtr : ℕ) (dPtr : ℕ) (resPtr : ℕ) (leanEnd : ℕ),
      let σ0 := σ s.H.encode
      let q0 := Q s.H.encode
      let R0 := R0F s.H.encode
      let backBud := backBudF s.H.encode s.J.size
      ⌜args = [aPtr, s.H.encode.length, jPtr, s.J.encode.length, xPtr, s.X.length, wtPtr,
          σ0, q0, R0, dPtr, s.D.encode.length, resPtr, leanEnd] ∧
        s.H.IsSimple ∧ ¬ s.H.EmbedsIn 2 True ∧ s.J.IsSimple ∧ ¬ s.H.HasMinor s.J ∧
        10 ≤ σ0 ∧ 3 * σ0 + 5 ≤ q0 ∧ 1 ≤ s.J.n ∧
        s.X.toFinset ⊆ Finset.range s.J.n ∧ s.X.length ≤ 6 * R0 ∧
        s.weights.length = s.J.n ∧ s.weights.sum < 2 ^ w ∧
        s.D.IsLean s.J (h0F s.H.encode) ∧ s.D.encode.length ≤ leanBudF s.H.encode s.J.size ∧
        aPtr + s.H.encode.length < 2 ^ w ∧ jPtr + s.J.encode.length < 2 ^ w ∧
        xPtr + s.X.length < 2 ^ w ∧ wtPtr + s.J.n < 2 ^ w ∧
        dPtr + s.D.encode.length < 2 ^ w ∧ resPtr + 2 < 2 ^ w ∧
        11 < 2 ^ w ∧ 7 * R0 < 2 ^ w ∧ 6 * σ0 + 6 + 6 * R0 < 2 ^ w ∧
        leanEnd + backBud + s.r < 2 ^ w⌝ *
      Assn.list aPtr s.H.encode *
      Assn.list jPtr s.J.encode *
      Assn.list xPtr s.X *
      Assn.list wtPtr s.weights *
      Assn.list dPtr s.D.encode *
      Assn.block resPtr 2 *
      Assn.free leanEnd (backBud + s.r)
  post := fun s args v =>
    ⨆ (aPtr : ℕ) (jPtr : ℕ) (xPtr : ℕ) (wtPtr : ℕ) (dPtr : ℕ) (resPtr : ℕ) (leanEnd : ℕ)
      (outPtr : ℕ) (K : List ℕ) (edges : List (ℕ × ℕ)) (E : Option AlmostEmbedding),
      let σ0 := σ s.H.encode
      let q0 := Q s.H.encode
      let backBud := backBudF s.H.encode s.J.size
      let out := splitWords K edges E
      ⌜args = [aPtr, s.H.encode.length, jPtr, s.J.encode.length, xPtr, s.X.length, wtPtr,
          σ0, q0, R0F s.H.encode, dPtr, s.D.encode.length, resPtr, leanEnd] ∧
        leanEnd ≤ outPtr ∧ outPtr + out.length ≤ v ∧ v ≤ leanEnd + backBud ∧
        SplitResult s.H s.J s.X s.weights (R0F s.H.encode) (β0F s.H.encode) K edges E ∧
        (∀ A ∈ E, A.encode.length ≤
          L0F s.H.encode * ((K.toFinset ∪ s.X.toFinset).card + edges.length + 1))⌝ *
      Assn.list aPtr s.H.encode *
      Assn.list jPtr s.J.encode *
      Assn.list xPtr s.X *
      Assn.list wtPtr s.weights *
      Assn.list dPtr s.D.encode *
      (resPtr ↦ outPtr) * (resPtr + 1 ↦ out.length) *
      Assn.block leanEnd (outPtr - leanEnd) *
      Assn.list outPtr out *
      Assn.block (outPtr + out.length) (v - (outPtr + out.length)) *
      Assn.free v s.r

private lemma sm_back_merge {leanEnd outPtr n centSp : ℕ} {B : List ℕ}
    (hBL : B.length ≤ n) (h3 : leanEnd + n + centSp ≤ outPtr) :
    Assn.list leanEnd B * Assn.block (leanEnd + B.length) (n - B.length) *
    Assn.block (leanEnd + n) centSp *
    Assn.block (leanEnd + n + centSp) (outPtr - (leanEnd + n + centSp)) ≤
    Assn.block leanEnd (outPtr - leanEnd) := by
  refine le_trans (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.list_le_block rfl) le_rfl) le_rfl) le_rfl) (le_of_eq ?_)
  rw [sh_block_add_eq rfl, show B.length + (n - B.length) = n by wr_omega,
    sh_block_add_eq rfl, sh_block_add_eq (by wr_omega)]
  congr 1; wr_omega

/-- Verification of `splitMainBack` over opaque parameter and budget functions. -/
theorem splitMainBack_meets_aux {w : ℕ} {p : Program} {f centroidP dispatchP Kcent : ℕ}
    {σ Q h0F R0F β0F L0F : List ℕ → ℕ}
    {leanBudF dispBudF backBudF dispCostF backCostF : List ℕ → ℕ → ℕ}
    (hsp : ∀ target N, N + (2 * N + 10 * leanBudF target N + 1) + dispBudF target N ≤
      backBudF target N)
    (hcost : ∀ target N, (2 * N + 10 * leanBudF target N + 1) +
      Kcent * (N + leanBudF target N + 1) + dispCostF target N + 80 ≤ backCostF target N)
    (hp : p.procs[f]? = some (splitMainBack centroidP dispatchP))
    (hcentP : Meets w p centroidP ((splitFindCentroidSpec w).withCost fun s _ =>
      Kcent * (s.J.n + s.D.encode.length + 1)))
    (hdispP : Meets w p dispatchP ((splitMainDispatchSpec w σ Q h0F R0F β0F L0F dispBudF).withCost
      fun s _ => dispCostF s.H.encode s.J.size)) :
    Meets w p f ((splitMainBackSpec w σ Q h0F R0F β0F L0F leanBudF backBudF).withCost fun s _ =>
      backCostF s.H.encode s.J.size) := by
  sep_enter s with hH hHnp hJ hHnm hσ10 hQge hn1 hXsub hXlen hwtL hwtSum hD_lean hdLen_le
    haFit hjFit hxFit hwtFit hdFit hresFit hw11 h7Rfit hdegMaxFit hbackFit
  have hn_sz : s.J.n ≤ s.J.size := by simp [Graph.size]
  have hcentSp_eq : 2 * s.J.n + 10 * s.D.encode.length + 1 =
      splitCentroidSpace s.J.n s.D.encode.length := by unfold splitCentroidSpace; wr_omega
  have hcentSp_le : splitCentroidSpace s.J.n s.D.encode.length ≤
      2 * s.J.size + 10 * leanBudF s.H.encode s.J.size + 1 := by
    clear * - hn_sz hdLen_le hcentSp_eq; wr_omega
  have hcentC : Kcent * (s.J.n + s.D.encode.length + 1) ≤
      Kcent * (s.J.size + leanBudF s.H.encode s.J.size + 1) :=
    Nat.mul_le_mul_left _ (by clear * - hn_sz hdLen_le; wr_omega)
  have hback_sp : s.J.n + splitCentroidSpace s.J.n s.D.encode.length +
      dispBudF s.H.encode s.J.size ≤ backBudF s.H.encode s.J.size := by
    have := hsp s.H.encode s.J.size; clear * - this hn_sz hcentSp_le; wr_omega
  have hcost_ok : splitCentroidSpace s.J.n s.D.encode.length +
      Kcent * (s.J.n + s.D.encode.length + 1) + dispCostF s.H.encode s.J.size + 80 ≤
      backCostF s.H.encode s.J.size := by
    have := hcost s.H.encode s.J.size; clear * - this hcentSp_le hcentC; wr_omega
  wr_set extra := backBudF s.H.encode s.J.size - s.J.n -
    splitCentroidSpace s.J.n s.D.encode.length - dispBudF s.H.encode s.J.size
  have hbag_fit : leanEnd + s.J.n < 2 ^ w := by clear * - hback_sp hbackFit; wr_omega
  have hcent_fit : leanEnd + s.J.n + splitCentroidSpace s.J.n s.D.encode.length + 0 < 2 ^ w := by
    clear * - hback_sp hbackFit; wr_omega
  have hdisp_fit : leanEnd + s.J.n + splitCentroidSpace s.J.n s.D.encode.length +
      dispBudF s.H.encode s.J.size + (s.r + extra) < 2 ^ w := by
    clear * - hback_sp hbackFit; wr_omega
  have hw4 : 4 < 2 ^ w := by clear * - hw11; wr_omega
  have hJval : s.J.IsValid := hJ.1
  have hTD : s.D.IsTreeDecomposition s.J := hD_lean.1
  have hcentSp_fit1 : 2 * s.J.n < 2 ^ w := by clear * - hcent_fit hcentSp_eq; wr_omega
  have hcentSp_fit2 : 10 * s.D.encode.length < 2 ^ w := by clear * - hcent_fit hcentSp_eq; wr_omega
  have hcentSp_fit3 : 2 * s.J.n + 10 * s.D.encode.length < 2 ^ w := by
    clear * - hcent_fit hcentSp_eq; wr_omega
  have hcentSp_fit4 : 2 * s.J.n + 10 * s.D.encode.length + 1 < 2 ^ w := by
    clear * - hcent_fit hcentSp_eq; wr_omega
  clear hsp hcost hn_sz hdLen_le hcentSp_le hcentC
  sep_apply sh_graph_encode_split jPtr s.J
  sep_step; subst hn
  sep_apply (sh_graph_encode_split jPtr s.J).symm
  sep_step -- bagPtr := leanEnd
  sep_step; subst hcentWork
  sep_apply (show Assn.free leanEnd (backBudF s.H.encode s.J.size + s.r) =
      Assn.free leanEnd (s.J.n + (splitCentroidSpace s.J.n s.D.encode.length +
        (dispBudF s.H.encode s.J.size + (s.r + extra)))) by
    congr 1; clear * - hback_sp; wr_omega)
  sep_apply s2_free_split leanEnd s.J.n _
  sep_apply s2_free_le_block leanEnd s.J.n
  sep_apply s2_free_split (leanEnd + s.J.n) (splitCentroidSpace s.J.n s.D.encode.length) _
  sep_apply sh_free_to_tank (leanEnd + s.J.n) (splitCentroidSpace s.J.n s.D.encode.length)
  sep_apply (show Assn.tank (leanEnd + s.J.n) (splitCentroidSpace s.J.n s.D.encode.length) =
      Assn.tank (leanEnd + s.J.n) (splitCentroidSpace s.J.n s.D.encode.length + 0) by simp)
  sep_step from (⟨s.J, s.D, s.weights, 0⟩ : SplitCentroidInput) with hB_le hB_nd hB_eq hown hcent
  clear hcentP
  sep_apply (show Assn.tank (leanEnd + s.J.n + splitCentroidSpace s.J.n s.D.encode.length) 0 = 1 by
    simp [Assn.tank, Assn.free])
  sep_step with hcentSp_s; rw [hcentSp_eq] at hcentSp_s; subst hcentSp_s
  sep_step; subst hbranchHp
  have hb_fit : leanEnd + B.length < 2 ^ w := by clear * - hB_le hbag_fit; wr_omega
  sep_step from (⟨s.H, s.J, s.X, s.weights, R0F s.H.encode, s.D, owner, t₀, B, s.r + extra⟩ :
      SplitLargeBranchInput)
    with houtP_ge hmid_d hhi_d hSR_d hLin_d
  clear hdispP
  sep_apply sm_back_merge (centSp := splitCentroidSpace s.J.n s.D.encode.length) hB_le houtP_ge
  sep_apply s2_free_split v s.r extra
  sep_apply sh_free_le_gc (v + s.r) extra
  have hout_ge_l : leanEnd ≤ outPtr := by clear * - houtP_ge; wr_omega
  have hv_le_back : v ≤ leanEnd + backBudF s.H.encode s.J.size := by
    clear * - hhi_d hback_sp; wr_omega
  clear hH hHnp hJ hJval hHnm hσ10 hQge hn1 hXsub hXlen hwtL hwtSum hD_lean hTD haFit hjFit hxFit
    hwtFit hdFit hresFit hw11 hw4 h7Rfit hdegMaxFit hbackFit hback_sp hcentSp_eq hbag_fit
    hcent_fit hdisp_fit hcentSp_fit1 hcentSp_fit2 hcentSp_fit3 hcentSp_fit4 hB_le hB_nd hB_eq
    hown hcent hb_fit houtP_ge hhi_d
  sep_step

/-- Verification of `splitMainBack` instantiated at `P : SplitBudgetParams`. -/
theorem splitMainBack_meets {w : ℕ} {p : Program} {f centroidP dispatchP : ℕ}
    {P : SplitBudgetParams}
    (hp : p.procs[f]? = some (splitMainBack centroidP dispatchP))
    (hcentP : Meets w p centroidP ((splitFindCentroidSpec w).withCost fun s _ =>
      P.K_cent * (s.J.n + s.D.encode.length + 1)))
    (hdispP : Meets w p dispatchP ((splitMainDispatchSpec w P.σ P.Q (splitHOf P.σ P.Q)
        (splitROf P.σ P.Q) (splitBetaOf P.σ P.Q) (splitLinFactorOf P.σ P.Q)
        (splitMainDispSpace P)).withCost fun s _ =>
      splitMainDispCost P s.H.encode s.J.size)) :
    Meets w p f ((splitMainBackSpec w P.σ P.Q (splitHOf P.σ P.Q) (splitROf P.σ P.Q)
        (splitBetaOf P.σ P.Q) (splitLinFactorOf P.σ P.Q) (splitLeanBudMax P)
        (splitMainBackSpace P)).withCost fun s _ =>
      splitMainBackCost P s.H.encode s.J.size) :=
  splitMainBack_meets_aux (fun _ _ => le_rfl) (fun _ _ => le_rfl) hp hcentP hdispP

/-! ## 2. `splitMain`: top-level Lemma 5.1 (`Split`) entry procedure -/

/-- Top-level deterministic Word-RAM entry procedure for Lemma 5.1 (`Split`). -/
wram_def splitMain (zeroP prefixP backP : ℕ)
    (aPtr, hLen, jPtr, jLen, xPtr, xLen, wtPtr, h) {
  n := mem[jPtr]
  if n == 0 {
    v := zeroP(h)
    return v
  } else {
    m := mem[jPtr + 1]
    metaPtr := h + 2
    workPtr := h + 7
    leanEnd := prefixP(aPtr, hLen, jPtr, jLen, n + m, metaPtr, workPtr)
    sVal := mem[metaPtr]
    qVal := mem[metaPtr + 1]
    rVal := mem[metaPtr + 2]
    dPtr := mem[metaPtr + 3]
    dLen := mem[metaPtr + 4]
    v := backP(aPtr, hLen, jPtr, jLen, xPtr, xLen, wtPtr, sVal, qVal, rVal, dPtr, dLen, h, leanEnd)
    return v
  }
}

private lemma sm_outer_merge
    {h dPtr leanEnd outPtr dLen sVal qVal rVal : ℕ} {Denc : List ℕ}
    (hDL : Denc.length = dLen)
    (h1 : h + 7 ≤ dPtr) (h2 : dPtr + dLen ≤ leanEnd) (h3 : leanEnd ≤ outPtr) :
    (h + 2 ↦ sVal) * (h + 2 + 1 ↦ qVal) * (h + 2 + 2 ↦ rVal) * (h + 2 + 3 ↦ dPtr) * (h + 2 + 4 ↦ dLen) *
    Assn.block (h + 7) (dPtr - (h + 7)) *
    Assn.list dPtr Denc *
    Assn.block (dPtr + dLen) (leanEnd - (dPtr + dLen)) *
    Assn.block leanEnd (outPtr - leanEnd) ≤
    Assn.block (h + 2) (outPtr - (h + 2)) := by
  have hm : (h + 2 ↦ sVal) * (h + 2 + 1 ↦ qVal) * (h + 2 + 2 ↦ rVal) * (h + 2 + 3 ↦ dPtr) *
      (h + 2 + 4 ↦ dLen) ≤ Assn.block (h + 2) 5 := by
    refine le_trans (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (sh_pt_le_block _ _) (sh_pt_le_block _ _)) (sh_pt_le_block _ _))
      (sh_pt_le_block _ _)) (sh_pt_le_block _ _)) (le_of_eq ?_)
    repeat' rw [sh_block_add_eq (by wr_omega)]
  have hd : Assn.block (h + 7) (dPtr - (h + 7)) * Assn.list dPtr Denc *
      Assn.block (dPtr + dLen) (leanEnd - (dPtr + dLen)) ≤ Assn.block (h + 7) (leanEnd - (h + 7)) := by
    refine le_trans (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block hDL))
      le_rfl) (le_of_eq ?_)
    rw [sh_block_add_eq (by wr_omega), sh_block_add_eq (by wr_omega)]; congr 1; wr_omega
  calc _ = ((h + 2 ↦ sVal) * (h + 2 + 1 ↦ qVal) * (h + 2 + 2 ↦ rVal) * (h + 2 + 3 ↦ dPtr) *
        (h + 2 + 4 ↦ dLen)) *
      (Assn.block (h + 7) (dPtr - (h + 7)) * Assn.list dPtr Denc *
        Assn.block (dPtr + dLen) (leanEnd - (dPtr + dLen))) *
      Assn.block leanEnd (outPtr - leanEnd) := by simp only [mul_assoc]
    _ ≤ Assn.block (h + 2) 5 * Assn.block (h + 7) (leanEnd - (h + 7)) *
        Assn.block leanEnd (outPtr - leanEnd) :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le hm hd) le_rfl
    _ = Assn.block (h + 2) (outPtr - (h + 2)) := by
      rw [sh_block_add_eq (by wr_omega), sh_block_add_eq (by wr_omega)]; congr 1; wr_omega

private lemma sm_param_fits {w σ0 q0 h bud r : ℕ}
    (hσ : 10 ≤ σ0) (hQ : 3 * σ0 + 5 ≤ q0)
    (hβ_le : splitBeta σ0 q0 + 200 ≤ bud) (hbudFit : h + bud + r < 2 ^ w) :
    5 ≤ bud ∧ σ0 < 2 ^ w ∧ q0 < 2 ^ w ∧ splitR σ0 q0 < 2 ^ w ∧
    7 * splitR σ0 q0 < 2 ^ w ∧ 6 * σ0 + 6 + 6 * splitR σ0 q0 < 2 ^ w ∧
    11 < 2 ^ w ∧ 4 < 2 ^ w ∧ 1 < 2 ^ w := by
  have hch := split_param_chain hσ hQ
  have h7R : 7 * splitR σ0 q0 ≤ splitBeta σ0 q0 := le_max_left _ _
  have h1 : (4 * σ0 + 3 + 6 * splitR σ0 q0) +
      ((4 * σ0 + 3 + 6 * splitR σ0 q0) + 3 * σ0) * (2 * σ0 + 1) ≤ splitBeta σ0 q0 :=
    le_max_right _ _
  have h2 : 4 * σ0 + 3 + 6 * splitR σ0 q0 + 3 * σ0 ≤
      ((4 * σ0 + 3 + 6 * splitR σ0 q0) + 3 * σ0) * (2 * σ0 + 1) :=
    Nat.le_mul_of_pos_right _ (by wr_omega)
  wr_omega

/-- Verification of `splitMain` over opaque parameter and budget functions. -/
theorem splitMain_meets_aux {w : ℕ} {p : Program} {f zeroP prefixP backP : ℕ}
    {σ Q h0F R0F β0F L0F : List ℕ → ℕ}
    {leanBudF prefSpF prefCostF backBudF backCostF budF : List ℕ → ℕ → ℕ}
    (hσ10 : ∀ target, 10 ≤ σ target)
    (hQge : ∀ target, 3 * σ target + 5 ≤ Q target)
    (hfits : ∀ target N h r, h + budF target N + r < 2 ^ w →
      5 ≤ budF target N ∧ σ target < 2 ^ w ∧ Q target < 2 ^ w ∧ R0F target < 2 ^ w ∧
      7 * R0F target < 2 ^ w ∧ 6 * σ target + 6 + 6 * R0F target < 2 ^ w ∧
      11 < 2 ^ w ∧ 4 < 2 ^ w ∧ 1 < 2 ^ w)
    (hsp_le : ∀ target N, 7 + prefSpF target N + backBudF target N ≤ budF target N ∧
      N ≤ backBudF target N)
    (hcost_le : ∀ target N, prefCostF target N + backCostF target N + 120 ≤ budF target N)
    (hp : p.procs[f]? = some (splitMain zeroP prefixP backP))
    (hzero : Meets w p zeroP ((splitZeroCaseSpec w).withCost fun _ _ => 60))
    (hprefP : Meets w p prefixP ((splitMainPrefixSpec w σ Q h0F R0F leanBudF prefSpF).withCost
      fun (H, J, _) _ => prefCostF H.encode J.size))
    (hbackP : Meets w p backP ((splitMainBackSpec w σ Q h0F R0F β0F L0F leanBudF backBudF).withCost
      fun s _ => backCostF s.H.encode s.J.size)) :
    Meets w p f (splitSpec w R0F β0F L0F budF) := by
  sep_enter ⟨H, J, X, weights, r⟩ with hH hHnp hJ hHnm hXnd hXsub hXlen hwtL hwtSum
    haFit hjFit hxFit hwtFit hbudFit
  have hσ_ge : 10 ≤ σ H.encode := hσ10 H.encode
  have hQ_ge : 3 * σ H.encode + 5 ≤ Q H.encode := hQge H.encode
  have ⟨h5bud, hσ_lt, hq_lt, hR_lt, h7R_lt, hdegMax_lt, hw11, hw4, hw1⟩ :=
    hfits H.encode J.size h r hbudFit
  have ⟨hsp_sum, hN_le_back⟩ := hsp_le H.encode J.size
  have hcost_sum := hcost_le H.encode J.size
  clear hσ10 hQge hfits hsp_le hcost_le
  sep_apply sh_graph_encode_split j J
  sep_step
  sep_step -- if n == 0
  · -- Branch `J.n = 0`
    clear hprefP hbackP
    sep_apply (sh_graph_encode_split j J).symm
    sep_step from (H, J, X, weights, R0F H.encode, β0F H.encode, budF H.encode J.size, r)
      with hlo0 hmid0 hhi0 hSR0
    have hlin0 : ∀ A' ∈ (none : Option AlmostEmbedding), A'.encode.length ≤
        L0F H.encode *
          ((([] : List ℕ).toFinset ∪ X.toFinset).card + ([] : List (ℕ × ℕ)).length + 1) := by
      intro _ hm; cases hm
    clear hH hHnp hJ hHnm hXnd hXsub hXlen hwtL hwtSum haFit hjFit hxFit hwtFit hbudFit
      hσ_ge hQ_ge h5bud hσ_lt hq_lt hR_lt h7R_lt hdegMax_lt hw11 hw4 hw1 hsp_sum hN_le_back
      hzero hcond
    sep_step
  · -- Branch `J.n > 0`
    clear hzero
    have hn1 : 1 ≤ J.n := by clear * - hcond; wr_omega
    sep_step
    sep_apply (sh_graph_encode_split j J).symm
    sep_step -- metaPtr := h + 2
    sep_step -- workPtr := h + 7
    have hsz_fit : J.n + J.m < 2 ^ w := by
      have : J.n + J.m = J.size := rfl
      clear * - this hN_le_back hsp_sum hbudFit; wr_omega
    have hmeta_fit : h + 2 + 5 < 2 ^ w := by clear * - hsp_sum hbudFit; wr_omega
    have hres_fit : h + 2 < 2 ^ w := by clear * - hsp_sum hbudFit; wr_omega
    have hpref_fit : h + 7 + prefSpF H.encode J.size +
        (backBudF H.encode J.size + (r + (budF H.encode J.size - 7 - prefSpF H.encode J.size -
          backBudF H.encode J.size))) < 2 ^ w := by
      clear * - hsp_sum hbudFit; wr_omega
    have hJval : J.IsValid := hJ.1
    have hwt_fit' : wt + J.n < 2 ^ w := hwtL ▸ hwtFit
    sep_apply (show Assn.free h (budF H.encode J.size + r) =
        Assn.free h (2 + (5 + (prefSpF H.encode J.size + (backBudF H.encode J.size +
          (r + (budF H.encode J.size - 7 - prefSpF H.encode J.size - backBudF H.encode J.size)))))) by
      congr 1; clear * - hsp_sum; wr_omega)
    sep_apply s2_free_split h 2 _
    sep_apply s2_free_le_block h 2
    sep_apply s2_free_split (h + 2) 5 _
    sep_apply s2_free_le_block (h + 2) 5
    rw [show h + 2 + 5 = h + 7 by wr_omega]
    sep_step from (H, J, backBudF H.encode J.size +
        (r + (budF H.encode J.size - 7 - prefSpF H.encode J.size - backBudF H.encode J.size)))
      with _ hd_ge hd_mid hlean_hi hdLen_le hD_lean
    clear hprefP
    sep_step; subst hsVal
    sep_step; subst hqVal
    sep_step; subst hrVal
    sep_step
    sep_step; subst hdLen
    have hd_fit : dPtr + D.encode.length < 2 ^ w := by clear * - hd_mid hlean_hi hpref_fit; wr_omega
    have hback_fit : leanEnd + backBudF H.encode J.size +
        (r + (budF H.encode J.size - 7 - prefSpF H.encode J.size - backBudF H.encode J.size)) <
        2 ^ w := by
      clear * - hlean_hi hpref_fit; wr_omega
    sep_step from (⟨H, J, X, weights, D,
        r + (budF H.encode J.size - 7 - prefSpF H.encode J.size - backBudF H.encode J.size)⟩ :
        SplitMainBackInput)
      with houtP_ge hmid_b hhi_b hSR_b hLin_b
    clear hbackP
    sep_apply sm_outer_merge rfl hd_ge hd_mid houtP_ge
    sep_apply s2_free_split v r
      (budF H.encode J.size - 7 - prefSpF H.encode J.size - backBudF H.encode J.size)
    sep_apply sh_free_le_gc (v + r)
      (budF H.encode J.size - 7 - prefSpF H.encode J.size - backBudF H.encode J.size)
    have hp_lo : h + 2 ≤ outPtr := by clear * - hd_ge hd_mid houtP_ge; wr_omega
    have hv_hi : v ≤ h + budF H.encode J.size := by clear * - hhi_b hlean_hi hsp_sum; wr_omega
    clear hH hHnp hJ hJval hHnm hXnd hXsub hXlen hwtL hwtSum haFit hjFit hxFit hwtFit hbudFit
      hσ_ge hQ_ge h5bud hsp_sum hN_le_back hσ_lt hq_lt hR_lt h7R_lt hdegMax_lt hw11 hw4 hw1
      hn1 hsz_fit hmeta_fit hres_fit hpref_fit hwt_fit' hd_ge hd_mid hlean_hi hdLen_le hD_lean
      hd_fit hback_fit houtP_ge hhi_b hcond
    sep_step

/-- Full verification of `splitMain` meeting `splitSpec`. -/
theorem splitMain_meets {w : ℕ} {p : Program}
    {f zeroP prefixP backP : ℕ} {P : SplitBudgetParams}
    (hσ10 : ∀ target, 10 ≤ P.σ target)
    (hQge : ∀ target, 3 * P.σ target + 5 ≤ P.Q target)
    (hp : p.procs[f]? = some (splitMain zeroP prefixP backP))
    (hzero : Meets w p zeroP ((splitZeroCaseSpec w).withCost fun _ _ => 60))
    (hprefP : Meets w p prefixP ((splitMainPrefixSpec w P.σ P.Q (splitHOf P.σ P.Q)
        (splitROf P.σ P.Q) (splitLeanBudMax P) (splitMainPrefixSpace P)).withCost
      fun (H, J, _) _ => splitMainPrefixCost P H.encode J.size))
    (hbackP : Meets w p backP ((splitMainBackSpec w P.σ P.Q (splitHOf P.σ P.Q)
        (splitROf P.σ P.Q) (splitBetaOf P.σ P.Q) (splitLinFactorOf P.σ P.Q)
        (splitLeanBudMax P) (splitMainBackSpace P)).withCost
      fun s _ => splitMainBackCost P s.H.encode s.J.size)) :
    Meets w p f (splitSpec w (splitROf P.σ P.Q) (splitBetaOf P.σ P.Q)
      (splitLinFactorOf P.σ P.Q) (splitMainBudget P)) :=
  splitMain_meets_aux hσ10 hQge
    (fun target N h r hfit =>
      sm_param_fits (hσ10 target) (hQge target)
        (by unfold splitMainBudget; wr_omega) hfit)
    (fun target N => by
      constructor
      · unfold splitMainBudget splitPrefSpaceMax splitMainPrefixSpace splitMainBackSpace
          splitMainDispSpace splitLeanBudMax; dsimp only; wr_omega
      · unfold splitMainBackSpace; dsimp only; wr_omega)
    (fun target N => by
      unfold splitMainBudget splitPrefCostMax splitMainPrefixCost splitMainBackCost
        splitMainDispCost splitLeanBudMax; dsimp only; wr_omega)
    hp hzero hprefP hbackP

end MinorDecomp
