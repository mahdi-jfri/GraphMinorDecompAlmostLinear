module

public import MinorDecomp.Drivers.SplitBranches
public import MinorDecomp.Drivers.DecomposeContracts
public import MinorDecomp.Lean.Contract
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Prefix and branch-dispatch helpers for Lemma 5.1 (`SplitPrefix`)

Provides the front-half and branch-dispatch sub-procedures of `splitMain`:
1. `splitMainDispatch`: branches on `R < bLen` between `splitLargeBranch` and `splitSmallBranch`,
   producing a uniform postcondition over `Option AlmostEmbedding`.
2. `splitWriteMeta5`: stores 5 summary words `(σ, Q, R, dPtr, dLen)` into a 5-word metadata block.
3. `splitMainHR`: evaluates `(σ, Q)` via `Surface`'s bound evaluator and computes `(hVal, R)` via
   `splitComputeHR`.
4. `splitMainPrefix`: runs `splitMainHR`, `Lean`, and `splitWriteMeta5`, returning `leanEnd`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std Wram
open scoped BigOperators

/-! ## 1. `splitMainDispatch`: uniform small/large centroid bag dispatcher -/

/-- Dispatches between `splitLargeBranch` (`R < bLen`) and `splitSmallBranch` (`bLen ≤ R`). -/
wram_def splitMainDispatch (smallBranchP largeBranchP : ℕ)
    (aPtr, hLen, jPtr, jLen, xPtr, xLen, wtPtr, bPtr, bLen, sVal, qVal, rVal, resPtr, h) {
  if rVal < bLen {
    v := largeBranchP(aPtr, hLen, jPtr, jLen, xPtr, xLen, wtPtr, bPtr, bLen, sVal, qVal, rVal, resPtr, h)
    return v
  } else {
    v := smallBranchP(jPtr, xPtr, xLen, bPtr, bLen, rVal, resPtr, h)
    return v
  }
}

/-- Specification of `splitMainDispatch` over opaque parameter and budget functions. -/
def splitMainDispatchSpec (w : ℕ) (σ Q h0F R0F β0F L0F : List ℕ → ℕ)
    (dispBudF : List ℕ → ℕ → ℕ) : Spec SplitLargeBranchInput where
  pre := fun s args =>
    ⨆ (aPtr : ℕ) (jPtr : ℕ) (xPtr : ℕ) (wtPtr : ℕ) (bPtr : ℕ) (resPtr : ℕ) (h : ℕ),
      let σ0 := σ s.H.encode
      let q0 := Q s.H.encode
      let dispBud := dispBudF s.H.encode s.J.size
      ⌜args = [aPtr, s.H.encode.length, jPtr, s.J.encode.length, xPtr, s.X.length,
          wtPtr, bPtr, s.B.length, σ0, q0, s.R0, resPtr, h] ∧
        s.R0 = R0F s.H.encode ∧
        s.H.IsSimple ∧ ¬ s.H.EmbedsIn 2 True ∧ s.J.IsSimple ∧ ¬ s.H.HasMinor s.J ∧
        10 ≤ σ0 ∧ 3 * σ0 + 5 ≤ q0 ∧ 1 ≤ s.J.n ∧
        s.X.toFinset ⊆ Finset.range s.J.n ∧ s.X.length ≤ 6 * s.R0 ∧
        s.weights.length = s.J.n ∧ s.weights.sum < 2 ^ w ∧
        s.D_lean.IsLean s.J (h0F s.H.encode) ∧
        s.D_lean.IsWeightOwner s.J s.owner ∧
        s.D_lean.IsCentroid s.J s.owner (fun u => s.weights.getD u 0) s.t₀ ∧
        s.B.Nodup ∧ s.B.toFinset = s.D_lean.bag s.t₀ ∧
        aPtr + s.H.encode.length < 2 ^ w ∧
        jPtr + s.J.encode.length < 2 ^ w ∧
        xPtr + s.X.length < 2 ^ w ∧
        wtPtr + s.J.n < 2 ^ w ∧
        bPtr + s.B.length < 2 ^ w ∧
        resPtr + 2 < 2 ^ w ∧
        11 < 2 ^ w ∧ 7 * s.R0 < 2 ^ w ∧
        6 * σ0 + 6 + 6 * s.R0 < 2 ^ w ∧
        h + dispBud + s.r < 2 ^ w⌝ *
      Assn.list aPtr s.H.encode *
      Assn.list jPtr s.J.encode *
      Assn.list xPtr s.X *
      Assn.list wtPtr s.weights *
      Assn.list bPtr s.B *
      Assn.block resPtr 2 *
      Assn.free h (dispBud + s.r)
  post := fun s args v =>
    ⨆ (aPtr : ℕ) (jPtr : ℕ) (xPtr : ℕ) (wtPtr : ℕ) (bPtr : ℕ) (resPtr : ℕ) (h : ℕ)
      (outPtr : ℕ) (K : List ℕ) (edges : List (ℕ × ℕ)) (E : Option AlmostEmbedding),
      let σ0 := σ s.H.encode
      let q0 := Q s.H.encode
      let dispBud := dispBudF s.H.encode s.J.size
      let out := splitWords K edges E
      ⌜args = [aPtr, s.H.encode.length, jPtr, s.J.encode.length, xPtr, s.X.length,
          wtPtr, bPtr, s.B.length, σ0, q0, s.R0, resPtr, h] ∧
        h ≤ outPtr ∧ outPtr + out.length ≤ v ∧ v ≤ h + dispBud ∧
        SplitResult s.H s.J s.X s.weights (R0F s.H.encode) (β0F s.H.encode) K edges E ∧
        (∀ A ∈ E, A.encode.length ≤
          L0F s.H.encode * ((K.toFinset ∪ s.X.toFinset).card + edges.length + 1))⌝ *
      Assn.list aPtr s.H.encode *
      Assn.list jPtr s.J.encode *
      Assn.list xPtr s.X *
      Assn.list wtPtr s.weights *
      Assn.list bPtr s.B *
      (resPtr ↦ outPtr) * (resPtr + 1 ↦ out.length) *
      Assn.block h (outPtr - h) *
      Assn.list outPtr out *
      Assn.block (outPtr + out.length) (v - (outPtr + out.length)) *
      Assn.free v s.r

/-- Space budget of `splitMainDispatch`. -/
def splitMainDispSpace (P : SplitBudgetParams) (target : List ℕ) (N : ℕ) : ℕ :=
  splitSmallSpaceMax P target N + splitLargeSpaceMax P target N

/-- Time budget of `splitMainDispatch`. -/
def splitMainDispCost (P : SplitBudgetParams) (target : List ℕ) (N : ℕ) : ℕ :=
  splitSmallCostMax P target N + splitLargeCostMax P target N + 40

/-- Verification of `splitMainDispatch` over opaque dispatch budgets. -/
theorem splitMainDispatch_meets_aux {w : ℕ} {p : Program}
    {f smallBranchP largeBranchP : ℕ} {P : SplitBudgetParams}
    {dispBudF dispCostF : List ℕ → ℕ → ℕ}
    (hsp : ∀ t N, splitSmallSpaceMax P t N + splitLargeSpaceMax P t N ≤ dispBudF t N)
    (hcost : ∀ t N, splitSmallCostMax P t N + splitLargeCostMax P t N + 40 ≤ dispCostF t N)
    (hp : p.procs[f]? = some (splitMainDispatch smallBranchP largeBranchP))
    (hsmallP : Meets w p smallBranchP ((splitSmallBranchSpec w P).withCost fun s _ =>
      splitSmallCostMax P s.H.encode s.J.size))
    (hlargeP : Meets w p largeBranchP ((splitLargeBranchSpec w P).withCost fun s _ =>
      splitLargeCostMax P s.H.encode s.J.size)) :
    Meets w p f ((splitMainDispatchSpec w P.σ P.Q (splitHOf P.σ P.Q) (splitROf P.σ P.Q)
        (splitBetaOf P.σ P.Q) (splitLinFactorOf P.σ P.Q) dispBudF).withCost
      fun s _ => dispCostF s.H.encode s.J.size) := by
  sep_enter s with hR0 hH hHnp hJ hHnm hσ10 hQge hn1 hXsub hXlen hwtL hwtSum
    hlean hown hcent hBnd hBeq haFit hjFit hxFit hwtFit hbFit hresFit hw11 h7Rfit hdegMaxFit hbudFit
  rcases s with ⟨H, J, X, weights, R0, D_lean, owner, t₀, B, r⟩
  dsimp only at *
  wr_set σ0 := P.σ H.encode
  wr_set q0 := P.Q H.encode
  have hsp_ok := hsp H.encode J.size
  have hcost_ok := hcost H.encode J.size
  clear hsp hcost
  sep_step -- if rVal < bLen
  · -- Large-bag branch (`R0 < B.length`)
    clear hsmallP
    have hl_le : splitLargeSpaceMax P H.encode J.size ≤ dispBudF H.encode J.size := by
      clear * - hsp_ok; wr_omega
    have hc_ok : splitLargeCostMax P H.encode J.size + 40 ≤ dispCostF H.encode J.size := by
      clear * - hcost_ok; wr_omega
    clear hsp_ok hcost_ok
    wr_set remL := dispBudF H.encode J.size - splitLargeSpaceMax P H.encode J.size
    sep_apply (show Assn.free h (dispBudF H.encode J.size + r) =
        Assn.free h (splitLargeSpaceMax P H.encode J.size + (r + remL)) by
      congr 1; clear * - hl_le; wr_omega)
    have hlFit : h + splitLargeSpaceMax P H.encode J.size + (r + remL) < 2 ^ w := by
      clear * - hbudFit hl_le; wr_omega
    sep_step from (⟨H, J, X, weights, R0, D_lean, owner, t₀, B, r + remL⟩ : SplitLargeBranchInput)
      with houtP_ge hSR_l hLin_l houtEnd_le
    subst hv
    sep_apply s2_free_split (outPtr + (splitWords K edges (some E')).length) r remL
    sep_apply sh_free_le_gc (outPtr + (splitWords K edges (some E')).length + r) remL
    have hhi_d : outPtr + (splitWords K edges (some E')).length ≤ h + dispBudF H.encode J.size := by
      clear * - houtEnd_le hl_le; wr_omega
    sep_apply (show Assn.free (outPtr + (splitWords K edges (some E')).length) r =
        Assn.block (outPtr + (splitWords K edges (some E')).length)
          (outPtr + (splitWords K edges (some E')).length -
            (outPtr + (splitWords K edges (some E')).length)) *
        Assn.free (outPtr + (splitWords K edges (some E')).length) r by
      rw [Nat.sub_self, Assn.block_zero, one_mul])
    have hlin_opt : ∀ A' ∈ (some E' : Option AlmostEmbedding), A'.encode.length ≤
        splitLinFactorOf P.σ P.Q H.encode * ((K.toFinset ∪ X.toFinset).card + edges.length + 1) := by
      intro A' hm; simp at hm; subst hm; exact hLin_l
    clear hR0 hH hHnp hJ hHnm hσ10 hQge hn1 hXsub hXlen hwtL hwtSum hlean hown hcent hBnd hBeq
      haFit hjFit hxFit hwtFit hbFit hresFit hw11 h7Rfit hdegMaxFit hbudFit hl_le hcond hlFit
      hLin_l houtEnd_le hlargeP
    sep_step
  · -- Small-bag branch (`B.length ≤ R0`)
    clear hlargeP
    have hs_le : splitSmallSpaceMax P H.encode J.size ≤ dispBudF H.encode J.size := by
      clear * - hsp_ok; wr_omega
    have hc_ok : splitSmallCostMax P H.encode J.size + 40 ≤ dispCostF H.encode J.size := by
      clear * - hcost_ok; wr_omega
    clear hsp_ok hcost_ok
    wr_set remS := dispBudF H.encode J.size - splitSmallSpaceMax P H.encode J.size
    have hR0_eq : R0 = splitR σ0 q0 := hR0
    subst hR0_eq
    sep_apply (show Assn.free h (dispBudF H.encode J.size + r) =
        Assn.free h (splitSmallSpaceMax P H.encode J.size + (r + remS)) by
      congr 1; clear * - hs_le; wr_omega)
    have hsFit : h + splitSmallSpaceMax P H.encode J.size + (r + remS) < 2 ^ w := by
      clear * - hbudFit hs_le; wr_omega
    have hJval : J.IsValid := hJ.1
    have hTD : D_lean.IsTreeDecomposition J := hlean.1
    have hBle : B.length ≤ splitR σ0 q0 := by clear * - hcond; wr_omega
    sep_step from (⟨H, J, X, weights, σ0, q0, D_lean, owner, t₀, B, r + remS⟩ : SplitSmallBagInput)
      with hmid_s hhi_s hSR_s
    sep_apply s2_free_split v r remS
    sep_apply sh_free_le_gc (v + r) remS
    have hhi_d : v ≤ h + dispBudF H.encode J.size := by
      clear * - hhi_s hs_le; wr_omega
    sep_apply (show Assn.list h (splitWords B edges none) =
        Assn.block h (h - h) * Assn.list h (splitWords B edges none) by
      rw [Nat.sub_self, Assn.block_zero, one_mul])
    have hlin_none : ∀ A' ∈ (none : Option AlmostEmbedding), A'.encode.length ≤
        splitLinFactorOf P.σ P.Q H.encode * ((B.toFinset ∪ X.toFinset).card + edges.length + 1) := by
      intro _ hm; cases hm
    clear hR0 hH hHnp hJ hJval hHnm hσ10 hQge hn1 hXsub hXlen hwtL hwtSum hlean hTD hown hcent
      hBnd hBeq haFit hjFit hxFit hwtFit hbFit hresFit hw11 h7Rfit hdegMaxFit hbudFit hs_le
      hcond hsFit hBle hhi_s hsmallP
    sep_step

/-- Verification of `splitMainDispatch` instantiated at `P : SplitBudgetParams`. -/
theorem splitMainDispatch_meets {w : ℕ} {p : Program}
    {f smallBranchP largeBranchP : ℕ} {P : SplitBudgetParams}
    (hp : p.procs[f]? = some (splitMainDispatch smallBranchP largeBranchP))
    (hsmallP : Meets w p smallBranchP ((splitSmallBranchSpec w P).withCost fun s _ =>
      splitSmallCostMax P s.H.encode s.J.size))
    (hlargeP : Meets w p largeBranchP ((splitLargeBranchSpec w P).withCost fun s _ =>
      splitLargeCostMax P s.H.encode s.J.size)) :
    Meets w p f ((splitMainDispatchSpec w P.σ P.Q (splitHOf P.σ P.Q) (splitROf P.σ P.Q)
        (splitBetaOf P.σ P.Q) (splitLinFactorOf P.σ P.Q) (splitMainDispSpace P)).withCost
      fun s _ => splitMainDispCost P s.H.encode s.J.size) :=
  splitMainDispatch_meets_aux (fun _ _ => le_rfl) (fun _ _ => le_rfl) hp hsmallP hlargeP

/-! ## 2. `splitWriteMeta5`, `splitMainHR`, and `splitMainPrefix` -/

/-- Stores 5 summary words into `[metaPtr .. metaPtr + 4]`. -/
wram_def splitWriteMeta5 (metaPtr, v0, v1, v2, v3, v4) {
  mem[metaPtr] := v0
  mem[metaPtr + 1] := v1
  mem[metaPtr + 2] := v2
  mem[metaPtr + 3] := v3
  mem[metaPtr + 4] := v4
  return 0
}

/-- Specification of `splitWriteMeta5`. -/
def splitWriteMeta5Spec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (v0, v1, v2, v3, v4) args =>
    ⨆ metaPtr : ℕ,
      ⌜args = [metaPtr, v0, v1, v2, v3, v4] ∧ metaPtr + 5 < 2 ^ w⌝ *
      Assn.block metaPtr 5
  post := fun (v0, v1, v2, v3, v4) args _ =>
    ⨆ metaPtr : ℕ,
      ⌜args = [metaPtr, v0, v1, v2, v3, v4]⌝ *
      (metaPtr ↦ v0) * (metaPtr + 1 ↦ v1) * (metaPtr + 2 ↦ v2) *
      (metaPtr + 3 ↦ v3) * (metaPtr + 4 ↦ v4)

private lemma sm_block_five (p : ℕ) :
    Assn.block p 5 ≤ ⨆ (v0 : ℕ) (v1 : ℕ) (v2 : ℕ) (v3 : ℕ) (v4 : ℕ),
      (p ↦ v0) * (p + 1 ↦ v1) * (p + 2 ↦ v2) * (p + 3 ↦ v3) * (p + 4 ↦ v4) :=
  Assn.block_le_iff.mpr fun l hl => by
    rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | _⟩⟩⟩⟩⟩ <;> try (simp at hl)
    refine Assn.le_iSup_of v0 (Assn.le_iSup_of v1 (Assn.le_iSup_of v2
      (Assn.le_iSup_of v3 (Assn.le_iSup_of v4 ?_))))
    simp only [Assn.list_cons, Assn.list_nil, Nat.add_assoc, mul_assoc, mul_one]
    exact le_rfl

/-- Verification of `splitWriteMeta5`. -/
theorem splitWriteMeta5_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some splitWriteMeta5) :
    Meets w p f ((splitWriteMeta5Spec w).withCost fun _ _ => 40) := by
  sep_enter ⟨v0, v1, v2, v3, v4⟩ with hfit
  sep_apply sm_block_five metaPtr
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step

/-- Evaluates `(σ, Q)` via `Surface`'s bound procedure and computes `(hVal, R)` via
`splitComputeHR`, writing `(σ, Q, hVal, R)` at `[workPtr .. workPtr + 1]` and `[sbEnd .. sbEnd + 1]`. -/
wram_def splitMainHR (surfBoundP computeHRP : ℕ) (aPtr, hLen, jSize, workPtr) {
  sbEnd := surfBoundP(aPtr, hLen, jSize, workPtr)
  sVal := mem[workPtr]
  qVal := mem[workPtr + 1]
  tmp := computeHRP(sVal, qVal, sbEnd)
  return sbEnd
}

/-- Specification of `splitMainHR` over opaque `h0F, R0F`. -/
def splitMainHRSpec (w : ℕ) (σ Q h0F R0F : List ℕ → ℕ) (T_sb : List ℕ → ℕ → ℕ) :
    Spec (Graph × ℕ × ℕ) where
  pre := fun (H, N, r) args =>
    ⨆ (aPtr : ℕ) (workPtr : ℕ),
      let σ0 := σ H.encode
      let q0 := Q H.encode
      let sbBud := T_sb H.encode N
      ⌜args = [aPtr, H.encode.length, N, workPtr] ∧
        H.IsSimple ∧ 10 ≤ σ0 ∧ 3 * σ0 + 5 ≤ q0 ∧
        aPtr + H.encode.length < 2 ^ w ∧
        σ0 < 2 ^ w ∧ q0 < 2 ^ w ∧ R0F H.encode < 2 ^ w ∧
        workPtr + (sbBud + 2) + r < 2 ^ w⌝ *
      Assn.list aPtr H.encode *
      Assn.free workPtr ((sbBud + 2) + r)
  post := fun (H, N, r) args sbEnd =>
    ⨆ (aPtr : ℕ) (workPtr : ℕ),
      let σ0 := σ H.encode
      let q0 := Q H.encode
      let sbBud := T_sb H.encode N
      ⌜args = [aPtr, H.encode.length, N, workPtr] ∧
        workPtr + 2 ≤ sbEnd ∧ sbEnd ≤ workPtr + sbBud⌝ *
      Assn.list aPtr H.encode *
      (workPtr ↦ σ0) * (workPtr + 1 ↦ q0) *
      Assn.block (workPtr + 2) (sbEnd - (workPtr + 2)) *
      (sbEnd ↦ h0F H.encode) * (sbEnd + 1 ↦ R0F H.encode) *
      Assn.free (sbEnd + 2) r

/-- Verification of `splitMainHR`. -/
theorem splitMainHR_meets {w : ℕ} {p : Program} {f surfBoundP computeHRP : ℕ}
    {σ Q : List ℕ → ℕ} {T_sb : List ℕ → ℕ → ℕ}
    (hp : p.procs[f]? = some (splitMainHR surfBoundP computeHRP))
    (hsb : Meets w p surfBoundP (surfaceBoundSpec w σ Q T_sb))
    (hhr : Meets w p computeHRP ((splitComputeHRSpec w).withCost fun (_s, q) _ =>
      1000 * (splitA q * splitA q) + 220)) :
    Meets w p f ((splitMainHRSpec w σ Q (splitHOf σ Q) (splitROf σ Q) T_sb).withCost
      fun (H, N, _) _ =>
        T_sb H.encode N + (1000 * (splitA (Q H.encode) * splitA (Q H.encode)) + 220) + 40) := by
  sep_enter ⟨H, N, r⟩ with hH hσ10 hQge haFit hσ_lt hq_lt hR_lt hfit
  wr_set σ0 := σ H.encode
  wr_set q0 := Q H.encode
  wr_set sbBud := T_sb H.encode N
  have hR_lt' : splitR σ0 q0 < 2 ^ w := hR_lt
  have hsb_fit : workPtr + sbBud + (2 + r) < 2 ^ w := by clear * - hfit; wr_omega
  sep_apply (show Assn.free workPtr ((sbBud + 2) + r) = Assn.free workPtr (sbBud + (2 + r)) by
    congr 1; wr_omega)
  sep_step from (H, N, 2 + r) with hsb_lo hsb_hi
  sep_step -- sVal := mem[workPtr]
  sep_step -- qVal := mem[workPtr + 1]
  have hhr_fit : sbEnd + 2 < 2 ^ w := by clear * - hsb_hi hfit; wr_omega
  sep_apply s2_free_split sbEnd 2 r
  sep_apply s2_free_le_block sbEnd 2
  sep_step from (σ0, q0)
  have hh_eq : splitH σ0 q0 = splitHOf σ Q H.encode := rfl
  have hr_eq : splitR σ0 q0 = splitROf σ Q H.encode := rfl
  sep_apply (show (sbEnd ↦ splitH σ0 q0) * (sbEnd + 1 ↦ splitR σ0 q0) =
      (sbEnd ↦ splitHOf σ Q H.encode) * (sbEnd + 1 ↦ splitROf σ Q H.encode) by
    rw [hh_eq, hr_eq])
  clear hH hσ10 hQge haFit hσ_lt hq_lt hR_lt hR_lt' hfit hsb_fit hhr_fit hh_eq hr_eq
  sep_step

/-- Prefix helper: runs `splitMainHR`, then `Lean`, then `splitWriteMeta5`, returning `leanEnd`. -/
wram_def splitMainPrefix (hrP leanP writeMetaP : ℕ)
    (aPtr, hLen, jPtr, jLen, jSize, metaPtr, workPtr) {
  sbEnd := hrP(aPtr, hLen, jSize, workPtr)
  sVal := mem[workPtr]
  qVal := mem[workPtr + 1]
  hVal := mem[sbEnd]
  rVal := mem[sbEnd + 1]
  leanHp := sbEnd + 2
  leanEnd := leanP(hVal, jPtr, jLen, leanHp)
  dPtr := mem[leanHp]
  dLen := mem[leanHp + 1]
  tmp := writeMetaP(metaPtr, sVal, qVal, rVal, dPtr, dLen)
  return leanEnd
}

/-- Lean budget upper bound `C_lean h0 * (N + 1) + C'_lean * (N + 1)`. -/
def splitLeanBudMax (P : SplitBudgetParams) (target : List ℕ) (N : ℕ) : ℕ :=
  let h0 := splitH (P.σ target) (P.Q target)
  P.C_lean h0 * (N + 1) + P.C'_lean * (N + 1)

/-- Space budget of `splitMainPrefix` (excluding the 5-word `metaPtr` block). -/
def splitMainPrefixSpace (P : SplitBudgetParams) (target : List ℕ) (N : ℕ) : ℕ :=
  P.T_sb target N + 2 + splitLeanBudMax P target N

/-- Time budget of `splitMainPrefix`. -/
def splitMainPrefixCost (P : SplitBudgetParams) (target : List ℕ) (N : ℕ) : ℕ :=
  let q := P.Q target
  P.T_sb target N + (1000 * (splitA q * splitA q) + 220) + splitLeanBudMax P target N + 160

/-- Specification of `splitMainPrefix` over opaque parameter and budget functions. -/
def splitMainPrefixSpec (w : ℕ) (σ Q h0F R0F : List ℕ → ℕ)
    (leanBudF prefSpF : List ℕ → ℕ → ℕ) : Spec (Graph × Graph × ℕ) where
  pre := fun (H, J, r) args =>
    ⨆ (aPtr : ℕ) (jPtr : ℕ) (metaPtr : ℕ) (workPtr : ℕ),
      let σ0 := σ H.encode
      let q0 := Q H.encode
      let prefSp := prefSpF H.encode J.size
      ⌜args = [aPtr, H.encode.length, jPtr, J.encode.length, J.size, metaPtr, workPtr] ∧
        H.IsSimple ∧ J.IsValid ∧ 10 ≤ σ0 ∧ 3 * σ0 + 5 ≤ q0 ∧
        aPtr + H.encode.length < 2 ^ w ∧ jPtr + J.encode.length < 2 ^ w ∧
        metaPtr + 5 < 2 ^ w ∧ σ0 < 2 ^ w ∧ q0 < 2 ^ w ∧ R0F H.encode < 2 ^ w ∧
        workPtr + prefSp + r < 2 ^ w⌝ *
      Assn.list aPtr H.encode *
      Assn.list jPtr J.encode *
      Assn.block metaPtr 5 *
      Assn.free workPtr (prefSp + r)
  post := fun (H, J, r) args leanEnd =>
    ⨆ (aPtr : ℕ) (jPtr : ℕ) (metaPtr : ℕ) (workPtr : ℕ) (dPtr : ℕ) (D : TreeDecomp),
      let σ0 := σ H.encode
      let q0 := Q H.encode
      ⌜args = [aPtr, H.encode.length, jPtr, J.encode.length, J.size, metaPtr, workPtr] ∧
        workPtr ≤ dPtr ∧ dPtr + D.encode.length ≤ leanEnd ∧
        leanEnd ≤ workPtr + prefSpF H.encode J.size ∧
        D.encode.length ≤ leanBudF H.encode J.size ∧
        D.IsLean J (h0F H.encode)⌝ *
      Assn.list aPtr H.encode *
      Assn.list jPtr J.encode *
      (metaPtr ↦ σ0) * (metaPtr + 1 ↦ q0) * (metaPtr + 2 ↦ R0F H.encode) *
      (metaPtr + 3 ↦ dPtr) * (metaPtr + 4 ↦ D.encode.length) *
      Assn.block workPtr (dPtr - workPtr) *
      Assn.list dPtr D.encode *
      Assn.block (dPtr + D.encode.length) (leanEnd - (dPtr + D.encode.length)) *
      Assn.free leanEnd r

private lemma sm_prefix_merge_left {workPtr sbEnd dPtr sVal qVal hVal rVal dLen : ℕ}
    (h1 : workPtr + 2 ≤ sbEnd) (h2 : sbEnd + 2 + 2 ≤ dPtr) :
    (workPtr ↦ sVal) * (workPtr + 1 ↦ qVal) * Assn.block (workPtr + 2) (sbEnd - (workPtr + 2)) *
    (sbEnd ↦ hVal) * (sbEnd + 1 ↦ rVal) *
    (sbEnd + 2 ↦ dPtr) * (sbEnd + 2 + 1 ↦ dLen) *
    Assn.block (sbEnd + 2 + 2) (dPtr - (sbEnd + 2 + 2)) ≤
    Assn.block workPtr (dPtr - workPtr) := by
  refine le_trans (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (sh_pt_le_block _ _) (sh_pt_le_block _ _)) le_rfl)
      (sh_pt_le_block _ _)) (sh_pt_le_block _ _)) (sh_pt_le_block _ _))
    (sh_pt_le_block _ _)) le_rfl) (le_of_eq ?_)
  repeat' rw [sh_block_add_eq (by wr_omega)]
  congr 1; wr_omega

/-- Verification of `splitMainPrefix` over opaque parameter and budget functions. -/
theorem splitMainPrefix_meets_aux {w : ℕ} {p : Program} {f hrP leanP writeMetaP C'_lean : ℕ}
    {σ Q h0F R0F : List ℕ → ℕ} {C_lean : ℕ → ℕ}
    {T_sb hrCostF leanBudF prefSpF prefCostF : List ℕ → ℕ → ℕ}
    (hh0_pos : ∀ target, 1 ≤ h0F target)
    (hlean_le : ∀ target (J : Graph), leanBudget (C_lean (h0F target)) C'_lean J ≤
      leanBudF target J.size)
    (hsp_le : ∀ target N, T_sb target N + 2 + leanBudF target N ≤ prefSpF target N)
    (hcost_le : ∀ target N, hrCostF target N + leanBudF target N + 120 ≤ prefCostF target N)
    (hp : p.procs[f]? = some (splitMainPrefix hrP leanP writeMetaP))
    (hhr : Meets w p hrP ((splitMainHRSpec w σ Q h0F R0F T_sb).withCost fun (H, N, _) _ =>
      hrCostF H.encode N))
    (hleanP : Meets w p leanP (leanSpec w C_lean C'_lean))
    (hwm : Meets w p writeMetaP ((splitWriteMeta5Spec w).withCost fun _ _ => 40)) :
    Meets w p f ((splitMainPrefixSpec w σ Q h0F R0F leanBudF prefSpF).withCost fun (H, J, _) _ =>
      prefCostF H.encode J.size) := by
  sep_enter ⟨H, J, r⟩ with hH hJ hσ10 hQge haFit hjFit hmetaFit hσ_lt hq_lt hR_lt hprefFit
  have hh0_ge1 : 1 ≤ h0F H.encode := hh0_pos H.encode
  have hlb_le : leanBudget (C_lean (h0F H.encode)) C'_lean J ≤ leanBudF H.encode J.size :=
    hlean_le H.encode J
  have hsp_ok : T_sb H.encode J.size + 2 + leanBudF H.encode J.size ≤ prefSpF H.encode J.size :=
    hsp_le H.encode J.size
  have hcost_ok : hrCostF H.encode J.size + leanBudget (C_lean (h0F H.encode)) C'_lean J + 120 ≤
      prefCostF H.encode J.size := by
    have := hcost_le H.encode J.size; clear * - this hlb_le; wr_omega
  clear hh0_pos hlean_le hsp_le hcost_le
  wr_set extraSp := prefSpF H.encode J.size - (T_sb H.encode J.size + 2 + leanBudF H.encode J.size)
  have hhr_fit : workPtr + (T_sb H.encode J.size + 2) +
      (leanBudF H.encode J.size + (r + extraSp)) < 2 ^ w := by
    clear * - hprefFit hsp_ok; wr_omega
  sep_apply (show Assn.free workPtr (prefSpF H.encode J.size + r) =
      Assn.free workPtr ((T_sb H.encode J.size + 2) + (leanBudF H.encode J.size + (r + extraSp))) by
    congr 1; clear * - hsp_ok; wr_omega)
  sep_step from (H, J.size, leanBudF H.encode J.size + (r + extraSp)) with hsb_lo hsb_hi
  clear hhr
  sep_step; subst hsVal
  sep_step; subst hqVal
  sep_step; subst hhVal
  sep_step; subst hrVal
  sep_step -- leanHp := sbEnd + 2
  have hlean_fit : sbEnd + 2 + leanBudget (C_lean (h0F H.encode)) C'_lean J +
      (r + (extraSp + (leanBudF H.encode J.size - leanBudget (C_lean (h0F H.encode)) C'_lean J))) <
      2 ^ w := by
    clear * - hsb_hi hlb_le hsp_ok hprefFit; wr_omega
  sep_apply (show Assn.free (sbEnd + 2) (leanBudF H.encode J.size + (r + extraSp)) =
      Assn.free (sbEnd + 2) (leanBudget (C_lean (h0F H.encode)) C'_lean J +
        (r + (extraSp + (leanBudF H.encode J.size - leanBudget (C_lean (h0F H.encode)) C'_lean J)))) by
    congr 1; clear * - hlb_le; wr_omega)
  sep_step from (h0F H.encode, J,
      r + (extraSp + (leanBudF H.encode J.size - leanBudget (C_lean (h0F H.encode)) C'_lean J)))
    with hd_lo hd_mid hlean_hi hD_lean
  clear hleanP
  sep_step -- dPtr
  sep_step; subst hdLen
  sep_step from (σ H.encode, Q H.encode, R0F H.encode, outPtr, D.encode.length)
  clear hwm
  sep_apply sm_prefix_merge_left hsb_lo hd_lo
  sep_apply s2_free_split leanEnd r
    (extraSp + (leanBudF H.encode J.size - leanBudget (C_lean (h0F H.encode)) C'_lean J))
  sep_apply sh_free_le_gc (leanEnd + r)
    (extraSp + (leanBudF H.encode J.size - leanBudget (C_lean (h0F H.encode)) C'_lean J))
  have hd_ge_w : workPtr ≤ outPtr := by clear * - hsb_lo hd_lo; wr_omega
  have hlean_le_pref : leanEnd ≤ workPtr + prefSpF H.encode J.size := by
    clear * - hsb_hi hlean_hi hlb_le hsp_ok; wr_omega
  have hdLen_le : D.encode.length ≤ leanBudF H.encode J.size := by
    clear * - hd_lo hd_mid hlean_hi hlb_le; wr_omega
  clear hH hJ hσ10 hQge haFit hjFit hmetaFit hσ_lt hq_lt hR_lt hprefFit hh0_ge1 hlb_le hsp_ok
    hhr_fit hsb_lo hsb_hi hlean_fit hd_lo hlean_hi
  sep_step

/-- Verification of `splitMainPrefix` instantiated at `P : SplitBudgetParams`. -/
theorem splitMainPrefix_meets {w : ℕ} {p : Program}
    {f hrP leanP writeMetaP : ℕ} {P : SplitBudgetParams}
    (hp : p.procs[f]? = some (splitMainPrefix hrP leanP writeMetaP))
    (hhr : Meets w p hrP ((splitMainHRSpec w P.σ P.Q (splitHOf P.σ P.Q) (splitROf P.σ P.Q)
        P.T_sb).withCost fun (H, N, _) _ =>
      P.T_sb H.encode N + (1000 * (splitA (P.Q H.encode) * splitA (P.Q H.encode)) + 220) + 40))
    (hleanP : Meets w p leanP (leanSpec w P.C_lean P.C'_lean))
    (hwm : Meets w p writeMetaP ((splitWriteMeta5Spec w).withCost fun _ _ => 40)) :
    Meets w p f ((splitMainPrefixSpec w P.σ P.Q (splitHOf P.σ P.Q) (splitROf P.σ P.Q)
        (splitLeanBudMax P) (splitMainPrefixSpace P)).withCost fun (H, J, _) _ =>
      splitMainPrefixCost P H.encode J.size) :=
  splitMainPrefix_meets_aux
    (hrCostF := fun target N =>
      P.T_sb target N + (1000 * (splitA (P.Q target) * splitA (P.Q target)) + 220) + 40)
    (fun target => by unfold splitHOf splitH splitRho; wr_omega)
    (fun target J => by
      unfold leanBudget splitLeanBudMax splitHOf
      have h1 : P.C_lean (splitH (P.σ target) (P.Q target)) * (J.n + 1) ≤
          P.C_lean (splitH (P.σ target) (P.Q target)) * (J.size + 1) :=
        Nat.mul_le_mul_left _ (by simp [Graph.size])
      have h2 : P.C'_lean * (J.m + 1) ≤ P.C'_lean * (J.size + 1) :=
        Nat.mul_le_mul_left _ (by simp [Graph.size])
      dsimp only; wr_omega)
    (fun _ _ => le_rfl)
    (fun target N => by unfold splitMainPrefixCost; dsimp only; wr_omega)
    hp hhr hleanP hwm

end MinorDecomp
