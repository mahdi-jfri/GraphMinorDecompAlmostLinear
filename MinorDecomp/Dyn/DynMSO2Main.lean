module

public import MinorDecomp.Dyn.DynMSO2InitBridge
public import MinorDecomp.Dyn.DynMSO2Link
public import MinorDecomp.Dyn.DynMSO2OpsBridge
public import MinorDecomp.Dyn.WramPartrec
public import MinorDecomp.Lean.Contract
import MinorDecomp.Wram.FastArithHook

/-!
# Assembly of `DynMSO2Contract` from the operations module (`dynMSO2Contract_of_ops`)

This file assembles `DynMSO2Contract` (`Dyn/Contract.lean`) from:
* `lc : LeanContract` (`Lean/Contract.lean`, supplying Korhonen's `[Lean]` module and computable
  linear coefficients `C, C'`);
* `P : DynOpsFacts opsMod`, bundling the structural facts and uniform `Meets` specifications that
  `dynOpsMod` provides for `"dynInit"`, `"dynAddEdge"`, `"dynDelEdge"`,
  `"dynFlipColor"`, and `"dynQuery"`.

## Structure

1. `dynEvalSpec`: the word-RAM specification produced by `wram_of_computable` (`WramPartrec.lean`)
   for evaluating `Mfun k := dynLinearFactor C C' k` at runtime.
2. `DynAddEdgeContractForm opsMod`: the contract form of `dynAddEdge`, which the `dynAddEdge` bridge
   proves from its op spec, supplying the potential multiplier `Cpot M k φ` (bounded by
   `dynMSO2Mid ^ 32`), a module constant `K_add`, a computable extra `k`-factor `g_add M k`, and
   `Meets` for `dynAddEdgeSpec` over `dynRep`.
3. `DynOpsFacts opsMod`: the single structure collecting everything `dynOpsMod` provides:
   - the five entry names (`"dynInit"`, `"dynAddEdge"`, `"dynDelEdge"`, `"dynFlipColor"`,
     `"dynQuery"`), `names.Nodup`, `DynMSO2NameFree`, and `NoRand`;
   - uniform op-form `Meets` for `"dynInit"` (`dynInitOpsSpec` + `dynInitCost`), `"dynDelEdge"`
     (`dynDelEdgeOpSpec` + `dynDelEdgeCost`), `"dynFlipColor"` (`dynFlipColorOpSpec` +
     `dynFlipColorCost`), and `"dynQuery"` (`dynQueryOpSpec` + `dynQueryCost`);
   - `DynAddEdgeContractForm opsMod` for `"dynAddEdge"`.
4. `dynMSO2Contract_of_ops`: builds `prMod` for `Mfun := dynLinearFactor C C'` via
   `wram_of_computable`, chooses `g` and `Ktot` to dominate all factors and constants, forms the
   threshold tester `F := dynMSO2Fits hg Ktot`, links everything into
   `dynMSO2Mod opsMod leanMod leanEntry prMod prEntry F.m`, and applies `dynMSO2_params`,
   `dynRep_noDebt`, `dynRep_le_block`, `dynInit_contract`, `DynAddEdgeContractForm`,
   `dynDelEdge_contract`, `dynFlipColor_contract`, `dynQuery_contract`, and `dynMSO2Mod_fits_meets`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep MinorDecomp.Mso

/-! ## Section 1: Evaluator Spec and Computability of `dynLinearFactor` -/

/-- Word-RAM specification produced by `wram_of_computable` (`WramPartrec.lean`) for
evaluating a computable function `f : ℕ → ℕ` with word-size bound `B` and step-cost bound `T`. -/
def dynEvalSpec (w : ℕ) (f B T : ℕ → ℕ) : Spec ℕ :=
  ({ pre := fun x args => ⌜args = [x] ∧ B x < 2 ^ w⌝,
     post := fun x args r => ⌜args = [x] ∧ r = f x⌝ } : Spec ℕ).withCost fun x _ => T x

/-- `dynLinearFactor C C' k` is computable whenever `C : ℕ → ℕ` is computable. -/
theorem computable_dynLinearFactor {C : ℕ → ℕ} (hC : Computable C) (C' : ℕ) :
    Computable (dynLinearFactor C C') := by
  have h1 : Computable (fun k => C (k + 2)) :=
    hC.comp (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2))
  have h2 : Computable (fun k => C' * (k + 1)) :=
    Primrec.nat_mul.to_comp.comp (Computable.const C')
      (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 1))
  have h3 : Computable (fun k => C (2 * k + 3)) :=
    hC.comp (Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id)
      (Computable.const 3))
  have h4 : Computable (fun k => C' * (2 * k + 2)) :=
    Primrec.nat_mul.to_comp.comp (Computable.const C')
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id)
        (Computable.const 2))
  have hL : Computable (fun k => C (k + 2) + C' * (k + 1)) :=
    Primrec.nat_add.to_comp.comp h1 h2
  have hR : Computable (fun k => C (2 * k + 3) + C' * (2 * k + 2)) :=
    Primrec.nat_add.to_comp.comp h3 h4
  have hM : Computable (fun k => max (C (k + 2) + C' * (k + 1)) (C (2 * k + 3) + C' * (2 * k + 2))) :=
    Primrec.nat_max.to_comp.comp hL hR
  exact Primrec.nat_max.to_comp.comp (Computable.const 1) hM

/-! ## Section 2: `DynAddEdgeContractForm` and `DynOpsFacts` -/

/-- **Contract form of `dynAddEdge`**, to be proved by the future `dynAddEdge` bridge from its op
spec and supplied as the `addEdge_contract` field of `DynOpsFacts`.

Provides:
* the potential multiplier `Cpot M k φ` (which `dynInit` deposits on `emptyHeapAT n` and `dynAddEdge`
  uses to amortize refinement/shrink work), bounded by `dynMSO2Mid g Ktot (k, numColors, φ.encode) ^ 32`
  so `dynInitCost_add_pot_le_dynMSO2C` absorbs the initial potential into `dynMSO2C g Ktot`;
* a module constant `K_add` and computable extra `k`-factor `g_add M k` (use `fun _ _ => 0` if
  `dynAddEdge` needs no extra `k`-factor beyond `dynMSO2KBound`, `B_M`, and `T_M`);
* for every placement of `opsMod leanName evalName` alongside `leanSpec w C C'` at `idx leanName`
  and `dynEvalSpec w (dynLinearFactor C C') B_M T_M` at `idx evalName`, and every `g, Ktot`
  dominating `dynMSO2KBound`, `B_M`, `T_M`, `g_add`, and `K_add`,
  `idx "dynAddEdge"` meets `dynAddEdgeSpec k numColors (dynMSO2C g Ktot (k, numColors, φ.encode))`
  over `dynRep w (dynLinearFactor C C' k) k (Cpot (dynLinearFactor C C' k) k φ) φ
    (dynWsNeed (dynLinearFactor C C' k) k numColors φ)`. -/
def DynAddEdgeContractForm (opsMod : String → String → Module String) : Prop :=
  ∃ (Cpot : ∀ {numColors : ℕ}, ℕ → ℕ → MSO2Formula numColors → ℕ)
    (K_add : ℕ) (g_add : ℕ → ℕ → ℕ),
    Computable₂ g_add ∧
    (∀ {g : ℕ → ℕ} {Ktot M k numColors : ℕ} (φ : MSO2Formula numColors),
      dynMSO2KBound M k ≤ g k → g_add M k ≤ g k → K_add ≤ Ktot →
      Cpot M k φ ≤ dynMSO2Mid g Ktot (k, numColors, φ.encode) ^ 32) ∧
    (∀ {w C' Ktot : ℕ} {C B_M T_M g : ℕ → ℕ} {prog : Program} {idx : String → ℕ}
      {leanName evalName : String},
      (opsMod leanName evalName).Placed prog idx →
      Meets w prog (idx leanName) (leanSpec w C C') →
      Meets w prog (idx evalName) (dynEvalSpec w (dynLinearFactor C C') B_M T_M) →
      (∀ k, dynMSO2KBound (dynLinearFactor C C' k) k ≤ g k) →
      (∀ k, B_M k ≤ g k) →
      (∀ k, T_M k ≤ g k) →
      (∀ k, g_add (dynLinearFactor C C' k) k ≤ g k) →
      K_add ≤ Ktot →
      ∀ (k numColors : ℕ) (φ : MSO2Formula numColors), φ.IsOneFreeVertex →
        Meets w prog (idx "dynAddEdge")
          (dynAddEdgeSpec k numColors (dynMSO2C g Ktot (k, numColors, φ.encode))
            (dynRep w (dynLinearFactor C C' k) k (Cpot (dynLinearFactor C C' k) k φ) φ
              (dynWsNeed (dynLinearFactor C C' k) k numColors φ))))

/-- **Everything `dynOpsMod` must provide** to assemble `DynMSO2Contract` via
`dynMSO2Contract_of_ops`:

1. **Names and determinism** for every `(leanName, evalName)`: the five entry names `"dynInit"`,
   `"dynAddEdge"`, `"dynDelEdge"`, `"dynFlipColor"`, `"dynQuery"` belong to
   `(opsMod leanName evalName).names`, the names are `Nodup` and satisfy `DynMSO2NameFree` (for
   `dynMSO2Mod_names_nodup`), and the module is `NoRand` (for `dynMSO2Mod_noRand`).
2. **Uniform op-form `Meets`** for `"dynInit"` (`dynInitOpsSpec` + `dynInitCost` with computable
   `Kref` and linear `Tfill`, `Tcopy`), `"dynDelEdge"` (`dynDelEdgeOpSpec` + `dynDelEdgeCost`),
   `"dynFlipColor"` (`dynFlipColorOpSpec` + `dynFlipColorCost`), and `"dynQuery"` (`dynQueryOpSpec`
   + `dynQueryCost`).
3. **Contract form for `"dynAddEdge"`**: `DynAddEdgeContractForm opsMod`. -/
structure DynOpsFacts (opsMod : String → String → Module String) : Prop where
  init_mem : ∀ leanName evalName, "dynInit" ∈ (opsMod leanName evalName).names
  addEdge_mem : ∀ leanName evalName, "dynAddEdge" ∈ (opsMod leanName evalName).names
  delEdge_mem : ∀ leanName evalName, "dynDelEdge" ∈ (opsMod leanName evalName).names
  flipColor_mem : ∀ leanName evalName, "dynFlipColor" ∈ (opsMod leanName evalName).names
  query_mem : ∀ leanName evalName, "dynQuery" ∈ (opsMod leanName evalName).names
  names_nodup : ∀ leanName evalName, (opsMod leanName evalName).names.Nodup
  nameFree : ∀ leanName evalName x, x ∈ (opsMod leanName evalName).names → DynMSO2NameFree x
  noRand : ∀ leanName evalName, (opsMod leanName evalName).NoRand
  init_meets :
    ∃ (K A Kpow Klog Kseq Kpot Ksh Ktree Kstats Kcl Kwit : ℕ)
      (Tfill Tcopy Kref : ℕ → ℕ),
      Computable Kref ∧
      (∀ x, Tfill x ≤ A * (x + 1)) ∧
      (∀ x, Tcopy x ≤ A * (x + 1)) ∧
      ∀ (leanName evalName : String) (w : ℕ) (prog : Program) (idx : String → ℕ)
        (Mfun B_M T_M : ℕ → ℕ),
        (opsMod leanName evalName).Placed prog idx →
        Meets w prog (idx evalName) (dynEvalSpec w Mfun B_M T_M) →
        Meets w prog (idx "dynInit")
          ((dynInitOpsSpec w Mfun B_M).withCost fun d _ =>
            K * dynInitCost T_M Tfill Tcopy Kpow Klog Kseq Kpot Ksh Ktree Kstats Kcl Kwit Kref
              (Mfun d.k) d.k d.numColors d.φ d.n)
  delEdge_meets :
    ∃ K : ℕ,
      ∀ (leanName evalName : String) (w : ℕ) (prog : Program) (idx : String → ℕ),
        (opsMod leanName evalName).Placed prog idx →
        ∀ (M k numColors : ℕ) (φ : MSO2Formula numColors),
          Meets w prog (idx "dynDelEdge")
            ((dynDelEdgeOpSpec w M k numColors φ).withCost fun d _ =>
              K * dynDelEdgeCost M k numColors φ d.s.n)
  flipColor_meets :
    ∃ K : ℕ,
      ∀ (leanName evalName : String) (w : ℕ) (prog : Program) (idx : String → ℕ),
        (opsMod leanName evalName).Placed prog idx →
        ∀ (M k numColors : ℕ) (φ : MSO2Formula numColors),
          Meets w prog (idx "dynFlipColor")
            ((dynFlipColorOpSpec w M k numColors φ).withCost fun d _ =>
              K * dynFlipColorCost M k numColors φ d.s.n)
  query_meets :
    ∃ K : ℕ,
      ∀ (leanName evalName : String) (w : ℕ) (prog : Program) (idx : String → ℕ),
        (opsMod leanName evalName).Placed prog idx →
        ∀ (M k numColors : ℕ) (φ : MSO2Formula numColors),
          Meets w prog (idx "dynQuery")
            ((dynQueryOpSpec w M k numColors φ).withCost fun d _ =>
              K * dynQueryCost M k numColors φ d.s.n)
  addEdge_contract : DynAddEdgeContractForm opsMod

/-! ## Section 3: Main Assembly Theorem (`dynMSO2Contract_of_ops`) -/

/-- **Assembly of `DynMSO2Contract` (`Dyn/Contract.lean`)** from `LeanContract` and
`DynOpsFacts opsMod`.

Combines:
* `wram_of_computable (dynLinearFactor C C')` to obtain `prMod`, `prEntry`, and computable `B_M, T_M`;
* `g k := dynMSO2G Mfun k + B_M k + T_M k + Kref k + g_add (Mfun k) k` and `Ktot` dominating all
  module constants;
* `dynMSO2_params`, `dynMSO2Fits`, and `dynMSO2Mod` (`DynMSO2Params.lean`, `DynMSO2Link.lean`);
* `dynRep`, `dynRep_noDebt`, and `dynRep_le_block` (`DynMSO2Rep.lean`);
* `dynInit_contract` (`DynMSO2InitBridge.lean`), `DynAddEdgeContractForm`,
  `dynDelEdge_contract`, `dynFlipColor_contract`, and `dynQuery_contract` (`DynMSO2OpsBridge.lean`);
* `dynMSO2Mod_fits_meets` (`DynMSO2Link.lean`). -/
theorem dynMSO2Contract_of_ops {opsMod : String → String → Module String}
    (lc : LeanContract) (P : DynOpsFacts opsMod) : DynMSO2Contract := by
  -- 1. Unpack `LeanContract` and construct the word-RAM evaluator for `Mfun := dynLinearFactor C C'`.
  obtain ⟨C, C', _, _, _, _, _, hC_comp, _, _, _, _, leanMod, leanEntry, _,
    hlean_noRand, hlean_nodup, _, _, hlean_meets⟩ := lc
  let Mfun : ℕ → ℕ := dynLinearFactor C C'
  have hMfun_comp : Computable Mfun := computable_dynLinearFactor hC_comp C'
  obtain ⟨prMod, prEntry, B_M, T_M, hpr_noRand, hpr_nodup, _, hBM_comp, hTM_comp, hpr_meets⟩ :=
    wram_of_computable Mfun hMfun_comp
  -- 2. Unpack all constants and uniform `Meets` witnesses from `P : DynOpsFacts opsMod`.
  obtain ⟨K_init, A, Kpow, Klog, Kseq, Kpot, Ksh, Ktree, Kstats, Kcl, Kwit,
    Tfill, Tcopy, Kref, hKref_comp, hfill, hcopy, hinit_op⟩ := P.init_meets
  obtain ⟨K_del, hdel_op⟩ := P.delEdge_meets
  obtain ⟨K_flip, hflip_op⟩ := P.flipColor_meets
  obtain ⟨K_query, hquery_op⟩ := P.query_meets
  obtain ⟨Cpot, K_add, g_add, hg_add_comp, hCpot_le, hadd_meets⟩ := P.addEdge_contract
  -- 3. Choose `g` (computable) and `Ktot` dominating every factor and constant.
  let g : ℕ → ℕ := fun k =>
    dynMSO2G Mfun k + B_M k + T_M k + Kref k + g_add (Mfun k) k
  have hg_comp : Computable g := by
    have h1 : Computable (fun k => dynMSO2G Mfun k + B_M k) :=
      Primrec.nat_add.to_comp.comp (computable_dynMSO2G hMfun_comp) hBM_comp
    have h2 : Computable (fun k => dynMSO2G Mfun k + B_M k + T_M k) :=
      Primrec.nat_add.to_comp.comp h1 hTM_comp
    have h3 : Computable (fun k => dynMSO2G Mfun k + B_M k + T_M k + Kref k) :=
      Primrec.nat_add.to_comp.comp h2 hKref_comp
    have h4 : Computable (fun k => g_add (Mfun k) k) :=
      hg_add_comp.comp hMfun_comp Computable.id
    exact Primrec.nat_add.to_comp.comp h3 h4
  let Ktot : ℕ :=
    K_init + A + Kpow + Klog + Kseq + Kpot + Ksh + Ktree + Kstats + Kcl + Kwit +
      K_del + K_flip + K_query + K_add
  have hK_init : K_init ≤ Ktot := by wr_omega
  have hK_A : A ≤ Ktot := by wr_omega
  have hK_pow : Kpow ≤ Ktot := by wr_omega
  have hK_log : Klog ≤ Ktot := by wr_omega
  have hK_seq : Kseq ≤ Ktot := by wr_omega
  have hK_pot : Kpot ≤ Ktot := by wr_omega
  have hK_sh : Ksh ≤ Ktot := by wr_omega
  have hK_tree : Ktree ≤ Ktot := by wr_omega
  have hK_stats : Kstats ≤ Ktot := by wr_omega
  have hK_cl : Kcl ≤ Ktot := by wr_omega
  have hK_wit : Kwit ≤ Ktot := by wr_omega
  have hK_del : K_del ≤ Ktot := by wr_omega
  have hK_flip : K_flip ≤ Ktot := by wr_omega
  have hK_query : K_query ≤ Ktot := by wr_omega
  have hK_add : K_add ≤ Ktot := by wr_omega
  have hg_kbound : ∀ k, dynMSO2KBound (Mfun k) k ≤ g k := fun k =>
    le_trans (dynMSO2KBound_le_G Mfun k) (by dsimp only [g]; wr_omega)
  have hg_BM : ∀ k, B_M k ≤ g k := fun k => by dsimp only [g]; wr_omega
  have hg_TM : ∀ k, T_M k ≤ g k := fun k => by dsimp only [g]; wr_omega
  have hg_Kref : ∀ k, Kref k ≤ g k := fun k => by dsimp only [g]; wr_omega
  have hg_add : ∀ k, g_add (Mfun k) k ≤ g k := fun k => by dsimp only [g]; wr_omega
  -- 4. Instantiate the threshold tester and build the combined module `dynMSO2Mod`.
  let F := dynMSO2Fits hg_comp Ktot
  obtain ⟨hc_comp, hθ_comp, hTf_al, hbounds⟩ := dynMSO2_params hg_comp Ktot
  let m : Module String := dynMSO2Mod opsMod leanMod leanEntry prMod prEntry F.m
  refine ⟨dynMSO2C g Ktot, F.θ, 2, F.dFits, F.dT, F.T_f, hc_comp, hθ_comp, hTf_al, F.T_f_poly, hbounds,
    m, "dynInit", "dynAddEdge", "dynDelEdge", "dynFlipColor", "dynQuery", "fits_" ++ F.entry,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact dynMSO2Mod_noRand (P.noRand _ _) hlean_noRand hpr_noRand F.noRand
  · exact dynMSO2Mod_names_nodup (P.names_nodup _ _) (P.nameFree _ _)
      hlean_nodup hpr_nodup F.names_nodup
  · exact dynOpsName_mem leanMod prMod F.m (P.init_mem _ _)
  · exact dynOpsName_mem leanMod prMod F.m (P.addEdge_mem _ _)
  · exact dynOpsName_mem leanMod prMod F.m (P.delEdge_mem _ _)
  · exact dynOpsName_mem leanMod prMod F.m (P.flipColor_mem _ _)
  · exact dynOpsName_mem leanMod prMod F.m (P.query_mem _ _)
  · exact dynFitsName_mem opsMod leanMod leanEntry prMod prEntry F.entry_mem
  · intro w prog idx hpl
    have hops_pl : (opsMod (dynLeanName leanEntry) (dynEvalCName prEntry)).Placed prog idx :=
      dynMSO2Mod_ops_placed hpl
    have hlean_me : Meets w prog (idx (dynLeanName leanEntry)) (leanSpec w C C') :=
      (hlean_meets w prog (idx ∘ ("lean_" ++ ·)) (dynMSO2Mod_lean_placed hpl)).1
    have hpr_me : Meets w prog (idx (dynEvalCName prEntry)) (dynEvalSpec w Mfun B_M T_M) :=
      hpr_meets w prog (idx ∘ ("pr_" ++ ·)) (dynMSO2Mod_pr_placed hpl)
    refine ⟨fun k numColors φ hφ => ?_, dynMSO2Mod_fits_meets F w hpl⟩
    have hM : 1 ≤ Mfun k := le_max_left 1 _
    let wsNeed : ℕ → ℕ := dynWsNeed (Mfun k) k numColors φ
    let Cpot₀ : ℕ := Cpot (Mfun k) k φ
    let c₀ : ℕ := dynMSO2C g Ktot (k, numColors, φ.encode)
    have hws_ops : ∀ n, dynOpsWsBound (Mfun k) k numColors φ n ≤ wsNeed n :=
      fun n => dynOpsWsBound_le_dynWsNeed (Mfun k) k numColors φ n
    refine ⟨dynRep w (Mfun k) k Cpot₀ φ wsNeed,
      fun hp cap b s rem => dynRep_noDebt w (Mfun k) k Cpot₀ φ wsNeed hp cap b s rem,
      fun hp cap b s rem => dynRep_le_block w (Mfun k) k Cpot₀ φ wsNeed hp cap b s rem,
      ?_, ?_, ?_, ?_, ?_⟩
    · -- `dynInit`
      exact dynInit_contract (Mfun := Mfun) (k := k) (Cpot := Cpot₀) (c₀ := c₀) hM
        (hinit_op (dynLeanName leanEntry) (dynEvalCName prEntry) w prog idx Mfun B_M T_M
          hops_pl hpr_me)
        (fun n => dynWsNeed_add_le_dynMSO2C (Ktot := Ktot) (hg_kbound k) (hg_BM k) φ n)
        (fun n => dynInitCost_add_pot_le_dynMSO2C (Ktot := Ktot) hM (hg_kbound k) (hg_TM k)
          (hg_Kref k) hfill hcopy hK_A hK_init hK_pow hK_log hK_seq hK_pot hK_sh hK_tree
          hK_stats hK_cl hK_wit φ (hCpot_le φ (hg_kbound k) (hg_add k) hK_add) n)
    · -- `dynAddEdge`
      exact hadd_meets hops_pl hlean_me hpr_me hg_kbound hg_BM hg_TM hg_add hK_add k numColors φ hφ
    · -- `dynDelEdge`
      exact dynDelEdge_contract (Cpot := Cpot₀) (c₀ := c₀) (wsNeed := wsNeed)
        (hdel_op (dynLeanName leanEntry) (dynEvalCName prEntry) w prog idx hops_pl (Mfun k) k numColors φ)
        hws_ops
        (dynDelEdgeWork_le_dynMSO2C (Ktot := Ktot) (hg_kbound k) hK_del φ)
    · -- `dynFlipColor`
      exact dynFlipColor_contract (Cpot := Cpot₀) (c₀ := c₀) (wsNeed := wsNeed)
        (hflip_op (dynLeanName leanEntry) (dynEvalCName prEntry) w prog idx hops_pl (Mfun k) k numColors φ)
        hws_ops
        (dynFlipColorWork_le_dynMSO2C (Ktot := Ktot) (hg_kbound k) hK_flip φ)
    · -- `dynQuery`
      exact dynQuery_contract (Cpot := Cpot₀) (c₀ := c₀) (wsNeed := wsNeed) hφ
        (hquery_op (dynLeanName leanEntry) (dynEvalCName prEntry) w prog idx hops_pl (Mfun k) k numColors φ)
        hws_ops
        (dynQueryCost_le_dynMSO2C (Ktot := Ktot) (hg_kbound k) hK_query φ)

end MinorDecomp.Dyn
