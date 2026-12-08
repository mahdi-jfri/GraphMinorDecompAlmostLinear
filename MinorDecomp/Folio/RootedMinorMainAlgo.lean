module

public import MinorDecomp.Folio.Contract
public import MinorDecomp.Folio.RowsOrCliqueDefs
public import MinorDecomp.Lean.Contract
import MinorDecomp.Folio.PartrecEntries
import MinorDecomp.Folio.RootedMinorRecValAlgo
import MinorDecomp.Folio.RootedMinorRecFullAlgo
import MinorDecomp.Folio.RootedMinorQueryAlgo
import MinorDecomp.Society.LinkedBagAlgo
import WordRAM.Std.Adjacency
import WordRAM.Std.Array
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastNames
import MinorDecomp.Wram.LinkAuto
import MinorDecomp.Wram.StdLink
import MinorDecomp.Wram.FastArithHook

/-!
# Full Assembly of Lemma 14.1 (`RootedMinorContract`)

Links all internal Lemma 14.1 / Lemma 14.2 / table-operation modules with the external contracts
`RowsOrCliqueContract` (the rows-or-clique step of Lemma 14.1), `LeanContract` (via
`lemma_8_2_a_algo`), and `KPSLemma613Statement` (`[KPS, Lemma 6.13]`), together with compiled
runtime evaluators (`codeEval_boundEntry`, `codeEval_fitsEntry2`), into ONE deterministic
`Module String` satisfying all five obligations of `RootedMinorContract`:

1. `folioEntry` (`"rm_recFull"`) — request (i): full model-mode folio table (`rootedFolioSpec`),
2. `queryEntry` (`"rm_queryMain"`) — request (ii): strictly linear-time allowed-row query
   (`rootedQuerySpec`),
3. `graphEntry` (`"rm_recVal"`) — request (iii): value-mode bounded-order replacement
   (`rootedGraphSpec`),
4. `boundEntry` (`"ext_bm_..."`) — runtime evaluator for the computable replacement bound `m`
   (`rootedBoundSpec`),
5. `fitsEntry` (`"ext_ft_..."`) — two-parameter small-input threshold tester
   (`thresholdFitsSpec2`).

## Main result
* `rootedMinorContract_of_contracts : RowsOrCliqueContract → LeanContract → KPSLemma613Statement → RootedMinorContract`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Spec relaxation, monotonicity, and polynomial threshold helpers -/

private lemma meets_withCost_mono {w : ℕ} {p : Program} {f : ℕ} {α : Type} {S : Spec α}
    {c₁ c₂ : α → List ℕ → ℕ}
    (hle : ∀ x args, c₁ x args ≤ c₂ x args)
    (hm : Meets w p f (S.withCost c₁)) :
    Meets w p f (S.withCost c₂) := by
  obtain ⟨body, hbody, htri⟩ := hm
  refine ⟨body, hbody, fun x args => ?_⟩
  refine WordRAM.Tri.post_gc
    ((((htri x args).frame (R := $ ((c₂ x args : ℤ) - (c₁ x args : ℤ)))).mono_pre fun ρ => ?_).mono_post
      (Q' := fun o _ => (S.withCost c₂).post x args o.value * Assn.gc) fun o _ => ?_)
  · dsimp only [Spec.withCost]
    have hcr : $ ((c₂ x args : ℕ) : ℤ) =
        $ ((c₁ x args : ℕ) : ℤ) * $ ((c₂ x args : ℤ) - (c₁ x args : ℤ)) := by
      rw [← Assn.credits_add]; congr 1; ring
    rw [hcr]; exact le_of_eq (by ac_rfl)
  · exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by
      have := hle x args; wr_omega))

private lemma pre_budget_mono {R : Assn} {P₁ P₂ : Prop} {A : Assn} {hp T₁ T₂ r : ℕ}
    (hT : T₁ ≤ T₂) (hP : P₁ → P₂) :
    R * (⌜P₁⌝ * A * Assn.free hp (T₂ + r) * $ (T₂ : ℤ)) ≤
      R * (⌜P₂⌝ * A * Assn.free hp (T₁ + (T₂ - T₁ + r)) * $ (T₁ : ℤ)) * Assn.gc := by
  have hpure : (⌜P₁⌝ : Assn) ≤ ⌜P₂⌝ := fun _ _ ⟨h1, h2, h3⟩ => ⟨hP h1, h2, h3⟩
  rw [show T₂ + r = T₁ + (T₂ - T₁ + r) by wr_omega,
    show (T₂ : ℤ) = (T₁ : ℤ) + ((T₂ - T₁ : ℕ) : ℤ) by wr_omega, Assn.credits_add]
  calc R * (⌜P₁⌝ * A * Assn.free hp (T₁ + (T₂ - T₁ + r)) * ($ (T₁ : ℤ) * $ ((T₂ - T₁ : ℕ) : ℤ)))
      = R * (⌜P₁⌝ * A * Assn.free hp (T₁ + (T₂ - T₁ + r)) * $ (T₁ : ℤ)) * $ ((T₂ - T₁ : ℕ) : ℤ) := by ac_rfl
    _ ≤ R * (⌜P₂⌝ * A * Assn.free hp (T₁ + (T₂ - T₁ + r)) * $ (T₁ : ℤ)) * Assn.gc :=
        Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le le_rfl
            (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le hpure le_rfl) le_rfl) le_rfl))
          (Assn.credits_le_gc (Nat.cast_nonneg _))

private lemma post_budget_mono {P₁ P₂ : Prop} {A : Assn} {v δ r : ℕ} (hP : P₁ → P₂) :
    ⌜P₁⌝ * A * Assn.free v (δ + r) ≤ (⌜P₂⌝ * A * Assn.free v r) * Assn.gc := by
  have hpure : (⌜P₁⌝ : Assn) ≤ ⌜P₂⌝ := fun _ _ ⟨h1, h2, h3⟩ => ⟨hP h1, h2, h3⟩
  rw [Nat.add_comm δ r, Assn.free_add']
  calc ⌜P₁⌝ * A * (Assn.free v r * Assn.free (v + r) δ)
      = (⌜P₁⌝ * A * Assn.free v r) * Assn.free (v + r) δ := by ac_rfl
    _ ≤ (⌜P₂⌝ * A * Assn.free v r) * Assn.gc :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le hpure le_rfl) le_rfl)
          (Assn.noDebt_free _ _).le_gc

private lemma rootedFolioSpec_mono_budget {w : ℕ} {p : Program} {f : ℕ}
    {T₁ T₂ : ℕ × ℕ → ℕ → ℕ}
    (hle : ∀ a d N, T₁ (a, d) N ≤ T₂ (a, d) N)
    (hm : Meets w p f (rootedFolioSpec w T₁)) :
    Meets w p f (rootedFolioSpec w T₂) := by
  obtain ⟨body, hbody, htri⟩ := hm
  refine ⟨body, hbody, fun ⟨d, G, X, r⟩ args => ?_⟩
  have hT := hle X.length d G.size
  wr_set δ := T₂ (X.length, d) G.size - T₁ (X.length, d) G.size
  refine Tri.conseq (htri (d, G, X, δ + r) args) (fun ρ => ?_) (fun o _ => ?_)
  · simp only [rootedFolioSpec, Assn.mul_iSup, Assn.iSup_mul]
    refine iSup_le fun g => iSup_le fun xPtr => iSup_le fun hp =>
      le_iSup_of_le g (le_iSup_of_le xPtr (le_iSup_of_le hp ?_))
    simpa only [mul_assoc] using pre_budget_mono (R := ⌜ρ = argRegs args⌝)
      (A := Assn.list g G.encode * Assn.list xPtr X) hT
      fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, by dsimp only [δ]; wr_omega⟩
  · simp only [rootedFolioSpec, Assn.iSup_mul]
    refine iSup_le fun g => iSup_le fun xPtr => iSup_le fun hp => iSup_le fun tblPtr => iSup_le fun entries =>
      le_iSup_of_le g (le_iSup_of_le xPtr (le_iSup_of_le hp (le_iSup_of_le tblPtr (le_iSup_of_le entries ?_))))
    simpa only [mul_assoc] using post_budget_mono (δ := δ) (r := r)
      (A := Assn.list g G.encode * Assn.list xPtr X * (hp ↦ tblPtr) *
        (hp + 1 ↦ (encodeFolioTable entries).length) * Assn.block (hp + 2) (tblPtr - (hp + 2)) *
        Assn.list tblPtr (encodeFolioTable entries) *
        Assn.block (tblPtr + (encodeFolioTable entries).length) (o.value - (tblPtr + (encodeFolioTable entries).length)))
      fun h => ⟨h.1, h.2.1, h.2.2.1, le_trans h.2.2.2.1 (Nat.add_le_add_left hT _), h.2.2.2.2⟩

private lemma rootedQuerySpec_mono_budget {w : ℕ} {p : Program} {f : ℕ}
    {T₁ T₂ : ℕ × ℕ → ℕ → ℕ}
    (hle : ∀ a d N, T₁ (a, d) N ≤ T₂ (a, d) N)
    (hm : Meets w p f (rootedQuerySpec w T₁)) :
    Meets w p f (rootedQuerySpec w T₂) := by
  obtain ⟨body, hbody, htri⟩ := hm
  refine ⟨body, hbody, fun ⟨d, G, X, allowed, r⟩ args => ?_⟩
  wr_set Ntot := G.size + (encodeConcreteRows allowed).length
  have hT := hle X.length d Ntot
  wr_set δ := T₂ (X.length, d) Ntot - T₁ (X.length, d) Ntot
  refine Tri.conseq (htri (d, G, X, allowed, δ + r) args) (fun ρ => ?_) (fun o _ => ?_)
  · simp only [rootedQuerySpec, Assn.mul_iSup, Assn.iSup_mul]
    refine iSup_le fun g => iSup_le fun xPtr => iSup_le fun alPtr => iSup_le fun hp =>
      le_iSup_of_le g (le_iSup_of_le xPtr (le_iSup_of_le alPtr (le_iSup_of_le hp ?_)))
    simpa only [mul_assoc] using pre_budget_mono (R := ⌜ρ = argRegs args⌝)
      (A := Assn.list g G.encode * Assn.list xPtr X * Assn.list alPtr (encodeConcreteRows allowed)) hT
      fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
        by dsimp only [δ, Ntot] at hT ⊢; wr_omega⟩
  · simp only [rootedQuerySpec, Assn.iSup_mul]
    refine iSup_le fun g => iSup_le fun xPtr => iSup_le fun alPtr => iSup_le fun hp =>
      iSup_le fun outPtr => iSup_le fun res =>
      le_iSup_of_le g (le_iSup_of_le xPtr (le_iSup_of_le alPtr (le_iSup_of_le hp (le_iSup_of_le outPtr (le_iSup_of_le res ?_)))))
    simpa only [mul_assoc] using post_budget_mono (δ := δ) (r := r)
      (A := Assn.list g G.encode * Assn.list xPtr X * Assn.list alPtr (encodeConcreteRows allowed) *
        (hp ↦ outPtr) * (hp + 1 ↦ (rootedQueryWords res).length) * Assn.block (hp + 2) (outPtr - (hp + 2)) *
        Assn.list outPtr (rootedQueryWords res) *
        Assn.block (outPtr + (rootedQueryWords res).length) (o.value - (outPtr + (rootedQueryWords res).length)))
      fun h => ⟨h.1, h.2.1, h.2.2.1, le_trans h.2.2.2.1 (Nat.add_le_add_left hT _), h.2.2.2.2⟩

private lemma rootedGraphSpec_mono_budget {w : ℕ} {p : Program} {f : ℕ} {m : ℕ → ℕ}
    {T₁ T₂ : ℕ × ℕ → ℕ → ℕ}
    (hle : ∀ a N, T₁ (a, 0) N ≤ T₂ (a, 0) N)
    (hm : Meets w p f (rootedGraphSpec w m T₁)) :
    Meets w p f (rootedGraphSpec w m T₂) := by
  obtain ⟨body, hbody, htri⟩ := hm
  refine ⟨body, hbody, fun ⟨G, X, r⟩ args => ?_⟩
  have hT := hle X.length G.size
  wr_set δ := T₂ (X.length, 0) G.size - T₁ (X.length, 0) G.size
  refine Tri.conseq (htri (G, X, δ + r) args) (fun ρ => ?_) (fun o _ => ?_)
  · simp only [rootedGraphSpec, Assn.mul_iSup, Assn.iSup_mul]
    refine iSup_le fun g => iSup_le fun xPtr => iSup_le fun hp =>
      le_iSup_of_le g (le_iSup_of_le xPtr (le_iSup_of_le hp ?_))
    simpa only [mul_assoc] using pre_budget_mono (R := ⌜ρ = argRegs args⌝)
      (A := Assn.list g G.encode * Assn.list xPtr X) hT
      fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, by dsimp only [δ]; wr_omega⟩
  · simp only [rootedGraphSpec, Assn.iSup_mul]
    refine iSup_le fun g => iSup_le fun xPtr => iSup_le fun hp => iSup_le fun outPtr => iSup_le fun H =>
      le_iSup_of_le g (le_iSup_of_le xPtr (le_iSup_of_le hp (le_iSup_of_le outPtr (le_iSup_of_le H ?_))))
    simpa only [mul_assoc] using post_budget_mono (δ := δ) (r := r)
      (A := Assn.list g G.encode * Assn.list xPtr X * (hp ↦ outPtr) *
        (hp + 1 ↦ H.encode.length) * Assn.block (hp + 2) (outPtr - (hp + 2)) *
        Assn.list outPtr H.encode *
        Assn.block (outPtr + H.encode.length) (o.value - (outPtr + H.encode.length)))
      fun h => ⟨h.1, h.2.1, h.2.2.1, le_trans h.2.2.2.1 (Nat.add_le_add_left hT _), h.2.2.2.2⟩

private lemma rmFullRecBudget_mono_N (f C_gf : ℕ × ℕ → ℕ) (T_eb T_tc tLb : ℕ → ℕ)
    (C_roc : ℕ × ℕ × ℕ → ℕ → ℕ) (p : ℕ × ℕ) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    rmFullRecBudget f C_gf T_eb T_tc tLb C_roc p N₁ ≤
      rmFullRecBudget f C_gf T_eb T_tc tLb C_roc p N₂ := by
  unfold rmFullRecBudget rmRecBudget
  have h1 := alEnvNat_mono (maxWitnessBelow (rmFullBaseWitness f C_gf T_eb T_tc tLb C_roc)) p
    (Nat.mul_le_mul_left (rmScale p.1) (Nat.add_le_add_right hN 1))
  have h2 := Nat.mul_le_mul_left (4 * (p.1 + 1)) h1
  have h3 := Nat.mul_le_mul_left (8 * rmScale p.1) (Nat.add_le_add_right hN 1)
  wr_omega

private lemma almostLinear_le_cube {T : ℕ × ℕ → ℕ → ℕ} (hT : AlmostLinear T) :
    ∃ C : ℕ × ℕ → ℕ, Computable C ∧ ∀ p N, C p ≤ N → ∀ n ≤ N, T p n ≤ (N + 2) ^ 3 := by
  obtain ⟨C2, hC2, hbd⟩ := hT
  refine ⟨fun p => C2 p 1, hC2.comp Computable.id (Computable.const 1), fun p N hCN n hn => ?_⟩
  have h1 := hbd p n 1
  simp only [Nat.cast_one] at h1
  have hn_le_N : ((n : ℝ) + 2) ≤ (N : ℝ) + 2 := by
    have : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hn
    wr_linarith
  have hbase_n : (0 : ℝ) ≤ (n : ℝ) + 2 := by wr_linarith [Nat.cast_nonneg (α := ℝ) n]
  have hbase : (1 : ℝ) ≤ (N : ℝ) + 2 := by wr_linarith [Nat.cast_nonneg (α := ℝ) N]
  have hexp : (1 : ℝ) + 1 / ((1 : ℝ) + 1) ≤ 2 := by norm_num
  have hrpow1 : ((n : ℝ) + 2) ^ (1 + 1 / ((1 : ℝ) + 1)) ≤ ((N : ℝ) + 2) ^ (1 + 1 / ((1 : ℝ) + 1)) :=
    Real.rpow_le_rpow hbase_n hn_le_N (by norm_num)
  have hrpow2 : ((N : ℝ) + 2) ^ (1 + 1 / ((1 : ℝ) + 1)) ≤ ((N : ℝ) + 2) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hbase hexp
  have hrpow := le_trans hrpow1 hrpow2
  have hCNr : (C2 p 1 : ℝ) ≤ (N : ℝ) + 2 := by
    have : (C2 p 1 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hCN
    wr_linarith
  have hreal : (T p n : ℝ) ≤ ((N : ℝ) + 2) ^ (3 : ℕ) := by
    have hsq : ((N : ℝ) + 2) ^ (2 : ℝ) = ((N : ℝ) + 2) * ((N : ℝ) + 2) := by
      rw [Real.rpow_two, sq]
    have hcube : ((N : ℝ) + 2) ^ (3 : ℕ) = ((N : ℝ) + 2) * (((N : ℝ) + 2) * ((N : ℝ) + 2)) := by
      ring
    rw [hcube]
    have hstep := le_trans h1 (mul_le_mul_of_nonneg_left hrpow (Nat.cast_nonneg _))
    rw [hsq] at hstep
    exact le_trans hstep (mul_le_mul_of_nonneg_right hCNr (by positivity))
  exact_mod_cast hreal

private lemma meets_rootedFolio_of_w0 {w : ℕ} {p : Program} {f : ℕ} {body : Stmt}
    {T : ℕ × ℕ → ℕ → ℕ} (hw : ¬ 1 < 2 ^ w) (hbody : p.procs[f]? = some body) :
    Meets w p f (rootedFolioSpec w T) := by
  refine ⟨body, hbody, fun ⟨d, G, X, r⟩ args st ω h hf c hP => ?_⟩
  exfalso
  obtain ⟨_, _, _, _, _, _, _, _, hS⟩ := hP
  obtain ⟨g, hS⟩ := (Assn.iSup_apply _ _ _).mp hS
  obtain ⟨xPtr, hS⟩ := (Assn.iSup_apply _ _ _).mp hS
  obtain ⟨hp, hS⟩ := (Assn.iSup_apply _ _ _).mp hS
  obtain ⟨_, _, _, _, _, _, _, hS, _⟩ := hS
  obtain ⟨_, _, _, _, _, _, _, hS, _⟩ := hS
  obtain ⟨_, _, _, _, _, _, _, hS, _⟩ := hS
  obtain ⟨_, _, _, _, _, _, _, hPure, _⟩ := hS
  have hgW : g + G.encode.length < 2 ^ w := hPure.1.2.2.2.2.1
  have hlen : G.encode.length = 2 + 2 * G.m := graph_encode_length G
  wr_omega

private lemma meets_rootedQuery_of_w0 {w : ℕ} {p : Program} {f : ℕ} {body : Stmt}
    {T : ℕ × ℕ → ℕ → ℕ} (hw : ¬ 1 < 2 ^ w) (hbody : p.procs[f]? = some body) :
    Meets w p f (rootedQuerySpec w T) := by
  refine ⟨body, hbody, fun ⟨d, G, X, allowed, r⟩ args st ω h hf c hP => ?_⟩
  exfalso
  obtain ⟨_, _, _, _, _, _, _, _, hS⟩ := hP
  obtain ⟨g, hS⟩ := (Assn.iSup_apply _ _ _).mp hS
  obtain ⟨xPtr, hS⟩ := (Assn.iSup_apply _ _ _).mp hS
  obtain ⟨alPtr, hS⟩ := (Assn.iSup_apply _ _ _).mp hS
  obtain ⟨hp, hS⟩ := (Assn.iSup_apply _ _ _).mp hS
  obtain ⟨_, _, _, _, _, _, _, hS, _⟩ := hS
  obtain ⟨_, _, _, _, _, _, _, hS, _⟩ := hS
  obtain ⟨_, _, _, _, _, _, _, hS, _⟩ := hS
  obtain ⟨_, _, _, _, _, _, _, hS, _⟩ := hS
  obtain ⟨_, _, _, _, _, _, _, hPure, _⟩ := hS
  have hgW : g + G.encode.length < 2 ^ w := hPure.1.2.2.2.2.2.1
  have hlen : G.encode.length = 2 + 2 * G.m := graph_encode_length G
  wr_omega

private lemma meets_rootedGraph_of_w0 {w : ℕ} {p : Program} {f : ℕ} {body : Stmt}
    {m : ℕ → ℕ} {T : ℕ × ℕ → ℕ → ℕ} (hw : ¬ 1 < 2 ^ w) (hbody : p.procs[f]? = some body) :
    Meets w p f (rootedGraphSpec w m T) := by
  refine ⟨body, hbody, fun ⟨G, X, r⟩ args st ω h hf c hP => ?_⟩
  exfalso
  obtain ⟨_, _, _, _, _, _, _, _, hS⟩ := hP
  obtain ⟨g, hS⟩ := (Assn.iSup_apply _ _ _).mp hS
  obtain ⟨xPtr, hS⟩ := (Assn.iSup_apply _ _ _).mp hS
  obtain ⟨hp, hS⟩ := (Assn.iSup_apply _ _ _).mp hS
  obtain ⟨_, _, _, _, _, _, _, hS, _⟩ := hS
  obtain ⟨_, _, _, _, _, _, _, hS, _⟩ := hS
  obtain ⟨_, _, _, _, _, _, _, hS, _⟩ := hS
  obtain ⟨_, _, _, _, _, _, _, hPure, _⟩ := hS
  have hgW : g + G.encode.length < 2 ^ w := hPure.1.2.2.2.2.1
  have hlen : G.encode.length = 2 + 2 * G.m := graph_encode_length G
  wr_omega

/-! ## Section 2: Unified internal module `rmInternalMod` -/

/-- Compact-helper base module expected by `rmCompValMod`, `rmCompModelMod`, `rmRecValMod`, and
`rmRecFullMod`. -/
private def rmCompactBaseMod : Module String := ⟨[
  ("buildEmbR", fun _ => buildEmbR),
  ("emitVertPairs", fun _ => emitVertPairs),
  ("emitEdgePairs", fun _ => emitEdgePairs),
  ("writeLocalIds", fun _ => writeLocalIds),
  ("emitPieceGraph", fun _ => emitPieceGraph),
  ("emitReplacement", fun _ => emitReplacement),
  ("compactPhase1", fun idx => compactPhase1
    (idx "incBuild") (idx "inducedSubgraph") (idx "buildEmbR") (idx "compOff")),
  ("compactBucket", fun idx => compactBucket
    (idx "emitVertPairs") (idx "emitEdgePairs") (idx "adjBuild"))
]⟩

private lemma rmCompactBaseMod_noRand : rmCompactBaseMod.NoRand := by
  unfold rmCompactBaseMod; wram_no_rand

/-- Ordered list of all 23 internal modules forming `RootedMinor` (independent of parameters). -/
private def rmInternalMods (rocModelName rocValName lbName bmName ebName tcName : String) :
    List (Module String) := [
  genericFolioMod,
  Wram.compOffMod,
  Wram.inducedMod,
  adjMod,
  rmCompactBaseMod,
  fewerNamesBaseMod,
  rowIsoMod,
  rowModelMod,
  realizeMod,
  tableQueryMod,
  genericToTableMod,
  cliqueGroupMod,
  rmCliqueMod rocModelName "genericFolio",
  rmRealizeMod,
  glueAlgoMod,
  trimTreeMod,
  liftLocalDecompMod,
  liftMod,
  rmCompValMod "rm_recVal",
  rmCompModelMod "rm_recFull",
  rmRecValMod bmName lbName rocValName,
  rmRecFullMod ebName tcName lbName,
  rmQueryMod "rm_recFull"
]

/-- Single deterministic internal `Module String` bundling all Lemma 14.1, Lemma 14.2, and table
operation procedures (referencing the six external entries by name). -/
private def rmInternalMod (rocModelName rocValName lbName bmName ebName tcName : String) :
    Module String :=
  ⟨linkProcs (rmInternalMods rocModelName rocValName lbName bmName ebName tcName)⟩

private lemma rmInternalMod_noRand (rocModelName rocValName lbName bmName ebName tcName : String) :
    (rmInternalMod rocModelName rocValName lbName bmName ebName tcName).NoRand := by
  intro q hq idx
  simp only [rmInternalMod, rmInternalMods, linkProcs, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_append] at hq
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq |
    hq | hq | hq | hq | hq | hq | hq | hq
  · exact genericFolioMod_noRand q hq idx
  · exact Wram.compOffMod_noRand q hq idx
  · exact Wram.inducedMod_noRand q hq idx
  · exact adjMod_noRand q hq idx
  · exact rmCompactBaseMod_noRand q hq idx
  · exact fewerNamesBaseMod_noRand q hq idx
  · exact rowIsoMod_noRand q hq idx
  · exact rowModelMod_noRand q hq idx
  · exact realizeMod_noRand q hq idx
  · exact tableQueryMod_noRand q hq idx
  · exact genericToTableMod_noRand q hq idx
  · exact cliqueGroupMod_noRand q hq idx
  · exact rmCliqueMod_noRand _ _ q hq idx
  · exact rmRealizeMod_noRand q hq idx
  · exact glueAlgoMod_noRand q hq idx
  · exact trimTreeMod_noRand q hq idx
  · exact liftLocalDecompMod_noRand q hq idx
  · exact liftMod_noRand q hq idx
  · exact rmCompValMod_noRand _ q hq idx
  · exact rmCompModelMod_noRand _ q hq idx
  · exact rmRecValMod_noRand _ _ _ q hq idx
  · exact rmRecFullMod_noRand _ _ _ q hq idx
  · exact rmQueryMod_noRand _ q hq idx

private def gfNameList : List String :=
  ["genericFolio",
   "gfEmitRowVerts", "gfEmitRowTrees", "gfEmitRowJEdges",
   "gfEmitOneRow", "gfEmitAllRows", "gfRunFind", "gfPrepPhase2", "gfRunBuild", "gfRunEmit", "gfRunBuildEmit",
   "gfNextComb", "gfGenSubTable", "gfOdomNext", "gfFillPairs",
   "gfBuildConstBuf", "gfEmitEdgeSubsets", "gfGenRowTableStep", "gfGenRowTableRN", "gfGenRowTable",
   "gfBranchBfsOne", "gfBuildBrId", "gfBranchForest", "gfFillJoinMat",
   "gfCopyTwo", "gfAssembleMatchedHdr", "gfAssembleMatchedCopy", "gfAssembleMatchedStep", "gfAssembleMatched", "gfAssembleUnmatched", "gfAssembleClique",
   "gfMarkX", "gfCollectAvail", "gfBuildContracted", "gfTryExit", "gfFindWitness",
   "flowBfsScanOut", "flowBfsRound", "flowAugRemove", "flowAugAdd",
   "flowWriteOnePath", "flowWritePaths", "flowWriteSep", "disjointPaths",
   "incCount", "incFill", "incBuild",
   "copy", "copyDown", "fill", "equal", "reverse", "sum", "argmax", "prefixSums", "copySlice",
   "stackNew", "stackPush", "stackPop", "stackSize",
   "queueNew", "enqueue", "dequeue", "queueSize"]

private lemma gf_names_eq : genericFolioMod.names = gfNameList := rfl

private def rmTailMods (rocModelName rocValName lbName bmName ebName tcName : String) :
    List (Module String) := [
  Wram.compOffMod,
  Wram.inducedMod,
  adjMod,
  rmCompactBaseMod,
  fewerNamesBaseMod,
  rowIsoMod,
  rowModelMod,
  realizeMod,
  tableQueryMod,
  genericToTableMod,
  cliqueGroupMod,
  rmCliqueMod rocModelName "genericFolio",
  rmRealizeMod,
  glueAlgoMod,
  trimTreeMod,
  liftLocalDecompMod,
  liftMod,
  rmCompValMod "rm_recVal",
  rmCompModelMod "rm_recFull",
  rmRecValMod bmName lbName rocValName,
  rmRecFullMod ebName tcName lbName,
  rmQueryMod "rm_recFull"
]

private def rmTailNameList : List String :=
  (rmTailMods "" "" "" "" "" "").flatMap Module.names

private lemma rmTailMods_names_eq (rocModelName rocValName lbName bmName ebName tcName : String) :
    ((linkProcs (rmTailMods rocModelName rocValName lbName bmName ebName tcName)).map Prod.fst) =
    rmTailNameList := by
  simp only [rmTailNameList, rmTailMods, linkProcs, Module.names,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append]
  simp only [rmCliqueMod, rmRecValMod, rmRecFullMod, List.map_cons, List.map_nil]

private lemma rmInternalMod_names_eq (rocModelName rocValName lbName bmName ebName tcName : String) :
    (rmInternalMod rocModelName rocValName lbName bmName ebName tcName).names =
    gfNameList ++ rmTailNameList := by
  have h1 : (rmInternalMod rocModelName rocValName lbName bmName ebName tcName).names =
      genericFolioMod.names ++
        ((linkProcs (rmTailMods rocModelName rocValName lbName bmName ebName tcName)).map Prod.fst) := by
    simp only [rmInternalMod, rmInternalMods, rmTailMods, linkProcs, Module.names,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append]
  rw [h1, gf_names_eq, rmTailMods_names_eq]

private lemma rmInternalMod_names_nodup (rocModelName rocValName lbName bmName ebName tcName : String) :
    (rmInternalMod rocModelName rocValName lbName bmName ebName tcName).names.Nodup := by
  rw [rmInternalMod_names_eq]
  fast_names_nodup

private lemma rmInternalMod_not_ext (rocModelName rocValName lbName bmName ebName tcName : String) :
    ∀ s ∈ (rmInternalMod rocModelName rocValName lbName bmName ebName tcName).names,
      s.toList.take 4 ≠ ['e', 'x', 't', '_'] := by
  rw [rmInternalMod_names_eq]
  fast_names_no_prefix

private lemma placed_of_mem_rmInternalMods {rocModelName rocValName lbName bmName ebName tcName : String}
    {m : Module String} {prog : Program} {idx : String → ℕ}
    (hP : (rmInternalMod rocModelName rocValName lbName bmName ebName tcName).Placed prog idx)
    (hm : m ∈ rmInternalMods rocModelName rocValName lbName bmName ebName tcName) :
    m.Placed prog idx :=
  fun n b hq => hP n b (List.mem_flatMap.mpr ⟨m, hm, hq⟩)

private lemma placed_of_mem_genericFolio {m : Module String} {prog : Program} {idx : String → ℕ}
    (hP : genericFolioMod.Placed prog idx) (hm : m ∈ genericFolioMods) :
    m.Placed prog idx :=
  fun n b hq => hP n b (List.mem_flatMap.mpr ⟨m, hm, hq⟩)

/-! ## Section 3: Modular placement proofs for the internal subsystems -/

private structure RmBasePlaced (w : ℕ) (prog : Program) (idx : String → ℕ) : Prop where
  hfill : Meets w prog (idx "fill") ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)
  hfill17 : Meets w prog (idx "fill") ((fillSpec w).withCost fun x _ => 17 * x.1.length + 10)
  hcopy : Meets w prog (idx "copy") ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)
  hcopy18 : Meets w prog (idx "copy") ((copySpec w).withCost fun x _ => 18 * x.1.length + 12)
  hcopySlice : Meets w prog (idx "copySlice") ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15)
  hpre : Meets w prog (idx "prefixSums") ((prefixSumsSpec w).withCost fun x _ => 22 * x.length + 15)
  hadj : Meets w prog (idx "adjBuild") ((adjBuildSpec w).withCost fun x _ => adjBuildCost x.1 x.2.1.length)
  hcompPh1 : Meets w prog (idx "compactPhase1") (compactPhase1Spec w)
  hcompPh1F : Meets w prog (idx "compactPhase1") (compactPhase1FullSpec w)
  hcompBuck : Meets w prog (idx "compactBucket") (compactBucketSpec w)
  hwriteLid : Meets w prog (idx "writeLocalIds") ((writeLocalIdsSpec w).withCost fun x _ =>
    45 * ((x.2.1 x.2.2.2.1).length + (x.2.2.1 x.2.2.2.1).length) + 45)
  hemitPc : Meets w prog (idx "emitPieceGraph") ((emitPieceGraphSpec w).withCost fun x _ =>
    80 * (pieceEdgeIds x.1 x.2.1 x.2.2.2.1 x.2.2.2.2.1).length + 40)
  hemitRep : Meets w prog (idx "emitReplacement") ((emitReplacementSpec w).withCost fun x _ =>
    110 * x.1.m + 30)
  hgenRowTbl : Meets w prog (idx "gfGenRowTable") ((gfGenRowTableSpec w).withCost fun x _ =>
    gfGenRowTableCost x.1 x.2)
  hodom : Meets w prog (idx "gfOdomNext") ((gfOdomNextSpec w).withCost fun x _ => gfOdomNextCost x.1)
  hfillPairs : Meets w prog (idx "gfFillPairs") ((gfFillPairsSpec w).withCost fun x _ => gfFillPairsCost x.1)
  hgenFolio : Meets w prog (idx "genericFolio")
    (genericFolioSpec w fun x => genericFolioBudConst x.1 x.2)

private lemma placed_base {w : ℕ} {prog : Program} {idx : String → ℕ}
    {rocModelName rocValName lbName bmName ebName tcName : String}
    (hw1 : 1 < 2 ^ w)
    (hP : (rmInternalMod rocModelName rocValName lbName bmName ebName tcName).Placed prog idx) :
    RmBasePlaced w prog idx := by
  have hP_gf : genericFolioMod.Placed prog idx :=
    placed_of_mem_rmInternalMods hP (List.mem_of_getElem? (i := 0) rfl)
  have hP_arr : arrayMod.Placed prog idx :=
    placed_of_mem_genericFolio hP_gf (List.mem_of_getElem? (i := 7) rfl)
  have hP_inc : Wram.incMod.Placed prog idx :=
    placed_of_mem_genericFolio hP_gf (List.mem_of_getElem? (i := 6) rfl)
  have hP_tbl : gfTablesMod.Placed prog idx :=
    placed_of_mem_genericFolio hP_gf (List.mem_of_getElem? (i := 2) rfl)
  have hP_off : Wram.compOffMod.Placed prog idx :=
    placed_of_mem_rmInternalMods hP (List.mem_of_getElem? (i := 1) rfl)
  have hP_ind : Wram.inducedMod.Placed prog idx :=
    placed_of_mem_rmInternalMods hP (List.mem_of_getElem? (i := 2) rfl)
  have hP_adj : adjMod.Placed prog idx :=
    placed_of_mem_rmInternalMods hP (List.mem_of_getElem? (i := 3) rfl)
  have hP_cb : rmCompactBaseMod.Placed prog idx :=
    placed_of_mem_rmInternalMods hP (List.mem_of_getElem? (i := 4) rfl)
  have hfill := Wram.arrayMod_fill_meets (w := w) hP_arr
  have hfill17 : Meets w prog (idx "fill") ((fillSpec w).withCost fun x _ => 17 * x.1.length + 10) :=
    meets_withCost_mono (fun x _ => by wr_omega) hfill
  have hcopy := Wram.arrayMod_copy_meets (w := w) hP_arr
  have hcopy18 : Meets w prog (idx "copy") ((copySpec w).withCost fun x _ => 18 * x.1.length + 12) :=
    meets_withCost_mono (fun x _ => by wr_omega) hcopy
  have hcopySlice := Wram.arrayMod_copySlice_meets (w := w) hP_arr
  have hpre := Wram.arrayMod_prefixSums_meets (w := w) hP_arr
  have hadj := Wram.adjMod_adjBuild_meets hw1 hP_arr hP_adj
  have hinc := Wram.incMod_incBuild_meets hw1 hP_arr hP_inc
  have hind := Wram.inducedMod_inducedSubgraph_meets hw1 hP_ind
  have hoff := Wram.compOffMod_compOff_meets hw1 hP_off
  have hemb := buildEmbR_meets (w := w) (get_proc hP_cb "buildEmbR")
  have hph1_proc := get_proc hP_cb "compactPhase1"
  have hcompPh1 := compactPhase1_meets hph1_proc hinc hind hemb hoff
  have hcompPh1F := compactPhase1Full_meets hph1_proc hinc hind hemb hoff
  have hcompBuck := compactBucket_meets (get_proc hP_cb "compactBucket")
    (emitVertPairs_meets (get_proc hP_cb "emitVertPairs"))
    (emitEdgePairs_meets (get_proc hP_cb "emitEdgePairs")) hadj
  have hwriteLid := writeLocalIds_meets (w := w) (get_proc hP_cb "writeLocalIds")
  have hemitPc := emitPieceGraph_meets (w := w) (get_proc hP_cb "emitPieceGraph")
  have hemitRep := emitReplacement_meets (w := w) (get_proc hP_cb "emitReplacement")
  have hodom := gfOdomNext_meets (w := w) (get_proc hP_tbl "gfOdomNext")
  have hfillPairs := gfFillPairs_meets (w := w) (get_proc hP_tbl "gfFillPairs")
  have hcopySlice25 : Meets w prog (idx "copySlice") ((copySliceSpec w).withCost fun x _ => 25 * x.2.2.2.2 + 20) :=
    meets_withCost_mono (fun x _ => by wr_omega) hcopySlice
  have hbuildC := gfBuildConstBuf_meets (w := w) (get_proc hP_tbl "gfBuildConstBuf")
  have hemitE := gfEmitEdgeSubsets_meets (w := w) (get_proc hP_tbl "gfEmitEdgeSubsets") hcopySlice25 hfill hodom
  have hgenRowStep := gfGenRowTableStep_meets (w := w) (get_proc hP_tbl "gfGenRowTableStep") hodom hbuildC hemitE
  have hgenRowRN := gfGenRowTableRN_meets (w := w) (get_proc hP_tbl "gfGenRowTableRN") hfill hfillPairs hgenRowStep
  have hgenRowTbl := gfGenRowTable_meets (w := w) (get_proc hP_tbl "gfGenRowTable") hgenRowRN
  exact ⟨hfill, hfill17, hcopy, hcopy18, hcopySlice, hpre, hadj, hcompPh1, hcompPh1F, hcompBuck,
    hwriteLid, hemitPc, hemitRep, hgenRowTbl, hodom, hfillPairs, genericFolioMod_meets hP_gf⟩

private structure RmTablePlaced (w : ℕ) (prog : Program) (idx : String → ℕ)
    (T_roc : ℕ × ℕ × ℕ → ℕ → ℕ) : Prop where
  hskipEnc : Meets w prog (idx "rm_skipEncLists") ((rmSkipEncListsSpec w).withCost fun x _ => rmSkipEncListsCost x.length)
  hrowIso : Meets w prog (idx "rm_rowIsoCheck") ((rowIsoCheckSpec w).withCost fun x _ => rowIsoCheckCost x.1 x.2.1 x.2.2)
  hskipSrc : Meets w prog (idx "rm_skipSrcEntry") ((skipSrcEntrySpec w).withCost fun ent _ => skipSrcEntryCost ent)
  htblHit : Meets w prog (idx "rm_tableLookupHit") ((tableLookupHitSpec w).withCost fun x _ =>
    tableLookupHitCost x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1)
  htblLu : Meets w prog (idx "rm_tableLookup") ((tableLookupSpec w).withCost fun x _ =>
    tableLookupCost x.1 x.2.1 x.2.2.1)
  hsolveRoc : Meets w prog (idx "rm_solveRowsOrClique")
    ((rmSolveRowsOrCliqueSpec w T_roc fun x => genericFolioBudConst x.1 x.2).withCost fun x _ =>
      rmSolveRowsOrCliqueCost T_roc (fun x => genericFolioBudConst x.1 x.2)
        x.2.1.length x.2.2.1 x.2.2.2.1 x.2.2.2.2.2.1 x.1.n x.1.size)
  hrealize : Meets w prog (idx "rm_realizeFromSrc") ((realizeFromSrcSpec w).withCost fun x _ =>
    realizeFromSrcCost x.2.1.length x.2.2.1 x.2.2.2.1 x.1.n x.1.m x.2.2.2.2.2.1)
  hfillEdgeMeta : Meets w prog (idx "rm_fillPieceEdgeMeta") ((fillPieceEdgeMetaSpec w).withCost fun x _ =>
    fillPieceEdgeMetaCost x.2.1.m)
  hcopyPorts : Meets w prog (idx "rm_copyMappedPorts") ((copyMappedPortsSpec w).withCost fun x _ =>
    copyMappedPortsCost (x.2.1 x.2.2.1).length)
  hcopyOrigV : Meets w prog (idx "rm_copyOrigVerts") ((copyOrigVertsSpec w).withCost fun x _ =>
    copyOrigVertsCost (x.2.1 x.2.2.2).length (x.2.2.1 x.2.2.2).length)
  hbuildX : Meets w prog (idx "rm_buildNamedX") ((buildNamedXSpec w).withCost fun x _ =>
    buildNamedXCost x.1.length)
  htrim : Meets w prog (idx "rm_trimBranchTree") ((trimBranchTreeSpec w).withCost fun x _ =>
    trimBranchTreeCost x.2.1.length x.2.2.length)

private lemma placed_table_and_realize {w : ℕ} {prog : Program} {idx : String → ℕ}
    {rocModelName rocValName lbName bmName ebName tcName : String}
    {T_roc : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hP : (rmInternalMod rocModelName rocValName lbName bmName ebName tcName).Placed prog idx)
    (hB : RmBasePlaced w prog idx)
    (hRocModel : Meets w prog (idx rocModelName) (rowsOrCliqueSpec w T_roc)) :
    RmTablePlaced w prog idx T_roc := by
  have hP_fn : fewerNamesBaseMod.Placed prog idx := placed_of_mem_rmInternalMods hP (List.mem_of_getElem? (i := 5) rfl)
  have hP_iso : rowIsoMod.Placed prog idx := placed_of_mem_rmInternalMods hP (List.mem_of_getElem? (i := 6) rfl)
  have hP_rm : rowModelMod.Placed prog idx := placed_of_mem_rmInternalMods hP (List.mem_of_getElem? (i := 7) rfl)
  have hP_rl : realizeMod.Placed prog idx := placed_of_mem_rmInternalMods hP (List.mem_of_getElem? (i := 8) rfl)
  have hP_tq : tableQueryMod.Placed prog idx := placed_of_mem_rmInternalMods hP (List.mem_of_getElem? (i := 9) rfl)
  have hP_gt : genericToTableMod.Placed prog idx := placed_of_mem_rmInternalMods hP (List.mem_of_getElem? (i := 10) rfl)
  have hP_cg : cliqueGroupMod.Placed prog idx := placed_of_mem_rmInternalMods hP (List.mem_of_getElem? (i := 11) rfl)
  have hP_clq : (rmCliqueMod rocModelName "genericFolio").Placed prog idx :=
    placed_of_mem_rmInternalMods hP (List.mem_of_getElem? (i := 12) rfl)
  have hP_rmrl : rmRealizeMod.Placed prog idx := placed_of_mem_rmInternalMods hP (List.mem_of_getElem? (i := 13) rfl)
  have hP_glue : glueAlgoMod.Placed prog idx := placed_of_mem_rmInternalMods hP (List.mem_of_getElem? (i := 14) rfl)
  have hP_trim : trimTreeMod.Placed prog idx := placed_of_mem_rmInternalMods hP (List.mem_of_getElem? (i := 15) rfl)
  -- fewerNamesBaseMod
  have hskipEnc := rmSkipEncLists_meets (w := w) (get_proc hP_fn "rm_skipEncLists")
  have hidxEnc := indexEncLists_meets (w := w) (get_proc hP_fn "rm_indexEncLists")
  have hemitPerm := emitPermEncLists_meets (get_proc hP_fn "rm_emitPermEncLists") hB.hcopy18
  have hfindEdge := findMatchingEdge_meets (w := w) (get_proc hP_fn "rm_findMatchingEdge")
  have hpull := pullbackWitness_meets (get_proc hP_fn "rm_pullbackWitness") hidxEnc hemitPerm hfindEdge
  -- rowIsoMod
  have hfillAdj := fillAdjMat_meets (get_proc hP_iso "rm_fillAdjMat") hB.hfill
  have hfillLbl := fillLabelOfName_meets (get_proc hP_iso "rm_fillLabelOfName") hB.hfill
  have hisoPerm := isRowIsoPerm_meets (w := w) (get_proc hP_iso "rm_isRowIsoPerm")
  have hrowIso := rowIsoCheck_meets (get_proc hP_iso "rm_rowIsoCheck") hB.hfill hfillAdj hfillLbl hisoPerm hB.hodom
  -- rowModelMod
  have hbrConn := branchConn_meets (get_proc hP_rm "rm_branchConn") hB.hfill hB.hcopy18
    (reachStep_meets (w := w) (get_proc hP_rm "rm_reachStep"))
  have hassM := assignIsModel_meets (get_proc hP_rm "rm_assignIsModel") hbrConn
    (hasEdgeBetween_meets (w := w) (get_proc hP_rm "rm_hasEdgeBetween"))
  have hrowHas := rowHasModel_meets (get_proc hP_rm "rm_rowHasModel") hB.hfill hfillLbl hassM hB.hodom
  -- realizeMod
  have hspecToRow := specToRow_meets (get_proc hP_rl "rm_specToRow") hB.hcopy18
  have hfillBits := fillGraphFromBits_meets (get_proc hP_rl "rm_fillGraphFromBits") hB.hfill
  have hemitBits := emitGraphFromBits_meets (w := w) (get_proc hP_rl "rm_emitGraphFromBits")
  have hscanTbl := scanRowTable_meets (get_proc hP_rl "rm_scanRowTable") hspecToRow hrowHas
  have hchkMat := checkGraphMatches_meets (get_proc hP_rl "rm_checkGraphMatches") hscanTbl
  have htryOrd := tryOrderN_meets (get_proc hP_rl "rm_tryOrderN")
    hB.hfill hB.hfillPairs hB.hodom hfillBits hchkMat hemitBits
  -- tableQueryMod
  have hskipSrc := skipSrcEntry_meets (get_proc hP_tq "rm_skipSrcEntry") hskipEnc
  have hscanSrc := scanRowInSrc_meets (get_proc hP_tq "rm_scanRowInSrc") hrowIso hskipSrc
  have htblHit := tableLookupHit_meets (get_proc hP_tq "rm_tableLookupHit") hskipEnc hpull
  have htblLu := tableLookup_meets (get_proc hP_tq "rm_tableLookup") hrowIso htblHit hskipSrc
  have hextVec := extractFolioVec_meets (get_proc hP_tq "rm_extractFolioVec") hspecToRow hscanSrc
  -- genericToTableMod
  have hinitX := initXIdx_meets (w := w) (get_proc hP_gt "rm_initXIdx")
  have hscanBr := scanChunkBranches_meets (get_proc hP_gt "rm_scanChunkBranches")
    (scanOneChunkBranch_meets (w := w) (get_proc hP_gt "rm_scanOneChunkBranch"))
  have hrecon := reconstructOneChunk_meets (get_proc hP_gt "rm_reconstructOneChunk")
    hscanBr hskipEnc (emitChunkEdges_meets (w := w) (get_proc hP_gt "rm_emitChunkEdges")) hB.hcopy18
  have hgtInit := genericToTableInit_meets (get_proc hP_gt "rm_genericToTableInit") hB.hfill hinitX
  have hgtDedup := genericToTableDedupAppend_meets (get_proc hP_gt "rm_genericToTableDedupAppend") hscanSrc
    (genericToTableAppend_meets (get_proc hP_gt "rm_genericToTableAppend") hB.hcopy18)
  have hgtLoop := genericToTableLoop_meets (get_proc hP_gt "rm_genericToTableLoop") hrecon hgtDedup
  have hgt := genericToTable_meets (get_proc hP_gt "rm_genericToTable") hgtInit hgtLoop
  -- cliqueGroupMod + rmCliqueMod
  have hgrpClq := groupClique_meets (get_proc hP_cg "rm_groupClique")
    (groupCliqueBranches_meets (get_proc hP_cg "rm_groupCliqueBranches") hB.hfill17
      (groupCliqueOneGroup_meets (get_proc hP_cg "rm_groupCliqueOneGroup")
        (dedupOneList_meets (w := w) (get_proc hP_cg "rm_dedupOneList"))))
    (groupCliqueEdges_meets (w := w) (get_proc hP_cg "rm_groupCliqueEdges"))
  have hclqRunGf := cliqueRunGf_meets (get_proc hP_clq "rm_cliqueRunGf") hgrpClq hB.hgenFolio
  have hclqPack := cliquePackTbl_meets (get_proc hP_clq "rm_cliquePackTbl")
    (cliqueGenTbl_meets (get_proc hP_clq "rm_cliqueGenTbl") hB.hgenRowTbl)
    (packToTblScrSz_meets (w := w) (get_proc hP_clq "rm_packToTblScrSz"))
    (packOutCap_meets (w := w) (get_proc hP_clq "rm_packOutCap")) hgt
  have hrunGenClq := runGenericCliqueToTable_meets (get_proc hP_clq "rm_runGenericCliqueToTable")
    hclqRunGf hclqPack
  have hsolveRoc := rmSolveRowsOrClique_meets (get_proc hP_clq "rm_solveRowsOrClique")
    hRocModel hrunGenClq
  -- rmRealizeMod
  have hrealize := realizeFromSrc_meets (get_proc hP_rmrl "rm_realizeFromSrc")
    (realizeSetup_meets (get_proc hP_rmrl "rm_realizeSetup")
      (realizeGenAndAdj_meets (get_proc hP_rmrl "rm_realizeGenAndAdj") hB.hgenRowTbl
        (buildNamedAdjMat_meets (get_proc hP_rmrl "rm_buildNamedAdjMat") hB.hfill17 hinitX
          (buildNamedAdjEdges_meets (w := w) (get_proc hP_rmrl "rm_buildNamedAdjEdges"))))
      (realizeFillVec_meets (get_proc hP_rmrl "rm_realizeFillVec") hB.hfill17 hextVec))
    (findRealizingGraphBump_meets (get_proc hP_rmrl "rm_findRealizingGraphBump") htryOrd)
  -- glueAlgoMod + trimTreeMod
  have hfillEdgeMeta := fillPieceEdgeMeta_meets (w := w) (get_proc hP_glue "rm_fillPieceEdgeMeta")
  have hcopyPorts := copyMappedPorts_meets (w := w) (get_proc hP_glue "rm_copyMappedPorts")
  have hcopyOrigV := copyOrigVerts_meets (get_proc hP_glue "rm_copyOrigVerts") hB.hcopy
  have hbuildX := buildNamedX_meets (w := w) (get_proc hP_glue "rm_buildNamedX")
  have htrim := trimBranchTree_meets (get_proc hP_trim "rm_trimBranchTree")
    (markVIdx_meets (w := w) (get_proc hP_trim "rm_markVIdx"))
    (clearVIdx_meets (w := w) (get_proc hP_trim "rm_clearVIdx"))
    (countLocalDeg_meets (get_proc hP_trim "rm_countLocalDeg") hB.hfill)
    (prefixSumLocalOff_meets (w := w) (get_proc hP_trim "rm_prefixSumLocalOff"))
    (scatterLocalCSR_meets (w := w) (get_proc hP_trim "rm_scatterLocalCSR"))
    (bfsSpanningTree_meets (get_proc hP_trim "rm_bfsSpanningTree") hB.hfill
      (bfsSpanScan_meets (w := w) (get_proc hP_trim "rm_bfsSpanScan")))
  exact ⟨hskipEnc, hrowIso, hskipSrc, htblHit, htblLu, hsolveRoc, hrealize,
    hfillEdgeMeta, hcopyPorts, hcopyOrigV, hbuildX, htrim⟩

private lemma placed_lift_local {w : ℕ} {prog : Program} {idx : String → ℕ}
    {rocModelName rocValName lbName bmName ebName tcName : String}
    (hP : (rmInternalMod rocModelName rocValName lbName bmName ebName tcName).Placed prog idx)
    (hB : RmBasePlaced w prog idx) :
    Meets w prog (idx "rm_extractLocalRow") ((extractLocalRowSpec w).withCost fun x _ =>
      extractLocalRowDecompCost x.1 x.2.1 x.2.2.2.2.1.length x.2.2.2.2.2.length) := by
  have hP_ld : liftLocalDecompMod.Placed prog idx := placed_of_mem_rmInternalMods hP (List.mem_of_getElem? (i := 16) rfl)
  exact extractLocalRowDecomp_meets (get_proc hP_ld "rm_extractLocalRow")
    (extractLocalRowPhase1_meets (get_proc hP_ld "rm_extractLocalRowP1")
      (buildTrMat_meets (get_proc hP_ld "rm_buildTrMat") hB.hfill)
      (findLocalParts_meets (get_proc hP_ld "rm_findLocalParts") hB.hfill
        (bfsMarkPart_meets (get_proc hP_ld "rm_bfsMarkPart")
          (bfsScanRow_meets (w := w) (get_proc hP_ld "rm_bfsScanRow"))))
      (collectPadPorts_meets (w := w) (get_proc hP_ld "rm_collectPadPorts")))
    (extractLocalRowPhase2_meets (get_proc hP_ld "rm_extractLocalRowP2")
      (emitLocalEdges_meets (get_proc hP_ld "rm_emitLocalEdges") hB.hfill)
      (emitLocalLabels_meets (get_proc hP_ld "rm_emitLocalLabels")
        (emitOnePartLabel_meets (w := w) (get_proc hP_ld "rm_emitOnePartLabel"))))

private structure RmLiftPartsPlaced (w : ℕ) (prog : Program) (idx : String → ℕ) : Prop where
  hcsr : Meets w prog (idx "rm_buildCSRFromBlock") ((buildCSRFromBlockSpec w).withCost fun x _ =>
    buildCSRFromBlockCost x.1 x.2.1.length)
  hp1 : Meets w prog (idx "rm_liftWitnessPhase1") ((liftWitnessPhase1Spec w).withCost fun x _ =>
    liftWitnessPhase1Cost x.1 x.2.2.1 x.2.2.2.1)
  honePiece : Meets w prog (idx "rm_liftOnePiece") ((liftOnePieceSpec w).withCost fun x _ =>
    let gl := x.1; let trFn := x.2.2.2.2.2.1; let jnFn := x.2.2.2.2.2.2.1
    let i := x.2.2.2.2.2.2.2.2.2.2.1
    liftOnePieceCostBound gl (trFn i).length (jnFn i).length i)

private lemma placed_lift_parts {w : ℕ} {prog : Program} {idx : String → ℕ}
    {rocModelName rocValName lbName bmName ebName tcName : String}
    {T_roc : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hP : (rmInternalMod rocModelName rocValName lbName bmName ebName tcName).Placed prog idx)
    (hB : RmBasePlaced w prog idx)
    (hT : RmTablePlaced w prog idx T_roc) :
    RmLiftPartsPlaced w prog idx := by
  have hextRow := placed_lift_local hP hB
  have hP_lm : liftMod.Placed prog idx := placed_of_mem_rmInternalMods hP (List.mem_of_getElem? (i := 17) rfl)
  have hmark := markUsed_meets (w := w) (get_proc hP_lm "rm_markUsed")
  have hpush := pushPair_meets (w := w) (get_proc hP_lm "rm_pushPair")
  have hpushV := pushVertPair_meets (get_proc hP_lm "rm_pushVertPair") hpush
  have hscanV := scanAllBranchVerts_meets (get_proc hP_lm "rm_scanAllBranchVerts")
    (scanOneBranchVerts_meets (get_proc hP_lm "rm_scanOneBranchVerts") hpushV hmark)
  have hscanT := scanAllBranchTrees_meets (get_proc hP_lm "rm_scanAllBranchTrees")
    (scanOneBranchTrees_meets (get_proc hP_lm "rm_scanOneBranchTrees") hmark hpush)
  have hscanJ := scanJoinEdges_meets (get_proc hP_lm "rm_scanJoinEdges") hmark hpush
  have hcsr := buildCSRFromBlock_meets (get_proc hP_lm "rm_buildCSRFromBlock") hB.hfill hB.hadj
  have hp1 := liftWitnessPhase1_meets (get_proc hP_lm "rm_liftWitnessPhase1")
    (liftPhase1Scan_meets (get_proc hP_lm "rm_liftPhase1Scan")
      (liftPhase1Init_meets (get_proc hP_lm "rm_liftPhase1Init") hB.hfill)
      hscanV hscanT hscanJ)
    hcsr
  have honeP1 := liftOnePieceP1_meets (get_proc hP_lm "rm_liftOnePieceP1")
    (liftOnePieceP1Prep_meets (get_proc hP_lm "rm_liftOnePieceP1Prep")
      (liftOnePieceP1FillBr_meets (get_proc hP_lm "rm_liftOnePieceP1FillBr")
        (fillBrOfLoc_meets (w := w) (get_proc hP_lm "rm_fillBrOfLoc")))
      (liftOnePieceP1ExtPairs_meets (get_proc hP_lm "rm_liftOnePieceP1ExtPairs")
        (extractLocalEdgePairs_meets (w := w) (get_proc hP_lm "rm_extractLocalEdgePairs"))
        (extractLocalJoinPairs_meets (w := w) (get_proc hP_lm "rm_extractLocalJoinPairs"))))
    (liftOnePieceP1RunExt_meets (get_proc hP_lm "rm_liftOnePieceP1RunExt") hextRow)
  have honeP2 := liftOnePieceP2_meets (get_proc hP_lm "rm_liftOnePieceP2")
    (liftOnePieceP2Lookup_meets (get_proc hP_lm "rm_liftOnePieceP2Lookup") hT.htblLu)
    (liftOnePieceP2BrTr_meets (get_proc hP_lm "rm_liftOnePieceP2BrTr") hT.hskipEnc
      (applyLocalBranches_meets (get_proc hP_lm "rm_applyLocalBranches")
        (applyOneLocalBranch_meets (get_proc hP_lm "rm_applyOneLocalBranch") hpushV))
      (applyLocalTrees_meets (get_proc hP_lm "rm_applyLocalTrees")
        (applyOneLocalTree_meets (get_proc hP_lm "rm_applyOneLocalTree") hpush)))
    (liftOnePieceP2Joins_meets (get_proc hP_lm "rm_liftOnePieceP2Joins")
      (applyLocalJoins_meets (get_proc hP_lm "rm_applyLocalJoins")
        (findEdgeIdx_meets (w := w) (get_proc hP_lm "rm_findEdgeIdx"))))
  have honePiece := liftOnePiece_meets (get_proc hP_lm "rm_liftOnePiece") honeP1 honeP2
  exact ⟨hcsr, hp1, honePiece⟩

private lemma placed_lift {w : ℕ} {prog : Program} {idx : String → ℕ}
    {rocModelName rocValName lbName bmName ebName tcName : String}
    {T_roc : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hP : (rmInternalMod rocModelName rocValName lbName bmName ebName tcName).Placed prog idx)
    (hB : RmBasePlaced w prog idx)
    (hT : RmTablePlaced w prog idx T_roc) :
    Meets w prog (idx "rm_liftFolioTable") ((liftFolioTableSpec w).withCost fun x _ =>
      liftFolioTableCost x.1 x.2.2.1 x.2.2.2.2.2.2.2.1) := by
  have hLP := placed_lift_parts hP hB hT
  have hP_lm : liftMod.Placed prog idx := placed_of_mem_rmInternalMods hP (List.mem_of_getElem? (i := 17) rfl)
  have hp2 := liftWitnessPhase2_meets (get_proc hP_lm "rm_liftWitnessPhase2")
    (liftUsedPiecesLoop_meets (get_proc hP_lm "rm_liftUsedPiecesLoop") hLP.honePiece)
    (liftWitnessPhase2Emit_meets (get_proc hP_lm "rm_liftWitnessPhase2Emit") hB.hfill hLP.hcsr
      (emitTrimmedWitness_meets (get_proc hP_lm "rm_emitTrimmedWitness")
        (emitEncListsFromCSR_meets (get_proc hP_lm "rm_emitEncListsFromCSR") hB.hcopy)
        (emitTrimmedTrees_meets (get_proc hP_lm "rm_emitTrimmedTrees") hT.htrim)
        hB.hcopy))
  have honeWit := liftOneWitness_meets (get_proc hP_lm "rm_liftOneWitness")
    (liftOneWitnessP1Wrap_meets (get_proc hP_lm "rm_liftOneWitnessP1Wrap") hLP.hp1)
    (liftOneWitnessP2Wrap_meets (get_proc hP_lm "rm_liftOneWitnessP2Wrap") hp2)
  exact liftFolioTable_meets (get_proc hP_lm "rm_liftFolioTable")
    (liftOneTableEntry_meets (get_proc hP_lm "rm_liftOneTableEntry") hT.hskipEnc hB.hcopy honeWit
      (skipWitness_meets (get_proc hP_lm "rm_skipWitness") hT.hskipEnc))

private lemma placed_val {w : ℕ} {prog : Program} {idx : String → ℕ}
    {rocModelName rocValName lbName bmName ebName tcName : String}
    {f : ℕ × ℕ → ℕ} {T_m tLb : ℕ → ℕ} {T_roc C_roc : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hf : ∀ (G : Graph) (X : List ℕ) (hnd : X.Nodup) (d : ℕ),
      G.IsValid → (∀ v ∈ X, v < G.n) →
      ∃ H : Graph, H.IsValid ∧ X.length ≤ H.n ∧ H.n ≤ f (X.length, d) ∧
        folioVia H X.toFinset (fun v => X.idxOf v) (injOn_idxOf_toFinset hnd) d = folio G X.toFinset d)
    (hroc_al : ∀ p N k, (T_roc p N : ℝ) ≤ (C_roc p k : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)))
    (hP : (rmInternalMod rocModelName rocValName lbName bmName ebName tcName).Placed prog idx)
    (hB : RmBasePlaced w prog idx)
    (hT : RmTablePlaced w prog idx T_roc)
    (hbm : Meets w prog (idx bmName) (rootedBoundSpec w (rmValOrderBound f) T_m))
    (hlb : Meets w prog (idx lbName) (linkedBagSpec w tLb))
    (hRocVal : Meets w prog (idx rocValName) (rowsOrCliqueValSpec w T_roc)) :
    Meets w prog (idx "rm_recVal")
      (rootedGraphSpec w (rmValOrderBound f) (rmValRecBudget (rmValOrderBound f) T_m tLb C_roc)) := by
  have hP_cv : (rmCompValMod "rm_recVal").Placed prog idx := placed_of_mem_rmInternalMods hP (List.mem_of_getElem? (i := 18) rfl)
  have hP_rv : (rmRecValMod bmName lbName rocValName).Placed prog idx := placed_of_mem_rmInternalMods hP (List.mem_of_getElem? (i := 20) rfl)
  have hbuildPc := rmValBuildPiece_meets (get_proc hP_cv "rm_valBuildPiece") hB.hwriteLid hB.hemitPc
    (fillRange_meets (w := w) (get_proc hP_cv "rm_fillRange"))
  have hupdMax := updateMax_meets (w := w) (get_proc hP_cv "rm_updateMax")
  have hmax2 := rmMax2_meets (w := w) (get_proc hP_rv "rm_max2")
  have hprep1 := rmValPrep1_meets (get_proc hP_rv "rm_valPrep1") hB.hcompPh1 hB.hcompBuck
  have hwhdr := rmValWriteHdr_meets (w := w) (get_proc hP_rv "rm_valWriteHdr")
  have hprep : ∀ M, Meets w prog (idx "rm_valPrep") (rmValPrepSpec w M) := fun M =>
    rmValPrep_meets (get_proc hP_rv "rm_valPrep") hprep1 hT.hbuildX
      (rmValPrep2_meets (get_proc hP_rv "rm_valPrep2") hB.hcopy hwhdr)
  have hrunLoop : ∀ a,
      Meets w prog (idx "rm_recVal")
        ((rootedGraphSpec w (rmValOrderBound f) (rmValRecBudget (rmValOrderBound f) T_m tLb C_roc)).below
          (fun x _ => x.2.1.length) a) →
      Meets w prog (idx "rm_valRunLoop")
        (rmValRunLoopSpec w a (rmValOrderBound f) (rmValRecBudget (rmValOrderBound f) T_m tLb C_roc)) :=
    fun a ih =>
      rmValRunLoop_meets (get_proc hP_rv "rm_valRunLoop")
        (rmValLoop_meets (get_proc hP_cv "rm_valLoop")
          (rmValOne_meets (get_proc hP_cv "rm_valOne") hbuildPc ih hB.hemitRep hupdMax))
  exact rmRecVal_meets hroc_al
    (get_proc hP_rv "rm_recVal") (get_proc hP_rv "rm_valStep") (get_proc hP_rv "rm_valStepTail")
    (rmValMaxBoundSq_meets (get_proc hP_rv "rm_valMaxBoundSq") hbm)
    hlb hprep hrunLoop
    (rmValSolve_meets hf (get_proc hP_rv "rm_valSolve") hmax2 hRocVal hT.hrealize)

private lemma placed_full_and_query {w : ℕ} {prog : Program} {idx : String → ℕ}
    {rocModelName rocValName lbName bmName ebName tcName : String}
    {f : ℕ × ℕ → ℕ} {T_eb T_tc tLb : ℕ → ℕ} {T_roc C_roc : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hf : ∀ (G : Graph) (X : List ℕ) (hnd : X.Nodup) (d : ℕ),
      G.IsValid → (∀ v ∈ X, v < G.n) →
      ∃ H : Graph, H.IsValid ∧ X.length ≤ H.n ∧ H.n ≤ f (X.length, d) ∧
        folioVia H X.toFinset (fun v => X.idxOf v) (injOn_idxOf_toFinset hnd) d = folio G X.toFinset d)
    (hroc_al : ∀ p N k, (T_roc p N : ℝ) ≤ (C_roc p k : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)))
    (hP : (rmInternalMod rocModelName rocValName lbName bmName ebName tcName).Placed prog idx)
    (hB : RmBasePlaced w prog idx)
    (hT : RmTablePlaced w prog idx T_roc)
    (hlift : Meets w prog (idx "rm_liftFolioTable") ((liftFolioTableSpec w).withCost fun x _ =>
      liftFolioTableCost x.1 x.2.2.1 x.2.2.2.2.2.2.2.1))
    (heb : Meets w prog (idx ebName) (rootedBoundSpec w (fun p => rmModMaxBound f p.unpair.1 p.unpair.2) T_eb))
    (htc : Meets w prog (idx tcName) (rootedBoundSpec w (fun p => rmModTblCapConst p.unpair.1 p.unpair.2) T_tc))
    (hlb : Meets w prog (idx lbName) (linkedBagSpec w tLb)) :
    let T_full := rmFullRecBudget f (fun x => genericFolioBudConst x.1 x.2) T_eb T_tc tLb C_roc
    Meets w prog (idx "rm_recFull") (rootedFolioSpec w T_full) ∧
    Meets w prog (idx "rm_queryMain") (rootedQuerySpec w (rmQueryBudget T_full)) := by
  intro T_full
  have hP_cv : (rmCompValMod "rm_recVal").Placed prog idx := placed_of_mem_rmInternalMods hP (List.mem_of_getElem? (i := 18) rfl)
  have hP_cm : (rmCompModelMod "rm_recFull").Placed prog idx := placed_of_mem_rmInternalMods hP (List.mem_of_getElem? (i := 19) rfl)
  have hP_rv : (rmRecValMod bmName lbName rocValName).Placed prog idx := placed_of_mem_rmInternalMods hP (List.mem_of_getElem? (i := 20) rfl)
  have hP_rf : (rmRecFullMod ebName tcName lbName).Placed prog idx := placed_of_mem_rmInternalMods hP (List.mem_of_getElem? (i := 21) rfl)
  have hP_q : (rmQueryMod "rm_recFull").Placed prog idx := placed_of_mem_rmInternalMods hP (List.mem_of_getElem? (i := 22) rfl)
  have hmax20 := rmMax2_meets (w := w) (get_proc hP_rv "rm_max2")
  have hmax25 := meets_withCost_mono (fun _ _ => by wr_omega : ∀ _ _, 20 ≤ 25) hmax20
  have hmax30 := meets_withCost_mono (fun _ _ => by wr_omega : ∀ _ _, 20 ≤ 30) hmax20
  have hbuildPc := rmValBuildPiece_meets (get_proc hP_cv "rm_valBuildPiece") hB.hwriteLid hB.hemitPc
    (fillRange_meets (w := w) (get_proc hP_cv "rm_fillRange"))
  have hupdMax := updateMax_meets (w := w) (get_proc hP_cv "rm_updateMax")
  have hbase := rmFullBase_meets (f := f) (C_gf := fun x => genericFolioBudConst x.1 x.2)
    (T_eb := T_eb) (T_tc := T_tc) (tLb := tLb) hroc_al
    (get_proc hP_rf "rm_fullBase") hmax30 hT.hsolveRoc
  have hevalBds := rmFullEvalBounds_meets (get_proc hP_rf "rm_fullEvalBounds")
    (cePairNum_meets (w := w) (get_proc hP_rf "rm_fullPairNum")) heb htc
  have hprep := rmFullPrep_meets (get_proc hP_rf "rm_fullPrep")
    (rmFullPrep1_meets (get_proc hP_rf "rm_fullPrep1") hB.hcompPh1F hB.hcompBuck) hT.hbuildX
    (rmFullPrep2_meets (get_proc hP_rf "rm_fullPrep2")
      (rmFullPrep2A_meets (get_proc hP_rf "rm_fullPrep2A")
        (rmFullWriteArrs1_meets (w := w) (get_proc hP_rf "rm_fullWriteArrs1"))
        (rmFullWriteArrs2_meets (w := w) (get_proc hP_rf "rm_fullWriteArrs2")))
      (rmFullPrep2DoCopies_meets (get_proc hP_rf "rm_fullPrep2DoCopies") hB.hcopy))
  have hloop : ∀ a,
      Meets w prog (idx "rm_recFull") ((rootedFolioSpec w T_full).below (fun x _ => x.2.2.1.length) a) →
      Meets w prog (idx "rm_modLoop") (rmModLoopSpec w a f T_full) := fun a ih =>
    rmModLoop_meets (get_proc hP_cm "rm_modLoop")
      (rmModOne_meets hf (get_proc hP_cm "rm_modOne")
        (rmModOneRec_meets (get_proc hP_cm "rm_modOneRec") hbuildPc ih hB.hcopy)
        (rmModOneReal_meets (get_proc hP_cm "rm_modOneReal") hT.hrealize)
        (fun M => rmModOneGlueA_meets (get_proc hP_cm "rm_modOneGlueA") hB.hemitRep hB.hfill hT.hfillEdgeMeta)
        (fun M => rmModOneGlueB_meets (get_proc hP_cm "rm_modOneGlueB") hT.hcopyPorts hT.hcopyOrigV hupdMax))
      (rmModLoopFinish_meets (w := w) (get_proc hP_cm "rm_modLoopFinish"))
  have hsolveJ := rmFullSolveJ_meets (get_proc hP_rf "rm_fullSolveJ") hmax25 hT.hsolveRoc
  have hliftWrap := rmFullLiftWrap_meets (get_proc hP_rf "rm_fullLiftWrap")
    (rmFullLiftSizes_meets (get_proc hP_rf "rm_fullLiftSizes")
      (rmFullLiftSizes1_meets (get_proc hP_rf "rm_fullLiftSizes1") hmax25))
    (rmFullLiftRun_meets (get_proc hP_rf "rm_fullLiftRun") hlift)
  have hrecFull : Meets w prog (idx "rm_recFull") (rootedFolioSpec w T_full) :=
    rmRecFull_meets hroc_al
      (get_proc hP_rf "rm_recFull") (get_proc hP_rf "rm_fullStep")
      (get_proc hP_rf "rm_fullStepTail1") (get_proc hP_rf "rm_fullStepTail")
      hbase hevalBds hlb hprep hloop hsolveJ hliftWrap
  have hquery : Meets w prog (idx "rm_queryMain") (rootedQuerySpec w (rmQueryBudget T_full)) :=
    rmQuery_meets (rmFullRecBudget_mono_N f (fun x => genericFolioBudConst x.1 x.2) T_eb T_tc tLb C_roc)
      (get_proc hP_q "rm_queryMain") hrecFull
      (rmQueryRunScan_meets (get_proc hP_q "rm_queryRunScan")
        (rmQueryScan_meets (get_proc hP_q "rm_queryScan")
          (rmQueryCheckOneRow_meets (get_proc hP_q "rm_queryCheckOneRow")
            (rmQueryCheckOneRowLoop_meets (get_proc hP_q "rm_queryCheckOneRowLoop") hT.hrowIso hT.hskipSrc
              (rmQueryEmitHit_meets (get_proc hP_q "rm_queryEmitHit") hT.hskipSrc hB.hcopy18 hT.htblHit)))
          hT.hskipSrc))
  exact ⟨hrecFull, hquery⟩

/-! ## Section 4: Main theorem (`rootedMinorContract_of_contracts`) -/

private lemma prefix_inj (pfx : String) : Function.Injective (fun s : String => pfx ++ s) := by
  intro a b h
  have := congrArg String.toList h
  simp only [String.toList_append] at this
  exact String.ext (List.append_cancel_left this)

private lemma take4_ext (tag : String) (s : String) (h : tag.toList.take 4 = ['e', 'x', 't', '_']) :
    (tag ++ s).toList.take 4 = ['e', 'x', 't', '_'] := by
  have hlen : 4 ≤ tag.toList.length := by
    by_contra hlt
    have := congrArg List.length h
    simp [List.length_take] at this
    wr_omega
  rw [String.toList_append, List.take_append_of_le_length hlen, h]

private lemma take8_pfx (tag : String) (s : String) (hlen : tag.toList.length = 8) :
    (tag ++ s).toList.take 8 = tag.toList := by
  rw [String.toList_append, List.take_append_of_le_length (by wr_omega), List.take_of_length_le (by wr_omega)]

/-- **Lemma 14.1 (`RootedMinor`), full Word-RAM module contract:**
assuming `RowsOrCliqueContract` (the rows-or-clique step of Lemma 14.1), `LeanContract` (`[Lean]`),
and `KPSLemma613Statement` (`[KPS, Lemma 6.13]`), there is ONE deterministic `Module String`
satisfying all five obligations of `RootedMinorContract` (requests (i), (ii), (iii), runtime bound
evaluator for `m`, and two-parameter small-input threshold tester) in deterministic `AlmostLinear`
time. -/
theorem rootedMinorContract_of_contracts
    (hRoc : RowsOrCliqueContract) (hLean : LeanContract) (hKPS : KPSLemma613Statement) :
    RootedMinorContract := by
  -- 1. Unpack external contracts
  obtain ⟨T_roc, _, _, _, _, hT_roc_al, _, _, _,
    modRoc, rocModelEntry, rocValEntry, _, hRocNoRand, hRocNodup, _, _, _, hRocMeets⟩ := hRoc
  obtain ⟨C_roc, hC_roc_comp, hroc_al⟩ := hT_roc_al
  obtain ⟨tLb, htLb_comp, modLb, lbEntry, hLbNoRand, hLbNodup, _, hLbMeets⟩ := lemma_8_2_a_algo hLean
  obtain ⟨f, hf_comp, hf⟩ := hKPS
  -- 2. Compile runtime evaluators for `m`, `rmModMaxBound f`, and `rmModTblCapConst`
  let m : ℕ → ℕ := rmValOrderBound f
  have hm_comp : Computable m := computable_rmValOrderBound hf_comp
  obtain ⟨T_m, hTm_comp, modBm, bmEntry, hBmNoRand, hBmNodup, hBmMem, hBmMeets⟩ :=
    codeEval_boundEntry hm_comp
  have heb_comp : Computable (fun p : ℕ => rmModMaxBound f p.unpair.1 p.unpair.2) :=
    (computable_rmModMaxBound hf_comp).comp Computable.unpair
  obtain ⟨T_eb, hTeb_comp, modEb, ebEntry, hEbNoRand, hEbNodup, _, hEbMeets⟩ :=
    codeEval_boundEntry heb_comp
  have htc_comp : Computable (fun p : ℕ => rmModTblCapConst p.unpair.1 p.unpair.2) :=
    computable_rmModTblCapConst.comp Computable.unpair
  obtain ⟨T_tc, hTtc_comp, modTc, tcEntry, hTcNoRand, hTcNodup, _, hTcMeets⟩ :=
    codeEval_boundEntry htc_comp
  -- 3. Unified `AlmostLinear` budget `T` covering requests (i), (ii), and (iii)
  let T_val : ℕ × ℕ → ℕ → ℕ := rmValRecBudget m T_m tLb C_roc
  let T_full : ℕ × ℕ → ℕ → ℕ := rmFullRecBudget f (fun x => genericFolioBudConst x.1 x.2) T_eb T_tc tLb C_roc
  let T_query : ℕ × ℕ → ℕ → ℕ := rmQueryBudget T_full
  let T : ℕ × ℕ → ℕ → ℕ := fun p N => T_query p N + T_val (p.1, 0) N
  have hT_val_al : AlmostLinear T_val :=
    almostLinear_rmValRecBudget hm_comp hTm_comp htLb_comp hC_roc_comp
  have hT_full_al : AlmostLinear T_full :=
    almostLinear_rmFullRecBudget hf_comp computable_genericFolioBudConst hTeb_comp hTtc_comp htLb_comp hC_roc_comp
  have hT_query_al : AlmostLinear T_query := almostLinear_rmQueryBudget hT_full_al
  have hT_al : AlmostLinear T :=
    AlmostLinear.add hT_query_al
      (AlmostLinear.comp_param (Computable.pair Computable.fst (Computable.const 0)) hT_val_al)
  have hT_full_le : ∀ a d N, T_full (a, d) N ≤ T (a, d) N := fun a d N => by
    dsimp only [T, T_query, rmQueryBudget]; wr_omega
  have hT_query_le : ∀ a d N, T_query (a, d) N ≤ T (a, d) N := fun a d N => Nat.le_add_right _ _
  have hT_val_le : ∀ a N, T_val (a, 0) N ≤ T (a, 0) N := fun a N => Nat.le_add_left _ _
  -- 4. Compile small-input threshold tester `fitsEntry` with `dSpace = 3`, `dFits = 5`
  obtain ⟨C_T, hCT_comp, hCT_cube⟩ := almostLinear_le_cube hT_al
  let θ_raw : ℕ × ℕ → ℕ := fun p => max (C_T p) (max (m p.1) (T_m p.1))
  have hθ_raw_comp : Computable θ_raw := by
    have hmax : ∀ {g₁ g₂ : ℕ × ℕ → ℕ}, Computable g₁ → Computable g₂ →
        Computable (fun x => max (g₁ x) (g₂ x)) := by
      intro g₁ g₂ hg₁ hg₂
      have : (fun x => max (g₁ x) (g₂ x)) = fun x => g₁ x + (g₂ x - g₁ x) := by funext x; wr_omega
      rw [this]; exact Primrec.nat_add.to_comp.comp hg₁ (Primrec.nat_sub.to_comp.comp hg₂ hg₁)
    exact hmax hCT_comp (hmax (hm_comp.comp Computable.fst) (hTm_comp.comp Computable.fst))
  obtain ⟨θ, dT, T_f, hθ_comp, hTf_al, hTf_poly, hθ_ge, modFt, fitsEntry, hFtNoRand, hFtNodup, hFtMem, hFtMeets⟩ :=
    codeEval_fitsEntry2 hθ_raw_comp
  have hθ_poly : ∀ a d N, θ (a, d) ≤ N →
      (∀ n ≤ N, T (a, d) n ≤ (N + 2) ^ 3) ∧ m a ≤ (N + 2) ^ 3 ∧ T_m a ≤ (N + 2) ^ 3 := by
    intro a d N hle
    have hraw : θ_raw (a, d) ≤ N := le_trans (hθ_ge (a, d)) hle
    have h1 : C_T (a, d) ≤ N := le_trans (le_max_left _ _) hraw
    have h2 : m a ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hraw)
    have h3 : T_m a ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hraw)
    have hN3 : N ≤ (N + 2) ^ 3 := by
      have : N + 2 ≤ (N + 2) ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) (N + 2)
      wr_omega
    exact ⟨hCT_cube (a, d) N h1, le_trans h2 hN3, le_trans h3 hN3⟩
  -- 5. Link `rmInternalMod` + 6 collision-free prefixed external modules
  let mInt := rmInternalMod
    ("ext_roc_" ++ rocModelEntry) ("ext_roc_" ++ rocValEntry)
    ("ext_lb__" ++ lbEntry) ("ext_bm__" ++ bmEntry)
    ("ext_eb__" ++ ebEntry) ("ext_tc__" ++ tcEntry)
  let mRoc := renameModule (fun s => "ext_roc_" ++ s) modRoc
  let mLb := renameModule (fun s => "ext_lb__" ++ s) modLb
  let mBm := renameModule (fun s => "ext_bm__" ++ s) modBm
  let mEb := renameModule (fun s => "ext_eb__" ++ s) modEb
  let mTc := renameModule (fun s => "ext_tc__" ++ s) modTc
  let mFt := renameModule (fun s => "ext_ft__" ++ s) modFt
  let modAll : Module String := ⟨linkProcs [mInt, mRoc, mLb, mBm, mEb, mTc, mFt]⟩
  have hAllNoRand : modAll.NoRand := by
    intro q hq idx
    simp only [modAll, linkProcs, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hq
    rcases hq with hq | hq | hq | hq | hq | hq | hq
    · exact rmInternalMod_noRand _ _ _ _ _ _ q hq idx
    · exact renameModule_noRand _ hRocNoRand q hq idx
    · exact renameModule_noRand _ hLbNoRand q hq idx
    · exact renameModule_noRand _ hBmNoRand q hq idx
    · exact renameModule_noRand _ hEbNoRand q hq idx
    · exact renameModule_noRand _ hTcNoRand q hq idx
    · exact renameModule_noRand _ hFtNoRand q hq idx
  have hAllNodup : modAll.names.Nodup := by
    have hnames : modAll.names =
        mInt.names ++ (mRoc.names ++ (mLb.names ++ (mBm.names ++ (mEb.names ++ (mTc.names ++ mFt.names))))) := by
      simp [modAll, Module.names, linkProcs, List.map_append]
    rw [hnames]
    have hdisj : ∀ {pfx₁ pfx₂ : String} {m₁ m₂ : Module String},
        pfx₁.toList.length = 8 → pfx₂.toList.length = 8 → pfx₁ ≠ pfx₂ →
        ∀ a ∈ (renameModule (fun s => pfx₁ ++ s) m₁).names,
        ∀ b ∈ (renameModule (fun s => pfx₂ ++ s) m₂).names, a ≠ b := by
      intro pfx₁ pfx₂ m₁ m₂ hl1 hl2 hne a ha b hb hab
      subst hab
      rw [renameModule_names, List.mem_map] at ha hb
      obtain ⟨s₁, _, rfl⟩ := ha
      obtain ⟨s₂, _, heq⟩ := hb
      have ht := congrArg (fun x : String => x.toList.take 8) heq
      rw [take8_pfx pfx₁ s₁ hl1, take8_pfx pfx₂ s₂ hl2] at ht
      exact hne (String.ext ht.symm)
    have hndInt : mInt.names.Nodup := rmInternalMod_names_nodup _ _ _ _ _ _
    have hndRoc : mRoc.names.Nodup := renameModule_names_nodup (prefix_inj _) hRocNodup
    have hndLb : mLb.names.Nodup := renameModule_names_nodup (prefix_inj _) hLbNodup
    have hndBm : mBm.names.Nodup := renameModule_names_nodup (prefix_inj _) hBmNodup
    have hndEb : mEb.names.Nodup := renameModule_names_nodup (prefix_inj _) hEbNodup
    have hndTc : mTc.names.Nodup := renameModule_names_nodup (prefix_inj _) hTcNodup
    have hndFt : mFt.names.Nodup := renameModule_names_nodup (prefix_inj _) hFtNodup
    have hTcFt : (mTc.names ++ mFt.names).Nodup :=
      List.nodup_append.mpr ⟨hndTc, hndFt, hdisj rfl rfl (by decide)⟩
    have hEbRest : (mEb.names ++ (mTc.names ++ mFt.names)).Nodup :=
      List.nodup_append.mpr ⟨hndEb, hTcFt, fun a ha b hb => by
        simp only [List.mem_append] at hb
        rcases hb with hb | hb
        · exact hdisj rfl rfl (by decide) a ha b hb
        · exact hdisj rfl rfl (by decide) a ha b hb⟩
    have hBmRest : (mBm.names ++ (mEb.names ++ (mTc.names ++ mFt.names))).Nodup :=
      List.nodup_append.mpr ⟨hndBm, hEbRest, fun a ha b hb => by
        simp only [List.mem_append] at hb
        rcases hb with hb | hb | hb
        · exact hdisj rfl rfl (by decide) a ha b hb
        · exact hdisj rfl rfl (by decide) a ha b hb
        · exact hdisj rfl rfl (by decide) a ha b hb⟩
    have hLbRest : (mLb.names ++ (mBm.names ++ (mEb.names ++ (mTc.names ++ mFt.names)))).Nodup :=
      List.nodup_append.mpr ⟨hndLb, hBmRest, fun a ha b hb => by
        simp only [List.mem_append] at hb
        rcases hb with hb | hb | hb | hb
        · exact hdisj rfl rfl (by decide) a ha b hb
        · exact hdisj rfl rfl (by decide) a ha b hb
        · exact hdisj rfl rfl (by decide) a ha b hb
        · exact hdisj rfl rfl (by decide) a ha b hb⟩
    have hRocRest : (mRoc.names ++ (mLb.names ++ (mBm.names ++ (mEb.names ++ (mTc.names ++ mFt.names))))).Nodup :=
      List.nodup_append.mpr ⟨hndRoc, hLbRest, fun a ha b hb => by
        simp only [List.mem_append] at hb
        rcases hb with hb | hb | hb | hb | hb
        · exact hdisj rfl rfl (by decide) a ha b hb
        · exact hdisj rfl rfl (by decide) a ha b hb
        · exact hdisj rfl rfl (by decide) a ha b hb
        · exact hdisj rfl rfl (by decide) a ha b hb
        · exact hdisj rfl rfl (by decide) a ha b hb⟩
    refine List.nodup_append.mpr ⟨hndInt, hRocRest, fun a ha b hb hab => ?_⟩
    subst hab
    have hnot := rmInternalMod_not_ext _ _ _ _ _ _ a ha
    simp only [List.mem_append] at hb
    rcases hb with hb | hb | hb | hb | hb | hb
    · rw [renameModule_names, List.mem_map] at hb; obtain ⟨s, _, rfl⟩ := hb; exact hnot (take4_ext _ s rfl)
    · rw [renameModule_names, List.mem_map] at hb; obtain ⟨s, _, rfl⟩ := hb; exact hnot (take4_ext _ s rfl)
    · rw [renameModule_names, List.mem_map] at hb; obtain ⟨s, _, rfl⟩ := hb; exact hnot (take4_ext _ s rfl)
    · rw [renameModule_names, List.mem_map] at hb; obtain ⟨s, _, rfl⟩ := hb; exact hnot (take4_ext _ s rfl)
    · rw [renameModule_names, List.mem_map] at hb; obtain ⟨s, _, rfl⟩ := hb; exact hnot (take4_ext _ s rfl)
    · rw [renameModule_names, List.mem_map] at hb; obtain ⟨s, _, rfl⟩ := hb; exact hnot (take4_ext _ s rfl)
  -- 6. Assemble the contract witness
  refine ⟨T, m, T_m, θ, 3, 5, dT, T_f, hT_al, hm_comp, hTm_comp, hθ_comp, hTf_al, hTf_poly, hθ_poly,
    modAll, "rm_recFull", "rm_queryMain", "rm_recVal", "ext_bm__" ++ bmEntry, "ext_ft__" ++ fitsEntry,
    hAllNoRand, hAllNodup, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hmem : "rm_recFull" ∈ mInt.names := by
      rw [rmInternalMod_names_eq, List.mem_append]; right; decide
    simp only [modAll, Module.names, linkProcs, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_append, List.mem_append]
    exact Or.inl hmem
  · have hmem : "rm_queryMain" ∈ mInt.names := by
      rw [rmInternalMod_names_eq, List.mem_append]; right; decide
    simp only [modAll, Module.names, linkProcs, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_append, List.mem_append]
    exact Or.inl hmem
  · have hmem : "rm_recVal" ∈ mInt.names := by
      rw [rmInternalMod_names_eq, List.mem_append]; right; decide
    simp only [modAll, Module.names, linkProcs, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_append, List.mem_append]
    exact Or.inl hmem
  · have hmem : "ext_bm__" ++ bmEntry ∈ mBm.names := by
      rw [renameModule_names]; exact List.mem_map.mpr ⟨bmEntry, hBmMem, rfl⟩
    simp only [modAll, Module.names, linkProcs, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_append, List.mem_append]
    exact Or.inr (Or.inr (Or.inr (Or.inl hmem)))
  · have hmem : "ext_ft__" ++ fitsEntry ∈ mFt.names := by
      rw [renameModule_names]; exact List.mem_map.mpr ⟨fitsEntry, hFtMem, rfl⟩
    simp only [modAll, Module.names, linkProcs, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_append, List.mem_append]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hmem)))))
  · intro w prog idx hP
    have hP_sub : ∀ mod' ∈ [mInt, mRoc, mLb, mBm, mEb, mTc, mFt], mod'.Placed prog idx :=
      fun mod' hm n b hq => hP n b (List.mem_flatMap.mpr ⟨mod', hm, hq⟩)
    have hP_int : mInt.Placed prog idx := hP_sub mInt (by simp)
    have hP_roc : modRoc.Placed prog (idx ∘ fun s => "ext_roc_" ++ s) :=
      placed_of_renameModule (hP_sub mRoc (by simp))
    have hP_lb : modLb.Placed prog (idx ∘ fun s => "ext_lb__" ++ s) :=
      placed_of_renameModule (hP_sub mLb (by simp))
    have hP_bm : modBm.Placed prog (idx ∘ fun s => "ext_bm__" ++ s) :=
      placed_of_renameModule (hP_sub mBm (by simp))
    have hP_eb : modEb.Placed prog (idx ∘ fun s => "ext_eb__" ++ s) :=
      placed_of_renameModule (hP_sub mEb (by simp))
    have hP_tc : modTc.Placed prog (idx ∘ fun s => "ext_tc__" ++ s) :=
      placed_of_renameModule (hP_sub mTc (by simp))
    have hP_ft : modFt.Placed prog (idx ∘ fun s => "ext_ft__" ++ s) :=
      placed_of_renameModule (hP_sub mFt (by simp))
    have hbm_m : Meets w prog (idx ("ext_bm__" ++ bmEntry)) (rootedBoundSpec w m T_m) :=
      hBmMeets w prog _ hP_bm
    have hft_m : Meets w prog (idx ("ext_ft__" ++ fitsEntry)) (thresholdFitsSpec2 w θ 5 T_f) :=
      hFtMeets w prog _ hP_ft
    by_cases hw1 : 1 < 2 ^ w
    · obtain ⟨hRocM, hRocV, _⟩ := hRocMeets w prog _ hP_roc
      have hlb_m := hLbMeets w prog _ hP_lb
      have heb_m := hEbMeets w prog _ hP_eb
      have htc_m := hTcMeets w prog _ hP_tc
      have hB := placed_base hw1 hP_int
      have hTab := placed_table_and_realize hP_int hB hRocM
      have hlift := placed_lift hP_int hB hTab
      have hval := placed_val hf hroc_al hP_int hB hTab hbm_m hlb_m hRocV
      obtain ⟨hfull, hqry⟩ := placed_full_and_query hf hroc_al hP_int hB hTab hlift heb_m htc_m hlb_m
      exact ⟨rootedFolioSpec_mono_budget hT_full_le hfull,
        rootedQuerySpec_mono_budget hT_query_le hqry,
        rootedGraphSpec_mono_budget hT_val_le hval,
        hbm_m, hft_m⟩
    · have hP_rf : (rmRecFullMod ("ext_eb__" ++ ebEntry) ("ext_tc__" ++ tcEntry) ("ext_lb__" ++ lbEntry)).Placed prog idx :=
        placed_of_mem_rmInternalMods hP_int (List.mem_of_getElem? (i := 21) rfl)
      have hP_q : (rmQueryMod "rm_recFull").Placed prog idx :=
        placed_of_mem_rmInternalMods hP_int (List.mem_of_getElem? (i := 22) rfl)
      have hP_rv : (rmRecValMod ("ext_bm__" ++ bmEntry) ("ext_lb__" ++ lbEntry) ("ext_roc_" ++ rocValEntry)).Placed prog idx :=
        placed_of_mem_rmInternalMods hP_int (List.mem_of_getElem? (i := 20) rfl)
      exact ⟨
        meets_rootedFolio_of_w0 hw1 (get_proc hP_rf "rm_recFull"),
        meets_rootedQuery_of_w0 hw1 (get_proc hP_q "rm_queryMain"),
        meets_rootedGraph_of_w0 hw1 (get_proc hP_rv "rm_recVal"),
        hbm_m, hft_m⟩

end MinorDecomp
