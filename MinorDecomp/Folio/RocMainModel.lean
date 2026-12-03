module

public import MinorDecomp.Folio.RocRootTracePass
public import MinorDecomp.Folio.RocEarlyClique

/-!
# Top-level model-mode entry, monotone budget envelope, and spec weakening (`RocMainModel`)

This file provides the final driver gluing the model-mode postorder pass (`rocPassModel`) with
early-clique binary-search recovery (`rocRecoverEarlyClique`) for **the rows-or-clique step of Lemma
14.1** ("Rows or a clique", Section 14) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026):

1. **Monotone almost-linear envelope (`rocMonoEnvelope`):** converts any `AlmostLinear` budget
   `T : α → ℕ → ℕ` into a pointwise larger, size-monotone `AlmostLinear` budget
   `rocMonoEnvelope T` (`le_rocMonoEnvelope`, `rocMonoEnvelope_mono`,
   `almostLinear_rocMonoEnvelope`).
2. **Budget monotonicity of the rows-or-clique specs:** `rowsOrCliqueValSpec_mono`,
   `rocPassModelSpec_mono`, and `rowsOrCliqueSpec_mono`.
3. **Computable polynomial threshold from `AlmostLinear`:** `almostLinear_exists_threshold3`
   produces a computable `θ₀ : ℕ × ℕ × ℕ → ℕ` such that `θ₀ (h, a, d) ≤ N → T (h, a, d) N ≤ (N + 2) ^ 3`.
4. **Top-level model-mode entry (`rocMainModel`, `rocMainModel_meets`, `rocMainTopMod`):** runs
   `rocPassModel`; if the returned tag is `0`, returns the root folio table directly; if the tag is
   `1`, invokes `rocRecoverEarlyClique` to emit `1 :: M.encode` for an explicit `K_h`-minor model
   `M` in `G`, meeting `rowsOrCliqueSpec w (rocMainModelBud T_p)`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-! ## Section 1: Monotone almost-linear envelope and polynomial threshold -/

/-- Size-monotone envelope `(Finset.range (N + 1)).sup (T p)` of a budget function `T`. -/
def rocMonoEnvelope {α : Type*} (T : α → ℕ → ℕ) (p : α) (N : ℕ) : ℕ :=
  (Finset.range (N + 1)).sup (T p)

theorem le_rocMonoEnvelope {α : Type*} (T : α → ℕ → ℕ) (p : α) (N : ℕ) :
    T p N ≤ rocMonoEnvelope T p N :=
  Finset.le_sup (f := T p) (Finset.mem_range.mpr (Nat.lt_succ_self N))

theorem rocMonoEnvelope_mono {α : Type*} (T : α → ℕ → ℕ) (p : α) {N₁ N₂ : ℕ}
    (h : N₁ ≤ N₂) : rocMonoEnvelope T p N₁ ≤ rocMonoEnvelope T p N₂ :=
  Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h))

theorem almostLinear_rocMonoEnvelope {α : Type*} [Primcodable α] {T : α → ℕ → ℕ}
    (hT : AlmostLinear T) : AlmostLinear (rocMonoEnvelope T) := by
  obtain ⟨C, hC, hb⟩ := hT
  refine ⟨C, hC, fun p N k => ?_⟩
  have hne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  obtain ⟨M, hM, hEq⟩ := Finset.exists_mem_eq_sup (Finset.range (N + 1)) hne (T p)
  have hMle : M ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
  rw [rocMonoEnvelope, hEq]
  refine le_trans (hb p M k) ?_
  have hexp : (0 : ℝ) ≤ 1 + 1 / ((k : ℝ) + 1) := by positivity
  have hbase : (0 : ℝ) ≤ (M : ℝ) + 2 := by positivity
  have hMN : (M : ℝ) + 2 ≤ (N : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hMle 2
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hbase hMN hexp) (Nat.cast_nonneg _)

/-- Every `AlmostLinear` 3-parameter budget `T` admits a computable threshold `θ₀` above which
`T (h, a, d) N ≤ (N + 2) ^ 3`. -/
theorem almostLinear_exists_threshold3 {T : ℕ × ℕ × ℕ → ℕ → ℕ} (hT : AlmostLinear T) :
    ∃ θ₀ : ℕ × ℕ × ℕ → ℕ, Computable θ₀ ∧
      ∀ h a d N, θ₀ (h, a, d) ≤ N → T (h, a, d) N ≤ (N + 2) ^ 3 := by
  obtain ⟨C, hC, hb⟩ := hT
  refine ⟨fun q => C q 0, hC.comp Computable.id (Computable.const 0),
    fun h a d N hN => ?_⟩
  have h1 := hb (h, a, d) N 0
  have hexp : (1 : ℝ) + 1 / ((0 : ℕ) + 1 : ℝ) = (2 : ℝ) := by norm_num
  rw [hexp] at h1
  have hrpow : ((N : ℝ) + 2) ^ (2 : ℝ) = ((N : ℝ) + 2) ^ (2 : ℕ) := Real.rpow_natCast _ 2
  rw [hrpow] at h1
  have hnat : T (h, a, d) N ≤ C (h, a, d) 0 * (N + 2) ^ 2 := by
    exact_mod_cast h1
  have hc_le : C (h, a, d) 0 ≤ N + 2 := le_trans hN (Nat.le_add_right N 2)
  calc T (h, a, d) N ≤ C (h, a, d) 0 * (N + 2) ^ 2 := hnat
    _ ≤ (N + 2) * (N + 2) ^ 2 := Nat.mul_le_mul_right _ hc_le
    _ = (N + 2) ^ 3 := by ring

/-! ## Section 2: Budget weakening for the rows-or-clique specs -/

theorem rowsOrCliqueValSpec_mono {w : ℕ} {p : Program} {f : ℕ}
    {T₁ T₂ : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hle : ∀ q N, T₁ q N ≤ T₂ q N)
    (hm : Meets w p f (rowsOrCliqueValSpec w T₁)) :
    Meets w p f (rowsOrCliqueValSpec w T₂) := by
  obtain ⟨body, hbody, htri⟩ := hm
  refine ⟨body, hbody, fun ⟨G, X, d, h, r⟩ args => ?_⟩
  have hd : T₁ (h, X.length, d) G.size ≤ T₂ (h, X.length, d) G.size := hle _ _
  let gap := T₂ (h, X.length, d) G.size - T₁ (h, X.length, d) G.size
  refine Tri.conseq (htri (G, X, d, h, gap + r) args) (fun ρ => ?_) (fun o ρ => ?_)
  · simp only [rowsOrCliqueValSpec, Assn.mul_iSup, Assn.iSup_mul]
    refine iSup_le fun g => iSup_le fun xPtr => iSup_le fun hp => ?_
    refine le_iSup_of_le g (le_iSup_of_le xPtr (le_iSup_of_le hp ?_))
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun hρ => Assn.pure_mul_le.mpr fun hpre => ?_
    have hpre' : args = [h, d, g, xPtr, X.length, hp] ∧
        2 ≤ h ∧ G.IsValid ∧ X.Nodup ∧ (∀ v ∈ X, v < G.n) ∧
        g + G.encode.length < 2 ^ w ∧ xPtr + X.length < 2 ^ w ∧
        hp + T₁ (h, X.length, d) G.size + (gap + r) < 2 ^ w :=
      ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.1, hpre.2.2.2.2.1,
        hpre.2.2.2.2.2.1, hpre.2.2.2.2.2.2.1, by dsimp only [gap]; wr_omega⟩
    rw [rt_pure_eq_one hρ, one_mul, rt_pure_eq_one hpre', one_mul,
      show T₂ (h, X.length, d) G.size + r = T₁ (h, X.length, d) G.size + (gap + r) by
        dsimp only [gap]; wr_omega,
      show (T₂ (h, X.length, d) G.size : ℤ) =
        (T₁ (h, X.length, d) G.size : ℤ) + (gap : ℤ) by dsimp only [gap]; wr_omega,
      Assn.credits_add]
    have hcr : $ (gap : ℤ) ≤ Assn.gc := Assn.credits_le_gc (Nat.cast_nonneg _)
    calc Assn.list g G.encode * (Assn.list xPtr X *
          (Assn.free hp (T₁ (h, X.length, d) G.size + (gap + r)) *
          ($ (T₁ (h, X.length, d) G.size : ℤ) * $ (gap : ℤ))))
        = (Assn.list g G.encode * (Assn.list xPtr X *
            (Assn.free hp (T₁ (h, X.length, d) G.size + (gap + r)) *
            $ (T₁ (h, X.length, d) G.size : ℤ)))) * $ (gap : ℤ) := by ac_rfl
      _ ≤ _ * Assn.gc := Assn.mul_le_mul_of_le le_rfl hcr
      _ = _ := by ac_rfl
  · simp only [rowsOrCliqueValSpec, Assn.iSup_mul]
    refine iSup_le fun g => iSup_le fun xPtr => iSup_le fun hp =>
      iSup_le fun outPtr => iSup_le fun out => ?_
    refine le_iSup_of_le g (le_iSup_of_le xPtr (le_iSup_of_le hp
      (le_iSup_of_le outPtr (le_iSup_of_le out ?_))))
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun hpost => ?_
    have hpost' : args = [h, d, g, xPtr, X.length, hp] ∧
        hp + 2 ≤ outPtr ∧ outPtr + out.length ≤ o.value ∧
        o.value ≤ hp + T₂ (h, X.length, d) G.size ∧
        IsRowsOrCliqueValAnswer G X d h out :=
      ⟨hpost.1, hpost.2.1, hpost.2.2.1, by wr_omega, hpost.2.2.2.2⟩
    rw [rt_pure_eq_one hpost', one_mul]
    have hfree : Assn.free o.value (gap + r) ≤ Assn.free o.value r * Assn.gc := by
      rw [Nat.add_comm gap r, Assn.free_add']
      exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _)
    gcongr

theorem rocPassModelSpec_mono {w : ℕ} {p : Program} {f : ℕ}
    {T₁ T₂ : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hle : ∀ q N, T₁ q N ≤ T₂ q N)
    (hm : Meets w p f (rocPassModelSpec w T₁)) :
    Meets w p f (rocPassModelSpec w T₂) := by
  obtain ⟨body, hbody, htri⟩ := hm
  refine ⟨body, hbody, fun ⟨G, X, d, h, r⟩ args => ?_⟩
  have hd : T₁ (h, X.length, d) G.size ≤ T₂ (h, X.length, d) G.size := hle _ _
  let gap := T₂ (h, X.length, d) G.size - T₁ (h, X.length, d) G.size
  refine Tri.conseq (htri (G, X, d, h, gap + r) args) (fun ρ => ?_) (fun o ρ => ?_)
  · simp only [rocPassModelSpec, Assn.mul_iSup, Assn.iSup_mul]
    refine iSup_le fun g => iSup_le fun xPtr => iSup_le fun hp => ?_
    refine le_iSup_of_le g (le_iSup_of_le xPtr (le_iSup_of_le hp ?_))
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun hρ => Assn.pure_mul_le.mpr fun hpre => ?_
    have hpre' : args = [h, d, g, xPtr, X.length, hp] ∧
        2 ≤ h ∧ G.IsValid ∧ X.Nodup ∧ (∀ v ∈ X, v < G.n) ∧
        g + G.encode.length < 2 ^ w ∧ xPtr + X.length < 2 ^ w ∧
        hp + T₁ (h, X.length, d) G.size + (gap + r) < 2 ^ w :=
      ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.1, hpre.2.2.2.2.1,
        hpre.2.2.2.2.2.1, hpre.2.2.2.2.2.2.1, by dsimp only [gap]; wr_omega⟩
    rw [rt_pure_eq_one hρ, one_mul, rt_pure_eq_one hpre', one_mul,
      show T₂ (h, X.length, d) G.size + r = T₁ (h, X.length, d) G.size + (gap + r) by
        dsimp only [gap]; wr_omega,
      show (T₂ (h, X.length, d) G.size : ℤ) =
        (T₁ (h, X.length, d) G.size : ℤ) + (gap : ℤ) by dsimp only [gap]; wr_omega,
      Assn.credits_add]
    have hcr : $ (gap : ℤ) ≤ Assn.gc := Assn.credits_le_gc (Nat.cast_nonneg _)
    calc Assn.list g G.encode * (Assn.list xPtr X *
          (Assn.free hp (T₁ (h, X.length, d) G.size + (gap + r)) *
          ($ (T₁ (h, X.length, d) G.size : ℤ) * $ (gap : ℤ))))
        = (Assn.list g G.encode * (Assn.list xPtr X *
            (Assn.free hp (T₁ (h, X.length, d) G.size + (gap + r)) *
            $ (T₁ (h, X.length, d) G.size : ℤ)))) * $ (gap : ℤ) := by ac_rfl
      _ ≤ _ * Assn.gc := Assn.mul_le_mul_of_le le_rfl hcr
      _ = _ := by ac_rfl
  · simp only [rocPassModelSpec, Assn.iSup_mul]
    refine iSup_le fun g => iSup_le fun xPtr => iSup_le fun hp =>
      iSup_le fun outPtr => iSup_le fun out => ?_
    refine le_iSup_of_le g (le_iSup_of_le xPtr (le_iSup_of_le hp
      (le_iSup_of_le outPtr (le_iSup_of_le out ?_))))
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun hpost => ?_
    have hpost' : args = [h, d, g, xPtr, X.length, hp] ∧
        hp + 2 ≤ outPtr ∧ outPtr + out.length ≤ o.value ∧
        o.value ≤ hp + T₂ (h, X.length, d) G.size ∧
        IsRowsOrCliquePassAnswer G X d h out :=
      ⟨hpost.1, hpost.2.1, hpost.2.2.1, by wr_omega, hpost.2.2.2.2⟩
    rw [rt_pure_eq_one hpost', one_mul]
    have hfree : Assn.free o.value (gap + r) ≤ Assn.free o.value r * Assn.gc := by
      rw [Nat.add_comm gap r, Assn.free_add']
      exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _)
    gcongr

/-! ## Section 3: Top-level model-mode driver (`rocMainModel`) -/

/-- Total budget (heap words and step credits) for `rocMainModel` from a unified pass budget `T_p`. -/
def rocMainModelBud (T_p : ℕ × ℕ × ℕ → ℕ → ℕ) (q : ℕ × ℕ × ℕ) (N : ℕ) : ℕ :=
  T_p q N + rocRecoverBud T_p q.1 N + 100

theorem almostLinear_rocMainModelBud {T_p : ℕ × ℕ × ℕ → ℕ → ℕ} (hT : AlmostLinear T_p) :
    AlmostLinear (rocMainModelBud T_p) :=
  AlmostLinear.add (AlmostLinear.add hT (almostLinear_rocRecoverBud hT)) (AlmostLinear.const 100)

/-- Top-level model-mode entry of the rows-or-clique step of Lemma 14.1 (`rowsOrCliqueSpec`): runs
`rocPassModel`; if the tag is `0`, returns the root folio table directly; if the tag is `1`, runs
`rocRecoverEarlyClique` in the remaining free heap `[end1, ...)` to emit `1 :: M.encode`, updates
`mem[hp..hp+1]`, and returns `end2`. -/
wram_def rocMainModel (passModelP recoverP : ℕ) (h, d, gPtr, xPtr, a, hp) {
  end1 := passModelP(h, d, gPtr, xPtr, a, hp)
  outPtr := mem[hp]
  tag := mem[outPtr]
  if tag == 0 {
    return end1
  } else {
    end2 := recoverP(h, gPtr, end1)
    outPtr2 := mem[end1]
    outLen2 := mem[end1 + 1]
    mem[hp] := outPtr2
    mem[hp + 1] := outLen2
    return end2
  }
}

theorem rocMainModel_meets {w : ℕ} {p : Program} {f passModelP recoverP : ℕ}
    {T_p : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hp : p.procs[f]? = some (rocMainModel passModelP recoverP))
    (hpass : Meets w p passModelP (rocPassModelSpec w T_p))
    (hrec : Meets w p recoverP (rocRecoverEarlyCliqueSpec w T_p)) :
    Meets w p f (rowsOrCliqueSpec w (rocMainModelBud T_p)) := by
  sep_enter ⟨G, X, d, h, r⟩ with hh2 hG hXnd hXlt hgW hxW hhpW
  wr_set passB := T_p (h, X.length, d) G.size
  wr_set recB := rocRecoverBud T_p h G.size
  wr_set bud := rocMainModelBud T_p (h, X.length, d) G.size
  have hbud_eq : bud = passB + recB + 100 := rfl
  have hfree0 : Assn.free hp_1 (bud + r) = Assn.free hp_1 (passB + (recB + 100 + r)) :=
    congrArg (Assn.free hp_1) (by wr_omega)
  sep_apply hfree0
  sep_step from (G, X, d, h, recB + 100 + r) -- end1 := passModelP(...)
  · have hout_lo : hp_1 + 2 ≤ outPtr := ‹_›
    have hout_hi : outPtr + out.length ≤ end1 := ‹_›
    have hend1_le : end1 ≤ hp_1 + passB := ‹_›
    have hans : IsRowsOrCliquePassAnswer G X d h out := ‹_›
    sep_step -- outPtr := mem[hp]
    rcases hans with ⟨entries, _, hout_eq, hfol⟩ | ⟨hout_eq, hKh⟩
    · -- Folio branch: `out = 0 :: encodeFolioTable entries`
      have hout_cons : Assn.list outPtr out =
          (outPtr ↦ 0) * Assn.list (outPtr + 1) (encodeFolioTable entries) := by
        rw [hout_eq]; exact Assn.list_cons _ _ _
      sep_apply hout_cons
      sep_step -- tag := mem[outPtr]
      sep_apply hout_cons.symm
      sep_step -- if tag == 0 (true branch; else pruned)
      have hdrop : Assn.free end1 (recB + 100 + r) ≤ Assn.free end1 r * Assn.gc := by
        rw [Nat.add_comm (recB + 100) r, Assn.free_add']
        exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _)
      sep_apply hdrop
      refine SE.ret (v := end1) (EvalsTo.reg _) rfl rfl ?_
      dsimp only [argRegs, Outcome.value, rowsOrCliqueSpec, Expr.size]
      refine rt_le_iSup5_gc g xPtr hp_1 outPtr out _ ?_
      have hpure : [h, d, g, xPtr, X.length, hp_1] = [h, d, g, xPtr, X.length, hp_1] ∧
          hp_1 + 2 ≤ outPtr ∧ outPtr + out.length ≤ end1 ∧
          end1 ≤ hp_1 + bud ∧ IsRowsOrCliqueAnswer G X d h out :=
        ⟨rfl, hout_lo, hout_hi, by wr_omega, Or.inl ⟨entries, hXnd, hout_eq, hfol⟩⟩
      rw [rt_pure_eq_one hpure, one_mul]
      simp only [List.prod_cons, List.prod_nil, mul_one]
      rw [mul_comm ($ _)]
      exact Assn.mul_le_mul_of_le (le_of_eq (by ac_rfl)) (Assn.credits_le_gc (by wr_omega))
    · -- Early clique branch: `out = [1]`, `(completeGraph h).HasMinor G`
      have hout_1 : Assn.list outPtr out = (outPtr ↦ 1) := by
        rw [hout_eq]; simp only [Assn.list_cons, Assn.list_nil, mul_one]
      sep_apply hout_1
      sep_step -- tag := mem[outPtr]
      sep_step -- if tag == 0 (false branch; true pruned)
      have hdrop : Assn.free end1 (recB + 100 + r) ≤ Assn.free end1 (recB + r) * Assn.gc := by
        rw [show recB + 100 + r = (recB + r) + 100 by wr_omega, Assn.free_add']
        exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _)
      sep_apply hdrop
      have hblk1 : Assn.block (hp_1 + 2) (outPtr - (hp_1 + 2)) * (outPtr ↦ 1) *
          Assn.block (outPtr + out.length) (end1 - (outPtr + out.length)) ≤
          Assn.block (hp_1 + 2) (end1 - (hp_1 + 2)) := by
        have hlen1 : out.length = 1 := by rw [hout_eq]; rfl
        have hpt1 : (outPtr ↦ 1) ≤ Assn.block outPtr 1 := by
          have : (outPtr ↦ 1) = Assn.list outPtr [1] := by
            simp only [Assn.list_cons, Assn.list_nil, mul_one]
          rw [this]; exact Assn.list_le_block rfl
        calc _ ≤ Assn.block (hp_1 + 2) (outPtr - (hp_1 + 2)) * Assn.block outPtr 1 *
              Assn.block (outPtr + out.length) (end1 - (outPtr + out.length)) := by gcongr
          _ = Assn.block (hp_1 + 2) (end1 - (hp_1 + 2)) := by
              have h1e : Assn.block outPtr 1 = Assn.block outPtr (outPtr + 1 - outPtr) := by congr 1; wr_omega
              rw [hlen1, h1e, rt_block_merge hout_lo (Nat.le_succ outPtr),
                rt_block_merge (by wr_omega) (by wr_omega)]
      sep_apply hblk1
      have hend1_recW : end1 + recB + r < 2 ^ w := by wr_omega
      sep_step from (G, h, r) -- end2 := recoverP(h, gPtr, end1)
      · have hout2_lo : end1 + 2 ≤ outPtr_1 := ‹_›
        have hout2_hi : outPtr_1 + (1 :: M.encode).length ≤ end2 := ‹_›
        have hend2_le : end2 ≤ end1 + recB := ‹_›
        have hM_ok : M.IsModel (completeGraph h) G := ‹_›
        sep_step -- outPtr2 := mem[end1]
        sep_step -- outLen2 := mem[end1 + 1]
        subst houtLen2
        sep_step -- mem[hp] := outPtr2
        sep_step -- mem[hp + 1] := outLen2
        have hblk2 : Assn.block (hp_1 + 2) (end1 - (hp_1 + 2)) *
            (end1 ↦ outPtr_1) * ((end1 + 1) ↦ (1 :: M.encode).length) *
            Assn.block (end1 + 2) (outPtr_1 - (end1 + 2)) ≤
            Assn.block (hp_1 + 2) (outPtr_1 - (hp_1 + 2)) := by
          have h2 : (end1 ↦ outPtr_1) * ((end1 + 1) ↦ (1 :: M.encode).length) ≤
              Assn.block end1 2 := by
            have : (end1 ↦ outPtr_1) * ((end1 + 1) ↦ (1 :: M.encode).length) =
                Assn.list end1 [outPtr_1, (1 :: M.encode).length] := by
              simp only [Assn.list_cons, Assn.list_nil, mul_one]
            rw [this]; exact Assn.list_le_block rfl
          calc _ = Assn.block (hp_1 + 2) (end1 - (hp_1 + 2)) *
                ((end1 ↦ outPtr_1) * ((end1 + 1) ↦ (1 :: M.encode).length)) *
                Assn.block (end1 + 2) (outPtr_1 - (end1 + 2)) := by ac_rfl
            _ ≤ Assn.block (hp_1 + 2) (end1 - (hp_1 + 2)) * Assn.block end1 2 *
                Assn.block (end1 + 2) (outPtr_1 - (end1 + 2)) := by gcongr
            _ = Assn.block (hp_1 + 2) (outPtr_1 - (hp_1 + 2)) := by
                have hle_e : hp_1 + 2 ≤ end1 := by wr_omega
                have h2e : Assn.block end1 2 = Assn.block end1 (end1 + 2 - end1) := by congr 1; wr_omega
                rw [h2e, rt_block_merge hle_e (by wr_omega), rt_block_merge (by wr_omega) hout2_lo]
        sep_apply hblk2
        refine SE.ret (v := end2) (EvalsTo.reg _) rfl rfl ?_
        dsimp only [argRegs, Outcome.value, rowsOrCliqueSpec, Expr.size]
        refine rt_le_iSup5_gc g xPtr hp_1 outPtr_1 (1 :: M.encode) _ ?_
        have hpure : [h, d, g, xPtr, X.length, hp_1] = [h, d, g, xPtr, X.length, hp_1] ∧
            hp_1 + 2 ≤ outPtr_1 ∧ outPtr_1 + (1 :: M.encode).length ≤ end2 ∧
            end2 ≤ hp_1 + bud ∧ IsRowsOrCliqueAnswer G X d h (1 :: M.encode) :=
          ⟨rfl, by wr_omega, hout2_hi, by wr_omega, Or.inr ⟨M, rfl, hM_ok⟩⟩
        rw [rt_pure_eq_one hpure, one_mul]
        simp only [List.prod_cons, List.prod_nil, mul_one]
        rw [mul_comm ($ _)]
        exact Assn.mul_le_mul_of_le (le_of_eq (by ac_rfl)) (Assn.credits_le_gc (by wr_omega))

/-- Deterministic 1-entry `Module String` for `rocMainModel`. -/
def rocMainTopMod : Module String := ⟨[
  ("rocMainModel", fun idx => rocMainModel (idx "rocPassModel") (idx "rocRecoverEarlyClique"))
]⟩

theorem rocMainTopMod_noRand : rocMainTopMod.NoRand := by
  unfold rocMainTopMod; wram_no_rand

end MinorDecomp
