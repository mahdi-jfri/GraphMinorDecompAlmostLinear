module

public import MinorDecomp.Lean.LeanFits
import MinorDecomp.Wram.FastNames
import MinorDecomp.Wram.FastArithHook

/-!
# `LeanContract` from Main Lemmas 4.4, 4.5, 4.7 and 4.8

This file puts together the module of `LeanContract` and proves `leanContract_of_mainLemmas`.

* The module `leanMod` holds the module `thm12Mod` of Theorem 1.2 and three more procedures: the
  entry `leanEntry`, the tester `leanFits` and the capped power `forcingMulPow` that the tester
  calls.
* The rate of Theorem 1.2 is `thRT`, which is at most `leanRT c` with `c = thBc · thBE`
  (`thRT_le_closed`). So `ml41` meets its spec with the rate `leanRT c`, and the entry meets
  `leanSpec` with `C = leanC c` and `C' = leanCE` (`leanEntry_meets`).
* The tester meets `thresholdFitsSpec` with `θ = leanTheta c` (`leanFits_meets`). Since
  `C(h) + C' ≤ θ(h)` (`leanC_add_le_theta`), when `θ(h) ≤ N` the budget is
  `(C(h) + C') (N + 1) ≤ N (N + 1) ≤ (N + 2)²`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram MinorDecomp.SBDState

namespace MinorDecomp

/-! ## The module -/

/-- The three procedures added to `thm12Mod`: the entry, the tester and the capped power. -/
def leanEntryMod (cR : ℕ) : Module String :=
  ⟨[("leanEntry", fun idx => leanEntry (idx "thPow") (idx "ml41") cR),
    ("leanFits", fun idx => leanFits (idx "leanMulPow") cR),
    ("leanMulPow", fun _ => forcingMulPow)]⟩

/-- The constant `c = thBc · thBE` of the rate `leanRT c`. -/
def leanCR (c44 c45 c47 c48 : ℕ) : ℕ := thBc c44 c45 c47 c48 * thBE

/-- **The module of `LeanContract`.** It is `thm12Mod` with the procedures of `leanEntryMod`. -/
def leanMod (c44 c45 c47 c48 : ℕ) (m44 m45 m47 m48 : Module String) (e44 e45 e47 e48 : String) :
    Module String :=
  ⟨linkProcs [thm12Mod c44 c45 c47 c48 m44 m45 m47 m48 e44 e45 e47 e48,
    leanEntryMod (leanCR c44 c45 c47 c48)]⟩

private theorem leanMod_names (c44 c45 c47 c48 : ℕ) (m44 m45 m47 m48 : Module String)
    (e44 e45 e47 e48 : String) :
    (leanMod c44 c45 c47 c48 m44 m45 m47 m48 e44 e45 e47 e48).names =
      (thm12Mod c44 c45 c47 c48 m44 m45 m47 m48 e44 e45 e47 e48).names ++
        ["leanEntry", "leanFits", "leanMulPow"] := by
  simp [leanMod, leanEntryMod, Module.names, linkProcs]

private theorem leanEntryMod_names_fresh :
    ∀ s ∈ ["leanEntry", "leanFits", "leanMulPow"],
      s.toList.head?.all Char.isAlpha = true ∧ s ∉ thm12BaseNames := by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact ⟨by decide, by fast_names_not_mem⟩
  · exact ⟨by decide, by fast_names_not_mem⟩
  · exact ⟨by decide, by fast_names_not_mem⟩

theorem leanMod_names_nodup {c44 c45 c47 c48 : ℕ} {m44 m45 m47 m48 : Module String}
    {e44 e45 e47 e48 : String} (h44 : m44.names.Nodup) (h45 : m45.names.Nodup)
    (h47 : m47.names.Nodup) (h48 : m48.names.Nodup) :
    (leanMod c44 c45 c47 c48 m44 m45 m47 m48 e44 e45 e47 e48).names.Nodup := by
  rw [leanMod_names]
  refine List.nodup_append.mpr ⟨thm12Mod_names_nodup h44 h45 h47 h48, by decide,
    fun x hx y hy hxy => ?_⟩
  subst hxy
  obtain ⟨ha, hb⟩ := leanEntryMod_names_fresh x hy
  exact thm12Mod_not_mem ha hb hx

theorem leanEntryMod_noRand (cR : ℕ) : (leanEntryMod cR).NoRand := by
  unfold leanEntryMod
  wram_no_rand

theorem leanMod_noRand {c44 c45 c47 c48 : ℕ} {m44 m45 m47 m48 : Module String}
    {e44 e45 e47 e48 : String} (h44 : m44.NoRand) (h45 : m45.NoRand) (h47 : m47.NoRand)
    (h48 : m48.NoRand) : (leanMod c44 c45 c47 c48 m44 m45 m47 m48 e44 e45 e47 e48).NoRand := by
  intro q hq idx
  obtain ⟨m, hm, hqm⟩ := List.mem_flatMap.mp hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact thm12Mod_noRand h44 h45 h47 h48 q hqm idx
  · exact leanEntryMod_noRand _ q hqm idx

/-! ## The rate and the constants -/

theorem one_le_leanCR (c44 c45 c47 c48 : ℕ) : 1 ≤ leanCR c44 c45 c47 c48 := by
  unfold leanCR thBc thBE
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

/-- The rate of Theorem 1.2 is at most the closed form rate `leanRT c`. -/
theorem thRT_le_leanRT (c44 c45 c47 c48 k : ℕ) :
    thRT c44 c45 c47 c48 k ≤ leanRT (leanCR c44 c45 c47 c48) k := by
  refine (thRT_le_closed c44 c45 c47 c48 k).trans (le_of_eq ?_)
  unfold leanRT leanCR
  congr 1
  ring

private theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem primrec_E (cR : ℕ) :
    Primrec (fun h : ℕ => cR * ((h + 1) * (h + 1) * (h + 1))) := by
  have h1 : Primrec (fun h : ℕ => h + 1) := Primrec.nat_add.comp Primrec.id (Primrec.const 1)
  exact Primrec.nat_mul.comp (Primrec.const cR)
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp h1 h1) h1)

theorem computable_leanC (cR : ℕ) : Computable (leanC cR) := by
  have hRT : Primrec (leanRT cR) := primrec_pow.comp (Primrec.const 2) (primrec_E cR)
  have hcube : Primrec (fun h : ℕ => h * h * h) :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp Primrec.id Primrec.id) Primrec.id
  have hA : Primrec (fun h : ℕ => 128 * (h * h * h) * (100000 * h * (h + leanRT cR h))) :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 128) hcube)
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 100000) Primrec.id)
        (Primrec.nat_add.comp Primrec.id hRT))
  have hB : Primrec (fun h : ℕ => 20 * (cR * ((h + 1) * (h + 1) * (h + 1)))) :=
    Primrec.nat_mul.comp (Primrec.const 20) (primrec_E cR)
  exact (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp hA hB) Primrec.id)
    (Primrec.const 3000)).to_comp

private theorem primrec_leanF (cR : ℕ) : Primrec (leanF cR) :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (primrec_E cR)
    (Primrec.nat_mul.comp (Primrec.const 5) Primrec.id)) (Primrec.const 30)

theorem computable_leanTheta (cR : ℕ) : Computable (leanTheta cR) :=
  (primrec_pow.comp (Primrec.const 2) (primrec_leanF cR)).to_comp

theorem almostLinear_leanFitsCost (cR : ℕ) :
    AlmostLinear (fun (h : ℕ) (_ : ℕ) => leanFitsCost cR h) :=
  AlmostLinear.of_computable_const
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 50) (primrec_leanF cR))
      (Primrec.const 200)).to_comp

/-- Above the threshold, the budget is at most `(N + 2)²`. -/
theorem lean_budget_le (cR h N : ℕ) (hN : leanTheta cR h ≤ N) :
    leanC cR h * (N + 1) + leanCE * (N + 1) ≤ (N + 2) ^ 2 := by
  have hle := (leanC_add_le_theta cR h).trans hN
  calc leanC cR h * (N + 1) + leanCE * (N + 1) = (leanC cR h + leanCE) * (N + 1) := by ring
    _ ≤ N * (N + 1) := Nat.mul_le_mul_right _ hle
    _ ≤ (N + 2) ^ 2 := by wr_nlinarith

/-! ## `LeanContract` -/

/-- **The entry and the tester in every program that places `leanMod`.** -/
theorem leanMod_meets {c44 c45 c47 c48 : ℕ} {m44 m45 m47 m48 : Module String}
    {e44 e45 e47 e48 : String}
    (H44 : ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m44.Placed p idx →
      Meets w p (idx e44) ((ml44Spec w dwBound c44).withCost fun x _ => ml44Bound c44 x))
    (H45 : ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m45.Placed p idx →
      Meets w p (idx e45) ((ml45Spec w c45).withCost fun x _ => ml45Bound c45 x))
    (H47 : ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m47.Placed p idx →
      Meets w p (idx e47) ((ml47Spec w c47).withCost fun x _ => ml47Bound c47 x))
    (H48 : ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m48.Placed p idx →
      Meets w p (idx e48) ((ml48Spec w c48).withCost fun x _ => ml48Bound c48 x))
    {w : ℕ} {p : Program} {idx : String → ℕ}
    (h : (leanMod c44 c45 c47 c48 m44 m45 m47 m48 e44 e45 e47 e48).Placed p idx) :
    Meets w p (idx "leanEntry") (leanSpec w (leanC (leanCR c44 c45 c47 c48)) leanCE) ∧
    Meets w p (idx "leanFits") (thresholdFitsSpec w (leanTheta (leanCR c44 c45 c47 c48))
      (leanDFits (leanCR c44 c45 c47 c48)) fun h _ => leanFitsCost (leanCR c44 c45 c47 c48) h) := by
  have h12 : (thm12Mod c44 c45 c47 c48 m44 m45 m47 m48 e44 e45 e47 e48).Placed p idx :=
    fun n b hq => h n b (List.mem_flatMap.mpr ⟨_, by simp, hq⟩)
  have hE : (leanEntryMod (leanCR c44 c45 c47 c48)).Placed p idx :=
    fun n b hq => h n b (List.mem_flatMap.mpr ⟨_, by simp, hq⟩)
  have hth := thm12Mod_placed h12
    (m := thMod c44 c45 c47 c48 ("4:" ++ e44) ("5:" ++ e45) ("7:" ++ e47) ("8:" ++ e48))
    (by simp)
  have hpow := thPow_meets (w := w) (hth.get (n := "thPow") (by unfold thMod; wram_module_mem))
  have hc := one_le_leanCR c44 c45 c47 c48
  refine ⟨leanEntry_meets (hE.get (n := "leanEntry") (by unfold leanEntryMod; wram_module_mem))
      hc hpow fun hw => (thm12Mod_meets H44 H45 H47 H48 hw h12
        (thRT_le_leanRT c44 c45 c47 c48)).2,
    leanFits_meets (hE.get (n := "leanFits") (by unfold leanEntryMod; wram_module_mem)) hc
      (forcingMulPow_meets (hE.get (n := "leanMulPow")
        (by unfold leanEntryMod; wram_module_mem)))⟩

/-- **`LeanContract` from Main Lemmas 4.4, 4.5, 4.7 and 4.8** (Korhonen, Theorem 1.2). The
module is `leanMod`, the same for all `h`, with the entry `"leanEntry"` and the tester
`"leanFits"`. With `c = leanCR c44 c45 c47 c48`, the coefficient is `C = leanC c`, which is
`2^{O(h³)}`, the constant is `C' = leanCE = 1400`, the threshold is `θ = leanTheta c`, the
exponent is `d = 2`, the space exponent of the tester is `dFits = c + 10`, and the tester takes
`T_f(h, N) = 50 F(h) + 200` steps with `F(h) = c (h + 1)³ + 5h + 30`. -/
theorem leanContract_of_mainLemmas (H44 : MainLemma44 dwBound) (H45 : MainLemma45)
    (H47 : MainLemma47) (H48 : MainLemma48) : LeanContract := by
  obtain ⟨c44, m44, e44, r44, d44, _, H44⟩ := H44
  obtain ⟨c45, m45, e45, r45, d45, _, H45⟩ := H45
  obtain ⟨c47, m47, e47, r47, d47, _, H47⟩ := H47
  obtain ⟨c48, m48, e48, r48, d48, _, H48⟩ := H48
  refine ⟨leanC (leanCR c44 c45 c47 c48), leanCE, leanTheta (leanCR c44 c45 c47 c48), 2,
    leanDFits (leanCR c44 c45 c47 c48), leanDFits (leanCR c44 c45 c47 c48) + 8,
    fun h _ => leanFitsCost (leanCR c44 c45 c47 c48) h,
    computable_leanC _, computable_leanTheta _, almostLinear_leanFitsCost _,
    fun h N => leanFitsCost_le_fitsSpace _ h N,
    fun h N _ hN => lean_budget_le _ h N hN,
    leanMod c44 c45 c47 c48 m44 m45 m47 m48 e44 e45 e47 e48, "leanEntry", "leanFits",
    leanMod_noRand r44 r45 r47 r48, leanMod_names_nodup d44 d45 d47 d48, ?_, ?_,
    fun w p idx h => leanMod_meets H44 H45 H47 H48 h⟩
  · rw [leanMod_names]; simp
  · rw [leanMod_names]; simp

end MinorDecomp
