module

public import MinorDecomp.Society.LiftAlgoFrame
public import MinorDecomp.Society.LiftAlgoCycle
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 2 (`t1Comp`) & Phase 3 (BFS 3, rotation, stack loop-erasure) Word-RAM procedures (Lemma 8.7)

This file implements and verifies the linear-time word-RAM procedures completing Phases 2 and 3 of
**Lemma 8.7 (Lifting through terminal partitions)** (Section 8) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026):

1. `lift_computeT1Comp`: computes the peeled vertex-rotation table `t1Comp[0..F-1]` matching
   `LiftInputData.t1CompLoop` in `O(F + 1)` amortized time (via injectivity of the rotation orbits
   of `σ = t1 ∘ t2` on `Fin F`, giving `∑ rotSteps ≤ F`).
2. `lift_findLabFlag`: locates a flag `f_in` carrying target encoded label `J.n + 1` in `O(F + 1)`.
3. `lift_markOnWAndRep`: builds `onW[0..nCap-1]` and `repFlag[0..nCap-1]` in `O(F + 1)`.
4. `lift_findStartOnOmega`: checks whether any society vertex `w ∈ Ω` lies in `onW`, and if so walks
   `R_cap.outer` to return `(v₀, z_in)` satisfying `IsBfsStart`, in `O(|Ω| + F + 1)`.
5. `lift_bfs3ScanVert` & `lift_bfs3Start`: when `Ω ∩ onW = ∅`, runs BFS 3 on `M_comp` using
   `repFlag` and `t1Comp ∘ t2` in `O(|Ω| + nCap + F + 1)` amortized time to find `(v₀, z_in)`
   satisfying `IsBfsStart`.
6. `lift_rotToReachIn`: rotates around `v₀` via `t1Comp ∘ t2` in `O(F + 1)` to match
   `LiftInputData.rotToReachInLoop`.
7. `lift_stackLoopErase`: runs the stack loop-erasure walk with `posV[0..nCap-1]` in `O(F + 1)`
   amortized time (potential `c₁ * rem + c₂ * (rem + top)`) to match
   `LiftInputData.stackLoopEraseAux` and produce `(C_D, D_algo)` satisfying `AlgoCycleValid`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep

@[expose] public section

/-! ## Section 1: `lift_computeT1Comp` (`O(F + 1)` amortized via bijection `σ = t1 ∘ t2`) -/

/-- Bounded rotation loop on list representations matching `LiftInputData.t1CompLoop`. -/
def t1CompLoopList (t1 t2 isCompE : List ℕ) : ℕ → ℕ → ℕ
  | 0, y => y
  | fuel + 1, y =>
    if isCompE.getD y 0 ≠ 0 then y
    else t1CompLoopList t1 t2 isCompE fuel (t1.getD (t2.getD y 0) 0)

/-- Number of `t1 ∘ t2` steps taken before hitting `isCompE ≠ 0` (capped at `fuel`). -/
def rotStepsAux (t1 t2 isCompE : List ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, y =>
    if isCompE.getD y 0 ≠ 0 then 0
    else 1 + rotStepsAux t1 t2 isCompE fuel (t1.getD (t2.getD y 0) 0)

/-- Number of inner `while` steps for flag `z` in `lift_computeT1Comp`. -/
def rotSteps (t1 t2 isCompE : List ℕ) (F z : ℕ) : ℕ :=
  if isCompE.getD z 0 ≠ 0 then rotStepsAux t1 t2 isCompE F (t1.getD z 0) else 0

/-- Pure entry of `t1Comp` at flag `z` after `lift_computeT1Comp`. -/
def t1CompEntry (t1 t2 isCompE t1C0 : List ℕ) (F z : ℕ) : ℕ :=
  if isCompE.getD z 0 ≠ 0 then t1CompLoopList t1 t2 isCompE F (t1.getD z 0) else t1C0.getD z 0

/-- Suffix sum of `rotSteps` from `z` to `F - 1` (potential for `lift_computeT1Comp`). -/
def rotStepsSuffix (t1 t2 isCompE : List ℕ) (F z : ℕ) : ℕ :=
  ((List.range (F - z)).map fun d => rotSteps t1 t2 isCompE F (z + d)).sum

theorem rotStepsSuffix_self (t1 t2 isCompE : List ℕ) (F : ℕ) :
    rotStepsSuffix t1 t2 isCompE F F = 0 := by
  simp [rotStepsSuffix]

theorem rotStepsSuffix_step (t1 t2 isCompE : List ℕ) (F z : ℕ) (hz : z < F) :
    rotStepsSuffix t1 t2 isCompE F z =
      rotSteps t1 t2 isCompE F z + rotStepsSuffix t1 t2 isCompE F (z + 1) := by
  unfold rotStepsSuffix
  have hsub : F - z = (F - (z + 1)) + 1 := by wr_omega
  rw [hsub, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
  simp only [Nat.add_zero, Function.comp_def]
  congr 1; congr 1; apply List.map_congr_left; intro d _; congr 1; wr_omega

theorem rotStepsAux_lt_of_hit (t1 t2 isCompE : List ℕ) :
    ∀ (k fuel y : ℕ), k < fuel →
      isCompE.getD ((fun x => t1.getD (t2.getD x 0) 0)^[k] y) 0 ≠ 0 →
      rotStepsAux t1 t2 isCompE fuel y ≤ k := by
  intro k; induction k with
  | zero =>
    intro fuel y hfuel hhit
    cases fuel with
    | zero => wr_omega
    | succ fuel' =>
      simp only [Function.iterate_zero_apply] at hhit
      unfold rotStepsAux; rw [ite_eq_left hhit]
  | succ k ih =>
    intro fuel y hfuel hhit
    cases fuel with
    | zero => wr_omega
    | succ fuel' =>
      unfold rotStepsAux
      split_ifs with h0
      · wr_omega
      · have hhit' : isCompE.getD ((fun x => t1.getD (t2.getD x 0) 0)^[k] (t1.getD (t2.getD y 0) 0)) 0 ≠ 0 := by
          rwa [← Function.iterate_succ_apply]
        have := ih fuel' (t1.getD (t2.getD y 0) 0) (by wr_omega) hhit'
        wr_omega

theorem rotStepsAux_spec (t1 t2 isCompE : List ℕ) :
    ∀ (fuel y : ℕ),
      (∀ i < rotStepsAux t1 t2 isCompE fuel y,
        isCompE.getD ((fun x => t1.getD (t2.getD x 0) 0)^[i] y) 0 = 0) ∧
      (rotStepsAux t1 t2 isCompE fuel y < fuel →
        isCompE.getD ((fun x => t1.getD (t2.getD x 0) 0)^[rotStepsAux t1 t2 isCompE fuel y] y) 0 ≠ 0) ∧
      t1CompLoopList t1 t2 isCompE fuel y =
        (fun x => t1.getD (t2.getD x 0) 0)^[rotStepsAux t1 t2 isCompE fuel y] y := by
  intro fuel; induction fuel with
  | zero =>
    intro y; exact ⟨fun _ hi => by simp [rotStepsAux] at hi, fun h => by simp [rotStepsAux] at h, rfl⟩
  | succ fuel' ih =>
    intro y
    by_cases h0 : isCompE.getD y 0 ≠ 0
    · unfold rotStepsAux t1CompLoopList; rw [ite_eq_left h0, ite_eq_left h0]
      exact ⟨fun _ hi => by wr_omega, fun _ => h0, rfl⟩
    · have h0' : isCompE.getD y 0 = 0 := by wr_omega
      obtain ⟨ih1, ih2, ih3⟩ := ih (t1.getD (t2.getD y 0) 0)
      have hr : rotStepsAux t1 t2 isCompE (fuel' + 1) y =
          1 + rotStepsAux t1 t2 isCompE fuel' (t1.getD (t2.getD y 0) 0) := by
        rw [show rotStepsAux t1 t2 isCompE (fuel' + 1) y =
          if isCompE.getD y 0 ≠ 0 then 0 else 1 + rotStepsAux t1 t2 isCompE fuel' (t1.getD (t2.getD y 0) 0) from rfl,
          ite_eq_right h0]
      have hl : t1CompLoopList t1 t2 isCompE (fuel' + 1) y =
          t1CompLoopList t1 t2 isCompE fuel' (t1.getD (t2.getD y 0) 0) := by
        rw [show t1CompLoopList t1 t2 isCompE (fuel' + 1) y =
          if isCompE.getD y 0 ≠ 0 then y else t1CompLoopList t1 t2 isCompE fuel' (t1.getD (t2.getD y 0) 0) from rfl,
          ite_eq_right h0]
      refine ⟨fun i hi => ?_, fun hlt => ?_, ?_⟩
      · cases i with
        | zero => exact h0'
        | succ i' =>
          rw [Function.iterate_succ_apply]
          exact ih1 i' (by wr_omega)
      · rw [hr, Nat.add_comm 1, Function.iterate_succ_apply]
        exact ih2 (by wr_omega)
      · rw [hl, hr, Nat.add_comm 1, Function.iterate_succ_apply]
        exact ih3

/-- Under involutions `t1, t2` on `0..F-1` and `t2`-invariance of `isCompE`, every kept flag `z`
returns to a kept flag in `< F` steps, and the total rotation steps across all `z < F` is `≤ F`. -/
theorem rotSteps_bounds {t1 t2 isCompE : List ℕ} {F : ℕ}
    (ht1 : ∀ x < F, t1.getD x 0 < F ∧ t1.getD (t1.getD x 0) 0 = x)
    (ht2 : ∀ x < F, t2.getD x 0 < F ∧ t2.getD (t2.getD x 0) 0 = x)
    (hce_t2 : ∀ x < F, isCompE.getD (t2.getD x 0) 0 ≠ 0 ↔ isCompE.getD x 0 ≠ 0) :
    (∀ z < F, isCompE.getD z 0 ≠ 0 → rotSteps t1 t2 isCompE F z < F) ∧
    rotStepsSuffix t1 t2 isCompE F 0 ≤ F := by
  let σ : Fin F → Fin F := fun x => ⟨t1.getD (t2.getD x.1 0) 0, (ht1 _ (ht2 x.1 x.2).1).1⟩
  have hσ_val : ∀ (n : ℕ) (x : Fin F), (σ^[n] x).1 = (fun y => t1.getD (t2.getD y 0) 0)^[n] x.1 := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg (fun y => t1.getD (t2.getD y 0) 0) (ih x)
  have hσ_inj : Function.Injective σ := by
    intro a b hab
    have h1 : t1.getD (t2.getD a.1 0) 0 = t1.getD (t2.getD b.1 0) 0 := congrArg Fin.val hab
    have h2 : t2.getD a.1 0 = t2.getD b.1 0 := by
      have := congrArg (fun y => t1.getD y 0) h1
      rwa [(ht1 _ (ht2 a.1 a.2).1).2, (ht1 _ (ht2 b.1 b.2).1).2] at this
    have h3 := congrArg (fun y => t2.getD y 0) h2
    rw [(ht2 a.1 a.2).2, (ht2 b.1 b.2).2] at h3
    exact Fin.ext h3
  have hσ_iter_inj : ∀ n, Function.Injective (σ^[n]) := fun n => hσ_inj.iterate n
  have hhit_lt : ∀ z (hz : z < F), isCompE.getD z 0 ≠ 0 → rotSteps t1 t2 isCompE F z < F := by
    intro z hz hkz
    -- Since `σ` is injective on `Fin F`, `t1 z` has orbit period `1 ≤ p ≤ F` under `σ`, so `σ^[p-1] (t1 z) = t2 z`!
    let y0 : Fin F := ⟨t1.getD z 0, (ht1 z hz).1⟩
    have hnotinj : ¬ Function.Injective (fun k : Fin (F + 1) => σ^[k.1] y0) := by
      intro hinj
      have := Fintype.card_le_of_injective _ hinj
      simp at this
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨a, b, hab, hne⟩ := hnotinj
    have hlt_ab : a.1 < b.1 ∨ b.1 < a.1 := by
      rcases Nat.lt_trichotomy a.1 b.1 with h | h | h
      · exact Or.inl h
      · exact (hne (Fin.ext h)).elim
      · exact Or.inr h
    have hex_per : ∃ p, 0 < p ∧ p ≤ F ∧ σ^[p] y0 = y0 := by
      rcases hlt_ab with hlt | hlt
      · refine ⟨b.1 - a.1, by wr_omega, by wr_omega, hσ_iter_inj a.1 ?_⟩
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt)]
        exact hab.symm
      · refine ⟨a.1 - b.1, by wr_omega, by wr_omega, hσ_iter_inj b.1 ?_⟩
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt)]
        exact hab
    obtain ⟨p, hp0, hpF, hper⟩ := hex_per
    have hprev : (σ^[p - 1] y0).1 = t2.getD z 0 := by
      have h1 : σ (σ^[p - 1] y0) = y0 := by
        rw [← Function.iterate_succ_apply' σ, show (p - 1).succ = p by wr_omega]; exact hper
      wr_set w := σ^[p - 1] y0
      have hw_lt : w.1 < F := w.2
      have ht2w_lt : t2.getD w.1 0 < F := (ht2 w.1 hw_lt).1
      have h2 := congrArg (fun x : Fin F => t1.getD x.1 0) h1
      dsimp only [σ, y0] at h2
      rw [(ht1 _ ht2w_lt).2, (ht1 z hz).2] at h2
      have h3 := congrArg (fun y => t2.getD y 0) h2
      rwa [(ht2 w.1 hw_lt).2] at h3
    have hhit : isCompE.getD ((fun y => t1.getD (t2.getD y 0) 0)^[p - 1] (t1.getD z 0)) 0 ≠ 0 := by
      rw [← hσ_val (p - 1) y0, hprev]; exact (hce_t2 z hz).mpr hkz
    unfold rotSteps; rw [ite_eq_left hkz]
    have hle := rotStepsAux_lt_of_hit t1 t2 isCompE (p - 1) F (t1.getD z 0) (by wr_omega) hhit
    wr_omega
  refine ⟨hhit_lt, ?_⟩
  -- Injectivity of `(z, i) ↦ σ^[i] (t1 z)` on `S = {(z, i) | z < F ∧ isCompE[z] ≠ 0 ∧ i < rotSteps z}` into `Fin F`:
  let S : Finset (ℕ × ℕ) :=
    (Finset.range F).biUnion fun z =>
      (Finset.range (rotSteps t1 t2 isCompE F z)).image fun i => (z, i)
  have hcard_S : S.card = rotStepsSuffix t1 t2 isCompE F 0 := by
    rw [Finset.card_biUnion]
    · simp only [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range]
      unfold rotStepsSuffix
      rw [Nat.sub_zero, ← List.sum_toFinset _ (List.nodup_range)]
      simp only [List.toFinset_range, Nat.zero_add]
    · intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hpa hpb
      simp only [Finset.mem_image, Finset.mem_range] at hpa hpb
      obtain ⟨_, _, rfl⟩ := hpa; obtain ⟨_, _, hEq⟩ := hpb
      exact hab (Prod.mk.inj hEq).1.symm
  have hF_cases : F = 0 ∨ 0 < F := Nat.eq_zero_or_pos F
  rcases hF_cases with rfl | hFpos
  · simp [rotStepsSuffix]
  · let g : ℕ × ℕ → Fin F := fun p =>
      if h : p.1 < F then σ^[p.2] ⟨t1.getD p.1 0, (ht1 p.1 h).1⟩ else ⟨0, hFpos⟩
    have hg_inj : Set.InjOn g (S : Set (ℕ × ℕ)) := by
      intro p1 hp1 p2 hp2 hEq
      simp only [Finset.mem_coe, S, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hp1 hp2
      obtain ⟨z1, hz1, i1, hi1, rfl⟩ := hp1
      obtain ⟨z2, hz2, i2, hi2, rfl⟩ := hp2
      have hk1 : isCompE.getD z1 0 ≠ 0 := by
        by_contra h0; unfold rotSteps at hi1; rw [ite_eq_right (fun h : isCompE.getD z1 0 ≠ 0 => h h0)] at hi1; wr_omega
      have hk2 : isCompE.getD z2 0 ≠ 0 := by
        by_contra h0; unfold rotSteps at hi2; rw [ite_eq_right (fun h : isCompE.getD z2 0 ≠ 0 => h h0)] at hi2; wr_omega
      simp only [g, hz1, hz2, ↓reduceDIte] at hEq
      have hcontra : ∀ (za zb ia ib : ℕ) (hza : za < F) (hzb : zb < F),
          isCompE.getD za 0 ≠ 0 → isCompE.getD zb 0 ≠ 0 →
          ia < rotSteps t1 t2 isCompE F za → ib < rotSteps t1 t2 isCompE F zb →
          ia < ib →
          σ^[ia] ⟨t1.getD za 0, (ht1 za hza).1⟩ = σ^[ib] ⟨t1.getD zb 0, (ht1 zb hzb).1⟩ → False := by
        intro za zb ia ib hza hzb hka hkb hia hib hlt heq
        have h1 : ⟨t1.getD za 0, (ht1 za hza).1⟩ = σ^[ib - ia] ⟨t1.getD zb 0, (ht1 zb hzb).1⟩ := by
          apply hσ_iter_inj ia
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt)]
          exact heq
        let j := ib - ia - 1
        have hj_lt : j < rotSteps t1 t2 isCompE F zb := by wr_omega
        have hstep : σ (σ^[j] ⟨t1.getD zb 0, (ht1 zb hzb).1⟩) = ⟨t1.getD za 0, (ht1 za hza).1⟩ := by
          rw [← Function.iterate_succ_apply' σ, show j.succ = ib - ia by wr_omega]; exact h1.symm
        wr_set w := σ^[j] ⟨t1.getD zb 0, (ht1 zb hzb).1⟩
        have hw_lt : w.1 < F := w.2
        have ht2w_lt : t2.getD w.1 0 < F := (ht2 w.1 hw_lt).1
        have hval := congrArg (fun x : Fin F => t1.getD x.1 0) hstep
        dsimp only [σ] at hval
        rw [(ht1 _ ht2w_lt).2, (ht1 za hza).2] at hval
        have hval2 := congrArg (fun y => t2.getD y 0) hval
        rw [(ht2 w.1 hw_lt).2] at hval2
        have hce_j : isCompE.getD w.1 0 ≠ 0 := by
          rw [hval2]; exact (hce_t2 za hza).mpr hka
        have hzero_j : isCompE.getD w.1 0 = 0 := by
          rw [hσ_val]
          unfold rotSteps at hj_lt; rw [ite_eq_left hkb] at hj_lt
          exact (rotStepsAux_spec t1 t2 isCompE F (t1.getD zb 0)).1 j hj_lt
        exact hce_j hzero_j
      have hi_eq : i1 = i2 := by
        rcases Nat.lt_trichotomy i1 i2 with h | h | h
        · exact (hcontra z1 z2 i1 i2 hz1 hz2 hk1 hk2 hi1 hi2 h hEq).elim
        · exact h
        · exact (hcontra z2 z1 i2 i1 hz2 hz1 hk2 hk1 hi2 hi1 h hEq.symm).elim
      subst hi_eq
      have ht1_eq := congrArg Fin.val (hσ_iter_inj i1 hEq)
      have hz_eq := congrArg (fun y => t1.getD y 0) ht1_eq
      rw [(ht1 z1 hz1).2, (ht1 z2 hz2).2] at hz_eq
      exact Prod.ext hz_eq rfl
    have hle := Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hg_inj
    rw [Finset.card_univ, Fintype.card_fin, hcard_S] at hle
    exact hle

/-- Compute `t1Comp[0..F-1]` in `O(F + 1)` amortized time. -/
wram_def lift_computeT1Comp (pT1, pT2, F, isCompE, t1Comp) {
  for z in 0 .. F {
    if mem[isCompE + z] {
      y := mem[pT1 + z]
      rem := F
      while rem {
        if mem[isCompE + y] {
          rem := 0
        } else {
          y := mem[pT1 + mem[pT2 + y]]
          rem := rem - 1
        }
      }
      mem[t1Comp + z] := y
    }
    y := 0
    rem := 0
  }
  return 0
}

def lift_computeT1CompSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (F, t1, t2, isCompE, t1C0) args =>
    ⨆ (pT1 : ℕ) (pT2 : ℕ) (pCE : ℕ) (pT1C : ℕ),
      ⌜args = [pT1, pT2, F, pCE, pT1C] ∧
        t1.length = F ∧ t2.length = F ∧ isCompE.length = F ∧ t1C0.length = F ∧
        (∀ x < F, t1.getD x 0 < F ∧ t1.getD (t1.getD x 0) 0 = x) ∧
        (∀ x < F, t2.getD x 0 < F ∧ t2.getD (t2.getD x 0) 0 = x) ∧
        (∀ x < F, isCompE.getD (t2.getD x 0) 0 ≠ 0 ↔ isCompE.getD x 0 ≠ 0) ∧
        pT1 + F < 2 ^ w ∧ pT2 + F < 2 ^ w ∧ pCE + F < 2 ^ w ∧ pT1C + F < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pT1 t1 * Assn.list pT2 t2 * Assn.list pCE isCompE * Assn.list pT1C t1C0
  post := fun (F, t1, t2, isCompE, t1C0) args _ =>
    ⨆ (pT1 : ℕ) (pT2 : ℕ) (pCE : ℕ) (pT1C : ℕ),
      ⌜args = [pT1, pT2, F, pCE, pT1C]⌝ *
      Assn.list pT1 t1 * Assn.list pT2 t2 * Assn.list pCE isCompE *
      Assn.list pT1C ((List.range F).map (t1CompEntry t1 t2 isCompE t1C0 F))

set_option maxHeartbeats 400000 in
theorem lift_computeT1Comp_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some lift_computeT1Comp) :
    Meets w prog f ((lift_computeT1CompSpec w).withCost fun x _ => 140 * x.1 + 40) := by
  sep_enter ⟨F, t1, t2, isCompE, t1C0⟩ with ht1l ht2l hcel hcl ht1 ht2 hce_t2 hfit1 hfit2 hfitCE hfitC hw1
  obtain ⟨hrot_lt, hsum_le⟩ := rotSteps_bounds ht1 ht2 hce_t2
  sep_for fun z =>
      ⟨[pT1, pT2, F, pCE, pT1C, z, 0, 0], z ≤ F,
       90 * (F - z) + 40 * rotStepsSuffix t1 t2 isCompE F z + 10,
       [Assn.list pT1 t1, Assn.list pT2 t2, Assn.list pCE isCompE,
        Assn.list pT1C ((List.range z).map (t1CompEntry t1 t2 isCompE t1C0 F) ++ t1C0.drop z)]⟩
  · have hpref_len : ((List.range z).map (t1CompEntry t1 t2 isCompE t1C0 F)).length = z := by simp
    have hsucc : (List.range (z + 1)).map (t1CompEntry t1 t2 isCompE t1C0 F) ++ t1C0.drop (z + 1) =
        (((List.range z).map (t1CompEntry t1 t2 isCompE t1C0 F) ++ t1C0.drop z).set z
          (t1CompEntry t1 t2 isCompE t1C0 F z)) := by
      rw [list_set_one_at (by wr_omega) hpref_len, List.range_succ, List.map_append, List.map_singleton]
    have hsuf := rotStepsSuffix_step t1 t2 isCompE F z hhi
    sep_step with hcez -- if mem[isCompE + z]
    · have hcez' : isCompE.getD z 0 ≠ 0 := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hcez
      have hK_lt : rotSteps t1 t2 isCompE F z < F := hrot_lt z hhi hcez'
      let K := rotStepsAux t1 t2 isCompE F (t1.getD z 0)
      have hK_eq : rotSteps t1 t2 isCompE F z = K := by unfold rotSteps; rw [ite_eq_left hcez']
      have hK_lt' : K < F := hK_eq ▸ hK_lt
      have hspec := rotStepsAux_spec t1 t2 isCompE F (t1.getD z 0)
      have hσ_lt : ∀ n, (fun x => t1.getD (t2.getD x 0) 0)^[n] (t1.getD z 0) < F := by
        intro n; induction n with
        | zero => exact (ht1 z hhi).1
        | succ n ihn =>
          rw [Function.iterate_succ_apply']
          exact (ht1 _ (ht2 _ ihn).1).1
      sep_step -- seq_assoc
      sep_step -- y := mem[pT1 + z]
      sep_step -- seq_assoc
      sep_step -- rem := F
      sep_step -- seq_assoc
      sep_while (fun (r : ℕ) =>
          let step := if r = 0 then K else K + 1 - r
          (⟨[pT1, pT2, F, pCE, pT1C, z,
            (fun x => t1.getD (t2.getD x 0) 0)^[step] (t1.getD z 0),
            if r = 0 then 0 else F - step],
           r ≤ K + 1,
           40 * r + 90 * (F - (z + 1)) + 40 * rotStepsSuffix t1 t2 isCompE F (z + 1) + 25,
           [Assn.list pT1 t1, Assn.list pT2 t2, Assn.list pCE isCompE,
            Assn.list pT1C ((List.range z).map (t1CompEntry t1 t2 isCompE t1C0 F) ++ t1C0.drop z)]⟩ : SInv))
        (fun r => r) from (K + 1) with r
      · have hr_ne0 : r ≠ 0 := by intro hr0; subst hr0; simp at hcond
        simp only [hr_ne0, ↓reduceIte] at hcond ⊢
        let step := K + 1 - r
        have hy_lt : (fun x => t1.getD (t2.getD x 0) 0)^[step] (t1.getD z 0) < F := hσ_lt step
        have hy_lt_ce : (fun x => t1.getD (t2.getD x 0) 0)^[step] (t1.getD z 0) < isCompE.length := by wr_omega
        have hy_lt_t2 : (fun x => t1.getD (t2.getD x 0) 0)^[step] (t1.getD z 0) < t2.length := by wr_omega
        sep_step with hcey
        · -- `isCompE[y] ≠ 0` → must have `step = K`, i.e., `r = 1`!
          have hr1 : r = 1 := by
            by_contra hne1
            have hltK : step < K := by wr_omega
            have h0 := hspec.1 step hltK
            rw [List.getD_eq_getElem isCompE 0 (by wr_omega)] at h0
            exact hcey h0
          subst hr1
          have hstepK : K + 1 - 1 = K := by wr_omega
          simp only [hstepK]
          sep_run
          sep_exists 0
        · -- `isCompE[y] = 0` → must have `step < K`, i.e., `r ≥ 2`!
          have hr2 : 2 ≤ r := by
            by_contra hlt2
            have hr1 : r = 1 := by wr_omega
            have hstepK : step = K := by wr_omega
            have hne := hspec.2.1 hK_lt'
            change isCompE.getD ((fun x => t1.getD (t2.getD x 0) 0)^[K] (t1.getD z 0)) 0 ≠ 0 at hne
            rw [← hstepK, List.getD_eq_getElem isCompE 0 (by wr_omega)] at hne
            exact hne hcey
          have hstep1 : K + 1 - (r - 1) = step + 1 := by wr_omega
          have hrm1_ne : r - 1 ≠ 0 := by wr_omega
          have ht2y_lt : t2[(fun x => t1.getD (t2.getD x 0) 0)^[step] (t1.getD z 0)]'(by wr_omega) < F := by
            rw [← List.getD_eq_getElem t2 0 (by wr_omega)]; exact (ht2 _ hy_lt).1
          have hy_next : t1[t2[(fun x => t1.getD (t2.getD x 0) 0)^[step] (t1.getD z 0)]'(by wr_omega)]'(by wr_omega) =
              (fun x => t1.getD (t2.getD x 0) 0)^[step + 1] (t1.getD z 0) := by
            rw [Function.iterate_succ_apply',
              ← List.getD_eq_getElem t1 0 (by wr_omega), ← List.getD_eq_getElem t2 0 (by wr_omega)]
          sep_run
          sep_exists (r - 1)
          · simp only [hrm1_ne, ↓reduceIte, hstep1]
            rw [hy, hy_next]
          · simp only [hrm1_ne, ↓reduceIte, hstep1]
            wr_omega
      · have hr_eq0 : r = 0 := by
          by_contra hne0
          simp only [hne0, ↓reduceIte] at hcond
          wr_omega
        subst hr_eq0
        simp only [↓reduceIte]
        have hentry : t1CompEntry t1 t2 isCompE t1C0 F z =
            (fun x => t1.getD (t2.getD x 0) 0)^[K] (t1.getD z 0) := by
          unfold t1CompEntry; rw [ite_eq_left hcez', hspec.2.2]
        rw [hsucc, hentry]
        sep_run
    · -- `isCompE[z] = 0`: `t1Comp[z]` unchanged!
      have hcez' : ¬ isCompE.getD z 0 ≠ 0 := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
      have hentry : t1CompEntry t1 t2 isCompE t1C0 F z = t1C0[z]'(by wr_omega) := by
        unfold t1CompEntry; rw [ite_eq_right hcez', List.getD_eq_getElem _ _ (by wr_omega)]
      have hkeep : (List.range (z + 1)).map (t1CompEntry t1 t2 isCompE t1C0 F) ++ t1C0.drop (z + 1) =
          (List.range z).map (t1CompEntry t1 t2 isCompE t1C0 F) ++ t1C0.drop z := by
        rw [List.range_succ, List.map_append, List.map_singleton, List.append_assoc,
          List.singleton_append, hentry, List.cons_getElem_drop_succ]
      rw [hkeep]
      sep_run
  · rw [rotStepsSuffix_self]; sep_run

/-! ## Section 2: `lift_findLabFlag` and `lift_markOnWAndRep` -/

/-- Scan `pLab[0..F-1]` for a flag with encoded label `targetLab` (`v + 1`). -/
wram_def lift_findLabFlag (pLab, F, targetLab) {
  ans := 0
  for z in 0 .. F {
    if mem[pLab + z] == targetLab {
      ans := z
    }
  }
  return ans
}

def findLabFlagPrefix (lab : List ℕ) (targetLab : ℕ) : ℕ → ℕ
  | 0 => 0
  | z + 1 => if lab.getD z 0 = targetLab then z else findLabFlagPrefix lab targetLab z

theorem findLabFlagPrefix_spec (lab : List ℕ) (targetLab : ℕ) :
    ∀ n ≤ lab.length,
      (∃ z < n, lab.getD z 0 = targetLab) →
      findLabFlagPrefix lab targetLab n < n ∧
        lab.getD (findLabFlagPrefix lab targetLab n) 0 = targetLab := by
  intro n; induction n with
  | zero => intro _ ⟨z, hz, _⟩; wr_omega
  | succ n ih =>
    intro hn ⟨z, hz, hlab⟩
    unfold findLabFlagPrefix
    by_cases hcur : lab.getD n 0 = targetLab
    · rw [ite_eq_left hcur]; exact ⟨Nat.lt_succ_self n, hcur⟩
    · rw [ite_eq_right hcur]
      have hz_lt : z < n := by
        by_contra hge
        have hzn : z = n := by wr_omega
        subst hzn; exact hcur hlab
      obtain ⟨h1, h2⟩ := ih (by wr_omega) ⟨z, hz_lt, hlab⟩
      exact ⟨by wr_omega, h2⟩

def lift_findLabFlagSpec (w : ℕ) : Spec (ℕ × List ℕ × ℕ) where
  pre := fun (F, lab, targetLab) args =>
    ⨆ (pLab : ℕ),
      ⌜args = [pLab, F, targetLab] ∧
        lab.length = F ∧ targetLab < 2 ^ w ∧ pLab + F < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pLab lab
  post := fun (F, lab, targetLab) args ret =>
    ⨆ (pLab : ℕ),
      ⌜args = [pLab, F, targetLab] ∧ ret = findLabFlagPrefix lab targetLab F⌝ *
      Assn.list pLab lab

theorem lift_findLabFlag_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some lift_findLabFlag) :
    Meets w prog f ((lift_findLabFlagSpec w).withCost fun x _ => 40 * x.1 + 25) := by
  sep_enter ⟨F, lab, targetLab⟩ with hllen htfit hfit hw1
  sep_step -- ans := 0
  sep_for fun z => ⟨[pLab, F, targetLab, findLabFlagPrefix lab targetLab z, z], z ≤ F,
      30 * (F - z) + 10, [Assn.list pLab lab]⟩
  · rw [show findLabFlagPrefix lab targetLab (z + 1) =
        if lab.getD z 0 = targetLab then z else findLabFlagPrefix lab targetLab z from rfl]
    sep_step with heq
    · rw [← List.getD_eq_getElem lab 0 (by wr_omega)] at heq
      rw [ite_eq_left heq]; sep_run
    · rw [← List.getD_eq_getElem lab 0 (by wr_omega)] at heq
      rw [ite_eq_right heq]; sep_run
  · sep_run

/-- Pure prefix for `onW` in `lift_markOnWAndRep`. -/
def markOnWPrefix (lab isCompE inR onW0 : List ℕ) : ℕ → List ℕ
  | 0 => onW0
  | z + 1 =>
    let acc := markOnWPrefix lab isCompE inR onW0 z
    if isCompE.getD z 0 ≠ 0 ∧ inR.getD z 0 ≠ 0 then acc.set (lab.getD z 0 - 1) 1 else acc

/-- Pure prefix for `repFlag` in `lift_markOnWAndRep`. -/
def markRepPrefix (lab isCompE rep0 : List ℕ) : ℕ → List ℕ
  | 0 => rep0
  | z + 1 =>
    let acc := markRepPrefix lab isCompE rep0 z
    if isCompE.getD z 0 ≠ 0 then acc.set (lab.getD z 0 - 1) (z + 1) else acc

theorem markOnWPrefix_length (lab isCompE inR onW0 : List ℕ) (n : ℕ) :
    (markOnWPrefix lab isCompE inR onW0 n).length = onW0.length := by
  induction n with
  | zero => rfl
  | succ n ih => unfold markOnWPrefix; dsimp only; split_ifs <;> simp [ih]

theorem markRepPrefix_length (lab isCompE rep0 : List ℕ) (n : ℕ) :
    (markRepPrefix lab isCompE rep0 n).length = rep0.length := by
  induction n with
  | zero => rfl
  | succ n ih => unfold markRepPrefix; dsimp only; split_ifs <;> simp [ih]

theorem markOnWPrefix_getD_ne_zero (lab isCompE inR onW0 : List ℕ) (n : ℕ)
    (hB : ∀ z < n, lab.getD z 0 - 1 < onW0.length) {u : ℕ} (hu : u < onW0.length) :
    (markOnWPrefix lab isCompE inR onW0 n).getD u 0 ≠ 0 ↔
      onW0.getD u 0 ≠ 0 ∨ ∃ z < n, isCompE.getD z 0 ≠ 0 ∧ inR.getD z 0 ≠ 0 ∧ lab.getD z 0 - 1 = u := by
  induction n with
  | zero => simp [markOnWPrefix]
  | succ n ih =>
    have ih' := ih (fun z hz => hB z (by wr_omega))
    unfold markOnWPrefix; dsimp only
    have hlen := markOnWPrefix_length lab isCompE inR onW0 n
    by_cases hc : isCompE.getD n 0 ≠ 0 ∧ inR.getD n 0 ≠ 0
    · rw [ite_eq_left hc, List.getD_eq_getElem _ _ (by simp [hlen, hu]), List.getElem_set]
      by_cases heq : lab.getD n 0 - 1 = u
      · rw [ite_eq_left heq]; simp only [ne_eq, one_ne_zero, not_false_eq_true, true_iff]
        exact Or.inr ⟨n, Nat.lt_succ_self n, hc.1, hc.2, heq⟩
      · rw [ite_eq_right heq, ← List.getD_eq_getElem _ _ (by wr_omega), ih']
        constructor
        · rintro (h0 | ⟨z, hz, h1, h2, h3⟩); exact Or.inl h0; exact Or.inr ⟨z, by wr_omega, h1, h2, h3⟩
        · rintro (h0 | ⟨z, hz, h1, h2, h3⟩)
          · exact Or.inl h0
          · have hzn : z < n := by
              by_contra hge
              have hzeq : z = n := by wr_omega
              subst hzeq; exact heq h3
            exact Or.inr ⟨z, hzn, h1, h2, h3⟩
    · rw [ite_eq_right hc, ih']
      constructor
      · rintro (h0 | ⟨z, hz, h1, h2, h3⟩); exact Or.inl h0; exact Or.inr ⟨z, by wr_omega, h1, h2, h3⟩
      · rintro (h0 | ⟨z, hz, h1, h2, h3⟩)
        · exact Or.inl h0
        · have hzn : z < n := by
            by_contra hge
            have hzeq : z = n := by wr_omega
            subst hzeq; exact hc ⟨h1, h2⟩
          exact Or.inr ⟨z, hzn, h1, h2, h3⟩

theorem markRepPrefix_spec (lab isCompE rep0 : List ℕ) (n : ℕ)
    (hB : ∀ z < n, lab.getD z 0 - 1 < rep0.length) {u : ℕ} (hu : u < rep0.length) :
    ((markRepPrefix lab isCompE rep0 n).getD u 0 ≠ 0 →
      (markRepPrefix lab isCompE rep0 n).getD u 0 = rep0.getD u 0 ∨
      ∃ z < n, (markRepPrefix lab isCompE rep0 n).getD u 0 = z + 1 ∧
        isCompE.getD z 0 ≠ 0 ∧ lab.getD z 0 - 1 = u) ∧
    ((∃ z < n, isCompE.getD z 0 ≠ 0 ∧ lab.getD z 0 - 1 = u) →
      (markRepPrefix lab isCompE rep0 n).getD u 0 ≠ 0) := by
  induction n with
  | zero => simp [markRepPrefix]
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun z hz => hB z (by wr_omega))
    unfold markRepPrefix; dsimp only
    have hlen := markRepPrefix_length lab isCompE rep0 n
    by_cases hc : isCompE.getD n 0 ≠ 0
    · rw [ite_eq_left hc, List.getD_eq_getElem _ _ (by simp [hlen, hu]), List.getElem_set]
      by_cases heq : lab.getD n 0 - 1 = u
      · rw [ite_eq_left heq]
        exact ⟨fun _ => Or.inr ⟨n, Nat.lt_succ_self n, rfl, hc, heq⟩, fun _ => Nat.succ_ne_zero n⟩
      · rw [ite_eq_right heq, ← List.getD_eq_getElem _ _ (by wr_omega)]
        refine ⟨fun hne => ?_, fun ⟨z, hz, h1, h2⟩ => ?_⟩
        · rcases ih1 hne with h0 | ⟨z, hz, h1, h2, h3⟩
          · exact Or.inl h0
          · exact Or.inr ⟨z, by wr_omega, h1, h2, h3⟩
        · have hzn : z < n := by
            by_contra hge
            have hzeq : z = n := by wr_omega
            subst hzeq; exact heq h2
          exact ih2 ⟨z, hzn, h1, h2⟩
    · rw [ite_eq_right hc]
      refine ⟨fun hne => ?_, fun ⟨z, hz, h1, h2⟩ => ?_⟩
      · rcases ih1 hne with h0 | ⟨z, hz, h1, h2, h3⟩
        · exact Or.inl h0
        · exact Or.inr ⟨z, by wr_omega, h1, h2, h3⟩
      · have hzn : z < n := by
          by_contra hge
          have hzeq : z = n := by wr_omega
          subst hzeq; exact hc h1
        exact ih2 ⟨z, hzn, h1, h2⟩

/-- Mark `onW[0..nCap-1]` and record one `isCompEdge` flag `repFlag[u] = z + 1` per vertex `u`. -/
wram_def lift_markOnWAndRep (pLab, F, isCompE, inR, onW, repFlag) {
  for z in 0 .. F {
    if mem[isCompE + z] {
      u := mem[pLab + z] - 1
      mem[repFlag + u] := z + 1
      if mem[inR + z] {
        mem[onW + u] := 1
      }
    }
    u := 0
  }
  return 0
}

def lift_markOnWAndRepSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (F, lab, isCompE, inR, onW0, rep0) args =>
    ⨆ (pLab : ℕ) (pCE : ℕ) (pInR : ℕ) (pOnW : ℕ) (pRep : ℕ),
      ⌜args = [pLab, F, pCE, pInR, pOnW, pRep] ∧
        lab.length = F ∧ isCompE.length = F ∧ inR.length = F ∧ onW0.length = rep0.length ∧
        (∀ z < F, 0 < lab.getD z 0 ∧ lab.getD z 0 - 1 < onW0.length) ∧
        pLab + F < 2 ^ w ∧ pCE + F < 2 ^ w ∧ pInR + F < 2 ^ w ∧
        pOnW + onW0.length < 2 ^ w ∧ pRep + rep0.length < 2 ^ w ∧ F + 1 < 2 ^ w⌝ *
      Assn.list pLab lab * Assn.list pCE isCompE * Assn.list pInR inR *
      Assn.list pOnW onW0 * Assn.list pRep rep0
  post := fun (F, lab, isCompE, inR, onW0, rep0) args _ =>
    ⨆ (pLab : ℕ) (pCE : ℕ) (pInR : ℕ) (pOnW : ℕ) (pRep : ℕ),
      ⌜args = [pLab, F, pCE, pInR, pOnW, pRep]⌝ *
      Assn.list pLab lab * Assn.list pCE isCompE * Assn.list pInR inR *
      Assn.list pOnW (markOnWPrefix lab isCompE inR onW0 F) *
      Assn.list pRep (markRepPrefix lab isCompE rep0 F)

theorem lift_markOnWAndRep_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some lift_markOnWAndRep) :
    Meets w prog f ((lift_markOnWAndRepSpec w).withCost fun x _ => 75 * x.1 + 30) := by
  sep_enter ⟨F, lab, isCompE, inR, onW0, rep0⟩
    with hll hcel hrl hlenEq hB hfitL hfitCE hfitR hfitW hfitRep hFfit
  sep_for fun z => ⟨[pLab, F, pCE, pInR, pOnW, pRep, z, 0], z ≤ F, 65 * (F - z) + 10,
      [Assn.list pLab lab, Assn.list pCE isCompE, Assn.list pInR inR,
       Assn.list pOnW (markOnWPrefix lab isCompE inR onW0 z),
       Assn.list pRep (markRepPrefix lab isCompE rep0 z)]⟩
  · have hWlen := markOnWPrefix_length lab isCompE inR onW0 z
    have hRlen := markRepPrefix_length lab isCompE rep0 z
    have hlabz : 0 < lab[z]'(by wr_omega) ∧ lab[z]'(by wr_omega) - 1 < onW0.length := by
      rw [← List.getD_eq_getElem lab 0 (by wr_omega)]; exact hB z hhi
    rw [show markOnWPrefix lab isCompE inR onW0 (z + 1) =
          if isCompE.getD z 0 ≠ 0 ∧ inR.getD z 0 ≠ 0 then
            (markOnWPrefix lab isCompE inR onW0 z).set (lab.getD z 0 - 1) 1
          else markOnWPrefix lab isCompE inR onW0 z from rfl,
        show markRepPrefix lab isCompE rep0 (z + 1) =
          if isCompE.getD z 0 ≠ 0 then
            (markRepPrefix lab isCompE rep0 z).set (lab.getD z 0 - 1) (z + 1)
          else markRepPrefix lab isCompE rep0 z from rfl]
    sep_step with hcez
    · have hcez' : isCompE.getD z 0 ≠ 0 := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hcez
      rw [ite_eq_left hcez', List.getD_eq_getElem lab 0 (by wr_omega)]
      sep_step -- seq_assoc
      sep_step -- u := mem[pLab + z] - 1
      subst hu
      sep_step -- seq_assoc
      sep_step -- mem[repFlag + u] := z + 1
      sep_step with hinrz
      · have hinrz' : inR.getD z 0 ≠ 0 := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hinrz
        rw [ite_eq_left ⟨hcez', hinrz'⟩]; sep_run
      · have hinrz' : ¬ (isCompE.getD z 0 ≠ 0 ∧ inR.getD z 0 ≠ 0) := by
          rw [List.getD_eq_getElem inR 0 (by wr_omega)]; wr_omega
        rw [ite_eq_right hinrz']; sep_run
    · have hcez' : ¬ isCompE.getD z 0 ≠ 0 := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
      rw [ite_eq_right hcez', ite_eq_right (fun h => hcez' h.1)]; sep_run
  · sep_run

/-! ## Section 3: `lift_findStartOnOmega` (`O(|Ω| + F + 1)`) -/

/-- Scan `Ω` for a vertex in `onW`; if found, walk `F` steps of `faceStep = t1 ∘ t0` from `outer`
to locate a flag `z_in` with encoded label `v0 + 1`, and store `(v0, z_in)` at `outPair`. -/
wram_def lift_findStartOnOmega (pT0, pT1, pLab, F, outer, pΩ, lenΩ, onW, outPair) {
  found := 0
  v0 := 0
  for i in 0 .. lenΩ {
    w := mem[pΩ + i]
    if mem[onW + w] {
      found := 1
      v0 := w
    }
    w := 0
  }
  zin := 0
  if found {
    y := outer
    for k in 0 .. F {
      if mem[pLab + y] == v0 + 1 {
        zin := y
      }
      y := mem[pT1 + mem[pT0 + y]]
    }
    mem[outPair] := v0
    mem[outPair + 1] := zin
  }
  return found
}

def findOnWOmegaPrefix (Ω onW : List ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | i + 1 =>
    if onW.getD (Ω.getD i 0) 0 ≠ 0 then (1, Ω.getD i 0) else findOnWOmegaPrefix Ω onW i

def findOuterFlagPrefix (t0 t1 lab : List ℕ) (outer target : ℕ) : ℕ → ℕ × ℕ
  | 0 => (outer, 0)
  | k + 1 =>
    let (y, zin) := findOuterFlagPrefix t0 t1 lab outer target k
    let zin' := if lab.getD y 0 = target then y else zin
    (t1.getD (t0.getD y 0) 0, zin')

theorem findOnWOmegaPrefix_spec (Ω onW : List ℕ) :
    ∀ n ≤ Ω.length,
      ((findOnWOmegaPrefix Ω onW n).1 = 1 ∧
        ∃ i < n, Ω.getD i 0 = (findOnWOmegaPrefix Ω onW n).2 ∧ onW.getD (findOnWOmegaPrefix Ω onW n).2 0 ≠ 0) ∨
      ((findOnWOmegaPrefix Ω onW n).1 = 0 ∧
        ∀ i < n, onW.getD (Ω.getD i 0) 0 = 0) := by
  intro n; induction n with
  | zero => intro _; exact Or.inr ⟨rfl, fun _ h => by wr_omega⟩
  | succ n ih =>
    intro hn
    unfold findOnWOmegaPrefix
    by_cases hcur : onW.getD (Ω.getD n 0) 0 ≠ 0
    · rw [ite_eq_left hcur]
      exact Or.inl ⟨rfl, n, Nat.lt_succ_self n, rfl, hcur⟩
    · rw [ite_eq_right hcur]
      rcases ih (by wr_omega) with ⟨h1, i, hi, heq, hon⟩ | ⟨h0, hall⟩
      · exact Or.inl ⟨h1, i, by wr_omega, heq, hon⟩
      · refine Or.inr ⟨h0, fun i hi => ?_⟩
        by_cases hin : i < n
        · exact hall i hin
        · have hieq : i = n := by wr_omega
          subst hieq; wr_omega

theorem findOuterFlagPrefix_spec (t0 t1 lab : List ℕ) (outer target : ℕ) :
    ∀ n,
      (findOuterFlagPrefix t0 t1 lab outer target n).1 =
        (fun y => t1.getD (t0.getD y 0) 0)^[n] outer ∧
      ((∃ k < n, lab.getD ((fun y => t1.getD (t0.getD y 0) 0)^[k] outer) 0 = target) →
        ∃ k < n, (findOuterFlagPrefix t0 t1 lab outer target n).2 =
            (fun y => t1.getD (t0.getD y 0) 0)^[k] outer ∧
          lab.getD (findOuterFlagPrefix t0 t1 lab outer target n).2 0 = target) := by
  intro n; induction n with
  | zero => exact ⟨rfl, fun ⟨_, hk, _⟩ => by wr_omega⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    unfold findOuterFlagPrefix; dsimp only
    rw [ih1]
    refine ⟨(Function.iterate_succ_apply' (fun y => t1.getD (t0.getD y 0) 0) n outer).symm, fun ⟨k, hk, hlab⟩ => ?_⟩
    by_cases hcur : lab.getD ((fun y => t1.getD (t0.getD y 0) 0)^[n] outer) 0 = target
    · rw [ite_eq_left hcur]; exact ⟨n, Nat.lt_succ_self n, rfl, hcur⟩
    · rw [ite_eq_right hcur]
      have hkn : k < n := by
        by_contra hge
        have hkeq : k = n := by wr_omega
        subst hkeq; exact hcur hlab
      obtain ⟨j, hj, hjeq, hjlab⟩ := ih2 ⟨k, hkn, hlab⟩
      exact ⟨j, by wr_omega, hjeq, hjlab⟩

def lift_findStartOnOmegaSpec (w : ℕ) :
    Spec (ℕ × List ℕ × List ℕ × List ℕ × ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (F, t0, t1, lab, outer, Ω, onW, out0) args =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pLab : ℕ) (pΩ : ℕ) (pOnW : ℕ) (pOut : ℕ),
      ⌜args = [pT0, pT1, pLab, F, outer, pΩ, Ω.length, pOnW, pOut] ∧
        t0.length = F ∧ t1.length = F ∧ lab.length = F ∧ out0.length = 2 ∧
        outer < F ∧
        (∀ x < F, t0.getD x 0 < F ∧ t1.getD x 0 < F) ∧
        (∀ i < Ω.length, Ω.getD i 0 < onW.length) ∧
        pT0 + F < 2 ^ w ∧ pT1 + F < 2 ^ w ∧ pLab + F < 2 ^ w ∧
        pΩ + Ω.length < 2 ^ w ∧ pOnW + onW.length < 2 ^ w ∧ pOut + 2 < 2 ^ w ∧
        onW.length + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pT0 t0 * Assn.list pT1 t1 * Assn.list pLab lab *
      Assn.list pΩ Ω * Assn.list pOnW onW * Assn.list pOut out0
  post := fun (F, t0, t1, lab, outer, Ω, onW, out0) args ret =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pLab : ℕ) (pΩ : ℕ) (pOnW : ℕ) (pOut : ℕ),
      let res := findOnWOmegaPrefix Ω onW Ω.length
      let out' := if res.1 ≠ 0 then
        [res.2, (findOuterFlagPrefix t0 t1 lab outer (res.2 + 1) F).2] else out0
      ⌜args = [pT0, pT1, pLab, F, outer, pΩ, Ω.length, pOnW, pOut] ∧ ret = res.1⌝ *
      Assn.list pT0 t0 * Assn.list pT1 t1 * Assn.list pLab lab *
      Assn.list pΩ Ω * Assn.list pOnW onW * Assn.list pOut out'

set_option maxHeartbeats 400000 in
theorem lift_findStartOnOmega_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some lift_findStartOnOmega) :
    Meets w prog f ((lift_findStartOnOmegaSpec w).withCost fun x _ => 60 * x.2.2.2.2.2.1.length + 60 * x.1 + 60) := by
  sep_enter ⟨F, t0, t1, lab, outer, Ω, onW, out0⟩
    with ht0l ht1l hll houtl houtLt hft hΩB hfit0 hfit1 hfitL hfitΩ hfitW hfitOut hWfit hw1
  sep_step -- found := 0
  sep_step -- v0 := 0
  sep_for fun i =>
      let res := findOnWOmegaPrefix Ω onW i
      ⟨[pT0, pT1, pLab, F, outer, pΩ, Ω.length, pOnW, pOut, res.1, res.2, i, 0, 0, 0, 0],
       i ≤ Ω.length, 50 * (Ω.length - i) + 60 * F + 35,
       [Assn.list pT0 t0, Assn.list pT1 t1, Assn.list pLab lab,
        Assn.list pΩ Ω, Assn.list pOnW onW, Assn.list pOut out0]⟩
  · have hΩi_lt : Ω[i]'(by wr_omega) < onW.length := by
      rw [← List.getD_eq_getElem Ω 0 (by wr_omega)]; exact hΩB i hhi
    rw [show findOnWOmegaPrefix Ω onW (i + 1) =
        if onW.getD (Ω.getD i 0) 0 ≠ 0 then (1, Ω.getD i 0) else findOnWOmegaPrefix Ω onW i from rfl]
    sep_step -- w := mem[pΩ + i]
    sep_step with hnw
    · rw [← List.getD_eq_getElem onW 0 (by wr_omega), ← List.getD_eq_getElem Ω 0 (by wr_omega)] at hnw
      rw [ite_eq_left hnw, List.getD_eq_getElem Ω 0 (by wr_omega)]
      sep_run
    · rw [← List.getD_eq_getElem onW 0 (by wr_omega), ← List.getD_eq_getElem Ω 0 (by wr_omega)] at hnw
      rw [ite_eq_right (by wr_omega)]
      sep_run
  · sep_step -- zin := 0
    sep_step with hfound
    · -- `found ≠ 0`: walk `F` steps of `faceStep` from `outer`!
      have hv0_lt : (findOnWOmegaPrefix Ω onW Ω.length).2 < onW.length := by
        rcases findOnWOmegaPrefix_spec Ω onW Ω.length (le_refl _) with ⟨_, i, hi, heq, _⟩ | ⟨h0, _⟩
        · rw [← heq]; exact hΩB i hi
        · exact (hfound h0).elim
      sep_step -- seq_assoc
      sep_step -- y := outer
      sep_step -- seq_assoc
      sep_for fun k =>
          let st := findOuterFlagPrefix t0 t1 lab outer ((findOnWOmegaPrefix Ω onW Ω.length).2 + 1) k
          ⟨[pT0, pT1, pLab, F, outer, pΩ, Ω.length, pOnW, pOut,
            (findOnWOmegaPrefix Ω onW Ω.length).1, (findOnWOmegaPrefix Ω onW Ω.length).2,
            Ω.length, 0, st.2, st.1, k],
           k ≤ F, 50 * (F - k) + 15,
           [Assn.list pT0 t0, Assn.list pT1 t1, Assn.list pLab lab,
            Assn.list pΩ Ω, Assn.list pOnW onW, Assn.list pOut out0]⟩
      · have hy_lt : (findOuterFlagPrefix t0 t1 lab outer ((findOnWOmegaPrefix Ω onW Ω.length).2 + 1) k).1 < F := by
          rw [(findOuterFlagPrefix_spec t0 t1 lab outer _ k).1]
          clear hlo hhi hinv_1; induction k with
          | zero => exact houtLt
          | succ k ihk => rw [Function.iterate_succ_apply']; exact (hft _ (hft _ ihk).1).2
        have ht0y_lt : t0[(findOuterFlagPrefix t0 t1 lab outer ((findOnWOmegaPrefix Ω onW Ω.length).2 + 1) k).1]'(by wr_omega) < F := by
          rw [← List.getD_eq_getElem t0 0 (by wr_omega)]; exact (hft _ hy_lt).1
        rw [show findOuterFlagPrefix t0 t1 lab outer ((findOnWOmegaPrefix Ω onW Ω.length).2 + 1) (k + 1) =
            let (y, zin) := findOuterFlagPrefix t0 t1 lab outer ((findOnWOmegaPrefix Ω onW Ω.length).2 + 1) k
            let zin' := if lab.getD y 0 = (findOnWOmegaPrefix Ω onW Ω.length).2 + 1 then y else zin
            (t1.getD (t0.getD y 0) 0, zin') from rfl]
        dsimp only
        sep_step with hlabEq
        · rw [← List.getD_eq_getElem lab 0 (by wr_omega)] at hlabEq
          rw [ite_eq_left hlabEq, List.getD_eq_getElem t0 0 (by wr_omega), List.getD_eq_getElem t1 0 (by wr_omega)]
          sep_run
        · rw [← List.getD_eq_getElem lab 0 (by wr_omega)] at hlabEq
          rw [ite_eq_right hlabEq, List.getD_eq_getElem t0 0 (by wr_omega), List.getD_eq_getElem t1 0 (by wr_omega)]
          sep_run
      · have hout_eq : (out0.set 0 (findOnWOmegaPrefix Ω onW Ω.length).2).set 1
            (findOuterFlagPrefix t0 t1 lab outer ((findOnWOmegaPrefix Ω onW Ω.length).2 + 1) F).2 =
            [(findOnWOmegaPrefix Ω onW Ω.length).2,
             (findOuterFlagPrefix t0 t1 lab outer ((findOnWOmegaPrefix Ω onW Ω.length).2 + 1) F).2] := by
          rcases List.length_eq_two.mp houtl with ⟨a, b, rfl⟩; rfl
        sep_run
    · sep_run

/-! ## Section 4: `lift_bfs3ScanVert` & `lift_bfs3Start` (`O(|Ω| + nCap + F + 1)` amortized) -/

/-- Exact BFS 3 invariant on `(visV, qV, head, tail, found, outV, outZ)`. -/
def Bfs3VInv (F nCap : ℕ) (t0 lab isCompE onW : List ℕ) (Ω : List ℕ)
    (visV qV : List ℕ) (head tail found outV outZ : ℕ) : Prop :=
  visV.length = nCap ∧ qV.length = nCap ∧ head ≤ tail ∧ tail ≤ nCap ∧
  (qV.take tail).Nodup ∧
  (∀ v < nCap, visV.getD v 0 ≠ 0 ↔ v ∈ qV.take tail) ∧
  (∀ u ∈ qV.take tail, u < nCap ∧ onW.getD u 0 = 0 ∧
    ∃ w₀ ∈ Ω, Relation.ReflTransGen (fun a b =>
      a < nCap ∧ b < nCap ∧ onW.getD a 0 = 0 ∧ onW.getD b 0 = 0 ∧
      ∃ z < F, isCompE.getD z 0 ≠ 0 ∧ lab.getD z 0 - 1 = a ∧ lab.getD (t0.getD z 0) 0 - 1 = b) w₀ u) ∧
  (found ≠ 0 →
    outZ < F ∧ isCompE.getD outZ 0 ≠ 0 ∧
    lab.getD outZ 0 - 1 = outV ∧ outV < nCap ∧ onW.getD outV 0 ≠ 0 ∧
    (lab.getD (t0.getD outZ 0) 0 - 1) ∈ qV.take tail) ∧
  (∀ i < head, ∀ z < F, isCompE.getD z 0 ≠ 0 →
    lab.getD z 0 - 1 = qV.getD i 0 →
    (onW.getD (lab.getD (t0.getD z 0) 0 - 1) 0 ≠ 0 → found ≠ 0) ∧
    (onW.getD (lab.getD (t0.getD z 0) 0 - 1) 0 = 0 →
      visV.getD (lab.getD (t0.getD z 0) 0 - 1) 0 ≠ 0))

/-- Number of `isCompE` flags at vertex `u`. -/
def compDegV (lab isCompE : List ℕ) (F u : ℕ) : ℕ :=
  ((List.range F).filter fun z => decide (isCompE.getD z 0 ≠ 0 ∧ lab.getD z 0 - 1 = u)).length

theorem sum_compDegV_le (lab isCompE : List ℕ) (F nCap : ℕ) :
    ((List.range nCap).map (compDegV lab isCompE F)).sum ≤ F := by
  let S (u : ℕ) : Finset ℕ := (Finset.range F).filter fun z => isCompE.getD z 0 ≠ 0 ∧ lab.getD z 0 - 1 = u
  have hdeg : ∀ u, compDegV lab isCompE F u = (S u).card := fun u => by
    unfold compDegV
    rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
    congr 1; ext z; simp [S]
  have hsum : ((List.range nCap).map (compDegV lab isCompE F)).sum =
      ((Finset.range nCap).biUnion S).card := by
    rw [Finset.card_biUnion]
    · simp only [← hdeg, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    · intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hza hzb
      simp only [S, Finset.mem_filter] at hza hzb
      exact hab (hza.2.2.symm.trans hzb.2.2)
  rw [hsum]
  have hsub : (Finset.range nCap).biUnion S ⊆ Finset.range F := by
    intro z hz; simp only [Finset.mem_biUnion, Finset.mem_range, S, Finset.mem_filter] at hz
    obtain ⟨_, _, hzF, _⟩ := hz; exact Finset.mem_range.mpr hzF
  exact le_trans (Finset.card_le_card hsub) (by simp)

/-- Sum of `compDegV` over all vertices `< nCap` NOT in `qV.take head` (potential for `lift_bfs3Start`). -/
def unpoppedDegSum (lab isCompE : List ℕ) (F nCap : ℕ) (qV : List ℕ) (head : ℕ) : ℕ :=
  (((List.range nCap).filter fun u => decide (u ∉ qV.take head)).map (compDegV lab isCompE F)).sum

theorem unpoppedDegSum_zero (lab isCompE : List ℕ) (F nCap : ℕ) (qV : List ℕ) :
    unpoppedDegSum lab isCompE F nCap qV 0 ≤ F := by
  unfold unpoppedDegSum
  have : (List.range nCap).filter (fun u => decide (u ∉ qV.take 0)) = List.range nCap := by
    simp
  rw [this]; exact sum_compDegV_le lab isCompE F nCap

theorem unpoppedDegSum_step (lab isCompE : List ℕ) (F nCap : ℕ) (qV : List ℕ) (head : ℕ)
    (hhead : head < qV.length) (hu_lt : qV[head]'hhead < nCap)
    (hnd : (qV.take (head + 1)).Nodup) :
    unpoppedDegSum lab isCompE F nCap qV head =
      compDegV lab isCompE F (qV[head]'hhead) + unpoppedDegSum lab isCompE F nCap qV (head + 1) := by
  let u := qV[head]'hhead
  have hu_not_prev : u ∉ qV.take head := by
    rw [List.take_succ_eq_append_getElem hhead, List.nodup_append] at hnd
    intro hmem; exact hnd.2.2 u hmem u (List.mem_singleton_self u) rfl
  let A : Finset ℕ := (Finset.range nCap).filter fun v => v ∉ qV.take head
  let B : Finset ℕ := (Finset.range nCap).filter fun v => v ∉ qV.take (head + 1)
  have hAB : A = insert u B := by
    ext v
    simp only [A, B, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
      List.take_succ_eq_append_getElem hhead, List.mem_append, List.mem_singleton, not_or]
    constructor
    · rintro ⟨hv, hnot⟩
      by_cases hvu : v = u
      · exact Or.inl hvu
      · exact Or.inr ⟨hv, hnot, hvu⟩
    · rintro (rfl | ⟨hv, hnot, _⟩)
      · exact ⟨hu_lt, hu_not_prev⟩
      · exact ⟨hv, hnot⟩
  have hu_notB : u ∉ B := by
    simp only [B, Finset.mem_filter, List.take_succ_eq_append_getElem hhead, List.mem_append,
      List.mem_singleton, not_or]
    intro h; exact h.2.2 rfl
  have hsum_eq : ∀ P : ℕ → Bool,
      (((List.range nCap).filter P).map (compDegV lab isCompE F)).sum =
      ((Finset.range nCap).filter fun v => P v = true).sum (compDegV lab isCompE F) := fun P => by
    rw [← List.sum_toFinset _ (List.Nodup.filter _ List.nodup_range)]
    congr 1; ext v; simp
  unfold unpoppedDegSum
  rw [hsum_eq, hsum_eq]
  change A.sum (compDegV lab isCompE F) = compDegV lab isCompE F u + B.sum (compDegV lab isCompE F)
  rw [hAB, Finset.sum_insert hu_notB]

/-- Scan all incident `isCompE` edges around a popped vertex `u` by walking the `t1Comp ∘ t2` orbit
starting from `z0 = repFlag[u] - 1`. Updates `visV`, `qV`, `outPair` (at `[outV, outZ, found]`),
and returns the updated `tail`. -/
wram_def lift_bfs3ScanVert (pT0, pT2, pLab, F, t1Comp, onW, visV, qV, tail, z0, outTriple) {
  cur := z0
  go := 1
  while go {
    tz := mem[pT0 + cur]
    v := mem[pLab + tz] - 1
    if mem[onW + v] {
      if mem[outTriple + 2] == 0 {
        mem[outTriple] := v
        mem[outTriple + 1] := tz
        mem[outTriple + 2] := 1
      }
    } else {
      if mem[visV + v] == 0 {
        mem[visV + v] := 1
        mem[qV + tail] := v
        tail := tail + 1
      }
    }
    cur := mem[t1Comp + mem[pT2 + cur]]
    if cur == z0 {
      go := 0
    }
    tz := 0
    v := 0
  }
  return tail
}

/-- Orbit period of `z0` under `σC := fun x => t1Comp.getD (t2.getD x 0) 0` inside `{z < F | isCompE[z] ≠ 0 ∧ lab[z] - 1 = u}`:
at most `compDegV lab isCompE F u`, visiting every edge incident to `u` in `M_comp`. -/
theorem orbit_period_le_compDegV {t2 lab isCompE t1Comp : List ℕ} {F u z0 : ℕ}
    (hσ_closed : ∀ z < F, isCompE.getD z 0 ≠ 0 → lab.getD z 0 - 1 = u →
      let y := t1Comp.getD (t2.getD z 0) 0
      y < F ∧ isCompE.getD y 0 ≠ 0 ∧ lab.getD y 0 - 1 = u)
    (hσ_inj : ∀ a b, a < F → b < F → isCompE.getD a 0 ≠ 0 → isCompE.getD b 0 ≠ 0 →
      t1Comp.getD (t2.getD a 0) 0 = t1Comp.getD (t2.getD b 0) 0 → a = b)
    (hz0 : z0 < F) (hce0 : isCompE.getD z0 0 ≠ 0) (hlab0 : lab.getD z0 0 - 1 = u) :
    let σC : ℕ → ℕ := fun x => t1Comp.getD (t2.getD x 0) 0
    ∃ p, 0 < p ∧ p ≤ compDegV lab isCompE F u ∧
      σC^[p] z0 = z0 ∧ (∀ i < p, 0 < i → σC^[i] z0 ≠ z0) ∧
      (∀ i < p, σC^[i] z0 < F ∧ isCompE.getD (σC^[i] z0) 0 ≠ 0 ∧ lab.getD (σC^[i] z0) 0 - 1 = u) := by
  intro σC
  have hmem : ∀ n, σC^[n] z0 < F ∧ isCompE.getD (σC^[n] z0) 0 ≠ 0 ∧ lab.getD (σC^[n] z0) 0 - 1 = u := by
    intro n; induction n with
    | zero => exact ⟨hz0, hce0, hlab0⟩
    | succ n ihn =>
      rw [Function.iterate_succ_apply']
      exact hσ_closed _ ihn.1 ihn.2.1 ihn.2.2
  let S : Finset ℕ := (Finset.range F).filter fun z => isCompE.getD z 0 ≠ 0 ∧ lab.getD z 0 - 1 = u
  have hScard : S.card = compDegV lab isCompE F u := by
    unfold compDegV
    rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
    congr 1; ext z; simp [S]
  have hmap_mem : ∀ n, σC^[n] z0 ∈ S := fun n => by
    simp only [S, Finset.mem_filter, Finset.mem_range]; exact hmem n
  have hnot_inj : ¬ Set.InjOn (fun n => σC^[n] z0) ((Finset.range (S.card + 1)) : Set ℕ) := by
    intro hinj
    have := Finset.card_le_card_of_injOn (fun n => σC^[n] z0) (fun n _ => hmap_mem n) hinj
    simp at this
  rw [Set.InjOn] at hnot_inj; push Not at hnot_inj
  obtain ⟨a, ha, b, hb, hab, hne⟩ := hnot_inj
  simp only [Finset.mem_coe, Finset.mem_range] at ha hb
  have hiter_inj : ∀ k x y, x < F → y < F → isCompE.getD x 0 ≠ 0 → isCompE.getD y 0 ≠ 0 →
      lab.getD x 0 - 1 = u → lab.getD y 0 - 1 = u →
      σC^[k] x = σC^[k] y → x = y := by
    intro k; induction k with
    | zero => intro _ _ _ _ _ _ _ _ h; exact h
    | succ k ihk =>
      intro x y hx hy hcx hcy hlx hly hEq
      have h1 := hσ_closed x hx hcx hlx
      have h2 := hσ_closed y hy hcy hly
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at hEq
      exact hσ_inj x y hx hy hcx hcy (ihk _ _ h1.1 h2.1 h1.2.1 h2.2.1 h1.2.2 h2.2.2 hEq)
  have hex : ∃ p, 0 < p ∧ p ≤ S.card ∧ σC^[p] z0 = z0 := by
    rcases Nat.lt_trichotomy a b with hlt | hEq | hlt
    · refine ⟨b - a, by wr_omega, by wr_omega, ?_⟩
      have hsub := hmem (b - a)
      refine hiter_inj a (σC^[b - a] z0) z0 hsub.1 hz0 hsub.2.1 hce0 hsub.2.2 hlab0 ?_
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt)]; exact hab.symm
    · exact (hne hEq).elim
    · refine ⟨a - b, by wr_omega, by wr_omega, ?_⟩
      have hsub := hmem (a - b)
      refine hiter_inj b (σC^[a - b] z0) z0 hsub.1 hz0 hsub.2.1 hce0 hsub.2.2 hlab0 ?_
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt)]; exact hab
  let p := Nat.find hex
  obtain ⟨hp0, hpS, hper⟩ := Nat.find_spec hex
  refine ⟨p, hp0, hScard ▸ hpS, hper, fun i hip hi0 heq => ?_, fun i _ => hmem i⟩
  exact Nat.find_min hex hip ⟨hi0, by wr_omega, heq⟩

def lift_bfs3ScanVertSpec (w : ℕ) :
    Spec (ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
          List ℕ × List ℕ × ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (F, nCap, t0, t2, lab, isCompE, t1Comp, onW, Ω, visV0, qV0, head, tail0, z0, out0) args =>
    ⨆ (pT0 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pT1C : ℕ) (pOnW : ℕ) (pVis : ℕ) (pQ : ℕ) (pOut : ℕ),
      ⌜args = [pT0, pT2, pLab, F, pT1C, pOnW, pVis, pQ, tail0, z0, pOut] ∧
        t0.length = F ∧ t2.length = F ∧ lab.length = F ∧ isCompE.length = F ∧
        t1Comp.length = F ∧ onW.length = nCap ∧ out0.length = 3 ∧
        (∀ z < F, t0.getD z 0 < F ∧ t0.getD (t0.getD z 0) 0 = z ∧
          t2.getD z 0 < F ∧ 0 < lab.getD z 0 ∧ lab.getD z 0 - 1 < nCap) ∧
        (∀ z < F, isCompE.getD (t0.getD z 0) 0 ≠ 0 ↔ isCompE.getD z 0 ≠ 0) ∧
        (∀ z < F, isCompE.getD z 0 ≠ 0 →
          let y := t1Comp.getD (t2.getD z 0) 0
          y < F ∧ isCompE.getD y 0 ≠ 0 ∧ lab.getD y 0 = lab.getD z 0) ∧
        (∀ a b, a < F → b < F → isCompE.getD a 0 ≠ 0 → isCompE.getD b 0 ≠ 0 →
          t1Comp.getD (t2.getD a 0) 0 = t1Comp.getD (t2.getD b 0) 0 → a = b) ∧
        (∀ z < F, isCompE.getD z 0 ≠ 0 → lab.getD z 0 = lab.getD z0 0 →
          ∃ k, (fun x => t1Comp.getD (t2.getD x 0) 0)^[k] z0 = z ∨
               (fun x => t1Comp.getD (t2.getD x 0) 0)^[k] z0 = t2.getD z 0) ∧
        (∀ z < F, lab.getD (t0.getD (t2.getD z 0) 0) 0 = lab.getD (t0.getD z 0) 0) ∧
        z0 < F ∧ isCompE.getD z0 0 ≠ 0 ∧ head < tail0 ∧
        qV0.getD head 0 = lab.getD z0 0 - 1 ∧
        Bfs3VInv F nCap t0 lab isCompE onW Ω visV0 qV0 head tail0
          (out0.getD 2 0) (out0.getD 0 0) (out0.getD 1 0) ∧
        pT0 + F < 2 ^ w ∧ pT2 + F < 2 ^ w ∧ pLab + F < 2 ^ w ∧ pT1C + F < 2 ^ w ∧
        pOnW + nCap < 2 ^ w ∧ pVis + nCap < 2 ^ w ∧ pQ + nCap < 2 ^ w ∧ pOut + 3 < 2 ^ w ∧
        F < 2 ^ w ∧ nCap < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pT0 t0 * Assn.list pT2 t2 * Assn.list pLab lab * Assn.list pT1C t1Comp *
      Assn.list pOnW onW * Assn.list pVis visV0 * Assn.list pQ qV0 * Assn.list pOut out0
  post := fun (F, nCap, t0, t2, lab, isCompE, t1Comp, onW, Ω, visV0, qV0, head, _tail0, _z0, _out0) args tail' =>
    ⨆ (pT0 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pT1C : ℕ) (pOnW : ℕ) (pVis : ℕ) (pQ : ℕ) (pOut : ℕ)
      (visV' : List ℕ) (qV' : List ℕ) (out' : List ℕ),
      ⌜args = [pT0, pT2, pLab, F, pT1C, pOnW, pVis, pQ, _tail0, _z0, pOut] ∧
        out'.length = 3 ∧
        qV'.take (head + 1) = qV0.take (head + 1) ∧
        (∀ v < nCap, visV0.getD v 0 ≠ 0 → visV'.getD v 0 ≠ 0) ∧
        Bfs3VInv F nCap t0 lab isCompE onW Ω visV' qV' (head + 1) tail'
          (out'.getD 2 0) (out'.getD 0 0) (out'.getD 1 0)⌝ *
      Assn.list pT0 t0 * Assn.list pT2 t2 * Assn.list pLab lab * Assn.list pT1C t1Comp *
      Assn.list pOnW onW * Assn.list pVis visV' * Assn.list pQ qV' * Assn.list pOut out'

private structure ScanVertInv (F nCap p head tail0 z0 : ℕ)
    (t0 t2 lab isCompE t1Comp onW Ω visV0 qV0 : List ℕ)
    (r : ℕ) (visV qV : List ℕ) (tail : ℕ) (out : List ℕ) : Prop where
  hr_le : r ≤ p
  hout_l : out.length = 3
  hq_eq : qV.take (head + 1) = qV0.take (head + 1)
  hmono : ∀ v < nCap, visV0.getD v 0 ≠ 0 → visV.getD v 0 ≠ 0
  hI : Bfs3VInv F nCap t0 lab isCompE onW Ω visV qV head tail
    (out.getD 2 0) (out.getD 0 0) (out.getD 1 0)
  hdone : ∀ j < p - r,
    let z := (fun x => t1Comp.getD (t2.getD x 0) 0)^[j] z0
    let v := lab.getD (t0.getD z 0) 0 - 1
    (onW.getD v 0 ≠ 0 → out.getD 2 0 ≠ 0) ∧
    (onW.getD v 0 = 0 → visV.getD v 0 ≠ 0)
  htail_ge : tail0 ≤ tail

set_option maxHeartbeats 800000 in
theorem lift_bfs3ScanVert_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some lift_bfs3ScanVert) :
    Meets w prog f ((lift_bfs3ScanVertSpec w).withCost fun x _ =>
      95 * compDegV x.2.2.2.2.1 x.2.2.2.2.2.1 x.1 (x.2.2.2.2.1.getD x.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 - 1) + 45) := by
  sep_enter ⟨F, nCap, t0, t2, lab, isCompE, t1Comp, onW, Ω, visV0, qV0, head, tail0, z0, out0⟩
    with ht0l ht2l hll hcel ht1cl hWl houtl hmapB hce_t0 hσ_cl hσ_inj hσ_cov ht2_t0
         hz0 hce0 hhead_lt hqhead hInv hfit0 hfit2 hfitL hfit1C hfitW hfitV hfitQ hfitOut hFfit hNfit hw1
  let u := lab.getD z0 0 - 1
  let σC : ℕ → ℕ := fun x => t1Comp.getD (t2.getD x 0) 0
  have hσ_u : ∀ z < F, isCompE.getD z 0 ≠ 0 → lab.getD z 0 - 1 = u →
      σC z < F ∧ isCompE.getD (σC z) 0 ≠ 0 ∧ lab.getD (σC z) 0 - 1 = u := by
    intro z hz hce hlu
    obtain ⟨h1, h2, h3⟩ := hσ_cl z hz hce
    exact ⟨h1, h2, by rw [h3, hlu]⟩
  obtain ⟨p, hp0, hp_le, hper, hmin, hmem⟩ :=
    orbit_period_le_compDegV hσ_u hσ_inj hz0 hce0 rfl
  sep_step -- cur := z0
  sep_step -- go := 1
  sep_while (fun (st : ℕ × List ℕ × List ℕ × ℕ × List ℕ) =>
      let r := st.1; let visV := st.2.1; let qV := st.2.2.1; let tail := st.2.2.2.1; let out := st.2.2.2.2
      let step := p - r
      (⟨[pT0, pT2, pLab, F, pT1C, pOnW, pVis, pQ, tail, z0, pOut,
        if r = 0 then z0 else σC^[step] z0, if r = 0 then 0 else 1, 0, 0],
       ScanVertInv F nCap p head tail0 z0 t0 t2 lab isCompE t1Comp onW Ω visV0 qV0 r visV qV tail out,
       90 * r + 10,
       [Assn.list pT0 t0, Assn.list pT2 t2, Assn.list pLab lab, Assn.list pT1C t1Comp,
        Assn.list pOnW onW, Assn.list pVis visV, Assn.list pQ qV, Assn.list pOut out]⟩ : SInv))
    (fun st => st.1) from (p, visV0, qV0, tail0, out0) with ⟨r, visV, qV, tail, out⟩
  · obtain ⟨hr_le, hout_l, hq_eq, hmono, hI, hdone, htail_ge⟩ := hinv
    have hr_ne0 : r ≠ 0 := by intro h0; subst h0; simp at hcond
    simp only [hr_ne0, ↓reduceIte] at hcond ⊢
    let step := p - r
    have hstep_lt : step < p := by wr_omega
    let cur := σC^[step] z0
    have hcur_m := hmem step hstep_lt
    have hcur_lt : cur < F := hcur_m.1
    have ht0c_lt : t0[cur]'(by wr_omega) < F := by rw [← List.getD_eq_getElem t0 0 (by wr_omega)]; exact (hmapB cur hcur_lt).1
    have ht0c_lt_lab : t0[cur]'(by wr_omega) < lab.length := by wr_omega
    have hlab_tz : 0 < lab[t0[cur]'(by wr_omega)]'(by wr_omega) ∧ lab[t0[cur]'(by wr_omega)]'(by wr_omega) - 1 < nCap := by
      rw [← List.getD_eq_getElem lab 0 (by wr_omega)]; exact (hmapB _ ht0c_lt).2.2.2
    have ht2c_lt : t2[cur]'(by wr_omega) < F := by rw [← List.getD_eq_getElem t2 0 (by wr_omega)]; exact (hmapB cur hcur_lt).2.2.1
    have hcur_lt_t2 : cur < t2.length := by wr_omega
    have ht2c_lt_t1c : t2[cur]'(by wr_omega) < t1Comp.length := by wr_omega
    have hv_lt_vis : lab[t0[cur]'(by wr_omega)]'(by wr_omega) - 1 < visV.length := by rw [hI.1]; exact hlab_tz.2
    have hnxt_eq : t1Comp[t2[cur]'(by wr_omega)]'(by wr_omega) = σC^[step + 1] z0 := by
      rw [Function.iterate_succ_apply', ← List.getD_eq_getElem t1Comp 0 (by wr_omega),
        ← List.getD_eq_getElem t2 0 (by wr_omega)]
    have hstep1 : p - (r - 1) = step + 1 := by wr_omega
    have hu_in_q : u ∈ qV.take tail := by
      have htake_u : qV.getD head 0 = u := by
        have h1 : qV[head]'(by have := hI.2.1; have := hI.2.2.2.1; wr_omega) =
            qV0[head]'(by have := hInv.2.1; have := hInv.2.2.2.1; wr_omega) := by
          have := congrArg (fun l => l[head]?) hq_eq
          simp only [List.getElem?_take, show head < head + 1 by wr_omega, ↓reduceIte,
            List.getElem?_eq_getElem (by have := hI.2.1; have := hI.2.2.2.1; wr_omega : head < qV.length),
            List.getElem?_eq_getElem (by have := hInv.2.1; have := hInv.2.2.2.1; wr_omega : head < qV0.length)] at this
          exact Option.some.inj this
        rw [List.getD_eq_getElem qV 0 (by have := hI.2.1; have := hI.2.2.2.1; wr_omega),
          h1, ← List.getD_eq_getElem qV0 0 (by have := hInv.2.1; have := hInv.2.2.2.1; wr_omega), hqhead]
      rw [← htake_u, List.getD_eq_getElem qV 0 (by have := hI.2.1; have := hI.2.2.2.1; wr_omega)]
      have hht : head < (qV.take tail).length := by
        rw [List.length_take]; have := hI.2.1; have := hI.2.2.2.1; wr_omega
      have hget : (qV.take tail)[head]'hht = qV[head]'(by have := hI.2.1; have := hI.2.2.2.1; wr_omega) :=
        List.getElem_take
      rw [← hget]; exact List.getElem_mem hht
    have hcur_step_branch : (r = 1 → σC^[step + 1] z0 = z0) ∧ (r ≠ 1 → σC^[step + 1] z0 ≠ z0) := by
      refine ⟨fun hr1 => ?_, fun hr1 => ?_⟩
      · rw [show step + 1 = p by wr_omega]; exact hper
      · exact hmin (step + 1) (by wr_omega) (by wr_omega)
    sep_step -- tz := mem[pT0 + cur]
    subst htz
    sep_step -- v := mem[pLab + tz] - 1
    subst hv
    let v := lab[t0[cur]'(by wr_omega)]'(by wr_omega) - 1
    let tz := t0[cur]'(by wr_omega)
    have htz_d : t0.getD cur 0 = tz := List.getD_eq_getElem _ _ (by wr_omega)
    have hv_d : lab.getD tz 0 - 1 = v := by rw [List.getD_eq_getElem lab 0 (by wr_omega)]
    have hv_lt_onW : lab[t0[cur]'(by wr_omega)]'(by wr_omega) - 1 < onW.length := by wr_omega
    sep_step with hwon -- if mem[onW + v]
    · -- `onW[v] ≠ 0`: record `(v, tz, 1)` if `out[2] == 0`!
      have hwon' : onW.getD v 0 ≠ 0 := by rw [List.getD_eq_getElem onW 0 (by wr_omega)]; exact hwon
      sep_step with hout2
      · -- `out[2] = 0`: write `out' := ((out.set 0 v).set 1 tz).set 2 1`!
        let out' := ((out.set 0 v).set 1 tz).set 2 1
        have hout'_l : out'.length = 3 := by simp [out', hout_l]
        have hout'_0 : out'.getD 0 0 = v := by
          rcases List.length_eq_three.mp hout_l with ⟨a, b, c, rfl⟩; rfl
        have hout'_1 : out'.getD 1 0 = tz := by
          rcases List.length_eq_three.mp hout_l with ⟨a, b, c, rfl⟩; rfl
        have hout'_2 : out'.getD 2 0 = 1 := by
          rcases List.length_eq_three.mp hout_l with ⟨a, b, c, rfl⟩; rfl
        have hI' : Bfs3VInv F nCap t0 lab isCompE onW Ω visV qV head tail
            (out'.getD 2 0) (out'.getD 0 0) (out'.getD 1 0) := by
          rw [hout'_0, hout'_1, hout'_2]
          refine ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2.1, hI.2.2.2.2.2.2.1,
            fun _ => ⟨ht0c_lt, (hce_t0 cur hcur_lt).mpr hcur_m.2.1 |> fun h => htz_d ▸ h,
              hv_d, hlab_tz.2, hwon', by
                rw [← htz_d, (hmapB cur hcur_lt).2.1, hcur_m.2.2]; exact hu_in_q⟩,
            fun i hi z hz hce hlz =>
              ⟨fun _ => Nat.one_ne_zero, (hI.2.2.2.2.2.2.2.2 i hi z hz hce hlz).2⟩⟩
        have hdone' : ∀ j < step + 1,
            let z := σC^[j] z0; let vj := lab.getD (t0.getD z 0) 0 - 1
            (onW.getD vj 0 ≠ 0 → out'.getD 2 0 ≠ 0) ∧ (onW.getD vj 0 = 0 → visV.getD vj 0 ≠ 0) := by
          intro j hj
          rw [hout'_2]
          by_cases hjs : j < step
          · exact ⟨fun _ => Nat.one_ne_zero, (hdone j hjs).2⟩
          · have hje : j = step := by wr_omega
            subst hje
            refine ⟨fun _ => Nat.one_ne_zero, fun h0 => ?_⟩
            rw [htz_d, hv_d] at h0; exact (hwon' h0).elim
        sep_step; sep_step; sep_step; sep_step; sep_step; sep_step -- 3 stores + seq_assocs + cur update
        subst cur_1
        sep_step with hcur_z0
        · have hr1 : r = 1 := by
            by_contra hne1; exact hcur_step_branch.2 hne1 (hnxt_eq ▸ hcur_z0)
          subst hr1
          have hinv' : ScanVertInv F nCap p head tail0 z0 t0 t2 lab isCompE t1Comp onW Ω visV0 qV0 0 visV qV tail out' :=
            ⟨Nat.zero_le _, hout'_l, hq_eq, hmono, hI', by rw [show p - 0 = step + 1 by wr_omega]; exact hdone', htail_ge⟩
          rw [hcur_z0]
          sep_run
          sep_exists (0, visV, qV, tail, out')
        · have hr1 : r ≠ 1 := fun h1 => hcur_z0 (hnxt_eq.trans (hcur_step_branch.1 h1))
          have hrm1 : r - 1 ≠ 0 := by wr_omega
          have hinv' : ScanVertInv F nCap p head tail0 z0 t0 t2 lab isCompE t1Comp onW Ω visV0 qV0 (r - 1) visV qV tail out' :=
            ⟨by wr_omega, hout'_l, hq_eq, hmono, hI', by rw [hstep1]; exact hdone', htail_ge⟩
          sep_run
          sep_exists (r - 1, visV, qV, tail, out')
          simp only [hrm1, ↓reduceIte, hstep1]; exact hnxt_eq
      · -- `out[2] ≠ 0` already: unchanged!
        have hout2' : out.getD 2 0 ≠ 0 := by rw [List.getD_eq_getElem out 0 (by wr_omega)]; exact hout2
        have hdone' : ∀ j < step + 1,
            let z := σC^[j] z0; let vj := lab.getD (t0.getD z 0) 0 - 1
            (onW.getD vj 0 ≠ 0 → out.getD 2 0 ≠ 0) ∧ (onW.getD vj 0 = 0 → visV.getD vj 0 ≠ 0) := by
          intro j hj
          by_cases hjs : j < step
          · exact hdone j hjs
          · have hje : j = step := by wr_omega
            subst hje
            refine ⟨fun _ => hout2', fun h0 => ?_⟩
            rw [htz_d, hv_d] at h0; exact (hwon' h0).elim
        sep_step -- nop
        sep_step -- cur := ...
        subst cur_1
        sep_step with hcur_z0
        · have hr1 : r = 1 := by
            by_contra hne1; exact hcur_step_branch.2 hne1 (hnxt_eq ▸ hcur_z0)
          subst hr1
          have hinv' : ScanVertInv F nCap p head tail0 z0 t0 t2 lab isCompE t1Comp onW Ω visV0 qV0 0 visV qV tail out :=
            ⟨Nat.zero_le _, hout_l, hq_eq, hmono, hI, by rw [show p - 0 = step + 1 by wr_omega]; exact hdone', htail_ge⟩
          rw [hcur_z0]
          sep_run
          sep_exists (0, visV, qV, tail, out)
        · have hr1 : r ≠ 1 := fun h1 => hcur_z0 (hnxt_eq.trans (hcur_step_branch.1 h1))
          have hrm1 : r - 1 ≠ 0 := by wr_omega
          have hinv' : ScanVertInv F nCap p head tail0 z0 t0 t2 lab isCompE t1Comp onW Ω visV0 qV0 (r - 1) visV qV tail out :=
            ⟨by wr_omega, hout_l, hq_eq, hmono, hI, by rw [hstep1]; exact hdone', htail_ge⟩
          sep_run
          sep_exists (r - 1, visV, qV, tail, out)
          simp only [hrm1, ↓reduceIte, hstep1]; exact hnxt_eq
    · -- `onW[v] = 0`: push `v` if `visV[v] == 0`!
      have hwon' : onW.getD v 0 = 0 := by rw [List.getD_eq_getElem onW 0 (by wr_omega)]; exact hwon
      sep_step with hvis0
      · -- `visV[v] = 0`: push `v`!
        have hvis0' : visV.getD v 0 = 0 := by rw [List.getD_eq_getElem visV 0 (by have := hI.1; wr_omega)]; exact hvis0
        have hv_not_q : v ∉ qV.take tail := fun hm =>
          (by wr_omega : visV.getD v 0 ≠ 0 → False) ((hI.2.2.2.2.2.1 v hlab_tz.2).mpr hm)
        have htail_lt : tail < nCap := by
          have hcard : (qV.take tail).toFinset.card = tail := by
            rw [List.toFinset_card_of_nodup hI.2.2.2.2.1, List.length_take]
            have := hI.2.1; have := hI.2.2.2.1; wr_omega
          have hsub : insert v (qV.take tail).toFinset ⊆ Finset.range nCap := by
            intro x hx; simp only [Finset.mem_insert, List.mem_toFinset] at hx
            rw [Finset.mem_range]
            rcases hx with rfl | hx'; exact hlab_tz.2; exact (hI.2.2.2.2.2.2.1 x hx').1
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (by simpa using hv_not_q), hcard, Finset.card_range] at hle
          wr_omega
        let visV' := visV.set v 1
        let qV' := qV.set tail v
        have htake_eq : qV'.take (tail + 1) = qV.take tail ++ [v] := by
          have htl_lt : tail < qV.length := by have := hI.2.1; wr_omega
          rw [List.take_succ_eq_append_getElem (by simp [qV', htl_lt])]
          simp only [qV', List.getElem_set_self, List.take_set_of_le (le_refl tail)]
        have hq_eq' : qV'.take (head + 1) = qV0.take (head + 1) := by
          have hle : head + 1 ≤ tail := by
            have h1 := congrArg List.length hq_eq
            have := hI.2.1; have := hInv.2.1; have := hI.2.2.1; have := hI.2.2.2.1
            have := hInv.2.2.2.1; wr_omega
          rw [List.take_set_of_le hle]; exact hq_eq
        have hI' : Bfs3VInv F nCap t0 lab isCompE onW Ω visV' qV' head (tail + 1)
            (out.getD 2 0) (out.getD 0 0) (out.getD 1 0) := by
          refine ⟨by simp [visV', hI.1], by simp [qV', hI.2.1], by have := hI.2.2.1; wr_omega, by wr_omega,
            by rw [htake_eq, List.nodup_append]; exact ⟨hI.2.2.2.2.1, List.nodup_singleton v, fun a ha b hb hEq => by
              rw [List.mem_singleton] at hb; subst hb; subst hEq; exact hv_not_q ha⟩,
            fun x hx => ?_, fun x hx => ?_, fun hf => ?_, fun i hi z hz hce hlz => ?_⟩
          · rw [htake_eq, List.mem_append, List.mem_singleton,
              List.getD_eq_getElem visV' 0 (by simp [visV', hI.1, hx]), List.getElem_set]
            by_cases hxv : v = x
            · subst hxv; simp
            · rw [ite_eq_right hxv, ← List.getD_eq_getElem visV 0 (by have := hI.1; wr_omega),
                hI.2.2.2.2.2.1 x hx]
              constructor; exact Or.inl; rintro (h | h); exact h; exact (hxv h.symm).elim
          · rw [htake_eq, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx' | rfl
            · exact hI.2.2.2.2.2.2.1 x hx'
            · obtain ⟨hu_lt, hu_onW, w0, hw0Ω, hpath⟩ := hI.2.2.2.2.2.2.1 u hu_in_q
              refine ⟨hlab_tz.2, hwon', w0, hw0Ω, Relation.ReflTransGen.tail hpath ?_⟩
              exact ⟨hu_lt, hlab_tz.2, hu_onW, hwon', cur, hcur_lt, hcur_m.2.1, hcur_m.2.2, by rw [htz_d, hv_d]⟩
          · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hI.2.2.2.2.2.2.2.1 hf
            exact ⟨h1, h2, h3, h4, h5, by rw [htake_eq]; exact List.mem_append_left _ h6⟩
          · have hqi : qV'.getD i 0 = qV.getD i 0 := by
              rw [List.getD_eq_getElem qV' 0 (by rw [List.length_set, hI.2.1]; have := hI.2.2.1; wr_omega),
                List.getElem_set_ne (by have := hI.2.2.1; wr_omega),
                ← List.getD_eq_getElem qV 0 (by have := hI.2.1; have := hI.2.2.1; wr_omega)]
            rw [hqi] at hlz
            obtain ⟨h1, h2⟩ := hI.2.2.2.2.2.2.2.2 i hi z hz hce hlz
            refine ⟨h1, fun h0 => ?_⟩
            have hlt_w : lab.getD (t0.getD z 0) 0 - 1 < nCap := (hmapB _ (hmapB z hz).1).2.2.2.2
            rw [List.getD_eq_getElem visV' 0 (by rw [List.length_set, hI.1]; exact hlt_w), List.getElem_set]
            split_ifs
            · exact Nat.one_ne_zero
            · rw [← List.getD_eq_getElem visV 0 (by have := hI.1; wr_omega)]; exact h2 h0
        have hdone' : ∀ j < step + 1,
            let z := σC^[j] z0; let vj := lab.getD (t0.getD z 0) 0 - 1
            (onW.getD vj 0 ≠ 0 → out.getD 2 0 ≠ 0) ∧ (onW.getD vj 0 = 0 → visV'.getD vj 0 ≠ 0) := by
          intro j hj
          by_cases hjs : j < step
          · obtain ⟨h1, h2⟩ := hdone j hjs
            refine ⟨h1, fun h0 => ?_⟩
            have hlt_w : lab.getD (t0.getD (σC^[j] z0) 0) 0 - 1 < nCap :=
              (hmapB _ (hmapB _ (hmem j (by wr_omega)).1).1).2.2.2.2
            rw [List.getD_eq_getElem visV' 0 (by rw [List.length_set, hI.1]; exact hlt_w), List.getElem_set]
            split_ifs
            · exact Nat.one_ne_zero
            · rw [← List.getD_eq_getElem visV 0 (by have := hI.1; wr_omega)]; exact h2 h0
          · have hje : j = step := by wr_omega
            subst hje
            refine ⟨fun hne => (hne (by rw [htz_d, hv_d]; exact hwon')).elim, fun _ => ?_⟩
            rw [htz_d, hv_d, List.getD_eq_getElem visV' 0 (by rw [List.length_set, hI.1]; exact hlab_tz.2),
              List.getElem_set_self]
            exact Nat.one_ne_zero
        have hmono' : ∀ x < nCap, visV0.getD x 0 ≠ 0 → visV'.getD x 0 ≠ 0 := by
          intro x hx h0
          rw [List.getD_eq_getElem visV' 0 (by rw [List.length_set, hI.1]; exact hx), List.getElem_set]
          split_ifs
          · exact Nat.one_ne_zero
          · rw [← List.getD_eq_getElem visV 0 (by have := hI.1; wr_omega)]; exact hmono x hx h0
        have htail_lt_q : tail < qV.length := by rw [hI.2.1]; exact htail_lt
        sep_step; sep_step; sep_step; sep_step; sep_step; sep_step -- 2 stores + tail+1 + cur
        subst cur_1
        sep_step with hcur_z0
        · have hr1 : r = 1 := by
            by_contra hne1; exact hcur_step_branch.2 hne1 (hnxt_eq ▸ hcur_z0)
          subst hr1
          have hinv' : ScanVertInv F nCap p head tail0 z0 t0 t2 lab isCompE t1Comp onW Ω visV0 qV0 0 visV' qV' (tail + 1) out :=
            ⟨Nat.zero_le _, hout_l, hq_eq', hmono', hI', by rw [show p - 0 = step + 1 by wr_omega]; exact hdone', by wr_omega⟩
          rw [hcur_z0]
          sep_run
          sep_exists (0, visV', qV', tail + 1, out)
        · have hr1 : r ≠ 1 := fun h1 => hcur_z0 (hnxt_eq.trans (hcur_step_branch.1 h1))
          have hrm1 : r - 1 ≠ 0 := by wr_omega
          have hinv' : ScanVertInv F nCap p head tail0 z0 t0 t2 lab isCompE t1Comp onW Ω visV0 qV0 (r - 1) visV' qV' (tail + 1) out :=
            ⟨by wr_omega, hout_l, hq_eq', hmono', hI', by rw [hstep1]; exact hdone', by wr_omega⟩
          sep_run
          sep_exists (r - 1, visV', qV', tail + 1, out)
          simp only [hrm1, ↓reduceIte, hstep1]; exact hnxt_eq
      · -- `visV[v] ≠ 0`: already visited!
        have hvis_ne : visV.getD v 0 ≠ 0 := by rw [List.getD_eq_getElem visV 0 (by have := hI.1; wr_omega)]; exact hvis0
        have hdone' : ∀ j < step + 1,
            let z := σC^[j] z0; let vj := lab.getD (t0.getD z 0) 0 - 1
            (onW.getD vj 0 ≠ 0 → out.getD 2 0 ≠ 0) ∧ (onW.getD vj 0 = 0 → visV.getD vj 0 ≠ 0) := by
          intro j hj
          by_cases hjs : j < step
          · exact hdone j hjs
          · have hje : j = step := by wr_omega
            subst hje
            refine ⟨fun hne => (hne (by rw [htz_d, hv_d]; exact hwon')).elim, fun _ => ?_⟩
            rw [htz_d, hv_d]; exact hvis_ne
        sep_step -- nop
        sep_step -- cur := ...
        subst cur_1
        sep_step with hcur_z0
        · have hr1 : r = 1 := by
            by_contra hne1; exact hcur_step_branch.2 hne1 (hnxt_eq ▸ hcur_z0)
          subst hr1
          have hinv' : ScanVertInv F nCap p head tail0 z0 t0 t2 lab isCompE t1Comp onW Ω visV0 qV0 0 visV qV tail out :=
            ⟨Nat.zero_le _, hout_l, hq_eq, hmono, hI, by rw [show p - 0 = step + 1 by wr_omega]; exact hdone', htail_ge⟩
          rw [hcur_z0]
          sep_run
          sep_exists (0, visV, qV, tail, out)
        · have hr1 : r ≠ 1 := fun h1 => hcur_z0 (hnxt_eq.trans (hcur_step_branch.1 h1))
          have hrm1 : r - 1 ≠ 0 := by wr_omega
          have hinv' : ScanVertInv F nCap p head tail0 z0 t0 t2 lab isCompE t1Comp onW Ω visV0 qV0 (r - 1) visV qV tail out :=
            ⟨by wr_omega, hout_l, hq_eq, hmono, hI, by rw [hstep1]; exact hdone', htail_ge⟩
          sep_run
          sep_exists (r - 1, visV, qV, tail, out)
          simp only [hrm1, ↓reduceIte, hstep1]; exact hnxt_eq
  · obtain ⟨hr_le, hout_l, hq_eq, hmono, hI, hdone, htail_ge⟩ := hinv
    have hr0 : r = 0 := by by_contra hne; simp [hne] at hcond
    subst hr0
    simp only [Nat.sub_zero, ↓reduceIte] at hdone ⊢
    -- Upgrade `Bfs3VInv` from `head` to `head + 1` using `hσ_cov`, `ht2_t0`, and `hdone`!
    have hhead_le_tail : head + 1 ≤ tail := by wr_omega
    have hI_next : Bfs3VInv F nCap t0 lab isCompE onW Ω visV qV (head + 1) tail
        (out.getD 2 0) (out.getD 0 0) (out.getD 1 0) := by
      refine ⟨hI.1, hI.2.1, hhead_le_tail, hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2.1,
        hI.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.1, fun i hi z hz hce hlz => ?_⟩
      by_cases hih : i < head
      · exact hI.2.2.2.2.2.2.2.2 i hih z hz hce hlz
      · have hie : i = head := by wr_omega
        subst i
        have hqhi : qV.getD head 0 = u := by
          have h1 : qV[head]'(by have := hI.2.1; have := hI.2.2.2.1; wr_omega) =
              qV0[head]'(by have := hInv.2.1; have := hInv.2.2.2.1; wr_omega) := by
            have := congrArg (fun l => l[head]?) hq_eq
            simp only [List.getElem?_take, show head < head + 1 by wr_omega, ↓reduceIte,
              List.getElem?_eq_getElem (by have := hI.2.1; have := hI.2.2.2.1; wr_omega : head < qV.length),
              List.getElem?_eq_getElem (by have := hInv.2.1; have := hInv.2.2.2.1; wr_omega : head < qV0.length)] at this
            exact Option.some.inj this
          rw [List.getD_eq_getElem qV 0 (by have := hI.2.1; have := hI.2.2.2.1; wr_omega),
            h1, ← List.getD_eq_getElem qV0 0 (by have := hInv.2.1; have := hInv.2.2.2.1; wr_omega), hqhead]
        have hlab_eq : lab.getD z 0 = lab.getD z0 0 := by
          have h1 := (hmapB z hz).2.2.2.1; have h2 := (hmapB z0 hz0).2.2.2.1
          rw [hqhi] at hlz; dsimp only [u] at hlz; wr_omega
        obtain ⟨k, hk⟩ := hσ_cov z hz hce hlab_eq
        have hmod : σC^[k % p] z0 = σC^[k] z0 := by
          have hper_mul : ∀ m, σC^[m * p] z0 = z0 := fun m => by
            induction m with
            | zero => simp
            | succ m ihm =>
              rw [Nat.succ_mul, Function.iterate_add_apply, hper, ihm]
          conv_rhs => rw [← Nat.div_add_mod k p, Nat.add_comm, Function.iterate_add_apply,
            Nat.mul_comm, hper_mul]
        have hkm := hdone (k % p) (Nat.mod_lt k hp0)
        rw [hmod] at hkm
        rcases hk with hk1 | hk2
        · rwa [hk1] at hkm
        · rw [hk2, ht2_t0 z hz] at hkm; exact hkm
    sep_run
  · dsimp only [u] at hp_le
    wr_omega
  · have hp_ne : p ≠ 0 := by wr_omega
    simp [hp_ne]
  · exact ⟨le_refl p, houtl, rfl, fun _ _ h => h, hInv, fun _ hj => by wr_omega, le_refl tail0⟩

/-- BFS 3 on `M_comp` avoiding `onW`: seeds `Ω`, pops vertices from `qV`, scans each popped
vertex via `scanVert` (`lift_bfs3ScanVert`), and writes `[outV, outZ, found]` at `outTriple`. -/
wram_def lift_bfs3Start (scanVert : ℕ)
    (pT0, pT2, pLab, F, pΩ, lenΩ, t1Comp, onW, repFlag, visV, qV, outTriple) {
  mem[outTriple] := 0
  mem[outTriple + 1] := 0
  mem[outTriple + 2] := 0
  tail := 0
  for i in 0 .. lenΩ {
    w := mem[pΩ + i]
    if mem[visV + w] == 0 {
      mem[visV + w] := 1
      mem[qV + tail] := w
      tail := tail + 1
    }
    w := 0
  }
  head := 0
  while head < tail {
    u := mem[qV + head]
    rp := mem[repFlag + u]
    if rp {
      tail := scanVert(pT0, pT2, pLab, F, t1Comp, onW, visV, qV, tail, rp - 1, outTriple)
    }
    head := head + 1
    u := 0
    rp := 0
  }
  return mem[outTriple + 2]
}

def lift_bfs3StartSpec (w : ℕ) :
    Spec (ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
          List ℕ × List ℕ × List ℕ) where
  pre := fun (F, nCap, t0, t2, lab, isCompE, t1Comp, Ω, onW, repFlag, visV0, qV0, out0) args =>
    ⨆ (pT0 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pΩ : ℕ) (pT1C : ℕ) (pOnW : ℕ) (pRep : ℕ)
      (pVis : ℕ) (pQ : ℕ) (pOut : ℕ),
      ⌜args = [pT0, pT2, pLab, F, pΩ, Ω.length, pT1C, pOnW, pRep, pVis, pQ, pOut] ∧
        t0.length = F ∧ t2.length = F ∧ lab.length = F ∧ isCompE.length = F ∧
        t1Comp.length = F ∧ onW.length = nCap ∧ repFlag.length = nCap ∧
        visV0 = List.replicate nCap 0 ∧ qV0.length = nCap ∧ out0.length = 3 ∧
        (∀ z < F, t0.getD z 0 < F ∧ t0.getD (t0.getD z 0) 0 = z ∧
          t2.getD z 0 < F ∧ 0 < lab.getD z 0 ∧ lab.getD z 0 - 1 < nCap) ∧
        (∀ z < F, isCompE.getD (t0.getD z 0) 0 ≠ 0 ↔ isCompE.getD z 0 ≠ 0) ∧
        (∀ z < F, isCompE.getD z 0 ≠ 0 →
          let y := t1Comp.getD (t2.getD z 0) 0
          y < F ∧ isCompE.getD y 0 ≠ 0 ∧ lab.getD y 0 = lab.getD z 0) ∧
        (∀ a b, a < F → b < F → isCompE.getD a 0 ≠ 0 → isCompE.getD b 0 ≠ 0 →
          t1Comp.getD (t2.getD a 0) 0 = t1Comp.getD (t2.getD b 0) 0 → a = b) ∧
        (∀ z1 z2, z1 < F → z2 < F → isCompE.getD z1 0 ≠ 0 → isCompE.getD z2 0 ≠ 0 →
          lab.getD z1 0 = lab.getD z2 0 →
          ∃ k, (fun x => t1Comp.getD (t2.getD x 0) 0)^[k] z1 = z2 ∨
               (fun x => t1Comp.getD (t2.getD x 0) 0)^[k] z1 = t2.getD z2 0) ∧
        (∀ z < F, lab.getD (t0.getD (t2.getD z 0) 0) 0 = lab.getD (t0.getD z 0) 0) ∧
        (∀ u < nCap, repFlag.getD u 0 ≠ 0 →
          repFlag.getD u 0 - 1 < F ∧ isCompE.getD (repFlag.getD u 0 - 1) 0 ≠ 0 ∧
          lab.getD (repFlag.getD u 0 - 1) 0 - 1 = u) ∧
        (∀ z < F, isCompE.getD z 0 ≠ 0 → repFlag.getD (lab.getD z 0 - 1) 0 ≠ 0) ∧
        (∀ i < Ω.length, Ω.getD i 0 < nCap ∧ onW.getD (Ω.getD i 0) 0 = 0) ∧
        pT0 + F < 2 ^ w ∧ pT2 + F < 2 ^ w ∧ pLab + F < 2 ^ w ∧ pΩ + Ω.length < 2 ^ w ∧
        pT1C + F < 2 ^ w ∧ pOnW + nCap < 2 ^ w ∧ pRep + nCap < 2 ^ w ∧
        pVis + nCap < 2 ^ w ∧ pQ + nCap < 2 ^ w ∧ pOut + 3 < 2 ^ w ∧
        F < 2 ^ w ∧ nCap < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pT0 t0 * Assn.list pT2 t2 * Assn.list pLab lab * Assn.list pΩ Ω *
      Assn.list pT1C t1Comp * Assn.list pOnW onW * Assn.list pRep repFlag *
      Assn.list pVis visV0 * Assn.list pQ qV0 * Assn.list pOut out0
  post := fun (F, nCap, t0, t2, lab, isCompE, t1Comp, Ω, onW, repFlag, _visV0, _qV0, _out0) args ret =>
    ⨆ (pT0 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pΩ : ℕ) (pT1C : ℕ) (pOnW : ℕ) (pRep : ℕ)
      (pVis : ℕ) (pQ : ℕ) (pOut : ℕ) (visV' : List ℕ) (qV' : List ℕ) (tail : ℕ) (out' : List ℕ),
      ⌜args = [pT0, pT2, pLab, F, pΩ, Ω.length, pT1C, pOnW, pRep, pVis, pQ, pOut] ∧
        out'.length = 3 ∧ ret = out'.getD 2 0 ∧
        (∀ w0 ∈ Ω, visV'.getD w0 0 ≠ 0) ∧
        Bfs3VInv F nCap t0 lab isCompE onW Ω visV' qV' tail tail
          (out'.getD 2 0) (out'.getD 0 0) (out'.getD 1 0)⌝ *
      Assn.list pT0 t0 * Assn.list pT2 t2 * Assn.list pLab lab * Assn.list pΩ Ω *
      Assn.list pT1C t1Comp * Assn.list pOnW onW * Assn.list pRep repFlag *
      Assn.list pVis visV' * Assn.list pQ qV' * Assn.list pOut out'

/-- Pure fold for seeding `Ω` into `(visV, qV, tail)` in `lift_bfs3Start`. -/
def seedOmegaStep (Ω : List ℕ) : ℕ → List ℕ × List ℕ × ℕ → List ℕ × List ℕ × ℕ
  | 0, st => st
  | i + 1, st =>
    let (visV, qV, tail) := seedOmegaStep Ω i st
    let w := Ω.getD i 0
    if visV.getD w 0 = 0 then (visV.set w 1, qV.set tail w, tail + 1) else (visV, qV, tail)

private structure Bfs3StartLoopInv (F nCap : ℕ) (t0 lab isCompE onW Ω : List ℕ)
    (h : ℕ) (visV qV : List ℕ) (tail : ℕ) (out : List ℕ) : Prop where
  hout_l : out.length = 3
  hΩ_vis : ∀ w0 ∈ Ω, visV.getD w0 0 ≠ 0
  hI : Bfs3VInv F nCap t0 lab isCompE onW Ω visV qV h tail
    (out.getD 2 0) (out.getD 0 0) (out.getD 1 0)

set_option maxHeartbeats 800000 in
theorem lift_bfs3Start_meets {w : ℕ} {prog : Program} {f fScan : ℕ}
    (hp : prog.procs[f]? = some (lift_bfs3Start fScan))
    (hScan : Meets w prog fScan ((lift_bfs3ScanVertSpec w).withCost fun x _ =>
      95 * compDegV x.2.2.2.2.1 x.2.2.2.2.2.1 x.1 (x.2.2.2.2.1.getD x.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 - 1) + 45)) :
    Meets w prog f ((lift_bfs3StartSpec w).withCost fun x _ =>
      55 * x.2.2.2.2.2.2.2.1.length + 100 * x.2.1 + 100 * x.1 + 80) := by
  sep_enter ⟨F, nCap, t0, t2, lab, isCompE, t1Comp, Ω, onW, repFlag, visV0, qV0, out0⟩
    with ht0l ht2l hll hcel ht1cl hWl hrepl hvis0 hql houtl hmapB hce_t0 hσ_cl hσ_inj hσ_cov
         ht2_t0 hrep_ok hrep_cov hΩB hfit0 hfit2 hfitL hfitΩ hfit1C hfitW hfitRep hfitV hfitQ hfitOut
         hFfit hNfit hw1
  have hout_zero : ((out0.set 0 0).set 1 0).set 2 0 = [0, 0, 0] := by
    rcases List.length_eq_three.mp houtl with ⟨a, b, c, rfl⟩; rfl
  have hseed_inv : ∀ i ≤ Ω.length,
      let st := seedOmegaStep Ω i (visV0, qV0, 0)
      (∀ j < i, st.1.getD (Ω.getD j 0) 0 ≠ 0) ∧
      Bfs3VInv F nCap t0 lab isCompE onW Ω st.1 st.2.1 0 st.2.2 0 0 0 := by
    intro i; induction i with
    | zero =>
      intro _; refine ⟨fun _ h => by wr_omega, by simp [seedOmegaStep, hvis0], hql, le_refl 0, Nat.zero_le _,
        List.nodup_nil, fun v hv => by simp [seedOmegaStep, hvis0, hv], fun _ h => by simp [seedOmegaStep] at h,
        fun h => (h rfl).elim, fun _ h => by wr_omega⟩
    | succ i ih =>
      intro hi
      obtain ⟨hseed, hI⟩ := ih (by wr_omega)
      wr_set visV := (seedOmegaStep Ω i (visV0, qV0, 0)).1
      wr_set qV := (seedOmegaStep Ω i (visV0, qV0, 0)).2.1
      wr_set tail := (seedOmegaStep Ω i (visV0, qV0, 0)).2.2
      unfold seedOmegaStep; dsimp only
      have hΩi_lt : Ω.getD i 0 < nCap := (hΩB i (by wr_omega)).1
      have hΩi_onW : onW.getD (Ω.getD i 0) 0 = 0 := (hΩB i (by wr_omega)).2
      by_cases hvisw : visV.getD (Ω.getD i 0) 0 = 0
      · rw [ite_eq_left hvisw]
        have hv_not_q : Ω.getD i 0 ∉ qV.take tail := fun hm =>
          (by wr_omega : visV.getD (Ω.getD i 0) 0 ≠ 0 → False) ((hI.2.2.2.2.2.1 _ hΩi_lt).mpr hm)
        have htail_lt : tail < nCap := by
          have hcard : (qV.take tail).toFinset.card = tail := by
            rw [List.toFinset_card_of_nodup hI.2.2.2.2.1, List.length_take]
            have := hI.2.1; have := hI.2.2.2.1; wr_omega
          have hsub : insert (Ω.getD i 0) (qV.take tail).toFinset ⊆ Finset.range nCap := by
            intro x hx; simp only [Finset.mem_insert, List.mem_toFinset] at hx
            rw [Finset.mem_range]
            rcases hx with rfl | hx'; exact hΩi_lt; exact (hI.2.2.2.2.2.2.1 x hx').1
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (by simpa using hv_not_q), hcard, Finset.card_range] at hle
          wr_omega
        let visV' := visV.set (Ω.getD i 0) 1
        let qV' := qV.set tail (Ω.getD i 0)
        have htake_eq : qV'.take (tail + 1) = qV.take tail ++ [Ω.getD i 0] := by
          have htl_lt : tail < qV.length := by have := hI.2.1; wr_omega
          rw [List.take_succ_eq_append_getElem (by simp [qV', htl_lt])]
          simp only [qV', List.getElem_set_self, List.take_set_of_le (le_refl tail)]
        refine ⟨fun j hj => ?_, by rw [List.length_set, hI.1], by rw [List.length_set, hI.2.1], Nat.zero_le _, Nat.succ_le_of_lt htail_lt,
          by rw [htake_eq, List.nodup_append]; exact ⟨hI.2.2.2.2.1, List.nodup_singleton _, fun a ha b hb hEq => by
            rw [List.mem_singleton] at hb; subst hb; subst hEq; exact hv_not_q ha⟩,
          fun x hx => ?_, fun x hx => ?_, fun h0 => (h0 rfl).elim, fun _ h => by wr_omega⟩
        · have hltj : Ω.getD j 0 < nCap := (hΩB j (by wr_omega)).1
          rw [List.getD_eq_getElem visV' 0 (by rw [List.length_set, hI.1]; exact hltj), List.getElem_set]
          by_cases hji : j < i
          · split_ifs
            · exact Nat.one_ne_zero
            · rw [← List.getD_eq_getElem visV 0 (by have := hI.1; wr_omega)]; exact hseed j hji
          · have hje : j = i := by wr_omega
            subst hje; rw [ite_eq_left rfl]; exact Nat.one_ne_zero
        · rw [htake_eq, List.mem_append, List.mem_singleton,
            List.getD_eq_getElem visV' 0 (by rw [List.length_set, hI.1]; exact hx), List.getElem_set]
          by_cases hxw : Ω.getD i 0 = x
          · subst hxw; simp
          · rw [ite_eq_right hxw, ← List.getD_eq_getElem visV 0 (by have := hI.1; wr_omega),
              hI.2.2.2.2.2.1 x hx]
            constructor; exact Or.inl; rintro (h | h); exact h; exact (hxw h.symm).elim
        · rw [htake_eq, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx' | rfl
          · exact hI.2.2.2.2.2.2.1 x hx'
          · exact ⟨hΩi_lt, hΩi_onW, Ω.getD i 0, by rw [List.getD_eq_getElem Ω 0 (by wr_omega)]; exact List.getElem_mem _, .refl⟩
      · rw [ite_eq_right hvisw]
        refine ⟨fun j hj => ?_, hI⟩
        by_cases hji : j < i
        · exact hseed j hji
        · have hje : j = i := by wr_omega
          subst hje; exact hvisw
  sep_step; sep_step; sep_step -- write [0, 0, 0]
  rw [hout_zero]
  sep_step -- tail := 0
  sep_for fun i =>
      let st := seedOmegaStep Ω i (visV0, qV0, 0)
      ⟨[pT0, pT2, pLab, F, pΩ, Ω.length, pT1C, pOnW, pRep, pVis, pQ, pOut, st.2.2, i, 0, 0, 0, 0],
       i ≤ Ω.length, 45 * (Ω.length - i) + 100 * nCap + 100 * F + 35,
       [Assn.list pT0 t0, Assn.list pT2 t2, Assn.list pLab lab, Assn.list pΩ Ω,
        Assn.list pT1C t1Comp, Assn.list pOnW onW, Assn.list pRep repFlag,
        Assn.list pVis st.1, Assn.list pQ st.2.1, Assn.list pOut [0, 0, 0]]⟩
  · obtain ⟨_, hI⟩ := hseed_inv i (by wr_omega)
    obtain ⟨_, hI1⟩ := hseed_inv (i + 1) (by wr_omega)
    have hΩi_lt : Ω[i]'(by wr_omega) < nCap := by rw [← List.getD_eq_getElem Ω 0 (by wr_omega)]; exact (hΩB i hhi).1
    rw [show seedOmegaStep Ω (i + 1) (visV0, qV0, 0) =
        let st := seedOmegaStep Ω i (visV0, qV0, 0)
        let v := Ω.getD i 0
        if st.1.getD v 0 = 0 then (st.1.set v 1, st.2.1.set st.2.2 v, st.2.2 + 1) else st from rfl]
    dsimp only
    rw [List.getD_eq_getElem Ω 0 (by wr_omega)]
    sep_step -- w := mem[pΩ + i]
    have hΩi_vis : Ω[i]'(by wr_omega) < (seedOmegaStep Ω i (visV0, qV0, 0)).1.length := by
      rw [hI.1]; exact hΩi_lt
    sep_step with hvisw
    · rw [← List.getD_eq_getElem _ 0 (by have := hI.1; wr_omega)] at hvisw
      rw [ite_eq_left hvisw]
      have htl_lt : (seedOmegaStep Ω i (visV0, qV0, 0)).2.2 < nCap := by
        have h1 := hI1.2.2.2.1
        have hstep : seedOmegaStep Ω (i + 1) (visV0, qV0, 0) =
            ((seedOmegaStep Ω i (visV0, qV0, 0)).1.set (Ω[i]'hhi) 1,
             (seedOmegaStep Ω i (visV0, qV0, 0)).2.1.set (seedOmegaStep Ω i (visV0, qV0, 0)).2.2 (Ω[i]'hhi),
             (seedOmegaStep Ω i (visV0, qV0, 0)).2.2 + 1) := by
          rw [show seedOmegaStep Ω (i + 1) (visV0, qV0, 0) =
            let st := seedOmegaStep Ω i (visV0, qV0, 0)
            let w := Ω.getD i 0
            if st.1.getD w 0 = 0 then (st.1.set w 1, st.2.1.set st.2.2 w, st.2.2 + 1) else st from rfl]
          dsimp only; rw [List.getD_eq_getElem Ω 0 hhi, ite_eq_left hvisw]
        rw [hstep] at h1; exact Nat.lt_of_succ_le h1
      have htl_lt_q : (seedOmegaStep Ω i (visV0, qV0, 0)).2.2 < (seedOmegaStep Ω i (visV0, qV0, 0)).2.1.length := by
        rw [hI.2.1]; exact htl_lt
      sep_run
    · rw [← List.getD_eq_getElem _ 0 (by have := hI.1; wr_omega)] at hvisw
      rw [ite_eq_right hvisw]
      sep_run
  · -- After seeding `Ω`: run `while head < tail`!
    obtain ⟨hseed_s, hI_s⟩ := hseed_inv Ω.length (le_refl _)
    wr_set visV_s := (seedOmegaStep Ω Ω.length (visV0, qV0, 0)).1
    wr_set qV_s := (seedOmegaStep Ω Ω.length (visV0, qV0, 0)).2.1
    wr_set tail_s := (seedOmegaStep Ω Ω.length (visV0, qV0, 0)).2.2
    sep_step -- head := 0
    sep_while (fun (st : ℕ × List ℕ × List ℕ × ℕ × List ℕ) =>
        let h := st.1; let visV := st.2.1; let qV := st.2.2.1; let tail := st.2.2.2.1; let out := st.2.2.2.2
        (⟨[pT0, pT2, pLab, F, pΩ, Ω.length, pT1C, pOnW, pRep, pVis, pQ, pOut,
          tail, Ω.length, 0, h, 0, 0],
         Bfs3StartLoopInv F nCap t0 lab isCompE onW Ω h visV qV tail out,
         95 * (nCap - h) + 95 * unpoppedDegSum lab isCompE F nCap qV h + 15,
         [Assn.list pT0 t0, Assn.list pT2 t2, Assn.list pLab lab, Assn.list pΩ Ω,
          Assn.list pT1C t1Comp, Assn.list pOnW onW, Assn.list pRep repFlag,
          Assn.list pVis visV, Assn.list pQ qV, Assn.list pOut out]⟩ : SInv))
      (fun st => nCap - st.1) from (0, visV_s, qV_s, tail_s, [0, 0, 0]) with ⟨h, visV, qV, tail, out⟩
    · obtain ⟨hout_l, hΩ_vis, hI⟩ := hinv_1
      have hq_len : qV.length = nCap := hI.2.1
      have hht : h < nCap := by have := hI.2.2.2.1; wr_omega
      have hu_mem : qV[h]'(by wr_omega) ∈ qV.take tail := by
        have h1 : h < (qV.take tail).length := by rw [List.length_take]; have := hI.2.2.2.1; wr_omega
        have h2 : (qV.take tail)[h]'h1 = qV[h]'(by wr_omega) := List.getElem_take
        rw [← h2]; exact List.getElem_mem h1
      have hu_lt : qV[h]'(by wr_omega) < nCap := (hI.2.2.2.2.2.2.1 _ hu_mem).1
      have hnd_h1 : (qV.take (h + 1)).Nodup := by
        have hsub : qV.take (h + 1) = (qV.take tail).take (h + 1) := by
          rw [List.take_take, Nat.min_eq_left (by wr_omega)]
        rw [hsub]; exact hI.2.2.2.2.1.take
      have hdeg_step := unpoppedDegSum_step lab isCompE F nCap qV h (by wr_omega) hu_lt hnd_h1
      sep_step -- u := mem[qV + head]
      sep_step -- rp := mem[repFlag + u]
      subst hrp
      sep_step with hrp_ne
      · -- `repFlag[u] ≠ 0`: call `lift_bfs3ScanVert`!
        have hrp_ne' : repFlag.getD (qV[h]'(by wr_omega)) 0 ≠ 0 := by
          rw [List.getD_eq_getElem repFlag 0 (by wr_omega)]; exact hrp_ne
        obtain ⟨hz0_lt, hce0, hlab0⟩ := hrep_ok _ hu_lt hrp_ne'
        have hz0_eq : repFlag[qV[h]'(by wr_omega)]'(by wr_omega) - 1 = repFlag.getD (qV[h]'(by wr_omega)) 0 - 1 := by
          rw [List.getD_eq_getElem repFlag 0 (by wr_omega)]
        sep_step from (F, nCap, t0, t2, lab, isCompE, t1Comp, onW, Ω, visV, qV, h, tail,
          repFlag[qV[h]'(by wr_omega)]'(by wr_omega) - 1, out)
        · have hΩ_vis' : ∀ w0 ∈ Ω, visV'.getD w0 0 ≠ 0 := by
            intro w0 hw0
            have hw0_lt : w0 < nCap := by
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw0
              have := (hΩB j hj).1; rwa [List.getD_eq_getElem Ω 0 hj] at this
            exact h_3 w0 hw0_lt (hΩ_vis w0 hw0)
          have hdeg_eq : unpoppedDegSum lab isCompE F nCap qV' (h + 1) =
              unpoppedDegSum lab isCompE F nCap qV (h + 1) := by
            unfold unpoppedDegSum; rw [h_2]
          sep_run
          · rw [hdeg_eq, hz0_eq, hlab0, hdeg_step]; wr_omega
          · exact ⟨h_1, hΩ_vis', h_4⟩
        · rw [hz0_eq]
          exact fun z hz hce hlab => hσ_cov _ z hz0_lt hz hce0 hce hlab.symm
        · rw [hz0_eq]; exact hce0
        · rw [hz0_eq, List.getD_eq_getElem qV 0 (by wr_omega), hlab0]
      · -- `repFlag[u] = 0`:
        have hrp0' : repFlag.getD (qV[h]'(by wr_omega)) 0 = 0 := by
          rw [List.getD_eq_getElem repFlag 0 (by wr_omega)]; exact hrp_ne
        have hI' : Bfs3VInv F nCap t0 lab isCompE onW Ω visV qV (h + 1) tail
            (out.getD 2 0) (out.getD 0 0) (out.getD 1 0) := by
          refine ⟨hI.1, hI.2.1, by wr_omega, hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2.1,
            hI.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.1, fun i hi z hz hce hlz => ?_⟩
          by_cases hih : i < h
          · exact hI.2.2.2.2.2.2.2.2 i hih z hz hce hlz
          · have hie : i = h := by wr_omega
            subst hie
            rw [List.getD_eq_getElem qV 0 (by wr_omega)] at hlz
            have hne := hrep_cov z hz hce
            rw [hlz] at hne
            exact (hne hrp0').elim
        sep_run
        exact ⟨hout_l, hΩ_vis, hI'⟩
    · obtain ⟨hout_l, hΩ_vis, hI⟩ := hinv_1
      have hheq : h = tail := by have := hI.2.2.1; wr_omega
      subst hheq
      have hout2_eq : out[2]'(by wr_omega) = out.getD 2 0 := (List.getD_eq_getElem out 0 (by wr_omega)).symm
      have hh_le : h ≤ nCap := hI.2.2.2.1
      sep_run
      sep_exists pT0, pT2, pLab, pΩ, pT1C, pOnW, pRep, pVis, pQ, pOut, visV, qV, h, out
    · have hdeg0 := unpoppedDegSum_zero lab isCompE F nCap qV_s
      wr_omega
    · refine ⟨rfl, fun w0 hw0 => ?_, hI_s⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw0
      have h := hseed_s j hj
      rwa [List.getD_eq_getElem Ω 0 hj] at h

/-! ## Section 5: `lift_rotToReachIn` and `lift_stackLoopErase` (`O(F + 1)` amortized) -/

/-- Bounded rotation around `v₀` via `t1Comp ∘ t2` matching `LiftInputData.rotToReachInLoop`. -/
def rotToReachInList (t2 t1Comp inR : List ℕ) : ℕ → ℕ → ℕ
  | 0, z => t2.getD z 0
  | fuel + 1, z =>
    if inR.getD (t2.getD z 0) 0 ≠ 0 then t2.getD z 0
    else rotToReachInList t2 t1Comp inR fuel (t1Comp.getD (t2.getD z 0) 0)

/-- Rotate around `v₀` until hitting `inR[t2[z]] ≠ 0`, returning `t2[z]` (`O(F + 1)`). -/
wram_def lift_rotToReachIn (pT2, t1Comp, inR, F, zIn) {
  z := zIn
  rem := F
  while rem {
    tz := mem[pT2 + z]
    if mem[inR + tz] {
      rem := 0
    } else {
      z := mem[t1Comp + tz]
      rem := rem - 1
    }
    tz := 0
  }
  return mem[pT2 + z]
}

def lift_rotToReachInSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (F, t2, t1Comp, inR, zIn) args =>
    ⨆ (pT2 : ℕ) (pT1C : ℕ) (pInR : ℕ),
      ⌜args = [pT2, pT1C, pInR, F, zIn] ∧
        t2.length = F ∧ t1Comp.length = F ∧ inR.length = F ∧ zIn < F ∧
        (∀ x < F, t2.getD x 0 < F ∧ t1Comp.getD x 0 < F) ∧
        pT2 + F < 2 ^ w ∧ pT1C + F < 2 ^ w ∧ pInR + F < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pT2 t2 * Assn.list pT1C t1Comp * Assn.list pInR inR
  post := fun (F, t2, t1Comp, inR, zIn) args ret =>
    ⨆ (pT2 : ℕ) (pT1C : ℕ) (pInR : ℕ),
      ⌜args = [pT2, pT1C, pInR, F, zIn] ∧ ret = rotToReachInList t2 t1Comp inR F zIn⌝ *
      Assn.list pT2 t2 * Assn.list pT1C t1Comp * Assn.list pInR inR

private structure RotReachInv (F : ℕ) (t2 t1Comp inR : List ℕ) (zIn rem z : ℕ) : Prop where
  hrem : rem ≤ F
  hz : z < F
  heq : rotToReachInList t2 t1Comp inR rem z = rotToReachInList t2 t1Comp inR F zIn

theorem lift_rotToReachIn_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some lift_rotToReachIn) :
    Meets w prog f ((lift_rotToReachInSpec w).withCost fun x _ => 55 * x.1 + 30) := by
  sep_enter ⟨F, t2, t1Comp, inR, zIn⟩ with ht2l ht1cl hrl hzIn hB hfit2 hfit1C hfitR hw1
  sep_step -- z := zIn
  sep_step -- rem := F
  sep_while (fun (st : ℕ × ℕ) =>
      (⟨[pT2, pT1C, pInR, F, zIn, st.2, st.1, 0],
       RotReachInv F t2 t1Comp inR zIn st.1 st.2,
       45 * st.1 + 10,
       [Assn.list pT2 t2, Assn.list pT1C t1Comp, Assn.list pInR inR]⟩ : SInv))
    (fun st => st.1) from (F, zIn) with ⟨rem, z⟩
  · obtain ⟨hrem_le, hz_lt, heq⟩ := hinv
    cases rem with
    | zero => wr_omega
    | succ rem' =>
      have ht2z_lt : t2[z]'(by wr_omega) < F := by rw [← List.getD_eq_getElem t2 0 (by wr_omega)]; exact (hB z hz_lt).1
      have ht1c_lt : t1Comp[t2[z]'(by wr_omega)]'(by wr_omega) < F := by
        rw [← List.getD_eq_getElem t1Comp 0 (by wr_omega)]; exact (hB _ ht2z_lt).2
      sep_step -- tz := mem[pT2 + z]
      sep_step with htz_in
      · have htz_in' : inR.getD (t2.getD z 0) 0 ≠ 0 := by
          rw [List.getD_eq_getElem t2 0 (by wr_omega), List.getD_eq_getElem inR 0 (by wr_omega)]; exact htz_in
        have heq0 : rotToReachInList t2 t1Comp inR 0 z = rotToReachInList t2 t1Comp inR F zIn := by
          rw [← heq]; unfold rotToReachInList; rw [ite_eq_left htz_in']
        sep_run
        exact ⟨Nat.zero_le F, hz_lt, heq0⟩
      · have htz_in' : ¬ inR.getD (t2.getD z 0) 0 ≠ 0 := by
          rw [List.getD_eq_getElem t2 0 (by wr_omega), List.getD_eq_getElem inR 0 (by wr_omega)]; wr_omega
        have heq' : rotToReachInList t2 t1Comp inR rem' (t1Comp[t2[z]'(by wr_omega)]'(by wr_omega)) =
            rotToReachInList t2 t1Comp inR F zIn := by
          rw [← heq, show rotToReachInList t2 t1Comp inR (rem' + 1) z =
            if inR.getD (t2.getD z 0) 0 ≠ 0 then t2.getD z 0
            else rotToReachInList t2 t1Comp inR rem' (t1Comp.getD (t2.getD z 0) 0) from rfl,
            ite_eq_right htz_in', List.getD_eq_getElem t2 0 (by wr_omega), List.getD_eq_getElem t1Comp 0 (by wr_omega)]
        sep_run
        subst_vars
        exact ⟨by wr_omega, ht1c_lt, heq'⟩
  · obtain ⟨_, hz_lt, heq⟩ := hinv
    sep_run
    rw [← heq, rotToReachInList, List.getD_eq_getElem t2 0 (by wr_omega)]
  · exact ⟨le_refl F, hzIn, rfl⟩

/-- Pure list-level `stackLoopEraseAux` matching `LiftInputData.stackLoopEraseAux`. -/
def stackLoopEraseList (t0 lab t1Comp : List ℕ) (v0 : ℕ) :
    ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, _, stk => stk
  | fuel + 1, cur, stk =>
    let u := lab.getD cur 0 - 1
    let stk' :=
      match stk.findIdx? (fun p => p.2 == u) with
      | some idx => stk.take idx ++ [(cur, u)]
      | none => stk ++ [(cur, u)]
    let nxt := t1Comp.getD (t0.getD cur 0) 0
    if lab.getD nxt 0 - 1 = v0 then stk'
    else stackLoopEraseList t0 lab t1Comp v0 fuel nxt stk'

/-- Exact invariant between the arrays `(stkF, stkV, posV, top)` and the pure stack `stk`. -/
def StackPosInv (F nCap : ℕ) (stk : List (ℕ × ℕ)) (stkF stkV posV : List ℕ) : Prop :=
  stkF.length = F ∧ stkV.length = F ∧ posV.length = nCap ∧ stk.length ≤ F ∧
  (stk.map Prod.snd).Nodup ∧
  (∀ i (hi : i < stk.length),
    stk[i].1 < F ∧ stk[i].2 < nCap ∧
    stkF.getD i 0 = stk[i].1 ∧ stkV.getD i 0 = stk[i].2) ∧
  (∀ u < nCap,
    (posV.getD u 0 = 0 ∧ ∀ p ∈ stk, p.2 ≠ u) ∨
    (∃ idx, ∃ hidx : idx < stk.length, posV.getD u 0 = idx + 1 ∧ stk[idx].2 = u))

/-- Stack loop-erasure walk in `O(F + 1)` amortized time using `posV[0..nCap-1]`.
Writes `C_D` into `stkF[0..len-1]` and `D_algo` into `stkV[0..len-1]`, returning `len`. -/
wram_def lift_stackLoopErase (pT0, pLab, t1Comp, F, v0, a, posV, stkF, stkV) {
  cur := a
  top := 0
  rem := F
  while rem {
    u := mem[pLab + cur] - 1
    p := mem[posV + u]
    if p {
      target := p - 1
      while target < top {
        top := top - 1
        w := mem[stkV + top]
        mem[posV + w] := 0
        w := 0
      }
      target := 0
    }
    mem[stkF + top] := cur
    mem[stkV + top] := u
    top := top + 1
    mem[posV + u] := top
    nxt := mem[t1Comp + mem[pT0 + cur]]
    if mem[pLab + nxt] - 1 == v0 {
      rem := 0
    } else {
      cur := nxt
      rem := rem - 1
    }
    u := 0
    p := 0
    nxt := 0
  }
  return top
}

def lift_stackLoopEraseSpec (w : ℕ) :
    Spec (ℕ × ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (F, nCap, t0, lab, t1Comp, v0, a, posV0, stkF0, stkV0) args =>
    ⨆ (pT0 : ℕ) (pLab : ℕ) (pT1C : ℕ) (pPos : ℕ) (pStkF : ℕ) (pStkV : ℕ),
      ⌜args = [pT0, pLab, pT1C, F, v0, a, pPos, pStkF, pStkV] ∧
        t0.length = F ∧ lab.length = F ∧ t1Comp.length = F ∧
        posV0 = List.replicate nCap 0 ∧ stkF0.length = F ∧ stkV0.length = F ∧
        a < F ∧ v0 < nCap ∧
        (∀ x < F, t0.getD x 0 < F ∧ t1Comp.getD x 0 < F ∧
          0 < lab.getD x 0 ∧ lab.getD x 0 - 1 < nCap) ∧
        pT0 + F < 2 ^ w ∧ pLab + F < 2 ^ w ∧ pT1C + F < 2 ^ w ∧
        pPos + nCap < 2 ^ w ∧ pStkF + F < 2 ^ w ∧ pStkV + F < 2 ^ w ∧
        F + 1 < 2 ^ w ∧ nCap < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pT0 t0 * Assn.list pLab lab * Assn.list pT1C t1Comp *
      Assn.list pPos posV0 * Assn.list pStkF stkF0 * Assn.list pStkV stkV0
  post := fun (F, nCap, t0, lab, t1Comp, v0, a, _posV0, _stkF0, _stkV0) args ret =>
    ⨆ (pT0 : ℕ) (pLab : ℕ) (pT1C : ℕ) (pPos : ℕ) (pStkF : ℕ) (pStkV : ℕ)
      (posV' : List ℕ) (stkF' : List ℕ) (stkV' : List ℕ),
      let res := stackLoopEraseList t0 lab t1Comp v0 F a []
      ⌜args = [pT0, pLab, pT1C, F, v0, a, pPos, pStkF, pStkV] ∧
        ret = res.length ∧
        stkF'.length = F ∧ stkV'.length = F ∧ posV'.length = nCap ∧
        stkF'.take ret = res.map Prod.fst ∧
        stkV'.take ret = res.map Prod.snd⌝ *
      Assn.list pT0 t0 * Assn.list pLab lab * Assn.list pT1C t1Comp *
      Assn.list pPos posV' * Assn.list pStkF stkF' * Assn.list pStkV stkV'

private structure StackEraseInv (F nCap : ℕ) (t0 lab t1Comp : List ℕ) (v0 a : ℕ)
    (rem cur : ℕ) (stk : List (ℕ × ℕ)) (posV stkF stkV : List ℕ) : Prop where
  hrem : rem ≤ F
  hcur : cur < F
  hsum : stk.length + rem ≤ F
  hInv : StackPosInv F nCap stk stkF stkV posV
  heq : stackLoopEraseList t0 lab t1Comp v0 rem cur stk = stackLoopEraseList t0 lab t1Comp v0 F a []

private structure PopStkInv (F nCap idx : ℕ) (stk : List (ℕ × ℕ)) (stkF stkV : List ℕ)
    (t : ℕ) (posV_i : List ℕ) : Prop where
  hidx : idx ≤ t
  ht : t ≤ stk.length
  hInv : StackPosInv F nCap (stk.take t) stkF stkV posV_i

set_option maxHeartbeats 800000 in
theorem lift_stackLoopErase_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some lift_stackLoopErase) :
    Meets w prog f ((lift_stackLoopEraseSpec w).withCost fun x _ => 200 * x.1 + 45) := by
  sep_enter ⟨F, nCap, t0, lab, t1Comp, v0, a, posV0, stkF0, stkV0⟩
    with ht0l hll ht1cl hpos0 hsf0l hsv0l ha_lt hv0_lt hB
         hfit0 hfitL hfit1C hfitPos hfitSF hfitSV hFfit hNfit hw1
  sep_step; sep_step; sep_step -- cur := a; top := 0; rem := F
  sep_while (fun (st : ℕ × ℕ × List (ℕ × ℕ) × List ℕ × List ℕ × List ℕ) =>
      let rem := st.1; let cur := st.2.1; let stk := st.2.2.1
      let posV := st.2.2.2.1; let stkF := st.2.2.2.2.1; let stkV := st.2.2.2.2.2
      (⟨[pT0, pLab, pT1C, F, v0, a, pPos, pStkF, pStkV, cur, stk.length, rem, 0, 0, 0, 0, 0],
       StackEraseInv F nCap t0 lab t1Comp v0 a rem cur stk posV stkF stkV,
       145 * rem + 45 * (rem + stk.length) + 10,
       [Assn.list pT0 t0, Assn.list pLab lab, Assn.list pT1C t1Comp,
        Assn.list pPos posV, Assn.list pStkF stkF, Assn.list pStkV stkV]⟩ : SInv))
    (fun st => st.1) from (F, a, [], posV0, stkF0, stkV0) with ⟨rem, cur, stk, posV, stkF, stkV⟩
  · obtain ⟨hrem_le, hcur_lt, hstk_rem, hInv, heq⟩ := hinv
    cases rem with
    | zero => wr_omega
    | succ rem' =>
      have hlab_cur := (hB cur hcur_lt).2.2
      have hlab_c : 0 < lab[cur]'(by wr_omega) ∧ lab[cur]'(by wr_omega) - 1 < nCap := by
        rw [← List.getD_eq_getElem lab 0 (by wr_omega)]; exact hlab_cur
      let u := lab[cur]'(by wr_omega) - 1
      have hu_d : lab.getD cur 0 - 1 = u := by rw [List.getD_eq_getElem lab 0 (by wr_omega)]
      have hpos_len : posV.length = nCap := hInv.2.2.1
      sep_step -- u := mem[pLab + cur] - 1
      subst hu_1
      sep_step -- p := mem[posV + u]
      subst hp_1
      have hpos_spec := hInv.2.2.2.2.2.2 u hlab_c.2
      sep_step with hpu
      · -- `posV[u] ≠ 0`: `u` is at `target := posV[u] - 1 < stk.length`!
        have hpu' : posV.getD u 0 ≠ 0 := by rw [List.getD_eq_getElem posV 0 (by have := hInv.2.2.1; wr_omega)]; exact hpu
        obtain ⟨idx, hidx_lt, hpos_idx, hstk_idx⟩ := hpos_spec.resolve_left (fun h => hpu' h.1)
        have hfind_eq : stk.findIdx? (fun q => q.2 == u) = some idx := by
          rw [List.findIdx?_eq_some_iff_getElem]
          refine ⟨hidx_lt, by simp [hstk_idx], fun j hj => ?_⟩
          simp only [beq_iff_eq]
          intro hju
          have hnd := hInv.2.2.2.2.1
          have h1 : (stk.map Prod.snd)[j]'(by simp; wr_omega) = (stk.map Prod.snd)[idx]'(by simp; exact hidx_lt) := by
            simp [hju, hstk_idx]
          have := (List.Nodup.getElem_inj_iff hnd).mp h1
          wr_omega
        have htarget_eq : posV[u]'(by have := hInv.2.2.1; wr_omega) - 1 = idx := by
          rw [← List.getD_eq_getElem posV 0 (by have := hInv.2.2.1; wr_omega), hpos_idx]; wr_omega
        have hpos_val : posV[u]'(by have := hInv.2.2.1; wr_omega) = idx + 1 := by
          rw [← List.getD_eq_getElem posV 0 (by have := hInv.2.2.1; wr_omega)]; exact hpos_idx
        sep_step -- seq_assoc
        sep_step -- target := p - 1
        subst htarget
        rw [htarget_eq]
        sep_step -- seq_assoc
        sep_while (fun (st : ℕ × List ℕ) =>
            (⟨[pT0, pLab, pT1C, F, v0, a, pPos, pStkF, pStkV, cur, st.1, rem' + 1, u, idx + 1, idx, 0, 0],
             PopStkInv F nCap idx stk stkF stkV st.1 st.2,
             45 * (st.1 - idx) + 145 * rem' + 45 * (rem' + idx) + 130,
             [Assn.list pT0 t0, Assn.list pLab lab, Assn.list pT1C t1Comp,
              Assn.list pPos st.2, Assn.list pStkF stkF, Assn.list pStkV stkV]⟩ : SInv))
          (fun st => st.1 - idx) from (stk.length, posV) with ⟨t, posV_i⟩
        · obtain ⟨hidx_le, ht_le, hIi⟩ := hinv
          have htm1_lt : t - 1 < stk.length := by wr_omega
          have hget_w : stkV[t - 1]'(by have := hIi.2.1; have := hInv.2.2.2.1; wr_omega) = stk[t - 1].2 := by
            have h1 := (hIi.2.2.2.2.2.1 (t - 1) (by rw [List.length_take]; wr_omega)).2.2.2
            rw [List.getD_eq_getElem stkV 0 (by have := hIi.2.1; have := hInv.2.2.2.1; wr_omega),
              List.getElem_take] at h1
            exact h1
          have hw_lt : stk[t - 1].2 < nCap := (hInv.2.2.2.2.2.1 (t - 1) htm1_lt).2.1
          let posV_i' := posV_i.set (stk[t - 1].2) 0
          have hIi' : StackPosInv F nCap (stk.take (t - 1)) stkF stkV posV_i' := by
            have htl : (stk.take (t - 1)).length = t - 1 := by rw [List.length_take]; wr_omega
            refine ⟨hIi.1, hIi.2.1, by simp [posV_i', hIi.2.2.1], by wr_omega,
              by rw [List.map_take]; exact hInv.2.2.2.2.1.take,
              fun j hj => ?_, fun x hx => ?_⟩
            · have hjt : j < t - 1 := by wr_omega
              have h1 := hIi.2.2.2.2.2.1 j (by rw [List.length_take]; wr_omega)
              simpa [List.getElem_take] using h1
            · rw [List.getD_eq_getElem posV_i' 0 (by simp [posV_i', hIi.2.2.1, hx]), List.getElem_set]
              by_cases hxw : stk[t - 1].2 = x
              · rw [ite_eq_left hxw]; left
                refine ⟨rfl, fun q hq hqx => ?_⟩
                obtain ⟨j, hj, hgetj⟩ := List.mem_iff_getElem.mp hq
                rw [List.getElem_take] at hgetj
                have hnd := hInv.2.2.2.2.1
                have h1 : (stk.map Prod.snd)[j]'(by simp; wr_omega) =
                    (stk.map Prod.snd)[t - 1]'(by simp; exact htm1_lt) := by
                  simp [hgetj, hqx, hxw]
                have := (List.Nodup.getElem_inj_iff hnd).mp h1
                wr_omega
              · rw [ite_eq_right hxw, ← List.getD_eq_getElem posV_i 0 (by have := hIi.2.2.1; wr_omega)]
                rcases hIi.2.2.2.2.2.2 x hx with ⟨h0, hnot⟩ | ⟨j, hj, hpj, hsj⟩
                · exact Or.inl ⟨h0, fun q hq => hnot q (List.take_subset_take_left stk (by wr_omega) hq)⟩
                · have hjt : j < t - 1 := by
                    have hjt' : j < t := by rw [List.length_take] at hj; wr_omega
                    by_contra hge; have hje : j = t - 1 := by wr_omega
                    subst hje; rw [List.getElem_take] at hsj; exact hxw hsj
                  exact Or.inr ⟨j, by wr_omega, hpj, by simpa [List.getElem_take] using hsj⟩
          have htm1_sv : t - 1 < stkV.length := by have := hIi.2.1; have := hInv.2.2.2.1; wr_omega
          have hw_pos : stk[t - 1].2 < posV_i.length := by rw [hIi.2.2.1]; exact hw_lt
          sep_step -- top := top - 1
          sep_step -- w := mem[stkV + top]
          subst w_1
          rw [hget_w]
          sep_run
          exact ⟨by wr_omega, by wr_omega, hIi'⟩
        · obtain ⟨hidx_le, ht_le, hI1⟩ := hinv
          have ht_eq : t = idx := by wr_omega
          subst ht_eq
          have htake_len : (stk.take t).length = t := by rw [List.length_take]; wr_omega
          have hu_not_take : ∀ q ∈ stk.take t, q.2 ≠ u := fun q hq hqu => by
            obtain ⟨j, hj, hgetj⟩ := List.mem_iff_getElem.mp hq
            rw [List.getElem_take] at hgetj
            have h1 : (stk.map Prod.snd)[j]'(by simp; wr_omega) =
                (stk.map Prod.snd)[t]'(by simp; exact hidx_lt) := by
              simp [hgetj, hqu, hstk_idx]
            have := (List.Nodup.getElem_inj_iff hInv.2.2.2.2.1).mp h1
            wr_omega
          let stk' := stk.take t ++ [(cur, u)]
          let stkF' := stkF.set t cur
          let stkV' := stkV.set t u
          let posV' := posV_i.set u (t + 1)
          have hInv' : StackPosInv F nCap stk' stkF' stkV' posV' := by
            refine ⟨by simp [stkF', hI1.1], by simp [stkV', hI1.2.1], by simp [posV', hI1.2.2.1],
              by simp [stk', htake_len]; wr_omega,
              by simp only [stk', List.map_append, List.map_singleton, List.nodup_append, List.nodup_singleton, true_and]
                 exact ⟨hI1.2.2.2.2.1, fun a ha b hb hEq => by
                   rw [List.mem_singleton] at hb; subst hb; subst hEq
                   obtain ⟨q, hq, hqu⟩ := List.mem_map.mp ha; exact hu_not_take q hq hqu⟩,
              fun j hj => ?_, fun x hx => ?_⟩
            · simp only [stk', List.length_append, htake_len, List.length_singleton] at hj
              by_cases hjt : j < t
              · have hget : stk'[j]'(by simp [stk', htake_len]; wr_omega) = (stk.take t)[j]'(by wr_omega) :=
                  List.getElem_append_left (by wr_omega)
                rw [hget]
                have h1 := hI1.2.2.2.2.2.1 j (by wr_omega)
                refine ⟨h1.1, h1.2.1, ?_, ?_⟩
                · rw [List.getD_eq_getElem stkF' 0 (by simp [stkF', hI1.1]; wr_omega),
                    List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem stkF 0 (by have := hI1.1; wr_omega)]
                  exact h1.2.2.1
                · rw [List.getD_eq_getElem stkV' 0 (by simp [stkV', hI1.2.1]; wr_omega),
                    List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem stkV 0 (by have := hI1.2.1; wr_omega)]
                  exact h1.2.2.2
              · have hje : j = t := by wr_omega
                subst j
                have hget : stk'[t]'(by simp [stk', htake_len]) = (cur, u) := by
                  rw [List.getElem_append_right (by wr_omega)]; simp [htake_len]
                rw [hget]
                refine ⟨hcur_lt, hlab_c.2, ?_, ?_⟩
                · rw [List.getD_eq_getElem stkF' 0 (by simp [stkF', hI1.1]; wr_omega), List.getElem_set_self]
                · rw [List.getD_eq_getElem stkV' 0 (by simp [stkV', hI1.2.1]; wr_omega), List.getElem_set_self]
            · rw [List.getD_eq_getElem posV' 0 (by simp [posV', hI1.2.2.1, hx]), List.getElem_set]
              by_cases hxu : u = x
              · subst hxu; rw [ite_eq_left rfl]; right
                refine ⟨t, by simp [stk', htake_len], rfl, ?_⟩
                rw [List.getElem_append_right (by wr_omega)]; simp [htake_len]
              · rw [ite_eq_right hxu, ← List.getD_eq_getElem posV_i 0 (by have := hI1.2.2.1; wr_omega)]
                rcases hI1.2.2.2.2.2.2 x hx with ⟨h0, hnot⟩ | ⟨j, hj, hpj, hsj⟩
                · left; refine ⟨h0, fun q hq => ?_⟩
                  simp only [stk', List.mem_append, List.mem_singleton] at hq
                  rcases hq with h1 | rfl; exact hnot q h1; exact hxu
                · right; refine ⟨j, by simp [stk', htake_len]; wr_omega, hpj, ?_⟩
                  rw [List.getElem_append_left hj]; exact hsj
          have ht0_lt : t0[cur]'(by wr_omega) < F := by rw [← List.getD_eq_getElem t0 0 (by wr_omega)]; exact (hB cur hcur_lt).1
          have hnxt_lt : t1Comp[t0[cur]'(by wr_omega)]'(by wr_omega) < F := by
            rw [← List.getD_eq_getElem t1Comp 0 (by wr_omega)]; exact (hB _ ht0_lt).2.1
          have hlab_nxt : 0 < lab[t1Comp[t0[cur]'(by wr_omega)]'(by wr_omega)]'(by wr_omega) := by
            rw [← List.getD_eq_getElem lab 0 (by wr_omega)]; exact (hB _ hnxt_lt).2.2.1
          have hstep_eq : stackLoopEraseList t0 lab t1Comp v0 (rem' + 1) cur stk =
              if lab.getD (t1Comp.getD (t0.getD cur 0) 0) 0 - 1 = v0 then stk'
              else stackLoopEraseList t0 lab t1Comp v0 rem' (t1Comp.getD (t0.getD cur 0) 0) stk' := by
            rw [show stackLoopEraseList t0 lab t1Comp v0 (rem' + 1) cur stk =
              let u0 := lab.getD cur 0 - 1
              let stk0 := match stk.findIdx? (fun p => p.2 == u0) with
                | some idx => stk.take idx ++ [(cur, u0)]
                | none => stk ++ [(cur, u0)]
              let nxt := t1Comp.getD (t0.getD cur 0) 0
              if lab.getD nxt 0 - 1 = v0 then stk0 else stackLoopEraseList t0 lab t1Comp v0 rem' nxt stk0 from rfl]
            dsimp only; rw [hu_d, hfind_eq]
          have ht_sf : t < stkF.length := by have := hI1.1; have := hInv.2.2.2.1; wr_omega
          have ht_sv : t < stkV.length := by have := hI1.2.1; have := hInv.2.2.2.1; wr_omega
          have hu_pos : u < posV_i.length := by rw [hI1.2.2.1]; exact hlab_c.2
          sep_step -- target := 0
          sep_step; sep_step; sep_step; sep_step; sep_step -- 3 stores + top+1 + nxt
          subst hnxt
          have hnxt_d : t1Comp.getD (t0.getD cur 0) 0 = t1Comp[t0[cur]'(by wr_omega)]'(by wr_omega) := by
            rw [List.getD_eq_getElem t0 0 (by wr_omega), List.getD_eq_getElem t1Comp 0 (by wr_omega)]
          sep_step with hhit
          · have hhit' : lab.getD (t1Comp.getD (t0.getD cur 0) 0) 0 - 1 = v0 := by
              rw [hnxt_d, List.getD_eq_getElem lab 0 (by wr_omega)]; exact hhit
            have hstk'_len : stk'.length = t + 1 := by simp [stk', htake_len]
            have hinv_end : StackEraseInv F nCap t0 lab t1Comp v0 a 0 cur stk' posV' stkF' stkV' :=
              ⟨Nat.zero_le F, hcur_lt, by wr_omega, hInv', by rw [← heq, hstep_eq, ite_eq_left hhit']; rfl⟩
            sep_run
            sep_exists (0, cur, stk', posV', stkF', stkV')
          · have hhit' : ¬ lab.getD (t1Comp.getD (t0.getD cur 0) 0) 0 - 1 = v0 := by
              rw [hnxt_d, List.getD_eq_getElem lab 0 (by wr_omega)]; exact hhit
            have hstk'_len : stk'.length = t + 1 := by simp [stk', htake_len]
            have hinv_nxt : StackEraseInv F nCap t0 lab t1Comp v0 a rem' (t1Comp[t0[cur]'(by wr_omega)]'(by wr_omega)) stk' posV' stkF' stkV' :=
              ⟨by wr_omega, hnxt_lt, by wr_omega, hInv', by rw [← heq, hstep_eq, ite_eq_right hhit', hnxt_d]⟩
            sep_run
            sep_exists (rem', t1Comp[t0[cur]'(by wr_omega)]'(by wr_omega), stk', posV', stkF', stkV')
        · exact ⟨le_of_lt hidx_lt, le_refl _, by simpa using hInv⟩
      · -- `posV[u] = 0`: `u` is NOT on `stk`; push `(cur, u)` directly!
        have hpu' : posV.getD u 0 = 0 := by rw [List.getD_eq_getElem posV 0 (by have := hInv.2.2.1; wr_omega)]; exact hpu
        have hu_not_stk : ∀ q ∈ stk, q.2 ≠ u := by
          rcases hpos_spec with ⟨_, hnot⟩ | ⟨_, _, hpos_eq, _⟩
          · exact hnot
          · wr_omega
        have hfind_none : stk.findIdx? (fun q => q.2 == u) = none := by
          rw [List.findIdx?_eq_none_iff]
          intro q hq; simp [hu_not_stk q hq]
        let stk' := stk ++ [(cur, u)]
        let stkF' := stkF.set stk.length cur
        let stkV' := stkV.set stk.length u
        let posV' := posV.set u (stk.length + 1)
        have hInv' : StackPosInv F nCap stk' stkF' stkV' posV' := by
          refine ⟨by simp [stkF', hInv.1], by simp [stkV', hInv.2.1], by simp [posV', hInv.2.2.1],
            by simp [stk']; wr_omega,
            by simp only [stk', List.map_append, List.map_singleton, List.nodup_append, List.nodup_singleton, true_and]
               exact ⟨hInv.2.2.2.2.1, fun a ha b hb hEq => by
                 rw [List.mem_singleton] at hb; subst hb; subst hEq
                 obtain ⟨q, hq, hqu⟩ := List.mem_map.mp ha; exact hu_not_stk q hq hqu⟩,
            fun j hj => ?_, fun x hx => ?_⟩
          · simp only [stk', List.length_append, List.length_singleton] at hj
            by_cases hjs : j < stk.length
            · have hget : stk'[j]'(by simp [stk']; wr_omega) = stk[j]'hjs := List.getElem_append_left hjs
              rw [hget]
              have h1 := hInv.2.2.2.2.2.1 j hjs
              refine ⟨h1.1, h1.2.1, ?_, ?_⟩
              · rw [List.getD_eq_getElem stkF' 0 (by simp [stkF', hInv.1]; wr_omega),
                  List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem stkF 0 (by have := hInv.1; wr_omega)]
                exact h1.2.2.1
              · rw [List.getD_eq_getElem stkV' 0 (by simp [stkV', hInv.2.1]; wr_omega),
                  List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem stkV 0 (by have := hInv.2.1; wr_omega)]
                exact h1.2.2.2
            · have hje : j = stk.length := by wr_omega
              subst hje
              have hget : stk'[stk.length]'(by simp [stk']) = (cur, u) := by
                rw [List.getElem_append_right (le_refl _)]; simp
              rw [hget]
              refine ⟨hcur_lt, hlab_c.2, ?_, ?_⟩
              · rw [List.getD_eq_getElem stkF' 0 (by simp [stkF', hInv.1]; wr_omega), List.getElem_set_self]
              · rw [List.getD_eq_getElem stkV' 0 (by simp [stkV', hInv.2.1]; wr_omega), List.getElem_set_self]
          · rw [List.getD_eq_getElem posV' 0 (by simp [posV', hInv.2.2.1, hx]), List.getElem_set]
            by_cases hxu : u = x
            · subst hxu; rw [ite_eq_left rfl]; right
              refine ⟨stk.length, by simp [stk'], rfl, ?_⟩
              rw [List.getElem_append_right (le_refl _)]; simp
            · rw [ite_eq_right hxu, ← List.getD_eq_getElem posV 0 (by have := hInv.2.2.1; wr_omega)]
              rcases hInv.2.2.2.2.2.2 x hx with ⟨h0, hnot⟩ | ⟨j, hj, hpj, hsj⟩
              · left; refine ⟨h0, fun q hq => ?_⟩
                simp only [stk', List.mem_append, List.mem_singleton] at hq
                rcases hq with h1 | rfl; exact hnot q h1; exact hxu
              · right; refine ⟨j, by simp [stk']; wr_omega, hpj, ?_⟩
                rw [List.getElem_append_left hj]; exact hsj
        have ht0_lt : t0[cur]'(by wr_omega) < F := by rw [← List.getD_eq_getElem t0 0 (by wr_omega)]; exact (hB cur hcur_lt).1
        have hnxt_lt : t1Comp[t0[cur]'(by wr_omega)]'(by wr_omega) < F := by
          rw [← List.getD_eq_getElem t1Comp 0 (by wr_omega)]; exact (hB _ ht0_lt).2.1
        have hlab_nxt : 0 < lab[t1Comp[t0[cur]'(by wr_omega)]'(by wr_omega)]'(by wr_omega) := by
          rw [← List.getD_eq_getElem lab 0 (by wr_omega)]; exact (hB _ hnxt_lt).2.2.1
        have hstep_eq : stackLoopEraseList t0 lab t1Comp v0 (rem' + 1) cur stk =
            if lab.getD (t1Comp.getD (t0.getD cur 0) 0) 0 - 1 = v0 then stk'
            else stackLoopEraseList t0 lab t1Comp v0 rem' (t1Comp.getD (t0.getD cur 0) 0) stk' := by
          rw [show stackLoopEraseList t0 lab t1Comp v0 (rem' + 1) cur stk =
            let u0 := lab.getD cur 0 - 1
            let stk0 := match stk.findIdx? (fun p => p.2 == u0) with
              | some idx => stk.take idx ++ [(cur, u0)]
              | none => stk ++ [(cur, u0)]
            let nxt := t1Comp.getD (t0.getD cur 0) 0
            if lab.getD nxt 0 - 1 = v0 then stk0 else stackLoopEraseList t0 lab t1Comp v0 rem' nxt stk0 from rfl]
          dsimp only; rw [hu_d, hfind_none]
        have hstk_lt_sf : stk.length < stkF.length := by have := hInv.1; wr_omega
        have hstk_lt_sv : stk.length < stkV.length := by have := hInv.2.1; wr_omega
        sep_step -- nop (`if p` false)
        sep_step; sep_step; sep_step; sep_step; sep_step -- 3 stores + top+1 + nxt
        subst htop; subst hnxt
        have hnxt_d : t1Comp.getD (t0.getD cur 0) 0 = t1Comp[t0[cur]'(by wr_omega)]'(by wr_omega) := by
          rw [List.getD_eq_getElem t0 0 (by wr_omega), List.getD_eq_getElem t1Comp 0 (by wr_omega)]
        sep_step with hhit
        · have hhit' : lab.getD (t1Comp.getD (t0.getD cur 0) 0) 0 - 1 = v0 := by
            rw [hnxt_d, List.getD_eq_getElem lab 0 (by wr_omega)]; exact hhit
          have hstk'_len : stk'.length = stk.length + 1 := by simp [stk']
          have hinv_end : StackEraseInv F nCap t0 lab t1Comp v0 a 0 cur stk' posV' stkF' stkV' :=
            ⟨Nat.zero_le F, hcur_lt, by wr_omega, hInv', by rw [← heq, hstep_eq, ite_eq_left hhit']; rfl⟩
          sep_run
          sep_exists (0, cur, stk', posV', stkF', stkV')
        · have hhit' : ¬ lab.getD (t1Comp.getD (t0.getD cur 0) 0) 0 - 1 = v0 := by
            rw [hnxt_d, List.getD_eq_getElem lab 0 (by wr_omega)]; exact hhit
          have hstk'_len : stk'.length = stk.length + 1 := by simp [stk']
          have hinv_nxt : StackEraseInv F nCap t0 lab t1Comp v0 a rem' (t1Comp[t0[cur]'(by wr_omega)]'(by wr_omega)) stk' posV' stkF' stkV' :=
            ⟨by wr_omega, hnxt_lt, by wr_omega, hInv', by rw [← heq, hstep_eq, ite_eq_right hhit', hnxt_d]⟩
          sep_run
          sep_exists (rem', t1Comp[t0[cur]'(by wr_omega)]'(by wr_omega), stk', posV', stkF', stkV')
  · obtain ⟨_, _, _, hInv, heq⟩ := hinv
    have hstk_eq : stk = stackLoopEraseList t0 lab t1Comp v0 F a [] := heq
    have htakeF : stkF.take stk.length = stk.map Prod.fst := by
      refine List.ext_getElem (by rw [List.length_take, List.length_map, hInv.1]; exact Nat.min_eq_left hInv.2.2.2.1) ?_
      intro i h1 h2
      rw [List.getElem_take, List.getElem_map]
      have hi_stk : i < stk.length := by simpa using h2
      have h := (hInv.2.2.2.2.2.1 i hi_stk).2.2.1
      rwa [List.getD_eq_getElem stkF 0 (by have := hInv.1; have := hInv.2.2.2.1; wr_omega)] at h
    have htakeV : stkV.take stk.length = stk.map Prod.snd := by
      refine List.ext_getElem (by rw [List.length_take, List.length_map, hInv.2.1]; exact Nat.min_eq_left hInv.2.2.2.1) ?_
      intro i h1 h2
      rw [List.getElem_take, List.getElem_map]
      have hi_stk : i < stk.length := by simpa using h2
      have h := (hInv.2.2.2.2.2.1 i hi_stk).2.2.2
      rwa [List.getD_eq_getElem stkV 0 (by have := hInv.2.1; have := hInv.2.2.2.1; wr_omega)] at h
    have hSF := hInv.1
    have hSV := hInv.2.1
    have hPV := hInv.2.2.1
    rw [hstk_eq] at htakeF htakeV
    sep_run
  · exact ⟨le_refl F, ha_lt, by simp,
      ⟨hsf0l, hsv0l, by simp [hpos0], Nat.zero_le F, List.nodup_nil,
        fun _ hi => by simp at hi, fun u hu => Or.inl ⟨by simp [hpos0, hu], fun _ h => by simp at h⟩⟩,
      rfl⟩

end

end MinorDecomp
