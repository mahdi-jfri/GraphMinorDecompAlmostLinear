module

public import MinorDecomp.Drivers.WidthFits
import WordRAM.Module
import MinorDecomp.Wram.FastArithHook

/-!
# Linking the width test

Link the width-test driver and its scans with the lean module. The capacity
test uses the same lean module's tester. Its accepted inputs give a fixed
polynomial space bound for the whole width test.
-/

public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

private def widthDriver (leanEntry leanFits : String) : Module String :=
  ⟨[("width", fun idx => widthTest (idx ("lean:" ++ leanEntry)) (idx "scanTree")),
    ("widthFits", fun idx => widthFits (idx ("lean:" ++ leanFits))),
    ("scanTree", fun idx => scanLeanTree (idx "scanBags")),
    ("scanBags", fun idx => checkBagLists (idx "countBag") (idx "scanBags")),
    ("countBag", fun _ => countBag)]⟩

private def widthModule (m : Module String) (entry fits : String) : Module String :=
  ⟨(widthDriver entry fits).procs ++ (renameModule ("lean:" ++ ·) m).procs⟩

private theorem widthDriver_noRand (e t : String) : (widthDriver e t).NoRand := by
  unfold widthDriver
  wram_no_rand

private theorem widthPrefix_injective : Function.Injective ("lean:" ++ ·) := by
  intro x y h
  have hl := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at hl
  exact String.toList_inj.mp (List.append_cancel_left hl)

private theorem widthModule_names_nodup {m : Module String} (hm : m.names.Nodup) (e t : String) :
    (widthModule m e t).names.Nodup := by
  change ((widthDriver e t).procs ++ (renameModule ("lean:" ++ ·) m).procs).map Prod.fst |>.Nodup
  rw [List.map_append]
  refine List.nodup_append.mpr ⟨?_, renameModule_names_nodup widthPrefix_injective hm, ?_⟩
  · change (["width", "widthFits", "scanTree", "scanBags", "countBag"] : List String).Nodup
    decide
  intro x hx y hy eq
  change y ∈ (renameModule ("lean:" ++ ·) m).names at hy
  rw [renameModule_names] at hy
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
  change x ∈ ["width", "widthFits", "scanTree", "scanBags", "countBag"] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    have hlist := congrArg String.toList eq <;>
    simp [String.toList_append] at hlist

private theorem width_space {C θ : ℕ → ℕ} {CE d : ℕ}
    (hLean : ∀ h N, 1 ≤ h → θ h ≤ N → C h * (N + 1) + CE * (N + 1) ≤ (N + 2) ^ d)
    (k N : ℕ) (ht : widthThreshold θ k ≤ N) :
    widthTestCoefficient C CE k * (N + 1) ≤ (N + 2) ^ (max d 2 + 10) := by
  have hk : k + 2 ≤ N := (le_max_left _ _).trans ht
  have hl := hLean (k + 2) N (by omega) ((le_max_right _ _).trans ht)
  have hkle : (k + 5) * (N + 1) ≤ 3 * (N + 2) ^ 2 := by
    have hA := Nat.mul_le_mul_right (N + 1) (show k + 5 ≤ 3 * (N + 2) by omega)
    have hB := Nat.mul_le_mul_left (3 * (N + 2)) (show N + 1 ≤ N + 2 by omega)
    nlinarith only [hA, hB]
  have hd := Nat.pow_le_pow_right (show 0 < N + 2 by omega) (le_max_left d 2)
  have h2 := Nat.pow_le_pow_right (show 0 < N + 2 by omega) (le_max_right d 2)
  have hp : 600 ≤ (N + 2) ^ 10 := by
    exact (by decide : 600 ≤ 2 ^ 10).trans (Nat.pow_le_pow_left (by omega) _)
  calc
    widthTestCoefficient C CE k * (N + 1) ≤ 600 * (N + 2) ^ max d 2 := by
      have hEq : widthTestCoefficient C CE k * (N + 1) =
          150 * (C (k + 2) * (N + 1) + CE * (N + 1) + (k + 5) * (N + 1)) := by
        unfold widthTestCoefficient
        ring
      rw [hEq]
      omega
    _ ≤ (N + 2) ^ 10 * (N + 2) ^ max d 2 := Nat.mul_le_mul_right _ hp
    _ = (N + 2) ^ (max d 2 + 10) := by rw [← Nat.pow_add, Nat.add_comm 10]

/-- Lemma 5.3 (Width test, Section 5) follows from the lean module. The linked
program scans the encoded lean tree and supplies its own capacity tester. -/
theorem widthTestContract_of_leanContract (h : LeanContract) : WidthTestContract := by
  obtain ⟨C, CE, θ, d, dFits, dT, T, hC, hθ, hT, hTpoly, hspace, m, e, t, hnr, hnd, _, _, hmeets⟩ := h
  have hshift : Computable (fun k : ℕ => k + 2) :=
    Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2)
  have hcoef : Computable (widthTestCoefficient C CE) := by
    unfold widthTestCoefficient
    exact Primrec.nat_mul.to_comp.comp (Computable.const 150)
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp
          (Primrec.nat_add.to_comp.comp (hC.comp hshift) (Computable.const CE)) Computable.id)
        (Computable.const 5))
  have ht : Computable (widthThreshold θ) :=
    Primrec.nat_max.to_comp.comp hshift (hθ.comp hshift)
  have hf : AlmostLinear (widthFitsCost T) := (hT.comp_param hshift).add (AlmostLinear.const 30)
  refine ⟨widthTestCoefficient C CE, widthThreshold θ, max d 2 + 10, widthFitsDegree dFits,
    2 * dT + 7, widthFitsCost T, hcoef, ht, hf, widthFitsCost_le_fitsSpace hTpoly,
    width_space hspace, widthModule m e t, "width", "widthFits",
    ?_, widthModule_names_nodup hnd e t, ?_, ?_, ?_⟩
  · intro q hq idx
    rcases List.mem_append.mp hq with hq | hq
    · exact widthDriver_noRand e t q hq idx
    · exact renameModule_noRand _ hnr q hq idx
  · simp [widthModule, widthDriver, Module.names]
  · simp [widthModule, widthDriver, Module.names]
  · intro w p idx hm
    have hd : (widthDriver e t).Placed p idx := fun n b hb => hm n b (List.mem_append_left _ hb)
    have hren : (renameModule ("lean:" ++ ·) m).Placed p idx :=
      fun n b hb => hm n b (List.mem_append_right _ hb)
    obtain ⟨hlean, hfits⟩ := hmeets w p (idx ∘ ("lean:" ++ ·)) (placed_of_renameModule hren)
    have hw := hd.get (n := "width") (b := fun j => widthTest (j ("lean:" ++ e)) (j "scanTree"))
      (by simp [widthDriver])
    have hwf := hd.get (n := "widthFits") (b := fun j => widthFits (j ("lean:" ++ t)))
      (by simp [widthDriver])
    have hs := hd.get (n := "scanTree") (b := fun j => scanLeanTree (j "scanBags"))
      (by simp [widthDriver])
    have hb := hd.get (n := "scanBags") (b := fun j => checkBagLists (j "countBag") (j "scanBags"))
      (by simp [widthDriver])
    have hc := hd.get (n := "countBag") (b := fun _ => countBag) (by simp [widthDriver])
    exact ⟨widthTest_meets hw hlean (scanLeanTree_meets hs (checkBagLists_meets hb hc)),
      widthFits_meets hwf hfits⟩

end MinorDecomp
