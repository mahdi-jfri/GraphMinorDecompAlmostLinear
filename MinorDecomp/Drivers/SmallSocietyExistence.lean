module

public import MinorDecomp.Drivers.Contracts
import WordRAM.Entry
import MinorDecomp.Wram.FastArithHook

/-!
# Existence of an answer for small societies

Run the modules of Lemmas 12.1 and 8.1 with enough bits to fit their budgets.
The resulting answer exists even when those modules do not fit at the word
size used by the society driver.
-/

public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

private theorem exists_post_of_heap_entry {α : Type} (x : α) (q : ℕ)
    (input : List ℕ) (b : ℕ) (spec : ℕ → Spec α)
    {p : Program} {f : ℕ} (hm : ∀ w, Meets w p f (spec w))
    (hpre : ∀ w h c, input.length + b < 2 ^ w →
      (Assn.list 0 input * Assn.free input.length b) h (c - (b : ℤ)) →
      (spec w).pre x [q, 0, input.length, input.length] h c) :
    ∃ w v h c, (spec w).post x [q, 0, input.length, input.length] v h c := by
  let w := q + input.length + b + input.sum
  have hfit : input.length + b < 2 ^ w :=
    lt_of_le_of_lt (by dsimp [w]; omega) Nat.lt_two_pow_self
  have hq : q < 2 ^ w := lt_of_le_of_lt (by dsimp [w]; omega) Nat.lt_two_pow_self
  have hlen : input.length < 2 ^ w := by omega
  have hlist : ListAt (initMem input) 0 (input ++ List.replicate b 0) :=
    listAt_append.mpr ⟨listAt_initMem input,
      (zeroFrom_initMem input).listAt_replicate (by omega)⟩
  obtain ⟨heap, hown, hin, hok⟩ :=
    Assn.exists_list_of_listAt (w := w) hlist (by simpa using hfit.le)
  rw [Assn.list_append, zero_add] at hown
  have hmem : ∀ a, initMem input a < 2 ^ w := by
    intro a
    simp only [initMem]
    rcases Nat.lt_or_ge a input.length with ha | ha
    · rw [List.getD_eq_getElem _ _ ha]
      have hsum := List.single_le_sum (l := input) (fun _ _ => Nat.zero_le _)
        input[a] (List.getElem_mem ha)
      exact lt_of_le_of_lt (by dsimp [w] at *; omega) Nat.lt_two_pow_self
    · rw [List.getD_eq_default _ _ ha]
      exact Nat.two_pow_pos w
  let args := [q, 0, input.length, input.length]
  obtain ⟨body, _, ht⟩ := hm w
  have hP := hpre w heap b hfit (by simpa [Assn.free] using hown)
  have hargs : ∀ a ∈ args, a < 2 ^ w := by
    simp [args, hq, hlen]
  obtain ⟨o, st, k, heap', c, _, hpost, _⟩ :=
    ht x args (startState args (initMem input) 0) (fun _ => false) heap Heap.empty b
      (Assn.pure_mul_apply.mpr ⟨rfl, hP⟩) (Heap.disjoint_empty_right _)
      (by simpa [startState] using hin) hok (wordsOk_startState hargs hmem)
  obtain ⟨h, _, c', _, _, _, _, hq', _⟩ := hpost
  exact ⟨w, o.value, h, c', hq'⟩

private theorem exists_crookedPathsResult (hCP : CrookedPathsContract) {q : ℕ} {S : Society}
    (hq : 4 ≤ q) (hS : S.IsValid) : ∃ res, CrookedPathsResult q S res := by
  obtain ⟨T, _, _, _, _, _, _, _, _, _, _, m, entry, _, _, hnd, _, _, hm⟩ := hCP
  have hplaced : m.Placed (link [m]) (linkIndex [m]) :=
    link_placed (by simpa [linkNames, linkProcs, Module.names] using hnd) (by simp)
  obtain ⟨w, v, h, c, hpost⟩ :=
    exists_post_of_heap_entry (q, S, 0) q S.encode (T q S.size) (fun w => crookedPathsSpec w T)
      (fun w => (hm w _ _ hplaced).1) (by
        intro w h c hfit hpre
        simp only [crookedPathsSpec, Assn.iSup_apply]
        refine ⟨0, S.encode.length, ?_⟩
        rw [Assn.mul_credits_apply, mul_assoc, Assn.pure_mul_apply]
        exact ⟨⟨rfl, hq, hS, by omega, by simpa using hfit⟩, by simpa using hpre⟩)
  simp only [crookedPathsSpec, Assn.iSup_apply] at hpost
  obtain ⟨a, hptr, outPtr, res, hres⟩ := hpost
  rw [show ∀ (P A B C D E F G : Assn), P * A * B * C * D * E * F * G =
      P * (A * B * C * D * E * F * G) by intros; ac_rfl,
    Assn.pure_mul_apply] at hres
  exact ⟨res, hres.1.2.2.2.2⟩

private theorem exists_cylinder (hC : CylinderContract) {u : ℕ} {S : Society}
    (hu : 4 ≤ u) (hS : S.IsValid) (hex : ¬ ∃ T : Transaction,
      T.IsImproperTransaction S ∧ T.IsCrooked S.sites ∧ T.paths.length = u) :
    ∃ R : Rendition, R.IsRendition S ∧ R.IsCylindrical ∧ R.DepthAtMost S (18 * u + 4) := by
  obtain ⟨T, _, _, _, _, _, _, _, _, _, _, m, entry, _, _, hnd, _, _, hm⟩ := hC
  have hplaced : m.Placed (link [m]) (linkIndex [m]) :=
    link_placed (by simpa [linkNames, linkProcs, Module.names] using hnd) (by simp)
  obtain ⟨w, v, h, c, hpost⟩ :=
    exists_post_of_heap_entry (u, S, 0) u S.encode (T u S.size) (fun w => cylinderSpec w T)
      (fun w => (hm w _ _ hplaced).1) (by
        intro w h c hfit hpre
        simp only [cylinderSpec, Assn.iSup_apply]
        refine ⟨0, S.encode.length, ?_⟩
        rw [Assn.mul_credits_apply, mul_assoc, Assn.pure_mul_apply]
        exact ⟨⟨rfl, hu, hS, hex, by omega, by simpa using hfit⟩, by simpa using hpre⟩)
  simp only [cylinderSpec, Assn.iSup_apply] at hpost
  obtain ⟨a, hptr, outPtr, R, hR⟩ := hpost
  rw [show ∀ (P A B C D E F G : Assn), P * A * B * C * D * E * F * G =
      P * (A * B * C * D * E * F * G) by intros; ac_rfl,
    Assn.pure_mul_apply] at hR
  exact ⟨R, hR.1.2.2.2.2⟩

/-- Theorem 2.2, existence of an encoded answer from the modules in Lemmas 12.1 and 8.1. -/
theorem exists_societyAnswer_of_contracts (hCP : CrookedPathsContract) (hC : CylinderContract)
    {q : ℕ} {S : Society} (hq : 4 ≤ q) (hS : S.IsValid) :
    ∃ out, IsSocietyAnswer q S out := by
  obtain ⟨res, hres⟩ := exists_crookedPathsResult hCP hq hS
  cases res with
  | some T =>
    obtain ⟨ht, hc, hlen⟩ := hres
    exact ⟨0 :: T.encode, Or.inl ⟨T, ht, hc, hlen, rfl⟩⟩
  | none =>
    obtain ⟨R, hr, hc, hd⟩ := exists_cylinder hC (u := 2 * q - 2) (by omega) hS hres
    rw [show 18 * (2 * q - 2) + 4 = 36 * q - 32 by omega] at hd
    exact ⟨1 :: R.encode, Or.inr ⟨R, hr, hc, hd, rfl⟩⟩

end MinorDecomp
