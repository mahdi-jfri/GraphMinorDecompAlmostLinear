module

public import MinorDecomp.Drivers.SmallSocietyPortCodes
import WordRAM.Sep.Tactic

/-!
# Checking the outer face of a rendition

The outside face must have a flag in range and list the society vertices of the
society in their given cyclic order.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- Pack the input society vertices to match the labels and check their order. -/
wram_def checkedOuterFace (pack around : ℕ) (a, b, lab, F, sites, n, face, h) {
  if face < F { skip } else { return 0 }
  packed := pack(sites, h, n)
  good := around(a, b, lab, h, F, n, face)
  return good
}

def outerFaceCost (M : NodeMap) (sites : List ℕ) : ℕ :=
  40 * sites.length + ((270 * M.F + 290) * M.F + 50) + 150

def checkedOuterFaceSpec (w : ℕ) : Spec (NodeMap × List ℕ × ℕ) where
  pre := fun (M, sites, face) args =>
    ⨆ (a : ℕ) (b : ℕ) (lab : ℕ) (s : ℕ) (h : ℕ),
    ⌜args = [a, b, lab, M.F, s, sites.length, face, h] ∧
      a + M.F < 2 ^ w ∧ b + M.F < 2 ^ w ∧ lab + M.F < 2 ^ w ∧
      s + sites.length < 2 ^ w ∧ h + sites.length < 2 ^ w ∧ 1 < 2 ^ w ∧
      Function.Involutive M.t0 ∧ Function.Involutive M.t1 ∧ (∀ v ∈ sites, v + 1 < 2 ^ w)⌝ *
    Assn.list a (List.ofFn fun i => (M.t0 i).val) * Assn.list b (List.ofFn fun i => (M.t1 i).val) *
    Assn.list lab (List.ofFn fun i => labCode (M.lab i)) *
    Assn.list s sites * Assn.block h sites.length * $ (outerFaceCost M sites : ℤ)
  post := fun (M, sites, face) args r =>
    ⨆ (a : ℕ) (b : ℕ) (lab : ℕ) (s : ℕ) (h : ℕ),
    ⌜args = [a, b, lab, M.F, s, sites.length, face, h] ∧ r ≤ 1 ∧
      (r = 1 ↔ ∃ hf : face < M.F, M.AppearsAround ⟨face, hf⟩ sites)⌝ *
    Assn.list a (List.ofFn fun i => (M.t0 i).val) * Assn.list b (List.ofFn fun i => (M.t1 i).val) *
    Assn.list lab (List.ofFn fun i => labCode (M.lab i)) * Assn.list s sites * Assn.block h sites.length

/-- The face range and the order test together give the outer-face clause of Section 4. -/
theorem checkedOuterFace_meets {w : ℕ} {p : Program} {f pack around : ℕ}
    (hp : p.procs[f]? = some (checkedOuterFace pack around))
    (hPack : Meets w p pack (writePortCodesSpec w))
    (hAround : Meets w p around (checkedAppearsAroundSpec w)) :
    Meets w p f (checkedOuterFaceSpec w) := by
  sep_enter ⟨M, sites, face⟩
  simp only [outerFaceCost]
  sep_step
  · sep_step
    sep_apply (show Assn.block h sites.length = ⨆ ys : List ℕ,
      ⌜ys.length = sites.length⌝ * Assn.list h ys from rfl)
    sep_step from (sites, ys)
    sep_step from ⟨M, ⟨face, hcond⟩, sites⟩
    have hgood : good = 1 ↔ M.AppearsAround ⟨face, hcond⟩ sites := by assumption
    have hh : good = 1 ↔ ∃ hf : face < M.F, M.AppearsAround ⟨face, hf⟩ sites :=
      hgood.trans ⟨fun hm => ⟨hcond, hm⟩, fun ⟨_, hm⟩ => hm⟩
    sep_apply Assn.list_le_block (a := h) (List.length_map _)
    sep_run
  · have hh : (0 : ℕ) = 1 ↔ ∃ hf : face < M.F, M.AppearsAround ⟨face, hf⟩ sites :=
      ⟨fun h => (Nat.zero_ne_one h).elim, fun ⟨ht, _⟩ => (Nat.not_lt.mpr hcond ht).elim⟩
    sep_run

end MinorDecomp
