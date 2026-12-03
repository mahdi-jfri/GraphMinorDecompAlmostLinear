module

public import MinorDecomp.Drivers.SmallSocietyOwnership
public import MinorDecomp.Drivers.SmallSocietyNodeMembership
import WordRAM.Sep.Tactic

/-!
# Checking graph coverage by rendition cells

A node needs no cell owner. Every other vertex and every edge must appear
in exactly one record.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

def renditionOwnerOK (M : NodeMap) (cs : List Cell) (key field : ℕ) : Prop :=
  (field = 0 ∧ M.IsNode key) ∨ cellOwners cs key field = 1

def renditionOwnerCost (M : NodeMap) (cs : List Cell) : ℕ :=
  (20 * (cs.flatMap Cell.encode).length + 600) * cs.length + 20 * M.F + 280

/-- Check one identifier, allowing nodes to be outside all cells. -/
wram_def checkedRenditionOwner (node count : ℕ) (lab, F, a, n, k, key, field) {
  if field == 0 {
    named := node(lab, F, key)
    if named == 1 { return 1 }
  }
  total := count(a, n, k, key, field)
  if total == 1 { return 1 } else { return 0 }
}

def checkedRenditionOwnerSpec (w : ℕ) : Spec (NodeMap × List Cell × ℕ × ℕ) where
  pre := fun (M, cs, key, field) args => ⨆ (lab : ℕ) (a : ℕ),
    let words := cs.flatMap Cell.encode
    ⌜args = [lab, M.F, a, words.length, cs.length, key, field] ∧ lab + M.F < 2 ^ w ∧
      a + words.length < 2 ^ w ∧ key + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list lab (List.ofFn fun i => labCode (M.lab i)) * Assn.list a words *
    $ (renditionOwnerCost M cs : ℤ)
  post := fun (M, cs, key, field) args r => ⨆ (lab : ℕ) (a : ℕ),
    let words := cs.flatMap Cell.encode
    ⌜args = [lab, M.F, a, words.length, cs.length, key, field] ∧ r ≤ 1 ∧
      (r = 1 ↔ renditionOwnerOK M cs key field)⌝ *
    Assn.list lab (List.ofFn fun i => labCode (M.lab i)) * Assn.list a words

/-- The program accepts exactly the owner condition for the selected identifier. -/
theorem checkedRenditionOwner_meets {w : ℕ} {p : Program} {f node count : ℕ}
    (hp : p.procs[f]? = some (checkedRenditionOwner node count))
    (hNode : Meets w p node (checkedIsNodeSpec w))
    (hCount : Meets w p count (countCellOwnersSpec w)) :
    Meets w p f (checkedRenditionOwnerSpec w) := by
  sep_enter ⟨M, cs, key, field⟩
  simp only [renditionOwnerCost]
  sep_step
  · sep_step
    sep_step from (M, key) with hbit hNamed
    sep_step
    · sep_run
      simp [renditionOwnerOK, hcond, hNamed.mp hcond_1]
    · have hn : ¬ M.IsNode key := fun hh => hcond_1 (hNamed.mpr hh)
      sep_step
      sep_step from (cs, key, field)
      sep_run <;> simp [renditionOwnerOK, hn, hcond_2]
  · sep_step
    sep_step from (cs, key, field)
    sep_run <;> simp [renditionOwnerOK, hcond, hcond_1]

/-- Check all graph identifiers of one kind, with a bound of `cap`. -/
wram_def checkedRenditionOwners (owner : ℕ) (lab, F, a, n, k, cap, field) {
  for i in 0 .. cap {
    good := owner(lab, F, a, n, k, i, field)
    if good == 0 { return 0 }
  }
  return 1
}

def checkedRenditionOwnersSpec (w : ℕ) : Spec (NodeMap × List Cell × ℕ × ℕ) where
  pre := fun (M, cs, cap, field) args => ⨆ (lab : ℕ) (a : ℕ),
    let words := cs.flatMap Cell.encode
    ⌜args = [lab, M.F, a, words.length, cs.length, cap, field] ∧ lab + M.F < 2 ^ w ∧
      a + words.length < 2 ^ w ∧ cap < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list lab (List.ofFn fun i => labCode (M.lab i)) * Assn.list a words *
    $ (((renditionOwnerCost M cs + 50) * cap + 65 : ℕ) : ℤ)
  post := fun (M, cs, cap, field) args r => ⨆ (lab : ℕ) (a : ℕ),
    let words := cs.flatMap Cell.encode
    ⌜args = [lab, M.F, a, words.length, cs.length, cap, field] ∧ r ≤ 1 ∧
      (r = 1 ↔ ∀ i < cap, renditionOwnerOK M cs i field)⌝ *
    Assn.list lab (List.ofFn fun i => labCode (M.lab i)) * Assn.list a words

/-- Verify the owner condition for every identifier below the graph size bound. -/
theorem checkedRenditionOwners_meets {w : ℕ} {p : Program} {f owner : ℕ}
    (hp : p.procs[f]? = some (checkedRenditionOwners owner))
    (hOwner : Meets w p owner (checkedRenditionOwnerSpec w)) :
    Meets w p f (checkedRenditionOwnersSpec w) := by
  sep_enter ⟨M, cs, cap, field⟩
  let words := cs.flatMap Cell.encode
  let labs := List.ofFn fun i => labCode (M.lab i)
  sep_for (fun i (r : ℕ) =>
    ⟨[lab, M.F, a, words.length, cs.length, cap, field, i, r],
      i ≤ cap ∧ (∀ j < i, renditionOwnerOK M cs j field),
      (renditionOwnerCost M cs + 30) * (cap - i) + 5,
      [Assn.list lab labs, Assn.list a words]⟩) with old
  · sep_step from (M, cs, i, field) with hBit hGood
    sep_step
    · sep_run
      · -- enough credit remains for the early return
        have : (1 : ℤ) ≤ (cap : ℤ) - (i : ℤ) := by wr_omega
        wr_nlinarith
      · exact ⟨fun h => by wr_omega, fun h => by have := hGood.mpr (h i hhi); wr_omega⟩
    · sep_run
      intro j hj
      rcases Nat.lt_or_eq_of_le (show j ≤ i by wr_omega) with h | rfl
      · exact hinv_1 j h
      · exact hGood.mp (by wr_omega)
  · sep_run
    exact ⟨fun _ => hinv_1, fun _ => rfl⟩

end MinorDecomp
