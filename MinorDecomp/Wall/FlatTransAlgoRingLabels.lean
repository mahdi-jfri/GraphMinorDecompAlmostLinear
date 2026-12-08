module

public import WordRAM.Std.Array
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Extending column labels across the outer cycle

In GSW Lemma 7.1, each outer-cycle arc starts at a transaction
contact and ends just before the next contact. Scanning the cycle from the
first contact fills each gap with the last nonzero path label seen. The
source labels stay in a separate array so reads always use the original
transaction contacts.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- Last nonzero column label among the first `k` cycle vertices, or zero. -/
def flatRingLabelCarry (ring labels : List ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let label := labels.getD (ring.getD k 0) 0
    if label ≠ 0 then label else flatRingLabelCarry ring labels k

/-- Write the carried column label at the first `k` cycle vertices. -/
def flatRingLabelsPrefix (ring labels initial : List ℕ) : ℕ → List ℕ
  | 0 => initial
  | k + 1 => (flatRingLabelsPrefix ring labels initial k).set
      (ring.getD k 0) (flatRingLabelCarry ring labels (k + 1))

/-- Cycle-label writes preserve the vertex-array length. -/
theorem flatRingLabelsPrefix_length (ring labels initial : List ℕ) (k : ℕ) :
    (flatRingLabelsPrefix ring labels initial k).length = initial.length := by
  induction k with
  | zero => rfl
  | succ k ih => exact (List.length_set ..).trans ih

/-- Extend the contact labels to the gaps between consecutive contacts. -/
wram_def flatFillRingLabels (src, n, old, dst) {
  current := 0
  for i in 0 .. n {
    v := mem[src + i]
    label := mem[old + v]
    if label { current := label }
    mem[dst + v] := current
    v := 0
    label := 0
  }
  return 0
}

/-- The output assigns the last nonzero contact label at each scanned cycle vertex. -/
def flatFillRingLabelsSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (ring, labels, initial) args => ⨆ (src : ℕ) (old : ℕ) (dst : ℕ),
    ⌜args = [src, ring.length, old, dst] ∧
      (∀ v ∈ ring, v < labels.length ∧ v < initial.length) ∧
      src + ring.length < 2 ^ w ∧ old + labels.length < 2 ^ w ∧
      dst + initial.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list src ring * Assn.list old labels * Assn.list dst initial
  post := fun (ring, labels, initial) args ret => ⨆ (src : ℕ) (old : ℕ) (dst : ℕ),
    ⌜args = [src, ring.length, old, dst] ∧ ret = 0⌝ *
      Assn.list src ring * Assn.list old labels *
      Assn.list dst (flatRingLabelsPrefix ring labels initial ring.length)

/-- Filling all cycle arcs costs at most `60 * ring.length + 50` steps. -/
theorem flatFillRingLabels_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some flatFillRingLabels) :
    Meets w p f ((flatFillRingLabelsSpec w).withCost fun x _ => 60 * x.1.length + 50) := by
  sep_enter ⟨ring, labels, initial⟩ with hbound hsrc hold hdst hw
  sep_step
  sep_for fun i =>
    ⟨[src, ring.length, old, dst, flatRingLabelCarry ring labels i, i, 0, 0], i ≤ ring.length,
      50 * (ring.length - i) + 10,
      [Assn.list src ring, Assn.list old labels,
       Assn.list dst (flatRingLabelsPrefix ring labels initial i)]⟩
  · have hv := hbound _ (List.getElem_mem hhi)
    have hlen := flatRingLabelsPrefix_length ring labels initial i
    have hget := List.getD_eq_getElem ring 0 hhi
    have hlabel := List.getD_eq_getElem labels 0 hv.1
    simp only [flatRingLabelsPrefix, flatRingLabelCarry, hget, hlabel]
    sep_run
    all_goals simp [← hlabel_1, hcond]
  · sep_run

/-- Cycle-label filling has no random instructions. -/
theorem flatFillRingLabels_noRand : flatFillRingLabels.NoRand := by
  decide

/-- A contact replaces the carried label, and a gap preserves it. -/
theorem flatRingLabelCarry_succ (ring labels : List ℕ) (k : ℕ) :
    flatRingLabelCarry ring labels (k + 1) =
      if labels.getD (ring.getD k 0) 0 ≠ 0 then labels.getD (ring.getD k 0) 0
      else flatRingLabelCarry ring labels k := rfl

/-- One uniform procedure fills all cycle arcs. -/
def flatFillRingLabelsMod : Module String :=
  ⟨[("flat_fill_ring_labels", fun _ => flatFillRingLabels)]⟩

/-- The linked cycle-labeling scan meets its specification in linear time. -/
theorem flatFillRingLabelsMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : flatFillRingLabelsMod.Placed p idx) :
    Meets w p (idx "flat_fill_ring_labels")
      ((flatFillRingLabelsSpec w).withCost fun x _ => 60 * x.1.length + 50) :=
  flatFillRingLabels_meets (hp.get (n := "flat_fill_ring_labels")
    (b := fun _ => flatFillRingLabels) (by first | mem_step | simp [flatFillRingLabelsMod]))

/-- The cycle-labeling module is deterministic and has distinct names. -/
theorem flatFillRingLabelsMod_deterministic :
    flatFillRingLabelsMod.NoRand ∧ flatFillRingLabelsMod.names.Nodup := by
  constructor
  · intro pair hmem idx
    simp only [flatFillRingLabelsMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst pair
    exact flatFillRingLabels_noRand
  · decide

end

end MinorDecomp.Wall
