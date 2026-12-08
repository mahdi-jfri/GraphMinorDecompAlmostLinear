module

public import WordRAM.Std.Array
import MinorDecomp.Wram.FastArithHook

/-!
# Recording the extreme terminal attachments of a component

The maximal-forest proof of GSW Theorem 6.3 (arXiv:2504.02532v1, Section 6.1),
as used in GSW Lemma 7.1, extends the forest by a valid path. For the
consecutive-column family of Corollary 6.5, a component outside the terminal
sets supplies such a path exactly when its attachment columns include two
independent indices. The component scan records its lowest and highest columns
and a terminal vertex witnessing each. This file implements one constant-time
update of those four arrays.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- Extrema and their terminal witnesses after one new component attachment. -/
def flatAttachmentExtrema (low high lowSite highSite : List ℕ) (comp col v : ℕ) :
    List ℕ × List ℕ × List ℕ × List ℕ :=
  (if col < low.getD comp 0 then low.set comp col else low,
   if col < high.getD comp 0 then high else high.set comp col,
   if col < low.getD comp 0 then lowSite.set comp v else lowSite,
   if col < high.getD comp 0 then highSite else highSite.set comp v)

/-- Update a component's extreme attachment columns and witnessing vertices. -/
wram_def flatRecordAttachment (lp, hp, lv, hv, comp, col, vertex) {
  oldLow := mem[lp + comp]
  oldHigh := mem[hp + comp]
  if col < oldLow {
    mem[lp + comp] := col
    mem[lv + comp] := vertex
  }
  if col < oldHigh {
    skip
  } else {
    mem[hp + comp] := col
    mem[hv + comp] := vertex
  }
  return 0
}

/-- The exact update of the four component arrays. Their common length is
preserved, and no other component entry changes. -/
def flatRecordAttachmentSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (low, high, lowSite, highSite, comp, col, v) args =>
    ⨆ (lp : ℕ) (hp : ℕ) (lv : ℕ) (hv : ℕ),
    ⌜args = [lp, hp, lv, hv, comp, col, v] ∧ comp < low.length ∧
      high.length = low.length ∧ lowSite.length = low.length ∧ highSite.length = low.length ∧
      1 < 2 ^ w⌝ *
    Assn.list lp low * Assn.list hp high * Assn.list lv lowSite * Assn.list hv highSite
  post := fun (low, high, lowSite, highSite, comp, col, v) args ret =>
    ⨆ (lp : ℕ) (hp : ℕ) (lv : ℕ) (hv : ℕ),
    let result := flatAttachmentExtrema low high lowSite highSite comp col v
    ⌜args = [lp, hp, lv, hv, comp, col, v] ∧ ret = 0⌝ *
    Assn.list lp result.1 * Assn.list hp result.2.1 *
    Assn.list lv result.2.2.1 * Assn.list hv result.2.2.2

/-- Recording a component attachment takes at most 80 steps. -/
theorem flatRecordAttachment_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some flatRecordAttachment) :
    Meets w p f ((flatRecordAttachmentSpec w).withCost fun _ _ => 80) := by
  sep_enter ⟨low, high, lowSite, highSite, comp, col, v⟩ with
    hc hh hlv hhv hw
  have hhc : comp < high.length := by wr_omega
  have hlow := List.getD_eq_getElem low 0 hc
  have hhigh := List.getD_eq_getElem high 0 hhc
  dsimp only [Spec.withCost, flatRecordAttachmentSpec, flatAttachmentExtrema]
  simp only [hlow, hhigh]
  sep_run

/-- Updating component extrema preserves all four array lengths. -/
theorem flatAttachmentExtrema_lengths (low high lowSite highSite : List ℕ) (comp col v : ℕ) :
    let r := flatAttachmentExtrema low high lowSite highSite comp col v
    r.1.length = low.length ∧ r.2.1.length = high.length ∧
      r.2.2.1.length = lowSite.length ∧ r.2.2.2.length = highSite.length := by
  dsimp only [flatAttachmentExtrema]
  split_ifs <;> simp

end

end MinorDecomp.Wall
