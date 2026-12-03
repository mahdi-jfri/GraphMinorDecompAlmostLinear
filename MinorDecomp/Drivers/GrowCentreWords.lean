module

public import MinorDecomp.Drivers.GrowMark
public import MinorDecomp.Drivers.GrowVertexWords
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Writing the centre bag

Collect the marked union of the centre and boundary, then restore its
original vertex labels and write the bag length.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Wram

wram_def emitGrowCentre (collectP verticesP : ℕ) (table, mask, n, out) {
  count := collectP(mask, n, out + 1)
  tmp := verticesP(table, out + 1, count)
  mem[out] := count
  return out + 1 + count
}

def growCentreVertices (mask : List ℕ) : List ℕ :=
  subOrigV mask.length (markPred mask)

/-- The centre bag entries enumerate exactly the vertices marked for deletion. -/
theorem growCentreVertices_toFinset (mask : List ℕ) :
    ↑(growCentreVertices mask).toFinset = markSet mask := by
  ext v
  change v ∈ (growCentreVertices mask).toFinset ↔ v ∈ markSet mask
  rw [List.mem_toFinset, growCentreVertices, mem_subOrigV_iff, markPred_eq_true_iff]
  rfl

def emitGrowCentreSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (labels, mask) args => ⨆ (a : ℕ) (m : ℕ) (out : ℕ) (old : ℕ),
    ⌜args = [a, m, mask.length, out] ∧ 1 < 2 ^ w ∧ a + labels.length < 2 ^ w ∧
      out + 1 + mask.length < 2 ^ w ∧ mask.length ≤ labels.length⌝ *
    Assn.list a labels * Assn.list m mask * (out ↦ old) *
    Assn.list (out + 1) (List.replicate mask.length 0)
  post := fun (labels, mask) args finish => ⨆ (a : ℕ) (m : ℕ) (out : ℕ),
    let xs := growCentreVertices mask
    let bag := encList (xs.map fun v => labels.getD v 0)
    ⌜args = [a, m, mask.length, out] ∧ finish = out + 1 + xs.length⌝ *
    Assn.list a labels * Assn.list m mask * Assn.list out bag *
    Assn.block finish (mask.length - xs.length)

/-- Writing the centre bag takes linear time in the local graph order. -/
theorem emitGrowCentre_meets {w : ℕ} {p : Program} {f collectP verticesP : ℕ}
    (hp : p.procs[f]? = some (emitGrowCentre collectP verticesP))
    (hc : p.procs[collectP]? = some ordCollectMarked)
    (hv : p.procs[verticesP]? = some restoreGrowVertices) :
    Meets w p f ((emitGrowCentreSpec w).withCost fun x _ => 90 * x.2.length + 120) := by
  have hcollect := ordCollectMarked_meets (w := w) hc
  have hvertices := restoreGrowVertices_meets (w := w) hv
  sep_enter ⟨labels, mask⟩ with hw ha hout hn
  let xs := growCentreVertices mask
  have hxs : xs.length ≤ mask.length := subOrigV_length_le _ _
  have hxfit : out + 1 + xs.length < 2 ^ w := by wr_omega
  have hx : ∀ v ∈ xs, v < labels.length :=
    fun _ hv => (mem_subOrigV_iff.mp hv).1.trans_le hn
  sep_step from mask
  change count = xs.length at hcount
  rw [hcount]
  sep_step from (labels, xs)
  sep_step
  let g := fun v => labels.getD v 0
  have hmerge : Assn.list out (encList (xs.map g)) =
      (out ↦ xs.length) * Assn.list (out + 1) (xs.map g) := by
    rw [encList, List.length_map, Assn.list_cons]
  sep_apply hmerge.symm
  sep_run
  change _ * Assn.block (out + 1 + xs.length) (mask.length - xs.length) ≤
    Assn.block (out + 1 + xs.length) (mask.length - xs.length) * Assn.gc
  sep_entail

end MinorDecomp
