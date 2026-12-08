module

public import MinorDecomp.Wall.FlatTransAlgoLabelTransaction
public import MinorDecomp.Wall.FlatTransAlgoRingLabels
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Building the inner-column label arrays

GSW Lemma 7.1 labels each inner transaction-path segment and
extends those labels across the outer cycle's assigned arcs. This program
clears a source array, labels all path segments, copies those labels, and
fills the cycle arcs in the copy. The contact table is read from memory and
the rotated cycle is supplied as a vertex list.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- Build the path labels and then the full inner-column labels. -/
wram_def flatBuildColumnLabels (fillP pathP copyP ringP : ℕ)
    (tx, hdr, contacts, src, n, ring, rlen, dst) {
  unused := fillP(src, n, 0)
  unused := pathP(tx, hdr, contacts, src)
  unused := copyP(src, dst, n)
  unused := ringP(ring, rlen, src, dst)
  return 0
}

/-- The path label array is retained for contact reads, while the destination
contains the full result after filling the supplied cycle. -/
def flatBuildColumnLabelsSpec (w : ℕ) :
    Spec (Transaction × List ℕ × List ℕ × List ℕ × (ℕ → ℕ × ℕ × ℕ × ℕ)) where
  pre := fun (P, ring, old, target, bounds) args =>
    ⨆ (tx : ℕ) (hdr : ℕ) (contacts : ℕ) (src : ℕ) (cp : ℕ) (dst : ℕ),
    ⌜args = [tx, hdr, contacts, src, old.length, cp, ring.length, dst] ∧
      target.length = old.length ∧ 1 < 2 ^ w ∧
      (∀ i (hi : i < P.paths.length),
        (bounds i).1 ≤ (bounds i).2.2.2 ∧
        (bounds i).2.2.2 ≤ (P.paths[i]'hi).verts.length ∧
        ∀ v ∈ (P.paths[i]'hi).verts, v < old.length) ∧
      (∀ v ∈ ring, v < old.length) ∧
      tx + P.encode.length < 2 ^ w ∧ hdr + 4 < 2 ^ w ∧
      contacts + 4 * P.paths.length < 2 ^ w ∧ src + old.length < 2 ^ w ∧
      cp + ring.length < 2 ^ w ∧ dst + target.length < 2 ^ w⌝ *
      Assn.list tx P.encode * Assn.block hdr 4 *
      Assn.list contacts (flatContactWords bounds P.paths.length) *
      Assn.list src old * Assn.list cp ring * Assn.list dst target
  post := fun (P, ring, old, _target, bounds) args ret =>
    let inner := flatLabelTransactionPrefix P (List.replicate old.length 0) bounds P.paths.length
    ⨆ (tx : ℕ) (hdr : ℕ) (contacts : ℕ) (src : ℕ) (cp : ℕ) (dst : ℕ),
    ⌜args = [tx, hdr, contacts, src, old.length, cp, ring.length, dst] ∧ ret = 0⌝ *
      Assn.list tx P.encode * Assn.block hdr 4 *
      Assn.list contacts (flatContactWords bounds P.paths.length) *
      Assn.list src inner * Assn.list cp ring *
      Assn.list dst (flatRingLabelsPrefix ring inner inner ring.length)

/-- Building the two label arrays costs at most
`40n + 60ℓ + 500 * P.encode.length + 300` steps. -/
theorem flatBuildColumnLabels_meets {w : ℕ} {p : Program} {f fillP pathP copyP ringP : ℕ}
    (hp : p.procs[f]? = some (flatBuildColumnLabels fillP pathP copyP ringP))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hpath : Meets w p pathP ((flatLabelTransactionSpec w).withCost fun x _ =>
      500 * x.1.encode.length + 100))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hring : Meets w p ringP ((flatFillRingLabelsSpec w).withCost fun x _ =>
      60 * x.1.length + 50)) :
    Meets w p f ((flatBuildColumnLabelsSpec w).withCost fun (P, ring, old, _, _) _ =>
      40 * old.length + 60 * ring.length + 500 * P.encode.length + 300) := by
  sep_enter ⟨P, ring, old, target, bounds⟩ with htarget hw hpaths hvertices htx hhdr hcontacts hsrc hcp hdst
  let zeros := List.replicate old.length 0
  let inner := flatLabelTransactionPrefix P zeros bounds P.paths.length
  have hzeroLen : zeros.length = old.length := List.length_replicate
  have hinnerLen : inner.length = old.length :=
    (flatLabelTransactionPrefix_length P zeros bounds P.paths.length).trans hzeroLen
  have hdata : ∀ i (hi : i < P.paths.length),
      (bounds i).1 ≤ (bounds i).2.2.2 ∧
      (bounds i).2.2.2 ≤ (P.paths[i]'hi).verts.length ∧
      ∀ v ∈ (P.paths[i]'hi).verts, v < zeros.length := by
    simpa only [hzeroLen] using hpaths
  have hringBound : ∀ v ∈ ring, v < inner.length ∧ v < inner.length := by
    intro v hv
    exact ⟨hinnerLen ▸ hvertices v hv, hinnerLen ▸ hvertices v hv⟩
  sep_step from (old, 0)
  sep_step from (P, zeros, bounds)
  sep_step from (inner, target)
  sep_step from (ring, inner, inner)
  sep_run

/-- One uniform module builds both original-vertex label arrays. -/
def flatBuildColumnLabelsMod : Module String :=
  ⟨[("flat_build_column_labels", fun idx => flatBuildColumnLabels
      (idx "flat_label_fill") (idx "flat_label_transaction")
      (idx "flat_label_copy") (idx "flat_fill_ring_labels")),
    ("flat_label_fill", fun _ => fill), ("flat_label_copy", fun _ => copy)] ++
    flatLabelTransactionMod.procs ++ flatFillRingLabelsMod.procs⟩

/-- Every placing program builds the label arrays with the stated linear bound. -/
theorem flatBuildColumnLabelsMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : flatBuildColumnLabelsMod.Placed p idx) :
    Meets w p (idx "flat_build_column_labels")
      ((flatBuildColumnLabelsSpec w).withCost fun (P, ring, old, _, _) _ =>
        40 * old.length + 60 * ring.length + 500 * P.encode.length + 300) := by
  have ht : flatLabelTransactionMod.Placed p idx := by
    intro n b hb
    exact hp n b (List.mem_append_left _ (List.mem_append_right _ hb))
  have hr : flatFillRingLabelsMod.Placed p idx := by
    intro n b hb
    exact hp n b (List.mem_append_right _ hb)
  apply flatBuildColumnLabels_meets
  · exact hp.get (n := "flat_build_column_labels")
      (b := fun idx => flatBuildColumnLabels (idx "flat_label_fill")
        (idx "flat_label_transaction") (idx "flat_label_copy") (idx "flat_fill_ring_labels"))
      (by first | mem_step | simp [flatBuildColumnLabelsMod])
  · exact fill_meets (hp.get (n := "flat_label_fill")
      (b := fun _ => fill) (by first | mem_step | simp [flatBuildColumnLabelsMod]))
  · exact flatLabelTransactionMod_meets ht
  · exact copy_meets (hp.get (n := "flat_label_copy")
      (b := fun _ => copy) (by first | mem_step | simp [flatBuildColumnLabelsMod]))
  · exact flatFillRingLabelsMod_meets hr

/-- The label-building module is deterministic and has distinct procedure names. -/
theorem flatBuildColumnLabelsMod_deterministic :
    flatBuildColumnLabelsMod.NoRand ∧ flatBuildColumnLabelsMod.names.Nodup := by
  constructor
  · intro pair hmem idx
    rcases List.mem_append.mp hmem with hleft | hring
    · rcases List.mem_append.mp hleft with hentry | htxn
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hentry
        rcases hentry with rfl | rfl | rfl
        · simp [flatBuildColumnLabels, Stmt.NoRand]
        · change fill.NoRand
          decide
        · change copy.NoRand
          decide
      · exact flatLabelTransactionMod_deterministic.1 pair htxn idx
    · exact flatFillRingLabelsMod_deterministic.1 pair hring idx
  · decide

end

end MinorDecomp.Wall
