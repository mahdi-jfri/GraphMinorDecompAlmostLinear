module

public import MinorDecomp.Wall.FlatTransAlgoRingMarks
public import MinorDecomp.Wall.FlatTransAlgoTransactionContacts
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Preparing all transaction contacts for one cycle

GSW Lemma 7.1 (arXiv:2504.02532v1) reads a bounded number of nest
cycles in its input preparation. This file marks one cycle once and scans the
whole transaction against those marks. Its cost is linear in the vertex-array
length, the cycle length, and the transaction encoding length. The bounds in
its specification describe the two separated contacts of each path with the
cycle. They are not arguments to the program.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- Mark one cycle and read its contacts with every transaction path. -/
wram_def flatPrepareRing (markP contactsP : ℕ) (tx, rp, n, cp, clen, hdr, out) {
  unused := markP(rp, n, cp, clen)
  finish := contactsP(tx, rp, hdr, out)
  return finish
}

/-- Input conditions describe two separated cycle contacts per path. The output
is the four-word contact table in path order, with the shared input preserved. -/
def flatPrepareRingSpec (w : ℕ) :
    Spec (Transaction × List ℕ × List ℕ × (ℕ → ℕ × ℕ × ℕ × ℕ)) where
  pre := fun (P, ring, old, bounds) args =>
    ⨆ (tx : ℕ) (rp : ℕ) (cp : ℕ) (hdr : ℕ) (out : ℕ),
    ⌜args = [tx, rp, old.length, cp, ring.length, hdr, out] ∧ 1 < 2 ^ w ∧
      (∀ v ∈ ring, v < old.length) ∧
      (∀ i (hi : i < P.paths.length),
        let Q := P.paths[i]'hi
        let b := bounds i
        b.1 < b.2.1 ∧ b.2.1 < b.2.2.1 ∧ b.2.2.1 < b.2.2.2 ∧
        b.2.2.2 ≤ Q.verts.length ∧ (∀ v ∈ Q.verts, v < old.length) ∧
        ∀ j < Q.verts.length, Q.verts.getD j 0 ∈ ring ↔
          (b.1 ≤ j ∧ j < b.2.1) ∨ (b.2.2.1 ≤ j ∧ j < b.2.2.2)) ∧
      tx + P.encode.length < 2 ^ w ∧ rp + old.length < 2 ^ w ∧
      cp + ring.length < 2 ^ w ∧ hdr + 4 < 2 ^ w ∧ out + 4 * P.paths.length < 2 ^ w⌝ *
    Assn.list tx P.encode * Assn.list rp old * Assn.list cp ring *
    Assn.block hdr 4 * Assn.block out (4 * P.paths.length)
  post := fun (P, ring, old, bounds) args v =>
    ⨆ (tx : ℕ) (rp : ℕ) (cp : ℕ) (hdr : ℕ) (out : ℕ),
    ⌜args = [tx, rp, old.length, cp, ring.length, hdr, out] ∧ v = tx + P.encode.length⌝ *
    Assn.list tx P.encode *
    Assn.list rp (markSlicePrefix ring (List.replicate old.length 0) 0 ring.length) *
    Assn.list cp ring * Assn.block hdr 4 * Assn.list out (flatContactWords bounds P.paths.length)

/-- Preparing one cycle's contacts costs at most
`14 * old.length + 50 * ring.length + 600 * P.encode.length + 180` steps. -/
theorem flatPrepareRing_meets {w : ℕ} {p : Program} {f markP contactsP : ℕ}
    (hp : p.procs[f]? = some (flatPrepareRing markP contactsP))
    (hmark : Meets w p markP ((flatMarkRingSpec w).withCost fun x _ =>
      14 * x.1.length + 50 * x.2.length + 80))
    (hcontacts : Meets w p contactsP ((flatTransactionContactsSpec w).withCost fun x _ =>
      600 * x.1.encode.length + 60)) :
    Meets w p f ((flatPrepareRingSpec w).withCost fun x _ =>
      14 * x.2.2.1.length + 50 * x.2.1.length + 600 * x.1.encode.length + 180) := by
  sep_enter ⟨P, ring, old, bounds⟩ with
    hw hring hbounds htx hrp hcp hhdr hout
  let marks := markSlicePrefix ring (List.replicate old.length 0) 0 ring.length
  have hlen : marks.length = old.length := by
    simp only [marks, length_markSlicePrefix, List.length_replicate]
  have hbool : ∀ m ∈ marks, m ≤ 1 := flatMarkRing_bool old.length ring
  have hdata : ∀ i (hi : i < P.paths.length),
      let Q := P.paths[i]'hi
      let b := bounds i
      b.1 < b.2.1 ∧ b.2.1 < b.2.2.1 ∧ b.2.2.1 < b.2.2.2 ∧
      b.2.2.2 ≤ Q.verts.length ∧ (∀ v ∈ Q.verts, v < marks.length) ∧
      ∀ j < Q.verts.length, marks.getD (Q.verts.getD j 0) 0 =
        if (b.1 ≤ j ∧ j < b.2.1) ∨ (b.2.2.1 ≤ j ∧ j < b.2.2.2) then 1 else 0 := by
    intro i hi
    obtain ⟨hab, hbc, hcd, hdn, hverts, hshape⟩ := hbounds i hi
    refine ⟨hab, hbc, hcd, hdn, ?_, ?_⟩
    · intro v hv
      rw [hlen]
      exact hverts v hv
    · intro j hj
      have hv : (P.paths[i]'hi).verts.getD j 0 < old.length := by
        rw [List.getD_eq_getElem _ _ hj]
        exact hverts _ (List.getElem_mem hj)
      rw [flatMarkRing_getD old.length ring _ hv]
      simp only [hshape j hj]
  sep_step from (old, ring)
  sep_step from (P, marks, bounds)
  sep_run

/-- Preparing a cycle's contacts uses no randomness. -/
theorem flatPrepareRing_noRand (markP contactsP : ℕ) : (flatPrepareRing markP contactsP).NoRand := by
  simp [flatPrepareRing, Stmt.NoRand]

/-- One deterministic module supplies marking and the complete per-cycle contact pass. -/
def flatPrepareRingMod : Module String :=
  ⟨[("flat_prepare_ring", fun idx => flatPrepareRing
      (idx "flat_mark_ring") (idx "flat_transaction_contacts"))] ++
    flatRingMarksMod.procs ++ flatTransactionContactsMod.procs⟩

/-- The per-cycle preparation module meets its specification in every placing program. -/
theorem flatPrepareRingMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : flatPrepareRingMod.Placed p idx) :
    Meets w p (idx "flat_prepare_ring") ((flatPrepareRingSpec w).withCost fun x _ =>
      14 * x.2.2.1.length + 50 * x.2.1.length + 600 * x.1.encode.length + 180) := by
  have hmark : flatRingMarksMod.Placed p idx := by
    intro n b hb
    exact hp n b (by
      change (n, b) ∈ [_] ++ flatRingMarksMod.procs ++ flatTransactionContactsMod.procs
      exact List.mem_append_left _ (List.mem_append_right _ hb))
  have hcontacts : flatTransactionContactsMod.Placed p idx := by
    intro n b hb
    exact hp n b (by
      change (n, b) ∈ [_] ++ flatRingMarksMod.procs ++ flatTransactionContactsMod.procs
      exact List.mem_append_right _ hb)
  apply flatPrepareRing_meets
  · exact hp.get (n := "flat_prepare_ring")
      (b := fun idx => flatPrepareRing (idx "flat_mark_ring") (idx "flat_transaction_contacts"))
      (by first | mem_step | simp [flatPrepareRingMod])
  · exact flatRingMarksMod_meets hmark
  · exact flatTransactionContactsMod_meets hcontacts

/-- The per-cycle preparation module has no random instructions or repeated names. -/
theorem flatPrepareRingMod_deterministic :
    flatPrepareRingMod.NoRand ∧ flatPrepareRingMod.names.Nodup := by
  constructor
  · intro pair hmem idx
    change pair ∈ [_] ++ flatRingMarksMod.procs ++ flatTransactionContactsMod.procs at hmem
    rcases List.mem_append.mp hmem with hleft | hright
    · rcases List.mem_append.mp hleft with hmain | hmark
      · simp only [List.mem_singleton] at hmain
        subst pair
        exact flatPrepareRing_noRand _ _
      · exact flatRingMarksMod_deterministic.1 pair hmark idx
    · exact flatTransactionContactsMod_deterministic.1 pair hright idx
  · decide

end

end MinorDecomp.Wall
