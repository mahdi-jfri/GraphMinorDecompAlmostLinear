module

public import MinorDecomp.Wall.FlatTransAlgoPathHeader
public import MinorDecomp.Wall.FlatTransAlgoTwoContacts
import MinorDecomp.Wram.FastArithHook

/-!
# Reading both contacts from a shared-format path record

The input preparation for GSW Lemma 7.1 (arXiv:2504.02532v1) reads
the cycle contacts of each oriented transaction path. This file composes the
path-header reader with the two-contact reader. It preserves the full encoded
path, including its edge list, and returns the address of the next record.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- Read a path record's two cycle contacts without copying its vertices. -/
wram_def flatEncodedContacts (headerP contactsP : ℕ) (ptr, rp, hdr, out) {
  finish := headerP(ptr, hdr)
  vp := mem[hdr]
  vn := mem[hdr + 1]
  unused := contactsP(vp, vn, rp, out)
  return finish
}

/-- The four output words give the two half-open contact intervals. The input
path encoding and cycle marks are preserved, and the scratch descriptors remain
available for reuse. The contact bounds are ghost values, not machine arguments. -/
def flatEncodedContactsSpec (w : ℕ) :
    Spec (Path × List ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (P, marks, a, b, c, d) args =>
    ⨆ (ptr : ℕ) (rp : ℕ) (hdr : ℕ) (out : ℕ),
    ⌜args = [ptr, rp, hdr, out] ∧ 1 < 2 ^ w ∧
      a < b ∧ b < c ∧ c < d ∧ d ≤ P.verts.length ∧
      (∀ v ∈ P.verts, v < marks.length) ∧ (∀ m ∈ marks, m ≤ 1) ∧
      (∀ j < P.verts.length, marks.getD (P.verts.getD j 0) 0 =
        if (a ≤ j ∧ j < b) ∨ (c ≤ j ∧ j < d) then 1 else 0) ∧
      ptr + P.encode.length < 2 ^ w ∧ hdr + 4 < 2 ^ w ∧ out + 4 < 2 ^ w⌝ *
    Assn.list ptr P.encode * Assn.list rp marks * Assn.block hdr 4 * Assn.block out 4
  post := fun (P, marks, a, b, c, d) args v =>
    ⨆ (ptr : ℕ) (rp : ℕ) (hdr : ℕ) (out : ℕ),
    ⌜args = [ptr, rp, hdr, out] ∧ v = ptr + P.encode.length⌝ *
    Assn.list ptr P.encode * Assn.list rp marks *
    (hdr ↦ ptr + 1) * (hdr + 1 ↦ P.verts.length) *
    (hdr + 2 ↦ ptr + 1 + P.verts.length + 1) * (hdr + 3 ↦ P.edges.length) *
    (out ↦ a) * (out + 1 ↦ b) * (out + 2 ↦ c) * (out + 3 ↦ d)

/-- Reading the encoded path's contacts costs at most `120 * P.verts.length + 450` steps. -/
theorem flatEncodedContacts_meets {w : ℕ} {p : Program} {f headerP contactsP : ℕ}
    (hp : p.procs[f]? = some (flatEncodedContacts headerP contactsP))
    (hheader : Meets w p headerP ((flatPathHeaderSpec w).withCost fun _ _ => 100))
    (hcontacts : Meets w p contactsP ((flatTwoContactsSpec w).withCost fun x _ =>
      120 * x.1.length + 300)) :
    Meets w p f ((flatEncodedContactsSpec w).withCost fun x _ =>
      120 * x.1.verts.length + 450) := by
  sep_enter ⟨P, marks, a, b, c, d⟩ with
    hw hab hbc hcd hdn hverts hbool hshape hptr hhdr hout
  have splitMemory (pos : ℕ) : Assn.list pos P.encode =
      (pos ↦ P.verts.length) * Assn.list (pos + 1) P.verts *
      (pos + 1 + P.verts.length ↦ P.edges.length) *
      Assn.list (pos + 1 + P.verts.length + 1) P.edges := by
    simp only [Path.encode, encList, Assn.list_append, Assn.list_cons,
      List.length_cons, Nat.add_assoc]
    ac_rfl
  sep_step from P
  sep_apply (splitMemory ptr)
  dsimp only [Spec.withCost, flatEncodedContactsSpec]
  simp only [splitMemory]
  sep_step
  sep_step
  sep_step from (P.verts, marks, a, b, c, d)
  sep_run

end

end MinorDecomp.Wall
