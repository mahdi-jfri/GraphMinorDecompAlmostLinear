module

public import MinorDecomp.Wall.FlatTransAlgoEncodedContacts
import MinorDecomp.Wall.FlatTransAlgoOrientEncoded
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Reading one cycle's contacts with the whole transaction

The input preparation of GSW Lemma 7.1 (arXiv:2504.02532v1) reads
the two connected contacts of every oriented path with each selected cycle.
This file walks the shared transaction encoding and writes four contact bounds
per path, using the same cycle marks and four scratch words throughout. Each
cycle is marked once before this pass, rather than once per path.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- The four-word contact records for the first `k` paths. -/
def flatContactWords (bounds : ℕ → ℕ × ℕ × ℕ × ℕ) (k : ℕ) : List ℕ :=
  (List.range k).flatMap fun i =>
    [(bounds i).1, (bounds i).2.1, (bounds i).2.2.1, (bounds i).2.2.2]

/-- Appending one contact record to the output. -/
theorem flatContactWords_succ (bounds : ℕ → ℕ × ℕ × ℕ × ℕ) (k : ℕ) :
    flatContactWords bounds (k + 1) = flatContactWords bounds k ++
      [(bounds k).1, (bounds k).2.1, (bounds k).2.2.1, (bounds k).2.2.2] := by
  simp [flatContactWords, List.range_succ, List.flatMap_append]

/-- Each path contributes four words to the contact table. -/
@[simp] theorem flatContactWords_length (bounds : ℕ → ℕ × ℕ × ℕ × ℕ) (k : ℕ) :
    (flatContactWords bounds k).length = 4 * k := by
  induction k with
  | zero => simp [flatContactWords]
  | succ k ih => rw [flatContactWords_succ, List.length_append, ih]; simp; wr_omega

private theorem flatContactFour_memory (out a b c d : ℕ) :
    (out ↦ a) * (out + 1 ↦ b) * (out + 2 ↦ c) * (out + 3 ↦ d) =
      Assn.list out [a, b, c, d] := by
  simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc, Nat.reduceAdd]
  ac_rfl

/-- Read the four contact bounds of every path for one prepared cycle. -/
wram_def flatTransactionContacts (contactsP : ℕ) (tx, rp, hdr, out) {
  count := mem[tx]
  pos := tx + 1
  for i in 0 .. count {
    pos := contactsP(pos, rp, hdr, out + 4 * i)
    skip
  }
  return pos
}

/-- The contact table follows the order of paths in the shared transaction
encoding. All input arrays are preserved. Contact bounds are ghost values
specified by the cycle marks, and are not supplied to the program. -/
def flatTransactionContactsSpec (w : ℕ) :
    Spec (Transaction × List ℕ × (ℕ → ℕ × ℕ × ℕ × ℕ)) where
  pre := fun (P, marks, bounds) args => ⨆ (tx : ℕ) (rp : ℕ) (hdr : ℕ) (out : ℕ),
    ⌜args = [tx, rp, hdr, out] ∧ 1 < 2 ^ w ∧ (∀ m ∈ marks, m ≤ 1) ∧
      (∀ i (hi : i < P.paths.length),
        let Q := P.paths[i]'hi
        let b := bounds i
        b.1 < b.2.1 ∧ b.2.1 < b.2.2.1 ∧ b.2.2.1 < b.2.2.2 ∧
        b.2.2.2 ≤ Q.verts.length ∧ (∀ v ∈ Q.verts, v < marks.length) ∧
        ∀ j < Q.verts.length, marks.getD (Q.verts.getD j 0) 0 =
          if (b.1 ≤ j ∧ j < b.2.1) ∨ (b.2.2.1 ≤ j ∧ j < b.2.2.2) then 1 else 0) ∧
      tx + P.encode.length < 2 ^ w ∧ hdr + 4 < 2 ^ w ∧ out + 4 * P.paths.length < 2 ^ w⌝ *
    Assn.list tx P.encode * Assn.list rp marks * Assn.block hdr 4 *
    Assn.block out (4 * P.paths.length)
  post := fun (P, marks, bounds) args v => ⨆ (tx : ℕ) (rp : ℕ) (hdr : ℕ) (out : ℕ),
    ⌜args = [tx, rp, hdr, out] ∧ v = tx + P.encode.length⌝ *
    Assn.list tx P.encode * Assn.list rp marks * Assn.block hdr 4 *
    Assn.list out (flatContactWords bounds P.paths.length)

/-- The cycle-contact pass takes at most `600 * P.encode.length + 60` steps. -/
theorem flatTransactionContacts_meets {w : ℕ} {p : Program} {f contactsP : ℕ}
    (hp : p.procs[f]? = some (flatTransactionContacts contactsP))
    (hcontacts : Meets w p contactsP ((flatEncodedContactsSpec w).withCost fun x _ =>
      120 * x.1.verts.length + 450)) :
    Meets w p f ((flatTransactionContactsSpec w).withCost fun x _ =>
      600 * x.1.encode.length + 60) := by
  sep_enter ⟨P, marks, bounds⟩ with hw hbool hbounds htx hhdr hout
  let Ps := P.paths
  change out + 4 * Ps.length < 2 ^ w at hout
  have henc : P.encode.length = 1 + (Ps.flatMap Path.encode).length := by
    simp only [Transaction.encode, List.length_cons, Ps]
    wr_omega
  have count_size (qs : List Path) : qs.length ≤ (qs.flatMap Path.encode).length := by
    induction qs with
    | nil => simp
    | cons Q qs ih =>
      have hQpos : 1 ≤ Q.encode.length := by simp [Path.encode, encList]
      simp only [List.length_cons, List.flatMap_cons, List.length_append]
      wr_omega
  have hcountsize := count_size Ps
  have splitMemory (a : ℕ) : Assn.list a P.encode =
      (a ↦ Ps.length) * Assn.list (a + 1) (Ps.flatMap Path.encode) := by
    simp [Transaction.encode, Ps, Assn.list_cons]
  sep_apply (splitMemory tx)
  sep_step
  sep_step
  have hsplit0 : Assn.list (tx + 1) (Ps.flatMap Path.encode) =
      Assn.list (tx + 1) ((Ps.take 0).flatMap Path.encode) *
      Assn.list (tx + 1 + ((Ps.take 0).flatMap Path.encode).length)
        ((Ps.drop 0).flatMap Path.encode) := by simp
  sep_apply hsplit0
  sep_for fun i =>
    let preLen := ((Ps.take i).flatMap Path.encode).length
    let sufLen := ((Ps.drop i).flatMap Path.encode).length
    ⟨[tx, rp, hdr, out, Ps.length, tx + 1 + preLen, i], i ≤ Ps.length,
      550 * sufLen + 15,
      [tx ↦ Ps.length, Assn.list rp marks, Assn.block hdr 4,
       Assn.list (tx + 1) ((Ps.take i).flatMap Path.encode),
       Assn.list (tx + 1 + preLen) ((Ps.drop i).flatMap Path.encode),
       Assn.list out (flatContactWords bounds i),
       Assn.block (out + 4 * i) (4 * (Ps.length - i))]⟩
  · let Q := Ps[i]'hhi
    have hdata := hbounds i hhi
    obtain ⟨hab, hbc, hcd, hdn, hverts, hshape⟩ := hdata
    have hdrop : Ps.drop i = Q :: Ps.drop (i + 1) := List.drop_eq_getElem_cons hhi
    have htake : Ps.take (i + 1) = Ps.take i ++ [Q] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hhi]
      rfl
    have hQlen : Q.encode.length = Q.verts.length + Q.edges.length + 2 := by
      simp [Path.encode, encList]
      wr_omega
    have htotal : ((Ps.take i).flatMap Path.encode).length +
        ((Ps.drop i).flatMap Path.encode).length = (Ps.flatMap Path.encode).length := by
      rw [← List.length_append, ← List.flatMap_append, List.take_append_drop]
    have hsuffix : ((Ps.drop i).flatMap Path.encode).length =
        Q.encode.length + ((Ps.drop (i + 1)).flatMap Path.encode).length := by
      rw [hdrop, List.flatMap_cons, List.length_append]
    have hsplit : Assn.list (tx + 1 + ((Ps.take i).flatMap Path.encode).length)
        ((Ps.drop i).flatMap Path.encode) =
        Assn.list (tx + 1 + ((Ps.take i).flatMap Path.encode).length) Q.encode *
        Assn.list (tx + 1 + ((Ps.take i).flatMap Path.encode).length + Q.encode.length)
          ((Ps.drop (i + 1)).flatMap Path.encode) := by
      rw [hdrop, List.flatMap_cons, Assn.list_append]
    sep_apply hsplit
    sep_apply (congrArg (Assn.block (out + 4 * i))
      (show 4 * (Ps.length - i) = 4 + 4 * (Ps.length - (i + 1)) by wr_omega))
    sep_apply (Assn.block_add (out + 4 * i) 4 (4 * (Ps.length - (i + 1))))
    have hcurr : out + 4 * i + 4 < 2 ^ w := by wr_omega
    sep_step from (Q, marks, (bounds i).1, (bounds i).2.1, (bounds i).2.2.1, (bounds i).2.2.2)
    sep_apply (flatPathDescriptor_le_block hdr (tx + 1 + ((Ps.take i).flatMap Path.encode).length) Q)
    sep_apply (flatContactFour_memory (out + 4 * i) (bounds i).1 (bounds i).2.1
      (bounds i).2.2.1 (bounds i).2.2.2)
    have hjoinInput : Assn.list (tx + 1) ((Ps.take i).flatMap Path.encode) *
        Assn.list (tx + 1 + ((Ps.take i).flatMap Path.encode).length) Q.encode =
        Assn.list (tx + 1) ((Ps.take (i + 1)).flatMap Path.encode) := by
      rw [htake, List.flatMap_append, List.flatMap_singleton, Assn.list_append]
    sep_apply hjoinInput
    have hjoinOutput : Assn.list out (flatContactWords bounds i) *
        Assn.list (out + 4 * i)
          [(bounds i).1, (bounds i).2.1, (bounds i).2.2.1, (bounds i).2.2.2] =
        Assn.list out (flatContactWords bounds (i + 1)) := by
      rw [flatContactWords_succ, Assn.list_append, flatContactWords_length]
    sep_apply hjoinOutput
    have hpreNext : ((Ps.take (i + 1)).flatMap Path.encode).length =
        ((Ps.take i).flatMap Path.encode).length + Q.encode.length := by
      rw [htake, List.flatMap_append, List.flatMap_singleton, List.length_append]
    rw [hpreNext]
    sep_run
  · dsimp only [Spec.withCost, flatTransactionContactsSpec]
    simp only [splitMemory, List.take_length, List.drop_length, List.flatMap_nil,
      Nat.sub_self, Nat.mul_zero, Assn.block_zero]
    sep_run
  · simp only [List.drop_zero, flatContactWords, List.range_zero, List.flatMap_nil,
      Assn.list_nil, one_mul, Nat.mul_zero, Nat.add_zero, Nat.sub_zero]
    sep_entail

/-- One module supplies the cycle-contact pass for all transaction sizes. -/
def flatTransactionContactsMod : Module String :=
  ⟨[("flat_transaction_contacts", fun idx => flatTransactionContacts (idx "flat_encoded_contacts")),
    ("flat_encoded_contacts", fun idx => flatEncodedContacts
      (idx "flat_path_header") (idx "flat_two_contacts")),
    ("flat_path_header", fun _ => flatPathHeader),
    ("flat_two_contacts", fun idx => flatTwoContacts (idx "flat_contact_interval")),
    ("flat_contact_interval", fun idx => flatContactInterval (idx "flat_contact_search")),
    ("flat_contact_search", fun _ => flatContactSearch)]⟩

/-- The contact-pass module meets its specification in every placing program. -/
theorem flatTransactionContactsMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : flatTransactionContactsMod.Placed p idx) :
    Meets w p (idx "flat_transaction_contacts")
      ((flatTransactionContactsSpec w).withCost fun x _ => 600 * x.1.encode.length + 60) := by
  apply flatTransactionContacts_meets
  · exact hp.get (n := "flat_transaction_contacts")
      (b := fun idx => flatTransactionContacts (idx "flat_encoded_contacts"))
      (by first | mem_step | simp [flatTransactionContactsMod])
  · apply flatEncodedContacts_meets
    · exact hp.get (n := "flat_encoded_contacts")
        (b := fun idx => flatEncodedContacts (idx "flat_path_header") (idx "flat_two_contacts"))
        (by first | mem_step | simp [flatTransactionContactsMod])
    · exact flatPathHeader_meets (hp.get (n := "flat_path_header")
        (b := fun _ => flatPathHeader) (by first | mem_step | simp [flatTransactionContactsMod]))
    · apply flatTwoContacts_meets
      · exact hp.get (n := "flat_two_contacts")
          (b := fun idx => flatTwoContacts (idx "flat_contact_interval"))
          (by first | mem_step | simp [flatTransactionContactsMod])
      · apply flatContactInterval_meets
        · exact hp.get (n := "flat_contact_interval")
            (b := fun idx => flatContactInterval (idx "flat_contact_search"))
            (by first | mem_step | simp [flatTransactionContactsMod])
        · exact flatContactSearch_meets (hp.get (n := "flat_contact_search")
            (b := fun _ => flatContactSearch) (by first | mem_step | simp [flatTransactionContactsMod]))

/-- The contact-pass module has no random instructions or repeated names. -/
theorem flatTransactionContactsMod_deterministic :
    flatTransactionContactsMod.NoRand ∧ flatTransactionContactsMod.names.Nodup := by
  constructor
  · intro pair hmem idx
    simp only [flatTransactionContactsMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [flatTransactionContacts, flatEncodedContacts, flatPathHeader, flatTwoContacts,
        flatContactInterval, flatContactSearch, forRange, forUp, Stmt.NoRand]
  · decide

end

end MinorDecomp.Wall
