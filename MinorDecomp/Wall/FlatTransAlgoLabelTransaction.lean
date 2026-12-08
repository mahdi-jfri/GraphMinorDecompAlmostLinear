module

public import MinorDecomp.Wall.FlatTransAlgoLabelEncodedPath
public import MinorDecomp.Wall.FlatTransAlgoTransactionContacts
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Labeling every inner transaction-path segment

GSW Lemma 7.1 assigns column `i` to the inner portion of path `i`.
This pass reads the encoded transaction once and uses the first and fourth
entries of each contact record to label that portion. The same contact table
and four descriptor words are reused throughout the pass.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- Labels after assigning the first `k` inner path segments to their columns. -/
def flatLabelTransactionPrefix (P : Transaction) (initial : List ℕ)
    (bounds : ℕ → ℕ × ℕ × ℕ × ℕ) : ℕ → List ℕ
  | 0 => initial
  | k + 1 => flatLabelSlicePrefix (P.paths.getD k ⟨[], []⟩).verts
      (flatLabelTransactionPrefix P initial bounds k) (bounds k).1 (k + 1)
      ((bounds k).2.2.2 - (bounds k).1)

/-- The transaction labeling pass preserves the vertex-array length. -/
theorem flatLabelTransactionPrefix_length (P : Transaction) (initial : List ℕ)
    (bounds : ℕ → ℕ × ℕ × ℕ × ℕ) (k : ℕ) :
    (flatLabelTransactionPrefix P initial bounds k).length = initial.length := by
  induction k with
  | zero => rfl
  | succ k ih => exact (flatLabelSlicePrefix_length ..).trans ih

private theorem contactWords_head (bounds : ℕ → ℕ × ℕ × ℕ × ℕ) (i n : ℕ) :
    flatContactWords (fun j => bounds (i + j)) (n + 1) =
      [(bounds i).1, (bounds i).2.1, (bounds i).2.2.1, (bounds i).2.2.2] ++
        flatContactWords (fun j => bounds (i + 1 + j)) n := by
  simp only [flatContactWords, List.range_succ_eq_map, List.flatMap_cons,
    List.flatMap_map, Nat.add_zero]
  congr 1
  congr 1
  funext j
  have he : i + j.succ = i + 1 + j := by wr_omega
  rw [he]

private theorem contactWords_add (bounds : ℕ → ℕ × ℕ × ℕ × ℕ) (i n : ℕ) :
    flatContactWords bounds (i + n) = flatContactWords bounds i ++
      flatContactWords (fun j => bounds (i + j)) n := by
  simp only [flatContactWords, List.range_add, List.flatMap_append, List.flatMap_map]

/-- Label the inner segment of every path, advancing through shared path records. -/
wram_def flatLabelTransaction (labelP : ℕ) (tx, hdr, contacts, dst) {
  count := mem[tx]
  pos := tx + 1
  for i in 0 .. count {
    pos := labelP(pos, hdr, contacts + 4 * i, dst, i + 1)
    skip
  }
  return pos
}

/-- The transaction and its contact table are preserved. The label array records
all inner path segments in path order. -/
def flatLabelTransactionSpec (w : ℕ) :
    Spec (Transaction × List ℕ × (ℕ → ℕ × ℕ × ℕ × ℕ)) where
  pre := fun (P, initial, bounds) args =>
    ⨆ (tx : ℕ) (hdr : ℕ) (contacts : ℕ) (dst : ℕ),
    ⌜args = [tx, hdr, contacts, dst] ∧ 1 < 2 ^ w ∧
      (∀ i (hi : i < P.paths.length),
        (bounds i).1 ≤ (bounds i).2.2.2 ∧
        (bounds i).2.2.2 ≤ (P.paths[i]'hi).verts.length ∧
        ∀ v ∈ (P.paths[i]'hi).verts, v < initial.length) ∧
      tx + P.encode.length < 2 ^ w ∧ hdr + 4 < 2 ^ w ∧
      contacts + 4 * P.paths.length < 2 ^ w ∧ dst + initial.length < 2 ^ w⌝ *
      Assn.list tx P.encode * Assn.block hdr 4 *
      Assn.list contacts (flatContactWords bounds P.paths.length) * Assn.list dst initial
  post := fun (P, initial, bounds) args ret =>
    ⨆ (tx : ℕ) (hdr : ℕ) (contacts : ℕ) (dst : ℕ),
    ⌜args = [tx, hdr, contacts, dst] ∧ ret = tx + P.encode.length⌝ *
      Assn.list tx P.encode * Assn.block hdr 4 *
      Assn.list contacts (flatContactWords bounds P.paths.length) *
      Assn.list dst (flatLabelTransactionPrefix P initial bounds P.paths.length)

/-- Labeling every path segment costs at most `500 * P.encode.length + 100` steps. -/
theorem flatLabelTransaction_meets {w : ℕ} {p : Program} {f labelP : ℕ}
    (hp : p.procs[f]? = some (flatLabelTransaction labelP))
    (hlabel : Meets w p labelP ((flatLabelEncodedPathSpec w).withCost fun x _ =>
      50 * x.1.verts.length + 300)) :
    Meets w p f ((flatLabelTransactionSpec w).withCost fun x _ =>
      500 * x.1.encode.length + 100) := by
  sep_enter ⟨P, initial, bounds⟩ with hw hbounds htx hhdr hcontacts hdst
  let Ps := P.paths
  change contacts + 4 * Ps.length < 2 ^ w at hcontacts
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
  have tableMemory (j : ℕ) (hj : j ≤ Ps.length) :
      Assn.list contacts (flatContactWords bounds Ps.length) =
        Assn.list contacts (flatContactWords bounds j) *
        Assn.list (contacts + 4 * j)
          (flatContactWords (fun k => bounds (j + k)) (Ps.length - j)) := by
    conv_lhs => rw [show Ps.length = j + (Ps.length - j) by wr_omega, contactWords_add]
    rw [Assn.list_append, flatContactWords_length]
  sep_for fun i =>
    let preLen := ((Ps.take i).flatMap Path.encode).length
    let sufLen := ((Ps.drop i).flatMap Path.encode).length
    ⟨[tx, hdr, contacts, dst, Ps.length, tx + 1 + preLen, i], i ≤ Ps.length,
      450 * sufLen + 20,
      [tx ↦ Ps.length, Assn.block hdr 4,
       Assn.list (tx + 1) ((Ps.take i).flatMap Path.encode),
       Assn.list (tx + 1 + preLen) ((Ps.drop i).flatMap Path.encode),
       Assn.list contacts (flatContactWords bounds Ps.length),
       Assn.list dst (flatLabelTransactionPrefix P initial bounds i)]⟩
  · let Q := Ps[i]'hhi
    obtain ⟨hlo, hhiBound, hverts⟩ := hbounds i hhi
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
    sep_apply (tableMemory i hinv)
    have hrest : Ps.length - i = (Ps.length - (i + 1)) + 1 := by wr_omega
    have hctsplit : Assn.list (contacts + 4 * i)
          (flatContactWords (fun j => bounds (i + j)) (Ps.length - i)) =
        Assn.list (contacts + 4 * i)
          [(bounds i).1, (bounds i).2.1, (bounds i).2.2.1, (bounds i).2.2.2] *
        Assn.list (contacts + 4 * i + 4)
          (flatContactWords (fun j => bounds (i + 1 + j)) (Ps.length - (i + 1))) := by
      rw [hrest, contactWords_head, Assn.list_append]
      rfl
    sep_apply hctsplit
    have hcurr : contacts + 4 * i + 4 < 2 ^ w := by wr_omega
    have hcurrentLen := flatLabelTransactionPrefix_length P initial bounds i
    have hcurrentBound : ∀ v ∈ Q.verts,
        v < (flatLabelTransactionPrefix P initial bounds i).length := by
      rw [hcurrentLen]
      exact hverts
    sep_step from (Q, flatLabelTransactionPrefix P initial bounds i, bounds i, i + 1)
    have hlabelNext : flatLabelSlicePrefix Q.verts (flatLabelTransactionPrefix P initial bounds i)
          (bounds i).1 (i + 1) ((bounds i).2.2.2 - (bounds i).1) =
        flatLabelTransactionPrefix P initial bounds (i + 1) := by
      rw [flatLabelTransactionPrefix, List.getD_eq_getElem _ _ hhi]
    rw [hlabelNext]
    have hjoinInput : Assn.list (tx + 1) ((Ps.take i).flatMap Path.encode) *
        Assn.list (tx + 1 + ((Ps.take i).flatMap Path.encode).length) Q.encode =
        Assn.list (tx + 1) ((Ps.take (i + 1)).flatMap Path.encode) := by
      rw [htake, List.flatMap_append, List.flatMap_singleton, Assn.list_append]
    sep_apply hjoinInput
    have hjoinContacts : Assn.list contacts (flatContactWords bounds i) *
        Assn.list (contacts + 4 * i)
          [(bounds i).1, (bounds i).2.1, (bounds i).2.2.1, (bounds i).2.2.2] =
        Assn.list contacts (flatContactWords bounds (i + 1)) := by
      rw [flatContactWords_succ, Assn.list_append, flatContactWords_length]
    sep_apply hjoinContacts
    sep_apply (tableMemory (i + 1) (by wr_omega)).symm
    have hpreNext : ((Ps.take (i + 1)).flatMap Path.encode).length =
        ((Ps.take i).flatMap Path.encode).length + Q.encode.length := by
      rw [htake, List.flatMap_append, List.flatMap_singleton, List.length_append]
    rw [hpreNext]
    sep_run
  · dsimp only [Spec.withCost, flatLabelTransactionSpec]
    simp only [splitMemory, List.take_length, List.drop_length, List.flatMap_nil, Assn.list_nil, flatContactWords]
    sep_run
  · simp only [List.drop_zero, Nat.sub_zero]
    push_cast
    wr_omega


/-- One uniform module labels all inner transaction-path segments. -/
def flatLabelTransactionMod : Module String :=
  ⟨[("flat_label_transaction", fun idx => flatLabelTransaction (idx "flat_inner_label_encoded"))] ++
    flatLabelEncodedPathMod.procs⟩

/-- The linked transaction-labeling pass has its explicit linear cost. -/
theorem flatLabelTransactionMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : flatLabelTransactionMod.Placed p idx) :
    Meets w p (idx "flat_label_transaction")
      ((flatLabelTransactionSpec w).withCost fun x _ => 500 * x.1.encode.length + 100) := by
  have he : flatLabelEncodedPathMod.Placed p idx := by
    intro n b hb
    exact hp n b (List.mem_append_right _ hb)
  exact flatLabelTransaction_meets
    (hp.get (n := "flat_label_transaction")
      (b := fun idx => flatLabelTransaction (idx "flat_inner_label_encoded"))
      (by first | mem_step | simp [flatLabelTransactionMod]))
    (flatLabelEncodedPathMod_meets he)

/-- The transaction-labeling module is deterministic and has distinct names. -/
theorem flatLabelTransactionMod_deterministic :
    flatLabelTransactionMod.NoRand ∧ flatLabelTransactionMod.names.Nodup := by
  constructor
  · intro pair hmem idx
    rcases List.mem_append.mp hmem with hentry | hrest
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hentry
      subst pair
      simp [flatLabelTransaction, forRange, forUp, Stmt.NoRand]
    · exact flatLabelEncodedPathMod_deterministic.1 pair hrest idx
  · decide

end

end MinorDecomp.Wall
