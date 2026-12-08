module

public import MinorDecomp.Wall.FlatTransAlgoOrientEncoded
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Orienting every path of an encoded transaction

The input preparation of `find_flat_transaction` (GSW Lemma 7.1,
arXiv:2504.02532v1) orients each original path from the first boundary. This file
walks the shared `Transaction.encode` representation, orienting one record at
a time and reusing four scratch words for its array descriptors. The boundary
marks are preserved and the transaction encoding keeps its length.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- Orient all path records in an encoded transaction. -/
wram_def flatOrientTransaction (orientP : ℕ) (mx, tx, hdr) {
  count := mem[tx]
  pos := tx + 1
  for i in 0 .. count {
    pos := orientP(mx, pos, hdr)
    skip
  }
  return pos
}

/-- Orienting the transaction replaces each record by its boundary orientation.
The four scratch words are returned for reuse, and the boundary marks are preserved. -/
def flatOrientTransactionSpec (w : ℕ) : Spec (Transaction × List ℕ) where
  pre := fun (P, marks) args => ⨆ (mx : ℕ) (tx : ℕ) (hdr : ℕ),
    ⌜args = [mx, tx, hdr] ∧ 1 < 2 ^ w ∧
      (∀ Q ∈ P.paths, Q.verts ≠ [] ∧ Q.first < marks.length) ∧
      tx + P.encode.length < 2 ^ w ∧ hdr + 4 < 2 ^ w⌝ *
    Assn.list mx marks * Assn.list tx P.encode * Assn.block hdr 4
  post := fun (P, marks) args v => ⨆ (mx : ℕ) (tx : ℕ) (hdr : ℕ),
    ⌜args = [mx, tx, hdr] ∧ v = tx + P.encode.length⌝ *
    Assn.list mx marks *
    Assn.list tx (Transaction.encode ⟨P.paths.map (fun Q => flatOrientedPath Q marks)⟩) *
    Assn.block hdr 4

/-- Orienting all paths has linear cost in the shared transaction encoding. -/
theorem flatOrientTransaction_meets {w : ℕ} {p : Program} {f orientP : ℕ}
    (hp : p.procs[f]? = some (flatOrientTransaction orientP))
    (horient : Meets w p orientP ((flatOrientEncodedPathSpec w).withCost fun x _ =>
      21 * (x.1.verts.length + x.1.edges.length) + 250)) :
    Meets w p f ((flatOrientTransactionSpec w).withCost fun x _ =>
      300 * x.1.encode.length + 50) := by
  sep_enter ⟨P, marks⟩ with hw hpaths htx hhdr
  let Ps := P.paths
  have henc : P.encode.length = 1 + (Ps.flatMap Path.encode).length := by
    simp only [Transaction.encode, List.length_cons, Ps]
    wr_omega
  have hmem : Assn.list tx P.encode =
      (tx ↦ Ps.length) * Assn.list (tx + 1) (Ps.flatMap Path.encode) := by
    simp [Transaction.encode, Ps, Assn.list_cons]
  have count_size (qs : List Path) : qs.length ≤ (qs.flatMap Path.encode).length := by
    induction qs with
    | nil => simp
    | cons Q qs ih =>
      have hQpos : 1 ≤ Q.encode.length := by simp [Path.encode, encList]
      simp only [List.length_cons, List.flatMap_cons, List.length_append]
      wr_omega
  have hcountsize := count_size Ps
  sep_apply hmem
  sep_step
  sep_step
  have hsplit0 : Assn.list (tx + 1) (Ps.flatMap Path.encode) =
      Assn.list (tx + 1) (((Ps.take 0).map (fun Q => flatOrientedPath Q marks)).flatMap Path.encode) *
      Assn.list (tx + 1 + ((Ps.take 0).flatMap Path.encode).length)
        ((Ps.drop 0).flatMap Path.encode) := by simp
  sep_apply hsplit0
  sep_for fun i =>
    let preLen := ((Ps.take i).flatMap Path.encode).length
    let sufLen := ((Ps.drop i).flatMap Path.encode).length
    ⟨[mx, tx, hdr, Ps.length, tx + 1 + preLen, i], i ≤ Ps.length,
      280 * sufLen + 15,
      [Assn.list mx marks, tx ↦ Ps.length,
       Assn.list (tx + 1) (((Ps.take i).map (fun Q => flatOrientedPath Q marks)).flatMap Path.encode),
       Assn.list (tx + 1 + preLen) ((Ps.drop i).flatMap Path.encode),
       Assn.block hdr 4]⟩
  · let Q := Ps[i]'hhi
    have hdrop : Ps.drop i = Q :: Ps.drop (i + 1) := List.drop_eq_getElem_cons hhi
    have htake : Ps.take (i + 1) = Ps.take i ++ [Q] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hhi]
      rfl
    have hQ := hpaths Q (List.getElem_mem hhi)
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
    sep_step from (Q, marks)
    sep_apply (flatPathDescriptor_le_block hdr (tx + 1 + ((Ps.take i).flatMap Path.encode).length) Q)
    have hprefLen := flatOrientedPaths_encode_length (Ps.take i) marks
    have hjoin : Assn.list (tx + 1)
        (((Ps.take i).map (fun Q => flatOrientedPath Q marks)).flatMap Path.encode) *
        Assn.list (tx + 1 + ((Ps.take i).flatMap Path.encode).length) (flatOrientedPath Q marks).encode =
        Assn.list (tx + 1)
          (((Ps.take (i + 1)).map (fun Q => flatOrientedPath Q marks)).flatMap Path.encode) := by
      rw [htake, List.map_append, List.flatMap_append]
      simp only [List.map_singleton, List.flatMap_singleton]
      rw [Assn.list_append, hprefLen]
    sep_apply hjoin
    have hpreNext : ((Ps.take (i + 1)).flatMap Path.encode).length =
        ((Ps.take i).flatMap Path.encode).length + Q.encode.length := by
      rw [htake, List.flatMap_append, List.flatMap_singleton, List.length_append]
    rw [hpreNext]
    sep_run
  · have hfinal (a : ℕ) : Assn.list a
        (Transaction.encode ⟨P.paths.map (fun Q => flatOrientedPath Q marks)⟩) =
        (a ↦ Ps.length) * Assn.list (a + 1)
          ((Ps.map (fun Q => flatOrientedPath Q marks)).flatMap Path.encode) := by
      simp [Transaction.encode, Ps, Assn.list_cons]
    dsimp only [Spec.withCost, flatOrientTransactionSpec]
    simp only [hfinal]
    simp only [List.take_length, List.drop_length, List.flatMap_nil]
    sep_run
  · simp only [List.drop_zero]
    wr_omega

/-- One module supplies the whole transaction-orientation pass for all inputs. -/
def flatOrientTransactionMod : Module String :=
  ⟨[("flat_orient_transaction", fun idx => flatOrientTransaction (idx "flat_orient_encoded_path")),
    ("flat_orient_encoded_path", fun idx => flatOrientEncodedPath
      (idx "flat_path_header") (idx "flat_orient_path")),
    ("flat_path_header", fun _ => flatPathHeader),
    ("flat_orient_path", fun idx => flatOrientPath (idx "flat_reverse")),
    ("flat_reverse", fun _ => WordRAM.Std.reverse)]⟩

/-- The transaction-orientation module meets its specification in every placing program. -/
theorem flatOrientTransactionMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : flatOrientTransactionMod.Placed p idx) :
    Meets w p (idx "flat_orient_transaction") ((flatOrientTransactionSpec w).withCost fun x _ =>
      300 * x.1.encode.length + 50) := by
  apply flatOrientTransaction_meets
  · exact hp.get (n := "flat_orient_transaction")
      (b := fun idx => flatOrientTransaction (idx "flat_orient_encoded_path"))
      (by first | mem_step | simp [flatOrientTransactionMod])
  · apply flatOrientEncodedPath_meets
    · exact hp.get (n := "flat_orient_encoded_path")
        (b := fun idx => flatOrientEncodedPath (idx "flat_path_header")
          (idx "flat_orient_path")) (by first | mem_step | simp [flatOrientTransactionMod])
    · exact flatPathHeader_meets (hp.get (n := "flat_path_header")
        (b := fun _ => flatPathHeader) (by first | mem_step | simp [flatOrientTransactionMod]))
    · apply flatOrientPath_meets
      · exact hp.get (n := "flat_orient_path")
          (b := fun idx => flatOrientPath (idx "flat_reverse")) (by first | mem_step | simp [flatOrientTransactionMod])
      · exact WordRAM.Std.reverse_meets (hp.get (n := "flat_reverse")
          (b := fun _ => WordRAM.Std.reverse) (by first | mem_step | simp [flatOrientTransactionMod]))

/-- The transaction-orientation module has no random instructions or repeated names. -/
theorem flatOrientTransactionMod_deterministic :
    flatOrientTransactionMod.NoRand ∧ flatOrientTransactionMod.names.Nodup := by
  constructor
  · intro pair hmem idx
    simp only [flatOrientTransactionMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;>
      simp [flatOrientTransaction, flatOrientEncodedPath, flatPathHeader, flatOrientPath,
        WordRAM.Std.reverse, forRange, forUp, Stmt.NoRand]
  · decide

end

end MinorDecomp.Wall
