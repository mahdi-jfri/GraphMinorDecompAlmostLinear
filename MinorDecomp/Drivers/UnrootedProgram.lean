module

public import MinorDecomp.Drivers.Unrooted
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Preparing the unrooted query

The target is read at run time. The driver writes one allowed row by copying
the target graph and appending an empty label list for each of its vertices.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- Prepare the singleton allowed list in the unrooted request of Theorem 2.1.
The caller supplies a zero-filled tail for the empty labels. -/
wram_def prepareUnrooted (copyP : ℕ) (a, len, out) {
  n := mem[a]
  mem[out] := 1
  tmp := copyP(a, out + 1, len)
  mem[out + 1 + len] := n
  return 0
}

/-- The output layout is the one consumed by `rootedQuerySpec`. -/
def prepareUnrootedSpec (w : ℕ) : Spec Graph where
  pre := fun H args => ⨆ (a : ℕ) (out : ℕ),
    ⌜args = [a, H.encode.length, out] ∧ 1 < 2 ^ w ∧
      a + H.encode.length < 2 ^ w ∧
      out + H.encode.length + H.n + 2 < 2 ^ w⌝ *
    Assn.list a H.encode * (out ↦ 0) *
    Assn.list (out + 1) (List.replicate H.encode.length 0) *
    (out + 1 + H.encode.length ↦ 0) *
    Assn.list (out + 1 + H.encode.length + 1) (List.replicate H.n 0)
  post := fun H args v => ⨆ (a : ℕ) (out : ℕ),
    ⌜args = [a, H.encode.length, out] ∧ v = 0⌝ *
    Assn.list a H.encode * Assn.list out (encodeConcreteRows [unrootedRow H])

private theorem encLists_empty_labels (n : ℕ) :
    encLists (List.replicate n []) = n :: List.replicate n 0 := by
  have hflat : (List.replicate n ([] : List ℕ)).flatMap encList = List.replicate n 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, encList, ih]
  simp [encLists, hflat]

private theorem encode_allowed_target (H : Graph) :
    encodeConcreteRows [unrootedRow H] =
      [1] ++ H.encode ++ [H.n] ++ List.replicate H.n 0 := by
  simp [encodeConcreteRows, unrootedRow, ConcreteRow.encode, encLists_empty_labels]

/-- The unrooted request is prepared in time linear in the encoded target. -/
theorem prepareUnrooted_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hp : p.procs[f]? = some (prepareUnrooted copyP))
    (hc : p.procs[copyP]? = some WordRAM.Std.copy) :
    Meets w p f ((prepareUnrootedSpec w).withCost fun H _ => 17 * H.encode.length + 40) := by
  have hcopy := WordRAM.Std.copy_meets (w := w) hc
  sep_enter H with hw ha hspace
  have hlen : 0 < H.encode.length := by simp [Graph.encode]
  sep_step
  sep_step
  sep_step from (H.encode, List.replicate H.encode.length 0)
  sep_step
  have hn' : n = H.n := hn
  rw [hn']
  sep_apply (Assn.list_cons (out + 1 + H.encode.length) H.n _).symm
  sep_apply (Assn.list_append (out + 1) H.encode (H.n :: List.replicate H.n 0)).symm
  sep_apply (Assn.list_cons out 1 _).symm
  have henc : encodeConcreteRows [unrootedRow H] =
      1 :: (H.encode ++ H.n :: List.replicate H.n 0) := by
    rw [encode_allowed_target]
    simp
  sep_step

end MinorDecomp
