module

public import MinorDecomp.Drivers.DecomposeAccounting
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Writing the answer for a planar target

On a planar-target miss the width test gives bounded bags. Every torso
then has bounded order, so the answer uses the no-drawing tag at every
node. The procedure writes the tree followed by those tags.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- The bounded-torso answer in the planar branch of Theorem 2.1. -/
def boundedBagAnswer (D : TreeDecomp) : Decomposition :=
  ⟨D, List.replicate D.k none⟩

/-- Bounded-order bags give a decomposition answer after the unrooted miss. -/
theorem boundedBagAnswer_correct {H G : Graph} {D : TreeDecomp} {β : ℕ}
    (hD : D.IsTreeDecomposition G) (hb : ∀ t : Fin D.k, (D.bag t).card ≤ β)
    (hmiss : ¬ H.HasMinor G) :
    IsDecompositionAnswer H G β (1 :: (boundedBagAnswer D).encode) := by
  refine Or.inr ⟨hmiss, boundedBagAnswer D, ⟨hD, ?_, by simp [boundedBagAnswer], ?_⟩, rfl⟩
  · intro t s _
    exact (Finset.card_le_card Finset.inter_subset_left).trans (hb t)
  · intro t
    have ht : t.val < (boundedBagAnswer D).embeddings.length := by
      simpa [boundedBagAnswer] using t.isLt
    change (match (boundedBagAnswer D).embeddings.getD t.val none with
      | none => (D.bag t).card ≤ β
      | some E => _)
    rw [List.getD_eq_getElem _ _ ht]
    simpa [boundedBagAnswer] using hb t

theorem boundedBagAnswer_words (D : TreeDecomp) :
    1 :: (boundedBagAnswer D).encode = [1] ++ D.encode ++ [D.k] ++ List.replicate D.k 0 := by
  have hflat (k : ℕ) :
      ((List.replicate k (none : Option AlmostEmbedding)).flatMap fun
        | none => [0]
        | some E => 1 :: E.encode) = List.replicate k 0 := by
    induction k with
    | zero => rfl
    | succ k hk => simp [List.replicate_succ, hk]
  simp [boundedBagAnswer, Decomposition.encode]
  exact hflat D.k

/-- The planar branch of Theorem 2.1 adds one tag per bag and two
header words. The width test already bounds the length of the tree
encoding by its linear workspace budget. -/
theorem boundedBagAnswer_length_le (D : TreeDecomp) (N C : ℕ)
    (hD : D.encode.length ≤ C * (N + 1)) :
    (1 :: (boundedBagAnswer D).encode).length ≤ (2 * C + 2) * (N + 1) := by
  have hk : D.k ≤ D.encode.length := by
    simp only [TreeDecomp.k, TreeDecomp.encode, encLists, List.length_cons,
      List.length_append, List.length_flatMap]
    have h (bags : List (List ℕ)) : bags.length ≤ (bags.map (fun b => (encList b).length)).sum := by
      induction bags with
      | nil => simp
      | cons b bs ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons,
          encList] at *
        wr_omega
    have := h D.bags
    exact by wr_omega
  rw [boundedBagAnswer_words]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  calc
    _ ≤ 2 * (C * (N + 1)) + 2 * (N + 1) := by wr_omega
    _ = _ := by rw [Nat.add_mul, Nat.mul_assoc]

/-- Write the planar-branch answer into a fresh output buffer. Its tail
already holds the zero drawing tags. -/
wram_def writePlanarAnswer (copyP : ℕ) (a, len, out) {
  k := mem[a]
  mem[out] := 1
  tmp := copyP(a, out + 1, len)
  mem[out + 1 + len] := k
  return len + k + 2
}

def writePlanarAnswerSpec (w : ℕ) : Spec TreeDecomp where
  pre := fun D args => ⨆ (a : ℕ) (out : ℕ),
    ⌜args = [a, D.encode.length, out] ∧ 2 < 2 ^ w ∧ a + D.encode.length < 2 ^ w ∧
      out + D.encode.length + D.k + 2 < 2 ^ w⌝ *
    Assn.list a D.encode * (out ↦ 0) *
    Assn.list (out + 1) (List.replicate D.encode.length 0) *
    (out + 1 + D.encode.length ↦ 0) *
    Assn.list (out + 1 + D.encode.length + 1) (List.replicate D.k 0)
  post := fun D args v => ⨆ (a : ℕ) (out : ℕ),
    let words := 1 :: (boundedBagAnswer D).encode
    ⌜args = [a, D.encode.length, out] ∧ v = words.length⌝ *
    Assn.list a D.encode * Assn.list out words

/-- The planar answer writer takes linear time in the tree encoding. -/
theorem writePlanarAnswer_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hp : p.procs[f]? = some (writePlanarAnswer copyP))
    (hc : p.procs[copyP]? = some WordRAM.Std.copy) :
    Meets w p f ((writePlanarAnswerSpec w).withCost fun D _ => 17 * D.encode.length + 60) := by
  have hcopy := WordRAM.Std.copy_meets (w := w) hc
  sep_enter D with hw ha hspace
  have hlen : 0 < D.encode.length := by simp [TreeDecomp.encode, encLists]
  have hw' : 1 < 2 ^ w := by wr_omega
  sep_step
  sep_step
  sep_step from (D.encode, List.replicate D.encode.length 0)
  sep_step
  have hk' : k = D.k := hk
  rw [hk']
  sep_apply (Assn.list_cons (out + 1 + D.encode.length) D.k _).symm
  sep_apply (Assn.list_append (out + 1) D.encode (D.k :: List.replicate D.k 0)).symm
  sep_apply (Assn.list_cons out 1 _).symm
  have henc : 1 :: (boundedBagAnswer D).encode =
      1 :: (D.encode ++ D.k :: List.replicate D.k 0) := by
    rw [boundedBagAnswer_words]
    simp
  have hret : (1 :: (boundedBagAnswer D).encode).length = D.encode.length + D.k + 2 := by
    rw [henc]
    simp only [List.length_cons, List.length_append, List.length_replicate]
    wr_omega
  sep_run

end MinorDecomp
