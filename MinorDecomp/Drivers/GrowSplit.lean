module

public import MinorDecomp.Drivers.GrowWeights
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Calling Split with the Grow weights

The call uses a local graph, its boundary, and a private-vertex mark for
each local vertex. The procedure writes the prescribed weights and passes
them to Split before the caller forms the child components.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- Write the Grow weights and call Split. The returned split header is
at the word immediately after the weight array. -/
wram_def growSplit (weightsP splitP : ℕ) (target, targetLen, graph, graphLen, boundary,
    b, privateMarks, numPrivate, R, h) {
  n := mem[graph]
  tmp := weightsP(privateMarks, h, n, R, numPrivate)
  splitHeap := h + n
  v := splitP(target, targetLen, graph, graphLen, boundary, b, h, splitHeap)
  return v
}

def growSplitSpec (w : ℕ) (R β L : List ℕ → ℕ) (T : List ℕ → ℕ → ℕ) :
    Spec (Graph × Graph × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (H, J, X, marks, m, r) args =>
    ⨆ (a : ℕ) (j : ℕ) (x : ℕ) (ms : ℕ) (h : ℕ),
      let limit := R H.encode
      let weights := growWeightWords marks limit m
      let budget := T H.encode J.size
      ⌜args = [a, H.encode.length, j, J.encode.length, x, X.length, ms, m, limit, h] ∧
        H.IsSimple ∧ ¬ H.EmbedsIn 2 True ∧ J.IsSimple ∧ ¬ H.HasMinor J ∧
        X.Nodup ∧ X.toFinset ⊆ Finset.range J.n ∧ X.length ≤ 6 * limit ∧
        marks.length = J.n ∧ weights.sum < 2 ^ w ∧ 4 < 2 ^ w ∧
        4 * limit < 2 ^ w ∧ m < 2 ^ w ∧
        a + H.encode.length < 2 ^ w ∧ j + J.encode.length < 2 ^ w ∧
        x + X.length < 2 ^ w ∧ ms + J.n < 2 ^ w ∧
        h + J.n + budget + r < 2 ^ w⌝ *
      Assn.list a H.encode * Assn.list j J.encode * Assn.list x X * Assn.list ms marks *
      Assn.free h (J.n + (budget + r)) * $ ((budget + 55 * J.n + 100 : ℕ) : ℤ)
  post := fun (H, J, X, marks, m, r) args v =>
    ⨆ (a : ℕ) (j : ℕ) (x : ℕ) (ms : ℕ) (h : ℕ),
      let limit := R H.encode
      ⌜args = [a, H.encode.length, j, J.encode.length, x, X.length, ms, m, limit, h]⌝ *
      Assn.list ms marks *
      (splitSpec w R β L T).post (H, J, X, growWeightWords marks limit m, r)
        [a, H.encode.length, j, J.encode.length, x, X.length, h, h + J.n] v

/-- The preparation and split call of Grow have the split guarantee with
only linear overhead for writing the weights. -/
theorem growSplit_meets {w : ℕ} {p : Program} {f weightsP splitP : ℕ}
    {R β L : List ℕ → ℕ} {T : List ℕ → ℕ → ℕ}
    (hp : p.procs[f]? = some (growSplit weightsP splitP))
    (hwrites : p.procs[weightsP]? = some writeGrowWeights)
    (hsplit : Meets w p splitP (splitSpec w R β L T)) :
    Meets w p f (growSplitSpec w R β L T) := by
  have hwrite := writeGrowWeights_meets (w := w) hwrites
  sep_enter ⟨H, J, X, marks, m, r⟩ with hH hplan hJ hminor hnd hX hXlen hmarks hsum hw hR hm
      ha hj hx hms hspace
  let W := growWeightWords marks (R H.encode) m
  let B := T H.encode J.size
  have hlen : W.length = J.n := by simp [W, growWeightWords, hmarks]
  have hJlen : 0 < J.encode.length := by simp [Graph.encode]
  have hJfirst : J.encode[0]'hJlen = J.n := rfl
  have hmfit : ms + marks.length < 2 ^ w := by wr_omega
  have hOut : h + marks.length < 2 ^ w := by wr_omega
  sep_apply Assn.free_add h J.n (B + r)
  sep_step
  have hn' : n = marks.length := by exact hn.trans (hJfirst.trans hmarks.symm)
  rw [hn', ← hmarks]
  sep_step from (marks, R H.encode, m)
  rw [hmarks]
  sep_step
  sep_step from (H, J, X, W, r)
  rw [hsplitHeap] at h_1 h_3 ⊢
  have hvFit : v < 2 ^ w := by wr_omega
  sep_run

end MinorDecomp
