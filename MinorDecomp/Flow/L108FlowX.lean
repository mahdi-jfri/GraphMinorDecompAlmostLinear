module

public import MinorDecomp.Flow.MainProof
public import MinorDecomp.Flow.L108Closest
import MinorDecomp.Wram.FastArithHook

/-!
# `disjointPaths` returns the side closest to the sources

`disjointPathsSpec` says that the side of the separator answer is a reachable side. The program
writes the side of its last residual search, which is the side closest to the sources
(`L108Closest`, `L108Closest.lean`). This file instantiates the parameterized proof
`disjointPaths_meets_with` (`MainProof.lean`) with `Extra := L108Closest`, giving the stronger spec
`l108DisjointPathsSpecX` for the same program with the same cost.

The growth of the fan cut in the program of Lemma 10.8 (`splitEntry`) uses it.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp.Flow

/-- The answer of `disjointPaths` with the closest side: as `IsDisjointPathsAnswer`, and in the
separator case the side is closest to the sources (`L108Closest`). -/
def L108AnswerX (G : Graph) (V A B : Set ℕ) (k : ℕ) (out : List ℕ) : Prop :=
  (∃ ps : List Path, IsDisjointABPaths G V A B ps ∧ ps.length = k ∧
      out = 0 :: ps.length :: ps.flatMap Path.encode) ∨
    (∃ (S A_side : List ℕ), S.Nodup ∧ A_side.Nodup ∧ S.length < k ∧
      IsABSeparator G V A B {v | v ∈ S} ∧
      (∃ ps : List Path, IsDisjointABPaths G V A B ps ∧ ps.length = S.length) ∧
      IsReachableSide G V A B {v | v ∈ S} {v | v ∈ A_side} ∧
      L108Closest G V A B S A_side ∧
      out = 1 :: encList S ++ encList A_side)

/-- `disjointPathsSpec` with the closest side in the answer (`L108AnswerX`). -/
def l108DisjointPathsSpecX (w : ℕ) : Spec FlowInput where
  pre x args :=
    ⨆ (o : ℕ) (b : ℕ) (e : ℕ) (mA : ℕ) (mB : ℕ) (mV : ℕ) (h : ℕ),
      ⌜args = [o, b, e, x.G.n, mA, mB, mV, x.k, h] ∧
        x.G.IsValid ∧
        x.markA.length = x.G.n ∧ x.markB.length = x.G.n ∧ x.markV.length = x.G.n ∧
        h + flowSpace x.G.n < 2 ^ w⌝ *
      Wram.incAssn o b e x.G *
      Assn.list mA x.markA * Assn.list mB x.markB * Assn.list mV x.markV *
      Assn.tank h (flowSpace x.G.n + x.r)
  post x args v :=
    ⨆ (o : ℕ) (b : ℕ) (e : ℕ) (mA : ℕ) (mB : ℕ) (mV : ℕ) (h : ℕ) (out : List ℕ),
      ⌜args = [o, b, e, x.G.n, mA, mB, mV, x.k, h] ∧
        v = h + flowSpace x.G.n ∧
        out.length ≤ 3 * x.G.n + 3 ∧
        L108AnswerX x.G (markSet x.markV) (markSet x.markA) (markSet x.markB) x.k out⌝ *
      Wram.incAssn o b e x.G *
      Assn.list mA x.markA * Assn.list mB x.markB * Assn.list mV x.markV *
      Assn.list h out * Assn.block (h + out.length) (flowSpace x.G.n - out.length) *
      Assn.tank (h + flowSpace x.G.n) x.r

/-- **Module theorem for `flowMod` with the closest side**: in any program placing `arrayMod`,
`stackMod`, and `flowMod`, `idx "disjointPaths"` meets `l108DisjointPathsSpecX w`. -/
theorem l108FlowMod_meetsX {w : ℕ} {p : Program} {idx : String → ℕ}
    (harr : arrayMod.Placed p idx) (hstk : stackMod.Placed p idx)
    (hfl : flowMod.Placed p idx) :
    Meets w p (idx "disjointPaths") ((l108DisjointPathsSpecX w).withCost fun x _ =>
      disjointPathsCost x.G.n x.G.m x.k) :=
  flowMod_meets_with (Extra := L108Closest)
    (fun _ _ _ _ _ v hv => by simp at hv)
    (fun hf hV hinv hval => l108_closest_of_bfs hf hV hinv hval)
    harr hstk hfl

end MinorDecomp.Flow
