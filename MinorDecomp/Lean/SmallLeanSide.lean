module

public import MinorDecomp.Lean.UnbrLeanLoopAux
import MinorDecomp.Wram.FastArithHook

/-!
# The reachable side of a flow answer (Lemma 15.22)

When a flow test of Korhonen's Lemma 15.22 (`lem:smallleanfindminiwitness`)
finds a separator `S` of `(X₁, X₂)` that is too small, the paper takes "a non-`k`-lean-witness
`(A, B, t₁, t₂)` with `X₁ ⊆ A`, `X₂ ⊆ B`, and `|A ∩ B| = flow(X₁, X₂)`". The answer of
`disjointPaths` is then the list `1 :: encList S ++ encList A_side`, where `A_side` is the side
that the last search reached, and `(A_side, (V(G) \ A_side) ∪ S)` is such a separation.

`slSide` reads this answer and marks `A_side` and `S`, with two calls of `lpMarkS`
(`UnbrLeanLoopAux.lean`), so that the answer can be cleared and its space used again.
-/

@[expose] public section

open Finset WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The answer `1 :: encList S ++ encList A` as three parts: the flag, the list `S` after its
length, and the list `A` after its length. -/
lemma slSide_split (h : ℕ) (S A : List ℕ) :
    Assn.list h (1 :: encList S ++ encList A) =
      (h ↦ 1) * Assn.list (h + 1) ((S.length :: S) ++ []) *
        Assn.list (h + 2 + S.length) ((A.length :: A) ++ []) := by
  rw [List.cons_append, Assn.list_cons, List.append_nil, List.append_nil, encList, encList,
    Assn.list_append, mul_assoc]
  congr 3
  simp only [List.length_cons]
  wr_omega

/-- `slSide` marks `S` at `mS` and `A` at `mR` from the answer `1 :: encList S ++ encList A` at
`h`. -/
wram_def slSide (mk : ℕ) (h, mR, mS) {
  x := mk(mS, h + 1)
  s := mem[h + 1]
  x := mk(mR, h + 2 + s)
  return 0
}

/-- The spec of `slSide` on `(n, S, A)`. -/
def slSideSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ) where
  pre := fun (n, S, A) args => ⨆ (h : ℕ) (mR : ℕ) (mS : ℕ),
    ⌜args = [h, mR, mS] ∧ (∀ u ∈ S, u < n) ∧ (∀ u ∈ A, u < n) ∧ S.length < 2 ^ w ∧
      A.length < 2 ^ w ∧ h + 2 + S.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list h (1 :: encList S ++ encList A) * Assn.list mR (wsMarks n ∅) *
      Assn.list mS (wsMarks n ∅)
  post := fun (n, S, A) args _ => ⨆ (h : ℕ) (mR : ℕ) (mS : ℕ),
    ⌜args = [h, mR, mS]⌝ *
    Assn.list h (1 :: encList S ++ encList A) * Assn.list mR (wsMarks n A.toFinset) *
      Assn.list mS (wsMarks n S.toFinset)

theorem slSide_meets {w : ℕ} {p : Program} {f mk : ℕ} (hp : p.procs[f]? = some (slSide mk))
    (hmk : Meets w p mk ((lpMarkSSpec w).withCost fun x _ => 20 * x.2.1.length + 20)) :
    Meets w p f ((slSideSpec w).withCost fun x _ =>
      20 * x.2.1.length + 20 * x.2.2.length + 80) := by
  sep_enter ⟨n, S, A⟩ with hS hA hSw hAw hh hw
  sep_apply (slSide_split h S A)
  sep_step from (n, S, ([] : List ℕ))
  sep_step
  have hs' : s = S.length := by rw [hs]; rfl
  subst hs'
  sep_step from (n, A, ([] : List ℕ))
  sep_apply (slSide_split h S A).symm
  sep_run

end MinorDecomp
