module

public import MinorDecomp.Lean.SBDContractValid
import MinorDecomp.Wram.FastArithHook

/-!
# Chains of contractions into one node (Lemma 9.9, Case 2)

In Case 2 of Lemma 9.9, the node `y` absorbs some of its children one after the other, each by
the directed form of Lemma 8.1 (`sbdContractInto`). `ContractChain G S y hs S'` says that `S'`
comes from `S` by contracting into `y`, in the order of the list `hs` of half-edges of `y`, the
other end of each half-edge. Each step is an `IsContractedState`, and the store stays valid.
-/

public section

namespace MinorDecomp

namespace SBDState

/-- `S'` comes from `S` by contracting into `y` the other ends of the half-edges `hs` of `y`,
one after the other. -/
inductive ContractChain (G : HGraph ℕ ℕ) : SBDState → ℕ → List ℕ → SBDState → Prop
  | nil (S : SBDState) (y : ℕ) : ContractChain G S y [] S
  | cons {S S₁ S' : SBDState} {y h : ℕ} {hs : List ℕ}
      (hC : IsContractedState S S₁ (S.hEdge.getD h 0) (S.hNode.getD (S.hOpp.getD h 0) 0) y)
      (hVA : S₁.ValidAdh G) (rest : ContractChain G S₁ y hs S') :
      ContractChain G S y (h :: hs) S'

/-- A chain followed by one more contraction is a chain. -/
lemma ContractChain.snoc {G : HGraph ℕ ℕ} {S S₁ S' : SBDState} {y h : ℕ} {hs : List ℕ}
    (hc : ContractChain G S y hs S₁)
    (hC : IsContractedState S₁ S' (S₁.hEdge.getD h 0) (S₁.hNode.getD (S₁.hOpp.getD h 0) 0) y)
    (hVA : S'.ValidAdh G) : ContractChain G S y (hs ++ [h]) S' := by
  induction hc with
  | nil S y => exact ContractChain.cons hC hVA (ContractChain.nil S' y)
  | cons hC' hVA' rest ih => exact ContractChain.cons hC' hVA' (ih hC)

end SBDState

end MinorDecomp
