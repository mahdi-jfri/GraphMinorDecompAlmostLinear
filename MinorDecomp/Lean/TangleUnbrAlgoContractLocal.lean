module

public import MinorDecomp.Lean.TangleUnbrAlgoContractKeep
public import MinorDecomp.Lean.TangleUnbrAlgoParentLabels
import MinorDecomp.Lean.TangleUnbrAlgoCopyBudget
import MinorDecomp.Wram.FastArithHook

/-!
# The local contraction stage of Lemma 11.4

After discovering a chip, the chipping loop contracts its edge set in the
local graph of the remaining torso. This entry reuses in-place contraction
with its retained capacities and counters. Claim 1 supplies the output's
unbreakability and rank bounds from the chip boundary and input bounds.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Local stored graph, selected chip, buffers, and structural parameters. -/
structure ConnChipContractLocalIn where
  L : HGLayout
  S : HGState
  C : List ℕ
  vOut : List ℕ
  bdOut : List ℕ
  s : ℕ
  k : ℕ
  r : ℕ

wram_def connChipContractLocal (contractP : ℕ) (descP, cPtr, cLen, vOut, bdOut, outHdr) {
  result := contractP(descP, cPtr, cLen, vOut, bdOut, outHdr)
  return result
}

/-- The local update keeps the exact contraction graph and reservation
counters and maintains Claim 1's two structural bounds. -/
def connChipContractLocalSpec (w : ℕ) : Spec ConnChipContractLocalIn where
  pre x args :=
    ⌜x.S.toHGraph.IsUnbreakable x.s x.k ∧ x.S.toHGraph.rank ≤ x.r ∧
      x.S.toHGraph.lam x.C.toFinset ≤ x.r⌝ *
    (connChipContractKeepSpec w).pre (x.L,x.S,x.C,x.vOut,x.bdOut) args
  post := fun x args eNew =>
    let L := x.L
    let S := x.S
    let C := x.C
    let vOut := x.vOut
    let bdOut := x.bdOut
    ⨆ (cPtr : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (outHdr : ℕ)
      (S' : HGState) (vOut' : List ℕ) (bdOut' : List ℕ) (vLen : ℕ) (bdLen : ℕ),
      ⌜args = [L.descP, cPtr, C.length, vOutP, bdOutP, outHdr] ∧
        S'.Valid ∧ eNew = S.edgeNext ∧ eNew ∉ S.toHGraph.edges ∧
        S'.toHGraph.edges = insert eNew (S.toHGraph.edges \ C.toFinset) ∧
        S'.toHGraph.inc eNew = S.toHGraph.bd C.toFinset ∧
        (∀ e ∈ S.toHGraph.edges \ C.toFinset, S'.toHGraph.inc e = S.toHGraph.inc e) ∧
        vOut'.length = vOut.length ∧ bdOut'.length = bdOut.length ∧
        S'.capV = S.capV ∧ S'.capE = S.capE ∧ S'.capI = S.capI ∧
        S'.edgeNext = S.edgeNext+1 ∧
        S'.incNext = S.incNext+S.toHGraph.lam C.toFinset ∧
        S'.toHGraph.IsUnbreakable x.s x.k ∧ S'.toHGraph.rank ≤ x.r ∧ S'.numEdges+C.length = S.numEdges+1⌝ *
      hgAssn L S' * Assn.list cPtr C * Assn.list vOutP vOut' * Assn.list bdOutP bdOut' *
      (outHdr ↦ vLen) * (outHdr + 1 ↦ bdLen)

/-- The local contraction stage of Lemma 11.4 reuses the verified in-place
contraction and proves the maintained structural bounds, at unchanged linear
incidence-work cost up to the wrapper's constant overhead. -/
theorem connChipContractLocal_meets {w : ℕ} {prog : Program} {f contractP : ℕ}
    (hp : prog.procs[f]? = some (connChipContractLocal contractP))
    (hc : Meets w prog contractP ((connChipContractKeepSpec w).withCost fun x _ =>
      700*edgeSetWork x.2.1.toHGraph x.2.2.1+450)) :
    Meets w prog f ((connChipContractLocalSpec w).withCost fun x _ =>
      700*edgeSetWork x.S.toHGraph x.C+500) := by
  sep_enter x with hun hr hbd
  sep_step from (x.L,x.S,x.C,x.vOut,x.bdOut)
  have hC : x.C.toFinset ⊆ x.S.toHGraph.edges := by
    intro e he
    exact ‹∀ e ∈ x.C, e ∈ x.S.toHGraph.edges› e (List.mem_toFinset.mp he)
  have hProperties := connChipContract_properties (G := x.S.toHGraph) (K := S'.toHGraph)
    (C := x.C.toFinset) (eNew := x.S.edgeNext) (by assumption) (by assumption)
    (by assumption) (by assumption) hC hun hr hbd
  rcases hProperties with ⟨hUnbreakable,hRank⟩
  have hNum := connChipContract_numEdges (S := x.S) (T := S') (C := x.C)
    (eNew := x.S.edgeNext) (by assumption) (by assumption) (by assumption) hC
    (by assumption) (by assumption)
  sep_run

end MinorDecomp
