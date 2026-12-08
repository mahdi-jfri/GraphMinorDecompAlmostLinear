module

public import MinorDecomp.Lean.TangleUnbrAlgoCopyCaps
public import MinorDecomp.Lean.TangleUnbrAlgoHGEnd
import MinorDecomp.Lean.TangleUnbrAlgoParentLabels
import MinorDecomp.Lean.TangleUnbrAlgoCopyTorso
import MinorDecomp.Wram.FastArithHook

/-!
# Copying the new child torso of a chipping split

Lemma 11.4 keeps a local search store for each current torso. Copying a chip
and adding its boundary creates the new child's store. The verified
complement-copy loop supplies the actual inverse labels and headroom. Claim
1 gives unbreakability and rank, and the descriptor query returns the next
allocation address. All capacities remain run-time data.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Source local store, selected chip, buffers, child incidence capacity,
and the structural parameters maintained by Lemma 11.4. -/
structure ConnChipChildIn where
  L : HGLayout
  S : HGState
  C : List ℕ
  vOut : List ℕ
  bdOut : List ℕ
  dstCapI : ℕ
  s : ℕ
  k : ℕ
  r : ℕ

wram_def connChipChild (copyP endP : ℕ) (descP, cPtr, cLen, vOut, bdOut, outHdr, dstH, dstCapI) {
  edge := copyP(descP, cPtr, cLen, vOut, bdOut, outHdr, dstH, dstCapI)
  next := endP(dstH)
  return next
}

/-- Child copying retains the complement-copy labels and capacities and
returns its allocation end with the child's maintained structural bounds. -/
def connChipChildSpec (w : ℕ) : Spec ConnChipChildIn where
  pre x args :=
    ⌜x.S.toHGraph.IsUnbreakable x.s x.k ∧ x.S.toHGraph.rank ≤ x.r ∧
      x.S.toHGraph.lam x.C.toFinset ≤ x.r⌝ *
    (connChipContractComplSpec w).pre (x.L,x.S,x.C,x.vOut,x.bdOut,x.dstCapI) args
  post := fun x args result =>
    let L := x.L
    let S := x.S
    let C := x.C
    let vOut := x.vOut
    let bdOut := x.bdOut
    let dstCapI := x.dstCapI
    ⨆ (cPtr : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (outHdr : ℕ)
      (dstH : ℕ) (remTank : ℕ)
      (S' : HGState) (vOut' : List ℕ) (bdOut' : List ℕ) (vLen : ℕ) (bdLen : ℕ),
      let capV' := (S.toHGraph.edgeVerts C.toFinset).card
      let L' := mkHGLayout dstH capV' (2 * (C.length + 1)) dstCapI
      ⌜args = [L.descP, cPtr, C.length, vOutP, bdOutP, outHdr, dstH, dstCapI] ∧
        result = dstH+hgSpace capV' (2*(C.length+1)) dstCapI ∧ S'.Valid ∧ S'.capV = capV' ∧
        S'.capE = 2 * (C.length + 1) ∧ S'.capI = dstCapI ∧ S'.edgeNext = C.length + 1 ∧ vLen = capV' ∧ bdLen = S.toHGraph.lam C.toFinset ∧
        vOut'.length = vOut.length ∧ bdOut'.length = bdOut.length ∧
        (vOut'.take vLen).Nodup ∧ (vOut'.take vLen).toFinset = S.toHGraph.edgeVerts C.toFinset ∧
        S'.toHGraph.edges = Finset.range (C.length + 1) ∧
        (∀ i (hi : i < C.length),
          (S'.toHGraph.inc i).image (fun j => vOut'.getD j 0) = S.toHGraph.inc (C[i]'hi)) ∧
        (S'.toHGraph.inc C.length).image (fun j => vOut'.getD j 0) = S.toHGraph.bd C.toFinset ∧
        (∀ e' ∈ S'.toHGraph.edges, ∀ j ∈ S'.toHGraph.inc e', j < vLen) ∧
        vLen ≤ vOut'.length ∧ S'.toHGraph.IsUnbreakable x.s x.k ∧ S'.toHGraph.rank ≤ x.r ∧
        S'.incNext = 1 + (C.map fun e => (S.toHGraph.inc e).card).sum + S.toHGraph.lam C.toFinset⌝ *
      hgAssn L S * Assn.list cPtr C * Assn.list vOutP vOut' * Assn.list bdOutP bdOut' *
      (outHdr ↦ vLen) * (outHdr + 1 ↦ bdLen) *
      hgAssn L' S' * Assn.tank (dstH + hgSpace capV' (2 * (C.length + 1)) dstCapI) remTank


/-- The child-copy stage of Lemma 11.4 uses the actual complement-copy
program and allocation-end query, at linear selected-incidence cost. -/
theorem connChipChild_meets {w : ℕ} {prog : Program} {f copyP endP : ℕ}
    (hp : prog.procs[f]? = some (connChipChild copyP endP))
    (hcopy : Meets w prog copyP ((connChipContractComplSpec w).withCost fun x _ =>
      1100*edgeSetWork x.2.1.toHGraph x.2.2.1+900))
    (hend : Meets w prog endP ((connChipHGEndStoreSpec w).withCost fun _ _ => 40)) :
    Meets w prog f ((connChipChildSpec w).withCost fun x _ =>
      1100*edgeSetWork x.S.toHGraph x.C+1000) := by
  sep_enter x with hun hr hBoundary
  sep_step from (x.L,x.S,x.C,x.vOut,x.bdOut,x.dstCapI)
  have hLen : vLen ≤ vOut'.length := connChipCopy_vertex_length
    (by assumption) (by assumption) (by assumption)
  have hC : x.C.toFinset ⊆ x.S.toHGraph.edges := by
    intro e he
    exact ‹∀ e ∈ x.C, e ∈ x.S.toHGraph.edges› e (List.mem_toFinset.mp he)
  have hProperties := connChipChild_properties (G := x.S.toHGraph) (K := S'.toHGraph)
    (C := x.C) (vs := vOut') (n := vLen) (by assumption) hC (by assumption)
    (by assumption) hLen (by assumption) (by assumption) (by assumption) hun hr hBoundary
  rcases hProperties with ⟨hUnbreakable,hRank⟩
  have hCapV : S'.capV = (x.S.toHGraph.edgeVerts x.C.toFinset).card := by assumption
  have hCapE : S'.capE = 2*(x.C.length+1) := by assumption
  have hCapI : S'.capI = x.dstCapI := by assumption
  have hLayout : mkHGLayout dstH (x.S.toHGraph.edgeVerts x.C.toFinset).card
      (2*(x.C.length+1)) x.dstCapI = mkHGLayout dstH S'.capV S'.capE S'.capI := by
    rw [hCapV,hCapE,hCapI]
  have hSpace : dstH+hgSpace S'.capV S'.capE S'.capI < 2^w := by
    rwa [hCapV,hCapE,hCapI]
  sep_apply (congrArg (fun L => hgAssn L S') hLayout)
  sep_step from (dstH,S')
  sep_apply (congrArg (fun L => hgAssn L S') hLayout.symm)
  sep_run

end MinorDecomp
