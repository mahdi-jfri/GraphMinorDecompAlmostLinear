module

public import MinorDecomp.Lean.HGraphOpsComplHelpers
import MinorDecomp.Wram.FastArithHook

/-!
# The contraction of the complement of an edge set (Korhonen, Lemma 3.11)

**Korhonen, Lemma 3.11 (`lem:hypergraph_impl3`)**: `hgContractCompl` — given `C ⊆ E(G)`, builds
a fresh `HGStore` representing `G ◁ C̄` on compact vertices `0 .. |V(C)| - 1` (with inverse map
`vOut[0..|V(C)|-1]` to `V_G(C)`) and edges `0 .. |C|` (`i < |C|` mapping to `C[i]`, and `|C|`
being `e_{C̄}`), restoring `G` unchanged, in time `O(edgeSetWork G C)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- **Korhonen, Lemma 3.11 (`lem:hypergraph_impl3`)**:
Given a duplicate-free list `C` of active hyperedges of `G`, builds a fresh `HGStore` at
`dstH` representing `G ◁ C̄` on compact vertices `0 .. |V(C)| - 1` (with inverse
vertex map `vOut[0..|V(C)|-1]` and inverse edge map `C[0..|C|-1]` for `i < |C|`, while edge
`|C|` represents `e_{C̄}`), preserving `G` completely unchanged, in `O(edgeSetWork G C)` time. -/
wram_def hgContractCompl (computeBdP markCompP initP addEdgeP copyMappedP addMappedP clearMarksP : ℕ)
    (descP, cPtr, cLen, vOut, bdOut, outHdr, dstH, dstCapI) {
  bdLen := computeBdP(descP, cPtr, cLen, vOut, bdOut, outHdr)
  vLen := mem[outHdr]
  x := markCompP(descP, vOut, vLen)
  x := initP(vLen, cLen + 1, dstCapI, dstH)
  i := 0
  while i < cLen {
    e := mem[cPtr + i]
    eNew := addEdgeP(dstH)
    x := copyMappedP(descP, e, dstH, eNew)
    i := i + 1
  }
  eCompl := addEdgeP(dstH)
  x := addMappedP(descP, dstH, eCompl, bdOut, bdLen)
  x := clearMarksP(descP, vOut, vLen)
  return eCompl
}

end MinorDecomp
