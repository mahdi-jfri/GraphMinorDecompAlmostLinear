module

public import MinorDecomp.Lean.TangleUnbrAlgoStarArrays
public import MinorDecomp.Lean.TangleUnbrAlgoStarStored
public import MinorDecomp.Lean.TangleUnbrAlgoStarFinish
import MinorDecomp.Wram.FastArithHook

/-!
# Specification of the composed initial-star builder

The initialization of Lemma 11.4 first builds a labelled star tree, then
computes and installs each singleton boundary, then writes the final header.
The specification retains the arena-loop invariant and the exact final store.
The semantic conditions also depend on the original edge and vertex labels.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Source and destination stores, reusable buffers, and original labels. -/
structure ConnChipStarInitIn where
  loop : ConnChipStarLoopIn
  edgeLabels : List ℕ
  vertexLabels : List ℕ

/-- The arena-loop input after the labelled tree arrays have been written. -/
def ConnChipStarInitIn.prepared (x : ConnChipStarInitIn) : ConnChipStarLoopIn :=
  { x.loop with S := connChipStarArrays x.loop.S x.edgeLabels x.vertexLabels }

/-- The complete physical store returned by the composed initializer. -/
def ConnChipStarInitIn.result (x : ConnChipStarInitIn) (q : ConnChipStarLoopState) : SBDState :=
  connChipStarFinished (connChipStarLoopStored x.prepared q)
    x.loop.m x.vertexLabels.length q.S.adhNext

/-- Pure source, destination, buffer, address, and word conditions shared
by the stored and allocating initial-star entries. -/
def connChipStarInitConditions (w : ℕ) (x : ConnChipStarInitIn)
    (edgeP labelP singleP vP bP mapP hdr : ℕ) : Prop :=
  let y := x.loop
  y.src.Valid ∧ y.src.toHGraph.edges = Finset.range y.m ∧
      y.S.StructValid ∧ y.L.AddrsOk y.S w ∧
      y.S.hg.edgeNext = 0 ∧ y.S.hg.numEdges = 0 ∧ y.S.hg.toHGraph.edges = ∅ ∧
      y.S.hg.totalInc = 0 ∧ y.S.adhNext = 1 ∧
      x.edgeLabels.length = y.m ∧ 1 ≤ y.m ∧ y.m+1 ≤ y.S.capN ∧ y.m+2 ≤ y.S.capTE ∧
      y.m ≤ y.S.hg.capE ∧ x.vertexLabels.length ≤ y.S.hg.capV ∧ 2*y.m+5 < 2^w ∧
      y.src.capV ≤ y.S.hg.capV ∧
      y.S.hg.incNext + connChipStarAdhSum y.src.toHGraph y.m ≤ y.S.hg.capI ∧
      1 + connChipStarAdhSum y.src.toHGraph y.m ≤ y.S.capA ∧
      y.S.hg.capI + y.S.hg.capE + 3 < 2^w ∧
      (∀ e < y.m, (y.src.toHGraph.inc e).card ≤ y.vertices.length ∧
        (y.src.toHGraph.inc e).card ≤ y.boundary.length ∧
        (y.src.toHGraph.inc e).card ≤ y.mapped.length) ∧
      y.srcL.descP + 13 < 2^w ∧ y.srcL.vDegP + y.src.capV < 2^w ∧
      y.srcL.vMarkP + y.src.capV < 2^w ∧ y.srcL.eIncHeadP + y.src.capE < 2^w ∧
      y.srcL.incVP + y.src.capI < 2^w ∧ y.srcL.eiNextP + y.src.capI < 2^w ∧
      edgeP + x.edgeLabels.length < 2^w ∧ labelP + x.vertexLabels.length < 2^w ∧
      singleP + 1 < 2^w ∧ vP + y.vertices.length < 2^w ∧
      bP + y.boundary.length < 2^w ∧ mapP + y.mapped.length < 2^w ∧ hdr + 2 < 2^w

/-- All source, destination, buffer, address, and word bounds for composing
the three verified initialization stages of Lemma 11.4. -/
def connChipStarInitSpec (w : ℕ) : Spec ConnChipStarInitIn where
  pre x args := ⨆ (edgeP : ℕ) (labelP : ℕ) (singleP : ℕ) (vP : ℕ) (bP : ℕ)
      (mapP : ℕ) (hdr : ℕ) (scratch : ℕ) (a0 : ℕ) (a1 : ℕ),
    let y := x.loop
    ⌜args = [y.srcL.descP,y.L.descP,edgeP,y.m,labelP,x.vertexLabels.length,singleP,vP,bP,mapP,hdr] ∧
      connChipStarInitConditions w x edgeP labelP singleP vP bP mapP hdr⌝ *
    hgAssn y.srcL y.src * sbdAssn y.L y.S *
    Assn.list edgeP x.edgeLabels * Assn.list labelP x.vertexLabels *
    Assn.list singleP [scratch] * Assn.list vP y.vertices * Assn.list bP y.boundary *
    Assn.list mapP y.mapped * (hdr ↦ a0) * (hdr+1 ↦ a1)
  post x args result := ⨆ (edgeP : ℕ) (labelP : ℕ) (singleP : ℕ) (vP : ℕ) (bP : ℕ)
      (mapP : ℕ) (hdr : ℕ) (q : ConnChipStarLoopState),
    let y := x.loop
    ⌜args = [y.srcL.descP,y.L.descP,edgeP,y.m,labelP,x.vertexLabels.length,singleP,vP,bP,mapP,hdr] ∧
      result = 0 ∧ ConnChipStarLoopInv x.prepared q ∧ q.i = y.m ∧
      (x.result q).StructValid⌝ *
    hgAssn y.srcL y.src * sbdAssn y.L (x.result q) *
    Assn.list edgeP x.edgeLabels * Assn.list labelP x.vertexLabels *
    Assn.list singleP [q.singleton] * Assn.list vP q.vertices * Assn.list bP q.boundary *
    Assn.list mapP q.mapped * (hdr ↦ q.vLen) * (hdr+1 ↦ q.bLen)

end MinorDecomp
