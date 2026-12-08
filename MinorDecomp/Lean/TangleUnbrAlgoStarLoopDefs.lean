module

public import MinorDecomp.Lean.TangleUnbrAlgoStarInvariant
public import MinorDecomp.Lean.TangleUnbrAlgoStarBoundary
import MinorDecomp.Lean.SBDContractHelpers
import MinorDecomp.Wram.FastArithHook

/-!
# Resources for the initial star's arena loop

The loop in the initialization of Lemma 11.4 computes and installs the
singleton boundaries in edge-number order. Its remaining credits count the
source incidences still to be visited, so a large rank does not turn a linear
initialization into a product of the rank and the number of edges.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Source incidence work of the first `i` star edges. -/
def connChipStarPrefixWork (G : HGraph ℕ ℕ) (i : ℕ) : ℕ :=
  ∑ e ∈ Finset.range i, ((G.inc e).card + 1)

/-- Prefix work increases by the next source edge's incidences and one edge. -/
theorem connChipStarPrefixWork_succ (G : HGraph ℕ ℕ) (i : ℕ) :
    connChipStarPrefixWork G (i+1) = connChipStarPrefixWork G i + (G.inc i).card + 1 := by
  rw [connChipStarPrefixWork,Finset.sum_range_succ]
  rfl

/-- Source work is monotone as the processed prefix grows. -/
theorem connChipStarPrefixWork_mono (G : HGraph ℕ ℕ) {i m : ℕ} (hi : i ≤ m) :
    connChipStarPrefixWork G i ≤ connChipStarPrefixWork G m :=
  Finset.sum_le_sum_of_subset (Finset.range_mono hi)

/-- For consecutive source edge numbers, the complete work is exactly the
paper's hypergraph size. -/
theorem connChipStarPrefixWork_eq_size (G : HGraph ℕ ℕ) {m : ℕ}
    (hE : G.edges = Finset.range m) : connChipStarPrefixWork G m = G.size := by
  unfold connChipStarPrefixWork HGraph.size
  rw [← hE,Finset.sum_add_distrib]
  simp only [Finset.sum_const,smul_eq_mul,mul_one]
  wr_omega

/-- The processed singleton boundaries fit within the reserved total. -/
theorem connChipStarAdhSum_mono (G : HGraph ℕ ℕ) {i m : ℕ} (hi : i ≤ m) :
    connChipStarAdhSum G i ≤ connChipStarAdhSum G m :=
  Finset.sum_le_sum_of_subset (Finset.range_mono hi)

/-- Input store and reusable buffers for the initial arena loop. -/
structure ConnChipStarLoopIn where
  srcL : HGLayout
  src : HGState
  L : SBDLayout
  S : SBDState
  m : ℕ
  vertices : List ℕ
  boundary : List ℕ
  mapped : List ℕ

/-- Ghost state of the initial arena loop, including the three reusable
buffers and the singleton and header scratch words. -/
structure ConnChipStarLoopState where
  S : SBDState
  i : ℕ
  len : ℕ
  vertices : List ℕ
  boundary : List ℕ
  mapped : List ℕ
  singleton : ℕ
  vLen : ℕ
  bLen : ℕ

/-- Updating only the arena, adhesion arrays, and the loop's adhesion cursor.
All tree arrays and other header fields stay those of the input store. -/
def connChipStarArenaUpdated (S : SBDState) (hg : HGState)
    (aH aL aV aN : List ℕ) (adh : ℕ) : SBDState :=
  { S with hg := hg, teAdhHead := aH, teAdhLen := aL, aVert := aV, aNext := aN, adhNext := adh }

/-- Proof invariant used to retain the initial capacities while the arena
and adhesion arrays grow. -/
def ConnChipStarLoopInv (x : ConnChipStarLoopIn) (q : ConnChipStarLoopState) : Prop :=
  q.i ≤ x.m ∧ ConnChipStarArenaInv x.src.toHGraph q.S q.i x.S.hg.incNext ∧
  q.S.capN = x.S.capN ∧ q.S.capTE = x.S.capTE ∧ q.S.capA = x.S.capA ∧
  q.S.capVG = x.S.capVG ∧ q.S.hg.capV = x.S.hg.capV ∧
  q.S.hg.capE = x.S.hg.capE ∧ q.S.hg.capI = x.S.hg.capI ∧
  q.S.vGlob = x.S.vGlob ∧ q.vertices.length = x.vertices.length ∧
  q.boundary.length = x.boundary.length ∧ q.mapped.length = x.mapped.length ∧
  q.S = connChipStarArenaUpdated x.S q.S.hg q.S.teAdhHead q.S.teAdhLen
    q.S.aVert q.S.aNext q.S.adhNext

/-- The arena-loop precondition reserves exactly the total singleton-boundary
space, apart from the source buffers, whose lengths cover each source edge. -/
def connChipStarLoopSpec (w : ℕ) : Spec ConnChipStarLoopIn where
  pre x args := ⨆ (singleP : ℕ) (vP : ℕ) (bP : ℕ) (mapP : ℕ) (hdr : ℕ)
      (scratch : ℕ) (a0 : ℕ) (a1 : ℕ),
    ⌜args = [x.srcL.descP,x.L.hgL.descP,x.L.teAdhHeadP,x.L.teAdhLenP,
        x.L.aVertP,x.L.aNextP,x.L.vGlobP,x.m,singleP,vP,bP,mapP,hdr] ∧
      x.src.Valid ∧ x.src.toHGraph.edges = Finset.range x.m ∧
      x.S.StructValid ∧ x.L.AddrsOk x.S w ∧
      x.S.hg.edgeNext = 0 ∧ x.S.hg.numEdges = 0 ∧ x.S.hg.toHGraph.edges = ∅ ∧
      x.S.hg.totalInc = 0 ∧ x.S.adhNext = 1 ∧
      x.m ≤ x.S.hg.capE ∧ x.m + 1 < x.S.capTE ∧
      x.src.capV ≤ x.S.hg.capV ∧
      x.S.hg.incNext + connChipStarAdhSum x.src.toHGraph x.m ≤ x.S.hg.capI ∧
      1 + connChipStarAdhSum x.src.toHGraph x.m ≤ x.S.capA ∧
      x.S.hg.capI + x.S.hg.capE + 3 < 2 ^ w ∧
      (∀ e < x.m, (x.src.toHGraph.inc e).card ≤ x.vertices.length ∧
        (x.src.toHGraph.inc e).card ≤ x.boundary.length ∧
        (x.src.toHGraph.inc e).card ≤ x.mapped.length) ∧
      x.srcL.descP + 13 < 2 ^ w ∧ x.srcL.vDegP + x.src.capV < 2 ^ w ∧
      x.srcL.vMarkP + x.src.capV < 2 ^ w ∧ x.srcL.eIncHeadP + x.src.capE < 2 ^ w ∧
      x.srcL.incVP + x.src.capI < 2 ^ w ∧ x.srcL.eiNextP + x.src.capI < 2 ^ w ∧
      singleP + 1 < 2 ^ w ∧ vP + x.vertices.length < 2 ^ w ∧
      bP + x.boundary.length < 2 ^ w ∧ mapP + x.mapped.length < 2 ^ w ∧ hdr + 2 < 2 ^ w⌝ *
    hgAssn x.srcL x.src * hgAssn x.L.hgL x.S.hg *
    Assn.list x.L.teAdhHeadP x.S.teAdhHead * Assn.list x.L.teAdhLenP x.S.teAdhLen *
    Assn.list x.L.aVertP x.S.aVert * Assn.list x.L.aNextP x.S.aNext *
    Assn.list x.L.vGlobP x.S.vGlob * Assn.list singleP [scratch] *
    Assn.list vP x.vertices * Assn.list bP x.boundary * Assn.list mapP x.mapped *
    (hdr ↦ a0) * (hdr+1 ↦ a1)
  post x args result := ⨆ (singleP : ℕ) (vP : ℕ) (bP : ℕ) (mapP : ℕ) (hdr : ℕ)
      (q : ConnChipStarLoopState),
    ⌜args = [x.srcL.descP,x.L.hgL.descP,x.L.teAdhHeadP,x.L.teAdhLenP,
        x.L.aVertP,x.L.aNextP,x.L.vGlobP,x.m,singleP,vP,bP,mapP,hdr] ∧
      ConnChipStarLoopInv x q ∧ q.i = x.m ∧ result = q.S.adhNext⌝ *
    hgAssn x.srcL x.src * hgAssn x.L.hgL q.S.hg *
    Assn.list x.L.teAdhHeadP q.S.teAdhHead * Assn.list x.L.teAdhLenP q.S.teAdhLen *
    Assn.list x.L.aVertP q.S.aVert * Assn.list x.L.aNextP q.S.aNext *
    Assn.list x.L.vGlobP q.S.vGlob * Assn.list singleP [q.singleton] *
    Assn.list vP q.vertices * Assn.list bP q.boundary * Assn.list mapP q.mapped *
    (hdr ↦ q.vLen) * (hdr+1 ↦ q.bLen)

end MinorDecomp
