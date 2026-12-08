module

public import MinorDecomp.Lean.HGraphOps
import MinorDecomp.Wram.FastArithHook

/-!
# Dynamic Word-RAM superbranch decomposition store (Korhonen, Section 3.6 & Section 8)

This file defines the arena-backed dynamic representation of a (rooted) superbranch decomposition
`𝒯 = (T, λ)` of a hypergraph `G` in `WordRAM.Sep`, matching Korhonen, *Linear-Time Algorithms for
`k`-Edge-Connected Components, `k`-Lean Tree Decompositions, and More*, arXiv:2411.02658v1,
Section 3.6 and supporting all Section 8 operations (Lemmas 8.1–8.6) and
Main Lemma 4.2:

* **Tree structure**: active nodes `0 .. capN - 1` (`nActive`, `nIsLeaf`, `nLeafEdge`, `nDeg`,
  `nSize`, `nParEdge`, `nEdgeHead`), `1`-based tree edges `1 .. capTE - 1` (`teActive`,
  `teAdhHead`, `teAdhLen`), symmetric half-edges `2 .. 2 * capTE - 1` (`hNode`, `hOpp`, `hEdge`,
  `hPrev`, `hNext`, `hTorsoE`) stored in doubly-linked lists per node, and an adhesion SLL pool
  `1 .. capA - 1` (`aVert`, `aNext`).
* **Global disjoint-union torso arena**: a single `HGStore` (`HGraphStore.lean`) holding the
  vertex- and edge-disjoint union of all active internal torsos `torso(t)`, paired with `vGlob`
  (mapping arena vertices to global vertices in `V(G)`), `eToH` (mapping arena hyperedges back to
  half-edges of `T`), and an all-zero global scratch array `gMark` of length `capVG`.
* **Mathematical bridge**: `SBDState.Valid G S` constructs `S.toSBD : SuperbranchDecomp G` and
  guarantees that each active internal node's slice of the arena is canonically isomorphic to
  `(S.toSBD).torso t` via `vGlob` and `hTorsoE`.
* **Low-level `O(1)` / linear primitives**:
  - `sbdInit`: allocate and initialize an empty `SBDState` from `Assn.tank` in `O(1)`.
  - `sbdUnlinkHalf`: unlink a half-edge `h` from its node's DLL in `O(1)`.
  - `sbdLinkHalf`: prepend a half-edge `h` to a node's DLL in `O(1)`.
  - `sbdAddAdhList`: append a vertex list to the adhesion pool for tree edge `te` in `O(len + 1)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Layout, space, and state of `SBDStore` -/

/-- Memory layout of a dynamic superbranch decomposition store. -/
structure SBDLayout where
  descP : ℕ
  hdrP : ℕ
  hgL : HGLayout
  nActiveP : ℕ
  nIsLeafP : ℕ
  nLeafEdgeP : ℕ
  nDegP : ℕ
  nSizeP : ℕ
  nParEdgeP : ℕ
  nEdgeHeadP : ℕ
  teActiveP : ℕ
  teAdhHeadP : ℕ
  teAdhLenP : ℕ
  hNodeP : ℕ
  hOppP : ℕ
  hEdgeP : ℕ
  hPrevP : ℕ
  hNextP : ℕ
  hTorsoEP : ℕ
  aVertP : ℕ
  aNextP : ℕ
  vGlobP : ℕ
  eToHP : ℕ
  gMarkP : ℕ

/-- The 23-word descriptor table stored at `L.descP`. -/
def SBDLayout.descList (L : SBDLayout) : List ℕ :=
  [L.hdrP, L.hgL.descP,
   L.nActiveP, L.nIsLeafP, L.nLeafEdgeP, L.nDegP, L.nSizeP, L.nParEdgeP, L.nEdgeHeadP,
   L.teActiveP, L.teAdhHeadP, L.teAdhLenP,
   L.hNodeP, L.hOppP, L.hEdgeP, L.hPrevP, L.hNextP, L.hTorsoEP,
   L.aVertP, L.aNextP, L.vGlobP, L.eToHP, L.gMarkP]

/-- Total tank words required by `sbdInit`. -/
def sbdSpace (capN capTE capA capV capE capI capVG : ℕ) : ℕ :=
  23 + 5 + hgSpace capV capE capI + 7 * capN + 3 * capTE + 12 * capTE + 2 * capA +
    capV + capE + capVG

/-- Deterministic layout carved out of a contiguous tank starting at `h`. -/
def mkSBDLayout (h capN capTE capA capV capE capI _capVG : ℕ) : SBDLayout :=
  let hdrP := h + 23
  let hgBase := hdrP + 5
  let b0 := hgBase + hgSpace capV capE capI
  { descP := h
    hdrP := hdrP
    hgL := mkHGLayout hgBase capV capE capI
    nActiveP := b0
    nIsLeafP := b0 + capN
    nLeafEdgeP := b0 + 2 * capN
    nDegP := b0 + 3 * capN
    nSizeP := b0 + 4 * capN
    nParEdgeP := b0 + 5 * capN
    nEdgeHeadP := b0 + 6 * capN
    teActiveP := b0 + 7 * capN
    teAdhHeadP := b0 + 7 * capN + capTE
    teAdhLenP := b0 + 7 * capN + 2 * capTE
    hNodeP := b0 + 7 * capN + 3 * capTE
    hOppP := b0 + 7 * capN + 5 * capTE
    hEdgeP := b0 + 7 * capN + 7 * capTE
    hPrevP := b0 + 7 * capN + 9 * capTE
    hNextP := b0 + 7 * capN + 11 * capTE
    hTorsoEP := b0 + 7 * capN + 13 * capTE
    aVertP := b0 + 7 * capN + 15 * capTE
    aNextP := b0 + 7 * capN + 15 * capTE + capA
    vGlobP := b0 + 7 * capN + 15 * capTE + 2 * capA
    eToHP := b0 + 7 * capN + 15 * capTE + 2 * capA + capV
    gMarkP := b0 + 7 * capN + 15 * capTE + 2 * capA + capV + capE }

/-- Concrete Word-RAM state of a dynamic superbranch decomposition store. -/
structure SBDState where
  capN : ℕ
  capTE : ℕ
  capA : ℕ
  capVG : ℕ
  nodeNext : ℕ
  teNext : ℕ
  adhNext : ℕ
  vNext : ℕ
  root : ℕ
  nActive : List ℕ
  nIsLeaf : List ℕ
  nLeafEdge : List ℕ
  nDeg : List ℕ
  nSize : List ℕ
  nParEdge : List ℕ
  nEdgeHead : List ℕ
  teActive : List ℕ
  teAdhHead : List ℕ
  teAdhLen : List ℕ
  hNode : List ℕ
  hOpp : List ℕ
  hEdge : List ℕ
  hPrev : List ℕ
  hNext : List ℕ
  hTorsoE : List ℕ
  aVert : List ℕ
  aNext : List ℕ
  hg : HGState
  vGlob : List ℕ
  eToH : List ℕ
  gMark : List ℕ

/-- The empty `SBDState` produced by `sbdInit`. -/
def emptySBDState (capN capTE capA capV capE capI capVG : ℕ) : SBDState where
  capN := capN
  capTE := capTE
  capA := capA
  capVG := capVG
  nodeNext := 0
  teNext := 1
  adhNext := 1
  vNext := 0
  root := 0
  nActive := List.replicate capN 0
  nIsLeaf := List.replicate capN 0
  nLeafEdge := List.replicate capN 0
  nDeg := List.replicate capN 0
  nSize := List.replicate capN 0
  nParEdge := List.replicate capN 0
  nEdgeHead := List.replicate capN 0
  teActive := List.replicate capTE 0
  teAdhHead := List.replicate capTE 0
  teAdhLen := List.replicate capTE 0
  hNode := List.replicate (2 * capTE) 0
  hOpp := List.replicate (2 * capTE) 0
  hEdge := List.replicate (2 * capTE) 0
  hPrev := List.replicate (2 * capTE) 0
  hNext := List.replicate (2 * capTE) 0
  hTorsoE := List.replicate (2 * capTE) 0
  aVert := List.replicate capA 0
  aNext := List.replicate capA 0
  hg := emptyHGState capV capE capI
  vGlob := List.replicate capV 0
  eToH := List.replicate capE 0
  gMark := List.replicate capVG 0

/-! ## Modular separation-logic heap assertions -/

/-- Node-level arrays of `SBDState`. -/
def sbdNodeAssn (L : SBDLayout) (S : SBDState) : Assn :=
  Assn.list L.nActiveP S.nActive *
  Assn.list L.nIsLeafP S.nIsLeaf *
  Assn.list L.nLeafEdgeP S.nLeafEdge *
  Assn.list L.nDegP S.nDeg *
  Assn.list L.nSizeP S.nSize *
  Assn.list L.nParEdgeP S.nParEdge *
  Assn.list L.nEdgeHeadP S.nEdgeHead

/-- Tree-edge and half-edge arrays of `SBDState`. -/
def sbdEdgeAssn (L : SBDLayout) (S : SBDState) : Assn :=
  Assn.list L.teActiveP S.teActive *
  Assn.list L.teAdhHeadP S.teAdhHead *
  Assn.list L.teAdhLenP S.teAdhLen *
  Assn.list L.hNodeP S.hNode *
  Assn.list L.hOppP S.hOpp *
  Assn.list L.hEdgeP S.hEdge *
  Assn.list L.hPrevP S.hPrev *
  Assn.list L.hNextP S.hNext *
  Assn.list L.hTorsoEP S.hTorsoE

/-- Adhesion SLL pool arrays of `SBDState`. -/
def sbdAdhAssn (L : SBDLayout) (S : SBDState) : Assn :=
  Assn.list L.aVertP S.aVert * Assn.list L.aNextP S.aNext

/-- Arena slice of `SBDState`: the shared `HGStore` plus `vGlob`, `eToH`, `gMark`. -/
def sbdArenaAssn (L : SBDLayout) (S : SBDState) : Assn :=
  hgAssn L.hgL S.hg *
  Assn.list L.vGlobP S.vGlob *
  Assn.list L.eToHP S.eToH *
  Assn.list L.gMarkP S.gMark

/-- Full heap assertion for a dynamic superbranch decomposition store. -/
def sbdAssn (L : SBDLayout) (S : SBDState) : Assn :=
  Assn.list L.descP L.descList *
  Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
  sbdNodeAssn L S * sbdEdgeAssn L S * sbdAdhAssn L S * sbdArenaAssn L S

lemma sbdAssn_unfold (L : SBDLayout) (S : SBDState) :
    sbdAssn L S =
      Assn.list L.descP L.descList *
      Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
      sbdNodeAssn L S * sbdEdgeAssn L S * sbdAdhAssn L S * sbdArenaAssn L S := rfl

lemma sbdNodeAssn_unfold (L : SBDLayout) (S : SBDState) :
    sbdNodeAssn L S =
      Assn.list L.nActiveP S.nActive *
      Assn.list L.nIsLeafP S.nIsLeaf *
      Assn.list L.nLeafEdgeP S.nLeafEdge *
      Assn.list L.nDegP S.nDeg *
      Assn.list L.nSizeP S.nSize *
      Assn.list L.nParEdgeP S.nParEdge *
      Assn.list L.nEdgeHeadP S.nEdgeHead := rfl

lemma sbdEdgeAssn_unfold (L : SBDLayout) (S : SBDState) :
    sbdEdgeAssn L S =
      Assn.list L.teActiveP S.teActive *
      Assn.list L.teAdhHeadP S.teAdhHead *
      Assn.list L.teAdhLenP S.teAdhLen *
      Assn.list L.hNodeP S.hNode *
      Assn.list L.hOppP S.hOpp *
      Assn.list L.hEdgeP S.hEdge *
      Assn.list L.hPrevP S.hPrev *
      Assn.list L.hNextP S.hNext *
      Assn.list L.hTorsoEP S.hTorsoE := rfl

lemma sbdAdhAssn_unfold (L : SBDLayout) (S : SBDState) :
    sbdAdhAssn L S = Assn.list L.aVertP S.aVert * Assn.list L.aNextP S.aNext := rfl

lemma sbdArenaAssn_unfold (L : SBDLayout) (S : SBDState) :
    sbdArenaAssn L S =
      hgAssn L.hgL S.hg *
      Assn.list L.vGlobP S.vGlob *
      Assn.list L.eToHP S.eToH *
      Assn.list L.gMarkP S.gMark := rfl

/-! ## Mathematical validity and `SBDState.toSBD` -/

namespace SBDState

/-- Active tree node subtype `{t : ℕ // t < S.capN ∧ S.nActive.getD t 0 = 1}`. -/
abbrev ActiveNode (S : SBDState) : Type :=
  {t : ℕ // t < S.capN ∧ S.nActive.getD t 0 = 1}

instance (S : SBDState) : Fintype S.ActiveNode :=
  Fintype.ofEquiv {t : Fin S.capN // S.nActive.getD t.1 0 = 1}
    { toFun := fun ⟨⟨t, ht⟩, ha⟩ => ⟨t, ht, ha⟩
      invFun := fun ⟨t, ht, ha⟩ => ⟨⟨t, ht⟩, ha⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-- Predicate that tree edge `te` is active in `S`. -/
def isActiveTE (S : SBDState) (te : ℕ) : Prop :=
  1 ≤ te ∧ te < S.teNext ∧ S.teActive.getD te 0 = 1

/-- Predicate that half-edge `h` is active in `S`. -/
def isActiveH (S : SBDState) (h : ℕ) : Prop :=
  S.isActiveTE (S.hEdge.getD h 0) ∧
    (h = 2 * S.hEdge.getD h 0 ∨ h = 2 * S.hEdge.getD h 0 + 1)

/-- The list of half-edges reachable from `nEdgeHead[t]` in `S`. -/
def nodeHalfEdges (S : SBDState) (t : ℕ) : List ℕ :=
  slotWalk S.hNext (2 * S.capTE) (S.nEdgeHead.getD t 0)

/-- The list of adhesion SLL slots reachable from `teAdhHead[te]` in `S`. -/
def teAdhSlots (S : SBDState) (te : ℕ) : List ℕ :=
  slotWalk S.aNext S.capA (S.teAdhHead.getD te 0)

/-- The adjacency relation on active nodes induced by active tree edges. -/
def activeAdj (S : SBDState) (x y : S.ActiveNode) : Prop :=
  x ≠ y ∧ ∃ te, S.isActiveTE te ∧
    ((S.hNode.getD (2 * te) 0 = x.1 ∧ S.hNode.getD (2 * te + 1) 0 = y.1) ∨
     (S.hNode.getD (2 * te) 0 = y.1 ∧ S.hNode.getD (2 * te + 1) 0 = x.1))

/-- The underlying `SimpleGraph` on active nodes of `S`. -/
def activeTree (S : SBDState) : SimpleGraph S.ActiveNode where
  Adj := S.activeAdj
  symm := ⟨fun _ _ ⟨hne, te, hte, hor⟩ => ⟨hne.symm, te, hte, hor.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

noncomputable instance (S : SBDState) : DecidableRel S.activeTree.Adj :=
  Classical.decRel _

/-- The set of arena hyperedges belonging to node `t`'s torso. -/
def torsoEdgeSet (S : SBDState) (t : ℕ) : Finset ℕ :=
  ((S.nodeHalfEdges t).map (fun h => S.hTorsoE.getD h 0)).toFinset

/-- The set of arena vertices incident to node `t`'s torso. -/
def torsoVertSet (S : SBDState) (t : ℕ) : Finset ℕ :=
  S.hg.toHGraph.edgeVerts (S.torsoEdgeSet t)

/-- Structural array-length and counter bounds of `SBDState` (independent of `G`). -/
structure StructValid (S : SBDState) : Prop where
  len_nActive : S.nActive.length = S.capN
  len_nIsLeaf : S.nIsLeaf.length = S.capN
  len_nLeafEdge : S.nLeafEdge.length = S.capN
  len_nDeg : S.nDeg.length = S.capN
  len_nSize : S.nSize.length = S.capN
  len_nParEdge : S.nParEdge.length = S.capN
  len_nEdgeHead : S.nEdgeHead.length = S.capN
  len_teActive : S.teActive.length = S.capTE
  len_teAdhHead : S.teAdhHead.length = S.capTE
  len_teAdhLen : S.teAdhLen.length = S.capTE
  len_hNode : S.hNode.length = 2 * S.capTE
  len_hOpp : S.hOpp.length = 2 * S.capTE
  len_hEdge : S.hEdge.length = 2 * S.capTE
  len_hPrev : S.hPrev.length = 2 * S.capTE
  len_hNext : S.hNext.length = 2 * S.capTE
  len_hTorsoE : S.hTorsoE.length = 2 * S.capTE
  len_aVert : S.aVert.length = S.capA
  len_aNext : S.aNext.length = S.capA
  len_vGlob : S.vGlob.length = S.hg.capV
  len_eToH : S.eToH.length = S.hg.capE
  len_gMark : S.gMark.length = S.capVG
  nodeNext_le : S.nodeNext ≤ S.capN
  teNext_pos : 1 ≤ S.teNext
  teNext_le : S.teNext ≤ S.capTE
  adhNext_pos : 1 ≤ S.adhNext
  adhNext_le : S.adhNext ≤ S.capA
  vNext_le : S.vNext ≤ S.hg.capV
  hg_valid : S.hg.Valid
  gMark_zero : S.gMark = List.replicate S.capVG 0

/-- Full semantic validity: `S` is a valid Word-RAM representation of a rooted superbranch
decomposition `𝒯` of `G`, where `𝒯.ι = S.ActiveNode`, `𝒯.tree = S.activeTree`, every adhesion
SLL equals `𝒯.adh`, and every internal node `t`'s slice of the arena `S.hg` is canonically
isomorphic to `𝒯.torso t` via `S.vGlob` and `S.hTorsoE`. -/
structure Valid (G : HGraph ℕ ℕ) (S : SBDState) : Prop extends S.StructValid where
  /-- Root node is active (and below `nodeNext`). -/
  root_lt : S.root < S.nodeNext
  root_active : S.nActive.getD S.root 0 = 1
  /-- Active nodes are below `nodeNext` and binary-flagged. -/
  active_lt : ∀ t < S.capN, S.nActive.getD t 0 = 1 → t < S.nodeNext
  active_bin : ∀ t < S.capN, S.nActive.getD t 0 = 0 ∨ S.nActive.getD t 0 = 1
  /-- Active tree edges have valid endpoints, symmetric half-edges, and no self-loops. -/
  te_valid : ∀ te, S.isActiveTE te →
    let u := S.hNode.getD (2 * te) 0
    let v := S.hNode.getD (2 * te + 1) 0
    u < S.nodeNext ∧ S.nActive.getD u 0 = 1 ∧
    v < S.nodeNext ∧ S.nActive.getD v 0 = 1 ∧ u ≠ v ∧
    S.hOpp.getD (2 * te) 0 = 2 * te + 1 ∧ S.hOpp.getD (2 * te + 1) 0 = 2 * te ∧
    S.hEdge.getD (2 * te) 0 = te ∧ S.hEdge.getD (2 * te + 1) 0 = te
  /-- Every active node `t` has a valid DLL of incident half-edges of length `nDeg[t]`,
  with no parallel edges to the same neighbor. -/
  node_dll : ∀ t < S.capN, S.nActive.getD t 0 = 1 →
    ValidDLL (S.nEdgeHead.getD t 0) S.hPrev S.hNext (2 * S.teNext) (S.nodeHalfEdges t) ∧
    (S.nodeHalfEdges t).length = S.nDeg.getD t 0 ∧
    (∀ h, h ∈ S.nodeHalfEdges t ↔ S.isActiveH h ∧ S.hNode.getD h 0 = t) ∧
    (∀ h₁ ∈ S.nodeHalfEdges t, ∀ h₂ ∈ S.nodeHalfEdges t,
      S.hNode.getD (S.hOpp.getD h₁ 0) 0 = S.hNode.getD (S.hOpp.getD h₂ 0) 0 → h₁ = h₂)
  /-- The active graph is a supercubic tree. -/
  isTree : S.activeTree.IsTree
  leaf_flag : ∀ x : S.ActiveNode,
    (S.nIsLeaf.getD x.1 0 = 1 ↔ S.activeTree.degree x ≤ 1) ∧
    (S.nIsLeaf.getD x.1 0 = 0 ∨ S.nIsLeaf.getD x.1 0 = 1)
  supercubic : ∀ x : S.ActiveNode, S.activeTree.degree x ≤ 1 ∨ 3 ≤ S.activeTree.degree x
  /-- Leaf bijection with `G.edges`. -/
  leaf_mem : ∀ x : S.ActiveNode, S.activeTree.degree x ≤ 1 → S.nLeafEdge.getD x.1 0 ∈ G.edges
  leaf_inj : ∀ x y : S.ActiveNode, S.activeTree.degree x ≤ 1 → S.activeTree.degree y ≤ 1 →
    S.nLeafEdge.getD x.1 0 = S.nLeafEdge.getD y.1 0 → x = y
  leaf_surj : ∀ e ∈ G.edges, ∃ (x : S.ActiveNode),
    S.activeTree.degree x ≤ 1 ∧ S.nLeafEdge.getD x.1 0 = e
  /-- Rooted parent-edge pointers: `nParEdge[root] = 0`, and for active `x ≠ root`,
  `te = nParEdge[x]` is the active edge from `x` toward `root`. -/
  par_root : S.nParEdge.getD S.root 0 = 0
  par_nonroot : ∀ x : S.ActiveNode, x.1 ≠ S.root →
    let te := S.nParEdge.getD x.1 0
    S.isActiveTE te ∧
    ∃ (p : S.ActiveNode), S.activeTree.Adj x p ∧
      ((S.hNode.getD (2 * te) 0 = x.1 ∧ S.hNode.getD (2 * te + 1) 0 = p.1) ∨
       (S.hNode.getD (2 * te) 0 = p.1 ∧ S.hNode.getD (2 * te + 1) 0 = x.1)) ∧
      (⟨S.root, lt_of_lt_of_le root_lt nodeNext_le, root_active⟩ : S.ActiveNode) ∈
        treeBranch S.activeTree x p
  /-- Adhesion SLL invariant on every active tree edge. -/
  adh_sll : ∀ te, S.isActiveTE te →
    ValidSLL (S.teAdhHead.getD te 0) S.aNext S.adhNext (S.teAdhSlots te) ∧
    (S.teAdhSlots te).length = S.teAdhLen.getD te 0 ∧
    ((S.teAdhSlots te).map (fun a => S.aVert.getD a 0)).Nodup ∧
    ∀ a ∈ S.teAdhSlots te, S.aVert.getD a 0 < S.capVG
  /-- Arena torso invariants: every active internal node `x` owns disjoint arena edges
  `hTorsoE[h]` (`h ∈ nodeHalfEdges x`) and disjoint arena vertices `< vNext`, with `vGlob`
  injective on `torsoVertSet x` and matching the adhesion sets. -/
  arena_edge_of_half : ∀ x : S.ActiveNode, 2 ≤ S.activeTree.degree x →
    ∀ h ∈ S.nodeHalfEdges x.1,
      let he := S.hTorsoE.getD h 0
      he ∈ S.hg.toHGraph.edges ∧ S.eToH.getD he 0 = h ∧
      (S.hg.toHGraph.inc he).image (fun lv => S.vGlob.getD lv 0) =
        ((S.teAdhSlots (S.hEdge.getD h 0)).map (fun a => S.aVert.getD a 0)).toFinset
  arena_edges_cover : ∀ he ∈ S.hg.toHGraph.edges,
    ∃ (x : S.ActiveNode), 2 ≤ S.activeTree.degree x ∧
      S.eToH.getD he 0 ∈ S.nodeHalfEdges x.1 ∧ S.hTorsoE.getD (S.eToH.getD he 0) 0 = he
  arena_verts_lt : ∀ he ∈ S.hg.toHGraph.edges, ∀ lv ∈ S.hg.toHGraph.inc he,
    lv < S.vNext ∧ S.vGlob.getD lv 0 < S.capVG
  arena_verts_disj : ∀ x y : S.ActiveNode, x ≠ y →
    2 ≤ S.activeTree.degree x → 2 ≤ S.activeTree.degree y →
    Disjoint (S.torsoVertSet x.1) (S.torsoVertSet y.1)
  arena_vGlob_inj : ∀ x : S.ActiveNode, 2 ≤ S.activeTree.degree x →
    ∀ lv₁ ∈ S.torsoVertSet x.1, ∀ lv₂ ∈ S.torsoVertSet x.1,
      S.vGlob.getD lv₁ 0 = S.vGlob.getD lv₂ 0 → lv₁ = lv₂
  node_size_eq : ∀ x : S.ActiveNode, 2 ≤ S.activeTree.degree x →
    S.nSize.getD x.1 0 =
      S.nDeg.getD x.1 0 + ((S.nodeHalfEdges x.1).map (fun h => S.teAdhLen.getD (S.hEdge.getD h 0) 0)).sum

/-- Construct the abstract `SuperbranchDecomp G` represented by a valid `SBDState`. -/
noncomputable def Valid.toSBD {G : HGraph ℕ ℕ} {S : SBDState} (hV : S.Valid G) : SuperbranchDecomp G where
  ι := S.ActiveNode
  tree := S.activeTree
  isTree_of_nonempty := fun _ => hV.isTree
  supercubic := hV.supercubic
  lmap := Equiv.ofBijective
    (fun ⟨x, hx⟩ => ⟨S.nLeafEdge.getD x.1 0, hV.leaf_mem x hx⟩)
    ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ h => Subtype.ext (hV.leaf_inj x y hx hy (congrArg Subtype.val h)),
     fun ⟨e, he⟩ => by
       obtain ⟨x, hx, hxe⟩ := hV.leaf_surj e he
       exact ⟨⟨x, hx⟩, Subtype.ext hxe⟩⟩

/-- Adhesion-accuracy extension of `SBDState.Valid`: each active tree edge's stored adhesion SLL
equals the mathematical adhesion `(hV.toSBD).adh u v`. -/
def ValidAdh (G : HGraph ℕ ℕ) (S : SBDState) : Prop :=
  ∃ hV : S.Valid G, ∀ te (hte : S.isActiveTE te),
    let u : S.ActiveNode :=
      ⟨S.hNode.getD (2 * te) 0, lt_of_lt_of_le (hV.te_valid te hte).1 hV.nodeNext_le,
        (hV.te_valid te hte).2.1⟩
    let v : S.ActiveNode :=
      ⟨S.hNode.getD (2 * te + 1) 0, lt_of_lt_of_le (hV.te_valid te hte).2.2.1 hV.nodeNext_le,
        (hV.te_valid te hte).2.2.2.1⟩
    ((S.teAdhSlots te).map (fun a => S.aVert.getD a 0)).toFinset = (hV.toSBD).adh u v

/-- Every internal node's arena slice has the same boundary size and torso size as `hV.toSBD`. -/
lemma arena_inc_card_eq_adhLen {G : HGraph ℕ ℕ} {S : SBDState} (hV : S.Valid G)
    {x : S.ActiveNode} (hx : 2 ≤ S.activeTree.degree x) {h : ℕ} (hh : h ∈ S.nodeHalfEdges x.1) :
    (S.hg.toHGraph.inc (S.hTorsoE.getD h 0)).card = S.teAdhLen.getD (S.hEdge.getD h 0) 0 := by
  have ⟨hhe_mem, _, himg⟩ := hV.arena_edge_of_half x hx h hh
  have hte : S.isActiveTE (S.hEdge.getD h 0) :=
    (((hV.node_dll x.1 x.2.1 x.2.2).2.2.1 h).mp hh).1.1
  have ⟨_, hlen, hnd, _⟩ := hV.adh_sll _ hte
  have hinj : Set.InjOn (fun lv => S.vGlob.getD lv 0) (S.hg.toHGraph.inc (S.hTorsoE.getD h 0)) := by
    intro a ha b hb hab
    have hsub : S.hg.toHGraph.inc (S.hTorsoE.getD h 0) ⊆ S.torsoVertSet x.1 := fun lv hlv =>
      HGraph.mem_edgeVerts.mpr ⟨S.hTorsoE.getD h 0, List.mem_toFinset.mpr (List.mem_map.mpr ⟨h, hh, rfl⟩), hlv⟩
    exact hV.arena_vGlob_inj x hx a (hsub ha) b (hsub hb) hab
  rw [← Finset.card_image_of_injOn hinj, himg, List.toFinset_card_of_nodup hnd, List.length_map, hlen]

/-- When `ValidAdh G S` holds, `nSize[x]` equals `‖(hV.toSBD).torso x‖`. -/
lemma nSize_eq_torso_size {G : HGraph ℕ ℕ} {S : SBDState} (hV : S.Valid G)
    (hadh : ∀ te (hte : S.isActiveTE te),
      ((S.teAdhSlots te).map (fun a => S.aVert.getD a 0)).toFinset =
        (hV.toSBD).adh
          ⟨S.hNode.getD (2 * te) 0, lt_of_lt_of_le (hV.te_valid te hte).1 hV.nodeNext_le,
            (hV.te_valid te hte).2.1⟩
          ⟨S.hNode.getD (2 * te + 1) 0, lt_of_lt_of_le (hV.te_valid te hte).2.2.1 hV.nodeNext_le,
            (hV.te_valid te hte).2.2.2.1⟩)
    {x : S.ActiveNode} (hx : 2 ≤ S.activeTree.degree x) :
    S.nSize.getD x.1 0 = ((hV.toSBD).torso x).size := by
  classical
  have hdll := hV.node_dll x.1 x.2.1 x.2.2
  have hnd_h : (S.nodeHalfEdges x.1).Nodup := hdll.1.nodup
  -- Map each half-edge `h ∈ nodeHalfEdges x.1` to the neighbor `y ∈ neighborFinset x`.
  let toNbr : ℕ → S.ActiveNode := fun h =>
    if hh : h ∈ S.nodeHalfEdges x.1 then
      let hact := (hdll.2.2.1 h).mp hh
      let te := S.hEdge.getD h 0
      let hv := hV.te_valid te hact.1.1
      have hopp : S.hNode.getD (S.hOpp.getD h 0) 0 < S.nodeNext ∧
          S.nActive.getD (S.hNode.getD (S.hOpp.getD h 0) 0) 0 = 1 := by
        rcases hact.1.2 with heq | heq
        · rw [heq, hv.2.2.2.2.2.1]; exact ⟨hv.2.2.1, hv.2.2.2.1⟩
        · rw [heq, hv.2.2.2.2.2.2.1]; exact ⟨hv.1, hv.2.1⟩
      ⟨S.hNode.getD (S.hOpp.getD h 0) 0, lt_of_lt_of_le hopp.1 hV.nodeNext_le, hopp.2⟩
    else x
  have hbij : (S.nodeHalfEdges x.1).toFinset.image toNbr = S.activeTree.neighborFinset x := by
    ext y
    simp only [Finset.mem_image, List.mem_toFinset, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨h, hh, rfl⟩
      have hact := (hdll.2.2.1 h).mp hh
      have hv := hV.te_valid _ hact.1.1
      wr_set te := S.hEdge.getD h 0
      have hval : (toNbr h).1 = S.hNode.getD (S.hOpp.getD h 0) 0 := by
        dsimp only [toNbr]; rw [dite_eq_left hh]
      rcases hact.1.2 with heq | heq
      · have hnode_u : S.hNode.getD (2 * te) 0 = x.1 := by rw [← heq]; exact hact.2
        have hopp_h : S.hOpp.getD h 0 = 2 * te + 1 := by rw [heq]; exact hv.2.2.2.2.2.1
        have hval' : (toNbr h).1 = S.hNode.getD (2 * te + 1) 0 := by rw [hval, hopp_h]
        exact ⟨fun heq' => hv.2.2.2.2.1 (hnode_u.trans ((congrArg Subtype.val heq').trans hval')),
          te, hact.1.1, Or.inl ⟨hnode_u, hval'.symm⟩⟩
      · have hnode_v : S.hNode.getD (2 * te + 1) 0 = x.1 := by rw [← heq]; exact hact.2
        have hopp_h : S.hOpp.getD h 0 = 2 * te := by rw [heq]; exact hv.2.2.2.2.2.2.1
        have hval' : (toNbr h).1 = S.hNode.getD (2 * te) 0 := by rw [hval, hopp_h]
        exact ⟨fun heq' => hv.2.2.2.2.1 (hval'.symm.trans ((congrArg Subtype.val heq').symm.trans hnode_v.symm)),
          te, hact.1.1, Or.inr ⟨hval'.symm, hnode_v⟩⟩
    · rintro ⟨hne, te, hte, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · have h2t : 2 * te ∈ S.nodeHalfEdges x.1 := by
          rw [hdll.2.2.1]; refine ⟨⟨?_, Or.inl ?_⟩, hu⟩
          · rw [(hV.te_valid te hte).2.2.2.2.2.2.2.1]; exact hte
          · rw [(hV.te_valid te hte).2.2.2.2.2.2.2.1]
        refine ⟨2 * te, h2t, Subtype.ext ?_⟩
        have hval : (toNbr (2 * te)).1 = S.hNode.getD (S.hOpp.getD (2 * te) 0) 0 := by
          dsimp only [toNbr]; rw [dite_eq_left h2t]
        rw [hval, (hV.te_valid te hte).2.2.2.2.2.1, hv]
      · have h2t : 2 * te + 1 ∈ S.nodeHalfEdges x.1 := by
          rw [hdll.2.2.1]; refine ⟨⟨?_, Or.inr ?_⟩, hv⟩
          · rw [(hV.te_valid te hte).2.2.2.2.2.2.2.2]; exact hte
          · rw [(hV.te_valid te hte).2.2.2.2.2.2.2.2]
        refine ⟨2 * te + 1, h2t, Subtype.ext ?_⟩
        have hval : (toNbr (2 * te + 1)).1 = S.hNode.getD (S.hOpp.getD (2 * te + 1) 0) 0 := by
          dsimp only [toNbr]; rw [dite_eq_left h2t]
        rw [hval, (hV.te_valid te hte).2.2.2.2.2.2.1, hu]
  have hinj_nbr : Set.InjOn toNbr (S.nodeHalfEdges x.1).toFinset := by
    intro h₁ hh₁ h₂ hh₂ heq
    rw [Finset.mem_coe, List.mem_toFinset] at hh₁ hh₂
    have hval := congrArg Subtype.val heq
    dsimp only [toNbr] at hval
    rw [dite_eq_left hh₁, dite_eq_left hh₂] at hval
    exact hdll.2.2.2 h₁ hh₁ h₂ hh₂ hval
  have hdeg_eq : S.nDeg.getD x.1 0 = S.activeTree.degree x := by
    rw [← hdll.2.1, ← List.toFinset_card_of_nodup hnd_h,
      ← Finset.card_image_of_injOn hinj_nbr, hbij, SimpleGraph.card_neighborFinset_eq_degree]
  have hsum_eq :
      ((S.nodeHalfEdges x.1).map (fun h => S.teAdhLen.getD (S.hEdge.getD h 0) 0)).sum =
      (S.activeTree.neighborFinset x).sum (fun y => ((hV.toSBD).adh y x).card) := by
    rw [← hbij, Finset.sum_image (fun a ha b hb => hinj_nbr ha hb),
      ← List.sum_toFinset _ hnd_h]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [List.mem_toFinset] at hh
    have hact := (hdll.2.2.1 h).mp hh
    have hte := hact.1.1
    have hv := hV.te_valid _ hte
    have hsll := hV.adh_sll _ hte
    rw [← hsll.2.1, ← List.length_map (f := fun a => S.aVert.getD a 0),
      ← List.toFinset_card_of_nodup hsll.2.2.1, hadh _ hte]
    wr_set te := S.hEdge.getD h 0
    rcases hact.1.2 with heq | heq
    · have hnode_u : S.hNode.getD (2 * te) 0 = x.1 := by rw [← heq]; exact hact.2
      have hopp_h : S.hOpp.getD h 0 = 2 * te + 1 := by rw [heq]; exact hv.2.2.2.2.2.1
      have hu_eq : (⟨S.hNode.getD (2 * te) 0,
          lt_of_lt_of_le hv.1 hV.nodeNext_le, hv.2.1⟩ : S.ActiveNode) = x :=
        Subtype.ext hnode_u
      have hv_eq : (⟨S.hNode.getD (2 * te + 1) 0,
          lt_of_lt_of_le hv.2.2.1 hV.nodeNext_le, hv.2.2.2.1⟩ : S.ActiveNode) = toNbr h := by
        apply Subtype.ext; simp only [toNbr, dite_eq_left hh]; exact congrArg (fun k => S.hNode.getD k 0) hopp_h.symm
      rw [hu_eq, hv_eq]
      congr 1
      exact ((hV.toSBD).adh_symm (s := x) (t := toNbr h) ⟨fun heq' => hv.2.2.2.2.1 (by
        have h1 : x.1 = (toNbr h).1 := congrArg Subtype.val heq'
        have h2 : (toNbr h).1 = S.hNode.getD (2 * te + 1) 0 := by
          simp only [toNbr, dite_eq_left hh]; rw [hopp_h]
        exact hnode_u.trans (h1.trans h2)),
        te, hte, Or.inl ⟨hnode_u, by
          have h1 : (toNbr h).1 = S.hNode.getD (2 * te + 1) 0 := by
            simp only [toNbr, dite_eq_left hh]; rw [hopp_h]
          exact h1.symm⟩⟩).symm
    · have hnode_v : S.hNode.getD (2 * te + 1) 0 = x.1 := by rw [← heq]; exact hact.2
      have hopp_h : S.hOpp.getD h 0 = 2 * te := by rw [heq]; exact hv.2.2.2.2.2.2.1
      have hv_eq : (⟨S.hNode.getD (2 * te + 1) 0,
          lt_of_lt_of_le hv.2.2.1 hV.nodeNext_le, hv.2.2.2.1⟩ : S.ActiveNode) = x :=
        Subtype.ext hnode_v
      have hu_eq : (⟨S.hNode.getD (2 * te) 0,
          lt_of_lt_of_le hv.1 hV.nodeNext_le, hv.2.1⟩ : S.ActiveNode) = toNbr h := by
        apply Subtype.ext; simp only [toNbr, dite_eq_left hh]; exact congrArg (fun k => S.hNode.getD k 0) hopp_h.symm
      rw [hu_eq, hv_eq]
  rw [hV.node_size_eq x hx, hdeg_eq, hsum_eq]
  dsimp only [HGraph.size, SuperbranchDecomp.torso, Valid.toSBD]
  rw [SimpleGraph.card_neighborFinset_eq_degree]

end SBDState

/-! ## Pure `List` helpers for descriptor / header / DLL operations -/

private lemma sbd_list_five (h a0 a1 a2 a3 a4 : ℕ) :
    Assn.list h [a0, a1, a2, a3, a4] =
      (h ↦ a0) * (h + 1 ↦ a1) * (h + 2 ↦ a2) * (h + 3 ↦ a3) * (h + 4 ↦ a4) := by
  simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc]

private lemma sbd_list_23 (h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 : ℕ) :
    Assn.list h [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
      a13, a14, a15, a16, a17, a18, a19, a20, a21, a22] =
      (h ↦ a0) * (h + 1 ↦ a1) * (h + 2 ↦ a2) * (h + 3 ↦ a3) *
      (h + 4 ↦ a4) * (h + 5 ↦ a5) * (h + 6 ↦ a6) * (h + 7 ↦ a7) *
      (h + 8 ↦ a8) * (h + 9 ↦ a9) * (h + 10 ↦ a10) * (h + 11 ↦ a11) *
      (h + 12 ↦ a12) * (h + 13 ↦ a13) * (h + 14 ↦ a14) * (h + 15 ↦ a15) *
      (h + 16 ↦ a16) * (h + 17 ↦ a17) * (h + 18 ↦ a18) * (h + 19 ↦ a19) *
      (h + 20 ↦ a20) * (h + 21 ↦ a21) * (h + 22 ↦ a22) := by
  simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc]

/-- Pure DLL prepend preservation: inserting fresh slot `h` (`1 ≤ h < cap`, `h ∉ slots`) at the
head of a valid DLL `slots` yields `ValidDLL h prv' nxt' cap (h :: slots)`. -/
lemma ValidDLL.cons_fresh {head h cap : ℕ} {prv nxt : List ℕ} {slots : List ℕ}
    (hdll : ValidDLL head prv nxt cap slots)
    (hh_pos : 1 ≤ h) (hh_lt : h < cap) (hh_not : h ∉ slots)
    (hprv_len : cap ≤ prv.length) (hnxt_len : cap ≤ nxt.length) :
    let nxt' := nxt.set h head
    let prv1 := prv.set h 0
    let prv' := if head == 0 then prv1 else prv1.set head h
    ValidDLL h prv' nxt' cap (h :: slots) := by
  intro nxt' prv1 prv'
  have hh_lt_p : h < prv.length := lt_of_lt_of_le hh_lt hprv_len
  have hh_lt_n : h < nxt.length := lt_of_lt_of_le hh_lt hnxt_len
  refine ⟨⟨List.nodup_cons.mpr ⟨hh_not, hdll.nodup⟩, ?_, rfl, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hh_pos, hh_lt⟩
    · exact hdll.bounds x hx
  · intro i hi
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, nxt']
      rw [hg_getD_set_self hh_lt_n, hdll.head_eq]
      cases slots with
      | nil => simp at hi
      | cons s _ => rfl
    | succ i =>
      have hi' : i + 1 < slots.length := by simp at hi; wr_omega
      have hne : h ≠ slots[i] := fun heq => hh_not (heq ▸ List.getElem_mem (by wr_omega))
      simp only [List.getElem_cons_succ, nxt']
      rw [hg_getD_set_ne hne]
      exact hdll.step i hi'
  · intro hne
    cases slots with
    | nil =>
      simp only [List.getLast_singleton, nxt']
      rw [hg_getD_set_self hh_lt_n, hdll.head_eq]; rfl
    | cons s rest =>
      have hne_s : s :: rest ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast_cons hne_s]
      have hne_hl : h ≠ (s :: rest).getLast hne_s :=
        fun heq => hh_not (heq ▸ List.getLast_mem hne_s)
      dsimp only [nxt']
      rw [hg_getD_set_ne hne_hl]
      exact hdll.last_zero hne_s
  · intro _
    simp only [List.head_cons, prv', prv1]
    split_ifs with h0
    · exact hg_getD_set_self hh_lt_p
    · have hhead_ne : head ≠ h := by
        rw [hdll.head_eq]
        cases slots with
        | nil => simp [hdll.head_eq] at h0
        | cons s _ => exact fun heq => hh_not (heq ▸ List.mem_cons_self)
      rw [hg_getD_set_ne hhead_ne, hg_getD_set_self hh_lt_p]
  · intro i hi
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      cases slots with
      | nil => simp at hi
      | cons s rest =>
        have hhead_s : head = s := by rw [hdll.head_eq]; rfl
        have hs_pos : 1 ≤ s := (hdll.bounds s List.mem_cons_self).1
        have hs_lt : s < cap := (hdll.bounds s List.mem_cons_self).2
        have hne0 : ¬ (head == 0) = true := by simp [hhead_s]; wr_omega
        dsimp only [prv']
        rw [ite_eq_right hne0, hhead_s]
        exact hg_getD_set_self (by simp only [prv1, List.length_set]; wr_omega)
    | succ i =>
      have hi' : i + 1 < slots.length := by simp at hi; wr_omega
      have hne_h : h ≠ slots[i + 1] := fun heq => hh_not (heq ▸ List.getElem_mem hi')
      simp only [List.getElem_cons_succ, prv', prv1]
      split_ifs with h0
      · rw [hg_getD_set_ne hne_h]; exact hdll.step_prv i hi'
      · have hne_head : head ≠ slots[i + 1] := by
          rw [hdll.head_eq]
          cases slots with
          | nil => simp at hi'
          | cons s rest =>
            simp only [List.headD_cons]
            intro heq
            have h0_mem : s = (s :: rest)[0]'(by simp) := rfl
            have := (List.Nodup.getElem_inj_iff hdll.nodup).mp (h0_mem.symm.trans heq)
            wr_omega
        rw [hg_getD_set_ne hne_head, hg_getD_set_ne hne_h]
        exact hdll.step_prv i hi'

/-! ## `sbdInit`: allocate and initialize an empty `SBDState` in `O(1)` -/

/-- Initialize an empty `SBDState` (including its embedded `HGStore`) from a zeroed tank at `h`.
Arguments: `[capN, capTE, capA, capV, capE, capI, capVG, h]`. Returns `h + sbdSpace ...`. -/
wram_def sbdInit (hgInitP : ℕ) (capN, capTE, capA, capV, capE, capI, capVG, h) {
  hdrP := h + 23
  hgBase := hdrP + 5
  b0 := hgInitP(capV, capE, capI, hgBase)
  mem[hdrP] := 0
  mem[hdrP + 1] := 1
  mem[hdrP + 2] := 1
  mem[hdrP + 3] := 0
  mem[hdrP + 4] := 0
  mem[h] := hdrP
  mem[h + 1] := hgBase
  p := b0
  mem[h + 2] := p
  p := p + capN
  mem[h + 3] := p
  p := p + capN
  mem[h + 4] := p
  p := p + capN
  mem[h + 5] := p
  p := p + capN
  mem[h + 6] := p
  p := p + capN
  mem[h + 7] := p
  p := p + capN
  mem[h + 8] := p
  p := p + capN
  mem[h + 9] := p
  p := p + capTE
  mem[h + 10] := p
  p := p + capTE
  mem[h + 11] := p
  p := p + capTE
  twoTE := capTE + capTE
  mem[h + 12] := p
  p := p + twoTE
  mem[h + 13] := p
  p := p + twoTE
  mem[h + 14] := p
  p := p + twoTE
  mem[h + 15] := p
  p := p + twoTE
  mem[h + 16] := p
  p := p + twoTE
  mem[h + 17] := p
  p := p + twoTE
  mem[h + 18] := p
  p := p + capA
  mem[h + 19] := p
  p := p + capA
  mem[h + 20] := p
  p := p + capV
  mem[h + 21] := p
  p := p + capE
  mem[h + 22] := p
  p := p + capVG
  return p
}

def sbdInitSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (capN, capTE, capA, capV, capE, capI, capVG, rem) args =>
    ⨆ (h : ℕ),
      ⌜args = [capN, capTE, capA, capV, capE, capI, capVG, h] ∧
        1 ≤ capTE ∧ 1 ≤ capA ∧ 1 ≤ capI ∧
        h + sbdSpace capN capTE capA capV capE capI capVG < 2 ^ w ∧
        28 < 2 ^ w⌝ *
      Assn.tank h (sbdSpace capN capTE capA capV capE capI capVG + rem)
  post := fun (capN, capTE, capA, capV, capE, capI, capVG, rem) args r =>
    ⨆ (h : ℕ),
      ⌜args = [capN, capTE, capA, capV, capE, capI, capVG, h] ∧
        r = h + sbdSpace capN capTE capA capV capE capI capVG ∧
        (emptySBDState capN capTE capA capV capE capI capVG).StructValid⌝ *
      sbdAssn (mkSBDLayout h capN capTE capA capV capE capI capVG)
        (emptySBDState capN capTE capA capV capE capI capVG) *
      Assn.tank (h + sbdSpace capN capTE capA capV capE capI capVG) rem

private lemma sbdInit_tank_split (h capN capTE capA capV capE capI capVG rem : ℕ) :
    Assn.tank h (sbdSpace capN capTE capA capV capE capI capVG + rem) ≤
      Assn.list h (List.replicate 23 0) *
      Assn.list (h + 23) (List.replicate 5 0) *
      Assn.tank (h + 28) (hgSpace capV capE capI +
        (7 * capN + 3 * capTE + 12 * capTE + 2 * capA + capV + capE + capVG + rem)) * Assn.gc := by
  have hsp : sbdSpace capN capTE capA capV capE capI capVG + rem =
      28 + (hgSpace capV capE capI +
        (7 * capN + 3 * capTE + 12 * capTE + 2 * capA + capV + capE + capVG + rem)) := by
    unfold sbdSpace; wr_omega
  rw [hsp]
  calc Assn.tank h (28 + (hgSpace capV capE capI +
          (7 * capN + 3 * capTE + 12 * capTE + 2 * capA + capV + capE + capVG + rem)))
      ≤ Assn.list h (List.replicate 28 0) *
          Assn.tank (h + 28) (hgSpace capV capE capI +
            (7 * capN + 3 * capTE + 12 * capTE + 2 * capA + capV + capE + capVG + rem)) * Assn.gc :=
        Assn.tank_take h 28 _
    _ = _ := by
        have h28 : Assn.list h (List.replicate 28 0) =
            Assn.list h (List.replicate 23 0) * Assn.list (h + 23) (List.replicate 5 0) :=
          hg_list_replicate_split h 23 5
        rw [h28]

private lemma sbdInit_tail_split (h capN capTE capA capV capE capI capVG rem : ℕ) :
    let b0 := h + 28 + hgSpace capV capE capI
    let L := mkSBDLayout h capN capTE capA capV capE capI capVG
    Assn.tank b0 (7 * capN + 3 * capTE + 12 * capTE + 2 * capA + capV + capE + capVG + rem) ≤
      Assn.list L.nActiveP (List.replicate capN 0) *
      Assn.list L.nIsLeafP (List.replicate capN 0) *
      Assn.list L.nLeafEdgeP (List.replicate capN 0) *
      Assn.list L.nDegP (List.replicate capN 0) *
      Assn.list L.nSizeP (List.replicate capN 0) *
      Assn.list L.nParEdgeP (List.replicate capN 0) *
      Assn.list L.nEdgeHeadP (List.replicate capN 0) *
      Assn.list L.teActiveP (List.replicate capTE 0) *
      Assn.list L.teAdhHeadP (List.replicate capTE 0) *
      Assn.list L.teAdhLenP (List.replicate capTE 0) *
      Assn.list L.hNodeP (List.replicate (2 * capTE) 0) *
      Assn.list L.hOppP (List.replicate (2 * capTE) 0) *
      Assn.list L.hEdgeP (List.replicate (2 * capTE) 0) *
      Assn.list L.hPrevP (List.replicate (2 * capTE) 0) *
      Assn.list L.hNextP (List.replicate (2 * capTE) 0) *
      Assn.list L.hTorsoEP (List.replicate (2 * capTE) 0) *
      Assn.list L.aVertP (List.replicate capA 0) *
      Assn.list L.aNextP (List.replicate capA 0) *
      Assn.list L.vGlobP (List.replicate capV 0) *
      Assn.list L.eToHP (List.replicate capE 0) *
      Assn.list L.gMarkP (List.replicate capVG 0) *
      Assn.tank (b0 + 7 * capN + 15 * capTE + 2 * capA + capV + capE + capVG) rem * Assn.gc := by
  intro b0 L
  wr_set tot := 7 * capN + 15 * capTE + 2 * capA + capV + capE + capVG
  have h1 : 7 * capN + 3 * capTE + 12 * capTE + 2 * capA + capV + capE + capVG + rem =
      tot + rem := by dsimp only [tot]; wr_omega
  rw [h1]
  refine le_trans (Assn.tank_take b0 tot rem) ?_
  have htot : tot = capN + (capN + (capN + (capN + (capN + (capN + (capN +
      (capTE + (capTE + (capTE +
      (2 * capTE + (2 * capTE + (2 * capTE + (2 * capTE + (2 * capTE + (2 * capTE +
      (capA + (capA + (capV + (capE + capVG))))))))))))))))))) := by dsimp only [tot]; wr_omega
  have hb0_tank : b0 + tot = b0 + 7 * capN + 15 * capTE + 2 * capA + capV + capE + capVG := by
    dsimp only [tot]; wr_omega
  rw [hb0_tank, htot]
  repeat rw [hg_list_replicate_split]
  have e0 : h + 23 + 5 + hgSpace capV capE capI = b0 := rfl
  have e1 : b0 + capN + capN = b0 + 2 * capN := by wr_omega
  have e2 : b0 + 2 * capN + capN = b0 + 3 * capN := by wr_omega
  have e3 : b0 + 3 * capN + capN = b0 + 4 * capN := by wr_omega
  have e4 : b0 + 4 * capN + capN = b0 + 5 * capN := by wr_omega
  have e5 : b0 + 5 * capN + capN = b0 + 6 * capN := by wr_omega
  have e6 : b0 + 6 * capN + capN = b0 + 7 * capN := by wr_omega
  have e7 : b0 + 7 * capN + capTE + capTE = b0 + 7 * capN + 2 * capTE := by wr_omega
  have e8 : b0 + 7 * capN + 2 * capTE + capTE = b0 + 7 * capN + 3 * capTE := by wr_omega
  have e9 : b0 + 7 * capN + 3 * capTE + 2 * capTE = b0 + 7 * capN + 5 * capTE := by wr_omega
  have e10 : b0 + 7 * capN + 5 * capTE + 2 * capTE = b0 + 7 * capN + 7 * capTE := by wr_omega
  have e11 : b0 + 7 * capN + 7 * capTE + 2 * capTE = b0 + 7 * capN + 9 * capTE := by wr_omega
  have e12 : b0 + 7 * capN + 9 * capTE + 2 * capTE = b0 + 7 * capN + 11 * capTE := by wr_omega
  have e13 : b0 + 7 * capN + 11 * capTE + 2 * capTE = b0 + 7 * capN + 13 * capTE := by wr_omega
  have e14 : b0 + 7 * capN + 13 * capTE + 2 * capTE = b0 + 7 * capN + 15 * capTE := by wr_omega
  have e15 : b0 + 7 * capN + 15 * capTE + capA + capA = b0 + 7 * capN + 15 * capTE + 2 * capA := by wr_omega
  dsimp only [L, mkSBDLayout]
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15]
  exact le_of_eq (by ac_rfl)

set_option maxHeartbeats 600000 in
theorem sbdInit_meets {w : ℕ} {p : Program} {f hgInitP : ℕ}
    (hp : p.procs[f]? = some (sbdInit hgInitP))
    (hhg : Meets w p hgInitP ((hgInitSpec w).withCost fun _ _ => 180)) :
    Meets w p f ((sbdInitSpec w).withCost fun _ _ => 500) := by
  sep_enter ⟨capN, capTE, capA, capV, capE, capI, capVG, rem⟩ with hTE hA hI hsp hw28
  sep_apply (sbdInit_tank_split h capN capTE capA capV capE capI capVG rem)
  have h23 : Assn.list h (List.replicate 23 0) =
      (h ↦ 0) * (h + 1 ↦ 0) * (h + 2 ↦ 0) * (h + 3 ↦ 0) *
      (h + 4 ↦ 0) * (h + 5 ↦ 0) * (h + 6 ↦ 0) * (h + 7 ↦ 0) *
      (h + 8 ↦ 0) * (h + 9 ↦ 0) * (h + 10 ↦ 0) * (h + 11 ↦ 0) *
      (h + 12 ↦ 0) * (h + 13 ↦ 0) * (h + 14 ↦ 0) * (h + 15 ↦ 0) *
      (h + 16 ↦ 0) * (h + 17 ↦ 0) * (h + 18 ↦ 0) * (h + 19 ↦ 0) *
      (h + 20 ↦ 0) * (h + 21 ↦ 0) * (h + 22 ↦ 0) := by
    simp only [List.replicate_succ, List.replicate_zero, Assn.list_cons, Assn.list_nil, mul_one,
      mul_assoc]
  have h5 : Assn.list (h + 23) (List.replicate 5 0) =
      (h + 23 ↦ 0) * (h + 23 + 1 ↦ 0) * (h + 23 + 2 ↦ 0) * (h + 23 + 3 ↦ 0) * (h + 23 + 4 ↦ 0) := by
    simp only [List.replicate_succ, List.replicate_zero, Assn.list_cons, Assn.list_nil, mul_one,
      mul_assoc]
  sep_apply h23
  sep_apply h5
  have hhg_fit : h + 28 + hgSpace capV capE capI < 2 ^ w := by unfold sbdSpace at hsp; wr_omega
  have hw17 : 17 < 2 ^ w := by wr_omega
  sep_step; sep_step
  sep_step from (capV, capE, capI, 7 * capN + 3 * capTE + 12 * capTE + 2 * capA + capV + capE + capVG + rem)
  wr_set b0 := h + 23 + 5 + hgSpace capV capE capI
  sep_apply (sbdInit_tail_split h capN capTE capA capV capE capI capVG rem)
  have hsp_unfold : sbdSpace capN capTE capA capV capE capI capVG =
      28 + hgSpace capV capE capI + 7 * capN + 15 * capTE + 2 * capA + capV + capE + capVG := by
    unfold sbdSpace; wr_omega
  -- Step through the 55 straight-line stores and additions, keeping `L` and `S₀` folded at the end.
  repeat sep_step
  · wr_set L := mkSBDLayout h capN capTE capA capV capE capI capVG
    wr_set S₀ := emptySBDState capN capTE capA capV capE capI capVG
    have ha0 : L.hdrP = h + 23 := rfl
    have ha1 : L.hgL.descP = h + 23 + 5 := rfl
    have ha2 : L.nActiveP = b0 := rfl
    have ha3 : L.nIsLeafP = b0 + capN := rfl
    have ha4 : L.nLeafEdgeP = b0 + capN + capN := by dsimp only [L, mkSBDLayout, b0]; wr_omega
    have ha5 : L.nDegP = b0 + capN + capN + capN := by dsimp only [L, mkSBDLayout, b0]; wr_omega
    have ha6 : L.nSizeP = b0 + capN + capN + capN + capN := by dsimp only [L, mkSBDLayout, b0]; wr_omega
    have ha7 : L.nParEdgeP = b0 + capN + capN + capN + capN + capN := by dsimp only [L, mkSBDLayout, b0]; wr_omega
    have ha8 : L.nEdgeHeadP = b0 + capN + capN + capN + capN + capN + capN := by dsimp only [L, mkSBDLayout, b0]; wr_omega
    have ha9 : L.teActiveP = b0 + capN + capN + capN + capN + capN + capN + capN := by dsimp only [L, mkSBDLayout, b0]; wr_omega
    have ha10 : L.teAdhHeadP = b0 + capN + capN + capN + capN + capN + capN + capN + capTE := by dsimp only [L, mkSBDLayout, b0]; wr_omega
    have ha11 : L.teAdhLenP = b0 + capN + capN + capN + capN + capN + capN + capN + capTE + capTE := by dsimp only [L, mkSBDLayout, b0]; wr_omega
    have ha12 : L.hNodeP = b0 + capN + capN + capN + capN + capN + capN + capN + capTE + capTE + capTE := by dsimp only [L, mkSBDLayout, b0]; wr_omega
    have ha13 : L.hOppP = b0 + capN + capN + capN + capN + capN + capN + capN + capTE + capTE + capTE + (capTE + capTE) := by dsimp only [L, mkSBDLayout, b0]; wr_omega
    have ha14 : L.hEdgeP = b0 + capN + capN + capN + capN + capN + capN + capN + capTE + capTE + capTE + (capTE + capTE) + (capTE + capTE) := by dsimp only [L, mkSBDLayout, b0]; wr_omega
    have ha15 : L.hPrevP = b0 + capN + capN + capN + capN + capN + capN + capN + capTE + capTE + capTE + (capTE + capTE) + (capTE + capTE) + (capTE + capTE) := by dsimp only [L, mkSBDLayout, b0]; wr_omega
    have ha16 : L.hNextP = b0 + capN + capN + capN + capN + capN + capN + capN + capTE + capTE + capTE + (capTE + capTE) + (capTE + capTE) + (capTE + capTE) + (capTE + capTE) := by dsimp only [L, mkSBDLayout, b0]; wr_omega
    have ha17 : L.hTorsoEP = b0 + capN + capN + capN + capN + capN + capN + capN + capTE + capTE + capTE + (capTE + capTE) + (capTE + capTE) + (capTE + capTE) + (capTE + capTE) + (capTE + capTE) := by dsimp only [L, mkSBDLayout, b0]; wr_omega
    have ha18 : L.aVertP = b0 + capN + capN + capN + capN + capN + capN + capN + capTE + capTE + capTE + (capTE + capTE) + (capTE + capTE) + (capTE + capTE) + (capTE + capTE) + (capTE + capTE) + (capTE + capTE) := by dsimp only [L, mkSBDLayout, b0]; wr_omega
    have ha19 : L.aNextP = b0 + capN + capN + capN + capN + capN + capN + capN + capTE + capTE + capTE + (capTE + capTE) + (capTE + capTE) + (capTE + capTE) + (capTE + capTE) + (capTE + capTE) + (capTE + capTE) + capA := by dsimp only [L, mkSBDLayout, b0]; wr_omega
    have ha20 : L.vGlobP = b0 + capN + capN + capN + capN + capN + capN + capN + capTE + capTE + capTE + (capTE + capTE) + (capTE + capTE) + (capTE + capTE) + (capTE + capTE) + (capTE + capTE) + (capTE + capTE) + capA + capA := by dsimp only [L, mkSBDLayout, b0]; wr_omega
    have ha21 : L.eToHP = b0 + capN + capN + capN + capN + capN + capN + capN + capTE + capTE + capTE + (capTE + capTE) + (capTE + capTE) + (capTE + capTE) + (capTE + capTE) + (capTE + capTE) + (capTE + capTE) + capA + capA + capV := by dsimp only [L, mkSBDLayout, b0]; wr_omega
    have ha22 : L.gMarkP = b0 + capN + capN + capN + capN + capN + capN + capN + capTE + capTE + capTE + (capTE + capTE) + (capTE + capTE) + (capTE + capTE) + (capTE + capTE) + (capTE + capTE) + (capTE + capTE) + capA + capA + capV + capE := by dsimp only [L, mkSBDLayout, b0]; wr_omega
    have hhgL : L.hgL = mkHGLayout (h + 23 + 5) capV capE capI := rfl
    have hdescP : L.descP = h := rfl
    subst_vars
    rw [sbdAssn_unfold, sbdNodeAssn_unfold, sbdEdgeAssn_unfold, sbdAdhAssn_unfold,
      sbdArenaAssn_unfold, SBDLayout.descList, sbd_list_23, sbd_list_five, hdescP,
      ha0, ha1, hhgL, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15,
      ha16, ha17, ha18, ha19, ha20, ha21, ha22]
    dsimp only [S₀, emptySBDState, b0]
    have hcr : (0 : ℤ) ≤ ↑500 - 10 - ↑180 - 285 := by wr_omega
    exact le_trans (le_of_eq (by ac_rfl))
      (Assn.mul_le_mul_of_le le_rfl (Assn.NoDebt.le_gc (Assn.noDebt_credits hcr)))
  · refine ⟨by simp [emptySBDState], by simp [emptySBDState], by simp [emptySBDState],
      by simp [emptySBDState], by simp [emptySBDState], by simp [emptySBDState],
      by simp [emptySBDState], by simp [emptySBDState], by simp [emptySBDState],
      by simp [emptySBDState], by simp [emptySBDState], by simp [emptySBDState],
      by simp [emptySBDState], by simp [emptySBDState], by simp [emptySBDState],
      by simp [emptySBDState], by simp [emptySBDState], by simp [emptySBDState],
      by simp [emptySBDState, emptyHGState], by simp [emptySBDState, emptyHGState],
      by simp [emptySBDState],
      Nat.zero_le _, le_refl _, hTE, le_refl _, hA, Nat.zero_le _,
      emptyHGState_valid hI, rfl⟩

/-! ## `O(1)` half-edge DLL operations (`sbdUnlinkHalf`, `sbdLinkHalf`) -/

/-- Unlink half-edge `h` from its owner node `t = hNode[h]`'s DLL in `O(1)`.
Arguments: `[nEdgeHeadP, hNodeP, hPrevP, hNextP, h]`. Returns `t`. -/
wram_def sbdUnlinkHalf (nEdgeHeadP, hNodeP, hPrevP, hNextP, h) {
  t := mem[hNodeP + h]
  prv := mem[hPrevP + h]
  nxt := mem[hNextP + h]
  if 0 < prv {
    mem[hNextP + prv] := nxt
  } else {
    mem[nEdgeHeadP + t] := nxt
  }
  if 0 < nxt {
    mem[hPrevP + nxt] := prv
  }
  mem[hPrevP + h] := 0
  mem[hNextP + h] := 0
  return t
}

def sbdUnlinkHalfSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (nEdgeHead, hNode, hPrev, hNext, capH, h, slots) args =>
    ⨆ (ehP : ℕ) (hnP : ℕ) (hpP : ℕ) (hxP : ℕ),
      let t := hNode.getD h 0
      ⌜args = [ehP, hnP, hpP, hxP, h] ∧
        h < hNode.length ∧ t < nEdgeHead.length ∧
        capH ≤ hPrev.length ∧ capH ≤ hNext.length ∧
        ValidDLL (nEdgeHead.getD t 0) hPrev hNext capH slots ∧
        h ∈ slots ∧
        ehP + nEdgeHead.length < 2 ^ w ∧ hnP + hNode.length < 2 ^ w ∧
        hpP + hPrev.length < 2 ^ w ∧ hxP + hNext.length < 2 ^ w⌝ *
      Assn.list ehP nEdgeHead * Assn.list hnP hNode *
      Assn.list hpP hPrev * Assn.list hxP hNext
  post := fun (nEdgeHead, hNode, hPrev, hNext, capH, h, slots) args r =>
    ⨆ (ehP : ℕ) (hnP : ℕ) (hpP : ℕ) (hxP : ℕ)
      (nEdgeHead' : List ℕ) (hPrev' : List ℕ) (hNext' : List ℕ),
      let t := hNode.getD h 0
      ⌜args = [ehP, hnP, hpP, hxP, h] ∧ r = t ∧
        nEdgeHead'.length = nEdgeHead.length ∧
        hPrev'.length = hPrev.length ∧ hNext'.length = hNext.length ∧
        ValidDLL (nEdgeHead'.getD t 0) hPrev' hNext' capH (slots.erase h) ∧
        (∀ t' ≠ t, nEdgeHead'.getD t' 0 = nEdgeHead.getD t' 0) ∧
        (∀ x, x ∉ slots → hPrev'.getD x 0 = hPrev.getD x 0 ∧ hNext'.getD x 0 = hNext.getD x 0) ∧
        hPrev'.getD h 0 = 0 ∧ hNext'.getD h 0 = 0⌝ *
      Assn.list ehP nEdgeHead' * Assn.list hnP hNode *
      Assn.list hpP hPrev' * Assn.list hxP hNext'

/-- Pure DLL erase lemma (reusing the exact structural logic of `hgUnlinkSlot`). -/
private lemma validDLL_unlink {head cap h : ℕ} {prv nxt slots : List ℕ}
    (hdll : ValidDLL head prv nxt cap slots) (hh : h ∈ slots)
    (hprv_len : cap ≤ prv.length) (hnxt_len : cap ≤ nxt.length) :
    let p := prv.getD h 0
    let nx := nxt.getD h 0
    let head' := if 0 < p then head else nx
    let nxt1 := if 0 < p then nxt.set p nx else nxt
    let prv1 := if 0 < nx then prv.set nx p else prv
    let prv' := prv1.set h 0
    let nxt' := nxt1.set h 0
    ValidDLL head' prv' nxt' cap (slots.erase h) ∧
    (∀ x, x ∉ slots → prv'.getD x 0 = prv.getD x 0 ∧ nxt'.getD x 0 = nxt.getD x 0) ∧
    prv'.getD h 0 = 0 ∧ nxt'.getD h 0 = 0 := by
  intro p nx head' nxt1 prv1 prv' nxt'
  obtain ⟨k, hk, hsk⟩ := List.getElem_of_mem hh
  have hh_lt : h < cap := (hdll.bounds h hh).2
  have hh_pos : 1 ≤ h := (hdll.bounds h hh).1
  have hp_eq : p = if hk0 : k = 0 then 0 else slots[k - 1]'(by wr_omega) := by
    split_ifs with hk0
    · subst hk0; dsimp only [p]
      have hne : slots ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
      rw [← hsk, ← List.head_eq_getElem_zero hne]; exact hdll.first_prv hne
    · dsimp only [p]; rw [← hsk]
      have h1 : (k - 1) + 1 = k := by wr_omega
      have := hdll.step_prv (k - 1) (by wr_omega)
      simpa [h1] using this
  have hnx_eq : nx = if hk1 : k + 1 = slots.length then 0 else slots[k + 1]'(by wr_omega) := by
    split_ifs with hk1
    · dsimp only [nx]
      have hne : slots ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
      have hlast : slots.getLast hne = slots[k]'hk := by
        rw [List.getLast_eq_getElem]; congr 1; wr_omega
      rw [← hsk, ← hlast]; exact hdll.last_zero hne
    · dsimp only [nx]; rw [← hsk]; exact hdll.step k (by wr_omega)
  have herase : slots.erase h = slots.take k ++ slots.drop (k + 1) := by
    have hsplit : slots = slots.take k ++ h :: slots.drop (k + 1) := by
      conv_lhs => rw [← List.take_append_drop k slots, List.drop_eq_getElem_cons hk, hsk]
    have hnd := hdll.nodup
    rw [hsplit] at hnd
    have hnot : h ∉ slots.take k := fun hm => by
      have := (List.nodup_append.mp hnd).2.2 h hm h List.mem_cons_self
      exact this rfl
    conv_lhs => rw [hsplit]
    rw [List.erase_append_right _ hnot, List.erase_cons_head]
  have hp_mem : 0 < p → p ∈ slots := fun hpos => by
    rw [hp_eq] at hpos ⊢
    split_ifs at hpos ⊢ with hk0
    · wr_omega
    · exact List.getElem_mem (by wr_omega)
  have hnx_mem : 0 < nx → nx ∈ slots := fun hpos => by
    rw [hnx_eq] at hpos ⊢
    split_ifs at hpos ⊢ with hk1
    · wr_omega
    · exact List.getElem_mem (by wr_omega)
  have hp_ne_h : p ≠ h := fun heq => by
    rw [hp_eq] at heq
    split_ifs at heq with hk0
    · wr_omega
    · have := (List.Nodup.getElem_inj_iff hdll.nodup).mp (heq.trans hsk.symm); wr_omega
  have hnx_ne_h : nx ≠ h := fun heq => by
    rw [hnx_eq] at heq
    split_ifs at heq with hk1
    · wr_omega
    · have := (List.Nodup.getElem_inj_iff hdll.nodup).mp (heq.trans hsk.symm); wr_omega
  have hprv'_h : prv'.getD h 0 = 0 := by
    dsimp only [prv']; exact hg_getD_set_self (by dsimp only [prv1]; split_ifs <;> (try simp only [List.length_set]) <;> wr_omega)
  have hnxt'_h : nxt'.getD h 0 = 0 := by
    dsimp only [nxt']; exact hg_getD_set_self (by dsimp only [nxt1]; split_ifs <;> (try simp only [List.length_set]) <;> wr_omega)
  have hout : ∀ x, x ∉ slots → prv'.getD x 0 = prv.getD x 0 ∧ nxt'.getD x 0 = nxt.getD x 0 := by
    intro x hx
    have hxh : h ≠ x := fun heq => hx (heq ▸ hh)
    constructor
    · dsimp only [prv', prv1]
      rw [hg_getD_set_ne hxh]
      split_ifs with hpos
      · exact hg_getD_set_ne (fun heq => hx (heq ▸ hnx_mem hpos))
      · rfl
    · dsimp only [nxt', nxt1]
      rw [hg_getD_set_ne hxh]
      split_ifs with hpos
      · exact hg_getD_set_ne (fun heq => hx (heq ▸ hp_mem hpos))
      · rfl
  refine ⟨⟨⟨hdll.nodup.erase h, fun x hx => hdll.bounds x (List.mem_of_mem_erase hx), ?_, ?_, ?_⟩, ?_, ?_⟩,
    hout, hprv'_h, hnxt'_h⟩
  · -- head_eq
    rw [herase]; dsimp only [head']
    by_cases hk0 : k = 0
    · have hp0 : p = 0 := by rw [hp_eq, dite_eq_left hk0]
      rw [ite_eq_right (by wr_omega : ¬ 0 < p), hk0, List.take_zero, List.nil_append, hnx_eq]
      split_ifs with hk1
      · rw [List.drop_of_length_le (by wr_omega)]; rfl
      · rw [List.drop_eq_getElem_cons (by wr_omega)]; subst hk0; simp [List.getElem?_eq_getElem (by wr_omega : 1 < slots.length)]
    · have hppos : 0 < p := by
        rw [hp_eq, dite_eq_right hk0]; exact (hdll.bounds _ (List.getElem_mem (by wr_omega))).1
      rw [ite_eq_left hppos, hdll.head_eq]
      cases slots with
      | nil => simp at hk
      | cons s rest =>
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        simp [List.take_succ_cons]
  · -- step
    intro i hi
    have hlen_er : (slots.erase h).length = slots.length - 1 := by
      rw [herase, List.length_append, List.length_take, List.length_drop]; wr_omega
    have hget_er : ∀ (j : ℕ) (hj : j < (slots.erase h).length),
        (slots.erase h)[j]'hj = if j < k then slots[j]'(by wr_omega) else slots[j + 1]'(by wr_omega) := by
      intro j hj
      have hj' : j < (slots.take k ++ slots.drop (k + 1)).length := by rwa [← herase]
      calc (slots.erase h)[j]'hj = (slots.take k ++ slots.drop (k + 1))[j]'hj' := by
            simp only [herase]
        _ = _ := by
          split_ifs with hjk
          · rw [List.getElem_append_left (by rw [List.length_take]; wr_omega), List.getElem_take]
          · rw [List.getElem_append_right (by rw [List.length_take]; wr_omega), List.getElem_drop]
            congr 1; rw [List.length_take]; wr_omega
    rw [hget_er i (by wr_omega), hget_er (i + 1) hi]
    have hne_h_i : ∀ (m : ℕ) (hm : m < slots.length), m ≠ k → h ≠ slots[m]'hm := fun m hm hmk heq =>
      hmk ((List.Nodup.getElem_inj_iff hdll.nodup).mp (heq.symm.trans hsk.symm))
    by_cases hik : i + 1 < k
    · rw [ite_eq_left (by wr_omega : i < k), ite_eq_left hik]
      dsimp only [nxt', nxt1]
      rw [hg_getD_set_ne (hne_h_i i (by wr_omega) (by wr_omega))]
      split_ifs with hppos
      · have hp_ne_i : p ≠ slots[i]'(by wr_omega) := by
          rw [hp_eq]; split_ifs with hk0
          · wr_omega
          · intro heq; have := (List.Nodup.getElem_inj_iff hdll.nodup).mp heq; wr_omega
        rw [hg_getD_set_ne hp_ne_i]; exact hdll.step i (by wr_omega)
      · exact hdll.step i (by wr_omega)
    · by_cases hik_eq : i + 1 = k
      · rw [ite_eq_left (by wr_omega : i < k), ite_eq_right (by wr_omega : ¬ i + 1 < k)]
        have hp_i : p = slots[i]'(by wr_omega) := by
          rw [hp_eq, dite_eq_right (by wr_omega : k ≠ 0)]; congr 1; wr_omega
        have hppos : 0 < p := by rw [hp_i]; exact (hdll.bounds _ (List.getElem_mem (by wr_omega))).1
        have hnx_i : nx = slots[i + 1 + 1]'(by wr_omega) := by
          rw [hnx_eq, dite_eq_right (by wr_omega : k + 1 ≠ slots.length)]; congr 1; wr_omega
        dsimp only [nxt', nxt1]
        rw [hg_getD_set_ne (hne_h_i i (by wr_omega) (by wr_omega)), ite_eq_left hppos, ← hp_i,
          hg_getD_set_self (lt_of_lt_of_le (hdll.bounds p (hp_mem hppos)).2 hnxt_len), hnx_i]
      · rw [ite_eq_right (by wr_omega : ¬ i < k), ite_eq_right (by wr_omega : ¬ i + 1 < k)]
        dsimp only [nxt', nxt1]
        rw [hg_getD_set_ne (hne_h_i (i + 1) (by wr_omega) (by wr_omega))]
        split_ifs with hppos
        · have hp_ne : p ≠ slots[i + 1]'(by wr_omega) := by
            rw [hp_eq] at hppos ⊢; split_ifs at hppos ⊢ with hk0
            · wr_omega
            · intro heq; have := (List.Nodup.getElem_inj_iff hdll.nodup).mp heq; wr_omega
          rw [hg_getD_set_ne hp_ne]; exact hdll.step (i + 1) (by wr_omega)
        · exact hdll.step (i + 1) (by wr_omega)
  · -- last_zero
    intro hne_er
    have hlen_er : (slots.erase h).length = slots.length - 1 := by
      rw [herase, List.length_append, List.length_take, List.length_drop]; wr_omega
    have hpos_er : 0 < (slots.erase h).length := List.length_pos_of_ne_nil hne_er
    have hlast_eq : (slots.erase h).getLast hne_er =
        if hk1 : k + 1 = slots.length then slots[k - 1]'(by wr_omega) else slots[slots.length - 1]'(by wr_omega) := by
      rw [List.getLast_eq_getElem]
      have hidx : (slots.erase h).length - 1 < (slots.take k ++ slots.drop (k + 1)).length := by
        rw [← herase]; wr_omega
      calc (slots.erase h)[(slots.erase h).length - 1]'(by wr_omega)
          = (slots.take k ++ slots.drop (k + 1))[(slots.erase h).length - 1]'hidx := by simp only [herase]
        _ = _ := by
          split_ifs with hk1
          · rw [List.getElem_append_left (by rw [List.length_take]; wr_omega), List.getElem_take]
            congr 1; wr_omega
          · rw [List.getElem_append_right (by rw [List.length_take]; wr_omega), List.getElem_drop]
            congr 1; rw [List.length_take]; wr_omega
    rw [hlast_eq]
    split_ifs with hk1
    · have hk0 : k ≠ 0 := by wr_omega
      have hp_last : p = slots[k - 1]'(by wr_omega) := by rw [hp_eq, dite_eq_right hk0]
      have hnx0 : nx = 0 := by rw [hnx_eq, dite_eq_left hk1]
      have hppos : 0 < p := by rw [hp_last]; exact (hdll.bounds _ (List.getElem_mem (by wr_omega))).1
      dsimp only [nxt', nxt1]
      rw [← hp_last, hg_getD_set_ne hp_ne_h.symm, ite_eq_left hppos,
        hg_getD_set_self (lt_of_lt_of_le (hdll.bounds p (hp_mem hppos)).2 hnxt_len), hnx0]
    · have hne_h_last : h ≠ slots[slots.length - 1]'(by wr_omega) := fun heq => by
        have := (List.Nodup.getElem_inj_iff hdll.nodup).mp (heq.symm.trans hsk.symm); wr_omega
      dsimp only [nxt', nxt1]
      rw [hg_getD_set_ne hne_h_last]
      split_ifs with hppos
      · have hp_ne_last : p ≠ slots[slots.length - 1]'(by wr_omega) := by
          rw [hp_eq] at hppos ⊢; split_ifs at hppos ⊢ with hk0
          · wr_omega
          · intro heq; have := (List.Nodup.getElem_inj_iff hdll.nodup).mp heq; wr_omega
        rw [hg_getD_set_ne hp_ne_last]
        have hne_s : slots ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
        rw [← List.getLast_eq_getElem hne_s]; exact hdll.last_zero hne_s
      · have hne_s : slots ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
        rw [← List.getLast_eq_getElem hne_s]; exact hdll.last_zero hne_s
  · -- first_prv
    intro hne_er
    have hlen_er : (slots.erase h).length = slots.length - 1 := by
      rw [herase, List.length_append, List.length_take, List.length_drop]; wr_omega
    have hpos_er : 0 < (slots.erase h).length := List.length_pos_of_ne_nil hne_er
    have hhead_eq : (slots.erase h).head hne_er =
        if hk0 : k = 0 then slots[1]'(by wr_omega) else slots[0]'(by wr_omega) := by
      rw [List.head_eq_getElem_zero]
      have hidx : 0 < (slots.take k ++ slots.drop (k + 1)).length := by rw [← herase]; wr_omega
      calc (slots.erase h)[0]'hpos_er = (slots.take k ++ slots.drop (k + 1))[0]'hidx := by simp only [herase]
        _ = _ := by
          split_ifs with hk0
          · rw [List.getElem_append_right (by rw [List.length_take]; wr_omega), List.getElem_drop]
            congr 1; rw [List.length_take]; wr_omega
          · rw [List.getElem_append_left (by rw [List.length_take]; wr_omega), List.getElem_take]
    rw [hhead_eq]
    split_ifs with hk0
    · have hp0 : p = 0 := by rw [hp_eq, dite_eq_left hk0]
      have hnx1 : nx = slots[1]'(by wr_omega) := by rw [hnx_eq, dite_eq_right (by wr_omega)]; congr 1; wr_omega
      have hnxpos : 0 < nx := by rw [hnx1]; exact (hdll.bounds _ (List.getElem_mem (by wr_omega))).1
      dsimp only [prv', prv1]
      rw [← hnx1, hg_getD_set_ne hnx_ne_h.symm, ite_eq_left hnxpos,
        hg_getD_set_self (lt_of_lt_of_le (hdll.bounds nx (hnx_mem hnxpos)).2 hprv_len), hp0]
    · have hne_h0 : h ≠ slots[0]'(by wr_omega) := fun heq => by
        have := (List.Nodup.getElem_inj_iff hdll.nodup).mp (heq.symm.trans hsk.symm); wr_omega
      dsimp only [prv', prv1]
      rw [hg_getD_set_ne hne_h0]
      split_ifs with hnxpos
      · have hnx_ne0 : nx ≠ slots[0]'(by wr_omega) := by
          rw [hnx_eq] at hnxpos ⊢; split_ifs at hnxpos ⊢ with hk1
          · wr_omega
          · intro heq; have := (List.Nodup.getElem_inj_iff hdll.nodup).mp heq; wr_omega
        rw [hg_getD_set_ne hnx_ne0]
        have hne_s : slots ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
        rw [← List.head_eq_getElem_zero hne_s]; exact hdll.first_prv hne_s
      · have hne_s : slots ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
        rw [← List.head_eq_getElem_zero hne_s]; exact hdll.first_prv hne_s
  · -- step_prv
    intro i hi
    have hlen_er : (slots.erase h).length = slots.length - 1 := by
      rw [herase, List.length_append, List.length_take, List.length_drop]; wr_omega
    have hget_er : ∀ (j : ℕ) (hj : j < (slots.erase h).length),
        (slots.erase h)[j]'hj = if j < k then slots[j]'(by wr_omega) else slots[j + 1]'(by wr_omega) := by
      intro j hj
      have hj' : j < (slots.take k ++ slots.drop (k + 1)).length := by rwa [← herase]
      calc (slots.erase h)[j]'hj = (slots.take k ++ slots.drop (k + 1))[j]'hj' := by
            simp only [herase]
        _ = _ := by
          split_ifs with hjk
          · rw [List.getElem_append_left (by rw [List.length_take]; wr_omega), List.getElem_take]
          · rw [List.getElem_append_right (by rw [List.length_take]; wr_omega), List.getElem_drop]
            congr 1; rw [List.length_take]; wr_omega
    rw [hget_er i (by wr_omega), hget_er (i + 1) hi]
    have hne_h_i : ∀ (m : ℕ) (hm : m < slots.length), m ≠ k → h ≠ slots[m]'hm := fun m hm hmk heq =>
      hmk ((List.Nodup.getElem_inj_iff hdll.nodup).mp (heq.symm.trans hsk.symm))
    by_cases hik : i + 1 < k
    · rw [ite_eq_left (by wr_omega : i < k), ite_eq_left hik]
      dsimp only [prv', prv1]
      rw [hg_getD_set_ne (hne_h_i (i + 1) (by wr_omega) (by wr_omega))]
      split_ifs with hnxpos
      · have hnx_ne : nx ≠ slots[i + 1]'(by wr_omega) := by
          rw [hnx_eq] at hnxpos ⊢; split_ifs at hnxpos ⊢ with hk1
          · wr_omega
          · intro heq; have := (List.Nodup.getElem_inj_iff hdll.nodup).mp heq; wr_omega
        rw [hg_getD_set_ne hnx_ne]; exact hdll.step_prv i (by wr_omega)
      · exact hdll.step_prv i (by wr_omega)
    · by_cases hik_eq : i + 1 = k
      · rw [ite_eq_left (by wr_omega : i < k), ite_eq_right (by wr_omega : ¬ i + 1 < k)]
        have hp_i : p = slots[i]'(by wr_omega) := by
          rw [hp_eq, dite_eq_right (by wr_omega : k ≠ 0)]; congr 1; wr_omega
        have hnx_i : nx = slots[i + 1 + 1]'(by wr_omega) := by
          rw [hnx_eq, dite_eq_right (by wr_omega : k + 1 ≠ slots.length)]; congr 1; wr_omega
        have hnxpos : 0 < nx := by rw [hnx_i]; exact (hdll.bounds _ (List.getElem_mem (by wr_omega))).1
        dsimp only [prv', prv1]
        rw [hg_getD_set_ne (hne_h_i (i + 1 + 1) (by wr_omega) (by wr_omega)), ite_eq_left hnxpos, ← hnx_i,
          hg_getD_set_self (lt_of_lt_of_le (hdll.bounds nx (hnx_mem hnxpos)).2 hprv_len), hp_i]
      · rw [ite_eq_right (by wr_omega : ¬ i < k), ite_eq_right (by wr_omega : ¬ i + 1 < k)]
        dsimp only [prv', prv1]
        rw [hg_getD_set_ne (hne_h_i (i + 1 + 1) (by wr_omega) (by wr_omega))]
        split_ifs with hnxpos
        · have hnx_ne : nx ≠ slots[i + 1 + 1]'(by wr_omega) := by
            rw [hnx_eq] at hnxpos ⊢; split_ifs at hnxpos ⊢ with hk1
            · wr_omega
            · intro heq; have := (List.Nodup.getElem_inj_iff hdll.nodup).mp heq; wr_omega
          rw [hg_getD_set_ne hnx_ne]; exact hdll.step_prv (i + 1) (by wr_omega)
        · exact hdll.step_prv (i + 1) (by wr_omega)

theorem sbdUnlinkHalf_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some sbdUnlinkHalf) :
    Meets w p f ((sbdUnlinkHalfSpec w).withCost fun _ _ => 120) := by
  sep_enter ⟨nEdgeHead, hNode, hPrev, hNext, capH, h, slots⟩
    with hh_lt ht_lt hpl hnl hdll hh_mem heh hhn hhp hhx
  have hh_cap : h < capH := (hdll.bounds h hh_mem).2
  have hh_p : h < hPrev.length := lt_of_lt_of_le hh_cap hpl
  have hh_n : h < hNext.length := lt_of_lt_of_le hh_cap hnl
  have ht_g : hNode.getD h 0 = hNode[h]'hh_lt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hh_lt]; rfl
  have hp_g : hPrev.getD h 0 = hPrev[h]'hh_p := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hh_p]; rfl
  have hn_g : hNext.getD h 0 = hNext[h]'hh_n := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hh_n]; rfl
  wr_set prv := hPrev.getD h 0
  wr_set nxt := hNext.getD h 0
  have hprv_lt : 0 < prv → prv < capH := fun hpos => by
    obtain ⟨k, hk, hsk⟩ := List.getElem_of_mem hh_mem
    cases k with
    | zero =>
      have hne := List.ne_nil_of_length_pos (by wr_omega : 0 < slots.length)
      have h0 : hPrev.getD (slots[0]'hk) 0 = 0 := by
        rw [← List.head_eq_getElem_zero hne]; exact hdll.first_prv hne
      rw [hsk] at h0; dsimp only [prv] at hpos; wr_omega
    | succ k' =>
      have hpr := hdll.step_prv k' hk
      rw [hsk] at hpr
      have : prv = slots[k']'(by wr_omega) := hpr
      rw [this]; exact (hdll.bounds _ (List.getElem_mem (by wr_omega))).2
  have hnxt_lt : 0 < nxt → nxt < capH := fun hpos => by
    obtain ⟨k, hk, hsk⟩ := List.getElem_of_mem hh_mem
    by_cases hk1 : k + 1 = slots.length
    · have hne := List.ne_nil_of_length_pos (by wr_omega : 0 < slots.length)
      have hlast : slots.getLast hne = slots[k]'hk := by rw [List.getLast_eq_getElem]; congr 1; wr_omega
      have h0 := hdll.last_zero hne
      rw [hlast, hsk] at h0; dsimp only [nxt] at hpos; wr_omega
    · have hnx := hdll.step k (by wr_omega)
      rw [hsk] at hnx
      have : nxt = slots[k + 1]'(by wr_omega) := hnx
      rw [this]; exact (hdll.bounds _ (List.getElem_mem (by wr_omega))).2
  have hunl := validDLL_unlink hdll hh_mem hpl hnl
  sep_step; sep_step; sep_step
  rw [← ht_g, ← hp_g, ← hn_g]
  sep_step
  · -- `0 < prv`
    have hprv_n : prv < hNext.length := lt_of_lt_of_le (hprv_lt hcond) hnl
    have hc1 : 0 < hPrev.getD h 0 := hcond
    sep_step; sep_step
    · -- `0 < nxt`
      have hnxt_p : nxt < hPrev.length := lt_of_lt_of_le (hnxt_lt hcond_1) hpl
      have hc2 : 0 < hNext.getD h 0 := hcond_1
      have hu1 : ValidDLL (nEdgeHead.getD (hNode.getD h 0) 0) ((hPrev.set nxt prv).set h 0)
          ((hNext.set prv nxt).set h 0) capH (slots.erase h) := by
        have h1 : ValidDLL (if 0 < hPrev.getD h 0 then nEdgeHead.getD (hNode.getD h 0) 0 else hNext.getD h 0)
            ((if 0 < hNext.getD h 0 then hPrev.set (hNext.getD h 0) (hPrev.getD h 0) else hPrev).set h 0)
            ((if 0 < hPrev.getD h 0 then hNext.set (hPrev.getD h 0) (hNext.getD h 0) else hNext).set h 0)
            capH (slots.erase h) := hunl.1
        simp only [ite_eq_left hc1, ite_eq_left hc2] at h1; exact h1
      have hu2 : ∀ x ∉ slots, ((hPrev.set nxt prv).set h 0).getD x 0 = hPrev.getD x 0 ∧
          ((hNext.set prv nxt).set h 0).getD x 0 = hNext.getD x 0 := by
        intro x hx
        have h2 : ((if 0 < hNext.getD h 0 then hPrev.set (hNext.getD h 0) (hPrev.getD h 0) else hPrev).set h 0).getD x 0 =
            hPrev.getD x 0 ∧
            ((if 0 < hPrev.getD h 0 then hNext.set (hPrev.getD h 0) (hNext.getD h 0) else hNext).set h 0).getD x 0 =
            hNext.getD x 0 := hunl.2.1 x hx
        simp only [ite_eq_left hc1, ite_eq_left hc2] at h2; exact h2
      sep_run
    · -- `¬ 0 < nxt`
      have hnc2 : ¬ 0 < hNext.getD h 0 := by dsimp only [nxt] at hcond_1; wr_omega
      have hu1 : ValidDLL (nEdgeHead.getD (hNode.getD h 0) 0) (hPrev.set h 0)
          ((hNext.set prv nxt).set h 0) capH (slots.erase h) := by
        have h1 : ValidDLL (if 0 < hPrev.getD h 0 then nEdgeHead.getD (hNode.getD h 0) 0 else hNext.getD h 0)
            ((if 0 < hNext.getD h 0 then hPrev.set (hNext.getD h 0) (hPrev.getD h 0) else hPrev).set h 0)
            ((if 0 < hPrev.getD h 0 then hNext.set (hPrev.getD h 0) (hNext.getD h 0) else hNext).set h 0)
            capH (slots.erase h) := hunl.1
        simp only [ite_eq_left hc1, ite_eq_right hnc2] at h1; exact h1
      have hu2 : ∀ x ∉ slots, (hPrev.set h 0).getD x 0 = hPrev.getD x 0 ∧
          ((hNext.set prv nxt).set h 0).getD x 0 = hNext.getD x 0 := by
        intro x hx
        have h2 : ((if 0 < hNext.getD h 0 then hPrev.set (hNext.getD h 0) (hPrev.getD h 0) else hPrev).set h 0).getD x 0 =
            hPrev.getD x 0 ∧
            ((if 0 < hPrev.getD h 0 then hNext.set (hPrev.getD h 0) (hNext.getD h 0) else hNext).set h 0).getD x 0 =
            hNext.getD x 0 := hunl.2.1 x hx
        simp only [ite_eq_left hc1, ite_eq_right hnc2] at h2; exact h2
      sep_run
  · -- `¬ 0 < prv`
    have hnc1 : ¬ 0 < hPrev.getD h 0 := by dsimp only [prv] at hcond; wr_omega
    sep_step; sep_step
    · -- `0 < nxt`
      have hnxt_p : nxt < hPrev.length := lt_of_lt_of_le (hnxt_lt hcond_1) hpl
      have hc2 : 0 < hNext.getD h 0 := hcond_1
      have hu1 : ValidDLL nxt ((hPrev.set nxt prv).set h 0) (hNext.set h 0) capH (slots.erase h) := by
        have h1 : ValidDLL (if 0 < hPrev.getD h 0 then nEdgeHead.getD (hNode.getD h 0) 0 else hNext.getD h 0)
            ((if 0 < hNext.getD h 0 then hPrev.set (hNext.getD h 0) (hPrev.getD h 0) else hPrev).set h 0)
            ((if 0 < hPrev.getD h 0 then hNext.set (hPrev.getD h 0) (hNext.getD h 0) else hNext).set h 0)
            capH (slots.erase h) := hunl.1
        simp only [ite_eq_right hnc1, ite_eq_left hc2] at h1; exact h1
      have hu2 : ∀ x ∉ slots, ((hPrev.set nxt prv).set h 0).getD x 0 = hPrev.getD x 0 ∧
          (hNext.set h 0).getD x 0 = hNext.getD x 0 := by
        intro x hx
        have h2 : ((if 0 < hNext.getD h 0 then hPrev.set (hNext.getD h 0) (hPrev.getD h 0) else hPrev).set h 0).getD x 0 =
            hPrev.getD x 0 ∧
            ((if 0 < hPrev.getD h 0 then hNext.set (hPrev.getD h 0) (hNext.getD h 0) else hNext).set h 0).getD x 0 =
            hNext.getD x 0 := hunl.2.1 x hx
        simp only [ite_eq_right hnc1, ite_eq_left hc2] at h2; exact h2
      sep_run
      · rw [hg_getD_set_self ht_lt]; exact hu1
    · -- `¬ 0 < nxt`
      have hnc2 : ¬ 0 < hNext.getD h 0 := by dsimp only [nxt] at hcond_1; wr_omega
      have hu1 : ValidDLL nxt (hPrev.set h 0) (hNext.set h 0) capH (slots.erase h) := by
        have h1 : ValidDLL (if 0 < hPrev.getD h 0 then nEdgeHead.getD (hNode.getD h 0) 0 else hNext.getD h 0)
            ((if 0 < hNext.getD h 0 then hPrev.set (hNext.getD h 0) (hPrev.getD h 0) else hPrev).set h 0)
            ((if 0 < hPrev.getD h 0 then hNext.set (hPrev.getD h 0) (hNext.getD h 0) else hNext).set h 0)
            capH (slots.erase h) := hunl.1
        simp only [ite_eq_right hnc1, ite_eq_right hnc2] at h1; exact h1
      have hu2 : ∀ x ∉ slots, (hPrev.set h 0).getD x 0 = hPrev.getD x 0 ∧
          (hNext.set h 0).getD x 0 = hNext.getD x 0 := by
        intro x hx
        have h2 : ((if 0 < hNext.getD h 0 then hPrev.set (hNext.getD h 0) (hPrev.getD h 0) else hPrev).set h 0).getD x 0 =
            hPrev.getD x 0 ∧
            ((if 0 < hPrev.getD h 0 then hNext.set (hPrev.getD h 0) (hNext.getD h 0) else hNext).set h 0).getD x 0 =
            hNext.getD x 0 := hunl.2.1 x hx
        simp only [ite_eq_right hnc1, ite_eq_right hnc2] at h2; exact h2
      sep_run
      · rw [hg_getD_set_self ht_lt]; exact hu1

/-- Prepend half-edge `h` onto node `t`'s DLL and set `hNode[h] := t` in `O(1)`.
Arguments: `[nEdgeHeadP, hNodeP, hPrevP, hNextP, t, h]`. Returns `0`. -/
wram_def sbdLinkHalf (nEdgeHeadP, hNodeP, hPrevP, hNextP, t, h) {
  old := mem[nEdgeHeadP + t]
  mem[hNodeP + h] := t
  mem[hPrevP + h] := 0
  mem[hNextP + h] := old
  if 0 < old {
    mem[hPrevP + old] := h
  }
  mem[nEdgeHeadP + t] := h
  return 0
}

def sbdLinkHalfSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (nEdgeHead, hNode, hPrev, hNext, capH, t, h, slots) args =>
    ⨆ (ehP : ℕ) (hnP : ℕ) (hpP : ℕ) (hxP : ℕ),
      ⌜args = [ehP, hnP, hpP, hxP, t, h] ∧
        t < nEdgeHead.length ∧ h < hNode.length ∧
        1 ≤ h ∧ h < capH ∧ h ∉ slots ∧
        capH ≤ hPrev.length ∧ capH ≤ hNext.length ∧
        ValidDLL (nEdgeHead.getD t 0) hPrev hNext capH slots ∧
        ehP + nEdgeHead.length < 2 ^ w ∧ hnP + hNode.length < 2 ^ w ∧
        hpP + hPrev.length < 2 ^ w ∧ hxP + hNext.length < 2 ^ w⌝ *
      Assn.list ehP nEdgeHead * Assn.list hnP hNode *
      Assn.list hpP hPrev * Assn.list hxP hNext
  post := fun (nEdgeHead, hNode, hPrev, hNext, capH, t, h, slots) args r =>
    ⨆ (ehP : ℕ) (hnP : ℕ) (hpP : ℕ) (hxP : ℕ)
      (nEdgeHead' : List ℕ) (hNode' : List ℕ) (hPrev' : List ℕ) (hNext' : List ℕ),
      ⌜args = [ehP, hnP, hpP, hxP, t, h] ∧ r = 0 ∧
        nEdgeHead'.length = nEdgeHead.length ∧ hNode'.length = hNode.length ∧
        hPrev'.length = hPrev.length ∧ hNext'.length = hNext.length ∧
        hNode' = hNode.set h t ∧
        ValidDLL (nEdgeHead'.getD t 0) hPrev' hNext' capH (h :: slots) ∧
        (∀ t' ≠ t, nEdgeHead'.getD t' 0 = nEdgeHead.getD t' 0) ∧
        (∀ x, x ≠ h → x ∉ slots →
          hPrev'.getD x 0 = hPrev.getD x 0 ∧ hNext'.getD x 0 = hNext.getD x 0)⌝ *
      Assn.list ehP nEdgeHead' * Assn.list hnP hNode' *
      Assn.list hpP hPrev' * Assn.list hxP hNext'

theorem sbdLinkHalf_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some sbdLinkHalf) :
    Meets w p f ((sbdLinkHalfSpec w).withCost fun _ _ => 100) := by
  sep_enter ⟨nEdgeHead, hNode, hPrev, hNext, capH, t, h, slots⟩
    with ht_lt hh_hn hh_pos hh_cap hh_not hpl hnl hdll heh hhn hhp hhx
  have hh_p : h < hPrev.length := lt_of_lt_of_le hh_cap hpl
  have hh_n : h < hNext.length := lt_of_lt_of_le hh_cap hnl
  have hold_g : nEdgeHead.getD t 0 = nEdgeHead[t]'ht_lt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_lt]; rfl
  wr_set old := nEdgeHead.getD t 0
  have hold_mem : 0 < old → old ∈ slots := fun hpos => by
    rw [hdll.head_eq] at hpos ⊢
    cases hslots : slots with
    | nil => simp [hslots] at hpos
    | cons s _ => exact List.mem_cons_self
  have hcons := hdll.cons_fresh hh_pos hh_cap hh_not hpl hnl
  sep_step; rw [← hold_g]
  sep_step; sep_step; sep_step; sep_step
  · -- `0 < old`
    have hold_p : old < hPrev.length := lt_of_lt_of_le (hdll.bounds old (hold_mem hcond)).2 hpl
    have hc : ValidDLL h ((hPrev.set h 0).set old h) (hNext.set h old) capH (h :: slots) := by
      have hne : ¬ (nEdgeHead.getD t 0 == 0) = true := by
        rw [beq_iff_eq]; intro heq; have : 0 < nEdgeHead.getD t 0 := hcond; wr_omega
      have h1 : ValidDLL h (if (nEdgeHead.getD t 0 == 0) = true then hPrev.set h 0
          else (hPrev.set h 0).set (nEdgeHead.getD t 0) h) (hNext.set h (nEdgeHead.getD t 0))
          capH (h :: slots) := hcons
      rw [ite_eq_right hne] at h1; exact h1
    sep_run
    · rw [hg_getD_set_self ht_lt]; exact hc
    · intro x hx1 hx2
      have hx_old : old ≠ x := fun heq => hx2 (heq ▸ hold_mem hcond)
      exact ⟨by rw [hg_getD_set_ne hx_old, hg_getD_set_ne (Ne.symm hx1)],
             hg_getD_set_ne (Ne.symm hx1)⟩
  · -- `¬ 0 < old`
    have hc : ValidDLL h (hPrev.set h 0) (hNext.set h old) capH (h :: slots) := by
      have heq : (nEdgeHead.getD t 0 == 0) = true := by
        rw [beq_iff_eq]; have : nEdgeHead.getD t 0 ≤ 0 := hcond; wr_omega
      have h1 : ValidDLL h (if (nEdgeHead.getD t 0 == 0) = true then hPrev.set h 0
          else (hPrev.set h 0).set (nEdgeHead.getD t 0) h) (hNext.set h (nEdgeHead.getD t 0))
          capH (h :: slots) := hcons
      rw [ite_eq_left heq] at h1; exact h1
    sep_run
    · rw [hg_getD_set_self ht_lt]; exact hc

/-! ## `sbdAddAdhList`: append a vertex list to the adhesion pool in `O(len + 1)` -/

/-- Copy `vs[0..len-1]` into fresh adhesion-pool slots starting at `adhNext`, storing the resulting
SLL head and length into `teAdhHead[te]` and `teAdhLen[te]`, and returning the new `adhNext`. -/
wram_def sbdAddAdhList (teAdhHeadP, teAdhLenP, aVertP, aNextP, adhNext, te, vsPtr, len) {
  head := 0
  cur := adhNext
  i := 0
  while i < len {
    v := mem[vsPtr + i]
    mem[aVertP + cur] := v
    mem[aNextP + cur] := head
    head := cur
    cur := cur + 1
    i := i + 1
  }
  mem[teAdhHeadP + te] := head
  mem[teAdhLenP + te] := len
  return cur
}

def sbdAddAdhListSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × List ℕ × ℕ) where
  pre := fun (teAdhHead, teAdhLen, aVert, aNext, adhNext, te, vs, len) args =>
    ⨆ (ahP : ℕ) (alP : ℕ) (avP : ℕ) (anP : ℕ) (vsP : ℕ),
      ⌜args = [ahP, alP, avP, anP, adhNext, te, vsP, len] ∧
        1 ≤ adhNext ∧ adhNext + len ≤ aVert.length ∧ aNext.length = aVert.length ∧
        te < teAdhHead.length ∧ teAdhLen.length = teAdhHead.length ∧
        len ≤ vs.length ∧
        ahP + teAdhHead.length < 2 ^ w ∧ alP + teAdhLen.length < 2 ^ w ∧
        avP + aVert.length < 2 ^ w ∧ anP + aNext.length < 2 ^ w ∧
        vsP + vs.length < 2 ^ w ∧ len < 2 ^ w⌝ *
      Assn.list ahP teAdhHead * Assn.list alP teAdhLen *
      Assn.list avP aVert * Assn.list anP aNext * Assn.list vsP vs
  post := fun (teAdhHead, teAdhLen, aVert, aNext, adhNext, te, vs, len) args r =>
    ⨆ (ahP : ℕ) (alP : ℕ) (avP : ℕ) (anP : ℕ) (vsP : ℕ)
      (aVert' : List ℕ) (aNext' : List ℕ) (slots : List ℕ),
      let head' := slots.headD 0
      ⌜args = [ahP, alP, avP, anP, adhNext, te, vsP, len] ∧
        r = adhNext + len ∧
        aVert'.length = aVert.length ∧ aNext'.length = aNext.length ∧
        ValidSLL head' aNext' (adhNext + len) slots ∧
        slots.length = len ∧
        (∀ s ∈ slots, adhNext ≤ s ∧ s < adhNext + len) ∧
        slots.map (fun s => aVert'.getD s 0) = (vs.take len).reverse ∧
        (∀ s < adhNext, aVert'.getD s 0 = aVert.getD s 0 ∧ aNext'.getD s 0 = aNext.getD s 0)⌝ *
      Assn.list ahP (teAdhHead.set te head') * Assn.list alP (teAdhLen.set te len) *
      Assn.list avP aVert' * Assn.list anP aNext' * Assn.list vsP vs

private structure AddAdhInv (aVert aNext vs : List ℕ) (adhNext len i head : ℕ)
    (aV aN slots : List ℕ) : Prop where
  hi : i ≤ len
  lenV : aV.length = aVert.length
  lenN : aN.length = aNext.length
  sll : ValidSLL head aN (adhNext + i) slots
  slen : slots.length = i
  srange : ∀ s ∈ slots, adhNext ≤ s ∧ s < adhNext + i
  smap : slots.map (fun s => aV.getD s 0) = (vs.take i).reverse
  pres : ∀ s < adhNext, aV.getD s 0 = aVert.getD s 0 ∧ aN.getD s 0 = aNext.getD s 0

theorem sbdAddAdhList_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some sbdAddAdhList) :
    Meets w p f ((sbdAddAdhListSpec w).withCost fun x _ => 50 * x.2.2.2.2.2.2.2 + 50) := by
  sep_enter ⟨teAdhHead, teAdhLen, aVert, aNext, adhNext, te, vs, len⟩
    with hadh1 hcap han hte htel hlen hah hal hav hanP hvsP hlenW
  sep_step; sep_step; sep_step
  -- Registers: [teAdhHeadP, teAdhLenP, aVertP, aNextP, adhNext, te, vsPtr, len, head, cur, i, v]
  sep_while (fun (q : ℕ × ℕ × List ℕ × List ℕ × List ℕ × ℕ) =>
    (⟨[ahP, alP, avP, anP, adhNext, te, vsP, len, q.2.1, adhNext + q.1, q.1, q.2.2.2.2.2],
      AddAdhInv aVert aNext vs adhNext len q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1,
      50 * (len - q.1) + 25,
      [Assn.list ahP teAdhHead, Assn.list alP teAdhLen,
        Assn.list avP q.2.2.1, Assn.list anP q.2.2.2.1, Assn.list vsP vs]⟩ : SInv))
    (fun q => len - q.1)
    from (0, 0, aVert, aNext, [], 0)
    with ⟨i, head, aV, aN, slots, v_r⟩
  · have hi_vs : i < vs.length := by wr_omega
    have hcur_v : adhNext + i < aV.length := by rw [hinv.lenV]; wr_omega
    have hcur_n : adhNext + i < aN.length := by rw [hinv.lenN]; wr_omega
    have hv_g : vs.getD i 0 = vs[i]'hi_vs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_vs]; rfl
    sep_step; rw [← hv_g]
    sep_step; sep_step; sep_step; sep_step; sep_step
    wr_set sNew := adhNext + i
    wr_set aV' := aV.set sNew (vs.getD i 0)
    wr_set aN' := aN.set sNew head
    sep_exists (i + 1, sNew, aV', aN', sNew :: slots, vs.getD i 0)
    · refine ⟨by wr_omega, by simp [aV', hinv.lenV], by simp [aN', hinv.lenN], ?_, ?_, ?_, ?_, ?_⟩
      · have hs_not : sNew ∉ slots := fun hm => by have := (hinv.srange sNew hm).2; wr_omega
        refine ⟨List.nodup_cons.mpr ⟨hs_not, hinv.sll.nodup⟩, ?_, rfl, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · wr_omega
          · have := hinv.sll.bounds x hx; wr_omega
        · intro j hj
          cases j with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, aN']
            rw [hg_getD_set_self hcur_n, hinv.sll.head_eq]
            cases slots with
            | nil => simp at hj
            | cons s _ => rfl
          | succ j =>
            have hj' : j + 1 < slots.length := by simp at hj; wr_omega
            have hne : sNew ≠ slots[j] := fun heq => hs_not (heq ▸ List.getElem_mem (by wr_omega))
            simp only [List.getElem_cons_succ, aN']
            rw [hg_getD_set_ne hne]; exact hinv.sll.step j hj'
        · intro hne
          cases slots with
          | nil =>
            simp only [List.getLast_singleton, aN']
            rw [hg_getD_set_self hcur_n, hinv.sll.head_eq]; rfl
          | cons s rest =>
            have hne_s : s :: rest ≠ [] := List.cons_ne_nil _ _
            rw [List.getLast_cons hne_s]
            have hne_sl : sNew ≠ (s :: rest).getLast hne_s :=
              fun heq => hs_not (heq ▸ List.getLast_mem hne_s)
            dsimp only [aN']; rw [hg_getD_set_ne hne_sl]
            exact hinv.sll.last_zero hne_s
      · simp [hinv.slen]
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · wr_omega
        · have := hinv.srange x hx; wr_omega
      · have htake : vs.take (i + 1) = vs.take i ++ [vs.getD i 0] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hi_vs, Option.toList_some, hv_g]
        have hmap_old : slots.map (fun s => aV'.getD s 0) = slots.map (fun s => aV.getD s 0) :=
          List.map_congr_left fun s hs => hg_getD_set_ne (by have := (hinv.srange s hs).2; wr_omega)
        rw [List.map_cons, hg_getD_set_self hcur_v, hmap_old, hinv.smap, htake, List.reverse_append]
        rfl
      · intro s hs
        have hne : sNew ≠ s := by wr_omega
        exact ⟨by rw [hg_getD_set_ne hne]; exact (hinv.pres s hs).1,
               by rw [hg_getD_set_ne hne]; exact (hinv.pres s hs).2⟩
  · have hieq : i = len := by have := hinv.hi; wr_omega
    subst i
    have hhead : head = slots.headD 0 := hinv.sll.head_eq
    rw [hhead]
    sep_step; sep_step; sep_step
    · exact hinv.lenV
    · exact hinv.lenN
    · exact hhead ▸ hinv.sll
    · exact hinv.slen
    · exact hinv.srange
    · exact hinv.smap
    · exact hinv.pres
  · refine ⟨Nat.zero_le _, rfl, rfl, ValidSLL.nil _ _, rfl, fun _ h => (List.not_mem_nil h).elim,
      by simp, fun _ _ => ⟨rfl, rfl⟩⟩

end MinorDecomp
