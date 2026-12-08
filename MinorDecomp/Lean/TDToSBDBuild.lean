module

public import MinorDecomp.Lean.TDToSBDMain
public import MinorDecomp.Lean.TDToSBDAtt
import MinorDecomp.Wram.FastArithHook

/-!
# Main Lemma 4.2: the builder of a superbranch decomposition from a tree decomposition

Korhonen's Main Lemma 4.2 (arXiv:2411.02658v1) turns a `(2k, k)`-unbreakable
tree decomposition `T` of `G` with adhesion at most `2k` into a `(2k, k)`-unbreakable superbranch
decomposition of `H(G)` with adhesion at most `2k`, in `O(k (‖G‖ + ‖T‖))` time.

This file has the input `BuildIn` of the builder `thTdsBuild` (`Thm12Build.lean`), which follows
the proof:

1. It roots `T` and builds the data structure of Lemma 3.16 (`cliqInit`), and attaches a leaf
   for each hyperedge `e` to a node whose bag holds `V(e)`, by a query of Lemma 3.16 (`tdsAtt`).
2. It computes the tables of the pruned and contracted tree, the top `z` and the center `c`
   (`tdsPrep`): pruning removes the subtrees without hyperedges, and contracting the nodes of
   degree 2 leaves the branching nodes.
3. It builds the star of all hyperedges around one center (`tdsStore`) and splits it at every
   branching node `b ≠ c`, from the leaves up (`tdsLoop`). The split at `b` makes the node of
   `b` and computes the adhesion of its parent edge (Lemma 8.2, `sbdSplit`).

The adhesions are computed bottom-up, as in the paper. The paper builds the tree first and then
the adhesions; here each split builds the node of `b` and its adhesion at once. The result is
the same decomposition (`td_to_sbd_unbreakable` is applied to it in `loopInv_final`).

The cost `thTdsBuildCost` is `O(N + |V(T)| + ∑ |bags| + |V(T)| k)`, where `N = |V(G)| + |E(G)|`,
which is `O(k (‖G‖ + ‖T‖))`.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The adjacency arrays of the tree can be dropped at the end. -/
@[expose] instance Affine.adj {o b n : ℕ} {T : ℕ → List ℕ} : Affine (Assn.adj o b n T) :=
  ⟨(Assn.noDebt_list _ _).mul (Assn.noDebt_list _ _)⟩

/-- Input of the builder `thTdsBuild` of Main Lemma 4.2. -/
structure BuildIn where
  G : Graph
  D : TreeDecomp
  Tadj : ℕ → List ℕ
  kp : ℕ
  r : ℕ
  L : SBDLayout
  capN : ℕ
  capTE : ℕ
  capA : ℕ
  capV : ℕ
  capE : ℕ
  capI : ℕ
  capVG : ℕ
  att : List ℕ
  one : List ℕ
  hs : List ℕ
  wb : List ℕ
  ar : List ℕ
  cb : List ℕ
  vOut : List ℕ
  bdOut : List ℕ
  gBdOut : List ℕ
  touched : List ℕ
  mapOut : List ℕ

/-- The number of hyperedges of `H(G)`. -/
@[expose] abbrev BuildIn.N (x : BuildIn) : ℕ := x.G.n + x.G.m

/-- The room for all splits, for the input `x`. -/
@[expose] abbrev BuildIn.room (x : BuildIn) : ℕ := buildRoom x.N x.D.k (2 * x.kp)

/-- **The hypotheses of Main Lemma 4.2**, and the room that the builder needs. -/
structure BuildIn.Ok (w : ℕ) (x : BuildIn) : Prop where
  hG : x.G.IsValid
  hGs : x.G.IsSimple
  hN3 : 3 ≤ x.N
  hD : x.D.IsTreeDecomposition x.G
  hadj : TreeAdj x.D x.Tadj
  hunbr : x.D.IsUnbreakable x.G (2 * x.kp) x.kp
  hkp : 1 ≤ x.kp
  hadh : ∀ s t : Fin x.D.k, x.D.tree.Adj s t → (x.D.bag s ∩ x.D.bag t).card ≤ 2 * x.kp
  hcap : BuildCaps x.N x.G.n x.D.k (2 * x.kp) x.capN x.capTE x.capA x.capV x.capE x.capI
    x.capVG
  hw : BuildWords w x.N x.D.k (2 * x.kp) x.capN x.capTE x.capA x.capV x.capE x.capI
  hsv : (emptySBDState x.capN x.capTE x.capA x.capV x.capE x.capI x.capVG).StructValid
  hAd : x.L.AddrsOk (emptySBDState x.capN x.capTE x.capA x.capV x.capE x.capI x.capVG) w
  hatt : x.att.length = x.N
  hone : x.one.length = x.N
  hhs : x.hs.length = x.G.n
  hwb : x.wb.length = 2
  har : x.ar.length = x.N + x.D.k
  hcb : x.room ≤ x.cb.length
  hvO : x.room ≤ x.vOut.length
  hbO : x.room ≤ x.bdOut.length
  hgO : x.room ≤ x.gBdOut.length
  htO : 2 * x.room ≤ x.touched.length
  hmO : x.room ≤ x.mapOut.length

end MinorDecomp
