module

public import MinorDecomp.Lean.DownWLInv
public import MinorDecomp.Lean.DownSicBag
import MinorDecomp.Wram.FastArithHook

/-!
# The invariant of the loop of Lemma 9.2

The loop of Lemma 9.2 (`lem:algdownwlsemicon`) takes the nodes `q[n - 1], …, q[0]` of a top-down
order `q` of the start store `S₀`, so each node comes after all its children. It keeps the prefix
`P` of the paper as in Lemma 9.9 (`InP`): the internal nodes not reached yet, and a set `P_s` of
nodes kept as the flags `ps[x] = 1`.

At its turn, an internal node `y = q[i]` first takes in its children in `P_s` by contractions.
If `y` is not the root, the hyperedges of its torso below the parent are then grouped into the
parts `𝒞` of Korhonen's proof: unions of internal components with the same boundary. With one
part, the side of `y` towards its parent is semi-internally connected and `y` leaves `P`. With two
or more parts, `y` is split by the parts of size at least two, the new nodes have semi-internally
connected sides, and `y` goes to `P_s`.

Korhonen contracts the node `t'` that stays into its parent `p` right after the split. Here the
contraction waits for the turn of `p`, where it is one of the contractions into `p`. This gives the
same decomposition, since the nodes reached in between are not `t'` or `p`. A node `x` of `P_s`
keeps `V(x) ⊆ adh(x, parent(x))` (`ScPsNode`), so the contraction does not change the torso of
the parent.

* `ScInv.init`, `ScInv.leaf`, `ScInv.case2`: the start, the turn of a leaf, and the contractions;
* `ScMid.one` and `ScMid.split`: one part, and two or more parts;
* `ScMid.atRoot`: after the contractions at the root, the decomposition is downwards
  semi-internally connected and `(2k, k)`-unbreakable, with adhesion size at most `2k` and an
  internal root (`ScOut`).
-/

public section

namespace MinorDecomp

namespace SBDState

variable {G : HGraph ℕ ℕ}

/-- The input of Lemma 9.2 by node numbers: a valid store `S₀` with adhesion size at most `2k`
and an internal root, a top-down order `q` of its nodes, and `(2k, k)`-unbreakable torsos. -/
structure ScPre (G : HGraph ℕ ℕ) (k : ℕ) (S0 : SBDState) (q : List ℕ) : Prop where
  k_pos : 1 ≤ k
  va : S0.ValidAdh G
  adh : ∀ hV : S0.Valid G, hV.toSBD.adhSize ≤ 2 * k
  root_int : S0.nIsLeaf.getD S0.root 0 = 0
  top : S0.IsTopOrder q
  unbr : ∀ x < S0.capN, S0.nActive.getD x 0 = 1 → S0.nIsLeaf.getD x 0 = 0 →
    G.IsUnbreakableSet (2 * k) k (bagOf G S0 x)

lemma ScPre.toLoop {k : ℕ} {S0 : SBDState} {q : List ℕ} (hP : ScPre G k S0 q) :
    LoopPre G k S0 q :=
  ⟨hP.k_pos, hP.va, hP.adh, hP.root_int, hP.top⟩

/-- The facts shared by `ScInv` and `ScMid`. -/
abbrev ScCommon (G : HGraph ℕ ℕ) (k : ℕ) (S0 : SBDState) (q : List ℕ) (j : ℕ)
    (S : SBDState) (ps : List ℕ) : Prop :=
  LoopCommon G k S0 q j S ps G.IsSemiInternallyConnected (2 * k)

/-- The facts on a node `x` of `P_s` in Lemma 9.2. -/
abbrev ScPsNode (G : HGraph ℕ ℕ) (k : ℕ) (S0 : SBDState) (q : List ℕ) (j m : ℕ)
    (S : SBDState) (ps : List ℕ) (x : ℕ) : Prop :=
  LoopPsNode k S0 q j m S ps (fun S x => bagOf G S x ⊆ G.bd (downSide G S x)) x

/-- **The invariant before the turn `j - 1`** of Lemma 9.2. -/
abbrev ScInv (G : HGraph ℕ ℕ) (k : ℕ) (S0 : SBDState) (q : List ℕ) (j : ℕ) (S : SBDState)
    (ps : List ℕ) : Prop :=
  LoopInv G k S0 q j S ps G.IsSemiInternallyConnected (2 * k)
    (fun S x => bagOf G S x ⊆ G.bd (downSide G S x))

/-- **The invariant after the contractions of the turn `i`** of Lemma 9.2. -/
abbrev ScMid (G : HGraph ℕ ℕ) (k : ℕ) (S0 : SBDState) (q : List ℕ) (i : ℕ) (S : SBDState)
    (ps : List ℕ) : Prop :=
  LoopMid G k S0 q i S ps G.IsSemiInternallyConnected (2 * k)
    (fun S x => bagOf G S x ⊆ G.bd (downSide G S x))

/-- **The output of Lemma 9.2 by node numbers**: the store is downwards semi-internally
connected, its torsos are `(2k, k)`-unbreakable, its adhesions have size at most `2k`, and its
root is still internal. -/
@[expose] def ScOut (G : HGraph ℕ ℕ) (k : ℕ) (S : SBDState) : Prop :=
  S.ValidAdh G ∧ (∀ hV : S.Valid G, hV.toSBD.adhSize ≤ 2 * k) ∧
    (∀ x < S.capN, S.nActive.getD x 0 = 1 → x ≠ S.root →
      G.IsSemiInternallyConnected (downSide G S x)) ∧
    (∀ x < S.capN, S.nActive.getD x 0 = 1 → S.nIsLeaf.getD x 0 = 0 →
      G.IsUnbreakableSet (2 * k) k (bagOf G S x)) ∧
    S.nIsLeaf.getD S.root 0 = 0

/-! ## The start, leaves, contractions, one part, split, and end -/

variable {S : SBDState}

/-- A single hyperedge is semi-internally connected: its only internal component is itself. -/
lemma isSemiInternallyConnected_singleton (H : HGraph ℕ ℕ) (e : ℕ) :
    H.IsSemiInternallyConnected {e} := by
  rintro C ⟨hCA, -, hmax⟩
  rw [← hmax {e} Finset.Subset.rfl hCA (H.isInternallyConnected_singleton e)]

/-- **The side of a leaf is semi-internally connected**: it is a single hyperedge. -/
theorem downSide_leaf_sic (hV : S.Valid G) (x : S.ActiveNode) (hxr : x.1 ≠ S.root)
    (hxl : S.nIsLeaf.getD x.1 0 ≠ 0) : G.IsSemiInternallyConnected (downSide G S x.1) := by
  obtain ⟨p, hp, hadj, -⟩ := hV.parNode_spec x hxr
  have hdeg : S.activeTree.degree x ≤ 1 := by
    rcases (hV.leaf_flag x).2 with h | h
    · exact absurd h hxl
    · exact (hV.leaf_flag x).1.mp h
  rw [downSide_def, ← hp, sideOf_eq hV x p, hV.toSBD.edgeSide_leaf (s := x) (t := p) hdeg hadj]
  exact isSemiInternallyConnected_singleton G _

variable {k : ℕ} {S0 : SBDState} {q : List ℕ} {i : ℕ} {ps : List ℕ}

/-- **The start.** -/
theorem ScInv.init (hP : ScPre G k S0 q) :
    ScInv G k S0 q q.length S0 (List.replicate S0.capN 0) :=
  LoopInv.init hP.toLoop (fun x hxr hl => downSide_leaf_sic hP.va.1 x hxr hl) hP.unbr

lemma ScPre.root_mem_take (hP : ScPre G k S0 q) {j : ℕ} (hj : 0 < j) : S0.root ∈ q.take j :=
  hP.toLoop.root_mem_take hj

/-- **The turn of a leaf**: nothing changes. -/
theorem ScInv.leaf (hP : ScPre G k S0 q) (hI : ScInv G k S0 q (i + 1) S ps)
    (hi : i < q.length) (hl : S0.nIsLeaf.getD (q.getD i 0) 0 ≠ 0) : ScInv G k S0 q i S ps :=
  LoopInv.leaf hP.toLoop hI hi hl

/-- **The contractions** of Lemma 9.2. -/
theorem ScInv.case2 (hP : ScPre G k S0 q) (hI : ScInv G k S0 q (i + 1) S ps)
    (hi : i < q.length) (hint : S0.nIsLeaf.getD (q.getD i 0) 0 = 0) {S1 : SBDState}
    (hc : ContractChain G S (q.getD i 0) (S.psKids (q.getD i 0) ps) S1) :
    ScMid G k S0 q i S1 ps :=
  LoopInv.case2 hP.toLoop hI hi hint hc (fun hy hya _ => by
    wr_set y := q.getD i 0
    have hV := hI.va.1
    have hU := hI.unr y ((mem_take_succ hi).mpr (Or.inr rfl))
    have hyS0 := hP.top.lt_nodeNext hP.va.1 (getD_mem hi)
    have hK := mem_psKids_iff hV hy hya ps
    have hsub : ((S.psKids y ps).map S.kidOf).toFinset.biUnion (bagOf G S) ⊆ bagOf G S y := by
      refine Finset.biUnion_subset.mpr fun c hc => ?_
      obtain ⟨hch, hps⟩ := (hK c).mp (List.mem_toFinset.mp hc)
      exact ((hI.ps_node c hch.1 hch.2.1 hps).2.2.2.1).trans (bd_downSide_subset_bagOf hV hch)
    rw [Finset.union_eq_left.mpr hsub, hU.2.2.1]
    exact hP.unbr y hyS0.1 hyS0.2.1 hint)
    (fun _ _ _ _ _ hp hb hd => hb ▸ hd ▸ hp)

/-- The union of child sides along `C` is semi-internally connected when `C` is in the arena. -/
theorem ScMid.side_sic (hM : ScMid G k S0 q i S ps) (hyr : q.getD i 0 ≠ S0.root)
    {C : Finset ℕ} (hCA : C ⊆ (S.childArena (q.getD i 0)).toFinset)
    (hsicC : S.hg.toHGraph.IsSemiInternallyConnected C) :
    G.IsSemiInternallyConnected (C.biUnion fun e => downSide G S (S.nbrOf e)) :=
  LoopMid.side_biUnion hM hyr hCA hsicC (fun yN ht hCT hC hkids =>
    sic_biUnion_sides hM.va yN ht hCT hC hkids)

/-- **One part** of Lemma 9.2. -/
theorem ScMid.one (hM : ScMid G k S0 q i S ps) (hi : i < q.length)
    (hyr : q.getD i 0 ≠ S0.root) {D : List (List ℕ)}
    (hperm : D.flatten.Perm (S.childArena (q.getD i 0)))
    (hsic : ∀ C ∈ D, S.hg.toHGraph.IsSemiInternallyConnected C.toFinset) (hlen : D.length ≤ 1) :
    ScInv G k S0 q i S ps :=
  LoopMid.one hM hi hyr hperm hsic hlen (fun yN _ ht hCT hC hkids =>
    sic_biUnion_sides hM.va yN ht hCT hC hkids)

/-- **Two or more parts** of Lemma 9.2. -/
theorem ScMid.split (hP : ScPre G k S0 q) (hM : ScMid G k S0 q i S ps) (hi : i < q.length)
    (hyr : q.getD i 0 ≠ S0.root) (hint : S0.nIsLeaf.getD (q.getD i 0) 0 = 0)
    {D : List (List ℕ)} (hperm : D.flatten.Perm (S.childArena (q.getD i 0)))
    (hne : ∀ C ∈ D, C ≠ []) (hsic : ∀ C ∈ D, S.hg.toHGraph.IsSemiInternallyConnected C.toFinset)
    (hbd : ∀ C ∈ D, S.hg.toHGraph.bd C.toFinset ⊆ S.hg.toHGraph.inc (S.parArena (q.getD i 0)))
    (hDk : D.length ≤ 2 ^ (2 * k)) {S2 : SBDState}
    (hch : SplitChain G S (q.getD i 0) (D.filter fun C => 2 ≤ C.length) S2)
    (hadh2 : ∀ hV2 : S2.Valid G, hV2.toSBD.adhSize ≤ 2 * k) :
    ScInv G k S0 q i S2 (ps.set (q.getD i 0) 1) :=
  LoopMid.split hP.toLoop hM hi hyr hint hperm hne hsic hDk hch hadh2
    (fun yN _ ht hCT hC hkids => sic_biUnion_sides hM.va yN ht hCT hC hkids)
    (fun _ => by
      have hyc : q.getD i 0 < S.capN := hM.capN.symm ▸ (hP.top.lt_nodeNext hP.va.1 (getD_mem hi)).1
      let yN : S.ActiveNode := ⟨q.getD i 0, hyc, hM.y_act⟩
      have hyr' : q.getD i 0 ≠ S.root := hM.root.symm ▸ hyr
      have ht : 2 ≤ S.activeTree.degree yN := hM.va.1.two_le_degree' yN hM.y_leaf
      refine SplitChain.bagOf_subset_adh hM.va yN hyr' hM.y_leaf hperm hne (fun C hC => ?_) hch
      refine bd_sides_subset hM.va yN hyr' ht (fun e he => ?_) (hbd C hC)
      exact List.mem_toFinset.mpr
        (hperm.subset (List.mem_flatten.mpr ⟨C, hC, List.mem_toFinset.mp he⟩)))
    (fun _ _ _ _ _ hp hb hd => hb ▸ hd ▸ hp)

/-- **The end of the loop** of Lemma 9.2. -/
theorem ScMid.atRoot (hP : ScPre G k S0 q) (hM : ScMid G k S0 q 0 S ps) : ScOut G k S :=
  ⟨hM.va, hM.adh, hM.atRoot_side hP.toLoop, hM.unbr, by
    have h := hM.y_leaf; rwa [hP.top.head, ← hM.root] at h⟩

end SBDState

end MinorDecomp
