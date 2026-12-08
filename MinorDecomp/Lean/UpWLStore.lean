module

public import MinorDecomp.Lean.UpWLStep
public import MinorDecomp.Lean.SBDStore
public import MinorDecomp.Lean.SBDSplitHelpers
public import MinorDecomp.Lean.DownWLTorso
import MinorDecomp.Wram.FastArithHook

/-!
# The torso of one node as a closed set of the arena

Main Lemma 4.4 runs Lemma 10.1 on `torso(t)` for a node `t` of the stored superbranch
decomposition. In the store all torsos lie in one arena `S.hg`, and the hyperedge `e` of the
arena belongs to the node `hNode[eToH[e]]`. So the test `kpR S.eToH S.hNode t` of Lemma 10.1
picks the hyperedges of `torso(t)`. This file shows that, for an active internal node `t`, these
hyperedges are the torso edge set of `t` (`edgesIn_kpR_eq`), and that they form a closed set of
the arena (`isClosedSet_kpR`): the torsos of two nodes share no arena vertex
(`arena_verts_disj`). The map `vGlob` carries the vertices of a set of arena hyperedges of
`torso(t)` one to one onto the vertices of the matching set of hyperedges of `torso(t)`
(`arena_edgeVerts_card`). With the orders carried over by `arena_bd_image_eq_torso_bd`, an
`(s, k)`-unbreakable `torso(t)` gives an arena that is `(s, k)`-unbreakable on these hyperedges
(`arena_isUnbreakableOn`). These are the hypotheses on `R` of the specs of Lemmas 7.4 and 10.1.
The other facts that Lemma 10.1 asks for on `torso(p)` with `A = {e_t}` are here too: the arrays
`eToH` and `hNode` cover every arena hyperedge (`eToH_hNode_bounds`), `e_t` is in the torso
(`hTorsoE_mem_kpR`), the rest of the torso is not empty (`torso_sdiff_nonempty`), and the rank
and the order of `e_t` are at most `adhsize(𝒯)` (`arena_rank_le`, `arena_lam_singleton_le`).
-/

public section

namespace MinorDecomp

namespace SBDState

variable {G : HGraph ℕ ℕ} {S : SBDState}

/-- Every arena hyperedge `e` lies in the torso of an active internal node, namely the node
`hNode[eToH[e]]` of its half-edge. -/
lemma Valid.node_of_arena_edge (hV : S.Valid G) {e : ℕ} (he : e ∈ S.hg.toHGraph.edges) :
    ∃ x : S.ActiveNode, 2 ≤ S.activeTree.degree x ∧ S.hNode.getD (S.eToH.getD e 0) 0 = x.1 ∧
      e ∈ S.torsoEdgeSet x.1 := by
  obtain ⟨x, hx, hh, hte⟩ := hV.arena_edges_cover e he
  have hnode := ((hV.node_dll x.1 x.2.1 x.2.2).2.2.1 _).mp hh
  refine ⟨x, hx, hnode.2, ?_⟩
  unfold torsoEdgeSet
  rw [List.mem_toFinset, List.mem_map]
  exact ⟨_, hh, hte⟩

/-- For an active internal node `t`, the arena hyperedges that the test `kpR S.eToH S.hNode t`
picks are the torso edge set of `t`. -/
theorem Valid.edgesIn_kpR_eq (hV : S.Valid G) (t : S.ActiveNode)
    (ht : 2 ≤ S.activeTree.degree t) :
    S.hg.toHGraph.edgesIn (kpR S.eToH S.hNode t.1) = S.torsoEdgeSet t.1 := by
  ext e
  rw [HGraph.mem_edgesIn]
  constructor
  · rintro ⟨he, heR⟩
    obtain ⟨x, -, hx, hxe⟩ := hV.node_of_arena_edge he
    have hxt : x.1 = t.1 := by
      rw [← hx]
      exact heR
    rw [← hxt]
    exact hxe
  · intro he
    unfold torsoEdgeSet at he
    rw [List.mem_toFinset, List.mem_map] at he
    obtain ⟨h, hh, rfl⟩ := he
    obtain ⟨hmem, heh, -⟩ := hV.arena_edge_of_half t ht h hh
    refine ⟨hmem, ?_⟩
    show S.hNode.getD (S.eToH.getD (S.hTorsoE.getD h 0) 0) 0 = t.1
    rw [heh]
    exact (((hV.node_dll t.1 t.2.1 t.2.2).2.2.1 h).mp hh).2

/-- The hyperedges of the torso of one node form a closed set of the arena: an arena hyperedge
of `torso(t)` and one of another torso share no vertex, since the torsos of two distinct nodes
have disjoint vertex sets. -/
theorem Valid.isClosedSet_kpR (hV : S.Valid G) (t : ℕ) :
    S.hg.toHGraph.IsClosedSet (kpR S.eToH S.hNode t) := by
  intro e he f hf heR hfR
  obtain ⟨x, hx, hxn, hxe⟩ := hV.node_of_arena_edge he
  obtain ⟨y, hy, hyn, hyf⟩ := hV.node_of_arena_edge hf
  have hxt : x.1 = t := by
    rw [← hxn]
    exact heR
  have hxy : x ≠ y := by
    intro h
    apply hfR
    show S.hNode.getD (S.eToH.getD f 0) 0 = t
    rw [hyn, ← h, hxt]
  have hd := hV.arena_verts_disj x y hxy hx hy
  have hse : S.hg.toHGraph.inc e ⊆ S.torsoVertSet x.1 := fun v hv =>
    HGraph.mem_edgeVerts.mpr ⟨e, hxe, hv⟩
  have hsf : S.hg.toHGraph.inc f ⊆ S.torsoVertSet y.1 := fun v hv =>
    HGraph.mem_edgeVerts.mpr ⟨f, hyf, hv⟩
  exact hd.mono hse hsf

/-- The map `vGlob` takes the vertices of a set `C` of arena hyperedges of `torso(t)` one to one
onto the vertices of the matching hyperedges of `torso(t)`, so both have the same number. -/
theorem arena_edgeVerts_card (hVA : S.ValidAdh G) {tN : S.ActiveNode}
    (ht : 2 ≤ S.activeTree.degree tN) {C : Finset ℕ} (hC : C ⊆ S.torsoEdgeSet tN.1) :
    (S.hg.toHGraph.edgeVerts C).card =
      ((hVA.1.toSBD.torso tN).edgeVerts (C.image (arenaEdgeNbr hVA.1 tN ht))).card := by
  have himg : (S.hg.toHGraph.edgeVerts C).image (fun lv => S.vGlob.getD lv 0) =
      (hVA.1.toSBD.torso tN).edgeVerts (C.image (arenaEdgeNbr hVA.1 tN ht)) := by
    ext v
    constructor
    · intro hv
      obtain ⟨lv, hlv, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨e, he, hle⟩ := HGraph.mem_edgeVerts.mp hlv
      have h := arena_inc_image_eq_adh hVA ht (hC he)
      have hm : S.vGlob.getD lv 0 ∈ (S.hg.toHGraph.inc e).image (fun lv => S.vGlob.getD lv 0) :=
        Finset.mem_image_of_mem _ hle
      rw [h] at hm
      exact HGraph.mem_edgeVerts.mpr ⟨arenaEdgeNbr hVA.1 tN ht e, Finset.mem_image_of_mem _ he, hm⟩
    · intro hv
      obtain ⟨x, hx, hvx⟩ := HGraph.mem_edgeVerts.mp hv
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      have h := arena_inc_image_eq_adh hVA ht (hC he)
      have hm : v ∈ (S.hg.toHGraph.inc e).image (fun lv => S.vGlob.getD lv 0) := by
        rw [h]; exact hvx
      obtain ⟨lv, hlv, rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_image_of_mem _ (HGraph.mem_edgeVerts.mpr ⟨e, he, hlv⟩)
  have hsub : S.hg.toHGraph.edgeVerts C ⊆ S.torsoVertSet tN.1 :=
    S.hg.toHGraph.edgeVerts_mono hC
  rw [← himg, Finset.card_image_of_injOn]
  intro a ha b hb hab
  exact hVA.1.arena_vGlob_inj tN ht a (hsub ha) b (hsub hb) hab

/-- An `(s, k)`-unbreakable `torso(t)` makes the arena `(s, k)`-unbreakable on the hyperedges of
`torso(t)`. A set `B` of them has the same order and the same number of vertices as the matching
set of hyperedges of `torso(t)`, and so does the rest of `torso(t)`. -/
theorem arena_isUnbreakableOn (hVA : S.ValidAdh G) {tN : S.ActiveNode}
    (ht : 2 ≤ S.activeTree.degree tN) {s k : ℕ}
    (hU : (hVA.1.toSBD.torso tN).IsUnbreakable s k) :
    S.hg.toHGraph.IsUnbreakableOn (kpR S.eToH S.hNode tN.1) s k := by
  intro B hB hlam
  rw [hVA.1.edgesIn_kpR_eq tN ht] at hB ⊢
  have hsub : (B.image (arenaEdgeNbr hVA.1 tN ht) : Finset hVA.1.toSBD.ι) ⊆
      (hVA.1.toSBD.torso tN).edges := (arena_bd_image_eq_torso_bd hVA ht hB).1
  have hc : S.hg.toHGraph.lam B =
      (hVA.1.toSBD.torso tN).lam (B.image (arenaEdgeNbr hVA.1 tN ht)) :=
    (arena_bd_image_eq_torso_bd hVA ht hB).2.2.2.1
  have hlam' : (hVA.1.toSBD.torso tN).lam (B.image (arenaEdgeNbr hVA.1 tN ht)) < k := by
    rw [← hc]; exact hlam
  have hcompl : ((S.torsoEdgeSet tN.1 \ B).image (arenaEdgeNbr hVA.1 tN ht) :
      Finset hVA.1.toSBD.ι) = (hVA.1.toSBD.torso tN).compl (B.image (arenaEdgeNbr hVA.1 tN ht)) := by
    exact (Finset.image_sdiff_of_injOn (arenaEdgeNbr_injOn hVA.1 ht) hB).trans
      (congrArg (· \ _) (arenaEdgeNbr_image_all hVA.1 ht))
  have hin : ∀ X ⊆ (hVA.1.toSBD.torso tN).edges,
      (hVA.1.toSBD.torso tN).edgeVerts X ∩ (hVA.1.toSBD.torso tN).verts =
        (hVA.1.toSBD.torso tN).edgeVerts X := fun X hX =>
    Finset.inter_eq_left.mpr ((hVA.1.toSBD.torso tN).edgeVerts_mono hX)
  rcases hU _ hsub hlam' with h1 | h2
  · left
    rw [arena_edgeVerts_card hVA ht hB]
    rw [hin _ hsub] at h1
    exact h1
  · right
    rw [arena_edgeVerts_card hVA ht Finset.sdiff_subset, hcompl]
    rw [hin ((hVA.1.toSBD.torso tN).compl (B.image (arenaEdgeNbr hVA.1 tN ht)))
      Finset.sdiff_subset] at h2
    exact h2

/-- The arrays `eToH` and `hNode` answer the test of Lemma 10.1 on every arena hyperedge: the
hyperedge is a place of `eToH`, and its half-edge is a place of `hNode`. -/
theorem Valid.eToH_hNode_bounds (hV : S.Valid G) :
    ∀ e ∈ S.hg.toHGraph.edges, e < S.eToH.length ∧ S.eToH.getD e 0 < S.hNode.length := by
  intro e he
  have hlt := (hV.hg_valid.mem_edges_iff.mp he).1
  have hcap := hV.hg_valid.edgeNext_le
  refine ⟨by rw [hV.len_eToH]; wr_omega, ?_⟩
  obtain ⟨x, -, hh, -⟩ := hV.arena_edges_cover e he
  obtain ⟨⟨⟨-, hte, -⟩, hh2⟩, -⟩ := ((hV.node_dll x.1 x.2.1 x.2.2).2.2.1 _).mp hh
  have := hV.teNext_le
  rw [hV.len_hNode]
  wr_omega

/-- For a half-edge `h` of an active internal node `p`, the arena hyperedge `e_t = hTorsoE[h]`
toward the neighbor `t` is a hyperedge of `torso(p)` that the test of Lemma 10.1 picks. -/
theorem Valid.hTorsoE_mem_kpR (hV : S.Valid G) (p : S.ActiveNode)
    (hp : 2 ≤ S.activeTree.degree p) {h : ℕ} (hh : h ∈ S.nodeHalfEdges p.1) :
    S.hTorsoE.getD h 0 ∈ S.hg.toHGraph.edges ∧
      S.hTorsoE.getD h 0 ∈ kpR S.eToH S.hNode p.1 := by
  obtain ⟨hmem, heh, -⟩ := hV.arena_edge_of_half p hp h hh
  refine ⟨hmem, ?_⟩
  show S.hNode.getD (S.eToH.getD (S.hTorsoE.getD h 0) 0) 0 = p.1
  rw [heh]
  exact (((hV.node_dll p.1 p.2.1 p.2.2).2.2.1 h).mp hh).2

/-- `torso(p)` has at least as many hyperedges as `p` has neighbors. -/
theorem Valid.degree_le_card_torsoEdgeSet (hV : S.Valid G) (p : S.ActiveNode)
    (hp : 2 ≤ S.activeTree.degree p) :
    S.activeTree.degree p ≤ (S.torsoEdgeSet p.1).card := by
  have h1 := Finset.card_image_le (s := S.torsoEdgeSet p.1) (f := arenaEdgeNbr hV p hp)
  rw [arenaEdgeNbr_image_all hV hp, SimpleGraph.card_neighborFinset_eq_degree] at h1
  exact h1

/-- When `p` has at least two neighbors, `torso(p)` has a hyperedge other than any given one, so
the set `Ā` of Lemma 10.1 with `A = {e}` is not empty. -/
theorem Valid.torso_sdiff_nonempty (hV : S.Valid G) (p : S.ActiveNode)
    (hp : 2 ≤ S.activeTree.degree p) (e : ℕ) :
    (S.hg.toHGraph.edgesIn (kpR S.eToH S.hNode p.1) \ {e}).Nonempty := by
  rw [hV.edgesIn_kpR_eq p hp, Finset.nonempty_iff_ne_empty]
  intro h0
  have h1 := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h0)
  have h2 := hV.degree_le_card_torsoEdgeSet p hp
  rw [Finset.card_singleton] at h1
  wr_omega

/-- Every arena hyperedge has at most `adhsize(𝒯)` vertices, so the rank of the arena is at
most `adhsize(𝒯)`. -/
theorem arena_rank_le (hVA : S.ValidAdh G) :
    S.hg.toHGraph.rank ≤ hVA.1.toSBD.adhSize := by
  unfold HGraph.rank
  refine Finset.sup_le fun e he => ?_
  obtain ⟨x, hx, -, hxe⟩ := hVA.1.node_of_arena_edge he
  exact arena_card_inc_le hVA hx hxe

/-- The order of one arena hyperedge is at most `adhsize(𝒯)`. -/
theorem arena_lam_singleton_le (hVA : S.ValidAdh G) {e : ℕ} (he : e ∈ S.hg.toHGraph.edges) :
    S.hg.toHGraph.lam {e} ≤ hVA.1.toSBD.adhSize := by
  obtain ⟨x, hx, -, hxe⟩ := hVA.1.node_of_arena_edge he
  have h1 : S.hg.toHGraph.bd {e} ⊆ S.hg.toHGraph.inc e := by
    refine (S.hg.toHGraph.bd_subset_edgeVerts (Finset.singleton_subset_iff.mpr he)).trans ?_
    intro v hv
    obtain ⟨e', he', hv'⟩ := HGraph.mem_edgeVerts.mp hv
    rw [Finset.mem_singleton.mp he'] at hv'
    exact hv'
  exact (Finset.card_le_card h1).trans (arena_card_inc_le hVA hx hxe)

end SBDState

/-- The facts of `KwMainIn.OkOn` about the sizes of the work arrays and the word size: all of
them but those about the hypergraph, `A` and `R`. -/
structure KwMainIn.BufOk (w : ℕ) (x : KwMainIn) : Prop where
  hs : 1 ≤ x.s
  hk : 1 ≤ x.k
  hbA : x.A.length * x.r ≤ x.bdA.length
  hdb : x.A.length * x.r ≤ x.dbuf.length
  hxb : x.A.length * x.r ≤ x.xbuf.length
  hzb : x.A.length * x.r + x.k ≤ x.zbuf.length
  hib : x.A.length + 2 * x.T + 1 ≤ x.ibuf.length
  hTa : x.T ≤ x.arest.length
  hTb : x.T ≤ x.best.length
  hvO : x.r * x.ibuf.length ≤ x.vOut.length
  hbO : x.r * x.ibuf.length ≤ x.bdOut.length
  hcb : x.T + 1 ≤ x.cb.length
  hmb : x.mb.length = x.p + 1
  hqb : x.qb.length = x.T + 1
  hout : HGraph.chipTreeMaxNodes x.s x.k * (x.T + 1) ≤ x.out.length
  hwD : x.A.length * x.r + x.k + 4 < 2 ^ w
  hwI : x.ibuf.length + 2 < 2 ^ w
  hwA : x.A.length + x.arest.length + 2 < 2 ^ w
  hws : x.s + 2 < 2 ^ w
  hwO : x.out.length + 2 < 2 ^ w
  hwv : x.vOut.length + 1 < 2 ^ w
  hwb : 2 * x.bdOut.length + 2 < 2 ^ w
  hwB : x.best.length + 2 < 2 ^ w

namespace SBDState

variable {G : HGraph ℕ ℕ} {S : SBDState}

/-- **Lemma 10.1 on `torso(p)` from the store.** For an active internal node `p` with an
`(s, k)`-unbreakable torso, a half-edge `h` of `p` toward a neighbor `t`, and `A = {e_t}` with
`e_t = hTorsoE[h]`, the input of Lemma 7.4 on the arena satisfies the pre of Lemma 10.1 with the
store's arrays `eToH` and `hNode` and `nd = p`: the facts of `OkOn` for `R = torso(p)`, the
bounds of the arrays, and a non-empty `R \ A`. The order of `A` is at most `adhsize(𝒯)`, which
bounds the cost. Only the sizes of the work arrays (`BufOk`) and the addresses of the arena
(`LcAddrs`) are left to the caller. -/
theorem ValidAdh.kp101_pre (hVA : S.ValidAdh G) (p : S.ActiveNode)
    (hp : 2 ≤ S.activeTree.degree p) {h : ℕ} (hh : h ∈ S.nodeHalfEdges p.1) {w : ℕ}
    {x : KwMainIn} (hxS : x.S = S.hg) (hxA : x.A = [S.hTorsoE.getD h 0])
    (hU : (hVA.1.toSBD.torso p).IsUnbreakable x.s x.k) (hr : hVA.1.toSBD.adhSize ≤ x.r)
    (hB : x.BufOk w) (hA : LcAddrs w x.L x.S) :
    x.OkOn w (kpR S.eToH S.hNode p.1) ∧
      (∀ e ∈ x.S.toHGraph.edges, e < S.eToH.length ∧ S.eToH.getD e 0 < S.hNode.length) ∧
      (x.S.toHGraph.edgesIn (kpR S.eToH S.hNode p.1) \ x.A.toFinset).Nonempty ∧
      x.S.toHGraph.lam x.A.toFinset ≤ hVA.1.toSBD.adhSize := by
  have hmem := hVA.1.hTorsoE_mem_kpR p hp hh
  have hAf : x.A.toFinset = {S.hTorsoE.getD h 0} := by rw [hxA]; rfl
  refine ⟨⟨?_, ?_, ?_, ?_, hB.hs, hB.hk, ?_, ?_, ?_, hB.hbA, hB.hdb, hB.hxb, hB.hzb, hB.hib,
    hB.hTa, hB.hTb, hB.hvO, hB.hbO, hB.hcb, hB.hmb, hB.hqb, hB.hout, hB.hwD, hB.hwI, hB.hwA,
    hB.hws, hB.hwO, hB.hwv, hB.hwb, hB.hwB, hA⟩, ?_, ?_, ?_⟩
  · rw [hxS]; exact hVA.1.hg_valid
  · rw [hxA]; exact List.nodup_singleton _
  · intro e he
    rw [hxA, List.mem_singleton] at he
    rw [he, hxS]
    exact hmem.1
  · rw [hxS]; exact (arena_rank_le hVA).trans hr
  · rw [hxS]; exact hVA.1.isClosedSet_kpR p.1
  · intro e he
    rw [hxA, List.mem_singleton] at he
    rw [he]
    exact hmem.2
  · rw [hxS]; exact arena_isUnbreakableOn hVA hp hU
  · rw [hxS]; exact hVA.1.eToH_hNode_bounds
  · rw [hxS, hAf]; exact hVA.1.torso_sdiff_nonempty p hp _
  · rw [hxS, hAf]; exact arena_lam_singleton_le hVA hmem.1

end SBDState

end MinorDecomp
