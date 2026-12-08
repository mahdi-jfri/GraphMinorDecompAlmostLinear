module

public import MinorDecomp.Lean.DownSicMain
public import MinorDecomp.Lean.SBDReplaceRewire
import MinorDecomp.Wram.FastArithHook

/-!
# The root of Main Lemma 4.3

The proof of Lemma 9.2 (`lem:algdownwlsemicon`) starts with: "We first turn `𝒯`
into a rooted superbranch decomposition by picking an arbitrary internal node as the root." The
store is always rooted, but its root may be a leaf. `dwRoot` then moves the root to the neighbor
of that leaf, which is internal when `G` has at least three hyperedges
(`SuperbranchDecomp.internals_nonempty`). Only the root and two parent edges change: the
neighbor `p` loses its parent edge, and the old root gets the edge to `p`. The decomposition is the
same, so its adhesions and torsos are the same.

* `Valid.reroot`: the store with the new root is valid;
* `scHyp_of_sbd`: from the output of Main Lemma 4.2 (an `(2k, k)`-unbreakable decomposition with
  adhesion size at most `2k`) with an internal root, the hypotheses of Lemma 9.2 (`ScHyp`);
* `dwRoot_meets`: the program, in `100` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Finset

namespace MinorDecomp

variable {G : HGraph ℕ ℕ}

/-- With at least three hyperedges, a superbranch decomposition has an internal node: a tree all of
whose nodes have degree at most `1` has at most two nodes, since its degrees sum to twice its
number of edges, which is one less than its number of nodes. -/
lemma SuperbranchDecomp.internals_nonempty (𝒯 : SuperbranchDecomp G) (h3 : 3 ≤ G.edges.card) :
    𝒯.internals.Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  obtain ⟨-, hunion⟩ := 𝒯.leaves_disj_internals
  rw [hne, Finset.union_empty] at hunion
  have hc : Fintype.card 𝒯.ι = G.edges.card := by
    rw [← Finset.card_univ, ← hunion, 𝒯.card_leaves_eq_card_edges]
  have hnon : Nonempty 𝒯.ι := Fintype.card_pos_iff.mp (by wr_omega)
  have hT := 𝒯.isTree_of_nonempty hnon
  have hdeg : ∀ t, 𝒯.tree.degree t ≤ 1 := fun t => by
    have ht : t ∈ 𝒯.leaves := by rw [hunion]; exact Finset.mem_univ t
    exact (Finset.mem_filter.mp ht).2
  have hsum := 𝒯.tree.sum_degrees_eq_twice_card_edges
  have hE := hT.card_edgeFinset
  have hle : ∑ v, 𝒯.tree.degree v ≤ ∑ _v : 𝒯.ι, 1 := Finset.sum_le_sum fun v _ => hdeg v
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hle
  wr_omega

namespace SBDState

/-- With at least three hyperedges, the store has an active internal node. -/
lemma Valid.exists_internal {S : SBDState} (hV : S.Valid G) (h3 : 3 ≤ G.edges.card) :
    ∃ x < S.nodeNext, S.nActive.getD x 0 = 1 ∧ S.nIsLeaf.getD x 0 = 0 := by
  obtain ⟨t, ht⟩ : ∃ t : S.ActiveNode, t ∈ hV.toSBD.internals := hV.toSBD.internals_nonempty h3
  have h2 : 2 ≤ S.activeTree.degree t := (Finset.mem_filter.mp ht).2
  refine ⟨t.1, hV.active_lt t.1 t.2.1 t.2.2, t.2.2, ?_⟩
  rcases (hV.leaf_flag t).2 with h | h
  · exact h
  · have := (hV.leaf_flag t).1.mp h
    wr_omega

/-- In a tree, the distance from a leaf `r` with neighbor `p` to another node `y` is one more
than the distance from `p` to `y`: a shortest walk from `r` starts with the edge `rp`. -/
lemma tree_dist_leaf {S : SBDState} (hV : S.Valid G) {r p y : S.ActiveNode}
    (hr : S.activeTree.degree r ≤ 1) (hrp : S.activeTree.Adj r p) (hy : y ≠ r) :
    S.activeTree.dist r y = S.activeTree.dist p y + 1 := by
  have hT := hV.isTree
  apply le_antisymm
  · have h := hT.connected.dist_triangle (u := r) (v := p) (w := y)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hrp] at h
    wr_omega
  · obtain ⟨w, hw⟩ := hT.connected.exists_walk_length_eq_dist r y
    cases w with
    | nil => exact absurd rfl hy
    | @cons _ z _ hrz w' =>
      have hz : z = p := by
        have hcard : (S.activeTree.neighborFinset r).card ≤ 1 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hr
        exact Finset.card_le_one.mp hcard z ((SimpleGraph.mem_neighborFinset ..).mpr hrz) p
          ((SimpleGraph.mem_neighborFinset ..).mpr hrp)
      subst hz
      have := SimpleGraph.dist_le w'
      rw [SimpleGraph.Walk.length_cons] at hw
      wr_omega

/-- The store with the root moved to `p`: `p` loses its parent edge, and the old root gets it. -/
def reroot (S : SBDState) (p : ℕ) : SBDState :=
  { S with
    root := p
    nParEdge := (S.nParEdge.set p 0).set S.root (S.nParEdge.getD p 0) }

/-- The neighbor of the root, read from the first half-edge of the root. -/
def rootNbr (S : SBDState) : ℕ := S.hNode.getD (S.hOpp.getD (S.nEdgeHead.getD S.root 0) 0) 0

/-- The neighbor of a leaf root is an active internal node adjacent to the root. -/
lemma Valid.rootNbr_spec {S : SBDState} (hV : S.Valid G) (hrl : S.nIsLeaf.getD S.root 0 = 1)
    (hint : ∃ x < S.nodeNext, S.nActive.getD x 0 = 1 ∧ S.nIsLeaf.getD x 0 = 0) :
    ∃ hp : S.rootNbr < S.nodeNext, ∃ hpa : S.nActive.getD S.rootNbr 0 = 1,
      S.nIsLeaf.getD S.rootNbr 0 = 0 ∧
      S.activeTree.Adj ⟨S.root, lt_of_lt_of_le hV.root_lt hV.nodeNext_le, hV.root_active⟩
        ⟨S.rootNbr, lt_of_lt_of_le hp hV.nodeNext_le, hpa⟩ := by
  have hlf : isLeafNode S S.root := ⟨hV.root_lt, hV.root_active, hrl⟩
  obtain ⟨-, -, -, -, hNL, hOV, hEE, -, hpN, hpa, hpl, -, hVmem⟩ := leaf_opp_internal hV hint hlf
  have hpl' : S.nIsLeaf.getD S.rootNbr 0 = 0 := hpl
  refine ⟨hpN, hpa, hpl', ?_⟩
  wr_set hL := S.nEdgeHead.getD S.root 0
  wr_set hV' := S.hOpp.getD hL 0
  have hpc : S.rootNbr < S.capN := lt_of_lt_of_le hpN hV.nodeNext_le
  obtain ⟨⟨hact, hpos⟩, hnode⟩ := ((hV.node_dll _ hpc hpa).2.2.1 hV').mp hVmem
  wr_set te := S.hEdge.getD hV' 0
  have hv := hV.te_valid te hact
  have hne : S.root ≠ S.rootNbr := fun h => by rw [h] at hrl; wr_omega
  refine ⟨fun h => hne (congrArg Subtype.val h), te, hact, ?_⟩
  rcases hpos with h | h
  · -- `hV' = 2 te`, so `hL = 2 te + 1`.
    have hL1 : hL = 2 * te + 1 := by rw [← hOV, h]; exact hv.2.2.2.2.2.1
    right
    exact ⟨by rw [← h]; exact hnode, by rw [← hL1]; exact hNL⟩
  · have hL0 : hL = 2 * te := by rw [← hOV, h]; exact hv.2.2.2.2.2.2.1
    left
    exact ⟨by rw [← hL0]; exact hNL, by rw [← h]; exact hnode⟩

/-- **The new root.** Moving a leaf root to its neighbor keeps the store valid. -/
theorem Valid.reroot {S : SBDState} (hV : S.Valid G) (hrl : S.nIsLeaf.getD S.root 0 = 1)
    (hint : ∃ x < S.nodeNext, S.nActive.getD x 0 = 1 ∧ S.nIsLeaf.getD x 0 = 0) :
    (S.reroot S.rootNbr).Valid G := by
  obtain ⟨hpN, hpa, hpl, hadj⟩ := hV.rootNbr_spec hrl hint
  wr_set p := S.rootNbr with hp_def
  wr_set r := S.root with hr_def
  have hrc : r < S.capN := lt_of_lt_of_le hV.root_lt hV.nodeNext_le
  have hpc : p < S.capN := lt_of_lt_of_le hpN hV.nodeNext_le
  let rN : S.ActiveNode := ⟨r, hrc, hV.root_active⟩
  let pN : S.ActiveNode := ⟨p, hpc, hpa⟩
  have hrp : r ≠ p := fun h => by rw [h] at hrl; wr_omega
  have hrdeg : S.activeTree.degree rN ≤ 1 := (hV.leaf_flag rN).1.mp hrl
  have hlen : S.nParEdge.length = S.capN := hV.len_nParEdge
  have hpar_r : ((S.nParEdge.set p 0).set r (S.nParEdge.getD p 0)).getD r 0 =
      S.nParEdge.getD p 0 := by
    rw [List.getD_eq_getElem _ _ (by simp [hlen, hrc]), List.getElem_set_self]
  have hpar_p : ((S.nParEdge.set p 0).set r (S.nParEdge.getD p 0)).getD p 0 = 0 := by
    rw [List.getD_eq_getElem _ _ (by simp [hlen, hpc]), List.getElem_set_ne hrp,
      List.getElem_set_self]
  have hpar_x : ∀ x, x ≠ r → x ≠ p →
      ((S.nParEdge.set p 0).set r (S.nParEdge.getD p 0)).getD x 0 = S.nParEdge.getD x 0 := by
    intro x hxr hxp
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hxr),
      List.getElem?_set_ne (Ne.symm hxp)]
  -- The old parent of `p` is the old root.
  obtain ⟨hteA, pp, hpp, hends, hbr⟩ := hV.par_nonroot pN (Ne.symm hrp)
  have hpp_r : pp = rN := by
    have h1 : S.activeTree.dist rN pp < S.activeTree.dist rN pN := hbr
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at h1
    have h0 : S.activeTree.dist rN pp = 0 := by wr_omega
    rcases SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0 with h | h
    · exact h.symm
    · exact absurd (hV.isTree.connected.preconnected rN pp) h
  subst hpp_r
  have hq_r : (S.reroot p).nParEdge.getD rN.1 0 = S.nParEdge.getD p 0 := hpar_r
  exact
    { hV with
      len_nParEdge := by
        show ((S.nParEdge.set p 0).set r (S.nParEdge.getD p 0)).length = S.capN
        simp [hlen]
      root_lt := hpN
      root_active := hpa
      par_root := hpar_p
      par_nonroot := by
        intro x hx
        have hx' : x.1 ≠ p := hx
        by_cases hxr : x.1 = r
        · have hxe : x = rN := Subtype.ext hxr
          subst hxe
          simp only [hq_r]
          refine ⟨hteA, pN, hadj, hends.symm, ?_⟩
          show S.activeTree.dist pN pN < S.activeTree.dist pN rN
          rw [SimpleGraph.dist_self, SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm]
          wr_omega
        · have hq_x : (S.reroot p).nParEdge.getD x.1 0 = S.nParEdge.getD x.1 0 :=
            hpar_x x.1 hxr hx'
          simp only [hq_x]
          obtain ⟨h1, px, h2, h3, h4⟩ := hV.par_nonroot x hxr
          refine ⟨h1, px, h2, h3, ?_⟩
          have h4' : S.activeTree.dist rN px < S.activeTree.dist rN x := h4
          have hxr' : x ≠ rN := fun h => hxr (congrArg Subtype.val h)
          have hpxr : px ≠ rN := by
            intro h
            subst h
            have hcard : (S.activeTree.neighborFinset rN).card ≤ 1 := by
              rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hrdeg
            have := Finset.card_le_one.mp hcard x ((SimpleGraph.mem_neighborFinset ..).mpr h2.symm)
              pN ((SimpleGraph.mem_neighborFinset ..).mpr hadj)
            exact hx' (congrArg Subtype.val this)
          have e1 : S.activeTree.dist rN x = S.activeTree.dist pN x + 1 :=
            tree_dist_leaf hV hrdeg hadj hxr'
          have e2 : S.activeTree.dist rN px = S.activeTree.dist pN px + 1 :=
            tree_dist_leaf hV hrdeg hadj hpxr
          show S.activeTree.dist pN px < S.activeTree.dist pN x
          wr_omega }

/-- The adhesions do not change. -/
lemma ValidAdh.reroot {S : SBDState} (hVA : S.ValidAdh G) (hrl : S.nIsLeaf.getD S.root 0 = 1)
    (hint : ∃ x < S.nodeNext, S.nActive.getD x 0 = 1 ∧ S.nIsLeaf.getD x 0 = 0) :
    (S.reroot S.rootNbr).ValidAdh G := by
  obtain ⟨hV, hA⟩ := hVA
  exact ⟨hV.reroot hrl hint, fun te hte => hA te hte⟩

/-- **The input of Lemma 9.2** from the output of Main Lemma 4.2 with an internal root. -/
lemma scHyp_of_sbd {k : ℕ} {S : SBDState} (hk : 1 ≤ k) (hVA : S.ValidAdh G)
    (hunbr : hVA.1.toSBD.IsUnbreakable (2 * k) k) (hadh : hVA.1.toSBD.adhSize ≤ 2 * k)
    (hroot : S.nIsLeaf.getD S.root 0 = 0) : ScHyp G k S := by
  refine ⟨hk, hVA, fun hV => hadh, hroot, fun x hx hxa hxl => ?_⟩
  have hV := hVA.1
  let xN : S.ActiveNode := ⟨x, hx, hxa⟩
  have h2 : 2 ≤ S.activeTree.degree xN := by
    by_contra h
    have := (hV.leaf_flag xN).1.mpr (by wr_omega)
    rw [hxl] at this
    exact absurd this (by wr_omega)
  rw [bagOf_eq hV xN]
  exact hunbr xN h2

/-- From the output of Main Lemma 4.2, the store with the new root has the hypotheses of
Lemma 9.2. -/
lemma scHyp_reroot {k : ℕ} {S : SBDState} (hk : 1 ≤ k) (hVA : S.ValidAdh G)
    (hunbr : hVA.1.toSBD.IsUnbreakable (2 * k) k) (hadh : hVA.1.toSBD.adhSize ≤ 2 * k)
    (h3 : 3 ≤ G.edges.card) (hrl : S.nIsLeaf.getD S.root 0 = 1) :
    ScHyp G k (S.reroot S.rootNbr) := by
  have hint := hVA.1.exists_internal h3
  have hVA' := hVA.reroot hrl hint
  obtain ⟨hpN, hpa, hpl, -⟩ := hVA.1.rootNbr_spec hrl hint
  exact scHyp_of_sbd hk hVA' hunbr hadh hpl

/-- The room used by the new root: none. -/
lemma DwRes.reroot {L : SBDLayout} {w : ℕ} {S : SBDState} (hA : L.AddrsOk S w) (p : ℕ) :
    DwRes L w S 0 (S.reroot p) :=
  ⟨hA.of_same_caps rfl rfl rfl rfl rfl rfl rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_add_right _ _,
    Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
    Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, rfl⟩

end SBDState

/-! ## The program -/

/-- **The root.** If the root is a leaf, move it to its neighbor. -/
wram_def dwRoot (sbdDescP) {
  hdrP := mem[sbdDescP]
  leafP := mem[sbdDescP + 3]
  parP := mem[sbdDescP + 7]
  headP := mem[sbdDescP + 8]
  hNodeP := mem[sbdDescP + 12]
  hOppP := mem[sbdDescP + 13]
  r := mem[hdrP + 4]
  lf := mem[leafP + r]
  he := 0
  op := 0
  nb := 0
  pe := 0
  if lf == 0 {
  } else {
    he := mem[headP + r]
    op := mem[hOppP + he]
    nb := mem[hNodeP + op]
    pe := mem[parP + nb]
    mem[parP + nb] := 0
    mem[parP + r] := pe
    mem[hdrP + 4] := nb
  }
  return 0
}

/-- The input of `dwRoot`: the store `S` of a decomposition of `G`, and `k`. -/
structure DwRtIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  k : ℕ
  S : SBDState

open SBDState in
/-- **The root.** From the output of Main Lemma 4.2 for `G` with at least three hyperedges,
`dwRoot` reaches the hypotheses of Lemma 9.2 (`ScHyp`) on the same arrays, with no new entries. -/
def dwRootSpec (w : ℕ) : Spec DwRtIn where
  pre := fun x args =>
    ⌜args = [x.L.descP] ∧ 1 ≤ x.k ∧
      (∃ hVA : x.S.ValidAdh x.G, hVA.1.toSBD.IsUnbreakable (2 * x.k) x.k ∧
        hVA.1.toSBD.adhSize ≤ 2 * x.k) ∧
      3 ≤ x.G.edges.card ∧ x.L.AddrsOk x.S w⌝ * sbdAssn x.L x.S
  post := fun x args _ => ⨆ (S' : SBDState),
    ⌜args = [x.L.descP] ∧ ScHyp x.G x.k S' ∧ DwRes x.L w x.S 0 S'⌝ * sbdAssn x.L S'

open SBDState in
set_option maxHeartbeats 1600000 in
theorem dwRoot_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some dwRoot) :
    Meets w p f ((dwRootSpec w).withCost fun _ _ => 150) := by
  sep_enter ⟨G, L, k, S⟩ with hk hSb h3 hAd
  obtain ⟨hVA, hunbr, hadh⟩ := hSb
  have hV : S.Valid G := hVA.1
  have hD := hAd.descP; have hH := hAd.hdrP
  have hrc : S.root < S.capN := lt_of_lt_of_le hV.root_lt hV.nodeNext_le
  have hrl : S.root < S.nIsLeaf.length := by rw [hV.len_nIsLeaf]; exact hrc
  have hlg : S.nIsLeaf[S.root]'hrl = S.nIsLeaf.getD S.root 0 :=
    (List.getD_eq_getElem _ _ _).symm
  sep_apply (sbdAssn_unfold L S)
  sep_apply (sbd_list_23_eq L)
  sep_apply (sbd_list_five_eq L.hdrP S.nodeNext S.teNext S.adhNext S.vNext S.root)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (sbdNodeAssn_unfold L S)
  sep_step; rw [hlg] at *; subst lf
  sep_step; sep_step; sep_step; sep_step
  sep_step
  · -- The root is internal: nothing changes.
    have hroot : S.nIsLeaf.getD S.root 0 = 0 := by assumption
    sep_apply (sbd_list_five_eq L.hdrP S.nodeNext S.teNext S.adhNext S.vNext S.root).symm
    sep_apply (sbd_list_23_eq L).symm
    sep_apply (sbdNodeAssn_unfold L S).symm
    sep_apply (sbdAssn_unfold L S).symm
    have hH0 : ScHyp G k S := scHyp_of_sbd hk hVA hunbr hadh hroot
    have hR0 : DwRes L w S 0 S := DwRes.init hAd
    sep_run
  · -- The root is a leaf: move it to its neighbor.
    have hrl1 : S.nIsLeaf.getD S.root 0 = 1 := by
      have h0 : S.nIsLeaf.getD S.root 0 ≠ 0 := by assumption
      rcases (hV.leaf_flag ⟨S.root, hrc, hV.root_active⟩).2 with h | h
      · exact absurd h h0
      · exact h
    have hint := hV.exists_internal h3
    have hlf : isLeafNode S S.root := ⟨hV.root_lt, hV.root_active, hrl1⟩
    obtain ⟨hL1, hL2, hV1, hV2, -, -, -, -, hpN, -, -, -, -⟩ := leaf_opp_internal hV hint hlf
    have hTE := hV.teNext_le
    have hpc : S.rootNbr < S.capN := lt_of_lt_of_le hpN hV.nodeNext_le
    have hrh : S.root < S.nEdgeHead.length := by rw [hV.len_nEdgeHead]; exact hrc
    have hhg : S.nEdgeHead[S.root]'hrh = S.nEdgeHead.getD S.root 0 :=
      (List.getD_eq_getElem _ _ _).symm
    have hho : S.nEdgeHead.getD S.root 0 < S.hOpp.length := by rw [hV.len_hOpp]; wr_omega
    have hog : S.hOpp[S.nEdgeHead.getD S.root 0]'hho =
        S.hOpp.getD (S.nEdgeHead.getD S.root 0) 0 := (List.getD_eq_getElem _ _ _).symm
    have hon : S.hOpp.getD (S.nEdgeHead.getD S.root 0) 0 < S.hNode.length := by
      rw [hV.len_hNode]; wr_omega
    have hng : S.hNode[S.hOpp.getD (S.nEdgeHead.getD S.root 0) 0]'hon = S.rootNbr :=
      (List.getD_eq_getElem _ _ _).symm
    have hpp : S.rootNbr < S.nParEdge.length := by rw [hV.len_nParEdge]; exact hpc
    have hpg : S.nParEdge[S.rootNbr]'hpp = S.nParEdge.getD S.rootNbr 0 :=
      (List.getD_eq_getElem _ _ _).symm
    have hA_nP : L.nParEdgeP + S.nParEdge.length < 2 ^ w := by
      rw [hV.len_nParEdge]; exact hAd.nParEdgeP
    have hrp' : S.root < S.nParEdge.length := by rw [hV.len_nParEdge]; exact hrc
    sep_step
    sep_step; rw [hhg] at hhe; subst hhe
    sep_apply (sbdEdgeAssn_unfold L S)
    sep_step
    sep_step; rw [hog] at hop; subst hop
    sep_step
    sep_step; rw [hng] at hnb; subst hnb
    sep_step
    sep_step; rw [hpg] at hpe; subst hpe
    sep_step
    sep_step; sep_step; sep_step; sep_step; sep_step
    have hH1 : ScHyp G k (S.reroot S.rootNbr) := scHyp_reroot hk hVA hunbr hadh h3 hrl1
    have hR1 : DwRes L w S 0 (S.reroot S.rootNbr) := DwRes.reroot hAd _
    wr_set S1 : SBDState := S.reroot S.rootNbr with hS1
    sep_apply (sbdEdgeAssn_unfold L S).symm
    rw [show sbdEdgeAssn L S = sbdEdgeAssn L S1 from rfl,
      show sbdAdhAssn L S = sbdAdhAssn L S1 from rfl,
      show sbdArenaAssn L S = sbdArenaAssn L S1 from rfl]
    sep_apply (sbdNodeAssn_unfold L S1).symm
    sep_apply (sbd_list_five_eq L.hdrP S.nodeNext S.teNext S.adhNext S.vNext S.rootNbr).symm
    rw [show [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.rootNbr] =
      [S1.nodeNext, S1.teNext, S1.adhNext, S1.vNext, S1.root] from rfl]
    sep_apply (sbd_list_23_eq L).symm
    sep_apply (sbdAssn_unfold L S1).symm
    clear_value S1
    sep_exists S1

end MinorDecomp
