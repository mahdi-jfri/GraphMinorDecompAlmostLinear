module

public import MinorDecomp.Lean.CombineAlgoPhase3
import MinorDecomp.Lean.SBDMath
import MinorDecomp.Wram.FastArithHook

/-!
# Main Lemma 4.8: linear-time stitching of torso `k`-lean tree decompositions

This file completes the Word-RAM formalization of **Korhonen, Main Lemma 4.8**
(`the:highlevel:leanimplication`) of Tuukka Korhonen, *Linear-Time
Algorithms for `k`-Edge-Connected Components, `k`-Lean Tree Decompositions, and More*,
arXiv:2411.02658v1:

> Let `G` be a normal hypergraph, `k ≥ 1`, and `(T, L)` a superbranch decomposition of `G` whose
> internal separations have order `< k` and are doubly well-linked. Given for every internal node
> `t ∈ V_int(T)` a `k`-lean tree decomposition `T_t` of `P(torso(t))`, there is a deterministic
> algorithm computing a `k`-lean tree decomposition `T'` of `P(G)` in time
> `O((k + rk(G))‖G‖ + ∑_{t ∈ V_int(T)} ‖T_t‖)`.

The top-level procedure `combineMain` (one program for all parameters `k`, `G`, `S`, `tds`)
executes four linear-time phases:
1. `combineComputeOff`: compute global bag offsets `nodeOff[t]` and `N_bag = ∑_t |V(T_t)|`.
2. `combineAttachLoop`: initialize Lemma 3.16 (`cliqInit`) and query (`cliqQuery`) every
   internal half-edge adhesion to fill `attHalf`.
3. `combineEmitTorsoBagsLoop` & `combineEmitTorsoEdgesLoop`: emit relabelled torso bags and
   shifted torso tree edges into `(outBagOff, outBagData, outEdge)`.
4. `combineEmitAdhLoop`: emit adhesion nodes `α_{xy}` and incident edges `(α_{xy}, c_{xy})`,
   `(α_{xy}, c_{yx})`.

All 21 procedures are linked into a single deterministic `Module String` (`combineMainMod`,
`combineMainMod_noRand`), with exact correctness (`D'.IsLean PG k` via `combineOutTD_isLean`)
and an exact step cost (`combineMainMod_meets`).
-/

@[expose] public section

open Finset WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Linear running-time analysis for Main Lemma 4.8 -/

/-- Exact cost of `combineMain`. -/
def combineMainCost (S : SBDState) (tds : ℕ → TorsoTDData) : ℕ :=
  540 * combineIntSum S (fun t => (tds t).tdSize) S.nodeNext +
  140 * combineIntSum S (fun t => combineNodeHalfWork S (S.nodeHalfEdges t)) S.nodeNext +
  40 * combineAdhBagWords S S.teNext +
  760 * S.nodeNext + 200 * S.teNext + 500

/-- For every active internal node `x`, `combineNodeHalfWork S (S.nodeHalfEdges x.1)` equals the
torso size `‖torso(x)‖`. -/
lemma combineNodeHalfWork_eq_torso_size {G : HGraph ℕ ℕ} {S : SBDState} (hVA : S.ValidAdh G)
    {x : S.ActiveNode} (hx : 2 ≤ S.activeTree.degree x) :
    combineNodeHalfWork S (S.nodeHalfEdges x.1) = ((hVA.1.toSBD).torso x).size := by
  have hV := hVA.1
  have hmap : ∀ (ls : List ℕ) (f : ℕ → ℕ), (ls.map fun h => f h + 1).sum = (ls.map f).sum + ls.length := by
    intro ls f
    induction ls with
    | nil => rfl
    | cons a as ih => simp [ih]; wr_omega
  unfold combineNodeHalfWork
  rw [hmap, (hV.node_dll x.1 x.2.1 x.2.2).2.1, Nat.add_comm, ← hV.node_size_eq x hx]
  exact SBDState.nSize_eq_torso_size hV hVA.2 hx

/-- Summing `combineNodeHalfWork` over all active internal nodes equals `∑_{t ∈ V_int} ‖torso(t)‖`. -/
lemma combineIntSum_halfWork_eq_sum_torso_size {G : HGraph ℕ ℕ} {S : SBDState} (hVA : S.ValidAdh G) :
    combineIntSum S (fun t => combineNodeHalfWork S (S.nodeHalfEdges t)) S.nodeNext =
      ∑ t ∈ hVA.1.toSBD.internals, (hVA.1.toSBD.torso t).size := by
  classical
  have hV := hVA.1
  let 𝒯 := hV.toSBD
  have hInt_act : ∀ t ∈ combineIntNums S S.nodeNext, t < S.capN ∧ S.nActive.getD t 0 = 1 := by
    intro t ht; rw [mem_combineIntNums] at ht
    exact ⟨lt_of_lt_of_le ht.1 hV.nodeNext_le, ht.2.1⟩
  let f : ℕ → ℕ := fun t => combineNodeHalfWork S (S.nodeHalfEdges t)
  have hsum_finset : combineIntSum S f S.nodeNext =
      ∑ t ∈ (combineIntNums S S.nodeNext).toFinset, f t := by
    unfold combineIntSum
    rw [← List.sum_toFinset _ (combineIntNums_nodup S S.nodeNext)]
  rw [hsum_finset]
  symm
  refine Finset.sum_nbij (fun t : hV.toSBD.ι => t.1) ?_ ?_ ?_ ?_
  · intro t ht
    have hdeg : 2 ≤ S.activeTree.degree t := by
      have ht' : 2 ≤ hV.toSBD.tree.degree t := (Finset.mem_filter.mp ht).2
      convert ht' using 1
      exact congrArg (@SimpleGraph.degree S.ActiveNode S.activeTree t) (Subsingleton.elim _ _)
    have hnl : S.nIsLeaf.getD t.1 0 = 0 := by
      have hne1 : S.nIsLeaf.getD t.1 0 ≠ 1 := fun h => by
        have hle := (hV.leaf_flag t).1.mp h
        have hle' : S.activeTree.degree t ≤ 1 := by
          convert hle using 1
          exact congrArg (@SimpleGraph.degree S.ActiveNode S.activeTree t) (Subsingleton.elim _ _)
        wr_omega
      rcases (hV.leaf_flag t).2 with h | h <;> wr_omega
    rw [List.mem_toFinset, mem_combineIntNums]
    exact ⟨hV.active_lt t.1 t.2.1 t.2.2, t.2.2, hnl⟩
  · intro a _ b _ hab; exact Subtype.ext hab
  · intro x hx
    rw [Finset.mem_coe, List.mem_toFinset, mem_combineIntNums] at hx
    have hact := hInt_act x ((mem_combineIntNums S).mpr hx)
    let xN : hV.toSBD.ι := ⟨x, hact.1, hact.2⟩
    have hdeg : 2 ≤ S.activeTree.degree xN := by
      have hnot : ¬ S.activeTree.degree xN ≤ 1 := fun hle => by
        have h1 := (hV.leaf_flag xN).1.mpr hle
        dsimp only [xN] at h1; wr_omega
      wr_omega
    have hmem : xN ∈ hV.toSBD.internals := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      convert hdeg using 1
      exact congrArg (@SimpleGraph.degree S.ActiveNode S.activeTree xN) (Subsingleton.elim _ _)
    exact ⟨xN, Finset.mem_coe.mpr hmem, rfl⟩
  · intro t ht
    have hdeg : 2 ≤ S.activeTree.degree t := by
      have ht' : 2 ≤ hV.toSBD.tree.degree t := (Finset.mem_filter.mp ht).2
      convert ht' using 1
      exact congrArg (@SimpleGraph.degree S.ActiveNode S.activeTree t) (Subsingleton.elim _ _)
    exact (combineNodeHalfWork_eq_torso_size hVA hdeg).symm

/-- Every adhesion of `hV.toSBD` has size at most `k + G.rank`. -/
lemma combine_adhSize_le {G : HGraph ℕ ℕ} {PG : Graph} {k : ℕ} {S : SBDState}
    {tds : ℕ → TorsoTDData} (hPre : CombineMainPre G PG k S tds) :
    hPre.hVA.1.toSBD.adhSize ≤ k + G.rank := by
  classical
  wr_set 𝒯 := hPre.hVA.1.toSBD
  unfold SuperbranchDecomp.adhSize
  apply Finset.sup_le
  rintro ⟨x, y⟩ _
  dsimp only
  split_ifs with hadj
  · by_cases hx : 2 ≤ 𝒯.tree.degree x
    · by_cases hy : 2 ≤ 𝒯.tree.degree y
      · have hdeg_eq : ∀ u : 𝒯.ι, 𝒯.tree.degree u = hPre.hVA.1.toSBD.tree.degree u := fun u =>
          congrArg (@SimpleGraph.degree 𝒯.ι 𝒯.tree u) (Subsingleton.elim _ _)
        have h1 := hPre.hInt_adh x y hadj (by rwa [← hdeg_eq x]) (by rwa [← hdeg_eq y])
        change (𝒯.adh x y).card < k at h1
        wr_omega
      · -- `y` is a leaf: `adh x y ⊆ G.inc (leafVal y)` of card `≤ G.rank`.
        have hy_le : 𝒯.tree.degree y ≤ 1 := by wr_omega
        have hsub : 𝒯.adh x y ⊆ G.inc (𝒯.leafVal y hy_le) := by
          have h1 := 𝒯.adh_subset_bag_left hadj.symm
          rw [𝒯.adh_symm hadj] at h1
          have hbag : 𝒯.bag y = G.inc (𝒯.leafVal y hy_le) := by
            unfold SuperbranchDecomp.bag; rw [dite_eq_left hy_le]
          rwa [hbag] at h1
        have hle1 := Finset.card_le_card hsub
        have hle2 : (G.inc (𝒯.leafVal y hy_le)).card ≤ G.rank :=
          Finset.le_sup (f := fun e => (G.inc e).card) (𝒯.leafVal_mem y hy_le)
        wr_omega
    · -- `x` is a leaf: `adh x y ⊆ G.inc (leafVal x)` of card `≤ G.rank`.
      have hx_le : 𝒯.tree.degree x ≤ 1 := by wr_omega
      have hsub : 𝒯.adh x y ⊆ G.inc (𝒯.leafVal x hx_le) := by
        have h1 := 𝒯.adh_subset_bag_left hadj
        have hbag : 𝒯.bag x = G.inc (𝒯.leafVal x hx_le) := by
          unfold SuperbranchDecomp.bag; rw [dite_eq_left hx_le]
        rwa [hbag] at h1
      have hle1 := Finset.card_le_card hsub
      have hle2 : (G.inc (𝒯.leafVal x hx_le)).card ≤ G.rank :=
        Finset.le_sup (f := fun e => (G.inc e).card) (𝒯.leafVal_mem x hx_le)
      wr_omega
  · exact Nat.zero_le _

/-- Total adhesion bag words over internal tree edges is bounded by the total internal half-edge work. -/
lemma combineAdhBagWords_le_halfWork {G : HGraph ℕ ℕ} {S : SBDState} (hV : S.Valid G) :
    combineAdhBagWords S S.teNext ≤
      combineIntSum S (fun t => combineNodeHalfWork S (S.nodeHalfEdges t)) S.nodeNext := by
  classical
  -- Group each `te ∈ combineIntTENums S S.teNext` under its endpoint `x = hNode[2*te]`.
  let E := (combineIntTENums S S.teNext).toFinset
  let V := (combineIntNums S S.nodeNext).toFinset
  have hL : combineAdhBagWords S S.teNext = ∑ te ∈ E, S.teAdhLen.getD te 0 := by
    unfold combineAdhBagWords combineEdgeSum
    rw [← List.sum_toFinset _ (combineIntTENums_nodup S S.teNext)]
  have hR : combineIntSum S (fun t => combineNodeHalfWork S (S.nodeHalfEdges t)) S.nodeNext =
      ∑ t ∈ V, combineNodeHalfWork S (S.nodeHalfEdges t) := by
    unfold combineIntSum
    rw [← List.sum_toFinset _ (combineIntNums_nodup S S.nodeNext)]
  rw [hL, hR]
  have hmap_mem : ∀ te ∈ E, S.hNode.getD (2 * te) 0 ∈ V := by
    intro te hte
    rw [List.mem_toFinset, mem_combineIntTENums] at hte
    have hact : S.isActiveTE te := ⟨hte.2.1, hte.1, hte.2.2.1⟩
    obtain ⟨hu_lt, hu_act, _, _, _, _, _, _, _⟩ := hV.te_valid te hact
    rw [List.mem_toFinset, mem_combineIntNums]
    exact ⟨hu_lt, hu_act, hte.2.2.2.1⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap_mem]
  refine Finset.sum_le_sum fun t ht => ?_
  rw [List.mem_toFinset, mem_combineIntNums] at ht
  have ht_cap : t < S.capN := lt_of_lt_of_le ht.1 hV.nodeNext_le
  have hdll := hV.node_dll t ht_cap ht.2.1
  have hHW : combineNodeHalfWork S (S.nodeHalfEdges t) =
      ∑ h ∈ (S.nodeHalfEdges t).toFinset, (S.teAdhLen.getD (S.hEdge.getD h 0) 0 + 1) := by
    unfold combineNodeHalfWork
    rw [← List.sum_toFinset _ hdll.1.nodup]
  rw [hHW]
  -- Map `te ↦ 2 * te` injectively into `(S.nodeHalfEdges t).toFinset`.
  have hinj : Set.InjOn (fun te => 2 * te) (E.filter fun te => S.hNode.getD (2 * te) 0 = t) := by
    intro a _ b _ hab; dsimp only at hab; wr_omega
  have hsub : (E.filter fun te => S.hNode.getD (2 * te) 0 = t).image (fun te => 2 * te) ⊆
      (S.nodeHalfEdges t).toFinset := by
    intro h hh
    obtain ⟨te, hte, rfl⟩ := Finset.mem_image.mp hh
    rw [Finset.mem_filter] at hte
    have hte_mem := (mem_combineIntTENums S).mp (List.mem_toFinset.mp hte.1)
    have hact : S.isActiveTE te := ⟨hte_mem.2.1, hte_mem.1, hte_mem.2.2.1⟩
    have hedge0 := (hV.te_valid te hact).2.2.2.2.2.2.2.1
    rw [List.mem_toFinset, hdll.2.2.1]
    exact ⟨⟨hedge0.symm ▸ hact, Or.inl (by rw [hedge0])⟩, hte.2⟩
  calc ∑ te ∈ E.filter (fun te => S.hNode.getD (2 * te) 0 = t), S.teAdhLen.getD te 0
      ≤ ∑ te ∈ E.filter (fun te => S.hNode.getD (2 * te) 0 = t),
          (S.teAdhLen.getD (S.hEdge.getD (2 * te) 0) 0 + 1) := by
        refine Finset.sum_le_sum fun te hte => ?_
        rw [Finset.mem_filter] at hte
        have hte_mem := (mem_combineIntTENums S).mp (List.mem_toFinset.mp hte.1)
        have hact : S.isActiveTE te := ⟨hte_mem.2.1, hte_mem.1, hte_mem.2.2.1⟩
        have hedge0 := (hV.te_valid te hact).2.2.2.2.2.2.2.1
        rw [hedge0]; wr_omega
    _ = ∑ h ∈ (E.filter fun te => S.hNode.getD (2 * te) 0 = t).image (fun te => 2 * te),
          (S.teAdhLen.getD (S.hEdge.getD h 0) 0 + 1) := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ h ∈ (S.nodeHalfEdges t).toFinset, (S.teAdhLen.getD (S.hEdge.getD h 0) 0 + 1) :=
        Finset.sum_le_sum_of_subset hsub

/-- **Main Lemma 4.8 linear cost bound** (general valid store `S`). -/
theorem combineMainCost_le {G : HGraph ℕ ℕ} {PG : Graph} {k : ℕ} {S : SBDState}
    {tds : ℕ → TorsoTDData} (hPre : CombineMainPre G PG k S tds) :
    combineMainCost S tds ≤
      800 * (S.nodeNext + S.teNext +
        (k + G.rank + 1) * (G.size + 1) +
        combineIntSum S (fun t => (tds t).tdSize) S.nodeNext + 1) := by
  have hVA := hPre.hVA
  have hHW := combineIntSum_halfWork_eq_sum_torso_size hVA
  have hsum_torso := hVA.1.toSBD.sum_torso_size_le
  have hadh_le := combine_adhSize_le hPre
  have hAdhW := combineAdhBagWords_le_halfWork hVA.1
  have hEdges_le_size : G.edges.card ≤ G.size := Nat.le_add_right _ _
  have hprod : 3 * (hVA.1.toSBD.adhSize + 1) * G.edges.card ≤ 3 * ((k + G.rank + 1) * (G.size + 1)) := by
    have h1 : hVA.1.toSBD.adhSize + 1 ≤ k + G.rank + 1 := by wr_omega
    have h2 : (hVA.1.toSBD.adhSize + 1) * G.edges.card ≤ (k + G.rank + 1) * (G.size + 1) :=
      Nat.mul_le_mul h1 (by wr_omega)
    calc 3 * (hVA.1.toSBD.adhSize + 1) * G.edges.card
        = 3 * ((hVA.1.toSBD.adhSize + 1) * G.edges.card) := by ring
      _ ≤ 3 * ((k + G.rank + 1) * (G.size + 1)) := Nat.mul_le_mul_left 3 h2
  have hHW_le : combineIntSum S (fun t => combineNodeHalfWork S (S.nodeHalfEdges t)) S.nodeNext ≤
      3 * ((k + G.rank + 1) * (G.size + 1)) := by
    rw [hHW]; exact le_trans hsum_torso hprod
  unfold combineMainCost
  wr_omega

/-! ## Top-level procedure `combineMain` -/

/-- **Korhonen, Main Lemma 4.8 (`the:highlevel:leanimplication`)**:
one deterministic Word-RAM program for all parameters `k`, `G`, `S`, `tds`.
Reads `S` via its descriptor `sbdDescP`, computes bag offsets, finds attachment bags via Lemma 3.16,
emits relabelled torso bags/edges and adhesion bags/edges into `(outBagOffP, outBagDataP, outEdgeP)`,
and returns the total node count `K' = D'.k`. -/
wram_def combineMain (offP attachP emitBagsP emitEdgesP emitAdhP : ℕ)
    (sbdDescP, tdDescP, nodeOffP, adhBufP, attHalfP, tankP, outBagOffP, outBagDataP, outEdgeP) {
  hdrP := mem[sbdDescP]
  nActiveP := mem[sbdDescP + 2]
  nIsLeafP := mem[sbdDescP + 3]
  nEdgeHeadP := mem[sbdDescP + 8]
  teActiveP := mem[sbdDescP + 9]
  teAdhHeadP := mem[sbdDescP + 10]
  hNodeP := mem[sbdDescP + 12]
  hOppP := mem[sbdDescP + 13]
  hEdgeP := mem[sbdDescP + 14]
  hNextP := mem[sbdDescP + 16]
  aVertP := mem[sbdDescP + 18]
  aNextP := mem[sbdDescP + 19]
  gMarkP := mem[sbdDescP + 22]
  nodeNext := mem[hdrP]
  teNext := mem[hdrP + 1]
  nBag := offP(nActiveP, nIsLeafP, tdDescP, nodeOffP, nodeNext)
  hp := attachP(nActiveP, nIsLeafP, nEdgeHeadP, teAdhHeadP, hOppP, hEdgeP, hNodeP, hNextP,
                aVertP, aNextP, gMarkP, tdDescP, nodeOffP, adhBufP, attHalfP, tankP, nodeNext)
  mem[outBagOffP] := 0
  wordCur := emitBagsP(nActiveP, nIsLeafP, tdDescP, outBagOffP, outBagDataP, nodeNext)
  edgeWordCur := emitEdgesP(nActiveP, nIsLeafP, tdDescP, outEdgeP, nodeNext)
  kOut := emitAdhP(nIsLeafP, teActiveP, teAdhHeadP, hNodeP, aVertP, aNextP, attHalfP,
                   outBagOffP, outBagDataP, outEdgeP, teNext, nBag, wordCur, edgeWordCur)
  return kOut
}

/-- Input bundle for `combineMain`. -/
structure CombineMainIn where
  G : HGraph ℕ ℕ
  PG : Graph
  k : ℕ
  L : SBDLayout
  S : SBDState
  tds : ℕ → TorsoTDData
  nodeOff0 : List ℕ
  adhBuf0 : List ℕ
  attHalf0 : List ℕ
  tankRem : ℕ
  outBagOff0 : List ℕ
  outBagData0 : List ℕ
  outEdge0 : List ℕ

/-- Address-fit conditions for `combineMain` on the arrays of `S` (direct `< 2 ^ w` bounds,
independent of `k` and `G`). -/
structure CombineSBDAddrs (L : SBDLayout) (S : SBDState) (w : ℕ) : Prop where
  descP : L.descP + 23 < 2 ^ w
  hdrP : L.hdrP + 5 < 2 ^ w
  nActiveP : L.nActiveP + S.capN < 2 ^ w
  nIsLeafP : L.nIsLeafP + S.capN < 2 ^ w
  nEdgeHeadP : L.nEdgeHeadP + S.capN < 2 ^ w
  teActiveP : L.teActiveP + S.capTE < 2 ^ w
  teAdhHeadP : L.teAdhHeadP + S.capTE < 2 ^ w
  hNodeP : L.hNodeP + 2 * S.capTE < 2 ^ w
  hOppP : L.hOppP + 2 * S.capTE < 2 ^ w
  hEdgeP : L.hEdgeP + 2 * S.capTE < 2 ^ w
  hNextP : L.hNextP + 2 * S.capTE < 2 ^ w
  aVertP : L.aVertP + S.capA < 2 ^ w
  aNextP : L.aNextP + S.capA < 2 ^ w
  gMarkP : L.gMarkP + S.capVG < 2 ^ w

/-- **Specification of Korhonen, Main Lemma 4.8 (`combineMainSpec`)**:
Given a valid superbranch decomposition `S` of a normal hypergraph `G` whose internal separations
have order `< k` and are doubly well-linked, together with `k`-lean tree decompositions `tds t`
of `P(torso(t))` for every active internal node `t`, `combineMain` preserves `S` and `tds` and
outputs a `k`-lean tree decomposition `D'` of `PG = P(G)` (`D'.IsLean PG k`) in CSR bag format
and flat tree-edge format, returning `D'.k`. -/
def combineMainSpec (w : ℕ) : Spec CombineMainIn where
  pre := fun x args =>
    ⨆ (tdDescP : ℕ) (nodeOffP : ℕ) (adhBufP : ℕ) (attHalfP : ℕ) (tankP : ℕ)
      (outBagOffP : ℕ) (outBagDataP : ℕ) (outEdgeP : ℕ),
    ⌜args = [x.L.descP, tdDescP, nodeOffP, adhBufP, attHalfP, tankP,
             outBagOffP, outBagDataP, outEdgeP] ∧
      CombineMainPre x.G x.PG x.k x.S x.tds ∧
      x.S.gMark = List.replicate x.S.capVG 0 ∧
      1 ≤ x.S.teNext ∧
      (∀ t < x.S.nodeNext, combineIsInt x.S t = true → (x.tds t).AddrsOk w) ∧
      x.S.nodeNext ≤ x.nodeOff0.length ∧
      (∀ te, x.S.isActiveTE te → x.S.teAdhLen.getD te 0 ≤ x.adhBuf0.length) ∧
      2 * x.S.teNext ≤ x.attHalf0.length ∧
      x.outBagOff0.length = combineOutNodes x.S x.tds + 1 ∧
      x.outBagData0.length = combineOutBagWords x.S x.tds ∧
      x.outEdge0.length = 2 * combineOutEdgeCount x.S x.tds ∧
      combineOutNodes x.S x.tds < 2 ^ w ∧
      1 < 2 ^ w ∧
      CombineSBDAddrs x.L x.S w ∧
      tdDescP + x.S.nodeNext < 2 ^ w ∧
      nodeOffP + x.nodeOff0.length < 2 ^ w ∧
      adhBufP + x.adhBuf0.length < 2 ^ w ∧
      attHalfP + x.attHalf0.length < 2 ^ w ∧
      tankP + combineCliqTankNeed x.S x.tds x.S.nodeNext < 2 ^ w ∧
      outBagOffP + x.outBagOff0.length < 2 ^ w ∧
      outBagDataP + x.outBagData0.length < 2 ^ w ∧
      outEdgeP + x.outEdge0.length < 2 ^ w⌝ *
    sbdAssn x.L x.S *
    Assn.list tdDescP (combineTDDescList x.S x.tds) *
    torsoTDPrefixAssn x.S x.tds x.S.nodeNext *
    Assn.list nodeOffP x.nodeOff0 *
    Assn.list adhBufP x.adhBuf0 *
    Assn.list attHalfP x.attHalf0 *
    Assn.tank tankP (combineCliqTankNeed x.S x.tds x.S.nodeNext + x.tankRem) *
    Assn.list outBagOffP x.outBagOff0 *
    Assn.list outBagDataP x.outBagData0 *
    Assn.list outEdgeP x.outEdge0
  post := fun x args r =>
    ⨆ (tdDescP : ℕ) (nodeOffP : ℕ) (adhBufP : ℕ) (attHalfP : ℕ) (tankP : ℕ)
      (outBagOffP : ℕ) (outBagDataP : ℕ) (outEdgeP : ℕ)
      (nodeOff' : List ℕ) (adhBuf' : List ℕ) (attHalf' : List ℕ) (usedTank : List ℕ)
      (D' : TreeDecomp),
    ⌜args = [x.L.descP, tdDescP, nodeOffP, adhBufP, attHalfP, tankP,
             outBagOffP, outBagDataP, outEdgeP] ∧
      r = D'.k ∧
      D'.IsLean x.PG x.k ∧
      nodeOff'.length = x.nodeOff0.length ∧
      adhBuf'.length = x.adhBuf0.length ∧
      attHalf'.length = x.attHalf0.length ∧
      usedTank.length = combineCliqTankNeed x.S x.tds x.S.nodeNext ∧
      D'.k = combineOutNodes x.S x.tds ∧ D'.treeEdges.length = combineOutEdgeCount x.S x.tds ∧
      start (cliqBags D') D'.k = combineOutBagWords x.S x.tds⌝ *
    sbdAssn x.L x.S *
    Assn.list tdDescP (combineTDDescList x.S x.tds) *
    torsoTDPrefixAssn x.S x.tds x.S.nodeNext *
    Assn.list nodeOffP nodeOff' *
    Assn.list adhBufP adhBuf' *
    Assn.list attHalfP attHalf' *
    Assn.list tankP usedTank *
    Assn.tank (tankP + combineCliqTankNeed x.S x.tds x.S.nodeNext) x.tankRem *
    Assn.adj outBagOffP outBagDataP D'.k (cliqBags D') *
    Assn.list outEdgeP (edgeCells D'.treeEdges)

@[irreducible] private def cmHold (A : Assn) : Assn := A
private lemma cmHold_eq (A : Assn) : cmHold A = A := by unfold cmHold; rfl

private lemma SE.cm_repack {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {Hs Hs' : List Assn} (heq : Hs.prod = Hs'.prod) {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : SE w p names l c Hs' s Q) : SE w p names l c Hs s Q := by
  unfold SE at h ⊢; rwa [heq]

private lemma cm_sbd_hdr (L : SBDLayout) (S : SBDState) :
    sbdAssn L S = Assn.list L.descP L.descList *
      Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
      cmHold (sbdNodeAssn L S * sbdEdgeAssn L S * sbdAdhAssn L S * sbdArenaAssn L S) := by
  rw [sbdAssn_unfold, cmHold_eq]; ac_rfl

private lemma cm_sbd_work (L : SBDLayout) (S : SBDState) :
    sbdAssn L S =
      Assn.list L.nActiveP S.nActive * Assn.list L.nIsLeafP S.nIsLeaf *
      Assn.list L.nEdgeHeadP S.nEdgeHead * Assn.list L.teActiveP S.teActive *
      Assn.list L.teAdhHeadP S.teAdhHead * Assn.list L.hNodeP S.hNode *
      Assn.list L.hOppP S.hOpp * Assn.list L.hEdgeP S.hEdge *
      Assn.list L.hNextP S.hNext * Assn.list L.aVertP S.aVert *
      Assn.list L.aNextP S.aNext * Assn.list L.gMarkP S.gMark *
      cmHold (Assn.list L.descP L.descList *
        Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
        Assn.list L.nLeafEdgeP S.nLeafEdge * Assn.list L.nDegP S.nDeg *
        Assn.list L.nSizeP S.nSize * Assn.list L.nParEdgeP S.nParEdge *
        Assn.list L.teAdhLenP S.teAdhLen * Assn.list L.hPrevP S.hPrev *
        Assn.list L.hTorsoEP S.hTorsoE * hgAssn L.hgL S.hg *
        Assn.list L.vGlobP S.vGlob * Assn.list L.eToHP S.eToH) := by
  rw [sbdAssn_unfold, sbdNodeAssn_unfold, sbdEdgeAssn_unfold, sbdAdhAssn_unfold,
    sbdArenaAssn_unfold, cmHold_eq]
  ac_rfl

private lemma cm_desc_len (L : SBDLayout) : L.descList.length = 23 := rfl
private lemma cm_hdr_len (a0 a1 a2 a3 a4 : ℕ) : [a0, a1, a2, a3, a4].length = 5 := rfl

local macro "cm_load " v:ident ", " val:term : tactic =>
  `(tactic| (
    sep_step
    rename_i hEq
    change $v = $val at hEq
    subst hEq))

set_option maxHeartbeats 800000 in
/-- The words of the bags of a tree decomposition: the sum of the sizes of its bags. -/
lemma start_cliqBags_eq_sum (D : TreeDecomp) :
    start (cliqBags D) D.k = (D.bags.map List.length).sum := by
  unfold start TreeDecomp.k
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, cliqBags]
  rw [List.getD_eq_getElem _ _ (by simpa using h1)]

/-- The output of `combineMain` has `combineOutBagWords` words in its bags. -/
lemma combineOutTD_bagWords {G : HGraph ℕ ℕ} {S : SBDState} (hV : S.Valid G)
    (tds : ℕ → TorsoTDData) (attHalf : List ℕ) :
    start (cliqBags (combineOutTD S tds attHalf)) (combineOutTD S tds attHalf).k =
      combineOutBagWords S tds := by
  rw [start_cliqBags_eq_sum]
  simp only [combineOutTD, List.map_append, List.sum_append, combineTorsoBagsPre_sum_len,
    combineAdhBagsPre_sum_len hV _ le_rfl, combineOutBagWords]

set_option maxHeartbeats 1000000 in
theorem combineMain_meets {w : ℕ} {p : Program}
    {f offP attachP emitBagsP emitEdgesP emitAdhP : ℕ}
    (hp : p.procs[f]? = some (combineMain offP attachP emitBagsP emitEdgesP emitAdhP))
    (hoff : Meets w p offP ((combineComputeOffSpec w).withCost fun x _ => 60 * x.S.nodeNext + 30))
    (hatt : Meets w p attachP ((combineAttachLoopSpec w).withCost fun x _ =>
      combineAttachLoopCost x.S x.tds))
    (hebags : Meets w p emitBagsP ((combineEmitTorsoBagsLoopSpec w).withCost fun x _ =>
      combineEmitTorsoBagsLoopCost x.S x.tds))
    (heedges : Meets w p emitEdgesP ((combineEmitTorsoEdgesLoopSpec w).withCost fun x _ =>
      combineEmitTorsoEdgesLoopCost x.S x.tds))
    (headh : Meets w p emitAdhP ((combineEmitAdhLoopSpec w).withCost fun x _ =>
      combineEmitAdhLoopCost x.S)) :
    Meets w p f ((combineMainSpec w).withCost fun x _ => combineMainCost x.S x.tds) := by
  sep_enter x with hPre hgMark hte1 hTAd hoffLen hadhCap hattCap houtOffL houtDataL houtEdgeL
    hOutW h1W hSBDAd hTdP hOffP hAdhP hAttP hTankP hOutOffP hOutDataP hOutEdgeP
  have hVA := hPre.hVA
  have hV := hVA.1
  have hSV := hV.toStructValid
  have hOffW : combineOffAt x.S x.tds x.S.nodeNext < 2 ^ w := by
    unfold combineOutNodes at hOutW; wr_omega
  have hDL : x.L.descList.length = 23 := cm_desc_len x.L
  have hHL : [x.S.nodeNext, x.S.teNext, x.S.adhNext, x.S.vNext, x.S.root].length = 5 :=
    cm_hdr_len _ _ _ _ _
  have hD23 := hSBDAd.descP
  have hH5 := hSBDAd.hdrP
  -- Pack the 9 non-SBD atoms + split `sbdAssn` to read 13 descriptor fields + 2 header counts (`Hs` = 4 atoms!)
  apply SE.cm_repack (Hs' :=
    [sbdAssn x.L x.S,
     cmHold (Assn.list tdDescP (combineTDDescList x.S x.tds) *
       (torsoTDPrefixAssn x.S x.tds x.S.nodeNext *
       (Assn.list nodeOffP x.nodeOff0 * (Assn.list adhBufP x.adhBuf0 *
       (Assn.list attHalfP x.attHalf0 *
       (Assn.tank tankP (combineCliqTankNeed x.S x.tds x.S.nodeNext + x.tankRem) *
       (Assn.list outBagOffP x.outBagOff0 * (Assn.list outBagDataP x.outBagData0 *
       Assn.list outEdgeP x.outEdge0))))))))])
    (by simp only [List.prod_cons, List.prod_nil, mul_one, cmHold_eq])
  sep_apply cm_sbd_hdr x.L x.S
  cm_load hdrP, x.L.hdrP; cm_load nActiveP, x.L.nActiveP; cm_load nIsLeafP, x.L.nIsLeafP
  cm_load nEdgeHeadP, x.L.nEdgeHeadP; cm_load teActiveP, x.L.teActiveP
  cm_load teAdhHeadP, x.L.teAdhHeadP; cm_load hNodeP, x.L.hNodeP; cm_load hOppP, x.L.hOppP
  cm_load hEdgeP, x.L.hEdgeP; cm_load hNextP, x.L.hNextP; cm_load aVertP, x.L.aVertP
  cm_load aNextP, x.L.aNextP; cm_load gMarkP, x.L.gMarkP
  cm_load nodeNext, x.S.nodeNext; cm_load teNext, x.S.teNext
  sep_apply (cm_sbd_hdr x.L x.S).symm
  apply SE.cm_repack (Hs' :=
    [sbdAssn x.L x.S, Assn.list tdDescP (combineTDDescList x.S x.tds),
     torsoTDPrefixAssn x.S x.tds x.S.nodeNext, Assn.list nodeOffP x.nodeOff0,
     Assn.list adhBufP x.adhBuf0, Assn.list attHalfP x.attHalf0,
     Assn.tank tankP (combineCliqTankNeed x.S x.tds x.S.nodeNext + x.tankRem),
     Assn.list outBagOffP x.outBagOff0, Assn.list outBagDataP x.outBagData0,
     Assn.list outEdgeP x.outEdge0])
    (by simp only [List.prod_cons, List.prod_nil, mul_one, cmHold_eq])
  sep_apply cm_sbd_work x.L x.S
  -- Phase 1: `combineComputeOff`
  have hActP := hSBDAd.nActiveP
  have hLeafP := hSBDAd.nIsLeafP
  let offIn : CombineOffIn := { S := x.S, tds := x.tds, nodeOff0 := x.nodeOff0 }
  sep_step from offIn with hnBag_eq
  dsimp only [offIn] at hnBag_eq ⊢
  -- Phase 2: `combineAttachLoop`
  have hgm_eq : Assn.list x.L.gMarkP x.S.gMark = Assn.list x.L.gMarkP (List.replicate x.S.capVG 0) := by
    rw [hgMark]
  sep_apply hgm_eq
  have hoffLen' : x.S.nodeNext ≤ (combineOffList x.S x.tds x.nodeOff0 x.S.nodeNext).length := by
    rw [combineOffList_length]; exact hoffLen
  have hoffEq' : ∀ t < x.S.nodeNext, combineIsInt x.S t = true →
      (combineOffList x.S x.tds x.nodeOff0 x.S.nodeNext).getD t 0 = combineOffAt x.S x.tds t :=
    fun t ht hint => combineOffList_getD x.S x.tds x.nodeOff0 ht hoffLen hint
  have hOffP' : nodeOffP + (combineOffList x.S x.tds x.nodeOff0 x.S.nodeNext).length < 2 ^ w := by
    rw [combineOffList_length]; exact hOffP
  have hQNAddrs : CombineQueryNodeAddrs x.S x.adhBuf0.length x.attHalf0.length
      x.L.nIsLeafP x.L.nEdgeHeadP x.L.teAdhHeadP x.L.hOppP x.L.hEdgeP x.L.hNodeP x.L.hNextP
      x.L.aVertP x.L.aNextP x.L.gMarkP adhBufP attHalfP w :=
    { nLeafP := hSBDAd.nIsLeafP, nEdgeHeadP := hSBDAd.nEdgeHeadP,
      teHeadP := hSBDAd.teAdhHeadP, hOppP := hSBDAd.hOppP, hEdgeP := hSBDAd.hEdgeP,
      hNodeP := hSBDAd.hNodeP, hNextP := hSBDAd.hNextP, aVertP := hSBDAd.aVertP,
      aNextP := hSBDAd.aNextP, gMarkP := hSBDAd.gMarkP, adhBufP := hAdhP, attHalfP := hAttP }
  let attIn : CombineAttachLoopIn :=
    { G := x.G, PG := x.PG, k := x.k, S := x.S, tds := x.tds,
      nodeOff := combineOffList x.S x.tds x.nodeOff0 x.S.nodeNext,
      adhBuf0 := x.adhBuf0, attHalf0 := x.attHalf0, tankRem := x.tankRem }
  sep_step from attIn with hadh_l' hatt_l' hused_l' hAttOk hhp_eq
  dsimp only [attIn] at hadh_l' hatt_l' hused_l' hAttOk hhp_eq ⊢
  sep_apply hgm_eq.symm
  -- Write `outBagOff[0] := 0`
  have h0_lt : 0 < x.outBagOff0.length := by wr_omega
  sep_step
  -- Phase 3a: `combineEmitTorsoBagsLoop`
  have hset0 : (x.outBagOff0.set 0 0).getD 0 0 = 0 := hg_getD_set_self h0_lt
  have hsetLen : (x.outBagOff0.set 0 0).length = x.outBagOff0.length := List.length_set
  have hoffCap3 : combineOffAt x.S x.tds x.S.nodeNext < (x.outBagOff0.set 0 0).length := by
    rw [hsetLen, houtOffL, combineOutNodes]; wr_omega
  have hdataCap3 : combineTorsoBagWords x.S x.tds x.S.nodeNext ≤ x.outBagData0.length := by
    rw [houtDataL, combineOutBagWords]; wr_omega
  have hOutOffP' : outBagOffP + (x.outBagOff0.set 0 0).length < 2 ^ w := by
    rw [hsetLen]; exact hOutOffP
  let bagsIn : CombineEmitTorsoBagsLoopIn :=
    { G := x.G, PG := x.PG, k := x.k, S := x.S, tds := x.tds,
      off0 := x.outBagOff0.set 0 0, data0 := x.outBagData0 }
  sep_step from bagsIn with hoff_l' hdata_l' hbw_pre hwc_eq
  dsimp only [bagsIn] at hoff_l' hdata_l' hbw_pre hwc_eq ⊢
  -- Phase 3b: `combineEmitTorsoEdgesLoop`
  have hedgeCap3 : 2 * combineTorsoEdgeCount x.S x.tds x.S.nodeNext ≤ x.outEdge0.length := by
    rw [houtEdgeL, combineOutEdgeCount]; wr_omega
  let edgesIn : CombineEmitTorsoEdgesLoopIn :=
    { G := x.G, PG := x.PG, k := x.k, S := x.S, tds := x.tds, outEdge0 := x.outEdge0 }
  sep_step from edgesIn with hedge_l' hedge_pre hewc_eq
  dsimp only [edgesIn] at hedge_l' hedge_pre hewc_eq ⊢
  -- Phase 4: `combineEmitAdhLoop`
  subst hnBag_eq; subst hwc_eq; subst hewc_eq
  have hattCap4 : 2 * x.S.teNext ≤ attHalf'.length := by wr_omega
  have hoffLen4 : off'.length = combineOutNodes x.S x.tds + 1 := by rw [hoff_l', hsetLen]; exact houtOffL
  have hdataLen4 : data'.length = combineOutBagWords x.S x.tds := by rw [hdata_l']; exact houtDataL
  have hedgeLen4 : outEdge'.length = 2 * combineOutEdgeCount x.S x.tds := by rw [hedge_l']; exact houtEdgeL
  have hTeActP := hSBDAd.teActiveP
  have hTeHeadP := hSBDAd.teAdhHeadP
  have hHNodeP := hSBDAd.hNodeP
  have hAVertP := hSBDAd.aVertP
  have hANextP := hSBDAd.aNextP
  have hAttP' : attHalfP + attHalf'.length < 2 ^ w := by rw [hatt_l']; exact hAttP
  have hOutOffP4 : outBagOffP + off'.length < 2 ^ w := by rw [hoff_l', hsetLen]; exact hOutOffP
  have hOutDataP4 : outBagDataP + data'.length < 2 ^ w := by rw [hdata_l']; exact hOutDataP
  have hOutEdgeP4 : outEdgeP + outEdge'.length < 2 ^ w := by rw [hedge_l']; exact hOutEdgeP
  let adhIn : CombineEmitAdhLoopIn :=
    { G := x.G, PG := x.PG, k := x.k, S := x.S, tds := x.tds,
      attHalf := attHalf', off0 := off', data0 := data', edge0 := outEdge' }
  sep_step from adhIn with hkOut_eq
  dsimp only [adhIn] at hkOut_eq ⊢
  have hLean := combineOutTD_isLean hPre hAttOk
  have hOffListLen := combineOffList_length x.S x.tds x.nodeOff0 x.S.nodeNext
  have hOutK := combineOutTD_k x.S x.tds attHalf'
  have hOutE := combineOutTD_edges_length x.S x.tds attHalf'
  have hOutB := combineOutTD_bagWords hV x.tds attHalf'
  -- Re-fold `sbdAssn x.L x.S` and conclude `D'.IsLean x.PG x.k` via `combineOutTD_isLean`!
  sep_apply (cm_sbd_work x.L x.S).symm
  sep_run
  simp only [combineMainCost, combineAttachLoopCost, combineEmitTorsoBagsLoopCost,
    combineEmitTorsoEdgesLoopCost, combineEmitAdhLoopCost]
  wr_omega

/-! ## Self-contained deterministic `Module` for Main Lemma 4.8 -/

/-- Complete self-contained Word-RAM module for **Korhonen, Main Lemma 4.8**, linking all 21
procedures by name. -/
def combineMainMod : Module String :=
  ⟨[("combineMain", fun idx => combineMain
        (idx "combineComputeOff") (idx "combineAttachLoop")
        (idx "combineEmitTorsoBagsLoop") (idx "combineEmitTorsoEdgesLoop")
        (idx "combineEmitAdhLoop")),
    ("combineComputeOff", fun _ => combineComputeOff),
    ("combineAttachLoop", fun idx => combineAttachLoop (idx "combineQueryNode")),
    ("combineQueryNode", fun idx => combineQueryNode
        (idx "cliqInit") (idx "combineMarkVerts")
        (idx "combineQueryHalfLoop") (idx "combineClearVerts")),
    ("combineQueryHalfLoop", fun idx => combineQueryHalfLoop
        (idx "combineReadAdh") (idx "cliqQuery")),
    ("combineMarkVerts", fun _ => combineMarkVerts),
    ("combineClearVerts", fun _ => combineClearVerts),
    ("combineReadAdh", fun _ => combineReadAdh),
    ("cliqInit", fun idx => cliqInit (idx "centroidBfs") (idx "fill") (idx "cliqInitRow")),
    ("centroidBfs", fun idx => centroidBfs (idx "centroidBfsScan")),
    ("centroidBfsScan", fun _ => centroidBfsScan),
    ("fill", fun _ => fill),
    ("cliqInitRow", fun _ => cliqInitRow),
    ("cliqQuery", fun _ => cliqQuery),
    ("combineEmitTorsoBagsLoop", fun idx => combineEmitTorsoBagsLoop (idx "combineEmitOneTorsoBags")),
    ("combineEmitOneTorsoBags", fun idx => combineEmitOneTorsoBags (idx "combineCopyOneBag")),
    ("combineCopyOneBag", fun _ => combineCopyOneBag),
    ("combineEmitTorsoEdgesLoop", fun idx => combineEmitTorsoEdgesLoop (idx "combineEmitOneTorsoEdges")),
    ("combineEmitOneTorsoEdges", fun _ => combineEmitOneTorsoEdges),
    ("combineEmitAdhLoop", fun idx => combineEmitAdhLoop (idx "combineCopyAdhBag")),
    ("combineCopyAdhBag", fun _ => combineCopyAdhBag)]⟩

theorem combineMainMod_noRand : combineMainMod.NoRand := by
  wram_no_rand

/-- Linked correctness and exact cost of `combineMainMod`. -/
theorem combineMainMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hM : combineMainMod.Placed p idx) :
    Meets w p (idx "combineMain") ((combineMainSpec w).withCost fun x _ =>
      combineMainCost x.S x.tds) := by
  apply combineMain_meets
    (hM.get (n := "combineMain") (by unfold combineMainMod; wram_module_mem))
  · exact combineComputeOff_meets
      (hM.get (n := "combineComputeOff") (by unfold combineMainMod; wram_module_mem))
  · apply combineAttachLoop_meets
      (hM.get (n := "combineAttachLoop") (by unfold combineMainMod; wram_module_mem))
    apply combineQueryNode_meets
      (hM.get (n := "combineQueryNode") (by unfold combineMainMod; wram_module_mem))
    · apply cliqInit_meets
        (hM.get (n := "cliqInit") (by unfold combineMainMod; wram_module_mem))
      · exact centroidBfs_meets
          (hM.get (n := "centroidBfs") (by unfold combineMainMod; wram_module_mem))
          (centroidBfsScan_meets
            (hM.get (n := "centroidBfsScan") (by unfold combineMainMod; wram_module_mem)))
      · exact fill_meets (hM.get (n := "fill") (by unfold combineMainMod; wram_module_mem))
      · exact cliqInitRow_meets
          (hM.get (n := "cliqInitRow") (by unfold combineMainMod; wram_module_mem))
    · exact combineMarkVerts_meets
        (hM.get (n := "combineMarkVerts") (by unfold combineMainMod; wram_module_mem))
    · exact combineQueryHalfLoop_meets
        (hM.get (n := "combineQueryHalfLoop") (by unfold combineMainMod; wram_module_mem))
        (combineReadAdh_meets
          (hM.get (n := "combineReadAdh") (by unfold combineMainMod; wram_module_mem)))
        (cliqQuery_meets
          (hM.get (n := "cliqQuery") (by unfold combineMainMod; wram_module_mem)))
    · exact combineClearVerts_meets
        (hM.get (n := "combineClearVerts") (by unfold combineMainMod; wram_module_mem))
  · exact combineEmitTorsoBagsLoop_meets
      (hM.get (n := "combineEmitTorsoBagsLoop") (by unfold combineMainMod; wram_module_mem))
      (combineEmitOneTorsoBags_meets
        (hM.get (n := "combineEmitOneTorsoBags") (by unfold combineMainMod; wram_module_mem))
        (combineCopyOneBag_meets
          (hM.get (n := "combineCopyOneBag") (by unfold combineMainMod; wram_module_mem))))
  · exact combineEmitTorsoEdgesLoop_meets
      (hM.get (n := "combineEmitTorsoEdgesLoop") (by unfold combineMainMod; wram_module_mem))
      (combineEmitOneTorsoEdges_meets
        (hM.get (n := "combineEmitOneTorsoEdges") (by unfold combineMainMod; wram_module_mem)))
  · exact combineEmitAdhLoop_meets
      (hM.get (n := "combineEmitAdhLoop") (by unfold combineMainMod; wram_module_mem))
      (combineCopyAdhBag_meets
        (hM.get (n := "combineCopyAdhBag") (by unfold combineMainMod; wram_module_mem)))

end MinorDecomp
