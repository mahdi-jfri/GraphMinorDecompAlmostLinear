module

public import MinorDecomp.Lean.TubrAlgoMultMath
public import MinorDecomp.Lean.SBDSplitFamily
import MinorDecomp.Wram.FastArithHook

/-!
# Pure hypergraph and SBD-chain mathematics for Korhonen, Lemma 13.7 (`lem:tubrtoubrremovesmallchipsalg`)

This file proves the pure mathematical ingredients for `tubrSmall` (Lemma 13.7), plus a reusable
explicit root-torso isomorphism helper `isSplitState_root_iso_explicit` shared with Lemma 13.11:

* `isSplitState_root_iso_explicit`: across `IsSplitState S0 S1 0 C mapOut`, constructs an explicit
  `HGraphIso ((hV0.toSBD.torso t0).contractSet C_nbrs) (hV1.toSBD.torso tN1) id fE_r` sending
  `none ↦ tCN1` and `some (arenaEdgeNbr S0 e) ↦ arenaEdgeNbr S1 e` for every unsplit edge `e ∉ C`.
* `small_deg_ge_three`: splitting a pairwise-disjoint CSR family of `(chipS k, chipH k, k)`-smallchips
  off root `0` of a compact trivial star with `6 * chipH k < |V(H)|` keeps root `0`'s degree `≥ 3`.
* `no_mult3_ne_contractSet`: contracting an edge set `C` with `λ(C) = k - 1` introduces no
  multiplicity-`3`-violators of rank `≠ k - 1`.
* `smallSplitChain_correct`: proves the full Lemma 13.7 postcondition for `sbdSplitFamily` run on
  a maximal pairwise-disjoint CSR family of `(chipS k, chipH k, k)`-smallchips of `St0.torsoHGraph 0`.
-/

@[expose] public section

namespace MinorDecomp

open Finset HGraph

/-! ## Explicit root-torso isomorphism across `IsSplitState` -/

/-- Across `IsSplitState S0 S1 t C mapOut`, build the explicit node-index-preserving isomorphism
from `(hV0.toSBD.torso t0).contractSet C_nbrs` to `hV1.toSBD.torso tN1` sending `none ↦ tCN1` and
every unsplit edge `e ∈ S0.torsoEdgeSet t \ C` to its preserved neighbor in `S1`. -/
lemma isSplitState_root_iso_explicit {Gc : HGraph ℕ ℕ} {S0 S1 : SBDState} {t : ℕ}
    {C mapOut : List ℕ}
    (hVA0 : S0.ValidAdh Gc) (hSp : IsSplitState S0 S1 t C mapOut)
    {hV1 : S1.Valid Gc} {tCN1 tN1 : S1.ActiveNode} {π : S1.ActiveNode → S0.ActiveNode}
    (htCN1 : tCN1.1 = S0.nodeNext) (htN1 : tN1.1 = t)
    (hπ : ∀ x' : S1.ActiveNode, (π x').1 = if x'.1 = S0.nodeNext then t else x'.1)
    (hSO : SuperbranchDecomp.IsSplitOf hV1.toSBD hVA0.valid.toSBD ⟨t, hSp.t_lt, hSp.t_act⟩
      (C.toFinset.image (arenaEdgeNbr hVA0.valid ⟨t, hSp.t_lt, hSp.t_act⟩ (by
        by_contra hlt; have h1 := (hVA0.valid.leaf_flag ⟨t, hSp.t_lt, hSp.t_act⟩).1.mpr (by wr_omega)
        have := hSp.t_int; dsimp only at h1; wr_omega))) tCN1 tN1 π) :
    have ht0 : 2 ≤ S0.activeTree.degree ⟨t, hSp.t_lt, hSp.t_act⟩ := hSO.deg_t
    have ht1 : 2 ≤ S1.activeTree.degree tN1 := hSO.contracted.deg_v
    ∃ fE : Option S0.ActiveNode → S1.ActiveNode,
      HGraphIso
        ((hVA0.valid.toSBD.torso ⟨t, hSp.t_lt, hSp.t_act⟩).contractSet
          (C.toFinset.image (arenaEdgeNbr hVA0.valid ⟨t, hSp.t_lt, hSp.t_act⟩ ht0)))
        (hV1.toSBD.torso tN1) id fE ∧
      fE none = tCN1 ∧
      ∀ e ∈ S0.torsoEdgeSet t, e ∉ C →
        fE (some (arenaEdgeNbr hVA0.valid ⟨t, hSp.t_lt, hSp.t_act⟩ ht0 e)) =
          arenaEdgeNbr hV1 tN1 ht1 e := by
  intro ht0 ht1
  classical
  let t0 : S0.ActiveNode := ⟨t, hSp.t_lt, hSp.t_act⟩
  let C_nbrs := C.toFinset.image (arenaEdgeNbr hVA0.valid t0 ht0)
  let liftNode (y : S0.ActiveNode) : S1.ActiveNode :=
    ⟨y.1, hSp.capN_eq.symm ▸ y.2.1,
      (hSp.nActive_other y.1 (ne_of_lt (hVA0.valid.active_lt y.1 y.2.1 y.2.2))).trans y.2.2⟩
  have hlift_ne_tCN : ∀ y : S0.ActiveNode, liftNode y ≠ tCN1 := fun y heq => by
    have h1 : y.1 = S0.nodeNext := (congrArg Subtype.val heq).trans htCN1
    have hlt := hVA0.valid.active_lt y.1 y.2.1 y.2.2
    wr_omega
  have hlift_pi : ∀ y : S0.ActiveNode, π (liftNode y) = y := fun y => by
    apply Subtype.ext
    rw [hπ (liftNode y)]
    have hne : (liftNode y).1 ≠ S0.nodeNext := ne_of_lt (hVA0.valid.active_lt y.1 y.2.1 y.2.2)
    rw [ite_eq_right hne]
  have hlift_inj : Function.Injective liftNode := fun a b h =>
    Subtype.ext (congrArg (fun x : S1.ActiveNode => x.1) h)
  let fE : Option S0.ActiveNode → S1.ActiveNode := fun o =>
    match o with | none => tCN1 | some y => liftNode y
  have hCt := hSO.contracted
  have hadj_tN1_iff : ∀ y : S0.ActiveNode, y ∈ (hVA0.valid.toSBD.torso t0).compl C_nbrs →
      hV1.toSBD.tree.Adj tN1 (liftNode y) := by
    intro y hy
    have hyN : y ∈ (hVA0.valid.toSBD.torso t0).edges := (HGraph.mem_compl.mp hy).1
    have hyt : y ≠ t0 := (hVA0.valid.toSBD.mem_nbr.mp hyN).ne.symm
    have hneN : liftNode y ≠ tN1 := fun h => hyt ((hlift_pi y).symm.trans (h ▸ hCt.map_v))
    have hadj_ty : hVA0.valid.toSBD.tree.Adj (π tCN1) (π (liftNode y)) := by
      rw [hCt.map_u, hlift_pi y]; exact hVA0.valid.toSBD.mem_nbr.mp hyN
    rcases (hCt.adj_iff tCN1 (liftNode y)).mp hadj_ty with ⟨h1, _⟩ | ⟨_, h1 | h2, _⟩ | ⟨hpi, _, _⟩
    · exact ((HGraph.mem_compl.mp hy).2 ((hlift_pi y) ▸ hSO.nbrs_tC (liftNode y) h1 hneN)).elim
    · exact ((HGraph.mem_compl.mp hy).2 ((hlift_pi y) ▸ hSO.nbrs_tC (liftNode y) h1 hneN)).elim
    · exact h2
    · exact (hyt ((hlift_pi y).symm.trans hpi)).elim
  refine ⟨fE, ⟨fun _ _ _ _ h => h, ?_, ?_, ?_⟩, rfl, ?_⟩
  · intro x₁ _ x₂ _ heq
    cases x₁ with
    | none =>
      cases x₂ with
      | none => rfl
      | some y₂ => exact (hlift_ne_tCN y₂ heq.symm).elim
    | some y₁ =>
      cases x₂ with
      | none => exact (hlift_ne_tCN y₁ heq).elim
      | some y₂ => exact congrArg some (hlift_inj heq)
  · ext a
    have hmem1 : a ∈ (hV1.toSBD.torso tN1).edges ↔ hV1.toSBD.tree.Adj tN1 a :=
      SimpleGraph.mem_neighborFinset ..
    rw [hmem1]
    constructor
    · intro ha
      by_cases haC : a = tCN1
      · exact Finset.mem_image.mpr ⟨none, HGraph.none_mem_contractSet _ _, haC.symm⟩
      · have ha_ne_nN : a.1 ≠ S0.nodeNext := fun h => haC (Subtype.ext (h.trans htCN1.symm))
        refine Finset.mem_image.mpr ⟨some (π a), HGraph.some_mem_contractSet.mpr (hSO.nbrs_tR a ha haC), ?_⟩
        apply Subtype.ext
        change (π a).1 = a.1
        rw [hπ a, ite_eq_right ha_ne_nN]
    · intro ha
      obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp ha
      cases o with
      | none => exact hCt.adj_uv.symm
      | some y => exact hadj_tN1_iff y (HGraph.some_mem_contractSet.mp ho)
  · intro o ho
    cases o with
    | none =>
      simp only [Finset.image_id, fE]
      change hV1.toSBD.adh tCN1 tN1 = (hVA0.valid.toSBD.torso t0).bd C_nbrs
      exact hSO.adh_new
    | some y =>
      simp only [Finset.image_id, fE]
      have hyc := HGraph.some_mem_contractSet.mp ho
      have hyt : y ≠ t0 := (hVA0.valid.toSBD.mem_nbr.mp (HGraph.mem_compl.mp hyc).1).ne.symm
      have hadj := hadj_tN1_iff y hyc
      change hV1.toSBD.adh (liftNode y) tN1 = hVA0.valid.toSBD.adh y t0
      exact (hCt.adh_eq (liftNode y) tN1 hadj.symm (by rw [hlift_pi y, hCt.map_v]; exact hyt)).symm.trans
        (by rw [hlift_pi y, hCt.map_v])
  · intro e heT heNot
    have hu := isSplitState_unsplit_edge hVA0 hSp htCN1 htN1 hπ hSO heT heNot
    apply Subtype.ext
    exact hu.2.2.2.1.symm

/-! ## Degree `≥ 3` guarantee for Lemma 13.7's call to `sbdSplitFamily` -/

/-- If `3 ≤ d`, `6 * chipH k < |V(H)|`, and `(off, edges, numParts)` is a pairwise-disjoint CSR
family of `(chipS k, chipH k, k)`-smallchips of a normal `k`-tangle-unbreakable hypergraph `H`
with no `(s(p), h(p), p)`-chips for `p < k`, then after splitting all parts off root `0`, root `0`
still has degree at least `3`. -/
theorem small_deg_ge_three {H : HGraph ℕ ℕ} {d k numParts : ℕ} {off edges : List ℕ}
    (hk : 1 ≤ k) (hnorm : H.IsNormal) (htunb : H.IsTangleUnbreakable k)
    (hV : 6 * chipH k < H.verts.card)
    (hnochip : ∀ p : ℕ, 1 ≤ p → p < k → ∀ D : Finset ℕ, ¬ H.IsChip (chipS p) (chipH p) p D)
    (hH_edges : H.edges = Finset.range d) (hd3 : 3 ≤ d)
    (hCSR : ValidCSROff off edges numParts) (hEnd : edges.Nodup)
    (hEsub : ∀ e ∈ edges, e < d)
    (hsmall : ∀ i < numParts, H.IsSmallChip (chipS k) (chipH k) k (csrSlice off edges i).toFinset) :
    3 + (csrSumLenGe2 off edges numParts - csrCntGe2 off edges numParts) ≤ d := by
  have hge2 : ∀ i < numParts, 2 ≤ (csrSlice off edges i).length := fun i hi => by
    have hprops := HGraph.chip_props hnorm hk htunb (le_of_lt hV) hnochip (Or.inl (hsmall i hi))
    have hnd := csrSlice_nodup (off := off) hEnd i
    rw [← List.toFinset_card_of_nodup hnd]; exact hprops.2.1
  have hcnt_eq : csrCntGe2 off edges numParts = numParts := by
    unfold csrCntGe2
    have hflt : (List.range numParts).filter (fun j => decide (2 ≤ (csrSlice off edges j).length)) =
        List.range numParts := by
      rw [List.filter_eq_self]; intro j hj; simp [hge2 j (List.mem_range.mp hj)]
    rw [hflt, List.length_range]
  have hsum_eq : csrSumLenGe2 off edges numParts = edges.length := by
    have hrec : ∀ m ≤ numParts, csrSumLenGe2 off edges m = off.getD m 0 := by
      intro m
      induction m with
      | zero => intro _; simp [csrSumLenGe2]; exact hCSR.2.1.symm
      | succ m ih =>
        intro hm
        have hstep : csrSumLenGe2 off edges (m + 1) =
            csrSumLenGe2 off edges m + (csrSlice off edges m).length := by
          unfold csrSumLenGe2
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton, ite_eq_left (hge2 m (by wr_omega))]
        rw [hstep, ih (by wr_omega), csrSlice_length hCSR (by wr_omega)]
        have := hCSR.2.2.2 m (by wr_omega); wr_omega
    rw [hrec numParts (le_refl _), hCSR.2.2.1]
  have hlen_le : edges.length ≤ d := by
    have hsubF : edges.toFinset ⊆ Finset.range d := fun e he =>
      Finset.mem_range.mpr (hEsub e (List.mem_toFinset.mp he))
    calc edges.length = edges.toFinset.card := (List.toFinset_card_of_nodup hEnd).symm
      _ ≤ (Finset.range d).card := Finset.card_le_card hsubF
      _ = d := Finset.card_range d
  rw [hcnt_eq, hsum_eq]
  by_cases hnp0 : numParts = 0
  · have hlen0 : edges.length = 0 := by rw [← hCSR.2.2.1, hnp0, hCSR.2.1]
    wr_omega
  · by_cases hnp1 : numParts = 1
    · have h0 : 0 < numParts := by wr_omega
      have hprops := HGraph.chip_props hnorm hk htunb (le_of_lt hV) hnochip (Or.inl (hsmall 0 h0))
      have hlen0 : (csrSlice off edges 0).length = edges.length := by
        rw [csrSlice_length hCSR h0, hCSR.2.1, show (0 + 1 : ℕ) = numParts by wr_omega, hCSR.2.2.1]; wr_omega
      have hcompl_card : (H.compl (csrSlice off edges 0).toFinset).card = d - edges.length := by
        have hsub : (csrSlice off edges 0).toFinset ⊆ H.edges := (hsmall 0 h0).1
        rw [HGraph.compl, Finset.card_sdiff_of_subset hsub, hH_edges, Finset.card_range,
          List.toFinset_card_of_nodup (csrSlice_nodup (off := off) hEnd 0), hlen0]
      wr_omega
    · by_cases hnp2 : numParts = 2
      · -- Two smallchips cannot cover all of `H.edges`, otherwise `|V(H)| ≤ 2 * chipH k < 6 * chipH k`.
        have hlt_d : edges.length < d := by
          by_contra hge
          have heq_len : edges.length = d := by wr_omega
          have heq_set : edges.toFinset = H.edges := by
            apply Finset.eq_of_subset_of_card_le
            · intro e he; rw [hH_edges, Finset.mem_range]; exact hEsub e (List.mem_toFinset.mp he)
            · rw [hH_edges, Finset.card_range, List.toFinset_card_of_nodup hEnd, heq_len]
          have hcov : H.edges ⊆ (csrSlice off edges 0).toFinset ∪ (csrSlice off edges 1).toFinset := by
            rw [← heq_set]
            intro e he
            have he_l := List.mem_toFinset.mp he
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he_l
            have hoff2 : off.getD 2 0 = edges.length := hnp2 ▸ hCSR.2.2.1
            have h01 : off.getD 0 0 = 0 := hCSR.2.1
            by_cases hlt1 : idx < off.getD 1 0
            · apply Finset.mem_union_left; rw [List.mem_toFinset]
              unfold csrSlice
              have : edges[idx]'hidx = ((edges.drop (off.getD 0 0)).take (off.getD 1 0 - off.getD 0 0))[idx]'(by
                rw [List.length_take, List.length_drop, h01]; wr_omega) := by
                rw [List.getElem_take, List.getElem_drop]; congr 1; wr_omega
              rw [this]; exact List.getElem_mem _
            · apply Finset.mem_union_right; rw [List.mem_toFinset]
              unfold csrSlice
              have hmono := hCSR.2.2.2 1 (by wr_omega)
              have : edges[idx]'hidx = ((edges.drop (off.getD 1 0)).take (off.getD 2 0 - off.getD 1 0))[idx - off.getD 1 0]'(by
                rw [List.length_take, List.length_drop]; wr_omega) := by
                rw [List.getElem_take, List.getElem_drop]; congr 1; wr_omega
              rw [this]; exact List.getElem_mem _
          have hv_sub : H.verts ⊆ H.edgeVerts (csrSlice off edges 0).toFinset ∪
              H.edgeVerts (csrSlice off edges 1).toFinset := by
            rw [HGraph.verts, ← HGraph.edgeVerts_union]
            exact H.edgeVerts_mono hcov
          have hcard := (Finset.card_le_card hv_sub).trans (Finset.card_union_le _ _)
          have h1 := (hsmall 0 (by wr_omega)).2.2.2.1
          have h2 := (hsmall 1 (by wr_omega)).2.2.2.1
          wr_omega
        wr_omega
      · wr_omega

/-! ## Multiplicity-3-violator rank invariant under contractions of order `k - 1` -/

/-- Contracting an edge set `C` with `λ(C) = k - 1` cannot introduce any multiplicity-`3`-violator
of rank `≠ k - 1`. -/
lemma no_mult3_ne_contractSet {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : HGraph V E} {k : ℕ} {C : Finset E}
    (hC : C ⊆ G.edges) (hlam : G.lam C = k - 1)
    (hnoM : ∀ A : Finset E, G.IsMultViolator 3 A → (G.edgeVerts A).card = k - 1) :
    ∀ A : Finset (Option E), (G.contractSet C).IsMultViolator 3 A →
      ((G.contractSet C).edgeVerts A).card = k - 1 := by
  intro A hA
  obtain ⟨hAsub, hAcard, hXall⟩ := hA
  by_cases hnone : none ∈ A
  · have hVeq : (G.contractSet C).edgeVerts A = G.bd C := by
      ext v; simp only [HGraph.mem_edgeVerts]
      constructor
      · rintro ⟨e, he, hv⟩
        rw [hXall e he none hnone] at hv; exact hv
      · intro hv
        exact ⟨none, hnone, hv⟩
    rw [hVeq]; exact hlam
  · -- All elements of `A` are `some e`, so `A` lifts to a multiplicity-`3`-violator of `G`.
    let A' : Finset E := expandSet C A
    have hA'sub : A' ⊆ G.edges := expandSet_subset_edges hC hAsub
    have hA'im : A'.image some = A := by
      ext y; simp only [Finset.mem_image, A', mem_expandSet]
      constructor
      · rintro ⟨e, ⟨hn, _⟩ | hs, rfl⟩
        · exact (hnone hn).elim
        · exact hs
      · intro hy; cases y with
        | none => exact (hnone hy).elim
        | some e => exact ⟨e, Or.inr hy, rfl⟩
    have hA'card : A'.card = 3 + 1 := by
      have : A'.card = A.card := by
        rw [← hA'im, Finset.card_image_of_injective _ (Option.some_injective E)]
      wr_omega
    have hA'all : ∀ e₁ ∈ A', ∀ e₂ ∈ A', G.inc e₁ = G.inc e₂ := by
      intro e₁ h1 e₂ h2
      have hs1 : some e₁ ∈ A := hA'im ▸ Finset.mem_image_of_mem some h1
      have hs2 : some e₂ ∈ A := hA'im ▸ Finset.mem_image_of_mem some h2
      exact hXall (some e₁) hs1 (some e₂) hs2
    have hA'mv : G.IsMultViolator 3 A' := ⟨hA'sub, hA'card, hA'all⟩
    have hVeq : (G.contractSet C).edgeVerts A = G.edgeVerts A' := by
      ext v; simp only [HGraph.mem_edgeVerts, ← hA'im, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨e, he, rfl⟩, hv⟩; exact ⟨e, he, hv⟩
      · rintro ⟨e, he, hv⟩; exact ⟨some e, ⟨e, he, rfl⟩, hv⟩
    rw [hVeq]; exact hnoM A' hA'mv

/-! ## Inductive chain invariant for Lemma 13.7 -/

private structure SmallChainInv (Gc : HGraph ℕ ℕ) (k : ℕ) (S : SBDState)
    (remCs : List (List ℕ)) : Prop where
  validAdh : S.ValidAdh Gc
  t0_act : 0 < S.capN ∧ S.nActive.getD 0 0 = 1 ∧ S.nIsLeaf.getD 0 0 = 0
  t0_deg : 2 ≤ S.activeTree.degree ⟨0, t0_act.1, t0_act.2.1⟩
  seps : ∀ x y : S.ActiveNode, S.activeTree.Adj x y →
    2 ≤ S.activeTree.degree x → 2 ≤ S.activeTree.degree y →
    (validAdh.valid.toSBD.adh x y).card < k ∧
      Gc.IsDoublyTriWellLinked (validAdh.valid.toSBD.edgeSide x y)
  other_le : ∀ z : S.ActiveNode, 2 ≤ S.activeTree.degree z → z.1 ≠ 0 →
    (validAdh.valid.toSBD.torso z).verts.card ≤ chipH k
  root_normal : (validAdh.valid.toSBD.torso ⟨0, t0_act.1, t0_act.2.1⟩).IsNormal
  root_tubr : (validAdh.valid.toSBD.torso ⟨0, t0_act.1, t0_act.2.1⟩).IsTangleUnbreakable k
  root_noMultNe : ∀ A : Finset S.ActiveNode,
    (validAdh.valid.toSBD.torso ⟨0, t0_act.1, t0_act.2.1⟩).IsMultViolator 3 A →
    ((validAdh.valid.toSBD.torso ⟨0, t0_act.1, t0_act.2.1⟩).edgeVerts A).card = k - 1
  /-- Conditional on the root still having `> 6 * chipH k` vertices, it has no `< k` chips. -/
  root_noChipLt : 6 * chipH k < (validAdh.valid.toSBD.torso ⟨0, t0_act.1, t0_act.2.1⟩).verts.card →
    ∀ p : ℕ, 1 ≤ p → p < k →
      ∀ D : Finset S.ActiveNode,
        ¬ (validAdh.valid.toSBD.torso ⟨0, t0_act.1, t0_act.2.1⟩).IsChip (chipS p) (chipH p) p D
  /-- Every remaining `C ∈ remCs` is a nodup list of `≥ 2` active edges of root `0` whose
  image in `torso(0)` is a `(chipS k, chipH k, k)`-smallchip with `lam = k - 1` and doubly
  tri-well-linked in `torso(0)`. -/
  parts_ok : ∀ i (hi : i < remCs.length),
    let C := remCs[i]'hi
    let t0 : S.ActiveNode := ⟨0, t0_act.1, t0_act.2.1⟩
    let H0 := validAdh.valid.toSBD.torso t0
    let C_nbrs := C.toFinset.image (arenaEdgeNbr validAdh.valid t0 t0_deg)
    C.Nodup ∧ 2 ≤ C.length ∧ (∀ e ∈ C, e ∈ S.torsoEdgeSet 0) ∧
    H0.IsSmallChip (chipS k) (chipH k) k C_nbrs ∧
    H0.IsDoublyTriWellLinked C_nbrs ∧ H0.lam C_nbrs = k - 1
  parts_disj : ∀ i (hi : i < remCs.length), ∀ j (hj : j < remCs.length), i ≠ j →
    Disjoint (remCs[i]'hi).toFinset (remCs[j]'hj).toFinset
  /-- Any `(chipS k, chipH k, k)`-smallchip in `torso(0)` intersects one of `remCs`. -/
  maximal : ∀ D : Finset S.ActiveNode,
    (validAdh.valid.toSBD.torso ⟨0, t0_act.1, t0_act.2.1⟩).IsSmallChip (chipS k) (chipH k) k D →
    ∃ (i : ℕ) (hi : i < remCs.length),
      ¬ Disjoint D ((remCs[i]'hi).toFinset.image (arenaEdgeNbr validAdh.valid ⟨0, t0_act.1, t0_act.2.1⟩ t0_deg))

set_option maxHeartbeats 800000 in
/-- One split step preserves `SmallChainInv`. -/
private lemma smallChainInv_step {Gc : HGraph ℕ ℕ} {k : ℕ}
    {S0 S1 : SBDState} {C : List ℕ} {Cs : List (List ℕ)} {mapOut : List ℕ}
    (hk : 1 ≤ k) (hinv : SmallChainInv Gc k S0 (C :: Cs))
    (hSp : IsSplitState S0 S1 0 C mapOut) (hVA1 : S1.ValidAdh Gc) :
    SmallChainInv Gc k S1 Cs := by
  classical
  let hVA0 := hinv.validAdh; let hV0 := hVA0.valid; let hV1 := hVA1.valid
  let t0 : hV0.toSBD.ι := ⟨0, hinv.t0_act.1, hinv.t0_act.2.1⟩
  obtain ⟨hV1_raw, tCN1, tN1, π, htCN1, htN1, hπ, _, hSO⟩ := isSplitState_valid hVA0 hSp
  have hV1_eq : hV1_raw = hV1 := Subsingleton.elim _ _
  subst hV1_eq
  have h0_ne_nN : 0 ≠ S0.nodeNext := by
    have := hV0.active_lt 0 hinv.t0_act.1 hinv.t0_act.2.1; wr_omega
  have ht0_act1 : 0 < S1.capN ∧ S1.nActive.getD 0 0 = 1 ∧ S1.nIsLeaf.getD 0 0 = 0 :=
    ⟨hSp.capN_eq.symm ▸ hinv.t0_act.1,
     by rw [hSp.nActive_other 0 h0_ne_nN]; exact hinv.t0_act.2.1,
     by rw [hSp.nIsLeaf_other 0 h0_ne_nN]; exact hinv.t0_act.2.2⟩
  have htN1_eq : tN1 = ⟨0, ht0_act1.1, ht0_act1.2.1⟩ := Subtype.ext htN1
  have ht0_deg1 : 2 ≤ S1.activeTree.degree ⟨0, ht0_act1.1, ht0_act1.2.1⟩ := by
    rw [← htN1_eq]; exact hSO.contracted.deg_v
  have hC0 := hinv.parts_ok 0 (Nat.zero_lt_succ _)
  dsimp only [List.getElem_cons_zero] at hC0
  obtain ⟨hCnd, hCge2, hCsub, hCsmall, hCdtwl, hClam⟩ := hC0
  let φ0 := SBDState.torsoHGraph_iso_toSBD_torso hVA0 hinv.t0_deg
  let C_nbrs : Finset hV0.toSBD.ι := C.toFinset.image (arenaEdgeNbr hV0 t0 hinv.t0_deg)
  have hC_sub_hg : C.toFinset ⊆ (S0.torsoHGraph 0).edges := fun e he => hCsub e (List.mem_toFinset.mp he)
  have hC_lam_hg : (S0.torsoHGraph 0).lam C.toFinset < k := by
    rw [← φ0.lam_eq hC_sub_hg]
    have hClam' : (hV0.toSBD.torso t0).lam C_nbrs = k - 1 := hClam
    change (hV0.toSBD.torso t0).lam C_nbrs < k
    rw [hClam']; wr_omega
  have hC_dtwl_hg : (S0.torsoHGraph 0).IsDoublyTriWellLinked C.toFinset :=
    (φ0.isDoublyTriWellLinked_iff hC_sub_hg).mp hCdtwl
  -- Internal separations of `S1` have order `< k` and are doubly tri-well-linked!
  have hseps1 := isSplitState_preserves_dtwl_lt hVA0 hSp hinv.seps hC_lam_hg hC_dtwl_hg hVA1
  -- Torsos of `S1`!
  obtain ⟨_, ⟨gC, hIsoC⟩, hOtherIso⟩ := SuperbranchDecomp.isSplitOf_torsos hSO
  obtain ⟨fE_root, hIsoR_raw, _, hfE_unsplit⟩ :=
    isSplitState_root_iso_explicit hVA0 hSp htCN1 htN1 hπ hSO
  have hIsoR : HGraphIso ((hV0.toSBD.torso t0).contractSet C_nbrs)
      (hV1.toSBD.torso ⟨0, ht0_act1.1, ht0_act1.2.1⟩) id fE_root := by
    rw [← htN1_eq]; exact hIsoR_raw
  have hC_nbrs_sub : C_nbrs ⊆ (hV0.toSBD.torso t0).edges := hCsmall.1
  have hV_root_le : (hV1.toSBD.torso ⟨0, ht0_act1.1, ht0_act1.2.1⟩).verts.card ≤
      (hV0.toSBD.torso t0).verts.card := by
    rw [hIsoR.card_verts_eq]
    exact card_verts_contractSet_le C_nbrs
  have hnorm1 : (hV1.toSBD.torso ⟨0, ht0_act1.1, ht0_act1.2.1⟩).IsNormal :=
    hV1.toSBD.torso_isNormal ht0_deg1
  have htubr1 : (hV1.toSBD.torso ⟨0, ht0_act1.1, ht0_act1.2.1⟩).IsTangleUnbreakable k :=
    (hIsoR.isTangleUnbreakable_iff).mpr ((hinv.root_tubr.contractSet hC_nbrs_sub hCdtwl).1)
  have hnoMult1 : ∀ A : Finset S1.ActiveNode,
      (hV1.toSBD.torso ⟨0, ht0_act1.1, ht0_act1.2.1⟩).IsMultViolator 3 A →
      ((hV1.toSBD.torso ⟨0, ht0_act1.1, ht0_act1.2.1⟩).edgeVerts A).card = k - 1 := by
    intro A hA
    obtain ⟨B, hBsub, hBim⟩ := hIsoR.pull_subset hA.1
    subst hBim
    rw [hIsoR.card_edgeVerts_eq hBsub]
    exact no_mult3_ne_contractSet hC_nbrs_sub hClam hinv.root_noMultNe B
      ((hIsoR.isMultViolator_iff hBsub).mp hA)
  have hD_img : ∀ j (hj : j < Cs.length),
      let D := Cs[j]'hj
      let D0 := D.toFinset.image (arenaEdgeNbr hV0 t0 hinv.t0_deg)
      let D1 := D.toFinset.image (arenaEdgeNbr hV1 ⟨0, ht0_act1.1, ht0_act1.2.1⟩ ht0_deg1)
      Disjoint C_nbrs D0 ∧ D1 = (D0.image some).image fE_root := by
    intro j hj
    have hDj := hinv.parts_ok (j + 1) (Nat.succ_lt_succ hj)
    dsimp only [List.getElem_cons_succ] at hDj
    have hdisj_e : Disjoint C.toFinset (Cs[j]'hj).toFinset :=
      hinv.parts_disj 0 (Nat.zero_lt_succ _) (j + 1) (Nat.succ_lt_succ hj) (by wr_omega)
    have hdisj_nbr : Disjoint C_nbrs ((Cs[j]'hj).toFinset.image (arenaEdgeNbr hV0 t0 hinv.t0_deg)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨e₂, he₂, heq⟩ := Finset.mem_image.mp hx2
      have he1_eq_e2 : e₁ = e₂ := φ0.injE (hCsub e₁ (List.mem_toFinset.mp he₁))
        (hDj.2.2.1 e₂ (List.mem_toFinset.mp he₂)) heq.symm
      subst he1_eq_e2
      exact Finset.disjoint_left.mp hdisj_e he₁ he₂
    refine ⟨hdisj_nbr, ?_⟩
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨e, he, rfl⟩
      have heT : e ∈ S0.torsoEdgeSet 0 := hDj.2.2.1 e (List.mem_toFinset.mp he)
      have heNotC : e ∉ C := fun hc =>
        Finset.disjoint_left.mp hdisj_e (List.mem_toFinset.mpr hc) he
      refine ⟨some (arenaEdgeNbr hV0 t0 hinv.t0_deg e),
        ⟨arenaEdgeNbr hV0 t0 hinv.t0_deg e, ⟨e, he, rfl⟩, rfl⟩, ?_⟩
      have h1 := hfE_unsplit e heT heNotC
      simpa only [htN1_eq] using h1
    · rintro ⟨_, ⟨_, ⟨e, he, rfl⟩, rfl⟩, rfl⟩
      have heT : e ∈ S0.torsoEdgeSet 0 := hDj.2.2.1 e (List.mem_toFinset.mp he)
      have heNotC : e ∉ C := fun hc =>
        Finset.disjoint_left.mp hdisj_e (List.mem_toFinset.mpr hc) he
      have h1 := hfE_unsplit e heT heNotC
      exact ⟨e, he, by simpa only [htN1_eq] using h1.symm⟩
  refine ⟨hVA1, ht0_act1, ht0_deg1, hseps1, ?_, hnorm1, htubr1, hnoMult1, ?_, ?_, ?_, ?_⟩
  · -- Non-root torsos have `≤ chipH k` vertices.
    intro z hz hz0
    by_cases hzc : z = tCN1
    · subst hzc
      rw [hIsoC.card_verts_eq]
      have hVchild : ((hV0.toSBD.torso t0).contractSet ((hV0.toSBD.torso t0).compl C_nbrs)).verts =
          (hV0.toSBD.torso t0).edgeVerts C_nbrs := by
        ext v; simp only [HGraph.mem_verts]
        constructor
        · rintro ⟨y, hy, hv⟩
          cases y with
          | none =>
            change v ∈ (hV0.toSBD.torso t0).bd ((hV0.toSBD.torso t0).compl C_nbrs) at hv
            rw [HGraph.bd_compl] at hv
            exact (hV0.toSBD.torso t0).bd_subset_edgeVerts hC_nbrs_sub hv
          | some e =>
            change v ∈ (hV0.toSBD.torso t0).inc e at hv
            have heC : e ∈ C_nbrs := by
              have h1 := HGraph.mem_compl.mp (HGraph.some_mem_contractSet.mp hy)
              by_contra hnot; exact h1.2 (HGraph.mem_compl.mpr ⟨h1.1, hnot⟩)
            exact HGraph.mem_edgeVerts.mpr ⟨e, heC, hv⟩
        · intro hv
          obtain ⟨e, heC, hve⟩ := HGraph.mem_edgeVerts.mp hv
          exact ⟨some e, HGraph.some_mem_contractSet.mpr (HGraph.mem_compl.mpr
            ⟨hC_nbrs_sub heC, fun h => (HGraph.mem_compl.mp h).2 heC⟩), hve⟩
      exact (congrArg Finset.card hVchild).le.trans hCsmall.2.2.2.1
    · have hzR : z ≠ tN1 := fun h => hz0 (by rw [h, htN1])
      obtain ⟨hdeg_pi, fE, hIsoZ⟩ := hOtherIso z hz hzc hzR
      have hpi0 : (π z).1 ≠ 0 := by
        rw [hπ z]
        have hz_ne_nN : z.1 ≠ S0.nodeNext := fun h => hzc (Subtype.ext (h.trans htCN1.symm))
        rw [ite_eq_right hz_ne_nN]; exact hz0
      rw [hIsoZ.card_verts_eq]
      exact hinv.other_le (π z) hdeg_pi hpi0
  · -- No `< k` chips if `6 * chipH k < |V(torso(t0'))|`.
    intro hV1_big p hp1 hpk D hD
    have hV0_big : 6 * chipH k < (hV0.toSBD.torso t0).verts.card := lt_of_lt_of_le hV1_big hV_root_le
    have hprops0 := HGraph.chip_props hinv.root_normal hk hinv.root_tubr (le_of_lt hV0_big)
      (hinv.root_noChipLt hV0_big) (Or.inl hCsmall)
    exact (hIsoR.no_chip_iff).mpr (hprops0.2.2.2.2 p hp1 hpk) D hD
  · -- Remaining parts stay valid smallchips with `dtwl` and `lam = k - 1`!
    intro j hj
    have hDj := hinv.parts_ok (j + 1) (Nat.succ_lt_succ hj)
    dsimp only [List.getElem_cons_succ] at hDj
    obtain ⟨hDnd, hDge2, hDsub, hDsmall0, hDdtwl0, hDlam0⟩ := hDj
    obtain ⟨hdisj_nbr, hD1_eq⟩ := hD_img j hj
    have hdisj_e : Disjoint C.toFinset (Cs[j]'hj).toFinset :=
      hinv.parts_disj 0 (Nat.zero_lt_succ _) (j + 1) (Nat.succ_lt_succ hj) (by wr_omega)
    have hDsub1 : ∀ e ∈ Cs[j]'hj, e ∈ S1.torsoEdgeSet 0 := fun e he =>
      (isSplitState_unsplit_edge hVA0 hSp htCN1 htN1 hπ hSO (hDsub e he) fun hc =>
        Finset.disjoint_left.mp hdisj_e (List.mem_toFinset.mpr hc) (List.mem_toFinset.mpr he)).1
    have hDsmall_c := isSmallChip_contractSet_of_disjoint hC_nbrs_sub hdisj_nbr hDsmall0
    have hDdtwl_c := isDoublyTriWellLinked_contractSet_of_disjoint hC_nbrs_sub hDsmall0.1 hdisj_nbr hDdtwl0
    have hD0_sub : ((Cs[j]'hj).toFinset.image (arenaEdgeNbr hV0 t0 hinv.t0_deg)).image some ⊆
        ((hV0.toSBD.torso t0).contractSet C_nbrs).edges := hDsmall_c.1
    have hDlam_c : ((hV0.toSBD.torso t0).contractSet C_nbrs).lam
        (((Cs[j]'hj).toFinset.image (arenaEdgeNbr hV0 t0 hinv.t0_deg)).image some) = k - 1 := by
      have hlam_eq := HGraph.lam_contractSet hC_nbrs_sub hD0_sub
      have hexp : expandSet C_nbrs (((Cs[j]'hj).toFinset.image (arenaEdgeNbr hV0 t0 hinv.t0_deg)).image some) =
          (Cs[j]'hj).toFinset.image (arenaEdgeNbr hV0 t0 hinv.t0_deg) := by
        ext e
        rw [mem_expandSet]
        constructor
        · rintro (⟨h1, _⟩ | h2)
          · obtain ⟨_, _, hx⟩ := Finset.mem_image.mp h1; cases hx
          · obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp h2; exact Option.some.inj heq ▸ hx
        · intro he; exact Or.inr (Finset.mem_image_of_mem some he)
      exact hlam_eq.trans ((congrArg (hV0.toSBD.torso t0).lam hexp).trans hDlam0)
    refine ⟨hDnd, hDge2, hDsub1, ?_, ?_, ?_⟩
    · rw [hD1_eq]; exact (hIsoR.isSmallChip_iff hD0_sub).mpr hDsmall_c
    · rw [hD1_eq]; exact (hIsoR.isDoublyTriWellLinked_iff hD0_sub).mpr hDdtwl_c
    · rw [hD1_eq]; exact (hIsoR.lam_eq hD0_sub).trans hDlam_c
  · -- Remaining parts stay pairwise disjoint.
    intro i hi j hj hne
    exact hinv.parts_disj (i + 1) (Nat.succ_lt_succ hi) (j + 1) (Nat.succ_lt_succ hj) (by wr_omega)
  · -- Maximality: any `(chipS k, chipH k, k)`-smallchip `D` in `torso(t0')` cannot contain `none`
    -- (since `λ({none}) = λ(C) = k - 1`), so it lifts to a smallchip of `torso(t0)` disjoint from `C`,
    -- which must intersect one of `Cs`!
    intro D hD
    obtain ⟨B, hBsub, hBim⟩ := hIsoR.pull_subset hD.1
    subst hBim
    have hBsmall : ((hV0.toSBD.torso t0).contractSet C_nbrs).IsSmallChip (chipS k) (chipH k) k B :=
      (hIsoR.isSmallChip_iff hBsub).mp hD
    have hnone_not : none ∉ B := by
      intro hmem
      have hlt := hBsmall.2.2.2.2.2 none hmem
      have hnorm_c : ((hV0.toSBD.torso t0).contractSet C_nbrs).IsNormal :=
        (hIsoR.isNormal_iff).mp hnorm1
      have hlam_none : ((hV0.toSBD.torso t0).contractSet C_nbrs).lam {none} = k - 1 := by
        rw [hnorm_c.lam_singleton (hBsub hmem)]; exact hClam
      wr_omega
    obtain ⟨hExpSmall, hExpDisj⟩ := isSmallChip_expand_of_not_none hC_nbrs_sub hnone_not hBsmall
    obtain ⟨idx, hidx, hndj⟩ := hinv.maximal (expandSet C_nbrs B) hExpSmall
    cases idx with
    | zero =>
      dsimp only [List.getElem_cons_zero] at hndj
      exact (hndj hExpDisj.symm).elim
    | succ j =>
      have hj : j < Cs.length := Nat.lt_of_succ_lt_succ hidx
      dsimp only [List.getElem_cons_succ] at hndj
      refine ⟨j, hj, ?_⟩
      rw [(hD_img j hj).2]
      change ¬ Disjoint (B.image fE_root) (((Cs[j]'hj).toFinset.image (arenaEdgeNbr hV0 t0 hinv.t0_deg)).image some |>.image fE_root)
      rw [Finset.not_disjoint_iff] at hndj ⊢
      obtain ⟨e, heExp, heDj⟩ := hndj
      have hseB : some e ∈ B := by
        rcases mem_expandSet.mp heExp with ⟨hn, _⟩ | hs
        · exact (hnone_not hn).elim
        · exact hs
      exact ⟨fE_root (some e), Finset.mem_image_of_mem fE_root hseB,
        Finset.mem_image_of_mem fE_root (Finset.mem_image_of_mem some heDj)⟩

private lemma smallChainInv_run {Gc : HGraph ℕ ℕ} {k t : ℕ} {S S' : SBDState} {Cs : List (List ℕ)}
    (hk : 1 ≤ k) (ht : t = 0) (hc : SplitChain Gc S t Cs S') (hinv : SmallChainInv Gc k S Cs) :
    SmallChainInv Gc k S' [] := by
  induction hc with
  | nil _ _ => exact hinv
  | cons hSp hVA1 _ ih =>
    subst ht
    exact ih rfl (smallChainInv_step hk hinv hSp hVA1)

/-! ## Main mathematical conclusion for Korhonen, Lemma 13.7 -/

/-- **Korhonen, Lemma 13.7 (`lem:tubrtoubrremovesmallchipsalg`) mathematical conclusion** for
`sbdSplitFamily` run on the compact trivial star `St0` with a maximal pairwise-disjoint CSR
family `(off, edges, numParts)` of `(chipS k, chipH k, k)`-smallchips of `St0.torsoHGraph 0`. -/
theorem smallSplitChain_correct {Gc : HGraph ℕ ℕ} {nV k numParts : ℕ}
    {edgeIds off edges : List ℕ} {St0 St' : SBDState}
    (hk : 1 ≤ k) (hTriv : TrivSBDInv Gc nV edgeIds St0)
    (htunb : Gc.IsTangleUnbreakable k)
    (hmult3 : Gc.multiplicity ≤ 3)
    (hnoChipLt : ∀ p : ℕ, 1 ≤ p → p < k → ∀ D : Finset ℕ, ¬ Gc.IsChip (chipS p) (chipH p) p D)
    (hVbig : 6 * chipH k < Gc.verts.card)
    (hCSR : ValidCSROff off edges numParts) (hEnd : edges.Nodup)
    (hEsub : ∀ e ∈ edges, e < edgeIds.length)
    (hsmall : ∀ i < numParts,
      (St0.torsoHGraph 0).IsSmallChip (chipS k) (chipH k) k (csrSlice off edges i).toFinset)
    (hmaximal : ∀ D : Finset ℕ,
      (St0.torsoHGraph 0).IsSmallChip (chipS k) (chipH k) k D →
      ∃ i < numParts, ¬ Disjoint D (csrSlice off edges i).toFinset)
    (hchain : SplitChain Gc St0 0 (csrBigParts off edges numParts) St') :
    ∃ hVA' : St'.ValidAdh Gc,
      (∀ x y : St'.ActiveNode, St'.activeTree.Adj x y →
        2 ≤ St'.activeTree.degree x → 2 ≤ St'.activeTree.degree y →
        (hVA'.valid.toSBD.adh x y).card < k ∧
          Gc.IsDoublyTriWellLinked (hVA'.valid.toSBD.edgeSide x y)) ∧
      (∀ z : St'.ActiveNode, 2 ≤ St'.activeTree.degree z →
        (hVA'.valid.toSBD.torso z).verts.card ≤ 6 * chipH k ∨
        ((hVA'.valid.toSBD.torso z).IsTangleUnbreakable k ∧
         (∀ D : Finset St'.ActiveNode, ¬ (hVA'.valid.toSBD.torso z).IsSmallChip (chipS k) (chipH k) k D) ∧
         (∀ p : ℕ, 1 ≤ p → p < k →
           ∀ D : Finset St'.ActiveNode, ¬ (hVA'.valid.toSBD.torso z).IsChip (chipS p) (chipH p) p D) ∧
         (∀ A : Finset St'.ActiveNode, (hVA'.valid.toSBD.torso z).IsMultViolator 3 A →
           ((hVA'.valid.toSBD.torso z).edgeVerts A).card = k - 1))) := by
  classical
  obtain ⟨hVA0, hdeg2_iff, hno_int_sep, hIsoTriv⟩ := trivSBDInv_validAdh hTriv
  have ht0_act : 0 < St0.capN ∧ St0.nActive.getD 0 0 = 1 ∧ St0.nIsLeaf.getD 0 0 = 0 := by
    have h0lt : 0 < St0.capN := by have := hTriv.nodeNext_eq; have := hTriv.structV.nodeNext_le; wr_omega
    exact ⟨h0lt, by rw [hTriv.nActive_eq 0 h0lt]; simp, by rw [hTriv.nIsLeaf_eq 0 (Nat.zero_le _)]; simp⟩
  let t0 : St0.ActiveNode := ⟨0, ht0_act.1, ht0_act.2.1⟩
  have ht0_deg : 2 ≤ St0.activeTree.degree t0 := (hdeg2_iff t0).mpr rfl
  have htor0_edges : St0.torsoEdgeSet 0 = Finset.range edgeIds.length := by
    obtain ⟨rootSlots, hrootDLL, hrootPerm⟩ := hTriv.root_dll
    have hhe : St0.nodeHalfEdges 0 = rootSlots :=
      (slotWalk_eq_of_validSLL
        (hrootDLL.toValidSLL.mono_cap (Nat.mul_le_mul_left 2 hTriv.structV.teNext_le))
        (le_refl _)).symm
    ext e
    simp only [SBDState.torsoEdgeSet, hhe, List.mem_toFinset, List.mem_map, Finset.mem_range]
    constructor
    · rintro ⟨h, hh, rfl⟩
      rw [hrootPerm.mem_iff, List.mem_map] at hh
      obtain ⟨j, hj, rfl⟩ := hh
      rw [(hTriv.half_root j (List.mem_range.mp hj)).2.2.2]; exact List.mem_range.mp hj
    · intro he
      exact ⟨2 * (e + 1), hrootPerm.mem_iff.mpr (List.mem_map.mpr ⟨e, List.mem_range.mpr he, rfl⟩),
        (hTriv.half_root e he).2.2.2⟩
  let φ0 := SBDState.torsoHGraph_iso_toSBD_torso hVA0 ht0_deg
  have hnorm0 : (hVA0.valid.toSBD.torso t0).IsNormal := hVA0.valid.toSBD.torso_isNormal ht0_deg
  -- Transfer properties `Gc → St0.torsoHGraph 0 → hVA0.valid.toSBD.torso t0`:
  have htubr0 : (hVA0.valid.toSBD.torso t0).IsTangleUnbreakable k :=
    (φ0.isTangleUnbreakable_iff).mpr ((hIsoTriv.isTangleUnbreakable_iff).mp htunb)
  have hnoChipLt0 : ∀ p : ℕ, 1 ≤ p → p < k → ∀ D : Finset St0.ActiveNode,
      ¬ (hVA0.valid.toSBD.torso t0).IsChip (chipS p) (chipH p) p D := fun p hp1 hpk =>
    (φ0.no_chip_iff).mpr ((hIsoTriv.no_chip_iff).mp (hnoChipLt p hp1 hpk))
  have hV0_big : 6 * chipH k < (hVA0.valid.toSBD.torso t0).verts.card := by
    rw [φ0.card_verts_eq, ← hIsoTriv.card_verts_eq]; exact hVbig
  have hnoMult3_0 : ∀ A : Finset St0.ActiveNode, ¬ (hVA0.valid.toSBD.torso t0).IsMultViolator 3 A := by
    intro A hA
    obtain ⟨B, hBsub, hBim⟩ := φ0.pull_subset hA.1
    subst hBim
    have hBviol_h : (St0.torsoHGraph 0).IsMultViolator 3 B := (φ0.isMultViolator_iff hBsub).mp hA
    have hBm : Gc.IsMultViolator 3 (B.image fun j => edgeIds.getD j 0) :=
      (hIsoTriv.isMultViolator_iff hBsub).mpr hBviol_h
    obtain ⟨hBsub', hBcard, hBall⟩ := hBm
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by wr_omega : 0 < (B.image fun j => edgeIds.getD j 0).card)
    have hcc := (HGraph.multiplicity_le_iff_classCount Gc 3).mp hmult3 (Gc.inc e₀)
    have hle : (B.image fun j => edgeIds.getD j 0).card ≤ Gc.classCount (Gc.inc e₀) := by
      unfold HGraph.classCount
      exact Finset.card_le_card fun e he => Finset.mem_filter.mpr ⟨hBsub' he, hBall e he e₀ he₀⟩
    wr_omega
  -- Every slice has length `≥ 2` (by `HGraph.chip_props`).
  have hge2 : ∀ i < numParts, 2 ≤ (csrSlice off edges i).length := fun i hi => by
    have hsub : (csrSlice off edges i).toFinset ⊆ (St0.torsoHGraph 0).edges := (hsmall i hi).1
    have hsc := (φ0.isSmallChip_iff hsub).mpr (hsmall i hi)
    have hprops := HGraph.chip_props hnorm0 hk htubr0 (le_of_lt hV0_big) hnoChipLt0 (Or.inl hsc)
    have hcard := Finset.card_image_of_injOn (fun a ha b hb => φ0.injE (hsub ha) (hsub hb))
    rw [hcard, List.toFinset_card_of_nodup (csrSlice_nodup hEnd i)] at hprops
    exact hprops.2.1
  wr_set Cs := csrBigParts off edges numParts
  have hCs_eq : Cs = (List.range numParts).map (csrSlice off edges) := by
    unfold Cs csrBigParts
    have hflt : (List.range numParts).filter (fun j => decide (2 ≤ (csrSlice off edges j).length)) =
        List.range numParts := by
      rw [List.filter_eq_self]; intro j hj; simp [hge2 j (List.mem_range.mp hj)]
    rw [hflt]
  have hCs_len : Cs.length = numParts := by rw [hCs_eq, List.length_map, List.length_range]
  have hCs_get : ∀ i (hi : i < Cs.length), Cs[i]'hi = csrSlice off edges i := fun i hi => by
    simp only [hCs_eq, List.getElem_map, List.getElem_range]
  have hinit : SmallChainInv Gc k St0 Cs := by
    refine ⟨hVA0, ht0_act, ht0_deg,
      fun x y hxy hx hy => (hno_int_sep hVA0 x y hxy ⟨hx, hy⟩).elim,
      fun z hz hz0 => (hz0 ((hdeg2_iff z).mp hz)).elim,
      hnorm0, htubr0, fun A hA => (hnoMult3_0 A hA).elim,
      fun _ => hnoChipLt0, ?_, ?_, ?_⟩
    · intro i hi
      have hi' : i < numParts := hCs_len ▸ hi
      rw [hCs_get i hi]
      have hsub : (csrSlice off edges i).toFinset ⊆ (St0.torsoHGraph 0).edges := (hsmall i hi').1
      have hsc := (φ0.isSmallChip_iff hsub).mpr (hsmall i hi')
      have hprops := HGraph.chip_props hnorm0 hk htubr0 (le_of_lt hV0_big) hnoChipLt0 (Or.inl hsc)
      refine ⟨csrSlice_nodup hEnd i, hge2 i hi',
        fun e he => by rw [htor0_edges, Finset.mem_range]; exact hEsub e (csrSlice_mem_edges he),
        hsc, hprops.1, hprops.2.2.2.1⟩
    · intro i hi j hj hne
      rw [hCs_get i hi, hCs_get j hj]
      exact csrSlice_disjoint hCSR hEnd (hCs_len ▸ hi) (hCs_len ▸ hj) hne
    · intro D hD
      obtain ⟨B, hBsub, hBim⟩ := φ0.pull_subset hD.1
      subst hBim
      have hBsmall := (φ0.isSmallChip_iff hBsub).mp hD
      obtain ⟨i, hi, hndj⟩ := hmaximal B hBsmall
      have hiC : i < Cs.length := hCs_len.symm ▸ hi
      refine ⟨i, hiC, ?_⟩
      rw [hCs_get i hiC]
      change ¬ Disjoint (B.image (arenaEdgeNbr hVA0.valid t0 ht0_deg))
        ((csrSlice off edges i).toFinset.image (arenaEdgeNbr hVA0.valid t0 ht0_deg))
      rw [Finset.not_disjoint_iff] at hndj ⊢
      obtain ⟨e, heB, heCi⟩ := hndj
      exact ⟨arenaEdgeNbr hVA0.valid t0 ht0_deg e, Finset.mem_image_of_mem _ heB,
        Finset.mem_image_of_mem _ heCi⟩
  have hfin := smallChainInv_run hk rfl hchain hinit
  refine ⟨hfin.validAdh, hfin.seps, fun z hz => ?_⟩
  by_cases hz0 : z.1 = 0
  · have hz_eq : z = ⟨0, hfin.t0_act.1, hfin.t0_act.2.1⟩ := Subtype.ext hz0
    rw [hz_eq]
    by_cases hle : (hfin.validAdh.valid.toSBD.torso ⟨0, hfin.t0_act.1, hfin.t0_act.2.1⟩).verts.card ≤ 6 * chipH k
    · exact Or.inl hle
    · right
      have hbig : 6 * chipH k < (hfin.validAdh.valid.toSBD.torso ⟨0, hfin.t0_act.1, hfin.t0_act.2.1⟩).verts.card := by
        wr_omega
      refine ⟨hfin.root_tubr, fun D hD => ?_, hfin.root_noChipLt hbig, hfin.root_noMultNe⟩
      obtain ⟨i, hi, _⟩ := hfin.maximal D hD
      simp at hi
  · left
    have h1 := hfin.other_le z hz hz0
    wr_omega

end MinorDecomp
