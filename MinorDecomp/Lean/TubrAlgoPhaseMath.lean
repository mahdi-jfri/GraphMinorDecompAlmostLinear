module

public import MinorDecomp.Lean.TubrAlgoMath
public import MinorDecomp.Lean.TubrAlgoSBDMath
public import MinorDecomp.Lean.TubrAlgoTrivMath
public import MinorDecomp.Lean.SmallAdhesionCost
public import MinorDecomp.Lean.SBDReplace
public import MinorDecomp.Lean.SBDReplaceMath
public import MinorDecomp.Lean.TubrAlgoMult
public import MinorDecomp.Lean.TubrAlgoSmall
public import MinorDecomp.Lean.TubrAlgoBigMath
import MinorDecomp.Wram.FastArithHook

/-!
# Pure sweep and invariant-transfer mathematics for Main Lemma 4.7

Provides the shared pure lemmas used by the three torso-refinement sweep phases
(`TubrAlgoPhaseMult`, `TubrAlgoPhaseSmall`, `TubrAlgoPhaseBig`) and the main driver
(`TubrAlgoMain`) for **Korhonen, Main Lemma 4.7** (`the:highlevel:tunbrtounbr`,):

* The four phase invariants on `S : SBDState` (`TubrPre`, `TubrStageInv`, `TubrAfterMultInv`,
  `TubrAfterSmallInv`, `TubrDone`).
* Generic single-torso lifting + `sbdReplaceNode` transfer (`tubr_replace_step`): transfers
  separation invariants (order `< k`, doubly well-linked) and torso invariants across
  `liftedSBDState` + `IsReplacedState`, while preserving every unvisited node `u ∈ q.take n`
  with its exact `torsoHGraph`, `nDeg`, and `nSize`.
* Pool-growth and Lemma 8.6 sum bounds over a BFS top-down order (`q.take n`) of `S`, showing
  that one full sweep over all internal nodes of `S` adds `O((max r k + 1) · |E(G)|)` to every
  pool of `S` and consumes `O((max r k + 1) · |E(G)|)` words of `Assn.tank`.
-/

@[expose] public section

namespace MinorDecomp

open Finset HGraph

/-! ## Phase invariants for Korhonen, Main Lemma 4.7 -/

/-- **Main Lemma 4.7 precondition** on the stored superbranch decomposition `S` of `G`:
every internal separation has order `< k` and is doubly well-linked, and every internal torso is
`k`-tangle-unbreakable. -/
def TubrPre (G : HGraph ℕ ℕ) (k : ℕ) (S : SBDState) : Prop :=
  ∃ hVA : S.ValidAdh G,
    (∀ x y : S.ActiveNode, S.activeTree.Adj x y →
      2 ≤ S.activeTree.degree x → 2 ≤ S.activeTree.degree y →
      (hVA.valid.toSBD.adh x y).card < k ∧ G.IsDoublyWellLinked (hVA.valid.toSBD.edgeSide x y)) ∧
    (∀ t : S.ActiveNode, 2 ≤ S.activeTree.degree t →
      (hVA.valid.toSBD.torso t).IsTangleUnbreakable k)

/-- **Main Lemma 4.7 postcondition** on the stored superbranch decomposition `S'` of `G`:
every internal separation has order `< k` and is doubly well-linked, and every internal torso is
`(6 · chipH k, k)`-unbreakable. -/
def TubrDone (G : HGraph ℕ ℕ) (k : ℕ) (S' : SBDState) : Prop :=
  ∃ hVA : S'.ValidAdh G,
    (∀ x y : S'.ActiveNode, S'.activeTree.Adj x y →
      2 ≤ S'.activeTree.degree x → 2 ≤ S'.activeTree.degree y →
      (hVA.valid.toSBD.adh x y).card < k ∧ G.IsDoublyWellLinked (hVA.valid.toSBD.edgeSide x y)) ∧
    (∀ t : S'.ActiveNode, 2 ≤ S'.activeTree.degree t →
      (hVA.valid.toSBD.torso t).IsUnbreakable (6 * chipH k) k)

/-- Outer loop invariant `𝒯_i` (`0 ≤ i ≤ k`, from Korhonen's proof of Main Lemma 4.7):
every internal separation has order `< k` and is doubly well-linked, and every internal torso is
`k`-tangle-unbreakable and either has `≤ 6 · chipH k` vertices or has no `(s(p), h(p), p)`-chips
for any `1 ≤ p ≤ i`. -/
def TubrStageInv (G : HGraph ℕ ℕ) (k i : ℕ) (S : SBDState) : Prop :=
  ∃ hVA : S.ValidAdh G,
    (∀ x y : S.ActiveNode, S.activeTree.Adj x y →
      2 ≤ S.activeTree.degree x → 2 ≤ S.activeTree.degree y →
      (hVA.valid.toSBD.adh x y).card < k ∧ G.IsDoublyWellLinked (hVA.valid.toSBD.edgeSide x y)) ∧
    (∀ t : S.ActiveNode, 2 ≤ S.activeTree.degree t →
      (hVA.valid.toSBD.torso t).verts.card ≤ 6 * chipH k ∨
        ((hVA.valid.toSBD.torso t).IsTangleUnbreakable k ∧
          ∀ p, 1 ≤ p → p ≤ i → ∀ D, ¬ (hVA.valid.toSBD.torso t).IsChip (chipS p) (chipH p) p D))

/-- Post-Phase-A invariant `𝒯'_{i-1}` (after `tubrMult` with parameter `k`): same as
`TubrStageInv G k (i - 1)`, plus every internal torso with `> 6 · chipH k` vertices has
multiplicity `≤ 3`. -/
def TubrAfterMultInv (G : HGraph ℕ ℕ) (k i : ℕ) (S : SBDState) : Prop :=
  ∃ hVA : S.ValidAdh G,
    (∀ x y : S.ActiveNode, S.activeTree.Adj x y →
      2 ≤ S.activeTree.degree x → 2 ≤ S.activeTree.degree y →
      (hVA.valid.toSBD.adh x y).card < k ∧ G.IsDoublyWellLinked (hVA.valid.toSBD.edgeSide x y)) ∧
    (∀ t : S.ActiveNode, 2 ≤ S.activeTree.degree t →
      (hVA.valid.toSBD.torso t).verts.card ≤ 6 * chipH k ∨
        ((hVA.valid.toSBD.torso t).IsTangleUnbreakable k ∧
          (hVA.valid.toSBD.torso t).multiplicity ≤ 3 ∧
          ∀ p, 1 ≤ p → p < i → ∀ D, ¬ (hVA.valid.toSBD.torso t).IsChip (chipS p) (chipH p) p D))

/-- Post-Phase-B invariant `𝒯''_{i-1}` (after `tubrSmall` with parameter `i`): same as
`TubrStageInv G k (i - 1)`, plus every internal torso with `> 6 · chipH k` vertices has no
`(s(i), h(i), i)`-smallchips and every multiplicity-`3`-violator has rank `i - 1`. -/
def TubrAfterSmallInv (G : HGraph ℕ ℕ) (k i : ℕ) (S : SBDState) : Prop :=
  ∃ hVA : S.ValidAdh G,
    (∀ x y : S.ActiveNode, S.activeTree.Adj x y →
      2 ≤ S.activeTree.degree x → 2 ≤ S.activeTree.degree y →
      (hVA.valid.toSBD.adh x y).card < k ∧ G.IsDoublyWellLinked (hVA.valid.toSBD.edgeSide x y)) ∧
    (∀ t : S.ActiveNode, 2 ≤ S.activeTree.degree t →
      (hVA.valid.toSBD.torso t).verts.card ≤ 6 * chipH k ∨
        ((hVA.valid.toSBD.torso t).IsTangleUnbreakable k ∧
          (∀ p, 1 ≤ p → p < i → ∀ D, ¬ (hVA.valid.toSBD.torso t).IsChip (chipS p) (chipH p) p D) ∧
          (∀ D, ¬ (hVA.valid.toSBD.torso t).IsSmallChip (chipS i) (chipH i) i D) ∧
          (∀ A, (hVA.valid.toSBD.torso t).IsMultViolator 3 A →
            ∀ e ∈ A, ((hVA.valid.toSBD.torso t).inc e).card = i - 1)))

/-- `TubrPre` implies `TubrStageInv G k 0` immediately. -/
theorem tubrPre_to_stage0 {G : HGraph ℕ ℕ} {k : ℕ} {S : SBDState}
    (h : TubrPre G k S) : TubrStageInv G k 0 S := by
  obtain ⟨hVA, hseps, htorsos⟩ := h
  exact ⟨hVA, hseps, fun t ht => Or.inr ⟨htorsos t ht, fun p hp1 hp0 => by wr_omega⟩⟩

/-- `1 ≤ chipH k` and `k ≤ 6 * chipH k` for every `k ≥ 1`. -/
lemma chipH_bounds {k : ℕ} (hk : 1 ≤ k) : 1 ≤ chipH k ∧ k ≤ 6 * chipH k := by
  unfold chipH chipU
  simp only [show k ≠ 0 by wr_omega, ↓reduceIte]
  have h1 : 1 ≤ k ^ (2 * k) := Nat.one_le_pow _ _ hk
  have h2 : k ≤ k ^ (2 * k) := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ (2 * k) := Nat.pow_le_pow_right hk (by wr_omega)
  wr_omega

/-- `TubrStageInv G k k` implies `TubrDone G k S` via Korhonen Lemma 13.5
(`isUnbreakable_six_chipH`). -/
theorem tubrStageK_to_done {G : HGraph ℕ ℕ} {k : ℕ} {S : SBDState}
    (hk : 1 ≤ k) (h : TubrStageInv G k k S) : TubrDone G k S := by
  obtain ⟨hVA, hseps, htorsos⟩ := h
  refine ⟨hVA, hseps, fun t ht => ?_⟩
  rcases htorsos t ht with hsmall | ⟨htunb, hno⟩
  · exact isUnbreakable_of_card_verts_le hsmall (chipH_bounds hk).2
  · exact isUnbreakable_six_chipH hk (hVA.valid.toSBD.torso_isNormal ht) htunb (Or.inr hno)

/-- Transitivity (composition) of hypergraph isomorphisms. -/
lemma HGraph.HGraphIso.trans {V₁ E₁ V₂ E₂ V₃ E₃ : Type}
    [DecidableEq V₁] [DecidableEq E₁] [DecidableEq V₂] [DecidableEq E₂] [DecidableEq V₃] [DecidableEq E₃]
    {G₁ : HGraph V₁ E₁} {G₂ : HGraph V₂ E₂} {G₃ : HGraph V₃ E₃}
    {fV : V₁ → V₂} {fE : E₁ → E₂} {gV : V₂ → V₃} {gE : E₂ → E₃}
    (φ : HGraphIso G₁ G₂ fV fE) (ψ : HGraphIso G₂ G₃ gV gE) :
    HGraphIso G₁ G₃ (gV ∘ fV) (gE ∘ fE) where
  injV := fun v₁ h1 v₂ h2 heq =>
    φ.injV h1 h2 (ψ.injV (φ.verts_eq ▸ Finset.mem_image_of_mem fV h1)
      (φ.verts_eq ▸ Finset.mem_image_of_mem fV h2) heq)
  injE := fun e₁ h1 e₂ h2 heq =>
    φ.injE h1 h2 (ψ.injE (φ.edges_eq ▸ Finset.mem_image_of_mem fE h1)
      (φ.edges_eq ▸ Finset.mem_image_of_mem fE h2) heq)
  edges_eq := by rw [ψ.edges_eq, φ.edges_eq, Finset.image_image]
  inc_eq := fun e he => by
    change G₃.inc (gE (fE e)) = (G₁.inc e).image (gV ∘ fV)
    rw [ψ.inc_eq (fE e) (φ.edges_eq ▸ Finset.mem_image_of_mem fE he), φ.inc_eq e he, Finset.image_image]

/-! ## Parameter monotonicity and rank / degree helpers -/

/-- `chipH` is monotone on `1 ≤ i ≤ k`: `chipH i ≤ chipH k`. -/
lemma chipH_mono {i k : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) : chipH i ≤ chipH k := by
  unfold chipH chipU
  simp only [show i ≠ 0 by wr_omega, show k ≠ 0 by wr_omega, ↓reduceIte]
  exact Nat.mul_le_mul_left 2
    ((Nat.pow_le_pow_left hik (2 * i)).trans (Nat.pow_le_pow_right (by wr_omega) (by wr_omega)))

/-- Every torso of an SBD whose internal adhesions have size `< k` has rank at most `max r k`
(when `G.rank ≤ r`). -/
lemma torso_rank_le_max {G : HGraph ℕ ℕ} {S : SBDState} {k r : ℕ}
    (hVA : S.ValidAdh G) (hrk : G.rank ≤ r)
    (hseps : ∀ x y : S.ActiveNode, S.activeTree.Adj x y →
      2 ≤ S.activeTree.degree x → 2 ≤ S.activeTree.degree y → (hVA.valid.toSBD.adh x y).card < k)
    {t : S.ActiveNode} (_ht : 2 ≤ S.activeTree.degree t) :
    (hVA.valid.toSBD.torso t).rank ≤ max r k ∧
    hVA.valid.toSBD.adhSize ≤ max r k := by
  have hadh : hVA.valid.toSBD.adhSize ≤ max (k - 1) r :=
    adhSize_le_of_internal_lt hVA.valid.toSBD hrk hseps
  have hadh' : hVA.valid.toSBD.adhSize ≤ max r k :=
    le_trans hadh (by rw [max_comm]; exact max_le_max_left r (Nat.sub_le k 1))
  refine ⟨?_, hadh'⟩
  refine Finset.sup_le fun u hu => ?_
  have htu : S.activeTree.Adj t u := (SimpleGraph.mem_neighborFinset _ _ _).mp hu
  change (hVA.valid.toSBD.adh u t).card ≤ max r k
  exact (hVA.valid.toSBD.card_adh_le_adhSize htu.symm).trans hadh'

/-- If `G.rank ≤ 3 * chipH k` (in particular if `G.rank ≤ 2`) and `6 * chipH k < |V(torso t)|`,
then `3 ≤ deg(t)` (so `tubrPopulateTriv` applies). -/
lemma deg_ge3_of_verts_gt_six_chipH {G : HGraph ℕ ℕ} {S : SBDState} {k r : ℕ}
    (hk : 1 ≤ k) (hVA : S.ValidAdh G) (hrk : G.rank ≤ r) (hr3 : r ≤ 3 * chipH k)
    (hseps : ∀ x y : S.ActiveNode, S.activeTree.Adj x y →
      2 ≤ S.activeTree.degree x → 2 ≤ S.activeTree.degree y → (hVA.valid.toSBD.adh x y).card < k)
    {t : S.ActiveNode} (ht : 2 ≤ S.activeTree.degree t)
    (hbig : 6 * chipH k < (S.torsoHGraph t.1).verts.card) :
    3 ≤ S.nDeg.getD t.1 0 := by
  classical
  have ⟨hrk_t, _⟩ := torso_rank_le_max hVA hrk hseps ht
  let φ := SBDState.torsoHGraph_iso_toSBD_torso hVA ht
  have hcardV : (hVA.valid.toSBD.torso t).verts.card = (S.torsoHGraph t.1).verts.card :=
    φ.card_verts_eq
  have hsum_le : (hVA.valid.toSBD.torso t).verts.card ≤
      (hVA.valid.toSBD.torso t).edges.card * max r k := by
    calc (hVA.valid.toSBD.torso t).verts.card
        = ((hVA.valid.toSBD.torso t).edges.biUnion (hVA.valid.toSBD.torso t).inc).card := rfl
      _ ≤ ∑ e ∈ (hVA.valid.toSBD.torso t).edges, ((hVA.valid.toSBD.torso t).inc e).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ (hVA.valid.toSBD.torso t).edges, max r k :=
            Finset.sum_le_sum fun e he => (Finset.le_sup (f := fun x => ((hVA.valid.toSBD.torso t).inc x).card) he).trans hrk_t
      _ = (hVA.valid.toSBD.torso t).edges.card * max r k := by simp
  have hdeg_eq : (hVA.valid.toSBD.torso t).edges.card = S.nDeg.getD t.1 0 := by
    rw [hVA.valid.nDeg_eq_degree t]
    exact SimpleGraph.card_neighborFinset_eq_degree _ _
  have hmax_le : max r k ≤ 3 * chipH k := by
    have hk_le := (chipH_bounds hk).2
    have h1 : k ≤ 3 * chipH k := by
      unfold chipH chipU
      simp only [show k ≠ 0 by wr_omega, ↓reduceIte]
      have : k ≤ k ^ (2 * k) := by
        calc k = k ^ 1 := (pow_one k).symm
          _ ≤ k ^ (2 * k) := Nat.pow_le_pow_right hk (by wr_omega)
      wr_omega
    exact max_le hr3 h1
  by_contra hlt
  have hle2 : S.nDeg.getD t.1 0 ≤ 2 := by wr_omega
  have : (S.torsoHGraph t.1).verts.card ≤ 2 * (3 * chipH k) := by
    rw [← hcardV]
    exact hsum_le.trans (by rw [hdeg_eq]; exact Nat.mul_le_mul hle2 hmax_le)
  wr_omega

/-! ## Generic `SBDReplace` count, sum, and pool-growth bounds -/

lemma sumIntEdgeAdh_le_mul {H : HGraph ℕ ℕ} {St : SBDState} (hVAt : St.ValidAdh H) :
    ∀ m ≤ St.teNext, sumIntEdgeAdh St m ≤ m * hVAt.valid.toSBD.adhSize
  | 0, _ => by simp [sumIntEdgeAdh]
  | m + 1, hm => by
      unfold sumIntEdgeAdh
      have ih := sumIntEdgeAdh_le_mul hVAt m (by wr_omega)
      split_ifs with h
      · have hact : St.isActiveTE m := ⟨h.1, h.2.1, h.2.2.1⟩
        have hv' := hVAt.valid.te_valid m hact
        have hsll := hVAt.valid.adh_sll m hact
        have hlen_le : St.teAdhLen.getD m 0 ≤ hVAt.valid.toSBD.adhSize := by
          rw [← hsll.2.1, ← List.length_map (f := fun s => St.aVert.getD s 0),
            ← List.toFinset_card_of_nodup hsll.2.2.1, hVAt.adh_eq m hact]
          wr_set u : St.ActiveNode := ⟨St.hNode.getD (2 * m) 0, lt_of_lt_of_le hv'.1 hVAt.valid.nodeNext_le, hv'.2.1⟩
          wr_set v : St.ActiveNode := ⟨St.hNode.getD (2 * m + 1) 0, lt_of_lt_of_le hv'.2.2.1 hVAt.valid.nodeNext_le, hv'.2.2.2.1⟩
          have hadj : St.activeTree.Adj u v := ⟨fun heq => hv'.2.2.2.2.1 (congrArg Subtype.val heq), m, hact, Or.inl ⟨rfl, rfl⟩⟩
          exact hVAt.valid.toSBD.card_adh_le_adhSize hadj
        calc sumIntEdgeAdh St m + St.teAdhLen.getD m 0
            ≤ m * hVAt.valid.toSBD.adhSize + hVAt.valid.toSBD.adhSize := Nat.add_le_add ih hlen_le
          _ = (m + 1) * hVAt.valid.toSBD.adhSize := by ring
      · exact ih.trans (Nat.mul_le_mul_right _ (by wr_omega))

/-- `sumLeafDstInc St St.nodeNext ≤ ∑ e ∈ (S.torsoHGraph t).edges, ((S.torsoHGraph t).inc e).card`
for any valid refinement `St` of `S.torsoHGraph t` (where `t` is an internal node of `S`). -/
lemma sumLeafDstInc_le_sum_inc {G : HGraph ℕ ℕ} {S St : SBDState}
    (hV : S.Valid G) {t : ℕ} (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (hVAt : St.ValidAdh (S.torsoHGraph t)) :
    sumLeafDstInc St St.nodeNext ≤
      ∑ e ∈ (S.torsoHGraph t).edges, ((S.torsoHGraph t).inc e).card := by
  let hVt := hVAt.valid
  have hhintEx := exists_int_of_refinement hV ht_cap ht_act ht_deg hVt
  have hsum_eq : ∀ m, sumLeafDstInc St m =
      ∑ l ∈ (Finset.range m).filter (fun l => St.nActive.getD l 0 = 1 ∧ St.nIsLeaf.getD l 0 = 1),
        (St.hg.toHGraph.inc (St.hTorsoE.getD (St.hOpp.getD (St.nEdgeHead.getD l 0) 0) 0)).card := by
    intro m
    induction m with
    | zero => simp [sumLeafDstInc]
    | succ m ih =>
      unfold sumLeafDstInc
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.sum_insert (by simp), ih]; dsimp only; wr_omega
      · exact ih
  rw [hsum_eq]
  wr_set Lset := (Finset.range St.nodeNext).filter (fun l => St.nActive.getD l 0 = 1 ∧ St.nIsLeaf.getD l 0 = 1)
  have hterm : ∀ l ∈ Lset,
      (St.hg.toHGraph.inc (St.hTorsoE.getD (St.hOpp.getD (St.nEdgeHead.getD l 0) 0) 0)).card ≤
      ((S.torsoHGraph t).inc (St.nLeafEdge.getD l 0)).card := by
    intro l hl
    simp only [Lset, Finset.mem_filter, Finset.mem_range] at hl
    obtain ⟨hl_lt, ha, hl1⟩ := hl
    have hl_cap : l < St.capN := lt_of_lt_of_le hl_lt hVt.nodeNext_le
    have hld := (hVt.leaf_flag ⟨l, hl_cap, ha⟩).1.mp hl1
    have hlopp := leaf_opp_internal hVt hhintEx ⟨hl_lt, ha, hl1⟩
    wr_set hV_ := St.hOpp.getD (St.nEdgeHead.getD l 0) 0
    wr_set v : St.ActiveNode :=
      ⟨St.hNode.getD hV_ 0, lt_of_lt_of_le hlopp.2.2.2.2.2.2.2.2.1 hVt.nodeNext_le,
       hlopp.2.2.2.2.2.2.2.2.2.1⟩
    have hv_deg : 2 ≤ St.activeTree.degree v := hVt.deg_ge2_of_isLeaf_zero v hlopp.2.2.2.2.2.2.2.2.2.2.1
    have hhV_mem : hV_ ∈ St.nodeHalfEdges v.1 := hlopp.2.2.2.2.2.2.2.2.2.2.2.2
    have haSt := hVt.arena_edge_of_half v hv_deg hV_ hhV_mem
    have hinjSt : Set.InjOn (fun lv => St.vGlob.getD lv 0) (St.hg.toHGraph.inc (St.hTorsoE.getD hV_ 0)) := by
      intro x hx y hy hxy
      exact hVt.arena_vGlob_inj v hv_deg x
        (HGraph.mem_edgeVerts.mpr ⟨_, List.mem_toFinset.mpr (List.mem_map.mpr ⟨hV_, hhV_mem, rfl⟩), hx⟩)
        y (HGraph.mem_edgeVerts.mpr ⟨_, List.mem_toFinset.mpr (List.mem_map.mpr ⟨hV_, hhV_mem, rfl⟩), hy⟩) hxy
    have hteV := (((hVt.node_dll v.1 v.2.1 v.2.2).2.2.1 hV_).mp hhV_mem).1.1
    have hvV := hVt.te_valid _ hteV
    have hactV := ((hVt.node_dll v.1 v.2.1 v.2.2).2.2.1 hV_).mp hhV_mem
    have hne_lv : (⟨l, hl_cap, ha⟩ : St.ActiveNode) ≠ v := fun h => by
      have h0 := congrArg Subtype.val h; dsimp only [v] at h0
      have h1 := hlopp.2.2.2.2.2.2.2.2.2.2.1; rw [← h0] at h1; wr_omega
    have hepsV : (St.hNode.getD (2 * St.hEdge.getD hV_ 0) 0 = l ∧ St.hNode.getD (2 * St.hEdge.getD hV_ 0 + 1) 0 = v.1) ∨
        (St.hNode.getD (2 * St.hEdge.getD hV_ 0) 0 = v.1 ∧ St.hNode.getD (2 * St.hEdge.getD hV_ 0 + 1) 0 = l) := by
      rcases hactV.1.2 with c | c
      · right; exact ⟨(congrArg (fun k => St.hNode.getD k 0) c).symm.trans hactV.2,
          by rw [← hvV.2.2.2.2.2.1, ← congrArg (fun k => St.hOpp.getD k 0) c, hlopp.2.2.2.2.2.1, hlopp.2.2.2.2.1]⟩
      · left; exact ⟨by rw [← hvV.2.2.2.2.2.2.1, ← congrArg (fun k => St.hOpp.getD k 0) c, hlopp.2.2.2.2.2.1, hlopp.2.2.2.2.1],
          (congrArg (fun k => St.hNode.getD k 0) c).symm.trans hactV.2⟩
    have hadj_lv : St.activeTree.Adj ⟨l, hl_cap, ha⟩ v := ⟨hne_lv, _, hteV, hepsV⟩
    rw [← Finset.card_image_of_injOn hinjSt, haSt.2.2, hVAt.adh_eq _ hteV]
    have hsym : hVt.toSBD.adh
        ⟨St.hNode.getD (2 * St.hEdge.getD hV_ 0) 0, lt_of_lt_of_le hvV.1 hVt.nodeNext_le, hvV.2.1⟩
        ⟨St.hNode.getD (2 * St.hEdge.getD hV_ 0 + 1) 0, lt_of_lt_of_le hvV.2.2.1 hVt.nodeNext_le, hvV.2.2.2.1⟩ =
        hVt.toSBD.adh ⟨l, hl_cap, ha⟩ v := by
      rcases hepsV with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · congr 1 <;> exact Subtype.ext (by assumption)
      · have h1' : (⟨St.hNode.getD (2 * St.hEdge.getD hV_ 0) 0, lt_of_lt_of_le hvV.1 hVt.nodeNext_le, hvV.2.1⟩ : St.ActiveNode) = v :=
          Subtype.ext h0
        have h2' : (⟨St.hNode.getD (2 * St.hEdge.getD hV_ 0 + 1) 0, lt_of_lt_of_le hvV.2.2.1 hVt.nodeNext_le, hvV.2.2.2.1⟩ : St.ActiveNode) =
            ⟨l, hl_cap, ha⟩ := Subtype.ext h1
        rw [h1', h2']; exact hVt.toSBD.adh_symm hadj_lv
    rw [hsym]; unfold SuperbranchDecomp.adh
    rw [SuperbranchDecomp.edgeSide_leaf hVt.toSBD hld hadj_lv]
    apply Finset.card_le_card; intro x hx
    obtain ⟨e', he', _, hx'⟩ := (HGraph.mem_bd.mp hx).1
    rw [Finset.mem_singleton.mp he'] at hx'; exact hx'
  have hinjL : Set.InjOn (fun l => St.nLeafEdge.getD l 0) (Lset : Set ℕ) := by
    intro l₁ h1 l₂ h2 heq
    simp only [Lset, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at h1 h2
    have h1' : St.activeTree.degree ⟨l₁, lt_of_lt_of_le h1.1 hVt.nodeNext_le, h1.2.1⟩ ≤ 1 :=
      (hVt.leaf_flag _).1.mp h1.2.2
    have h2' : St.activeTree.degree ⟨l₂, lt_of_lt_of_le h2.1 hVt.nodeNext_le, h2.2.1⟩ ≤ 1 :=
      (hVt.leaf_flag _).1.mp h2.2.2
    exact congrArg Subtype.val (hVt.leaf_inj _ _ h1' h2' heq)
  have himg_sub : Lset.image (fun l => St.nLeafEdge.getD l 0) ⊆ (S.torsoHGraph t).edges := by
    intro e he
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp he
    simp only [Lset, Finset.mem_filter, Finset.mem_range] at hl
    exact hVt.leaf_mem ⟨l, lt_of_lt_of_le hl.1 hVt.nodeNext_le, hl.2.1⟩ ((hVt.leaf_flag _).1.mp hl.2.2)
  calc ∑ l ∈ Lset, (St.hg.toHGraph.inc (St.hTorsoE.getD (St.hOpp.getD (St.nEdgeHead.getD l 0) 0) 0)).card
      ≤ ∑ l ∈ Lset, ((S.torsoHGraph t).inc (St.nLeafEdge.getD l 0)).card := Finset.sum_le_sum hterm
    _ = ∑ e ∈ Lset.image (fun l => St.nLeafEdge.getD l 0), ((S.torsoHGraph t).inc e).card :=
          (Finset.sum_image (f := fun e => ((S.torsoHGraph t).inc e).card) hinjL).symm
    _ ≤ ∑ e ∈ (S.torsoHGraph t).edges, ((S.torsoHGraph t).inc e).card :=
          Finset.sum_le_sum_of_subset himg_sub

/-! ## Generic torso-sweep invariant & single-step transfer -/

/-- Node `t` of `S` has degree `d = S.nDeg[t]` and incidence sum `sumInc = S.nSize[t] - d`. -/
lemma torso_d_and_sumInc {G : HGraph ℕ ℕ} {S : SBDState} (hVA : S.ValidAdh G)
    {t : S.ActiveNode} (ht : 2 ≤ S.activeTree.degree t) :
    (S.torsoHGraph t.1).edges.card = S.nDeg.getD t.1 0 ∧
    (∑ e ∈ (S.torsoHGraph t.1).edges, ((S.torsoHGraph t.1).inc e).card) + S.nDeg.getD t.1 0 = S.nSize.getD t.1 0 ∧
    (S.torsoHGraph t.1).verts.card ≤ ∑ e ∈ (S.torsoHGraph t.1).edges, ((S.torsoHGraph t.1).inc e).card := by
  classical
  obtain ⟨hcard, _⟩ := torsoHGraph_card_and_size hVA t.2.1 t.2.2 ht
  let φ := SBDState.torsoHGraph_iso_toSBD_torso hVA ht
  have hdeg : S.nDeg.getD t.1 0 = (S.torsoHGraph t.1).edges.card := by
    rw [hVA.valid.nDeg_eq_degree t, hcard]
    exact (SimpleGraph.card_neighborFinset_eq_degree _ _).symm
  have hsum_eq : ∑ e ∈ (S.torsoHGraph t.1).edges, ((S.torsoHGraph t.1).inc e).card =
      ∑ e ∈ (hVA.valid.toSBD.torso t).edges, ((hVA.valid.toSBD.torso t).inc e).card := by
    rw [φ.edges_eq, Finset.sum_image (fun e₁ h1 e₂ h2 heq => φ.injE h1 h2 heq)]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [φ.inc_eq e he, Finset.card_image_of_injOn fun v₁ hv1 v₂ hv2 hv =>
      φ.injV (HGraph.mem_verts.mpr ⟨e, he, hv1⟩) (HGraph.mem_verts.mpr ⟨e, he, hv2⟩) hv]
  have h1 : S.nSize.getD t.1 0 = (S.torsoHGraph t.1).size := by
    rw [hVA.nSize_eq_torso_size ht]
    unfold HGraph.size; rw [hcard, hsum_eq]
  have hverts : (S.torsoHGraph t.1).verts.card ≤
      ∑ e ∈ (S.torsoHGraph t.1).edges, ((S.torsoHGraph t.1).inc e).card := by
    calc (S.torsoHGraph t.1).verts.card
        = ((S.torsoHGraph t.1).edges.biUnion (S.torsoHGraph t.1).inc).card := rfl
      _ ≤ ∑ e ∈ (S.torsoHGraph t.1).edges, ((S.torsoHGraph t.1).inc e).card := Finset.card_biUnion_le
  unfold HGraph.size at h1
  exact ⟨hdeg.symm, by wr_omega, hverts⟩

/-- Remaining torso-size work in a sweep over `q[idx .. n - 1]`. -/
def tubrSweepRemSize (S0 : SBDState) (q : List ℕ) (idx n : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ico idx n, SBDState.saF S0 (q.getD j 0)

/-- Remaining degree sum in a sweep over `q[idx .. n - 1]`. -/
def tubrSweepRemDeg (S0 : SBDState) (q : List ℕ) (idx n : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ico idx n,
    if S0.nIsLeaf.getD (q.getD j 0) 0 = 0 then S0.nDeg.getD (q.getD j 0) 0 else 0

lemma tubrSweepRemSize_step (S0 : SBDState) (q : List ℕ) {idx n : ℕ} (h : idx < n) :
    tubrSweepRemSize S0 q idx n =
      tubrSweepRemSize S0 q (idx + 1) n + SBDState.saF S0 (q.getD idx 0) := by
  unfold tubrSweepRemSize
  have h1 := Finset.add_sum_erase (Finset.Ico idx n) (fun j => SBDState.saF S0 (q.getD j 0))
    (Finset.mem_Ico.mpr ⟨le_refl idx, h⟩)
  have hd : (Finset.Ico idx n).erase idx = Finset.Ico (idx + 1) n := by
    ext x; simp only [Finset.mem_erase, Finset.mem_Ico]; wr_omega
  rw [hd] at h1; wr_omega

lemma tubrSweepRemDeg_step (S0 : SBDState) (q : List ℕ) {idx n : ℕ} (h : idx < n) :
    tubrSweepRemDeg S0 q idx n =
      tubrSweepRemDeg S0 q (idx + 1) n +
      (if S0.nIsLeaf.getD (q.getD idx 0) 0 = 0 then S0.nDeg.getD (q.getD idx 0) 0 else 0) := by
  unfold tubrSweepRemDeg
  have h1 := Finset.add_sum_erase (Finset.Ico idx n)
    (fun j => if S0.nIsLeaf.getD (q.getD j 0) 0 = 0 then S0.nDeg.getD (q.getD j 0) 0 else 0)
    (Finset.mem_Ico.mpr ⟨le_refl idx, h⟩)
  have hd : (Finset.Ico idx n).erase idx = Finset.Ico (idx + 1) n := by
    ext x; simp only [Finset.mem_erase, Finset.mem_Ico]; wr_omega
  rw [hd] at h1; wr_omega

lemma tubrSweepRemSize_zero_le {G : HGraph ℕ ℕ} {S0 : SBDState} {q : List ℕ} {n : ℕ}
    (hVA0 : S0.ValidAdh G) (hT : S0.IsTopOrder (q.take n)) (hn : n ≤ q.length) :
    tubrSweepRemSize S0 q 0 n ≤ 3 * (hVA0.valid.toSBD.adhSize + 1) * G.edges.card := by
  unfold tubrSweepRemSize
  have hI : Finset.Ico 0 n = Finset.range n := by ext x; simp
  rw [hI, hT.sum_eq hn (SBDState.saF S0)]
  exact hVA0.sum_saF_le

lemma tubrSweepRemDeg_zero_le {G : HGraph ℕ ℕ} {S0 : SBDState} {q : List ℕ} {n : ℕ}
    (hV0 : S0.Valid G) (hT : S0.IsTopOrder (q.take n)) (hn : n ≤ q.length) :
    tubrSweepRemDeg S0 q 0 n ≤ 3 * G.edges.card := by
  unfold tubrSweepRemDeg
  have hI : Finset.Ico 0 n = Finset.range n := by ext x; simp
  rw [hI, hT.sum_eq hn (fun t => if S0.nIsLeaf.getD t 0 = 0 then S0.nDeg.getD t 0 else 0),
    hV0.sum_active]
  have hle : ∑ x : hV0.toSBD.ι, (if S0.nIsLeaf.getD x.1 0 = 0 then S0.nDeg.getD x.1 0 else 0) ≤
      ∑ x ∈ hV0.toSBD.internals, hV0.toSBD.tree.degree x := by
    rw [← Finset.sum_filter]
    refine le_trans (Finset.sum_le_sum fun x _ => by rw [hV0.nDeg_eq_degree x]; exact le_rfl)
      (Finset.sum_le_sum_of_subset ?_)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV0.deg_ge2_of_isLeaf_zero x hx⟩
  exact hle.trans hV0.toSBD.sum_degree_internals_le

/-- Safe vertex-lifting state: maps `vGlob[0..St.vNext)` and `aVert[1..St.adhNext)` through
`l2a` (clamping any out-of-range dead slot `≥ nV` to index `0`, i.e. `l2a[0]`), and installs
an all-zero `gMark` of length `capVG'`. -/
def clampSBDVerts (St : SBDState) (nV : ℕ) : SBDState :=
  { St with
    vGlob := (List.range St.hg.capV).map fun i =>
      if i < St.vNext then (if St.vGlob.getD i 0 < nV then St.vGlob.getD i 0 else 0)
      else St.vGlob.getD i 0
    aVert := (List.range St.capA).map fun i =>
      if 1 ≤ i ∧ i < St.adhNext then (if St.aVert.getD i 0 < nV then St.aVert.getD i 0 else 0)
      else St.aVert.getD i 0 }

def liftedSBDStateSafe (St : SBDState) (l2a : List ℕ) (nV capVG' : ℕ) : SBDState :=
  liftedSBDState (clampSBDVerts St nV) l2a capVG'

lemma liftedSBDStateSafe_vGlob_lt {H : HGraph ℕ ℕ} {nV capVG' capV_S : ℕ}
    {l2a vm : List ℕ} {St : SBDState}
    (hnV : 1 ≤ nV) (hc : VertCompaction H nV l2a vm) (hH_lt : ∀ av ∈ H.verts, av < capV_S)
    (hvN_le : St.vNext ≤ St.hg.capV) :
    ∀ i < (liftedSBDStateSafe St l2a nV capVG').vNext,
      (liftedSBDStateSafe St l2a nV capVG').vGlob.getD i 0 < capV_S := by
  intro i hi
  unfold liftedSBDStateSafe
  have hi' : i < (clampSBDVerts St nV).vNext := hi
  rw [liftedSBDState_vGlob hi' hvN_le]
  dsimp only [clampSBDVerts]
  have hi_capV : i < St.hg.capV := lt_of_lt_of_le hi hvN_le
  have hinner : ((List.range St.hg.capV).map fun j =>
      if j < St.vNext then (if St.vGlob.getD j 0 < nV then St.vGlob.getD j 0 else 0)
      else St.vGlob.getD j 0).getD i 0 =
      if St.vGlob.getD i 0 < nV then St.vGlob.getD i 0 else 0 := by
    rw [List.getD_eq_getElem _ _ (by simp; exact hi_capV), List.getElem_map, List.getElem_range]
    simp only [show i < St.vNext from hi, ↓reduceIte]
  rw [hinner]
  split_ifs with hlt
  · exact hH_lt _ (hc.l2a_mem _ hlt)
  · exact hH_lt _ (hc.l2a_mem 0 (by wr_omega))

/-- Clamping dead `vGlob`/`aVert` entries `≥ nV` to `0` preserves `ValidAdh` whenever `St.capVG = nV`
and `1 ≤ nV`, because every active arena vertex and active adhesion slot already has value `< nV`. -/
private lemma clampSBDVerts_validAdh {H : HGraph ℕ ℕ} {nV : ℕ} {l2a vm : List ℕ} {St : SBDState}
    (hnV : 1 ≤ nV) (hc : VertCompaction H nV l2a vm)
    (hVA : St.ValidAdh (compactHGraph H (fun av => vm.getD av 0 - 1)))
    (hcapVG : St.capVG = nV) :
    (clampSBDVerts St nV).ValidAdh (compactHGraph H (fun av => vm.getD av 0 - 1)) ∧
    (∀ lv < (clampSBDVerts St nV).vNext, (clampSBDVerts St nV).vGlob.getD lv 0 < nV) := by
  let hV := hVA.valid
  wr_set Gc := compactHGraph H (fun av => vm.getD av 0 - 1)
  have hvG_map : ∀ i < St.vNext, (clampSBDVerts St nV).vGlob.getD i 0 =
      if St.vGlob.getD i 0 < nV then St.vGlob.getD i 0 else 0 := fun i hi => by
    have hi_c : i < St.hg.capV := lt_of_lt_of_le hi hV.vNext_le
    dsimp only [clampSBDVerts]
    rw [List.getD_eq_getElem _ _ (by simp; exact hi_c), List.getElem_map, List.getElem_range]
    simp only [hi, ↓reduceIte]
  have haV_map : ∀ i, 1 ≤ i → i < St.adhNext → (clampSBDVerts St nV).aVert.getD i 0 =
      if St.aVert.getD i 0 < nV then St.aVert.getD i 0 else 0 := fun i h1 hi => by
    have hi_c : i < St.capA := lt_of_lt_of_le hi hV.adhNext_le
    dsimp only [clampSBDVerts]
    rw [List.getD_eq_getElem _ _ (by simp; exact hi_c), List.getElem_map, List.getElem_range]
    simp only [h1, hi, and_self, ↓reduceIte]
  have haVert_lt : ∀ te (hte : St.isActiveTE te), ∀ a ∈ St.teAdhSlots te, St.aVert.getD a 0 < nV := by
    intro te hte a ha
    have hmem : St.aVert.getD a 0 ∈ hV.toSBD.adh
        ⟨St.hNode.getD (2 * te) 0, lt_of_lt_of_le (hV.te_valid te hte).1 hV.nodeNext_le, (hV.te_valid te hte).2.1⟩
        ⟨St.hNode.getD (2 * te + 1) 0, lt_of_lt_of_le (hV.te_valid te hte).2.2.1 hV.nodeNext_le,
          (hV.te_valid te hte).2.2.2.1⟩ := by
      rw [← hVA.adh_eq te hte, List.mem_toFinset]; exact List.mem_map_of_mem ha
    obtain ⟨⟨e, _, heG, hve⟩, _⟩ := HGraph.mem_bd.mp hmem
    have hvGc : St.aVert.getD a 0 ∈ Gc.verts := HGraph.mem_verts.mpr ⟨e, heG, hve⟩
    rw [hc.compact_verts, mem_range] at hvGc; exact hvGc
  have haV_eq_slot : ∀ te (hte : St.isActiveTE te), ∀ a ∈ St.teAdhSlots te,
      (clampSBDVerts St nV).aVert.getD a 0 = St.aVert.getD a 0 := fun te hte a ha => by
    have hb := (hV.adh_sll te hte).1.bounds a ha
    rw [haV_map a hb.1 hb.2]; simp only [haVert_lt te hte a ha, ↓reduceIte]
  have hvG_eq_act : ∀ he ∈ St.hg.toHGraph.edges, ∀ lv ∈ St.hg.toHGraph.inc he,
      (clampSBDVerts St nV).vGlob.getD lv 0 = St.vGlob.getD lv 0 := fun he hhe lv hlv => by
    have ⟨h1, h2⟩ := hV.arena_verts_lt he hhe lv hlv
    rw [hvG_map lv h1]; simp only [hcapVG ▸ h2, ↓reduceIte]
  have hSV' : (clampSBDVerts St nV).StructValid :=
    ⟨hV.len_nActive, hV.len_nIsLeaf, hV.len_nLeafEdge, hV.len_nDeg, hV.len_nSize,
     hV.len_nParEdge, hV.len_nEdgeHead, hV.len_teActive, hV.len_teAdhHead, hV.len_teAdhLen,
     hV.len_hNode, hV.len_hOpp, hV.len_hEdge, hV.len_hPrev, hV.len_hNext, hV.len_hTorsoE,
     by simp [clampSBDVerts], hV.len_aNext,
     by simp [clampSBDVerts], hV.len_eToH, hV.len_gMark,
     hV.nodeNext_le, hV.teNext_pos, hV.teNext_le, hV.adhNext_pos, hV.adhNext_le,
     hV.vNext_le, hV.hg_valid, hV.gMark_zero⟩
  have hV' : (clampSBDVerts St nV).Valid Gc := by
    refine ⟨hSV', hV.root_lt, hV.root_active, hV.active_lt, hV.active_bin,
      hV.te_valid, hV.node_dll, hV.isTree, hV.leaf_flag, hV.supercubic,
      hV.leaf_mem, hV.leaf_inj, hV.leaf_surj, hV.par_root, hV.par_nonroot,
      ?_, ?_, hV.arena_edges_cover, ?_, hV.arena_verts_disj, ?_, hV.node_size_eq⟩
    · intro te hte
      obtain ⟨hsll, hslen, hsnd, hlt⟩ := hV.adh_sll te hte
      have hm : (St.teAdhSlots te).map (fun a => (clampSBDVerts St nV).aVert.getD a 0) =
          (St.teAdhSlots te).map (fun a => St.aVert.getD a 0) :=
        List.map_congr_left fun a ha => haV_eq_slot te hte a ha
      refine ⟨hsll, hslen, hm.symm ▸ hsnd, fun a ha => ?_⟩
      rw [haV_eq_slot te hte a ha]; exact hlt a ha
    · intro x hx h hh
      obtain ⟨he_mem, he2h, himg⟩ := hV.arena_edge_of_half x hx h hh
      have hte : St.isActiveTE (St.hEdge.getD h 0) :=
        (((hV.node_dll x.1 x.2.1 x.2.2).2.2.1 h).mp hh).1.1
      refine ⟨he_mem, he2h, ?_⟩
      have hlhs : (St.hg.toHGraph.inc (St.hTorsoE.getD h 0)).image (fun lv => (clampSBDVerts St nV).vGlob.getD lv 0) =
          (St.hg.toHGraph.inc (St.hTorsoE.getD h 0)).image (fun lv => St.vGlob.getD lv 0) :=
        Finset.image_congr fun lv hlv => hvG_eq_act _ he_mem lv hlv
      have hrhs : (St.teAdhSlots (St.hEdge.getD h 0)).map (fun a => (clampSBDVerts St nV).aVert.getD a 0) =
          (St.teAdhSlots (St.hEdge.getD h 0)).map (fun a => St.aVert.getD a 0) :=
        List.map_congr_left fun a ha => haV_eq_slot _ hte a ha
      change (St.hg.toHGraph.inc (St.hTorsoE.getD h 0)).image (fun lv => (clampSBDVerts St nV).vGlob.getD lv 0) =
        ((St.teAdhSlots (St.hEdge.getD h 0)).map (fun a => (clampSBDVerts St nV).aVert.getD a 0)).toFinset
      rw [hlhs, hrhs, himg]
    · intro he hhe lv hlv
      rw [hvG_eq_act he hhe lv hlv]; exact hV.arena_verts_lt he hhe lv hlv
    · intro x hx lv₁ h1 lv₂ h2 heq
      have hact1 : ∃ he ∈ St.hg.toHGraph.edges, lv₁ ∈ St.hg.toHGraph.inc he := by
        obtain ⟨he, hhe, hlv⟩ := HGraph.mem_edgeVerts.mp h1
        obtain ⟨h, hh, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hhe)
        exact ⟨_, (hV.arena_edge_of_half x hx h hh).1, hlv⟩
      have hact2 : ∃ he ∈ St.hg.toHGraph.edges, lv₂ ∈ St.hg.toHGraph.inc he := by
        obtain ⟨he, hhe, hlv⟩ := HGraph.mem_edgeVerts.mp h2
        obtain ⟨h, hh, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hhe)
        exact ⟨_, (hV.arena_edge_of_half x hx h hh).1, hlv⟩
      obtain ⟨he1, hhe1, hlv1⟩ := hact1; obtain ⟨he2, hhe2, hlv2⟩ := hact2
      rw [hvG_eq_act he1 hhe1 lv₁ hlv1, hvG_eq_act he2 hhe2 lv₂ hlv2] at heq
      exact hV.arena_vGlob_inj x hx lv₁ h1 lv₂ h2 heq
  refine ⟨⟨hV', fun te hte => ?_⟩, fun lv hlv => ?_⟩
  · have hm : (St.teAdhSlots te).map (fun a => (clampSBDVerts St nV).aVert.getD a 0) =
        (St.teAdhSlots te).map (fun a => St.aVert.getD a 0) :=
      List.map_congr_left fun a ha => haV_eq_slot te hte a ha
    change ((St.teAdhSlots te).map fun a => (clampSBDVerts St nV).aVert.getD a 0).toFinset = _
    rw [hm]; exact hVA.adh_eq te hte
  · rw [hvG_map lv hlv]
    split_ifs <;> wr_omega

/-- Safe version of `liftedSBDState_validAdh` requiring only `1 ≤ nV` and `St.capVG = nV`
(no bound needed on dead/unreferenced `vGlob` or `aVert` slots). -/
theorem liftedSBDStateSafe_validAdh {H : HGraph ℕ ℕ} {nV capVG' : ℕ} {l2a vm : List ℕ} {St : SBDState}
    (hnV : 1 ≤ nV) (hc : VertCompaction H nV l2a vm)
    (hVA : St.ValidAdh (compactHGraph H (fun av => vm.getD av 0 - 1)))
    (hcapVG : St.capVG = nV)
    (hH_lt : ∀ av ∈ H.verts, av < capVG') :
    let St' := liftedSBDStateSafe St l2a nV capVG'
    St'.ValidAdh H ∧
    (∀ hVA' : St'.ValidAdh H,
      hVA'.valid.toSBD.adhSize = hVA.valid.toSBD.adhSize ∧
      (∀ x y : St'.ActiveNode, St'.activeTree.Adj x y →
        hVA'.valid.toSBD.edgeSide x y = hVA.valid.toSBD.edgeSide x y ∧
        (hVA'.valid.toSBD.adh x y).card = (hVA.valid.toSBD.adh x y).card ∧
        (H.IsDoublyWellLinked (hVA'.valid.toSBD.edgeSide x y) ↔
          (compactHGraph H (fun av => vm.getD av 0 - 1)).IsDoublyWellLinked
            (hVA.valid.toSBD.edgeSide x y))) ∧
      (∀ z : St'.ActiveNode, 2 ≤ St'.activeTree.degree z →
        HGraphIso (hVA.valid.toSBD.torso z) (hVA'.valid.toSBD.torso z)
          (fun lv => l2a.getD lv 0) id)) := by
  obtain ⟨hVAc, hvGc⟩ := clampSBDVerts_validAdh hnV hc hVA hcapVG
  obtain ⟨hVAl, _, hprops⟩ := liftedSBDState_validAdh hc hVAc hH_lt hvGc
  exact ⟨hVAl, fun hVA' => hprops hVA'⟩

/-- Generic single-step transfer of a torso predicate `P_old` (for unvisited nodes `u` in
`q[idx+1 .. n-1]`) and `P_new` (for visited/newly-created internal nodes) across lifting a compact
refinement `St` of `compactHGraph (S.torsoHGraph t)` and splicing it via `IsReplacedState`. -/
theorem tubr_replace_torso_transfer
    {G : HGraph ℕ ℕ} {k : ℕ} {S St S' : SBDState} {t nV : ℕ} {l2a vm nodeMap : List ℕ}
    {P_new : ∀ {V E : Type} [DecidableEq V] [DecidableEq E], HGraph V E → Prop}
    (hP_iso : ∀ {V₁ E₁ V₂ E₂ : Type} [DecidableEq V₁] [DecidableEq E₁] [DecidableEq V₂] [DecidableEq E₂]
      {H₁ : HGraph V₁ E₁} {H₂ : HGraph V₂ E₂} {fV : V₁ → V₂} {fE : E₁ → E₂},
      HGraphIso H₁ H₂ fV fE → P_new H₁ → P_new H₂)
    (hVA : S.ValidAdh G)
    (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (hnV : 1 ≤ nV)
    (hcomp : VertCompaction (S.torsoHGraph t) nV l2a vm)
    (hVA_c : St.ValidAdh (compactHGraph (S.torsoHGraph t) (fun av => vm.getD av 0 - 1)))
    (hcapVG : St.capVG = nV)
    (hsepsS : ∀ x y : S.ActiveNode, S.activeTree.Adj x y →
      2 ≤ S.activeTree.degree x → 2 ≤ S.activeTree.degree y →
      (hVA.valid.toSBD.adh x y).card < k ∧ G.IsDoublyWellLinked (hVA.valid.toSBD.edgeSide x y))
    (hsepsSt : ∀ x y : St.ActiveNode, St.activeTree.Adj x y →
      2 ≤ St.activeTree.degree x → 2 ≤ St.activeTree.degree y →
      (hVA_c.valid.toSBD.adh x y).card < k ∧
        (compactHGraph (S.torsoHGraph t) (fun av => vm.getD av 0 - 1)).IsDoublyTriWellLinked
          (hVA_c.valid.toSBD.edgeSide x y))
    (htorsosSt : ∀ z : St.ActiveNode, 2 ≤ St.activeTree.degree z →
      P_new (hVA_c.valid.toSBD.torso z))
    (hR : IsReplacedState S (liftedSBDStateSafe St l2a nV S.hg.capV) S' t nodeMap)
    (hVA' : S'.ValidAdh G) :
    (∀ x' y' : S'.ActiveNode, S'.activeTree.Adj x' y' →
      2 ≤ S'.activeTree.degree x' → 2 ≤ S'.activeTree.degree y' →
      (hVA'.valid.toSBD.adh x' y').card < k ∧ G.IsDoublyWellLinked (hVA'.valid.toSBD.edgeSide x' y')) ∧
    (∀ z : S'.ActiveNode, 2 ≤ S'.activeTree.degree z →
      (∃ u : S.ActiveNode, u.1 = z.1 ∧ u.1 ≠ t ∧ 2 ≤ S.activeTree.degree u ∧
        ∃ fV fE, HGraphIso (hVA.valid.toSBD.torso u) (hVA'.valid.toSBD.torso z) fV fE) ∨
      P_new (hVA'.valid.toSBD.torso z)) := by
  have hH_lt : ∀ av ∈ (S.torsoHGraph t).verts, av < S.hg.capV := fun av hav => by
    obtain ⟨e, he, hve⟩ := HGraph.mem_verts.mp hav
    rw [S.torsoHGraph_inc_of_mem he] at hve
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    exact lt_of_lt_of_le (hVA.valid.arena_verts_lt _ (hVA.valid.arena_edge_of_half ⟨t, ht_cap, ht_act⟩ ht_deg h hh).1 av hve).1
      hVA.valid.vNext_le
  obtain ⟨hVAl, hl_props⟩ := liftedSBDStateSafe_validAdh hnV hcomp hVA_c hcapVG hH_lt
  obtain ⟨_, hl_seps, hl_torsos⟩ := hl_props hVAl
  have hsepsL : ∀ x y : (liftedSBDStateSafe St l2a nV S.hg.capV).ActiveNode,
      (liftedSBDStateSafe St l2a nV S.hg.capV).activeTree.Adj x y →
      2 ≤ (liftedSBDStateSafe St l2a nV S.hg.capV).activeTree.degree x →
      2 ≤ (liftedSBDStateSafe St l2a nV S.hg.capV).activeTree.degree y →
      (hVAl.valid.toSBD.adh x y).card < k ∧
        (S.torsoHGraph t).IsDoublyWellLinked (hVAl.valid.toSBD.edgeSide x y) := by
    intro x y hxy hx hy
    obtain ⟨_, hcard, hdwl_iff⟩ := hl_seps x y hxy
    obtain ⟨hlt, hdtwl⟩ := hsepsSt x y hxy hx hy
    exact ⟨hcard.symm ▸ hlt, hdwl_iff.mpr ⟨hdtwl.1.isWellLinked, hdtwl.2.isWellLinked⟩⟩
  obtain ⟨hseps', htorsos'⟩ := isReplacedState_torsos_and_seps hVA ht_cap ht_act ht_deg hVAl hR hsepsS hsepsL hVA'
  refine ⟨hseps', fun z hz => ?_⟩
  rcases htorsos' z hz with h_old | ⟨x, hx, fV, fE, hIso⟩
  · exact Or.inl h_old
  · exact Or.inr (hP_iso hIso (hP_iso (hl_torsos x hx) (htorsosSt x hx)))

/-! ## Layout address helpers and sharp replacement-cost bound -/

/-- `mkSBDLayout h cN cTE cA cV cE cI cVG` satisfies `AddrsOk` on the empty state whenever
`h + sbdSpace cN cTE cA cV cE cI cVG < 2 ^ w`. -/
lemma mkSBDLayout_addrsOk {h cN cTE cA cV cE cI cVG w : ℕ}
    (hw : h + sbdSpace cN cTE cA cV cE cI cVG < 2 ^ w) :
    (mkSBDLayout h cN cTE cA cV cE cI cVG).AddrsOk
      (emptySBDState cN cTE cA cV cE cI cVG) w := by
  unfold sbdSpace hgSpace at hw
  constructor <;> (dsimp [mkSBDLayout, mkHGLayout, hgSpace, emptySBDState, emptyHGState]; wr_omega)

/-- Swapping `gMarkP` to `gMarkBufP` preserves `AddrsOk` on `liftedSBDStateSafe St l2a nV capVG'`. -/
lemma SBDLayout.AddrsOk.swap_gMark_safe {L : SBDLayout} {St : SBDState} {l2a : List ℕ}
    {nV gMarkBufP capVG' w : ℕ}
    (h : L.AddrsOk St w) (hgm : gMarkBufP + capVG' < 2 ^ w) :
    ({ L with gMarkP := gMarkBufP } : SBDLayout).AddrsOk
      (liftedSBDStateSafe St l2a nV capVG') w where
  descP := h.descP; hdrP := h.hdrP; hgDescP := h.hgDescP; hgHdrP := h.hgHdrP
  hgVDegP := h.hgVDegP; hgVIncHeadP := h.hgVIncHeadP; hgVMarkP := h.hgVMarkP
  hgEActiveP := h.hgEActiveP; hgESizeP := h.hgESizeP; hgEIncHeadP := h.hgEIncHeadP
  hgEMarkP := h.hgEMarkP; hgIncVP := h.hgIncVP; hgIncEP := h.hgIncEP
  hgViPrevP := h.hgViPrevP; hgViNextP := h.hgViNextP; hgEiNextP := h.hgEiNextP
  nActiveP := h.nActiveP; nIsLeafP := h.nIsLeafP; nLeafEdgeP := h.nLeafEdgeP
  nDegP := h.nDegP; nSizeP := h.nSizeP; nParEdgeP := h.nParEdgeP; nEdgeHeadP := h.nEdgeHeadP
  teActiveP := h.teActiveP; teAdhHeadP := h.teAdhHeadP; teAdhLenP := h.teAdhLenP
  hNodeP := h.hNodeP; hOppP := h.hOppP; hEdgeP := h.hEdgeP
  hPrevP := h.hPrevP; hNextP := h.hNextP; hTorsoEP := h.hTorsoEP
  aVertP := h.aVertP; aNextP := h.aNextP; vGlobP := h.vGlobP; eToHP := h.eToHP
  gMarkP := hgm

/-- All array address bounds for `mkHGLayout h cV cE cI` follow from `h + hgSpace cV cE cI < 2 ^ w`. -/
lemma mkHGLayout_addrs_lt {h cV cE cI w : ℕ} (hw : h + hgSpace cV cE cI < 2 ^ w) :
    let L := mkHGLayout h cV cE cI
    L.descP + 13 < 2 ^ w ∧ L.hdrP + 4 < 2 ^ w ∧
    L.vDegP + cV < 2 ^ w ∧ L.vIncHeadP + cV < 2 ^ w ∧ L.vMarkP + cV < 2 ^ w ∧
    L.eActiveP + cE < 2 ^ w ∧ L.eSizeP + cE < 2 ^ w ∧ L.eIncHeadP + cE < 2 ^ w ∧
    L.eMarkP + cE < 2 ^ w ∧ L.incVP + cI < 2 ^ w ∧ L.incEP + cI < 2 ^ w ∧
    L.viPrevP + cI < 2 ^ w ∧ L.viNextP + cI < 2 ^ w ∧ L.eiNextP + cI < 2 ^ w := by
  unfold hgSpace at hw
  dsimp only [mkHGLayout]
  wr_omega

/-- Direct bound on `replaceNodeWork S St` for refinements with `St.nodeNext ≤ 2 * d + 1`,
`St.teNext ≤ 2 * d + 1`, and `St.vNext ≤ vB` (used uniformly across all three phases). -/
lemma tubrReplaceNode_cost_bound {G : HGraph ℕ ℕ} {S St : SBDState} {t vB aB : ℕ}
    (hVA : S.ValidAdh G) (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩)
    (hVAt : St.ValidAdh (S.torsoHGraph t))
    (ha : hVAt.valid.toSBD.adhSize ≤ aB)
    (hn : St.nodeNext ≤ 2 * (S.torsoHGraph t).edges.card + 1)
    (hte : St.teNext ≤ 2 * (S.torsoHGraph t).edges.card + 1)
    (hv : St.vNext ≤ vB) :
    replaceNodeWork S St ≤
      50 * vB + 600 * (2 * (S.torsoHGraph t).edges.card + 1) * aB +
      500 * (S.torsoHGraph t).size + 4200 * (S.torsoHGraph t).edges.card + 3000 := by
  wr_set d := (S.torsoHGraph t).edges.card
  wr_set sz := (S.torsoHGraph t).size
  let hVt := hVAt.valid
  have hsumAdh : sumIntEdgeAdh St St.teNext ≤ (2 * d + 1) * aB :=
    (sumIntEdgeAdh_le_mul hVAt St.teNext le_rfl).trans (Nat.mul_le_mul hte ha)
  -- `sumLeafInc S St St.nodeNext ≤ 2 * sz`
  have hsumLeaf : sumLeafInc S St St.nodeNext ≤ 2 * sz := by
    have hsplit : ∀ m, sumLeafInc S St m =
        (∑ l ∈ (Finset.range m).filter (fun l => St.nActive.getD l 0 = 1 ∧ St.nIsLeaf.getD l 0 = 1),
          (S.hg.toHGraph.inc (St.nLeafEdge.getD l 0)).card) + sumLeafDstInc St m := by
      intro m
      induction m with
      | zero => simp [sumLeafInc, sumLeafDstInc]
      | succ m ih =>
        unfold sumLeafInc sumLeafDstInc
        rw [Finset.range_add_one, Finset.filter_insert]
        split_ifs with h
        · rw [Finset.sum_insert (by simp), ih]; dsimp only; wr_omega
        · wr_omega
    rw [hsplit]
    have hdst := sumLeafDstInc_le_sum_inc hVA.valid ht_cap ht_act ht_deg hVAt
    wr_set Lset := (Finset.range St.nodeNext).filter (fun l => St.nActive.getD l 0 = 1 ∧ St.nIsLeaf.getD l 0 = 1)
    have hsrc : ∑ l ∈ Lset, (S.hg.toHGraph.inc (St.nLeafEdge.getD l 0)).card ≤
        ∑ e ∈ (S.torsoHGraph t).edges, ((S.torsoHGraph t).inc e).card := by
      have hterm : ∀ l ∈ Lset, (S.hg.toHGraph.inc (St.nLeafEdge.getD l 0)).card =
          ((S.torsoHGraph t).inc (St.nLeafEdge.getD l 0)).card := fun l hl => by
        simp only [Lset, Finset.mem_filter, Finset.mem_range] at hl
        have heU : St.nLeafEdge.getD l 0 ∈ S.torsoEdgeSet t :=
          hVt.leaf_mem ⟨l, lt_of_lt_of_le hl.1 hVt.nodeNext_le, hl.2.1⟩ ((hVt.leaf_flag _).1.mp hl.2.2)
        rw [SBDState.torsoHGraph_inc_of_mem heU]
      have hinjL : Set.InjOn (fun l => St.nLeafEdge.getD l 0) (Lset : Set ℕ) := by
        intro l₁ h1 l₂ h2 heq
        simp only [Lset, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at h1 h2
        exact congrArg Subtype.val
          (hVt.leaf_inj ⟨l₁, lt_of_lt_of_le h1.1 hVt.nodeNext_le, h1.2.1⟩
            ⟨l₂, lt_of_lt_of_le h2.1 hVt.nodeNext_le, h2.2.1⟩
            ((hVt.leaf_flag _).1.mp h1.2.2) ((hVt.leaf_flag _).1.mp h2.2.2) heq)
      have himg_sub : Lset.image (fun l => St.nLeafEdge.getD l 0) ⊆ (S.torsoHGraph t).edges := by
        intro e he; obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp he
        simp only [Lset, Finset.mem_filter, Finset.mem_range] at hl
        exact hVt.leaf_mem ⟨l, lt_of_lt_of_le hl.1 hVt.nodeNext_le, hl.2.1⟩ ((hVt.leaf_flag _).1.mp hl.2.2)
      calc ∑ l ∈ Lset, (S.hg.toHGraph.inc (St.nLeafEdge.getD l 0)).card
          = ∑ l ∈ Lset, ((S.torsoHGraph t).inc (St.nLeafEdge.getD l 0)).card := Finset.sum_congr rfl hterm
        _ = ∑ e ∈ Lset.image (fun l => St.nLeafEdge.getD l 0), ((S.torsoHGraph t).inc e).card :=
              (Finset.sum_image (f := fun e => ((S.torsoHGraph t).inc e).card) hinjL).symm
        _ ≤ ∑ e ∈ (S.torsoHGraph t).edges, ((S.torsoHGraph t).inc e).card :=
              Finset.sum_le_sum_of_subset himg_sub
    have hsum_le_sz : ∑ e ∈ (S.torsoHGraph t).edges, ((S.torsoHGraph t).inc e).card ≤ sz := by
      unfold sz HGraph.size; wr_omega
    wr_omega
  -- Sum of `(nDeg + 1)` over active internal nodes of `St` is `≤ 3 * d + (2 * d + 1)`.
  have hsumDeg : (∑ x ∈ Finset.range St.nodeNext,
      if St.nActive.getD x 0 = 1 ∧ St.nIsLeaf.getD x 0 = 0 then St.nDeg.getD x 0 + 1 else 0) ≤
      5 * d + 1 := by
    have hsub : (Finset.range St.nodeNext).filter (fun x => St.nActive.getD x 0 = 1 ∧ St.nIsLeaf.getD x 0 = 0) ⊆
        St.activeSet := fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_range] at hx
      exact SBDState.mem_activeSet.mpr ⟨lt_of_lt_of_le hx.1 hVt.nodeNext_le, hx.2.1⟩
    rw [← Finset.sum_filter]
    wr_set Iset := (Finset.range St.nodeNext).filter (fun x => St.nActive.getD x 0 = 1 ∧ St.nIsLeaf.getD x 0 = 0)
    have hsplit : ∑ x ∈ Iset, (St.nDeg.getD x 0 + 1) =
        (∑ x ∈ Iset, St.nDeg.getD x 0) + Iset.card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have hcard_le : Iset.card ≤ 2 * d + 1 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp; exact hn)
    have hdeg_le : ∑ x ∈ Iset, St.nDeg.getD x 0 ≤ 3 * d := by
      calc ∑ x ∈ Iset, St.nDeg.getD x 0
          ≤ ∑ x ∈ St.activeSet, (if St.nIsLeaf.getD x 0 = 0 then St.nDeg.getD x 0 else 0) := by
            have h1 : ∑ x ∈ Iset, St.nDeg.getD x 0 =
                ∑ x ∈ Iset, (if St.nIsLeaf.getD x 0 = 0 then St.nDeg.getD x 0 else 0) :=
              Finset.sum_congr rfl fun x hx => by simp only [(Finset.mem_filter.mp hx).2.2, ↓reduceIte]
            rw [h1]; exact Finset.sum_le_sum_of_subset hsub
        _ = ∑ x : hVt.toSBD.ι, (if St.nIsLeaf.getD x.1 0 = 0 then St.nDeg.getD x.1 0 else 0) :=
            hVt.sum_active _
        _ ≤ ∑ x ∈ hVt.toSBD.internals, hVt.toSBD.tree.degree x := by
            rw [← Finset.sum_filter]
            refine le_trans (Finset.sum_le_sum fun x _ => by rw [hVt.nDeg_eq_degree x]; exact le_rfl)
              (Finset.sum_le_sum_of_subset fun x hx => ?_)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hVt.deg_ge2_of_isLeaf_zero x hx⟩
        _ ≤ 3 * d := hVt.toSBD.sum_degree_internals_le
    wr_omega
  unfold replaceNodeWork
  have h600 : 600 * (2 * d + 1) * aB = 600 * ((2 * d + 1) * aB) := by ring
  wr_omega

/-! ## Hereditary `k`-tangle-unbreakability of internal torsos under doubly tri-well-linked separations -/

/-- Contracting every internal neighbor's `edgeSide` around an internal node `z` of a superbranch
decomposition `𝒯` of a normal `k`-tangle-unbreakable hypergraph `G` shows that `𝒯.torso z` is
`k`-tangle-unbreakable whenever all internal separations of `𝒯` are doubly tri-well-linked
(iterated Korhonen Lemma 6.32). -/
theorem SuperbranchDecomp.torso_isTangleUnbreakable_of_dtwl {V E : Type} [DecidableEq V] [DecidableEq E]
    {G : HGraph V E} {k : ℕ} (hnorm : G.IsNormal) (htunb : G.IsTangleUnbreakable k)
    (𝒯 : SuperbranchDecomp G)
    (hdtwl : ∀ x y : 𝒯.ι, 𝒯.tree.Adj x y → 2 ≤ 𝒯.tree.degree x → 2 ≤ 𝒯.tree.degree y →
      G.IsDoublyTriWellLinked (𝒯.edgeSide x y))
    {z : 𝒯.ι} (hz : 2 ≤ 𝒯.tree.degree z) :
    (𝒯.torso z).IsTangleUnbreakable k := by
  classical
  let I : Finset 𝒯.ι := (𝒯.tree.neighborFinset z).filter (fun u => 2 ≤ 𝒯.tree.degree u)
  let H (S : Finset 𝒯.ι) : HGraph V (E ⊕ 𝒯.ι) :=
    { edges := (G.edges \ S.biUnion (fun u => 𝒯.edgeSide u z)).image Sum.inl ∪ S.image Sum.inr
      inc := fun
        | Sum.inl e => G.inc e
        | Sum.inr u => G.bd (𝒯.edgeSide u z) }
  have hstep : ∀ S : Finset 𝒯.ι, S ⊆ I →
      (H S).IsTangleUnbreakable k ∧
      ∀ v ∈ I \ S,
        (H S).IsDoublyTriWellLinked ((𝒯.edgeSide v z).image Sum.inl) ∧
        (H S).bd ((𝒯.edgeSide v z).image Sum.inl) = G.bd (𝒯.edgeSide v z) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      have φ₀ : HGraphIso G (H ∅) id Sum.inl :=
        { injV := fun _ _ _ _ h => h
          injE := fun _ _ _ _ h => Sum.inl.inj h
          edges_eq := by simp [H]
          inc_eq := fun e _ => by simp [H] }
      refine ⟨φ₀.isTangleUnbreakable_iff.mpr htunb, fun v hv => ?_⟩
      have hvI : v ∈ I := (Finset.mem_sdiff.mp hv).1
      have hvN : v ∈ 𝒯.tree.neighborFinset z := (Finset.mem_filter.mp hvI).1
      have hvDeg : 2 ≤ 𝒯.tree.degree v := (Finset.mem_filter.mp hvI).2
      have hsub : 𝒯.edgeSide v z ⊆ G.edges := 𝒯.edgeSide_subset v z
      refine ⟨(φ₀.isDoublyTriWellLinked_iff hsub).mpr (hdtwl v z (𝒯.mem_nbr.mp hvN).symm hvDeg hz), ?_⟩
      simpa using φ₀.bd_eq hsub
    | @insert u S huS ih =>
      intro hSI
      have huI : u ∈ I := hSI (Finset.mem_insert_self u S)
      have hS : S ⊆ I := (Finset.subset_insert u S).trans hSI
      obtain ⟨hHS_tunb, hHS_rem⟩ := ih hS
      have huIS : u ∈ I \ S := Finset.mem_sdiff.mpr ⟨huI, huS⟩
      obtain ⟨hA_dtwl, hA_bd⟩ := hHS_rem u huIS
      wr_set A : Finset (E ⊕ 𝒯.ι) := (𝒯.edgeSide u z).image Sum.inl
      have huN : u ∈ 𝒯.tree.neighborFinset z := (Finset.mem_filter.mp huI).1
      have hA_sub : A ⊆ (H S).edges := by
        intro x hx
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, Finset.mem_sdiff.mpr ⟨𝒯.edgeSide_subset u z he, ?_⟩, rfl⟩)
        intro hmem
        obtain ⟨w, hwS, hew⟩ := Finset.mem_biUnion.mp hmem
        have hwN : w ∈ 𝒯.tree.neighborFinset z := (Finset.mem_filter.mp (hS hwS)).1
        have hne : u ≠ w := fun h => huS (h ▸ hwS)
        exact Finset.disjoint_left.mp (𝒯.edgeSide_disjoint_of_ne (𝒯.mem_nbr.mp huN) (𝒯.mem_nbr.mp hwN) hne) he hew
      wr_set C : HGraph V (Option (E ⊕ 𝒯.ι)) := (H S).contractSet A
      have hC_tunb : C.IsTangleUnbreakable k := (hHS_tunb.contractSet hA_sub hA_dtwl).1
      let g : Option (E ⊕ 𝒯.ι) → E ⊕ 𝒯.ι := fun
        | none => Sum.inr u
        | some x => x
      have φ : HGraphIso C (H (insert u S)) id g :=
        { injV := fun _ _ _ _ h => h
          injE := by
            intro x₁ hx₁ x₂ hx₂ hg
            cases x₁ with
            | none =>
              cases x₂ with
              | none => rfl
              | some y₂ =>
                have hy₂ : y₂ ∈ (H S).edges := (HGraph.mem_compl.mp (HGraph.some_mem_contractSet.mp hx₂)).1
                have : y₂ = Sum.inr u := hg.symm
                subst this
                simp only [H, Finset.mem_union, Finset.mem_image] at hy₂
                rcases hy₂ with ⟨_, _, h⟩ | ⟨w, hwS, h⟩
                · cases h
                · exact (huS (Sum.inr.inj h ▸ hwS)).elim
            | some y₁ =>
              cases x₂ with
              | none =>
                have hy₁ : y₁ ∈ (H S).edges := (HGraph.mem_compl.mp (HGraph.some_mem_contractSet.mp hx₁)).1
                have : y₁ = Sum.inr u := hg
                subst this
                simp only [H, Finset.mem_union, Finset.mem_image] at hy₁
                rcases hy₁ with ⟨_, _, h⟩ | ⟨w, hwS, h⟩
                · cases h
                · exact (huS (Sum.inr.inj h ▸ hwS)).elim
              | some y₂ => exact congrArg some hg
          edges_eq := by
            ext x
            simp only [Finset.mem_image, C, HGraph.mem_contractSet_edges, H, Finset.mem_union,
              Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert, A, g]
            constructor
            · rintro (⟨e, ⟨heG, heU⟩, rfl⟩ | ⟨w, rfl | hwS, rfl⟩)
              · refine ⟨some (Sum.inl e), Or.inr ⟨Sum.inl e, Or.inl ⟨e, ⟨heG, ?_⟩, rfl⟩, ?_, rfl⟩, rfl⟩
                · rintro ⟨w, hwS, hew⟩; exact heU ⟨w, Or.inr hwS, hew⟩
                · rintro ⟨e', he', h⟩; cases Sum.inl.inj h; exact heU ⟨u, Or.inl rfl, he'⟩
              · exact ⟨none, Or.inl rfl, rfl⟩
              · refine ⟨some (Sum.inr w), Or.inr ⟨Sum.inr w, Or.inr ⟨w, hwS, rfl⟩, ?_, rfl⟩, rfl⟩
                rintro ⟨_, _, h⟩; cases h
            · rintro ⟨y, rfl | ⟨z', hz', hz'A, rfl⟩, rfl⟩
              · exact Or.inr ⟨u, Or.inl rfl, rfl⟩
              · rcases hz' with ⟨e, ⟨heG, heS⟩, rfl⟩ | ⟨w, hwS, rfl⟩
                · refine Or.inl ⟨e, ⟨heG, ?_⟩, rfl⟩
                  rintro ⟨w, rfl | hwS, hew⟩
                  · exact hz'A ⟨e, hew, rfl⟩
                  · exact heS ⟨w, hwS, hew⟩
                · exact Or.inr ⟨w, Or.inr hwS, rfl⟩
          inc_eq := by
            intro x _
            cases x with
            | none => simpa [C, HGraph.contractSet, H, g] using hA_bd.symm
            | some y => cases y <;> simp [C, HGraph.contractSet, H, g] }
      refine ⟨φ.isTangleUnbreakable_iff.mpr hC_tunb, fun v hv => ?_⟩
      have hvI : v ∈ I := (Finset.mem_sdiff.mp hv).1
      have hvNot : v ∉ insert u S := (Finset.mem_sdiff.mp hv).2
      have hvu : v ≠ u := fun h => hvNot (h ▸ Finset.mem_insert_self u S)
      have hvS : v ∉ S := fun h => hvNot (Finset.mem_insert_of_mem h)
      have hvN : v ∈ 𝒯.tree.neighborFinset z := (Finset.mem_filter.mp hvI).1
      obtain ⟨hD_dtwl, hD_bd⟩ := hHS_rem v (Finset.mem_sdiff.mpr ⟨hvI, hvS⟩)
      wr_set D : Finset (E ⊕ 𝒯.ι) := (𝒯.edgeSide v z).image Sum.inl
      have hD_sub : D ⊆ (H S).edges := by
        intro x hx
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, Finset.mem_sdiff.mpr ⟨𝒯.edgeSide_subset v z he, ?_⟩, rfl⟩)
        intro hmem
        obtain ⟨w, hwS, hew⟩ := Finset.mem_biUnion.mp hmem
        have hwN : w ∈ 𝒯.tree.neighborFinset z := (Finset.mem_filter.mp (hS hwS)).1
        have hne : v ≠ w := fun h => hvS (h ▸ hwS)
        exact Finset.disjoint_left.mp (𝒯.edgeSide_disjoint_of_ne (𝒯.mem_nbr.mp hvN) (𝒯.mem_nbr.mp hwN) hne) he hew
      have hdisj : Disjoint A D := by
        rw [Finset.disjoint_left]
        intro x hxA hxD
        obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hxA
        obtain ⟨e₂, he₂, h⟩ := Finset.mem_image.mp hxD
        cases Sum.inl.inj h
        exact Finset.disjoint_left.mp (𝒯.edgeSide_disjoint_of_ne (𝒯.mem_nbr.mp huN) (𝒯.mem_nbr.mp hvN) hvu.symm) he₁ he₂
      have hDs_sub : D.image some ⊆ C.edges := by
        intro y hy
        obtain ⟨x, hxD, rfl⟩ := Finset.mem_image.mp hy
        exact HGraph.some_mem_contractSet.mpr (HGraph.mem_compl.mpr ⟨hD_sub hxD, Finset.disjoint_right.mp hdisj hxD⟩)
      have hDs_img : (D.image some).image g = D := by
        rw [Finset.image_image]; exact Finset.image_id
      have hC_dtwl : C.IsDoublyTriWellLinked (D.image some) :=
        isDoublyTriWellLinked_contractSet_of_disjoint hA_sub hD_sub hdisj hD_dtwl
      have hC_bd : C.bd (D.image some) = G.bd (𝒯.edgeSide v z) := by
        rw [HGraph.bd_contractSet hA_sub hDs_sub]
        have hexp : HGraph.expandSet A (D.image some) = D := by ext x; simp [HGraph.mem_expandSet]
        rw [hexp, hD_bd]
      refine ⟨?_, ?_⟩
      · have := (φ.isDoublyTriWellLinked_iff hDs_sub).mpr hC_dtwl
        rwa [hDs_img] at this
      · have := φ.bd_eq hDs_sub
        simpa [hDs_img, hC_bd] using this
  have hHI_tunb : (H I).IsTangleUnbreakable k := (hstep I Finset.Subset.rfl).1
  let fE : 𝒯.ι → E ⊕ 𝒯.ι := fun s =>
    if hs : 2 ≤ 𝒯.tree.degree s then Sum.inr s
    else Sum.inl (𝒯.leafVal s (by have := 𝒯.supercubic s; wr_omega))
  have ψ : HGraphIso (𝒯.torso z) (H I) id fE :=
    { injV := fun _ _ _ _ h => h
      injE := by
        intro s₁ _ s₂ _ heq
        dsimp only [fE] at heq
        by_cases h1 : 2 ≤ 𝒯.tree.degree s₁ <;> by_cases h2 : 2 ≤ 𝒯.tree.degree s₂
        · simp [h1, h2] at heq; exact heq
        · simp [h1, h2] at heq
        · simp [h1, h2] at heq
        · simp only [h1, h2, ↓reduceDIte] at heq
          have hl1 : 𝒯.tree.degree s₁ ≤ 1 := by have := 𝒯.supercubic s₁; wr_omega
          have hl2 : 𝒯.tree.degree s₂ ≤ 1 := by have := 𝒯.supercubic s₂; wr_omega
          have hlv : 𝒯.lmap ⟨s₁, hl1⟩ = 𝒯.lmap ⟨s₂, hl2⟩ := Subtype.ext (Sum.inl.inj heq)
          exact congrArg Subtype.val (𝒯.lmap.injective hlv)
      edges_eq := by
        ext x
        simp only [Finset.mem_image, SuperbranchDecomp.torso, H, Finset.mem_union,
          Finset.mem_sdiff, Finset.mem_biUnion, I, Finset.mem_filter]
        constructor
        · rintro (⟨e, ⟨heG, heNotI⟩, rfl⟩ | ⟨s, ⟨hsN, hs2⟩, rfl⟩)
          · have hmemU : e ∈ (𝒯.tree.neighborFinset z).biUnion (fun s => 𝒯.edgeSide s z) := by
              rw [𝒯.biUnion_edgeSide_eq_edges hz]; exact heG
            obtain ⟨s, hsN, hes⟩ := Finset.mem_biUnion.mp hmemU
            have hnot2 : ¬ 2 ≤ 𝒯.tree.degree s := fun hs2 => heNotI ⟨s, ⟨hsN, hs2⟩, hes⟩
            have hsl : 𝒯.tree.degree s ≤ 1 := by have := 𝒯.supercubic s; wr_omega
            rw [𝒯.edgeSide_leaf hsl (𝒯.mem_nbr.mp hsN).symm, Finset.mem_singleton] at hes
            refine ⟨s, hsN, ?_⟩
            simp [fE, hnot2, hes]
          · exact ⟨s, hsN, by simp [fE, hs2]⟩
        · rintro ⟨s, hsN, rfl⟩
          dsimp only [fE]
          split_ifs with hs2
          · exact Or.inr ⟨s, ⟨hsN, hs2⟩, rfl⟩
          · have hsl : 𝒯.tree.degree s ≤ 1 := by have := 𝒯.supercubic s; wr_omega
            refine Or.inl ⟨𝒯.leafVal s hsl, ⟨𝒯.leafVal_mem s hsl, ?_⟩, rfl⟩
            rintro ⟨w, ⟨hwN, hw2⟩, hew⟩
            have hsw : s ≠ w := fun h => by subst h; wr_omega
            have hes : 𝒯.leafVal s hsl ∈ 𝒯.edgeSide s z := by
              rw [𝒯.edgeSide_leaf hsl (𝒯.mem_nbr.mp hsN).symm]; exact Finset.mem_singleton_self _
            exact Finset.disjoint_left.mp (𝒯.edgeSide_disjoint_of_ne (𝒯.mem_nbr.mp hsN) (𝒯.mem_nbr.mp hwN) hsw) hes hew
      inc_eq := by
        intro s hsN
        simp only [SuperbranchDecomp.torso, Finset.image_id, fE]
        split_ifs with hs2
        · rfl
        · have hsl : 𝒯.tree.degree s ≤ 1 := by have := 𝒯.supercubic s; wr_omega
          change G.inc (𝒯.leafVal s hsl) = G.bd (𝒯.edgeSide s z)
          rw [𝒯.edgeSide_leaf hsl (𝒯.mem_nbr.mp hsN).symm, hnorm.bd_singleton (𝒯.leafVal_mem s hsl)] }
  exact ψ.isTangleUnbreakable_iff.mp hHI_tunb

end MinorDecomp
