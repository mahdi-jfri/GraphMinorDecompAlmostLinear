module

public import MinorDecomp.Lean.TubrAlgoSmallMath
public import MinorDecomp.Lean.SBDSplitFinish
import MinorDecomp.Wram.FastArithHook

/-!
# Pure hypergraph and SBD-step mathematics for Korhonen, Lemma 13.11 (`lem:tubrtoubralgremovebigchipsalg`)

This file proves the SBD-level step invariant for **Korhonen, Claim 13.12 (`lem:algotunbtotunb:claim0`)**
and the queue invariant for `tubrBig` (Lemma 13.11):

* `BigStepInv`: bundles Claim 13.12's 7 invariants plus the vertex-count tracker `curV = |V(torso(0))|`
  and queue coverage invariant (`∀ D, IsBigChip D → ∃ idx ∈ [head, tail), Q[idx] ∈ D`).
* `bigStepInv_init`: establishes `BigStepInv` on the initial compact trivial star `St0`.
* `bigStepInv_pop_inactive` and `bigStepInv_pop_noBigChip`: advance `head` cleanly.
* `bigStepInv_split`: lifts `IsChiplet.step` across `sbdSplit` (`IsSplitState`) and pushes the new
  contracted edge `eNew` onto the queue.
* `bigStepInv_done`: derives the full Lemma 13.11 conclusion when `curV ≤ 6 * chipH k` or `head = tail`.
-/

@[expose] public section

namespace MinorDecomp

open Finset HGraph

/-- Combined Claim 13.12 and queue invariant for **Korhonen, Lemma 13.11**. -/
structure BigStepInv (Gc : HGraph ℕ ℕ) (k r₀ : ℕ) (S : SBDState)
    (Q : List ℕ) (head tail curV : ℕ) : Prop where
  validAdh : S.ValidAdh Gc
  t0_act : 0 < S.capN ∧ S.nActive.getD 0 0 = 1 ∧ S.nIsLeaf.getD 0 0 = 0
  t0_deg : 2 ≤ S.activeTree.degree ⟨0, t0_act.1, t0_act.2.1⟩
  seps : ∀ x y : S.ActiveNode, S.activeTree.Adj x y →
    2 ≤ S.activeTree.degree x → 2 ≤ S.activeTree.degree y →
    (validAdh.valid.toSBD.adh x y).card < k ∧
      Gc.IsDoublyTriWellLinked (validAdh.valid.toSBD.edgeSide x y)
  other_le : ∀ z : S.ActiveNode, 2 ≤ S.activeTree.degree z → z.1 ≠ 0 →
    (validAdh.valid.toSBD.torso z).verts.card ≤ chipH k
  rank_le : (S.torsoHGraph 0).rank ≤ r₀
  curV_eq : curV = (S.torsoHGraph 0).verts.card
  root_tubr : (S.torsoHGraph 0).IsTangleUnbreakable k
  root_noChipLt : ∀ p : ℕ, 1 ≤ p → p < k →
    ∀ D : Finset ℕ, ¬ (S.torsoHGraph 0).IsChip (chipS p) (chipH p) p D
  root_noSmall : ∀ D : Finset ℕ, ¬ (S.torsoHGraph 0).IsSmallChip (chipS k) (chipH k) k D
  root_noMultNe : ∀ A : Finset ℕ, (S.torsoHGraph 0).IsMultViolator 3 A →
    ∀ e ∈ A, ((S.torsoHGraph 0).inc e).card = k - 1
  q_bounds : head ≤ tail ∧ tail ≤ Q.length
  /-- Every `(chipH k, k)`-bigchip of `S.torsoHGraph 0` contains some edge still in `Q[head .. tail - 1]`. -/
  q_cover : ∀ D : Finset ℕ, (S.torsoHGraph 0).IsBigChip (chipH k) k D →
    ∃ idx, head ≤ idx ∧ idx < tail ∧ Q.getD idx 0 ∈ D

/-- Initial `BigStepInv` on a compact trivial star `St0` with `Q[0 .. d - 1] = [0, …, d - 1]`. -/
theorem bigStepInv_init {Gc : HGraph ℕ ℕ} {nV d k r₀ : ℕ} {edgeIds Q : List ℕ} {St0 : SBDState}
    (hTriv : TrivSBDInv Gc nV edgeIds St0) (hlen : edgeIds.length = d)
    (hrk : Gc.rank ≤ r₀) (htunb : Gc.IsTangleUnbreakable k)
    (hnoChipLt : ∀ p : ℕ, 1 ≤ p → p < k → ∀ D : Finset ℕ, ¬ Gc.IsChip (chipS p) (chipH p) p D)
    (hnoSmall : ∀ D : Finset ℕ, ¬ Gc.IsSmallChip (chipS k) (chipH k) k D)
    (hnoMultNe : ∀ A : Finset ℕ, Gc.IsMultViolator 3 A → ∀ e ∈ A, (Gc.inc e).card = k - 1)
    (hd_le : d ≤ Q.length) (hQ : ∀ j < d, Q.getD j 0 = j) :
    BigStepInv Gc k r₀ St0 Q 0 d Gc.verts.card := by
  obtain ⟨hVA0, hdeg2_iff, hno_int_sep, hIsoTriv⟩ := trivSBDInv_validAdh hTriv
  have ht0_act : 0 < St0.capN ∧ St0.nActive.getD 0 0 = 1 ∧ St0.nIsLeaf.getD 0 0 = 0 := by
    have h0lt : 0 < St0.capN := by have := hTriv.nodeNext_eq; have := hTriv.structV.nodeNext_le; wr_omega
    exact ⟨h0lt, by rw [hTriv.nActive_eq 0 h0lt]; simp, by rw [hTriv.nIsLeaf_eq 0 (Nat.zero_le _)]; simp⟩
  let t0 : St0.ActiveNode := ⟨0, ht0_act.1, ht0_act.2.1⟩
  have ht0_deg : 2 ≤ St0.activeTree.degree t0 := (hdeg2_iff t0).mpr rfl
  have htor0_edges : St0.torsoEdgeSet 0 = Finset.range d := by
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
      rw [(hTriv.half_root j (List.mem_range.mp hj)).2.2.2]
      have := List.mem_range.mp hj; wr_omega
    · intro he
      exact ⟨2 * (e + 1), hrootPerm.mem_iff.mpr (List.mem_map.mpr ⟨e, List.mem_range.mpr (by wr_omega), rfl⟩),
        (hTriv.half_root e (by wr_omega)).2.2.2⟩
  refine ⟨hVA0, ht0_act, ht0_deg,
    fun x y hxy hx hy => (hno_int_sep hVA0 x y hxy ⟨hx, hy⟩).elim,
    fun z hz hz0 => (hz0 ((hdeg2_iff z).mp hz)).elim,
    by rw [← hIsoTriv.rank_eq]; exact hrk,
    hIsoTriv.card_verts_eq,
    (hIsoTriv.isTangleUnbreakable_iff).mp htunb,
    fun p hp1 hpk => (hIsoTriv.no_chip_iff).mp (hnoChipLt p hp1 hpk),
    (hIsoTriv.no_smallChip_iff).mp hnoSmall,
    ?_, ⟨Nat.zero_le _, hd_le⟩, ?_⟩
  · intro A hA e he
    have hAim := (hIsoTriv.isMultViolator_iff hA.1).mpr hA
    rw [← hIsoTriv.card_inc_eq (hA.1 he)]
    exact hnoMultNe _ hAim _ (Finset.mem_image_of_mem _ he)
  · intro D hD
    have hDne : D.Nonempty := hD.2.2.2.2.1.1
    obtain ⟨e, heD⟩ := hDne
    have he_lt : e < d := by
      have := hD.1 heD
      rwa [show (St0.torsoHGraph 0).edges = Finset.range d from htor0_edges, Finset.mem_range] at this
    exact ⟨e, Nat.zero_le e, he_lt, by rw [hQ e he_lt]; exact heD⟩

/-- Popping an inactive (already deleted) edge `Q[head]` from the queue preserves `BigStepInv`. -/
lemma bigStepInv_pop_inactive {Gc : HGraph ℕ ℕ} {k r₀ : ℕ} {S : SBDState} {Q : List ℕ}
    {head tail curV : ℕ} (hinv : BigStepInv Gc k r₀ S Q head tail curV)
    (hlt : head < tail) (hinact : Q.getD head 0 ∉ S.torsoEdgeSet 0) :
    BigStepInv Gc k r₀ S Q (head + 1) tail curV := by
  refine ⟨hinv.validAdh, hinv.t0_act, hinv.t0_deg, hinv.seps, hinv.other_le,
    hinv.rank_le, hinv.curV_eq, hinv.root_tubr, hinv.root_noChipLt, hinv.root_noSmall,
    hinv.root_noMultNe, ⟨by wr_omega, hinv.q_bounds.2⟩, fun D hD => ?_⟩
  obtain ⟨idx, hlo, hhi, hmem⟩ := hinv.q_cover D hD
  refine ⟨idx, ?_, hhi, hmem⟩
  by_contra hlt'
  have heq : idx = head := by wr_omega
  subst heq
  exact hinact (hD.1 hmem)

/-- Popping an active edge `Q[head]` that belongs to no `(chipH k, k)`-bigchip preserves `BigStepInv`. -/
lemma bigStepInv_pop_noBigChip {Gc : HGraph ℕ ℕ} {k r₀ : ℕ} {S : SBDState} {Q : List ℕ}
    {head tail curV : ℕ} (hinv : BigStepInv Gc k r₀ S Q head tail curV)
    (hlt : head < tail)
    (hnone : ∀ D : Finset ℕ, (S.torsoHGraph 0).IsBigChip (chipH k) k D → Q.getD head 0 ∉ D) :
    BigStepInv Gc k r₀ S Q (head + 1) tail curV := by
  refine ⟨hinv.validAdh, hinv.t0_act, hinv.t0_deg, hinv.seps, hinv.other_le,
    hinv.rank_le, hinv.curV_eq, hinv.root_tubr, hinv.root_noChipLt, hinv.root_noSmall,
    hinv.root_noMultNe, ⟨by wr_omega, hinv.q_bounds.2⟩, fun D hD => ?_⟩
  obtain ⟨idx, hlo, hhi, hmem⟩ := hinv.q_cover D hD
  refine ⟨idx, ?_, hhi, hmem⟩
  by_contra hlt'
  have heq : idx = head := by wr_omega
  subst heq
  exact hnone D hD hmem

set_option maxHeartbeats 800000 in
/-- Splitting off a `k`-chiplet `C` via `sbdSplit` (`IsSplitState`) and pushing the newly created
contracted edge `eNew` (which is `S1.hTorsoE.getD (2 * S0.teNext) 0`) onto `Q[tail]` preserves
`BigStepInv` and drops `curV` by `|V(C)| - λ(C)`. -/
theorem bigStepInv_split {Gc : HGraph ℕ ℕ} {k r₀ : ℕ} {S0 S1 : SBDState}
    {C mapOut Q : List ℕ} {head tail curV eNew : ℕ}
    (hk : 1 ≤ k) (hinv : BigStepInv Gc k r₀ S0 Q head tail curV)
    (hVbig : 6 * chipH k < curV)
    (_hCnd : C.Nodup) (hCchip : (S0.torsoHGraph 0).IsChiplet k C.toFinset)
    (hSp : IsSplitState S0 S1 0 C mapOut) (hVA1 : S1.ValidAdh Gc)
    (heNew_eq : eNew = S1.hTorsoE.getD (2 * S0.teNext) 0)
    (htail_lt : tail < Q.length) :
    BigStepInv Gc k r₀ S1 (Q.set tail eNew) head (tail + 1)
      (curV - ((S0.torsoHGraph 0).edgeVerts C.toFinset).card + (S0.torsoHGraph 0).lam C.toFinset) := by
  classical
  let hVA0 := hinv.validAdh; let hV0 := hVA0.valid; let hV1 := hVA1.valid
  let t0 : S0.ActiveNode := ⟨0, hinv.t0_act.1, hinv.t0_act.2.1⟩
  let φ0 := SBDState.torsoHGraph_iso_toSBD_torso hVA0 hinv.t0_deg
  have hnorm0 : (S0.torsoHGraph 0).IsNormal := (φ0.isNormal_iff).mp (hV0.toSBD.torso_isNormal hinv.t0_deg)
  have hV0_big : 6 * chipH k < (S0.torsoHGraph 0).verts.card := hinv.curV_eq ▸ hVbig
  -- Apply `IsChiplet.step` to `(S0.torsoHGraph 0, C.toFinset)`!
  obtain ⟨hCsubF, hCdtwl, hC2, hCc2, hClam, hVCc, hrk', htubr', hnoLt', hnoSm', hnoM3'⟩ :=
    hCchip.step hnorm0 hk hinv.root_tubr hV0_big hinv.root_noChipLt hinv.root_noSmall hinv.root_noMultNe
  have hCsub : ∀ e ∈ C, e ∈ S0.torsoEdgeSet 0 := fun e he => hCsubF (List.mem_toFinset.mpr he)
  have hClam_lt : (S0.torsoHGraph 0).lam C.toFinset < k := by wr_omega
  -- Internal separations of `S1`!
  have hseps1 := isSplitState_preserves_dtwl_lt hVA0 hSp hinv.seps hClam_lt hCdtwl hVA1
  -- Extract `isSplitState_valid` and torso isomorphisms!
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
  let t0' : S1.ActiveNode := ⟨0, ht0_act1.1, ht0_act1.2.1⟩
  let φ1 := SBDState.torsoHGraph_iso_toSBD_torso hVA1 ht0_deg1
  obtain ⟨_, ⟨gC, hIsoC⟩, hOtherIso⟩ := SuperbranchDecomp.isSplitOf_torsos hSO
  obtain ⟨fE_r, hIsoR_raw, hfE_r_none, hfE_r_unsplit⟩ :=
    isSplitState_root_iso_explicit hVA0 hSp htCN1 htN1 hπ hSO
  let C_nbrs : Finset S0.ActiveNode := C.toFinset.image (arenaEdgeNbr hV0 t0 hinv.t0_deg)
  have htN1_eq' : tN1 = t0' := htN1_eq
  have hIsoR : HGraphIso ((hV0.toSBD.torso t0).contractSet C_nbrs) (hV1.toSBD.torso t0') id fE_r := by
    rw [← htN1_eq']; exact hIsoR_raw
  have hC_nbrs_sub : C_nbrs ⊆ (hV0.toSBD.torso t0).edges := by
    intro x hx; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    rw [φ0.edges_eq]; exact Finset.mem_image_of_mem _ (hCsubF he)
  -- Contract-set iso from `φ0`: `(S0.torsoHGraph 0).contractSet C.toFinset ≅ (torso t0).contractSet C_nbrs`.
  let fE_c : Option ℕ → Option S0.ActiveNode := Option.map (arenaEdgeNbr hV0 t0 hinv.t0_deg)
  have hIso_c : HGraphIso ((S0.torsoHGraph 0).contractSet C.toFinset)
      ((hV0.toSBD.torso t0).contractSet C_nbrs) (fun lv => S0.vGlob.getD lv 0) fE_c := by
    refine ⟨fun u hu v hv h => φ0.injV
        ((S0.torsoHGraph 0).edgeVerts_subset_verts ((S0.torsoHGraph 0).compl_subset C.toFinset)
          (((S0.torsoHGraph 0).verts_contractSet C.toFinset) ▸ hu))
        ((S0.torsoHGraph 0).edgeVerts_subset_verts ((S0.torsoHGraph 0).compl_subset C.toFinset)
          (((S0.torsoHGraph 0).verts_contractSet C.toFinset) ▸ hv)) h,
      ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      cases x with
      | none =>
        cases y with
        | none => rfl
        | some e₂ => cases hxy
      | some e₁ =>
        cases y with
        | none => cases hxy
        | some e₂ =>
          have h1 := (HGraph.mem_compl.mp (HGraph.some_mem_contractSet.mp hx)).1
          have h2 := (HGraph.mem_compl.mp (HGraph.some_mem_contractSet.mp hy)).1
          exact congrArg some (φ0.injE h1 h2 (Option.some.inj hxy))
    · ext y
      constructor
      · intro hy
        cases y with
        | none => exact Finset.mem_image.mpr ⟨none, HGraph.none_mem_contractSet _ _, rfl⟩
        | some x =>
          obtain ⟨hxE, hxC⟩ := HGraph.mem_compl.mp (HGraph.some_mem_contractSet.mp hy)
          rw [φ0.edges_eq] at hxE
          obtain ⟨e, heE, rfl⟩ := Finset.mem_image.mp hxE
          have heNotC : e ∉ C.toFinset := fun hc => hxC (Finset.mem_image_of_mem _ hc)
          exact Finset.mem_image.mpr ⟨some e, HGraph.some_mem_contractSet.mpr (HGraph.mem_compl.mpr ⟨heE, heNotC⟩), rfl⟩
      · intro hy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
        cases a with
        | none => exact HGraph.none_mem_contractSet _ _
        | some e =>
          obtain ⟨heE, heC⟩ := HGraph.mem_compl.mp (HGraph.some_mem_contractSet.mp ha)
          refine HGraph.some_mem_contractSet.mpr (HGraph.mem_compl.mpr
            ⟨by rw [φ0.edges_eq]; exact Finset.mem_image_of_mem _ heE, fun hm => ?_⟩)
          obtain ⟨e', he'C, heq⟩ := Finset.mem_image.mp hm
          exact heC ((φ0.injE (hCsubF he'C) heE heq) ▸ he'C)
    · intro a ha
      cases a with
      | none =>
        change (hV0.toSBD.torso t0).bd C_nbrs = ((S0.torsoHGraph 0).bd C.toFinset).image _
        exact φ0.bd_eq hCsubF
      | some e =>
        have heE := (HGraph.mem_compl.mp (HGraph.some_mem_contractSet.mp ha)).1
        change (hV0.toSBD.torso t0).inc (arenaEdgeNbr hV0 t0 hinv.t0_deg e) = ((S0.torsoHGraph 0).inc e).image _
        exact φ0.inc_eq e heE
  have hIso_comp := hIso_c.comp hIsoR
  -- `hIso_comp : (S0.torsoHGraph 0).contractSet C.toFinset ≅ hV1.toSBD.torso t0'` and
  -- `φ1 : S1.torsoHGraph 0 ≅ hV1.toSBD.torso t0'`.
  have hcardV1 : (S1.torsoHGraph 0).verts.card =
      curV - ((S0.torsoHGraph 0).edgeVerts C.toFinset).card + (S0.torsoHGraph 0).lam C.toFinset := by
    have hcard_c := card_verts_contractSet hCsubF
    have h1 : (S1.torsoHGraph 0).verts.card = ((S0.torsoHGraph 0).contractSet C.toFinset).verts.card := by
      rw [← φ1.card_verts_eq, hIso_comp.card_verts_eq]
    have hle1 : (S0.torsoHGraph 0).lam C.toFinset ≤ ((S0.torsoHGraph 0).edgeVerts C.toFinset).card :=
      Finset.card_le_card ((S0.torsoHGraph 0).bd_subset_edgeVerts hCsubF)
    have hle2 : ((S0.torsoHGraph 0).edgeVerts C.toFinset).card ≤ (S0.torsoHGraph 0).verts.card :=
      Finset.card_le_card ((S0.torsoHGraph 0).edgeVerts_subset_verts hCsubF)
    have hcur := hinv.curV_eq
    unfold HGraph.lam at *
    wr_omega
  refine ⟨hVA1, ht0_act1, ht0_deg1, hseps1, ?_,
    by rw [← φ1.rank_eq, hIso_comp.rank_eq]; exact le_trans hrk' hinv.rank_le,
    hcardV1.symm,
    (φ1.isTangleUnbreakable_iff).mp ((hIso_comp.isTangleUnbreakable_iff).mpr htubr'),
    fun p hp1 hpk => (φ1.no_chip_iff).mp ((hIso_comp.no_chip_iff).mpr (hnoLt' p hp1 hpk)),
    (φ1.no_smallChip_iff).mp ((hIso_comp.no_smallChip_iff).mpr hnoSm'),
    ?_, ⟨by have := hinv.q_bounds.1; wr_omega, by rw [List.length_set]; wr_omega⟩, ?_⟩
  · -- Non-root torsos have `≤ chipH k` vertices.
    intro z hz hz0
    by_cases hzc : z = tCN1
    · subst hzc
      rw [hIsoC.card_verts_eq]
      have hVeq : ((hV0.toSBD.torso t0).contractSet ((hV0.toSBD.torso t0).compl C_nbrs)).verts.card =
          ((S0.torsoHGraph 0).contractSet ((S0.torsoHGraph 0).compl C.toFinset)).verts.card := by
        have hvc : ∀ {V E : Type} [DecidableEq V] [DecidableEq E] (H : HGraph V E) {A : Finset E},
            A ⊆ H.edges → (H.contractSet (H.compl A)).verts = H.edgeVerts A := fun H A hA => by
          ext v; simp only [HGraph.mem_verts]
          constructor
          · rintro ⟨y, hy, hv⟩
            cases y with
            | none =>
              change v ∈ H.bd (H.compl A) at hv
              rw [HGraph.bd_compl] at hv
              exact H.bd_subset_edgeVerts hA hv
            | some e =>
              change v ∈ H.inc e at hv
              have heA : e ∈ A := by
                have h1 := HGraph.mem_compl.mp (HGraph.some_mem_contractSet.mp hy)
                by_contra hnot; exact h1.2 (HGraph.mem_compl.mpr ⟨h1.1, hnot⟩)
              exact HGraph.mem_edgeVerts.mpr ⟨e, heA, hv⟩
          · intro hv
            obtain ⟨e, heA, hve⟩ := HGraph.mem_edgeVerts.mp hv
            exact ⟨some e, HGraph.some_mem_contractSet.mpr (HGraph.mem_compl.mpr
              ⟨hA heA, fun h => (HGraph.mem_compl.mp h).2 heA⟩), hve⟩
        have hvc1 := hvc (hV0.toSBD.torso t0) hC_nbrs_sub
        have hvc2 := hvc (S0.torsoHGraph 0) hCsubF
        rw [hvc1, hvc2]; exact φ0.card_edgeVerts_eq hCsubF
      rw [hVeq]; exact hVCc
    · have hzR : z ≠ tN1 := fun h => hz0 (by rw [h, htN1])
      obtain ⟨hdeg_pi, fE, hIsoZ⟩ := hOtherIso z hz hzc hzR
      have hpi0 : (π z).1 ≠ 0 := by
        rw [hπ z]
        have hz_ne_nN : z.1 ≠ S0.nodeNext := fun h => hzc (Subtype.ext (h.trans htCN1.symm))
        rw [ite_eq_right hz_ne_nN]; exact hz0
      rw [hIsoZ.card_verts_eq]
      exact hinv.other_le (π z) hdeg_pi hpi0
  · -- No mult-3-violator of rank `≠ k - 1` in `S1.torsoHGraph 0`.
    intro A hA e he
    have hA_to := (φ1.isMultViolator_iff hA.1).mpr hA
    obtain ⟨B, hBsub, hBim⟩ := hIso_comp.pull_subset (Finset.image_subset_iff.mpr fun x hx => by
      rw [φ1.edges_eq]; exact Finset.mem_image_of_mem _ (hA.1 hx))
    have hBviol := (hIso_comp.isMultViolator_iff hBsub).mp (hBim ▸ hA_to)
    have he_im : arenaEdgeNbr hV1 t0' ht0_deg1 e ∈ B.image _ := hBim ▸ Finset.mem_image_of_mem _ he
    obtain ⟨eB, heBB, heB_eq⟩ := Finset.mem_image.mp he_im
    rw [← φ1.card_inc_eq (hA.1 he), ← heB_eq, hIso_comp.card_inc_eq (hBsub heBB)]
    exact hnoM3' B hBviol eB heBB
  · -- Queue coverage invariant for any `(chipH k, k)`-bigchip `D` of `S1.torsoHGraph 0`!
    intro D hD
    by_cases heNew_in : eNew ∈ D
    · exact ⟨tail, hinv.q_bounds.1, Nat.lt_succ_self tail, by rw [hg_getD_set_self htail_lt]; exact heNew_in⟩
    · -- `eNew ∉ D`, so `D` maps to a bigchip `B` of `(S0.torsoHGraph 0).contractSet C.toFinset` with `none ∉ B`!
      have hD_to := (φ1.isBigChip_iff hD.1).mpr hD
      obtain ⟨B, hBsub, hBim⟩ := hIso_comp.pull_subset (Finset.image_subset_iff.mpr fun x hx => by
        rw [φ1.edges_eq]; exact Finset.mem_image_of_mem _ (hD.1 hx))
      have hBbig : ((S0.torsoHGraph 0).contractSet C.toFinset).IsBigChip (chipH k) k B :=
        (hIso_comp.isBigChip_iff hBsub).mp (hBim ▸ hD_to)
      have hnone_not : none ∉ B := by
        intro hnone
        have hmem_im : (fE_r ∘ fE_c) none ∈ D.image (arenaEdgeNbr hV1 t0' ht0_deg1) :=
          hBim ▸ Finset.mem_image_of_mem _ hnone
        obtain ⟨e, heD, heq⟩ := Finset.mem_image.mp hmem_im
        have hh_in : 2 * S0.teNext ∈ S1.nodeHalfEdges 0 := (hSp.dll_t.2 (2 * S0.teNext)).mpr (Or.inl rfl)
        have heNew_mem : eNew ∈ S1.torsoEdgeSet 0 := by
          rw [heNew_eq]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hh_in)
        have heNew_nbr : arenaEdgeNbr hV1 t0' ht0_deg1 eNew = tCN1 := by
          apply Subtype.ext
          have he2h : S1.eToH.getD eNew 0 = 2 * S0.teNext := by
            have := (hSp.arena_t (2 * S0.teNext) hh_in).2.1
            rwa [← heNew_eq] at this
          unfold arenaEdgeNbr
          rw [dite_eq_left heNew_mem]
          simp only [he2h, hSp.hNew.2.2.1, hSp.hNew.2.1, htCN1]
        have hfE_none : (fE_r ∘ fE_c) none = tCN1 := by
          simp only [Function.comp_apply, fE_c, Option.map_none]; exact hfE_r_none
        have he_eq_eNew : e = eNew := φ1.injE (hD.1 heD) heNew_mem (heq.trans (hfE_none.trans heNew_nbr.symm))
        exact heNew_in (he_eq_eNew ▸ heD)
      -- Lift `B` back to a bigchip `expandSet C.toFinset B` of `S0.torsoHGraph 0` disjoint from `C`!
      obtain ⟨hExpBig, _⟩ := isBigChip_expand_of_not_none hCsubF hnone_not hBbig
      obtain ⟨idx, hlo, hhi, hmemQ⟩ := hinv.q_cover (expandSet C.toFinset B) hExpBig
      have hQ_sB : some (Q.getD idx 0) ∈ B := by
        rcases mem_expandSet.mp hmemQ with ⟨hn, _⟩ | hs
        · exact (hnone_not hn).elim
        · exact hs
      have hQ_in0 : Q.getD idx 0 ∈ S0.torsoEdgeSet 0 :=
        (HGraph.mem_compl.mp (HGraph.some_mem_contractSet.mp (hBsub hQ_sB))).1
      have hQ_notC : Q.getD idx 0 ∉ C := fun hc =>
        (HGraph.mem_compl.mp (HGraph.some_mem_contractSet.mp (hBsub hQ_sB))).2 (List.mem_toFinset.mpr hc)
      have hQ_inD : Q.getD idx 0 ∈ D := by
        have hmem_im : (fE_r ∘ fE_c) (some (Q.getD idx 0)) ∈ D.image (arenaEdgeNbr hV1 t0' ht0_deg1) :=
          hBim ▸ Finset.mem_image_of_mem _ hQ_sB
        have hfE_q : (fE_r ∘ fE_c) (some (Q.getD idx 0)) = arenaEdgeNbr hV1 t0' ht0_deg1 (Q.getD idx 0) := by
          simp only [Function.comp_apply, fE_c, Option.map_some]
          have h1 := hfE_r_unsplit (Q.getD idx 0) hQ_in0 hQ_notC
          simpa only [htN1_eq] using h1
        rw [hfE_q] at hmem_im
        obtain ⟨e', he'D, heq'⟩ := Finset.mem_image.mp hmem_im
        have hQ_in1 : Q.getD idx 0 ∈ S1.torsoEdgeSet 0 :=
          (isSplitState_unsplit_edge hVA0 hSp htCN1 htN1 hπ hSO hQ_in0 hQ_notC).1
        have := φ1.injE (hD.1 he'D) hQ_in1 heq'
        exact this ▸ he'D
      refine ⟨idx, hlo, by wr_omega, ?_⟩
      rw [hg_getD_set_ne (by wr_omega)]; exact hQ_inD

/-- Final **Korhonen, Lemma 13.11 (`lem:tubrtoubralgremovebigchipsalg`)** conclusion when
`BigStepInv` terminates with `curV ≤ 6 * chipH k` or `head = tail`. -/
theorem bigStepInv_done {Gc : HGraph ℕ ℕ} {k r₀ : ℕ} {S : SBDState} {Q : List ℕ}
    {head tail curV : ℕ} (hinv : BigStepInv Gc k r₀ S Q head tail curV)
    (hdone : curV ≤ 6 * chipH k ∨ head = tail) :
    ∃ hVA' : S.ValidAdh Gc,
      (∀ x y : S.ActiveNode, S.activeTree.Adj x y →
        2 ≤ S.activeTree.degree x → 2 ≤ S.activeTree.degree y →
        (hVA'.valid.toSBD.adh x y).card < k ∧
          Gc.IsDoublyTriWellLinked (hVA'.valid.toSBD.edgeSide x y)) ∧
      (∀ z : S.ActiveNode, 2 ≤ S.activeTree.degree z →
        (hVA'.valid.toSBD.torso z).verts.card ≤ 6 * chipH k ∨
        ((hVA'.valid.toSBD.torso z).IsTangleUnbreakable k ∧
         ∀ p : ℕ, 1 ≤ p → p ≤ k →
           ∀ D : Finset S.ActiveNode,
             ¬ (hVA'.valid.toSBD.torso z).IsChip (chipS p) (chipH p) p D)) := by
  refine ⟨hinv.validAdh, hinv.seps, fun z hz => ?_⟩
  by_cases hz0 : z.1 = 0
  · have hz_eq : z = ⟨0, hinv.t0_act.1, hinv.t0_act.2.1⟩ := Subtype.ext hz0
    rw [hz_eq]
    let φ := SBDState.torsoHGraph_iso_toSBD_torso hinv.validAdh hinv.t0_deg
    rcases hdone with hle | heq
    · left; rw [φ.card_verts_eq, ← hinv.curV_eq]; exact hle
    · right
      refine ⟨(φ.isTangleUnbreakable_iff).mpr hinv.root_tubr, fun p hp1 hpk D hD => ?_⟩
      rcases lt_or_eq_of_le hpk with hlt | hpk_eq
      · exact (φ.no_chip_iff).mpr (hinv.root_noChipLt p hp1 hlt) D hD
      · subst hpk_eq
        rcases hD with hsm | hbg
        · exact (φ.no_smallChip_iff).mpr hinv.root_noSmall D hsm
        · have hnoBig : ∀ B : Finset ℕ, ¬ (S.torsoHGraph 0).IsBigChip (chipH p) p B := fun B hB => by
            obtain ⟨idx, hlo, hhi, _⟩ := hinv.q_cover B hB
            wr_omega
          exact (φ.no_bigChip_iff).mpr hnoBig D hbg
  · left; have := hinv.other_le z hz hz0; wr_omega

end MinorDecomp
