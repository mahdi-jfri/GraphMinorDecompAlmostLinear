/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Flpsz.RegretReroute
import MinorDecomp.Wram.FastArithHook

/-!
# Section 11.3 of `[FLPSZ]`: Regret-Free Frames (Claim 11.3, Lemmas 11.4 and 11.5)

This file completes Section 11.3 of `[FLPSZ]` (Fomin, Lokshtanov, Panolan, Saurabh, and Zehavi,
*Hitting Topological Minors is FPT*, `arXiv:1904.02944v2`):
- **Claim 11.3** (`FlpszInstance.claim_11_3_nested_count`, `claim:nocycles`, p. 60): in a
  `costLt`-minimal good witness `M`, any regret cycle `D` hitting oriented column
  `P_{regretStepCol q ℓ d₂ side y i}` (`1 ≤ i < 2 * d₂`) contains at least `i` distinct regret
  cycles from `regretSegs W ℓ d₁ d₂ side y (I.repWitness M)` inside its closed inner flags.
- **Lemma 11.4** (`FlpszInstance.lemma_11_4`, `lem:regretFreeFrame`, p. 60): given an
  `(ℓ, d)`-terminal-free folio solution `S`, constructs an `(ℓ, d₁)`-terminal-free,
  `(ℓ, d₁, α)`-vacant, `(ℓ, d₁, d₂, β)`-few-crossings, `(ℓ, d₁, d₂, d₃)`-regret-free folio
  solution `S'` preserving branch vertices (`phi`) and all vertices/edges outside
  `I.extRegion (W.frameBandVerts ℓ d)`. (It includes the hypotheses `ℓ + d < q`, `d₁ + α < d`,
  `d < ℓ` that its use of Lemma 11.3 needs.)
-/

namespace MinorDecomp

namespace FlpszInstance

/-! ## Part 1: Claim 11.3 (`claim_11_3_nested_count`) -/

/-- Bounds helper: every intermediate step column `regretStepCol q ℓ d₂ side y i` lies in `Fin (2 * q)`. -/
public theorem regretStepCol_lt {q ℓ d₁ d₂ i : ℕ} (hℓd₁ : ℓ + d₁ < q) (hd₂d₁ : d₂ < d₁)
    (hd₁ℓ : d₁ < ℓ) (side : Workspace.SegmentSide) (y : Workspace.Quadrant) (hi : i < 2 * d₂) :
    regretStepCol q ℓ d₂ side y i < 2 * q := by
  cases side <;> cases y <;> dsimp only [regretStepCol, regretStepFrame, regretFrameCol] <;> omega

open Classical in
/-- **Claim 11.3** (`[FLPSZ, Claim 11.3]`, `claim:nocycles`, p. 60):
In a `costLt`-minimal good witness `M`, for any `1 ≤ i < 2 * d₂`, if the regret cycle `DOf seg`
of `seg ∈ I.regretSegs W ℓ d₁ d₂ side y (I.repWitness M)` hits the `i`-th intermediate oriented
column `Pcol ⟨regretStepCol q ℓ d₂ side y i, _⟩`, then at least `i` distinct regrets
`seg' ∈ I.regretSegs W ℓ d₁ d₂ side y (I.repWitness M)` have `InsideFlag (DOf seg').C ⊆ InsideFlag (DOf seg).C`. -/
public theorem claim_11_3_nested_count (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ d₂ α β : ℕ}
    (hℓd₁ : ℓ + d₁ < q) (hd₂d₁ : d₂ < d₁) (hd₁α : d₁ + α < ℓ)
    (side : Workspace.SegmentSide) (y : Workspace.Quadrant)
    {H : RootedGraph} (M : RootedTopoMinor H I.G)
    (htf : I.IsWitnessTermFree W ℓ d₁ M) (hvac : I.IsWitnessVacant W ℓ d₁ α M)
    (hfc : ∀ s qy, (I.crossingSegs W ℓ d₁ d₂ s qy (I.repWitness M)).card ≤ β)
    (hmin : ∀ M₂ : RootedTopoMinor H I.G,
      M₂.phi = M.phi →
      I.IsWitnessTermFree W ℓ d₁ M₂ →
      I.IsWitnessVacant W ℓ d₁ α M₂ →
      (∀ s qy, (I.crossingSegs W ℓ d₁ d₂ s qy (I.repWitness M₂)).card ≤ β) →
      (∀ x ∈ M₂.realization.verts,
        x ∉ I.extRegion (W.frameBandVerts ℓ d₁) → x ∈ M.realization.verts) →
      (∀ u w, M₂.realization.adj.Adj u w →
        ¬ (u ∈ I.extRegion (W.frameBandVerts ℓ d₁) ∧ w ∈ I.extRegion (W.frameBandVerts ℓ d₁)) →
        M.realization.adj.Adj u w) →
      ¬ costLt (I.regretCostOfWitness W ℓ d₁ d₂ (I.repWitness M₂))
               (I.regretCostOfWitness W ℓ d₁ d₂ (I.repWitness M)))
    {T : FinSimpleGraph}
    (hTv : T.verts = colVerts W ⟨regretBndCol q ℓ d₁ side y, regretBndCol_lt hℓd₁ (by omega) side y⟩)
    (hTadj : T.adj ≤ I.D.plane.adj)
    (hacyc : ∀ u v, ∀ p q : T.adj.Walk u v, p.IsPath → q.IsPath → p = q)
    (DOf : ∀ seg, seg ∈ I.regretSegs W ℓ d₁ d₂ side y (I.repWitness M) →
      I.RegretCycleData W ℓ d₁ d₂ side y (I.repWitness M) T seg)
    {uCol vCol : Fin (2 * q) → ℕ}
    (Pcol : ∀ j : Fin (2 * q), I.D.plane.adj.Walk (uCol j) (vCol j))
    (hPcol : ∀ j : Fin (2 * q), W.IsOrientedColumn (by omega) j (Pcol j)) :
    ∀ (i : ℕ) (_hi1 : 1 ≤ i) (_hi2 : i < 2 * d₂),
      ∀ seg (hseg : seg ∈ I.regretSegs W ℓ d₁ d₂ side y (I.repWitness M)),
        (∃ v ∈ (DOf seg hseg).Q.support,
          v ∈ (Pcol ⟨regretStepCol q ℓ d₂ side y i, regretStepCol_lt hℓd₁ hd₂d₁ (by omega) side y (by omega)⟩).support) →
        i ≤ ((I.regretSegs W ℓ d₁ d₂ side y (I.repWitness M)).filter fun seg' =>
          ∃ hseg' : seg' ∈ I.regretSegs W ℓ d₁ d₂ side y (I.repWitness M),
            ∀ f, I.D.plane.InsideFlag (DOf seg' hseg').C f →
                 I.D.plane.InsideFlag (DOf seg hseg).C f).card := by
  classical
  let M' := I.repWitness M
  intro i
  induction i with
  | zero => intro hi1; omega
  | succ i ih =>
    intro hi1 hi2 seg hseg hhit
    by_cases hi0 : i = 0
    · -- Base case `i + 1 = 1`: `seg` itself belongs to the filtered set!
      subst hi0
      have hmem : seg ∈ (I.regretSegs W ℓ d₁ d₂ side y M').filter fun seg' =>
          ∃ hseg' : seg' ∈ I.regretSegs W ℓ d₁ d₂ side y M',
            ∀ f, I.D.plane.InsideFlag (DOf seg' hseg').C f →
                 I.D.plane.InsideFlag (DOf seg hseg).C f :=
        Finset.mem_filter.mpr ⟨hseg, hseg, fun _ hf => hf⟩
      exact Finset.card_pos.mpr ⟨seg, hmem⟩
    · -- Induction step: `1 ≤ i` and `i + 1 < 2 * d₂`.
      have hi_ge1 : 1 ≤ i := by omega
      set D := DOf seg hseg
      set t_step := regretStepFrame ℓ d₂ side (i + 1)
      set t_cut := regretStepFrame ℓ d₂ side i
      set c_step : Fin (2 * q) := ⟨regretStepCol q ℓ d₂ side y (i + 1),
        regretStepCol_lt hℓd₁ hd₂d₁ (by omega) side y (by omega)⟩
      set c_cut : Fin (2 * q) := ⟨regretStepCol q ℓ d₂ side y i,
        regretStepCol_lt hℓd₁ hd₂d₁ (by omega) side y (by omega)⟩
      have ht_step_band : ℓ - d₂ ≤ t_step ∧ t_step ≤ ℓ + d₂ := by
        cases side <;> simp only [t_step, regretStepFrame] <;> omega
      have ht_cut_band : ℓ - d₂ ≤ t_cut ∧ t_cut ≤ ℓ + d₂ := by
        cases side <;> simp only [t_cut, regretStepFrame] <;> omega
      -- Step 1: The witness vertex `v₀ ∈ D.Q ∩ Pcol c_step` lies on `Frame[t_step]`.
      obtain ⟨v₀, hv₀_Q, hv₀_P⟩ := hhit
      have hv₀_fr : v₀ ∈ W.frameVerts t_step := by
        obtain ⟨r0, c0, hqy0, hv0c⟩ := D.hQ_quad v₀ hv₀_Q
        obtain ⟨rP, hv0P⟩ := (hPcol c_step).1.2.1 v₀ hv₀_P
        have heq : (r0, c0) = (rP, c_step) := by
          by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hv0c hv0P
        have hc0_eq : c0 = c_step := (Prod.mk.inj heq).2
        subst hc0_eq
        have hv₀_M' : v₀ ∈ M'.realization.verts := by
          have hseg' := (I.mem_regretSegs_iff W ℓ d₁ d₂ side y M' seg.1 seg.2.1 seg.2.2).mp hseg
          rcases hseg' with ⟨⟨⟨hp, hab, hb, _⟩, _, _⟩, _⟩
          have hv₀_sv := (D.hQ_supp v₀).mp hv₀_Q
          obtain ⟨k, hk, _, _, rfl⟩ := (I.mem_segVerts_iff M' hp (Nat.le_of_lt hab) hb v₀).mp hv₀_sv
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨seg.1, ?_, ?_⟩)
          · simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
            exact ⟨⟨(H.graph.adj_verts seg.1.1 seg.1.2 hp.2).1, (H.graph.adj_verts seg.1.1 seg.1.2 hp.2).2⟩, hp⟩
          · rw [dite_eq_left_of_eq_true (eq_true hp), List.mem_toFinset]; exact List.getElem_mem _
        have hv₀_band : ∃ t, ℓ - d₁ ≤ t ∧ t ≤ ℓ + d₁ ∧ Workspace.inFrame q t r0 c_step := by
          have hmem : v₀ ∈ W.frameBandVerts ℓ d₁ := by
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv₀_Q
            have hlenQ := SimpleGraph.Walk.length_support D.Q
            by_cases hk0 : k = 0
            · subst hk0
              have hreg' := (I.mem_regretSegs_iff W ℓ d₁ d₂ side y M' seg.1 seg.2.1 seg.2.2).mp hseg
              rcases hreg' with ⟨⟨⟨hp, hab, hb, _, ha_end, _⟩, _, _⟩, _⟩
              have h0 := D.hQ_get hp (by omega) hb 0 (Nat.zero_le _)
              have h0' : (M'.varphi seg.1.1 seg.1.2 hp.1 hp.2).support[seg.2.1 + 0]'(by rw [SimpleGraph.Walk.length_support]; omega) =
                  (M'.varphi seg.1.1 seg.1.2 hp.1 hp.2).support[seg.2.1]'(by rw [SimpleGraph.Walk.length_support]; omega) := by congr 1
              rw [h0, h0']
              rcases Finset.mem_union.mp ha_end with h1 | h2
              · exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨ℓ - d₁, le_rfl, by omega, h1⟩
              · exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨ℓ + d₁, by omega, le_rfl, h2⟩
            · by_cases hkL : k = D.Q.length
              · subst hkL
                have hreg' := (I.mem_regretSegs_iff W ℓ d₁ d₂ side y M' seg.1 seg.2.1 seg.2.2).mp hseg
                rcases hreg' with ⟨⟨⟨hp, hab, hb, _, _, hb_end, _⟩, _, _⟩, _⟩
                have hQlen := D.hQ_len_eq
                have hL := D.hQ_get hp (Nat.le_of_lt hab) hb D.Q.length le_rfl
                have hL' : (M'.varphi seg.1.1 seg.1.2 hp.1 hp.2).support[seg.2.1 + D.Q.length]'(by rw [SimpleGraph.Walk.length_support]; omega) =
                    (M'.varphi seg.1.1 seg.1.2 hp.1 hp.2).support[seg.2.2]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
                  congr 1; omega
                rw [hL, hL']
                rcases Finset.mem_union.mp hb_end with h1 | h2
                · exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨ℓ - d₁, le_rfl, by omega, h1⟩
                · exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨ℓ + d₁, by omega, le_rfl, h2⟩
              · rcases (W.mem_strictBandVerts_iff ℓ d₁ _).mp (D.hQ_int_band k (by omega) (by omega) (by omega)) with ⟨t', h1, h2, hvt⟩
                exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨t', by omega, by omega, hvt⟩
          rcases (W.mem_frameBandVerts_iff ℓ d₁ v₀).mp hmem with ⟨t', h1, h2, hvt⟩
          rcases (W.mem_frameVerts_iff t' v₀).mp hvt with ⟨r', c', hfr', hvc'⟩
          have heq' : (r', c') = (r0, c_step) := by
            by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hvc' hv0c
          rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩; exact ⟨t', h1, h2, hfr'⟩
        have hvr0 : Workspace.vacantRow q ℓ d₁ α r0 := hvac v₀ hv₀_M' r0 c_step hv₀_band hv0c
        exact (mem_frameVerts_iff_col_of_vacant W hℓd₁ hd₁α (by omega) (by omega) y hqy0 hvr0 hv0c).mpr rfl
      -- Step 2: Let `h_star` be the deepest frame of `seg` (`regretCostOfSeg`). Then `h_star` is strictly deeper than `t_cut`!
      let vs := I.segVerts M' seg
      let hitFrames := (Finset.Icc (ℓ - d₂) (ℓ + d₂)).filter fun h' => ∃ v ∈ vs, v ∈ W.frameVerts h'
      have hhit_ne : hitFrames.Nonempty :=
        ⟨t_step, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ht_step_band, v₀, (D.hQ_supp v₀).mp hv₀_Q, hv₀_fr⟩⟩
      set h_star := (I.regretCostOfSeg W ℓ d₂ side M' seg).1
      have hh_star_mem : h_star ∈ hitFrames := by
        dsimp only [h_star, regretCostOfSeg]
        rw [dite_eq_left_of_eq_true (eq_true hhit_ne)]
        cases side
        · exact Finset.min'_mem hitFrames hhit_ne
        · exact Finset.max'_mem hitFrames hhit_ne
      rcases Finset.mem_filter.mp hh_star_mem with ⟨hh_star_Icc, v_hit, hvhit_vs, hvhit_fr⟩
      have hh_range : ℓ - d₂ ≤ h_star ∧ h_star ≤ ℓ + d₂ := Finset.mem_Icc.mp hh_star_Icc
      have ht_shallower : match side with | .exterior => h_star < t_cut | .interior => t_cut < h_star := by
        have ht_in : t_step ∈ hitFrames :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ht_step_band, v₀, (D.hQ_supp v₀).mp hv₀_Q, hv₀_fr⟩
        cases side
        · change (I.regretCostOfSeg W ℓ d₂ .exterior M' seg).1 < ℓ + d₂ - i
          unfold regretCostOfSeg
          rw [dite_eq_left_of_eq_true (eq_true hhit_ne)]
          dsimp only
          have hle : hitFrames.min' hhit_ne ≤ t_step := Finset.min'_le hitFrames t_step ht_in
          dsimp only [hitFrames, vs, t_step, regretStepFrame] at hle
          omega
        · change ℓ - d₂ + i < (I.regretCostOfSeg W ℓ d₂ .interior M' seg).1
          unfold regretCostOfSeg
          rw [dite_eq_left_of_eq_true (eq_true hhit_ne)]
          dsimp only
          have hle : t_step ≤ hitFrames.max' hhit_ne := Finset.le_max' hitFrames t_step ht_in
          dsimp only [hitFrames, vs, t_step, regretStepFrame] at hle
          omega
      -- Find `k_hit` on `D.Q` with `D.Q[k_hit] = v_hit` and verify `0 < k_hit < D.Q.length` and column order!
      obtain ⟨k_hit, hkh_sup, hkh_eq⟩ := List.mem_iff_getElem.mp ((D.hQ_supp v_hit).mpr hvhit_vs)
      have hlenQ := SimpleGraph.Walk.length_support D.Q
      have hkh_0 : 0 < k_hit := by
        by_contra h; have : k_hit = 0 := by omega
        subst this
        have hreg' := (I.mem_regretSegs_iff W ℓ d₁ d₂ side y M' seg.1 seg.2.1 seg.2.2).mp hseg
        rcases hreg' with ⟨⟨⟨hp, hab, hb, _⟩, _, _⟩, ⟨_, _, _, ha_bd, _⟩⟩
        have h0 := D.hQ_get hp (by omega) hb 0 (Nat.zero_le _)
        have h0' : (M'.varphi seg.1.1 seg.1.2 hp.1 hp.2).support[seg.2.1 + 0]'(by rw [SimpleGraph.Walk.length_support]; omega) =
            (M'.varphi seg.1.1 seg.1.2 hp.1 hp.2).support[seg.2.1]'(by rw [SimpleGraph.Walk.length_support]; omega) := by congr 1
        rw [h0, h0'] at hkh_eq
        cases side <;> dsimp only at ha_bd
        · exact Finset.disjoint_left.mp (W.frameVerts_disjoint (by omega : ℓ + d₁ ≠ h_star)) ha_bd (hkh_eq ▸ hvhit_fr)
        · exact Finset.disjoint_left.mp (W.frameVerts_disjoint (by omega : ℓ - d₁ ≠ h_star)) ha_bd (hkh_eq ▸ hvhit_fr)
      have hkh_L : k_hit < D.Q.length := by
        by_contra h; have : k_hit = D.Q.length := by omega
        subst this
        have hreg' := (I.mem_regretSegs_iff W ℓ d₁ d₂ side y M' seg.1 seg.2.1 seg.2.2).mp hseg
        rcases hreg' with ⟨⟨⟨hp, hab, hb, _⟩, _, _⟩, ⟨_, _, _, _, hb_bd⟩⟩
        have hQlen := D.hQ_len_eq
        have hL := D.hQ_get hp (Nat.le_of_lt hab) hb D.Q.length le_rfl
        have hL' : (M'.varphi seg.1.1 seg.1.2 hp.1 hp.2).support[seg.2.1 + D.Q.length]'(by rw [SimpleGraph.Walk.length_support]; omega) =
            (M'.varphi seg.1.1 seg.1.2 hp.1 hp.2).support[seg.2.2]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
          congr 1; omega
        rw [hL, hL'] at hkh_eq
        cases side <;> dsimp only at hb_bd
        · exact Finset.disjoint_left.mp (W.frameVerts_disjoint (by omega : ℓ + d₁ ≠ h_star)) hb_bd (hkh_eq ▸ hvhit_fr)
        · exact Finset.disjoint_left.mp (W.frameVerts_disjoint (by omega : ℓ - d₁ ≠ h_star)) hb_bd (hkh_eq ▸ hvhit_fr)
      -- Cell `(r_hit, c_hit)` of `v_hit` has column `regretFrameCol q y h_star`, strictly past `c_cut`!
      obtain ⟨r_hit, c_hit, hqy_hit, hvhit_cell⟩ := D.hQ_quad v_hit ((D.hQ_supp v_hit).mpr hvhit_vs)
      have hvhit_M' : v_hit ∈ M'.realization.verts := by
        have hreg' := (I.mem_regretSegs_iff W ℓ d₁ d₂ side y M' seg.1 seg.2.1 seg.2.2).mp hseg
        rcases hreg' with ⟨⟨⟨hp, hab, hb, _⟩, _, _⟩, _⟩
        obtain ⟨k, hk, _, _, rfl⟩ := (I.mem_segVerts_iff M' hp (Nat.le_of_lt hab) hb v_hit).mp hvhit_vs
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨seg.1, ?_, ?_⟩)
        · simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨(H.graph.adj_verts seg.1.1 seg.1.2 hp.2).1, (H.graph.adj_verts seg.1.1 seg.1.2 hp.2).2⟩, hp⟩
        · rw [dite_eq_left_of_eq_true (eq_true hp), List.mem_toFinset]; exact List.getElem_mem _
      have hvr_hit : Workspace.vacantRow q ℓ d₁ α r_hit := by
        rcases (W.mem_frameVerts_iff h_star v_hit).mp hvhit_fr with ⟨r', c', hfr', hvc'⟩
        have heq' : (r_hit, c_hit) = (r', c') := by
          by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hvhit_cell hvc'
        rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩
        exact hvac v_hit hvhit_M' r_hit c_hit ⟨h_star, by omega, by omega, hfr'⟩ hvhit_cell
      have hc_hit_eq : c_hit.1 = regretFrameCol q y h_star :=
        (mem_frameVerts_iff_col_of_vacant W hℓd₁ hd₁α (by omega) (by omega) y hqy_hit hvr_hit hvhit_cell).mp hvhit_fr
      have hcut_side : match regretGoesRight side y with
          | true => regretBndCol q ℓ d₁ side y < c_cut.1
          | false => c_cut.1 < regretBndCol q ℓ d₁ side y := by
        cases hgr : regretGoesRight side y
        · have hord := (regretCol_order_left hℓd₁ (by omega) side y hgr).1
          dsimp only [c_cut, regretStepCol, regretBndCol]
          cases side <;> dsimp only [regretStepFrame]
          · exact hord (ℓ + d₁) (ℓ + d₂ - i) (by omega) le_rfl (by omega) (by omega) (by omega)
          · exact hord (ℓ - d₁) (ℓ - d₂ + i) le_rfl (by omega) (by omega) (by omega) (by omega)
        · have hord := (regretCol_order_right hℓd₁ (by omega) side y hgr).1
          dsimp only [c_cut, regretStepCol, regretBndCol]
          cases side <;> dsimp only [regretStepFrame]
          · exact hord (ℓ + d₁) (ℓ + d₂ - i) (by omega) le_rfl (by omega) (by omega) (by omega)
          · exact hord (ℓ - d₁) (ℓ - d₂ + i) le_rfl (by omega) (by omega) (by omega) (by omega)
      have hhit_far : match regretGoesRight side y with
          | true => c_cut.1 < c_hit.1
          | false => c_hit.1 < c_cut.1 := by
        rw [hc_hit_eq]
        cases hgr : regretGoesRight side y
        · have hord := (regretCol_order_left hℓd₁ (by omega) side y hgr).1
          dsimp only [c_cut, regretStepCol]
          cases side <;> dsimp only [t_cut, regretStepFrame] at ht_shallower ⊢
          · exact hord (ℓ + d₂ - i) h_star (by omega) (by omega) (by omega) (by omega) ht_shallower
          · exact hord (ℓ - d₂ + i) h_star (by omega) (by omega) (by omega) (by omega) ht_shallower
        · have hord := (regretCol_order_right hℓd₁ (by omega) side y hgr).1
          dsimp only [c_cut, regretStepCol]
          cases side <;> dsimp only [t_cut, regretStepFrame] at ht_shallower ⊢
          · exact hord (ℓ + d₂ - i) h_star (by omega) (by omega) (by omega) (by omega) ht_shallower
          · exact hord (ℓ - d₂ + i) h_star (by omega) (by omega) (by omega) (by omega) ht_shallower
      have hccut_bounds : 0 < c_cut.1 ∧ c_cut.1 + 1 < 2 * q := by
        dsimp only [c_cut, regretStepCol, regretFrameCol]
        cases side <;> cases y <;> dsimp only [regretStepFrame] <;> omega
      -- Step 3: Extract shortcut chord `R` along `Pcol c_cut` separating `v_hit` from `D.P_T`!
      obtain ⟨p_idx, q_idx, hp0, hpk, hkq, hqL, R, hR_path, hR_len, hR_subP, hR_cells, hR_int_in⟩ :=
        I.exists_regret_shortcut_chord W hℓd₁ hd₂d₁ hd₁α side y hvac hTv hTadj hseg D
          hccut_bounds.1 hccut_bounds.2 (Pcol c_cut) (hPcol c_cut) hcut_side hkh_0 hkh_L
          (hkh_eq.symm ▸ hvhit_cell) hhit_far
      -- Step 4: Case split on whether an internal vertex of `R` hits `M'.realization.verts`!
      by_cases hhit_M' : ∃ x ∈ R.support.tail.dropLast, x ∈ M'.realization.verts
      · obtain ⟨x, hx_int, hx_M'⟩ := hhit_M'
        have hx_sup : x ∈ R.support := List.mem_of_mem_tail (List.dropLast_subset _ hx_int)
        obtain ⟨kx, hkx_sup, hkx_eq⟩ := List.mem_iff_getElem.mp hx_sup
        have hlenR := SimpleGraph.Walk.length_support R
        have hne_ends := walk_mem_intern_ne_ends (G := I.D.plane.toFinSimpleGraph) R hR_path hx_int
        have hkx0 : 0 < kx := by
          by_contra h; have : kx = 0 := by omega
          have hhead : ∀ {u₀ v₀ : ℕ} (w : I.D.plane.adj.Walk u₀ v₀),
              w.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) = u₀ := fun w => by cases w <;> rfl
          have h0 : R.support[kx]'hkx_sup = D.Q.support[p_idx]'(by omega) :=
            (by congr 1 : R.support[kx]'hkx_sup = R.support[0]'(by omega)).trans (hhead R)
          exact hne_ends.1 (hkx_eq.symm.trans h0)
        have hkxL : kx < R.length := by
          by_contra h; have : kx = R.length := by omega
          have hL : R.support[kx]'hkx_sup = D.Q.support[q_idx]'(by omega) := by
            have := SimpleGraph.Walk.getLast_support R
            rw [List.getLast_eq_getElem] at this
            exact (by congr 1; omega : R.support[kx]'hkx_sup = R.support[R.support.length - 1]'(by omega)).trans this
          exact hne_ends.2 (hkx_eq.symm.trans hL)
        have hx_inC : I.D.plane.InStrictInner D.C x := hkx_eq ▸ hR_int_in kx (by omega) hkx0 hkxL
        obtain ⟨rx, hqy_x, hvr_x, hxc⟩ := hR_cells x hx_sup
        -- By Claim 11.2, `x` is strictly internal to another regret `seg' ≠ seg`!
        obtain ⟨seg', hseg', hne_seg', hp', kv', hkv'_le, ha'_lt, hb'_gt, hkv'_eq⟩ :=
          I.claim_11_2_nonhit W hℓd₁ hd₂d₁ hd₁α hi_ge1 (by omega) side y htf hvac hTv hseg D
            hx_M' hx_inC hqy_x hvr_x rfl hxc
        -- `x` is strictly internal to `(DOf seg' hseg').Q`!
        set D' := DOf seg' hseg'
        have hx_int_D' : ∃ (j : ℕ) (hj : j ≤ D'.Q.length), 0 < j ∧ j < D'.Q.length ∧
            D'.Q.support[j]'(by rw [SimpleGraph.Walk.length_support]; omega) = x := by
          have hreg' := (I.mem_regretSegs_iff W ℓ d₁ d₂ side y M' seg'.1 seg'.2.1 seg'.2.2).mp hseg'
          rcases hreg' with ⟨⟨⟨_, hab', hb', _⟩, _, _⟩, _⟩
          have hlen' := D'.hQ_len_eq
          refine ⟨kv' - seg'.2.1, by omega, by omega, by omega, ?_⟩
          have hget' := D'.hQ_get hp' (by omega) hb' (kv' - seg'.2.1) (by omega)
          have hadd : seg'.2.1 + (kv' - seg'.2.1) = kv' := by omega
          exact hget'.trans ((by congr 1 : (M'.varphi seg'.1.1 seg'.1.2 hp'.1 hp'.2).support[seg'.2.1 + (kv' - seg'.2.1)]'(by rw [SimpleGraph.Walk.length_support]; omega) =
            (M'.varphi seg'.1.1 seg'.1.2 hp'.1 hp'.2).support[kv']'(by rw [SimpleGraph.Walk.length_support]; omega)).trans hkv'_eq)
        obtain ⟨jx, hjx, hjx0, hjxL, hjx_eq⟩ := hx_int_D'
        -- By Claim 11.1, `InsideFlag D'.C ⊊ InsideFlag D.C`!
        have hlam := I.claim_11_1_laminar W side y hTadj hacyc hseg' hseg hne_seg' D' D
        obtain ⟨hsub_flags, hstrict_flag⟩ := hlam.2 jx hjx hjx0 hjxL (hjx_eq.symm ▸ hx_inC)
        -- `D'.Q` hits `Pcol c_cut` at `x` → by IH, `seg'` contains `≥ i` cycles!
        have hx_in_D'Q : x ∈ D'.Q.support := hjx_eq ▸ List.getElem_mem _
        have hih := ih hi_ge1 (by omega) seg' hseg' ⟨x, hx_in_D'Q, hR_subP x hx_sup⟩
        let S' := (I.regretSegs W ℓ d₁ d₂ side y M').filter fun s =>
          ∃ hs : s ∈ I.regretSegs W ℓ d₁ d₂ side y M',
            ∀ f, I.D.plane.InsideFlag (DOf s hs).C f → I.D.plane.InsideFlag D'.C f
        let S := (I.regretSegs W ℓ d₁ d₂ side y M').filter fun s =>
          ∃ hs : s ∈ I.regretSegs W ℓ d₁ d₂ side y M',
            ∀ f, I.D.plane.InsideFlag (DOf s hs).C f → I.D.plane.InsideFlag D.C f
        have hS'_sub : S' ⊆ S := by
          intro s hs
          rcases Finset.mem_filter.mp hs with ⟨hs_reg, _, hs_sub⟩
          exact Finset.mem_filter.mpr ⟨hs_reg, hs_reg, fun f hf => hsub_flags f (hs_sub f hf)⟩
        have hseg_not_S' : seg ∉ S' := by
          intro hmem
          rcases Finset.mem_filter.mp hmem with ⟨_, _, hsub_rev⟩
          rcases hstrict_flag with ⟨f, hfD, hfnotD'⟩
          exact hfnotD' (hsub_rev f hfD)
        have hseg_in_S : seg ∈ S := Finset.mem_filter.mpr ⟨hseg, hseg, fun _ hf => hf⟩
        have hins_sub : insert seg S' ⊆ S := Finset.insert_subset hseg_in_S hS'_sub
        have hcard_ins := Finset.card_insert_of_notMem hseg_not_S'
        have hle := Finset.card_le_card hins_sub
        change i ≤ S'.card at hih
        change i + 1 ≤ S.card
        omega
      · -- No internal vertex of `R` hits `M'.realization.verts`: reroute along `R` to contradict `hmin`!
        push Not at hhit_M'
        exfalso
        obtain ⟨M_new, hphi_new, htf_new, hvac_new, hfc_new, hex_v, hex_e, hcost_lt⟩ :=
          I.reroute_witness_decreases_cost W hℓd₁ hd₂d₁ hd₁α side y M htf hvac hfc hseg D
            rfl hh_range ht_cut_band (by cases side <;> exact ht_shallower) hp0 hpk hkq hqL (hkh_eq.symm ▸ hvhit_fr) R
            (fun x hx => by
              obtain ⟨rx, hqy_x, hvr_x, hxc⟩ := hR_cells x hx
              exact ⟨rx, hqy_x, hvr_x, hxc⟩)
            hhit_M'
        exact hmin M_new hphi_new htf_new hvac_new hfc_new hex_v hex_e hcost_lt

/-! ## Part 2: Lemma 11.4 (`FlpszInstance.lemma_11_4`) -/

/-- **Lemma 11.4** (`[FLPSZ, Lemma 11.4]`, `lem:regretFreeFrame`, p. 60):
Given an `(ℓ, d)`-terminal-free folio solution `S` on a `2q`-workspace `W` (with the
hypotheses `ℓ + d < q`, `d₁ + α < d`, `d < ℓ` inherited from Lemma 11.3), there exists an
`(ℓ, d₁)`-terminal-free, `(ℓ, d₁, α)`-vacant, `(ℓ, d₁, d₂, β)`-few-crossings, and
`(ℓ, d₁, d₂, d₃)`-regret-free folio solution `S'` with identical branch vertices (`phi`) and
preserving all vertices and edges outside `I.extRegion (W.frameBandVerts ℓ d)`. -/
public theorem lemma_11_4 (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d d₁ d₂ d₃ α β : ℕ}
    {h : ℕ → ℕ}
    (hProp92 : Proposition92Statement h)
    (hℓd : ℓ + d < q) (hd₃d₂ : d₃ < d₂) (hd₂d₁ : d₂ < d₁)
    (hd₁α : d₁ + α < d) (hdℓ : d < ℓ)
    (hα_r : h (2 * (I.δ_star + I.t)) + 1 < α)
    (hdd₁_r : h (2 * (I.δ_star + I.t)) + 1 < d - d₁)
    (hβ_hi : 2 * β < d₁ - d₂ - 1)
    (hβ_lo : 24 * (h (2 * (I.δ_star + I.t)) + 2) < 2 * β)
    (hβ_d₃ : β < d₂ - d₃ - 1)
    (S : FolioSolution I) (htf : I.IsTermFree W ℓ d S) :
    ∃ S' : FolioSolution I,
      I.IsTermFree W ℓ d₁ S' ∧
      I.IsVacant W ℓ d₁ α S' ∧
      I.HasFewCrossings W ℓ d₁ d₂ β S' ∧
      I.IsRegretFree W ℓ d₁ d₂ d₃ S' ∧
      (∀ H (hH : InDeltaFolio I.δ_star I.G H),
        (S' H hH).phi = (S H hH).phi ∧
        (∀ x ∈ (S' H hH).realization.verts,
          x ∉ I.extRegion (W.frameBandVerts ℓ d) → x ∈ (S H hH).realization.verts) ∧
        (∀ u w, (S' H hH).realization.adj.Adj u w →
          ¬ (u ∈ I.extRegion (W.frameBandVerts ℓ d) ∧ w ∈ I.extRegion (W.frameBandVerts ℓ d)) →
          (S H hH).realization.adj.Adj u w)) := by
  classical
  -- Step 1: Apply Lemma 11.3 to obtain an initial good solution `S_fc`.
  obtain ⟨S_fc, hfc_tf, hfc_vac, hfc_few, hfc_ext⟩ :=
    lemma_11_3 hProp92 I W ℓ d d₁ d₂ α β hℓd hd₂d₁ hd₁α hdℓ hα_r hdd₁_r hβ_hi hβ_lo S htf
  -- Helper: `I.extRegion (W.frameBandVerts ℓ d₁) ⊆ I.extRegion (W.frameBandVerts ℓ d)`.
  have hext_sub : I.extRegion (W.frameBandVerts ℓ d₁) ⊆ I.extRegion (W.frameBandVerts ℓ d) := by
    have hband_sub : W.frameBandVerts ℓ d₁ ⊆ W.frameBandVerts ℓ d := by
      intro v hv
      rcases (W.mem_frameBandVerts_iff ℓ d₁ v).mp hv with ⟨t', h1, h2, hvt⟩
      exact (W.mem_frameBandVerts_iff ℓ d v).mpr ⟨t', by omega, by omega, hvt⟩
    intro v hv
    rcases Finset.mem_union.mp hv with hvU | hvF
    · exact Finset.mem_union_left _ (hband_sub hvU)
    · refine Finset.mem_union_right _ ?_
      have hfold : ∀ (L : List FinSimpleGraph),
          v ∈ L.foldr (fun F acc => F.verts ∪ acc) ∅ → ∃ F ∈ L, v ∈ F.verts := by
        intro L; induction L with
        | nil => simp
        | cons F' rest ihL =>
          simp only [List.foldr_cons, Finset.mem_union]
          rintro (h1 | h2)
          · exact ⟨F', List.mem_cons_self, h1⟩
          · obtain ⟨F'', h1, h2⟩ := ihL h2; exact ⟨F'', List.mem_cons_of_mem _ h1, h2⟩
      obtain ⟨F, hF_filt, hvF'⟩ := hfold _ hvF
      rcases List.mem_filter.mp hF_filt with ⟨hF, hne⟩
      obtain ⟨w, hw⟩ := of_decide_eq_true hne
      have hw' : w ∈ F.verts ∩ W.frameBandVerts ℓ d :=
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, hband_sub (Finset.mem_inter.mp hw).2⟩
      have hF_in : F ∈ I.D.flaps.filter fun F' => decide ((F'.verts ∩ W.frameBandVerts ℓ d).Nonempty) :=
        List.mem_filter.mpr ⟨hF, decide_eq_true ⟨w, hw'⟩⟩
      have hfold_in : ∀ (L : List FinSimpleGraph), F ∈ L → v ∈ L.foldr (fun F' acc => F'.verts ∪ acc) ∅ := by
        intro L hL; induction L with
        | nil => simp at hL
        | cons F' rest ihL =>
          simp only [List.foldr_cons, Finset.mem_union]
          rcases List.mem_cons.mp hL with rfl | hL'
          · exact Or.inl hvF'
          · exact Or.inr (ihL hL')
      exact hfold_in _ hF_in
  -- Step 2: Fix oriented columns `Pcol j` for all `j : Fin (2 * q)`.
  have hex_P : ∀ j : Fin (2 * q), ∃ (u v : ℕ) (P : I.D.plane.adj.Walk u v), W.IsOrientedColumn (by omega) j P :=
    fun j => W.exists_isOrientedColumn (by omega) j
  obtain ⟨uCol, vCol, Pcol, hPcol⟩ :
      ∃ (uCol vCol : Fin (2 * q) → ℕ) (Pcol : ∀ j : Fin (2 * q), I.D.plane.adj.Walk (uCol j) (vCol j)),
        ∀ j : Fin (2 * q), W.IsOrientedColumn (by omega) j (Pcol j) :=
    ⟨fun j => (hex_P j).choose, fun j => (hex_P j).choose_spec.choose,
      fun j => (hex_P j).choose_spec.choose_spec.choose,
      fun j => (hex_P j).choose_spec.choose_spec.choose_spec⟩
  -- Step 3: For each `H` in the `δ_star`-folio, minimize `regretCostOfWitness` over all good witnesses!
  have hex_witness : ∀ H (hH : InDeltaFolio I.δ_star I.G H),
      ∃ M : RootedTopoMinor H I.G,
        I.IsWitnessTermFree W ℓ d₁ M ∧
        I.IsWitnessVacant W ℓ d₁ α M ∧
        (∀ s qy, (I.crossingSegs W ℓ d₁ d₂ s qy (I.repWitness M)).card ≤ β) ∧
        I.IsWitnessRegretFree W ℓ d₁ d₂ d₃ M ∧
        M.phi = (S H hH).phi ∧
        (∀ x ∈ M.realization.verts,
          x ∉ I.extRegion (W.frameBandVerts ℓ d) → x ∈ (S H hH).realization.verts) ∧
        (∀ u w, M.realization.adj.Adj u w →
          ¬ (u ∈ I.extRegion (W.frameBandVerts ℓ d) ∧ w ∈ I.extRegion (W.frameBandVerts ℓ d)) →
          (S H hH).realization.adj.Adj u w) := by
    intro H hH
    let M0 := S_fc H hH
    let Good (M : RootedTopoMinor H I.G) : Prop :=
      M.phi = (S H hH).phi ∧
      I.IsWitnessTermFree W ℓ d₁ M ∧
      I.IsWitnessVacant W ℓ d₁ α M ∧
      (∀ s qy, (I.crossingSegs W ℓ d₁ d₂ s qy (I.repWitness M)).card ≤ β) ∧
      (∀ x ∈ M.realization.verts,
        x ∉ I.extRegion (W.frameBandVerts ℓ d) → x ∈ (S H hH).realization.verts) ∧
      (∀ u w, M.realization.adj.Adj u w →
        ¬ (u ∈ I.extRegion (W.frameBandVerts ℓ d) ∧ w ∈ I.extRegion (W.frameBandVerts ℓ d)) →
        (S H hH).realization.adj.Adj u w)
    have hM0_good : Good M0 :=
      ⟨(hfc_ext H hH).1, hfc_tf H hH, hfc_vac H hH, fun s qy => hfc_few H hH s qy,
        (hfc_ext H hH).2.1, (hfc_ext H hH).2.2⟩
    let CostSet : Set (Fin (2 * d₂ + 1) → ℕ) :=
      {c | ∃ M : RootedTopoMinor H I.G, Good M ∧ I.regretCostOfWitness W ℓ d₁ d₂ (I.repWitness M) = c}
    have hCostSet_ne : CostSet.Nonempty := ⟨_, M0, hM0_good, rfl⟩
    let c_min := (wellFounded_costLt (2 * d₂ + 1)).min CostSet hCostSet_ne
    obtain ⟨M, hM_good, hM_cost⟩ := (wellFounded_costLt (2 * d₂ + 1)).min_mem CostSet hCostSet_ne
    have hM_min : ∀ M₂ : RootedTopoMinor H I.G, Good M₂ →
        ¬ costLt (I.regretCostOfWitness W ℓ d₁ d₂ (I.repWitness M₂))
                 (I.regretCostOfWitness W ℓ d₁ d₂ (I.repWitness M)) := by
      intro M₂ hM2_good hlt
      rw [hM_cost] at hlt
      exact (wellFounded_costLt (2 * d₂ + 1)).not_lt_min CostSet ⟨M₂, hM2_good, rfl⟩ hlt
    -- Prove `M` is `(ℓ, d₁, d₂, d₃)`-regret-free!
    have hM_rf : I.IsWitnessRegretFree W ℓ d₁ d₂ d₃ M := by
      intro side y e a b hreg v hv_sv hv_band3
      -- Build spanning tree `T` of `colVerts W c_bnd`!
      set c_bnd : Fin (2 * q) := ⟨regretBndCol q ℓ d₁ side y, regretBndCol_lt (by omega) (by omega) side y⟩
      have hcol_sub : colVerts W c_bnd ⊆ I.D.plane.verts := fun x hx =>
        W.verts_sub (by
          rcases (mem_colVerts_iff W c_bnd x).mp hx with ⟨r, _, _, hxr⟩
          exact W.cell_sub_verts r c_bnd hxr)
      have hcol_conn : ∀ u ∈ colVerts W c_bnd, ∀ w ∈ colVerts W c_bnd,
          ∃ p : I.D.plane.adj.Walk u w, ∀ z ∈ p.support, z ∈ colVerts W c_bnd := by
        let Pbox : Fin (2 * q + 4) × Fin (2 * q + 4) → Prop :=
          fun p => 3 ≤ p.1.1 ∧ p.1.1 ≤ 2 * q ∧ p.2.1 = c_bnd.1 + 2
        have hPbox_conn : ∀ p₁ p₂, Pbox p₁ → Pbox p₂ →
            Relation.ReflTransGen (fun x y => Pbox x ∧ Pbox y ∧ CellGridAdj x y) p₁ p₂ := by
          have hstep : ∀ (k : ℕ) (r₁ r₂ c : Fin (2 * q + 4)),
              (r₁.1 + k = r₂.1 ∨ r₂.1 + k = r₁.1) → Pbox (r₁, c) → Pbox (r₂, c) →
              Relation.ReflTransGen (fun x y => Pbox x ∧ Pbox y ∧ CellGridAdj x y) (r₁, c) (r₂, c) := by
            intro k; induction k with
            | zero => intro r₁ r₂ c h _ _; have : r₁ = r₂ := Fin.ext (by omega); subst this; exact .refl
            | succ k ih =>
              intro r₁ r₂ c h hp1 hp2
              dsimp only [Pbox] at hp1 hp2
              rcases h with h1 | h2
              · let rm : Fin (2 * q + 4) := ⟨r₁.1 + 1, by omega⟩
                have hpm : Pbox (rm, c) := ⟨by dsimp [rm]; omega, by dsimp [rm]; omega, hp1.2.2⟩
                have hadj : CellGridAdj (r₁, c) (rm, c) := by dsimp [CellGridAdj, rm]; omega
                exact .head ⟨hp1, hpm, hadj⟩ (ih rm r₂ c (Or.inl (by dsimp [rm]; omega)) hpm hp2)
              · let rm : Fin (2 * q + 4) := ⟨r₁.1 - 1, by omega⟩
                have hpm : Pbox (rm, c) := ⟨by dsimp [rm]; omega, by dsimp [rm]; omega, hp1.2.2⟩
                have hadj : CellGridAdj (r₁, c) (rm, c) := by dsimp [CellGridAdj, rm]; omega
                exact .head ⟨hp1, hpm, hadj⟩ (ih rm r₂ c (Or.inr (by dsimp [rm]; omega)) hpm hp2)
          intro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ hp1 hp2
          have hc : c₁ = c₂ := Fin.ext (hp1.2.2.trans hp2.2.2.symm)
          subst hc
          by_cases hle : r₁.1 ≤ r₂.1
          · exact hstep (r₂.1 - r₁.1) r₁ r₂ c₁ (Or.inl (by omega)) hp1 hp2
          · exact hstep (r₁.1 - r₂.1) r₁ r₂ c₁ (Or.inr (by omega)) hp1 hp2
        have hconn := W.ambient.cellUnion_connected Pbox hPbox_conn
        intro u hu w hw
        rcases (mem_colVerts_iff W c_bnd u).mp hu with ⟨ru, hru1, hru2, hu_c⟩
        rcases (mem_colVerts_iff W c_bnd w).mp hw with ⟨rw_, hrw1, hrw2, hw_c⟩
        obtain ⟨p, hp⟩ := hconn u
          ⟨(⟨ru.1 + 2, by omega⟩, ⟨c_bnd.1 + 2, by omega⟩), ⟨by dsimp; omega, by dsimp; omega, rfl⟩, hu_c⟩
          w ⟨(⟨rw_.1 + 2, by omega⟩, ⟨c_bnd.1 + 2, by omega⟩), ⟨by dsimp; omega, by dsimp; omega, rfl⟩, hw_c⟩
        refine ⟨p, fun z hz => ?_⟩
        obtain ⟨⟨rz, cz⟩, ⟨h1, h2, h3⟩, hzc⟩ := hp z hz
        dsimp only at h1 h2 h3
        have hrz_eq : rz = ⟨(rz.1 - 2) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
        have hcz_eq : cz = ⟨c_bnd.1 + 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hrz_eq, hcz_eq] at hzc
        exact (mem_colVerts_iff W c_bnd z).mpr ⟨⟨rz.1 - 2, by omega⟩, by dsimp; omega, by dsimp; omega, hzc⟩
      obtain ⟨T, hTv, hTadj, hTconn, hacyc⟩ := I.D.plane.exists_spanning_tree (colVerts W c_bnd) hcol_sub hcol_conn
      -- Choose a regret cycle `DOf s` for every `s ∈ regretSegs`!
      have hex_D : ∀ s, s ∈ I.regretSegs W ℓ d₁ d₂ side y (I.repWitness M) →
          Nonempty (I.RegretCycleData W ℓ d₁ d₂ side y (I.repWitness M) T s) := fun s hs =>
        I.exists_regret_cycle W (by omega) hd₂d₁ (by omega) side y hM_good.2.1 hM_good.2.2.1 hTv hTadj (hTv.symm ▸ hTconn) hs
      let DOf : ∀ s, s ∈ I.regretSegs W ℓ d₁ d₂ side y (I.repWitness M) →
          I.RegretCycleData W ℓ d₁ d₂ side y (I.repWitness M) T s :=
        fun s hs => Classical.choice (hex_D s hs)
      have hseg : (e, (a, b)) ∈ I.regretSegs W ℓ d₁ d₂ side y (I.repWitness M) :=
        (I.mem_regretSegs_iff W ℓ d₁ d₂ side y (I.repWitness M) e a b).mpr hreg
      set D := DOf (e, (a, b)) hseg
      -- Show `D.Q` intersects `Pcol c_target` where `c_target = regretStepCol q ℓ d₂ side y (d₂ - d₃ - 1)`!
      set i_max := d₂ - d₃ - 1
      have hi_max_ge1 : 1 ≤ i_max := by omega
      have hi_max_lt : i_max < 2 * d₂ := by omega
      set c_target : Fin (2 * q) := ⟨regretStepCol q ℓ d₂ side y i_max,
        regretStepCol_lt (by omega) hd₂d₁ (by omega) side y (by omega)⟩
      have hhit_target : ∃ x ∈ D.Q.support, x ∈ (Pcol c_target).support := by
        -- Split `D.Q` from `D.u` (col `c_bnd`) to `v ∈ Frame[t_v]` (`ℓ - d₃ ≤ t_v ≤ ℓ + d₃`).
        rcases (W.mem_frameBandVerts_iff ℓ d₃ v).mp hv_band3 with ⟨t_v, htv1, htv2, hvt⟩
        have hv_Q : v ∈ D.Q.support := (D.hQ_supp v).mpr hv_sv
        obtain ⟨rv, cv, hqy_v, hvc⟩ := D.hQ_quad v hv_Q
        have hv_M' : v ∈ (I.repWitness M).realization.verts := by
          rcases hreg with ⟨⟨⟨hp, hab, hb, _⟩, _, _⟩, _⟩
          obtain ⟨k, hk, _, _, rfl⟩ := (I.mem_segVerts_iff (I.repWitness M) hp (by omega) hb v).mp hv_sv
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, ?_, ?_⟩)
          · simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
            exact ⟨⟨(H.graph.adj_verts e.1 e.2 hp.2).1, (H.graph.adj_verts e.1 e.2 hp.2).2⟩, hp⟩
          · rw [dite_eq_left_of_eq_true (eq_true hp), List.mem_toFinset]; exact List.getElem_mem _
        have hvr_v : Workspace.vacantRow q ℓ d₁ α rv := by
          rcases (W.mem_frameVerts_iff t_v v).mp hvt with ⟨r', c', hfr', hvc'⟩
          have heq' : (rv, cv) = (r', c') := by
            by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hvc hvc'
          rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩
          exact hM_good.2.2.1 v hv_M' rv cv ⟨t_v, by omega, by omega, hfr'⟩ hvc
        have hcv_eq : cv.1 = regretFrameCol q y t_v :=
          (mem_frameVerts_iff_col_of_vacant W (by omega) (by omega) (by omega) (by omega) y hqy_v hvr_v hvc).mp hvt
        obtain ⟨ru, hru1, hru2, huc⟩ := (mem_colVerts_iff W c_bnd D.u).mp (hTv ▸ D.huT)
        obtain ⟨Q1, _, hQ_split⟩ := walk_split_at_mem D.Q hv_Q
        have hQ1_sub : ∀ x ∈ Q1.support, x ∈ D.Q.support := fun x hx => by
          rw [hQ_split]; exact (SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inl hx)
        have hQ1_rows : ∀ x ∈ Q1.support, ∃ i j : Fin (2 * q), 0 < i.1 ∧ i.1 + 1 < 2 * q ∧ x ∈ W.cell i j := by
          intro x hx
          have hxQ := hQ1_sub x hx
          obtain ⟨rx, cx, _, hxc⟩ := D.hQ_quad x hxQ
          have hx_M' : x ∈ (I.repWitness M).realization.verts := by
            rcases hreg with ⟨⟨⟨hp, hab, hb, _⟩, _, _⟩, _⟩
            obtain ⟨k, hk, _, _, rfl⟩ := (I.mem_segVerts_iff (I.repWitness M) hp (by omega) hb x).mp ((D.hQ_supp x).mp hxQ)
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, ?_, ?_⟩)
            · simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
              exact ⟨⟨(H.graph.adj_verts e.1 e.2 hp.2).1, (H.graph.adj_verts e.1 e.2 hp.2).2⟩, hp⟩
            · rw [dite_eq_left_of_eq_true (eq_true hp), List.mem_toFinset]; exact List.getElem_mem _
          have hx_band : ∃ t', ℓ - d₁ ≤ t' ∧ t' ≤ ℓ + d₁ ∧ Workspace.inFrame q t' rx cx := by
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hxQ
            have hlenQ := SimpleGraph.Walk.length_support D.Q
            have hx_b : D.Q.support[k]'hk ∈ W.frameBandVerts ℓ d₁ := by
              by_cases hk0 : k = 0
              · subst hk0
                rcases hreg with ⟨⟨⟨hp, hab, hb, _, ha_end, _⟩, _, _⟩, _⟩
                have h0 := D.hQ_get hp (Nat.le_of_lt hab) hb 0 (Nat.zero_le _)
                have h0' : ((I.repWitness M).varphi e.1 e.2 hp.1 hp.2).support[a + 0]'(by rw [SimpleGraph.Walk.length_support]; omega) =
                    ((I.repWitness M).varphi e.1 e.2 hp.1 hp.2).support[a]'(by rw [SimpleGraph.Walk.length_support]; omega) := by congr 1
                rw [h0, h0']
                rcases Finset.mem_union.mp ha_end with h1 | h2
                · exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨ℓ - d₁, le_rfl, by omega, h1⟩
                · exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨ℓ + d₁, by omega, le_rfl, h2⟩
              · by_cases hkL : k = D.Q.length
                · subst hkL
                  rcases hreg with ⟨⟨⟨hp, hab, hb, _, _, hb_end, _⟩, _, _⟩, _⟩
                  have hQlen : D.Q.length = b - a := D.hQ_len_eq
                  have hL := D.hQ_get hp (Nat.le_of_lt hab) hb D.Q.length le_rfl
                  have hL' : ((I.repWitness M).varphi e.1 e.2 hp.1 hp.2).support[a + D.Q.length]'(by rw [SimpleGraph.Walk.length_support]; omega) =
                      ((I.repWitness M).varphi e.1 e.2 hp.1 hp.2).support[b]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
                    congr 1; omega
                  rw [hL, hL']
                  rcases Finset.mem_union.mp hb_end with h1 | h2
                  · exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨ℓ - d₁, le_rfl, by omega, h1⟩
                  · exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨ℓ + d₁, by omega, le_rfl, h2⟩
                · rcases (W.mem_strictBandVerts_iff ℓ d₁ _).mp (D.hQ_int_band k (by omega) (by omega) (by omega)) with ⟨t', h1, h2, hvt'⟩
                  exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨t', by omega, by omega, hvt'⟩
            rcases (W.mem_frameBandVerts_iff ℓ d₁ _).mp hx_b with ⟨t', h1, h2, hvt'⟩
            rcases (W.mem_frameVerts_iff t' _).mp hvt' with ⟨r', c', hfr', hvc'⟩
            have heq' : (r', c') = (rx, cx) := by
              by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hvc' hxc
            rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩; exact ⟨t', h1, h2, hfr'⟩
          have hvrx := hM_good.2.2.1 x hx_M' rx cx hx_band hxc
          dsimp only [Workspace.vacantRow] at hvrx
          exact ⟨rx, cx, by omega, by omega, hxc⟩
        have hP_t := hPcol c_target
        cases hgr : regretGoesRight side y
        · have hord := (regretCol_order_left (q := q) (ℓ := ℓ) (d₁ := d₁) (by omega) (by omega) side y hgr).1
          have hc1 : cv.1 < c_target.1 := by
            rw [hcv_eq]; dsimp only [c_target, regretStepCol]
            cases side <;> dsimp only [regretStepFrame]
            · exact hord (ℓ + d₂ - i_max) t_v (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact hord (ℓ - d₂ + i_max) t_v (by omega) (by omega) (by omega) (by omega) (by omega)
          have hc2 : c_target.1 < c_bnd.1 := by
            dsimp only [c_target, c_bnd, regretStepCol, regretBndCol]
            cases side <;> dsimp only [regretStepFrame]
            · exact hord (ℓ + d₁) (ℓ + d₂ - i_max) (by omega) le_rfl (by omega) (by omega) (by omega)
            · exact hord (ℓ - d₁) (ℓ - d₂ + i_max) le_rfl (by omega) (by omega) (by omega) (by omega)
          obtain ⟨x, hxP, hxQ1⟩ := W.column_separates (by omega) c_target (Pcol c_target)
            hP_t.2.1 hP_t.2.2 hP_t.1.2.1 Q1.reverse hvc huc hc1 hc2
            (fun x hx => hQ1_rows x (by simpa [SimpleGraph.Walk.support_reverse] using hx))
          exact ⟨x, hQ1_sub x (by simpa [SimpleGraph.Walk.support_reverse] using hxQ1), hxP⟩
        · have hord := (regretCol_order_right (q := q) (ℓ := ℓ) (d₁ := d₁) (by omega) (by omega) side y hgr).1
          have hc1 : c_bnd.1 < c_target.1 := by
            dsimp only [c_target, c_bnd, regretStepCol, regretBndCol]
            cases side <;> dsimp only [regretStepFrame]
            · exact hord (ℓ + d₁) (ℓ + d₂ - i_max) (by omega) le_rfl (by omega) (by omega) (by omega)
            · exact hord (ℓ - d₁) (ℓ - d₂ + i_max) le_rfl (by omega) (by omega) (by omega) (by omega)
          have hc2 : c_target.1 < cv.1 := by
            rw [hcv_eq]; dsimp only [c_target, regretStepCol]
            cases side <;> dsimp only [regretStepFrame]
            · exact hord (ℓ + d₂ - i_max) t_v (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact hord (ℓ - d₂ + i_max) t_v (by omega) (by omega) (by omega) (by omega) (by omega)
          obtain ⟨x, hxP, hxQ1⟩ := W.column_separates (by omega) c_target (Pcol c_target)
            hP_t.2.1 hP_t.2.2 hP_t.1.2.1 Q1 huc hvc hc1 hc2 hQ1_rows
          exact ⟨x, hQ1_sub x hxQ1, hxP⟩
      -- Apply Claim 11.3: `i_max = d₂ - d₃ - 1 ≤ (regretSegs ...).card ≤ (crossingSegs ...).card ≤ β`, contradiction!
      have hcnt := I.claim_11_3_nested_count W (by omega) hd₂d₁ (by omega) side y M
        hM_good.2.1 hM_good.2.2.1 hM_good.2.2.2.1
        (fun M₂ hphi2 htf2 hvac2 hfc2 hexv2 hexe2 =>
          hM_min M₂ ⟨hphi2.trans hM_good.1, htf2, hvac2, hfc2,
            fun x hx hnot => hM_good.2.2.2.2.1 x (hexv2 x hx (fun h => hnot (hext_sub h))) hnot,
            fun u w hadj hnot => hM_good.2.2.2.2.2 u w
              (hexe2 u w hadj (fun ⟨h1, h2⟩ => hnot ⟨hext_sub h1, hext_sub h2⟩)) hnot⟩)
        hTv hTadj hacyc DOf Pcol hPcol i_max hi_max_ge1 hi_max_lt (e, (a, b)) hseg hhit_target
      have hle1 : i_max ≤ (I.regretSegs W ℓ d₁ d₂ side y (I.repWitness M)).card :=
        hcnt.trans (Finset.card_filter_le _ _)
      have hle2 : (I.regretSegs W ℓ d₁ d₂ side y (I.repWitness M)).card ≤
          (I.crossingSegs W ℓ d₁ d₂ side y (I.repWitness M)).card :=
        Finset.card_le_card (I.regretSegs_subset_crossingSegs W ℓ d₁ d₂ side y (I.repWitness M))
      have hle3 := hM_good.2.2.2.1 side y
      omega
    exact ⟨M, hM_good.2.1, hM_good.2.2.1, hM_good.2.2.2.1, hM_rf, hM_good.1,
      hM_good.2.2.2.2.1, hM_good.2.2.2.2.2⟩
  -- Assemble the global folio solution `S'`.
  let S' : FolioSolution I := fun H hH => (hex_witness H hH).choose
  refine ⟨S', fun H hH => (hex_witness H hH).choose_spec.1,
    fun H hH => (hex_witness H hH).choose_spec.2.1,
    fun H hH s qy => (hex_witness H hH).choose_spec.2.2.1 s qy,
    fun H hH => (hex_witness H hH).choose_spec.2.2.2.1,
    fun H hH => ⟨(hex_witness H hH).choose_spec.2.2.2.2.1,
      (hex_witness H hH).choose_spec.2.2.2.2.2.1,
      (hex_witness H hH).choose_spec.2.2.2.2.2.2⟩⟩

end FlpszInstance

end MinorDecomp
