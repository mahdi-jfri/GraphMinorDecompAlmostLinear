module

public import MinorDecomp.Nest.ChildCylinder
public import MinorDecomp.Nest.PlanarLayersMixed
public import MinorDecomp.Nest.PlanarBandMixed
public import MinorDecomp.Nest.PlanarSplitHelpers
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Traced Planar Band Nested Face Cycles for Mixed-Edge Outer Paths (`AA^R`, Lemma 10.7)

Combines `PlanarMixedCyclesOut` (`PlanarLayersMixed.lean`) and `RefinedPlanarBandMixed`
(`PlanarBandMixed.lean`) to produce the two stacks `Γ1, Γ2 : Fin (3 * n + 2) → List (Fin rbm.rb.M_ref.F)`
of `3n + 2` nested simple face cycles on `rbm.rb.M_ref` around `rbm.rb.f_open₁` and `rbm.rb.f_open₂`,
with separation, strict nesting, mutual closed-disk disjointness, gap order, `4 ≤ length`, and
`PieceChordMatch` (`TracedPlanarMixedCycles`).
-/

namespace MinorDecomp

section Helpers

private lemma sameFace_to_sameFaceSide_m {M : Map} {Γ : List (Fin M.F)} {a b : Fin M.F}
    (h : M.SameFace a b) : M.SameFaceSide Γ a b := by
  have hgen : ∀ x y : Fin M.F, Relation.EqvGen M.fStep x y → M.SameFaceSide Γ x y := by
    intro x y hxy
    induction hxy with
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    | rel _ _ hstep => exact Relation.EqvGen.rel _ _ (Or.inl hstep)
  exact hgen a b (Map.sameFace_iff_eqvGen.mp h)

private lemma sameFaceSide_of_sameVertex_off_m {M : NodeMap} (hM : M.IsValid)
    {Γ : List (Fin M.F)} {V_Γ : Set ℕ}
    (hΓ_V : ∀ c ∈ Γ, (∃ v ∈ V_Γ, M.lab c = some v) ∧ (∃ v ∈ V_Γ, M.lab (M.t0 c) = some v))
    {a b : Fin M.F} {v : ℕ} (hv : v ∉ V_Γ) (hla : M.lab a = some v) (hab : M.SameVertex a b) :
    M.SameFaceSide Γ a b := by
  have hnot_on : ∀ (w : Fin M.F), M.lab w = some v → ¬ M.OnCycle Γ w := by
    intro w hlw ⟨c, hc, hse⟩
    obtain ⟨⟨v1, hv1, hl1⟩, ⟨v2, hv2, hl2⟩⟩ := hΓ_V c hc
    rcases (M.toMap.sameEdge_iff hM.1).mp hse with rfl | rfl | rfl | rfl
    · exact hv (Option.some.inj (hlw.symm.trans hl1) ▸ hv1)
    · exact hv (Option.some.inj (hlw.symm.trans hl2) ▸ hv2)
    · exact hv (Option.some.inj (hlw.symm.trans ((hM.2.1 c).2.trans hl1)) ▸ hv1)
    · have ht02 : M.lab (M.t0 (M.t2 c)) = some v2 := by rw [hM.1.t0_t2, (hM.2.1 _).2]; exact hl2
      exact hv (Option.some.inj (hlw.symm.trans ht02) ▸ hv2)
  have hgen : ∀ x y : Fin M.F, Relation.EqvGen M.vStep x y → M.lab x = some v → M.SameFaceSide Γ x y := by
    intro x y hxy
    induction hxy with
    | refl _ => intro _; exact Relation.EqvGen.refl _
    | symm _ _ h' ih =>
      intro hly
      exact Relation.EqvGen.symm _ _ (ih ((hM.lab_eq_of_sameVertex (Map.sameVertex_iff_eqvGen.mpr h')).trans hly))
    | trans _ _ _ h1 _ ih1 ih2 =>
      intro hlx
      exact Relation.EqvGen.trans _ _ _ (ih1 hlx)
        (ih2 ((hM.lab_eq_of_sameVertex (Map.sameVertex_iff_eqvGen.mpr h1)).symm.trans hlx))
    | rel x _ hxy =>
      intro hlx
      rcases hxy with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
      · exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on x hlx⟩)
  exact hgen a b (Map.sameVertex_iff_eqvGen.mp hab) hla

private lemma sameFaceSide_along_disjoint_path_m {M : NodeMap} (hM : M.IsValid)
    {Γ : List (Fin M.F)} {V_Γ : Set ℕ}
    (hΓ_V : ∀ c ∈ Γ, (∃ v ∈ V_Γ, M.lab c = some v) ∧ (∃ v ∈ V_Γ, M.lab (M.t0 c) = some v))
    {Φ : List (Fin M.F)} (hΦ_pos : 0 < Φ.length)
    (hlink : ∀ k (hk : k + 1 < Φ.length), M.SameVertex (M.t0 (Φ[k]'(by omega))) (Φ[k + 1]'hk))
    (hoff : ∀ k : Fin Φ.length, (∃ v ∉ V_Γ, M.lab Φ[k] = some v) ∧ (∃ v ∉ V_Γ, M.lab (M.t0 Φ[k]) = some v))
    {z_start z_end : Fin M.F}
    (hs : M.SameVertex z_start (Φ[0]'hΦ_pos))
    (he : M.SameVertex z_end (M.t0 (Φ[Φ.length - 1]'(Nat.sub_lt hΦ_pos Nat.zero_lt_one)))) :
    M.SameFaceSide Γ z_start z_end := by
  have hstep : ∀ k (hk : k < Φ.length), M.SameFaceSide Γ (Φ[0]'hΦ_pos) (M.t0 (Φ[k]'hk)) := by
    intro k; induction k with
    | zero => intro _; exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
    | succ k ih =>
      intro hk
      have h1 := ih (Nat.lt_of_succ_lt hk)
      obtain ⟨v, hv, hlv⟩ := (hoff ⟨k, Nat.lt_of_succ_lt hk⟩).2
      have h2 := sameFaceSide_of_sameVertex_off_m hM hΓ_V hv hlv (hlink k hk)
      have h3 : M.SameFaceSide Γ (Φ[k + 1]'hk) (M.t0 (Φ[k + 1]'hk)) := Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ h1 h2) h3
  obtain ⟨v0, hv0, hlv0⟩ := (hoff ⟨0, hΦ_pos⟩).1
  obtain ⟨v1, hv1, hlv1⟩ := (hoff ⟨Φ.length - 1, Nat.sub_lt hΦ_pos Nat.zero_lt_one⟩).2
  have hS := Relation.EqvGen.symm _ _ (sameFaceSide_of_sameVertex_off_m hM hΓ_V hv0 hlv0 hs.symm)
  have hM' := hstep (Φ.length - 1) (Nat.sub_lt hΦ_pos Nat.zero_lt_one)
  have hE := sameFaceSide_of_sameVertex_off_m hM hΓ_V hv1 hlv1 he.symm
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ hS hM') hE

/-- A simple path in `S.graph` whose edges all lie in `O(Γ_g).edges ∪ rc.emb.eEmb '' rect.E_rect`
(hence covered by `rb.surfCells`) and that misses the cycle stays on one side of it. -/
private lemma sameFaceSide_of_mixedPath_miss {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) {g : Fin s}
    (rc : RingCropData T hR arcChoice hN g)
    {Z_g : Finset ℕ} {m : ℕ} {hm : 4 ≤ m}
    {st : DrawnIsolatedStrip rc.S_g Z_g m (by omega)}
    {rect : RetainedRectData rc.S_g Z_g m hm st} {inG1 inG2 : List ℕ}
    (rb : RefinedPlanarBand T hR arcChoice hN g rc hm rect inG1 inG2)
    {Γ : List (Fin rb.M_ref.F)} {V_Γ : Set ℕ}
    (hΓ_V : ∀ c ∈ Γ, (∃ v ∈ V_Γ, rb.M_ref.lab c = some v) ∧ (∃ v ∈ V_Γ, rb.M_ref.lab (rb.M_ref.t0 c) = some v))
    {P : Path}
    (hP_G : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hP_E : ∀ e ∈ P.edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect)
    (hdisj : Disjoint {v | v ∈ P.verts} V_Γ)
    {z_start z_end : Fin rb.M_ref.F}
    (hzs : rb.M_ref.lab z_start = some P.first) (hze : rb.M_ref.lab z_end = some P.last) :
    rb.M_ref.SameFaceSide Γ z_start z_end := by
  have hpos : 0 < P.verts.length := List.length_pos_of_ne_nil hP_G.1
  by_cases hlen : 2 ≤ P.verts.length
  · obtain ⟨Φ, nds, hΦ_pos, hnds_len, _, hhead, hlast, hnds_iff, hΦ_props, _, _, _, hΦ_link, _, _⟩ :=
      traceSimplePath_in_cells rb.hvalid rb.surfRefs
        (fun c hc e he => let ⟨hlt, _, h1, h2⟩ := rb.hcells_edges c hc e he; ⟨hlt, h1, h2⟩)
        (fun e ⟨c, hc, he⟩ => rb.hcells_cov e (rb.hcells_edges c hc e he).2.1)
        rb.hcells_node_port rb.hcells_shared rb.hchords_disj
        hP_G hlen ⟨z_start, hzs⟩ ⟨z_end, hze⟩
        (fun e he => let ⟨i, hi, _⟩ := rb.hcells_cov e (hP_E e he); ⟨rb.surfCells[i], List.getElem_mem i.2, hi⟩)
    have h0_eq : nds[0]'(by omega) = P.first := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hhead; exact Option.some.inj hhead
    have hl_eq : nds[Φ.length]'(by omega) = P.last := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
      have hidx : nds[nds.length - 1]'(by omega) = nds[Φ.length]'(by omega) := by congr 1; omega
      exact hidx.symm.trans (Option.some.inj hlast)
    refine sameFaceSide_along_disjoint_path_m rb.hvalid hΓ_V hΦ_pos (fun k hk => hΦ_link ⟨k, by omega⟩ hk) (fun k => ?_) ?_ ?_
    · exact ⟨⟨nds[k.1]'(by omega), Set.disjoint_left.mp hdisj ((hnds_iff _).mp (List.getElem_mem _)).1, (hΦ_props k).1⟩,
        ⟨nds[k.1 + 1]'(by omega), Set.disjoint_left.mp hdisj ((hnds_iff _).mp (List.getElem_mem _)).1, (hΦ_props k).2.1⟩⟩
    · exact rb.hvalid.2.2 z_start (Φ[0]'hΦ_pos) P.first hzs ((hΦ_props ⟨0, hΦ_pos⟩).1.trans (congrArg some h0_eq))
    · have hlab_last : rb.M_ref.lab (rb.M_ref.t0 (Φ[Φ.length - 1]'(by omega))) = some P.last := by
        have h := (hΦ_props ⟨Φ.length - 1, by omega⟩).2.1
        have hidx : nds[Φ.length - 1 + 1]'(by omega) = nds[Φ.length]'(by omega) := by congr 1; omega
        exact h.trans (congrArg some (hidx.trans hl_eq))
      exact rb.hvalid.2.2 z_end (rb.M_ref.t0 (Φ[Φ.length - 1]'(by omega))) P.last hze hlab_last
  · have h1 : P.verts.length = 1 := by omega
    have hfl : P.first = P.last := by
      unfold Path.first Path.last
      rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos,
          List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      simp [h1]
    have hmem : P.first ∈ P.verts := by
      unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]
      exact List.getElem_mem hpos
    exact sameFaceSide_of_sameVertex_off_m rb.hvalid hΓ_V (Set.disjoint_left.mp hdisj hmem) hzs
      (rb.hvalid.2.2 z_start z_end P.first hzs (hze.trans (congrArg some hfl.symm)))

private lemma cycle_flags_on_side_of_disj_m {M : NodeMap} (hM : M.IsValid)
    {Γ' Γ : List (Fin M.F)} {V' V : Set ℕ}
    (hΓ'_cyc : M.IsCycle Γ')
    (hΓ'_V : ∀ c ∈ Γ', (∃ v ∈ V', M.lab c = some v) ∧ (∃ v ∈ V', M.lab (M.t0 c) = some v))
    (hΓ_V : ∀ c ∈ Γ, (∃ v ∈ V, M.lab c = some v) ∧ (∃ v ∈ V, M.lab (M.t0 c) = some v))
    (hdisj : Disjoint V' V)
    {c0 : Fin M.F} (hc0 : c0 ∈ Γ') {ref : Fin M.F} (hc0_side : M.SameFaceSide Γ c0 ref) :
    ∀ c ∈ Γ', M.SameFaceSide Γ c ref ∧ M.SameFaceSide Γ (M.t2 c) ref := by
  have hnot_on : ∀ c ∈ Γ', ¬ M.OnCycle Γ c := fun c hc ⟨d, hd, hse⟩ => by
    obtain ⟨v', hv', hlv'⟩ := (hΓ'_V c hc).1
    obtain ⟨⟨v1, hv1, hl1⟩, ⟨v2, hv2, hl2⟩⟩ := hΓ_V d hd
    rcases (M.toMap.sameEdge_iff hM.1).mp hse with rfl | rfl | rfl | rfl
    · exact Set.disjoint_left.mp hdisj hv' (Option.some.inj (hlv'.symm.trans hl1) ▸ hv1)
    · exact Set.disjoint_left.mp hdisj hv' (Option.some.inj (hlv'.symm.trans hl2) ▸ hv2)
    · exact Set.disjoint_left.mp hdisj hv' (Option.some.inj (hlv'.symm.trans ((hM.2.1 d).2.trans hl1)) ▸ hv1)
    · have ht02 : M.lab (M.t0 (M.t2 d)) = some v2 := by rw [hM.1.t0_t2, (hM.2.1 _).2]; exact hl2
      exact Set.disjoint_left.mp hdisj hv' (Option.some.inj (hlv'.symm.trans ht02) ▸ hv2)
  have hchain : ∀ k (hk : k < Γ'.length), M.SameFaceSide Γ (Γ'[0]'hΓ'_cyc.1) (Γ'[k]'hk) := by
    intro k; induction k with
    | zero => intro _; exact Relation.EqvGen.refl _
    | succ k ih =>
      intro hk
      have h1 := ih (Nat.lt_of_succ_lt hk)
      have h2 : M.SameFaceSide Γ (Γ'[k]'(Nat.lt_of_succ_lt hk)) (M.t0 (Γ'[k]'(Nat.lt_of_succ_lt hk))) :=
        Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
      obtain ⟨v, hv, hlv⟩ := (hΓ'_V _ (List.getElem_mem (Nat.lt_of_succ_lt hk))).2
      have h3 : M.SameFaceSide Γ (M.t0 (Γ'[k]'(Nat.lt_of_succ_lt hk))) (Γ'[k + 1]'hk) := by
        have hlink := hΓ'_cyc.2.2.2 ⟨k, Nat.lt_of_succ_lt hk⟩
        have hmod : (k + 1) % Γ'.length = k + 1 := Nat.mod_eq_of_lt hk
        simp only [hmod] at hlink
        exact sameFaceSide_of_sameVertex_off_m hM hΓ_V (Set.disjoint_left.mp hdisj hv) hlv hlink
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ h1 h2) h3
  obtain ⟨k0, hk0, rfl⟩ := List.mem_iff_getElem.mp hc0
  have h0_side : M.SameFaceSide Γ (Γ'[0]'hΓ'_cyc.1) ref := Relation.EqvGen.trans _ _ _ (hchain k0 hk0) hc0_side
  intro c hc
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
  have hcs : M.SameFaceSide Γ (Γ'[k]'hk) ref := Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hchain k hk)) h0_side
  exact ⟨hcs, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on _ (List.getElem_mem hk)⟩))) hcs⟩

private lemma sameFaceSide_sub_of_cycle_on_side_m {M : Map} (hM : M.IsClosed)
    {Γ₁ Γ₂ : List (Fin M.F)} {f_in f_out : Fin M.F}
    (hΓ2_out : ∀ c ∈ Γ₂, M.SameFaceSide Γ₁ c f_out)
    (hΓ2_t2_out : ∀ c ∈ Γ₂, M.SameFaceSide Γ₁ (M.t2 c) f_out)
    (hsep1 : ¬ M.SameFaceSide Γ₁ f_in f_out)
    {z : Fin M.F} (hz : M.SameFaceSide Γ₁ z f_in) : M.SameFaceSide Γ₂ z f_in := by
  have hnot_on2 : ∀ x : Fin M.F, M.SameFaceSide Γ₁ x f_in → ¬ M.OnCycle Γ₂ x := fun x hx ⟨c, hc, hse⟩ => by
    have hxf : M.SameFaceSide Γ₁ x f_out := by
      rcases (M.sameEdge_iff hM).mp hse with h | h | h | h
      · rw [h]; exact hΓ2_out c hc
      · rw [h]; exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl (hM.2.1 c).1.symm))) (hΓ2_out c hc)
      · rw [h]; exact hΓ2_t2_out c hc
      · rw [h]; exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl (hM.2.1 (M.t2 c)).1.symm))) (hΓ2_t2_out c hc)
    exact hsep1 (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hx) hxf)
  have hgen : ∀ a b : Fin M.F, M.SameFaceSide Γ₁ a b → M.SameFaceSide Γ₁ b f_in → M.SameFaceSide Γ₂ a b := by
    intro a b hab
    induction hab with
    | refl _ => intro _; exact Relation.EqvGen.refl _
    | symm x y hxy ih =>
      intro hx; exact Relation.EqvGen.symm _ _ (ih (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hxy) hx))
    | trans x y z h1 h2 ih1 ih2 =>
      intro hz'; exact Relation.EqvGen.trans _ _ _ (ih1 (Relation.EqvGen.trans _ _ _ h2 hz')) (ih2 hz')
    | rel x y hstep =>
      intro hy
      have hstep' := hstep
      rcases hstep with hf | ⟨rfl, _⟩
      · exact Relation.EqvGen.rel _ _ (Or.inl hf)
      · exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on2 x (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hstep') hy)⟩)
  exact hgen z f_in hz (Relation.EqvGen.refl _)

private lemma flag_of_appearsAround_m {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    (happ : M.AppearsAround f Ω) {v : ℕ} (hv : v ∈ Ω) :
    ∃ z : Fin M.F, M.SameFace f z ∧ M.lab z = some v :=
  flag_of_appearsAround happ hv

private lemma flag_of_faceLabs_m {M : NodeMap} {f : Fin M.F} {v : ℕ}
    (hm : some v ∈ M.faceLabs f) : ∃ z : Fin M.F, M.SameFace f z ∧ M.lab z = some v := by
  simp only [NodeMap.faceLabs, Map.faceFlags, List.mem_map, List.mem_ofFn] at hm
  obtain ⟨_, ⟨i, rfl⟩, hlab⟩ := hm
  exact ⟨M.faceStep^[i.1] f, M.toMap.sameFace_faceStep_iterate f i.1, hlab⟩

private lemma first_mem_inX_last_mem_inY_m {S_g : Society} {Z_g : Finset ℕ} {m : ℕ} (hm : 4 ≤ m)
    {st : DrawnIsolatedStrip S_g Z_g m (by omega)} (rect : RetainedRectData S_g Z_g m hm st)
    (hrail_path : ∀ k, (st.rails k).IsPathIn S_g.graph {v | v < S_g.graph.n} {e | e < S_g.graph.m})
    (hrail_disj : ∀ a b : Fin m, a ≠ b → Disjoint {v | v ∈ (st.rails a).verts} {v | v ∈ (st.rails b).verts})
    (hX'_sites : ∀ v ∈ st.X', v ∈ S_g.sites) (hY'_sites : ∀ v ∈ st.Y', v ∈ S_g.sites)
    (k : Fin m) (hk1 : 2 ≤ k.1) (hk2 : k.1 ≤ m - 3) :
    (st.rails k).first ∈ rect.inX ∧ (st.rails k).last ∈ rect.inY ∧ 2 ≤ (st.rails k).verts.length := by
  have hpos := List.length_pos_of_ne_nil (hrail_path k).1
  have hf_mem : (st.rails k).first ∈ (st.rails k).verts := by
    unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]; exact List.getElem_mem hpos
  have hl_mem : (st.rails k).last ∈ (st.rails k).verts := by
    unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
  have hf_X : (st.rails k).first ∈ st.X' := st.hX'_sub.subset (List.mem_ofFn.mpr ⟨k, rfl⟩)
  have hl_Y : (st.rails k).last ∈ st.Y' := st.hY'_sub.subset (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨k, rfl⟩))
  have hf_b := rect.hV_sites _ (rect.hrails_V k hk1 hk2 _ hf_mem) (hX'_sites _ hf_X)
  have hl_b := rect.hV_sites _ (rect.hrails_V k hk1 hk2 _ hl_mem) (hY'_sites _ hl_Y)
  have h1_ne : k ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
  have hR_ne : k ≠ ⟨m - 2, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
  have hmem1f : (st.rails ⟨1, by omega⟩).first ∈ (st.rails ⟨1, by omega⟩).verts := by
    have hp := List.length_pos_of_ne_nil (hrail_path ⟨1, by omega⟩).1
    unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hp]; exact List.getElem_mem hp
  have hmem1l : (st.rails ⟨1, by omega⟩).last ∈ (st.rails ⟨1, by omega⟩).verts := by
    have hp := List.length_pos_of_ne_nil (hrail_path ⟨1, by omega⟩).1
    unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
  have hmemRf : (st.rails ⟨m - 2, by omega⟩).first ∈ (st.rails ⟨m - 2, by omega⟩).verts := by
    have hp := List.length_pos_of_ne_nil (hrail_path ⟨m - 2, by omega⟩).1
    unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hp]; exact List.getElem_mem hp
  have hmemRl : (st.rails ⟨m - 2, by omega⟩).last ∈ (st.rails ⟨m - 2, by omega⟩).verts := by
    have hp := List.length_pos_of_ne_nil (hrail_path ⟨m - 2, by omega⟩).1
    unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
  have hf_inX : (st.rails k).first ∈ rect.inX := by
    simp only [List.mem_append, List.mem_singleton] at hf_b
    rcases hf_b with ((((h | h) | h) | h) | h) | h
    · exact (Set.disjoint_left.mp (hrail_disj k ⟨1, by omega⟩ h1_ne) hf_mem (h ▸ rect.hx1 ▸ hmem1f)).elim
    · exact h
    · exact (Set.disjoint_left.mp (hrail_disj k ⟨m - 2, by omega⟩ hR_ne) hf_mem (h ▸ rect.hxR ▸ hmemRf)).elim
    · exact (Set.disjoint_left.mp (hrail_disj k ⟨m - 2, by omega⟩ hR_ne) hf_mem (h ▸ rect.hyR ▸ hmemRl)).elim
    · exact (Set.disjoint_left.mp st.hXY'_disj hf_X (rect.hY_sub _ h)).elim
    · exact (Set.disjoint_left.mp (hrail_disj k ⟨1, by omega⟩ h1_ne) hf_mem (h ▸ rect.hy1 ▸ hmem1l)).elim
  have hl_inY : (st.rails k).last ∈ rect.inY := by
    simp only [List.mem_append, List.mem_singleton] at hl_b
    rcases hl_b with ((((h | h) | h) | h) | h) | h
    · exact (Set.disjoint_left.mp (hrail_disj k ⟨1, by omega⟩ h1_ne) hl_mem (h ▸ rect.hx1 ▸ hmem1f)).elim
    · exact (Set.disjoint_left.mp st.hXY'_disj (rect.hX_sub _ h) hl_Y).elim
    · exact (Set.disjoint_left.mp (hrail_disj k ⟨m - 2, by omega⟩ hR_ne) hl_mem (h ▸ rect.hxR ▸ hmemRf)).elim
    · exact (Set.disjoint_left.mp (hrail_disj k ⟨m - 2, by omega⟩ hR_ne) hl_mem (h ▸ rect.hyR ▸ hmemRl)).elim
    · exact h
    · exact (Set.disjoint_left.mp (hrail_disj k ⟨1, by omega⟩ h1_ne) hl_mem (h ▸ rect.hy1 ▸ hmem1l)).elim
  have hlen2 : 2 ≤ (st.rails k).verts.length := by
    have hfl_ne : (st.rails k).first ≠ (st.rails k).last := fun h => Set.disjoint_left.mp st.hXY'_disj hf_X (h ▸ hl_Y)
    by_contra hlt; have h1 : (st.rails k).verts.length = 1 := by omega
    apply hfl_ne; unfold Path.first Path.last
    rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega),
        List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    simp only [Option.getD_some]; congr 1; omega
  exact ⟨hf_inX, hl_inY, hlen2⟩

end Helpers

public section

/-- Bundled traced cycles `Γ1, Γ2` on `rbm.rb.M_ref` for a planar band (`AA^R`, Lemma 10.7). -/
structure TracedPlanarMixedCycles {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s n : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {g : Fin s} (hg_room : g.1 + 3 * n + 3 < s)
    (rc : RingCropData T hR arcChoice hN g)
    {Z_g : Finset ℕ} {st : DrawnIsolatedStrip rc.S_g Z_g (8 * n) (by omega)}
    (rect : RetainedRectData rc.S_g Z_g (8 * n) (by omega) st)
    (inG1 inG2 : List ℕ)
    (rbm : RefinedPlanarBandMixed T hR arcChoice hN g rc (by omega) rect inG1 inG2)
    (radX radY : Fin (8 * n) → Path) (bx by_ : Fin (8 * n) → ℕ)
    (hbx : ∀ k, bx k + 1 < (radX k).verts.length)
    (hby : ∀ k, by_ k + 1 < (radY k).verts.length)
    {g1 g2 : ℕ} (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path)
    (cyc : PlanarMixedCyclesOut T hR arcChoice hn hs hN hg_room rc radX radY bx by_ hbx hby
      st.rails (rc.emb.eEmb '' rect.E_rect) {v | v ∈ rect.inX.map rc.emb.vEmb}
      {v | v ∈ rect.inY.map rc.emb.vEmb} radG1 radG2) where
  Γ1 : Fin (3 * n + 2) → List (Fin rbm.rb.M_ref.F)
  Γ2 : Fin (3 * n + 2) → List (Fin rbm.rb.M_ref.F)
  hΓ_props : ∀ i : Fin (3 * n + 2),
    rbm.rb.M_ref.IsCycle (Γ1 i) ∧ rbm.rb.M_ref.IsCycle (Γ2 i) ∧
    (∀ c ∈ Γ1 i, ¬ rbm.rb.M_ref.SameFace rbm.rb.outer_ref c ∧ ¬ rbm.rb.M_ref.SameFace rbm.rb.f_open₁ c ∧ ¬ rbm.rb.M_ref.SameFace rbm.rb.f_open₂ c) ∧
    (∀ c ∈ Γ2 i, ¬ rbm.rb.M_ref.SameFace rbm.rb.outer_ref c ∧ ¬ rbm.rb.M_ref.SameFace rbm.rb.f_open₁ c ∧ ¬ rbm.rb.M_ref.SameFace rbm.rb.f_open₂ c) ∧
    (∀ c ∈ Γ1 i, (∃ v ∈ (cyc.D1 i).verts, rbm.rb.M_ref.lab c = some v) ∧ (∃ v ∈ (cyc.D1 i).verts, rbm.rb.M_ref.lab (rbm.rb.M_ref.t0 c) = some v)) ∧
    (∀ c ∈ Γ2 i, (∃ v ∈ (cyc.D2 i).verts, rbm.rb.M_ref.lab c = some v) ∧ (∃ v ∈ (cyc.D2 i).verts, rbm.rb.M_ref.lab (rbm.rb.M_ref.t0 c) = some v)) ∧
    (∀ v, (∃ c ∈ Γ1 i, rbm.rb.M_ref.lab c = some v) ↔ v ∈ (cyc.D1 i).verts ∧ rbm.rb.M_ref.IsNode v) ∧
    (∀ v, (∃ c ∈ Γ2 i, rbm.rb.M_ref.lab c = some v) ↔ v ∈ (cyc.D2 i).verts ∧ rbm.rb.M_ref.IsNode v)
  hΓ_len4 : ∀ i : Fin (3 * n + 2), 4 ≤ (Γ1 i).length ∧ 4 ≤ (Γ2 i).length
  hsep : ∀ i : Fin (3 * n + 2),
    rbm.rb.M_ref.SameFaceSide (Γ1 i) rbm.rb.outer_ref rbm.rb.f_open₂ ∧
    ¬ rbm.rb.M_ref.SameFaceSide (Γ1 i) rbm.rb.f_open₁ rbm.rb.outer_ref ∧
    rbm.rb.M_ref.SameFaceSide (Γ2 i) rbm.rb.outer_ref rbm.rb.f_open₁ ∧
    ¬ rbm.rb.M_ref.SameFaceSide (Γ2 i) rbm.rb.f_open₂ rbm.rb.outer_ref
  hnest : ∀ i j : Fin (3 * n + 2), i < j →
    (∀ z : Fin rbm.rb.M_ref.F, rbm.rb.M_ref.SameFaceSide (Γ1 i) z rbm.rb.f_open₁ → rbm.rb.M_ref.SameFaceSide (Γ1 j) z rbm.rb.f_open₁) ∧
    (∀ z : Fin rbm.rb.M_ref.F, rbm.rb.M_ref.SameFaceSide (Γ2 i) z rbm.rb.f_open₂ → rbm.rb.M_ref.SameFaceSide (Γ2 j) z rbm.rb.f_open₂)
  hmutual : ∀ i j : Fin (3 * n + 2),
    (∀ z : Fin rbm.rb.M_ref.F, rbm.rb.M_ref.SameFaceSide (Γ2 j) z rbm.rb.f_open₂ →
      rbm.rb.M_ref.SameFaceSide (Γ1 i) z rbm.rb.outer_ref ∧ ¬ rbm.rb.M_ref.SameFaceSide (Γ1 i) z rbm.rb.f_open₁) ∧
    (∀ z : Fin rbm.rb.M_ref.F, rbm.rb.M_ref.SameFaceSide (Γ1 i) z rbm.rb.f_open₁ →
      rbm.rb.M_ref.SameFaceSide (Γ2 j) z rbm.rb.outer_ref ∧ ¬ rbm.rb.M_ref.SameFaceSide (Γ2 j) z rbm.rb.f_open₂)
  hG_ord : ∀ i : Fin (3 * n + 2),
    (∀ w : Fin g1 → ℕ, (∀ j, w j ∈ ((radG1 j).subpath 0 (cyc.fg1 j)).verts ∧ w j ∈ (cyc.D1 i).verts ∧ rbm.rb.M_ref.IsNode (w j)) →
      (List.ofFn w).Sublist ((Γ1 i).map fun c => (rbm.rb.M_ref.lab c).getD 0)) ∧
    (∀ w : Fin g2 → ℕ, (∀ j, w j ∈ ((radG2 j).subpath 0 (cyc.fg2 j)).verts ∧ w j ∈ (cyc.D2 i).verts ∧ rbm.rb.M_ref.IsNode (w j)) →
      (List.ofFn w).reverse.Sublist ((Γ2 i).map fun c => (rbm.rb.M_ref.lab c).getD 0))
  hpieces : ∀ i : Fin (3 * n + 2),
    PieceChordMatch S.graph rbm.rb.M_ref rbm.rb.surfCells rbm.rb.surfRefs (cyc.D1 i) (Γ1 i) ∧
    PieceChordMatch S.graph rbm.rb.M_ref rbm.rb.surfCells rbm.rb.surfRefs (cyc.D2 i) (Γ2 i)

private theorem planar_cycle_len_ge_four_mixed {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s n : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {g : Fin s} (rc : RingCropData T hR arcChoice hN g)
    {Z_g : Finset ℕ} {st : DrawnIsolatedStrip rc.S_g Z_g (8 * n) (by omega)}
    (rect : RetainedRectData rc.S_g Z_g (8 * n) (by omega) st)
    (inG1 inG2 : List ℕ)
    (rb : RefinedPlanarBand T hR arcChoice hN g rc (by omega) rect inG1 inG2)
    (radX radY : Fin (8 * n) → Path)
    (hRadX_orth : ∀ k : Fin (8 * n), T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radX k))
    (hRadY_orth : ∀ k : Fin (8 * n), T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radY k))
    (bx by_ : Fin (8 * n) → ℕ)
    (hbx : ∀ k, bx k + 1 < (radX k).verts.length)
    (hby : ∀ k, by_ k + 1 < (radY k).verts.length)
    (tXR tYR tXM tYM tX0 tY0 tX1 tY1 : ℕ)
    (htXR : tXR ≤ bx ⟨8 * n - 2, by omega⟩) (htYR : tYR ≤ by_ ⟨8 * n - 2, by omega⟩)
    (htXM : tXM ≤ bx ⟨8 * n - 1, by omega⟩) (htYM : tYM ≤ by_ ⟨8 * n - 1, by omega⟩)
    (htX0 : tX0 ≤ bx ⟨0, by omega⟩) (htY0 : tY0 ≤ by_ ⟨0, by omega⟩)
    (htX1 : tX1 ≤ bx ⟨1, by omega⟩) (htY1 : tY1 ≤ by_ ⟨1, by omega⟩)
    (htXR_E : ∀ e ∈ ((radX ⟨8 * n - 2, by omega⟩).subpath 0 tXR).edges,
      e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect)
    (htYR_E : ∀ e ∈ ((radY ⟨8 * n - 2, by omega⟩).subpath 0 tYR).edges,
      e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect)
    (htXM_E : ∀ e ∈ ((radX ⟨8 * n - 1, by omega⟩).subpath 0 tXM).edges,
      e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect)
    (htYM_E : ∀ e ∈ ((radY ⟨8 * n - 1, by omega⟩).subpath 0 tYM).edges,
      e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect)
    (htX0_E : ∀ e ∈ ((radX ⟨0, by omega⟩).subpath 0 tX0).edges,
      e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect)
    (htY0_E : ∀ e ∈ ((radY ⟨0, by omega⟩).subpath 0 tY0).edges,
      e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect)
    (htX1_E : ∀ e ∈ ((radX ⟨1, by omega⟩).subpath 0 tX1).edges,
      e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect)
    (htY1_E : ∀ e ∈ ((radY ⟨1, by omega⟩).subpath 0 tY1).edges,
      e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect)
    (htXR_op1 : (radX ⟨8 * n - 2, by omega⟩).verts[tXR]'(by have := hbx ⟨8 * n - 2, by omega⟩; omega) = rc.emb.vEmb rect.xR ∨
      (radX ⟨8 * n - 2, by omega⟩).verts[tXR]'(by have := hbx ⟨8 * n - 2, by omega⟩; omega) ∈ inG1)
    (htYR_op1 : (radY ⟨8 * n - 2, by omega⟩).verts[tYR]'(by have := hby ⟨8 * n - 2, by omega⟩; omega) = rc.emb.vEmb rect.yR ∨
      (radY ⟨8 * n - 2, by omega⟩).verts[tYR]'(by have := hby ⟨8 * n - 2, by omega⟩; omega) ∈ inG1)
    (htXM_op1 : (radX ⟨8 * n - 1, by omega⟩).verts[tXM]'(by have := hbx ⟨8 * n - 1, by omega⟩; omega) ∈ inG1)
    (htYM_op1 : (radY ⟨8 * n - 1, by omega⟩).verts[tYM]'(by have := hby ⟨8 * n - 1, by omega⟩; omega) ∈ inG1)
    (htX0_op2 : (radX ⟨0, by omega⟩).verts[tX0]'(by have := hbx ⟨0, by omega⟩; omega) ∈ inG2)
    (htY0_op2 : (radY ⟨0, by omega⟩).verts[tY0]'(by have := hby ⟨0, by omega⟩; omega) ∈ inG2)
    (htX1_op2 : (radX ⟨1, by omega⟩).verts[tX1]'(by have := hbx ⟨1, by omega⟩; omega) = rc.emb.vEmb rect.x1 ∨
      (radX ⟨1, by omega⟩).verts[tX1]'(by have := hbx ⟨1, by omega⟩; omega) ∈ inG2)
    (htY1_op2 : (radY ⟨1, by omega⟩).verts[tY1]'(by have := hby ⟨1, by omega⟩; omega) = rc.emb.vEmb rect.y1 ∨
      (radY ⟨1, by omega⟩).verts[tY1]'(by have := hby ⟨1, by omega⟩; omega) ∈ inG2)
    (hXY_disj : ∀ (b₁ b₂ : Bool) (k₁ k₂ : Fin (8 * n)), (b₁, k₁) ≠ (b₂, k₂) →
      Disjoint {v | v ∈ (if b₁ then radX k₁ else radY k₁).verts}
        {v | v ∈ (if b₂ then radX k₂ else radY k₂).verts})
    {Γ : List (Fin rb.M_ref.F)} (hΓ_cyc : rb.M_ref.IsCycle Γ)
    (hΓ_lab : ∀ c ∈ Γ, ∃ v, rb.M_ref.lab c = some v)
    (f_open : Fin rb.M_ref.F)
    (hf_eq : f_open = rb.f_open₁ ∨ f_open = rb.f_open₂)
    (hsep : ¬ rb.M_ref.SameFaceSide Γ rb.outer_ref f_open) :
    4 ≤ Γ.length := by
  have hcells_edges : ∀ c ∈ rb.surfCells, ∀ e ∈ c.edges,
      ∃ h : e < S.graph.m, (S.graph.edge ⟨e, h⟩).1 ∈ c.verts ∧ (S.graph.edge ⟨e, h⟩).2 ∈ c.verts :=
    fun c hc e he => let ⟨hlt, _, h1, h2⟩ := rb.hcells_edges c hc e he; ⟨hlt, h1, h2⟩
  have hcells_edisj : ∀ k₁ k₂ : Fin rb.surfCells.length, k₁ ≠ k₂ → ∀ e,
      e ∈ rb.surfCells[k₁].edges → e ∉ rb.surfCells[k₂].edges := fun k₁ k₂ hne e h1 h2 => by
    obtain ⟨_, he_or, _, _⟩ := rb.hcells_edges _ (List.getElem_mem k₁.2) e h1
    obtain ⟨k, _, huniq⟩ := rb.hcells_cov e he_or
    exact hne ((huniq k₁ h1).trans (huniq k₂ h2).symm)
  have mkP : ∀ (b : Bool) (k : Fin (8 * n)) (t : ℕ) (ht : t < (if b then radX k else radY k).verts.length),
      (∀ e ∈ ((if b then radX k else radY k).subpath 0 t).edges,
        e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect) →
      let P := (if b then radX k else radY k).subpath 0 t
      P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      (∀ e ∈ P.edges, ∃ i : Fin rb.surfCells.length, e ∈ rb.surfCells[i].edges) ∧
      (∃ z, rb.M_ref.SameFace rb.outer_ref z ∧ rb.M_ref.lab z = some P.first) ∧
      P.last = (if b then radX k else radY k).verts[t]'ht ∧
      (∀ v ∈ P.verts, v ∈ (if b then radX k else radY k).verts) := by
    intro b k t ht htE
    have horth : T.IsOrthogonal arcChoice hs
        (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (if b then radX k else radY k) := by
      cases b; exact hRadY_orth k; exact hRadX_orth k
    have hP := Path.subpath_isPathIn horth.1.1 (Nat.zero_le t) ht
    have hcov : ∀ e ∈ ((if b then radX k else radY k).subpath 0 t).edges, ∃ i : Fin rb.surfCells.length, e ∈ rb.surfCells[i].edges := fun e he =>
      let ⟨i, hi, _⟩ := rb.hcells_cov e (htE e he); ⟨i, hi⟩
    have hf : ((if b then radX k else radY k).subpath 0 t).first = (if b then radX k else radY k).first := by
      rw [Path.subpath_first (Nat.zero_le t) ht]
      have hp := List.length_pos_of_ne_nil horth.1.1.1
      unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hp]; rfl
    obtain ⟨z, hzf, hlz⟩ := flag_of_appearsAround_m rb.houter horth.1.2.1
    exact ⟨hP, hcov, ⟨z, hzf, hlz.trans (congrArg some hf.symm)⟩, Path.subpath_last (Nat.zero_le t) ht,
      fun v hv => let ⟨q, _, _, hq, heq⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le t) ht v).mp hv
        heq ▸ List.getElem_mem hq⟩
  have hlen_of_four : ∀ (kA kB : Fin (8 * n)), kA ≠ kB →
      ∀ (tXA tYA tXB tYB : ℕ)
        (hXA : tXA < (radX kA).verts.length) (hYA : tYA < (radY kA).verts.length)
        (hXB : tXB < (radX kB).verts.length) (hYB : tYB < (radY kB).verts.length),
      (∀ e ∈ ((radX kA).subpath 0 tXA).edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect) →
      (∀ e ∈ ((radY kA).subpath 0 tYA).edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect) →
      (∀ e ∈ ((radX kB).subpath 0 tXB).edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect) →
      (∀ e ∈ ((radY kB).subpath 0 tYB).edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect) →
      (∃ z, rb.M_ref.SameFace f_open z ∧ rb.M_ref.lab z = some ((radX kA).verts[tXA]'hXA)) →
      (∃ z, rb.M_ref.SameFace f_open z ∧ rb.M_ref.lab z = some ((radY kA).verts[tYA]'hYA)) →
      (∃ z, rb.M_ref.SameFace f_open z ∧ rb.M_ref.lab z = some ((radX kB).verts[tXB]'hXB)) →
      (∃ z, rb.M_ref.SameFace f_open z ∧ rb.M_ref.lab z = some ((radY kB).verts[tYB]'hYB)) →
      4 ≤ Γ.length := by
    intro kA kB hkAB tXA tYA tXB tYB hXA hYA hXB hYB eXA eYA eXB eYB hzXA hzYA hzXB hzYB
    let key : Fin 4 → Bool × Fin (8 * n) := fun a =>
      match a with | ⟨0, _⟩ => (true, kA) | ⟨1, _⟩ => (false, kA) | ⟨2, _⟩ => (true, kB) | ⟨3, _⟩ => (false, kB)
    have hkey_inj : Function.Injective key := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ h
      match a, b with
      | 0, 0 | 1, 1 | 2, 2 | 3, 3 => rfl
      | 0, 1 | 1, 0 | 0, 3 | 3, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 2 => exact Bool.noConfusion (Prod.mk.inj h).1
      | 0, 2 | 1, 3 => exact (hkAB (Prod.mk.inj h).2).elim
      | 2, 0 | 3, 1 => exact (hkAB (Prod.mk.inj h).2.symm).elim
    let tOf : Fin 4 → ℕ := fun a =>
      match a with | ⟨0, _⟩ => tXA | ⟨1, _⟩ => tYA | ⟨2, _⟩ => tXB | ⟨3, _⟩ => tYB
    let Ps : Fin 4 → Path := fun a => (if (key a).1 then radX (key a).2 else radY (key a).2).subpath 0 (tOf a)
    have hXA' := mkP true kA tXA hXA eXA
    have hYA' := mkP false kA tYA hYA eYA
    have hXB' := mkP true kB tXB hXB eXB
    have hYB' := mkP false kB tYB hYB eYB
    refine cycle_length_ge_of_disj_paths rb.hvalid rb.surfRefs hcells_edges hcells_edisj
      rb.hcells_node_port rb.hcells_shared rb.hchords_disj hΓ_cyc hΓ_lab hsep Ps ?_ ?_ ?_ ?_
    · rintro ⟨a, ha⟩; match a with | 0 => exact hXA'.1 | 1 => exact hYA'.1 | 2 => exact hXB'.1 | 3 => exact hYB'.1
    · rintro ⟨a, ha⟩; match a with | 0 => exact hXA'.2.1 | 1 => exact hYA'.2.1 | 2 => exact hXB'.2.1 | 3 => exact hYB'.2.1
    · intro a b hab
      have hv_sub : ∀ c : Fin 4, ∀ v ∈ (Ps c).verts, v ∈ (if (key c).1 then radX (key c).2 else radY (key c).2).verts := by
        rintro ⟨c, hc⟩; match c with
        | 0 => exact hXA'.2.2.2.2 | 1 => exact hYA'.2.2.2.2
        | 2 => exact hXB'.2.2.2.2 | 3 => exact hYB'.2.2.2.2
      rw [Set.disjoint_left]; intro v hva hvb
      exact Set.disjoint_left.mp (hXY_disj (key a).1 (key b).1 (key a).2 (key b).2 (fun h => hab (hkey_inj h))) (hv_sub a v hva) (hv_sub b v hvb)
    · rintro ⟨a, ha⟩
      match a with
      | 0 => obtain ⟨z, hz, hlz⟩ := hzXA; exact ⟨hXA'.2.2.1, z, hz, hlz.trans (congrArg some hXA'.2.2.2.1.symm)⟩
      | 1 => obtain ⟨z, hz, hlz⟩ := hzYA; exact ⟨hYA'.2.2.1, z, hz, hlz.trans (congrArg some hYA'.2.2.2.1.symm)⟩
      | 2 => obtain ⟨z, hz, hlz⟩ := hzXB; exact ⟨hXB'.2.2.1, z, hz, hlz.trans (congrArg some hXB'.2.2.2.1.symm)⟩
      | 3 => obtain ⟨z, hz, hlz⟩ := hzYB; exact ⟨hYB'.2.2.1, z, hz, hlz.trans (congrArg some hYB'.2.2.2.1.symm)⟩
  rcases hf_eq with rfl | rfl
  · let k2 : Fin (8 * n) := ⟨8 * n - 2, by omega⟩
    let k1 : Fin (8 * n) := ⟨8 * n - 1, by omega⟩
    refine hlen_of_four k2 k1 (fun h => by have := congrArg Fin.val h; dsimp only [k1, k2] at this; omega)
      tXR tYR tXM tYM
      (by have := hbx k2; dsimp only [k2] at *; omega) (by have := hby k2; dsimp only [k2] at *; omega)
      (by have := hbx k1; dsimp only [k1] at *; omega) (by have := hby k1; dsimp only [k1] at *; omega)
      htXR_E htYR_E htXM_E htYM_E ?_ ?_ ?_ ?_
    · rcases htXR_op1 with heq | hmem
      · rw [heq]; exact flag_of_faceLabs (f := rb.f_open₁) (v := rc.emb.vEmb rect.xR) (by rw [rb.hlop1]; simp)
      · exact flag_of_faceLabs (f := rb.f_open₁) (by rw [rb.hlop1]; simp only [List.map_append, List.mem_append, List.mem_map, List.mem_reverse]; exact Or.inr ⟨_, hmem, rfl⟩)
    · rcases htYR_op1 with heq | hmem
      · rw [heq]; exact flag_of_faceLabs (f := rb.f_open₁) (v := rc.emb.vEmb rect.yR) (by rw [rb.hlop1]; simp)
      · exact flag_of_faceLabs (f := rb.f_open₁) (by rw [rb.hlop1]; simp only [List.map_append, List.mem_append, List.mem_map, List.mem_reverse]; exact Or.inr ⟨_, hmem, rfl⟩)
    · exact flag_of_faceLabs (f := rb.f_open₁) (by rw [rb.hlop1]; simp only [List.map_append, List.mem_append, List.mem_map, List.mem_reverse]; exact Or.inr ⟨_, htXM_op1, rfl⟩)
    · exact flag_of_faceLabs (f := rb.f_open₁) (by rw [rb.hlop1]; simp only [List.map_append, List.mem_append, List.mem_map, List.mem_reverse]; exact Or.inr ⟨_, htYM_op1, rfl⟩)
  · let k0 : Fin (8 * n) := ⟨0, by omega⟩
    let k1 : Fin (8 * n) := ⟨1, by omega⟩
    refine hlen_of_four k0 k1 (fun h => by have := congrArg Fin.val h; dsimp only [k0, k1] at this; omega)
      tX0 tY0 tX1 tY1
      (by have := hbx k0; dsimp only [k0] at *; omega) (by have := hby k0; dsimp only [k0] at *; omega)
      (by have := hbx k1; dsimp only [k1] at *; omega) (by have := hby k1; dsimp only [k1] at *; omega)
      htX0_E htY0_E htX1_E htY1_E ?_ ?_ ?_ ?_
    · exact flag_of_faceLabs (f := rb.f_open₂) (by rw [rb.hlop2]; simp only [List.map_append, List.mem_append, List.mem_map, List.mem_reverse]; exact Or.inr ⟨_, htX0_op2, rfl⟩)
    · exact flag_of_faceLabs (f := rb.f_open₂) (by rw [rb.hlop2]; simp only [List.map_append, List.mem_append, List.mem_map, List.mem_reverse]; exact Or.inr ⟨_, htY0_op2, rfl⟩)
    · rcases htX1_op2 with heq | hmem
      · rw [heq]; exact flag_of_faceLabs (f := rb.f_open₂) (v := rc.emb.vEmb rect.x1) (by rw [rb.hlop2]; simp)
      · exact flag_of_faceLabs (f := rb.f_open₂) (by rw [rb.hlop2]; simp only [List.map_append, List.mem_append, List.mem_map, List.mem_reverse]; exact Or.inr ⟨_, hmem, rfl⟩)
    · rcases htY1_op2 with heq | hmem
      · rw [heq]; exact flag_of_faceLabs (f := rb.f_open₂) (v := rc.emb.vEmb rect.y1) (by rw [rb.hlop2]; simp)
      · exact flag_of_faceLabs (f := rb.f_open₂) (by rw [rb.hlop2]; simp only [List.map_append, List.mem_append, List.mem_map, List.mem_reverse]; exact Or.inr ⟨_, hmem, rfl⟩)

/-- Traces all `3n + 2` pairs of nested mixed-edge face cycles `(cyc.D1 i, cyc.D2 i)` on
`rbm.rb.M_ref` via `rbm.traceMixedBandCycle`, proving separation, strict nesting, mutual
disjointness, gap order, `4 ≤ length`, and `PieceChordMatch`. -/
theorem tracePlanarFaceCycles_mixed {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s n : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {g : Fin s} (hg_room : g.1 + 3 * n + 3 < s)
    (rc : RingCropData T hR arcChoice hN g)
    {Z_g : Finset ℕ} {st : DrawnIsolatedStrip rc.S_g Z_g (8 * n) (by omega)}
    (rect : RetainedRectData rc.S_g Z_g (8 * n) (by omega) st)
    (inG1 inG2 : List ℕ)
    (rbm : RefinedPlanarBandMixed T hR arcChoice hN g rc (by omega) rect inG1 inG2)
    (radX radY : Fin (8 * n) → Path)
    (hRadX_orth : ∀ k : Fin (8 * n), T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radX k))
    (hRadY_orth : ∀ k : Fin (8 * n), T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radY k))
    (bx by_ : Fin (8 * n) → ℕ)
    (hbx : ∀ k, bx k + 1 < (radX k).verts.length)
    (hby : ∀ k, by_ k + 1 < (radY k).verts.length)
    (hbx_Ω : ∀ k, (radX k).verts[bx k]'(Nat.lt_of_succ_lt (hbx k)) ∈ rc.Ω_g)
    (hby_Ω : ∀ k, (radY k).verts[by_ k]'(Nat.lt_of_succ_lt (hby k)) ∈ rc.Ω_g)
    (hbx_E : ∀ k : Fin (8 * n), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
      ∀ e ∈ ((radX k).subpath 0 (bx k)).edges,
        e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect)
    (tXR tYR tXM tYM tX0 tY0 tX1 tY1 : ℕ)
    (htXR : tXR ≤ bx ⟨8 * n - 2, by omega⟩) (htYR : tYR ≤ by_ ⟨8 * n - 2, by omega⟩)
    (htXM : tXM ≤ bx ⟨8 * n - 1, by omega⟩) (htYM : tYM ≤ by_ ⟨8 * n - 1, by omega⟩)
    (htX0 : tX0 ≤ bx ⟨0, by omega⟩) (htY0 : tY0 ≤ by_ ⟨0, by omega⟩)
    (htX1 : tX1 ≤ bx ⟨1, by omega⟩) (htY1 : tY1 ≤ by_ ⟨1, by omega⟩)
    (htXR_E : ∀ e ∈ ((radX ⟨8 * n - 2, by omega⟩).subpath 0 tXR).edges,
      e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect)
    (htYR_E : ∀ e ∈ ((radY ⟨8 * n - 2, by omega⟩).subpath 0 tYR).edges,
      e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect)
    (htXM_E : ∀ e ∈ ((radX ⟨8 * n - 1, by omega⟩).subpath 0 tXM).edges,
      e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect)
    (htYM_E : ∀ e ∈ ((radY ⟨8 * n - 1, by omega⟩).subpath 0 tYM).edges,
      e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect)
    (htX0_E : ∀ e ∈ ((radX ⟨0, by omega⟩).subpath 0 tX0).edges,
      e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect)
    (htY0_E : ∀ e ∈ ((radY ⟨0, by omega⟩).subpath 0 tY0).edges,
      e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect)
    (htX1_E : ∀ e ∈ ((radX ⟨1, by omega⟩).subpath 0 tX1).edges,
      e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect)
    (htY1_E : ∀ e ∈ ((radY ⟨1, by omega⟩).subpath 0 tY1).edges,
      e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect)
    (htXR_op1 : (radX ⟨8 * n - 2, by omega⟩).verts[tXR]'(by have := hbx ⟨8 * n - 2, by omega⟩; omega) = rc.emb.vEmb rect.xR ∨
      (radX ⟨8 * n - 2, by omega⟩).verts[tXR]'(by have := hbx ⟨8 * n - 2, by omega⟩; omega) ∈ inG1)
    (htYR_op1 : (radY ⟨8 * n - 2, by omega⟩).verts[tYR]'(by have := hby ⟨8 * n - 2, by omega⟩; omega) = rc.emb.vEmb rect.yR ∨
      (radY ⟨8 * n - 2, by omega⟩).verts[tYR]'(by have := hby ⟨8 * n - 2, by omega⟩; omega) ∈ inG1)
    (htXM_op1 : (radX ⟨8 * n - 1, by omega⟩).verts[tXM]'(by have := hbx ⟨8 * n - 1, by omega⟩; omega) ∈ inG1)
    (htYM_op1 : (radY ⟨8 * n - 1, by omega⟩).verts[tYM]'(by have := hby ⟨8 * n - 1, by omega⟩; omega) ∈ inG1)
    (htX0_op2 : (radX ⟨0, by omega⟩).verts[tX0]'(by have := hbx ⟨0, by omega⟩; omega) ∈ inG2)
    (htY0_op2 : (radY ⟨0, by omega⟩).verts[tY0]'(by have := hby ⟨0, by omega⟩; omega) ∈ inG2)
    (htX1_op2 : (radX ⟨1, by omega⟩).verts[tX1]'(by have := hbx ⟨1, by omega⟩; omega) = rc.emb.vEmb rect.x1 ∨
      (radX ⟨1, by omega⟩).verts[tX1]'(by have := hbx ⟨1, by omega⟩; omega) ∈ inG2)
    (htY1_op2 : (radY ⟨1, by omega⟩).verts[tY1]'(by have := hby ⟨1, by omega⟩; omega) = rc.emb.vEmb rect.y1 ∨
      (radY ⟨1, by omega⟩).verts[tY1]'(by have := hby ⟨1, by omega⟩; omega) ∈ inG2)
    (hXY_disj : ∀ (b₁ b₂ : Bool) (k₁ k₂ : Fin (8 * n)), (b₁, k₁) ≠ (b₂, k₂) →
      Disjoint {v | v ∈ (if b₁ then radX k₁ else radY k₁).verts}
        {v | v ∈ (if b₂ then radX k₂ else radY k₂).verts})
    (hrailSub_path : ∀ k, (st.rails k).IsPathIn rc.S_g.graph {v | v < rc.S_g.graph.n} {e | e < rc.S_g.graph.m})
    (hrailSub_first : ∀ k, rc.emb.vEmb (st.rails k).first = (radX k).verts[bx k]'(Nat.lt_of_succ_lt (hbx k)))
    (hrailSub_last : ∀ k, rc.emb.vEmb (st.rails k).last = (radY k).verts[by_ k]'(Nat.lt_of_succ_lt (hby k)))
    (hrailSub_disj : ∀ a b : Fin (8 * n), a ≠ b → Disjoint {v | v ∈ (st.rails a).verts} {v | v ∈ (st.rails b).verts})
    (hX'_sites : ∀ v ∈ st.X', v ∈ rc.S_g.sites)
    (hY'_sites : ∀ v ∈ st.Y', v ∈ rc.S_g.sites)
    {g1 g2 : ℕ} (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path)
    (cyc : PlanarMixedCyclesOut T hR arcChoice hn hs hN hg_room rc radX radY bx by_ hbx hby
      st.rails (rc.emb.eEmb '' rect.E_rect) {v | v ∈ rect.inX.map rc.emb.vEmb}
      {v | v ∈ rect.inY.map rc.emb.vEmb} radG1 radG2) :
    Nonempty (TracedPlanarMixedCycles T hR arcChoice hn hs hN hg_room rc rect inG1 inG2 rbm
      radX radY bx by_ hbx hby radG1 radG2 cyc) := by
  classical
  let rb := rbm.rb
  have hΓg_cyc : T.map.IsCycle rc.Γ_g :=
    rc.hΓ_eq ▸ T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g))
  have hΓg_sep : T.SeparatesCenter rc.Γ_g := fun h =>
    hN.separates g ((T.posTrace_sameFaceSide_iff _ _ _).mp (rc.hΓ_eq ▸ h))
  obtain ⟨hI_sub, _, _, _, _, _, _, _, _⟩ := T.inner_outer_partition hR hCyl arcChoice hΓg_cyc hΓg_sep
  have hpush_G : ∀ k : Fin (8 * n), (rc.emb.pushPath (st.rails k)).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} := fun k =>
    let hp := rc.emb.pushPath_isPathIn (hrailSub_path k)
    ⟨hp.1, hp.2.1, hp.2.2.1, fun v hv => hI_sub.1 v (hp.2.2.2.1 v hv),
      fun q => let ⟨hlt, _, hJ⟩ := hp.2.2.2.2 q; ⟨hlt, hlt, hJ⟩⟩
  have hpush_f : ∀ k : Fin (8 * n), (rc.emb.pushPath (st.rails k)).first = rc.emb.vEmb (st.rails k).first := fun k => by
    cases h : (st.rails k).verts with | nil => exact ((hrailSub_path k).1 h).elim | cons x xs => simp [SocietyEmbed.pushPath, Path.first, h]
  have hpush_l : ∀ k : Fin (8 * n), (rc.emb.pushPath (st.rails k)).last = rc.emb.vEmb (st.rails k).last := fun k => by
    have hp := List.length_pos_of_ne_nil (hrailSub_path k).1
    unfold Path.last
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp [SocietyEmbed.pushPath]; omega),
        List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega : (st.rails k).verts.length - 1 < (st.rails k).verts.length)]
    simp [SocietyEmbed.pushPath]
  have hrail_Erect : ∀ k : Fin (8 * n), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
      ∀ e ∈ (rc.emb.pushPath (st.rails k)).edges, e ∈ rc.emb.eEmb '' rect.E_rect := fun k h1 h2 e he => by
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    exact ⟨e0, rect.hrails_E k h1 h2 e0 he0, rfl⟩
  have hΩg_node : ∀ v ∈ rc.Ω_g, rb.M_ref.IsNode v := fun v hv => by
    rw [rb.hnodes]; left
    have hm : some v ∈ rc.M_out.faceLabs rc.hole_out := by rw [rc.hM_out_hole_labs]; exact List.mem_map_of_mem hv
    simp only [NodeMap.faceLabs, List.mem_map] at hm; obtain ⟨z, _, hz⟩ := hm; exact ⟨z, hz⟩
  have hsub_of_sub_nd : ∀ {A B L : List ℕ}, A.Sublist L → B.Sublist L → L.Nodup → (∀ x ∈ A, x ∈ B) → A.Sublist B := by
    intro A B L hAL hBL hnd hsub
    induction L generalizing A B with
    | nil => cases hAL; exact List.nil_sublist B
    | cons a l ih =>
      obtain ⟨ha_not, hnd'⟩ := List.nodup_cons.mp hnd
      cases hAL with
      | cons _ hAL' =>
        cases hBL with
        | cons _ hBL' => exact ih hAL' hBL' hnd' hsub
        | cons_cons _ hBL' => exact List.Sublist.cons a (ih hAL' hBL' hnd' fun x hx =>
            (List.mem_cons.mp (hsub x hx)).resolve_left fun hxa => ha_not (hxa ▸ hAL'.subset hx))
      | cons_cons _ hAL' =>
        cases hBL with
        | cons _ hBL' => exact (ha_not (hBL'.subset (hsub a List.mem_cons_self))).elim
        | cons_cons _ hBL' => exact List.Sublist.cons_cons a (ih hAL' hBL' hnd' fun x hx =>
            (List.mem_cons.mp (hsub x (List.mem_cons_of_mem a hx))).resolve_left fun hxa => ha_not (hxa ▸ hAL'.subset hx))
  have htrace1 : ∀ i : Fin (3 * n + 2), ∃ (Γ : List (Fin rb.M_ref.F)) (col : Fin rb.M_ref.F → Bool),
      rb.M_ref.IsCycle Γ ∧
      (∀ c ∈ Γ, ¬ rb.M_ref.SameFace rb.outer_ref c ∧ ¬ rb.M_ref.SameFace rb.f_open₁ c ∧ ¬ rb.M_ref.SameFace rb.f_open₂ c) ∧
      (∀ c ∈ Γ, (∃ v ∈ (cyc.D1 i).verts, rb.M_ref.lab c = some v) ∧ (∃ v ∈ (cyc.D1 i).verts, rb.M_ref.lab (rb.M_ref.t0 c) = some v)) ∧
      (∀ v, (∃ c ∈ Γ, rb.M_ref.lab c = some v) ↔ v ∈ (cyc.D1 i).verts ∧ rb.M_ref.IsNode v) ∧
      col rb.f_open₁ = true ∧ col rb.f_open₂ = false ∧
      (∀ a b : Fin rb.M_ref.F, rb.M_ref.SameFaceSide Γ a b → col a = col b) ∧
      (∀ w : Fin g1 → ℕ, (∀ j, w j ∈ ((radG1 j).subpath 0 (cyc.fg1 j)).verts ∧ w j ∈ (cyc.D1 i).verts ∧ rb.M_ref.IsNode (w j)) →
        (List.ofFn w).Sublist (Γ.map fun c => (rb.M_ref.lab c).getD 0)) ∧
      PieceChordMatch S.graph rb.M_ref rb.surfCells rb.surfRefs (cyc.D1 i) Γ := by
    intro i
    let kR : Fin (8 * n) := ⟨8 * n - 3 - i.1, by omega⟩
    have hkR1 : 2 ≤ kR.1 := by dsimp [kR]; have := i.2; omega
    have hkR2 : kR.1 ≤ 8 * n - 3 := by dsimp [kR]; omega
    obtain ⟨hf_inX, hl_inY, hlen2⟩ := first_mem_inX_last_mem_inY_m (by omega) rect hrailSub_path hrailSub_disj hX'_sites hY'_sites kR hkR1 hkR2
    obtain ⟨pX_i, hpX_lt, hpX_eq⟩ := List.mem_iff_getElem.mp hf_inX
    obtain ⟨pY_i, hpY_lt, hpY_eq⟩ := List.mem_iff_getElem.mp hl_inY
    obtain ⟨hP1_G, hP1_len2, hP1_E, hP1_f, hP1_l, hD1_v, hD1_e, hP1_int, hw1_sub, ⟨tO, htO_E, htO_pre, htO_post⟩⟩ := cyc.hPout1 i
    obtain ⟨Γ, col, hcyc, hoff, hV, hnode, hc1, hc2, hcol, ⟨nds₁, hnds₁_sub, hnds₁_iff, hnds₁_sub_Γ⟩, hseg_o, hseg_r⟩ :=
      rbm.traceMixedBandCycle ⟨pX_i, hpX_lt⟩ ⟨pY_i, hpY_lt⟩ hP1_G hP1_len2 hP1_E
        (hP1_f.trans ((hrailSub_first kR).symm.trans (congrArg rc.emb.vEmb hpX_eq.symm)))
        (hP1_l.trans ((hrailSub_last kR).symm.trans (congrArg rc.emb.vEmb hpY_eq.symm)))
        tO htO_E (fun t ht hvΩ => htO_pre t.1 ht t.2 hvΩ) (fun t ht hvΩ => htO_post t.1 ht t.2 hvΩ)
        (hpush_G kR) (by simp [SocietyEmbed.pushPath, hlen2]) (hrail_Erect kR hkR1 hkR2)
        ((hpush_f kR).trans (congrArg rc.emb.vEmb hpX_eq.symm))
        ((hpush_l kR).trans (congrArg rc.emb.vEmb hpY_eq.symm))
        (fun v hv1 hv2 => (hP1_int v hv1 hv2).imp
          (fun h => h.trans (hP1_f.trans ((hrailSub_first kR).symm.trans (congrArg rc.emb.vEmb hpX_eq.symm))))
          (fun h => h.trans (hP1_l.trans ((hrailSub_last kR).symm.trans (congrArg rc.emb.vEmb hpY_eq.symm)))))
    refine ⟨Γ, col, hcyc, hoff,
      fun c hc => ⟨let ⟨v, hv, hl⟩ := (hV c hc).1; ⟨v, (hD1_v v).mpr hv, hl⟩,
                   let ⟨v, hv, hl⟩ := (hV c hc).2; ⟨v, (hD1_v v).mpr hv, hl⟩⟩,
      fun v => (hnode v).trans (and_congr_left fun _ => (hD1_v v).symm),
      hc1, hc2, hcol,
      fun w hw => (hsub_of_sub_nd (hw1_sub w fun j => ⟨(hw j).1, (hw j).2.1⟩) hnds₁_sub hP1_G.2.1 fun v hv => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
        exact (hnds₁_iff _).mpr ⟨(hw1_sub w fun j' => ⟨(hw j').1, (hw j').2.1⟩).subset hv, (hw j).2.2⟩).trans hnds₁_sub_Γ,
      fun e he => ?_⟩
    rcases (hD1_e e).mp he with he1 | he2
    · exact ⟨cyc.Pout1 i, hP1_G, he1, fun v hv => (hD1_v v).mpr (Or.inl hv), fun e' he' => (hD1_e e').mpr (Or.inl he'),
        hΩg_node _ (hP1_f.symm ▸ hbx_Ω kR), hΩg_node _ (hP1_l.symm ▸ hby_Ω kR), hseg_o⟩
    · exact ⟨rc.emb.pushPath (st.rails kR), hpush_G kR, he2, fun v hv => (hD1_v v).mpr (Or.inr hv),
        fun e' he' => (hD1_e e').mpr (Or.inr he'),
        hΩg_node _ (((hpush_f kR).trans (hrailSub_first kR)).symm ▸ hbx_Ω kR),
        hΩg_node _ (((hpush_l kR).trans (hrailSub_last kR)).symm ▸ hby_Ω kR), hseg_r⟩
  have htrace2 : ∀ i : Fin (3 * n + 2), ∃ (Γ : List (Fin rb.M_ref.F)) (col : Fin rb.M_ref.F → Bool),
      rb.M_ref.IsCycle Γ ∧
      (∀ c ∈ Γ, ¬ rb.M_ref.SameFace rb.outer_ref c ∧ ¬ rb.M_ref.SameFace rb.f_open₁ c ∧ ¬ rb.M_ref.SameFace rb.f_open₂ c) ∧
      (∀ c ∈ Γ, (∃ v ∈ (cyc.D2 i).verts, rb.M_ref.lab c = some v) ∧ (∃ v ∈ (cyc.D2 i).verts, rb.M_ref.lab (rb.M_ref.t0 c) = some v)) ∧
      (∀ v, (∃ c ∈ Γ, rb.M_ref.lab c = some v) ↔ v ∈ (cyc.D2 i).verts ∧ rb.M_ref.IsNode v) ∧
      col rb.f_open₁ = true ∧ col rb.f_open₂ = false ∧
      (∀ a b : Fin rb.M_ref.F, rb.M_ref.SameFaceSide Γ a b → col a = col b) ∧
      (∀ w : Fin g2 → ℕ, (∀ j, w j ∈ ((radG2 j).subpath 0 (cyc.fg2 j)).verts ∧ w j ∈ (cyc.D2 i).verts ∧ rb.M_ref.IsNode (w j)) →
        (List.ofFn w).reverse.Sublist (Γ.map fun c => (rb.M_ref.lab c).getD 0)) ∧
      PieceChordMatch S.graph rb.M_ref rb.surfCells rb.surfRefs (cyc.D2 i) Γ := by
    intro i
    let kL : Fin (8 * n) := ⟨2 + i.1, by omega⟩
    have hkL1 : 2 ≤ kL.1 := by dsimp [kL]; omega
    have hkL2 : kL.1 ≤ 8 * n - 3 := by dsimp [kL]; have := i.2; omega
    obtain ⟨hf_inX, hl_inY, hlen2⟩ := first_mem_inX_last_mem_inY_m (by omega) rect hrailSub_path hrailSub_disj hX'_sites hY'_sites kL hkL1 hkL2
    obtain ⟨pX_i, hpX_lt, hpX_eq⟩ := List.mem_iff_getElem.mp hf_inX
    obtain ⟨pY_i, hpY_lt, hpY_eq⟩ := List.mem_iff_getElem.mp hl_inY
    obtain ⟨hP2_G, hP2_len2, hP2_E, hP2_f, hP2_l, hD2_v, hD2_e, hP2_int, hw2_sub, ⟨tO, htO_E, htO_pre, htO_post⟩⟩ := cyc.hPout2 i
    obtain ⟨Γ, col, hcyc, hoff, hV, hnode, hc1, hc2, hcol, ⟨nds₁, hnds₁_sub, hnds₁_iff, hnds₁_sub_Γ⟩, hseg_o, hseg_r⟩ :=
      rbm.traceMixedBandCycle ⟨pX_i, hpX_lt⟩ ⟨pY_i, hpY_lt⟩ hP2_G hP2_len2 hP2_E
        (hP2_f.trans ((hrailSub_first kL).symm.trans (congrArg rc.emb.vEmb hpX_eq.symm)))
        (hP2_l.trans ((hrailSub_last kL).symm.trans (congrArg rc.emb.vEmb hpY_eq.symm)))
        tO htO_E (fun t ht hvΩ => htO_pre t.1 ht t.2 hvΩ) (fun t ht hvΩ => htO_post t.1 ht t.2 hvΩ)
        (hpush_G kL) (by simp [SocietyEmbed.pushPath, hlen2]) (hrail_Erect kL hkL1 hkL2)
        ((hpush_f kL).trans (congrArg rc.emb.vEmb hpX_eq.symm))
        ((hpush_l kL).trans (congrArg rc.emb.vEmb hpY_eq.symm))
        (fun v hv1 hv2 => (hP2_int v hv1 hv2).imp
          (fun h => h.trans (hP2_f.trans ((hrailSub_first kL).symm.trans (congrArg rc.emb.vEmb hpX_eq.symm))))
          (fun h => h.trans (hP2_l.trans ((hrailSub_last kL).symm.trans (congrArg rc.emb.vEmb hpY_eq.symm)))))
    refine ⟨Γ, col, hcyc, hoff,
      fun c hc => ⟨let ⟨v, hv, hl⟩ := (hV c hc).1; ⟨v, (hD2_v v).mpr hv, hl⟩,
                   let ⟨v, hv, hl⟩ := (hV c hc).2; ⟨v, (hD2_v v).mpr hv, hl⟩⟩,
      fun v => (hnode v).trans (and_congr_left fun _ => (hD2_v v).symm),
      hc1, hc2, hcol,
      fun w hw => (hsub_of_sub_nd (hw2_sub w fun j => ⟨(hw j).1, (hw j).2.1⟩) hnds₁_sub hP2_G.2.1 fun v hv => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hv)
        exact (hnds₁_iff _).mpr ⟨(hw2_sub w fun j' => ⟨(hw j').1, (hw j').2.1⟩).subset hv, (hw j).2.2⟩).trans hnds₁_sub_Γ,
      fun e he => ?_⟩
    rcases (hD2_e e).mp he with he1 | he2
    · exact ⟨cyc.Pout2 i, hP2_G, he1, fun v hv => (hD2_v v).mpr (Or.inl hv), fun e' he' => (hD2_e e').mpr (Or.inl he'),
        hΩg_node _ (hP2_f.symm ▸ hbx_Ω kL), hΩg_node _ (hP2_l.symm ▸ hby_Ω kL), hseg_o⟩
    · exact ⟨rc.emb.pushPath (st.rails kL), hpush_G kL, he2, fun v hv => (hD2_v v).mpr (Or.inr hv),
        fun e' he' => (hD2_e e').mpr (Or.inr he'),
        hΩg_node _ (((hpush_f kL).trans (hrailSub_first kL)).symm ▸ hbx_Ω kL),
        hΩg_node _ (((hpush_l kL).trans (hrailSub_last kL)).symm ▸ hby_Ω kL), hseg_r⟩
  let Γ1 (i : Fin (3 * n + 2)) := (htrace1 i).choose
  let col1 (i : Fin (3 * n + 2)) := (htrace1 i).choose_spec.choose
  have h1s (i : Fin (3 * n + 2)) := (htrace1 i).choose_spec.choose_spec
  let Γ2 (i : Fin (3 * n + 2)) := (htrace2 i).choose
  let col2 (i : Fin (3 * n + 2)) := (htrace2 i).choose_spec.choose
  have h2s (i : Fin (3 * n + 2)) := (htrace2 i).choose_spec.choose_spec
  have hradX_pref : ∀ k : Fin (8 * n),
      ((radX k).subpath 0 (bx k)).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      ((radX k).subpath 0 (bx k)).first = (radX k).first ∧
      ((radX k).subpath 0 (bx k)).last = (radX k).verts[bx k]'(Nat.lt_of_succ_lt (hbx k)) ∧
      ∀ v ∈ ((radX k).subpath 0 (bx k)).verts,
        v ∈ ((((radX k).subpath 0 (bx k)).append (rc.emb.pushPath (st.rails k))).append ((radY k).subpath 0 (by_ k)).reverse).verts := fun k =>
    ⟨Path.subpath_isPathIn (hRadX_orth k).1.1 (Nat.zero_le _) (Nat.lt_of_succ_lt (hbx k)),
     by rw [Path.subpath_first (Nat.zero_le _) (Nat.lt_of_succ_lt (hbx k))]
        have hp := List.length_pos_of_ne_nil (hRadX_orth k).1.1.1
        unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hp]; rfl,
     Path.subpath_last (Nat.zero_le _) (Nat.lt_of_succ_lt (hbx k)),
     fun v hv => by simp only [Path.append, List.mem_append]; exact Or.inl (Or.inl hv)⟩
  have hsep : ∀ i : Fin (3 * n + 2),
      rb.M_ref.SameFaceSide (Γ1 i) rb.outer_ref rb.f_open₂ ∧
      ¬ rb.M_ref.SameFaceSide (Γ1 i) rb.f_open₁ rb.outer_ref ∧
      rb.M_ref.SameFaceSide (Γ2 i) rb.outer_ref rb.f_open₁ ∧
      ¬ rb.M_ref.SameFaceSide (Γ2 i) rb.f_open₂ rb.outer_ref := by
    intro i
    let k1 : Fin (8 * n) := ⟨1, by omega⟩
    have htX1_lt : tX1 < (radX k1).verts.length := by have := hbx k1; dsimp only [k1] at *; omega
    have hP1_G := Path.subpath_isPathIn (hRadX_orth k1).1.1 (Nat.zero_le tX1) htX1_lt
    have hP1_f : ((radX k1).subpath 0 tX1).first = (radX k1).first := by
      rw [Path.subpath_first (Nat.zero_le tX1) htX1_lt]
      have hp := List.length_pos_of_ne_nil (hRadX_orth k1).1.1.1
      unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hp]; rfl
    have hP1_l : ((radX k1).subpath 0 tX1).last = (radX k1).verts[tX1]'htX1_lt :=
      Path.subpath_last (Nat.zero_le tX1) htX1_lt
    have hP1_sub : ∀ v ∈ ((radX k1).subpath 0 tX1).verts,
        v ∈ ((((radX k1).subpath 0 (bx k1)).append (rc.emb.pushPath (st.rails k1))).append ((radY k1).subpath 0 (by_ k1)).reverse).verts := fun v hv => by
      obtain ⟨q, _, hq2, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le tX1) htX1_lt v).mp hv
      exact (hradX_pref k1).2.2.2 _ ((Path.mem_subpath_verts_iff (Nat.zero_le (bx k1)) (Nat.lt_of_succ_lt (hbx k1)) _).mpr ⟨q, Nat.zero_le q, le_trans hq2 htX1, hqlt, rfl⟩)
    obtain ⟨z1s, hz1s_sf, hz1s_lab⟩ := flag_of_appearsAround_m rb.houter (hRadX_orth k1).1.2.1
    obtain ⟨z1e, hz1e_sf, hz1e_lab⟩ : ∃ z, rb.M_ref.SameFace rb.f_open₂ z ∧ rb.M_ref.lab z = some ((radX k1).verts[tX1]'htX1_lt) := by
      rcases htX1_op2 with heq | hmem
      · rw [heq]; exact flag_of_faceLabs_m (f := rb.f_open₂) (v := rc.emb.vEmb rect.x1) (by rw [rb.hlop2]; simp)
      · exact flag_of_faceLabs_m (f := rb.f_open₂) (by rw [rb.hlop2]; simp only [List.map_append, List.mem_append, List.mem_map, List.mem_reverse]; exact Or.inr ⟨_, hmem, rfl⟩)
    have h1_sfs := sameFaceSide_of_mixedPath_miss T hR arcChoice hN rc rb (h1s i).2.2.1 hP1_G htX1_E
      (Set.disjoint_left.mpr fun v hv => Set.disjoint_left.mp (cyc.hfull_miss1 i k1 (by dsimp [k1]; have := i.2; omega)) (hP1_sub v hv))
      (hz1s_lab.trans (congrArg some hP1_f.symm)) (hz1e_lab.trans (congrArg some hP1_l.symm))
    have h1_o_op2 : rb.M_ref.SameFaceSide (Γ1 i) rb.outer_ref rb.f_open₂ :=
      Relation.EqvGen.trans _ _ _ (sameFace_to_sameFaceSide_m hz1s_sf)
        (Relation.EqvGen.trans _ _ _ h1_sfs (Relation.EqvGen.symm _ _ (sameFace_to_sameFaceSide_m hz1e_sf)))
    have h1_sep : ¬ rb.M_ref.SameFaceSide (Γ1 i) rb.f_open₁ rb.outer_ref := fun h => by
      have hc := (h1s i).2.2.2.2.2.2.1 _ _ (Relation.EqvGen.trans _ _ _ h h1_o_op2)
      rw [(h1s i).2.2.2.2.1, (h1s i).2.2.2.2.2.1] at hc; exact Bool.noConfusion hc
    let kR' : Fin (8 * n) := ⟨8 * n - 2, by omega⟩
    have htXR_lt : tXR < (radX kR').verts.length := by have := hbx kR'; dsimp only [kR'] at *; omega
    have hP2_G := Path.subpath_isPathIn (hRadX_orth kR').1.1 (Nat.zero_le tXR) htXR_lt
    have hP2_f : ((radX kR').subpath 0 tXR).first = (radX kR').first := by
      rw [Path.subpath_first (Nat.zero_le tXR) htXR_lt]
      have hp := List.length_pos_of_ne_nil (hRadX_orth kR').1.1.1
      unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hp]; rfl
    have hP2_l : ((radX kR').subpath 0 tXR).last = (radX kR').verts[tXR]'htXR_lt :=
      Path.subpath_last (Nat.zero_le tXR) htXR_lt
    have hP2_sub : ∀ v ∈ ((radX kR').subpath 0 tXR).verts,
        v ∈ ((((radX kR').subpath 0 (bx kR')).append (rc.emb.pushPath (st.rails kR'))).append ((radY kR').subpath 0 (by_ kR')).reverse).verts := fun v hv => by
      obtain ⟨q, _, hq2, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le tXR) htXR_lt v).mp hv
      exact (hradX_pref kR').2.2.2 _ ((Path.mem_subpath_verts_iff (Nat.zero_le (bx kR')) (Nat.lt_of_succ_lt (hbx kR')) _).mpr ⟨q, Nat.zero_le q, le_trans hq2 htXR, hqlt, rfl⟩)
    obtain ⟨z2s, hz2s_sf, hz2s_lab⟩ := flag_of_appearsAround_m rb.houter (hRadX_orth kR').1.2.1
    obtain ⟨z2e, hz2e_sf, hz2e_lab⟩ : ∃ z, rb.M_ref.SameFace rb.f_open₁ z ∧ rb.M_ref.lab z = some ((radX kR').verts[tXR]'htXR_lt) := by
      rcases htXR_op1 with heq | hmem
      · rw [heq]; exact flag_of_faceLabs_m (f := rb.f_open₁) (v := rc.emb.vEmb rect.xR) (by rw [rb.hlop1]; simp)
      · exact flag_of_faceLabs_m (f := rb.f_open₁) (by rw [rb.hlop1]; simp only [List.map_append, List.mem_append, List.mem_map, List.mem_reverse]; exact Or.inr ⟨_, hmem, rfl⟩)
    have h2_sfs := sameFaceSide_of_mixedPath_miss T hR arcChoice hN rc rb (h2s i).2.2.1 hP2_G htXR_E
      (Set.disjoint_left.mpr fun v hv => Set.disjoint_left.mp (cyc.hfull_miss2 i kR' (by dsimp [kR']; have := i.2; omega)) (hP2_sub v hv))
      (hz2s_lab.trans (congrArg some hP2_f.symm)) (hz2e_lab.trans (congrArg some hP2_l.symm))
    have h2_o_op1 : rb.M_ref.SameFaceSide (Γ2 i) rb.outer_ref rb.f_open₁ :=
      Relation.EqvGen.trans _ _ _ (sameFace_to_sameFaceSide_m hz2s_sf)
        (Relation.EqvGen.trans _ _ _ h2_sfs (Relation.EqvGen.symm _ _ (sameFace_to_sameFaceSide_m hz2e_sf)))
    have h2_sep : ¬ rb.M_ref.SameFaceSide (Γ2 i) rb.f_open₂ rb.outer_ref := fun h => by
      have hc := (h2s i).2.2.2.2.2.2.1 _ _ (Relation.EqvGen.trans _ _ _ h h2_o_op1)
      rw [(h2s i).2.2.2.2.2.1, (h2s i).2.2.2.2.1] at hc; exact Bool.noConfusion hc
    exact ⟨h1_o_op2, h1_sep, h2_o_op1, h2_sep⟩
  have h1_has_bx : ∀ i : Fin (3 * n + 2),
      ∃ c ∈ Γ1 i, rb.M_ref.lab c = some ((radX ⟨8 * n - 3 - i.1, by omega⟩).verts[bx ⟨8 * n - 3 - i.1, by omega⟩]'(Nat.lt_of_succ_lt (hbx _))) := by
    intro i; let kR : Fin (8 * n) := ⟨8 * n - 3 - i.1, by omega⟩
    obtain ⟨hP1_G, _, _, hP1_f, _, hD1_v, _, _, _, _⟩ := cyc.hPout1 i
    have hv_D1 : (radX kR).verts[bx kR]'(Nat.lt_of_succ_lt (hbx kR)) ∈ (cyc.D1 i).verts := by
      rw [hD1_v]; left; rw [← hP1_f]
      have hp := List.length_pos_of_ne_nil hP1_G.1
      unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hp]; exact List.getElem_mem hp
    exact ((h1s i).2.2.2.1 _).mpr ⟨hv_D1, hΩg_node _ (hbx_Ω kR)⟩
  have h2_has_bx : ∀ i : Fin (3 * n + 2),
      ∃ c ∈ Γ2 i, rb.M_ref.lab c = some ((radX ⟨2 + i.1, by omega⟩).verts[bx ⟨2 + i.1, by omega⟩]'(Nat.lt_of_succ_lt (hbx _))) := by
    intro i; let kL : Fin (8 * n) := ⟨2 + i.1, by omega⟩
    obtain ⟨hP2_G, _, _, hP2_f, _, hD2_v, _, _, _, _⟩ := cyc.hPout2 i
    have hv_D2 : (radX kL).verts[bx kL]'(Nat.lt_of_succ_lt (hbx kL)) ∈ (cyc.D2 i).verts := by
      rw [hD2_v]; left; rw [← hP2_f]
      have hp := List.length_pos_of_ne_nil hP2_G.1
      unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hp]; exact List.getElem_mem hp
    exact ((h2s i).2.2.2.1 _).mpr ⟨hv_D2, hΩg_node _ (hbx_Ω kL)⟩
  have hnest : ∀ i j : Fin (3 * n + 2), i < j →
      (∀ z : Fin rb.M_ref.F, rb.M_ref.SameFaceSide (Γ1 i) z rb.f_open₁ → rb.M_ref.SameFaceSide (Γ1 j) z rb.f_open₁) ∧
      (∀ z : Fin rb.M_ref.F, rb.M_ref.SameFaceSide (Γ2 i) z rb.f_open₂ → rb.M_ref.SameFaceSide (Γ2 j) z rb.f_open₂) := by
    intro i j hij; constructor
    · let kRj : Fin (8 * n) := ⟨8 * n - 3 - j.1, by omega⟩
      obtain ⟨hPj_G, hPj_f, hPj_l, hPj_sub⟩ := hradX_pref kRj
      obtain ⟨zs, hzs_sf, hzs_lab⟩ := flag_of_appearsAround_m rb.houter (hRadX_orth kRj).1.2.1
      obtain ⟨c0, hc0_mem, hc0_lab⟩ := h1_has_bx j
      have h_sfs := sameFaceSide_of_mixedPath_miss T hR arcChoice hN rc rb (h1s i).2.2.1 hPj_G (hbx_E kRj (by dsimp [kRj]; have := j.2; omega) (by dsimp [kRj]; omega))
        (Set.disjoint_left.mpr fun v hv => Set.disjoint_left.mp (cyc.hfull_miss1 i kRj (by dsimp [kRj]; change i.1 < j.1 at hij; have := j.2; omega)) (hPj_sub v hv))
        (hzs_lab.trans (congrArg some hPj_f.symm)) (hc0_lab.trans (congrArg some hPj_l.symm))
      have hc0_side := Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ (sameFace_to_sameFaceSide_m hzs_sf) h_sfs)
      have hall := cycle_flags_on_side_of_disj_m rb.hvalid (h1s j).1 (h1s j).2.2.1 (h1s i).2.2.1 (cyc.hD_disj j i (ne_of_gt hij)).1 hc0_mem hc0_side
      exact fun z hz => sameFaceSide_sub_of_cycle_on_side_m rb.hvalid.1 (fun c hc => (hall c hc).1) (fun c hc => (hall c hc).2) (hsep i).2.1 hz
    · let kLj : Fin (8 * n) := ⟨2 + j.1, by omega⟩
      obtain ⟨hPj_G, hPj_f, hPj_l, hPj_sub⟩ := hradX_pref kLj
      obtain ⟨zs, hzs_sf, hzs_lab⟩ := flag_of_appearsAround_m rb.houter (hRadX_orth kLj).1.2.1
      obtain ⟨c0, hc0_mem, hc0_lab⟩ := h2_has_bx j
      have h_sfs := sameFaceSide_of_mixedPath_miss T hR arcChoice hN rc rb (h2s i).2.2.1 hPj_G (hbx_E kLj (by dsimp [kLj]; omega) (by dsimp [kLj]; have := j.2; omega))
        (Set.disjoint_left.mpr fun v hv => Set.disjoint_left.mp (cyc.hfull_miss2 i kLj (by dsimp [kLj]; change i.1 < j.1 at hij; omega)) (hPj_sub v hv))
        (hzs_lab.trans (congrArg some hPj_f.symm)) (hc0_lab.trans (congrArg some hPj_l.symm))
      have hc0_side := Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ (sameFace_to_sameFaceSide_m hzs_sf) h_sfs)
      have hall := cycle_flags_on_side_of_disj_m rb.hvalid (h2s j).1 (h2s j).2.2.1 (h2s i).2.2.1 (cyc.hD_disj j i (ne_of_gt hij)).2 hc0_mem hc0_side
      exact fun z hz => sameFaceSide_sub_of_cycle_on_side_m rb.hvalid.1 (fun c hc => (hall c hc).1) (fun c hc => (hall c hc).2) (hsep i).2.2.2 hz
  have hmutual : ∀ i j : Fin (3 * n + 2),
      (∀ z : Fin rb.M_ref.F, rb.M_ref.SameFaceSide (Γ2 j) z rb.f_open₂ →
        rb.M_ref.SameFaceSide (Γ1 i) z rb.outer_ref ∧ ¬ rb.M_ref.SameFaceSide (Γ1 i) z rb.f_open₁) ∧
      (∀ z : Fin rb.M_ref.F, rb.M_ref.SameFaceSide (Γ1 i) z rb.f_open₁ →
        rb.M_ref.SameFaceSide (Γ2 j) z rb.outer_ref ∧ ¬ rb.M_ref.SameFaceSide (Γ2 j) z rb.f_open₂) := by
    intro i j; constructor
    · let kRi : Fin (8 * n) := ⟨8 * n - 3 - i.1, by omega⟩
      obtain ⟨hPi_G, hPi_f, hPi_l, hPi_sub⟩ := hradX_pref kRi
      obtain ⟨zs, hzs_sf, hzs_lab⟩ := flag_of_appearsAround_m rb.houter (hRadX_orth kRi).1.2.1
      obtain ⟨c0, hc0_mem, hc0_lab⟩ := h1_has_bx i
      have h_sfs := sameFaceSide_of_mixedPath_miss T hR arcChoice hN rc rb (h2s j).2.2.1 hPi_G (hbx_E kRi (by dsimp [kRi]; have := i.2; omega) (by dsimp [kRi]; omega))
        (Set.disjoint_left.mpr fun v hv => Set.disjoint_left.mp (cyc.hfull_miss2 j kRi (by dsimp [kRi]; have := i.2; have := j.2; omega)) (hPi_sub v hv))
        (hzs_lab.trans (congrArg some hPi_f.symm)) (hc0_lab.trans (congrArg some hPi_l.symm))
      have hc0_side := Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ (sameFace_to_sameFaceSide_m hzs_sf) h_sfs)
      have hall := cycle_flags_on_side_of_disj_m rb.hvalid (h1s i).1 (h1s i).2.2.1 (h2s j).2.2.1 (cyc.hD12_disj i j) hc0_mem hc0_side
      intro z hz
      have hz_op2 := sameFaceSide_sub_of_cycle_on_side_m rb.hvalid.1 (fun c hc => (hall c hc).1) (fun c hc => (hall c hc).2) (hsep j).2.2.2 hz
      have hz_out := Relation.EqvGen.trans _ _ _ hz_op2 (Relation.EqvGen.symm _ _ (hsep i).1)
      exact ⟨hz_out, fun hz1 => (hsep i).2.1 (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hz1) hz_out)⟩
    · let kLj : Fin (8 * n) := ⟨2 + j.1, by omega⟩
      obtain ⟨hPj_G, hPj_f, hPj_l, hPj_sub⟩ := hradX_pref kLj
      obtain ⟨zs, hzs_sf, hzs_lab⟩ := flag_of_appearsAround_m rb.houter (hRadX_orth kLj).1.2.1
      obtain ⟨c0, hc0_mem, hc0_lab⟩ := h2_has_bx j
      have h_sfs := sameFaceSide_of_mixedPath_miss T hR arcChoice hN rc rb (h1s i).2.2.1 hPj_G (hbx_E kLj (by dsimp [kLj]; omega) (by dsimp [kLj]; have := j.2; omega))
        (Set.disjoint_left.mpr fun v hv => Set.disjoint_left.mp (cyc.hfull_miss1 i kLj (by dsimp [kLj]; have := i.2; have := j.2; omega)) (hPj_sub v hv))
        (hzs_lab.trans (congrArg some hPj_f.symm)) (hc0_lab.trans (congrArg some hPj_l.symm))
      have hc0_side := Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ (sameFace_to_sameFaceSide_m hzs_sf) h_sfs)
      have hall := cycle_flags_on_side_of_disj_m rb.hvalid (h2s j).1 (h2s j).2.2.1 (h1s i).2.2.1 (cyc.hD12_disj i j).symm hc0_mem hc0_side
      intro z hz
      have hz_op1 := sameFaceSide_sub_of_cycle_on_side_m rb.hvalid.1 (fun c hc => (hall c hc).1) (fun c hc => (hall c hc).2) (hsep i).2.1 hz
      have hz_out := Relation.EqvGen.trans _ _ _ hz_op1 (Relation.EqvGen.symm _ _ (hsep j).2.2.1)
      exact ⟨hz_out, fun hz2 => (hsep j).2.2.2 (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hz2) hz_out)⟩
  have hΓ_len4 : ∀ i : Fin (3 * n + 2), 4 ≤ (Γ1 i).length ∧ 4 ≤ (Γ2 i).length := fun i =>
    ⟨planar_cycle_len_ge_four_mixed T hR arcChoice hn hs hN rc rect inG1 inG2 rb radX radY
      hRadX_orth hRadY_orth bx by_ hbx hby tXR tYR tXM tYM tX0 tY0 tX1 tY1
      htXR htYR htXM htYM htX0 htY0 htX1 htY1
      htXR_E htYR_E htXM_E htYM_E htX0_E htY0_E htX1_E htY1_E
      htXR_op1 htYR_op1 htXM_op1 htYM_op1 htX0_op2 htY0_op2 htX1_op2 htY1_op2 hXY_disj
      (h1s i).1 (fun c hc => let ⟨v, _, hl⟩ := ((h1s i).2.2.1 c hc).1; ⟨v, hl⟩)
      rb.f_open₁ (Or.inl rfl) (fun h => (hsep i).2.1 (Relation.EqvGen.symm _ _ h)),
     planar_cycle_len_ge_four_mixed T hR arcChoice hn hs hN rc rect inG1 inG2 rb radX radY
      hRadX_orth hRadY_orth bx by_ hbx hby tXR tYR tXM tYM tX0 tY0 tX1 tY1
      htXR htYR htXM htYM htX0 htY0 htX1 htY1
      htXR_E htYR_E htXM_E htYM_E htX0_E htY0_E htX1_E htY1_E
      htXR_op1 htYR_op1 htXM_op1 htYM_op1 htX0_op2 htY0_op2 htX1_op2 htY1_op2 hXY_disj
      (h2s i).1 (fun c hc => let ⟨v, _, hl⟩ := ((h2s i).2.2.1 c hc).1; ⟨v, hl⟩)
      rb.f_open₂ (Or.inr rfl) (fun h => (hsep i).2.2.2 (Relation.EqvGen.symm _ _ h))⟩
  exact ⟨{
    Γ1 := Γ1, Γ2 := Γ2
    hΓ_props := fun i => ⟨(h1s i).1, (h2s i).1, (h1s i).2.1, (h2s i).2.1, (h1s i).2.2.1, (h2s i).2.2.1,
      (h1s i).2.2.2.1, (h2s i).2.2.2.1⟩
    hΓ_len4 := hΓ_len4
    hsep := hsep, hnest := hnest, hmutual := hmutual
    hG_ord := fun i => ⟨(h1s i).2.2.2.2.2.2.2.1, (h2s i).2.2.2.2.2.2.2.1⟩
    hpieces := fun i => ⟨(h1s i).2.2.2.2.2.2.2.2, (h2s i).2.2.2.2.2.2.2.2⟩ }⟩

end

end MinorDecomp
