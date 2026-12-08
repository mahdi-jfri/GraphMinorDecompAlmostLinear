module

public import MinorDecomp.Nest.L107ChildPeelMath
import MinorDecomp.Nest.L107ChildPeelStep1
import Mathlib.Data.List.FinRange
import MinorDecomp.Wram.FastArithHook

/-!
# Construction of `BandSphere.L107PeelHost` (`L107ChildPeelBuild`)

Constructs `BandSphere.l107PeelHost` for both `m = 0` (1 peel along `Γ (top n)`) and `m > 0`
(2 peels: `Γ ⟨m - 1, _⟩` then lifted `Γ (top n)`), using `buildSphereChildHost` and
`l107Peel_from_host`.
-/

namespace MinorDecomp

open scoped Classical

namespace BandSphere

variable {G : Graph} {n : ℕ} (B : BandSphere G n)

/-! ## 1. Shared helpers -/

private lemma l107PeelOrdCells_get (m : ℕ) (hm : m ≤ 3 * n) (j : Fin (B.l107PeelOrdCells m hm).length) :
    (B.l107PeelOrdCells m hm)[j] =
      ⟨B.cells[(B.l107PeelSurvKs m)[j.1]'(by simpa [l107PeelOrdCells] using j.2)].ports,
       B.cells[(B.l107PeelSurvKs m)[j.1]'(by simpa [l107PeelOrdCells] using j.2)].verts,
       B.cells[(B.l107PeelSurvKs m)[j.1]'(by simpa [l107PeelOrdCells] using j.2)].edges,
       (B.l107PeelOtn m hm (B.refs ((B.l107PeelSurvKs m)[j.1]'(by simpa [l107PeelOrdCells] using j.2))).faceA).1⟩ :=
  List.getElem_map _

/-- On a `splitSide` boundary face of a cycle `C`, any vertex label appearing on the boundary face
appears in `C.map (fun c => (M.lab c).getD 0)`. -/
private lemma l107_splitBdry_lab_mem {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.IsCycle C) {f_side : Fin M.F}
    {z : Fin (M.splitSide hM hχ C hC f_side).F}
    (hnot : ¬ onChosenSide M.toMap C f_side (M.toMap.splitOut hM.1 hχ C hC f_side z))
    {v : ℕ} (hlz : (M.splitSide hM hχ C hC f_side).lab z = some v) :
    v ∈ C.map fun c => (M.lab c).getD 0 := by
  have hon : M.OnCycle C (M.toMap.splitOut hM.1 hχ C hC f_side z) :=
    (Map.splitOut_mem hM.1 hχ hC z).resolve_left hnot
  obtain ⟨c, hcΓ, hse⟩ := hon
  have hlab_on : ∀ u : Fin M.F, M.SameVertex c u ∨ M.SameVertex (M.t0 c) u →
      M.lab u = some v → ∃ w ∈ C, M.lab w = some v := by
    intro u hu hlu
    rcases hu with h1 | h2
    · exact ⟨c, hcΓ, (hM.lab_eq_of_sameVertex h1).trans hlu⟩
    · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hcΓ
      have hnext := hC.2.2.2 ⟨idx, hidx⟩
      exact ⟨C[(idx + 1) % C.length]'(Nat.mod_lt _ hC.1), List.getElem_mem _,
        (hM.lab_eq_of_sameVertex (hnext.symm.trans h2)).trans hlu⟩
  have hlout : M.lab (M.toMap.splitOut hM.1 hχ C hC f_side z) = some v := hlz
  have hex : ∃ w ∈ C, M.lab w = some v := by
    rcases (M.toMap.sameEdge_iff hM.1).mp hse with h | h | h | h
    · exact hlab_on c (Or.inl (M.toMap.sameVertex_refl _)) (h ▸ hlout)
    · exact hlab_on (M.t0 c) (Or.inr (M.toMap.sameVertex_refl _)) (h ▸ hlout)
    · exact hlab_on (M.t2 c) (Or.inl (M.toMap.sameVertex_t2 _)) (h ▸ hlout)
    · exact hlab_on (M.t0 (M.t2 c)) (Or.inr (by rw [hM.1.t0_t2]; exact M.toMap.sameVertex_t2 _)) (h ▸ hlout)
  obtain ⟨w, hwC, hlw⟩ := hex
  exact List.mem_map.mpr ⟨w, hwC, by rw [hlw]; rfl⟩

/-- `B.cells` face-disjointness in the exact 4-conjunct shape expected by `buildSphereChildHost`. -/
private lemma l107_cell_faces_quad :
    ∀ k₁ k₂ : Fin B.cells.length, k₁ ≠ k₂ →
      ¬ B.M.SameFace (B.refs k₁).faceA (B.refs k₂).faceA ∧
      (∀ _ : true = true, ¬ B.M.SameFace (B.refs k₁).faceB (B.refs k₂).faceA) ∧
      (∀ _ : true = true, ¬ B.M.SameFace (B.refs k₁).faceA (B.refs k₂).faceB) ∧
      (∀ (_ : true = true) (_ : true = true),
        ¬ B.M.SameFace (B.refs k₁).faceB (B.refs k₂).faceB) := fun k₁ k₂ hne =>
  let h := B.cell_faces k₁ k₂ hne
  ⟨h.1, fun _ => h.2.2.1, fun _ => h.2.1, fun _ _ => h.2.2.2⟩

/-- Helper: lift a nested cycle trace `Γ_i` across one peel `(M, Γ_top, f_open)` with
`iso : L107NodeMapIso (M.splitSide ...) M_c`. -/
private lemma l107_lift_ring_one {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {Γ_top : List (Fin M.F)} (hΓtop : M.IsCycle Γ_top) {f_open : Fin M.F}
    {M_c : NodeMap} (iso : L107NodeMapIso (M.splitSide hM hχ Γ_top hΓtop f_open) M_c)
    (otn : Fin M.F → Fin M_c.F)
    (hiso_in : ∀ (z : Fin M.F) (hz : onChosenSide M.toMap Γ_top f_open z ∨ M.OnCycle Γ_top z),
      iso.equiv (M.toMap.splitIn hM.1 hχ Γ_top hΓtop f_open z hz) = otn z)
    {outerF centerF : Fin M_c.F}
    (hiso_bdry : iso.equiv (M.toMap.splitBdryFlag hM.1 hχ Γ_top hΓtop f_open) = outerF)
    (hiso_ctr : iso.equiv (M.toMap.splitIn hM.1 hχ Γ_top hΓtop f_open f_open (Or.inl (Relation.EqvGen.refl _))) = centerF)
    {Γ_i : List (Fin M.F)} (hΓi : M.IsCycle Γ_i)
    (hΓi_in : ∀ c ∈ Γ_i, onChosenSide M.toMap Γ_top f_open c ∧ onChosenSide M.toMap Γ_top f_open (M.t2 c))
    (hΓi_sep : ∀ c ∈ Γ_top, ¬ M.SameFaceSide Γ_i f_open c ∧ ¬ M.SameFaceSide Γ_i f_open (M.t2 c)) :
    let Γ_c := Γ_i.map otn
    M_c.IsCycle Γ_c ∧
    (Γ_c.map M_c.lab = Γ_i.map M.lab) ∧
    (∀ (z : Fin M.F) (_hz : onChosenSide M.toMap Γ_top f_open z ∨ M.OnCycle Γ_top z),
      M_c.OnCycle Γ_c (otn z) ↔ M.OnCycle Γ_i z) ∧
    (∀ (a b : Fin M.F) (_ha : onChosenSide M.toMap Γ_top f_open a) (_hb : onChosenSide M.toMap Γ_top f_open b),
      M_c.SameFaceSide Γ_c (otn a) (otn b) ↔ M.SameFaceSide Γ_i a b) ∧
    ¬ M_c.SameFaceSide Γ_c centerF outerF ∧
    (∀ (z : Fin M_c.F), M_c.SameFaceSide Γ_c z centerF →
      ∃ z₀ : Fin M.F, onChosenSide M.toMap Γ_top f_open z₀ ∧ z = otn z₀ ∧ M.SameFaceSide Γ_i z₀ f_open) := by
  intro Γ_c
  let Γ_s : List (Fin (M.splitSide hM hχ Γ_top hΓtop f_open).F) :=
    Γ_i.pmap (fun c hc => M.toMap.splitIn hM.1 hχ Γ_top hΓtop f_open c (Or.inl (hΓi_in c hc).1))
      (fun _ h => h)
  have hlen_s : Γ_s.length = Γ_i.length := List.length_pmap
  have hΓc_eq : Γ_c = Γ_s.map iso.equiv := by
    apply List.ext_getElem (by simp [Γ_c, hlen_s])
    intro idx h1 h2
    have hidx : idx < Γ_i.length := by simpa [Γ_c] using h1
    have hL : Γ_c[idx]'h1 = otn (Γ_i[idx]'hidx) := List.getElem_map _
    have hR1 : (Γ_s.map iso.equiv)[idx]'h2 = iso.equiv (Γ_s[idx]'(hlen_s.symm ▸ hidx)) := List.getElem_map _
    have hR2 : Γ_s[idx]'(hlen_s.symm ▸ hidx) =
        M.toMap.splitIn hM.1 hχ Γ_top hΓtop f_open (Γ_i[idx]'hidx) (Or.inl (hΓi_in _ (List.getElem_mem hidx)).1) :=
      List.getElem_pmap ..
    rw [hL, hR1, hR2, hiso_in]
  obtain ⟨hcyc_s, hlab_s, hon_s, hsfs_s, hbdry_s⟩ :=
    NodeMap.splitSide_liftCycle_props hM hχ hΓtop hΓi hΓi_in
  have hcyc_c : M_c.IsCycle Γ_c := hΓc_eq ▸ iso.isCycle_iff.mpr hcyc_s
  have hlab_c : Γ_c.map M_c.lab = Γ_i.map M.lab := by
    rw [hΓc_eq, List.map_map, ← hlab_s]
    exact List.map_congr_left fun x _ => iso.map_lab x
  have hon_c : ∀ (z : Fin M.F) (hz : onChosenSide M.toMap Γ_top f_open z ∨ M.OnCycle Γ_top z),
      M_c.OnCycle Γ_c (otn z) ↔ M.OnCycle Γ_i z := fun z hz => by
    rw [hΓc_eq, ← hiso_in z hz]
    exact (iso.onCycle_iff _).trans ((hon_s _).trans (by rw [Map.splitOut_splitIn]))
  have hsfs_c : ∀ (a b : Fin M.F) (ha : onChosenSide M.toMap Γ_top f_open a)
      (hb : onChosenSide M.toMap Γ_top f_open b),
      M_c.SameFaceSide Γ_c (otn a) (otn b) ↔ M.SameFaceSide Γ_i a b := fun a b ha hb => by
    rw [hΓc_eq, ← hiso_in a (Or.inl ha), ← hiso_in b (Or.inl hb)]
    exact (iso.sameFaceSide_iff _ _).trans (hsfs_s a b ha hb)
  obtain ⟨cm0, hcm0_or, hcm0_in, hmbout⟩ := Map.splitSide_bdry_mirror_flag hM.1 hχ hΓtop f_open
  have hbdry_c : M_c.SameFaceSide Γ_c outerF (otn cm0) := by
    rw [hΓc_eq, ← hiso_bdry, ← hiso_in cm0 (Or.inl hcm0_in)]
    exact (iso.sameFaceSide_iff _ _).mpr (hbdry_s cm0 hcm0_in hmbout)
  have hnot_cm0 : ¬ M.SameFaceSide Γ_i f_open cm0 := by
    have h0 := hΓi_sep (Γ_top[0]'hΓtop.1) (List.getElem_mem hΓtop.1)
    rcases hcm0_or with rfl | rfl; exact h0.1; exact h0.2
  have hsep_c : ¬ M_c.SameFaceSide Γ_c centerF outerF := fun h => by
    have h1 : M_c.SameFaceSide Γ_c (otn f_open) (otn cm0) := by
      have hctr_eq : centerF = otn f_open := by rw [← hiso_ctr, hiso_in]
      rw [← hctr_eq]; exact Relation.EqvGen.trans _ outerF _ h hbdry_c
    exact hnot_cm0 ((hsfs_c f_open cm0 (Relation.EqvGen.refl _) hcm0_in).mp h1)
  refine ⟨hcyc_c, hlab_c, hon_c, hsfs_c, hsep_c, fun z hz => ?_⟩
  let x := iso.equiv.symm z
  let z₀ := M.toMap.splitOut hM.1 hχ Γ_top hΓtop f_open x
  by_cases hz₀ : onChosenSide M.toMap Γ_top f_open z₀
  · have hx_eq : x = M.toMap.splitIn hM.1 hχ Γ_top hΓtop f_open z₀ (Or.inl hz₀) :=
      Map.splitOut_injective hM.1 hχ hΓtop (Map.splitOut_splitIn ..).symm
    have hz_eq : z = otn z₀ := by
      calc z = iso.equiv x := (iso.equiv.apply_symm_apply z).symm
        _ = otn z₀ := by rw [hx_eq, hiso_in]
    have hctr_eq : centerF = otn f_open := by rw [← hiso_ctr, hiso_in]
    rw [hz_eq, hctr_eq, hsfs_c z₀ f_open hz₀ (Relation.EqvGen.refl _)] at hz
    exact ⟨z₀, hz₀, hz_eq, hz⟩
  · have hsf_b : (M.splitSide hM hχ Γ_top hΓtop f_open).SameFace
        (M.toMap.splitBdryFlag hM.1 hχ Γ_top hΓtop f_open) x :=
      (Map.splitSide_bdryFace_iff hM.1 hχ hΓtop x).mpr hz₀
    have hsf_out : M_c.SameFace outerF z := by
      rw [← hiso_bdry, ← iso.equiv.apply_symm_apply z]
      exact iso.toIso.sameFace_iff.mp hsf_b
    have hout_z : M_c.SameFaceSide Γ_c outerF z :=
      (Map.sameFace_iff_eqvGen.mp hsf_out).mono fun _ _ hf => Or.inl hf
    exact (hsep_c (Relation.EqvGen.trans _ z _ hz.symm hout_z.symm)).elim

/-! ## 2. Case `m = 0`: single peel along `Γ (top n)` -/

private theorem l107PeelHost_zero {q : ℕ} (hq : 0 + q ≤ 3 * n) (V_ctr E_ctr : List ℕ) (rev : Bool)
    (c1 : ∀ v ∈ B.rimN 0, v ∈ V_ctr) (c2 : ∀ v ∈ V_ctr, v < G.n)
    (c3 : ∀ e ∈ E_ctr, ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ V_ctr ∧ (G.edge ⟨e, h⟩).2 ∈ V_ctr)
    (c4 : ∀ e ∈ E_ctr, ∀ k : Fin B.cells.length, B.outM 0 (B.refs k).faceA → e ∉ B.cells[k].edges)
    (c5 : ∀ v ∈ V_ctr, ∀ z, B.outM 0 z → B.M.lab z = some v → v ∈ B.rimN 0)
    (c6 : ∀ k : Fin B.cells.length, B.outM 0 (B.refs k).faceA →
      ∀ v ∈ V_ctr, v ∈ B.cells[k].verts → v ∈ B.rimN 0) :
    Nonempty (B.L107PeelHost 0 q hq V_ctr E_ctr rev) := by
  have hrim : ∀ v, v ∈ B.rimN 0 ↔ v ∈ B.ports := fun _ => by simp [rimN]
  have hout : ∀ z, B.outM 0 z := B.outM_zero
  have hlab : ∀ (i : Fin (3 * n + 2)), ∀ c ∈ B.Γ i, ∃ v, B.M.lab c = some v :=
    fun i c hc => let ⟨v, _, hl⟩ := B.lab_of_trace hc; ⟨v, hl⟩
  obtain ⟨host⟩ := buildSphereChildHost B.valid B.sphere B.fOpen B.nodes_lt
    B.cells (fun k => (B.refs k).faceA) (fun _ => true) (fun k _ => B.refs k)
    (fun _ _ => rfl) B.cell_ord B.cell_nd (fun _ h => Bool.noConfusion h) B.l107_cell_faces_quad
    (fun k => ⟨(B.cell_open k).1, fun _ => (B.cell_open k).2⟩)
    (fun k₁ k₂ _ _ hne => B.cell_chords k₁ k₂ hne)
    B.cell_edges B.cell_edisj B.cell_np B.cell_sh
    B.ports V_ctr E_ctr B.ports_nodup (fun v hv => c1 v ((hrim v).mpr hv)) c2 B.ports_app c3
    (fun e he c hc hec => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      exact c4 e he ⟨i, hi⟩ (hout _) hec)
    (fun v hv ⟨z, hz⟩ => (hrim v).mp (c5 v hv z (hout z) hz))
    (fun c hc v hv hvc => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      exact (hrim v).mp (c6 ⟨i, hi⟩ (hout _) v hv hvc))
    (B.Γ (top n)) (B.Γ_cyc (top n)) (hlab (top n)) rev
  have hsurv_mem : ∀ k : Fin B.cells.length,
      k ∈ B.l107PeelSurvKs 0 ↔ onChosenSide B.M.toMap (B.Γ (top n)) B.fOpen (B.refs k).faceA := fun k => by
    rw [B.l107PeelSurvKs_mem 0 k]; exact ⟨fun h => h.2, fun h => ⟨hout _, h⟩⟩
  have hm0 : (0 : ℕ) ≤ 3 * n := Nat.zero_le _
  let survAt : Fin (B.l107PeelOrdCells 0 hm0).length → Fin B.cells.length := fun j =>
    (B.l107PeelSurvKs 0)[j.1]'(by simpa [l107PeelOrdCells] using j.2)
  have hsurvAt_inj : Function.Injective survAt := fun a b hab => by
    apply Fin.ext
    exact (List.Nodup.getElem_inj_iff (B.l107PeelSurvKs_nodup 0)).mp hab
  have hsurvAt_mem : ∀ k : Fin B.cells.length,
      (∃ j, survAt j = k) ↔ onChosenSide B.M.toMap (B.Γ (top n)) B.fOpen (B.refs k).faceA := fun k => by
    rw [← hsurv_mem k]
    constructor
    · rintro ⟨j, rfl⟩; exact List.getElem_mem _
    · intro hk
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hk
      exact ⟨⟨idx, by simpa [l107PeelOrdCells] using hidx⟩, hget⟩
  have hkept0_pos : 0 < B.l107Peel0Kept.length :=
    List.length_pos_of_mem (((keptFlagsBySide_spec (B.Γ (top n)) B.fOpen B.l107Peel0Side
      (l107ChildSideMask_getD B.M (B.Γ (top n)) B.fOpen)).2 B.fOpen).mpr (Or.inl (Relation.EqvGen.refl _)))
  obtain ⟨iso, intRef0, hiso_in, hiso_bdry, hiso_ctr, hR_trans, hord_le3, hbdry_two,
      hint_eq, hint_ne_out, hint_ne_ctr, hint_ne_bdry, hint_faces_disj, hint_chords_disj⟩ :=
    l107Peel_from_host B.valid B.sphere B.fOpen B.cells (fun k => (B.refs k).faceA)
      (fun _ => true) (fun k _ => B.refs k) (fun _ _ => rfl) B.l107_cell_faces_quad
      (fun k => ⟨(B.cell_open k).1, fun _ => (B.cell_open k).2⟩)
      (fun k₁ k₂ _ _ hne => B.cell_chords k₁ k₂ hne)
      B.ports V_ctr E_ctr B.ports_nodup (fun v hv => c1 v ((hrim v).mpr hv)) B.ports_app
      (fun v hv ⟨z, hz⟩ => (hrim v).mp (c5 v hv z (hout z) hz))
      (B.Γ (top n)) (B.Γ_cyc (top n)) rev host B.l107Peel0Side
      (l107ChildSideMask_getD B.M (B.Γ (top n)) B.fOpen)
      (B.l107PeelMap 0 hm0) rfl
      (B.l107PeelOtn 0 hm0) (fun z hz => l107IdxFin_val_of_mem hkept0_pos hz)
      (B.l107PeelOuterF 0 hm0) (B.l107PeelCenterF 0 hm0) rfl rfl
      (B.l107PeelOrdCells 0 hm0) survAt hsurvAt_inj hsurvAt_mem
      (fun j => B.l107PeelOrdCells_get 0 hm0 j)
      (B.l107PeelIsInt 0 hm0)
      (fun j => by
        dsimp only [l107PeelIsInt, survAt]
        rw [decide_eq_true_eq]
        exact ⟨fun h => ⟨rfl, h.2⟩, fun ⟨_, h⟩ => ⟨hout _, h⟩⟩)
  have hring : ∀ i : Fin q,
      let Γ_i := B.Γ ⟨0 + i.1, by wr_omega⟩
      let Γ_c := B.l107PeelRingTrace 0 q hq i
      (B.l107PeelMap 0 hm0).IsCycle Γ_c ∧
      (Γ_c.map (B.l107PeelMap 0 hm0).lab = Γ_i.map B.M.lab) ∧
      (∀ (z : Fin B.M.F) (hz : B.inTop z ∨ B.M.OnCycle (B.Γ (top n)) z),
        (B.l107PeelMap 0 hm0).OnCycle Γ_c (B.l107PeelOtn 0 hm0 z) ↔ B.M.OnCycle Γ_i z) ∧
      (∀ (a b : Fin B.M.F) (ha : B.inTop a) (hb : B.inTop b),
        (B.l107PeelMap 0 hm0).SameFaceSide Γ_c (B.l107PeelOtn 0 hm0 a) (B.l107PeelOtn 0 hm0 b) ↔
          B.M.SameFaceSide Γ_i a b) ∧
      ¬ (B.l107PeelMap 0 hm0).SameFaceSide Γ_c (B.l107PeelCenterF 0 hm0) (B.l107PeelOuterF 0 hm0) ∧
      (∀ z : Fin (B.l107PeelMap 0 hm0).F,
        (B.l107PeelMap 0 hm0).SameFaceSide Γ_c z (B.l107PeelCenterF 0 hm0) →
        ∃ z₀ : Fin B.M.F, B.inTop z₀ ∧ z = B.l107PeelOtn 0 hm0 z₀ ∧ B.M.SameFaceSide Γ_i z₀ B.fOpen) := fun i => by
    have htop : (⟨0 + i.1, by wr_omega⟩ : Fin (3 * n + 2)) < top n := by show 0 + i.1 < 3 * n + 1; have := i.2; wr_omega
    exact l107_lift_ring_one B.valid B.sphere (B.Γ_cyc (top n)) iso (B.l107PeelOtn 0 hm0)
      hiso_in hiso_bdry hiso_ctr (B.Γ_cyc _) (fun c hc => B.trace_in htop hc)
      (fun c hc => B.not_in_t2 htop hc)
  have hH_verts' : ∀ v, v ∈ host.H_c.verts ↔
      (∃ z : Fin B.M.F, B.outM 0 z ∧ (B.inTop z ∨ B.M.OnCycle (B.Γ (top n)) z) ∧ B.M.lab z = some v) ∨
      v ∈ V_ctr ∨
      ∃ k : Fin B.cells.length, B.outM 0 (B.refs k).faceA ∧ B.inTop (B.refs k).faceA ∧ v ∈ B.cells[k].verts := by
    intro v; rw [host.hH_verts v]
    exact ⟨fun h => by rcases h with ⟨z, hz, hl⟩ | hv | ⟨k, hk, hv⟩; exact Or.inl ⟨z, hout z, hz, hl⟩; exact Or.inr (Or.inl hv); exact Or.inr (Or.inr ⟨k, hout _, hk, hv⟩),
      fun h => by rcases h with ⟨z, _, hz, hl⟩ | hv | ⟨k, _, hk, hv⟩; exact Or.inl ⟨z, hz, hl⟩; exact Or.inr (Or.inl hv); exact Or.inr (Or.inr ⟨k, hk, hv⟩)⟩
  have hH_edges' : ∀ e, e ∈ host.H_c.edges ↔
      e ∈ E_ctr ∨ ∃ k : Fin B.cells.length, B.outM 0 (B.refs k).faceA ∧ B.inTop (B.refs k).faceA ∧ e ∈ B.cells[k].edges := by
    intro e; rw [host.hH_edges e]
    exact ⟨fun h => by rcases h with he | ⟨k, hk, he⟩; exact Or.inl he; exact Or.inr ⟨k, hout _, hk, he⟩,
      fun h => by rcases h with he | ⟨k, _, hk, he⟩; exact Or.inl he; exact Or.inr ⟨k, hk, he⟩⟩
  have hlab_otn : ∀ z : Fin B.M.F, B.inTop z →
      (B.l107PeelMap 0 hm0).lab (B.l107PeelOtn 0 hm0 z) = B.M.lab z := fun z hz => by
    have h1 := iso.map_lab (B.M.toMap.splitIn B.valid.1 B.sphere (B.Γ (top n)) (B.Γ_cyc (top n)) B.fOpen z (Or.inl hz))
    have h2 : iso.equiv (B.M.toMap.splitIn B.valid.1 B.sphere (B.Γ (top n)) (B.Γ_cyc (top n)) B.fOpen z (Or.inl hz)) =
        B.l107PeelOtn 0 hm0 z := hiso_in z (Or.inl hz)
    have h3 : (B.M.splitSide B.valid B.sphere (B.Γ (top n)) (B.Γ_cyc (top n)) B.fOpen).lab
        (B.M.toMap.splitIn B.valid.1 B.sphere (B.Γ (top n)) (B.Γ_cyc (top n)) B.fOpen z (Or.inl hz)) =
        B.M.lab z :=
      congrArg B.M.lab (Map.splitOut_splitIn ..)
    exact (congrArg (B.l107PeelMap 0 hm0).lab h2.symm).trans (h1.trans h3)
  have hNode_D : ∀ i : Fin q, ∀ v ∈ (B.D ⟨0 + i.1, by wr_omega⟩).verts,
      (B.l107PeelMap 0 hm0).IsNode v ↔ B.M.IsNode v := by
    intro i v hv; constructor
    · intro hn
      obtain ⟨w, hlw⟩ := (iso.isNode_iff v).mp hn
      exact ⟨B.M.toMap.splitOut B.valid.1 B.sphere (B.Γ (top n)) (B.Γ_cyc (top n)) B.fOpen w, hlw⟩
    · intro hvn
      obtain ⟨c, hcΓ, hlc⟩ := (B.Γ_nodes ⟨0 + i.1, by wr_omega⟩ v).mpr ⟨hv, hvn⟩
      have htop : (⟨0 + i.1, by wr_omega⟩ : Fin (3 * n + 2)) < top n := by show 0 + i.1 < 3 * n + 1; have := i.2; wr_omega
      exact ⟨B.l107PeelOtn 0 hm0 c, (hlab_otn c (B.trace_in htop hcΓ).1).trans hlc⟩
  refine ⟨{
    H_c := host.H_c
    Ω_c := host.Ω_c
    intRef := intRef0
    hH_sub := host.hH_sub
    hΩ_eq := host.hΩ_eq
    hΩ_nd := host.hΩ_nd
    hΩ_sub := host.hΩ_sub
    hR_host := hR_trans
    hord_le3 := hord_le3
    hbdry_two := hbdry_two
    hint_faceA_eq := fun j hj => by obtain ⟨_, hA, _, _⟩ := hint_eq j hj; exact hA
    hint_faceB_eq := fun j hj => by obtain ⟨_, _, hB, _⟩ := hint_eq j hj; exact hB
    hint_chord_eq := fun j hj a ha b hb hab => by obtain ⟨_, _, _, hC⟩ := hint_eq j hj; exact hC a ha b hb hab
    hint_ne_outer := hint_ne_out
    hint_ne_center := hint_ne_ctr
    hint_ne_bdry := hint_ne_bdry
    hint_faces_disj := hint_faces_disj
    hint_chords_disj := hint_chords_disj
    hH_verts := hH_verts'
    hH_edges := hH_edges'
    hD_cyc := fun i => by
      have htop : (⟨0 + i.1, by wr_omega⟩ : Fin (3 * n + 2)) < top n := by show 0 + i.1 < 3 * n + 1; have := i.2; wr_omega
      have hDc := B.D_cyc ⟨0 + i.1, by wr_omega⟩
      have hDe : ∀ e ∈ (B.D ⟨0 + i.1, by wr_omega⟩).edges, e ∈ host.H_c.edges := fun e he => by
        obtain ⟨k, hk⟩ := B.D_cov _ e he
        exact (hH_edges' e).mpr (Or.inr ⟨k, hout _, B.cells_in_face htop he hk, hk⟩)
      refine ⟨hDc, fun v hv => ?_, hDe⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv
      have heD : (B.D ⟨0 + i.1, by wr_omega⟩).edges[idx]'(hDc.2.1.symm ▸ hidx) ∈ (B.D ⟨0 + i.1, by wr_omega⟩).edges :=
        List.getElem_mem _
      have hJ := hDc.edge_joins ⟨idx, hDc.2.1.symm ▸ hidx⟩
      obtain ⟨hlt, h1, h2⟩ := host.hH_sub.2 _ (hDe _ heD)
      have heq : G.edge ⟨_, hDc.edge_lt ⟨idx, hDc.2.1.symm ▸ hidx⟩⟩ = G.edge ⟨_, hlt⟩ := rfl
      rw [heq] at hJ
      rcases hJ with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact h ▸ h1; exact h ▸ h2]
    hD_avoids_ctr := fun i e he hec => by
      obtain ⟨k, hk⟩ := B.D_cov ⟨0 + i.1, by wr_omega⟩ e he
      exact c4 e hec k (hout _) hk
    hD_two_cells := fun i => by
      have htop : (⟨0 + i.1, by wr_omega⟩ : Fin (3 * n + 2)) < top n := by show 0 + i.1 < 3 * n + 1; have := i.2; wr_omega
      obtain ⟨k₁, k₂, hne, hk₁, hk₂, he₁, he₂⟩ :=
        (B.cells_on_side (ne_of_lt htop) (side := B.fOpen) (fun _ hc => (B.trace_in htop hc).1)).2.1
      obtain ⟨j₁, hj₁, hget₁⟩ := List.mem_iff_getElem.mp ((hsurv_mem k₁).mpr hk₁)
      obtain ⟨j₂, hj₂, hget₂⟩ := List.mem_iff_getElem.mp ((hsurv_mem k₂).mpr hk₂)
      have hlen : (B.l107PeelOrdCells 0 hm0).length = (B.l107PeelSurvKs 0).length := List.length_map _
      refine ⟨⟨j₁, hlen.symm ▸ hj₁⟩, ⟨j₂, hlen.symm ▸ hj₂⟩,
        fun h => hne (by have hv := Fin.mk.inj h; subst hv; rw [← hget₁, ← hget₂]), ?_, ?_⟩
      · rw [congrArg Cell.edges (B.l107PeelOrdCells_get 0 (by wr_omega) ⟨j₁, hlen.symm ▸ hj₁⟩)]
        simpa [hget₁] using he₁
      · rw [congrArg Cell.edges (B.l107PeelOrdCells_get 0 (by wr_omega) ⟨j₂, hlen.symm ▸ hj₂⟩)]
        simpa [hget₂] using he₂
    hD_int_cells := fun i j ⟨e, heD, hej⟩ => by
      have htop : (⟨0 + i.1, by wr_omega⟩ : Fin (3 * n + 2)) < top n := by show 0 + i.1 < 3 * n + 1; have := i.2; wr_omega
      let k := (B.l107PeelSurvKs 0)[j.1]'(by simpa [l107PeelOrdCells] using j.2)
      have hek : e ∈ B.cells[k].edges := (congrArg Cell.edges (B.l107PeelOrdCells_get 0 (by wr_omega) j)) ▸ hej
      have hA : B.inTop (B.refs k).faceA := B.cells_in_face htop heD hek
      have hB : B.inTop (B.refs k).faceB := by
        by_contra hnotB
        have h2 : B.cells[k].ports.length = 2 := by
          by_contra hne2; exact hnotB ((B.refs k).faceB_eq_of_ne_two hne2 ▸ hA)
        obtain ⟨k₁, k₂, hne, _, _, he₁, he₂⟩ :=
          (B.cells_on_side (ne_of_lt htop) (side := B.fOpen) (fun _ hc => (B.trace_in htop hc).1)).2.1
        obtain ⟨v, hvD, hvp⟩ := cycle_hits_port_of_two_cells B.cell_edges B.cell_edisj B.cell_np B.cell_sh
          (B.D_cyc ⟨0 + i.1, by wr_omega⟩) (fun e' he' => B.D_cov _ e' he') ⟨k₁, k₂, hne, he₁, he₂⟩ ⟨e, heD, hek⟩
        obtain ⟨z, hzΓ, hlz⟩ := twoPort_split_ports_on_cycle B.valid (B.Γ_cyc (top n))
          (B.cell_nd _ (List.getElem_mem k.2)).1 h2 (B.refs k) hA hnotB v hvp
        exact B.D_miss (ne_of_lt htop) v hvD z hzΓ hlz
      simp [l107PeelIsInt, k, hout, hB]
    hD_disj := fun i j hij => B.D_disj _ _ (fun h => hij (Fin.ext (by have := Fin.mk.inj h; wr_omega)))
    hΓ_cyc := fun i => (hring i).1
    hΓ_lab_some := fun i c hc => by
      have hmem : (B.l107PeelMap 0 hm0).lab c ∈ (B.l107PeelRingTrace 0 q hq i).map (B.l107PeelMap 0 hm0).lab :=
        List.mem_map_of_mem hc
      rw [(hring i).2.1, List.mem_map] at hmem
      obtain ⟨c₀, hc₀, hlc⟩ := hmem
      obtain ⟨v, hv⟩ := hlab _ c₀ hc₀
      exact ⟨v, hlc.symm.trans hv⟩
    hΓ_nodes := fun i v => by
      constructor
      · rintro ⟨c, hc, hlc⟩
        have hmem : some v ∈ (B.l107PeelRingTrace 0 q hq i).map (B.l107PeelMap 0 hm0).lab :=
          List.mem_map.mpr ⟨c, hc, hlc⟩
        rw [(hring i).2.1, List.mem_map] at hmem
        obtain ⟨c₀, hc₀, hlc₀⟩ := hmem
        have h := (B.Γ_nodes _ v).mp ⟨c₀, hc₀, hlc₀⟩
        exact ⟨h.1, (hNode_D i v h.1).mpr h.2⟩
      · rintro ⟨hvD, hvn⟩
        obtain ⟨c₀, hc₀, hlc₀⟩ := (B.Γ_nodes _ v).mpr ⟨hvD, (hNode_D i v hvD).mp hvn⟩
        have hmem : some v ∈ (B.l107PeelRingTrace 0 q hq i).map (B.l107PeelMap 0 hm0).lab := by
          rw [(hring i).2.1]; exact List.mem_map.mpr ⟨c₀, hc₀, hlc₀⟩
        obtain ⟨c, hc, hlc⟩ := List.mem_map.mp hmem
        exact ⟨c, hc, hlc⟩
    hΓ_sep := fun i => (hring i).2.2.2.2.1
    hΓ_nested := fun i j hij c hc => by
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      have htop_i : (⟨0 + i.1, by wr_omega⟩ : Fin (3 * n + 2)) < top n := by show 0 + i.1 < 3 * n + 1; have := i.2; wr_omega
      have hlt_ij : (⟨0 + i.1, by wr_omega⟩ : Fin (3 * n + 2)) < ⟨0 + j.1, by wr_omega⟩ := by
        show 0 + i.1 < 0 + j.1; have : i.1 < j.1 := hij; wr_omega
      have hctr_eq : B.l107PeelCenterF 0 hm0 = B.l107PeelOtn 0 hm0 B.fOpen := rfl
      rw [hctr_eq, (hring j).2.2.2.1 c₀ B.fOpen (B.trace_in htop_i hc₀).1 (Relation.EqvGen.refl _)]
      exact (B.trace_in hlt_ij hc₀).1
    hΓ_match := fun i a b hab ha hb hmid j hj hed => by
      let idxD : Fin (3 * n + 2) := ⟨0 + i.1, by wr_omega⟩
      let k := (B.l107PeelSurvKs 0)[j.1]'(by simpa [l107PeelOrdCells] using j.2)
      have haM := (hNode_D i _ (List.getElem_mem a.2)).mp ha
      have hbM := (hNode_D i _ (List.getElem_mem b.2)).mp hb
      have hmidM : ∀ d : ℕ, 0 < d → d < (if a.1 < b.1 then b.1 - a.1 else b.1 + (B.D idxD).verts.length - a.1) →
          ¬ B.M.IsNode ((B.D idxD).verts[(a.1 + d) % (B.D idxD).verts.length]'
            (Nat.mod_lt _ (B.D_cyc idxD).1)) := fun d hd0 hdlt hn =>
        hmid d hd0 hdlt ((hNode_D i _ (List.getElem_mem _)).mpr hn)
      have ha_e : a.1 < (B.D idxD).edges.length := by rw [(B.D_cyc idxD).2.1]; exact a.2
      have hek : (B.D idxD).edges[a.1]'ha_e ∈ B.cells[k].edges := by
        have heq := congrArg Cell.edges (B.l107PeelOrdCells_get 0 hm0 j)
        rw [heq] at hed; exact hed
      obtain ⟨haP, hbP, hneP⟩ := cycle_consecutive_nodes_ports B.cell_edges B.cell_np B.cell_sh
        (B.D_cyc idxD) (fun e he => B.D_cov idxD e he) hab haM hbM hmidM hek
      obtain ⟨_, _, _, hch_all⟩ := hint_eq j hj
      have hch_eq := hch_all _ haP _ hbP hneP
      have hch_in : B.inTop ((B.refs k).chord _ _) :=
        (Map.onChosenSide_of_sameFace ((B.refs k).chord_sameFace_faceA _ haP _ hbP hneP)).mpr
          ((hsurv_mem k).mp (List.getElem_mem _))
      have hch_eq' : (intRef0 j hj).chord
          (B.D ⟨0 + i.1, by wr_omega⟩).verts[a] (B.D ⟨0 + i.1, by wr_omega⟩).verts[b] =
          B.l107PeelOtn 0 hm0 ((B.refs k).chord (B.D ⟨0 + i.1, by wr_omega⟩).verts[a] (B.D ⟨0 + i.1, by wr_omega⟩).verts[b]) :=
        hch_eq
      rw [hch_eq', (hring i).2.2.1 _ (Or.inl hch_in)]
      exact B.match_of idxD a b hab haM hbM hmidM k rfl hek
    hNode_D := hNode_D
    hCell_sfs := fun i j hfk => by
      let k := (B.l107PeelSurvKs 0)[j.1]'(by simpa [l107PeelOrdCells] using j.2)
      have hfe : (⟨(B.l107PeelOrdCells 0 (by wr_omega))[j].face, hfk⟩ : Fin (B.l107PeelMap 0 (by wr_omega)).F) =
          B.l107PeelOtn 0 (by wr_omega) (B.refs k).faceA :=
        Fin.ext (congrArg Cell.face (B.l107PeelOrdCells_get 0 (by wr_omega) j))
      have hctr_eq : B.l107PeelCenterF 0 hm0 = B.l107PeelOtn 0 hm0 B.fOpen := rfl
      rw [hfe, hctr_eq]
      exact (hring i).2.2.2.1 _ B.fOpen ((hsurv_mem k).mp (List.getElem_mem _)) (Relation.EqvGen.refl _)
    hFlag_sfs := fun i v => by
      constructor
      · rintro ⟨z, hlz, hsfs⟩
        obtain ⟨z₀, hz₀, rfl, hsfs₀⟩ := (hring i).2.2.2.2.2 z hsfs
        rw [hlab_otn z₀ hz₀] at hlz
        exact Or.inl ⟨z₀, hout z₀, hz₀, hlz, hsfs₀⟩
      · rintro (⟨z₀, _, hz₀, hlz₀, hsfs₀⟩ | ⟨c, hc, rfl⟩)
        · refine ⟨B.l107PeelOtn 0 hm0 z₀, (hlab_otn z₀ hz₀).trans hlz₀, ?_⟩
          have hctr_eq : B.l107PeelCenterF 0 hm0 = B.l107PeelOtn 0 hm0 B.fOpen := rfl
          rw [hctr_eq]
          exact ((hring i).2.2.2.1 z₀ B.fOpen hz₀ (Relation.EqvGen.refl _)).mpr hsfs₀
        · have happ := (hR_trans.2.2.2.2.1 _ List.mem_cons_self).2.2.2.2
          obtain ⟨r, hfr, pos, _, _, hlab_r⟩ := happ
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hc
          refine ⟨(B.l107PeelMap 0 hm0).faceStep^[pos ⟨idx, hidx⟩] r, hlab_r ⟨idx, hidx⟩, ?_⟩
          have hsf : (B.l107PeelMap 0 hm0).SameFace
              ((B.l107PeelMap 0 hm0).faceStep^[pos ⟨idx, hidx⟩] r) (B.l107PeelCenterF 0 hm0) :=
            ((B.l107PeelMap 0 hm0).sameFace_faceStep_iterate r (pos ⟨idx, hidx⟩)).symm.trans hfr.symm
          exact (Map.sameFace_iff_eqvGen.mp hsf).mono fun _ _ hf => Or.inl hf
  }⟩

/-! ## 3. Case `m > 0`: two peels (`Γ ⟨m - 1, _⟩` toward `fOut`, then lifted `Γ (top n)` toward `f_m`) -/

private lemma l107Fin_eq_rec_val {a b : ℕ} (h : a = b) (x : Fin a) : (h ▸ x).1 = x.1 := by
  cases h; rfl

private lemma l107Peel2_lift_rings {m q : ℕ} (hm : m ≠ 0) (hmq : m + q ≤ 3 * n)
    (hm_le : m ≤ 3 * n) (hm1 : m - 1 < 3 * n + 2)
    (p1 : B.L107Peel1Data m hm hm1)
    (hΓtop1_cyc : (B.l107Peel1Map m hm1).IsCycle (B.l107Peel1Top m hm1))
    (hΓtop1_on : ∀ z : Fin B.M.F, B.outM m z ∨ B.M.OnCycle (B.Γ ⟨m - 1, hm1⟩) z →
      ((B.l107Peel1Map m hm1).OnCycle (B.l107Peel1Top m hm1)
        (l107IdxFin (B.l107Peel1Kept m hm1) z (B.l107Peel1Kept_pos m hm1)) ↔ B.M.OnCycle (B.Γ (top n)) z))
    (hΓtop1_in : ∀ z : Fin B.M.F, B.outM m z →
      (onChosenSide (B.l107Peel1Map m hm1).toMap (B.l107Peel1Top m hm1) (B.l107Peel1Bdry m hm1)
        (l107IdxFin (B.l107Peel1Kept m hm1) z (B.l107Peel1Kept_pos m hm1)) ↔ B.inTop z))
    (otn₂ : Fin (B.l107Peel1Map m hm1).F → Fin (B.l107PeelMap m hm_le).F)
    (hotn_comp : ∀ z : Fin B.M.F, B.l107PeelOtn m hm_le z =
      otn₂ (l107IdxFin (B.l107Peel1Kept m hm1) z (B.l107Peel1Kept_pos m hm1)))
    (hcenter_eq : B.l107PeelCenterF m hm_le = otn₂ (B.l107Peel1Bdry m hm1))
    (iso₂ : L107NodeMapIso
      ((B.l107Peel1Map m hm1).splitSide p1.hM₁_valid p1.hM₁_sphere (B.l107Peel1Top m hm1) hΓtop1_cyc (B.l107Peel1Bdry m hm1))
      (B.l107PeelMap m hm_le))
    (hiso₂_in : ∀ (z : Fin (B.l107Peel1Map m hm1).F)
      (hz : onChosenSide (B.l107Peel1Map m hm1).toMap (B.l107Peel1Top m hm1) (B.l107Peel1Bdry m hm1) z ∨
        (B.l107Peel1Map m hm1).OnCycle (B.l107Peel1Top m hm1) z),
      iso₂.equiv ((B.l107Peel1Map m hm1).toMap.splitIn p1.hM₁_valid.1 p1.hM₁_sphere
        (B.l107Peel1Top m hm1) hΓtop1_cyc (B.l107Peel1Bdry m hm1) z hz) = otn₂ z)
    (hiso₂_bdry : iso₂.equiv ((B.l107Peel1Map m hm1).toMap.splitBdryFlag p1.hM₁_valid.1 p1.hM₁_sphere
      (B.l107Peel1Top m hm1) hΓtop1_cyc (B.l107Peel1Bdry m hm1)) = B.l107PeelOuterF m hm_le)
    (hiso₂_ctr : iso₂.equiv ((B.l107Peel1Map m hm1).toMap.splitIn p1.hM₁_valid.1 p1.hM₁_sphere
      (B.l107Peel1Top m hm1) hΓtop1_cyc (B.l107Peel1Bdry m hm1) (B.l107Peel1Bdry m hm1)
      (Or.inl (Relation.EqvGen.refl _))) = B.l107PeelCenterF m hm_le)
    (i : Fin q) :
    let otn₁ : Fin B.M.F → Fin (B.l107Peel1Map m hm1).F :=
      fun z => l107IdxFin (B.l107Peel1Kept m hm1) z (B.l107Peel1Kept_pos m hm1)
    let Γ_i := B.Γ ⟨m + i.1, by wr_omega⟩
    let Γ₁ := Γ_i.map otn₁
    let Γ_c := B.l107PeelRingTrace m q hmq i
    (B.l107PeelMap m hm_le).IsCycle Γ_c ∧
    (Γ_c.map (B.l107PeelMap m hm_le).lab = Γ_i.map B.M.lab) ∧
    (∀ z : Fin B.M.F, B.outM m z → (B.inTop z ∨ B.M.OnCycle (B.Γ (top n)) z) →
      ((B.l107PeelMap m hm_le).OnCycle Γ_c (B.l107PeelOtn m hm_le z) ↔ B.M.OnCycle Γ_i z)) ∧
    (∀ a b : Fin B.M.F, B.outM m a → B.inTop a → B.outM m b → B.inTop b →
      ((B.l107PeelMap m hm_le).SameFaceSide Γ_c (B.l107PeelOtn m hm_le a) (B.l107PeelOtn m hm_le b) ↔
        B.M.SameFaceSide Γ_i a b)) ∧
    (∀ z : Fin B.M.F, B.outM m z → B.inTop z →
      ((B.l107PeelMap m hm_le).SameFaceSide Γ_c (B.l107PeelOtn m hm_le z) (B.l107PeelCenterF m hm_le) ↔
        B.M.SameFaceSide Γ_i z B.fOpen)) ∧
    ¬ (B.l107PeelMap m hm_le).SameFaceSide Γ_c (B.l107PeelCenterF m hm_le) (B.l107PeelOuterF m hm_le) ∧
    (∀ z : Fin (B.l107PeelMap m hm_le).F,
      (B.l107PeelMap m hm_le).SameFaceSide Γ_c z (B.l107PeelCenterF m hm_le) →
      ∃ z₁ : Fin (B.l107Peel1Map m hm1).F,
        onChosenSide (B.l107Peel1Map m hm1).toMap (B.l107Peel1Top m hm1) (B.l107Peel1Bdry m hm1) z₁ ∧
        z = otn₂ z₁ ∧ (B.l107Peel1Map m hm1).SameFaceSide Γ₁ z₁ (B.l107Peel1Bdry m hm1)) := by
  intro otn₁ Γ_i Γ₁ Γ_c
  have hpos : 0 < m := Nat.pos_of_ne_zero hm
  let iM : Fin (3 * n + 2) := ⟨m - 1, hm1⟩
  have hMtop : iM < top n := by show m - 1 < 3 * n + 1; wr_omega
  have hMi : iM < ⟨m + i.1, by wr_omega⟩ := by show m - 1 < m + i.1; wr_omega
  have hDtop : (⟨m + i.1, by wr_omega⟩ : Fin (3 * n + 2)) < top n := by show m + i.1 < 3 * n + 1; have := i.2; wr_omega
  have hout : ∀ z, B.outM m z ↔ onChosenSide B.M.toMap (B.Γ iM) B.fOut z :=
    fun z => ⟨fun h => h hm1 hpos, fun h => B.outM_of hpos hm1 h⟩
  obtain ⟨hΓ₁_cyc0, hΓ₁_lab, hΓ₁_on, hΓ₁_sfs, hΓ₁_bdry0⟩ := p1.lift1 ⟨m + i.1, by wr_omega⟩ hMi
  have hΓ₁_cyc : (B.l107Peel1Map m hm1).IsCycle Γ₁ := hΓ₁_cyc0
  have hΓ₁_bdry : ∀ z : Fin B.M.F, B.outM m z →
      ((B.l107Peel1Map m hm1).SameFaceSide Γ₁ (B.l107Peel1Bdry m hm1) (otn₁ z) ↔
        B.M.SameFaceSide Γ_i B.fOpen z) := hΓ₁_bdry0
  have ht2_eq : ∀ c₀ : Fin B.M.F, onChosenSide B.M.toMap (B.Γ iM) B.fOut c₀ →
      onChosenSide B.M.toMap (B.Γ iM) B.fOut (B.M.t2 c₀) →
      (B.l107Peel1Map m hm1).t2 (otn₁ c₀) = otn₁ (B.M.t2 c₀) := fun c₀ hc1 hc2 => by
    dsimp only [otn₁]
    rw [← p1.hiso₁_in c₀ (Or.inl hc1), ← p1.hiso₁_in (B.M.t2 c₀) (Or.inl hc2)]
    refine (p1.iso₁.toIso.map_t2 _).symm.trans (congrArg p1.iso₁.equiv ?_)
    exact Map.splitOut_injective B.valid.1 B.sphere (B.Γ_cyc ⟨m - 1, hm1⟩)
      ((Map.splitSide_t2_out B.valid.1 B.sphere (B.Γ_cyc ⟨m - 1, hm1⟩) _).trans
        (by rw [Map.splitOut_splitIn, Map.splitOut_splitIn]))
  have hΓ₁_in : ∀ c ∈ Γ₁,
      onChosenSide (B.l107Peel1Map m hm1).toMap (B.l107Peel1Top m hm1) (B.l107Peel1Bdry m hm1) c ∧
      onChosenSide (B.l107Peel1Map m hm1).toMap (B.l107Peel1Top m hm1) (B.l107Peel1Bdry m hm1)
        ((B.l107Peel1Map m hm1).t2 c) := by
    intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    have hcout := B.out_t2 hMi hc₀
    have hcin := B.trace_in hDtop hc₀
    rw [ht2_eq c₀ hcout.1 hcout.2]
    exact ⟨(hΓtop1_in c₀ ((hout _).mpr hcout.1)).mpr hcin.1,
           (hΓtop1_in (B.M.t2 c₀) ((hout _).mpr hcout.2)).mpr hcin.2⟩
  have hΓ₁_sep : ∀ c ∈ B.l107Peel1Top m hm1,
      ¬ (B.l107Peel1Map m hm1).SameFaceSide Γ₁ (B.l107Peel1Bdry m hm1) c ∧
      ¬ (B.l107Peel1Map m hm1).SameFaceSide Γ₁ (B.l107Peel1Bdry m hm1) ((B.l107Peel1Map m hm1).t2 c) := by
    intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    have hcout := B.out_t2 hMtop hc₀
    have hnot := B.not_in_t2 hDtop hc₀
    change ¬ (B.l107Peel1Map m hm1).SameFaceSide Γ₁ (B.l107Peel1Bdry m hm1) (otn₁ c₀) ∧
      ¬ (B.l107Peel1Map m hm1).SameFaceSide Γ₁ (B.l107Peel1Bdry m hm1) ((B.l107Peel1Map m hm1).t2 (otn₁ c₀))
    rw [ht2_eq c₀ hcout.1 hcout.2, hΓ₁_bdry c₀ ((hout _).mpr hcout.1), hΓ₁_bdry (B.M.t2 c₀) ((hout _).mpr hcout.2)]
    exact hnot
  obtain ⟨hcyc₂, hlab₂, hon₂, hsfs₂, hsep₂, hback₂⟩ :=
    l107_lift_ring_one p1.hM₁_valid p1.hM₁_sphere hΓtop1_cyc iso₂ otn₂
      hiso₂_in hiso₂_bdry hiso₂_ctr hΓ₁_cyc hΓ₁_in hΓ₁_sep
  have hΓc_eq : Γ_c = Γ₁.map otn₂ := by
    dsimp only [Γ_c, l107PeelRingTrace, Γ₁]; rw [List.map_map]
    exact List.map_congr_left fun z _ => hotn_comp z
  rw [← hΓc_eq] at hcyc₂ hlab₂ hon₂ hsfs₂ hsep₂ hback₂
  refine ⟨hcyc₂, hlab₂.trans hΓ₁_lab, ?_, ?_, ?_, hsep₂, hback₂⟩
  · intro z houtz htopz
    rw [hotn_comp z]
    have hz₁ : onChosenSide (B.l107Peel1Map m hm1).toMap (B.l107Peel1Top m hm1) (B.l107Peel1Bdry m hm1) (otn₁ z) ∨
        (B.l107Peel1Map m hm1).OnCycle (B.l107Peel1Top m hm1) (otn₁ z) :=
      htopz.imp (hΓtop1_in z houtz).mpr (hΓtop1_on z (Or.inl houtz)).mpr
    exact (hon₂ (otn₁ z) hz₁).trans (hΓ₁_on z (Or.inl houtz))
  · intro a b houta htopa houtb htopb
    rw [hotn_comp a, hotn_comp b]
    exact (hsfs₂ (otn₁ a) (otn₁ b) ((hΓtop1_in a houta).mpr htopa) ((hΓtop1_in b houtb).mpr htopb)).trans
      (hΓ₁_sfs a b houta houtb)
  · intro z houtz htopz
    rw [hotn_comp z, hcenter_eq]
    exact (hsfs₂ (otn₁ z) (B.l107Peel1Bdry m hm1) ((hΓtop1_in z houtz).mpr htopz) (Relation.EqvGen.refl _)).trans
      ⟨fun h => ((hΓ₁_bdry z houtz).mp h.symm).symm, fun h => ((hΓ₁_bdry z houtz).mpr h.symm).symm⟩

private lemma l107Peel2_int_cells {m q : ℕ} (hm : m ≠ 0) (hmq : m + q ≤ 3 * n) (hm_le : m ≤ 3 * n)
    (i : Fin q) (j : Fin (B.l107PeelOrdCells m hm_le).length)
    (hex : ∃ e ∈ (B.D ⟨m + i.1, by wr_omega⟩).edges, e ∈ (B.l107PeelOrdCells m hm_le)[j].edges) :
    B.l107PeelIsInt m hm_le j = true := by
  obtain ⟨e, heD, hej⟩ := hex
  have hm1 : m - 1 < 3 * n + 2 := by wr_omega
  have hpos : 0 < m := Nat.pos_of_ne_zero hm
  let iM : Fin (3 * n + 2) := ⟨m - 1, hm1⟩
  have hMi : iM < ⟨m + i.1, by wr_omega⟩ := by show m - 1 < m + i.1; wr_omega
  have hDtop : (⟨m + i.1, by wr_omega⟩ : Fin (3 * n + 2)) < top n := by show m + i.1 < 3 * n + 1; have := i.2; wr_omega
  have hout : ∀ z, B.outM m z ↔ onChosenSide B.M.toMap (B.Γ iM) B.fOut z :=
    fun z => ⟨fun h => h hm1 hpos, fun h => B.outM_of hpos hm1 h⟩
  let k := (B.l107PeelSurvKs m)[j.1]'(B.l107PeelOrdCells_length m hm_le ▸ j.2)
  have hek : e ∈ B.cells[k].edges := (congrArg Cell.edges (B.l107PeelOrdCells_get m hm_le j)) ▸ hej
  have hA_out : onChosenSide B.M.toMap (B.Γ iM) B.fOut (B.refs k).faceA := B.cells_out_face hMi heD hek
  have hA_top : B.inTop (B.refs k).faceA := B.cells_in_face hDtop heD hek
  obtain ⟨k₁, k₂, hne, _, _, he₁, he₂⟩ :=
    (B.cells_on_side (ne_of_lt hDtop) (side := B.fOpen) (fun _ hc => (B.trace_in hDtop hc).1)).2.1
  have hB_out : B.outM m (B.refs k).faceB := by
    rw [hout]; by_contra hnotB
    have h2 : B.cells[k].ports.length = 2 := by
      by_contra hne2; exact hnotB ((B.refs k).faceB_eq_of_ne_two hne2 ▸ hA_out)
    obtain ⟨v, hvD, hvp⟩ := cycle_hits_port_of_two_cells B.cell_edges B.cell_edisj B.cell_np B.cell_sh
      (B.D_cyc ⟨m + i.1, by wr_omega⟩) (fun e' he' => B.D_cov _ e' he') ⟨k₁, k₂, hne, he₁, he₂⟩ ⟨e, heD, hek⟩
    obtain ⟨z, hzΓ, hlz⟩ := twoPort_split_ports_on_cycle B.valid (B.Γ_cyc iM)
      (B.cell_nd _ (List.getElem_mem k.2)).1 h2 (B.refs k) hA_out hnotB v hvp
    exact B.D_miss (ne_of_gt hMi) v hvD z hzΓ hlz
  have hB_top : B.inTop (B.refs k).faceB := by
    by_contra hnotB
    have h2 : B.cells[k].ports.length = 2 := by
      by_contra hne2; exact hnotB ((B.refs k).faceB_eq_of_ne_two hne2 ▸ hA_top)
    obtain ⟨v, hvD, hvp⟩ := cycle_hits_port_of_two_cells B.cell_edges B.cell_edisj B.cell_np B.cell_sh
      (B.D_cyc ⟨m + i.1, by wr_omega⟩) (fun e' he' => B.D_cov _ e' he') ⟨k₁, k₂, hne, he₁, he₂⟩ ⟨e, heD, hek⟩
    obtain ⟨z, hzΓ, hlz⟩ := twoPort_split_ports_on_cycle B.valid (B.Γ_cyc (top n))
      (B.cell_nd _ (List.getElem_mem k.2)).1 h2 (B.refs k) hA_top hnotB v hvp
    exact B.D_miss (ne_of_lt hDtop) v hvD z hzΓ hlz
  dsimp only [l107PeelIsInt]; rw [decide_eq_true_eq]; exact ⟨hB_out, hB_top⟩

private lemma l107Peel2_H_verts_edges {m : ℕ} (hm : m ≠ 0) (hm1 : m - 1 < 3 * n + 2)
    (p1 : B.L107Peel1Data m hm hm1)
    (hΓtop1_cyc : (B.l107Peel1Map m hm1).IsCycle (B.l107Peel1Top m hm1))
    (hΓtop1_on : ∀ z : Fin B.M.F, B.outM m z ∨ B.M.OnCycle (B.Γ ⟨m - 1, hm1⟩) z →
      ((B.l107Peel1Map m hm1).OnCycle (B.l107Peel1Top m hm1)
        (l107IdxFin (B.l107Peel1Kept m hm1) z (B.l107Peel1Kept_pos m hm1)) ↔ B.M.OnCycle (B.Γ (top n)) z))
    (hΓtop1_in : ∀ z : Fin B.M.F, B.outM m z →
      (onChosenSide (B.l107Peel1Map m hm1).toMap (B.l107Peel1Top m hm1) (B.l107Peel1Bdry m hm1)
        (l107IdxFin (B.l107Peel1Kept m hm1) z (B.l107Peel1Kept_pos m hm1)) ↔ B.inTop z))
    (V_ctr E_ctr : List ℕ) (rev : Bool)
    (hpm_sub : ∀ v ∈ (B.Γ ⟨m - 1, hm1⟩).map (fun c => (B.M.lab c).getD 0), v ∈ V_ctr)
    (host₂ : SphereChildHost G p1.hM₁_valid p1.hM₁_sphere (B.l107Peel1Bdry m hm1)
      p1.surfCells1 p1.cellFace1 p1.isRef1 p1.refs1 (B.l107Peel1Top m hm1) hΓtop1_cyc V_ctr E_ctr rev) :
    (∀ v, v ∈ host₂.H_c.verts ↔
      (∃ z : Fin B.M.F, B.outM m z ∧ (B.inTop z ∨ B.M.OnCycle (B.Γ (top n)) z) ∧ B.M.lab z = some v) ∨
      v ∈ V_ctr ∨
      ∃ k : Fin B.cells.length, B.outM m (B.refs k).faceA ∧ B.inTop (B.refs k).faceA ∧ v ∈ B.cells[k].verts) ∧
    (∀ e, e ∈ host₂.H_c.edges ↔
      e ∈ E_ctr ∨
      ∃ k : Fin B.cells.length, B.outM m (B.refs k).faceA ∧ B.inTop (B.refs k).faceA ∧ e ∈ B.cells[k].edges) := by
  have hpos : 0 < m := Nat.pos_of_ne_zero hm
  let iM : Fin (3 * n + 2) := ⟨m - 1, hm1⟩
  have hout : ∀ z, B.outM m z ↔ onChosenSide B.M.toMap (B.Γ iM) B.fOut z :=
    fun z => ⟨fun h => h hm1 hpos, fun h => B.outM_of hpos hm1 h⟩
  let otn₁ : Fin B.M.F → Fin (B.l107Peel1Map m hm1).F :=
    fun z => l107IdxFin (B.l107Peel1Kept m hm1) z (B.l107Peel1Kept_pos m hm1)
  refine ⟨fun v => ?_, fun e => ?_⟩
  · rw [host₂.hH_verts v]; constructor
    · rintro (⟨z₁, hz₁, hlz₁⟩ | hv | ⟨r, hr, hvr⟩)
      · let x₁ := p1.iso₁.equiv.symm z₁
        let z₀ := B.M.toMap.splitOut B.valid.1 B.sphere (B.Γ iM) (B.Γ_cyc iM) B.fOut x₁
        have hlab_x : (B.M.splitSide B.valid B.sphere (B.Γ iM) (B.Γ_cyc iM) B.fOut).lab x₁ = some v := by
          rw [← p1.iso₁.map_lab x₁, p1.iso₁.equiv.apply_symm_apply z₁]; exact hlz₁
        by_cases hzo : onChosenSide B.M.toMap (B.Γ iM) B.fOut z₀
        · have hx₁ : x₁ = B.M.toMap.splitIn B.valid.1 B.sphere (B.Γ iM) (B.Γ_cyc iM) B.fOut z₀ (Or.inl hzo) :=
            Map.splitOut_injective B.valid.1 B.sphere (B.Γ_cyc iM) (Map.splitOut_splitIn ..).symm
          have hz₁_eq : z₁ = otn₁ z₀ := by
            calc z₁ = p1.iso₁.equiv x₁ := (p1.iso₁.equiv.apply_symm_apply z₁).symm
              _ = otn₁ z₀ := by rw [hx₁, p1.hiso₁_in]
          rw [hz₁_eq] at hz₁
          exact Or.inl ⟨z₀, (hout z₀).mpr hzo,
            hz₁.imp (hΓtop1_in z₀ ((hout z₀).mpr hzo)).mp (hΓtop1_on z₀ (Or.inl ((hout z₀).mpr hzo))).mp, hlab_x⟩
        · exact Or.inr (Or.inl (hpm_sub v (l107_splitBdry_lab_mem B.valid B.sphere (B.Γ_cyc iM) hzo hlab_x)))
      · exact Or.inr (Or.inl hv)
      · rw [p1.hsurf1_get r] at hvr
        rw [p1.hcellFace1_eq r] at hr
        exact Or.inr (Or.inr ⟨p1.orig1 r, p1.horig1_out r, (hΓtop1_in _ (p1.horig1_out r)).mp hr, hvr⟩)
    · rintro (⟨z₀, houtz, htopz, hlz⟩ | hv | ⟨k, houtk, htopk, hvk⟩)
      · exact Or.inl ⟨otn₁ z₀,
          htopz.imp (hΓtop1_in z₀ houtz).mpr (hΓtop1_on z₀ (Or.inl houtz)).mpr,
          (p1.hlab₁_otn z₀ (Or.inl houtz)).trans hlz⟩
      · exact Or.inr (Or.inl hv)
      · obtain ⟨r, rfl⟩ := p1.horig1_surj k houtk
        refine Or.inr (Or.inr ⟨r, ?_, ?_⟩)
        · rw [p1.hcellFace1_eq r]; exact (hΓtop1_in _ houtk).mpr htopk
        · rw [p1.hsurf1_get r]; exact hvk
  · rw [host₂.hH_edges e]; constructor
    · rintro (he | ⟨r, hr, her⟩)
      · exact Or.inl he
      · rw [p1.hsurf1_get r] at her
        rw [p1.hcellFace1_eq r] at hr
        exact Or.inr ⟨p1.orig1 r, p1.horig1_out r, (hΓtop1_in _ (p1.horig1_out r)).mp hr, her⟩
    · rintro (he | ⟨k, houtk, htopk, hek⟩)
      · exact Or.inl he
      · obtain ⟨r, rfl⟩ := p1.horig1_surj k houtk
        refine Or.inr ⟨r, ?_, ?_⟩
        · rw [p1.hcellFace1_eq r]; exact (hΓtop1_in _ houtk).mpr htopk
        · rw [p1.hsurf1_get r]; exact hek

private theorem l107PeelHost_pos {m q : ℕ} (hm : m ≠ 0) (hmq : m + q ≤ 3 * n)
    (V_ctr E_ctr : List ℕ) (rev : Bool)
    (c1 : ∀ v ∈ B.rimN m, v ∈ V_ctr) (c2 : ∀ v ∈ V_ctr, v < G.n)
    (c3 : ∀ e ∈ E_ctr, ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ V_ctr ∧ (G.edge ⟨e, h⟩).2 ∈ V_ctr)
    (c4 : ∀ e ∈ E_ctr, ∀ k : Fin B.cells.length, B.outM m (B.refs k).faceA → e ∉ B.cells[k].edges)
    (c5 : ∀ v ∈ V_ctr, ∀ z, B.outM m z → B.M.lab z = some v → v ∈ B.rimN m)
    (c6 : ∀ k : Fin B.cells.length, B.outM m (B.refs k).faceA →
      ∀ v ∈ V_ctr, v ∈ B.cells[k].verts → v ∈ B.rimN m) :
    Nonempty (B.L107PeelHost m q hmq V_ctr E_ctr rev) := by
  have hm_le : m ≤ 3 * n := by wr_omega
  have hm1 : m - 1 < 3 * n + 2 := by wr_omega
  have hpos : 0 < m := Nat.pos_of_ne_zero hm
  let iM : Fin (3 * n + 2) := ⟨m - 1, hm1⟩
  have hMtop : iM < top n := by show m - 1 < 3 * n + 1; wr_omega
  have hMi : ∀ i : Fin q, iM < ⟨m + i.1, by wr_omega⟩ := fun i => by show m - 1 < m + i.1; wr_omega
  have hDtop : ∀ i : Fin q, (⟨m + i.1, by wr_omega⟩ : Fin (3 * n + 2)) < top n := fun i => by
    show m + i.1 < 3 * n + 1; have := i.2; wr_omega
  have hrim : ∀ v, v ∈ B.rimN m ↔ v ∈ (B.D iM).verts ∧ B.M.IsNode v := fun v => by
    unfold rimN; rw [ite_eq_right hm]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hm1, h⟩⟩
  have hout : ∀ z, B.outM m z ↔ onChosenSide B.M.toMap (B.Γ iM) B.fOut z :=
    fun z => ⟨fun h => h hm1 hpos, fun h => B.outM_of hpos hm1 h⟩
  have hlab : ∀ (i : Fin (3 * n + 2)), ∀ c ∈ B.Γ i, ∃ v, B.M.lab c = some v :=
    fun i c hc => let ⟨v, _, hl⟩ := B.lab_of_trace hc; ⟨v, hl⟩
  -- Peel 1 (opaque via `L107Peel1Data`):
  obtain ⟨p1⟩ := B.l107Peel1Build hm hm1
  let otn₁ : Fin B.M.F → Fin (B.l107Peel1Map m hm1).F :=
    fun z => l107IdxFin (B.l107Peel1Kept m hm1) z (B.l107Peel1Kept_pos m hm1)
  obtain ⟨hΓtop1_cyc, hΓtop1_lab, hΓtop1_on, hΓtop1_sfs, hΓtop1_bdry⟩ := p1.lift1 (top n) hMtop
  have hΓtop1_in : ∀ z : Fin B.M.F, B.outM m z →
      (onChosenSide (B.l107Peel1Map m hm1).toMap (B.l107Peel1Top m hm1) (B.l107Peel1Bdry m hm1) (otn₁ z) ↔
        B.inTop z) := fun z hz =>
    ⟨fun h => ((hΓtop1_bdry z hz).mp h.symm).symm, fun h => ((hΓtop1_bdry z hz).mpr h.symm).symm⟩
  have hΓtop1_lab_some : ∀ c ∈ B.l107Peel1Top m hm1, ∃ v, (B.l107Peel1Map m hm1).lab c = some v := fun c hc => by
    have hm' : (B.l107Peel1Map m hm1).lab c ∈ (B.l107Peel1Top m hm1).map (B.l107Peel1Map m hm1).lab :=
      List.mem_map_of_mem hc
    have hlab' : (B.l107Peel1Top m hm1).map (B.l107Peel1Map m hm1).lab = (B.Γ (top n)).map B.M.lab := hΓtop1_lab
    rw [hlab', List.mem_map] at hm'
    obtain ⟨c₀, hc₀, hlc⟩ := hm'
    obtain ⟨v, hv⟩ := hlab (top n) c₀ hc₀
    exact ⟨v, hlc.symm.trans hv⟩
  -- Center cell terminals `ports_m = B.l107PeelCtrPorts m hm_le`:
  let ports_m : List ℕ := B.l107PeelCtrPorts m hm_le
  have hports_m_eq : ports_m = (B.Γ iM).map fun c => (B.M.lab c).getD 0 := by
    dsimp only [ports_m, l107PeelCtrPorts]; rw [ite_eq_right hm]
  obtain ⟨hpm_len, hpm_nd, _, hpm_get, hpm_mem⟩ := cycle_nodeList_props B.valid (B.Γ_cyc iM) (hlab iM)
  rw [← hports_m_eq] at hpm_nd hpm_mem
  have hpm_app : (B.l107Peel1Map m hm1).AppearsAround (B.l107Peel1Bdry m hm1) ports_m := by
    rw [hports_m_eq, ← p1.hiso₁_bdry]
    exact p1.iso₁.appearsAround_iff.mpr
      (NodeMap.splitSide_appearsAround_bdry B.valid B.sphere (B.Γ_cyc iM) _ hpm_len hpm_get)
  have hpm_sub : ∀ v ∈ ports_m, v ∈ V_ctr := fun v hv => by
    obtain ⟨c, hc, hlc⟩ := (hpm_mem v).mp hv
    obtain ⟨w, hw, hlw⟩ := B.lab_of_trace hc
    rw [hlc] at hlw; cases hlw
    exact c1 v ((hrim v).mpr ⟨hw, c, hlc⟩)
  have hctr1_np : ∀ v ∈ V_ctr, (B.l107Peel1Map m hm1).IsNode v → v ∈ ports_m := fun v hv hn => by
    obtain ⟨w, hlw⟩ := (p1.iso₁.isNode_iff v).mp hn
    let z := B.M.toMap.splitOut B.valid.1 B.sphere (B.Γ iM) (B.Γ_cyc iM) B.fOut w
    rcases Map.splitOut_mem B.valid.1 B.sphere (B.Γ_cyc iM) w with hz | hz
    · exact (hpm_mem v).mpr ((B.Γ_nodes iM v).mpr ((hrim v).mp (c5 v hv z ((hout z).mpr hz) hlw)))
    · obtain ⟨u, hu, hlu⟩ := B.lab_of_onCycle hz
      have hlw' : B.M.lab z = some v := hlw
      rw [hlw'] at hlu; cases hlu
      exact (hpm_mem v).mpr ((B.Γ_nodes iM v).mpr ⟨hu, z, hlw'⟩)
  -- Peel 2: `buildSphereChildHost` + `l107Peel_from_host` on `(M₁, f_m, Γ_top1)`:
  obtain ⟨host₂⟩ := buildSphereChildHost p1.hM₁_valid p1.hM₁_sphere (B.l107Peel1Bdry m hm1) p1.hM₁_lt
    p1.surfCells1 p1.cellFace1 p1.isRef1 p1.refs1 p1.href1_faceA p1.hcell1_ord p1.hcell1_nd p1.hcell1_bdry
    p1.hcell1_faces p1.hcell1_ne_fm p1.hcell1_chords p1.hcell1_edges p1.hcell1_edisj p1.hcell1_np p1.hcell1_sh
    ports_m V_ctr E_ctr hpm_nd hpm_sub c2 hpm_app c3
    (fun e he c hc hec => by
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hc
      have hg := p1.hsurf1_get ⟨r, hr⟩; simp only [Fin.getElem_fin] at hg
      rw [hg] at hec; exact c4 e he (p1.orig1 ⟨r, hr⟩) (p1.horig1_out ⟨r, hr⟩) hec)
    hctr1_np
    (fun c hc v hv hvc => by
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hc
      have hg := p1.hsurf1_get ⟨r, hr⟩; simp only [Fin.getElem_fin] at hg
      rw [hg] at hvc
      exact (hpm_mem v).mpr ((B.Γ_nodes iM v).mpr ((hrim v).mp
        (c6 (p1.orig1 ⟨r, hr⟩) (p1.horig1_out ⟨r, hr⟩) v hv hvc))))
    (B.l107Peel1Top m hm1) hΓtop1_cyc hΓtop1_lab_some rev
  -- Connect `B.l107PeelMap m hm_le` / `otn₂` / `survAt` with Peel 2:
  have hMc_eq : B.l107PeelMap m hm_le = B.l107Peel2Map m hm1 := by
    unfold l107PeelMap; rw [dite_eq_right hm]
  have hMcF_eq : (B.l107Peel2Map m hm1).F = (B.l107PeelMap m hm_le).F :=
    congrArg (fun M : NodeMap => M.F) hMc_eq.symm
  let otn₂ : Fin (B.l107Peel1Map m hm1).F → Fin (B.l107PeelMap m hm_le).F := fun y =>
    hMcF_eq ▸ l107IdxFin (B.l107Peel2Kept m hm1) y (B.l107Peel2Kept_pos m hm1)
  have hotn_comp : ∀ z : Fin B.M.F, B.l107PeelOtn m hm_le z = otn₂ (otn₁ z) := fun z => by
    unfold l107PeelOtn; rw [dite_eq_right hm]
  have houter_eq : B.l107PeelOuterF m hm_le = otn₂ ((B.l107Peel1Map m hm1).t2
      (((B.l107Peel1Map m hm1).toMap.alignCycleToSide (B.l107Peel1Top m hm1) (B.l107Peel1Bdry m hm1))[0]'(by
        rw [Map.alignCycleToSide_length]; exact hΓtop1_cyc.1))) := by
    unfold l107PeelOuterF; rw [dite_eq_right hm]; rfl
  have hcenter_eq : B.l107PeelCenterF m hm_le = otn₂ (B.l107Peel1Bdry m hm1) := by
    unfold l107PeelCenterF; rw [dite_eq_right hm]
  let survAt : Fin (B.l107PeelOrdCells m hm_le).length → Fin p1.surfCells1.length := fun j =>
    let k := (B.l107PeelSurvKs m)[j.1]'(by simpa [l107PeelOrdCells] using j.2)
    (p1.horig1_surj k ((B.l107PeelSurvKs_mem m k).mp (List.getElem_mem _)).1).choose
  have hsurvAt_orig : ∀ j : Fin (B.l107PeelOrdCells m hm_le).length,
      p1.orig1 (survAt j) = (B.l107PeelSurvKs m)[j.1]'(by simpa [l107PeelOrdCells] using j.2) := fun j =>
    (p1.horig1_surj ((B.l107PeelSurvKs m)[j.1]'(by simpa [l107PeelOrdCells] using j.2))
      ((B.l107PeelSurvKs_mem m _).mp (List.getElem_mem _)).1).choose_spec
  have hsurvAt_inj : Function.Injective survAt := fun a b h => by
    have h1 : p1.orig1 (survAt a) = p1.orig1 (survAt b) := congrArg p1.orig1 h
    rw [hsurvAt_orig a, hsurvAt_orig b] at h1
    exact Fin.ext ((List.Nodup.getElem_inj_iff (B.l107PeelSurvKs_nodup m)).mp h1)
  have hsurvAt_mem : ∀ r : Fin p1.surfCells1.length,
      (∃ j, survAt j = r) ↔
        onChosenSide (B.l107Peel1Map m hm1).toMap (B.l107Peel1Top m hm1) (B.l107Peel1Bdry m hm1) (p1.cellFace1 r) := fun r => by
    rw [p1.hcellFace1_eq r, hΓtop1_in _ (p1.horig1_out r)]
    constructor
    · rintro ⟨j, rfl⟩
      rw [hsurvAt_orig j]
      exact ((B.l107PeelSurvKs_mem m _).mp (List.getElem_mem _)).2
    · intro htop
      have hk : p1.orig1 r ∈ B.l107PeelSurvKs m := (B.l107PeelSurvKs_mem m _).mpr ⟨p1.horig1_out r, htop⟩
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hk
      refine ⟨⟨idx, by simpa [l107PeelOrdCells] using hidx⟩, p1.horig1_inj ?_⟩
      rw [hsurvAt_orig ⟨idx, by simpa [l107PeelOrdCells] using hidx⟩]; exact hget
  obtain ⟨iso₂, intRef0, hiso₂_in, hiso₂_bdry, hiso₂_ctr, hR_trans, hord_le3, hbdry_two,
      hint_eq, hint_ne_out, hint_ne_ctr, hint_ne_bdry, hint_faces_disj, hint_chords_disj⟩ :=
    l107Peel_from_host p1.hM₁_valid p1.hM₁_sphere (B.l107Peel1Bdry m hm1)
      p1.surfCells1 p1.cellFace1 p1.isRef1 p1.refs1 p1.href1_faceA
      p1.hcell1_faces p1.hcell1_ne_fm p1.hcell1_chords ports_m V_ctr E_ctr hpm_nd hpm_sub hpm_app hctr1_np
      (B.l107Peel1Top m hm1) hΓtop1_cyc rev host₂ (B.l107Peel2Side m hm1)
      (l107ChildSideMask_getD (B.l107Peel1Map m hm1) (B.l107Peel1Top m hm1) (B.l107Peel1Bdry m hm1))
      (B.l107PeelMap m hm_le) hMc_eq otn₂
      (fun y hy => by
        exact (l107Fin_eq_rec_val hMcF_eq _).trans (l107IdxFin_val_of_mem (B.l107Peel2Kept_pos m hm1) hy))
      (B.l107PeelOuterF m hm_le) (B.l107PeelCenterF m hm_le) houter_eq hcenter_eq
      (B.l107PeelOrdCells m hm_le) survAt hsurvAt_inj hsurvAt_mem
      (fun j => by
        rw [B.l107PeelOrdCells_get m hm_le j, p1.hsurf1_get (survAt j), p1.hcellFace1_eq (survAt j)]
        dsimp only
        have hor := hsurvAt_orig j
        refine (Cell.mk.injEq _ _ _ _ _ _ _ _).mpr ⟨congrArg (fun k => B.cells[k].ports) hor.symm,
          congrArg (fun k => B.cells[k].verts) hor.symm,
          congrArg (fun k => B.cells[k].edges) hor.symm, ?_⟩
        rw [hotn_comp]; exact congrArg (fun k => (otn₂ (otn₁ (B.refs k).faceA)).1) hor.symm)
      (B.l107PeelIsInt m hm_le)
      (fun j => by
        dsimp only [l107PeelIsInt]; rw [decide_eq_true_eq]
        constructor
        · rintro ⟨houtB, htopB⟩
          have hr : p1.isRef1 (survAt j) = true := (p1.hisRef1_iff (survAt j)).mpr (by rw [hsurvAt_orig j]; exact houtB)
          refine ⟨hr, ?_⟩
          rw [p1.href1_faceB (survAt j) hr, hsurvAt_orig j]
          exact (hΓtop1_in _ houtB).mpr htopB
        · rintro ⟨hr, hsfs⟩
          have houtB : B.outM m (B.refs ((B.l107PeelSurvKs m)[j.1]'(by simpa [l107PeelOrdCells] using j.2))).faceB := by
            have := (p1.hisRef1_iff (survAt j)).mp hr; rwa [hsurvAt_orig j] at this
          rw [p1.href1_faceB (survAt j) hr, hsurvAt_orig j] at hsfs
          exact ⟨houtB, (hΓtop1_in _ houtB).mp hsfs⟩)
  -- Lift each cycle `Γ ⟨m + i, _⟩` through Peel 1 then Peel 2:
  have hring := fun i : Fin q =>
    B.l107Peel2_lift_rings hm hmq hm_le hm1 p1 hΓtop1_cyc hΓtop1_on hΓtop1_in
      otn₂ hotn_comp hcenter_eq iso₂ hiso₂_in hiso₂_bdry hiso₂_ctr i
  -- `hH_verts`, `hH_edges`, `hlab_otn`, `hNode_D`:
  obtain ⟨hH_verts', hH_edges'⟩ :=
    B.l107Peel2_H_verts_edges hm hm1 p1 hΓtop1_cyc hΓtop1_on hΓtop1_in V_ctr E_ctr rev
      (fun v hv => hpm_sub v (hports_m_eq.symm ▸ hv)) host₂
  have hlab_otn₂ : ∀ y : Fin (B.l107Peel1Map m hm1).F,
      onChosenSide (B.l107Peel1Map m hm1).toMap (B.l107Peel1Top m hm1) (B.l107Peel1Bdry m hm1) y →
      (B.l107PeelMap m hm_le).lab (otn₂ y) = (B.l107Peel1Map m hm1).lab y := fun y hy => by
    have h1 := iso₂.map_lab ((B.l107Peel1Map m hm1).toMap.splitIn p1.hM₁_valid.1 p1.hM₁_sphere
      (B.l107Peel1Top m hm1) hΓtop1_cyc (B.l107Peel1Bdry m hm1) y (Or.inl hy))
    have h2 := hiso₂_in y (Or.inl hy)
    have h3 : ((B.l107Peel1Map m hm1).splitSide p1.hM₁_valid p1.hM₁_sphere (B.l107Peel1Top m hm1) hΓtop1_cyc
        (B.l107Peel1Bdry m hm1)).lab
        ((B.l107Peel1Map m hm1).toMap.splitIn p1.hM₁_valid.1 p1.hM₁_sphere (B.l107Peel1Top m hm1) hΓtop1_cyc
          (B.l107Peel1Bdry m hm1) y (Or.inl hy)) = (B.l107Peel1Map m hm1).lab y :=
      congrArg (B.l107Peel1Map m hm1).lab (Map.splitOut_splitIn ..)
    exact (congrArg (B.l107PeelMap m hm_le).lab h2.symm).trans (h1.trans h3)
  have hlab_otn : ∀ z : Fin B.M.F, B.outM m z → B.inTop z →
      (B.l107PeelMap m hm_le).lab (B.l107PeelOtn m hm_le z) = B.M.lab z := fun z houtz htopz => by
    rw [hotn_comp z]
    exact (hlab_otn₂ (otn₁ z) ((hΓtop1_in z houtz).mpr htopz)).trans (p1.hlab₁_otn z (Or.inl houtz))
  have hNode_D : ∀ i : Fin q, ∀ v ∈ (B.D ⟨m + i.1, by wr_omega⟩).verts,
      (B.l107PeelMap m hm_le).IsNode v ↔ B.M.IsNode v := by
    intro i v hv; constructor
    · intro hn
      obtain ⟨w₂, hlw₂⟩ := (iso₂.isNode_iff v).mp hn
      have hn₁ : (B.l107Peel1Map m hm1).IsNode v :=
        ⟨(B.l107Peel1Map m hm1).toMap.splitOut p1.hM₁_valid.1 p1.hM₁_sphere
          (B.l107Peel1Top m hm1) hΓtop1_cyc (B.l107Peel1Bdry m hm1) w₂, hlw₂⟩
      obtain ⟨w₁, hlw₁⟩ := (p1.iso₁.isNode_iff v).mp hn₁
      exact ⟨B.M.toMap.splitOut B.valid.1 B.sphere (B.Γ iM) (B.Γ_cyc iM) B.fOut w₁, hlw₁⟩
    · intro hvn
      obtain ⟨c, hcΓ, hlc⟩ := (B.Γ_nodes ⟨m + i.1, by wr_omega⟩ v).mpr ⟨hv, hvn⟩
      exact ⟨B.l107PeelOtn m hm_le c,
        (hlab_otn c ((hout _).mpr (B.out_t2 (hMi i) hcΓ).1) (B.trace_in (hDtop i) hcΓ).1).trans hlc⟩
  have hint_chord' : ∀ (j : Fin (B.l107PeelOrdCells m hm_le).length) (hj : B.l107PeelIsInt m hm_le j = true),
      let k := (B.l107PeelSurvKs m)[j.1]'(B.l107PeelOrdCells_length m hm_le ▸ j.2)
      ∀ a ∈ B.cells[k].ports, ∀ b ∈ B.cells[k].ports, a ≠ b →
        (intRef0 j hj).chord a b = B.l107PeelOtn m hm_le ((B.refs k).chord a b) := fun j hj a ha b hb hab => by
    obtain ⟨hr, _, _, hC⟩ := hint_eq j hj
    have hp_eq : B.cells[p1.orig1 (survAt j)].ports =
        B.cells[(B.l107PeelSurvKs m)[j.1]'(B.l107PeelOrdCells_length m hm_le ▸ j.2)].ports :=
      congrArg (fun k => B.cells[k].ports) (hsurvAt_orig j)
    have ha0 : a ∈ B.cells[p1.orig1 (survAt j)].ports := hp_eq.symm ▸ ha
    have hb0 : b ∈ B.cells[p1.orig1 (survAt j)].ports := hp_eq.symm ▸ hb
    have ha1 : a ∈ p1.surfCells1[survAt j].ports := by rw [p1.hsurf1_get (survAt j)]; exact ha0
    have hb1 : b ∈ p1.surfCells1[survAt j].ports := by rw [p1.hsurf1_get (survAt j)]; exact hb0
    have h2 := p1.href1_chord (survAt j) hr a ha0 b hb0 hab
    rw [hC a ha1 b hb1 hab, h2, hsurvAt_orig j, hotn_comp]
  have htop_list_eq : (B.l107Peel1Top m hm1).map (fun c => ((B.l107Peel1Map m hm1).lab c).getD 0) = B.topList := by
    have hlab' : (B.l107Peel1Top m hm1).map (B.l107Peel1Map m hm1).lab = (B.Γ (top n)).map B.M.lab := hΓtop1_lab
    have h2 := congrArg (List.map fun o : Option ℕ => o.getD 0) hlab'
    simpa only [List.map_map, Function.comp_def, BandSphere.topList] using h2
  refine ⟨{
    H_c := host₂.H_c
    Ω_c := host₂.Ω_c
    intRef := intRef0
    hH_sub := host₂.hH_sub
    hΩ_eq := by rw [host₂.hΩ_eq, htop_list_eq]
    hΩ_nd := host₂.hΩ_nd
    hΩ_sub := host₂.hΩ_sub
    hR_host := hR_trans
    hord_le3 := hord_le3
    hbdry_two := hbdry_two
    hint_faceA_eq := fun j hj => by
      obtain ⟨hr, hA, _, _⟩ := hint_eq j hj
      rw [hA, p1.href1_faceA (survAt j) hr, p1.hcellFace1_eq (survAt j), hsurvAt_orig j, hotn_comp]
    hint_faceB_eq := fun j hj => by
      obtain ⟨hr, _, hB, _⟩ := hint_eq j hj
      rw [hB, p1.href1_faceB (survAt j) hr, hsurvAt_orig j, hotn_comp]
    hint_chord_eq := hint_chord'
    hint_ne_outer := hint_ne_out
    hint_ne_center := hint_ne_ctr
    hint_ne_bdry := hint_ne_bdry
    hint_faces_disj := hint_faces_disj
    hint_chords_disj := hint_chords_disj
    hH_verts := hH_verts'
    hH_edges := hH_edges'
    hD_cyc := fun i => by
      have hDc := B.D_cyc ⟨m + i.1, by wr_omega⟩
      have hDe : ∀ e ∈ (B.D ⟨m + i.1, by wr_omega⟩).edges, e ∈ host₂.H_c.edges := fun e he => by
        obtain ⟨k, hk⟩ := B.D_cov _ e he
        exact (hH_edges' e).mpr (Or.inr ⟨k, (hout _).mpr (B.cells_out_face (hMi i) he hk), B.cells_in_face (hDtop i) he hk, hk⟩)
      refine ⟨hDc, fun v hv => ?_, hDe⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv
      have heD : (B.D ⟨m + i.1, by wr_omega⟩).edges[idx]'(hDc.2.1.symm ▸ hidx) ∈ (B.D ⟨m + i.1, by wr_omega⟩).edges :=
        List.getElem_mem _
      have hJ := hDc.edge_joins ⟨idx, hDc.2.1.symm ▸ hidx⟩
      obtain ⟨hlt, h1, h2⟩ := host₂.hH_sub.2 _ (hDe _ heD)
      have heq : G.edge ⟨_, hDc.edge_lt ⟨idx, hDc.2.1.symm ▸ hidx⟩⟩ = G.edge ⟨_, hlt⟩ := rfl
      rw [heq] at hJ
      rcases hJ with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact h ▸ h1; exact h ▸ h2]
    hD_avoids_ctr := fun i e he hec => by
      obtain ⟨k, hk⟩ := B.D_cov ⟨m + i.1, by wr_omega⟩ e he
      exact c4 e hec k ((hout _).mpr (B.cells_out_face (hMi i) he hk)) hk
    hD_two_cells := fun i => by
      obtain ⟨k₁, k₂, hne, hk₁, hk₂, ⟨e₁, he₁, hke₁⟩, ⟨e₂, he₂, hke₂⟩⟩ :=
        (B.cells_on_side (ne_of_lt (hDtop i)) (side := B.fOpen) (fun _ hc => (B.trace_in (hDtop i) hc).1)).2.1
      have hm₁ : k₁ ∈ B.l107PeelSurvKs m :=
        (B.l107PeelSurvKs_mem m k₁).mpr ⟨(hout _).mpr (B.cells_out_face (hMi i) he₁ hke₁), hk₁⟩
      have hm₂ : k₂ ∈ B.l107PeelSurvKs m :=
        (B.l107PeelSurvKs_mem m k₂).mpr ⟨(hout _).mpr (B.cells_out_face (hMi i) he₂ hke₂), hk₂⟩
      obtain ⟨j₁, hj₁, hget₁⟩ := List.mem_iff_getElem.mp hm₁
      obtain ⟨j₂, hj₂, hget₂⟩ := List.mem_iff_getElem.mp hm₂
      have hlen : (B.l107PeelOrdCells m hm_le).length = (B.l107PeelSurvKs m).length := List.length_map _
      refine ⟨⟨j₁, hlen.symm ▸ hj₁⟩, ⟨j₂, hlen.symm ▸ hj₂⟩,
        fun h => hne (by have hv := Fin.mk.inj h; subst hv; rw [← hget₁, ← hget₂]), ?_, ?_⟩
      · rw [congrArg Cell.edges (B.l107PeelOrdCells_get m hm_le ⟨j₁, hlen.symm ▸ hj₁⟩)]
        exact ⟨e₁, he₁, by simpa [hget₁] using hke₁⟩
      · rw [congrArg Cell.edges (B.l107PeelOrdCells_get m hm_le ⟨j₂, hlen.symm ▸ hj₂⟩)]
        exact ⟨e₂, he₂, by simpa [hget₂] using hke₂⟩
    hD_int_cells := fun i j hex => B.l107Peel2_int_cells hm hmq hm_le i j hex
    hD_disj := fun i j hij => B.D_disj _ _ (fun h => hij (Fin.ext (by have := Fin.mk.inj h; wr_omega)))
    hΓ_cyc := fun i => (hring i).1
    hΓ_lab_some := fun i c hc => by
      have hmem : (B.l107PeelMap m hm_le).lab c ∈ (B.l107PeelRingTrace m q hmq i).map (B.l107PeelMap m hm_le).lab :=
        List.mem_map_of_mem hc
      rw [(hring i).2.1, List.mem_map] at hmem
      obtain ⟨c₀, hc₀, hlc⟩ := hmem
      obtain ⟨v, hv⟩ := hlab _ c₀ hc₀
      exact ⟨v, hlc.symm.trans hv⟩
    hΓ_nodes := fun i v => by
      constructor
      · rintro ⟨c, hc, hlc⟩
        have hmem : some v ∈ (B.l107PeelRingTrace m q hmq i).map (B.l107PeelMap m hm_le).lab :=
          List.mem_map.mpr ⟨c, hc, hlc⟩
        rw [(hring i).2.1, List.mem_map] at hmem
        obtain ⟨c₀, hc₀, hlc₀⟩ := hmem
        have h := (B.Γ_nodes _ v).mp ⟨c₀, hc₀, hlc₀⟩
        exact ⟨h.1, (hNode_D i v h.1).mpr h.2⟩
      · rintro ⟨hvD, hvn⟩
        obtain ⟨c₀, hc₀, hlc₀⟩ := (B.Γ_nodes _ v).mpr ⟨hvD, (hNode_D i v hvD).mp hvn⟩
        have hmem : some v ∈ (B.l107PeelRingTrace m q hmq i).map (B.l107PeelMap m hm_le).lab := by
          rw [(hring i).2.1]; exact List.mem_map.mpr ⟨c₀, hc₀, hlc₀⟩
        obtain ⟨c, hc, hlc⟩ := List.mem_map.mp hmem
        exact ⟨c, hc, hlc⟩
    hΓ_sep := fun i => (hring i).2.2.2.2.2.1
    hΓ_nested := fun i j hij c hc => by
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      have hlt_ij : (⟨m + i.1, by wr_omega⟩ : Fin (3 * n + 2)) < ⟨m + j.1, by wr_omega⟩ := by
        show m + i.1 < m + j.1; have : i.1 < j.1 := hij; wr_omega
      rw [(hring j).2.2.2.2.1 c₀ ((hout _).mpr (B.out_t2 (hMi i) hc₀).1) (B.trace_in (hDtop i) hc₀).1]
      exact (B.trace_in hlt_ij hc₀).1
    hΓ_match := fun i a b hab ha hb hmid j hj hed => by
      let idxD : Fin (3 * n + 2) := ⟨m + i.1, by wr_omega⟩
      let k := (B.l107PeelSurvKs m)[j.1]'(B.l107PeelOrdCells_length m hm_le ▸ j.2)
      have haM := (hNode_D i _ (List.getElem_mem a.2)).mp ha
      have hbM := (hNode_D i _ (List.getElem_mem b.2)).mp hb
      have hmidM : ∀ d : ℕ, 0 < d → d < (if a.1 < b.1 then b.1 - a.1 else b.1 + (B.D idxD).verts.length - a.1) →
          ¬ B.M.IsNode ((B.D idxD).verts[(a.1 + d) % (B.D idxD).verts.length]'
            (Nat.mod_lt _ (B.D_cyc idxD).1)) := fun d hd0 hdlt hn =>
        hmid d hd0 hdlt ((hNode_D i _ (List.getElem_mem _)).mpr hn)
      have ha_e : a.1 < (B.D idxD).edges.length := by rw [(B.D_cyc idxD).2.1]; exact a.2
      have hek : (B.D idxD).edges[a.1]'ha_e ∈ B.cells[k].edges := by
        have heq := congrArg Cell.edges (B.l107PeelOrdCells_get m hm_le j)
        rw [heq] at hed; exact hed
      obtain ⟨haP, hbP, hneP⟩ := cycle_consecutive_nodes_ports B.cell_edges B.cell_np B.cell_sh
        (B.D_cyc idxD) (fun e he => B.D_cov idxD e he) hab haM hbM hmidM hek
      have hch_eq := hint_chord' j hj _ haP _ hbP hneP
      dsimp only [idxD] at hch_eq
      have hkm := (B.l107PeelSurvKs_mem m k).mp (List.getElem_mem _)
      have hsf_ch := (B.refs k).chord_sameFace_faceA _ haP _ hbP hneP
      have hch_out : B.outM m ((B.refs k).chord _ _) :=
        (hout _).mpr ((Map.onChosenSide_of_sameFace hsf_ch).mpr ((hout _).mp hkm.1))
      have hch_top : B.inTop ((B.refs k).chord _ _) :=
        (Map.onChosenSide_of_sameFace hsf_ch).mpr hkm.2
      rw [hch_eq, (hring i).2.2.1 _ hch_out (Or.inl hch_top)]
      exact B.match_of idxD a b hab haM hbM hmidM k rfl hek
    hNode_D := hNode_D
    hCell_sfs := fun i j hfk => by
      let k := (B.l107PeelSurvKs m)[j.1]'(B.l107PeelOrdCells_length m hm_le ▸ j.2)
      have hfe : (⟨(B.l107PeelOrdCells m hm_le)[j].face, hfk⟩ : Fin (B.l107PeelMap m hm_le).F) =
          B.l107PeelOtn m hm_le (B.refs k).faceA :=
        Fin.ext (congrArg Cell.face (B.l107PeelOrdCells_get m hm_le j))
      have hkm := (B.l107PeelSurvKs_mem m k).mp (List.getElem_mem _)
      rw [hfe]
      exact (hring i).2.2.2.2.1 _ hkm.1 hkm.2
    hFlag_sfs := fun i v => by
      constructor
      · rintro ⟨z, hlz, hsfs⟩
        obtain ⟨z₁, hz₁_top, rfl, hsfs₁⟩ := (hring i).2.2.2.2.2.2 z hsfs
        rw [hlab_otn₂ z₁ hz₁_top] at hlz
        let x₁ := p1.iso₁.equiv.symm z₁
        let z₀ := B.M.toMap.splitOut B.valid.1 B.sphere (B.Γ iM) (B.Γ_cyc iM) B.fOut x₁
        have hlab_x : (B.M.splitSide B.valid B.sphere (B.Γ iM) (B.Γ_cyc iM) B.fOut).lab x₁ = some v := by
          rw [← p1.iso₁.map_lab x₁, p1.iso₁.equiv.apply_symm_apply z₁]; exact hlz
        by_cases hzo : onChosenSide B.M.toMap (B.Γ iM) B.fOut z₀
        · have hx₁ : x₁ = B.M.toMap.splitIn B.valid.1 B.sphere (B.Γ iM) (B.Γ_cyc iM) B.fOut z₀ (Or.inl hzo) :=
            Map.splitOut_injective B.valid.1 B.sphere (B.Γ_cyc iM) (Map.splitOut_splitIn ..).symm
          have hz₁_eq : z₁ = otn₁ z₀ := by
            calc z₁ = p1.iso₁.equiv x₁ := (p1.iso₁.equiv.apply_symm_apply z₁).symm
              _ = otn₁ z₀ := by rw [hx₁, p1.hiso₁_in]
          rw [hz₁_eq] at hz₁_top hsfs₁
          have hout₀ : B.outM m z₀ := (hout z₀).mpr hzo
          have htop₀ : B.inTop z₀ := (hΓtop1_in z₀ hout₀).mp hz₁_top
          have hΓ₁_bdry := (p1.lift1 ⟨m + i.1, by wr_omega⟩ (hMi i)).2.2.2.2 z₀ hout₀
          exact Or.inl ⟨z₀, hout₀, htop₀, hlab_x, (hΓ₁_bdry.mp hsfs₁.symm).symm⟩
        · exact Or.inr ⟨v, by
            change v ∈ ports_m; rw [hports_m_eq]
            exact l107_splitBdry_lab_mem B.valid B.sphere (B.Γ_cyc iM) hzo hlab_x, rfl⟩
      · rintro (⟨z₀, hout₀, htop₀, hlz₀, hsfs₀⟩ | ⟨c, hc, rfl⟩)
        · exact ⟨B.l107PeelOtn m hm_le z₀, (hlab_otn z₀ hout₀ htop₀).trans hlz₀,
            ((hring i).2.2.2.2.1 z₀ hout₀ htop₀).mpr hsfs₀⟩
        · have happ := (hR_trans.2.2.2.2.1 _ List.mem_cons_self).2.2.2.2
          obtain ⟨r, hfr, pos, _, _, hlab_r⟩ := happ
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hc
          refine ⟨(B.l107PeelMap m hm_le).faceStep^[pos ⟨idx, hidx⟩] r, hlab_r ⟨idx, hidx⟩, ?_⟩
          have hsf : (B.l107PeelMap m hm_le).SameFace
              ((B.l107PeelMap m hm_le).faceStep^[pos ⟨idx, hidx⟩] r) (B.l107PeelCenterF m hm_le) :=
            ((B.l107PeelMap m hm_le).sameFace_faceStep_iterate r (pos ⟨idx, hidx⟩)).symm.trans hfr.symm
          exact (Map.sameFace_iff_eqvGen.mp hsf).mono fun _ _ hf => Or.inl hf
  }⟩

/-! ## 4. Unified entry point (`BandSphere.l107PeelHost`) -/

public theorem l107PeelHost {m q : ℕ} (hmq : m + q ≤ 3 * n) (V_ctr E_ctr : List ℕ) (rev : Bool)
    (c1 : ∀ v ∈ B.rimN m, v ∈ V_ctr) (c2 : ∀ v ∈ V_ctr, v < G.n)
    (c3 : ∀ e ∈ E_ctr, ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ V_ctr ∧ (G.edge ⟨e, h⟩).2 ∈ V_ctr)
    (c4 : ∀ e ∈ E_ctr, ∀ k : Fin B.cells.length, B.outM m (B.refs k).faceA → e ∉ B.cells[k].edges)
    (c5 : ∀ v ∈ V_ctr, ∀ z, B.outM m z → B.M.lab z = some v → v ∈ B.rimN m)
    (c6 : ∀ k : Fin B.cells.length, B.outM m (B.refs k).faceA →
      ∀ v ∈ V_ctr, v ∈ B.cells[k].verts → v ∈ B.rimN m) :
    Nonempty (B.L107PeelHost m q hmq V_ctr E_ctr rev) := by
  by_cases hm : m = 0
  · subst hm; exact B.l107PeelHost_zero hmq V_ctr E_ctr rev c1 c2 c3 c4 c5 c6
  · exact B.l107PeelHost_pos hm hmq V_ctr E_ctr rev c1 c2 c3 c4 c5 c6

end BandSphere

end MinorDecomp
