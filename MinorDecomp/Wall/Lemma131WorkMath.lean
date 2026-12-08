module

public import MinorDecomp.Wall.Lemma131SphereMath
import MinorDecomp.Wram.FastArithHook

/-!
# Concrete working-cylinder assembly (`buildWallSphereDataConcrete`) for Lemma 13.1

Completes the bridge from the two concrete `traceSideScan` peels (`side₁` along `Γ_e` on `T.map`,
`side₂` along `Γ_work_sph` on `M_sph`) to a full `WallSphereData` matching `concreteSphereRend`,
`concreteVsWork`, `concreteEdgesWork`, `concreteWorkSociety`, and `concreteWorkRend`.
-/

namespace MinorDecomp

private lemma list_idxOf_map_inj {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hf : Function.Injective f) (l : List α) (a : α) :
    (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.idxOf_cons, beq_iff_eq, hf.eq_iff]
    by_cases h : x = a <;> simp [h, hf.eq_iff, ih]

open Classical in
private lemma sphereStep_map_transport {G : Graph} {σ : ℕ} {Z : Finset ℕ} [DecidablePred (· ∈ Z)]
    {B : Wall G (6 * σ + 21) (6 * σ + 21)} {hdisjZ : Disjoint B.verts (Z : Set ℕ)}
    {R_cyl : Rendition} {T : TracedMap (B.toDeleteVerts hdisjZ).compassSociety R_cyl}
    {Γ_e Γ_w : List (Fin T.map.F)}
    (S : SphereStepData Z B hdisjZ T Γ_e Γ_w)
    (M1 M2 : NodeMap) (hM : M1 = M2)
    (h1 : M2 = S.M_sph) :
    let Γ_t : List (Fin M1.F) := (hM.trans h1).symm ▸ S.Γ_work_sph
    let fe_t : Fin M1.F := (hM.trans h1).symm ▸ S.f_e
    let fext_t : Fin M1.F := (hM.trans h1).symm ▸ S.f_ext
    M1.eulerChar = 2 ∧
    M1.IsCycle Γ_t ∧
    S.Ω_work = Γ_t.filterMap M1.lab ∧
    ¬ M1.toMap.SameFaceSide Γ_t fe_t fext_t ∧
    (∀ c ∈ S.R_sph.cells, ∀ hcf : c.face < M1.F,
      M1.toMap.SameFaceSide Γ_t fext_t ⟨c.face, hcf⟩ → c.ports.length ≤ 3) ∧
    (∀ i : Fin R_cyl.cells.length, T.onDiskSide Γ_w (T.shrunkFace (fun _ => false) i) →
      ∃ c ∈ S.R_sph.cells, ∃ hcf : c.face < M1.F,
        M1.toMap.SameFaceSide Γ_t fext_t ⟨c.face, hcf⟩ ∧
        c.IsOrdinary ∧ ∀ v ∈ R_cyl.cells[i].ports, v ∈ (B.toDeleteVerts hdisjZ).compassVerts → v ∈ c.ports) ∧
    Γ_t.map Fin.val = S.Γ_work_sph.map Fin.val ∧
    fe_t.1 = S.f_e.1 ∧
    fext_t.1 = S.f_ext.1 := by
  subst hM; subst h1
  exact ⟨S.hMs_χ, S.hΓws_cyc, S.hΩw_eq, S.hf_sep, S.hext_ord, S.hext_cell_of, rfl, rfl, rfl⟩

private lemma sphereStep_sides_transport {G : Graph} {Z : Finset ℕ}
    (R : SurfaceRendition) (M : NodeMap) (hM : R.map = M)
    (Γ : List (Fin M.F)) (fe : Fin M.F)
    (vs : List ℕ) (ew : List (Fin G.m))
    (h1 : ∀ c ∈ Γ, ∃ v, M.lab c = some v)
    (h2 : ∀ v : ℕ, v ∈ vs ↔
      v ∈ Finset.range G.n \ Z ∧
        ((∃ z : Fin M.F, M.lab z = some v ∧
            (M.toMap.SameFaceSide Γ fe z ∨ M.toMap.SameFaceSide Γ fe (M.t2 z))) ∨
         ∃ c ∈ R.cells, ∃ hc : c.face < M.F, M.toMap.SameFaceSide Γ fe ⟨c.face, hc⟩ ∧ v ∈ c.verts))
    (h3 : ∀ e : Fin G.m, e ∈ ew ↔
      ∃ c ∈ R.cells, ∃ hc : c.face < M.F, M.toMap.SameFaceSide Γ fe ⟨c.face, hc⟩ ∧ e.1 ∈ c.edges) :
    let Γ_t : List (Fin R.map.F) := (hM.trans rfl).symm ▸ Γ
    let fe_t : Fin R.map.F := (hM.trans rfl).symm ▸ fe
    (∀ c ∈ Γ_t, ∃ v, R.map.lab c = some v) ∧
    (∀ v : ℕ, v ∈ vs ↔
      v ∈ Finset.range G.n \ Z ∧
        ((∃ z : Fin R.map.F, R.map.lab z = some v ∧
            (R.map.toMap.SameFaceSide Γ_t fe_t z ∨
             R.map.toMap.SameFaceSide Γ_t fe_t (R.map.t2 z))) ∨
         ∃ c ∈ R.cells, ∃ hc : c.face < R.map.F,
           R.map.toMap.SameFaceSide Γ_t fe_t ⟨c.face, hc⟩ ∧ v ∈ c.verts)) ∧
    (∀ e : Fin G.m, e ∈ ew ↔
      ∃ c ∈ R.cells, ∃ hc : c.face < R.map.F,
        R.map.toMap.SameFaceSide Γ_t fe_t ⟨c.face, hc⟩ ∧ e.1 ∈ c.edges) := by
  cases R with | mk mapR cellsR =>
  dsimp only at hM; subst hM
  exact ⟨h1, h2, h3⟩

open Classical in
/-- Helper 2 for `buildWallSphereDataConcrete`: peels `S.M_sph` along `Γ_ws'` (`= alignCycleToSide`)
to build the concrete `WallSphereData`. -/
private lemma buildWorkStepConcrete {G : Graph} {σ : ℕ} (hσ : 10 ≤ σ)
    {Z : Finset ℕ} [DecidablePred (· ∈ Z)]
    (B : Wall G (6 * σ + 21) (6 * σ + 21)) (hdisjZ : Disjoint B.verts (Z : Set ℕ))
    {R0 R_cyl : Rendition}
    (hR0_len : R_cyl.cells.length = R0.cells.length)
    (hR0_ports : ∀ i : Fin R_cyl.cells.length, R_cyl.cells[i].ports = (R0.cells[i.1]'(hR0_len ▸ i.2)).ports)
    (hR0_edges : ∀ i : Fin R_cyl.cells.length, R_cyl.cells[i].edges = (R0.cells[i.1]'(hR0_len ▸ i.2)).edges)
    (hR_cyl : R_cyl.IsRendition (B.toDeleteVerts hdisjZ).compassSociety)
    (hOrd : R_cyl.IsOrdinary)
    (T : TracedMap (B.toDeleteVerts hdisjZ).compassSociety R_cyl)
    (compEdgeToG : List ℕ)
    (Γ_e Γ_w : List (Fin T.map.F))
    (S : SphereStepData Z B hdisjZ T Γ_e Γ_w)
    (hS_ports : ∀ i : Fin R_cyl.cells.length, S.cellPorts₁ i = R_cyl.cells[i].ports)
    (hS_verts : ∀ i : Fin R_cyl.cells.length, (S.mkSphCell i).verts = (R0.cells[i.1]'(hR0_len ▸ i.2)).verts)
    (hS_edges : ∀ i : Fin R_cyl.cells.length, (S.mkSphCell i).edges =
      (List.range G.m).filter fun e =>
        @decide (∃ j ∈ (R0.cells[i.1]'(hR0_len ▸ i.2)).edges, compEdgeToG.getD j 0 = e) (Classical.propDecidable _))
    (hS_edgeToG : ∀ j : Fin (B.toDeleteVerts hdisjZ).compassGraph.m, (S.edgeToG j).1 = compEdgeToG.getD j.1 0)
    (keptSphIdxs0 : List (Fin R0.cells.length))
    (hkeptSph0 : ∀ i : Fin R0.cells.length, i ∈ keptSphIdxs0 ↔
      T.onDiskSide Γ_e (T.shrunkFace (fun _ => false) ⟨i.1, hR0_len.symm ▸ i.2⟩))
    (hkeptSph0_nd : keptSphIdxs0.Nodup)
    (cellFace₁0 : Fin R0.cells.length → Fin S.M_sph.F)
    (hcellFace₁0 : ∀ i : Fin R0.cells.length, cellFace₁0 i = S.cellFace₁ ⟨i.1, hR0_len.symm ▸ i.2⟩)
    (side₂ : List ℕ)
    (hside₂ : ∀ z : Fin S.M_sph.F, side₂.getD z.1 0 = 1 ↔ S.M_sph.toMap.SameFaceSide S.Γ_work_sph S.f_e z)
    (Γ_ws' : List (Fin S.M_sph.F))
    (hΓws'_eq : Γ_ws' = S.M_sph.toMap.alignCycleToSide S.Γ_work_sph S.f_e)
    (hΓws'_pos : 0 < Γ_ws'.length)
    (hf_work_lt : (keptFlagsBySide S.M_sph.toMap side₂).idxOf (S.M_sph.t2 (Γ_ws'[0]'hΓws'_pos)) <
      (concretePeelMap S.M_sph Γ_ws' (keptFlagsBySide S.M_sph.toMap side₂)).F)
    (hf_e_work_lt : (keptFlagsBySide S.M_sph.toMap side₂).idxOf S.f_e <
      (concretePeelMap S.M_sph Γ_ws' (keptFlagsBySide S.M_sph.toMap side₂)).F) :
    let kept₂ := keptFlagsBySide S.M_sph.toMap side₂
    let M_work0 := concretePeelMap S.M_sph Γ_ws' kept₂
    let f_work : Fin M_work0.F := ⟨kept₂.idxOf (S.M_sph.t2 (Γ_ws'[0]'hΓws'_pos)), hf_work_lt⟩
    let f_e_work : Fin M_work0.F := ⟨kept₂.idxOf S.f_e, hf_e_work_lt⟩
    let annIdxs0 : List (Fin R0.cells.length) :=
      keptSphIdxs0.filter fun i => side₂.getD (cellFace₁0 i).1 0 == 1
    let cellFace₂0 : Fin R0.cells.length → Fin M_work0.F := fun i =>
      let idx := kept₂.idxOf (cellFace₁0 i)
      if h : idx < M_work0.F then ⟨idx, h⟩ else f_work
    let vs_work := concreteVsWork G Z M_work0 S.c_e R0 annIdxs0
    let edges_work := concreteEdgesWork G S.c_e R0 compEdgeToG annIdxs0
    let S_work := concreteWorkSociety G vs_work edges_work S.Ω_work
    let R_work := concreteWorkRend M_work0 f_work f_e_work S.Ω_e S.c_e R0 compEdgeToG annIdxs0 cellFace₂0 vs_work edges_work
    ∃ D : WallSphereData Z B hdisjZ T Γ_e Γ_w,
      D.R_sph = S.R_sph ∧
      D.Γ_work_sph.map Fin.val = S.Γ_work_sph.map Fin.val ∧
      D.f_e.1 = S.f_e.1 ∧
      D.f_ext.1 = S.f_ext.1 ∧
      D.S_work = S_work ∧
      D.R_work = R_work ∧
      D.vs_work = vs_work ∧
      D.edges_work = edges_work ∧
      (∀ j : Fin (B.toDeleteVerts hdisjZ).compassGraph.m,
        D.annEdgeMap j = (edges_work.map Fin.val).idxOf (compEdgeToG.getD j.1 0)) ∧
      (∀ c ∈ D.Γ_work_sph, ∃ v, D.R_sph.map.lab c = some v) ∧
      (∀ v : ℕ, v ∈ D.vs_work ↔
        v ∈ Finset.range G.n \ Z ∧
          ((∃ z : Fin D.R_sph.map.F, D.R_sph.map.lab z = some v ∧
              (D.R_sph.map.toMap.SameFaceSide D.Γ_work_sph D.f_e z ∨
               D.R_sph.map.toMap.SameFaceSide D.Γ_work_sph D.f_e (D.R_sph.map.t2 z))) ∨
           ∃ c ∈ D.R_sph.cells, ∃ hc : c.face < D.R_sph.map.F,
             D.R_sph.map.toMap.SameFaceSide D.Γ_work_sph D.f_e ⟨c.face, hc⟩ ∧ v ∈ c.verts)) ∧
      (∀ e : Fin G.m, e ∈ D.edges_work ↔
        ∃ c ∈ D.R_sph.cells, ∃ hc : c.face < D.R_sph.map.F,
          D.R_sph.map.toMap.SameFaceSide D.Γ_work_sph D.f_e ⟨c.face, hc⟩ ∧ e.1 ∈ c.edges) := by
  subst hΓws'_eq
  intro kept₂ M_work0 f_work f_e_work annIdxs0 cellFace₂0 vs_work edges_work S_work R_work
  let B_Z := B.toDeleteVerts hdisjZ
  let V_off : Finset ℕ := Finset.range G.n \ Z
  let arcChoice : Fin R_cyl.cells.length → Bool := fun _ => false
  have hh2 : 2 ≤ 6 * σ + 21 := by wr_omega
  have hcomp_off : ∀ v ∈ B_Z.compassVerts, v ∈ V_off := fun v hv => by
    have := B.compassVerts_disjoint_deleteVerts hh2 hh2 hdisjZ v hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr this.1, this.2⟩
  obtain ⟨e₂, f_work', he₂_val, _, hf_work'_val, hMw0_v, hMw0_χ, hMw0_lab, _, _, _, _,
      hMw0_fwlen, hMw0_fwstep, hMw0_unt⟩ :=
    concretePeelMap_spec S.hMs_v S.hMs_χ S.hΓws_cyc S.f_e side₂ hside₂
  have hf_work_eq : f_work = f_work' := Fin.ext hf_work'_val.symm
  let Γ_ws_al := S.M_sph.toMap.alignCycleToSide S.Γ_work_sph S.f_e
  have hΓws_sfs := S.M_sph.toMap.alignCycleToSide_sameFaceSide_iff S.Γ_work_sph S.f_e
  have hΓws_len : Γ_ws_al.length = S.Γ_work_sph.length := S.M_sph.toMap.alignCycleToSide_length S.Γ_work_sph S.f_e
  have hΓws_lab : ∀ i (hi : i < Γ_ws_al.length), S.M_sph.lab (Γ_ws_al[i]'hi) = S.M_sph.lab (S.Γ_work_sph[i]'(hΓws_len ▸ hi)) :=
    fun i hi => S.M_sph.alignCycleToSide_lab S.hMs_v S.Γ_work_sph S.f_e i hi
  have hΩw_len : S.Ω_work.length = S.Γ_work_sph.length :=
    S.hΩw_eq ▸ filterMap_some_length S.M_sph.lab S.Γ_work_sph S.hΓws_lab_ex
  have hΩw_get : ∀ i (hi : i < S.Γ_work_sph.length), S.M_sph.lab (S.Γ_work_sph[i]'hi) = some (S.Ω_work[i]'(hΩw_len.symm ▸ hi)) :=
    fun i hi => by
      have h := filterMap_some_getElem S.M_sph.lab S.Γ_work_sph S.hΓws_lab_ex i hi
      simpa only [← S.hΩw_eq] using h
  have hΩw_app0 : M_work0.AppearsAround f_work S.Ω_work := by
    rw [hf_work_eq]
    refine ⟨f_work', M_work0.sameFace_refl f_work', fun i => i.1, fun _ _ h => h, ?_, ?_⟩
    · intro i; rw [hMw0_fwlen, hΓws_len, ← hΩw_len]; exact i.2
    · intro i
      have hi' : i.1 < Γ_ws_al.length := by rw [hΓws_len, ← hΩw_len]; exact i.2
      rw [(hMw0_fwstep ⟨i.1, hi'⟩).2, Fin.getElem_fin, hΓws_lab i.1 hi']
      exact hΩw_get i.1 (hΓws_len ▸ hi')
  have hMw0_node_sph : ∀ v, M_work0.IsNode v → S.M_sph.IsNode v := fun v ⟨x, hx⟩ =>
    ⟨kept₂[x], by rwa [concretePeelMap_lab] at hx⟩
  let toR0 : Fin R_cyl.cells.length → Fin R0.cells.length := fun i => ⟨i.1, hR0_len ▸ i.2⟩
  let fromR0 : Fin R0.cells.length → Fin R_cyl.cells.length := fun i => ⟨i.1, hR0_len.symm ▸ i.2⟩
  let annCell : Fin R_cyl.cells.length → Prop := fun i =>
    T.onDiskSide Γ_e (T.shrunkFace arcChoice i) ∧ T.onOuterSide Γ_w (T.shrunkFace arcChoice i)
  let annIdxs : List (Fin R_cyl.cells.length) := annIdxs0.map fromR0
  have hannIdxs_nd : annIdxs.Nodup :=
    (hkeptSph0_nd.filter _).map fun a b (h : fromR0 a = fromR0 b) =>
      Fin.ext (congrArg (fun x : Fin R_cyl.cells.length => x.1) h)
  have hmem_annIdxs : ∀ i : Fin R_cyl.cells.length, i ∈ annIdxs ↔ annCell i := by
    intro i
    simp only [annIdxs, annIdxs0, List.mem_map, List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
      have h1 : T.onDiskSide Γ_e (T.shrunkFace arcChoice (fromR0 j)) := (hkeptSph0 j).mp hj1
      have h2 : T.onOuterSide Γ_w (T.shrunkFace arcChoice (fromR0 j)) := by
        rw [hcellFace₁0 j] at hj2
        exact (S.hcell_side_iff (fromR0 j) h1).1.mp ((hside₂ _).mp hj2)
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨toR0 i, ⟨(hkeptSph0 (toR0 i)).mpr h1, ?_⟩, Fin.ext rfl⟩
      rw [hcellFace₁0 (toR0 i)]
      exact (hside₂ _).mpr ((S.hcell_side_iff i h1).1.mpr h2)
  have hfe_keep₂ : S.M_sph.toMap.SameFaceSide Γ_ws_al S.f_e S.f_e := .refl _
  have hf_e_work_eq : f_e_work = e₂ ⟨S.f_e, Or.inl hfe_keep₂⟩ :=
    Fin.ext (he₂_val ⟨S.f_e, Or.inl hfe_keep₂⟩).symm
  have hfe_work_ne_fw : ¬ M_work0.SameFace f_e_work f_work := by
    rw [hf_e_work_eq, hf_work_eq]; intro h; exact (hMw0_unt S.f_e hfe_keep₂).choose_spec.1 h.symm
  have hfe_work_app : M_work0.AppearsAround f_e_work S.Ω_e := by
    rw [hf_e_work_eq]; exact (hMw0_unt S.f_e hfe_keep₂).choose_spec.2.2.2.2 S.Ω_e S.hΩe_app
  let cellFace₂ : Fin R_cyl.cells.length → Fin M_work0.F := fun i => cellFace₂0 (toR0 i)
  have hcellFace₂_eq : ∀ i, ∀ hi : annCell i,
      cellFace₂ i = e₂ ⟨S.cellFace₁ i, Or.inl ((hΓws_sfs _ _).mpr ((S.hcell_side_iff i hi.1).1.mpr hi.2))⟩ := by
    intro i hi
    apply Fin.ext
    have hmem : S.cellFace₁ i ∈ kept₂ :=
      (keptFlagsBySide_spec S.Γ_work_sph S.f_e side₂ hside₂).2 _ |>.mpr (Or.inl ((S.hcell_side_iff i hi.1).1.mpr hi.2))
    have hlt : kept₂.idxOf (S.cellFace₁ i) < M_work0.F := List.idxOf_lt_length_of_mem hmem
    change (if h : kept₂.idxOf (cellFace₁0 (toR0 i)) < M_work0.F then ⟨_, h⟩ else f_work).1 = _
    rw [hcellFace₁0 (toR0 i), dite_eq_left hlt, he₂_val]
  have hcellFace₂_app : ∀ i, annCell i → M_work0.AppearsAround (cellFace₂ i) (S.cellPorts₁ i) := fun i hi => by
    rw [hcellFace₂_eq i hi]
    exact (hMw0_unt _ ((hΓws_sfs _ _).mpr ((S.hcell_side_iff i hi.1).1.mpr hi.2))).choose_spec.2.2.2.2 _ (S.hcellPorts₁_spec i hi.1).2.2.2
  have hcellFace₂_ne_fw : ∀ i, annCell i → ¬ M_work0.SameFace (cellFace₂ i) f_work := fun i hi hsf => by
    rw [hcellFace₂_eq i hi, hf_work_eq] at hsf
    exact (hMw0_unt _ ((hΓws_sfs _ _).mpr ((S.hcell_side_iff i hi.1).1.mpr hi.2))).choose_spec.1 hsf.symm
  have hcellFace₂_ne_fe : ∀ i, annCell i → ¬ M_work0.SameFace (cellFace₂ i) f_e_work := fun i hi hsf => by
    rw [hcellFace₂_eq i hi, hf_e_work_eq] at hsf
    exact S.hcellFace₁_ne_fe i hi.1 (((hMw0_unt S.f_e hfe_keep₂).choose_spec.2.2.2.1 _).mp hsf.symm).symm
  have hcellFace₂_disj : ∀ ia ib, annCell ia → annCell ib → ia ≠ ib →
      ¬ M_work0.SameFace (cellFace₂ ia) (cellFace₂ ib) := fun ia ib hia hib hne hsf => by
    rw [hcellFace₂_eq ia hia, hcellFace₂_eq ib hib] at hsf
    exact S.hcellFace₁_disj ia ib hia.1 hib.1 hne
      (((hMw0_unt _ ((hΓws_sfs _ _).mpr ((S.hcell_side_iff ia hia.1).1.mpr hia.2))).choose_spec.2.2.2.1 _).mp hsf)
  have hvs_nd : vs_work.Nodup := (List.nodup_range).filter _
  have hmem_vs : ∀ v, v ∈ vs_work ↔
      v ∈ V_off ∧ (M_work0.IsNode v ∨ v ∈ S.c_e.verts ∨ ∃ i ∈ annIdxs, v ∈ (S.mkSphCell i).verts) := by
    intro v
    simp only [vs_work, concreteVsWork, List.mem_filter, List.mem_range, decide_eq_true_eq,
      V_off, Finset.mem_sdiff, Finset.mem_range]
    have hex : (∃ i ∈ annIdxs0, v ∈ R0.cells[i].verts) ↔ ∃ i ∈ annIdxs, v ∈ (S.mkSphCell i).verts := by
      simp only [annIdxs, List.mem_map]
      exact ⟨fun ⟨i, hi, hvi⟩ => ⟨fromR0 i, ⟨i, hi, rfl⟩, by rw [hS_verts (fromR0 i)]; exact hvi⟩,
        fun ⟨_, ⟨i, hi, rfl⟩, hvi⟩ => ⟨i, hi, by rw [hS_verts (fromR0 i)] at hvi; exact hvi⟩⟩
    rw [hex]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
  have hMw0_node_vs : ∀ v, M_work0.IsNode v → v ∈ vs_work := fun v hv =>
    (hmem_vs v).mpr ⟨hcomp_off v (S.hMs_node_comp v (hMw0_node_sph v hv)), Or.inl hv⟩
  have hce_v_vs : ∀ v ∈ S.c_e.verts, v ∈ vs_work := fun v hv =>
    (hmem_vs v).mpr ⟨((S.hce_verts_iff v).mp hv).1, Or.inr (Or.inl hv)⟩
  have hann_v_vs : ∀ i, annCell i → ∀ v ∈ (S.mkSphCell i).verts, v ∈ vs_work := fun i hi v hv => by
    have hv' := hv; rw [S.hmkSph_verts i] at hv'
    exact (hmem_vs v).mpr ⟨hcomp_off v (of_decide_eq_true (List.mem_filter.mp hv').2),
      Or.inr (Or.inr ⟨i, (hmem_annIdxs i).mpr hi, hv⟩)⟩
  have hedges_work_nd : edges_work.Nodup := (List.nodup_finRange G.m).filter _
  have hmem_ew : ∀ e : Fin G.m, e ∈ edges_work ↔ e.1 ∈ S.c_e.edges ∨ ∃ i ∈ annIdxs, e.1 ∈ (S.mkSphCell i).edges := by
    intro e
    simp only [edges_work, concreteEdgesWork, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    have hex : (∃ i ∈ annIdxs0, ∃ j ∈ R0.cells[i].edges, compEdgeToG.getD j 0 = e.1) ↔
        ∃ i ∈ annIdxs, e.1 ∈ (S.mkSphCell i).edges := by
      simp only [annIdxs, List.mem_map]
      constructor
      · rintro ⟨i0, hi0, j, hj, hjeq⟩
        refine ⟨fromR0 i0, ⟨i0, hi0, rfl⟩, ?_⟩
        simp only [hS_edges (fromR0 i0), List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨e.2, j, hj, hjeq⟩
      · rintro ⟨_, ⟨i0, hi0, rfl⟩, hmem⟩
        simp only [hS_edges (fromR0 i0), List.mem_filter, List.mem_range, decide_eq_true_eq] at hmem
        obtain ⟨_, j, hj, hjeq⟩ := hmem
        exact ⟨i0, hi0, j, hj, hjeq⟩
    rw [hex]
  have hR_work_ok : R_work.IsRendition S_work := by
    have hprov := prove_work_isRendition B hdisjZ hR_cyl T Γ_e Γ_w S hcomp_off M_work0 hMw0_v hMw0_χ
      f_work hΩw_app0 hMw0_node_sph annCell (fun _ hi => hi.1) annIdxs hannIdxs_nd hmem_annIdxs
      f_e_work hfe_work_ne_fw hfe_work_app cellFace₂ hcellFace₂_app hcellFace₂_ne_fw
      hcellFace₂_ne_fe hcellFace₂_disj vs_work hvs_nd hmem_vs hMw0_node_vs hce_v_vs hann_v_vs
      edges_work hmem_ew
    have hEqR : R_work =
        { map := M_work0.relabelNodes (fun v => vs_work.idxOf v)
          outer := f_work.1
          cells :=
            { ports := S.Ω_e.map (fun v => vs_work.idxOf v)
              verts := S.c_e.verts.map (fun v => vs_work.idxOf v)
              edges := ((List.finRange edges_work.length).filter fun k =>
                decide ((edges_work[k]).1 ∈ S.c_e.edges)).map Fin.val
              face := f_e_work.1 } ::
            annIdxs.map (fun i =>
              { ports := (S.cellPorts₁ i).map (fun v => vs_work.idxOf v)
                verts := (S.mkSphCell i).verts.map (fun v => vs_work.idxOf v)
                edges := ((List.finRange edges_work.length).filter fun k =>
                  decide ((edges_work[k]).1 ∈ (S.mkSphCell i).edges)).map Fin.val
                face := (cellFace₂ i).1 })
          center := 0 } := by
      simp only [R_work, concreteWorkRend, annIdxs, List.map_map]
      congr 2
      apply List.map_congr_left; intro i0 _
      simp only [Function.comp_apply, cellFace₂]
      have h1 : S.cellPorts₁ (fromR0 i0) = R0.cells[i0].ports := (hS_ports (fromR0 i0)).trans (hR0_ports (fromR0 i0))
      have h2 : (S.mkSphCell (fromR0 i0)).verts = R0.cells[i0].verts := hS_verts (fromR0 i0)
      rw [h1, h2]
      congr 2; apply List.filter_congr; intro k _
      simp only [hS_edges (fromR0 i0), List.mem_filter, List.mem_range, (edges_work[k]).2, true_and]
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; exact Iff.rfl
    rw [hEqR]; exact hprov
  have hCyl_work : R_work.IsCylindrical := by
    refine ⟨by simp [R_work, concreteWorkRend], fun i hi => ?_⟩
    cases hi0 : i.1 with
    | zero => exact (hi hi0).elim
    | succ k =>
      have hk : k < annIdxs0.length := by have := i.2; simp [R_work, concreteWorkRend] at this; wr_omega
      have hlen_p : R_work.cells[i].ports.length = (R0.cells[annIdxs0[k]'hk]).ports.length := by
        rw [Fin.getElem_fin]; simp only [hi0, R_work, concreteWorkRend, List.getElem_cons_succ, List.getElem_map, List.length_map]
      have hlen_p2 : (R0.cells[annIdxs0[k]'hk]).ports.length = (R_cyl.cells[fromR0 (annIdxs0[k]'hk)]).ports.length := by
        rw [hR0_ports (fromR0 (annIdxs0[k]'hk))]; rfl
      rw [hlen_p, hlen_p2]
      exact hOrd _ (List.getElem_mem _)
  have hSw_m : S_work.graph.m = edges_work.length := List.length_map _
  have hrel_lt : ∀ {v}, v ∈ vs_work → vs_work.idxOf v < vs_work.length := fun hv => List.idxOf_lt_length_iff.mpr hv
  have hrel_inj : ∀ {u v}, u ∈ vs_work → v ∈ vs_work → vs_work.idxOf u = vs_work.idxOf v → u = v := by
    intro u v hu hv heq
    have h1 := List.getElem_idxOf (hrel_lt hu)
    have h2 := List.getElem_idxOf (hrel_lt hv)
    rw [← h1, ← h2]; congr 1
  let annEdgeMap : Fin B_Z.compassGraph.m → ℕ := fun j => edges_work.idxOf (S.edgeToG j)
  have hannEdgeMap_nat : ∀ j : Fin B_Z.compassGraph.m,
      annEdgeMap j = (edges_work.map Fin.val).idxOf (compEdgeToG.getD j.1 0) := fun j => by
    rw [← hS_edgeToG j]
    exact (list_idxOf_map_inj Fin.val Fin.val_injective edges_work (S.edgeToG j)).symm
  have hannEdge_mem : ∀ (j : Fin B_Z.compassGraph.m),
      let i := Rendition.cellOfEdge hR_cyl j.2
      T.onDiskSide Γ_e (T.shrunkFace arcChoice i) →
      T.onOuterSide Γ_w (T.shrunkFace arcChoice i) →
      S.edgeToG j ∈ edges_work := fun j h1 h2 => by
    let i := Rendition.cellOfEdge hR_cyl j.2
    exact (hmem_ew (S.edgeToG j)).mpr (Or.inr ⟨i, (hmem_annIdxs i).mpr ⟨h1, h2⟩,
      (S.hmkSph_edge_iff i (S.edgeToG j).1).mpr ⟨j, Rendition.cellOfEdge_mem hR_cyl j.2, rfl⟩⟩)
  have hRsph_map : S.R_sph.map = S.M_sph := congrArg SurfaceRendition.map S.hR_sph_eq
  have hRsph_cells : S.R_sph.cells = S.c_e :: S.keptSphIdxs.map S.mkSphCell :=
    congrArg SurfaceRendition.cells S.hR_sph_eq
  have hcell_fe_iff : ∀ (P : Cell → Prop),
      (P S.c_e ∨ ∃ i ∈ annIdxs, P (S.mkSphCell i)) ↔
      ∃ c ∈ S.R_sph.cells, ∃ hc : c.face < S.M_sph.F,
        S.M_sph.toMap.SameFaceSide S.Γ_work_sph S.f_e ⟨c.face, hc⟩ ∧ P c := by
    intro P
    constructor
    · rintro (h0 | ⟨i, hi_mem, hi_P⟩)
      · refine ⟨S.c_e, hRsph_cells.symm ▸ List.mem_cons_self .., S.hce_face ▸ S.f_e.2, ?_, h0⟩
        have hfe_eq : (⟨S.c_e.face, S.hce_face ▸ S.f_e.2⟩ : Fin S.M_sph.F) = S.f_e := Fin.ext S.hce_face
        rw [hfe_eq]; exact .refl _
      · have hi := (hmem_annIdxs i).mp hi_mem
        refine ⟨S.mkSphCell i,
          hRsph_cells.symm ▸ List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, (S.hmem_keptSphIdxs i).mpr hi.1, rfl⟩),
          (S.hmkSph_face i).symm ▸ (S.cellFace₁ i).2, ?_, hi_P⟩
        have hcf_eq : (⟨(S.mkSphCell i).face, (S.hmkSph_face i).symm ▸ (S.cellFace₁ i).2⟩ : Fin S.M_sph.F) =
            S.cellFace₁ i := Fin.ext (S.hmkSph_face i)
        rw [hcf_eq]
        exact (S.hcell_side_iff i hi.1).1.mpr hi.2
    · rintro ⟨c, hc_mem, hc_f, hc_fe, hc_P⟩
      rw [hRsph_cells] at hc_mem
      simp only [List.mem_cons, List.mem_map] at hc_mem
      rcases hc_mem with rfl | ⟨i, hi_mem, rfl⟩
      · exact Or.inl hc_P
      · have hi1 := (S.hmem_keptSphIdxs i).mp hi_mem
        have hcf_eq : (⟨(S.mkSphCell i).face, hc_f⟩ : Fin S.M_sph.F) = S.cellFace₁ i :=
          Fin.ext (S.hmkSph_face i)
        rw [hcf_eq] at hc_fe
        have hi2 := (S.hcell_side_iff i hi1).1.mp hc_fe
        exact Or.inr ⟨i, (hmem_annIdxs i).mpr ⟨hi1, hi2⟩, hc_P⟩
  have hMw0_node_iff : ∀ v : ℕ, M_work0.IsNode v ↔
      ∃ z : Fin S.M_sph.F, S.M_sph.lab z = some v ∧
        (S.M_sph.toMap.SameFaceSide S.Γ_work_sph S.f_e z ∨
         S.M_sph.toMap.SameFaceSide S.Γ_work_sph S.f_e (S.M_sph.t2 z)) := by
    intro v
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨(e₂.symm w).1, by rw [← hMw0_lab (e₂.symm w), e₂.apply_symm_apply]; exact hw, ?_⟩
      exact (e₂.symm w).2.imp (fun h => (hΓws_sfs _ _).mp h) (fun h => (hΓws_sfs _ _).mp h)
    · rintro ⟨z, hzl, hz_side⟩
      have hz_keep : S.M_sph.toMap.SameFaceSide Γ_ws_al S.f_e z ∨
          S.M_sph.toMap.SameFaceSide Γ_ws_al S.f_e (S.M_sph.t2 z) :=
        hz_side.imp (fun h => (hΓws_sfs _ _).mpr h) (fun h => (hΓws_sfs _ _).mpr h)
      exact ⟨e₂ ⟨z, hz_keep⟩, (hMw0_lab ⟨z, hz_keep⟩).trans hzl⟩
  have hvs_side_M : ∀ v : ℕ, v ∈ vs_work ↔
      v ∈ Finset.range G.n \ Z ∧
        ((∃ z : Fin S.M_sph.F, S.M_sph.lab z = some v ∧
            (S.M_sph.toMap.SameFaceSide S.Γ_work_sph S.f_e z ∨
             S.M_sph.toMap.SameFaceSide S.Γ_work_sph S.f_e (S.M_sph.t2 z))) ∨
         ∃ c ∈ S.R_sph.cells, ∃ hc : c.face < S.M_sph.F,
           S.M_sph.toMap.SameFaceSide S.Γ_work_sph S.f_e ⟨c.face, hc⟩ ∧ v ∈ c.verts) := fun v => by
    rw [hmem_vs v, hMw0_node_iff v, hcell_fe_iff (fun c => v ∈ c.verts)]
  have hew_side_M : ∀ e : Fin G.m, e ∈ edges_work ↔
      ∃ c ∈ S.R_sph.cells, ∃ hc : c.face < S.M_sph.F,
        S.M_sph.toMap.SameFaceSide S.Γ_work_sph S.f_e ⟨c.face, hc⟩ ∧ e.1 ∈ c.edges := fun e => by
    rw [hmem_ew e, hcell_fe_iff (fun c => e.1 ∈ c.edges)]
  obtain ⟨hTr_lab, hTr_vs, hTr_ew⟩ :=
    sphereStep_sides_transport (Z := Z) S.R_sph S.M_sph hRsph_map S.Γ_work_sph S.f_e
      vs_work edges_work S.hΓws_lab_ex hvs_side_M hew_side_M
  obtain ⟨hTr_χ, hTr_cyc, hTr_Ωw, hTr_sep, hTr_ord, hTr_cell, hTr_G, hTr_fe, hTr_fext⟩ :=
    sphereStep_map_transport S S.R_sph.map S.M_sph hRsph_map rfl
  refine ⟨{
    R_sph := S.R_sph, hR_sph := S.hR_sph, hR_sph_sphere := hTr_χ
    Γ_work_sph := (hRsph_map.trans rfl).symm ▸ S.Γ_work_sph
    hΓ_work_cyc := hTr_cyc
    Ω_work := S.Ω_work, hΩ_work_eq := hTr_Ωw, hΩ_work_T := S.hΩw_T
    Ω_e := S.Ω_e, hΩ_e_T := S.hΩe_eq
    f_e := (hRsph_map.trans rfl).symm ▸ S.f_e, f_ext := (hRsph_map.trans rfl).symm ▸ S.f_ext
    hf_sep := hTr_sep
    hext_ord := hTr_ord
    hext_cell_of := hTr_cell
    S_work := S_work, R_work := R_work, hR_work := hR_work_ok, hCyl_work := hCyl_work
    hcenter_zero := rfl
    vs_work := vs_work, hvs_work_nd := hvs_nd
    hvs_work_mem := fun v hv => ((hmem_vs v).mp hv).1
    hS_work_n := rfl
    edges_work := edges_work, hedges_work_nd := hedges_work_nd
    hS_work_edges := rfl, hS_work_sites := rfl, hcenter_ports := rfl
    annEdgeMap := annEdgeMap
    hannEdgeMap_spec := fun hRc j h1 h2 => by
      have hi_eq : Rendition.cellOfEdge hRc j.2 = Rendition.cellOfEdge hR_cyl j.2 :=
        Rendition.cellOfEdge_unique hR_cyl j.2 (Rendition.cellOfEdge_mem hRc j.2)
      rw [hi_eq] at h1 h2
      have hmem := hannEdge_mem j h1 h2
      have hlt : annEdgeMap j < edges_work.length := List.idxOf_lt_length_iff.mpr hmem
      have hget : edges_work[annEdgeMap j]'hlt = S.edgeToG j := List.getElem_idxOf hlt
      have hends := hR_cyl.edge_ends_in_cell (List.getElem_mem (Rendition.cellOfEdge hR_cyl j.2).2)
        (Rendition.cellOfEdge_mem hR_cyl j.2)
      have hv1 : (B_Z.compassGraph.edge j).1 ∈ vs_work := hann_v_vs _ ⟨h1, h2⟩ _
        (by rw [S.hmkSph_verts]; exact List.mem_filter.mpr ⟨hends.2.1, decide_eq_true (by rw [← S.hedgeToG_eq j]; exact (S.hedgeToG_comp j).1)⟩)
      have hv2 : (B_Z.compassGraph.edge j).2 ∈ vs_work := hann_v_vs _ ⟨h1, h2⟩ _
        (by rw [S.hmkSph_verts]; exact List.mem_filter.mpr ⟨hends.2.2, decide_eq_true (by rw [← S.hedgeToG_eq j]; exact (S.hedgeToG_comp j).2)⟩)
      refine ⟨hSw_m.symm ▸ hlt, hv1, hv2, ?_, ?_⟩
      · have hge : G.edge (S.edgeToG j) = B_Z.compassGraph.edge j := S.hedgeToG_eq j
        simp only [S_work, concreteWorkSociety, Graph.edge, List.getElem_map, hget]
        exact Prod.ext (congrArg (fun p : ℕ × ℕ => vs_work.idxOf p.1) hge)
          (congrArg (fun p : ℕ × ℕ => vs_work.idxOf p.2) hge)
      · simp only [R_work, concreteWorkRend, List.getElem_cons_zero, List.mem_map, List.mem_filter,
          List.mem_finRange, true_and, decide_eq_true_eq]
        rintro ⟨k, hk_in, hk_eq⟩
        have hkf : k = ⟨annEdgeMap j, hlt⟩ := Fin.ext hk_eq; subst hkf
        rw [Fin.getElem_fin, hget] at hk_in
        exact ((S.hce_edges_iff (S.edgeToG j).1).mp hk_in).2.2.2 (Rendition.cellOfEdge hR_cyl j.2)
          ((S.hmem_keptSphIdxs _).mpr h1)
          ((S.hmkSph_edge_iff _ _).mpr ⟨j, Rendition.cellOfEdge_mem hR_cyl j.2, rfl⟩)
    hannEdgeMap_inj := fun hRc j₁ j₂ h1a h1b h2a h2b heq => by
      have hi1 := Rendition.cellOfEdge_unique hR_cyl j₁.2 (Rendition.cellOfEdge_mem hRc j₁.2)
      have hi2 := Rendition.cellOfEdge_unique hR_cyl j₂.2 (Rendition.cellOfEdge_mem hRc j₂.2)
      rw [hi1] at h1a h1b; rw [hi2] at h2a h2b
      have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hannEdge_mem j₁ h1a h1b))
      have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hannEdge_mem j₂ h2a h2b))
      exact S.hedgeToG_inj (by rw [← h1, ← h2]; congr 1)
    hannEdgeMap_diff_cell := fun hRc j₁ j₂ h1a h1b h2a h2b hne hk₁ hk₂ heq => by
      have hi1 := Rendition.cellOfEdge_unique hR_cyl j₁.2 (Rendition.cellOfEdge_mem hRc j₁.2)
      have hi2 := Rendition.cellOfEdge_unique hR_cyl j₂.2 (Rendition.cellOfEdge_mem hRc j₂.2)
      rw [hi1] at h1a h1b hne; rw [hi2] at h2a h2b hne
      let i1 := Rendition.cellOfEdge hR_cyl j₁.2; let i2 := Rendition.cellOfEdge hR_cyl j₂.2
      have hm1 : toR0 i1 ∈ annIdxs0 := by
        have := (hmem_annIdxs i1).mpr ⟨h1a, h1b⟩
        simp only [annIdxs, List.mem_map] at this
        rcases this with ⟨a, ha, haeq⟩
        exact (Fin.ext (congrArg (fun x : Fin R_cyl.cells.length => x.1) haeq) : a = toR0 i1) ▸ ha
      have hm2 : toR0 i2 ∈ annIdxs0 := by
        have := (hmem_annIdxs i2).mpr ⟨h2a, h2b⟩
        simp only [annIdxs, List.mem_map] at this
        rcases this with ⟨a, ha, haeq⟩
        exact (Fin.ext (congrArg (fun x : Fin R_cyl.cells.length => x.1) haeq) : a = toR0 i2) ▸ ha
      obtain ⟨k1, hk1_lt, hk1_eq⟩ := List.mem_iff_getElem.mp hm1
      obtain ⟨k2, hk2_lt, hk2_eq⟩ := List.mem_iff_getElem.mp hm2
      have hlt1 : annEdgeMap j₁ < edges_work.length := hSw_m ▸ hk₁
      have hlt2 : annEdgeMap j₂ < edges_work.length := hSw_m ▸ hk₂
      have hc1 : Rendition.cellOfEdge hR_work_ok hk₁ = ⟨k1 + 1, by simp [R_work, concreteWorkRend]; wr_omega⟩ := by
        symm; apply Rendition.cellOfEdge_unique hR_work_ok hk₁
        simp only [R_work, concreteWorkRend, Fin.getElem_fin, List.getElem_cons_succ, List.getElem_map,
          hk1_eq, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        refine ⟨⟨annEdgeMap j₁, hlt1⟩, ?_, rfl⟩
        dsimp only; rw [List.getElem_idxOf hlt1, hS_edgeToG j₁]
        exact ⟨j₁.1, by rw [← hR0_edges i1]; exact Rendition.cellOfEdge_mem hR_cyl j₁.2, rfl⟩
      have hc2 : Rendition.cellOfEdge hR_work_ok hk₂ = ⟨k2 + 1, by simp [R_work, concreteWorkRend]; wr_omega⟩ := by
        symm; apply Rendition.cellOfEdge_unique hR_work_ok hk₂
        simp only [R_work, concreteWorkRend, Fin.getElem_fin, List.getElem_cons_succ, List.getElem_map,
          hk2_eq, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        refine ⟨⟨annEdgeMap j₂, hlt2⟩, ?_, rfl⟩
        dsimp only; rw [List.getElem_idxOf hlt2, hS_edgeToG j₂]
        exact ⟨j₂.1, by rw [← hR0_edges i2]; exact Rendition.cellOfEdge_mem hR_cyl j₂.2, rfl⟩
      rw [hc1, hc2] at heq
      have hkk : k1 = k2 := by have := congrArg Fin.val heq; dsimp only at this; wr_omega
      subst hkk; exact hne (Fin.ext (congrArg (fun x : Fin R0.cells.length => x.1) (hk1_eq.symm.trans hk2_eq)))
    hannNode_iff := fun v hv ⟨i, h1, h2, hvi⟩ => by
      have hv_mk : v ∈ (S.mkSphCell i).verts := by
        rw [S.hmkSph_verts]; exact List.mem_filter.mpr ⟨hvi, decide_eq_true hv⟩
      have hvs : v ∈ vs_work := hann_v_vs i ⟨h1, h2⟩ v hv_mk
      refine ⟨hvs, ⟨fun hnd => ?_, fun hnd => ?_⟩⟩
      · obtain ⟨u, hu, heq⟩ := (M_work0.relabelNodes_isNode_iff (fun x => vs_work.idxOf x) _).mp hnd
        rw [hrel_inj (hMw0_node_vs u hu) hvs heq] at hu
        exact (T.isNode_iff v).mp (S.hMs_node_T v (hMw0_node_sph v hu))
      · have hvp : v ∈ S.cellPorts₁ i := by
          rw [hS_ports i]; exact hR_cyl.node_in_cell_is_port (List.getElem_mem i.2) hvi hnd
        rcases hcellFace₂_app i ⟨h1, h2⟩ with ⟨f0, _, idx, _, _, hstep⟩
        rcases List.mem_iff_getElem.mp hvp with ⟨k, hk, rfl⟩
        exact (M_work0.relabelNodes_isNode_iff (fun x => vs_work.idxOf x) _).mpr
          ⟨_, ⟨M_work0.faceStep^[idx ⟨k, hk⟩] f0, hstep ⟨k, hk⟩⟩, rfl⟩
  }, rfl, hTr_G, hTr_fe, hTr_fext, rfl, rfl, rfl, rfl, hannEdgeMap_nat, hTr_lab, hTr_vs, hTr_ew⟩

open Classical in
private lemma workStep_transport_eq {G : Graph} {Z : Finset ℕ} [DecidablePred (· ∈ Z)]
    (R0 : Rendition) (compEdgeToG : List ℕ) (keptSphIdxs0 : List (Fin R0.cells.length))
    (Ω_e : List ℕ) (c_e : Cell) (side₂ : List ℕ)
    (M1 M2 : NodeMap) (hM : M1 = M2)
    (Γ1 : List (Fin M1.F)) (Γ2 : List (Fin M2.F)) (hΓ : Γ1.map Fin.val = Γ2.map Fin.val)
    (fe1 : Fin M1.F) (fe2 : Fin M2.F) (hfe : fe1.1 = fe2.1)
    (cf1 : Fin R0.cells.length → Fin M1.F) (cf2 : Fin R0.cells.length → Fin M2.F)
    (hcf : ∀ i, (cf1 i).1 = (cf2 i).1)
    (hside2 : ∀ z : Fin M2.F, side₂.getD z.1 0 = 1 ↔ M2.toMap.SameFaceSide Γ2 fe2 z)
    (hΓ1_pos : 0 < (alignCycleBySide M1.toMap Γ1 side₂).length)
    (hΓ2_pos : 0 < (alignCycleBySide M2.toMap Γ2 side₂).length)
    (hf_w2 : (keptFlagsBySide M2.toMap side₂).idxOf (M2.t2 ((alignCycleBySide M2.toMap Γ2 side₂)[0]'hΓ2_pos)) <
      (concretePeelMap M2 (alignCycleBySide M2.toMap Γ2 side₂) (keptFlagsBySide M2.toMap side₂)).F)
    (hf_e2 : (keptFlagsBySide M2.toMap side₂).idxOf fe2 <
      (concretePeelMap M2 (alignCycleBySide M2.toMap Γ2 side₂) (keptFlagsBySide M2.toMap side₂)).F) :
    (∀ z : Fin M1.F, side₂.getD z.1 0 = 1 ↔ M1.toMap.SameFaceSide Γ1 fe1 z) ∧
    (∃ hf_w1 : (keptFlagsBySide M1.toMap side₂).idxOf (M1.t2 ((alignCycleBySide M1.toMap Γ1 side₂)[0]'hΓ1_pos)) <
        (concretePeelMap M1 (alignCycleBySide M1.toMap Γ1 side₂) (keptFlagsBySide M1.toMap side₂)).F,
     ∃ hf_e1 : (keptFlagsBySide M1.toMap side₂).idxOf fe1 <
        (concretePeelMap M1 (alignCycleBySide M1.toMap Γ1 side₂) (keptFlagsBySide M1.toMap side₂)).F,
      let kept₁ := keptFlagsBySide M1.toMap side₂
      let Mw₁ := concretePeelMap M1 (alignCycleBySide M1.toMap Γ1 side₂) kept₁
      let fw₁ : Fin Mw₁.F := ⟨kept₁.idxOf (M1.t2 ((alignCycleBySide M1.toMap Γ1 side₂)[0]'hΓ1_pos)), hf_w1⟩
      let few₁ : Fin Mw₁.F := ⟨kept₁.idxOf fe1, hf_e1⟩
      let ann₁ := keptSphIdxs0.filter fun i => side₂.getD (cf1 i).1 0 == 1
      let cf₂₁ : Fin R0.cells.length → Fin Mw₁.F := fun i =>
        let idx := kept₁.idxOf (cf1 i); if h : idx < Mw₁.F then ⟨idx, h⟩ else fw₁
      let vs₁ := concreteVsWork G Z Mw₁ c_e R0 ann₁
      let ew₁ := concreteEdgesWork G c_e R0 compEdgeToG ann₁
      let Ωw₁ := Γ1.filterMap M1.lab
      let kept₂ := keptFlagsBySide M2.toMap side₂
      let Mw₂ := concretePeelMap M2 (alignCycleBySide M2.toMap Γ2 side₂) kept₂
      let fw₂ : Fin Mw₂.F := ⟨kept₂.idxOf (M2.t2 ((alignCycleBySide M2.toMap Γ2 side₂)[0]'hΓ2_pos)), hf_w2⟩
      let few₂ : Fin Mw₂.F := ⟨kept₂.idxOf fe2, hf_e2⟩
      let ann₂ := keptSphIdxs0.filter fun i => side₂.getD (cf2 i).1 0 == 1
      let cf₂₂ : Fin R0.cells.length → Fin Mw₂.F := fun i =>
        let idx := kept₂.idxOf (cf2 i); if h : idx < Mw₂.F then ⟨idx, h⟩ else fw₂
      let vs₂ := concreteVsWork G Z Mw₂ c_e R0 ann₂
      let ew₂ := concreteEdgesWork G c_e R0 compEdgeToG ann₂
      let Ωw₂ := Γ2.filterMap M2.lab
      vs₁ = vs₂ ∧ ew₁ = ew₂ ∧
      concreteWorkSociety G vs₁ ew₁ Ωw₁ = concreteWorkSociety G vs₂ ew₂ Ωw₂ ∧
      concreteWorkRend Mw₁ fw₁ few₁ Ω_e c_e R0 compEdgeToG ann₁ cf₂₁ vs₁ ew₁ =
        concreteWorkRend Mw₂ fw₂ few₂ Ω_e c_e R0 compEdgeToG ann₂ cf₂₂ vs₂ ew₂) := by
  subst hM
  have hΓ_eq : Γ1 = Γ2 := by
    apply List.ext_getElem
    · have := congrArg List.length hΓ; simpa using this
    · intro i h1 h2; apply Fin.ext
      have := congrArg (fun l => l[i]?) hΓ
      simp [h1, h2] at this; exact this
  have hfe_eq : fe1 = fe2 := Fin.ext hfe
  have hcf_eq : cf1 = cf2 := funext fun i => Fin.ext (hcf i)
  subst hΓ_eq; subst hfe_eq; subst hcf_eq
  exact ⟨hside2, hf_w2, hf_e2, rfl, rfl, rfl, rfl⟩

public section

open Classical in
/-- **Concrete `WallSphereData` assembly theorem:** given the two concrete `traceSideScan` side
arrays `side₁` (for `Γ_e` on `T.map`) and `side₂` (for `Γ_work_sph` on `M_sph`), assembles a
`WallSphereData` whose `R_sph, Γ_work_sph, f_e, f_ext, S_work, R_work, vs_work, edges_work` are
definitionally equal to the concrete lists built by the word-RAM procedures. -/
theorem buildWallSphereDataConcrete {G : Graph} {σ : ℕ} (hσ : 10 ≤ σ)
    {Z : Finset ℕ} [DecidablePred (· ∈ Z)]
    (B : Wall G (6 * σ + 21) (6 * σ + 21)) (hdisjZ : Disjoint B.verts (Z : Set ℕ))
    {R0 R_cyl : Rendition}
    (hR0_len : R_cyl.cells.length = R0.cells.length)
    (hR0_ports : ∀ i : Fin R_cyl.cells.length, R_cyl.cells[i].ports = (R0.cells[i.1]'(hR0_len ▸ i.2)).ports)
    (hR0_verts : ∀ i : Fin R_cyl.cells.length,
      R_cyl.cells[i].verts.filter (fun v => decide (v ∈ (B.toDeleteVerts hdisjZ).compassVerts)) =
        (R0.cells[i.1]'(hR0_len ▸ i.2)).verts)
    (hR0_edges : ∀ i : Fin R_cyl.cells.length, R_cyl.cells[i].edges = (R0.cells[i.1]'(hR0_len ▸ i.2)).edges)
    (hR0_ports_comp : ∀ i : Fin R_cyl.cells.length, ∀ v ∈ R_cyl.cells[i].ports,
      v ∈ (B.toDeleteVerts hdisjZ).compassVerts)
    (hR_cyl : R_cyl.IsRendition (B.toDeleteVerts hdisjZ).compassSociety)
    (hOrd : R_cyl.IsOrdinary) (hCyl : R_cyl.IsCylindrical)
    (T : TracedMap (B.toDeleteVerts hdisjZ).compassSociety R_cyl)
    (hT_lab_comp : ∀ z : Fin T.map.F, ∃ v ∈ (B.toDeleteVerts hdisjZ).compassVerts, T.map.lab z = some v)
    (compEdgeToG : List ℕ)
    (hcompEdge_lt : ∀ j : Fin (B.toDeleteVerts hdisjZ).compassGraph.m, compEdgeToG.getD j.1 0 < G.m)
    (hcompEdge_inj : Function.Injective (fun j : Fin (B.toDeleteVerts hdisjZ).compassGraph.m =>
      (⟨compEdgeToG.getD j.1 0, hcompEdge_lt j⟩ : Fin G.m)))
    (hcompEdge_eq : ∀ j : Fin (B.toDeleteVerts hdisjZ).compassGraph.m,
      G.edge ⟨compEdgeToG.getD j.1 0, hcompEdge_lt j⟩ = (B.toDeleteVerts hdisjZ).compassGraph.edge j)
    (hcompEdge_surj : ∀ e : Fin G.m,
      (G.edge e).1 ∈ (B.toDeleteVerts hdisjZ).compassVerts →
      (G.edge e).2 ∈ (B.toDeleteVerts hdisjZ).compassVerts →
      ∃ j : Fin (B.toDeleteVerts hdisjZ).compassGraph.m, compEdgeToG.getD j.1 0 = e.1)
    {C_e C_work : Cycle}
    (hCe_v : C_e.verts = ((B.toDeleteVerts hdisjZ).layerCycle 2).verts)
    (hCe_c : C_e.IsCycleIn (B.toDeleteVerts hdisjZ).compassGraph)
    (hCw_v : C_work.verts = ((B.toDeleteVerts hdisjZ).layerCycle (σ + 5)).verts)
    (hGe : Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl C_e)
    (hAve : Rendition.AvoidsCenter R_cyl C_e)
    (hGw : Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl C_work)
    (hAvw : Rendition.AvoidsCenter R_cyl C_work)
    (hsep_e : T.SeparatesCenter (T.fullTrace hR_cyl hGe hAve))
    (hper_e : ∀ v ∈ (B.toDeleteVerts hdisjZ).perimeterVerts,
      v ∉ T.trackNodes (T.fullTrace hR_cyl hGe hAve) ∧
      (∀ z : Fin T.map.F, T.map.lab z = some v → T.onOuterSide (T.fullTrace hR_cyl hGe hAve) z) ∧
      (∀ arcChoice (c : Fin R_cyl.cells.length), v ∈ R_cyl.cells[c].verts →
        T.onOuterSide (T.fullTrace hR_cyl hGe hAve) (T.shrunkFace arcChoice c)))
    (hsep_w : T.SeparatesCenter (T.fullTrace hR_cyl hGw hAvw))
    (hCw_in_e : ∀ z ∈ T.fullTrace hR_cyl hGw hAvw, T.onDiskSide (T.fullTrace hR_cyl hGe hAve) z)
    (side₁ : List ℕ)
    (hside₁ : ∀ z : Fin T.map.F, side₁.getD z.1 0 = 1 ↔
      T.map.toMap.SameFaceSide (T.fullTrace hR_cyl hGe hAve) T.centerFlag z) :
    let Γ_e := T.fullTrace hR_cyl hGe hAve
    let Γ_w := T.fullTrace hR_cyl hGw hAvw
    let Γ_e' := alignCycleBySide T.map.toMap Γ_e side₁
    let kept₁ := keptFlagsBySide T.map.toMap side₁
    let M_sph := concretePeelMap T.map Γ_e' kept₁
    let f_e_val := kept₁.idxOf (T.map.t2 (Γ_e'[0]'(by
      dsimp only [Γ_e']
      rw [alignCycleBySide_eq Γ_e T.centerFlag side₁ hside₁, Map.alignCycleToSide_length]
      exact (T.fullTrace_isCycle hR_cyl hGe hAve).1)))
    let Ω_e := Γ_e.filterMap T.map.lab
    let keptSphIdxs0 : List (Fin R0.cells.length) :=
      (List.finRange R0.cells.length).filter fun i =>
        side₁.getD (T.shrunkFace (fun _ => false) ⟨i.1, hR0_len.symm ▸ i.2⟩).1 0 == 1
    ∀ (hf_e_lt : f_e_val < M_sph.F),
    let f_e : Fin M_sph.F := ⟨f_e_val, hf_e_lt⟩
    let cellFace₁0 : Fin R0.cells.length → Fin M_sph.F := fun i =>
      let idx := kept₁.idxOf (T.shrunkFace (fun _ => false) ⟨i.1, hR0_len.symm ▸ i.2⟩)
      if h : idx < M_sph.F then ⟨idx, h⟩ else f_e
    let R_sph := concreteSphereRend G Z M_sph f_e Ω_e R0 compEdgeToG keptSphIdxs0 cellFace₁0
    let Γ_work_sph : List (Fin M_sph.F) := Γ_w.map fun c =>
      let idx := kept₁.idxOf c
      if h : idx < M_sph.F then ⟨idx, h⟩ else f_e
    let f_ext_val := kept₁.idxOf T.centerFlag
    ∀ (hf_ext_lt : f_ext_val < M_sph.F),
    let f_ext : Fin M_sph.F := ⟨f_ext_val, hf_ext_lt⟩
    ∀ (side₂ : List ℕ),
    (∀ z : Fin M_sph.F, side₂.getD z.1 0 = 1 ↔ M_sph.toMap.SameFaceSide Γ_work_sph f_e z) →
    let Γ_ws' := alignCycleBySide M_sph.toMap Γ_work_sph side₂
    let kept₂ := keptFlagsBySide M_sph.toMap side₂
    let M_work0 := concretePeelMap M_sph Γ_ws' kept₂
    let f_work_val := kept₂.idxOf (M_sph.t2 (Γ_ws'[0]'(by
      have hlen : Γ_ws'.length = Γ_w.length := by simp [Γ_ws', alignCycleBySide, Γ_work_sph]
      rw [hlen]; exact (T.fullTrace_isCycle hR_cyl hGw hAvw).1)))
    let f_e_work_val := kept₂.idxOf f_e
    ∀ (hf_work_lt : f_work_val < M_work0.F) (hf_e_work_lt : f_e_work_val < M_work0.F),
    let f_work : Fin M_work0.F := ⟨f_work_val, hf_work_lt⟩
    let f_e_work : Fin M_work0.F := ⟨f_e_work_val, hf_e_work_lt⟩
    let annIdxs0 : List (Fin R0.cells.length) :=
      keptSphIdxs0.filter fun i => side₂.getD (cellFace₁0 i).1 0 == 1
    let cellFace₂0 : Fin R0.cells.length → Fin M_work0.F := fun i =>
      let idx := kept₂.idxOf (cellFace₁0 i)
      if h : idx < M_work0.F then ⟨idx, h⟩ else f_work
    let c_e := R_sph.cells[0]'(by simp [R_sph, concreteSphereRend])
    let vs_work := concreteVsWork G Z M_work0 c_e R0 annIdxs0
    let edges_work := concreteEdgesWork G c_e R0 compEdgeToG annIdxs0
    let Ω_work := Γ_work_sph.filterMap M_sph.lab
    let S_work := concreteWorkSociety G vs_work edges_work Ω_work
    let R_work := concreteWorkRend M_work0 f_work f_e_work Ω_e c_e R0 compEdgeToG annIdxs0 cellFace₂0 vs_work edges_work
    ∃ D : WallSphereData Z B hdisjZ T Γ_e Γ_w,
      D.R_sph = R_sph ∧
      D.Γ_work_sph.map Fin.val = Γ_work_sph.map Fin.val ∧
      D.f_e.1 = f_e.1 ∧
      D.f_ext.1 = f_ext.1 ∧
      D.S_work = S_work ∧
      D.R_work = R_work ∧
      D.vs_work = vs_work ∧
      D.edges_work = edges_work ∧
      (∀ j : Fin (B.toDeleteVerts hdisjZ).compassGraph.m,
        D.annEdgeMap j = (edges_work.map Fin.val).idxOf (compEdgeToG.getD j.1 0)) ∧
      (∀ c ∈ D.Γ_work_sph, ∃ v, D.R_sph.map.lab c = some v) ∧
      (∀ v : ℕ, v ∈ D.vs_work ↔
        v ∈ Finset.range G.n \ Z ∧
          ((∃ z : Fin D.R_sph.map.F, D.R_sph.map.lab z = some v ∧
              (D.R_sph.map.toMap.SameFaceSide D.Γ_work_sph D.f_e z ∨
               D.R_sph.map.toMap.SameFaceSide D.Γ_work_sph D.f_e (D.R_sph.map.t2 z))) ∨
           ∃ c ∈ D.R_sph.cells, ∃ hc : c.face < D.R_sph.map.F,
             D.R_sph.map.toMap.SameFaceSide D.Γ_work_sph D.f_e ⟨c.face, hc⟩ ∧ v ∈ c.verts)) ∧
      (∀ e : Fin G.m, e ∈ D.edges_work ↔
        ∃ c ∈ D.R_sph.cells, ∃ hc : c.face < D.R_sph.map.F,
          D.R_sph.map.toMap.SameFaceSide D.Γ_work_sph D.f_e ⟨c.face, hc⟩ ∧ e.1 ∈ c.edges) := by
  intro Γ_e Γ_w Γ_e' kept₁ M_sph f_e_val Ω_e keptSphIdxs0 hf_e_lt f_e cellFace₁0 R_sph Γ_work_sph f_ext_val hf_ext_lt f_ext
    side₂ hside₂ Γ_ws' kept₂ M_work0 f_work_val f_e_work_val hf_work_lt hf_e_work_lt f_work f_e_work
    annIdxs0 cellFace₂0 c_e vs_work edges_work Ω_work S_work R_work
  have hΓe'_eq : Γ_e' = T.map.toMap.alignCycleToSide Γ_e T.centerFlag :=
    alignCycleBySide_eq Γ_e T.centerFlag side₁ hside₁
  have hΓe'_pos : 0 < Γ_e'.length := by
    rw [hΓe'_eq, Map.alignCycleToSide_length]; exact (T.fullTrace_isCycle hR_cyl hGe hAve).1
  obtain ⟨S, hS_Ms, hS_Rsph, hS_fe, hS_fext, hS_Gws, hS_ce, hS_cf1, hS_ports, hS_verts, hS_edges, hS_e2g⟩ :=
    buildSphereStepConcrete hσ B hdisjZ hR0_len hR0_ports hR0_verts hR0_edges hR0_ports_comp
      hR_cyl hOrd hCyl T hT_lab_comp compEdgeToG hcompEdge_lt hcompEdge_inj hcompEdge_eq hcompEdge_surj
      hCe_v hCe_c hCw_v hGe hAve hGw hAvw hsep_e hper_e hsep_w hCw_in_e side₁ hside₁
      Γ_e' hΓe'_eq hΓe'_pos hf_e_lt hf_ext_lt
  have hΓws1_pos : 0 < (alignCycleBySide S.M_sph.toMap S.Γ_work_sph side₂).length := by
    simp only [alignCycleBySide, List.length_map]; exact S.hΓws_cyc.1
  have hΓws2_pos : 0 < (alignCycleBySide M_sph.toMap Γ_work_sph side₂).length := by
    have := (T.fullTrace_isCycle hR_cyl hGw hAvw).1; simpa [alignCycleBySide, Γ_work_sph] using this
  obtain ⟨hside₂', hf_w1, hf_e1, hvs_eq, hew_eq, hSw_eq, hRw_eq⟩ :=
    workStep_transport_eq (G := G) (Z := Z) R0 compEdgeToG keptSphIdxs0 Ω_e c_e side₂
      S.M_sph M_sph hS_Ms S.Γ_work_sph Γ_work_sph hS_Gws S.f_e f_e hS_fe
      (fun i => S.cellFace₁ ⟨i.1, hR0_len.symm ▸ i.2⟩) cellFace₁0 (fun i => hS_cf1 ⟨i.1, hR0_len.symm ▸ i.2⟩)
      hside₂ hΓws1_pos hΓws2_pos hf_work_lt hf_e_work_lt
  obtain ⟨D, hDR, hDG, hDfe, hDfext, hDS, hDRw, hDvs, hDew, hDam, hDlab, hDvs_side, hDew_side⟩ :=
    buildWorkStepConcrete hσ B hdisjZ hR0_len hR0_ports hR0_edges hR_cyl hOrd T compEdgeToG
      Γ_e Γ_w S hS_ports hS_verts hS_edges hS_e2g keptSphIdxs0
      (fun i => by
        simp only [keptSphIdxs0, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq]
        exact (hside₁ _).trans ⟨fun h => h.symm, fun h => h.symm⟩)
      ((List.nodup_finRange _).filter _)
      (fun i => S.cellFace₁ ⟨i.1, hR0_len.symm ▸ i.2⟩) (fun _ => rfl)
      side₂ hside₂' (alignCycleBySide S.M_sph.toMap S.Γ_work_sph side₂)
      (alignCycleBySide_eq S.Γ_work_sph S.f_e side₂ hside₂') hΓws1_pos hf_w1 hf_e1
  have hce_eq : S.c_e = c_e := hS_ce
  refine ⟨D, hDR.trans hS_Rsph, hDG.trans hS_Gws, hDfe.trans hS_fe, hDfext.trans hS_fext, ?_, ?_, ?_, ?_, ?_,
    hDlab, hDvs_side, hDew_side⟩
  · rw [hDS, hce_eq, S.hΩw_eq]; exact hSw_eq
  · rw [hDRw, hce_eq, S.hΩe_eq]; exact hRw_eq
  · rw [hDvs, hce_eq]; exact hvs_eq
  · rw [hDew, hce_eq]; exact hew_eq
  · intro j; rw [hDam j, hce_eq, hew_eq]

end

end MinorDecomp
