module

public import MinorDecomp.Wall.Lemma131PeelMath
import MinorDecomp.Wram.FastArithHook

/-!
# Concrete sphere rendition assembly (`buildSphereStepConcrete`) for Lemma 13.1

Defines the concrete sphere rendition (`concreteSphereCenterCell`, `concreteSphereOrdCell`,
`concreteSphereRend`) and working-cylinder definitions (`concreteVsWork`, `concreteEdgesWork`,
`concreteWorkSociety`, `concreteWorkRend`), and proves `buildSphereStepConcrete` assembling
the first concrete peel along `Γ_e` into `SphereStepData`.
-/

namespace MinorDecomp

/-! ## Section 4: Concrete `WallSphereData` assembly -/

@[expose] public section

open Classical in
/-- Concrete exterior cell `c_e` of `concreteSphereRend`. -/
noncomputable def concreteSphereCenterCell (G : Graph) (Z : Finset ℕ) [DecidablePred (· ∈ Z)]
    (M_sph : NodeMap) (f_e : Fin M_sph.F) (Ω_e : List ℕ)
    (R0 : Rendition) (compEdgeToG : List ℕ)
    (keptSphIdxs : List (Fin R0.cells.length)) : Cell where
  ports := Ω_e
  verts := (List.range G.n).filter fun v =>
    decide (v ∉ Z ∧ (v ∈ Ω_e ∨ ¬ (M_sph.IsNode v ∨ ∃ i ∈ keptSphIdxs, v ∈ R0.cells[i].verts)))
  edges := (List.range G.m).filter fun e =>
    decide (e < G.m ∧ (G.edges.getD e (0, 0)).1 < G.n ∧ (G.edges.getD e (0, 0)).1 ∉ Z ∧
      (G.edges.getD e (0, 0)).2 < G.n ∧ (G.edges.getD e (0, 0)).2 ∉ Z ∧
      ∀ i ∈ keptSphIdxs, ∀ j ∈ R0.cells[i].edges, compEdgeToG.getD j 0 ≠ e)
  face := f_e.1

open Classical in
/-- Concrete non-vortex cell `i` of `concreteSphereRend`. -/
noncomputable def concreteSphereOrdCell (G : Graph) (R0 : Rendition) (compEdgeToG : List ℕ)
    {F : ℕ} (cellFace₁ : Fin R0.cells.length → Fin F) (i : Fin R0.cells.length) : Cell where
  ports := R0.cells[i].ports
  verts := R0.cells[i].verts
  edges := (List.range G.m).filter fun e =>
    decide (∃ j ∈ R0.cells[i].edges, compEdgeToG.getD j 0 = e)
  face := (cellFace₁ i).1

open Classical in
/-- Concrete sphere rendition `R_sph` assembled from the first concrete peel along `Γ_e`. -/
noncomputable def concreteSphereRend (G : Graph) (Z : Finset ℕ) [DecidablePred (· ∈ Z)]
    (M_sph : NodeMap) (f_e : Fin M_sph.F) (Ω_e : List ℕ)
    (R0 : Rendition) (compEdgeToG : List ℕ)
    (keptSphIdxs : List (Fin R0.cells.length))
    (cellFace₁ : Fin R0.cells.length → Fin M_sph.F) : SurfaceRendition where
  map := M_sph
  cells :=
    concreteSphereCenterCell G Z M_sph f_e Ω_e R0 compEdgeToG keptSphIdxs ::
      keptSphIdxs.map (concreteSphereOrdCell G R0 compEdgeToG cellFace₁)

open Classical in
/-- Concrete working vertex list `vs_work` (strictly increasing in `0 .. G.n - 1`). -/
noncomputable def concreteVsWork (G : Graph) (Z : Finset ℕ) [DecidablePred (· ∈ Z)]
    (M_work0 : NodeMap) (c_e : Cell) (R0 : Rendition)
    (annIdxs : List (Fin R0.cells.length)) : List ℕ :=
  (List.range G.n).filter fun v =>
    decide (v ∉ Z ∧ (M_work0.IsNode v ∨ v ∈ c_e.verts ∨ ∃ i ∈ annIdxs, v ∈ R0.cells[i].verts))

open Classical in
/-- Concrete working edge list `edges_work` (strictly increasing in `Fin G.m`). -/
noncomputable def concreteEdgesWork (G : Graph) (c_e : Cell) (R0 : Rendition) (compEdgeToG : List ℕ)
    (annIdxs : List (Fin R0.cells.length)) : List (Fin G.m) :=
  (List.finRange G.m).filter fun e =>
    decide (e.1 ∈ c_e.edges ∨ ∃ i ∈ annIdxs, ∃ j ∈ R0.cells[i].edges, compEdgeToG.getD j 0 = e.1)

/-- Concrete working society `S_work`. -/
def concreteWorkSociety (G : Graph) (vs_work : List ℕ) (edges_work : List (Fin G.m))
    (Ω_work : List ℕ) : Society where
  graph :=
    { n := vs_work.length
      edges := edges_work.map fun e => (vs_work.idxOf (G.edge e).1, vs_work.idxOf (G.edge e).2) }
  sites := Ω_work.map fun v => vs_work.idxOf v

open Classical in
/-- Concrete working rendition `R_work`. -/
noncomputable def concreteWorkRend {G : Graph} (M_work0 : NodeMap) (f_work f_e_work : Fin M_work0.F)
    (Ω_e : List ℕ) (c_e : Cell) (R0 : Rendition) (compEdgeToG : List ℕ)
    (annIdxs : List (Fin R0.cells.length))
    (cellFace₂ : Fin R0.cells.length → Fin M_work0.F)
    (vs_work : List ℕ) (edges_work : List (Fin G.m)) : Rendition where
  map := M_work0.relabelNodes (fun v => vs_work.idxOf v)
  outer := f_work.1
  cells :=
    let relabel := fun v => vs_work.idxOf v
    let mkWorkCenter : Cell :=
      { ports := Ω_e.map relabel
        verts := c_e.verts.map relabel
        edges := ((List.finRange edges_work.length).filter fun k =>
          decide ((edges_work[k]).1 ∈ c_e.edges)).map Fin.val
        face := f_e_work.1 }
    let mkWorkCell (i : Fin R0.cells.length) : Cell :=
      { ports := R0.cells[i].ports.map relabel
        verts := R0.cells[i].verts.map relabel
        edges := ((List.finRange edges_work.length).filter fun k =>
          decide (∃ j ∈ R0.cells[i].edges, compEdgeToG.getD j 0 = (edges_work[k]).1)).map Fin.val
        face := (cellFace₂ i).1 }
    mkWorkCenter :: annIdxs.map mkWorkCell
  center := 0

end

public lemma concretePeelMap_lab (M : NodeMap) (C' kept : List (Fin M.F))
    (x : Fin (concretePeelMap M C' kept).F) :
    (concretePeelMap M C' kept).lab x = M.lab (kept[x.1]'x.2) := rfl

public section

public lemma filterMap_some_length {α : Type} (f : α → Option ℕ) (l : List α)
    (hall : ∀ x ∈ l, ∃ y, f x = some y) : (l.filterMap f).length = l.length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨y, hy⟩ := hall a List.mem_cons_self
    simp [hy, ih (fun x hx => hall x (List.mem_cons_of_mem a hx))]

public lemma filterMap_some_getElem {α : Type} (f : α → Option ℕ) (l : List α)
    (hall : ∀ x ∈ l, ∃ y, f x = some y) (i : ℕ) (hi : i < l.length) :
    f (l[i]'hi) = some ((l.filterMap f)[i]'(by rw [filterMap_some_length f l hall]; exact hi)) := by
  induction l generalizing i with
  | nil => cases hi
  | cons a as ih =>
    obtain ⟨y, hy⟩ := hall a List.mem_cons_self
    cases i with
    | zero => simp [hy]
    | succ k =>
      have hk : k < as.length := by simp at hi; wr_omega
      simpa [hy] using ih (fun x hx => hall x (List.mem_cons_of_mem a hx)) k hk

private lemma sphere_node_side_or_Om {S : Society} {R_cyl : Rendition}
    (T : TracedMap S R_cyl) {Γ_e : List (Fin T.map.F)} (hΓe_cyc : T.map.IsCycle Γ_e)
    (side₁ : List ℕ)
    (hside₁ : ∀ z : Fin T.map.F, side₁.getD z.1 0 = 1 ↔ T.map.toMap.SameFaceSide Γ_e T.centerFlag z)
    {M_sph : NodeMap}
    (hM_eq : M_sph = concretePeelMap T.map (T.map.toMap.alignCycleToSide Γ_e T.centerFlag) (keptFlagsBySide T.map.toMap side₁))
    (u : ℕ) (hnd : M_sph.IsNode u) :
    u ∈ Γ_e.filterMap T.map.lab ∨
      ∀ z : Fin T.map.F, T.map.lab z = some u → T.onDiskSide Γ_e z := by
  subst hM_eq
  rcases hnd with ⟨x, hx⟩
  by_cases hOm : u ∈ Γ_e.filterMap T.map.lab
  · exact Or.inl hOm
  · right
    have hnt : u ∉ T.trackNodes Γ_e := fun h => hOm (by simpa [TracedMap.trackNodes, List.mem_filterMap] using h)
    let kept₁ := keptFlagsBySide T.map.toMap side₁
    have hxu : T.map.lab (kept₁[x.1]'x.2) = some u := by rwa [concretePeelMap_lab] at hx
    have hkx_keep : T.onDiskSide Γ_e (kept₁[x.1]'x.2) ∨ T.onDiskSide Γ_e (T.map.t2 (kept₁[x.1]'x.2)) :=
      ((keptFlagsBySide_spec Γ_e T.centerFlag side₁ hside₁).2 (kept₁[x.1]'x.2) |>.mp (List.getElem_mem x.2)).imp
        (fun h1 => h1.symm) (fun h2 => h2.symm)
    have hkx_in : T.onDiskSide Γ_e (kept₁[x.1]'x.2) := by
      rcases hkx_keep with h | h
      · exact h
      · have hnot_on : ¬ T.map.toMap.OnCycle Γ_e (kept₁[x.1]'x.2) := fun ⟨c, hc, hse⟩ => by
          rcases (T.map.sameEdge_iff T.valid.1).mp hse with rfl | h2 | h3 | h4
          · exact hnt ⟨kept₁[x.1]'x.2, hc, hxu⟩
          · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
            have hlab_nxt : T.map.lab (Γ_e[(k + 1) % Γ_e.length]'(Nat.mod_lt _ hΓe_cyc.1)) = some u :=
              (T.valid.lab_eq_of_sameVertex (hΓe_cyc.2.2.2 ⟨k, hk⟩)).symm.trans (h2 ▸ hxu)
            exact hnt ⟨_, List.getElem_mem _, hlab_nxt⟩
          · exact hnt ⟨c, hc, by rw [← (T.valid.2.1 c).2, ← h3]; exact hxu⟩
          · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
            have hlab_t0 : T.map.lab (T.map.t0 (Γ_e[k]'hk)) = some u := by
              rw [← (T.valid.2.1 (T.map.t0 (Γ_e[k]'hk))).2, ← T.valid.1.t0_t2, ← h4]; exact hxu
            exact hnt ⟨_, List.getElem_mem _, (T.valid.lab_eq_of_sameVertex (hΓe_cyc.2.2.2 ⟨k, hk⟩)).symm.trans hlab_t0⟩
        exact .trans _ _ _ (.rel _ _ (Or.inr ⟨rfl, hnot_on⟩)) h
    intro z hz
    exact .trans _ _ _ (T.sameFaceSide_of_sameVertex_not_trackNode hΓe_cyc hnt hz hxu) hkx_in

open Classical in
private lemma sphere_edgeToG_comp {G : Graph} {h r : ℕ} {Z : Finset ℕ} [DecidablePred (· ∈ Z)]
    (B : Wall G h r) (hdisjZ : Disjoint B.verts (Z : Set ℕ))
    (edgeToG : Fin (B.toDeleteVerts hdisjZ).compassGraph.m → Fin G.m)
    (heq : ∀ j, G.edge (edgeToG j) = (B.toDeleteVerts hdisjZ).compassGraph.edge j)
    (j : Fin (B.toDeleteVerts hdisjZ).compassGraph.m) :
    (G.edge (edgeToG j)).1 ∈ (B.toDeleteVerts hdisjZ).compassVerts ∧
    (G.edge (edgeToG j)).2 ∈ (B.toDeleteVerts hdisjZ).compassVerts := by
  rw [heq j]
  have hmem : (B.toDeleteVerts hdisjZ).compassGraph.edge j ∈ (B.toDeleteVerts hdisjZ).compassGraph.edges :=
    List.getElem_mem j.2
  simp only [Wall.compassGraph, List.mem_filterMap, List.mem_finRange, true_and] at hmem
  rcases hmem with ⟨k, hk⟩
  by_cases h : decide (((deleteVertsGraph G Z).edge k).1 ∈ (B.toDeleteVerts hdisjZ).compassVerts ∧
      ((deleteVertsGraph G Z).edge k).2 ∈ (B.toDeleteVerts hdisjZ).compassVerts) = true
  · rw [ite_eq_left_iff.mpr (fun hn => (hn h).elim)] at hk
    have hkeq : (deleteVertsGraph G Z).edge k = (B.toDeleteVerts hdisjZ).compassGraph.edge j := Option.some.inj hk
    rw [← hkeq]
    exact of_decide_eq_true h
  · rw [ite_eq_right_iff.mpr (fun hp => (h hp).elim)] at hk; exact nomatch hk

private lemma sphere_shrunkFace_disj {S : Society} {R_cyl : Rendition}
    (T : TracedMap S R_cyl) {ia ib : Fin R_cyl.cells.length} (hne : ia ≠ ib) :
    ¬ T.map.SameFace (T.shrunkFace (fun _ => false) ia) (T.shrunkFace (fun _ => false) ib) := by
  intro hsfT
  unfold TracedMap.shrunkFace at hsfT
  by_cases hca : ia.1 = R_cyl.center
  · by_cases hcb : ib.1 = R_cyl.center
    · exact hne (Fin.ext (hca.trans hcb.symm))
    · simp only [hca, hcb, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte] at hsfT
      exact (T.cell_ne_center ib hcb).1 hsfT.symm
  · by_cases hcb : ib.1 = R_cyl.center
    · simp only [hca, hcb, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte] at hsfT
      exact (T.cell_ne_center ia hca).1 hsfT
    · simp only [hca, hcb, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte] at hsfT
      exact (T.cells_face_disjoint ia ib hca hcb hne).1 hsfT

/-- Helper 1 for `buildWallSphereDataConcrete`: builds `SphereStepData` from `side₁` after
substituting `Γ_e' = T.map.toMap.alignCycleToSide Γ_e T.centerFlag` so zero map casts occur. -/
public theorem buildSphereStepConcrete {G : Graph} {σ : ℕ} (hσ : 10 ≤ σ)
    {Z : Finset ℕ} [DecidablePred (· ∈ Z)]
    (B : Wall G (6 * σ + 21) (6 * σ + 21)) (hdisjZ : Disjoint B.verts (Z : Set ℕ))
    {R0 R_cyl : Rendition}
    (hR0_len : R_cyl.cells.length = R0.cells.length)
    (hR0_ports : ∀ i : Fin R_cyl.cells.length, R_cyl.cells[i].ports = (R0.cells[i.1]'(hR0_len ▸ i.2)).ports)
    (hR0_verts : ∀ i : Fin R_cyl.cells.length,
      R_cyl.cells[i].verts.filter (fun v => @decide (v ∈ (B.toDeleteVerts hdisjZ).compassVerts) (Classical.propDecidable _)) =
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
      T.map.toMap.SameFaceSide (T.fullTrace hR_cyl hGe hAve) T.centerFlag z)
    (Γ_e' : List (Fin T.map.F))
    (hΓe'_eq : Γ_e' = T.map.toMap.alignCycleToSide (T.fullTrace hR_cyl hGe hAve) T.centerFlag)
    (hΓe'_pos : 0 < Γ_e'.length)
    (hf_e_lt : (keptFlagsBySide T.map.toMap side₁).idxOf (T.map.t2 (Γ_e'[0]'hΓe'_pos)) <
      (concretePeelMap T.map Γ_e' (keptFlagsBySide T.map.toMap side₁)).F)
    (hf_ext_lt : (keptFlagsBySide T.map.toMap side₁).idxOf T.centerFlag <
      (concretePeelMap T.map Γ_e' (keptFlagsBySide T.map.toMap side₁)).F) :
    let Γ_e := T.fullTrace hR_cyl hGe hAve
    let Γ_w := T.fullTrace hR_cyl hGw hAvw
    let kept₁ := keptFlagsBySide T.map.toMap side₁
    let M_sph := concretePeelMap T.map Γ_e' kept₁
    let f_e : Fin M_sph.F := ⟨kept₁.idxOf (T.map.t2 (Γ_e'[0]'hΓe'_pos)), hf_e_lt⟩
    let Ω_e := Γ_e.filterMap T.map.lab
    let keptSphIdxs0 : List (Fin R0.cells.length) :=
      (List.finRange R0.cells.length).filter fun i =>
        side₁.getD (T.shrunkFace (fun _ => false) ⟨i.1, hR0_len.symm ▸ i.2⟩).1 0 == 1
    let cellFace₁0 : Fin R0.cells.length → Fin M_sph.F := fun i =>
      let idx := kept₁.idxOf (T.shrunkFace (fun _ => false) ⟨i.1, hR0_len.symm ▸ i.2⟩)
      if h : idx < M_sph.F then ⟨idx, h⟩ else f_e
    let R_sph := concreteSphereRend G Z M_sph f_e Ω_e R0 compEdgeToG keptSphIdxs0 cellFace₁0
    let Γ_work_sph : List (Fin M_sph.F) := Γ_w.map fun c =>
      let idx := kept₁.idxOf c
      if h : idx < M_sph.F then ⟨idx, h⟩ else f_e
    let f_ext : Fin M_sph.F := ⟨kept₁.idxOf T.centerFlag, hf_ext_lt⟩
    ∃ S : SphereStepData Z B hdisjZ T Γ_e Γ_w,
      S.M_sph = M_sph ∧
      S.R_sph = R_sph ∧
      S.f_e.1 = f_e.1 ∧
      S.f_ext.1 = f_ext.1 ∧
      S.Γ_work_sph.map Fin.val = Γ_work_sph.map Fin.val ∧
      S.c_e = R_sph.cells[0]'(by simp [R_sph, concreteSphereRend]) ∧
      (∀ i : Fin R_cyl.cells.length, (S.cellFace₁ i).1 = (cellFace₁0 ⟨i.1, hR0_len ▸ i.2⟩).1) ∧
      (∀ i : Fin R_cyl.cells.length, S.cellPorts₁ i = R_cyl.cells[i].ports) ∧
      (∀ i : Fin R_cyl.cells.length, (S.mkSphCell i).verts = (R0.cells[i.1]'(hR0_len ▸ i.2)).verts) ∧
      (∀ i : Fin R_cyl.cells.length, (S.mkSphCell i).edges =
        (List.range G.m).filter fun e =>
          @decide (∃ j ∈ (R0.cells[i.1]'(hR0_len ▸ i.2)).edges, compEdgeToG.getD j 0 = e) (Classical.propDecidable _)) ∧
      (∀ j : Fin (B.toDeleteVerts hdisjZ).compassGraph.m, (S.edgeToG j).1 = compEdgeToG.getD j.1 0) := by
  subst hΓe'_eq
  intro Γ_e Γ_w kept₁ M_sph f_e Ω_e keptSphIdxs0 cellFace₁0 R_sph Γ_work_sph f_ext
  let B_Z := B.toDeleteVerts hdisjZ
  let V_off : Finset ℕ := Finset.range G.n \ Z
  let arcChoice : Fin R_cyl.cells.length → Bool := fun _ => false
  have hh2 : 2 ≤ 6 * σ + 21 := by wr_omega
  have hcomp_off : ∀ v ∈ B_Z.compassVerts, v ∈ V_off := fun v hv => by
    have := B.compassVerts_disjoint_deleteVerts hh2 hh2 hdisjZ v hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr this.1, this.2⟩
  have hΓe_cyc := T.fullTrace_isCycle hR_cyl hGe hAve
  have hlab_e : ∀ c ∈ Γ_e, ∃ v, T.map.lab c = some v := fun c _ => let ⟨v, _, hv⟩ := hT_lab_comp c; ⟨v, hv⟩
  have hlab_w : ∀ c ∈ Γ_w, ∃ v, T.map.lab c = some v := fun c _ => let ⟨v, _, hv⟩ := hT_lab_comp c; ⟨v, hv⟩
  obtain ⟨e₁, f_e', he₁_val, he₁_symm, hf_e'_val, hMs_v, hMs_χ, hMs_lab, hMs_t0, hMs_t2, hMs_sv, hMs_se,
      hMs_felen, hMs_festep, hMs_unt⟩ :=
    concretePeelMap_spec T.valid T.sphere hΓe_cyc T.centerFlag side₁ hside₁
  have hf_e_eq : f_e = f_e' := Fin.ext hf_e'_val.symm
  have hMs_lab_comp : ∀ x : Fin M_sph.F, ∃ v ∈ B_Z.compassVerts, M_sph.lab x = some v :=
    fun x => hT_lab_comp (kept₁[x.1]'x.2)
  let Γ_e_al := T.map.toMap.alignCycleToSide Γ_e T.centerFlag
  have hΓe'_sfs := T.map.toMap.alignCycleToSide_sameFaceSide_iff Γ_e T.centerFlag
  have hΓe'_len : Γ_e_al.length = Γ_e.length := T.map.toMap.alignCycleToSide_length Γ_e T.centerFlag
  have hΓe'_lab : ∀ i (hi : i < Γ_e_al.length), T.map.lab (Γ_e_al[i]'hi) = T.map.lab (Γ_e[i]'(hΓe'_len ▸ hi)) :=
    fun i hi => T.map.alignCycleToSide_lab T.valid Γ_e T.centerFlag i hi
  let toR0 : Fin R_cyl.cells.length → Fin R0.cells.length := fun i => ⟨i.1, hR0_len ▸ i.2⟩
  let fromR0 : Fin R0.cells.length → Fin R_cyl.cells.length := fun i => ⟨i.1, hR0_len.symm ▸ i.2⟩
  let keptSphIdxs : List (Fin R_cyl.cells.length) := keptSphIdxs0.map fromR0
  have hkeptSph_nd : keptSphIdxs.Nodup :=
    ((List.nodup_finRange _).filter _).map fun a b (h : fromR0 a = fromR0 b) =>
      Fin.ext (congrArg (fun x : Fin R_cyl.cells.length => x.1) h)
  have hmem_keptSph : ∀ i : Fin R_cyl.cells.length,
      i ∈ keptSphIdxs ↔ T.onDiskSide Γ_e (T.shrunkFace arcChoice i) := by
    intro i
    simp only [keptSphIdxs, keptSphIdxs0, List.mem_map, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ((hside₁ _).mp hj).symm
    · intro h; exact ⟨toR0 i, (hside₁ _).mpr h.symm, Fin.ext rfl⟩
  let cellFace₁ : Fin R_cyl.cells.length → Fin M_sph.F := fun i => cellFace₁0 (toR0 i)
  have hcellFace₁_eq : ∀ i : Fin R_cyl.cells.length, ∀ hi : T.onDiskSide Γ_e (T.shrunkFace arcChoice i),
      cellFace₁ i = e₁ ⟨T.shrunkFace arcChoice i, Or.inl ((hΓe'_sfs _ _).mpr hi.symm)⟩ := by
    intro i hi
    apply Fin.ext
    have hmem : T.shrunkFace arcChoice i ∈ kept₁ :=
      (keptFlagsBySide_spec Γ_e T.centerFlag side₁ hside₁).2 _ |>.mpr (Or.inl hi.symm)
    have hlt : kept₁.idxOf (T.shrunkFace arcChoice i) < M_sph.F := List.idxOf_lt_length_of_mem hmem
    change (if h : kept₁.idxOf (T.shrunkFace arcChoice i) < M_sph.F then ⟨_, h⟩ else f_e).1 = _
    rw [dif_pos hlt, he₁_val]
  have hΩe_len : Ω_e.length = Γ_e.length := filterMap_some_length T.map.lab Γ_e hlab_e
  have hΩe_get : ∀ i (hi : i < Γ_e.length), T.map.lab (Γ_e[i]'hi) = some (Ω_e[i]'(hΩe_len.symm ▸ hi)) :=
    fun i hi => filterMap_some_getElem T.map.lab Γ_e hlab_e i hi
  have hΩe_mem_iff : ∀ v, v ∈ Ω_e ↔ v ∈ T.trackNodes Γ_e := fun v => by
    simp only [Ω_e, TracedMap.trackNodes, List.mem_filterMap, Set.mem_ofPred_eq]
  have hΩe_nd : Ω_e.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : i.1 < Γ_e.length := hΩe_len ▸ i.2
    have hj : j.1 < Γ_e.length := hΩe_len ▸ j.2
    have hget_i := hΩe_get i.1 hi
    have hget_j := hΩe_get j.1 hj
    have hlab_eq : T.map.lab (Γ_e[j.1]'hj) = some (Ω_e[i.1]'i.2) := by
      simpa only [hij] using hget_j
    have hsv := T.valid.2.2 _ _ _ hget_i hlab_eq
    by_contra hne
    exact hΓe_cyc.2.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hne (Fin.ext (Fin.mk.inj h))) hsv
  have hΩe_comp : ∀ v ∈ Ω_e, v ∈ B_Z.compassVerts := fun v hv => by
    obtain ⟨c, _, hc⟩ := (hΩe_mem_iff v).mp hv
    obtain ⟨u, hu, hcu⟩ := hT_lab_comp c
    exact (Option.some.inj (hcu.symm.trans hc)) ▸ hu
  have hΩe_app : M_sph.AppearsAround f_e Ω_e := by
    rw [hf_e_eq]
    refine ⟨f_e', M_sph.sameFace_refl f_e', fun i => i.1, fun _ _ h => h, ?_, ?_⟩
    · intro i; rw [hMs_felen, hΓe'_len, ← hΩe_len]; exact i.2
    · intro i
      have hi' : i.1 < Γ_e_al.length := by rw [hΓe'_len, ← hΩe_len]; exact i.2
      rw [(hMs_festep ⟨i.1, hi'⟩).2, Fin.getElem_fin, hΓe'_lab i.1 hi']
      exact hΩe_get i.1 (hΓe'_len ▸ hi')
  have hΩe_node : ∀ v ∈ Ω_e, M_sph.IsNode v := fun v hv => by
    obtain ⟨f0, _, idx, _, _, hlab⟩ := hΩe_app
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
    exact ⟨M_sph.faceStep^[idx ⟨k, hk⟩] f0, hlab ⟨k, hk⟩⟩
  have hMs_node_comp : ∀ v, M_sph.IsNode v → v ∈ B_Z.compassVerts := fun v ⟨x, hx⟩ => by
    obtain ⟨u, hu, hux⟩ := hMs_lab_comp x
    exact (Option.some.inj (hux.symm.trans hx)) ▸ hu
  have hMs_node_T : ∀ v, M_sph.IsNode v → T.map.IsNode v := fun v ⟨x, hx⟩ =>
    ⟨kept₁[x.1]'x.2, by rwa [concretePeelMap_lab] at hx⟩
  let cellPorts₁ : Fin R_cyl.cells.length → List ℕ := fun i => R_cyl.cells[i].ports
  have hkept_port_face₁ : ∀ i : Fin R_cyl.cells.length, T.onDiskSide Γ_e (T.shrunkFace arcChoice i) →
      ∀ v ∈ R_cyl.cells[i].ports, v ∈ B_Z.compassVerts →
        ∃ z : Fin M_sph.F, M_sph.SameFace z (cellFace₁ i) ∧ M_sph.lab z = some v := by
    intro i hi v hvp _
    obtain ⟨z, hzf, hzl⟩ := T.port_in_shrunkFace hCyl arcChoice i hvp
    have hz_sfs : T.map.toMap.SameFaceSide Γ_e_al T.centerFlag z :=
      (hΓe'_sfs _ _).mpr (.trans _ _ _ hi.symm ((Map.sameFace_iff_eqvGen.mp hzf.symm).mono fun _ _ h => Or.inl h))
    obtain ⟨_, _, _, _, hsf_iff, _⟩ := hMs_unt (T.shrunkFace arcChoice i) ((hΓe'_sfs _ _).mpr hi.symm)
    refine ⟨e₁ ⟨z, Or.inl hz_sfs⟩, ?_, (hMs_lab _).trans hzl⟩
    rw [hcellFace₁_eq i hi]
    exact ((hsf_iff ⟨z, Or.inl hz_sfs⟩).mpr hzf.symm).symm
  have hcellPorts₁_spec : ∀ i : Fin R_cyl.cells.length, T.onDiskSide Γ_e (T.shrunkFace arcChoice i) →
      (cellPorts₁ i).Nodup ∧ (cellPorts₁ i).length ≤ 3 ∧
      (∀ v, v ∈ cellPorts₁ i ↔ v ∈ R_cyl.cells[i].ports ∧ v ∈ B_Z.compassVerts) ∧
      M_sph.AppearsAround (cellFace₁ i) (cellPorts₁ i) := fun i hi => by
    have hnd := (hR_cyl.cell_props (List.getElem_mem i.2)).1
    have hlen3 : (cellPorts₁ i).length ≤ 3 := hOrd _ (List.getElem_mem i.2)
    exact ⟨hnd, hlen3, fun v => ⟨fun hv => ⟨hv, hR0_ports_comp i v hv⟩, fun h => h.1⟩,
      Wall.appearsAround_of_le_three hMs_v hnd hlen3
        (fun v hv => hkept_port_face₁ i hi v hv (hR0_ports_comp i v hv))⟩
  have hcellFace₁_ne_fe : ∀ i, T.onDiskSide Γ_e (T.shrunkFace arcChoice i) → ¬ M_sph.SameFace (cellFace₁ i) f_e := by
    intro i hi hsf
    rw [hcellFace₁_eq i hi, hf_e_eq] at hsf
    exact (hMs_unt _ ((hΓe'_sfs _ _).mpr hi.symm)).choose_spec.1 hsf.symm
  have hcellFace₁_disj : ∀ ia ib, T.onDiskSide Γ_e (T.shrunkFace arcChoice ia) →
      T.onDiskSide Γ_e (T.shrunkFace arcChoice ib) → ia ≠ ib →
      ¬ M_sph.SameFace (cellFace₁ ia) (cellFace₁ ib) := by
    intro ia ib hia hib hne hsf
    rw [hcellFace₁_eq ia hia, hcellFace₁_eq ib hib] at hsf
    exact sphere_shrunkFace_disj T hne
      (((hMs_unt _ ((hΓe'_sfs _ _).mpr hia.symm)).choose_spec.2.2.2.1 _).mp hsf)
  have hMs_node_side_or_Om : ∀ u, M_sph.IsNode u → u ∈ Ω_e ∨
      ∀ z : Fin T.map.F, T.map.lab z = some u → T.onDiskSide Γ_e z :=
    fun u hnd => sphere_node_side_or_Om T hΓe_cyc side₁ hside₁ rfl u hnd
  let edgeToG : Fin B_Z.compassGraph.m → Fin G.m := fun j => ⟨compEdgeToG.getD j.1 0, hcompEdge_lt j⟩
  have hedgeToG_comp : ∀ j : Fin B_Z.compassGraph.m,
      (G.edge (edgeToG j)).1 ∈ B_Z.compassVerts ∧ (G.edge (edgeToG j)).2 ∈ B_Z.compassVerts :=
    fun j => sphere_edgeToG_comp B hdisjZ edgeToG hcompEdge_eq j
  have hedgeToG_surj : ∀ e : Fin G.m, (G.edge e).1 ∈ B_Z.compassVerts → (G.edge e).2 ∈ B_Z.compassVerts →
      ∃ j : Fin B_Z.compassGraph.m, edgeToG j = e := fun e h1 h2 =>
    let ⟨j, hj⟩ := hcompEdge_surj e h1 h2; ⟨j, Fin.ext hj⟩
  let c_e : Cell := concreteSphereCenterCell G Z M_sph f_e Ω_e R0 compEdgeToG keptSphIdxs0
  let mkSphCell : Fin R_cyl.cells.length → Cell := fun i =>
    concreteSphereOrdCell G R0 compEdgeToG cellFace₁0 (toR0 i)
  have hmkSph_ports : ∀ i, (mkSphCell i).ports = cellPorts₁ i := fun i => (hR0_ports i).symm
  have hmkSph_verts : ∀ (i : Fin R_cyl.cells.length) (v : ℕ), v ∈ (mkSphCell i).verts ↔ v ∈ (R_cyl.cells[i.1]'i.2).verts ∧ v ∈ B_Z.compassVerts := fun i v => by
    change v ∈ (R0.cells[i.1]'(hR0_len ▸ i.2)).verts ↔ _
    rw [← hR0_verts i, List.mem_filter, @decide_eq_true_eq _ (Classical.propDecidable _)]
    exact Iff.rfl
  have hmkSph_edge_iff : ∀ (i : Fin R_cyl.cells.length) (e : ℕ), e ∈ (mkSphCell i).edges ↔
      ∃ j : Fin B_Z.compassGraph.m, j.val ∈ (R_cyl.cells[i.val]'i.isLt).edges ∧ (edgeToG j).val = e := by
    intro i e
    have hre : (R0.cells[(toR0 i).1]'(toR0 i).2).edges = (R_cyl.cells[i.1]'i.2).edges := (hR0_edges i).symm
    change e ∈ (List.range G.m).filter (fun e => @decide (∃ j ∈ (R0.cells[(toR0 i).1]'(toR0 i).2).edges, compEdgeToG.getD j 0 = e) (Classical.propDecidable _)) ↔ _
    rw [hre, List.mem_filter, List.mem_range, @decide_eq_true_eq _ (Classical.propDecidable _)]
    constructor
    · rintro ⟨_, j, hj, rfl⟩
      exact ⟨⟨j, (hR_cyl.edge_ends_in_cell (List.getElem_mem i.2) hj).1⟩, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨hcompEdge_lt j, j.1, hj, rfl⟩
  have hR_sph_cells_eq : R_sph.cells = c_e :: keptSphIdxs.map mkSphCell := by
    change c_e :: keptSphIdxs0.map _ = c_e :: keptSphIdxs.map mkSphCell
    congr 1; simp only [keptSphIdxs, List.map_map]
    apply List.map_congr_left; intro i _; rfl
  have hR_sph_eq : R_sph = { map := M_sph, cells := c_e :: keptSphIdxs.map mkSphCell } := by
    show SurfaceRendition.mk M_sph R_sph.cells = SurfaceRendition.mk M_sph (c_e :: keptSphIdxs.map mkSphCell)
    rw [hR_sph_cells_eq]
  have hper_not_kept : ∀ v ∈ B_Z.perimeterVerts, ¬ M_sph.IsNode v ∧ ∀ i ∈ keptSphIdxs, v ∉ (mkSphCell i).verts := by
    intro v hv; obtain ⟨hnt, hlab_out, hcell_out⟩ := hper_e v hv
    refine ⟨fun hnd => ?_, fun i hi hvi => ?_⟩
    · rcases hMs_node_side_or_Om v hnd with hOm | hall
      · exact hnt ((hΩe_mem_iff v).mp hOm)
      · obtain ⟨z, hz⟩ := hMs_node_T v hnd; exact hsep_e (.trans _ _ _ (hall z hz).symm (hlab_out z hz))
    · exact hsep_e (.trans _ _ _ ((hmem_keptSph i).mp hi).symm (hcell_out arcChoice i ((hmkSph_verts i v).mp hvi).1))
  have hce_verts_iff : ∀ v, v ∈ c_e.verts ↔
      v ∈ V_off ∧ (v ∈ Ω_e ∨ ¬ (M_sph.IsNode v ∨ ∃ i ∈ keptSphIdxs, v ∈ (mkSphCell i).verts)) := by
    intro v
    change v ∈ (List.range G.n).filter _ ↔ _
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, V_off, Finset.mem_sdiff, Finset.mem_range]
    have hex_iff : (∃ i ∈ keptSphIdxs0, v ∈ R0.cells[i].verts) ↔ ∃ i ∈ keptSphIdxs, v ∈ (mkSphCell i).verts := by
      simp only [keptSphIdxs, List.mem_map]
      exact ⟨fun ⟨i, hi, hvi⟩ => ⟨fromR0 i, ⟨i, hi, rfl⟩, hvi⟩, fun ⟨_, ⟨i, hi, rfl⟩, hvi⟩ => ⟨i, hi, hvi⟩⟩
    rw [hex_iff]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
  have hce_edges_iff : ∀ e : ℕ, e ∈ c_e.edges ↔
      ∃ he : e < G.m, (G.edge ⟨e, he⟩).1 ∈ V_off ∧ (G.edge ⟨e, he⟩).2 ∈ V_off ∧
        ∀ i ∈ keptSphIdxs, e ∉ (mkSphCell i).edges := by
    intro e
    change e ∈ (List.range G.m).filter _ ↔ _
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, V_off, Finset.mem_sdiff, Finset.mem_range]
    constructor
    · rintro ⟨he, _, h1lt, h1Z, h2lt, h2Z, hnot⟩
      have hge : G.edges.getD e (0, 0) = G.edge ⟨e, he⟩ := List.getD_eq_getElem _ _ he
      rw [hge] at h1lt h1Z h2lt h2Z
      refine ⟨he, ⟨h1lt, h1Z⟩, ⟨h2lt, h2Z⟩, fun i hi hmem => ?_⟩
      obtain ⟨j, hj, hjeq⟩ := (hmkSph_edge_iff i e).mp hmem
      simp only [keptSphIdxs, List.mem_map] at hi; rcases hi with ⟨i0, hi0, rfl⟩
      have hj0 : j.1 ∈ (R0.cells[i0.1]'i0.2).edges := by
        change j.1 ∈ (R0.cells[(fromR0 i0).1]'(hR0_len ▸ (fromR0 i0).2)).edges
        rwa [← hR0_edges (fromR0 i0)]
      exact hnot i0 hi0 j.1 hj0 hjeq
    · rintro ⟨he, ⟨h1lt, h1Z⟩, ⟨h2lt, h2Z⟩, hnot⟩
      have hge : G.edges.getD e (0, 0) = G.edge ⟨e, he⟩ := List.getD_eq_getElem _ _ he
      refine ⟨he, he, hge.symm ▸ h1lt, hge.symm ▸ h1Z, hge.symm ▸ h2lt, hge.symm ▸ h2Z, fun i0 hi0 j hj hjeq => ?_⟩
      have hj_cyl : j ∈ (R_cyl.cells[(fromR0 i0).1]'(fromR0 i0).2).edges := by
        change j ∈ R_cyl.cells[fromR0 i0].edges
        rw [hR0_edges (fromR0 i0)]; exact hj
      exact hnot (fromR0 i0) (List.mem_map.mpr ⟨i0, hi0, rfl⟩)
        ((hmkSph_edge_iff (fromR0 i0) e).mpr ⟨⟨j, (hR_cyl.edge_ends_in_cell (List.getElem_mem _) hj_cyl).1⟩, hj_cyl, hjeq⟩)
  have hR_sph_ok : R_sph.IsRenditionOff G Z := by
    rw [hR_sph_eq]
    exact prove_sphere_isRenditionOff B hdisjZ hR_cyl hCyl T Γ_e hΓe_cyc hsep_e
      edgeToG hcompEdge_inj hcompEdge_eq hedgeToG_comp hedgeToG_surj
      M_sph hMs_v hMs_node_comp hMs_node_T f_e Ω_e hΩe_mem_iff hΩe_nd hΩe_comp hΩe_app hΩe_node
      keptSphIdxs hkeptSph_nd hmem_keptSph cellFace₁ cellPorts₁
      hcellPorts₁_spec hcellFace₁_ne_fe hcellFace₁_disj hkept_port_face₁
      hMs_node_side_or_Om hcomp_off mkSphCell hmkSph_ports hmkSph_verts hmkSph_edge_iff
      (fun _ => rfl) hper_not_kept c_e rfl rfl hce_verts_iff hce_edges_iff
  have hMs_filt_lab : (@NodeMap.filterLabels M_sph (· ∈ B_Z.compassVerts) (Classical.decPred _)).lab = M_sph.lab :=
    funext fun x => by
      obtain ⟨v, hv, hxv⟩ := hMs_lab_comp x
      show (match M_sph.lab x with
        | some w => @ite _ (w ∈ B_Z.compassVerts) (Classical.decPred _ w) (some w) none
        | none => none) = M_sph.lab x
      rw [hxv]; simp [hv]
  have hcellPorts₁_spec_filt : ∀ i, T.onDiskSide Γ_e (T.shrunkFace arcChoice i) →
      (cellPorts₁ i).Nodup ∧ (cellPorts₁ i).length ≤ 3 ∧
      (∀ v, v ∈ cellPorts₁ i ↔ v ∈ R_cyl.cells[i].ports ∧ v ∈ B_Z.compassVerts) ∧
      (@NodeMap.filterLabels M_sph (· ∈ B_Z.compassVerts) (Classical.decPred _)).AppearsAround (cellFace₁ i) (cellPorts₁ i) :=
    fun i hi => by
      obtain ⟨h1, h2, h3, h4⟩ := hcellPorts₁_spec i hi
      refine ⟨h1, h2, h3, ?_⟩
      unfold NodeMap.AppearsAround
      rw [hMs_filt_lab]
      exact h4
  obtain ⟨Γ_work_sph', f_ext', hΓws'_cyc, hΓws'_lab_ex, hΩw'_eq_T, hf_sep', hcell_side_iff', hext_ord', hext_cell_of',
      ⟨hΓlen', hΓget'⟩, hfext_eq'⟩ :=
    prove_sphere_work_boundary hσ B hdisjZ hR_cyl hCyl T hCe_v hCe_c hCw_v hGe hAve hGw hAvw
      hlab_e hsep_w hlab_w hCw_in_e M_sph e₁ f_e' hMs_v hMs_χ hMs_lab hMs_t0 hMs_t2 hMs_sv hMs_se
      hMs_felen hMs_festep hMs_unt keptSphIdxs hmem_keptSph cellFace₁
      (fun i hi => by rw [hcellFace₁_eq i hi, e₁.symm_apply_apply])
      cellPorts₁ (Classical.decPred _) hcellPorts₁_spec_filt
      c_e (by change f_e.1 = f_e'.1; rw [hf_e_eq]) mkSphCell hmkSph_ports (fun _ => rfl)
  have hΓws_eq : Γ_work_sph' = Γ_work_sph := by
    apply List.ext_getElem
    · rw [hΓlen']; exact (List.length_map _).symm
    · intro i h1 h2
      have hi : i < Γ_w.length := hΓlen' ▸ h1
      have hmem : Γ_w[i]'hi ∈ kept₁ :=
        (keptFlagsBySide_spec Γ_e T.centerFlag side₁ hside₁).2 _ |>.mpr (Or.inl (hCw_in_e _ (List.getElem_mem hi)).symm)
      have hlt : kept₁.idxOf (Γ_w[i]'hi) < M_sph.F := List.idxOf_lt_length_of_mem hmem
      apply Fin.ext
      have hget_rhs : (Γ_work_sph[i]'h2).1 = kept₁.idxOf (Γ_w[i]'hi) := by
        have hmap : Γ_work_sph[i]'h2 =
            (let idx := kept₁.idxOf (Γ_w[i]'hi); if h : idx < M_sph.F then ⟨idx, h⟩ else f_e) :=
          List.getElem_map _
        rw [hmap]; simp only [hlt, ↓reduceDIte]
      have hkept_get : kept₁[(Γ_work_sph'[i]'h1).1]'(Γ_work_sph'[i]'h1).2 = Γ_w[i]'hi :=
        (he₁_symm (Γ_work_sph'[i]'h1)).symm.trans (hΓget' i hi)
      have hget_lhs : (Γ_work_sph'[i]'h1).1 = kept₁.idxOf (Γ_w[i]'hi) := by
        rw [← hkept_get]
        exact (List.Nodup.idxOf_getElem (keptFlagsBySide_spec Γ_e T.centerFlag side₁ hside₁).1 _ _).symm
      exact hget_lhs.trans hget_rhs.symm
  have hfext_eq : f_ext' = f_ext := by
    apply Fin.ext
    have hkept_get : kept₁[f_ext'.1]'f_ext'.2 = T.centerFlag :=
      (he₁_symm f_ext').symm.trans hfext_eq'
    change f_ext'.1 = kept₁.idxOf T.centerFlag
    rw [← hkept_get]
    exact (List.Nodup.idxOf_getElem (keptFlagsBySide_spec Γ_e T.centerFlag side₁ hside₁).1 _ _).symm
  have hΓws_cyc : M_sph.toMap.IsCycle Γ_work_sph := hΓws_eq ▸ hΓws'_cyc
  have hΓws_lab_ex : ∀ c ∈ Γ_work_sph, ∃ v, M_sph.lab c = some v := by
    intro c hc; rw [← hMs_filt_lab]; exact hΓws'_lab_ex c (hΓws_eq ▸ hc)
  have hΩw_T : Γ_work_sph.filterMap M_sph.lab = Γ_w.filterMap T.map.lab := by
    rw [← hMs_filt_lab, ← hΓws_eq]; exact hΩw'_eq_T
  have hf_sep : ¬ M_sph.toMap.SameFaceSide Γ_work_sph f_e f_ext := by
    rw [← hΓws_eq, hf_e_eq, ← hfext_eq]; exact hf_sep'
  have hcell_side_iff : ∀ i, T.onDiskSide Γ_e (T.shrunkFace arcChoice i) →
      (M_sph.toMap.SameFaceSide Γ_work_sph f_e (cellFace₁ i) ↔ T.onOuterSide Γ_w (T.shrunkFace arcChoice i)) ∧
      (M_sph.toMap.SameFaceSide Γ_work_sph f_ext (cellFace₁ i) ↔ T.onDiskSide Γ_w (T.shrunkFace arcChoice i)) :=
    fun i hi => by rw [← hΓws_eq, hf_e_eq, ← hfext_eq]; exact hcell_side_iff' i hi
  exact ⟨{
    edgeToG := edgeToG, hedgeToG_inj := hcompEdge_inj, hedgeToG_eq := hcompEdge_eq, hedgeToG_comp := hedgeToG_comp
    M_sph := M_sph, hMs_v := hMs_v, hMs_χ := hMs_χ, hMs_node_comp := hMs_node_comp, hMs_node_T := hMs_node_T
    f_e := f_e, f_ext := f_ext, Ω_e := Ω_e, hΩe_eq := rfl, hΩe_nd := hΩe_nd, hΩe_comp := hΩe_comp
    hΩe_app := hΩe_app, hΩe_node := hΩe_node
    keptSphIdxs := keptSphIdxs, hkeptSphIdxs_nd := hkeptSph_nd, hmem_keptSphIdxs := hmem_keptSph
    cellFace₁ := cellFace₁, cellPorts₁ := cellPorts₁, hcellPorts₁_spec := hcellPorts₁_spec
    hcellFace₁_ne_fe := hcellFace₁_ne_fe, hcellFace₁_disj := hcellFace₁_disj
    hkept_port_node := fun i hi v hvp hvc => let ⟨z, _, hzl⟩ := hkept_port_face₁ i hi v hvp hvc; ⟨z, hzl⟩
    c_e := c_e, mkSphCell := mkSphCell, hce_face := rfl, hce_ports := rfl
    hce_verts_iff := hce_verts_iff, hce_edges_iff := hce_edges_iff
    hmkSph_ports := hmkSph_ports, hmkSph_verts := fun i => (hR0_verts i).symm, hmkSph_edge_iff := hmkSph_edge_iff
    hmkSph_face := fun _ => rfl
    R_sph := R_sph, hR_sph_eq := hR_sph_eq, hR_sph := hR_sph_ok
    Γ_work_sph := Γ_work_sph, hΓws_cyc := hΓws_cyc, hΓws_lab_ex := hΓws_lab_ex
    Ω_work := Γ_work_sph.filterMap M_sph.lab, hΩw_eq := rfl, hΩw_T := hΩw_T, hf_sep := hf_sep
    hcell_side_iff := hcell_side_iff
    hext_ord := fun c hc hcf hsf =>
      hext_ord' c (by rw [← hR_sph_cells_eq]; exact hc) hcf (by rw [hΓws_eq, hfext_eq]; exact hsf)
    hext_cell_of := fun i hi => by
      obtain ⟨c, hc, hcf, hsf, hord, hports⟩ := hext_cell_of' i hi
      exact ⟨c, by rw [hR_sph_cells_eq]; exact hc, hcf,
        by rw [← hΓws_eq, ← hfext_eq]; exact hsf, hord, hports⟩
  }, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

end

end MinorDecomp
