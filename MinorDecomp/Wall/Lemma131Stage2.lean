module

public import MinorDecomp.Wall.Lemma131Concrete
import MinorDecomp.Wram.FastArithHook

/-!
# Concrete Stage-2 Assembly for Lemma 13.1

Given the Stage-1 concrete traced map (`Lemma131Concrete.lean`) and the two concrete `traceSideScan`
peels (`side₁`, `side₂`), proves:

1. `candSubwallInterior_rowVerts_subset_W`: every row `i` of the interior `(6σ + 21) × (6σ + 21)`
   subwall `B` inside `W₀ = W.properSubwallAt` is contained in row `rInt + i` of the input wall `W`.
2. `lemma131_concrete_stage2_forall`: establishes all flag-index bounds (`f_e`, `f_ext`, `f_work`,
   `f_e_work`), assembles `WallSphereData`, `T_work`, the working nest `C_work` (`layerLiftedCycle`),
   the `σ` trimmed orthogonal radial paths `P_work` (`radialTrimmedPath`), and the `3σ + 4` marked
   rows `rInt + (σ + 7) + m`, verifying every precondition of the Phase 4 ring/radial drivers and
   every conclusion of Lemma 13.1.
-/

namespace MinorDecomp.Wall

open GraphMinor MinorDecomp.Wram

/-! ## 1. Row Inclusion `B.rowVerts i ⊆ W.rowVerts (rInt + i)` -/

private lemma gv_div' {w i j : ℕ} (hj : j < w) : gridVertex w i j / w = i := by
  unfold gridVertex; rw [show i * w + j = j + w * i by ring, Nat.add_mul_div_left _ _ (by wr_omega), Nat.div_eq_of_lt hj, Nat.zero_add]

private lemma gv_mod' {w i j : ℕ} (hj : j < w) : gridVertex w i j % w = j := by
  unfold gridVertex; rw [show i * w + j = j + w * i by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

private lemma properSubwallAt_rowVerts_subset {G : Graph} {H Q : ℕ}
    (hQodd : Odd Q) (hQ3 : 3 ≤ Q) (hQH : Q ≤ H) (W : Wall G H H) :
    ∀ i < Q, (W.properSubwallAt hQodd hQ3 hQH).rowVerts i ⊆ W.rowVerts i := by
  intro i hi x hx
  have hnc_sh : ∀ r' c', r' < Q → c' < 2 * Q → isElemWallCorner Q Q r' c' = false →
      isElemWallCorner H H (0 + r') (0 + c') = false := by
    intro r' c' hr' hc' hnc'
    have hQmod : Q % 2 = 1 := by rcases hQodd with ⟨m, rfl⟩; wr_omega
    rw [isElemWallCorner_eq_false_iff] at hnc' ⊢
    refine ⟨fun ⟨h1, h2⟩ => hnc'.1 ⟨by wr_omega, by wr_omega⟩, fun ⟨h1, h2⟩ => ?_⟩
    split_ifs at h2 with hHe
    · wr_omega
    · have hEq : Q = H := by wr_omega
      subst hEq; exact hnc'.2 ⟨by wr_omega, by rw [ite_eq_right (by wr_omega)]; simpa using h2⟩
  rcases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, hadj, hm⟩
  · rcases mem_elemWallRow_iff.mp hu with ⟨c, rfl, hc, hnc⟩
    have hncH : isElemWallCorner H H i c = false := by simpa using hnc_sh i c hi hc hnc
    have hvm : (W.properSubwallAt hQodd hQ3 hQH).subdiv.vertMap (gridVertex (2 * Q) i c) =
        W.subdiv.vertMap (gridVertex (2 * H) i c) := by
      change W.subdiv.vertMap (gridVertex (2 * H) ((gridVertex (2 * Q) i c) / (2 * Q))
        ((gridVertex (2 * Q) i c) % (2 * Q))) = _
      rw [gv_div' hc, gv_mod' hc]
    exact Or.inl ⟨gridVertex (2 * H) i c, mem_elemWallRow_iff.mpr ⟨c, rfl, by wr_omega, hncH⟩, hvm⟩
  · rcases mem_elemWallRow_iff.mp hu with ⟨c₁, rfl, hc₁, hnc₁⟩
    rcases mem_elemWallRow_iff.mp hv with ⟨c₂, rfl, hc₂, hnc₂⟩
    obtain ⟨i₁, j₁, i₂, j₂, heq1, heq2, he⟩ := hadj
    obtain ⟨rfl, rfl⟩ := gridVertex_inj hc₁ he.2.1 heq1
    obtain ⟨rfl, rfl⟩ := gridVertex_inj hc₂ he.2.2.2.1 heq2
    have hnc₁H : isElemWallCorner H H i c₁ = false := by simpa using hnc_sh i c₁ hi hc₁ hnc₁
    have hnc₂H : isElemWallCorner H H i c₂ = false := by simpa using hnc_sh i c₂ hi hc₂ hnc₂
    have heH : isElemWallEdge H H i c₁ i c₂ := by
      refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, hnc₁H, hnc₂H, ?_⟩
      rcases he.2.2.2.2.2.2 with ⟨_, h⟩ | ⟨_, _⟩
      · exact Or.inl ⟨rfl, h⟩
      · wr_omega
    have hep : (W.properSubwallAt hQodd hQ3 hQH).subdiv.edgePath s(gridVertex (2 * Q) i c₁, gridVertex (2 * Q) i c₂) =
        W.subdiv.edgePath s(gridVertex (2 * H) i c₁, gridVertex (2 * H) i c₂) := by
      change W.subdiv.edgePath s(gridVertex (2 * H) ((gridVertex (2 * Q) i c₁) / (2 * Q))
        ((gridVertex (2 * Q) i c₁) % (2 * Q)),
        gridVertex (2 * H) ((gridVertex (2 * Q) i c₂) / (2 * Q))
        ((gridVertex (2 * Q) i c₂) % (2 * Q))) = _
      rw [gv_div' hc₁, gv_mod' hc₁, gv_div' hc₂, gv_mod' hc₂]
    exact Or.inr ⟨gridVertex (2 * H) i c₁, mem_elemWallRow_iff.mpr ⟨c₁, rfl, by wr_omega, hnc₁H⟩,
      gridVertex (2 * H) i c₂, mem_elemWallRow_iff.mpr ⟨c₂, rfl, by wr_omega, hnc₂H⟩,
      ⟨i, c₁, i, c₂, rfl, rfl, heH⟩, hep ▸ hm⟩

public lemma candSubwallInterior_rowVerts_subset_W {G : Graph} {p σ hW : ℕ}
    (hσ : 10 ≤ σ) (hhW : wallStateHeight p σ ≤ hW) (W : Wall G hW hW) (a : Fin (claim13AT p)) :
    let W₀ : Wall G (claim13AHeight p (6 * σ + 21)) (claim13AHeight p (6 * σ + 21)) :=
      W.properSubwallAt (wallStateHeight_odd p σ) (wallStateHeight_ge_three p σ) hhW
    let B := candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a
    let r₀ := claim13AR0 p (6 * σ + 21) a.1 + 2
    r₀ + (6 * σ + 21) ≤ hW ∧ ∀ i < 6 * σ + 21, B.rowVerts i ⊆ W.rowVerts (r₀ + i) := by
  intro W₀ B r₀
  let Q := claim13AHeight p (6 * σ + 21)
  have hQ_eq : wallStateHeight p σ = Q := rfl
  have hrb := claim13AR0_add_le p (6 * σ + 21) a.1 a.2
  have hQH : Q ≤ hW := hhW
  refine ⟨by wr_omega, fun i hi x hx => ?_⟩
  have hsubW0 : x ∈ W₀.rowVerts (r₀ + i) := by
    have hjb := claim13AJ0_add_le p (6 * σ + 21)
    have hQ3 := claim13AHeight_ge_three p (6 * σ + 21)
    have hpar := claim13AR0_j0_parity p (6 * σ + 21) a.1
    have hnc_sh := candSubwallInterior_nc (by wr_omega : 3 ≤ 6 * σ + 21) a.2
    rcases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, hadj, hm⟩
    · rcases mem_elemWallRow_iff.mp hu with ⟨c, rfl, hc, hnc⟩
      have hvm : B.subdiv.vertMap (gridVertex (2 * (6 * σ + 21)) i c) =
          W₀.subdiv.vertMap (gridVertex (2 * Q) (r₀ + i) (claim13AJ0 p (6 * σ + 21) + 2 + c)) :=
        W₀.properSubwall_vertMap (6 * σ + 21) (6 * σ + 21) r₀ (claim13AJ0 p (6 * σ + 21) + 2)
          (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) hnc_sh (i := i) hc
      exact Or.inl ⟨gridVertex (2 * Q) (r₀ + i) (claim13AJ0 p (6 * σ + 21) + 2 + c),
        mem_elemWallRow_iff.mpr ⟨_, rfl, by wr_omega, hnc_sh i c hi hc hnc⟩, hvm⟩
    · rcases mem_elemWallRow_iff.mp hu with ⟨c₁, rfl, hc₁, hnc₁⟩
      rcases mem_elemWallRow_iff.mp hv with ⟨c₂, rfl, hc₂, hnc₂⟩
      obtain ⟨i₁, j₁, i₂, j₂, heq1, heq2, he⟩ := hadj
      obtain ⟨rfl, rfl⟩ := gridVertex_inj hc₁ he.2.1 heq1
      obtain ⟨rfl, rfl⟩ := gridVertex_inj hc₂ he.2.2.2.1 heq2
      have hep : B.subdiv.edgePath s(gridVertex (2 * (6 * σ + 21)) i c₁, gridVertex (2 * (6 * σ + 21)) i c₂) =
          W₀.subdiv.edgePath s(gridVertex (2 * Q) (r₀ + i) (claim13AJ0 p (6 * σ + 21) + 2 + c₁),
            gridVertex (2 * Q) (r₀ + i) (claim13AJ0 p (6 * σ + 21) + 2 + c₂)) :=
        W₀.properSubwall_edgePath (6 * σ + 21) (6 * σ + 21) r₀ (claim13AJ0 p (6 * σ + 21) + 2)
          (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) hnc_sh
          (i₁ := i) (j₁ := c₁) (i₂ := i) (j₂ := c₂) hc₁ hc₂
      have heQ : isElemWallEdge Q Q (r₀ + i) (claim13AJ0 p (6 * σ + 21) + 2 + c₁)
          (r₀ + i) (claim13AJ0 p (6 * σ + 21) + 2 + c₂) := by
        refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, hnc_sh i c₁ hi hc₁ hnc₁, hnc_sh i c₂ hi hc₂ hnc₂, ?_⟩
        rcases he.2.2.2.2.2.2 with ⟨_, h⟩ | ⟨_, _⟩
        · exact Or.inl ⟨rfl, by wr_omega⟩
        · wr_omega
      exact Or.inr ⟨_, mem_elemWallRow_iff.mpr ⟨_, rfl, by wr_omega, hnc_sh i c₁ hi hc₁ hnc₁⟩,
        _, mem_elemWallRow_iff.mpr ⟨_, rfl, by wr_omega, hnc_sh i c₂ hi hc₂ hnc₂⟩,
        ⟨_, _, _, _, rfl, rfl, heQ⟩, hep ▸ hm⟩
  exact properSubwallAt_rowVerts_subset (wallStateHeight_odd p σ) (wallStateHeight_ge_three p σ) hhW W
    (r₀ + i) (by wr_omega) hsubW0

/-! ## 2. Helper Linking `relabelRendToCompassGhost` to `R0` Cell Fields -/

public lemma relabelGhost_cell_correspondence {G : Graph} (hG : G.IsValid) {σ : ℕ} (hσ : 10 ≤ σ)
    {Z : Finset ℕ} (B : Wall G (6 * σ + 21) (6 * σ + 21)) (hdisjZ : Disjoint B.verts (Z : Set ℕ))
    {M_comp : List ℕ} {B_bag : Finset ℕ} {R_ind : Rendition}
    (hFT : FlatTestResult (B.toDeleteVerts hdisjZ) M_comp B_bag (some R_ind))
    (i_core : ℕ) :
    let B_Z := B.toDeleteVerts hdisjZ
    let origV := inducedOrigV (deleteVertsGraph G Z) M_comp
    let R0 := relabelRendToCompass origV R_ind
    let R_cyl : Rendition := { relabelRendToCompassGhost B_Z origV R_ind with center := i_core }
    ∃ (hR0_len : R_cyl.cells.length = R0.cells.length),
      (∀ i : Fin R_cyl.cells.length, R_cyl.cells[i].ports = (R0.cells[i.1]'(hR0_len ▸ i.2)).ports) ∧
      (∀ i : Fin R_cyl.cells.length,
        R_cyl.cells[i].verts.filter (fun v => @decide (v ∈ B_Z.compassVerts) (Classical.propDecidable _)) =
          (R0.cells[i.1]'(hR0_len ▸ i.2)).verts) ∧
      (∀ i : Fin R_cyl.cells.length, R_cyl.cells[i].edges = (R0.cells[i.1]'(hR0_len ▸ i.2)).edges) ∧
      (∀ i : Fin R0.cells.length, ∀ v ∈ R0.cells[i].ports, v ∈ B_Z.compassVerts) := by
  intro B_Z origV R0 R_cyl
  have hGdel : (deleteVertsGraph G Z).IsValid := fun e he => hG e (List.mem_filter.mp he).1
  obtain ⟨hR, _, _, _, _, ⟨hR_len, hR_cells⟩, hR_lab, _⟩ :=
    relabelRendToCompassGhost_spec hGdel (by wr_omega : 2 ≤ 6 * σ + 21) B_Z hFT
  refine ⟨hR_len, fun i => (hR_cells i.1 i.2).1, fun i => by convert (hR_cells i.1 i.2).2.2.2.1,
    fun i => (hR_cells i.1 i.2).2.1, fun i v hv => ?_⟩
  have hiR : i.1 < (relabelRendToCompassGhost B_Z origV R_ind).cells.length := hR_len.symm ▸ i.2
  have hv_p : v ∈ ((relabelRendToCompassGhost B_Z origV R_ind).cells[i.1]'hiR).ports := (hR_cells i.1 hiR).1.symm ▸ hv
  obtain ⟨f0, _, idx, _, _, hstep⟩ := (hR.cell_props (List.getElem_mem hiR)).2.2.2.2
  rcases List.mem_iff_getElem.mp hv_p with ⟨m, hm, rfl⟩
  obtain ⟨w, hw, hzw⟩ := hR_lab _
  exact Option.some.inj (hzw.symm.trans (hstep ⟨m, hm⟩)) ▸ hw

/-! ## 3. Standalone Helpers for Cycle Lifting and Stage-2 Assembly -/

private lemma concrete_ring_eq_liftCycleWork {G : Graph} (hG : G.IsValid) {p σ : ℕ} (hσ : 10 ≤ σ)
    {Z : Finset ℕ} (W₀ : Wall G (claim13AHeight p (6 * σ + 21)) (claim13AHeight p (6 * σ + 21)))
    (a_cand : Fin (claim13AT p))
    (hdisjZ : Disjoint (candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand).verts (Z : Set ℕ))
    {M_comp : List ℕ} (hMlen : M_comp.length = G.n)
    (hM : markSet M_comp =
      ((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand).toDeleteVerts hdisjZ).compassVerts)
    {R_cyl : Rendition}
    (T : TracedMap ((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand).toDeleteVerts hdisjZ).compassSociety R_cyl)
    {Γ_e Γ_w : List (Fin T.map.F)}
    (D : WallSphereData Z (candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand) hdisjZ T Γ_e Γ_w)
    (hDam : ∀ j : Fin ((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand).toDeleteVerts hdisjZ).compassGraph.m,
      D.annEdgeMap j = (D.edges_work.map Fin.val).idxOf ((compEdgeToG G Z M_comp).getD j.1 0))
    (T_work : TracedMap D.S_work D.R_work)
    (d : WallDesc)
    (hdQ : d.Q = claim13AHeight p (6 * σ + 21))
    (hdr : d.rInt = claim13AR0 p (6 * σ + 21) a_cand.1 + 2)
    (hdj : d.jInt = claim13AJ0 p (6 * σ + 21) + 2)
    (hdh : d.h = 6 * σ + 21)
    (hdHV : d.gHV = wallHorizVerts W₀) (hdHE : d.gHE = wallHorizEdges W₀)
    (hdVV : d.gVV = wallVertVerts W₀) (hdVE : d.gVE = wallVertEdges W₀)
    (hdbt : d.bt = wallBranchTable W₀)
    (C_comp : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ σ + 7 → Cycle)
    (hC_def : ∀ ℓ (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ σ + 7),
      C_comp ℓ h1 h2 = ⟨layerRawVs d ℓ, layerRawEs d (invEdgeTable G.m (inducedOrigE (deleteVertsGraph G Z) M_comp)
        (delEdgeToG G Z) (inducedOrigE (deleteVertsGraph G Z) M_comp).length) ℓ⟩)
    (hNest : T_work.IsNest D.hR_work (fun i : Fin σ => liftCycleWork D (C_comp (4 + i.1) (by wr_omega) (by wr_omega))))
    (vToWork eToWork : List ℕ)
    (hvTW : ∀ v ∈ D.vs_work, vToWork.getD v 0 = D.vs_work.idxOf v)
    (heTW_len : G.m ≤ eToWork.length)
    (heTW : ∀ e ∈ D.edges_work, eToWork.getD e.1 0 = (D.edges_work.map Fin.val).idxOf e.1)
    (i : Fin σ) :
    layerLiftedCycle d vToWork eToWork (4 + i.1) =
      liftCycleWork D (C_comp (4 + i.1) (by wr_omega) (by wr_omega)) := by
  let B := candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand
  let B_Z := B.toDeleteVerts hdisjZ
  let origE := inducedOrigE (deleteVertsGraph G Z) M_comp
  let gToComp := invEdgeTable G.m origE (delEdgeToG G Z) origE.length
  obtain ⟨_, hgLen, _, hctg_eq, _, _, hctg_surj, hinv_ok⟩ :=
    invEdgeTable_compEdgeToG_inv hG (by wr_omega : 2 ≤ 6 * σ + 21) B hdisjZ hMlen hM
  have hCi_def := hC_def (4 + i.1) (by wr_omega) (by wr_omega)
  have hCi_vs : ∀ v ∈ layerRawVs d (4 + i.1), v ∈ D.vs_work := fun v hv => by
    have hv' : v ∈ (C_comp (4 + i.1) (by wr_omega) (by wr_omega)).verts := by rw [hCi_def]; exact hv
    have hlt := (hNest.grounded i).1.2.2.2.2.1 _ (List.mem_map.mpr ⟨v, hv', rfl⟩)
    rw [D.hS_work_n] at hlt; exact List.idxOf_lt_length_iff.mp hlt
  have hCi_es : ∀ e ∈ (B.layerCycle (4 + i.1)).edges, ∃ e' ∈ D.edges_work, e'.1 = e := by
    intro e he
    have hodd : Odd (6 * σ + 21) := ⟨3 * σ + 10, by wr_omega⟩
    have hC0 := (B.layerCycle_spec hodd (by wr_omega : 2 * (4 + i.1) + 2 < 6 * σ + 21)).1
    rcases List.mem_iff_getElem.mp he with ⟨t, ht, rfl⟩
    obtain ⟨he_lt, hjoins⟩ := hC0.2.2.2.2.2 ⟨t, ht⟩; simp only [Fin.getElem_fin] at hjoins
    have ht1 : t < (B.layerCycle (4 + i.1)).verts.length := hC0.2.1 ▸ ht
    have ht2 : (t + 1) % (B.layerCycle (4 + i.1)).verts.length < (B.layerCycle (4 + i.1)).verts.length :=
      Nat.mod_lt _ hC0.1
    rw [List.getD_eq_getElem _ _ ht1, List.getD_eq_getElem _ _ ht2] at hjoins
    have hsub_v : ∀ v ∈ (B.layerCycle (4 + i.1)).verts, v ∈ B_Z.compassVerts := fun v hv =>
      B_Z.verts_subset_compassVerts (by rw [Wall.toDeleteVerts_verts]; exact B.layerCycle_verts_subset hodd (by wr_omega) hv)
    have hv1 := hsub_v _ (List.getElem_mem ht1); have hv2 := hsub_v _ (List.getElem_mem ht2)
    have hce1 : (G.edge ⟨(B.layerCycle (4 + i.1)).edges[t]'ht, he_lt⟩).1 ∈ B_Z.compassVerts := by
      rcases hjoins with ⟨a1, _⟩ | ⟨a1, _⟩ <;> rw [a1] <;> assumption
    have hce2 : (G.edge ⟨(B.layerCycle (4 + i.1)).edges[t]'ht, he_lt⟩).2 ∈ B_Z.compassVerts := by
      rcases hjoins with ⟨_, a2⟩ | ⟨_, a2⟩ <;> rw [a2] <;> assumption
    obtain ⟨j, hj⟩ := hctg_surj ⟨(B.layerCycle (4 + i.1)).edges[t]'ht, he_lt⟩ hce1 hce2
    obtain ⟨_, _, hEs_g⟩ := layerRaw_eq_layerCycle hσ W₀ a_cand d hdQ hdr hdj hdh hdHV hdHE hdVV hdVE hdbt
      gToComp (le_of_eq hgLen.symm) (by wr_omega : 2 * (4 + i.1) + 2 < 6 * σ + 21)
    have hj_mem : j.1 ∈ (C_comp (4 + i.1) (by wr_omega) (by wr_omega)).edges := by
      rw [hCi_def]; change j.1 ∈ layerRawEs d gToComp (4 + i.1)
      rw [hEs_g]; refine List.mem_map.mpr ⟨(B.layerCycle (4 + i.1)).edges[t]'ht, List.getElem_mem ht, ?_⟩
      have := hinv_ok j; rwa [hj] at this
    rcases List.mem_iff_getElem.mp hj_mem with ⟨m, hm, hm_eq⟩
    have hmL : m < (liftCycleWork D (C_comp (4 + i.1) (by wr_omega) (by wr_omega))).edges.length := by
      simp [liftCycleWork]; exact hm
    have hlt_m : (liftCycleWork D (C_comp (4 + i.1) (by wr_omega) (by wr_omega))).edges[m]'hmL < D.S_work.graph.m :=
      ((hNest.grounded i).1.2.2.2.2.2 ⟨m, hmL⟩).1
    have hget_L : (liftCycleWork D (C_comp (4 + i.1) (by wr_omega) (by wr_omega))).edges[m]'hmL =
        (D.edges_work.map Fin.val).idxOf ((B.layerCycle (4 + i.1)).edges[t]'ht) := by
      simp only [liftCycleWork, List.getElem_map]
      have hlt_j : (C_comp (4 + i.1) (by wr_omega) (by wr_omega)).edges[m]'hm < B_Z.compassGraph.m := hm_eq ▸ j.2
      have hfin : (⟨(C_comp (4 + i.1) (by wr_omega) (by wr_omega)).edges[m]'hm, hlt_j⟩ : Fin B_Z.compassGraph.m) = j := Fin.ext hm_eq
      rw [dite_eq_left hlt_j, hfin, hDam j, ← hctg_eq j, hj]
    have hm_eq : D.S_work.graph.m = D.edges_work.length := by
      change D.S_work.graph.edges.length = _; rw [D.hS_work_edges, List.length_map]
    rw [hget_L, hm_eq] at hlt_m
    rcases List.mem_map.mp (List.idxOf_lt_length_iff.mp (by simpa using hlt_m)) with ⟨e', he', heq⟩
    exact ⟨e', he', heq⟩
  rw [hCi_def]
  exact layerLiftedCycle_eq_liftCycleWork hG hσ W₀ a_cand hdisjZ hMlen hM T D hDam d
    hdQ hdr hdj hdh hdHV hdHE hdVV hdVE hdbt vToWork eToWork hvTW heTW_len heTW i hCi_vs hCi_es

private def castTracedMap {S0 S1 : Society} {R0 R1 : Rendition}
    (hS : S0 = S1) (hR : R0 = R1) (T : TracedMap S1 R1) : TracedMap S0 R0 := by
  subst hS; subst hR; exact T

private lemma transport_work_results_for {G : Graph} {σ : ℕ} (hσ : 10 ≤ σ) {Z : Finset ℕ}
    {S0 S1 : Society} {R0 R1 : Rendition} {vs0 vs1 : List ℕ} {ew0 ew1 : List (Fin G.m)}
    {om0 om1 : List ℕ}
    (hS : S0 = S1) (hR : R0 = R1) (hvs : vs0 = vs1) (hew : ew0 = ew1) (hom : om0 = om1)
    (hRw0 : R0.IsRendition S0) (hCw0 : R0.IsCylindrical) (hcen0 : R0.center = 0)
    (hRw1 : R1.IsRendition S1) (hCw1 : R1.IsCylindrical)
    (hvs_nd : vs0.Nodup) (hvs_mem : ∀ v ∈ vs0, v ∈ Finset.range G.n \ Z)
    (hSn : S0.graph.n = vs0.length) (hew_nd : ew0.Nodup)
    (hSe : S0.graph.edges = ew0.map (fun e => (vs0.idxOf (G.edge e).1, vs0.idxOf (G.edge e).2)))
    (hSs : S0.sites = om0.map vs0.idxOf)
    (Tw1 : TracedMap S1 R1) {C0 C1 : Fin σ → Cycle} (hC : C1 = C0)
    (hN0 : (castTracedMap hS hR Tw1).IsNest hRw0 C0) (P : Fin σ → Path)
    (hPd : ∀ a b : Fin σ, a ≠ b → Disjoint {v | v ∈ (P a).verts} {v | v ∈ (P b).verts})
    (hPo : ∀ (arcChoice : Fin R0.cells.length → Bool) (k : Fin σ),
      (castTracedMap hS hR Tw1).IsOrthogonal arcChoice (by wr_omega : 0 < σ)
        (fun i => (castTracedMap hS hR Tw1).fullTrace hRw0 (hN0.grounded i) (hN0.avoids_center i)) C0 (P k))
    (hPp : ∀ k : Fin σ, (P k).last ∈ (R0.cells[0]'(by rw [← hcen0]; exact hCw0.1)).ports)
    (hPi : ∀ k : Fin σ, ∃ (a₀ a₁ : Fin σ → ℕ),
      (∀ i : Fin σ, a₀ i ≤ a₁ i ∧ a₁ i < (P k).verts.length ∧
        (∀ t : Fin (P k).verts.length, (P k).verts[t] ∈ (C0 i).verts ↔ a₀ i ≤ t.1 ∧ t.1 ≤ a₁ i) ∧
        (∀ t : Fin (P k).edges.length, (P k).edges[t] ∈ (C0 i).edges ↔ a₀ i ≤ t.1 ∧ t.1 < a₁ i)) ∧
      (∀ i j : Fin σ, i < j → a₁ j < a₀ i))
    (hPord : ∀ a b : Fin σ, a < b → S0.sites.idxOf (P a).first < S0.sites.idxOf (P b).first) :
    ∃ (hN : Tw1.IsNest hRw1 C1),
      let Γ_w' : Fin σ → List (Fin Tw1.map.F) := fun i => Tw1.fullTrace hRw1 (hN.grounded i) (hN.avoids_center i)
      R1.center = 0 ∧
      vs1.Nodup ∧ (∀ v ∈ vs1, v ∈ Finset.range G.n \ Z) ∧
      S1.graph.n = vs1.length ∧ ew1.Nodup ∧
      S1.graph.edges = ew1.map (fun e => (vs1.idxOf (G.edge e).1, vs1.idxOf (G.edge e).2)) ∧
      S1.sites = om1.map vs1.idxOf ∧
      (∀ a b : Fin σ, a ≠ b → Disjoint {v | v ∈ (P a).verts} {v | v ∈ (P b).verts}) ∧
      (∀ (arcChoice : Fin R1.cells.length → Bool) (k : Fin σ),
        Tw1.IsOrthogonal arcChoice (by wr_omega : 0 < σ) Γ_w' C1 (P k)) ∧
      (∀ k : Fin σ, (P k).last ∈ (R1.cells[R1.center]'hCw1.1).ports) ∧
      (∀ k : Fin σ, ∃ (a₀ a₁ : Fin σ → ℕ),
        (∀ i : Fin σ, a₀ i ≤ a₁ i ∧ a₁ i < (P k).verts.length ∧
          (∀ t : Fin (P k).verts.length, (P k).verts[t] ∈ (C1 i).verts ↔ a₀ i ≤ t.1 ∧ t.1 ≤ a₁ i) ∧
          (∀ t : Fin (P k).edges.length, (P k).edges[t] ∈ (C1 i).edges ↔ a₀ i ≤ t.1 ∧ t.1 < a₁ i)) ∧
        (∀ i j : Fin σ, i < j → a₁ j < a₀ i)) ∧
      (∀ a b : Fin σ, a < b → S1.sites.idxOf (P a).first < S1.sites.idxOf (P b).first) := by
  subst hS; subst hR; subst hvs; subst hew; subst hom; subst hC
  refine ⟨hN0, hcen0, hvs_nd, hvs_mem, hSn, hew_nd, hSe, hSs, hPd, hPo, fun k => ?_, hPi, hPord⟩
  simpa only [hcen0] using hPp k

private lemma transport_collapse_sides {G : Graph} {Z : Finset ℕ}
    {R0 R1 : SurfaceRendition} {G0 : List (Fin R0.map.F)} {G1 : List (Fin R1.map.F)}
    {fe0 : Fin R0.map.F} {fe1 : Fin R1.map.F}
    {vs0 vs1 : List ℕ} {ew0 ew1 : List (Fin G.m)}
    (hR : R0 = R1) (hG : G0.map Fin.val = G1.map Fin.val) (hfe : fe0.1 = fe1.1)
    (hvs : vs0 = vs1) (hew : ew0 = ew1)
    (hlab : ∀ c ∈ G0, ∃ v, R0.map.lab c = some v)
    (hvs_iff : ∀ v : ℕ, v ∈ vs0 ↔ v ∈ Finset.range G.n \ Z ∧
      ((∃ z : Fin R0.map.F, R0.map.lab z = some v ∧
        (R0.map.toMap.SameFaceSide G0 fe0 z ∨ R0.map.toMap.SameFaceSide G0 fe0 (R0.map.t2 z))) ∨
       ∃ c ∈ R0.cells, ∃ hc : c.face < R0.map.F,
         R0.map.toMap.SameFaceSide G0 fe0 ⟨c.face, hc⟩ ∧ v ∈ c.verts))
    (hew_iff : ∀ e : Fin G.m, e ∈ ew0 ↔
      ∃ c ∈ R0.cells, ∃ hc : c.face < R0.map.F,
        R0.map.toMap.SameFaceSide G0 fe0 ⟨c.face, hc⟩ ∧ e.1 ∈ c.edges) :
    (∀ c ∈ G1, ∃ v, R1.map.lab c = some v) ∧
    (∀ v : ℕ, v ∈ vs1 ↔ v ∈ Finset.range G.n \ Z ∧
      ((∃ z : Fin R1.map.F, R1.map.lab z = some v ∧
        (R1.map.toMap.SameFaceSide G1 fe1 z ∨ R1.map.toMap.SameFaceSide G1 fe1 (R1.map.t2 z))) ∨
       ∃ c ∈ R1.cells, ∃ hc : c.face < R1.map.F,
         R1.map.toMap.SameFaceSide G1 fe1 ⟨c.face, hc⟩ ∧ v ∈ c.verts)) ∧
    (∀ e : Fin G.m, e ∈ ew1 ↔
      ∃ c ∈ R1.cells, ∃ hc : c.face < R1.map.F,
        R1.map.toMap.SameFaceSide G1 fe1 ⟨c.face, hc⟩ ∧ e.1 ∈ c.edges) := by
  subst hR; subst hvs; subst hew
  have hGe : G0 = G1 := List.ext_getElem
    (by have := congrArg List.length hG; simpa using this)
    (fun i ha hb => Fin.ext (by have := congrArg (fun l => l[i]?) hG; simpa [ha, hb] using this))
  have hfe' : fe0 = fe1 := Fin.ext hfe
  subst hGe hfe'
  exact ⟨hlab, hvs_iff, hew_iff⟩

private lemma transport_sph_results {G : Graph} {σ hW : ℕ} {Z : Finset ℕ} {W : Wall G hW hW}
    {R0 R1 : SurfaceRendition} {G0 : List (Fin R0.map.F)} {G1 : List (Fin R1.map.F)}
    {fe0 fx0 : Fin R0.map.F} {fe1 fx1 : Fin R1.map.F} {r0 : ℕ}
    (hR : R0 = R1) (hG : G0.map Fin.val = G1.map Fin.val) (hfe : fe0.1 = fe1.1) (hfx : fx0.1 = fx1.1)
    (h1 : R0.IsRenditionOff G Z) (h2 : R0.map.eulerChar = 2) (h3 : R0.map.toMap.IsCycle G0)
    (h4 : ¬ R0.map.toMap.SameFaceSide G0 fe0 fx0)
    (h5 : ∀ c ∈ R0.cells, ∀ hc : c.face < R0.map.F, R0.map.toMap.SameFaceSide G0 fx0 ⟨c.face, hc⟩ → c.IsOrdinary)
    (h6 : ∀ m : Fin (3 * σ + 4),
      ∃ v ∈ G0.filterMap R0.map.lab, v ∈ W.rowVerts (r0 + (σ + 7) + m.1) ∧
        ∃ c ∈ R0.cells, ∃ hc : c.face < R0.map.F,
          R0.map.toMap.SameFaceSide G0 fx0 ⟨c.face, hc⟩ ∧ c.IsOrdinary ∧ v ∈ c.ports) :
    R1.IsRenditionOff G Z ∧ R1.map.eulerChar = 2 ∧ R1.map.toMap.IsCycle G1 ∧
    ¬ R1.map.toMap.SameFaceSide G1 fe1 fx1 ∧
    (∀ c ∈ R1.cells, ∀ hc : c.face < R1.map.F, R1.map.toMap.SameFaceSide G1 fx1 ⟨c.face, hc⟩ → c.IsOrdinary) ∧
    (∀ m : Fin (3 * σ + 4),
      ∃ v ∈ G1.filterMap R1.map.lab, v ∈ W.rowVerts (r0 + (σ + 7) + m.1) ∧
        ∃ c ∈ R1.cells, ∃ hc : c.face < R1.map.F,
          R1.map.toMap.SameFaceSide G1 fx1 ⟨c.face, hc⟩ ∧ c.IsOrdinary ∧ v ∈ c.ports) ∧
    G0.filterMap R0.map.lab = G1.filterMap R1.map.lab := by
  subst hR
  have hGe : G0 = G1 := List.ext_getElem
    (by have := congrArg List.length hG; simpa using this)
    (fun i ha hb => Fin.ext (by have := congrArg (fun l => l[i]?) hG; simpa [ha, hb] using this))
  have hfe' : fe0 = fe1 := Fin.ext hfe
  have hfx' : fx0 = fx1 := Fin.ext hfx
  subst hGe hfe' hfx'
  exact ⟨h1, h2, h3, h4, h5, h6, rfl⟩

/-- Peel-1 bounds for Lemma 13.1: given `side₁` from `peelFromDesc` on `(T.map, Γ_e, T.centerFlag)`,
verifies `f_e_val < M_sph.F`, `f_ext_val < M_sph.F`, `M_sph.IsValid`, `M_sph.eulerChar = 2`, and
`M_sph.toMap.IsCycle Γ_work_sph` (the exact preconditions for Peel 2). -/
public theorem lemma131_peel1_bounds {G : Graph} (hG : G.IsValid) {p σ : ℕ} (hσ : 10 ≤ σ)
    (W₀ : Wall G (claim13AHeight p (6 * σ + 21)) (claim13AHeight p (6 * σ + 21)))
    {Z : Finset ℕ} [DecidablePred (· ∈ Z)]
    (a_cand : Fin (claim13AT p))
    (hdisjZ : Disjoint (candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand).verts (Z : Set ℕ))
    {M_comp : List ℕ} (hMlen : M_comp.length = G.n)
    (hM : markSet M_comp =
      ((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand).toDeleteVerts hdisjZ).compassVerts)
    {R0 R_cyl : Rendition}
    (hR0_len : R_cyl.cells.length = R0.cells.length)
    (hR0_ports : ∀ i : Fin R_cyl.cells.length, R_cyl.cells[i].ports = (R0.cells[i.1]'(hR0_len ▸ i.2)).ports)
    (hR0_verts : ∀ i : Fin R_cyl.cells.length,
      R_cyl.cells[i].verts.filter
        (fun v => @decide (v ∈ ((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand).toDeleteVerts hdisjZ).compassVerts)
          (Classical.propDecidable _)) =
        (R0.cells[i.1]'(hR0_len ▸ i.2)).verts)
    (hR0_edges : ∀ i : Fin R_cyl.cells.length, R_cyl.cells[i].edges = (R0.cells[i.1]'(hR0_len ▸ i.2)).edges)
    (hR0_pcomp : ∀ i : Fin R0.cells.length, ∀ v ∈ R0.cells[i].ports,
      v ∈ ((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand).toDeleteVerts hdisjZ).compassVerts)
    (hR_cyl : R_cyl.IsRendition ((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand).toDeleteVerts hdisjZ).compassSociety)
    (hOrd : R_cyl.IsOrdinary) (hCyl : R_cyl.IsCylindrical)
    (T : TracedMap ((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand).toDeleteVerts hdisjZ).compassSociety R_cyl)
    (hT_lab_comp : ∀ z : Fin T.map.F, ∃ v ∈
      ((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand).toDeleteVerts hdisjZ).compassVerts,
      T.map.lab z = some v)
    {C_e C_w : Cycle}
    (hCe_v : C_e.verts = (((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand).toDeleteVerts hdisjZ).layerCycle 2).verts)
    (hCe_c : C_e.IsCycleIn ((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand).toDeleteVerts hdisjZ).compassGraph)
    (hCw_v : C_w.verts = (((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand).toDeleteVerts hdisjZ).layerCycle (σ + 5)).verts)
    {hGe : Rendition.IsGrounded _ R_cyl C_e} {hAve : Rendition.AvoidsCenter R_cyl C_e}
    {hGw : Rendition.IsGrounded _ R_cyl C_w} {hAvw : Rendition.AvoidsCenter R_cyl C_w}
    (hsep_e : T.SeparatesCenter (T.fullTrace hR_cyl hGe hAve))
    (hper_e : ∀ v ∈ ((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand).toDeleteVerts hdisjZ).perimeterVerts,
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
      dsimp only [Γ_e']; rw [alignCycleBySide_eq Γ_e T.centerFlag side₁ hside₁, Map.alignCycleToSide_length]
      exact (T.fullTrace_isCycle hR_cyl hGe hAve).1)))
    ∃ (hf_e_lt : f_e_val < M_sph.F),
    let f_e : Fin M_sph.F := ⟨f_e_val, hf_e_lt⟩
    let Γ_work_sph : List (Fin M_sph.F) := Γ_w.map fun c =>
      let idx := kept₁.idxOf c
      if h : idx < M_sph.F then ⟨idx, h⟩ else f_e
    kept₁.idxOf T.centerFlag < M_sph.F ∧
    M_sph.IsValid ∧ M_sph.eulerChar = 2 ∧ M_sph.toMap.IsCycle Γ_work_sph := by
  intro Γ_e Γ_w Γ_e' kept₁ M_sph f_e_val
  let B := candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand
  let B_Z := B.toDeleteVerts hdisjZ
  obtain ⟨_, _, edgeToG, hctg_eq, hctg_inj, hctg_edge, hctg_surj, _⟩ :=
    invEdgeTable_compEdgeToG_inv hG (by wr_omega : 2 ≤ 6 * σ + 21) B hdisjZ hMlen hM
  have hΓe'_eq : Γ_e' = T.map.toMap.alignCycleToSide Γ_e T.centerFlag :=
    alignCycleBySide_eq Γ_e T.centerFlag side₁ hside₁
  have hΓe_cyc : T.map.toMap.IsCycle Γ_e := T.fullTrace_isCycle hR_cyl hGe hAve
  have hΓe'_pos : 0 < Γ_e'.length := by rw [hΓe'_eq, Map.alignCycleToSide_length]; exact hΓe_cyc.1
  obtain ⟨_, f_e', _, _, hf_e'_val, _, _, _, _, _, _, _, _, _, _⟩ :=
    concretePeelMap_spec T.valid T.sphere hΓe_cyc T.centerFlag side₁ hside₁
  have hf_e_lt : f_e_val < M_sph.F := by
    have h0 : Γ_e'[0]'hΓe'_pos = (T.map.toMap.alignCycleToSide Γ_e T.centerFlag)[0]'(by
        rw [Map.alignCycleToSide_length]; exact hΓe_cyc.1) := List.getElem_of_eq hΓe'_eq hΓe'_pos
    have h1 : f_e_val = f_e'.1 := by
      change kept₁.idxOf (T.map.t2 (Γ_e'[0]'hΓe'_pos)) = f_e'.1; rw [h0, hf_e'_val]
    have hF_eq : M_sph.F = (concretePeelMap T.map (T.map.toMap.alignCycleToSide Γ_e T.centerFlag) kept₁).F := by
      dsimp only [M_sph]; rw [hΓe'_eq]
    rw [h1, hF_eq]; exact f_e'.2
  have hf_ext_lt : kept₁.idxOf T.centerFlag < M_sph.F := by
    have hmem : T.centerFlag ∈ kept₁ := by
      simp only [kept₁, keptFlagsBySide, List.mem_filter, List.mem_finRange, true_and, Bool.or_eq_true, beq_iff_eq]
      exact Or.inl ((hside₁ T.centerFlag).mpr (Relation.EqvGen.refl _))
    exact List.idxOf_lt_length_iff.mpr hmem
  have hcompEdge_lt : ∀ j : Fin B_Z.compassGraph.m, (compEdgeToG G Z M_comp).getD j.1 0 < G.m :=
    fun j => by rw [← hctg_eq j]; exact (edgeToG j).2
  have hcompEdge_inj : Function.Injective fun j : Fin B_Z.compassGraph.m =>
      (⟨(compEdgeToG G Z M_comp).getD j.1 0, hcompEdge_lt j⟩ : Fin G.m) := by
    intro j₁ j₂ heq; apply hctg_inj; apply Fin.ext
    rw [hctg_eq j₁, hctg_eq j₂]; exact congrArg Fin.val heq
  have hcompEdge_eq : ∀ j : Fin B_Z.compassGraph.m,
      G.edge ⟨(compEdgeToG G Z M_comp).getD j.1 0, hcompEdge_lt j⟩ = B_Z.compassGraph.edge j := by
    intro j; have hf : (⟨(compEdgeToG G Z M_comp).getD j.1 0, hcompEdge_lt j⟩ : Fin G.m) = edgeToG j :=
      Fin.ext (hctg_eq j).symm
    rw [hf]; exact hctg_edge j
  have hcompEdge_surj : ∀ e : Fin G.m, (G.edge e).1 ∈ B_Z.compassVerts → (G.edge e).2 ∈ B_Z.compassVerts →
      ∃ j : Fin B_Z.compassGraph.m, (compEdgeToG G Z M_comp).getD j.1 0 = e.1 := by
    intro e h1 h2; obtain ⟨j, hj⟩ := hctg_surj e h1 h2; exact ⟨j, (hctg_eq j).symm.trans (congrArg Fin.val hj)⟩
  have hRcyl_pcomp : ∀ i : Fin R_cyl.cells.length, ∀ v ∈ R_cyl.cells[i].ports, v ∈ B_Z.compassVerts :=
    fun i v hv => hR0_pcomp ⟨i.1, hR0_len ▸ i.2⟩ v (hR0_ports i ▸ hv)
  obtain ⟨S_step, hS_Ms, _, _, _, hS_Gws, _, _, _, _, _, _⟩ :=
    buildSphereStepConcrete hσ B hdisjZ hR0_len hR0_ports hR0_verts hR0_edges hRcyl_pcomp
      hR_cyl hOrd hCyl T hT_lab_comp (compEdgeToG G Z M_comp) hcompEdge_lt hcompEdge_inj hcompEdge_eq hcompEdge_surj
      hCe_v hCe_c hCw_v hGe hAve hGw hAvw hsep_e hper_e hsep_w hCw_in_e
      side₁ hside₁ Γ_e' hΓe'_eq hΓe'_pos hf_e_lt hf_ext_lt
  have hMs_v : M_sph.IsValid := by change (concretePeelMap T.map Γ_e' kept₁).IsValid; rw [← hS_Ms]; exact S_step.hMs_v
  have hMs_χ : M_sph.eulerChar = 2 := by change (concretePeelMap T.map Γ_e' kept₁).eulerChar = 2; rw [← hS_Ms]; exact S_step.hMs_χ
  have hGws_cyc : M_sph.toMap.IsCycle (Γ_w.map fun c =>
      let idx := kept₁.idxOf c; if h : idx < M_sph.F then ⟨idx, h⟩ else ⟨f_e_val, hf_e_lt⟩) := by
    have htrans : ∀ (M1 M2 : NodeMap) (_ : M1 = M2) (G1 : List (Fin M1.F)) (G2 : List (Fin M2.F)),
        G1.map Fin.val = G2.map Fin.val → M1.toMap.IsCycle G1 → M2.toMap.IsCycle G2 := by
      rintro M1 _ rfl G1 G2 hmap hc
      have : G1 = G2 := List.ext_getElem (by have := congrArg List.length hmap; simpa using this)
        (fun i h1 h2 => Fin.ext (by have := congrArg (fun l => l[i]?) hmap; simpa [h1, h2] using this))
      exact this ▸ hc
    exact htrans S_step.M_sph M_sph hS_Ms S_step.Γ_work_sph _ hS_Gws S_step.hΓws_cyc
  exact ⟨hf_e_lt, hf_ext_lt, hMs_v, hMs_χ, hGws_cyc⟩

/-- Peel-2 bounds for Lemma 13.1: given `side₂` from `peelFromDesc` on `(M_sph, Γ_work_sph, f_e)`,
verifies `f_work_val < M_work0.F` and `f_e_work_val < M_work0.F`. -/
public theorem lemma131_peel2_bounds {M_sph : NodeMap} (hMs_v : M_sph.IsValid)
    (hMs_χ : M_sph.eulerChar = 2) {Γ_work_sph : List (Fin M_sph.F)}
    (hGws_cyc : M_sph.toMap.IsCycle Γ_work_sph) (f_e : Fin M_sph.F)
    (side₂ : List ℕ)
    (hside₂ : ∀ z : Fin M_sph.F, side₂.getD z.1 0 = 1 ↔ M_sph.toMap.SameFaceSide Γ_work_sph f_e z) :
    let Γ_ws' := alignCycleBySide M_sph.toMap Γ_work_sph side₂
    let kept₂ := keptFlagsBySide M_sph.toMap side₂
    let M_work0 := concretePeelMap M_sph Γ_ws' kept₂
    kept₂.idxOf (M_sph.t2 (Γ_ws'[0]'(by
      dsimp only [Γ_ws']; rw [alignCycleBySide_eq Γ_work_sph f_e side₂ hside₂, Map.alignCycleToSide_length]
      exact hGws_cyc.1))) < M_work0.F ∧
    kept₂.idxOf f_e < M_work0.F := by
  intro Γ_ws' kept₂ M_work0
  have hΓws'_eq : Γ_ws' = M_sph.toMap.alignCycleToSide Γ_work_sph f_e :=
    alignCycleBySide_eq Γ_work_sph f_e side₂ hside₂
  have hΓws'_pos : 0 < Γ_ws'.length := by rw [hΓws'_eq, Map.alignCycleToSide_length]; exact hGws_cyc.1
  obtain ⟨_, f_work', _, _, hf_w'_val, _, _, _, _, _, _, _, _, _, _⟩ :=
    concretePeelMap_spec hMs_v hMs_χ hGws_cyc f_e side₂ hside₂
  refine ⟨?_, ?_⟩
  · have h0 : Γ_ws'[0]'hΓws'_pos = (M_sph.toMap.alignCycleToSide Γ_work_sph f_e)[0]'(by
        rw [Map.alignCycleToSide_length]; exact hGws_cyc.1) := List.getElem_of_eq hΓws'_eq hΓws'_pos
    have h1 : kept₂.idxOf (M_sph.t2 (Γ_ws'[0]'hΓws'_pos)) = f_work'.1 := by rw [h0, hf_w'_val]
    have hF_eq : M_work0.F = (concretePeelMap M_sph (M_sph.toMap.alignCycleToSide Γ_work_sph f_e) kept₂).F := by
      dsimp only [M_work0]; rw [hΓws'_eq]
    rw [h1, hF_eq]; exact f_work'.2
  · have hmem : f_e ∈ kept₂ := by
      simp only [kept₂, keptFlagsBySide, List.mem_filter, List.mem_finRange, true_and, Bool.or_eq_true, beq_iff_eq]
      exact Or.inl ((hside₂ f_e).mpr (Relation.EqvGen.refl _))
    exact List.idxOf_lt_length_iff.mpr hmem

/-- Stage 2 pure bridge for Lemma 13.1 (for every traced map `T_work`): given the Stage-1 traced
map, the two concrete `traceSideScan` peels (`side₁`, `side₂`), and their flag-index bounds from
`lemma131_peel1_bounds` and `lemma131_peel2_bounds`, proves `R_work.IsRendition S_work` and
`R_work.IsCylindrical`, and for every `T_work : TracedMap S_work R_work` verifies that the working
nest `C_work` (`layerLiftedCycle`), the `σ` trimmed orthogonal radial paths `P_work`
(`radialTrimmedPath`), and the `3σ + 4` marked rows `rInt + (σ + 7) + m` satisfy every precondition
of the Phase 4 ring/radial drivers, every conclusion of Lemma 13.1, and the three working-disk side
facts of `L131CollapsePre`. -/
public theorem lemma131_concrete_stage2_forall {G : Graph} (hG : G.IsValid) {p σ hW : ℕ}
    (hσ : 10 ≤ σ) (W : Wall G hW hW)
    (W₀ : Wall G (claim13AHeight p (6 * σ + 21)) (claim13AHeight p (6 * σ + 21)))
    {Z : Finset ℕ} [DecidablePred (· ∈ Z)]
    (a_cand : Fin (claim13AT p))
    (hr0_le : claim13AR0 p (6 * σ + 21) a_cand.1 + 2 + (6 * σ + 21) ≤ hW)
    (hr0_sub : ∀ i < 6 * σ + 21,
      (candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand).rowVerts i ⊆
        W.rowVerts (claim13AR0 p (6 * σ + 21) a_cand.1 + 2 + i))
    (hdisjZ : Disjoint (candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand).verts (Z : Set ℕ))
    {M_comp : List ℕ} (hMlen : M_comp.length = G.n)
    (hM : markSet M_comp =
      ((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand).toDeleteVerts hdisjZ).compassVerts)
    {R0 R_cyl : Rendition}
    (hR0_len : R_cyl.cells.length = R0.cells.length)
    (hR0_ports : ∀ i : Fin R_cyl.cells.length, R_cyl.cells[i].ports = (R0.cells[i.1]'(hR0_len ▸ i.2)).ports)
    (hR0_verts : ∀ i : Fin R_cyl.cells.length,
      R_cyl.cells[i].verts.filter
        (fun v => @decide (v ∈ ((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand).toDeleteVerts hdisjZ).compassVerts)
          (Classical.propDecidable _)) =
        (R0.cells[i.1]'(hR0_len ▸ i.2)).verts)
    (hR0_edges : ∀ i : Fin R_cyl.cells.length, R_cyl.cells[i].edges = (R0.cells[i.1]'(hR0_len ▸ i.2)).edges)
    (hR0_pcomp : ∀ i : Fin R0.cells.length, ∀ v ∈ R0.cells[i].ports,
      v ∈ ((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand).toDeleteVerts hdisjZ).compassVerts)
    (hR_cyl : R_cyl.IsRendition ((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand).toDeleteVerts hdisjZ).compassSociety)
    (hOrd : R_cyl.IsOrdinary) (hCyl : R_cyl.IsCylindrical)
    (T : TracedMap ((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand).toDeleteVerts hdisjZ).compassSociety R_cyl)
    (hT_lab_comp : ∀ z : Fin T.map.F, ∃ v ∈
      ((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand).toDeleteVerts hdisjZ).compassVerts,
      T.map.lab z = some v)
    (d : WallDesc)
    (hdQ : d.Q = claim13AHeight p (6 * σ + 21))
    (hdr : d.rInt = claim13AR0 p (6 * σ + 21) a_cand.1 + 2)
    (hdj : d.jInt = claim13AJ0 p (6 * σ + 21) + 2)
    (hdh : d.h = 6 * σ + 21)
    (hdHV : d.gHV = wallHorizVerts W₀) (hdHE : d.gHE = wallHorizEdges W₀)
    (hdVV : d.gVV = wallVertVerts W₀) (hdVE : d.gVE = wallVertEdges W₀)
    (hdbt : d.bt = wallBranchTable W₀)
    (C_comp : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ σ + 7 → Cycle)
    (hC_def : ∀ ℓ (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ σ + 7),
      C_comp ℓ h1 h2 = ⟨layerRawVs d ℓ, layerRawEs d (invEdgeTable G.m (inducedOrigE (deleteVertsGraph G Z) M_comp)
        (delEdgeToG G Z) (inducedOrigE (deleteVertsGraph G Z) M_comp).length) ℓ⟩)
    (hC_spec : ∀ ℓ (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ σ + 7),
      (C_comp ℓ h1 h2).verts =
        (((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand).toDeleteVerts hdisjZ).layerCycle ℓ).verts ∧
      (C_comp ℓ h1 h2).IsCycleIn
        ((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand).toDeleteVerts hdisjZ).compassGraph ∧
      Rendition.IsGrounded
        ((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand).toDeleteVerts hdisjZ).compassSociety R_cyl
        (C_comp ℓ h1 h2))
    {hGe : Rendition.IsGrounded _ R_cyl (C_comp 2 (by wr_omega) (by wr_omega))}
    {hAve : Rendition.AvoidsCenter R_cyl (C_comp 2 (by wr_omega) (by wr_omega))}
    {hG3 : Rendition.IsGrounded _ R_cyl (C_comp 3 (by wr_omega) (by wr_omega))}
    {hAv3 : Rendition.AvoidsCenter R_cyl (C_comp 3 (by wr_omega) (by wr_omega))}
    {hGw : Rendition.IsGrounded _ R_cyl (C_comp (σ + 5) (by wr_omega) (by wr_omega))}
    {hAvw : Rendition.AvoidsCenter R_cyl (C_comp (σ + 5) (by wr_omega) (by wr_omega))}
    {hG6 : Rendition.IsGrounded _ R_cyl (C_comp (σ + 6) (by wr_omega) (by wr_omega))}
    {hAv6 : Rendition.AvoidsCenter R_cyl (C_comp (σ + 6) (by wr_omega) (by wr_omega))}
    (hsep_e : T.SeparatesCenter (T.fullTrace hR_cyl hGe hAve))
    (hper_e : ∀ v ∈ ((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand).toDeleteVerts hdisjZ).perimeterVerts,
      v ∉ T.trackNodes (T.fullTrace hR_cyl hGe hAve) ∧
      (∀ z : Fin T.map.F, T.map.lab z = some v → T.onOuterSide (T.fullTrace hR_cyl hGe hAve) z) ∧
      (∀ arcChoice (c : Fin R_cyl.cells.length), v ∈ R_cyl.cells[c].verts →
        T.onOuterSide (T.fullTrace hR_cyl hGe hAve) (T.shrunkFace arcChoice c)))
    (hsep_w : T.SeparatesCenter (T.fullTrace hR_cyl hGw hAvw))
    (hlab_3 : ∀ c ∈ T.fullTrace hR_cyl hG3 hAv3, ∃ v, T.map.lab c = some v)
    (hlab_6 : ∀ c ∈ T.fullTrace hR_cyl hG6 hAv6, ∃ v, T.map.lab c = some v)
    (hCw_in_e : ∀ z ∈ T.fullTrace hR_cyl hGw hAvw, T.onDiskSide (T.fullTrace hR_cyl hGe hAve) z)
    (h3_in_e : ∀ z ∈ T.fullTrace hR_cyl hG3 hAv3, T.onDiskSide (T.fullTrace hR_cyl hGe hAve) z)
    (h6_in_w : ∀ z ∈ T.fullTrace hR_cyl hG6 hAv6, T.onDiskSide (T.fullTrace hR_cyl hGw hAvw) z)
    (h6_in_e : ∀ z ∈ T.fullTrace hR_cyl hG6 hAv6, T.onDiskSide (T.fullTrace hR_cyl hGe hAve) z)
    (side₁ : List ℕ)
    (hside₁ : ∀ z : Fin T.map.F, side₁.getD z.1 0 = 1 ↔
      T.map.toMap.SameFaceSide (T.fullTrace hR_cyl hGe hAve) T.centerFlag z)
    (hf_e_lt : (keptFlagsBySide T.map.toMap side₁).idxOf
      (T.map.t2 ((alignCycleBySide T.map.toMap (T.fullTrace hR_cyl hGe hAve) side₁)[0]'(by
        rw [alignCycleBySide_eq _ T.centerFlag side₁ hside₁, Map.alignCycleToSide_length]
        exact (T.fullTrace_isCycle hR_cyl hGe hAve).1))) <
      (concretePeelMap T.map (alignCycleBySide T.map.toMap (T.fullTrace hR_cyl hGe hAve) side₁)
        (keptFlagsBySide T.map.toMap side₁)).F)
    (hf_ext_lt : (keptFlagsBySide T.map.toMap side₁).idxOf T.centerFlag <
      (concretePeelMap T.map (alignCycleBySide T.map.toMap (T.fullTrace hR_cyl hGe hAve) side₁)
        (keptFlagsBySide T.map.toMap side₁)).F)
    (side₂ : List ℕ)
    (hside₂ : ∀ z : Fin (concretePeelMap T.map (alignCycleBySide T.map.toMap (T.fullTrace hR_cyl hGe hAve) side₁)
        (keptFlagsBySide T.map.toMap side₁)).F,
      side₂.getD z.1 0 = 1 ↔
        (concretePeelMap T.map (alignCycleBySide T.map.toMap (T.fullTrace hR_cyl hGe hAve) side₁)
          (keptFlagsBySide T.map.toMap side₁)).toMap.SameFaceSide
          ((T.fullTrace hR_cyl hGw hAvw).map fun c =>
            let idx := (keptFlagsBySide T.map.toMap side₁).idxOf c
            if h : idx < (concretePeelMap T.map (alignCycleBySide T.map.toMap (T.fullTrace hR_cyl hGe hAve) side₁)
              (keptFlagsBySide T.map.toMap side₁)).F then ⟨idx, h⟩ else ⟨_, hf_e_lt⟩)
          ⟨_, hf_e_lt⟩ z)
    (hf_work_lt : (keptFlagsBySide _ side₂).idxOf
      ((concretePeelMap T.map (alignCycleBySide T.map.toMap (T.fullTrace hR_cyl hGe hAve) side₁)
        (keptFlagsBySide T.map.toMap side₁)).t2
        ((alignCycleBySide _ ((T.fullTrace hR_cyl hGw hAvw).map fun c =>
          let idx := (keptFlagsBySide T.map.toMap side₁).idxOf c
          if h : idx < _ then ⟨idx, h⟩ else ⟨_, hf_e_lt⟩) side₂)[0]'(by
            have : (alignCycleBySide _ ((T.fullTrace hR_cyl hGw hAvw).map fun c =>
              let idx := (keptFlagsBySide T.map.toMap side₁).idxOf c
              if h : idx < _ then ⟨idx, h⟩ else ⟨_, hf_e_lt⟩) side₂).length =
              (T.fullTrace hR_cyl hGw hAvw).length := by simp [alignCycleBySide]
            rw [this]; exact (T.fullTrace_isCycle hR_cyl hGw hAvw).1))) <
      (concretePeelMap _ (alignCycleBySide _ _ side₂) (keptFlagsBySide _ side₂)).F)
    (hf_e_work_lt : (keptFlagsBySide _ side₂).idxOf ⟨_, hf_e_lt⟩ <
      (concretePeelMap _ (alignCycleBySide _ _ side₂) (keptFlagsBySide _ side₂)).F) :
    let Γ_e := T.fullTrace hR_cyl hGe hAve
    let Γ_w := T.fullTrace hR_cyl hGw hAvw
    let Γ_e' := alignCycleBySide T.map.toMap Γ_e side₁
    let kept₁ := keptFlagsBySide T.map.toMap side₁
    let M_sph := concretePeelMap T.map Γ_e' kept₁
    let f_e : Fin M_sph.F := ⟨_, hf_e_lt⟩
    let Ω_e := Γ_e.filterMap T.map.lab
    let keptSphIdxs0 : List (Fin R0.cells.length) :=
      (List.finRange R0.cells.length).filter fun i =>
        side₁.getD (T.shrunkFace (fun _ => false) ⟨i.1, hR0_len.symm ▸ i.2⟩).1 0 == 1
    let cellFace₁0 : Fin R0.cells.length → Fin M_sph.F := fun i =>
      let idx := kept₁.idxOf (T.shrunkFace (fun _ => false) ⟨i.1, hR0_len.symm ▸ i.2⟩)
      if h : idx < M_sph.F then ⟨idx, h⟩ else f_e
    let R_sph := concreteSphereRend G Z M_sph f_e Ω_e R0 (compEdgeToG G Z M_comp) keptSphIdxs0 cellFace₁0
    let Γ_work_sph : List (Fin M_sph.F) := Γ_w.map fun c =>
      let idx := kept₁.idxOf c
      if h : idx < M_sph.F then ⟨idx, h⟩ else f_e
    let f_ext : Fin M_sph.F := ⟨_, hf_ext_lt⟩
    let Γ_ws' := alignCycleBySide M_sph.toMap Γ_work_sph side₂
    let kept₂ := keptFlagsBySide M_sph.toMap side₂
    let M_work0 := concretePeelMap M_sph Γ_ws' kept₂
    let f_work : Fin M_work0.F := ⟨_, hf_work_lt⟩
    let f_e_work : Fin M_work0.F := ⟨_, hf_e_work_lt⟩
    let annIdxs0 : List (Fin R0.cells.length) :=
      keptSphIdxs0.filter fun i => side₂.getD (cellFace₁0 i).1 0 == 1
    let cellFace₂0 : Fin R0.cells.length → Fin M_work0.F := fun i =>
      let idx := kept₂.idxOf (cellFace₁0 i)
      if h : idx < M_work0.F then ⟨idx, h⟩ else f_work
    let c_e := R_sph.cells[0]'(by simp [R_sph, concreteSphereRend])
    let vs_work := concreteVsWork G Z M_work0 c_e R0 annIdxs0
    let edges_work := concreteEdgesWork G c_e R0 (compEdgeToG G Z M_comp) annIdxs0
    let Ω_work := Γ_work_sph.filterMap M_sph.lab
    let S_work := concreteWorkSociety G vs_work edges_work Ω_work
    let R_work := concreteWorkRend M_work0 f_work f_e_work Ω_e c_e R0 (compEdgeToG G Z M_comp)
      annIdxs0 cellFace₂0 vs_work edges_work
    ∀ (onW onE vToWork eToWork : List ℕ),
      (∀ v < G.n, onW.getD v 0 ≠ 0 ↔ v ∈ T.trackNodes Γ_w) →
      (∀ v < G.n, onE.getD v 0 ≠ 0 ↔ v ∈ T.trackNodes Γ_e) →
      (∀ v ∈ vs_work, vToWork.getD v 0 = vs_work.idxOf v) →
      G.m ≤ eToWork.length →
      (∀ e ∈ edges_work, eToWork.getD e.1 0 = (edges_work.map Fin.val).idxOf e.1) →
      ∃ (hR_work : R_work.IsRendition S_work) (hCyl_work : R_work.IsCylindrical),
        ∀ (T_work : TracedMap S_work R_work),
          let C_work : Fin σ → Cycle := fun i => layerLiftedCycle d vToWork eToWork (4 + i.1)
          let P_work : Fin σ → Path := fun k =>
            radialTrimmedPath d (List.range G.m) onW onE vToWork eToWork ((2 * σ + 6) - k.1) σ
          ∃ (hrows_lt : d.rInt + (σ + 7) + (3 * σ + 4) ≤ hW),
          let rows : Fin (3 * σ + 4) → Fin hW := fun m => ⟨d.rInt + (σ + 7) + m.1, by wr_omega⟩
          ∃ (hNest : T_work.IsNest hR_work C_work),
            let Γ_work : Fin σ → List (Fin T_work.map.F) := fun i =>
              T_work.fullTrace hR_work (hNest.grounded i) (hNest.avoids_center i)
            (∀ i : Fin σ,
              WallCoordCycleValid d.gHV d.gHE d.gVV d.gVE eToWork d.Q d.rInt d.jInt
                ((layerCoords d.h (4 + i.1)).map Prod.fst) ((layerCoords d.h (4 + i.1)).map Prod.snd) ∧
              (layerRawEs d eToWork (4 + i.1)).length ≤ G.n ∧
              (∀ v ∈ layerRawVs d (4 + i.1), v < G.n)) ∧
            (∀ k : Fin σ,
              let r := (2 * σ + 6) - k.1
              let qV := radialRawVs d r (2 * σ + 13) 2
              let qE := radialRawEs d (List.range G.m) r (2 * σ + 13) 2
              (ReadRowDescInput.mk 0 d r (2 * σ + 13) 2 (List.range G.m) 0).RowValid ∧
              qV.length = qE.length + 1 ∧ qE.length < G.n ∧
              lastHitPrefix qV onW (qE.length + 1) ≤ (firstHitPrefix qV onE (qE.length + 1)).1 ∧
              (firstHitPrefix qV onE (qE.length + 1)).1 ≤ qE.length ∧
              (∀ t < qV.length, qV.getD t 0 < G.n) ∧ (∀ t < qE.length, qE.getD t 0 < G.m)) ∧
            R_sph.IsRenditionOff G Z ∧ R_sph.map.eulerChar = 2 ∧
            R_sph.map.toMap.IsCycle Γ_work_sph ∧
            ¬ R_sph.map.toMap.SameFaceSide Γ_work_sph f_e f_ext ∧
            (∀ c ∈ R_sph.cells, ∀ hc : c.face < R_sph.map.F,
              R_sph.map.toMap.SameFaceSide Γ_work_sph f_ext ⟨c.face, hc⟩ → c.IsOrdinary) ∧
            R_work.center = 0 ∧
            vs_work.Nodup ∧ (∀ v ∈ vs_work, v ∈ Finset.range G.n \ Z) ∧
            S_work.graph.n = vs_work.length ∧
            edges_work.Nodup ∧
            S_work.graph.edges = edges_work.map (fun e => (vs_work.idxOf (G.edge e).1, vs_work.idxOf (G.edge e).2)) ∧
            S_work.sites = Ω_work.map vs_work.idxOf ∧
            (∀ a b : Fin σ, a ≠ b → Disjoint {v | v ∈ (P_work a).verts} {v | v ∈ (P_work b).verts}) ∧
            (∀ (arcChoice : Fin R_work.cells.length → Bool) (k : Fin σ),
              T_work.IsOrthogonal arcChoice (by wr_omega : 0 < σ) Γ_work C_work (P_work k)) ∧
            (∀ k : Fin σ, (P_work k).last ∈ (R_work.cells[R_work.center]'hCyl_work.1).ports) ∧
            (∀ k : Fin σ, ∃ (a₀ a₁ : Fin σ → ℕ),
              (∀ i : Fin σ, a₀ i ≤ a₁ i ∧ a₁ i < (P_work k).verts.length ∧
                (∀ t : Fin (P_work k).verts.length, (P_work k).verts[t] ∈ (C_work i).verts ↔ a₀ i ≤ t.1 ∧ t.1 ≤ a₁ i) ∧
                (∀ t : Fin (P_work k).edges.length, (P_work k).edges[t] ∈ (C_work i).edges ↔ a₀ i ≤ t.1 ∧ t.1 < a₁ i)) ∧
              (∀ i j : Fin σ, i < j → a₁ j < a₀ i)) ∧
            (∀ a b : Fin σ, a < b → S_work.sites.idxOf (P_work a).first < S_work.sites.idxOf (P_work b).first) ∧
            Function.Injective rows ∧
            (∀ m : Fin (3 * σ + 4),
              ∃ v ∈ Ω_work, v ∈ W.rowVerts (rows m).1 ∧
                ∃ c ∈ R_sph.cells, ∃ hc : c.face < R_sph.map.F,
                  R_sph.map.toMap.SameFaceSide Γ_work_sph f_ext ⟨c.face, hc⟩ ∧
                  c.IsOrdinary ∧ v ∈ c.ports) ∧
            (∀ c ∈ Γ_work_sph, ∃ v, R_sph.map.lab c = some v) ∧
            (∀ v : ℕ, v ∈ vs_work ↔
              v ∈ Finset.range G.n \ Z ∧
                ((∃ z : Fin R_sph.map.F, R_sph.map.lab z = some v ∧
                    (R_sph.map.toMap.SameFaceSide Γ_work_sph f_e z ∨
                     R_sph.map.toMap.SameFaceSide Γ_work_sph f_e (R_sph.map.t2 z))) ∨
                 ∃ c ∈ R_sph.cells, ∃ hc : c.face < R_sph.map.F,
                   R_sph.map.toMap.SameFaceSide Γ_work_sph f_e ⟨c.face, hc⟩ ∧ v ∈ c.verts)) ∧
            (∀ e : Fin G.m, e ∈ edges_work ↔
              ∃ c ∈ R_sph.cells, ∃ hc : c.face < R_sph.map.F,
                R_sph.map.toMap.SameFaceSide Γ_work_sph f_e ⟨c.face, hc⟩ ∧ e.1 ∈ c.edges) := by
  intro Γ_e Γ_w Γ_e' kept₁ M_sph f_e Ω_e keptSphIdxs0 cellFace₁0 R_sph Γ_work_sph f_ext
    Γ_ws' kept₂ M_work0 f_work f_e_work annIdxs0 cellFace₂0 c_e vs_work edges_work Ω_work S_work R_work
    onW onE vToWork eToWork honW honE hvTW heTW_len heTW
  let B := candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand
  let B_Z := B.toDeleteVerts hdisjZ
  obtain ⟨_, _, edgeToG, hctg_eq, hctg_inj, hctg_edge, hctg_surj, _⟩ :=
    invEdgeTable_compEdgeToG_inv hG (by wr_omega : 2 ≤ 6 * σ + 21) B hdisjZ hMlen hM
  have hcompEdge_lt : ∀ j : Fin B_Z.compassGraph.m, (compEdgeToG G Z M_comp).getD j.1 0 < G.m :=
    fun j => by rw [← hctg_eq j]; exact (edgeToG j).2
  have hcompEdge_inj : Function.Injective fun j : Fin B_Z.compassGraph.m =>
      (⟨(compEdgeToG G Z M_comp).getD j.1 0, hcompEdge_lt j⟩ : Fin G.m) := by
    intro j₁ j₂ heq; apply hctg_inj; apply Fin.ext
    rw [hctg_eq j₁, hctg_eq j₂]; exact congrArg Fin.val heq
  have hcompEdge_eq : ∀ j : Fin B_Z.compassGraph.m,
      G.edge ⟨(compEdgeToG G Z M_comp).getD j.1 0, hcompEdge_lt j⟩ = B_Z.compassGraph.edge j := by
    intro j; have hf : (⟨(compEdgeToG G Z M_comp).getD j.1 0, hcompEdge_lt j⟩ : Fin G.m) = edgeToG j :=
      Fin.ext (hctg_eq j).symm
    rw [hf]; exact hctg_edge j
  have hcompEdge_surj : ∀ e : Fin G.m, (G.edge e).1 ∈ B_Z.compassVerts → (G.edge e).2 ∈ B_Z.compassVerts →
      ∃ j : Fin B_Z.compassGraph.m, (compEdgeToG G Z M_comp).getD j.1 0 = e.1 := by
    intro e h1 h2; obtain ⟨j, hj⟩ := hctg_surj e h1 h2; exact ⟨j, (hctg_eq j).symm.trans (congrArg Fin.val hj)⟩
  have hRcyl_pcomp : ∀ i : Fin R_cyl.cells.length, ∀ v ∈ R_cyl.cells[i].ports, v ∈ B_Z.compassVerts :=
    fun i v hv => hR0_pcomp ⟨i.1, hR0_len ▸ i.2⟩ v (hR0_ports i ▸ hv)
  obtain ⟨D, hDR, hDG, hDfe, hDfext, hDS, hDRw, hDvs, hDew, hDam, hD_lab, hD_vs_iff, hD_ew_iff⟩ :=
    buildWallSphereDataConcrete hσ B hdisjZ hR0_len hR0_ports hR0_verts hR0_edges hRcyl_pcomp
      hR_cyl hOrd hCyl T hT_lab_comp (compEdgeToG G Z M_comp) hcompEdge_lt hcompEdge_inj hcompEdge_eq hcompEdge_surj
      (hC_spec 2 (by wr_omega) (by wr_omega)).1 (hC_spec 2 (by wr_omega) (by wr_omega)).2.1
      (hC_spec (σ + 5) (by wr_omega) (by wr_omega)).1 hGe hAve hGw hAvw hsep_e hper_e hsep_w hCw_in_e
      side₁ hside₁ hf_e_lt hf_ext_lt side₂ hside₂ hf_work_lt hf_e_work_lt
  have hDam_D : ∀ j : Fin B_Z.compassGraph.m,
      D.annEdgeMap j = (D.edges_work.map Fin.val).idxOf ((compEdgeToG G Z M_comp).getD j.1 0) :=
    fun j => (hDam j).trans (by rw [hDew])
  have hDvs' : D.vs_work = vs_work := hDvs
  have hDew' : D.edges_work = edges_work := hDew
  have hvTW_D : ∀ v ∈ D.vs_work, vToWork.getD v 0 = D.vs_work.idxOf v :=
    fun v hv => (hvTW v (hDvs' ▸ hv)).trans (by rw [hDvs'])
  have heTW_D : ∀ e ∈ D.edges_work, eToWork.getD e.1 0 = (D.edges_work.map Fin.val).idxOf e.1 :=
    fun e he => (heTW e (hDew' ▸ he)).trans (by rw [hDew'])
  obtain ⟨_, hrows_spec⟩ := marked_rows_exterior_of_r0 hσ B (claim13AR0 p (6 * σ + 21) a_cand.1 + 2)
    hr0_le hr0_sub hdisjZ hR_cyl hCyl T C_comp hC_spec hsep_e hsep_w hlab_6 h6_in_w h6_in_e D
  have hrows_lt : d.rInt + (σ + 7) + (3 * σ + 4) ≤ hW := by rw [hdr]; wr_omega
  have hRing_pre : ∀ i : Fin σ,
      WallCoordCycleValid d.gHV d.gHE d.gVV d.gVE eToWork d.Q d.rInt d.jInt
        ((layerCoords d.h (4 + i.1)).map Prod.fst) ((layerCoords d.h (4 + i.1)).map Prod.snd) ∧
      (layerRawEs d eToWork (4 + i.1)).length ≤ G.n ∧
      (∀ v ∈ layerRawVs d (4 + i.1), v < G.n) := by
    intro i
    obtain ⟨hWCV, hVs, hEs⟩ := layerRaw_eq_layerCycle hσ W₀ a_cand d hdQ hdr hdj hdh hdHV hdHE hdVV hdVE hdbt
      eToWork heTW_len (by wr_omega : 2 * (4 + i.1) + 2 < 6 * σ + 21)
    have hodd : Odd (6 * σ + 21) := ⟨3 * σ + 10, by wr_omega⟩
    have hC0 := (B.layerCycle_spec hodd (by wr_omega : 2 * (4 + i.1) + 2 < 6 * σ + 21)).1
    have hsub : (B.layerCycle (4 + i.1)).verts.toFinset ⊆ Finset.range G.n := fun v hv =>
      Finset.mem_range.mpr (hC0.2.2.2.2.1 v (List.mem_toFinset.mp hv))
    have hcard : (B.layerCycle (4 + i.1)).verts.length ≤ G.n := by
      rw [← List.toFinset_card_of_nodup hC0.2.2.1]; exact le_trans (Finset.card_le_card hsub) (by simp)
    refine ⟨by simpa only [hdh] using hWCV, ?_, fun v hv => hC0.2.2.2.2.1 v (hVs ▸ hv)⟩
    rw [hEs, List.length_map, hC0.2.1]; exact hcard
  obtain ⟨hRs1, hRs2, hRs3, hRs4, hRs5, hRs6, hΩ_eq⟩ :=
    transport_sph_results (W := W) (r0 := d.rInt) hDR hDG hDfe hDfext
      D.hR_sph D.hR_sph_sphere D.hΓ_work_cyc D.hf_sep D.hext_ord
      (fun m => by
        have hm := hrows_spec m
        rw [D.hΩ_work_eq] at hm
        simpa only [hdr, Nat.add_assoc] using hm)
  obtain ⟨hC1_lab, hC1_vs_iff, hC1_ew_iff⟩ :=
    transport_collapse_sides hDR hDG hDfe hDvs hDew hD_lab hD_vs_iff hD_ew_iff
  have hD_Ω_eq : D.Ω_work = Γ_work_sph.filterMap M_sph.lab := D.hΩ_work_eq.trans hΩ_eq
  have hDS' : D.S_work = S_work := hDS
  have hDRw' : D.R_work = R_work := hDRw
  have hR_work : R_work.IsRendition S_work := by rw [← hDS', ← hDRw']; exact D.hR_work
  have hCyl_work : R_work.IsCylindrical := by rw [← hDRw']; exact D.hCyl_work
  refine ⟨hR_work, hCyl_work, fun T_work => ?_⟩
  let T_work_D : TracedMap D.S_work D.R_work := castTracedMap hDS' hDRw' T_work
  have hNest_D := build_working_nest hσ B hdisjZ hR_cyl hOrd hCyl T C_comp hC_spec hlab_3 h3_in_e D T_work_D
  have hC_lifted_eq : ∀ i : Fin σ,
      layerLiftedCycle d vToWork eToWork (4 + i.1) =
        liftCycleWork D (C_comp (4 + i.1) (by wr_omega) (by wr_omega)) := fun i =>
    concrete_ring_eq_liftCycleWork hG hσ W₀ a_cand hdisjZ hMlen hM T D hDam_D T_work_D d
      hdQ hdr hdj hdh hdHV hdHE hdVV hdVE hdbt C_comp hC_def hNest_D vToWork eToWork hvTW_D heTW_len heTW_D i
  obtain ⟨hRad_pre, hP_disj, hP_orth, hP_port, hP_int, hP_ord⟩ :=
    concrete_radials_satisfy_lemma131 hG hσ W₀ a_cand hdisjZ hMlen hM hR_cyl hCyl T d
      hdQ hdr hdj hdh hdHV hdHE hdVV hdVE hdbt C_comp hC_def hC_spec
      hsep_e hsep_w hlab_3 h3_in_e hlab_6 h6_in_w h6_in_e D hDam_D T_work_D hNest_D
      onW onE vToWork eToWork honW honE hvTW_D heTW_D
  have hC_fun : (fun i : Fin σ => layerLiftedCycle d vToWork eToWork (4 + i.1)) =
      (fun i : Fin σ => liftCycleWork D (C_comp (4 + i.1) (by wr_omega) (by wr_omega))) := funext hC_lifted_eq
  obtain ⟨hNest, hcen0, hvn, hvm, hsn, hen, hse, hss, hPd, hPo, hPp, hPi, hPord⟩ :=
    transport_work_results_for (G := G) (Z := Z) hσ hDS' hDRw' hDvs' hDew' hD_Ω_eq
      D.hR_work D.hCyl_work D.hcenter_zero hR_work hCyl_work D.hvs_work_nd D.hvs_work_mem D.hS_work_n
      D.hedges_work_nd D.hS_work_edges D.hS_work_sites T_work hC_fun hNest_D
      (fun k => radialTrimmedPath d (List.range G.m) onW onE vToWork eToWork ((2 * σ + 6) - k.1) σ)
      hP_disj hP_orth hP_port hP_int hP_ord
  exact ⟨hrows_lt, hNest, hRing_pre, hRad_pre,
    hRs1, hRs2, hRs3, hRs4, hRs5, hcen0, hvn, hvm, hsn, hen, hse, hss,
    hPd, hPo, hPp, hPi, hPord,
    fun a b hab => Fin.ext (by have := congrArg Fin.val hab; dsimp only at this; wr_omega),
    hRs6, hC1_lab, hC1_vs_iff, hC1_ew_iff⟩

end MinorDecomp.Wall
