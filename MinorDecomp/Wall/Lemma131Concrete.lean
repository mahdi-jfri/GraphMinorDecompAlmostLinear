module

public import MinorDecomp.Wall.Lemma131RadialBridge
public import MinorDecomp.Wall.Claim13AAlgo
import Mathlib.Computability.Primrec.List
import MinorDecomp.Wram.FastArithHook

/-!
# Concrete Stage-1 Assembly and Parameter-Linear Budget for Lemma 13.1

Provides the Stage-1 mathematical bridge and parameter-linear budget bounds for **Lemma 13.1**
(`lem:wall-state`, Section 13) of M. Hajiaghayi and M. JafariRaviz, *Graph
Minor Decomposition in Almost-Linear Time* (version of November 27, 2026):

1. `lemma131_concrete_stage1`: from Claim 13.A's slot `0` output, builds the concrete traced map `T`
   (`diskTracedMap`), verifies `readCoreCellVal`, all layer cycles `C_comp ℓ` (`1 ≤ ℓ ≤ σ + 7`),
   and proves `layerTrackFlags` reproduces `Γ_e` (`ℓ = 2`) and `Γ_w` (`ℓ = σ + 5`) verbatim.
2. `lemma131SpaceNM`, `lemma131TimeNM`, `lemma131BudgetNM`, `lemma131Budget`, `lemma131Const`,
   `lemma131Budget_le`, and `lemma131Const_computable`: explicit parameter-linear space+time budget
   with a computable constant in `(p, σ)`.
-/

namespace MinorDecomp.Wall

open GraphMinor MinorDecomp.Wram

/-! ## 1. Cell-Congruence of `diskRefineFold` and Concrete Stage 1 -/

private lemma diskRefineCell_congr (M : BaseMap) {c₁ c₂ : Cell}
    (hp : c₁.ports.length = c₂.ports.length) (hf : c₁.face = c₂.face) :
    diskRefineCell M c₁ = diskRefineCell M c₂ := by
  cases c₁; cases c₂; dsimp only at hp hf; subst hf
  unfold diskRefineCell; simp only [hp]

private lemma diskRefineFold_congr (M₀ : BaseMap) {cs₁ cs₂ : List Cell} (center : ℕ)
    (hlen : cs₁.length = cs₂.length)
    (hpf : ∀ i (hi : i < cs₁.length),
      (cs₁[i]'hi).ports.length = (cs₂[i]'(hlen ▸ hi)).ports.length ∧
      (cs₁[i]'hi).face = (cs₂[i]'(hlen ▸ hi)).face)
    (k : ℕ) :
    diskRefineFold M₀ cs₁ center k = diskRefineFold M₀ cs₂ center k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold diskRefineFold; rw [ih]
    by_cases hk : k < cs₁.length
    · have hk2 : k < cs₂.length := hlen ▸ hk
      simp only [hk, hk2, ↓reduceDIte]
      split_ifs
      · rfl
      · exact diskRefineCell_congr _ (hpf k hk).1 (hpf k hk).2
    · have hk2 : ¬ k < cs₂.length := fun h => hk (hlen.symm ▸ h)
      simp only [hk, hk2, ↓reduceDIte]

private lemma diskRefineBase_congr (M₀ : BaseMap) {cs₁ cs₂ : List Cell} (center i : ℕ)
    (hlen : cs₁.length = cs₂.length)
    (hpf : ∀ j (hj : j < cs₁.length),
      (cs₁[j]'hj).ports.length = (cs₂[j]'(hlen ▸ hj)).ports.length ∧
      (cs₁[j]'hj).face = (cs₂[j]'(hlen ▸ hj)).face) :
    diskRefineBase M₀ cs₁ center i = diskRefineBase M₀ cs₂ center i :=
  congrArg (fun M : BaseMap => M.F) (diskRefineFold_congr M₀ center hlen hpf i)

private lemma diskRefineShrunk_congr (M₀ : BaseMap) {cs₁ cs₂ : List Cell} (center i : ℕ)
    (hlen : cs₁.length = cs₂.length)
    (hpf : ∀ j (hj : j < cs₁.length),
      (cs₁[j]'hj).ports.length = (cs₂[j]'(hlen ▸ hj)).ports.length ∧
      (cs₁[j]'hj).face = (cs₂[j]'(hlen ▸ hj)).face) :
    diskRefineShrunk M₀ cs₁ center i = diskRefineShrunk M₀ cs₂ center i := by
  unfold diskRefineShrunk
  by_cases hi : i < cs₁.length
  · have hi2 : i < cs₂.length := hlen ▸ hi
    simp only [hi, hi2, ↓reduceDIte, (hpf i hi).1, (hpf i hi).2,
      diskRefineBase_congr M₀ center i hlen hpf]
  · have hi2 : ¬ i < cs₂.length := fun h => hi (hlen.symm ▸ h)
    simp only [hi, hi2, ↓reduceDIte]

private lemma diskRefineChord_congr (M_fin : NodeMap) {cs₁ cs₂ : List Cell} (b₁ b₂ : ℕ → ℕ)
    (i a b : ℕ) (hlen : cs₁.length = cs₂.length)
    (hpf : ∀ j (hj : j < cs₁.length),
      (cs₁[j]'hj).ports.length = (cs₂[j]'(hlen ▸ hj)).ports.length ∧
      (cs₁[j]'hj).face = (cs₂[j]'(hlen ▸ hj)).face)
    (hb : ∀ j, b₁ j = b₂ j) :
    diskRefineChord M_fin cs₁ b₁ i a b = diskRefineChord M_fin cs₂ b₂ i a b := by
  unfold diskRefineChord
  by_cases hi : i < cs₁.length
  · have hi2 : i < cs₂.length := hlen ▸ hi
    simp only [hi, hi2, ↓reduceDIte, (hpf i hi).1, (hpf i hi).2, hb i]
  · have hi2 : ¬ i < cs₂.length := fun h => hi (hlen.symm ▸ h)
    simp only [hi, hi2, ↓reduceDIte]

/-- Stage 1 pure bridge for Lemma 13.1: from Claim 13.A's flat slot `0` output, constructs the
concrete traced map `T` (`diskTracedMap`), verifies `readCoreCellVal`, all layer cycles
`1 ≤ ℓ ≤ σ + 7`, and proves `layerTrackFlags` reproduces `Γ_e` and `Γ_w` verbatim. -/
public theorem lemma131_concrete_stage1 {G : Graph} (hG : G.IsValid) {p σ : ℕ} (hσ : 10 ≤ σ)
    {Z : Finset ℕ} (W₀ : Wall G (claim13AHeight p (6 * σ + 21)) (claim13AHeight p (6 * σ + 21)))
    (a : Fin (claim13AT p))
    (hdisjZ : Disjoint (candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a).verts (Z : Set ℕ))
    {M_comp : List ℕ} {B_bag : Finset ℕ} {R_ind : Rendition}
    (hFT : FlatTestResult
      ((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a).toDeleteVerts hdisjZ)
      M_comp B_bag (some R_ind))
    (d : WallDesc)
    (hdQ : d.Q = claim13AHeight p (6 * σ + 21))
    (hdr : d.rInt = claim13AR0 p (6 * σ + 21) a.1 + 2)
    (hdj : d.jInt = claim13AJ0 p (6 * σ + 21) + 2)
    (hdh : d.h = 6 * σ + 21)
    (hdHV : d.gHV = wallHorizVerts W₀) (hdHE : d.gHE = wallHorizEdges W₀)
    (hdVV : d.gVV = wallVertVerts W₀) (hdVE : d.gVE = wallVertEdges W₀)
    (hdbt : d.bt = wallBranchTable W₀)
    (eToC isNode : List ℕ)
    (heToC_len : eToC.length =
      ((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a).toDeleteVerts hdisjZ).compassGraph.m)
    (heToC : ∀ i : Fin (relabelRendToCompass (inducedOrigV (deleteVertsGraph G Z) M_comp) R_ind).cells.length,
      ∀ e ∈ (relabelRendToCompass (inducedOrigV (deleteVertsGraph G Z) M_comp) R_ind).cells[i].edges,
        eToC.getD e 0 = i.1)
    (hisN_len : isNode.length = G.n)
    (hisN : ∀ v < G.n, isNode.getD v 0 ≠ 0 ↔
      (relabelRendToCompass (inducedOrigV (deleteVertsGraph G Z) M_comp) R_ind).map.IsNode v) :
    let B := candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a
    let B_Z := B.toDeleteVerts hdisjZ
    let origV := inducedOrigV (deleteVertsGraph G Z) M_comp
    let origE := inducedOrigE (deleteVertsGraph G Z) M_comp
    let gToComp := invEdgeTable G.m origE (delEdgeToG G Z) origE.length
    let R0 := relabelRendToCompass origV R_ind
    let R := relabelRendToCompassGhost B_Z origV R_ind
    let i_core := readCoreCellVal d σ gToComp eToC
    let R_cyl : Rendition := { R with center := i_core }
    let M₀ : BaseMap := ⟨R0.map, fun _ => false⟩
    let M_fin : NodeMap := (diskRefineFold M₀ R0.cells i_core R0.cells.length).toNodeMap
    let C_comp : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ σ + 7 → Cycle :=
      fun ℓ _ _ => ⟨layerRawVs d ℓ, layerRawEs d gToComp ℓ⟩
    let td : TracedMapDesc :=
      ⟨M_fin, R0.cells, diskRefineBase M₀ R0.cells i_core, isNode, eToC, 0, 0, 0, 0, 0, 0⟩
    let eIdx := readCoreEdgeIdx d σ
    (d.rInt + (σ + 7) < d.Q ∧ d.jInt + (2 * (σ + 7) + (σ + 7) % 2) < 2 * d.Q - 1 ∧
      0 < (d.gHE eIdx).length ∧ (d.gHV eIdx).length = (d.gHE eIdx).length + 1 ∧
      ∀ e ∈ d.gHE eIdx, e < gToComp.length ∧ gToComp.getD e 0 < eToC.length) ∧
    (∃ hi_core : i_core < R0.cells.length,
      ∃ (hR_cyl : R_cyl.IsRendition B_Z.compassSociety)
        (hOrd : R_cyl.IsOrdinary) (hCyl : R_cyl.IsCylindrical)
        (T : TracedMap B_Z.compassSociety R_cyl),
        T.map = M_fin ∧
        T.map.F ≤ R0.map.F + 12 * R0.cells.length ∧
        (∀ z : Fin T.map.F, ∃ v ∈ B_Z.compassVerts, T.map.lab z = some v) ∧
        T.outerFlag.1 = R0.outer ∧
        T.centerFlag.1 = (R0.cells[i_core]'hi_core).face ∧
        (∀ i : Fin R_cyl.cells.length,
          (T.shrunkFace (fun _ => false) i).1 = diskRefineShrunk M₀ R0.cells i_core i.1) ∧
        (∀ ℓ (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ σ + 7),
          (C_comp ℓ h1 h2).verts = (B_Z.layerCycle ℓ).verts ∧
          (C_comp ℓ h1 h2).IsCycleIn B_Z.compassGraph ∧
          Rendition.IsGrounded B_Z.compassSociety R_cyl (C_comp ℓ h1 h2) ∧
          WallCoordCycleValid d.gHV d.gHE d.gVV d.gVE gToComp d.Q d.rInt d.jInt
            ((layerCoords d.h ℓ).map Prod.fst) ((layerCoords d.h ℓ).map Prod.snd) ∧
          (layerRawEs d gToComp ℓ).length ≤ G.n ∧
          (∀ v ∈ layerRawVs d ℓ, v < G.n) ∧
          (∀ e ∈ layerRawEs d gToComp ℓ, e < B_Z.compassGraph.m ∧ eToC.getD e 0 < R0.cells.length)) ∧
        (∃ (hGe : Rendition.IsGrounded B_Z.compassSociety R_cyl (C_comp 2 (by wr_omega) (by wr_omega)))
           (hAve : Rendition.AvoidsCenter R_cyl (C_comp 2 (by wr_omega) (by wr_omega)))
           (hG3 : Rendition.IsGrounded B_Z.compassSociety R_cyl (C_comp 3 (by wr_omega) (by wr_omega)))
           (hAv3 : Rendition.AvoidsCenter R_cyl (C_comp 3 (by wr_omega) (by wr_omega)))
           (hGw : Rendition.IsGrounded B_Z.compassSociety R_cyl (C_comp (σ + 5) (by wr_omega) (by wr_omega)))
           (hAvw : Rendition.AvoidsCenter R_cyl (C_comp (σ + 5) (by wr_omega) (by wr_omega)))
           (hG6 : Rendition.IsGrounded B_Z.compassSociety R_cyl (C_comp (σ + 6) (by wr_omega) (by wr_omega)))
           (hAv6 : Rendition.AvoidsCenter R_cyl (C_comp (σ + 6) (by wr_omega) (by wr_omega))),
          T.SeparatesCenter (T.fullTrace hR_cyl hGe hAve) ∧
          (∀ c ∈ T.fullTrace hR_cyl hGe hAve, ∃ v, T.map.lab c = some v) ∧
          (∀ v ∈ B_Z.perimeterVerts,
            v ∉ T.trackNodes (T.fullTrace hR_cyl hGe hAve) ∧
            (∀ z : Fin T.map.F, T.map.lab z = some v → T.onOuterSide (T.fullTrace hR_cyl hGe hAve) z) ∧
            (∀ arcChoice (c : Fin R_cyl.cells.length), v ∈ R_cyl.cells[c].verts →
              T.onOuterSide (T.fullTrace hR_cyl hGe hAve) (T.shrunkFace arcChoice c))) ∧
          T.SeparatesCenter (T.fullTrace hR_cyl hGw hAvw) ∧
          (∀ c ∈ T.fullTrace hR_cyl hGw hAvw, ∃ v, T.map.lab c = some v) ∧
          (∀ c ∈ T.fullTrace hR_cyl hG3 hAv3, ∃ v, T.map.lab c = some v) ∧
          (∀ c ∈ T.fullTrace hR_cyl hG6 hAv6, ∃ v, T.map.lab c = some v) ∧
          (∀ z ∈ T.fullTrace hR_cyl hGw hAvw, T.onDiskSide (T.fullTrace hR_cyl hGe hAve) z) ∧
          (∀ z ∈ T.fullTrace hR_cyl hG3 hAv3, T.onDiskSide (T.fullTrace hR_cyl hGe hAve) z) ∧
          (∀ z ∈ T.fullTrace hR_cyl hG6 hAv6, T.onDiskSide (T.fullTrace hR_cyl hGw hAvw) z) ∧
          (∀ z ∈ T.fullTrace hR_cyl hG6 hAv6, T.onDiskSide (T.fullTrace hR_cyl hGe hAve) z) ∧
          layerTrackFlags d gToComp td 2 = (T.fullTrace hR_cyl hGe hAve).map Fin.val ∧
          layerTrackFlags d gToComp td (σ + 5) = (T.fullTrace hR_cyl hGw hAvw).map Fin.val)) := by
  intro B B_Z origV origE gToComp R0 R i_core R_cyl M₀ M_fin C_comp td eIdx
  have hGdel : (deleteVertsGraph G Z).IsValid := fun e he => hG e (List.mem_filter.mp he).1
  obtain ⟨hR, hOrd, hR_map, hR_out, _, ⟨hR_len, hR_cells⟩, hR_lab, hR_fl⟩ :=
    relabelRendToCompassGhost_spec hGdel (by wr_omega : 2 ≤ 6 * σ + 21) B_Z hFT
  have hMlen : M_comp.length = G.n := hFT.1
  have hM : markSet M_comp = B_Z.compassVerts := hFT.2.1
  have heToC_R : ∀ i : Fin R.cells.length, ∀ e ∈ R.cells[i].edges, eToC.getD e 0 = i.1 := by
    intro i e he
    exact heToC ⟨i.1, hR_len ▸ i.2⟩ e ((hR_cells i.1 i.2).2.1 ▸ he)
  obtain ⟨hRC_val, hcore_pos, he0_lt, hi_core_eq⟩ :=
    readCoreCellVal_eq_cellOfEdge hG hσ W₀ a hdisjZ hMlen hM hR hOrd d
      hdQ hdr hdj hdh hdHV hdHE hdVV hdVE hdbt eToC heToC_len heToC_R
  let i_core_fin : Fin R.cells.length := Rendition.cellOfEdge hR he0_lt
  have hi_core_R : i_core < R.cells.length := by
    change readCoreCellVal d σ gToComp eToC < R.cells.length
    rw [hi_core_eq]; exact i_core_fin.2
  have hi_core_R0 : i_core < R0.cells.length := hR_len ▸ hi_core_R
  have hR_cyl : R_cyl.IsRendition B_Z.compassSociety := hR
  have hOrd_cyl : R_cyl.IsOrdinary := hOrd
  have hCyl : R_cyl.IsCylindrical := ⟨hi_core_R, fun i _ => hOrd R.cells[i] (List.getElem_mem i.2)⟩
  have hpf : ∀ j (hj : j < R_cyl.cells.length),
      (R_cyl.cells[j]'hj).ports.length = (R0.cells[j]'(hR_len ▸ hj)).ports.length ∧
      (R_cyl.cells[j]'hj).face = (R0.cells[j]'(hR_len ▸ hj)).face := fun j hj =>
    ⟨congrArg List.length (hR_cells j hj).1, (hR_cells j hj).2.2.1⟩
  obtain ⟨T, hT_map, hT_F, hT_lab, hT_out, hT_cen, hT_shr, hT_ch⟩ :=
    diskTracedMap hR_cyl hCyl (fun v => v ∈ B_Z.compassVerts) hR_lab hR_fl
  have hM0_eq : (⟨R_cyl.map, fun _ => false⟩ : BaseMap) = M₀ := by
    change (⟨R.map, fun _ => false⟩ : BaseMap) = ⟨R0.map, fun _ => false⟩; rw [hR_map]
  have hT_map_eq : T.map = M_fin := by
    rw [hT_map, hM0_eq, hR_len]
    exact congrArg BaseMap.toNodeMap (diskRefineFold_congr M₀ i_core hR_len hpf R0.cells.length)
  have hT_F_le : T.map.F ≤ R0.map.F + 12 * R0.cells.length := by
    have h1 : T.map.F ≤ R.map.F + 12 * R.cells.length := hT_F
    rw [hR_map, hR_len] at h1; exact h1
  have hT_cen_eq : T.centerFlag.1 = (R0.cells[i_core]'hi_core_R0).face :=
    hT_cen.trans (hR_cells i_core hi_core_R).2.2.1
  have hT_shr_eq : ∀ i : Fin R_cyl.cells.length,
      (T.shrunkFace (fun _ => false) i).1 = diskRefineShrunk M₀ R0.cells i_core i.1 := fun i => by
    rw [hT_shr i, hM0_eq]
    exact diskRefineShrunk_congr M₀ i_core i.1 hR_len hpf
  have hC_all : ∀ ℓ (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ σ + 7),
      (C_comp ℓ h1 h2).verts = (B_Z.layerCycle ℓ).verts ∧
      (C_comp ℓ h1 h2).IsCycleIn B_Z.compassGraph ∧
      Rendition.IsGrounded B_Z.compassSociety R_cyl (C_comp ℓ h1 h2) ∧
      WallCoordCycleValid d.gHV d.gHE d.gVV d.gVE gToComp d.Q d.rInt d.jInt
        ((layerCoords d.h ℓ).map Prod.fst) ((layerCoords d.h ℓ).map Prod.snd) ∧
      (layerRawEs d gToComp ℓ).length ≤ G.n ∧
      (∀ v ∈ layerRawVs d ℓ, v < G.n) ∧
      (∀ e ∈ layerRawEs d gToComp ℓ, e < B_Z.compassGraph.m ∧ eToC.getD e 0 < R0.cells.length) := by
    intro ℓ h1 h2
    obtain ⟨hV, hCyc, hGnd⟩ := layerCycleComp_spec hG hσ W₀ a hdisjZ hMlen hM hR hOrd d
      hdQ hdr hdj hdh hdHV hdHE hdVV hdVE hdbt h1 h2
    obtain ⟨_, hgLen, _, _, _, _, _, _⟩ :=
      invEdgeTable_compEdgeToG_inv hG (by wr_omega : 2 ≤ 6 * σ + 21) B hdisjZ hMlen hM
    obtain ⟨hWCV, _, _⟩ := layerRaw_eq_layerCycle hσ W₀ a d hdQ hdr hdj hdh hdHV hdHE hdVV hdVE hdbt
      gToComp (le_of_eq hgLen.symm) (by wr_omega : 2 * ℓ + 2 < 6 * σ + 21)
    have hv_lt : ∀ v ∈ (C_comp ℓ h1 h2).verts, v < G.n := fun v hv => hCyc.2.2.2.2.1 v hv
    have hlen_le : (layerRawEs d gToComp ℓ).length ≤ G.n := by
      have hsub : (C_comp ℓ h1 h2).verts.toFinset ⊆ Finset.range G.n := fun v hv =>
        Finset.mem_range.mpr (hv_lt v (List.mem_toFinset.mp hv))
      have hcard : (C_comp ℓ h1 h2).verts.length ≤ G.n := by
        rw [← List.toFinset_card_of_nodup hCyc.2.2.1]; exact le_trans (Finset.card_le_card hsub) (by simp)
      have hev : (layerRawEs d gToComp ℓ).length = (layerRawVs d ℓ).length := hCyc.2.1
      change (layerRawVs d ℓ).length ≤ G.n at hcard; wr_omega
    have he_ok : ∀ e ∈ layerRawEs d gToComp ℓ, e < B_Z.compassGraph.m ∧ eToC.getD e 0 < R0.cells.length := by
      intro e he
      rcases List.mem_iff_getElem.mp he with ⟨k, hk, rfl⟩
      have hlt_m : (layerRawEs d gToComp ℓ)[k]'hk < B_Z.compassGraph.m := (hCyc.2.2.2.2.2 ⟨k, hk⟩).1
      refine ⟨hlt_m, ?_⟩
      let j_cell := Rendition.cellOfEdge hR hlt_m
      rw [heToC_R j_cell _ (Rendition.cellOfEdge_mem hR hlt_m)]; exact hR_len ▸ j_cell.2
    exact ⟨hV, hCyc, hGnd, by simpa only [hdh] using hWCV, hlen_le, hv_lt, he_ok⟩
  have hcore_mem : ∀ h : 0 < (C_comp (σ + 7) (by wr_omega) le_rfl).edges.length,
      (C_comp (σ + 7) (by wr_omega) le_rfl).edges[0]'h ∈ (R.cells[i_core]'hi_core_R).edges := by
    intro _
    have hfin : (⟨i_core, hi_core_R⟩ : Fin R.cells.length) = i_core_fin := Fin.ext hi_core_eq
    rw [show R.cells[i_core]'hi_core_R = R.cells[i_core_fin] from congrArg (fun j : Fin R.cells.length => R.cells[j]) hfin]
    exact Rendition.cellOfEdge_mem hR he0_lt
  obtain ⟨hsep, hnest⟩ := Wall.layer_nest_in_compass_of_tracedMap hσ B_Z hR hOrd C_comp
    (fun ℓ h1 h2 => ⟨(hC_all ℓ h1 h2).1, (hC_all ℓ h1 h2).2.1, (hC_all ℓ h1 h2).2.2.1⟩)
    ⟨i_core, hi_core_R⟩ hcore_mem T
  obtain ⟨hGe, hAve, hsep_e, hlab_e, hper_e⟩ := hsep 2 (by wr_omega) (by wr_omega)
  obtain ⟨hG3, hAv3, _, hlab_3, _⟩ := hsep 3 (by wr_omega) (by wr_omega)
  obtain ⟨hGw, hAvw, hsep_w, hlab_w, _⟩ := hsep (σ + 5) (by wr_omega) (by wr_omega)
  obtain ⟨hG6, hAv6, _, hlab_6, _⟩ := hsep (σ + 6) (by wr_omega) (by wr_omega)
  have htr_eq : ∀ ℓ (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ σ + 7)
      (hGl : Rendition.IsGrounded B_Z.compassSociety R_cyl (C_comp ℓ h1 h2))
      (hAvl : Rendition.AvoidsCenter R_cyl (C_comp ℓ h1 h2)),
      layerTrackFlags d gToComp td ℓ = (T.fullTrace hR_cyl hGl hAvl).map Fin.val := by
    intro ℓ h1 h2 hGl hAvl
    have hpos_eq : layerTrackPos d td ℓ = (nodePositions R_cyl (C_comp ℓ h1 h2)).map Fin.val := by
      rw [layerTrackPos_def]
      exact nodePositionsNat_eq_map_val R_cyl (C_comp ℓ h1 h2) isNode
        (fun v hv => hisN_len.symm ▸ (hC_all ℓ h1 h2).2.2.2.2.2.1 v hv)
        (fun v hv => by
          rw [hisN_len] at hv
          change isNode.getD v 0 ≠ 0 ↔ R.map.IsNode v
          rw [hR_map]; exact hisN v hv)
    have hch_R : ∀ (i : Fin R_cyl.cells.length) (hi : i.1 ≠ R_cyl.center) (u v : ℕ),
        u ∈ R_cyl.cells[i].ports → v ∈ R_cyl.cells[i].ports → u ≠ v →
        ((T.cellData i hi).chord u v).1 =
          diskRefineChord T.map R_cyl.cells (diskRefineBase M₀ R0.cells i_core) i.1 u v := by
      intro i hi u v hu hv huv
      rw [hT_ch i hi u v hu hv huv, hM0_eq]
      exact diskRefineChord_congr T.map _ _ i.1 u v rfl (fun _ _ => ⟨rfl, rfl⟩)
        (fun j => diskRefineBase_congr M₀ i_core j hR_len hpf)
    have htg := traceGroundedList_eq_fullTrace T hR_cyl hGl hAvl (diskRefineBase M₀ R0.cells i_core) eToC heToC_R hch_R
    rw [layerTrackFlags_def, hpos_eq, ← htg]
    dsimp only [td, C_comp, traceGroundedList]
    rw [hT_map_eq]
    apply List.map_congr_left
    intro idx _
    exact (diskRefineChord_congr M_fin (diskRefineBase M₀ R0.cells i_core) _ _ _ _ hR_len hpf (fun _ => rfl)).symm
  refine ⟨hRC_val, hi_core_R0, hR_cyl, hOrd_cyl, hCyl, T, hT_map_eq, hT_F_le, hT_lab,
    hT_out.trans hR_out, hT_cen_eq, hT_shr_eq, hC_all,
    hGe, hAve, hG3, hAv3, hGw, hAvw, hG6, hAv6,
    hsep_e, hlab_e, hper_e, hsep_w, hlab_w, hlab_3, hlab_6,
    hnest 2 (σ + 5) (by wr_omega) (by wr_omega) (by wr_omega) hGe hAve hGw hAvw,
    hnest 2 3 (by wr_omega) (by wr_omega) (by wr_omega) hGe hAve hG3 hAv3,
    hnest (σ + 5) (σ + 6) (by wr_omega) (by wr_omega) (by wr_omega) hGw hAvw hG6 hAv6,
    hnest 2 (σ + 6) (by wr_omega) (by wr_omega) (by wr_omega) hGe hAve hG6 hAv6,
    htr_eq 2 (by wr_omega) (by wr_omega) hGe hAve,
    htr_eq (σ + 5) (by wr_omega) (by wr_omega) hGw hAvw⟩

/-! ## 2. Parameter-Linear Space/Time Budget and Computable Constant -/

@[expose] public section

/-- Explicit heap space budget (in words) for Lemma 13.1 as a function of `(C_disk, p, σ, n, m)`. -/
def lemma131SpaceNM (C_disk p σ n m : ℕ) : ℕ :=
  let Q := wallStateHeight p σ
  let rB := flatTestCoreBudgetNM C_disk n m
  claim13ABudgetNM C_disk p n m +
  12 * Q * Q + 800 * rB + (6 * σ + 100) * n + 80 * m + 200 * σ + 4000

/-- Explicit time-credit budget (in steps) for Lemma 13.1 as a function of `(C_disk, p, σ, n, m)`.
-/
def lemma131TimeNM (C_disk p σ n m : ℕ) : ℕ :=
  let Q := wallStateHeight p σ
  let rB := flatTestCoreBudgetNM C_disk n m
  claim13ABudgetNM C_disk p n m +
  2000 * Q * Q + 200000 * rB + (10000 * σ + 30000) * n + 20000 * m +
  50000 * σ * σ + 200000 * σ + 200000

/-- Combined heap-space and time-credit budget in `(C_disk, p, σ, n, m)`. -/
def lemma131BudgetNM (C_disk p σ n m : ℕ) : ℕ :=
  lemma131SpaceNM C_disk p σ n m + lemma131TimeNM C_disk p σ n m + 1000

/-- Combined Word-RAM budget for Lemma 13.1 on graph `G`. -/
def lemma131Budget (C_disk p σ : ℕ) (G : Graph) : ℕ :=
  lemma131BudgetNM C_disk p σ G.n G.m

/-- Parameter-only linear constant `C(p, σ)` for Lemma 13.1 (`lemma131Budget ≤ C * (G.size + 1)`).
-/
def lemma131Const (C_disk p σ : ℕ) : ℕ :=
  lemma131BudgetNM C_disk p σ 1 1

end

/-- `lemma131Budget C_disk p σ G` is linear in `G.size + 1 = G.n + G.m + 1`. -/
public theorem lemma131Budget_le (C_disk p σ : ℕ) (G : Graph) :
    lemma131Budget C_disk p σ G ≤ lemma131Const C_disk p σ * (G.size + 1) := by
  have hCA : claim13ABudgetNM C_disk p G.n G.m ≤ claim13ABudgetNM C_disk p 1 1 * (G.n + G.m + 1) :=
    claim13ABudget_le C_disk p G
  have hrB : flatTestCoreBudgetNM C_disk G.n G.m ≤ flatTestCoreBudgetNM C_disk 1 1 * (G.n + G.m + 1) := by
    unfold flatTestCoreBudgetNM; wr_nlinarith
  have hQ2 : wallStateHeight p σ * wallStateHeight p σ ≤
      wallStateHeight p σ * wallStateHeight p σ * (G.n + G.m + 1) :=
    Nat.le_mul_of_pos_right _ (by wr_omega)
  have hS2 : σ * σ ≤ σ * σ * (G.n + G.m + 1) := Nat.le_mul_of_pos_right _ (by wr_omega)
  have hSn : σ * G.n ≤ σ * (G.n + G.m + 1) := Nat.mul_le_mul_left σ (by wr_omega)
  have hS1 : σ ≤ σ * (G.n + G.m + 1) := Nat.le_mul_of_pos_right _ (by wr_omega)
  unfold lemma131Budget lemma131Const lemma131BudgetNM lemma131SpaceNM lemma131TimeNM Graph.size
  dsimp only
  wr_nlinarith

private lemma c1_comp_add {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => f x + g x) :=
  Primrec.nat_add.to_comp.comp hf hg

private lemma c1_comp_mul {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => f x * g x) :=
  Primrec.nat_mul.to_comp.comp hf hg

/-- `lemma131Const C_disk` is computable in `(p, σ)`. -/
public theorem lemma131Const_computable (C_disk : ℕ) :
    Computable (fun x : ℕ × ℕ => lemma131Const C_disk x.1 x.2) := by
  have hP : Computable (fun x : ℕ × ℕ => x.1) := Computable.fst
  have hS : Computable (fun x : ℕ × ℕ => x.2) := Computable.snd
  have hQ : Computable (fun x : ℕ × ℕ => wallStateHeight x.1 x.2) := wallStateHeight_computable
  have hCA : Computable (fun x : ℕ × ℕ => claim13ABudgetNM C_disk x.1 1 1) :=
    (claim13AConst_computable C_disk).comp hP
  have hSp : Computable (fun x : ℕ × ℕ => lemma131SpaceNM C_disk x.1 x.2 1 1) := by
    unfold lemma131SpaceNM; dsimp only
    exact c1_comp_add (c1_comp_add (c1_comp_add (c1_comp_add (c1_comp_add (c1_comp_add
      hCA (c1_comp_mul (c1_comp_mul (Computable.const 12) hQ) hQ))
      (Computable.const (800 * flatTestCoreBudgetNM C_disk 1 1)))
      (c1_comp_mul (c1_comp_add (c1_comp_mul (Computable.const 6) hS) (Computable.const 100)) (Computable.const 1)))
      (Computable.const (80 * 1)))
      (c1_comp_mul (Computable.const 200) hS))
      (Computable.const 4000)
  have hTm : Computable (fun x : ℕ × ℕ => lemma131TimeNM C_disk x.1 x.2 1 1) := by
    unfold lemma131TimeNM; dsimp only
    exact c1_comp_add (c1_comp_add (c1_comp_add (c1_comp_add (c1_comp_add (c1_comp_add (c1_comp_add
      hCA (c1_comp_mul (c1_comp_mul (Computable.const 2000) hQ) hQ))
      (Computable.const (200000 * flatTestCoreBudgetNM C_disk 1 1)))
      (c1_comp_mul (c1_comp_add (c1_comp_mul (Computable.const 10000) hS) (Computable.const 30000)) (Computable.const 1)))
      (Computable.const (20000 * 1)))
      (c1_comp_mul (c1_comp_mul (Computable.const 50000) hS) hS))
      (c1_comp_mul (Computable.const 200000) hS))
      (Computable.const 200000)
  unfold lemma131Const lemma131BudgetNM
  exact c1_comp_add (c1_comp_add hSp hTm) (Computable.const 1000)

end MinorDecomp.Wall
