module

public import MinorDecomp.Wall.Lemma131BudgetProof
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Stage-2 Executor (`l131Stage2`) and Affine Bundle Instances for Lemma 13.1

Composes `l131BuildWallDesc`, `l131RunPhase2A`, and `l131RunPhase2B` into the single post-Claim-C.A
Stage-2 coordinator `l131Stage2`, connects Claim 13.A's slot-0 `FlatRendSlotValid` output to
`lemma131_concrete_stage1`, and registers `Affine` instances for all Lemma 13.1 bundled assertions.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor

private lemma free_split_e2 (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

private lemma e2_hide_post {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ Q' : Outcome → Regs → Assn, Q' = Q → SE w p names l c Hs s Q') :
    SE w p names l c Hs s Q := h Q rfl

/-! ## 1. `Affine` Instances for Bundled Lemma 13.1 Assertions -/

public instance l131Affine_wallReadAssn {oh vh ohe hE ov vv ove vE bt Q : ℕ}
    {gHV gHE gVV gVE : ℕ → List ℕ} {btTbl : List ℕ} :
    Affine (wallReadAssn oh vh ohe hE ov vv ove vE bt Q gHV gHE gVV gVE btTbl) := by
  unfold wallReadAssn; infer_instance

public instance l131Affine_wallDescAssn {d : WallDesc} {pWD : ℕ} : Affine (d.assn pWD) := by
  unfold WallDesc.assn; infer_instance

public instance l131Affine_mapPrefixAssn {pT0 pT1 pT2 pLab : ℕ} {M : NodeMap} :
    Affine (l131MapPrefixAssn pT0 pT1 pT2 pLab M) := by
  unfold l131MapPrefixAssn; infer_instance

public instance l131Affine_mapTailAssn {pT0 pT1 pT2 pLab cap : ℕ} {M : NodeMap} :
    Affine (l131MapTailAssn pT0 pT1 pT2 pLab cap M) := by
  unfold l131MapTailAssn; infer_instance

public instance l131Affine_flatRenditionAssn {G_del : Graph} {s : FlatRendSlot} :
    Affine (flatRenditionAssn G_del s) := by
  unfold flatRenditionAssn; infer_instance

public instance l131Affine_flatRenditionsAssn {G_del : Graph} {ss : List FlatRendSlot} :
    Affine (flatRenditionsAssn G_del ss) := by
  induction ss with
  | nil => unfold flatRenditionsAssn; infer_instance
  | cons s ss ih => unfold flatRenditionsAssn; infer_instance

/-! ## 2. Pure Slot-0 Mathematical Preconditions for Stage 2 -/

/-- Extract all Phase-2A/2B preconditions from Claim 13.A's slot-0 `FlatTestResult`. -/
public theorem l131Stage2_slot0_facts {G : Graph} (hG : G.IsValid) {p σ : ℕ} (hσ : 10 ≤ σ)
    {Z : Finset ℕ} (W₀ : Wall G (claim13AHeight p (6 * σ + 21)) (claim13AHeight p (6 * σ + 21)))
    (a₀ : Fin (claim13AT p))
    (hdisjZ : Disjoint (candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a₀).verts (Z : Set ℕ))
    {M_comp : List ℕ} {B_bag : Finset ℕ} {R_ind : Rendition}
    (hFT : FlatTestResult
      ((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a₀).toDeleteVerts hdisjZ)
      M_comp B_bag (some R_ind))
    (d : WallDesc)
    (hdQ : d.Q = claim13AHeight p (6 * σ + 21))
    (hdr : d.rInt = claim13AR0 p (6 * σ + 21) a₀.1 + 2)
    (hdj : d.jInt = claim13AJ0 p (6 * σ + 21) + 2)
    (hdh : d.h = 6 * σ + 21)
    (hdHV : d.gHV = wallHorizVerts W₀) (hdHE : d.gHE = wallHorizEdges W₀)
    (hdVV : d.gVV = wallVertVerts W₀) (hdVE : d.gVE = wallVertEdges W₀)
    (hdbt : d.bt = wallBranchTable W₀) :
    let B := candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a₀
    let B_Z := B.toDeleteVerts hdisjZ
    let G_del := deleteVertsGraph G Z
    let origV := inducedOrigV G_del M_comp
    let origE := inducedOrigE G_del M_comp
    let delToG := delEdgeToG G Z
    let gToComp := invEdgeTable G.m origE delToG origE.length
    let R0 := relabelRendToCompass origV R_ind
    let rLen := R_ind.encode.length
    let nC := R_ind.cells.length
    let eToC := edgeToCellPrefix R0.cells origE.length nC
    let eIdx := readCoreEdgeIdx d σ
    origE.length ≤ G.m ∧
    origE.length = B_Z.compassGraph.m ∧
    (∀ j < origE.length, origE.getD j 0 < delToG.length ∧ delToG.getD (origE.getD j 0) 0 < G.m) ∧
    R_ind.map.F ≤ 4 * rLen ∧
    (∀ z : Fin R_ind.map.F, ∃ v < origV.length, R_ind.map.lab z = some v) ∧
    (∀ v < origV.length, origV.getD v 0 < G.n) ∧
    start (fun i => (R0.cells.getD i emptyCell).ports) nC ≤ rLen ∧
    start (fun i => (R0.cells.getD i emptyCell).verts) nC ≤ rLen ∧
    start (fun i => (R0.cells.getD i emptyCell).edges) nC ≤ rLen ∧
    (∀ c ∈ R_ind.cells, (∀ u ∈ c.ports, u < origV.length) ∧
      (∀ u ∈ c.verts, u < origV.length) ∧ (∀ e ∈ c.edges, e < origE.length) ∧ c.face < R_ind.map.F) ∧
    R_ind.map.F + 12 * nC ≤ 4 * rLen ∧
    (∀ i : Fin R0.cells.length, ∀ e ∈ R0.cells[i].edges, eToC.getD e 0 = i.1) ∧
    (∀ v < G.n, (isNodeTablePrefix R0.map G.n R0.map.F).getD v 0 ≠ 0 ↔ R0.map.IsNode v) ∧
    (d.rInt + (σ + 7) < d.Q ∧ d.jInt + (2 * (σ + 7) + (σ + 7) % 2) < 2 * d.Q - 1 ∧
      0 < (d.gHE eIdx).length ∧ (d.gHV eIdx).length = (d.gHE eIdx).length + 1 ∧
      ∀ e ∈ d.gHE eIdx, e < gToComp.length ∧ gToComp.getD e 0 < origE.length) ∧
    readCoreCellVal d σ gToComp eToC < nC := by
  intro B B_Z G_del origV origE delToG gToComp R0 rLen nC eToC eIdx
  have hGdel : G_del.IsValid := fun e he => hG e (List.mem_filter.mp he).1
  obtain ⟨_, _, hR_map, _, _, ⟨_, _⟩, hR_lab, _⟩ :=
    relabelRendToCompassGhost_spec hGdel (by wr_omega : 2 ≤ 6 * σ + 21) B_Z hFT
  have hMlen := hFT.1; have hM := hFT.2.1; have hRind := hFT.2.2.2.1.1
  obtain ⟨hcomp_len, _, _⟩ := compassGraph_edges_eq_induced G_del B_Z hGdel hMlen hM
  obtain ⟨hdel_len, hdel_get, _, _⟩ := delEdgeToG_spec G Z
  have hoe_le_del : origE.length ≤ G_del.m := by
    simpa [origE, inducedOrigE, subOrigE] using List.length_filter_le _ (List.range G_del.m)
  have hdel_le_m : G_del.m ≤ G.m := List.length_filter_le _ _
  have hoe_lt : ∀ j < origE.length, origE.getD j 0 < delToG.length ∧ delToG.getD (origE.getD j 0) 0 < G.m := by
    intro j hj
    have hmem : origE.getD j 0 ∈ origE := by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    have hlt_del : origE.getD j 0 < G_del.m :=
      List.mem_range.mp (List.mem_of_mem_filter hmem)
    have hlt_len : origE.getD j 0 < delToG.length := hdel_len ▸ hlt_del
    refine ⟨hlt_len, ?_⟩
    rw [List.getD_eq_getElem _ _ hlt_len]
    exact (hdel_get _ hlt_len).1
  have hF_le : 4 * R_ind.map.F + 4 ≤ rLen := rendition_F_le_enc R_ind
  have hnC_le : 4 * nC ≤ rLen := rendition_cells_le_enc R_ind
  obtain ⟨hP_le, hV_le, hE_le⟩ := rendition_start_fields_le_enc origV R_ind
  have hlab_ind : ∀ z : Fin R_ind.map.F, ∃ v < origV.length, R_ind.map.lab z = some v := by
    intro z
    have hlab_eq : ∀ (M₁ M₂ : NodeMap) (_ : M₁ = M₂) (i : ℕ) (hi₁ : i < M₁.F) (hi₂ : i < M₂.F),
        M₁.lab ⟨i, hi₁⟩ = M₂.lab ⟨i, hi₂⟩ := by rintro _ _ rfl _ _ _; rfl
    have hF_eq : z.1 < (B_Z.relabelRendToCompassGhost origV R_ind).map.F := by
      rw [hR_map]; exact z.2
    obtain ⟨w, _, hzw⟩ := hR_lab ⟨z.1, hF_eq⟩
    rw [hlab_eq _ _ hR_map z.1 hF_eq z.2] at hzw
    cases hrz : R_ind.map.lab z with
    | none => simp [relabelRendToCompass, NodeMap.relabelNodes, hrz] at hzw
    | some v =>
      exact ⟨v, by simpa [compassInducedSociety, inducedGraph, subGraph, inducedOrigV, origV, G_del] using hRind.2.2.1 v ⟨z, hrz⟩, rfl⟩
  have horigV_lt : ∀ v < origV.length, origV.getD v 0 < G.n := by
    intro v hv
    have hmem : origV.getD v 0 ∈ origV := by rw [List.getD_eq_getElem _ _ hv]; exact List.getElem_mem hv
    exact (mem_subOrigV_iff (n := G.n) (P := markPred M_comp)).mp hmem |>.1
  have hcells_ok : ∀ c ∈ R_ind.cells, (∀ u ∈ c.ports, u < origV.length) ∧
      (∀ u ∈ c.verts, u < origV.length) ∧ (∀ e ∈ c.edges, e < origE.length) ∧ c.face < R_ind.map.F := by
    intro c hc
    have hcp := hRind.2.2.2.2.1 c hc
    have hce := hRind.2.2.2.2.2.2.2.1 c hc
    refine ⟨fun u hu => by simpa [compassInducedSociety, inducedGraph, subGraph, inducedOrigV, origV, G_del] using hcp.2.2.1 u (hcp.2.1 u hu),
      fun u hu => by simpa [compassInducedSociety, inducedGraph, subGraph, inducedOrigV, origV, G_del] using hcp.2.2.1 u hu,
      fun e he => by simpa [compassInducedSociety, inducedGraph, subGraph_m, inducedOrigE, origE, G_del] using (hce e he).1,
      hcp.2.2.2.1⟩
  have hR0_len : R0.cells.length = nC := List.length_map _
  have heToC : ∀ i : Fin R0.cells.length, ∀ e ∈ R0.cells[i].edges,
      (edgeToCellPrefix R0.cells origE.length nC).getD e 0 = i.1 := by
    intro i e he
    have hlt_all : ∀ c ∈ R0.cells, ∀ e' ∈ c.edges, e' < origE.length := by
      intro c hc e' he'
      rcases List.mem_map.mp hc with ⟨c0, hc0, rfl⟩
      exact (hcells_ok c0 hc0).2.2.1 e' he'
    have hdisj_all : ∀ i₁ i₂ : Fin R0.cells.length, i₁ ≠ i₂ → ∀ e',
        e' ∈ R0.cells[i₁].edges → e' ∉ R0.cells[i₂].edges := by
      intro i₁ i₂ hne e' he1 he2
      have hi₁ : i₁.1 < R_ind.cells.length := by change i₁.1 < nC; rw [← hR0_len]; exact i₁.2
      have hi₂ : i₂.1 < R_ind.cells.length := by change i₂.1 < nC; rw [← hR0_len]; exact i₂.2
      have h1 : e' ∈ (R_ind.cells[i₁.1]'hi₁).edges := by
        have he1' : e' ∈ (R0.cells[i₁.1]'i₁.2).edges := he1
        simpa only [R0, relabelRendToCompass, List.getElem_map] using he1'
      have h2 : e' ∈ (R_ind.cells[i₂.1]'hi₂).edges := by
        have he2' : e' ∈ (R0.cells[i₂.1]'i₂.2).edges := he2
        simpa only [R0, relabelRendToCompass, List.getElem_map] using he2'
      have he_lt := (hRind.2.2.2.2.2.2.2.1 _ (List.getElem_mem hi₁) e' h1).1
      obtain ⟨j, _, hj_uniq⟩ := hRind.2.2.2.2.2.2.2.2.1 e' he_lt
      have eq1 := hj_uniq ⟨i₁.1, hi₁⟩ h1
      have eq2 := hj_uniq ⟨i₂.1, hi₂⟩ h2
      exact hne (Fin.ext (by have := congrArg Fin.val (eq1.trans eq2.symm); exact this))
    exact edgeToCellPrefix_getD_eq hlt_all hdisj_all nC (by wr_omega) i.1 (by wr_omega) i.2 e he
  have hisN : ∀ v < G.n, (isNodeTablePrefix R0.map G.n R0.map.F).getD v 0 ≠ 0 ↔ R0.map.IsNode v := by
    intro v hv
    have hall : ∀ z : Fin R0.map.F, ∃ u < G.n, R0.map.lab z = some u := by
      intro z
      obtain ⟨u, hu, hzu⟩ := hlab_ind z
      exact ⟨origV.getD u 0, horigV_lt u hu, by simp [R0, relabelRendToCompass, NodeMap.relabelNodes, hzu]⟩
    rw [isNodeTablePrefix_spec R0.map G.n hall R0.map.F le_rfl v hv]
    exact ⟨fun ⟨z, _, hz⟩ => ⟨z, hz⟩, fun ⟨z, hz⟩ => ⟨z, z.2, hz⟩⟩
  obtain ⟨hRC_val, hi_core_lt, _⟩ :=
    lemma131_concrete_stage1 hG hσ W₀ a₀ hdisjZ hFT d
      hdQ hdr hdj hdh hdHV hdHE hdVV hdVE hdbt eToC
      (isNodeTablePrefix R0.map G.n R0.map.F)
      (by rw [hcomp_len]; exact edgeToCellPrefix_length _ _ _) heToC
      (isNodeTablePrefix_length _ _ _) hisN
  have hRC_val' : d.rInt + (σ + 7) < d.Q ∧ d.jInt + (2 * (σ + 7) + (σ + 7) % 2) < 2 * d.Q - 1 ∧
      0 < (d.gHE eIdx).length ∧ (d.gHV eIdx).length = (d.gHE eIdx).length + 1 ∧
      ∀ e ∈ d.gHE eIdx, e < gToComp.length ∧ gToComp.getD e 0 < origE.length := by
    refine ⟨hRC_val.1, hRC_val.2.1, hRC_val.2.2.1, hRC_val.2.2.2.1, fun e he => ?_⟩
    have h1 := hRC_val.2.2.2.2 e he
    rw [edgeToCellPrefix_length] at h1
    exact h1
  refine ⟨le_trans hoe_le_del hdel_le_m, hcomp_len.symm, hoe_lt, by wr_omega, hlab_ind, horigV_lt,
    hP_le, hV_le, hE_le, hcells_ok, by wr_omega, heToC, hisN, hRC_val', hR0_len ▸ hi_core_lt⟩

/-! ## 3. Stage-2 Coordinator `l131Stage2` -/

@[expose] public section

def l131Stage2ASpace (n m oeLen rLen : ℕ) : ℕ :=
  4 + 13 + l131RunPhase2ASpace n m oeLen rLen

def l131Stage2Space (n m oeLen rLen nC : ℕ) : ℕ :=
  l131Stage2ASpace n m oeLen rLen + l131RunPhase2BSpace nC rLen oeLen

/-- Run Stage 2A (`l131BuildWallDesc`, `l131RunPhase2A`) inside `pBuf`, writing `[pWD, pP2A, pP2B]`
at `pBuf + 0..2` and returning `pP2B`. -/
wram_def l131Stage2A (buildWDP p2AP : ℕ) (pIn, pW0, pCAHp, pOutTbl, pBuf) {
  Q := mem[pIn + 4]; s := mem[pIn + 2]
  h := s + s + s + s + s + s + 21
  pWD := pBuf + 4; pP2A := pBuf + 17
  tmp := buildWDP(pW0, pOutTbl, Q, h, pWD)
  pP2B := p2AP(pIn, pCAHp, pOutTbl, pP2A)
  mem[pBuf + 0] := pWD; mem[pBuf + 1] := pP2A; mem[pBuf + 2] := pP2B
  return pP2B
}

/-- Run Stage 2B (`l131RunPhase2B`) at `pP2B`, writing `pNext` to `pS2 + 3` and returning `pNext`.
-/
wram_def l131Stage2B (p2BP : ℕ) (pS2, pP2B) {
  pWD := mem[pS2 + 0]; pP2A := mem[pS2 + 1]; pP2 := pP2A + 21
  pNext := p2BP(pP2, pWD, pP2B)
  mem[pS2 + 3] := pNext
  return pNext
}

/-- Run Stage 2 (`l131Stage2A`, `l131Stage2B`) inside `pBuf`, writing `[pWD, pP2A, pP2B, pNext]`
at `pBuf + 0..3` and returning `pNext`. -/
wram_def l131Stage2 (s2AP s2BP : ℕ) (pIn, pW0, pCAHp, pOutTbl, pBuf) {
  pP2B := s2AP(pIn, pW0, pCAHp, pOutTbl, pBuf)
  pNext := s2BP(pBuf, pP2B)
  return pNext
}

structure L131Stage2Input where
  G : Graph
  hG : G.IsValid
  (p σ H : ℕ)
  hσ : 10 ≤ σ
  W₀ : Wall G (wallStateHeight p σ) (wallStateHeight p σ)
  Z : Finset ℕ
  a₀ : Fin (claim13AT p)
  hdisjZ : Disjoint (candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a₀).verts (Z : Set ℕ)
  s₀ : FlatRendSlot
  hFT : FlatTestResult
    ((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a₀).toDeleteVerts hdisjZ)
    s₀.M_comp s₀.B (some s₀.R)
  (zCnt : ℕ) (zList mz outTbl inW : List ℕ)
  (pG pZList pMz pIn pW0 pCAHp pOutTbl pBufCA pBuf : ℕ)
  (dOH dVH dOHE dHE dOV dVV dOVE dVE dBT : ℕ)

def L131Stage2Input.origV (u : L131Stage2Input) : List ℕ :=
  inducedOrigV (deleteVertsGraph u.G u.Z) u.s₀.M_comp

def L131Stage2Input.origE (u : L131Stage2Input) : List ℕ :=
  inducedOrigE (deleteVertsGraph u.G u.Z) u.s₀.M_comp

def L131Stage2Input.R0 (u : L131Stage2Input) : Rendition :=
  relabelRendToCompass u.origV u.s₀.R

def L131Stage2Input.d (u : L131Stage2Input) : WallDesc :=
  let Q := wallStateHeight u.p u.σ
  let h := 6 * u.σ + 21
  ⟨u.dOH, u.dVH, u.dOHE, u.dHE, u.dOV, u.dVV, u.dOVE, u.dVE, u.dBT,
   Q, claim13AR0 u.p h u.a₀.1 + 2, claim13AJ0 u.p h + 2, h,
   wallHorizVerts u.W₀, wallHorizEdges u.W₀, wallVertVerts u.W₀, wallVertEdges u.W₀,
   wallBranchTable u.W₀⟩

def L131Stage2Input.prepIn (u : L131Stage2Input) : L131Phase2PrepInput :=
  ⟨u.G, u.Z, u.zList, u.mz, u.origV, u.origE, u.zCnt, u.s₀.R,
   u.pG, u.pZList, u.pMz, u.s₀.outPtr, u.s₀.ovPtr, u.s₀.oePtr⟩

def L131Stage2Input.gToComp (u : L131Stage2Input) : List ℕ :=
  invEdgeTable u.G.m u.origE (delEdgeToG u.G u.Z) u.origE.length

def L131Stage2Input.eToC (u : L131Stage2Input) : List ℕ :=
  edgeToCellPrefix u.R0.cells u.origE.length u.s₀.R.cells.length

def L131Stage2Input.iCore (u : L131Stage2Input) : ℕ :=
  readCoreCellVal u.d u.σ u.gToComp u.eToC

def L131Stage2Input.M₀ (u : L131Stage2Input) : BaseMap :=
  ⟨u.R0.map, fun _ => false⟩

def L131Stage2Input.M_fin (u : L131Stage2Input) : NodeMap :=
  (diskRefineFold u.M₀ u.R0.cells u.iCore u.R0.cells.length).toNodeMap

/-- Bundled `G`, `Z`, and `pCAHp[0..2]` heap state preserved across all post-Claim-C.A stages. -/
def l131BaseGZAssn (u : L131Stage2Input) : Assn :=
  Assn.list u.pG u.G.encode * Assn.list u.pZList u.zList * Assn.list u.pMz u.mz *
  (u.pCAHp ↦ u.zCnt) * (u.pCAHp + 1 ↦ u.pZList) * (u.pCAHp + 2 ↦ u.pMz)

/-- Bundled Phase-2A metadata and table outputs surviving Stage 2. -/
def l131P2ASurvAssn (u : L131Stage2Input) : Assn :=
  let rLen := u.s₀.R.encode.length; let capF := 4 * rLen; let oeLen := u.origE.length
  let pP2A := u.pBuf + 17; let pPrep := pP2A + 33
  let pInZ := pPrep; let pCTG := pInZ + u.G.n + u.G.m; let pGTC := pCTG + oeLen
  let pT0 := pGTC + u.G.m; let pT1 := pT0 + capF; let pT2 := pT1 + capF
  let pLab := pT2 + capF; let pIsN := pLab + capF
  Assn.list pP2A u.prepIn.metaWords *
  Assn.list (pP2A + 11) (l131Phase2PrepPtrs u.G.n u.G.m oeLen rLen pPrep) *
  Assn.list (pP2A + 21) [u.s₀.outPtr, rLen, u.s₀.ovPtr, oeLen, u.σ, pGTC, pT0, pT1, pT2, pLab, pIsN, u.s₀.R.map.F] *
  Assn.list pInZ (markSliceFold u.zList 0 1 (List.replicate u.G.n 0) u.zCnt) *
  Assn.list pCTG (u.origE.map fun d => (delEdgeToG u.G u.Z).getD d 0) *
  Assn.list pGTC u.gToComp *
  Assn.list pIsN (isNodeTablePrefix u.R0.map u.G.n u.R0.map.F)

/-- Bundled Phase-2B unpacked-cell and refined-map outputs surviving Stage 2. -/
def l131P2BSurvAssn (u : L131Stage2Input) : Assn :=
  let rLen := u.s₀.R.encode.length; let capF := 4 * rLen
  let nC := u.s₀.R.cells.length; let oeLen := u.origE.length
  let pP2A := u.pBuf + 17; let pP2B := pP2A + l131RunPhase2ASpace u.G.n u.G.m oeLen rLen
  let pPrep := pP2A + 33
  let pInZ := pPrep; let pCTG := pInZ + u.G.n + u.G.m; let pGTC := pCTG + oeLen
  let pT0 := pGTC + u.G.m; let pT1 := pT0 + capF; let pT2 := pT1 + capF
  let pLab := pT2 + capF; let pIsN := pLab + capF
  let pRefBuf := pP2B + 20
  let pPO := pRefBuf; let pCF := pPO + (nC + 1) + rLen + (nC + 1) + rLen + (nC + 1) + rLen
  let pEC := pCF + nC; let pBase := pEC + oeLen; let pSh := pBase + nC
  Assn.list pP2B (l131Phase2RefinePtrs nC rLen oeLen pRefBuf) *
  Assn.list (pP2B + 12) [pIsN, pEC, pPO, pCF, pBase, pLab] *
  Assn.list (pP2B + 18) [u.iCore, u.M_fin.F] *
  l131P2BCellsAssn pRefBuf rLen oeLen u.R0 *
  Assn.list pBase (cBasePref u.M₀ u.R0.cells u.iCore u.R0.cells.length) *
  Assn.list pSh (cShrunkPref u.M₀ u.R0.cells u.iCore u.R0.cells.length) *
  l131MapPrefixAssn pT0 pT1 pT2 pLab u.M_fin

/-- Live heap state produced by Stage 2 (preserving `G.encode`, `Z` arrays, and `pCAHp[0..2]`). -/
def l131Stage2OutAssn (u : L131Stage2Input) : Assn :=
  let rLen := u.s₀.R.encode.length; let nC := u.s₀.R.cells.length; let oeLen := u.origE.length
  let pWD := u.pBuf + 4; let pP2A := u.pBuf + 17
  let pP2B := pP2A + l131RunPhase2ASpace u.G.n u.G.m oeLen rLen
  let pNext := pP2B + l131RunPhase2BSpace nC rLen oeLen
  l131BaseGZAssn u * u.d.assn pWD * Assn.list u.pBuf [pWD, pP2A, pP2B, pNext] *
  l131P2ASurvAssn u * l131P2BSurvAssn u

/-- Intermediate heap state between Stage 2A and Stage 2B. -/
def l131Stage2AMidAssn (u : L131Stage2Input) : Assn :=
  let rLen := u.s₀.R.encode.length; let capF := 4 * rLen; let oeLen := u.origE.length
  let pWD := u.pBuf + 4; let pP2A := u.pBuf + 17
  let pP2B := pP2A + l131RunPhase2ASpace u.G.n u.G.m oeLen rLen
  let pPrep := pP2A + 33
  let pInZ := pPrep; let pCTG := pInZ + u.G.n + u.G.m; let pGTC := pCTG + oeLen
  let pT0 := pGTC + u.G.m; let pT1 := pT0 + capF; let pT2 := pT1 + capF
  let pLab := pT2 + capF
  l131BaseGZAssn u * u.d.assn pWD *
  Assn.list u.pBuf [pWD, pP2A, pP2B] * Assn.free (u.pBuf + 3) 1 *
  l131P2ASurvAssn u *
  Assn.list u.s₀.outPtr u.s₀.R.encode * Assn.list u.s₀.ovPtr u.origV *
  l131MapTablesAssn pT0 pT1 pT2 pLab capF u.R0.map

def l131Stage2ASpec (w : ℕ) : Spec L131Stage2Input where
  pre := fun u args =>
    let Q := wallStateHeight u.p u.σ; let h := 6 * u.σ + 21
    let rLen := u.s₀.R.encode.length; let oeLen := u.origE.length
    ⌜args = [u.pIn, u.pW0, u.pCAHp, u.pOutTbl, u.pBuf] ∧ 1 < 2 ^ w ∧
      u.inW.length = 20 ∧ u.inW.getD 0 0 = u.pG ∧ u.inW.getD 2 0 = u.σ ∧ u.inW.getD 4 0 = Q ∧
      4 ≤ u.outTbl.length ∧
      u.outTbl.getD 1 0 = claim13AR0 u.p h u.a₀.1 + 2 ∧
      u.outTbl.getD 2 0 = claim13AJ0 u.p h + 2 ∧
      u.outTbl.getD 3 0 = u.s₀.slotPtr ∧
      u.zCnt ≤ u.zList.length ∧ (∀ t < u.zCnt, u.zList.getD t 0 < u.G.n) ∧
      u.mz.length = u.G.n ∧ (∀ v < u.G.n, u.mz.getD v 0 ≠ 0 ↔ v ∈ u.Z) ∧
      u.d.Fits w ∧
      u.pIn + 20 < 2 ^ w ∧ u.pW0 + 10 < 2 ^ w ∧ u.pCAHp + 5 < 2 ^ w ∧
      u.pOutTbl + u.outTbl.length < 2 ^ w ∧
      u.s₀.slotPtr + 7 < 2 ^ w ∧ u.s₀.outPtr + rLen < 2 ^ w ∧
      u.s₀.ovPtr + u.origV.length < 2 ^ w ∧ u.s₀.oePtr + oeLen < 2 ^ w ∧
      u.pG + u.G.encode.length < 2 ^ w ∧ u.pZList + u.zList.length < 2 ^ w ∧ u.pMz + u.G.n < 2 ^ w ∧
      u.pBuf + l131Stage2ASpace u.G.n u.G.m oeLen rLen < 2 ^ w⌝ *
    Assn.list u.pIn u.inW *
    Assn.list u.pW0 [u.dOH, u.dVH, u.dOHE, u.dHE, u.dOV, u.dVV, u.dOVE, u.dVE, u.dBT, u.pBufCA] *
    Assn.list u.pOutTbl u.outTbl *
    Assn.list u.pG u.G.encode * Assn.list u.pZList u.zList * Assn.list u.pMz u.mz *
    (u.pCAHp ↦ u.zCnt) * (u.pCAHp + 1 ↦ u.pZList) * (u.pCAHp + 2 ↦ u.pMz) *
    wallReadAssn u.dOH u.dVH u.dOHE u.dHE u.dOV u.dVV u.dOVE u.dVE u.dBT Q
      (wallHorizVerts u.W₀) (wallHorizEdges u.W₀) (wallVertVerts u.W₀) (wallVertEdges u.W₀)
      (wallBranchTable u.W₀) *
    flatRenditionAssn (deleteVertsGraph u.G u.Z) u.s₀ *
    Assn.free u.pBuf (l131Stage2ASpace u.G.n u.G.m oeLen rLen)
  post := fun u args ret =>
    let rLen := u.s₀.R.encode.length; let oeLen := u.origE.length
    ⌜args = [u.pIn, u.pW0, u.pCAHp, u.pOutTbl, u.pBuf] ∧
      ret = u.pBuf + l131Stage2ASpace u.G.n u.G.m oeLen rLen⌝ *
    l131Stage2AMidAssn u

def l131Stage2BSpec (w : ℕ) : Spec L131Stage2Input where
  pre := fun u args =>
    let rLen := u.s₀.R.encode.length; let nC := u.s₀.R.cells.length; let oeLen := u.origE.length
    let pP2B := u.pBuf + l131Stage2ASpace u.G.n u.G.m oeLen rLen
    ⌜args = [u.pBuf, pP2B] ∧ u.d.Fits w ∧
      u.s₀.outPtr + rLen < 2 ^ w ∧ u.s₀.ovPtr + u.origV.length < 2 ^ w ∧
      u.pBuf + l131Stage2Space u.G.n u.G.m oeLen rLen nC < 2 ^ w⌝ *
    l131Stage2AMidAssn u *
    Assn.free pP2B (l131RunPhase2BSpace nC rLen oeLen)
  post := fun u args ret =>
    let rLen := u.s₀.R.encode.length; let nC := u.s₀.R.cells.length; let oeLen := u.origE.length
    let pP2B := u.pBuf + l131Stage2ASpace u.G.n u.G.m oeLen rLen
    ⌜args = [u.pBuf, pP2B] ∧ ret = u.pBuf + l131Stage2Space u.G.n u.G.m oeLen rLen nC⌝ *
    l131Stage2OutAssn u

def l131Stage2Spec (w : ℕ) : Spec L131Stage2Input where
  pre := fun u args =>
    let Q := wallStateHeight u.p u.σ; let h := 6 * u.σ + 21
    let rLen := u.s₀.R.encode.length; let nC := u.s₀.R.cells.length; let oeLen := u.origE.length
    ⌜args = [u.pIn, u.pW0, u.pCAHp, u.pOutTbl, u.pBuf] ∧ 1 < 2 ^ w ∧
      u.inW.length = 20 ∧ u.inW.getD 0 0 = u.pG ∧ u.inW.getD 2 0 = u.σ ∧ u.inW.getD 4 0 = Q ∧
      4 ≤ u.outTbl.length ∧
      u.outTbl.getD 1 0 = claim13AR0 u.p h u.a₀.1 + 2 ∧
      u.outTbl.getD 2 0 = claim13AJ0 u.p h + 2 ∧
      u.outTbl.getD 3 0 = u.s₀.slotPtr ∧
      u.zCnt ≤ u.zList.length ∧ (∀ t < u.zCnt, u.zList.getD t 0 < u.G.n) ∧
      u.mz.length = u.G.n ∧ (∀ v < u.G.n, u.mz.getD v 0 ≠ 0 ↔ v ∈ u.Z) ∧
      u.d.Fits w ∧
      u.pIn + 20 < 2 ^ w ∧ u.pW0 + 10 < 2 ^ w ∧ u.pCAHp + 5 < 2 ^ w ∧
      u.pOutTbl + u.outTbl.length < 2 ^ w ∧
      u.s₀.slotPtr + 7 < 2 ^ w ∧ u.s₀.outPtr + rLen < 2 ^ w ∧
      u.s₀.ovPtr + u.origV.length < 2 ^ w ∧ u.s₀.oePtr + oeLen < 2 ^ w ∧
      u.pG + u.G.encode.length < 2 ^ w ∧ u.pZList + u.zList.length < 2 ^ w ∧ u.pMz + u.G.n < 2 ^ w ∧
      u.pBuf + l131Stage2Space u.G.n u.G.m oeLen rLen nC < 2 ^ w⌝ *
    Assn.list u.pIn u.inW *
    Assn.list u.pW0 [u.dOH, u.dVH, u.dOHE, u.dHE, u.dOV, u.dVV, u.dOVE, u.dVE, u.dBT, u.pBufCA] *
    Assn.list u.pOutTbl u.outTbl *
    Assn.list u.pG u.G.encode * Assn.list u.pZList u.zList * Assn.list u.pMz u.mz *
    (u.pCAHp ↦ u.zCnt) * (u.pCAHp + 1 ↦ u.pZList) * (u.pCAHp + 2 ↦ u.pMz) *
    wallReadAssn u.dOH u.dVH u.dOHE u.dHE u.dOV u.dVV u.dOVE u.dVE u.dBT Q
      (wallHorizVerts u.W₀) (wallHorizEdges u.W₀) (wallVertVerts u.W₀) (wallVertEdges u.W₀)
      (wallBranchTable u.W₀) *
    flatRenditionAssn (deleteVertsGraph u.G u.Z) u.s₀ *
    Assn.free u.pBuf (l131Stage2Space u.G.n u.G.m oeLen rLen nC)
  post := fun u args ret =>
    let rLen := u.s₀.R.encode.length; let nC := u.s₀.R.cells.length; let oeLen := u.origE.length
    ⌜args = [u.pIn, u.pW0, u.pCAHp, u.pOutTbl, u.pBuf] ∧
      ret = u.pBuf + l131Stage2Space u.G.n u.G.m oeLen rLen nC⌝ *
    l131Stage2OutAssn u

def l131Stage2ACost (zCnt m oeLen f0 : ℕ) : ℕ :=
  240 + l131RunPhase2ACost zCnt m oeLen f0 + 200

def l131Stage2BCost (rLen nC : ℕ) : ℕ :=
  l131RunPhase2BCost rLen nC + 200

def l131Stage2Cost (zCnt m oeLen f0 rLen nC : ℕ) : ℕ :=
  l131Stage2ACost zCnt m oeLen f0 + l131Stage2BCost rLen nC + 100

end

private structure Box (P : Prop) : Prop where
  val : P

public lemma c1_sep_drop (R : Assn) [hR : Affine R] : R ≤ 1 * Assn.gc := by
  rw [one_mul]; exact hR.noDebt.le_gc

public lemma c1_sep_drop_right (A B : Assn) [hB : Affine B] : A * B ≤ A * Assn.gc :=
  Assn.mul_le_mul_gc hB.noDebt

private lemma flatRenditionAssn_unpack (G_del : Graph) (s : FlatRendSlot) :
    flatRenditionAssn G_del s ≤
      ((s.slotPtr + 1 ↦ s.outPtr) * (s.slotPtr + 2 ↦ s.R.encode.length) *
      (s.slotPtr + 3 ↦ s.ovPtr) * (s.slotPtr + 5 ↦ s.oePtr) *
      (s.slotPtr + 6 ↦ (inducedOrigE G_del s.M_comp).length) *
      Assn.list s.ovPtr (inducedOrigV G_del s.M_comp) *
      Assn.list s.oePtr (inducedOrigE G_del s.M_comp) *
      Assn.list s.outPtr s.R.encode) * Assn.gc := by
  have hd : diskWords (some s.R) = s.R.encode := rfl
  have heq : flatRenditionAssn G_del s =
      ((s.slotPtr + 1 ↦ s.outPtr) * (s.slotPtr + 2 ↦ s.R.encode.length) *
      (s.slotPtr + 3 ↦ s.ovPtr) * (s.slotPtr + 5 ↦ s.oePtr) *
      (s.slotPtr + 6 ↦ (inducedOrigE G_del s.M_comp).length) *
      Assn.list s.ovPtr (inducedOrigV G_del s.M_comp) *
      Assn.list s.oePtr (inducedOrigE G_del s.M_comp) *
      Assn.list s.outPtr s.R.encode) *
      ((s.slotPtr ↦ 1) * (s.slotPtr + 4 ↦ (inducedOrigV G_del s.M_comp).length) *
       Assn.block (s.slotPtr + 7) (s.ovPtr - (s.slotPtr + 7)) *
       Assn.block (s.ovPtr + (inducedOrigV G_del s.M_comp).length)
         (s.oePtr - (s.ovPtr + (inducedOrigV G_del s.M_comp).length)) *
       Assn.block (s.oePtr + (inducedOrigE G_del s.M_comp).length)
         (s.outPtr - (s.oePtr + (inducedOrigE G_del s.M_comp).length)) *
       Assn.block (s.outPtr + s.R.encode.length)
         (s.endPtr - (s.outPtr + s.R.encode.length))) := by
    unfold flatRenditionAssn; rw [hd]; ac_rfl
  rw [heq]; exact c1_sep_drop_right _ _

public theorem l131Stage2A_meets {w : ℕ} {p : Program} {f buildWDP p2AP : ℕ}
    (hp : p.procs[f]? = some (l131Stage2A buildWDP p2AP))
    (hWD : Meets w p buildWDP ((l131BuildWallDescSpec w).withCost fun _ _ => 240))
    (h2A : Meets w p p2AP ((l131RunPhase2ASpec w).withCost fun u _ =>
      l131RunPhase2ACost u.prep.zCnt u.prep.G.m u.prep.origE.length u.prep.R_ind.map.F)) :
    Meets w p f ((l131Stage2ASpec w).withCost fun u _ =>
      l131Stage2ACost u.zCnt u.G.m u.origE.length u.s₀.R.map.F) := by
  sep_enter u with hw1 hinL hin0 hin2 hin4 hotL hot1 hot2 hot3 hzLe hzLt hmzL hmzIff hdFits
    hpIn hpW0 hpCA hpOT hpSl hpOut hpOV hpOE hpG hpZ hpMz hpBuf
  apply e2_hide_post; intro Q' hQ'
  wr_set Q := wallStateHeight u.p u.σ; wr_set h := 6 * u.σ + 21
  wr_set rLen := u.s₀.R.encode.length; wr_set capF := 4 * rLen; wr_set oeLen := u.origE.length
  wr_set pWD := u.pBuf + 4; wr_set pP2A := u.pBuf + 17
  wr_set pP2B := pP2A + l131RunPhase2ASpace u.G.n u.G.m oeLen rLen
  wr_set pP2 := pP2A + 21; wr_set pPrep := pP2A + 33
  wr_set pInZ := pPrep; wr_set pCTG := pInZ + u.G.n + u.G.m; wr_set pGTC := pCTG + oeLen
  wr_set pT0 := pGTC + u.G.m; wr_set pT1 := pT0 + capF; wr_set pT2 := pT1 + capF
  wr_set pLab := pT2 + capF; wr_set pIsN := pLab + capF
  obtain ⟨_, _, hoe_lt, hF_le4, hlab_ind, horigV_lt, _, _, _, _, _, _, _, _, _⟩ :=
    l131Stage2_slot0_facts u.hG u.hσ u.W₀ u.a₀ u.hdisjZ u.hFT u.d
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hin2' : u.inW[2]'(by wr_omega) = u.σ := by rw [← List.getD_eq_getElem]; exact hin2
  have hin4' : u.inW[4]'(by wr_omega) = Q := by rw [← List.getD_eq_getElem]; exact hin4
  have hQ_lt : Q < 2 ^ w := by
    have h1 : 2 ≤ Q := hdFits.1
    have h2 : u.d.pBT + Q * (2 * Q) < 2 ^ w := hdFits.2.2.2.2.2.2.2.2.2.2.2
    have hq : Q ≤ Q * (2 * Q) := Nat.le_mul_of_pos_right Q (by wr_omega)
    wr_omega
  have hh_lt : h < 2 ^ w := by have h1 : 4 * h + 4 < 2 ^ w := hdFits.2.2.1; wr_omega
  have hsig_lt : u.σ < 2 ^ w := by dsimp only [h] at hh_lt; wr_omega
  have hpWD_lt : pWD + 13 < 2 ^ w := by dsimp only [pWD, l131Stage2ASpace] at hpBuf ⊢; wr_omega
  have hp2A_lt : pP2A + l131RunPhase2ASpace u.G.n u.G.m oeLen rLen < 2 ^ w := by
    dsimp only [pP2A, l131Stage2ASpace] at hpBuf ⊢; wr_omega
  have hpBuf3_lt : u.pBuf + 3 < 2 ^ w := by dsimp only [l131Stage2ASpace] at hpBuf; wr_omega
  have hp17_lt : u.pBuf + 17 < 2 ^ w := by dsimp only [pP2A] at hp2A_lt; wr_omega
  have h1H : Box (4 ≤ u.outTbl.length ∧ u.outTbl.getD 1 0 = u.d.rInt ∧ u.outTbl.getD 2 0 = u.d.jInt ∧
      u.d.Q < 2 ^ w ∧ u.d.h < 2 ^ w ∧ u.pW0 + 10 < 2 ^ w ∧
      u.pOutTbl + u.outTbl.length < 2 ^ w ∧ pWD + 13 < 2 ^ w) :=
    ⟨⟨hotL, hot1, hot2, hQ_lt, hh_lt, hpW0, hpOT, hpWD_lt⟩⟩
  have h2AP : Box (u.prepIn.G.IsValid ∧
      (∀ t < u.prepIn.zCnt, u.prepIn.zList.getD t 0 < u.prepIn.G.n) ∧
      (∀ v < u.prepIn.G.n, u.prepIn.mz.getD v 0 ≠ 0 ↔ v ∈ u.prepIn.Z) ∧
      (∀ j < u.prepIn.origE.length, u.prepIn.origE.getD j 0 < (delEdgeToG u.prepIn.G u.prepIn.Z).length ∧
        (delEdgeToG u.prepIn.G u.prepIn.Z).getD (u.prepIn.origE.getD j 0) 0 < u.prepIn.G.m) ∧
      (∀ z : Fin u.prepIn.R_ind.map.F, ∃ v < u.prepIn.origV.length, u.prepIn.R_ind.map.lab z = some v) ∧
      (∀ v < u.prepIn.origV.length, u.prepIn.origV.getD v 0 < u.prepIn.G.n)) :=
    ⟨⟨u.hG, hzLt, hmzIff, hoe_lt, hlab_ind, horigV_lt⟩⟩
  have h2AA : Box (1 < 2 ^ w ∧
      u.inW.length = 20 ∧ u.inW.getD 0 0 = u.prepIn.pG ∧ u.inW.getD 2 0 = u.σ ∧ u.σ < 2 ^ w ∧
      4 ≤ u.outTbl.length ∧ u.outTbl.getD 3 0 = u.s₀.slotPtr ∧
      u.prepIn.zCnt ≤ u.prepIn.zList.length ∧ u.prepIn.mz.length = u.prepIn.G.n ∧
      u.prepIn.R_ind.map.F ≤ 4 * u.prepIn.R_ind.encode.length ∧
      u.pIn + 20 < 2 ^ w ∧ u.pCAHp + 5 < 2 ^ w ∧ u.pOutTbl + u.outTbl.length < 2 ^ w ∧
      u.s₀.slotPtr + 7 < 2 ^ w ∧
      pP2A + l131RunPhase2ASpace u.prepIn.G.n u.prepIn.G.m u.prepIn.origE.length u.prepIn.R_ind.encode.length < 2 ^ w ∧
      u.prepIn.pG + u.prepIn.G.encode.length < 2 ^ w ∧
      u.prepIn.pZList + u.prepIn.zList.length < 2 ^ w ∧
      u.prepIn.pMz + u.prepIn.G.n < 2 ^ w ∧
      u.prepIn.pOE + u.prepIn.origE.length < 2 ^ w ∧
      u.prepIn.pR + u.prepIn.R_ind.encode.length < 2 ^ w ∧
      u.prepIn.pOV + u.prepIn.origV.length < 2 ^ w) :=
    ⟨⟨hw1, hinL, hin0, hin2, hsig_lt, hotL, hot3, hzLe, hmzL, hF_le4,
      hpIn, hpCA, hpOT, hpSl, hp2A_lt, hpG, hpZ, hpMz, hpOE, hpOut, hpOV⟩⟩
  have hRetH : Box (u.pBuf + 3 < 2 ^ w ∧ pWD < 2 ^ w ∧ pP2A < 2 ^ w ∧ pP2B < 2 ^ w) :=
    ⟨⟨hpBuf3_lt, by dsimp only [pWD] at hpWD_lt ⊢; wr_omega, by dsimp only [pP2A] at hp2A_lt ⊢; wr_omega,
      by dsimp only [pP2B] at hp2A_lt ⊢; wr_omega⟩⟩
  have hTop : u.pIn + 20 < 2 ^ w ∧ h < 2 ^ w ∧ u.pBuf + 17 < 2 ^ w := ⟨hpIn, hh_lt, hp17_lt⟩
  clear hw1 hin0 hin2 hin4 hotL hot1 hot2 hot3 hzLe hzLt hmzL hmzIff hdFits
    hpIn hpW0 hpCA hpOT hpSl hpOut hpOV hpOE hpG hpZ hpMz hpBuf
    hpWD_lt hp2A_lt hpBuf3_lt hp17_lt hoe_lt hF_le4 hlab_ind horigV_lt hQ_lt hh_lt hsig_lt
  sep_apply (show Assn.free u.pBuf (l131Stage2ASpace u.G.n u.G.m oeLen rLen) =
      Assn.free u.pBuf 3 * Assn.free (u.pBuf + 3) 1 * Assn.free pWD 13 *
      Assn.free pP2A (l131RunPhase2ASpace u.G.n u.G.m oeLen rLen) by
    rw [show l131Stage2ASpace u.G.n u.G.m oeLen rLen =
        3 + (1 + (13 + l131RunPhase2ASpace u.G.n u.G.m oeLen rLen)) by
      dsimp only [l131Stage2ASpace]; wr_omega]
    simp only [free_split_e2, mul_assoc]
    have h1 : u.pBuf + 3 + 1 = pWD := by wr_omega
    have h2 : pWD + 13 = pP2A := by wr_omega
    simp only [h1, h2])
  sep_step; subst Q_1; rw [hin4']
  sep_step; subst s; rw [hin2']
  clear hin2' hin4' hinL
  sep_step; subst h_1
  rw [show u.σ + u.σ + u.σ + u.σ + u.σ + u.σ + 21 = h by dsimp only [h]; wr_omega]
  sep_step; subst pWD_1
  sep_step; subst pP2A_1
  clear hTop
  have h1 := h1H.val
  clear h1H
  sep_step from (u.d, u.pBufCA, u.outTbl, u.pW0, u.pOutTbl, pWD)
  clear h1
  sep_apply (c1_sep_drop (Assn.list u.pW0 [u.dOH, u.dVH, u.dOHE, u.dHE, u.dOV, u.dVV, u.dOVE, u.dVE, u.dBT, u.pBufCA]))
  sep_apply (show Assn.list pWD u.d.words *
      wallReadAssn u.dOH u.dVH u.dOHE u.dHE u.dOV u.dVV u.dOVE u.dVE u.dBT Q
        (wallHorizVerts u.W₀) (wallHorizEdges u.W₀) (wallVertVerts u.W₀) (wallVertEdges u.W₀)
        (wallBranchTable u.W₀) = u.d.assn pWD from rfl)
  sep_apply (flatRenditionAssn_unpack (deleteVertsGraph u.G u.Z) u.s₀)
  sep_apply (show
      (u.pCAHp ↦ u.zCnt) * (u.pCAHp + 1 ↦ u.pZList) * (u.pCAHp + 2 ↦ u.pMz) *
      (u.s₀.slotPtr + 1 ↦ u.s₀.outPtr) * (u.s₀.slotPtr + 2 ↦ rLen) *
      (u.s₀.slotPtr + 3 ↦ u.s₀.ovPtr) * (u.s₀.slotPtr + 5 ↦ u.s₀.oePtr) *
      (u.s₀.slotPtr + 6 ↦ (inducedOrigE (deleteVertsGraph u.G u.Z) u.s₀.M_comp).length) =
      l131P2SlotAssn u.pCAHp u.s₀.slotPtr u.prepIn from rfl)
  sep_apply (show
      Assn.list u.pG u.G.encode * Assn.list u.pZList u.zList * Assn.list u.pMz u.mz *
      Assn.list u.s₀.oePtr (inducedOrigE (deleteVertsGraph u.G u.Z) u.s₀.M_comp) *
      Assn.list u.s₀.outPtr u.s₀.R.encode *
      Assn.list u.s₀.ovPtr (inducedOrigV (deleteVertsGraph u.G u.Z) u.s₀.M_comp) =
      l131P2ReadAssn u.prepIn from rfl)
  sep_apply (show Assn.free pP2A (l131RunPhase2ASpace u.G.n u.G.m oeLen rLen) =
      Assn.free pP2A (l131RunPhase2ASpace u.prepIn.G.n u.prepIn.G.m
        u.prepIn.origE.length u.prepIn.R_ind.encode.length) from rfl)
  have hG_valid : u.prepIn.G.IsValid := u.hG
  have hp2a2 := h2AP.val.2.1; have hp2a3 := h2AP.val.2.2.1
  have hp2a4 := h2AP.val.2.2.2.1; have hp2a5 := h2AP.val.2.2.2.2.1; have hp2a6 := h2AP.val.2.2.2.2.2
  have h2A := h2AA.val
  clear h2AP h2AA
  sep_step from (⟨u.prepIn, u.σ, u.inW, u.outTbl, u.pIn, u.pCAHp, u.pOutTbl, u.s₀.slotPtr, pP2A⟩ : L131RunPhase2AInput)
  (try subst pP2B_1)
  rw [show pP2A + l131RunPhase2ASpace u.prepIn.G.n u.prepIn.G.m u.prepIn.origE.length u.prepIn.R_ind.encode.length = pP2B from rfl]
  clear hG_valid hp2a2 hp2a3 hp2a4 hp2a5 hp2a6 h2A
  sep_apply (c1_sep_drop (Assn.list u.pIn u.inW))
  sep_apply (c1_sep_drop (Assn.list u.pOutTbl u.outTbl))
  sep_apply (show l131P2SlotAssn u.pCAHp u.s₀.slotPtr u.prepIn ≤
      ((u.pCAHp ↦ u.zCnt) * (u.pCAHp + 1 ↦ u.pZList) * (u.pCAHp + 2 ↦ u.pMz)) * Assn.gc by
    have heq : l131P2SlotAssn u.pCAHp u.s₀.slotPtr u.prepIn =
        ((u.pCAHp ↦ u.zCnt) * (u.pCAHp + 1 ↦ u.pZList) * (u.pCAHp + 2 ↦ u.pMz)) *
        ((u.s₀.slotPtr + 1 ↦ u.s₀.outPtr) * (u.s₀.slotPtr + 2 ↦ rLen) *
         (u.s₀.slotPtr + 3 ↦ u.s₀.ovPtr) * (u.s₀.slotPtr + 5 ↦ u.s₀.oePtr) *
         (u.s₀.slotPtr + 6 ↦ oeLen)) := by
      unfold l131P2SlotAssn; dsimp only [L131Stage2Input.prepIn, rLen, oeLen]; ac_rfl
    rw [heq]; exact c1_sep_drop_right _ _)
  sep_apply (show l131P2ReadAssn u.prepIn ≤
      (Assn.list u.pG u.G.encode * Assn.list u.pZList u.zList * Assn.list u.pMz u.mz *
       Assn.list u.s₀.outPtr u.s₀.R.encode * Assn.list u.s₀.ovPtr u.origV) * Assn.gc by
    have heq : l131P2ReadAssn u.prepIn =
        (Assn.list u.pG u.G.encode * Assn.list u.pZList u.zList * Assn.list u.pMz u.mz *
         Assn.list u.s₀.outPtr u.s₀.R.encode * Assn.list u.s₀.ovPtr u.origV) *
        Assn.list u.s₀.oePtr u.origE := by
      unfold l131P2ReadAssn; dsimp only [L131Stage2Input.prepIn]; ac_rfl
    rw [heq]; exact c1_sep_drop_right _ _)
  sep_apply (show Assn.list u.pG u.G.encode * Assn.list u.pZList u.zList * Assn.list u.pMz u.mz *
      (u.pCAHp ↦ u.zCnt) * (u.pCAHp + 1 ↦ u.pZList) * (u.pCAHp + 2 ↦ u.pMz) = l131BaseGZAssn u from rfl)
  sep_apply (show
      let s := u.prepIn
      let rL := s.R_ind.encode.length; let cF := 4 * rL
      let R0p := relabelRendToCompass s.origV s.R_ind
      let dTG := delEdgeToG s.G s.Z
      let pPr := pP2A + 33
      let pIZ := pPr; let pCG := pIZ + s.G.n + s.G.m; let pGC := pCG + s.origE.length
      let p0 := pGC + s.G.m; let p1 := p0 + cF; let p2 := p1 + cF
      let pL := p2 + cF; let pIN := pL + cF
      Assn.list pP2A s.metaWords *
      Assn.list (pP2A + 11) (l131Phase2PrepPtrs s.G.n s.G.m s.origE.length rL pPr) *
      Assn.list (pP2A + 21) [s.pR, rL, s.pOV, s.origE.length, u.σ, pGC, p0, p1, p2, pL, pIN, s.R_ind.map.F] *
      Assn.list pIZ (markSliceFold s.zList 0 1 (List.replicate s.G.n 0) s.zCnt) *
      Assn.list pCG (s.origE.map fun d => dTG.getD d 0) *
      Assn.list pGC (invEdgeTable s.G.m s.origE dTG s.origE.length) *
      l131MapTablesAssn p0 p1 p2 pL cF R0p.map *
      Assn.list pIN (isNodeTablePrefix R0p.map s.G.n R0p.map.F) =
      l131P2ASurvAssn u * l131MapTablesAssn pT0 pT1 pT2 pLab capF u.R0.map by
    unfold l131P2ASurvAssn; dsimp only [L131Stage2Input.prepIn, L131Stage2Input.R0, L131Stage2Input.gToComp,
      pP2A, pPrep, pInZ, pCTG, pGTC, pT0, pT1, pT2, pLab, pIsN, rLen, capF, oeLen]; ac_rfl)
  sep_apply (show Assn.free u.pBuf 3 = Assn.list u.pBuf (List.replicate 3 0) from rfl)
  have hRet : u.pBuf + 3 < 2 ^ w ∧ pWD < 2 ^ w ∧ pP2A < 2 ^ w ∧ pP2B < 2 ^ w := hRetH.val
  clear hRetH
  sep_step; sep_step; sep_step
  clear hRet
  sep_apply (show l131BaseGZAssn u * u.d.assn pWD * Assn.list u.pBuf [pWD, pP2A, pP2B] *
      Assn.free (u.pBuf + 3) 1 * l131P2ASurvAssn u *
      Assn.list u.s₀.outPtr u.s₀.R.encode * Assn.list u.s₀.ovPtr u.origV *
      l131MapTablesAssn pT0 pT1 pT2 pLab capF u.R0.map = l131Stage2AMidAssn u from rfl)
  have hcost : l131Stage2ACost u.zCnt u.G.m oeLen u.s₀.R.map.F ≥
      240 + l131RunPhase2ACost u.prepIn.zCnt u.prepIn.G.m u.prepIn.origE.length u.prepIn.R_ind.map.F + 160 := by
    dsimp only [l131Stage2ACost, L131Stage2Input.prepIn, oeLen]; wr_omega
  subst hQ'
  sep_step
  · dsimp only [pP2B, pP2A, l131Stage2ASpace, oeLen, rLen]; wr_omega

private def l131P2AFrameAssn (u : L131Stage2Input) : Assn :=
  let rLen := u.s₀.R.encode.length; let capF := 4 * rLen; let oeLen := u.origE.length
  let pP2A := u.pBuf + 17; let pPrep := pP2A + 33
  let pInZ := pPrep; let pCTG := pInZ + u.G.n + u.G.m; let pGTC := pCTG + oeLen
  let pT0 := pGTC + u.G.m; let pT1 := pT0 + capF; let pT2 := pT1 + capF
  let pLab := pT2 + capF; let pIsN := pLab + capF
  Assn.list pP2A u.prepIn.metaWords *
  Assn.list (pP2A + 11) (l131Phase2PrepPtrs u.G.n u.G.m oeLen rLen pPrep) *
  Assn.list pInZ (markSliceFold u.zList 0 1 (List.replicate u.G.n 0) u.zCnt) *
  Assn.list pCTG (u.origE.map fun d => (delEdgeToG u.G u.Z).getD d 0) *
  Assn.list pIsN (isNodeTablePrefix u.R0.map u.G.n u.R0.map.F)

private lemma l131MapTables_le_prefix (pT0 pT1 pT2 pLab capF : ℕ) (M : NodeMap) :
    l131MapTablesAssn pT0 pT1 pT2 pLab capF M ≤ l131MapPrefixAssn pT0 pT1 pT2 pLab M * Assn.gc := by
  have heq : l131MapTablesAssn pT0 pT1 pT2 pLab capF M =
      l131MapPrefixAssn pT0 pT1 pT2 pLab M * l131MapTailAssn pT0 pT1 pT2 pLab capF M := by
    unfold l131MapTablesAssn l131MapPrefixAssn l131MapTailAssn; ac_rfl
  rw [heq]; exact c1_sep_drop_right _ _

private lemma l131Stage2B_core {w : ℕ} {p : Program} {p2BP : ℕ}
    (h2B : Meets w p p2BP ((l131RunPhase2BSpec w).withCost fun (s, _, _) _ =>
      l131RunPhase2BCost s.R_ind.encode.length s.R_ind.cells.length))
    (s : L131Phase2RefineInput) (pBuf pP2A pP2B pP2 : ℕ) (F : Assn)
    (hpP2_eq : pP2 = pP2A + 21)
    (hFits : s.d.Fits w) (hpWD : s.pWD + 13 < 2 ^ w)
    (hP : start (fun i => ((relabelRendToCompass s.origV s.R_ind).cells.getD i emptyCell).ports) s.R_ind.cells.length ≤ s.R_ind.encode.length)
    (hV : start (fun i => ((relabelRendToCompass s.origV s.R_ind).cells.getD i emptyCell).verts) s.R_ind.cells.length ≤ s.R_ind.encode.length)
    (hE : start (fun i => ((relabelRendToCompass s.origV s.R_ind).cells.getD i emptyCell).edges) s.R_ind.cells.length ≤ s.R_ind.encode.length)
    (hcells : ∀ c ∈ s.R_ind.cells, (∀ u₁ ∈ c.ports, u₁ < s.origV.length) ∧
      (∀ u₁ ∈ c.verts, u₁ < s.origV.length) ∧ (∀ e ∈ c.edges, e < s.oeLen) ∧ c.face < s.R_ind.map.F)
    (hF12 : s.R_ind.map.F + 12 * s.R_ind.cells.length ≤ 4 * s.R_ind.encode.length)
    (hr1 : s.d.rInt + (s.sigma + 7) < s.d.Q)
    (hr2 : s.d.jInt + (2 * (s.sigma + 7) + (s.sigma + 7) % 2) < 2 * s.d.Q - 1)
    (hr3 : 0 < (s.d.gHE (readCoreEdgeIdx s.d s.sigma)).length)
    (hr4 : (s.d.gHV (readCoreEdgeIdx s.d s.sigma)).length = (s.d.gHE (readCoreEdgeIdx s.d s.sigma)).length + 1)
    (hr5 : ∀ e ∈ s.d.gHE (readCoreEdgeIdx s.d s.sigma), e < s.gToComp.length ∧ s.gToComp.getD e 0 < s.oeLen)
    (hiCore : readCoreCellVal s.d s.sigma s.gToComp
      (edgeToCellPrefix (relabelRendToCompass s.origV s.R_ind).cells s.oeLen s.R_ind.cells.length) < 2 ^ w)
    (hpBuf4 : pBuf + 4 < 2 ^ w) (hpP2 : pP2 + 12 < 2 ^ w)
    (hpP2B : pP2B + l131RunPhase2BSpace s.R_ind.cells.length s.R_ind.encode.length s.oeLen < 2 ^ w)
    (hpR : s.pR + s.R_ind.encode.length < 2 ^ w) (hpOV : s.pOV + s.origV.length < 2 ^ w)
    (hpGTC : s.pGTC + s.gToComp.length < 2 ^ w)
    (hpT0 : s.pT0 + 4 * s.R_ind.encode.length < 2 ^ w) (hpT1 : s.pT1 + 4 * s.R_ind.encode.length < 2 ^ w)
    (hpT2 : s.pT2 + 4 * s.R_ind.encode.length < 2 ^ w) (hpLab : s.pLab + 4 * s.R_ind.encode.length < 2 ^ w) :
    let rLen := s.R_ind.encode.length; let capF := 4 * rLen
    let R0 := relabelRendToCompass s.origV s.R_ind; let nC := s.R_ind.cells.length
    let eToC := edgeToCellPrefix R0.cells s.oeLen nC
    let iCore := readCoreCellVal s.d s.sigma s.gToComp eToC
    let M₀ : BaseMap := ⟨R0.map, fun _ => false⟩
    let Mf := diskRefineFold M₀ R0.cells iCore R0.cells.length
    let pRefBuf := pP2B + 20
    let pPO := pRefBuf; let pCF := pPO + (nC + 1) + rLen + (nC + 1) + rLen + (nC + 1) + rLen
    let pEC := pCF + nC; let pBase := pEC + s.oeLen; let pSh := pBase + nC
    let pNext := pP2B + l131RunPhase2BSpace nC rLen s.oeLen
    SE w p ["pS2", "pP2B", "pWD", "pP2A", "pP2", "pNext"] [pBuf, pP2B, 0, 0, 0, 0]
      (l131Stage2BCost rLen nC)
      [F, s.d.assn s.pWD, Assn.list pBuf [s.pWD, pP2A, pP2B], Assn.free (pBuf + 3) 1,
       Assn.list pP2 s.p2Words, l131P2BReadAssn s,
       l131MapTablesAssn s.pT0 s.pT1 s.pT2 s.pLab capF R0.map,
       Assn.free pP2B (l131RunPhase2BSpace nC rLen s.oeLen)]
      (l131Stage2B p2BP)
      (fun o _ => ⌜o.value = pNext⌝ *
        (F * s.d.assn s.pWD * Assn.list pBuf [s.pWD, pP2A, pP2B, pNext] *
        Assn.list pP2 s.p2Words * Assn.list s.pGTC s.gToComp *
        Assn.list pP2B (l131Phase2RefinePtrs nC rLen s.oeLen pRefBuf) *
        Assn.list (pP2B + 12) [s.pIsN, pEC, pPO, pCF, pBase, s.pLab] *
        Assn.list (pP2B + 18) [iCore, Mf.F] *
        l131P2BCellsAssn pRefBuf rLen s.oeLen R0 *
        Assn.list pBase (cBasePref M₀ R0.cells iCore R0.cells.length) *
        Assn.list pSh (cShrunkPref M₀ R0.cells iCore R0.cells.length) *
        l131MapPrefixAssn s.pT0 s.pT1 s.pT2 s.pLab Mf.toNodeMap)) := by
  intro rLen capF R0 nC eToC iCore M₀ Mf pRefBuf pPO pCF pEC pBase pSh pNext
  apply e2_hide_post; intro Q' hQ'
  have hBnds := And.intro hpWD (And.intro hP (And.intro hV (And.intro hE (And.intro hF12
    (And.intro hr1 (And.intro hr2 (And.intro hr3 (And.intro hr4 (And.intro hiCore
      (And.intro hpBuf4 (And.intro hpP2 (And.intro hpP2B (And.intro hpR (And.intro hpOV
        (And.intro hpGTC (And.intro hpT0 (And.intro hpT1 (And.intro hpT2 hpLab))))))))))))))))))
  clear hpWD hP hV hE hF12 hr1 hr2 hr3 hr4 hiCore hpBuf4 hpP2 hpP2B hpR hpOV hpGTC hpT0 hpT1 hpT2 hpLab
  dsimp only [l131Stage2B]
  sep_step; subst pWD
  sep_step; subst pP2A_1
  sep_step
  rw [← hpP2_eq]
  sep_step from (s, pP2, pP2B)
  (try subst pNext_1)
  sep_apply (show l131P2BReadAssn s ≤ Assn.list s.pGTC s.gToComp * Assn.gc by
    have heq : l131P2BReadAssn s =
        Assn.list s.pGTC s.gToComp * (Assn.list s.pR s.R_ind.encode * Assn.list s.pOV s.origV) := by
      unfold l131P2BReadAssn; ac_rfl
    rw [heq]; exact c1_sep_drop_right _ _)
  sep_apply (l131MapTables_le_prefix s.pT0 s.pT1 s.pT2 s.pLab capF Mf.toNodeMap)
  sep_apply (show Assn.free (pBuf + 3) 1 = (pBuf + 3 ↦ 0) by simp [Assn.free, Assn.list])
  sep_step
  sep_apply (show Assn.list pBuf [s.pWD, pP2A, pP2B] * (pBuf + 3 ↦ pNext) =
      Assn.list pBuf [s.pWD, pP2A, pP2B, pNext] by simp only [Assn.list, mul_one, mul_assoc])
  have hcost : l131Stage2BCost rLen nC ≥ l131RunPhase2BCost s.R_ind.encode.length s.R_ind.cells.length + 120 := by
    dsimp only [l131Stage2BCost, rLen, nC]; wr_omega
  subst hQ'
  sep_step

public theorem l131Stage2B_meets {w : ℕ} {p : Program} {f p2BP : ℕ}
    (hp : p.procs[f]? = some (l131Stage2B p2BP))
    (h2B : Meets w p p2BP ((l131RunPhase2BSpec w).withCost fun (s, _, _) _ =>
      l131RunPhase2BCost s.R_ind.encode.length s.R_ind.cells.length)) :
    Meets w p f ((l131Stage2BSpec w).withCost fun u _ =>
      l131Stage2BCost u.s₀.R.encode.length u.s₀.R.cells.length) := by
  sep_enter u with hdFits hpOut hpOV hpBuf
  wr_set rLen := u.s₀.R.encode.length; wr_set capF := 4 * rLen
  wr_set nC := u.s₀.R.cells.length; wr_set oeLen := u.origE.length
  wr_set pWD := u.pBuf + 4; wr_set pP2A := u.pBuf + 17
  wr_set pP2B := pP2A + l131RunPhase2ASpace u.G.n u.G.m oeLen rLen
  wr_set pP2 := pP2A + 21; wr_set pPrep := pP2A + 33
  wr_set pInZ := pPrep; wr_set pCTG := pInZ + u.G.n + u.G.m; wr_set pGTC := pCTG + oeLen
  wr_set pT0 := pGTC + u.G.m; wr_set pT1 := pT0 + capF; wr_set pT2 := pT1 + capF
  wr_set pLab := pT2 + capF; wr_set pIsN := pLab + capF
  obtain ⟨_, _, _, _, _, _, hP_le, hV_le, hE_le, hcells_ok, hF12_le, _, _, hRC_val, hiCore_lt_nC⟩ :=
    l131Stage2_slot0_facts u.hG u.hσ u.W₀ u.a₀ u.hdisjZ u.hFT u.d
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hpWD_lt : pWD + 13 < 2 ^ w := by dsimp only [pWD, l131Stage2Space, l131Stage2ASpace] at hpBuf ⊢; wr_omega
  have hp2A_lt : pP2A + l131RunPhase2ASpace u.G.n u.G.m oeLen rLen < 2 ^ w := by
    dsimp only [pP2A, l131Stage2Space, l131Stage2ASpace] at hpBuf ⊢; wr_omega
  have hp2B_lt : pP2B + l131RunPhase2BSpace nC rLen oeLen < 2 ^ w := by
    dsimp only [pP2B, pP2A, l131Stage2Space, l131Stage2ASpace] at hpBuf ⊢; wr_omega
  have hpP2_lt : pP2 + 12 < 2 ^ w := by
    dsimp only [pP2, pP2A, l131RunPhase2ASpace, l131Phase2PrepSpace] at hp2A_lt ⊢; wr_omega
  have hpGTC_lt : pGTC + u.gToComp.length < 2 ^ w := by
    have hgl : u.gToComp.length = u.G.m := invEdgeTable_length ..
    rw [hgl]; dsimp only [pGTC, pCTG, pInZ, pPrep, pP2A, l131RunPhase2ASpace, l131Phase2PrepSpace] at hp2A_lt ⊢; wr_omega
  have hpT0_lt : pT0 + capF < 2 ^ w := by
    dsimp only [pT0, pGTC, pCTG, pInZ, pPrep, pP2A, l131RunPhase2ASpace, l131Phase2PrepSpace, capF] at hp2A_lt ⊢; wr_omega
  have hpT1_lt : pT1 + capF < 2 ^ w := by
    dsimp only [pT1, pT0, pGTC, pCTG, pInZ, pPrep, pP2A, l131RunPhase2ASpace, l131Phase2PrepSpace, capF] at hp2A_lt ⊢; wr_omega
  have hpT2_lt : pT2 + capF < 2 ^ w := by
    dsimp only [pT2, pT1, pT0, pGTC, pCTG, pInZ, pPrep, pP2A, l131RunPhase2ASpace, l131Phase2PrepSpace, capF] at hp2A_lt ⊢; wr_omega
  have hpLab_lt : pLab + capF < 2 ^ w := by
    dsimp only [pLab, pT2, pT1, pT0, pGTC, pCTG, pInZ, pPrep, pP2A, l131RunPhase2ASpace, l131Phase2PrepSpace, capF] at hp2A_lt ⊢; wr_omega
  have hpBuf4 : u.pBuf + 4 < 2 ^ w := by dsimp only [l131Stage2Space, l131Stage2ASpace] at hpBuf; wr_omega
  have hiCore_lt_w : readCoreCellVal u.d u.σ u.gToComp
      (edgeToCellPrefix (relabelRendToCompass u.origV u.s₀.R).cells oeLen nC) < 2 ^ w := by
    have hiCore_lt_nC' : readCoreCellVal u.d u.σ u.gToComp u.eToC < nC := hiCore_lt_nC
    have h4 : 4 * nC ≤ rLen := rendition_cells_le_enc u.s₀.R
    dsimp only [nC, rLen] at h4; exact Nat.lt_of_lt_of_le hiCore_lt_nC' (by wr_omega)
  let sRef : L131Phase2RefineInput :=
    ⟨u.s₀.R, u.origV, isNodeTablePrefix u.R0.map u.G.n u.R0.map.F, u.gToComp,
     oeLen, u.σ, pWD, u.d, u.s₀.outPtr, u.s₀.ovPtr, pGTC, pT0, pT1, pT2, pLab, pIsN⟩
  have hpP2B_eq : u.pBuf + l131Stage2ASpace u.G.n u.G.m oeLen rLen = pP2B := by
    dsimp only [pP2B, pP2A, l131Stage2ASpace]; wr_omega
  have hPre :
      (l131Stage2AMidAssn u * Assn.free (u.pBuf + l131Stage2ASpace u.G.n u.G.m oeLen rLen) (l131RunPhase2BSpace nC rLen oeLen)) =
      ([l131BaseGZAssn u * l131P2AFrameAssn u, sRef.d.assn sRef.pWD, Assn.list u.pBuf [sRef.pWD, pP2A, pP2B],
        Assn.free (u.pBuf + 3) 1, Assn.list pP2 sRef.p2Words, l131P2BReadAssn sRef,
        l131MapTablesAssn sRef.pT0 sRef.pT1 sRef.pT2 sRef.pLab capF (relabelRendToCompass sRef.origV sRef.R_ind).map,
        Assn.free pP2B (l131RunPhase2BSpace nC rLen sRef.oeLen)] : List Assn).prod := by
    rw [hpP2B_eq]
    unfold l131Stage2AMidAssn l131P2ASurvAssn l131P2AFrameAssn l131P2BReadAssn
    simp only [List.prod_cons, List.prod_nil, mul_one, L131Phase2RefineInput.p2Words, sRef]
    dsimp only [pWD, pP2A, pP2B, pP2, pPrep, pInZ, pCTG, pGTC, pT0, pT1, pT2, pLab, pIsN,
      rLen, capF, oeLen, nC, L131Stage2Input.R0]; ac_rfl
  have hcore := l131Stage2B_core h2B sRef u.pBuf pP2A pP2B pP2 (l131BaseGZAssn u * l131P2AFrameAssn u)
    rfl hdFits hpWD_lt hP_le hV_le hE_le hcells_ok hF12_le hRC_val.1 hRC_val.2.1
    hRC_val.2.2.1 hRC_val.2.2.2.1 hRC_val.2.2.2.2 hiCore_lt_w hpBuf4 hpP2_lt hp2B_lt
    hpOut hpOV hpGTC_lt hpT0_lt hpT1_lt hpT2_lt hpLab_lt
  dsimp only [l131Stage2B] at hcore
  rw [show u.pBuf + l131Stage2ASpace u.G.n u.G.m oeLen rLen = pP2B from hpP2B_eq]
  refine (hcore.tri.mono_pre fun ρ => ?_).mono_post fun o ρ => ?_
  · exact Assn.mul_le_mul_of_le le_rfl (le_of_eq (by
      simp only [List.prod_cons, List.prod_nil, mul_one] at hPre ⊢
      rw [← hpP2B_eq, hPre, hpP2B_eq]))
  · simp only [Spec.withCost, l131Stage2BSpec]
    refine Assn.pure_mul_le.mpr fun ho => ?_
    have hPostEq :
        (l131BaseGZAssn u * l131P2AFrameAssn u) * sRef.d.assn sRef.pWD *
        Assn.list u.pBuf [sRef.pWD, pP2A, pP2B, pP2B + l131RunPhase2BSpace nC rLen sRef.oeLen] *
        Assn.list pP2 sRef.p2Words * Assn.list sRef.pGTC sRef.gToComp *
        Assn.list pP2B (l131Phase2RefinePtrs nC rLen sRef.oeLen (pP2B + 20)) *
        Assn.list (pP2B + 12) [sRef.pIsN,
          pP2B + 20 + (nC + 1) + rLen + (nC + 1) + rLen + (nC + 1) + rLen + nC,
          pP2B + 20, pP2B + 20 + (nC + 1) + rLen + (nC + 1) + rLen + (nC + 1) + rLen,
          pP2B + 20 + (nC + 1) + rLen + (nC + 1) + rLen + (nC + 1) + rLen + nC + sRef.oeLen, sRef.pLab] *
        Assn.list (pP2B + 18) [u.iCore, u.M_fin.F] *
        l131P2BCellsAssn (pP2B + 20) rLen sRef.oeLen u.R0 *
        Assn.list (pP2B + 20 + (nC + 1) + rLen + (nC + 1) + rLen + (nC + 1) + rLen + nC + sRef.oeLen)
          (cBasePref u.M₀ u.R0.cells u.iCore u.R0.cells.length) *
        Assn.list (pP2B + 20 + (nC + 1) + rLen + (nC + 1) + rLen + (nC + 1) + rLen + nC + sRef.oeLen + nC)
          (cShrunkPref u.M₀ u.R0.cells u.iCore u.R0.cells.length) *
        l131MapPrefixAssn sRef.pT0 sRef.pT1 sRef.pT2 sRef.pLab u.M_fin = l131Stage2OutAssn u := by
      unfold l131Stage2OutAssn l131P2ASurvAssn l131P2AFrameAssn l131P2BSurvAssn
      simp only [L131Phase2RefineInput.p2Words, sRef]
      dsimp only [pWD, pP2A, pP2B, pP2, pPrep, pInZ, pCTG, pGTC, pT0, pT1, pT2, pLab, pIsN,
        rLen, capF, oeLen, nC]; ac_rfl
    exact (le_of_eq hPostEq).trans
      (Assn.le_pure_mul ⟨by rw [hpP2B_eq],
        by dsimp only [sRef, pP2B, pP2A, l131Stage2Space, l131Stage2ASpace, oeLen, rLen, nC] at ho ⊢; wr_omega⟩ le_rfl)

public theorem l131Stage2_meets {w : ℕ} {p : Program} {f s2AP s2BP : ℕ}
    (hp : p.procs[f]? = some (l131Stage2 s2AP s2BP))
    (h2A : Meets w p s2AP ((l131Stage2ASpec w).withCost fun u _ =>
      l131Stage2ACost u.zCnt u.G.m u.origE.length u.s₀.R.map.F))
    (h2B : Meets w p s2BP ((l131Stage2BSpec w).withCost fun u _ =>
      l131Stage2BCost u.s₀.R.encode.length u.s₀.R.cells.length)) :
    Meets w p f ((l131Stage2Spec w).withCost fun u _ =>
      l131Stage2Cost u.zCnt u.G.m u.origE.length u.s₀.R.map.F u.s₀.R.encode.length u.s₀.R.cells.length) := by
  sep_enter u with hw1 hinL hin0 hin2 hin4 hotL hot1 hot2 hot3 hzLe hzLt hmzL hmzIff hdFits
    hpIn hpW0 hpCA hpOT hpSl hpOut hpOV hpOE hpG hpZ hpMz hpBuf
  apply e2_hide_post; intro Q' hQ'
  wr_set rLen := u.s₀.R.encode.length; wr_set nC := u.s₀.R.cells.length; wr_set oeLen := u.origE.length
  have hFitsB : Box (u.d.Fits w) := ⟨hdFits⟩
  have hBufA : u.pBuf + l131Stage2ASpace u.G.n u.G.m oeLen rLen < 2 ^ w := by
    dsimp only [l131Stage2Space] at hpBuf; wr_omega
  have hB2 : Box (u.s₀.outPtr + rLen < 2 ^ w ∧ u.s₀.ovPtr + u.origV.length < 2 ^ w ∧
      u.pBuf + l131Stage2Space u.G.n u.G.m oeLen rLen nC < 2 ^ w) := ⟨⟨hpOut, hpOV, hpBuf⟩⟩
  have hA1 : 1 < 2 ^ w ∧ u.inW.length = 20 ∧ u.inW.getD 0 0 = u.pG ∧ u.inW.getD 2 0 = u.σ ∧
      u.inW.getD 4 0 = wallStateHeight u.p u.σ ∧ 4 ≤ u.outTbl.length ∧
      u.outTbl.getD 1 0 = claim13AR0 u.p (6 * u.σ + 21) u.a₀.1 + 2 ∧
      u.outTbl.getD 2 0 = claim13AJ0 u.p (6 * u.σ + 21) + 2 ∧
      u.outTbl.getD 3 0 = u.s₀.slotPtr ∧ u.zCnt ≤ u.zList.length ∧ u.mz.length = u.G.n ∧
      u.pIn + 20 < 2 ^ w ∧ u.pW0 + 10 < 2 ^ w ∧ u.pCAHp + 5 < 2 ^ w ∧
      u.pOutTbl + u.outTbl.length < 2 ^ w ∧ u.s₀.slotPtr + 7 < 2 ^ w ∧
      u.s₀.outPtr + rLen < 2 ^ w ∧ u.s₀.ovPtr + u.origV.length < 2 ^ w ∧
      u.s₀.oePtr + oeLen < 2 ^ w ∧ u.pG + u.G.encode.length < 2 ^ w ∧
      u.pZList + u.zList.length < 2 ^ w ∧ u.pMz + u.G.n < 2 ^ w ∧
      u.pBuf + l131Stage2ASpace u.G.n u.G.m oeLen rLen < 2 ^ w :=
    ⟨hw1, hinL, hin0, hin2, hin4, hotL, hot1, hot2, hot3, hzLe, hmzL,
      hpIn, hpW0, hpCA, hpOT, hpSl, hpOut, hpOV, hpOE, hpG, hpZ, hpMz, hBufA⟩
  clear hw1 hinL hin0 hin2 hin4 hotL hot1 hot2 hot3 hzLe hmzL hdFits
    hpIn hpW0 hpCA hpOT hpSl hpOut hpOV hpOE hpG hpZ hpMz hpBuf hBufA
  dsimp only [oeLen, rLen, nC] at hA1 hB2
  sep_apply (show Assn.free u.pBuf (l131Stage2Space u.G.n u.G.m oeLen rLen nC) =
      Assn.free u.pBuf (l131Stage2ASpace u.G.n u.G.m oeLen rLen) *
      Assn.free (u.pBuf + l131Stage2ASpace u.G.n u.G.m oeLen rLen) (l131RunPhase2BSpace nC rLen oeLen) by
    rw [show l131Stage2Space u.G.n u.G.m oeLen rLen nC =
        l131Stage2ASpace u.G.n u.G.m oeLen rLen + l131RunPhase2BSpace nC rLen oeLen from rfl]
    exact free_split_e2 _ _ _)
  have hFits := hFitsB.val
  sep_step from u
  (try subst pP2B)
  clear hzLt hmzIff hA1
  have hB := hB2.val
  clear hB2
  sep_step from u
  (try subst pNext)
  clear hB hFits hFitsB
  have hcost : l131Stage2Cost u.zCnt u.G.m oeLen u.s₀.R.map.F rLen nC ≥
      l131Stage2ACost u.zCnt u.G.m u.origE.length u.s₀.R.map.F +
      l131Stage2BCost u.s₀.R.encode.length u.s₀.R.cells.length + 60 := by
    dsimp only [l131Stage2Cost, oeLen, rLen, nC]; wr_omega
  subst hQ'
  sep_step

end MinorDecomp.Wall
