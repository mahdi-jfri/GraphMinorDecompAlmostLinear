module

public import MinorDecomp.Wall.Lemma131Exec2
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Stage-3A Executor (`l131Stage3A`) for Lemma 13.1

Composes the Phase-3A glue coordinators (`l131RunPhase3Trace`, `l131RunPhase3Peel1`) for **Lemma
13.1** (`lem:wall-state`, Section 13) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026):

- Traces `Γ_e` (`ℓ = 2`) and `Γ_w` (`ℓ = σ + 5`) in the refined traced map `T`,
- Runs Peel 1 on `(T.map, Γ_e, T.centerFlag)` to produce `(M_sph, f_e, f_ext)` and `side₁`,
- Connects to `lemma131_concrete_stage1`, `relabelGhost_cell_correspondence`, and
  `lemma131_peel1_bounds`, bundling the Stage-3A mathematical state in `L131Stage3AOut`,
- Discards dead Stage-2 and Peel-1 scratch immediately via `c1_sep_drop`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor

private structure Box (P : Prop) : Prop where
  val : P

private lemma free_split_e3a (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

private lemma e3a_hide_post {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ Q' : Outcome → Regs → Assn, Q' = Q → SE w p names l c Hs s Q') :
    SE w p names l c Hs s Q := h Q rfl

/-! ## 1. `diskRefineBase` Bounds and Affine Instances -/

private lemma diskRefineFold_F_mono (M₀ : BaseMap) (cells : List Cell) (center : ℕ) :
    ∀ {a b : ℕ}, a ≤ b →
      (diskRefineFold M₀ cells center a).F ≤ (diskRefineFold M₀ cells center b).F := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step k _ ih =>
    refine le_trans ih ?_
    simp only [diskRefineFold]
    split_ifs
    · exact le_rfl
    · exact (diskRefineCell_F_le _ _).1
    · exact le_rfl

private lemma diskRefineBase_add_le_F (M₀ : BaseMap) (cells : List Cell) (center i : ℕ)
    (hi : i < cells.length) (hne : i ≠ center) (hf : (cells[i]'hi).face < M₀.F) :
    ((cells[i]?.map (fun c => c.ports.length)).getD 0 = 2 →
      diskRefineBase M₀ cells center i + 4 ≤ (diskRefineFold M₀ cells center cells.length).F) ∧
    ((cells[i]?.map (fun c => c.ports.length)).getD 0 = 3 →
      diskRefineBase M₀ cells center i + 12 ≤ (diskRefineFold M₀ cells center cells.length).F) := by
  have hM_le : M₀.F ≤ (diskRefineFold M₀ cells center i).F :=
    diskRefineFold_F_mono M₀ cells center (Nat.zero_le i)
  have hf' : (cells[i]'hi).face < (diskRefineFold M₀ cells center i).F := lt_of_lt_of_le hf hM_le
  have hmono := diskRefineFold_F_mono M₀ cells center (show i + 1 ≤ cells.length by wr_omega)
  have hget : (cells[i]?.map (fun c => c.ports.length)).getD 0 = (cells[i]'hi).ports.length := by
    simp [List.getElem?_eq_getElem hi]
  rw [hget]
  constructor
  · intro hp2
    have hstep : (diskRefineFold M₀ cells center (i + 1)).F =
        diskRefineBase M₀ cells center i + 4 := by
      simp only [diskRefineFold, diskRefineBase, hi, ↓reduceDIte, hne, ↓reduceIte,
        diskRefineCell, hp2, hf', and_self]
    wr_omega
  · intro hp3
    have hne2 : ¬ (3 = 2 ∧ True) := by decide
    have hstep : (diskRefineFold M₀ cells center (i + 1)).F =
        diskRefineBase M₀ cells center i + 12 := by
      simp only [diskRefineFold, diskRefineBase, hi, ↓reduceDIte, hne, ↓reduceIte,
        diskRefineCell, hp3, hf', and_self, hne2, ↓reduceDIte]
    wr_omega

@[expose] public section

/-- Bundled unpacked cell CSRs (`ports`, `verts`, `edges`) of `R0` surviving Stage 3A. -/
def l131R0CellsAdjAssn (pRefBuf rLen : ℕ) (R0 : Rendition) : Assn :=
  let nC := R0.cells.length
  let fP := fun i => (R0.cells.getD i emptyCell).ports
  let fV := fun i => (R0.cells.getD i emptyCell).verts
  let fE := fun i => (R0.cells.getD i emptyCell).edges
  let pPO := pRefBuf; let pPD := pPO + (nC + 1); let pVO := pPD + rLen; let pVD := pVO + (nC + 1)
  let pEO := pVD + rLen; let pED := pEO + (nC + 1)
  Assn.adj pPO pPD nC fP * Assn.adj pVO pVD nC fV * Assn.adj pEO pED nC fE

end

/-! ## 2. Stage-3A Concrete Mathematical Output Bundle (`L131Stage3AOut`) -/

@[expose] public section

/-- Interior `(6σ + 21) × (6σ + 21)` subwall of `W₀` in `G - Z` for Claim 13.A's slot-0 candidate.
-/
noncomputable def L131Stage2Input.B_Z (u : L131Stage2Input) :
    Wall (deleteVertsGraph u.G u.Z) (6 * u.σ + 21) (6 * u.σ + 21) :=
  (candSubwallInterior (by wr_omega : 3 ≤ 6 * u.σ + 21) u.W₀ u.a₀).toDeleteVerts u.hdisjZ

/-- Cylindrical compass rendition of `u.B_Z` centered at `u.iCore`. -/
noncomputable def L131Stage2Input.R_cyl (u : L131Stage2Input) : Rendition :=
  { relabelRendToCompassGhost u.B_Z u.origV u.s₀.R with center := u.iCore }

/-- Concrete mathematical state established at the end of Stage 3A (traced map `T` and first
peel `(M_sph, f_e, f_ext, Γ_work_sph)`). -/
structure L131Stage3AOut (u : L131Stage2Input) where
  hi_core : u.iCore < u.R0.cells.length
  hR0_len : u.R_cyl.cells.length = u.R0.cells.length
  hR0_ports : ∀ i : Fin u.R_cyl.cells.length,
    u.R_cyl.cells[i].ports = (u.R0.cells[i.1]'(by rw [← hR0_len]; exact i.2)).ports
  hR0_verts : ∀ i : Fin u.R_cyl.cells.length,
    u.R_cyl.cells[i].verts.filter
      (fun v => @decide (v ∈ u.B_Z.compassVerts) (Classical.propDecidable _)) =
      (u.R0.cells[i.1]'(by rw [← hR0_len]; exact i.2)).verts
  hR0_edges : ∀ i : Fin u.R_cyl.cells.length,
    u.R_cyl.cells[i].edges = (u.R0.cells[i.1]'(by rw [← hR0_len]; exact i.2)).edges
  hR0_pcomp : ∀ i : Fin u.R0.cells.length, ∀ v ∈ u.R0.cells[i].ports, v ∈ u.B_Z.compassVerts
  hR_cyl : u.R_cyl.IsRendition u.B_Z.compassSociety
  hOrd : u.R_cyl.IsOrdinary
  hCyl : u.R_cyl.IsCylindrical
  T : TracedMap u.B_Z.compassSociety u.R_cyl
  hT_map : T.map = u.M_fin
  hT_F_le : T.map.F ≤ u.R0.map.F + 12 * u.R0.cells.length
  hT_lab_comp : ∀ z : Fin T.map.F, ∃ v ∈ u.B_Z.compassVerts, T.map.lab z = some v
  hT_out : T.outerFlag.1 = u.R0.outer
  hT_cen : T.centerFlag.1 = (u.R0.cells[u.iCore]'hi_core).face
  hT_shr : ∀ i : Fin u.R_cyl.cells.length,
    (T.shrunkFace (fun _ => false) i).1 = diskRefineShrunk u.M₀ u.R0.cells u.iCore i.1
  hC_all : ∀ ℓ (_h1 : 1 ≤ ℓ) (_h2 : ℓ ≤ u.σ + 7),
    let C : Cycle := ⟨layerRawVs u.d ℓ, layerRawEs u.d u.gToComp ℓ⟩
    C.verts = (u.B_Z.layerCycle ℓ).verts ∧
    C.IsCycleIn u.B_Z.compassGraph ∧
    Rendition.IsGrounded u.B_Z.compassSociety u.R_cyl C
  hGe : Rendition.IsGrounded u.B_Z.compassSociety u.R_cyl
    (⟨layerRawVs u.d 2, layerRawEs u.d u.gToComp 2⟩ : Cycle)
  hAve : Rendition.AvoidsCenter u.R_cyl
    (⟨layerRawVs u.d 2, layerRawEs u.d u.gToComp 2⟩ : Cycle)
  hG3 : Rendition.IsGrounded u.B_Z.compassSociety u.R_cyl
    (⟨layerRawVs u.d 3, layerRawEs u.d u.gToComp 3⟩ : Cycle)
  hAv3 : Rendition.AvoidsCenter u.R_cyl
    (⟨layerRawVs u.d 3, layerRawEs u.d u.gToComp 3⟩ : Cycle)
  hGw : Rendition.IsGrounded u.B_Z.compassSociety u.R_cyl
    (⟨layerRawVs u.d (u.σ + 5), layerRawEs u.d u.gToComp (u.σ + 5)⟩ : Cycle)
  hAvw : Rendition.AvoidsCenter u.R_cyl
    (⟨layerRawVs u.d (u.σ + 5), layerRawEs u.d u.gToComp (u.σ + 5)⟩ : Cycle)
  hG6 : Rendition.IsGrounded u.B_Z.compassSociety u.R_cyl
    (⟨layerRawVs u.d (u.σ + 6), layerRawEs u.d u.gToComp (u.σ + 6)⟩ : Cycle)
  hAv6 : Rendition.AvoidsCenter u.R_cyl
    (⟨layerRawVs u.d (u.σ + 6), layerRawEs u.d u.gToComp (u.σ + 6)⟩ : Cycle)
  hsep_e : T.SeparatesCenter (T.fullTrace hR_cyl hGe hAve)
  hlab_e : ∀ c ∈ T.fullTrace hR_cyl hGe hAve, ∃ v, T.map.lab c = some v
  hper_e : ∀ v ∈ u.B_Z.perimeterVerts,
    v ∉ T.trackNodes (T.fullTrace hR_cyl hGe hAve) ∧
    (∀ z : Fin T.map.F, T.map.lab z = some v → T.onOuterSide (T.fullTrace hR_cyl hGe hAve) z) ∧
    (∀ arcChoice (c : Fin u.R_cyl.cells.length), v ∈ u.R_cyl.cells[c].verts →
      T.onOuterSide (T.fullTrace hR_cyl hGe hAve) (T.shrunkFace arcChoice c))
  hsep_w : T.SeparatesCenter (T.fullTrace hR_cyl hGw hAvw)
  hlab_w : ∀ c ∈ T.fullTrace hR_cyl hGw hAvw, ∃ v, T.map.lab c = some v
  hlab_3 : ∀ c ∈ T.fullTrace hR_cyl hG3 hAv3, ∃ v, T.map.lab c = some v
  hlab_6 : ∀ c ∈ T.fullTrace hR_cyl hG6 hAv6, ∃ v, T.map.lab c = some v
  hCw_in_e : ∀ z ∈ T.fullTrace hR_cyl hGw hAvw, T.onDiskSide (T.fullTrace hR_cyl hGe hAve) z
  h3_in_e : ∀ z ∈ T.fullTrace hR_cyl hG3 hAv3, T.onDiskSide (T.fullTrace hR_cyl hGe hAve) z
  h6_in_w : ∀ z ∈ T.fullTrace hR_cyl hG6 hAv6, T.onDiskSide (T.fullTrace hR_cyl hGw hAvw) z
  h6_in_e : ∀ z ∈ T.fullTrace hR_cyl hG6 hAv6, T.onDiskSide (T.fullTrace hR_cyl hGe hAve) z
  side₁ : List ℕ
  hside₁_len : side₁.length = T.map.F
  hside₁ : ∀ z : Fin T.map.F, side₁.getD z.1 0 = 1 ↔
    T.map.toMap.SameFaceSide (T.fullTrace hR_cyl hGe hAve) T.centerFlag z
  hside₁_01 : ∀ z < T.map.F, side₁.getD z 0 = 0 ∨ side₁.getD z 0 = 1
  hf_e_lt : (keptFlagsBySide T.map.toMap side₁).idxOf
    (T.map.t2 ((alignCycleBySide T.map.toMap (T.fullTrace hR_cyl hGe hAve) side₁)[0]'(by
      rw [alignCycleBySide_eq _ T.centerFlag side₁ hside₁, Map.alignCycleToSide_length]
      exact (T.fullTrace_isCycle hR_cyl hGe hAve).1))) <
    (concretePeelMap T.map (alignCycleBySide T.map.toMap (T.fullTrace hR_cyl hGe hAve) side₁)
      (keptFlagsBySide T.map.toMap side₁)).F
  hf_ext_lt : (keptFlagsBySide T.map.toMap side₁).idxOf T.centerFlag <
    (concretePeelMap T.map (alignCycleBySide T.map.toMap (T.fullTrace hR_cyl hGe hAve) side₁)
      (keptFlagsBySide T.map.toMap side₁)).F
  hMs_v : (concretePeelMap T.map (alignCycleBySide T.map.toMap (T.fullTrace hR_cyl hGe hAve) side₁)
    (keptFlagsBySide T.map.toMap side₁)).IsValid
  hMs_χ : (concretePeelMap T.map (alignCycleBySide T.map.toMap (T.fullTrace hR_cyl hGe hAve) side₁)
    (keptFlagsBySide T.map.toMap side₁)).eulerChar = 2
  hGws_cyc : (concretePeelMap T.map (alignCycleBySide T.map.toMap (T.fullTrace hR_cyl hGe hAve) side₁)
    (keptFlagsBySide T.map.toMap side₁)).toMap.IsCycle
    ((T.fullTrace hR_cyl hGw hAvw).map fun c =>
      let idx := (keptFlagsBySide T.map.toMap side₁).idxOf c
      if h : idx < (concretePeelMap T.map (alignCycleBySide T.map.toMap (T.fullTrace hR_cyl hGe hAve) side₁)
        (keptFlagsBySide T.map.toMap side₁)).F then ⟨idx, h⟩ else ⟨_, hf_e_lt⟩)

noncomputable def L131Stage3AOut.Γ_e {u : L131Stage2Input} (o : L131Stage3AOut u) : List (Fin o.T.map.F) :=
  o.T.fullTrace o.hR_cyl o.hGe o.hAve

noncomputable def L131Stage3AOut.Γ_w {u : L131Stage2Input} (o : L131Stage3AOut u) : List (Fin o.T.map.F) :=
  o.T.fullTrace o.hR_cyl o.hGw o.hAvw

noncomputable def L131Stage3AOut.Γ_e' {u : L131Stage2Input} (o : L131Stage3AOut u) : List (Fin o.T.map.F) :=
  alignCycleBySide o.T.map.toMap o.Γ_e o.side₁

def L131Stage3AOut.kept₁ {u : L131Stage2Input} (o : L131Stage3AOut u) : List (Fin o.T.map.F) :=
  keptFlagsBySide o.T.map.toMap o.side₁

noncomputable def L131Stage3AOut.M_sph {u : L131Stage2Input} (o : L131Stage3AOut u) : NodeMap :=
  concretePeelMap o.T.map o.Γ_e' o.kept₁

noncomputable def L131Stage3AOut.f_e {u : L131Stage2Input} (o : L131Stage3AOut u) : Fin o.M_sph.F :=
  ⟨_, o.hf_e_lt⟩

noncomputable def L131Stage3AOut.f_ext {u : L131Stage2Input} (o : L131Stage3AOut u) : Fin o.M_sph.F :=
  ⟨_, o.hf_ext_lt⟩

noncomputable def L131Stage3AOut.Γ_work_sph {u : L131Stage2Input} (o : L131Stage3AOut u) : List (Fin o.M_sph.F) :=
  o.Γ_w.map fun c => let idx := o.kept₁.idxOf c; if h : idx < o.M_sph.F then ⟨idx, h⟩ else o.f_e

noncomputable def L131Stage3AOut.Ω_e {u : L131Stage2Input} (o : L131Stage3AOut u) : List ℕ :=
  o.Γ_e.filterMap o.T.map.lab

noncomputable def L131Stage3AOut.keptSphIdxs {u : L131Stage2Input} (o : L131Stage3AOut u) :
    List (Fin u.R0.cells.length) :=
  (List.finRange u.R0.cells.length).filter fun i =>
    o.side₁.getD (o.T.shrunkFace (fun _ => false) ⟨i.1, o.hR0_len.symm ▸ i.2⟩).1 0 == 1

noncomputable def L131Stage3AOut.cellFace₁ {u : L131Stage2Input} (o : L131Stage3AOut u) :
    Fin u.R0.cells.length → Fin o.M_sph.F := fun i =>
  let idx := o.kept₁.idxOf (o.T.shrunkFace (fun _ => false) ⟨i.1, o.hR0_len.symm ▸ i.2⟩)
  if h : idx < o.M_sph.F then ⟨idx, h⟩ else o.f_e

open Classical in
noncomputable def L131Stage3AOut.c_e {u : L131Stage2Input} (o : L131Stage3AOut u) : Cell :=
  concreteSphereCenterCell u.G u.Z o.M_sph o.f_e o.Ω_e u.R0 (compEdgeToG u.G u.Z u.s₀.M_comp) o.keptSphIdxs

open Classical in
noncomputable def L131Stage3AOut.R_sph {u : L131Stage2Input} (o : L131Stage3AOut u) : SurfaceRendition :=
  concreteSphereRend u.G u.Z o.M_sph o.f_e o.Ω_e u.R0 (compEdgeToG u.G u.Z u.s₀.M_comp)
    o.keptSphIdxs o.cellFace₁

noncomputable def L131Stage3AOut.omM {u : L131Stage2Input} (o : L131Stage3AOut u) : List ℕ :=
  sphereOmMark ⟨o.Ω_e, nodeMapLabTable o.M_sph, o.keptSphIdxs.map Fin.val, u.R0.cells.length, u.G.n,
    fun i => (u.R0.cells.getD i emptyCell).verts⟩

/-! ## 3. Stage-3A Coordinator (`l131Stage3A`) -/

def l131Stage3ASpace (n h fFin : ℕ) : ℕ :=
  3 + l131RunPhase3TraceSpace n h + l131RunPhase3Peel1Space n fFin

def l131Stage3ACost (h n fFin lenE : ℕ) : ℕ :=
  l131RunPhase3TraceCost h n + l131RunPhase3Peel1Cost fFin lenE + 240

/-- Run Stage 3A (`l131RunPhase3Trace`, `l131RunPhase3Peel1`) inside `pBuf`, writing
`[pP3Tr, pP3P1, pNext]` at `pBuf + 0..2` and returning `pNext`. -/
wram_def l131Stage3A (traceP peel1P : ℕ) (pS2, pBuf) {
  pWD := mem[pS2 + 0]; pP2A := mem[pS2 + 1]; pP2B := mem[pS2 + 2]
  n := mem[pP2A + 1]; pP2 := pP2A + 21; pTD := pP2B + 12; pRes2 := pP2B + 18
  pP3Tr := pBuf + 3
  pP3P1 := traceP(n, pP2, pWD, pTD, pP3Tr)
  pNext := peel1P(n, pP2, pP2B, pRes2, pP3Tr, pP3P1)
  mem[pBuf + 0] := pP3Tr; mem[pBuf + 1] := pP3P1; mem[pBuf + 2] := pNext
  return pNext
}

/-- Persistent heap state surviving Stage 3A into Stage 3B and Stage 4. -/
noncomputable def l131Stage3APersistAssn (u : L131Stage2Input) (o : L131Stage3AOut u) (pS3A : ℕ) : Assn :=
  let rLen := u.s₀.R.encode.length; let capF := 4 * rLen; let oeLen := u.origE.length
  let nC := u.s₀.R.cells.length; let h := 6 * u.σ + 21; let F := o.T.map.F
  let pWD := u.pBuf + 4; let pP2A := u.pBuf + 17
  let pP2B := pP2A + l131RunPhase2ASpace u.G.n u.G.m oeLen rLen
  let pNext2 := pP2B + l131RunPhase2BSpace nC rLen oeLen
  let pPrep := pP2A + 33; let pInZ := pPrep; let pCTG := pInZ + u.G.n + u.G.m
  let pGTC := pCTG + oeLen; let pT0 := pGTC + u.G.m; let pT1 := pT0 + capF
  let pT2 := pT1 + capF; let pLab := pT2 + capF; let pIsN := pLab + capF
  let pRefBuf := pP2B + 20
  let pP3Tr := pS3A + 3; let pP3P1 := pP3Tr + l131RunPhase3TraceSpace u.G.n h
  let pNext3A := pP3P1 + l131RunPhase3Peel1Space u.G.n F
  let pTrBuf := pP3Tr + 12; let pMid1 := pP3P1 + 18
  let pOTN1 := pMid1 + F + (F + F) + (u.G.n + 1) + F
  let pST0 := pOTN1 + F; let pST1 := pST0 + F; let pST2 := pST1 + F; let pSLab := pST2 + F
  l131BaseGZAssn u * u.d.assn pWD *
  Assn.list u.pBuf [pWD, pP2A, pP2B, pNext2] *
  Assn.list pP2A u.prepIn.metaWords *
  Assn.list (pP2A + 11) (l131Phase2PrepPtrs u.G.n u.G.m oeLen rLen pPrep) *
  Assn.list (pP2A + 21) [u.s₀.outPtr, rLen, u.s₀.ovPtr, oeLen, u.σ, pGTC, pT0, pT1, pT2, pLab, pIsN, u.s₀.R.map.F] *
  Assn.list pInZ (markSliceFold u.zList 0 1 (List.replicate u.G.n 0) u.zCnt) *
  Assn.list pCTG (u.origE.map fun d => (delEdgeToG u.G u.Z).getD d 0) *
  Assn.list pP2B (l131Phase2RefinePtrs nC rLen oeLen pRefBuf) *
  l131R0CellsAdjAssn pRefBuf rLen u.R0 *
  Assn.list pS3A [pP3Tr, pP3P1, pNext3A] *
  Assn.list pP3Tr (l131Phase3TracePtrsA u.G.n h pTrBuf) *
  Assn.list (pP3Tr + 10) [o.Γ_e.length, o.Γ_w.length] *
  l131TraceScratchAssn pTrBuf u.G.n h *
  Assn.list (pP3P1 + 5) (l131PeelBufPtrs (u.G.n + 1) F pMid1) *
  Assn.list (pP3P1 + 15) [o.M_sph.F, o.f_e.1, o.f_ext.1] *
  l131MapPrefixAssn pST0 pST1 pST2 pSLab o.M_sph

/-- Temporary Stage-3A arrays consumed by Stage 3B and dropped immediately after Stage 3B. -/
noncomputable def l131Stage3ATempAssn (u : L131Stage2Input) (o : L131Stage3AOut u) (pS3A : ℕ) : Assn :=
  let rLen := u.s₀.R.encode.length; let capF := 4 * rLen; let oeLen := u.origE.length
  let nC := u.s₀.R.cells.length; let h := 6 * u.σ + 21; let F := o.T.map.F
  let pP2A := u.pBuf + 17; let pP2B := pP2A + l131RunPhase2ASpace u.G.n u.G.m oeLen rLen
  let pPrep := pP2A + 33; let pLab := pPrep + u.G.n + u.G.m + oeLen + u.G.m + capF + capF + capF
  let pRefBuf := pP2B + 20
  let pSh := pRefBuf + (nC + 1) + rLen + (nC + 1) + rLen + (nC + 1) + rLen + nC + oeLen + nC
  let pP3Tr := pS3A + 3; let pP3P1 := pP3Tr + l131RunPhase3TraceSpace u.G.n h
  let pTrBuf := pP3Tr + 12; let capV := u.G.n + 1
  let pGe := pTrBuf + 4 + 8 * h + 8 * h + capV + capV + capV + capV
  let pGw := pGe + capV
  let pMid1 := pP3P1 + 18; let pTank1 := pMid1 + F; let pOTN1 := pTank1 + (F + F) + capV + F
  Assn.list pLab (nodeMapLabTable o.T.map) *
  Assn.list pSh (cShrunkPref u.M₀ u.R0.cells u.iCore u.R0.cells.length) *
  Assn.list pGe (o.Γ_e.map Fin.val) *
  Assn.list pGw (o.Γ_w.map Fin.val) *
  Assn.list pTank1 o.side₁ *
  Assn.list pOTN1 (oldToNewTable o.T.map.toMap o.side₁)

end

@[expose] public section

def l131Stage3ASpec (w : ℕ) : Spec (L131Stage2Input × ℕ) where
  pre := fun (u, pS3A) args =>
    let rLen := u.s₀.R.encode.length; let nC := u.s₀.R.cells.length; let oeLen := u.origE.length
    let h := 6 * u.σ + 21
    ⌜args = [u.pBuf, pS3A] ∧ u.d.Fits w ∧
      u.pBuf + l131Stage2Space u.G.n u.G.m oeLen rLen nC < 2 ^ w ∧
      pS3A + l131Stage3ASpace u.G.n h u.M_fin.F < 2 ^ w⌝ *
    l131Stage2OutAssn u *
    Assn.free pS3A (l131Stage3ASpace u.G.n h u.M_fin.F)
  post := fun (u, pS3A) args ret =>
    let h := 6 * u.σ + 21
    ⨆ (o : L131Stage3AOut u),
      ⌜args = [u.pBuf, pS3A] ∧ ret = pS3A + l131Stage3ASpace u.G.n h o.T.map.F⌝ *
      l131Stage3APersistAssn u o pS3A * l131Stage3ATempAssn u o pS3A

end

/-! ## 4. Atomic Core and Wrapper Proof for `l131Stage3A` -/

private lemma l131Stage3A_core {w : ℕ} {p : Program} {traceP peel1P : ℕ}
    (hTr : Meets w p traceP ((l131RunPhase3TraceSpec w).withCost fun (s, _, _, _) _ =>
      l131RunPhase3TraceCost s.d.h s.n))
    (hP1 : Meets w p peel1P ((l131RunPhase3Peel1Spec w).withCost fun u _ =>
      l131RunPhase3Peel1Cost u.M_fin.F u.Γ_e.length))
    (sTr : L131TraceTracksInput) (sP1 : L131RunPhase3Peel1Input)
    (pS2 pP2A pNext2 pBuf cost pPDt nPDt pVDt nVDt pEDt nEDt : ℕ) (metaW : List ℕ) (F : Assn)
    (hCostGe : l131Stage3ACost sTr.d.h sTr.n sP1.M_fin.F sP1.Γ_e.length ≤ cost)
    (hS : sP1.pP2 = pP2A + 21 ∧ sTr.pTD = sP1.pRef12 + 12 ∧ sP1.pRes2 = sP1.pRef12 + 18 ∧
      sP1.pP3Tr = pBuf + 3 ∧ sP1.pBuf = sP1.pP3Tr + l131RunPhase3TraceSpace sTr.n sTr.d.h ∧
      sP1.n = sTr.n ∧ sP1.M_fin = sTr.td.M_fin ∧ sP1.pGe =
        (sP1.pP3Tr + 12) + 4 + 8 * sTr.d.h + 8 * sTr.d.h + (sTr.n + 1) + (sTr.n + 1) + (sTr.n + 1) + (sTr.n + 1) ∧
      sP1.pPeel1 = sP1.pGe + (sTr.n + 1) + (sTr.n + 1) ∧
      sP1.pCF = sTr.td.pF ∧ sP1.cellFaces = sTr.td.cells.map Cell.face ∧
      sP1.pLab = sTr.td.pLab ∧ sP1.outA = l131Phase3TracePtrsA sTr.n sTr.d.h (sP1.pP3Tr + 12) ∧
      sP1.outL = [sTr.Γ_e.length, sTr.Γ_w.length] ∧
      sP1.Γ_e.length = sTr.Γ_e.length ∧ sP1.Γ_e.map Fin.val = sTr.Γ_e.map Fin.val)
    (hmetaL : metaW.length = 11) (hmeta1 : metaW.getD 1 0 = sTr.n)
    (hp2L : sP1.p2W.length = 12) (hp2_4 : sP1.p2W.getD 4 0 = sTr.sigma) (hp2_5 : sP1.p2W.getD 5 0 = sTr.pGTC)
    (hrefL : sP1.refW.length = 12) (hMatch : sP1.ArgsMatch)
    (hdFits : sTr.d.Fits w) (htdFits : sTr.td.Fits w)
    (hsh : 2 * (sTr.sigma + 5) + 2 < sTr.d.h)
    (hEll : ∀ ell ∈ [2, sTr.sigma + 5],
      let cs := layerCoords sTr.d.h ell
      WallCoordCycleValid sTr.d.gHV sTr.d.gHE sTr.d.gVV sTr.d.gVE sTr.gToComp sTr.d.Q sTr.d.rInt sTr.d.jInt
        (cs.map Prod.fst) (cs.map Prod.snd) ∧
      (layerRawEs sTr.d sTr.gToComp ell).length ≤ sTr.n ∧
      (∀ v ∈ layerRawVs sTr.d ell, v < sTr.td.isNode.length) ∧
      (∀ e ∈ layerRawEs sTr.d sTr.gToComp ell, e < sTr.td.eToC.length ∧ sTr.td.eToC.getD e 0 < sTr.td.cells.length ∧
        ((sTr.td.cells[sTr.td.eToC.getD e 0]?.map (fun c => c.ports.length)).getD 0 = 2 →
          sTr.td.base (sTr.td.eToC.getD e 0) + 4 ≤ sTr.td.M_fin.F) ∧
        ((sTr.td.cells[sTr.td.eToC.getD e 0]?.map (fun c => c.ports.length)).getD 0 = 3 →
          sTr.td.base (sTr.td.eToC.getD e 0) + 12 ≤ sTr.td.M_fin.F)))
    (htr2 : layerTrackFlags sTr.d sTr.gToComp sTr.td 2 = sTr.Γ_e.map Fin.val)
    (htrW : layerTrackFlags sTr.d sTr.gToComp sTr.td (sTr.sigma + 5) = sTr.Γ_w.map Fin.val)
    (hps2 : (layerTrackPos sTr.d sTr.td 2).length = sTr.Γ_e.length)
    (hpsW : (layerTrackPos sTr.d sTr.td (sTr.sigma + 5)).length = sTr.Γ_w.length)
    (hMval : sP1.M_fin.IsValid) (hMeul : sP1.M_fin.eulerChar = 2)
    (hMcyc : sP1.M_fin.toMap.IsCycle sP1.Γ_e) (hGeLe : sP1.Γ_e.length ≤ sTr.n + 1)
    (hpS2 : pS2 + 4 < 2 ^ w) (hpP2A : pP2A + 33 < 2 ^ w) (hpWD : sTr.pWD + 13 < 2 ^ w)
    (hpRef : sP1.pRef12 + 20 < 2 ^ w) (hpGTC : sTr.pGTC + sTr.gToComp.length < 2 ^ w)
    (hpT0 : sP1.pT0 + sP1.M_fin.F < 2 ^ w) (hpT1 : sP1.pT1 + sP1.M_fin.F < 2 ^ w)
    (hpT2 : sP1.pT2 + sP1.M_fin.F < 2 ^ w) (hpLab : sP1.pLab + sP1.M_fin.F < 2 ^ w)
    (hpBuf : pBuf + l131Stage3ASpace sTr.n sTr.d.h sP1.M_fin.F < 2 ^ w) :
    SE w p ["pS2", "pBuf", "pWD", "pP2A", "pP2B", "n", "pP2", "pTD", "pRes2", "pP3Tr", "pP3P1", "pNext"]
      [pS2, pBuf, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      (cost : ℤ)
      [F, Assn.free pPDt nPDt, Assn.free pVDt nVDt, Assn.free pEDt nEDt,
       Assn.list pS2 [sTr.pWD, pP2A, sP1.pRef12, pNext2], Assn.list pP2A metaW,
       Assn.list sP1.pP2 sP1.p2W, Assn.list sP1.pRef12 sP1.refW,
       Assn.list sP1.pRes2 [sP1.iCore, sP1.M_fin.F],
       sTr.d.assn sTr.pWD, sTr.td.assn sTr.pTD, Assn.list sTr.pGTC sTr.gToComp,
       Assn.list sP1.pT0 (mapT0Table sP1.M_fin.toMap),
       Assn.list sP1.pT1 (mapT1Table sP1.M_fin.toMap),
       Assn.list sP1.pT2 (mapT2Table sP1.M_fin.toMap),
       Assn.free pBuf (l131Stage3ASpace sTr.n sTr.d.h sP1.M_fin.F)]
      (l131Stage3A traceP peel1P)
      (fun o _ =>
        let FM := sP1.M_fin.F; let capV := sTr.n + 1
        let pTrBuf := sP1.pP3Tr + 12; let pGw := sP1.pGe + capV
        let pMid1 := sP1.pBuf + 18; let pTank1 := pMid1 + FM
        let pOTN1 := pTank1 + (FM + FM) + capV + FM
        let pNT0 := pOTN1 + FM; let pNT1 := pNT0 + FM; let pNT2 := pNT1 + FM; let pNLab := pNT2 + FM
        let fCen : Fin FM := ⟨sP1.cellFaces[sP1.iCore]'sP1.hiCore, sP1.hfCen⟩
        let C' := sP1.M_fin.toMap.alignCycleToSide sP1.Γ_e fCen
        ⨆ (side₁ : List ℕ),
          let kept₁ := keptFlagsBySide sP1.M_fin.toMap side₁
          let M_sph := concretePeelMap sP1.M_fin C' kept₁
          let fE := (oldToNewTable sP1.M_fin.toMap side₁).getD (sP1.M_fin.t2 (C'.getD 0 fCen)).1 0
          let fExt := (oldToNewTable sP1.M_fin.toMap side₁).getD fCen.1 0
          ⌜o.value = pBuf + l131Stage3ASpace sTr.n sTr.d.h FM ∧
            side₁.length = FM ∧
            (∀ z : Fin FM, side₁.getD z.1 0 = 1 ↔ sP1.M_fin.toMap.SameFaceSide sP1.Γ_e fCen z) ∧
            (∀ z < FM, side₁.getD z 0 = 0 ∨ side₁.getD z 0 = 1)⌝ *
          F * Assn.list pS2 [sTr.pWD, pP2A, sP1.pRef12, pNext2] * Assn.list pP2A metaW *
          Assn.list sP1.pP2 sP1.p2W * Assn.list sP1.pRef12 sP1.refW *
          sTr.d.assn sTr.pWD *
          Assn.list sTr.td.pPO (offsets sTr.td.cells.length fun k => (sTr.td.cells.getD k emptyCell).ports) *
          Assn.list sP1.pLab (nodeMapLabTable sP1.M_fin) *
          Assn.list pBuf [sP1.pP3Tr, sP1.pBuf, pBuf + l131Stage3ASpace sTr.n sTr.d.h FM] *
          Assn.list sP1.pP3Tr sP1.outA * Assn.list (sP1.pP3Tr + 10) sP1.outL *
          l131TraceScratchAssn pTrBuf sTr.n sTr.d.h *
          Assn.list sP1.pGe (sP1.Γ_e.map Fin.val) * Assn.list pGw (sTr.Γ_w.map Fin.val) *
          Assn.list (sP1.pBuf + 5) (l131PeelBufPtrs capV FM pMid1) *
          Assn.list (sP1.pBuf + 15) [M_sph.F, fE, fExt] *
          Assn.list pTank1 side₁ * Assn.list pOTN1 (oldToNewTable sP1.M_fin.toMap side₁) *
          l131MapPrefixAssn pNT0 pNT1 pNT2 pNLab M_sph) := by
  apply e3a_hide_post; intro Q' hQ'
  obtain ⟨hpP2, hpTD, hpRes2, hp3Tr, hp3P1, hnEq, hMeq, hpGe, hpPeel, hpCF, hCF, hpLabEq,
    houtA, houtL, hGeLen, hGeMap⟩ := hS
  have hmeta1' : metaW[1]'(by wr_omega) = sTr.n := by rw [← List.getD_eq_getElem]; exact hmeta1
  have hp3Tr_lt : sP1.pP3Tr + l131RunPhase3TraceSpace sTr.n sTr.d.h < 2 ^ w := by
    dsimp only [l131Stage3ASpace] at hpBuf; wr_omega
  have hp3P1_lt : sP1.pBuf + l131RunPhase3Peel1Space sTr.n sP1.M_fin.F < 2 ^ w := by
    dsimp only [l131Stage3ASpace] at hpBuf; wr_omega
  have hpGe_lt : sP1.pGe + sP1.Γ_e.length < 2 ^ w := by
    dsimp only [l131RunPhase3TraceSpace, l131Phase3TraceAllocASpace] at hp3Tr_lt; wr_omega
  have hpPeel_lt : sP1.pPeel1 + 17 < 2 ^ w := by
    dsimp only [l131RunPhase3TraceSpace, l131Phase3TraceAllocASpace] at hp3Tr_lt; wr_omega
  have hpCF_lt : sP1.pCF + sP1.cellFaces.length < 2 ^ w := by
    have := htdFits.2.2.2.1; rw [hpCF, hCF, List.length_map]; exact this
  have hBTr : Box (sTr.d.Fits w ∧ sTr.td.Fits w ∧ 2 * (sTr.sigma + 5) + 2 < sTr.d.h ∧
      sP1.pP2 + 12 < 2 ^ w ∧ sTr.pWD + 13 < 2 ^ w ∧ sTr.pTD + 6 < 2 ^ w ∧
      sTr.pGTC + sTr.gToComp.length < 2 ^ w ∧
      sP1.pP3Tr + l131RunPhase3TraceSpace sTr.n sTr.d.h < 2 ^ w) :=
    ⟨⟨hdFits, htdFits, hsh, by wr_omega, hpWD, by wr_omega, hpGTC, hp3Tr_lt⟩⟩
  have hBP1 : Box (sP1.ArgsMatch ∧ sP1.M_fin.IsValid ∧ sP1.M_fin.eulerChar = 2 ∧
      sP1.M_fin.toMap.IsCycle sP1.Γ_e ∧ sP1.Γ_e.length ≤ sP1.n + 1 ∧
      sP1.pP2 + 12 < 2 ^ w ∧ sP1.pRef12 + 12 < 2 ^ w ∧ sP1.pRes2 + 2 < 2 ^ w ∧
      sP1.pP3Tr + 12 < 2 ^ w ∧ sP1.pT0 + sP1.M_fin.F < 2 ^ w ∧ sP1.pT1 + sP1.M_fin.F < 2 ^ w ∧
      sP1.pT2 + sP1.M_fin.F < 2 ^ w ∧ sP1.pLab + sP1.M_fin.F < 2 ^ w ∧
      sP1.pCF + sP1.cellFaces.length < 2 ^ w ∧ sP1.pGe + sP1.Γ_e.length < 2 ^ w ∧
      sP1.pPeel1 + 17 < 2 ^ w ∧ sP1.pBuf + l131RunPhase3Peel1Space sP1.n sP1.M_fin.F < 2 ^ w) :=
    ⟨⟨hMatch, hMval, hMeul, hMcyc, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
      hpT0, hpT1, hpT2, hpLab, hpCF_lt, hpGe_lt, hpPeel_lt, by rw [hnEq]; exact hp3P1_lt⟩⟩
  have hB0 : pS2 + 4 < 2 ^ w ∧ pP2A + 33 < 2 ^ w ∧ sP1.pRef12 + 20 < 2 ^ w ∧
      pBuf + 3 < 2 ^ w ∧ pBuf + l131Stage3ASpace sTr.n sTr.d.h sP1.M_fin.F < 2 ^ w :=
    ⟨hpS2, hpP2A, hpRef, by dsimp only [l131Stage3ASpace] at hpBuf; wr_omega, hpBuf⟩
  clear hdFits htdFits hsh hMatch hMval hMeul hMcyc hGeLe hpS2 hpP2A hpWD hpRef hpGTC
    hpT0 hpT1 hpT2 hpLab hpBuf hp3Tr_lt hp3P1_lt hpGe_lt hpPeel_lt hpCF_lt
  sep_apply (c1_sep_drop (Assn.free pPDt nPDt))
  sep_apply (c1_sep_drop (Assn.free pVDt nVDt))
  sep_apply (c1_sep_drop (Assn.free pEDt nEDt))
  sep_apply (show Assn.free pBuf (l131Stage3ASpace sTr.n sTr.d.h sP1.M_fin.F) =
      Assn.list pBuf (List.replicate 3 0) *
      Assn.free sP1.pP3Tr (l131RunPhase3TraceSpace sTr.n sTr.d.h) *
      Assn.free sP1.pBuf (l131RunPhase3Peel1Space sTr.n sP1.M_fin.F) by
    rw [show l131Stage3ASpace sTr.n sTr.d.h sP1.M_fin.F =
        3 + (l131RunPhase3TraceSpace sTr.n sTr.d.h + l131RunPhase3Peel1Space sTr.n sP1.M_fin.F) by
      dsimp only [l131Stage3ASpace]; wr_omega]
    simp only [free_split_e3a, hp3Tr, hp3P1, mul_assoc]; rfl)
  dsimp only [l131Stage3A]
  sep_step; (try subst pWD)
  sep_step; (try subst pP2A_1)
  sep_step; (try subst pP2B)
  sep_step; (try subst n); rw [hmeta1']; clear hmeta1'
  sep_step; (try subst pP2); rw [← hpP2]
  sep_step; (try subst pTD); rw [← hpTD]
  sep_step; (try subst pRes2); rw [← hpRes2]
  sep_step; (try subst pP3Tr); rw [← hp3Tr]
  obtain ⟨hdF, htdF, hsh', _, _, _, _, _⟩ := hBTr.val
  sep_step from (sTr, sP1.p2W, sP1.pP2, sP1.pP3Tr)
  (try subst pP3P1); rw [← hp3P1]
  clear hdF htdF hsh' hBTr hEll htr2 htrW hps2 hpsW
  sep_apply (show sTr.td.assn sTr.pTD * Assn.list sTr.pGTC sTr.gToComp ≤
      (Assn.list sTr.td.pPO (offsets sTr.td.cells.length fun k => (sTr.td.cells.getD k emptyCell).ports) *
       Assn.list sP1.pCF sP1.cellFaces * Assn.list sP1.pLab (nodeMapLabTable sP1.M_fin)) * Assn.gc by
    have hunp : sTr.td.assn sTr.pTD =
        Assn.list sTr.pTD sTr.td.words * Assn.list sTr.td.pIsN sTr.td.isNode *
        Assn.list sTr.td.pEC sTr.td.eToC *
        Assn.list sTr.td.pPO (offsets sTr.td.cells.length fun k => (sTr.td.cells.getD k emptyCell).ports) *
        Assn.list sTr.td.pF (sTr.td.cells.map Cell.face) *
        Assn.list sTr.td.pBase ((List.range sTr.td.cells.length).map sTr.td.base) *
        Assn.list sTr.td.pLab (nodeMapLabTable sTr.td.M_fin) := rfl
    rw [hunp, ← hpCF, ← hCF, ← hpLabEq, ← hMeq]
    have hre : Assn.list sTr.pTD sTr.td.words * Assn.list sTr.td.pIsN sTr.td.isNode *
        Assn.list sTr.td.pEC sTr.td.eToC *
        Assn.list sTr.td.pPO (offsets sTr.td.cells.length fun k => (sTr.td.cells.getD k emptyCell).ports) *
        Assn.list sP1.pCF sP1.cellFaces *
        Assn.list sTr.td.pBase ((List.range sTr.td.cells.length).map sTr.td.base) *
        Assn.list sP1.pLab (nodeMapLabTable sP1.M_fin) * Assn.list sTr.pGTC sTr.gToComp =
        (Assn.list sTr.td.pPO (offsets sTr.td.cells.length fun k => (sTr.td.cells.getD k emptyCell).ports) *
         Assn.list sP1.pCF sP1.cellFaces * Assn.list sP1.pLab (nodeMapLabTable sP1.M_fin)) *
        (Assn.list sTr.pTD sTr.td.words * Assn.list sTr.td.pIsN sTr.td.isNode *
         Assn.list sTr.td.pEC sTr.td.eToC *
         Assn.list sTr.td.pBase ((List.range sTr.td.cells.length).map sTr.td.base) *
         Assn.list sTr.pGTC sTr.gToComp) := by ac_rfl
    rw [hre]; exact c1_sep_drop_right _ _)
  sep_apply (show Assn.list sP1.pT0 (mapT0Table sP1.M_fin.toMap) *
      Assn.list sP1.pT1 (mapT1Table sP1.M_fin.toMap) *
      Assn.list sP1.pT2 (mapT2Table sP1.M_fin.toMap) *
      Assn.list sP1.pLab (nodeMapLabTable sP1.M_fin) =
      l131MapPrefixAssn sP1.pT0 sP1.pT1 sP1.pT2 sP1.pLab sP1.M_fin from rfl)
  sep_apply (show Assn.free ((sP1.pP3Tr + 12) + 4 + 8 * sTr.d.h + 8 * sTr.d.h +
        (sTr.n + 1) + (sTr.n + 1) + (sTr.n + 1) + (sTr.n + 1) + sTr.Γ_e.length)
        (sTr.n + 1 - sTr.Γ_e.length) *
      Assn.free ((sP1.pP3Tr + 12) + 4 + 8 * sTr.d.h + 8 * sTr.d.h +
        (sTr.n + 1) + (sTr.n + 1) + (sTr.n + 1) + (sTr.n + 1) + (sTr.n + 1) + sTr.Γ_w.length)
        (sTr.n + 1 - sTr.Γ_w.length) ≤ 1 * Assn.gc from c1_sep_drop _)
  rw [← hpGe, ← hpPeel, ← houtA, ← houtL, ← hGeMap, ← hnEq]
  obtain ⟨hMa, hMv, hMχ, hMc, hGl, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hBP1.val
  have hoaL : sP1.outA.length = 10 := by rw [houtA]; rfl
  have holL : sP1.outL.length = 2 := by rw [houtL]; rfl
  sep_step from sP1
  (try subst pNext)
  clear hMa hMv hMχ hMc hGl hBP1
  sep_step; sep_step; sep_step
  have hret_eq : sP1.pBuf + l131RunPhase3Peel1Space sP1.n sP1.M_fin.F =
      pBuf + l131Stage3ASpace sTr.n sTr.d.h sP1.M_fin.F := by
    rw [hp3P1, hp3Tr, hnEq]; dsimp only [l131Stage3ASpace]; wr_omega
  rw [hret_eq]
  sep_apply (c1_sep_drop (Assn.list sP1.pRes2 [sP1.iCore, sP1.M_fin.F]))
  sep_apply (c1_sep_drop (Assn.list sP1.pCF sP1.cellFaces))
  sep_apply (c1_sep_drop (Assn.list sP1.pBuf [sP1.pT0, sP1.pT1, sP1.pT2, sP1.pLab, sP1.M_fin.F]))
  sep_apply (c1_sep_drop (l131MapTailAssn
    (sP1.pBuf + 18 + sP1.M_fin.F + (sP1.M_fin.F + sP1.M_fin.F) + (sP1.n + 1) + sP1.M_fin.F + sP1.M_fin.F)
    (sP1.pBuf + 18 + sP1.M_fin.F + (sP1.M_fin.F + sP1.M_fin.F) + (sP1.n + 1) + sP1.M_fin.F + sP1.M_fin.F + sP1.M_fin.F)
    (sP1.pBuf + 18 + sP1.M_fin.F + (sP1.M_fin.F + sP1.M_fin.F) + (sP1.n + 1) + sP1.M_fin.F + sP1.M_fin.F + sP1.M_fin.F + sP1.M_fin.F)
    (sP1.pBuf + 18 + sP1.M_fin.F + (sP1.M_fin.F + sP1.M_fin.F) + (sP1.n + 1) + sP1.M_fin.F + sP1.M_fin.F + sP1.M_fin.F + sP1.M_fin.F + sP1.M_fin.F)
    sP1.M_fin.F
    (concretePeelMap sP1.M_fin (sP1.M_fin.toMap.alignCycleToSide sP1.Γ_e ⟨sP1.cellFaces[sP1.iCore]'sP1.hiCore, sP1.hfCen⟩)
      (keptFlagsBySide sP1.M_fin.toMap side₁))))
  sep_apply (show l131MapPrefixAssn sP1.pT0 sP1.pT1 sP1.pT2 sP1.pLab sP1.M_fin ≤
      Assn.list sP1.pLab (nodeMapLabTable sP1.M_fin) * Assn.gc by
    unfold l131MapPrefixAssn
    have hre : Assn.list sP1.pT0 (mapT0Table sP1.M_fin.toMap) * Assn.list sP1.pT1 (mapT1Table sP1.M_fin.toMap) *
        Assn.list sP1.pT2 (mapT2Table sP1.M_fin.toMap) * Assn.list sP1.pLab (nodeMapLabTable sP1.M_fin) =
        Assn.list sP1.pLab (nodeMapLabTable sP1.M_fin) *
        (Assn.list sP1.pT0 (mapT0Table sP1.M_fin.toMap) * Assn.list sP1.pT1 (mapT1Table sP1.M_fin.toMap) *
         Assn.list sP1.pT2 (mapT2Table sP1.M_fin.toMap)) := by ac_rfl
    rw [hre]; exact c1_sep_drop_right _ _)
  have hcost : cost ≥
      l131RunPhase3TraceCost sTr.d.h sTr.n + l131RunPhase3Peel1Cost sP1.M_fin.F sP1.Γ_e.length + 140 := by
    dsimp only [l131Stage3ACost] at hCostGe; wr_omega
  rw [hnEq]
  subst hQ'
  sep_step

public theorem l131Stage3A_meets {w : ℕ} {p : Program} {f traceP peel1P : ℕ}
    (hp : p.procs[f]? = some (l131Stage3A traceP peel1P))
    (hTr : Meets w p traceP ((l131RunPhase3TraceSpec w).withCost fun (s, _, _, _) _ =>
      l131RunPhase3TraceCost s.d.h s.n))
    (hP1 : Meets w p peel1P ((l131RunPhase3Peel1Spec w).withCost fun u _ =>
      l131RunPhase3Peel1Cost u.M_fin.F u.Γ_e.length)) :
    Meets w p f ((l131Stage3ASpec w).withCost fun (u, _) _ =>
      l131Stage3ACost (6 * u.σ + 21) u.G.n u.M_fin.F u.G.n) := by
  sep_enter ⟨u, pS3A⟩ with hdFits hpS2Buf hpS3ABuf
  wr_set rLen := u.s₀.R.encode.length; wr_set capF := 4 * rLen; wr_set oeLen := u.origE.length
  wr_set nC := u.s₀.R.cells.length; wr_set h := 6 * u.σ + 21
  wr_set pWD := u.pBuf + 4; wr_set pP2A := u.pBuf + 17
  wr_set pP2B := pP2A + l131RunPhase2ASpace u.G.n u.G.m oeLen rLen
  wr_set pNext2 := pP2B + l131RunPhase2BSpace nC rLen oeLen
  wr_set pPrep := pP2A + 33; wr_set pInZ := pPrep; wr_set pCTG := pInZ + u.G.n + u.G.m
  wr_set pGTC := pCTG + oeLen; wr_set pT0 := pGTC + u.G.m; wr_set pT1 := pT0 + capF
  wr_set pT2 := pT1 + capF; wr_set pLab := pT2 + capF; wr_set pIsN := pLab + capF
  wr_set pP2 := pP2A + 21; wr_set pTD := pP2B + 12; wr_set pRes2 := pP2B + 18; wr_set pRefBuf := pP2B + 20
  wr_set pPO := pRefBuf; wr_set pPD := pPO + (nC + 1); wr_set pVO := pPD + rLen; wr_set pVD := pVO + (nC + 1)
  wr_set pEO := pVD + rLen; wr_set pED := pEO + (nC + 1); wr_set pCF := pED + rLen
  wr_set pEC := pCF + nC; wr_set pBase := pEC + oeLen; wr_set pSh := pBase + nC
  wr_set pP3Tr := pS3A + 3; wr_set pP3P1 := pP3Tr + l131RunPhase3TraceSpace u.G.n h
  obtain ⟨_, hcomp_len, _, _, _, _, _, _, _, hcells_ok, _, heToC, hisN, _, _⟩ :=
    l131Stage2_slot0_facts u.hG u.hσ u.W₀ u.a₀ u.hdisjZ u.hFT u.d rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hR0_cells_len : u.R0.cells.length = nC := List.length_map _
  have heToC_len : u.eToC.length = u.B_Z.compassGraph.m := by
    unfold L131Stage2Input.B_Z; rw [← hcomp_len]; exact edgeToCellPrefix_length _ _ _
  have hisN_len : (isNodeTablePrefix u.R0.map u.G.n u.R0.map.F).length = u.G.n :=
    isNodeTablePrefix_length _ _ _
  obtain ⟨_, hi_core, hR_cyl, hOrd, hCyl, T, hT_map, hT_F_le, hT_lab_comp, hT_out, hT_cen, hT_shr,
      hC_all_full, hGe, hAve, hG3, hAv3, hGw, hAvw, hG6, hAv6, hsep_e, hlab_e, hper_e,
      hsep_w, hlab_w, hlab_3, hlab_6, hCw_in_e, h3_in_e, h6_in_w, h6_in_e, htr_e, htr_w⟩ :=
    lemma131_concrete_stage1 u.hG u.hσ u.W₀ u.a₀ u.hdisjZ u.hFT u.d
      rfl rfl rfl rfl rfl rfl rfl rfl rfl u.eToC
      (isNodeTablePrefix u.R0.map u.G.n u.R0.map.F) heToC_len heToC hisN_len hisN
  obtain ⟨hR0_len, hR0_ports, hR0_verts, hR0_edges, hR0_pcomp⟩ :=
    relabelGhost_cell_correspondence u.hG u.hσ (candSubwallInterior (by wr_omega : 3 ≤ 6 * u.σ + 21) u.W₀ u.a₀)
      u.hdisjZ u.hFT u.iCore
  have hT_map' : T.map = u.M_fin := hT_map
  let Γ_e := T.fullTrace hR_cyl hGe hAve
  let Γ_w := T.fullTrace hR_cyl hGw hAvw
  let td : TracedMapDesc := ⟨T.map, u.R0.cells, diskRefineBase u.M₀ u.R0.cells u.iCore,
    isNodeTablePrefix u.R0.map u.G.n u.R0.map.F, u.eToC, pIsN, pEC, pPO, pCF, pBase, pLab⟩
  let sTr : L131TraceTracksInput := ⟨u.G.n, u.σ, pWD, u.d, u.gToComp, pTD, td, pGTC, Γ_e, Γ_w⟩
  have hF_le_capF : T.map.F ≤ capF := by
    have hF0 := rendition_F_le_enc u.s₀.R
    have hnC4 := rendition_cells_le_enc u.s₀.R
    have hF_le : T.map.F ≤ u.R0.map.F + 12 * u.R0.cells.length := hT_F_le
    rw [hR0_cells_len] at hF_le
    have hR0F : u.R0.map.F = u.s₀.R.map.F := rfl
    dsimp only [capF, rLen, nC] at *; wr_omega
  have hp2A_lt : pP2A + l131RunPhase2ASpace u.G.n u.G.m oeLen rLen < 2 ^ w := by
    dsimp only [pP2A, l131Stage2Space, l131Stage2ASpace] at hpS2Buf ⊢; wr_omega
  have hp2B_lt : pP2B + l131RunPhase2BSpace nC rLen oeLen < 2 ^ w := by
    dsimp only [pP2B, pP2A, l131Stage2Space, l131Stage2ASpace] at hpS2Buf ⊢; wr_omega
  have htdFits : td.Fits w := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [td]; rw [hisN_len]; dsimp only [pIsN, pLab, pT2, pT1, pT0, pGTC, pCTG, pInZ, pPrep, pP2A, capF,
        l131RunPhase2ASpace, l131Phase2PrepSpace] at hp2A_lt ⊢; wr_omega
    · dsimp only [td]; have : u.eToC.length = oeLen := edgeToCellPrefix_length _ _ _
      rw [this]; dsimp only [pEC, pCF, pED, pEO, pVD, pVO, pPD, pPO, pRefBuf, pP2B,
        l131RunPhase2BSpace, l131Phase2RefineSpace] at hp2B_lt ⊢; wr_omega
    · dsimp only [td]; rw [hR0_cells_len]; dsimp only [pPO, pRefBuf, pP2B, l131RunPhase2BSpace, l131Phase2RefineSpace] at hp2B_lt ⊢; wr_omega
    · dsimp only [td]; rw [hR0_cells_len]; dsimp only [pCF, pED, pEO, pVD, pVO, pPD, pPO, pRefBuf, pP2B,
        l131RunPhase2BSpace, l131Phase2RefineSpace] at hp2B_lt ⊢; wr_omega
    · dsimp only [td]; rw [hR0_cells_len]; dsimp only [pBase, pEC, pCF, pED, pEO, pVD, pVO, pPD, pPO, pRefBuf, pP2B,
        l131RunPhase2BSpace, l131Phase2RefineSpace] at hp2B_lt ⊢; wr_omega
    · dsimp only [td, pLab, pT2, pT1, pT0, pGTC, pCTG, pInZ, pPrep, pP2A, capF,
        l131RunPhase2ASpace, l131Phase2PrepSpace] at hp2A_lt ⊢; wr_omega
  have hEll : ∀ ell ∈ [2, u.σ + 5],
      let cs := layerCoords u.d.h ell
      WallCoordCycleValid u.d.gHV u.d.gHE u.d.gVV u.d.gVE u.gToComp u.d.Q u.d.rInt u.d.jInt
        (cs.map Prod.fst) (cs.map Prod.snd) ∧
      (layerRawEs u.d u.gToComp ell).length ≤ u.G.n ∧
      (∀ v ∈ layerRawVs u.d ell, v < td.isNode.length) ∧
      (∀ e ∈ layerRawEs u.d u.gToComp ell, e < td.eToC.length ∧ td.eToC.getD e 0 < td.cells.length ∧
        ((td.cells[td.eToC.getD e 0]?.map (fun c => c.ports.length)).getD 0 = 2 →
          td.base (td.eToC.getD e 0) + 4 ≤ td.M_fin.F) ∧
        ((td.cells[td.eToC.getD e 0]?.map (fun c => c.ports.length)).getD 0 = 3 →
          td.base (td.eToC.getD e 0) + 12 ≤ td.M_fin.F)) := by
    intro ell hell
    have h12 : 1 ≤ ell ∧ ell ≤ u.σ + 7 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hell; rcases hell with rfl | rfl <;> wr_omega
    obtain ⟨_, _, _, hWCV, hlen, hv_lt, he_ok⟩ := hC_all_full ell h12.1 h12.2
    refine ⟨hWCV, hlen, fun v hv => hisN_len.symm ▸ hv_lt v hv, fun e he => ?_⟩
    obtain ⟨hem, hci_lt⟩ := he_ok e he
    refine ⟨heToC_len.symm ▸ hem, hci_lt, ?_⟩
    have hne : u.eToC.getD e 0 ≠ u.iCore := by
      intro hEq
      have hAv : Rendition.AvoidsCenter u.R_cyl ⟨layerRawVs u.d ell, layerRawEs u.d u.gToComp ell⟩ := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hell
        rcases hell with rfl | rfl; exact hAve; exact hAvw
      let j_cell := Rendition.cellOfEdge hR_cyl hem
      have hjm : e ∈ u.R_cyl.cells[j_cell].edges := Rendition.cellOfEdge_mem hR_cyl hem
      have hj_eq : u.eToC.getD e 0 = j_cell.1 :=
        heToC ⟨j_cell.1, hR0_len ▸ j_cell.2⟩ e (hR0_edges j_cell ▸ hjm)
      have hjc : j_cell.1 = u.iCore := hj_eq.symm.trans hEq
      have hi_R : u.iCore < u.R_cyl.cells.length := hR0_len.symm ▸ hi_core
      have hfin : j_cell = ⟨u.iCore, hi_R⟩ := Fin.ext hjc
      have hjm' : e ∈ (u.R_cyl.cells[u.iCore]'hi_R).edges := by rw [hfin] at hjm; exact hjm
      exact hAv hi_R e he hjm'
    have hcf_lt : (u.R0.cells[u.eToC.getD e 0]'hci_lt).face < u.M₀.F := by
      have hci_s0 : u.eToC.getD e 0 < u.s₀.R.cells.length := by
        change u.eToC.getD e 0 < nC; rw [← hR0_cells_len]; exact hci_lt
      have hcf0 := (hcells_ok _ (List.getElem_mem hci_s0)).2.2.2
      change ((u.s₀.R.cells.map _)[u.eToC.getD e 0]'hci_lt).face < u.s₀.R.map.F
      simpa [List.getElem_map] using hcf0
    have hdb := diskRefineBase_add_le_F u.M₀ u.R0.cells u.iCore (u.eToC.getD e 0) hci_lt hne hcf_lt
    change ((u.R0.cells[u.eToC.getD e 0]?.map _).getD 0 = 2 → _ ≤ T.map.F) ∧
      ((u.R0.cells[u.eToC.getD e 0]?.map _).getD 0 = 3 → _ ≤ T.map.F)
    rw [hT_map']; exact hdb
  have htr2_eq : layerTrackFlags u.d u.gToComp td 2 = Γ_e.map Fin.val := by
    have h1 : layerTrackFlags u.d u.gToComp td 2 =
        layerTrackFlags u.d u.gToComp
          ⟨u.M_fin, u.R0.cells, diskRefineBase u.M₀ u.R0.cells u.iCore,
           isNodeTablePrefix u.R0.map u.G.n u.R0.map.F, u.eToC, 0, 0, 0, 0, 0, 0⟩ 2 := by
      simp only [layerTrackFlags_def, layerTrackPos_def, td, hT_map']
    exact h1.trans htr_e
  have htrW_eq : layerTrackFlags u.d u.gToComp td (u.σ + 5) = Γ_w.map Fin.val := by
    have h1 : layerTrackFlags u.d u.gToComp td (u.σ + 5) =
        layerTrackFlags u.d u.gToComp
          ⟨u.M_fin, u.R0.cells, diskRefineBase u.M₀ u.R0.cells u.iCore,
           isNodeTablePrefix u.R0.map u.G.n u.R0.map.F, u.eToC, 0, 0, 0, 0, 0, 0⟩ (u.σ + 5) := by
      simp only [layerTrackFlags_def, layerTrackPos_def, td, hT_map']
    exact h1.trans htr_w
  have hps2_len : (layerTrackPos u.d td 2).length = Γ_e.length := by
    have h1 := congrArg List.length htr2_eq
    simp only [layerTrackFlags_def, traceGroundedList, List.length_map, List.length_range] at h1
    exact h1
  have hpsW_len : (layerTrackPos u.d td (u.σ + 5)).length = Γ_w.length := by
    have h1 := congrArg List.length htrW_eq
    simp only [layerTrackFlags_def, traceGroundedList, List.length_map, List.length_range] at h1
    exact h1
  have hGe_le : Γ_e.length ≤ u.G.n := by
    rw [← hps2_len, layerTrackPos_def]
    have h1 : (nodePositionsNat td.isNode (layerRawVs u.d 2) (layerRawVs u.d 2).length).length ≤
        (layerRawVs u.d 2).length := by
      simpa [nodePositionsNat] using List.length_filter_le
        (fun t => decide (td.isNode.getD ((layerRawVs u.d 2).getD t 0) 0 ≠ 0))
        (List.range (layerRawVs u.d 2).length)
    have h2 : (layerRawVs u.d 2).length = (layerRawEs u.d u.gToComp 2).length :=
      (hC_all_full 2 (by wr_omega) (by wr_omega)).2.1.2.1.symm
    have h3 : (layerRawEs u.d u.gToComp 2).length ≤ u.G.n :=
      (hC_all_full 2 (by wr_omega) (by wr_omega)).2.2.2.2.1
    dsimp only at h1 ⊢; wr_omega
  have hiCore_cf : u.iCore < (u.R0.cells.map Cell.face).length := by rw [List.length_map]; exact hi_core
  have hfCen_lt : (u.R0.cells.map Cell.face)[u.iCore]'hiCore_cf < T.map.F := by
    rw [List.getElem_map]; exact hT_cen ▸ T.centerFlag.2
  let p2W : List ℕ := [u.s₀.outPtr, rLen, u.s₀.ovPtr, oeLen, u.σ, pGTC, pT0, pT1, pT2, pLab, pIsN, u.s₀.R.map.F]
  let refW : List ℕ := l131Phase2RefinePtrs nC rLen oeLen pRefBuf
  let outA : List ℕ := l131Phase3TracePtrsA u.G.n h (pP3Tr + 12)
  let outL : List ℕ := [Γ_e.length, Γ_w.length]
  let pGe := (pP3Tr + 12) + 4 + 8 * h + 8 * h + (u.G.n + 1) + (u.G.n + 1) + (u.G.n + 1) + (u.G.n + 1)
  let pPeel1 := pGe + (u.G.n + 1) + (u.G.n + 1)
  let sP1 : L131RunPhase3Peel1Input :=
    ⟨T.map, Γ_e, u.R0.cells.map Cell.face, u.G.n, u.iCore, hiCore_cf, hfCen_lt,
     pT0, pT1, pT2, pLab, pCF, pGe, pPeel1, pP2, pP2B, pRes2, pP3Tr, pP3P1,
     p2W, refW, outA, outL⟩
  let F_frame : Assn :=
    l131BaseGZAssn u * Assn.list (pP2A + 11) (l131Phase2PrepPtrs u.G.n u.G.m oeLen rLen pPrep) *
    Assn.list pInZ (markSliceFold u.zList 0 1 (List.replicate u.G.n 0) u.zCnt) *
    Assn.list pCTG (u.origE.map fun d => (delEdgeToG u.G u.Z).getD d 0) *
    Assn.list pPD (targets nC fun i => (u.R0.cells.getD i emptyCell).ports) *
    Assn.adj pVO pVD nC (fun i => (u.R0.cells.getD i emptyCell).verts) *
    Assn.adj pEO pED nC (fun i => (u.R0.cells.getD i emptyCell).edges) *
    Assn.list pSh (cShrunkPref u.M₀ u.R0.cells u.iCore u.R0.cells.length)
  have hF_eq : T.map.F = u.M_fin.F := congrArg (fun M : NodeMap => M.F) hT_map'
  have hCost_le : l131Stage3ACost sTr.d.h sTr.n sP1.M_fin.F sP1.Γ_e.length ≤
      l131Stage3ACost h u.G.n u.M_fin.F u.G.n := by
    change l131Stage3ACost h u.G.n T.map.F Γ_e.length ≤ l131Stage3ACost h u.G.n u.M_fin.F u.G.n
    dsimp only [l131Stage3ACost, l131RunPhase3Peel1Cost, l131PeelRunWithFacesCost, peelFromDescCost,
      peelMapSideCost, peelMapScanCost, peelMapBuildCost, markCycleFlagsCost, traceSideScanCost,
      alignCycleBySideCost, collectKeptFlagsCost, copyPeeledTablesCost, rewirePeelT1Cost]
    wr_omega
  have hcore := l131Stage3A_core hTr hP1 sTr sP1 u.pBuf pP2A pNext2 pS3A
    (l131Stage3ACost h u.G.n u.M_fin.F u.G.n)
    (pPD + start (fun i => (u.R0.cells.getD i emptyCell).ports) nC)
    (rLen - start (fun i => (u.R0.cells.getD i emptyCell).ports) nC)
    (pVD + start (fun i => (u.R0.cells.getD i emptyCell).verts) nC)
    (rLen - start (fun i => (u.R0.cells.getD i emptyCell).verts) nC)
    (pED + start (fun i => (u.R0.cells.getD i emptyCell).edges) nC)
    (rLen - start (fun i => (u.R0.cells.getD i emptyCell).edges) nC)
    u.prepIn.metaWords F_frame hCost_le
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    hdFits htdFits (by dsimp only [L131Stage2Input.d, sTr]; wr_omega) hEll htr2_eq htrW_eq hps2_len hpsW_len
    T.valid T.sphere (T.fullTrace_isCycle hR_cyl hGe hAve) (by change Γ_e.length ≤ u.G.n + 1; wr_omega)
    (by dsimp only [l131Stage2Space, l131Stage2ASpace] at hpS2Buf; wr_omega)
    (by dsimp only [pP2A, l131RunPhase2ASpace, l131Phase2PrepSpace] at hp2A_lt ⊢; wr_omega)
    (by dsimp only [sTr, pWD, l131Stage2Space, l131Stage2ASpace] at hpS2Buf ⊢; wr_omega)
    (by dsimp only [sP1, pP2B, l131RunPhase2BSpace, l131Phase2RefineSpace] at hp2B_lt ⊢; wr_omega)
    (by dsimp only [sTr]; have : u.gToComp.length = u.G.m := by dsimp only [L131Stage2Input.gToComp]; rw [invEdgeTable_length]
        rw [this]; dsimp only [pGTC, pCTG, pInZ, pPrep, pP2A, capF, l131RunPhase2ASpace, l131Phase2PrepSpace] at hp2A_lt ⊢; wr_omega)
    (by dsimp only [sP1, pT0, pGTC, pCTG, pInZ, pPrep, pP2A, capF, l131RunPhase2ASpace, l131Phase2PrepSpace] at hp2A_lt ⊢; wr_omega)
    (by dsimp only [sP1, pT1, pT0, pGTC, pCTG, pInZ, pPrep, pP2A, capF, l131RunPhase2ASpace, l131Phase2PrepSpace] at hp2A_lt ⊢; wr_omega)
    (by dsimp only [sP1, pT2, pT1, pT0, pGTC, pCTG, pInZ, pPrep, pP2A, capF, l131RunPhase2ASpace, l131Phase2PrepSpace] at hp2A_lt ⊢; wr_omega)
    (by dsimp only [sP1, pLab, pT2, pT1, pT0, pGTC, pCTG, pInZ, pPrep, pP2A, capF, l131RunPhase2ASpace, l131Phase2PrepSpace] at hp2A_lt ⊢; wr_omega)
    (by change pS3A + l131Stage3ASpace u.G.n h T.map.F < 2 ^ w; rw [hF_eq]; exact hpS3ABuf)
  have hPreEq :
      l131Stage2OutAssn u * Assn.free pS3A (l131Stage3ASpace u.G.n h u.M_fin.F) =
      ([F_frame,
        Assn.free (pPD + start (fun i => (u.R0.cells.getD i emptyCell).ports) nC)
          (rLen - start (fun i => (u.R0.cells.getD i emptyCell).ports) nC),
        Assn.free (pVD + start (fun i => (u.R0.cells.getD i emptyCell).verts) nC)
          (rLen - start (fun i => (u.R0.cells.getD i emptyCell).verts) nC),
        Assn.free (pED + start (fun i => (u.R0.cells.getD i emptyCell).edges) nC)
          (rLen - start (fun i => (u.R0.cells.getD i emptyCell).edges) nC),
        Assn.list u.pBuf [sTr.pWD, pP2A, sP1.pRef12, pNext2], Assn.list pP2A u.prepIn.metaWords,
        Assn.list sP1.pP2 sP1.p2W, Assn.list sP1.pRef12 sP1.refW,
        Assn.list sP1.pRes2 [sP1.iCore, sP1.M_fin.F],
        sTr.d.assn sTr.pWD, sTr.td.assn sTr.pTD, Assn.list sTr.pGTC sTr.gToComp,
        Assn.list sP1.pT0 (mapT0Table sP1.M_fin.toMap),
        Assn.list sP1.pT1 (mapT1Table sP1.M_fin.toMap),
        Assn.list sP1.pT2 (mapT2Table sP1.M_fin.toMap),
        Assn.free pS3A (l131Stage3ASpace sTr.n sTr.d.h sP1.M_fin.F)] : List Assn).prod := by
    unfold l131Stage2OutAssn l131P2ASurvAssn l131P2BSurvAssn l131P2BCellsAssn l131MapPrefixAssn
      TracedMapDesc.assn TracedMapDesc.words cBasePref
    simp only [List.prod_cons, List.prod_nil, mul_one, F_frame, sTr, sP1, td, p2W, refW,
      hT_map', hR0_cells_len, Assn.adj]
    dsimp only [pWD, pP2A, pP2B, pNext2, pPrep, pInZ, pCTG, pGTC, pT0, pT1, pT2, pLab, pIsN,
      pP2, pTD, pRes2, pRefBuf, pPO, pPD, pVO, pVD, pEO, pED, pCF, pEC, pBase, pSh,
      rLen, capF, oeLen, nC, h, L131Stage2Input.eToC]
    rw [show u.d.h = 6 * u.σ + 21 from rfl]; ac_rfl
  dsimp only [l131Stage3A] at hcore
  refine (hcore.tri.mono_pre fun ρ => ?_).mono_post fun o ρ => ?_
  · refine Assn.mul_le_mul_of_le le_rfl (le_of_eq ?_)
    simp only [List.prod_cons, List.prod_nil, mul_one] at hPreEq ⊢
    exact hPreEq
  · simp only [Spec.withCost, l131Stage3ASpec]
    refine iSup_le fun side₁ => ?_
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨ho, hsLen, hside₁, hs01⟩ => ?_
    have hfCen_eq : (⟨(u.R0.cells.map Cell.face)[u.iCore]'hiCore_cf, hfCen_lt⟩ : Fin T.map.F) = T.centerFlag := by
      apply Fin.ext; simp only [List.getElem_map]; exact hT_cen.symm
    have hside₁' : ∀ z : Fin T.map.F, side₁.getD z.1 0 = 1 ↔
        T.map.toMap.SameFaceSide Γ_e T.centerFlag z := fun z => by
      rw [← hfCen_eq]; exact hside₁ z
    obtain ⟨hf_e_lt, hf_ext_lt, hMs_v, hMs_χ, hGws_cyc⟩ :=
      lemma131_peel1_bounds u.hG u.hσ u.W₀ u.a₀ u.hdisjZ u.hFT.1 u.hFT.2.1
        hR0_len hR0_ports hR0_verts hR0_edges hR0_pcomp hR_cyl hOrd hCyl T hT_lab_comp
        (hC_all_full 2 (by wr_omega) (by wr_omega)).1 (hC_all_full 2 (by wr_omega) (by wr_omega)).2.1
        (hC_all_full (u.σ + 5) (by wr_omega) (by wr_omega)).1 hsep_e hper_e hsep_w hCw_in_e
        side₁ hside₁'
    let o3a : L131Stage3AOut u :=
      ⟨hi_core, hR0_len, hR0_ports, hR0_verts, hR0_edges, hR0_pcomp, hR_cyl, hOrd, hCyl,
       T, hT_map, hT_F_le, hT_lab_comp, hT_out, hT_cen, hT_shr,
       fun ℓ h1 h2 => ⟨(hC_all_full ℓ h1 h2).1, (hC_all_full ℓ h1 h2).2.1, (hC_all_full ℓ h1 h2).2.2.1⟩,
       hGe, hAve, hG3, hAv3, hGw, hAvw, hG6, hAv6, hsep_e, hlab_e, hper_e,
       hsep_w, hlab_w, hlab_3, hlab_6, hCw_in_e, h3_in_e, h6_in_w, h6_in_e,
       side₁, hsLen, hside₁', hs01, hf_e_lt, hf_ext_lt, hMs_v, hMs_χ, hGws_cyc⟩
    have hAl_eq : T.map.toMap.alignCycleToSide Γ_e
        ⟨(u.R0.cells.map Cell.face)[u.iCore]'hiCore_cf, hfCen_lt⟩ = o3a.Γ_e' := by
      rw [hfCen_eq]; exact (alignCycleBySide_eq Γ_e T.centerFlag side₁ hside₁').symm
    have hfE_eq : (oldToNewTable T.map.toMap side₁).getD
        (T.map.t2 ((T.map.toMap.alignCycleToSide Γ_e
          ⟨(u.R0.cells.map Cell.face)[u.iCore]'hiCore_cf, hfCen_lt⟩).getD 0
          ⟨(u.R0.cells.map Cell.face)[u.iCore]'hiCore_cf, hfCen_lt⟩)).1 0 = o3a.f_e.1 := by
      have hpos : 0 < o3a.Γ_e'.length := by
        rw [← hAl_eq, Map.alignCycleToSide_length]; exact (T.fullTrace_isCycle hR_cyl hGe hAve).1
      have hget0 : (T.map.toMap.alignCycleToSide Γ_e
          ⟨(u.R0.cells.map Cell.face)[u.iCore]'hiCore_cf, hfCen_lt⟩).getD 0
          ⟨(u.R0.cells.map Cell.face)[u.iCore]'hiCore_cf, hfCen_lt⟩ = o3a.Γ_e'[0]'hpos := by
        rw [hAl_eq, List.getD_eq_getElem _ _ hpos]
      rw [hget0]
      have hmem : T.map.t2 (o3a.Γ_e'[0]'hpos) ∈ o3a.kept₁ := List.idxOf_lt_length_iff.mp hf_e_lt
      exact oldToNewTable_getD_eq T.map.toMap side₁ _ hmem
    have hfExt_eq : (oldToNewTable T.map.toMap side₁).getD
        ((u.R0.cells.map Cell.face)[u.iCore]'hiCore_cf) 0 = o3a.f_ext.1 := by
      have hval : (u.R0.cells.map Cell.face)[u.iCore]'hiCore_cf = T.centerFlag.1 := by
        simp only [List.getElem_map]; exact hT_cen.symm
      rw [hval]
      have hmem : T.centerFlag ∈ o3a.kept₁ := List.idxOf_lt_length_iff.mp hf_ext_lt
      exact oldToNewTable_getD_eq T.map.toMap side₁ _ hmem
    have hPostEq :
        F_frame * Assn.list u.pBuf [sTr.pWD, pP2A, sP1.pRef12, pNext2] * Assn.list pP2A u.prepIn.metaWords *
        Assn.list sP1.pP2 sP1.p2W * Assn.list sP1.pRef12 sP1.refW * sTr.d.assn sTr.pWD *
        Assn.list sTr.td.pPO (offsets sTr.td.cells.length fun k => (sTr.td.cells.getD k emptyCell).ports) *
        Assn.list sP1.pLab (nodeMapLabTable sP1.M_fin) *
        Assn.list pS3A [sP1.pP3Tr, sP1.pBuf, pS3A + l131Stage3ASpace sTr.n sTr.d.h sP1.M_fin.F] *
        Assn.list sP1.pP3Tr sP1.outA * Assn.list (sP1.pP3Tr + 10) sP1.outL *
        l131TraceScratchAssn (sP1.pP3Tr + 12) sTr.n sTr.d.h *
        Assn.list sP1.pGe (sP1.Γ_e.map Fin.val) * Assn.list (sP1.pGe + (sTr.n + 1)) (sTr.Γ_w.map Fin.val) *
        Assn.list (sP1.pBuf + 5) (l131PeelBufPtrs (sTr.n + 1) sP1.M_fin.F (sP1.pBuf + 18)) *
        Assn.list (sP1.pBuf + 15)
          [(concretePeelMap sP1.M_fin (sP1.M_fin.toMap.alignCycleToSide sP1.Γ_e ⟨sP1.cellFaces[sP1.iCore]'sP1.hiCore, sP1.hfCen⟩)
              (keptFlagsBySide sP1.M_fin.toMap side₁)).F,
           (oldToNewTable sP1.M_fin.toMap side₁).getD
             (sP1.M_fin.t2 ((sP1.M_fin.toMap.alignCycleToSide sP1.Γ_e ⟨sP1.cellFaces[sP1.iCore]'sP1.hiCore, sP1.hfCen⟩).getD 0
               ⟨sP1.cellFaces[sP1.iCore]'sP1.hiCore, sP1.hfCen⟩)).1 0,
           (oldToNewTable sP1.M_fin.toMap side₁).getD (sP1.cellFaces[sP1.iCore]'sP1.hiCore) 0] *
        Assn.list (sP1.pBuf + 18 + sP1.M_fin.F) side₁ *
        Assn.list (sP1.pBuf + 18 + sP1.M_fin.F + (sP1.M_fin.F + sP1.M_fin.F) + (sTr.n + 1) + sP1.M_fin.F)
          (oldToNewTable sP1.M_fin.toMap side₁) *
        l131MapPrefixAssn
          (sP1.pBuf + 18 + sP1.M_fin.F + (sP1.M_fin.F + sP1.M_fin.F) + (sTr.n + 1) + sP1.M_fin.F + sP1.M_fin.F)
          (sP1.pBuf + 18 + sP1.M_fin.F + (sP1.M_fin.F + sP1.M_fin.F) + (sTr.n + 1) + sP1.M_fin.F + sP1.M_fin.F + sP1.M_fin.F)
          (sP1.pBuf + 18 + sP1.M_fin.F + (sP1.M_fin.F + sP1.M_fin.F) + (sTr.n + 1) + sP1.M_fin.F + sP1.M_fin.F + sP1.M_fin.F + sP1.M_fin.F)
          (sP1.pBuf + 18 + sP1.M_fin.F + (sP1.M_fin.F + sP1.M_fin.F) + (sTr.n + 1) + sP1.M_fin.F + sP1.M_fin.F + sP1.M_fin.F + sP1.M_fin.F + sP1.M_fin.F)
          (concretePeelMap sP1.M_fin (sP1.M_fin.toMap.alignCycleToSide sP1.Γ_e ⟨sP1.cellFaces[sP1.iCore]'sP1.hiCore, sP1.hfCen⟩)
            (keptFlagsBySide sP1.M_fin.toMap side₁)) =
        l131Stage3APersistAssn u o3a pS3A * l131Stage3ATempAssn u o3a pS3A := by
      have h15 :
          [(concretePeelMap sP1.M_fin (sP1.M_fin.toMap.alignCycleToSide sP1.Γ_e ⟨sP1.cellFaces[sP1.iCore]'sP1.hiCore, sP1.hfCen⟩)
              (keptFlagsBySide sP1.M_fin.toMap side₁)).F,
           (oldToNewTable sP1.M_fin.toMap side₁).getD
             (sP1.M_fin.t2 ((sP1.M_fin.toMap.alignCycleToSide sP1.Γ_e ⟨sP1.cellFaces[sP1.iCore]'sP1.hiCore, sP1.hfCen⟩).getD 0
               ⟨sP1.cellFaces[sP1.iCore]'sP1.hiCore, sP1.hfCen⟩)).1 0,
           (oldToNewTable sP1.M_fin.toMap side₁).getD (sP1.cellFaces[sP1.iCore]'sP1.hiCore) 0] =
          [o3a.M_sph.F, o3a.f_e.1, o3a.f_ext.1] := by
        simp only [sP1, hfE_eq, hfExt_eq]; rw [hAl_eq]; rfl
      have hMp : concretePeelMap sP1.M_fin
            (sP1.M_fin.toMap.alignCycleToSide sP1.Γ_e ⟨sP1.cellFaces[sP1.iCore]'sP1.hiCore, sP1.hfCen⟩)
            (keptFlagsBySide sP1.M_fin.toMap side₁) = o3a.M_sph := by
        change concretePeelMap T.map (T.map.toMap.alignCycleToSide Γ_e ⟨_, hfCen_lt⟩) (keptFlagsBySide T.map.toMap side₁) = _
        rw [hAl_eq]; rfl
      have hEnd : pS3A + l131Stage3ASpace sTr.n sTr.d.h sP1.M_fin.F =
          pP3P1 + l131RunPhase3Peel1Space u.G.n o3a.T.map.F := by
        dsimp only [sTr, sP1, pP3P1, pP3Tr, l131Stage3ASpace, o3a, L131Stage2Input.d, h]; wr_omega
      have hTr_h : sTr.d.h = h := rfl
      rw [h15, hMp, hEnd, hTr_h]
      simp only [sP1, sTr, td, hR0_cells_len]
      have hLHS_o :
          F_frame * Assn.list u.pBuf [pWD, pP2A, pP2B, pNext2] * Assn.list pP2A u.prepIn.metaWords *
          Assn.list pP2 p2W * Assn.list pP2B refW * u.d.assn pWD *
          Assn.list pPO (offsets nC fun k => (u.R0.cells.getD k emptyCell).ports) *
          Assn.list pLab (nodeMapLabTable o3a.T.map) *
          Assn.list pS3A [pP3Tr, pP3P1, pP3P1 + l131RunPhase3Peel1Space u.G.n o3a.T.map.F] *
          Assn.list pP3Tr outA * Assn.list (pP3Tr + 10) [o3a.Γ_e.length, o3a.Γ_w.length] *
          l131TraceScratchAssn (pP3Tr + 12) u.G.n h *
          Assn.list pGe (o3a.Γ_e.map Fin.val) * Assn.list (pGe + (u.G.n + 1)) (o3a.Γ_w.map Fin.val) *
          Assn.list (pP3P1 + 5) (l131PeelBufPtrs (u.G.n + 1) o3a.T.map.F (pP3P1 + 18)) *
          Assn.list (pP3P1 + 15) [o3a.M_sph.F, o3a.f_e.1, o3a.f_ext.1] *
          Assn.list (pP3P1 + 18 + o3a.T.map.F) o3a.side₁ *
          Assn.list (pP3P1 + 18 + o3a.T.map.F + (o3a.T.map.F + o3a.T.map.F) + (u.G.n + 1) + o3a.T.map.F)
            (oldToNewTable o3a.T.map.toMap o3a.side₁) *
          l131MapPrefixAssn
            (pP3P1 + 18 + o3a.T.map.F + (o3a.T.map.F + o3a.T.map.F) + (u.G.n + 1) + o3a.T.map.F + o3a.T.map.F)
            (pP3P1 + 18 + o3a.T.map.F + (o3a.T.map.F + o3a.T.map.F) + (u.G.n + 1) + o3a.T.map.F + o3a.T.map.F + o3a.T.map.F)
            (pP3P1 + 18 + o3a.T.map.F + (o3a.T.map.F + o3a.T.map.F) + (u.G.n + 1) + o3a.T.map.F + o3a.T.map.F + o3a.T.map.F + o3a.T.map.F)
            (pP3P1 + 18 + o3a.T.map.F + (o3a.T.map.F + o3a.T.map.F) + (u.G.n + 1) + o3a.T.map.F + o3a.T.map.F + o3a.T.map.F + o3a.T.map.F + o3a.T.map.F)
            o3a.M_sph =
          l131Stage3APersistAssn u o3a pS3A * l131Stage3ATempAssn u o3a pS3A := by
        unfold l131Stage3APersistAssn l131Stage3ATempAssn l131R0CellsAdjAssn
        simp only [F_frame, p2W, refW, outA, pGe, hR0_cells_len, Assn.adj]
        dsimp only [pWD, pP2A, pP2B, pNext2, pPrep, pInZ, pCTG, pGTC, pT0, pT1, pT2, pLab, pIsN, pP2, pRefBuf,
          pPO, pPD, pVO, pVD, pEO, pED, pCF, pEC, pBase, pSh, pP3Tr, pP3P1, rLen, capF, oeLen, nC, h]
        ac_rfl
      exact hLHS_o
    refine le_iSup_of_le o3a ?_
    have hPostEq' : _ = l131Stage3APersistAssn u o3a pS3A * l131Stage3ATempAssn u o3a pS3A := hPostEq
    simp only [mul_assoc] at hPostEq' ⊢
    exact (le_of_eq hPostEq').trans (Assn.le_pure_mul ⟨trivial, ho⟩ le_rfl)

end MinorDecomp.Wall
