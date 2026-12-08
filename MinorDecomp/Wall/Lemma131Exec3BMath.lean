module

public import MinorDecomp.Wall.Lemma131Exec3A
import MinorDecomp.Wram.FastArithHook

/-!
# Stage-3B Specification and Mathematical Bridges (`l131Stage3B`) for Lemma 13.1

Defines the Stage-3B coordinators (`l131Stage3B_hi`, `l131Stage3B`), output heap invariant
`l131Stage3BOutAssn`, specification `l131Stage3BSpec`, and pure mathematical bridge `s3b_math_facts`
connecting the Word-RAM sphere-rendition arrays (`Ω_e`, `Γ_work_sph`, `keptSphIdxs`, `cellFace₁`,
`c_e.edges`, `omM`, `c_e.verts`, `R_sph.encode`) to `concreteSphereRend` and
`concreteSphereCenterCell` for **Lemma 13.1** (`lem:wall-state`, Section 13) of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026).
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor

/-! ## 1. `Affine` Instances and Stage-3B Coordinators -/

public instance l131Affine_sphPostReadAssn {s : L131SphPostInput} :
    Affine (l131SphPostReadAssn s) := by
  unfold l131SphPostReadAssn; infer_instance

@[expose] public section

def l131Stage3BSpace (lenE lenW nC n m rLen : ℕ) : ℕ :=
  4 + l131RunPhase3SphPESpace lenE lenW nC m +
  l131RunPhase3SphVSpace n + l131RunPhase3SphEmitSpace (l131CapR rLen n m)

def l131Stage3BHiCost (lenE fSph kSph totV1 n rLen m : ℕ) : ℕ :=
  l131RunPhase3SphVCost lenE fSph kSph totV1 n +
  l131RunPhase3SphEmitCost (l131CapR rLen n m) kSph + 220

def l131Stage3BCost (lenE lenW nC m rLen n fSph kSph totE1 totV1 : ℕ) : ℕ :=
  l131RunPhase3SphPECost lenE lenW nC m kSph totE1 +
  l131Stage3BHiCost lenE fSph kSph totV1 n rLen m + 340

/-- Compute `l131CapR rLen n m = 20 * rLen + 2 * n + 2 * m + 20` via repeated additions. -/
wram_def l131CalcCapR (rLen, n, m) {
  r2 := rLen + rLen; r4 := r2 + r2; r20 := r4 + r4 + r4 + r4 + r4
  capR := r20 + n + n + m + m + 20
  return capR
}

def l131CalcCapRSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (rLen, n, m) args =>
    ⌜args = [rLen, n, m] ∧ l131CapR rLen n m < 2 ^ w⌝
  post := fun (rLen, n, m) args ret =>
    ⌜args = [rLen, n, m] ∧ ret = l131CapR rLen n m⌝

/-- Second half of Stage 3B: runs `l131RunPhase3SphV` and `l131RunPhase3SphEmit`, writes
`[p3B1, p3BV, p3BE, pNext]` to `pBuf + 0..3`, and returns `pNext`. -/
wram_def l131Stage3BHi (sphVP sphEmitP : ℕ) (pP2A, pP2B, pP3Tr, pP3P1, p3B1, p3BV, capR, pBuf) {
  pP2Ptr := pP2A + 11
  p3BE := sphVP(pP2A, pP2Ptr, pP2B, pP3Tr, pP3P1, p3B1, p3BV)
  pVOut := p3BV + 10
  pNext := sphEmitP(pP2B, pP3Tr, pP3P1, p3B1, pVOut, capR, p3BE)
  mem[pBuf + 0] := p3B1; mem[pBuf + 1] := p3BV; mem[pBuf + 2] := p3BE; mem[pBuf + 3] := pNext
  return pNext
}

/-- Run Stage 3B (`l131CalcCapR`, `l131RunPhase3SphPE`, `l131Stage3BHi`) inside `pBuf`, writing
`[p3B1, p3BV, p3BE, pNext]` at `pBuf + 0..3` and returning `pNext`. -/
wram_def l131Stage3B (calcCapRP sphPEP hiP : ℕ) (pS2, pS3A, pBuf) {
  pP2A := mem[pS2 + 1]; pP2B := mem[pS2 + 2]
  pP2Ptr := pP2A + 11; pP2 := pP2A + 21
  pP3Tr := mem[pS3A + 0]; pP3P1 := mem[pS3A + 1]
  n := mem[pP2A + 1]; m := mem[pP2A + 2]; rLen := mem[pP2 + 1]
  capR := calcCapRP(rLen, n, m)
  p3B1 := pBuf + 4
  p3BV := sphPEP(pP2A, pP2Ptr, pP2, pP2B, pP3Tr, pP3P1, p3B1)
  pNext := hiP(pP2A, pP2B, pP3Tr, pP3P1, p3B1, p3BV, capR, pBuf)
  return pNext
}

structure L131Stage3BInput where
  u : L131Stage2Input
  o : L131Stage3AOut u
  (pS3A pS3B : ℕ)

/-- Persistent heap state produced by Stage 3B (carrying `l131Stage3APersistAssn` plus all live
sphere-rendition outputs and discarding `l131Stage3ATempAssn`). -/
noncomputable def l131Stage3BOutAssn (s : L131Stage3BInput) : Assn :=
  let u := s.u; let o := s.o
  let rLen := u.s₀.R.encode.length; let nC := u.s₀.R.cells.length
  let lenE := o.Γ_e.length; let lenW := o.Γ_w.length
  let capR := l131CapR rLen u.G.n u.G.m
  let p3B1 := s.pS3B + 4
  let p3BV := p3B1 + l131RunPhase3SphPESpace lenE lenW nC u.G.m
  let p3BE := p3BV + l131RunPhase3SphVSpace u.G.n
  let pNext3B := p3BE + l131RunPhase3SphEmitSpace capR
  let pPEBuf := p3B1 + 29
  let pOmE := pPEBuf + 4; let pGws := pOmE + lenE
  let pKept := pGws + lenW; let pCF1 := pKept + nC
  let pCeE := pCF1 + nC + u.G.m + 3 + (nC + 1) + nC + u.G.m
  let pOmM := p3BV + 14; let pCeV := pOmM + u.G.n + u.G.n
  let pRsph := p3BE + 23
  l131Stage3APersistAssn u o s.pS3A *
  Assn.list s.pS3B [p3B1, p3BV, p3BE, pNext3B] *
  Assn.list (p3B1 + 15) (l131Phase3SphPEPtrs lenE lenW nC u.G.m pPEBuf) *
  Assn.list (p3B1 + 27) [o.keptSphIdxs.length, o.c_e.edges.length] *
  Assn.list pOmE o.Ω_e *
  Assn.list pGws (o.Γ_work_sph.map Fin.val) *
  Assn.list pKept (o.keptSphIdxs.map Fin.val) *
  Assn.list pCF1 (mapFacesPref (cShrunkPref u.M₀ u.R0.cells u.iCore u.R0.cells.length)
    (oldToNewTable o.T.map.toMap o.side₁) nC) *
  Assn.list pCeE o.c_e.edges *
  Assn.list (p3BV + 10) [pOmM, pCeV, o.c_e.verts.length, p3BE] *
  Assn.list pOmM o.omM *
  Assn.list pCeV o.c_e.verts *
  Assn.list (p3BE + 21) [pRsph, o.R_sph.encode.length] *
  Assn.list pRsph o.R_sph.encode

def l131Stage3BSpec (w : ℕ) : Spec L131Stage3BInput where
  pre := fun s args =>
    let u := s.u; let o := s.o
    let rLen := u.s₀.R.encode.length; let nC := u.s₀.R.cells.length; let oeLen := u.origE.length
    let h := 6 * u.σ + 21; let lenE := o.Γ_e.length; let lenW := o.Γ_w.length
    ⌜args = [u.pBuf, s.pS3A, s.pS3B] ∧ 1 < 2 ^ w ∧
      u.Z.card = u.zCnt ∧
      (∀ i : Fin u.zCnt, u.zList.getD i.1 0 ∈ u.Z) ∧
      Function.Injective (fun i : Fin u.zCnt => u.zList.getD i.1 0) ∧
      u.pG + u.G.encode.length < 2 ^ w ∧
      u.pBuf + l131Stage2Space u.G.n u.G.m oeLen rLen nC < 2 ^ w ∧
      s.pS3A + l131Stage3ASpace u.G.n h o.T.map.F < 2 ^ w ∧
      s.pS3B + l131Stage3BSpace lenE lenW nC u.G.n u.G.m rLen < 2 ^ w⌝ *
    l131Stage3APersistAssn u o s.pS3A * l131Stage3ATempAssn u o s.pS3A *
    Assn.free s.pS3B (l131Stage3BSpace lenE lenW nC u.G.n u.G.m rLen)
  post := fun s args ret =>
    let u := s.u; let o := s.o
    let rLen := u.s₀.R.encode.length; let nC := u.s₀.R.cells.length
    let lenE := o.Γ_e.length; let lenW := o.Γ_w.length
    ⌜args = [u.pBuf, s.pS3A, s.pS3B] ∧
      ret = s.pS3B + l131Stage3BSpace lenE lenW nC u.G.n u.G.m rLen⌝ *
    l131Stage3BOutAssn s

/-! ## 2. Pure Mathematical Bridges for Stage 3B -/

structure S3B_Math (u : L131Stage2Input) (o : L131Stage3AOut u) : Prop where
  hinZ_len : (markSliceFold u.zList 0 1 (List.replicate u.G.n 0) u.zCnt).length = u.G.n
  hinZ_le1 : ∀ v < u.G.n, (markSliceFold u.zList 0 1 (List.replicate u.G.n 0) u.zCnt).getD v 0 ≤ 1
  hP_le : start (fun i => (u.R0.cells.getD i emptyCell).ports) u.s₀.R.cells.length ≤ u.s₀.R.encode.length
  hV_le : start (fun i => (u.R0.cells.getD i emptyCell).verts) u.s₀.R.cells.length ≤ u.s₀.R.encode.length
  hE_le : start (fun i => (u.R0.cells.getD i emptyCell).edges) u.s₀.R.cells.length ≤ u.s₀.R.encode.length
  hkept_eq : filterCellsPref (cShrunkPref u.M₀ u.R0.cells u.iCore u.R0.cells.length) o.side₁ u.R0.cells.length =
    o.keptSphIdxs.map Fin.val
  hOmE_eq : (o.Γ_e.map Fin.val).map (fun x => (nodeMapLabTable o.T.map).getD x 0) = o.Ω_e
  hGws_eq : (o.Γ_w.map Fin.val).map (fun x => (oldToNewTable o.T.map.toMap o.side₁).getD x 0) =
    o.Γ_work_sph.map Fin.val
  hcell_e_lt : ∀ i : Fin u.R0.cells.length, ∀ j ∈ u.R0.cells[i].edges,
    j < (compEdgeToG u.G u.Z u.s₀.M_comp).length ∧ (compEdgeToG u.G u.Z u.s₀.M_comp).getD j 0 < u.G.m
  hceE_eq : centerEdgesPref u.G (markSliceFold u.zList 0 1 (List.replicate u.G.n 0) u.zCnt)
    (markCellsMappedFold (o.keptSphIdxs.map Fin.val) (fun i => (u.R0.cells.getD i emptyCell).edges)
      (compEdgeToG u.G u.Z u.s₀.M_comp) 1 (List.replicate u.G.m 0) o.keptSphIdxs.length) u.G.m = o.c_e.edges
  hMs_some : ∀ z : Fin o.M_sph.F, ∃ v < u.G.n, o.M_sph.lab z = some v
  hceV_eq : centerVertsPref (markSliceFold u.zList 0 1 (List.replicate u.G.n 0) u.zCnt) o.omM
    (sphereVMark ⟨o.Ω_e, nodeMapLabTable o.M_sph, o.keptSphIdxs.map Fin.val, u.R0.cells.length, u.G.n,
      fun i => (u.R0.cells.getD i emptyCell).verts⟩) u.G.n = o.c_e.verts
  hRsph_eq : (o.M_sph.encode ++ (o.keptSphIdxs.length + 1) :: o.c_e.encode) ++
    (EmitSphOrdInput.mk (o.keptSphIdxs.map Fin.val) u.R0.cells.length
      (fun i => (u.R0.cells.getD i emptyCell).ports) (fun i => (u.R0.cells.getD i emptyCell).verts)
      (bucketList (markCellsMappedFold (o.keptSphIdxs.map Fin.val) (fun i => (u.R0.cells.getD i emptyCell).edges)
        (compEdgeToG u.G u.Z u.s₀.M_comp) 1 (List.replicate u.G.m 0) o.keptSphIdxs.length) u.G.m)
      (mapFacesPref (cShrunkPref u.M₀ u.R0.cells u.iCore u.R0.cells.length)
        (oldToNewTable o.T.map.toMap o.side₁) u.R0.cells.length)
      (o.M_sph.encode ++ (o.keptSphIdxs.length + 1) :: o.c_e.encode) 0).encoded o.keptSphIdxs.length =
    o.R_sph.encode
  hGe_le : o.Γ_e.length ≤ u.G.n
  hGw_le : o.Γ_w.length ≤ u.G.n
  hOmL : o.Ω_e.length = o.Γ_e.length
  hRsph_len : o.R_sph.encode.length ≤ l131CapR u.s₀.R.encode.length u.G.n u.G.m
  hOmE_lt : ∀ v ∈ o.Ω_e, v < u.G.n
  hfV_lt : ∀ i ∈ o.keptSphIdxs.map Fin.val, i < u.s₀.R.cells.length ∧
    ∀ v ∈ (u.R0.cells.getD i emptyCell).verts, v < u.G.n
  hk_le_nC : o.keptSphIdxs.length ≤ u.s₀.R.cells.length
  hF_le_capF : o.T.map.F ≤ 4 * u.s₀.R.encode.length
  hMsF_le_F : o.M_sph.F ≤ o.T.map.F
  hsh_lt : ∀ fc ∈ cShrunkPref u.M₀ u.R0.cells u.iCore u.R0.cells.length, fc < o.T.map.F

end

public theorem l131CalcCapR_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131CalcCapR) :
    Meets w p f ((l131CalcCapRSpec w).withCost fun _ _ => 100) := by
  sep_enter ⟨rLen, n, m⟩ with hcap
  dsimp only [l131CapR] at hcap
  sep_step; sep_step; (try subst r4); sep_step; (try subst r20)
  sep_step; (try subst capR)
  sep_step
  · dsimp only [l131CapR]; wr_omega

public lemma s3b_math_facts (u : L131Stage2Input) (o : L131Stage3AOut u)
    (hZcard : u.Z.card = u.zCnt)
    (hZmem : ∀ i : Fin u.zCnt, u.zList.getD i.1 0 ∈ u.Z)
    (hZinj : Function.Injective (fun i : Fin u.zCnt => u.zList.getD i.1 0)) :
    S3B_Math u o := by
  let inZ := markSliceFold u.zList 0 1 (List.replicate u.G.n 0) u.zCnt
  let ctg := compEdgeToG u.G u.Z u.s₀.M_comp
  let fP := fun i => (u.R0.cells.getD i emptyCell).ports
  let fV := fun i => (u.R0.cells.getD i emptyCell).verts
  let fE := fun i => (u.R0.cells.getD i emptyCell).edges
  have hR0_len' : u.R0.cells.length = u.s₀.R.cells.length := List.length_map _
  obtain ⟨hinZ_len, hinZ_le1, hinZ_iff⟩ := markSliceFold_zList_spec (nG := u.G.n) hZcard hZmem hZinj
  obtain ⟨_, hcomp_len, _, _, _, _, hP_le, hV_le, hE_le, _, _, _, _, _, _⟩ :=
    l131Stage2_slot0_facts u.hG u.hσ u.W₀ u.a₀ u.hdisjZ u.hFT u.d rfl rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨_, _, edgeToG, hctg_eq, hctg_inj, _, _, _⟩ :=
    invEdgeTable_compEdgeToG_inv u.hG (by wr_omega : 2 ≤ 6 * u.σ + 21)
      (candSubwallInterior (by wr_omega : 3 ≤ 6 * u.σ + 21) u.W₀ u.a₀) u.hdisjZ u.hFT.1 u.hFT.2.1
  let shrunk : Fin u.R0.cells.length → Fin o.T.map.F := fun i =>
    o.T.shrunkFace (fun _ => false) ⟨i.1, o.hR0_len.symm ▸ i.2⟩
  have hsh_eq : ∀ i : Fin u.R0.cells.length, (shrunk i).1 = diskRefineShrunk u.M₀ u.R0.cells u.iCore i.1 :=
    fun i => o.hT_shr ⟨i.1, o.hR0_len.symm ▸ i.2⟩
  have hkept_eq := filterCellsPref_eq_keptSphIdxs shrunk hsh_eq o.side₁
  have hOmE_eq := mapLookup_lab_eq_filterMap o.T.map o.Γ_e o.hlab_e
  have hGw_in_k1 : ∀ c ∈ o.Γ_w, c ∈ o.kept₁ := fun c hc => by
    simp only [L131Stage3AOut.kept₁, keptFlagsBySide, List.mem_filter, List.mem_finRange, true_and,
      Bool.or_eq_true, beq_iff_eq]
    exact Or.inl ((o.hside₁ c).mpr (Relation.EqvGen.symm _ _ (o.hCw_in_e c hc)))
  have hGws_eq := mapLookup_otn_eq_map_fin o.T.map o.Γ_e' o.side₁ o.Γ_w o.f_e hGw_in_k1
  have hEdgeLt : ∀ (i : Fin u.R0.cells.length) (j : ℕ), j ∈ u.R0.cells[i].edges →
      j < u.B_Z.compassGraph.m := fun i j hj => by
    have hi' : i.1 < u.R_cyl.cells.length := o.hR0_len.symm ▸ i.2
    have hj' : j ∈ u.R_cyl.cells[i.1].edges := (o.hR0_edges ⟨i.1, hi'⟩).symm ▸ hj
    exact (o.hR_cyl.2.2.2.2.2.2.2.1 _ (List.getElem_mem hi') j hj').1
  have hR0_disj : ∀ i j : Fin u.R0.cells.length, i ≠ j → ∀ e ∈ u.R0.cells[i].edges, e ∉ u.R0.cells[j].edges := by
    intro i j hne e he1 he2
    have hi' : i.1 < u.R_cyl.cells.length := o.hR0_len.symm ▸ i.2
    have hj' : j.1 < u.R_cyl.cells.length := o.hR0_len.symm ▸ j.2
    have hi_e : e ∈ u.R_cyl.cells[i.1].edges := (o.hR0_edges ⟨i.1, hi'⟩).symm ▸ he1
    have hj_e : e ∈ u.R_cyl.cells[j.1].edges := (o.hR0_edges ⟨j.1, hj'⟩).symm ▸ he2
    obtain ⟨k, _, hk_u⟩ := o.hR_cyl.2.2.2.2.2.2.2.2.1 e (hEdgeLt i e he1)
    exact hne (Fin.ext (congrArg (Fin.val : Fin u.R_cyl.cells.length → ℕ)
      ((hk_u ⟨i.1, hi'⟩ hi_e).trans (hk_u ⟨j.1, hj'⟩ hj_e).symm)))
  have hcell_e_lt : ∀ i : Fin u.R0.cells.length, ∀ j ∈ u.R0.cells[i].edges,
      j < ctg.length ∧ ctg.getD j 0 < u.G.m := by
    intro i j hj
    have hj' := hEdgeLt i j hj
    have hcl : ctg.length = u.B_Z.compassGraph.m := by
      unfold L131Stage2Input.B_Z; rw [← hcomp_len]; exact List.length_map _
    refine ⟨hcl.symm ▸ hj', ?_⟩
    rw [← hctg_eq ⟨j, hj'⟩]; exact (edgeToG ⟨j, hj'⟩).2
  have hctg_inj' : ∀ j₁ j₂, (∃ i ∈ o.keptSphIdxs, j₁ ∈ u.R0.cells[i].edges) →
      (∃ i ∈ o.keptSphIdxs, j₂ ∈ u.R0.cells[i].edges) → ctg.getD j₁ 0 = ctg.getD j₂ 0 → j₁ = j₂ := by
    intro j₁ j₂ ⟨i₁, _, hj₁⟩ ⟨i₂, _, hj₂⟩ heq
    have hlt1 := hEdgeLt i₁ j₁ hj₁; have hlt2 := hEdgeLt i₂ j₂ hj₂
    exact congrArg Fin.val (hctg_inj (a₁ := ⟨j₁, hlt1⟩) (a₂ := ⟨j₂, hlt2⟩)
      (Fin.ext (by rw [hctg_eq ⟨j₁, hlt1⟩, hctg_eq ⟨j₂, hlt2⟩]; exact heq)))
  have hkept_nd : o.keptSphIdxs.Nodup := List.nodup_finRange _ |>.filter _
  obtain ⟨how0, howT⟩ := sphereEdgesOwner_spec (G := u.G) hkept_nd hR0_disj hctg_inj' fE
    (fun i => by dsimp only [fE]; rw [List.getD_eq_getElem _ _ i.2]; rfl)
  let ow := markCellsMappedFold (o.keptSphIdxs.map Fin.val) fE ctg 1 (List.replicate u.G.m 0) o.keptSphIdxs.length
  have hceE_eq : centerEdgesPref u.G inZ ow u.G.m = o.c_e.edges := by
    simpa only [L131Stage3AOut.c_e, ow, ctg] using
      centerEdgesPref_eq_concrete u.G u.hG u.Z o.M_sph o.f_e o.Ω_e u.R0 ctg o.keptSphIdxs inZ ow hinZ_iff how0
  have hbuck_eq := bucketList_eq_sphereOrdCell_edges u.G u.R0 ctg o.cellFace₁ o.keptSphIdxs ow howT
  have hMs_some : ∀ z : Fin o.M_sph.F, ∃ v < u.G.n, o.M_sph.lab z = some v := fun z => by
    obtain ⟨v, hv_comp, hzv⟩ := o.hT_lab_comp (o.kept₁[z.1]'z.2)
    exact ⟨v, u.hFT.1 ▸ (u.hFT.2.1.symm ▸ hv_comp).1, hzv⟩
  obtain ⟨hOmM_iff, hVM_iff⟩ := sphereMarkVerts_spec (M_sph := o.M_sph) (R0 := u.R0) (Ω_e := o.Ω_e)
    (keptSphIdxs0 := o.keptSphIdxs) (nG := u.G.n)
    (fun z => let ⟨v, _, hv⟩ := hMs_some z; ⟨v, hv⟩)
    fV (fun i => by dsimp only [fV]; rw [List.getD_eq_getElem _ _ i.2]; rfl)
  have hceV_eq : centerVertsPref inZ o.omM
      (sphereVMark ⟨o.Ω_e, nodeMapLabTable o.M_sph, o.keptSphIdxs.map Fin.val, u.R0.cells.length, u.G.n, fV⟩) u.G.n =
      o.c_e.verts := by
    simpa only [L131Stage3AOut.c_e, ctg] using
      centerVertsPref_eq_concrete u.G u.Z o.M_sph o.f_e o.Ω_e u.R0 ctg o.keptSphIdxs inZ o.omM _
        hinZ_iff hOmM_iff hVM_iff
  have hcf1_eq : ∀ i ∈ o.keptSphIdxs,
      (mapFacesPref (cShrunkPref u.M₀ u.R0.cells u.iCore u.R0.cells.length)
        (oldToNewTable o.T.map.toMap o.side₁) u.R0.cells.length).getD i.1 0 = (o.cellFace₁ i).1 := fun i hi => by
    have hsh_in : shrunk i ∈ o.kept₁ := by
      have hfilt := (List.mem_filter.mp hi).2; simp only [beq_iff_eq] at hfilt
      simp only [L131Stage3AOut.kept₁, keptFlagsBySide, List.mem_filter, List.mem_finRange, true_and,
        Bool.or_eq_true, beq_iff_eq]
      exact Or.inl hfilt
    exact mapFacesPref_getD_eq_cellFace1 o.Γ_e' o.side₁ shrunk hsh_eq o.f_e i hsh_in
  have hRsph_eq := emitSphOrd_eq_Rsph_encode u.G u.Z o.M_sph o.f_e o.Ω_e u.R0 ctg o.keptSphIdxs o.cellFace₁
    fP fV (bucketList ow u.G.m) _
    (fun i => by dsimp only [fP]; rw [List.getD_eq_getElem _ _ i.2]; rfl)
    (fun i => by dsimp only [fV]; rw [List.getD_eq_getElem _ _ i.2]; rfl)
    hbuck_eq hcf1_eq
  have hCycLen : ∀ ℓ (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ u.σ + 7), (layerRawVs u.d ℓ).length ≤ u.G.n := fun ℓ h1 h2 => by
    have hc := (o.hC_all ℓ h1 h2).2.1
    have hsub : (⟨layerRawVs u.d ℓ, layerRawEs u.d u.gToComp ℓ⟩ : Cycle).verts.toFinset ⊆ Finset.range u.G.n :=
      fun v hv => Finset.mem_range.mpr (hc.2.2.2.2.1 v (List.mem_toFinset.mp hv))
    have hcard := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hc.2.2.1, Finset.card_range] at hcard
  have hGe_le : o.Γ_e.length ≤ u.G.n := by
    have h1 := hCycLen 2 (by wr_omega) (by have := u.hσ; wr_omega)
    have h2 : o.Γ_e.length = (Rendition.cycleNodes u.R_cyl ⟨layerRawVs u.d 2, layerRawEs u.d u.gToComp 2⟩).length :=
      o.T.fullTrace_length o.hR_cyl o.hGe o.hAve
    have h3 : (Rendition.cycleNodes u.R_cyl ⟨layerRawVs u.d 2, layerRawEs u.d u.gToComp 2⟩).length ≤
        (layerRawVs u.d 2).length := List.length_filter_le _ _
    wr_omega
  have hGw_le : o.Γ_w.length ≤ u.G.n := by
    have h1 := hCycLen (u.σ + 5) (by wr_omega) (by wr_omega)
    have h2 : o.Γ_w.length =
        (Rendition.cycleNodes u.R_cyl ⟨layerRawVs u.d (u.σ + 5), layerRawEs u.d u.gToComp (u.σ + 5)⟩).length :=
      o.T.fullTrace_length o.hR_cyl o.hGw o.hAvw
    have h3 : (Rendition.cycleNodes u.R_cyl ⟨layerRawVs u.d (u.σ + 5), layerRawEs u.d u.gToComp (u.σ + 5)⟩).length ≤
        (layerRawVs u.d (u.σ + 5)).length := List.length_filter_le _ _
    wr_omega
  have hOmL : o.Ω_e.length = o.Γ_e.length := by
    have := congrArg List.length hOmE_eq
    simp only [List.length_map] at this; exact this.symm
  have hF_le_capF : o.T.map.F ≤ 4 * u.s₀.R.encode.length :=
    M_fin_F_le_four_enc (R_ind := u.s₀.R) (by
      have h1 : u.R0.map.F = u.s₀.R.map.F := rfl
      have h2 := o.hT_F_le; rw [h1, hR0_len'] at h2; exact h2)
  have hMsF_le_F : o.M_sph.F ≤ o.T.map.F := concretePeelMap_F_le _ _ _
  have hRsph_len : o.R_sph.encode.length ≤ l131CapR u.s₀.R.encode.length u.G.n u.G.m := by
    have he_disj : ∀ t₁ t₂ (h1 : t₁ < o.keptSphIdxs.length) (h2 : t₂ < o.keptSphIdxs.length), t₁ ≠ t₂ →
        ∀ e ∈ (concreteSphereOrdCell u.G u.R0 ctg o.cellFace₁ (o.keptSphIdxs[t₁]'h1)).edges,
          e ∉ (concreteSphereOrdCell u.G u.R0 ctg o.cellFace₁ (o.keptSphIdxs[t₂]'h2)).edges := by
      intro t₁ t₂ h1 h2 hne e he1 he2
      rw [← hbuck_eq t₁ h1] at he1; rw [← hbuck_eq t₂ h2] at he2
      have ho1 : ow.getD e 0 = t₁ + 1 := of_decide_eq_true (List.mem_filter.mp he1).2
      have ho2 : ow.getD e 0 = t₂ + 1 := of_decide_eq_true (List.mem_filter.mp he2).2
      wr_omega
    exact Rsph_encode_length_le u.G u.Z o.M_sph o.f_e o.Ω_e u.s₀.R u.origV ctg
      o.keptSphIdxs o.cellFace₁ hkept_nd (by wr_omega) (by wr_omega) he_disj
  have hOmE_lt : ∀ v ∈ o.Ω_e, v < u.G.n := fun v hv => by
    rcases List.mem_filterMap.mp hv with ⟨c, _, hcv⟩
    obtain ⟨v', hv'_comp, hcv'⟩ := o.hT_lab_comp c
    have heq : v' = v := Option.some.inj (hcv'.symm.trans hcv)
    subst heq; exact u.hFT.1 ▸ (u.hFT.2.1.symm ▸ hv'_comp).1
  have hfV_lt : ∀ i ∈ o.keptSphIdxs.map Fin.val, i < u.s₀.R.cells.length ∧ ∀ v ∈ fV i, v < u.G.n := by
    intro i hi; rcases List.mem_map.mp hi with ⟨j, _, rfl⟩
    refine ⟨hR0_len' ▸ j.2, fun v hv => ?_⟩
    dsimp only [fV] at hv; rw [List.getD_eq_getElem _ _ j.2] at hv
    have hv' := (o.hR0_verts ⟨j.1, o.hR0_len.symm ▸ j.2⟩).symm ▸ hv
    have hvc : v ∈ u.B_Z.compassVerts := by
      have := (List.mem_filter.mp hv').2; simpa only [decide_eq_true_eq] using this
    exact u.hFT.1 ▸ (u.hFT.2.1.symm ▸ hvc).1
  have hk_le_nC : o.keptSphIdxs.length ≤ u.s₀.R.cells.length := by
    have h1 : o.keptSphIdxs.length ≤ (List.finRange u.R0.cells.length).length :=
      List.length_filter_le _ _
    simp only [List.length_finRange, hR0_len'] at h1; exact h1
  have hsh_lt : ∀ fc ∈ cShrunkPref u.M₀ u.R0.cells u.iCore u.R0.cells.length, fc < o.T.map.F := by
    intro fc hfc
    have hmem : ∃ i < u.R0.cells.length, diskRefineShrunk u.M₀ u.R0.cells u.iCore i = fc := by
      simpa [cShrunkPref] using hfc
    rcases hmem with ⟨i, hi, rfl⟩
    rw [← hsh_eq ⟨i, hi⟩]; exact (shrunk ⟨i, hi⟩).2
  exact ⟨hinZ_len, hinZ_le1, hP_le, hV_le, hE_le, hkept_eq, hOmE_eq, hGws_eq, hcell_e_lt,
    hceE_eq, hMs_some, hceV_eq, hRsph_eq, hGe_le, hGw_le, hOmL, hRsph_len, hOmE_lt, hfV_lt,
    hk_le_nC, hF_le_capF, hMsF_le_F, hsh_lt⟩

end MinorDecomp.Wall
