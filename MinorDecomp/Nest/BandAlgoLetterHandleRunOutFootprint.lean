/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunMainAux
public import MinorDecomp.Nest.BandAlgoLetterCrossRunOutFootprint
public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostFoot
import MinorDecomp.Nest.BandAlgoLetterHandleCertChild
import MinorDecomp.Nest.BandAlgoLetterHandleCertSkel
import MinorDecomp.Nest.BandAlgoLetterHandleCertStrip
import MinorDecomp.Wram.FastArithHook

/-!
# Handle Stage (d)–(e) Footprint Upgrades and Stage (f) Budget Bounds (`BandAlgoLetterHandleRunOutFootprint`)

Handle counterpart to `BandAlgoLetterCrossRunOutFootprint`:

- `lhRunSphCoreSize idx st`: sum of the 8 sphere-word table sizes (`A_sph.F`, `|sphCells|`,
  flattened ports/verts/edges, flattened `D` verts/edges, flattened `lv.Γ`).
- `lhRunSphere_bound`: derives `lhRunSphCoreSize idx st ≤ lhRunSphereSpace idx st` and
  `lhRunSphTabsSize idx st ≤ lhRunSphereSpace idx st` from `lhRunMainSphereSpec` via
  `tri_dom_sub` + `lcHeapCardGe_in_free`.
- `lhRunHost_bound`: derives `hs.H.encode.length ≤ lhRunHostSpace idx st` from
  `lhRunMainHostSpec` via `tri_dom_sub` + `lcHeapCardGe_in_free`.
- `lhRunOut_budget_of_bounds`: proves
  `lhRunOutSpace idx st ≤ lemma107Cost (lhRunOutCapC C_sph C_host) idx` and
  `lhRunOutCost idx st ≤ lemma107Cost (lhRunOutCapC C_sph C_host) idx` via
  `letterHandleDet_childParts` and `lpSphereWords_le_of_bandSphere`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Strengthened Stage (d) and Stage (e) Specifications -/

@[expose] public section

/-- Core handle sphere-table footprint needed to bound `(lpSphereWords (lhSphRec ...)).length`. -/
noncomputable def lhRunSphCoreSize (idx : Lemma107Idx) (st : LetterHandleStripOut) : ℕ :=
  let cr := letterHandleCropDet idx
  let rc := lhRcD idx st
  let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
  let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
  let sp := letterHandleSphereDet idx cr rc rfA rfR
  sp.A_sph.F + sp.sphCells.length +
    (sp.sphCells.map Cell.ports).flatten.length +
    (sp.sphCells.map Cell.verts).flatten.length +
    (sp.sphCells.map Cell.edges).flatten.length +
    (sp.D.map Cycle.verts).flatten.length +
    (sp.D.map Cycle.edges).flatten.length +
    sp.lv.Γ.flatten.length

/-- `lhRunMainSphereSpec` strengthened with `lhRunSphCoreSize idx st ≤ lhRunSphereSpace idx st`
and `lhRunSphTabsSize idx st ≤ lhRunSphereSpace idx st`. -/
noncomputable def lhRunMainSphereBoundSpec (w : ℕ) :
    Spec (Lemma107Idx × LetterHandleStripOut × LhRunInputPtrs × LhRunCropPtrs ×
      LhRunRectPtrs × LhRunRectPtrs × LhRunRefinePtrs × ℕ) where
  pre := (lhRunMainSphereSpec w).pre
  post := fun (idx, st, ptIn, ptCrop, pr0, pr1, ptRef, rem) args ret =>
    let cr := letterHandleCropDet idx
    let rc := lhRcD idx st
    let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
    let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
    ⨆ (hp : ℕ) (newHp : ℕ) (ptSp : LhRunSpherePtrs),
      ⌜args = [idx.p, idx.n, ptIn.cylPtr, ptCrop.pDesc, pr0.pDesc, pr1.pDesc,
               ptRef.ann.pDesc, ptRef.recA.pDesc, ptRef.recB.pDesc, hp] ∧
        ret = newHp ∧ ptSp.pDesc = hp ∧ ptSp.Fits idx cr rc rfA rfR w ∧
        LhRunSphChordOk idx st ∧
        hp ≤ newHp ∧ newHp ≤ hp + lhRunSphereSpace idx st ∧
        lhRunSphCoreSize idx st ≤ lhRunSphereSpace idx st ∧
        lhRunSphTabsSize idx st ≤ lhRunSphereSpace idx st⌝ *
      lhRunInputTabs idx ptIn *
      lhRunCropTabs idx ptCrop *
      lhRunRectTabs idx.S.graph (rc 0) pr0 *
      lhRunRectTabs idx.S.graph (rc 1) pr1 *
      lhRunRefineTabs idx cr rc ptRef *
      lhRunSphereTabs idx cr rc rfA rfR ptSp *
      Assn.free newHp rem * Assn.gc

/-- `lhRunMainHostSpec` strengthened with `hs.H.encode.length ≤ lhRunHostSpace idx st`. -/
noncomputable def lhRunMainHostBoundSpec (w : ℕ) :
    Spec (Lemma107Idx × LetterHandleStripOut × LhRunInputPtrs × LhRunCropPtrs ×
      LhRunRectPtrs × LhRunRectPtrs × LhRunRefinePtrs × LhRunSpherePtrs × ℕ) where
  pre := (lhRunMainHostSpec w).pre
  post := fun (idx, st, ptIn, ptCrop, pr0, pr1, ptRef, ptSp, rem) args ret =>
    let cr := letterHandleCropDet idx
    let rc := lhRcD idx st
    let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
    let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
    let sp := letterHandleSphereDet idx cr rc rfA rfR
    let hs := letterHandleHostDet cr rc rfA rfR sp
    ⨆ (hp : ℕ) (newHp : ℕ) (ptHost : LhRunHostPtrs),
      ⌜args = [idx.p, idx.n, ptIn.cylPtr, ptCrop.pDesc, pr0.pDesc, pr1.pDesc,
               ptRef.ann.pDesc, ptRef.recA.pDesc, ptRef.recB.pDesc, ptSp.pDesc, hp] ∧
        ret = newHp ∧ ptHost.pDesc = hp ∧ ptHost.Fits hs w ∧
        hp ≤ newHp ∧ newHp ≤ hp + lhRunHostSpace idx st ∧
        hs.H.encode.length ≤ lhRunHostSpace idx st⌝ *
      lhRunInputTabs idx ptIn *
      lhRunCropTabs idx ptCrop *
      lhRunRectTabs idx.S.graph (rc 0) pr0 *
      lhRunRectTabs idx.S.graph (rc 1) pr1 *
      lhRunRefineTabs idx cr rc ptRef *
      lhRunSphereTabs idx cr rc rfA rfR ptSp *
      lhRunHostTabs hs ptHost *
      Assn.free newHp rem * Assn.gc

end

/-! ## 2. `lhRunSphere_bound` and `lhRunHost_bound` -/

private lemma lhFixedDom_rectTabs (G : Graph) (rc : LetterCrossRectDet) (pt : LhRunRectPtrs) :
    ∃ D, LcFixedDom D (lhRunRectTabs G rc pt) := by
  unfold lhRunRectTabs; dsimp only
  repeat first | exact ⟨_, lcFixedDom_list _ _⟩ | apply lcFixedDom_exists_mul

private lemma lhFixedDom_refOneTabs (G : Graph) (M0 : NodeMap) (cs : List Cell)
    (pt : LhRunRefOnePtrs) : ∃ D, LcFixedDom D (lhRunRefOneTabs G M0 cs pt) := by
  unfold lhRunRefOneTabs; dsimp only
  repeat first | exact ⟨_, lcFixedDom_list _ _⟩ | apply lcFixedDom_exists_mul

private lemma lhFixedDom_refineTabs (idx : Lemma107Idx) (cr : LetterHandleCropDet)
    (rc : Fin 2 → LetterCrossRectDet) (pt : LhRunRefinePtrs) :
    ∃ D, LcFixedDom D (lhRunRefineTabs idx cr rc pt) := by
  unfold lhRunRefineTabs
  exact lcFixedDom_exists_mul
    (lcFixedDom_exists_mul (lhFixedDom_refOneTabs _ _ _ pt.ann) (lhFixedDom_refOneTabs _ _ _ pt.recA))
    (lhFixedDom_refOneTabs _ _ _ pt.recB)

private lemma lhFixedDom_chordTabs (pc : LetterCrossChordDet) (pt : LhRunChordPtrs) :
    ∃ D, LcFixedDom D (lhRunChordTabs pc pt) := by
  unfold lhRunChordTabs; exact lcFixedDom_exists_mul ⟨_, lcFixedDom_list _ _⟩ ⟨_, lcFixedDom_list _ _⟩

private lemma lhFixedDom_sphereTabs (idx : Lemma107Idx) (cr : LetterHandleCropDet)
    (rc : Fin 2 → LetterCrossRectDet) (rfA : LetterRefinedDet) (rfR : Fin 2 → LetterRefinedDet)
    (pt : LhRunSpherePtrs) : ∃ D, LcFixedDom D (lhRunSphereTabs idx cr rc rfA rfR pt) := by
  unfold lhRunSphereTabs; dsimp only
  repeat first
    | exact ⟨_, lcFixedDom_list _ _⟩
    | exact lhFixedDom_chordTabs _ _
    | apply lcFixedDom_exists_mul

/-- The core sphere size counts a subset of the lists counted by `lhRunSphTabsSize`. -/
private lemma lhRunSphCoreSize_le_tabsSize (idx : Lemma107Idx) (st : LetterHandleStripOut) :
    lhRunSphCoreSize idx st ≤ lhRunSphTabsSize idx st := by
  unfold lhRunSphCoreSize lhRunSphTabsSize
  dsimp only
  wr_omega

private lemma lhHeapCardGe_hostTabs (hs : LetterHandleHostDet) (pt : LhRunHostPtrs) :
    LcHeapCardGe hs.H.encode.length (lhRunHostTabs hs pt) := by
  unfold lhRunHostTabs
  exact lcHeapCardGe_mul_l0 (lcHeapCardGe_list_zero _ _) (lcHeapCardGe_list _ _)

public section

/-- Upgrade `lhRunMainSphereSpec` via `tri_dom_sub` to expose `lhRunSphCoreSize idx st ≤ lhRunSphereSpace idx st`. -/
theorem lhRunSphere_bound {w : ℕ} {p : Program} {f : ℕ}
    (h : Meets w p f ((lhRunMainSphereSpec w).withCost fun x _ => lhRunSphereCost x.1 x.2.1)) :
    Meets w p f ((lhRunMainSphereBoundSpec w).withCost fun x _ => lhRunSphereCost x.1 x.2.1) := by
  obtain ⟨body, hproc, ht⟩ := h
  refine ⟨body, hproc, fun ⟨idx, st, ptIn, ptCrop, pr0, pr1, ptRef, rem⟩ args st0 ω h0 hf c0 hP hd hin hok hw => ?_⟩
  obtain ⟨o, st', k, h', c', hrun, hq, hd', hin', hok', hk, hsub⟩ :=
    tri_dom_sub (ht (idx, st, ptIn, ptCrop, pr0, pr1, ptRef, rem) args) st0 ω h0 hf c0 hP hd hin hok hw
  obtain ⟨-, hpre⟩ := Assn.pure_mul_apply.mp hP
  dsimp only [Spec.withCost, lhRunMainSphereSpec] at hpre hq
  obtain ⟨hpre0, hcr, cpre0, ccr, -, rfl, -, hpre1, ⟨rfl, -⟩⟩ := hpre
  have hpre0_eq : hpre0.union Heap.empty = hpre0 := by
    funext a; rw [Heap.union_apply]; cases hpre0 a <;> rfl
  rw [hpre0_eq] at hsub
  obtain ⟨hp0, hpre2⟩ := (Assn.iSup_apply _ _ _).mp hpre1
  wr_set cr := letterHandleCropDet idx
  wr_set rc := lhRcD idx st
  wr_set rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
  wr_set rfR : Fin 2 → LetterRefinedDet := fun φ => letterRefineDet (rc φ).M_rect (rc φ).rectCells
  wr_set A := lhRunInputTabs idx ptIn * lhRunCropTabs idx ptCrop *
    lhRunRectTabs idx.S.graph (rc 0) pr0 * lhRunRectTabs idx.S.graph (rc 1) pr1 *
    lhRunRefineTabs idx cr rc ptRef
  have hpre3 : (⌜args = [idx.p, idx.n, ptIn.cylPtr, ptCrop.pDesc, pr0.pDesc, pr1.pDesc,
        ptRef.ann.pDesc, ptRef.recA.pDesc, ptRef.recB.pDesc, hp0] ∧
      Lemma107Pre wallBandStepD idx ∧ idx.ℓ = .handle ∧ lhRunStripPost idx st ∧
      ptIn.Fits idx w ∧ ptCrop.Fits idx w ∧
      pr0.Fits idx.S.graph (rc 0) w ∧ pr1.Fits idx.S.graph (rc 1) w ∧
      ptRef.Fits idx cr rc w ∧ hp0 + lhRunSphereSpace idx st + rem < 2 ^ w⌝ *
      (A * Assn.free hp0 (lhRunSphereSpace idx st + rem))) hpre0 cpre0 := by
    dsimp only [A]; simpa only [mul_assoc] using hpre2
  obtain ⟨-, hpreA⟩ := Assn.pure_mul_apply.mp hpre3
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, hq1, hgc⟩ := hq
  obtain ⟨hp, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq1
  obtain ⟨newHp, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨ptSp, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  have hq3 : (⌜args = [idx.p, idx.n, ptIn.cylPtr, ptCrop.pDesc, pr0.pDesc, pr1.pDesc,
        ptRef.ann.pDesc, ptRef.recA.pDesc, ptRef.recB.pDesc, hp] ∧
      o.value = newHp ∧ ptSp.pDesc = hp ∧ ptSp.Fits idx cr rc rfA rfR w ∧
      LhRunSphChordOk idx st ∧ hp ≤ newHp ∧ newHp ≤ hp + lhRunSphereSpace idx st⌝ *
      (A * (lhRunSphereTabs idx cr rc rfA rfR ptSp * Assn.free newHp rem) * Assn.gc)) h1 c1 := by
    dsimp only [A]; simpa only [mul_assoc] using hq2
  obtain ⟨hφ, hqBody⟩ := Assn.pure_mul_apply.mp hq3
  obtain ⟨DA, hDA⟩ := lcFixedDom_exists_mul
    (lcFixedDom_exists_mul
      (lcFixedDom_exists_mul
        (lcFixedDom_exists_mul (lhFixedDom_inputTabs idx ptIn) (lhFixedDom_cropTabs idx ptCrop))
        (lhFixedDom_rectTabs idx.S.graph (rc 0) pr0))
      (lhFixedDom_rectTabs idx.S.graph (rc 1) pr1))
    (lhFixedDom_refineTabs idx cr rc ptRef)
  have hcard : lhRunSphTabsSize idx st + rem ≤ lhRunSphereSpace idx st + rem :=
    lcHeapCardGe_in_free hDA
      (lcHeapCardGe_mul (lhHeapCardGe_sphereTabs_full idx st ptSp) (lcHeapCardGe_free newHp rem))
      hpreA hqBody (fun a ha => hsub a (lcUnion_ne_none_left ha))
  have hTabsLe : lhRunSphTabsSize idx st ≤ lhRunSphereSpace idx st := by wr_omega
  have hSphLe : lhRunSphCoreSize idx st ≤ lhRunSphereSpace idx st :=
    (lhRunSphCoreSize_le_tabsSize idx st).trans hTabsLe
  refine ⟨o, st', k, h1.union h2, c1 + c2, hrun, ?_, hd', hin', hok', hk⟩
  refine ⟨h1, h2, c1, c2, hd12, rfl, rfl, ?_, hgc⟩
  dsimp only [Spec.withCost, lhRunMainSphereBoundSpec]
  refine (Assn.iSup_apply _ _ _).mpr ⟨hp, (Assn.iSup_apply _ _ _).mpr
    ⟨newHp, (Assn.iSup_apply _ _ _).mpr ⟨ptSp, ?_⟩⟩⟩
  have hqOut : (⌜args = [idx.p, idx.n, ptIn.cylPtr, ptCrop.pDesc, pr0.pDesc, pr1.pDesc,
        ptRef.ann.pDesc, ptRef.recA.pDesc, ptRef.recB.pDesc, hp] ∧
      o.value = newHp ∧ ptSp.pDesc = hp ∧ ptSp.Fits idx cr rc rfA rfR w ∧
      LhRunSphChordOk idx st ∧ hp ≤ newHp ∧ newHp ≤ hp + lhRunSphereSpace idx st ∧
      lhRunSphCoreSize idx st ≤ lhRunSphereSpace idx st ∧
      lhRunSphTabsSize idx st ≤ lhRunSphereSpace idx st⌝ *
      (A * (lhRunSphereTabs idx cr rc rfA rfR ptSp * Assn.free newHp rem) * Assn.gc)) h1 c1 :=
    Assn.pure_mul_apply.mpr ⟨⟨hφ.1, hφ.2.1, hφ.2.2.1, hφ.2.2.2.1, hφ.2.2.2.2.1, hφ.2.2.2.2.2.1,
      hφ.2.2.2.2.2.2, hSphLe, hTabsLe⟩, hqBody⟩
  dsimp only [A] at hqOut; simpa only [mul_assoc] using hqOut

/-- Upgrade `lhRunMainHostSpec` via `tri_dom_sub` to expose
`hs.H.encode.length ≤ lhRunHostSpace idx st`. -/
theorem lhRunHost_bound {w : ℕ} {p : Program} {f : ℕ}
    (h : Meets w p f ((lhRunMainHostSpec w).withCost fun x _ => lhRunHostCost x.1 x.2.1)) :
    Meets w p f ((lhRunMainHostBoundSpec w).withCost fun x _ => lhRunHostCost x.1 x.2.1) := by
  obtain ⟨body, hproc, ht⟩ := h
  refine ⟨body, hproc, fun ⟨idx, st, ptIn, ptCrop, pr0, pr1, ptRef, ptSp, rem⟩ args st0 ω h0 hf c0 hP hd hin hok hw => ?_⟩
  obtain ⟨o, st', k, h', c', hrun, hq, hd', hin', hok', hk, hsub⟩ :=
    tri_dom_sub (ht (idx, st, ptIn, ptCrop, pr0, pr1, ptRef, ptSp, rem) args) st0 ω h0 hf c0 hP hd hin hok hw
  obtain ⟨-, hpre⟩ := Assn.pure_mul_apply.mp hP
  dsimp only [Spec.withCost, lhRunMainHostSpec] at hpre hq
  obtain ⟨hpre0, hcr, cpre0, ccr, -, rfl, -, hpre1, ⟨rfl, -⟩⟩ := hpre
  have hpre0_eq : hpre0.union Heap.empty = hpre0 := by
    funext a; rw [Heap.union_apply]; cases hpre0 a <;> rfl
  rw [hpre0_eq] at hsub
  obtain ⟨hp0, hpre2⟩ := (Assn.iSup_apply _ _ _).mp hpre1
  wr_set cr := letterHandleCropDet idx
  wr_set rc := lhRcD idx st
  wr_set rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
  wr_set rfR : Fin 2 → LetterRefinedDet := fun φ => letterRefineDet (rc φ).M_rect (rc φ).rectCells
  wr_set sp := letterHandleSphereDet idx cr rc rfA rfR
  wr_set hs := letterHandleHostDet cr rc rfA rfR sp
  wr_set A := lhRunInputTabs idx ptIn * lhRunCropTabs idx ptCrop *
    lhRunRectTabs idx.S.graph (rc 0) pr0 * lhRunRectTabs idx.S.graph (rc 1) pr1 *
    lhRunRefineTabs idx cr rc ptRef * lhRunSphereTabs idx cr rc rfA rfR ptSp
  have hpre3 : (⌜args = [idx.p, idx.n, ptIn.cylPtr, ptCrop.pDesc, pr0.pDesc, pr1.pDesc,
        ptRef.ann.pDesc, ptRef.recA.pDesc, ptRef.recB.pDesc, ptSp.pDesc, hp0] ∧
      Lemma107Pre wallBandStepD idx ∧ idx.ℓ = .handle ∧ lhRunStripPost idx st ∧
      LhRunSphChordOk idx st ∧
      ptIn.Fits idx w ∧ ptCrop.Fits idx w ∧
      pr0.Fits idx.S.graph (rc 0) w ∧ pr1.Fits idx.S.graph (rc 1) w ∧
      ptRef.Fits idx cr rc w ∧ ptSp.Fits idx cr rc rfA rfR w ∧
      hp0 + lhRunHostSpace idx st + rem < 2 ^ w⌝ *
      (A * Assn.free hp0 (lhRunHostSpace idx st + rem))) hpre0 cpre0 := by
    dsimp only [A]; simpa only [mul_assoc] using hpre2
  obtain ⟨-, hpreA⟩ := Assn.pure_mul_apply.mp hpre3
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, hq1, hgc⟩ := hq
  obtain ⟨hp, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq1
  obtain ⟨newHp, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨ptHost, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  have hq3 : (⌜args = [idx.p, idx.n, ptIn.cylPtr, ptCrop.pDesc, pr0.pDesc, pr1.pDesc,
        ptRef.ann.pDesc, ptRef.recA.pDesc, ptRef.recB.pDesc, ptSp.pDesc, hp] ∧
      o.value = newHp ∧ ptHost.pDesc = hp ∧ ptHost.Fits hs w ∧
      hp ≤ newHp ∧ newHp ≤ hp + lhRunHostSpace idx st⌝ *
      (A * (lhRunHostTabs hs ptHost * Assn.free newHp rem) * Assn.gc)) h1 c1 := by
    dsimp only [A]; simpa only [mul_assoc] using hq2
  obtain ⟨hφ, hqBody⟩ := Assn.pure_mul_apply.mp hq3
  obtain ⟨DA, hDA⟩ := lcFixedDom_exists_mul
    (lcFixedDom_exists_mul
      (lcFixedDom_exists_mul
        (lcFixedDom_exists_mul
          (lcFixedDom_exists_mul (lhFixedDom_inputTabs idx ptIn) (lhFixedDom_cropTabs idx ptCrop))
          (lhFixedDom_rectTabs idx.S.graph (rc 0) pr0))
        (lhFixedDom_rectTabs idx.S.graph (rc 1) pr1))
      (lhFixedDom_refineTabs idx cr rc ptRef))
    (lhFixedDom_sphereTabs idx cr rc rfA rfR ptSp)
  have hcard : hs.H.encode.length + rem ≤ lhRunHostSpace idx st + rem :=
    lcHeapCardGe_in_free hDA
      (lcHeapCardGe_mul (lhHeapCardGe_hostTabs hs ptHost) (lcHeapCardGe_free newHp rem))
      hpreA hqBody (fun a ha => hsub a (lcUnion_ne_none_left ha))
  have hHostLe : hs.H.encode.length ≤ lhRunHostSpace idx st := by wr_omega
  refine ⟨o, st', k, h1.union h2, c1 + c2, hrun, ?_, hd', hin', hok', hk⟩
  refine ⟨h1, h2, c1, c2, hd12, rfl, rfl, ?_, hgc⟩
  dsimp only [Spec.withCost, lhRunMainHostBoundSpec]
  refine (Assn.iSup_apply _ _ _).mpr ⟨hp, (Assn.iSup_apply _ _ _).mpr
    ⟨newHp, (Assn.iSup_apply _ _ _).mpr ⟨ptHost, ?_⟩⟩⟩
  have hqOut : (⌜args = [idx.p, idx.n, ptIn.cylPtr, ptCrop.pDesc, pr0.pDesc, pr1.pDesc,
        ptRef.ann.pDesc, ptRef.recA.pDesc, ptRef.recB.pDesc, ptSp.pDesc, hp] ∧
      o.value = newHp ∧ ptHost.pDesc = hp ∧ ptHost.Fits hs w ∧
      hp ≤ newHp ∧ newHp ≤ hp + lhRunHostSpace idx st ∧
      hs.H.encode.length ≤ lhRunHostSpace idx st⌝ *
      (A * (lhRunHostTabs hs ptHost * Assn.free newHp rem) * Assn.gc)) h1 c1 :=
    Assn.pure_mul_apply.mpr ⟨⟨hφ.1, hφ.2.1, hφ.2.2.1, hφ.2.2.2.1, hφ.2.2.2.2.1,
      hφ.2.2.2.2.2, hHostLe⟩, hqBody⟩
  dsimp only [A] at hqOut; simpa only [mul_assoc] using hqOut

end

/-! ## 3. Bounding `lhRunOutSpace` and `lhRunOutCost` -/

section HandleBudgetProof

attribute [local irreducible] letterHandleCropDet letterHandleRectDet letterRefineDet
  letterHandleSphereDet letterHandleHostDet letterHandleOutDet

public section

/-- Computability of `lhRunOutCapC C_sph C_host` (equal to `lcRunOutCapC C_sph C_host`). -/
theorem lhRunOutCapC_computable {C_sph C_host : ℕ × ℕ → ℕ}
    (hCsph : Computable C_sph) (hChost : Computable C_host) :
    Computable (lhRunOutCapC C_sph C_host) :=
  lcRunOutCapC_computable hCsph hChost

/-- Pure linear space and time bounds for handle Stage (f) (`lhRunOutSpace` and `lhRunOutCost`)
in terms of `lemma107Cost (lhRunOutCapC C_sph C_host) idx`. -/
theorem lhRunOut_budget_of_bounds {C_sph C_host : ℕ × ℕ → ℕ}
    (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (hℓ : idx.ℓ = .handle) (hpre : Lemma107Pre wallBandStepD idx)
    (hst : lhRunStripPost idx st)
    (hSphFoot : lhRunSphCoreSize idx st ≤ lemma107Cost C_sph idx)
    (hHostFoot : (letterHandleHostDet (letterHandleCropDet idx) (lhRcD idx st)
        (letterRefineDet (letterHandleCropDet idx).ring.M_out (letterHandleCropDet idx).ring.outerCells)
        (fun φ => letterRefineDet (lhRcD idx st φ).M_rect (lhRcD idx st φ).rectCells)
        (letterHandleSphereDet idx (letterHandleCropDet idx) (lhRcD idx st)
          (letterRefineDet (letterHandleCropDet idx).ring.M_out (letterHandleCropDet idx).ring.outerCells)
          (fun φ => letterRefineDet (lhRcD idx st φ).M_rect (lhRcD idx st φ).rectCells))).H.encode.length ≤
      lemma107Cost C_host idx) :
    lhRunOutSpace idx st ≤ lemma107Cost (lhRunOutCapC C_sph C_host) idx ∧
    lhRunOutCost idx st ≤ lemma107Cost (lhRunOutCapC C_sph C_host) idx := by
  have _H := letterHandlePre_of idx hℓ hpre
  obtain ⟨_, cc, M_CI0, rem0, hhyp⟩ := hst
  obtain ⟨run, hrun⟩ := letterHandleRun_of_hit cc hhyp
  obtain ⟨pc⟩ := lhPasteCert_nonempty hrun
  obtain ⟨G, hG, -, -⟩ := lhGivenW_exists pc
  have hWords := (letterHandleDet_childParts G pc hG).1
  wr_set cr := letterHandleCropDet idx
  wr_set rc := lhRcD idx st
  wr_set rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
  wr_set rfR : Fin 2 → LetterRefinedDet := fun φ => letterRefineDet (rc φ).M_rect (rc φ).rectCells
  wr_set sp := letterHandleSphereDet idx cr rc rfA rfR
  wr_set hsD := letterHandleHostDet cr rc rfA rfR sp
  wr_set out := letterHandleOutDet idx cr rc sp
  wr_set sphRec := lhSphRec (idx := idx) sp out.opening
  have hSphWLen0 := lpSphereWords_le_of_bandSphere ((lhData G).sph ⟨0, Nat.one_pos⟩) sphRec hWords
  have hGnLe : idx.S.graph.n ≤ idx.cylEnc.length :=
    (lhRunMain_crop_bounds (fun _ => 0) idx hℓ hpre).2.1
  wr_set inSz := idx.cylEnc.length + idx.linkEnc.length + idx.n + 1
  have hSphWLen : (lpSphereWords sphRec).length ≤
      17 * lhRunSphCoreSize idx st + idx.cylEnc.length + 9 * idx.n + 15 := by
    have hcore : sphRec.M.F + sphRec.cells.length +
        (sphRec.cells.map Cell.ports).flatten.length +
        (sphRec.cells.map Cell.verts).flatten.length +
        (sphRec.cells.map Cell.edges).flatten.length +
        (sphRec.D.map Cycle.verts).flatten.length +
        (sphRec.D.map Cycle.edges).flatten.length +
        sphRec.Γ.flatten.length = lhRunSphCoreSize idx st := rfl
    rw [hcore] at hSphWLen0
    wr_omega
  have hSphLe : (lpSphereWords sphRec).length ≤ 17 * lemma107Cost C_sph idx + 15 * inSz := by
    dsimp only [inSz] at *; wr_omega
  have hSumLe : idx.cylEnc.length + (lpSphereWords sphRec).length + idx.n + 1 ≤
      17 * lemma107Cost C_sph idx + 17 * inSz := by
    dsimp only [inSz] at *; wr_omega
  have hCylCostLe : 3 * lhRunChildCylCost idx.n idx.cylEnc.length (lpSphereWords sphRec).length idx.n ≤
      3060000 * (idx.n + 1) * lemma107Cost C_sph idx + 3060000 * (idx.n + 1) * inSz := by
    unfold lhRunChildCylCost
    have hmul := Nat.mul_le_mul_left (180000 * (idx.n + 1)) hSumLe
    calc 3 * (60000 * (idx.n + 1) * (idx.cylEnc.length + (lpSphereWords sphRec).length + idx.n + 1))
        = 180000 * (idx.n + 1) * (idx.cylEnc.length + (lpSphereWords sphRec).length + idx.n + 1) := by ring
      _ ≤ 180000 * (idx.n + 1) * (17 * lemma107Cost C_sph idx + 17 * inSz) := hmul
      _ = 3060000 * (idx.n + 1) * lemma107Cost C_sph idx + 3060000 * (idx.n + 1) * inSz := by ring
  have hSpaceLeCost : lhRunOutSpace idx st ≤ lhRunOutCost idx st := by
    change 2 * lhRunChildCylSpace idx.n idx.cylEnc.length (lpSphereWords sphRec).length idx.n +
        2 * hsD.H.encode.length + 30 * idx.cylEnc.length + 10 * idx.n + 100 ≤
      3 * lhRunChildCylCost idx.n idx.cylEnc.length (lpSphereWords sphRec).length idx.n +
        1000 * hsD.H.encode.length + 3000 * idx.cylEnc.length + 1000 * idx.n + 5000
    have h1 : 2 * lhRunChildCylSpace idx.n idx.cylEnc.length (lpSphereWords sphRec).length idx.n ≤
        3 * lhRunChildCylCost idx.n idx.cylEnc.length (lpSphereWords sphRec).length idx.n := by
      unfold lhRunChildCylSpace lhRunChildCylCost
      have h : 800 ≤ 180000 := by decide
      calc 2 * (400 * (idx.n + 1) * (idx.cylEnc.length + (lpSphereWords sphRec).length + idx.n + 1))
          = 800 * ((idx.n + 1) * (idx.cylEnc.length + (lpSphereWords sphRec).length + idx.n + 1)) := by ring
        _ ≤ 180000 * ((idx.n + 1) * (idx.cylEnc.length + (lpSphereWords sphRec).length + idx.n + 1)) :=
            Nat.mul_le_mul_right _ h
        _ = 3 * (60000 * (idx.n + 1) * (idx.cylEnc.length + (lpSphereWords sphRec).length + idx.n + 1)) := by ring
    wr_omega
  have hCapEq : lemma107Cost (lhRunOutCapC C_sph C_host) idx =
      3060000 * (idx.n + 1) * lemma107Cost C_sph idx +
      1000 * lemma107Cost C_host idx +
      3065000 * (idx.n + 1) * inSz := by
    dsimp only [lemma107Cost, lhRunOutCapC, inSz]; ring
  have hTailLe : 3000 * idx.cylEnc.length + 1000 * idx.n + 5000 ≤ 5000 * (idx.n + 1) * inSz := by
    have h1 : 3000 * idx.cylEnc.length + 1000 * idx.n + 5000 ≤ 5000 * inSz := by
      dsimp only [inSz]; wr_omega
    have h2 : 1 ≤ idx.n + 1 := by wr_omega
    calc 3000 * idx.cylEnc.length + 1000 * idx.n + 5000
        ≤ 5000 * inSz := h1
      _ = 5000 * 1 * inSz := by ring
      _ ≤ 5000 * (idx.n + 1) * inSz := Nat.mul_le_mul_right inSz (Nat.mul_le_mul_left 5000 h2)
  have hCostLe : lhRunOutCost idx st ≤ lemma107Cost (lhRunOutCapC C_sph C_host) idx := by
    rw [hCapEq]
    change 3 * lhRunChildCylCost idx.n idx.cylEnc.length (lpSphereWords sphRec).length idx.n +
        1000 * hsD.H.encode.length + 3000 * idx.cylEnc.length + 1000 * idx.n + 5000 ≤ _
    have hH : 1000 * hsD.H.encode.length ≤ 1000 * lemma107Cost C_host idx :=
      Nat.mul_le_mul_left 1000 hHostFoot
    have h3065 : 3065000 * (idx.n + 1) * inSz =
        3060000 * (idx.n + 1) * inSz + 5000 * (idx.n + 1) * inSz := by ring
    rw [h3065]
    have hcomb := Nat.add_le_add (Nat.add_le_add hCylCostLe hH) hTailLe
    calc _ = (3 * lhRunChildCylCost idx.n idx.cylEnc.length (lpSphereWords sphRec).length idx.n +
              1000 * hsD.H.encode.length) +
             (3000 * idx.cylEnc.length + 1000 * idx.n + 5000) := by ring
      _ ≤ (3060000 * (idx.n + 1) * lemma107Cost C_sph idx + 3060000 * (idx.n + 1) * inSz +
           1000 * lemma107Cost C_host idx) +
          5000 * (idx.n + 1) * inSz := hcomb
      _ = _ := by ring
  exact ⟨hSpaceLeCost.trans hCostLe, hCostLe⟩

/-- Computability of `lhRunSphereCapC C_strip` from `Computable C_strip`. -/
theorem lhRunSphereCapC_computable {C_strip : ℕ → ℕ}
    (hCstrip : Computable C_strip) : Computable (lhRunSphereCapC C_strip) := by
  unfold lhRunSphereCapC
  have h1 : Computable fun pn : ℕ × ℕ => 1000000 * pn.2 + 4000000 :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 1000000) Computable.snd)
      (Computable.const 4000000)
  have h2 : Computable fun pn : ℕ × ℕ => 540000 * C_strip pn.1 + 6800000 :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 540000) (hCstrip.comp Computable.fst))
      (Computable.const 6800000)
  exact Primrec.nat_mul.to_comp.comp h1 h2

/-- Pure linear space and time bounds for Stage (d) (`lhRunSphereSpace` and `lhRunSphereCost`)
in terms of `lemma107Cost (lhRunSphereCapC C_strip) idx`, given the Stage (a)–(c) heap footprints.
-/
theorem lhRunSphere_budget_of_bounds {C_strip : ℕ → ℕ}
    (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (hCropCard : lhCropTabsCard idx ≤ lhRunCropSpace idx.cylEnc.length idx.linkEnc.length)
    (hCropSpB : lhRunCropSpace idx.cylEnc.length idx.linkEnc.length ≤
      300 * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1))
    (hRectCard : lhRectTabsCard idx.S.graph (lhRcD idx st 0) +
      lhRectTabsCard idx.S.graph (lhRcD idx st 1) ≤
      (8000 * C_strip idx.p + 100000) * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1))
    (hRefCard : lhRefineTabsCard idx st ≤
      (530000 * C_strip idx.p + 6601000) * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1)) :
    lhRunSphereSpace idx st ≤ lemma107Cost (lhRunSphereCapC C_strip) idx ∧
    lhRunSphereCost idx st ≤ lemma107Cost (lhRunSphereCapC C_strip) idx := by
  wr_set inSz := idx.cylEnc.length + idx.linkEnc.length + idx.n + 1
  have hSzLe : lhRunSphereSize idx st ≤
      inSz + lhCropTabsCard idx +
      (lhRectTabsCard idx.S.graph (lhRcD idx st 0) +
        lhRectTabsCard idx.S.graph (lhRcD idx st 1)) +
      lhRefineTabsCard idx st := by
    unfold lhRunSphereSize lhCropTabsCard lhRectTabsCard lhRefineTabsCard lhRefOneTabsCard
    dsimp only [inSz]; wr_omega
  have hSzCap : lhRunSphereSize idx st ≤ (540000 * C_strip idx.p + 6800000) * inSz := by
    have hlin : (540000 * C_strip idx.p + 6800000) * inSz =
        (8000 * C_strip idx.p + 100000) * inSz +
        (530000 * C_strip idx.p + 6601000) * inSz +
        (2000 * C_strip idx.p + 99000) * inSz := by ring
    have h301 : 1 * inSz + 300 * inSz ≤ (2000 * C_strip idx.p + 99000) * inSz := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right inSz (by wr_omega)
    wr_omega
  have hCostLe : lhRunSphereCost idx st ≤ lemma107Cost (lhRunSphereCapC C_strip) idx := by
    unfold lhRunSphereCost lemma107Cost lhRunSphereCapC
    calc (1000000 * idx.n + 4000000) * lhRunSphereSize idx st
        ≤ (1000000 * idx.n + 4000000) * ((540000 * C_strip idx.p + 6800000) * inSz) :=
          Nat.mul_le_mul_left _ hSzCap
      _ = (1000000 * idx.n + 4000000) * (540000 * C_strip idx.p + 6800000) * inSz := by ring
  have hSpLeCost : lhRunSphereSpace idx st ≤ lhRunSphereCost idx st := by
    unfold lhRunSphereSpace lhRunSphereCost
    exact Nat.mul_le_mul_right _ (by wr_omega)
  exact ⟨hSpLeCost.trans hCostLe, hCostLe⟩

end

end HandleBudgetProof

end MinorDecomp
