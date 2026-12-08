/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunMainAux
import MinorDecomp.Nest.BandAlgoLetterCrossCert
import MinorDecomp.Nest.BandAlgoGluePlanarSphere
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d)–(e) Footprint Upgrades and Stage (f) Budget Bounds (`BandAlgoLetterCrossRunOutFootprint`)

Strengthens `lcRunMainSphereSpec` and `lcRunMainHostSpec` using `tri_dom_sub` (without modifying
either spec) to extract the heap footprint bounds needed by Stage (f) (`lcRunOut`):

- `lcRunSphCoreSize idx st`: sum of the 8 sphere-word table sizes (`A_sph.F`, `|sphCells|`,
  flattened ports/verts/edges, flattened `D` verts/edges, flattened `Γ`).
- `lcRunSphere_bound`: derives `lcRunSphCoreSize idx st ≤ lemma107Cost C_sph idx` from
  `lcRunMainSphereSpec`.
- `lcRunHost_bound`: derives `hs.H.encode.length ≤ lemma107Cost C_host idx` from
  `lcRunMainHostSpec`.
- `lcRunOut_budget_of_bounds`: proves
  `lcRunOutSpace idx st ≤ lemma107Cost (lcRunOutCapC C_sph C_host) idx` and
  `lcRunOutCost idx st ≤ lemma107Cost (lcRunOutCapC C_sph C_host) idx` from those two footprint
  bounds and `letterCrossDet_childParts`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Lower-Bound Heap Cardinality Primitive (`LcHeapCardGe`) -/

@[expose] public section

/-- Every heap satisfying `P` has a finite domain of cardinality at least `n`. -/
def LcHeapCardGe (n : ℕ) (P : Assn) : Prop :=
  ∀ h c, P h c → ∃ S : Finset ℕ, (∀ a, h a ≠ none ↔ a ∈ S) ∧ n ≤ S.card

/-- Core sphere-table footprint needed to bound `(lpSphereWords (lcSphRec ...)).length`. -/
noncomputable def lcRunSphCoreSize (idx : Lemma107Idx) (st : LetterCrossStripOut) : ℕ :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  let sp := letterCrossSphereDet idx cr rc2 rf
  sp.A_sph.F + sp.sphCells.length +
    (sp.sphCells.map Cell.ports).flatten.length +
    (sp.sphCells.map Cell.verts).flatten.length +
    (sp.sphCells.map Cell.edges).flatten.length +
    (sp.D.map Cycle.verts).flatten.length +
    (sp.D.map Cycle.edges).flatten.length +
    sp.Γ.flatten.length

/-- `lcRunMainSphereSpec` strengthened with `lcRunSphCoreSize idx st ≤ lcRunSphereSpace idx st`. -/
noncomputable def lcRunMainSphereBoundSpec (w : ℕ) :
    Spec (Lemma107Idx × LetterCrossStripOut × LcRunInputPtrs × LcRunCropPtrs ×
      LcRunRectPtrs × LcRunRefinePtrs × ℕ) where
  pre := (lcRunMainSphereSpec w).pre
  post := fun (idx, st, ptIn, ptCrop, ptRect, ptRef, rem) args ret =>
    ⨆ (hp : ℕ) (newHp : ℕ) (ptSp : LcRunSpherePtrs),
      ⌜args = [idx.p, idx.n, ptIn.cylPtr, ptCrop.pDesc, ptRect.pDesc, ptRef.pDesc, hp] ∧
        ret = newHp ∧ ptSp.pDesc = hp ∧ ptSp.Fits idx st w ∧ LcRunSphChordOk idx st ∧
        hp ≤ newHp ∧ newHp ≤ hp + lcRunSphereSpace idx st ∧
        lcRunSphCoreSize idx st ≤ lcRunSphereSpace idx st⌝ *
      lcRunInputTabs idx ptIn *
      lcRunCropTabs idx ptCrop *
      lcRunRectTabs idx st ptRect *
      lcRunRefineTabs idx st ptRef *
      lcRunSphereTabs idx st ptSp *
      Assn.free newHp rem * Assn.gc

/-- `lcRunMainHostSpec` strengthened with `hs.H.encode.length ≤ lcRunHostSpace idx st`. -/
noncomputable def lcRunMainHostBoundSpec (w : ℕ) :
    Spec (Lemma107Idx × LetterCrossStripOut × LcRunInputPtrs × LcRunCropPtrs ×
      LcRunRectPtrs × LcRunRefinePtrs × LcRunSpherePtrs × ℕ) where
  pre := (lcRunMainHostSpec w).pre
  post := fun (idx, st, ptIn, ptCrop, ptRect, ptRef, ptSp, rem) args ret =>
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let hs := letterCrossHostDet cr rc2 rf sp
    ⨆ (hp : ℕ) (newHp : ℕ) (ptHost : LcRunHostPtrs),
      ⌜args = [idx.p, idx.n, ptIn.cylPtr, ptCrop.pDesc, ptRect.pDesc, ptRef.pDesc, ptSp.pDesc, hp] ∧
        ret = newHp ∧ ptHost.pDesc = hp ∧ ptHost.Fits idx st w ∧
        hp ≤ newHp ∧ newHp ≤ hp + lcRunHostSpace idx st ∧
        hs.H.encode.length ≤ lcRunHostSpace idx st⌝ *
      lcRunInputTabs idx ptIn *
      lcRunCropTabs idx ptCrop *
      lcRunRectTabs idx st ptRect *
      lcRunRefineTabs idx st ptRef *
      lcRunSphereTabs idx st ptSp *
      lcRunHostTabs idx st ptHost *
      Assn.free newHp rem * Assn.gc

end

public section

lemma lcHeapCardGe_list (p : ℕ) (xs : List ℕ) : LcHeapCardGe xs.length (Assn.list p xs) := by
  intro h c hh
  obtain ⟨S, hS, hc⟩ := lcHeapCard_list p xs h c hh
  exact ⟨S, hS, hc.ge⟩

lemma lcHeapCardGe_list_zero (p : ℕ) (xs : List ℕ) : LcHeapCardGe 0 (Assn.list p xs) := by
  intro h c hh
  obtain ⟨S, hS, _⟩ := lcHeapCard_list p xs h c hh
  exact ⟨S, hS, Nat.zero_le _⟩

lemma lcHeapCardGe_free (p n : ℕ) : LcHeapCardGe n (Assn.free p n) := by
  simpa [Assn.free] using lcHeapCardGe_list p (List.replicate n 0)

lemma lcHeapCardGe_mul {m n : ℕ} {P Q : Assn} (hP : LcHeapCardGe m P) (hQ : LcHeapCardGe n Q) :
    LcHeapCardGe (m + n) (P * Q) := by
  classical
  rintro h c ⟨h₁, h₂, c₁, c₂, hd, rfl, -, h1, h2⟩
  obtain ⟨S₁, hS₁, hc₁⟩ := hP h₁ c₁ h1
  obtain ⟨S₂, hS₂, hc₂⟩ := hQ h₂ c₂ h2
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun a ha1 ha2 => by
    rcases hd a with h | h
    · exact ((hS₁ a).mpr ha1) h
    · exact ((hS₂ a).mpr ha2) h
  refine ⟨S₁ ∪ S₂, fun a => ?_, by rw [Finset.card_union_of_disjoint hdisj]; wr_omega⟩
  rw [Heap.union_apply, Finset.mem_union]
  cases ha1 : h₁ a with
  | none =>
    have hna : a ∉ S₁ := fun ha => ((hS₁ a).mpr ha) ha1
    simpa [hna] using hS₂ a
  | some v =>
    have ha : a ∈ S₁ := (hS₁ a).mp (by simp [ha1]); simp [ha]

lemma lcHeapCardGe_mono {m n : ℕ} {P : Assn} (hmn : m ≤ n) (hP : LcHeapCardGe n P) :
    LcHeapCardGe m P := fun h c hh => by
  obtain ⟨S, hS, hc⟩ := hP h c hh
  exact ⟨S, hS, le_trans hmn hc⟩

lemma lcHeapCardGe_in_free {D : Set ℕ} {A B C : Assn} {hp L m : ℕ} {h h' : Heap} {c c' : ℤ}
    (hA : LcFixedDom D A) (hB : LcHeapCardGe m B)
    (hpre : (A * Assn.free hp L) h c)
    (hpost : (A * B * C) h' c') (hsub : ∀ a, h' a ≠ none → h a ≠ none) :
    m ≤ L := by
  obtain ⟨hA0, hFr0, cA0, cFr0, -, rfl, -, hhA0, hhFr0⟩ := hpre
  obtain ⟨hAB, hC, cAB, cC, -, rfl, -, ⟨hA1, hB1, cA1, cB1, hdAB, rfl, -, hhA1, hhB1⟩, -⟩ := hpost
  obtain ⟨SB, hSB, hmSB⟩ := hB hB1 cB1 hhB1
  obtain ⟨SFr, hSFr, hFrCard⟩ := lcHeapCard_free hp L hFr0 cFr0 hhFr0
  have hSubSet : SB ⊆ SFr := by
    intro a haSB
    have hb : hB1 a ≠ none := (hSB a).mpr haSB
    have ha1 : hA1 a = none := (hdAB a).resolve_right hb
    have hnaD : a ∉ D := fun haD => ((hA hA1 cA1 hhA1 a).mpr haD) ha1
    have ha0 : hA0 a = none := by by_contra hne; exact hnaD ((hA hA0 cA0 hhA0 a).mp hne)
    have hmem : (hA0.union hFr0) a ≠ none :=
      hsub a (lcUnion_ne_none_left (lcUnion_ne_none_right hb))
    rw [Heap.union_apply, ha0] at hmem
    exact (hSFr a).mp hmem
  exact le_trans hmSB (hFrCard ▸ Finset.card_le_card hSubSet)

end

/-! ## 2. `lcRunSphere_bound` and `lcRunHost_bound` -/

private lemma lcFixedDom_rectTabs (idx : Lemma107Idx) (st : LetterCrossStripOut) (pt : LcRunRectPtrs) :
    ∃ D, LcFixedDom D (lcRunRectTabs idx st pt) := by
  unfold lcRunRectTabs; dsimp only
  repeat first | exact ⟨_, lcFixedDom_list _ _⟩ | apply lcFixedDom_exists_mul

private lemma lcFixedDom_refineTabs (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunRefinePtrs) : ∃ D, LcFixedDom D (lcRunRefineTabs idx st pt) := by
  unfold lcRunRefineTabs; dsimp only
  repeat first | exact ⟨_, lcFixedDom_list _ _⟩ | apply lcFixedDom_exists_mul

private lemma lcFixedDom_sphereTabs (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunSpherePtrs) : ∃ D, LcFixedDom D (lcRunSphereTabs idx st pt) := by
  unfold lcRunSphereTabs; dsimp only
  repeat first | exact ⟨_, lcFixedDom_list _ _⟩ | apply lcFixedDom_exists_mul

public lemma lcHeapCardGe_mul_l0 {m : ℕ} {P Q : Assn}
    (hP : LcHeapCardGe 0 P) (hQ : LcHeapCardGe m Q) : LcHeapCardGe m (P * Q) := by
  simpa using lcHeapCardGe_mul hP hQ

public lemma lcHeapCardGe_mul_r0 {m : ℕ} {P Q : Assn}
    (hP : LcHeapCardGe m P) (hQ : LcHeapCardGe 0 Q) : LcHeapCardGe m (P * Q) := by
  simpa using lcHeapCardGe_mul hP hQ

private lemma lcHeapCardGe_sphereTabs (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunSpherePtrs) :
    LcHeapCardGe (lcRunSphCoreSize idx st) (lcRunSphereTabs idx st pt) := by
  unfold lcRunSphCoreSize lcRunSphereTabs; dsimp only
  wr_set sp := letterCrossSphereDet idx (letterCrossCropDet idx)
    (letterCrossRectDet idx (letterCrossCropDet idx) st)
    (letterCrossRefineDet (letterCrossCropDet idx) (letterCrossRectDet idx (letterCrossCropDet idx) st))
  have hT0 : LcHeapCardGe sp.A_sph.F (Assn.list pt.pSphT0 (mapT0Table sp.A_sph.toMap)) := by
    simpa [mapT0Table_length] using lcHeapCardGe_list pt.pSphT0 (mapT0Table sp.A_sph.toMap)
  have hFace : LcHeapCardGe sp.sphCells.length (Assn.list pt.pSphFace (sp.sphCells.map Cell.face)) := by
    simpa using lcHeapCardGe_list pt.pSphFace (sp.sphCells.map Cell.face)
  have hPF := lcHeapCardGe_list pt.pSphPF (sp.sphCells.map Cell.ports).flatten
  have hVF := lcHeapCardGe_list pt.pSphVF (sp.sphCells.map Cell.verts).flatten
  have hEF := lcHeapCardGe_list pt.pSphEF (sp.sphCells.map Cell.edges).flatten
  have hDV := lcHeapCardGe_list pt.pDVFlat (sp.D.map Cycle.verts).flatten
  have hDE := lcHeapCardGe_list pt.pDEFlat (sp.D.map Cycle.edges).flatten
  have hGm := lcHeapCardGe_list pt.pGamFlat sp.Γ.flatten
  -- Strip 6 trailing zero-counted lists, then match the 8 counted lists right-to-left:
  refine lcHeapCardGe_mul_r0 (lcHeapCardGe_mul_r0 (lcHeapCardGe_mul_r0 (lcHeapCardGe_mul_r0
    (lcHeapCardGe_mul_r0 (lcHeapCardGe_mul_r0 ?_ (lcHeapCardGe_list_zero _ _))
    (lcHeapCardGe_list_zero _ _)) (lcHeapCardGe_list_zero _ _)) (lcHeapCardGe_list_zero _ _))
    (lcHeapCardGe_list_zero _ _)) (lcHeapCardGe_list_zero _ _)
  refine lcHeapCardGe_mul (lcHeapCardGe_mul_r0 ?_ (lcHeapCardGe_list_zero _ _)) hGm
  refine lcHeapCardGe_mul (lcHeapCardGe_mul_r0 ?_ (lcHeapCardGe_list_zero _ _)) hDE
  refine lcHeapCardGe_mul (lcHeapCardGe_mul_r0 (lcHeapCardGe_mul_r0 (lcHeapCardGe_mul_r0
    (lcHeapCardGe_mul_r0 ?_ (lcHeapCardGe_list_zero _ _)) (lcHeapCardGe_list_zero _ _))
    (lcHeapCardGe_list_zero _ _)) (lcHeapCardGe_list_zero _ _)) hDV
  refine lcHeapCardGe_mul (lcHeapCardGe_mul_r0 ?_ (lcHeapCardGe_list_zero _ _)) hEF
  refine lcHeapCardGe_mul (lcHeapCardGe_mul_r0 ?_ (lcHeapCardGe_list_zero _ _)) hVF
  refine lcHeapCardGe_mul (lcHeapCardGe_mul_r0 ?_ (lcHeapCardGe_list_zero _ _)) hPF
  refine lcHeapCardGe_mul (lcHeapCardGe_mul_r0 (lcHeapCardGe_mul_r0 (lcHeapCardGe_mul_r0
    (lcHeapCardGe_mul_r0 (lcHeapCardGe_mul_r0 ?_ (lcHeapCardGe_list_zero _ _))
    (lcHeapCardGe_list_zero _ _)) (lcHeapCardGe_list_zero _ _)) (lcHeapCardGe_list_zero _ _))
    (lcHeapCardGe_list_zero _ _)) hFace
  refine lcHeapCardGe_mul_l0 ?_ hT0
  repeat first | exact lcHeapCardGe_list_zero _ _ | apply lcHeapCardGe_mul_r0

private lemma lcHeapCardGe_hostTabs (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunHostPtrs) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let hs := letterCrossHostDet cr rc2 rf sp
    LcHeapCardGe hs.H.encode.length (lcRunHostTabs idx st pt) := by
  unfold lcRunHostTabs; dsimp only
  refine lcHeapCardGe_mono ?_ (lcHeapCardGe_mul (lcHeapCardGe_list_zero _ _) (lcHeapCardGe_list _ _))
  wr_omega

public section

/-- Upgrade `lcRunMainSphereSpec` via `tri_dom_sub` to expose `lcRunSphCoreSize idx st ≤ lcRunSphereSpace idx st`. -/
theorem lcRunSphere_bound {w : ℕ} {p : Program} {f : ℕ}
    (h : Meets w p f ((lcRunMainSphereSpec w).withCost fun x _ => lcRunSphereCost x.1 x.2.1)) :
    Meets w p f ((lcRunMainSphereBoundSpec w).withCost fun x _ => lcRunSphereCost x.1 x.2.1) := by
  obtain ⟨body, hproc, ht⟩ := h
  refine ⟨body, hproc, fun ⟨idx, st, ptIn, ptCrop, ptRect, ptRef, rem⟩ args st0 ω h0 hf c0 hP hd hin hok hw => ?_⟩
  obtain ⟨o, st', k, h', c', hrun, hq, hd', hin', hok', hk, hsub⟩ :=
    tri_dom_sub (ht (idx, st, ptIn, ptCrop, ptRect, ptRef, rem) args) st0 ω h0 hf c0 hP hd hin hok hw
  obtain ⟨-, hpre⟩ := Assn.pure_mul_apply.mp hP
  dsimp only [Spec.withCost, lcRunMainSphereSpec] at hpre hq
  obtain ⟨hpre0, hcr, cpre0, ccr, -, rfl, -, hpre1, ⟨rfl, -⟩⟩ := hpre
  have hpre0_eq : hpre0.union Heap.empty = hpre0 := by
    funext a; rw [Heap.union_apply]; cases hpre0 a <;> rfl
  rw [hpre0_eq] at hsub
  obtain ⟨hp0, hpre2⟩ := (Assn.iSup_apply _ _ _).mp hpre1
  wr_set A := lcRunInputTabs idx ptIn * lcRunCropTabs idx ptCrop *
    lcRunRectTabs idx st ptRect * lcRunRefineTabs idx st ptRef
  have hpre3 : (⌜args = [idx.p, idx.n, ptIn.cylPtr, ptCrop.pDesc, ptRect.pDesc, ptRef.pDesc, hp0] ∧
      Lemma107Pre wallBandStepD idx ∧ idx.ℓ = .crosscap ∧ LcRunValidStrip idx st ∧
      ptIn.Fits idx w ∧ ptCrop.Fits idx w ∧ ptRect.Fits idx st w ∧ ptRef.Fits idx st w ∧
      hp0 + lcRunSphereSpace idx st + rem < 2 ^ w⌝ *
      (A * Assn.free hp0 (lcRunSphereSpace idx st + rem))) hpre0 cpre0 := by
    dsimp only [A]; simpa only [mul_assoc] using hpre2
  obtain ⟨-, hpreA⟩ := Assn.pure_mul_apply.mp hpre3
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, hq1, hgc⟩ := hq
  obtain ⟨hp, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq1
  obtain ⟨newHp, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨ptSp, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  have hq3 : (⌜args = [idx.p, idx.n, ptIn.cylPtr, ptCrop.pDesc, ptRect.pDesc, ptRef.pDesc, hp] ∧
      o.value = newHp ∧ ptSp.pDesc = hp ∧ ptSp.Fits idx st w ∧ LcRunSphChordOk idx st ∧
      hp ≤ newHp ∧ newHp ≤ hp + lcRunSphereSpace idx st⌝ *
      (A * (lcRunSphereTabs idx st ptSp * Assn.free newHp rem) * Assn.gc)) h1 c1 := by
    dsimp only [A]; simpa only [mul_assoc] using hq2
  obtain ⟨hφ, hqBody⟩ := Assn.pure_mul_apply.mp hq3
  obtain ⟨DA, hDA⟩ := lcFixedDom_exists_mul
    (lcFixedDom_exists_mul (lcFixedDom_exists_mul (lcFixedDom_inputTabs idx ptIn)
      (lcFixedDom_cropTabs idx ptCrop)) (lcFixedDom_rectTabs idx st ptRect))
    (lcFixedDom_refineTabs idx st ptRef)
  have hcard : lcRunSphCoreSize idx st + rem ≤ lcRunSphereSpace idx st + rem :=
    lcHeapCardGe_in_free hDA
      (lcHeapCardGe_mul (lcHeapCardGe_sphereTabs idx st ptSp) (lcHeapCardGe_free newHp rem))
      hpreA hqBody (fun a ha => hsub a (lcUnion_ne_none_left ha))
  have hSphLe : lcRunSphCoreSize idx st ≤ lcRunSphereSpace idx st := by wr_omega
  refine ⟨o, st', k, h1.union h2, c1 + c2, hrun, ?_, hd', hin', hok', hk⟩
  refine ⟨h1, h2, c1, c2, hd12, rfl, rfl, ?_, hgc⟩
  dsimp only [Spec.withCost, lcRunMainSphereBoundSpec]
  refine (Assn.iSup_apply _ _ _).mpr ⟨hp, (Assn.iSup_apply _ _ _).mpr
    ⟨newHp, (Assn.iSup_apply _ _ _).mpr ⟨ptSp, ?_⟩⟩⟩
  have hqOut : (⌜args = [idx.p, idx.n, ptIn.cylPtr, ptCrop.pDesc, ptRect.pDesc, ptRef.pDesc, hp] ∧
      o.value = newHp ∧ ptSp.pDesc = hp ∧ ptSp.Fits idx st w ∧ LcRunSphChordOk idx st ∧
      hp ≤ newHp ∧ newHp ≤ hp + lcRunSphereSpace idx st ∧
      lcRunSphCoreSize idx st ≤ lcRunSphereSpace idx st⌝ *
      (A * (lcRunSphereTabs idx st ptSp * Assn.free newHp rem) * Assn.gc)) h1 c1 :=
    Assn.pure_mul_apply.mpr ⟨⟨hφ.1, hφ.2.1, hφ.2.2.1, hφ.2.2.2.1, hφ.2.2.2.2.1, hφ.2.2.2.2.2.1,
      hφ.2.2.2.2.2.2, hSphLe⟩, hqBody⟩
  dsimp only [A] at hqOut; simpa only [mul_assoc] using hqOut

/-- Upgrade `lcRunMainHostSpec` via `tri_dom_sub` to expose `hs.H.encode.length ≤ lcRunHostSpace idx st`. -/
theorem lcRunHost_bound {w : ℕ} {p : Program} {f : ℕ}
    (h : Meets w p f ((lcRunMainHostSpec w).withCost fun x _ => lcRunHostCost x.1 x.2.1)) :
    Meets w p f ((lcRunMainHostBoundSpec w).withCost fun x _ => lcRunHostCost x.1 x.2.1) := by
  obtain ⟨body, hproc, ht⟩ := h
  refine ⟨body, hproc, fun ⟨idx, st, ptIn, ptCrop, ptRect, ptRef, ptSp, rem⟩ args st0 ω h0 hf c0 hP hd hin hok hw => ?_⟩
  obtain ⟨o, st', k, h', c', hrun, hq, hd', hin', hok', hk, hsub⟩ :=
    tri_dom_sub (ht (idx, st, ptIn, ptCrop, ptRect, ptRef, ptSp, rem) args) st0 ω h0 hf c0 hP hd hin hok hw
  obtain ⟨-, hpre⟩ := Assn.pure_mul_apply.mp hP
  dsimp only [Spec.withCost, lcRunMainHostSpec] at hpre hq
  obtain ⟨hpre0, hcr, cpre0, ccr, -, rfl, -, hpre1, ⟨rfl, -⟩⟩ := hpre
  have hpre0_eq : hpre0.union Heap.empty = hpre0 := by
    funext a; rw [Heap.union_apply]; cases hpre0 a <;> rfl
  rw [hpre0_eq] at hsub
  obtain ⟨hp0, hpre2⟩ := (Assn.iSup_apply _ _ _).mp hpre1
  wr_set A := lcRunInputTabs idx ptIn * lcRunCropTabs idx ptCrop *
    lcRunRectTabs idx st ptRect * lcRunRefineTabs idx st ptRef * lcRunSphereTabs idx st ptSp
  have hpre3 : (⌜args = [idx.p, idx.n, ptIn.cylPtr, ptCrop.pDesc, ptRect.pDesc, ptRef.pDesc,
        ptSp.pDesc, hp0] ∧
      Lemma107Pre wallBandStepD idx ∧ idx.ℓ = .crosscap ∧ LcRunValidStrip idx st ∧
      LcRunSphChordOk idx st ∧
      ptIn.Fits idx w ∧ ptCrop.Fits idx w ∧ ptRect.Fits idx st w ∧
      ptRef.Fits idx st w ∧ ptSp.Fits idx st w ∧
      hp0 + lcRunHostSpace idx st + rem < 2 ^ w⌝ *
      (A * Assn.free hp0 (lcRunHostSpace idx st + rem))) hpre0 cpre0 := by
    dsimp only [A]; simpa only [mul_assoc] using hpre2
  obtain ⟨-, hpreA⟩ := Assn.pure_mul_apply.mp hpre3
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, hq1, hgc⟩ := hq
  obtain ⟨hp, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq1
  obtain ⟨newHp, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨ptHost, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  have hq3 : (⌜args = [idx.p, idx.n, ptIn.cylPtr, ptCrop.pDesc, ptRect.pDesc, ptRef.pDesc,
        ptSp.pDesc, hp] ∧
      o.value = newHp ∧ ptHost.pDesc = hp ∧ ptHost.Fits idx st w ∧
      hp ≤ newHp ∧ newHp ≤ hp + lcRunHostSpace idx st⌝ *
      (A * (lcRunHostTabs idx st ptHost * Assn.free newHp rem) * Assn.gc)) h1 c1 := by
    dsimp only [A]; simpa only [mul_assoc] using hq2
  obtain ⟨hφ, hqBody⟩ := Assn.pure_mul_apply.mp hq3
  obtain ⟨DA, hDA⟩ := lcFixedDom_exists_mul
    (lcFixedDom_exists_mul
      (lcFixedDom_exists_mul (lcFixedDom_exists_mul (lcFixedDom_inputTabs idx ptIn)
        (lcFixedDom_cropTabs idx ptCrop)) (lcFixedDom_rectTabs idx st ptRect))
      (lcFixedDom_refineTabs idx st ptRef))
    (lcFixedDom_sphereTabs idx st ptSp)
  have hcard := lcHeapCardGe_in_free hDA
    (lcHeapCardGe_mul (lcHeapCardGe_hostTabs idx st ptHost) (lcHeapCardGe_free newHp rem))
    hpreA hqBody (fun a ha => hsub a (lcUnion_ne_none_left ha))
  have hHostLe : (letterCrossHostDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))
      (letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st)))).H.encode.length ≤
      lcRunHostSpace idx st := by wr_omega
  refine ⟨o, st', k, h1.union h2, c1 + c2, hrun, ?_, hd', hin', hok', hk⟩
  refine ⟨h1, h2, c1, c2, hd12, rfl, rfl, ?_, hgc⟩
  dsimp only [Spec.withCost, lcRunMainHostBoundSpec]
  refine (Assn.iSup_apply _ _ _).mpr ⟨hp, (Assn.iSup_apply _ _ _).mpr
    ⟨newHp, (Assn.iSup_apply _ _ _).mpr ⟨ptHost, ?_⟩⟩⟩
  have hqOut : (⌜args = [idx.p, idx.n, ptIn.cylPtr, ptCrop.pDesc, ptRect.pDesc, ptRef.pDesc,
        ptSp.pDesc, hp] ∧
      o.value = newHp ∧ ptHost.pDesc = hp ∧ ptHost.Fits idx st w ∧
      hp ≤ newHp ∧ newHp ≤ hp + lcRunHostSpace idx st ∧
      (letterCrossHostDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st))
        (letterCrossSphereDet idx (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st)
          (letterCrossRefineDet (letterCrossCropDet idx)
            (letterCrossRectDet idx (letterCrossCropDet idx) st)))).H.encode.length ≤
        lcRunHostSpace idx st⌝ *
      (A * (lcRunHostTabs idx st ptHost * Assn.free newHp rem) * Assn.gc)) h1 c1 :=
    Assn.pure_mul_apply.mpr ⟨⟨hφ.1, hφ.2.1, hφ.2.2.1, hφ.2.2.2.1, hφ.2.2.2.2.1,
      hφ.2.2.2.2.2, hHostLe⟩, hqBody⟩
  dsimp only [A] at hqOut; simpa only [mul_assoc] using hqOut

end

/-! ## 3. Bounding `sphLen`, `lcRunOutSpace`, and `lcRunOutCost` -/

private lemma cell_encode_flatten_len (cs : List Cell) :
    (cs.map Cell.encode).flatten.length =
      4 * cs.length + (cs.map Cell.ports).flatten.length +
      (cs.map Cell.verts).flatten.length + (cs.map Cell.edges).flatten.length := by
  induction cs with
  | nil => simp
  | cons c tl ih =>
    have hc : c.encode.length = c.ports.length + c.verts.length + c.edges.length + 4 := by
      simp [Cell.encode, encList]; wr_omega
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons, ih, hc]
    wr_omega

private lemma flatMap_map_length {α β γ : Type} (ps : List α) (qs : List β) (f : α → β → γ) :
    (ps.flatMap fun a => qs.map fun b => f a b).length = ps.length * qs.length := by
  induction ps with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih]
    ring

private lemma lpRefWords_len_le (sp : PlanarSphereDet) (k : ℕ)
    (hord : (sp.cells.getD k emptyCell).ports.length ≤ 3) :
    (lpRefWords sp k).length ≤ 11 := by
  unfold lpRefWords
  simp only [List.length_append, List.length_cons, List.length_nil, flatMap_map_length]
  have hsq : (sp.cells.getD k emptyCell).ports.length *
      (sp.cells.getD k emptyCell).ports.length ≤ 9 := Nat.mul_le_mul hord hord
  wr_omega

private lemma list_flatten_map_range_le {n B : ℕ} {f : ℕ → List ℕ}
    (hf : ∀ k < n, (f k).length ≤ B) :
    ((List.range n).map f).flatten.length ≤ n * B := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.length_append]
    have h1 := ih (fun k hk => hf k (by wr_omega))
    have h2 := hf m (by wr_omega)
    have h3 : (m + 1) * B = m * B + B := by ring
    wr_omega

private lemma bandSphere_words_parts_eq {G : Graph} {n : ℕ} (sph : BandSphere G n)
    (sp : PlanarSphereDet) (hW : sph.words = lpSphereWords sp) :
    sp.ports = sph.ports ∧
    sp.cells.length = sph.cells.length ∧
    (lpSphereParts sp).length = 3 + 2 * sp.cells.length + 9 * n + 6 ∧
    ∀ k < sp.cells.length, (sp.cells.getD k emptyCell).ports.length ≤ 3 := by
  have hLenParts : (lpSphereParts sp).length = sph.parts.length := by
    have h0 := congrArg (fun ws => ws.getD 0 0) hW
    dsimp only [BandSphere.words, lpSphereWords, encParts] at h0
    simpa using h0.symm
  have hSphPartsLen : sph.parts.length = 3 + 2 * sph.cells.length + 9 * n + 6 := by
    unfold BandSphere.parts
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn]
    wr_omega
  have hUnp : ∀ i < sph.parts.length, (lpSphereParts sp).getD i [] = sph.parts.getD i [] := fun i hi => by
    have h1 := congrArg (fun ws => unpackPart ws i) hW
    dsimp only [BandSphere.words, lpSphereWords] at h1
    rw [unpackPart_encParts _ hi, unpackPart_encParts _ (hLenParts.symm ▸ hi)] at h1
    exact h1.symm
  have hPorts : sp.ports = sph.ports := by
    have h2 := hUnp 2 (by wr_omega)
    dsimp only [lpSphereParts, BandSphere.parts] at h2
    simpa using h2
  have hMeta : [sp.fOpen, sp.fOut, sp.cells.length] = [sph.fOpen.1, sph.fOut.1, sph.cells.length] := by
    have h1 := hUnp 1 (by wr_omega)
    dsimp only [lpSphereParts, BandSphere.parts] at h1
    simpa using h1
  have hCellsLen : sp.cells.length = sph.cells.length := by
    injection hMeta with _ hrest
    injection hrest with _ hrest2
    injection hrest2
  have hCellEnc : ∀ k < sp.cells.length,
      (sp.cells.getD k emptyCell).encode = (sph.cells.getD k emptyCell).encode := by
    intro k hk
    have hk' : k < sph.cells.length := hCellsLen ▸ hk
    have h3 := hUnp (3 + k) (by wr_omega)
    have hL : (lpSphereParts sp).getD (3 + k) [] = (sp.cells.getD k emptyCell).encode := by
      unfold lpSphereParts
      simp only [List.append_assoc]
      rw [List.getD_append_right _ _ _ _ (by simp)]
      simp only [List.length_cons, List.length_nil, show 3 + k - 3 = k by wr_omega]
      rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_left (by simp [hk]),
        List.getElem_map, List.getD_eq_getElem _ _ hk]
    have hR : sph.parts.getD (3 + k) [] = (sph.cells.getD k emptyCell).encode := by
      unfold BandSphere.parts
      simp only [List.append_assoc]
      rw [List.getD_append_right _ _ _ _ (by simp)]
      simp only [List.length_cons, List.length_nil, show 3 + k - 3 = k by wr_omega]
      rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_left (by simp [hk']),
        List.getElem_ofFn, List.getD_eq_getElem _ _ hk']; rfl
    rw [← hL, ← hR, h3]
  have hOrd : ∀ k < sp.cells.length, (sp.cells.getD k emptyCell).ports.length ≤ 3 := by
    intro k hk
    have hk' : k < sph.cells.length := hCellsLen ▸ hk
    have he := congrArg (fun ws => ws.getD 0 0) (hCellEnc k hk)
    simp only [Cell.encode, encList, List.cons_append, List.getD_cons_zero] at he
    rw [he, List.getD_eq_getElem _ _ hk']
    exact sph.cell_ord _ (List.getElem_mem hk')
  exact ⟨hPorts, hCellsLen, by rw [hLenParts, hSphPartsLen, hCellsLen], hOrd⟩

private lemma bandSphere_ports_len_le {G : Graph} {n : ℕ} (sph : BandSphere G n) :
    sph.ports.length ≤ G.n := by
  have hlt : ∀ v ∈ sph.ports, v < G.n := fun v hv => by
    obtain ⟨x, _, pos, _, _, hlab⟩ := sph.ports_app
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    exact sph.nodes_lt _ ⟨_, hlab ⟨i, hi⟩⟩
  have hsub : sph.ports.toFinset ⊆ Finset.range G.n := fun v hv =>
    Finset.mem_range.mpr (hlt v (List.mem_toFinset.mp hv))
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup sph.ports_nodup, Finset.card_range] at hc
  exact hc

public theorem lpSphereWords_le_of_bandSphere {G : Graph} {n : ℕ} (sph : BandSphere G n)
    (sp : PlanarSphereDet) (hW : sph.words = lpSphereWords sp) :
    (lpSphereWords sp).length ≤
      17 * (sp.M.F + sp.cells.length +
        (sp.cells.map Cell.ports).flatten.length +
        (sp.cells.map Cell.verts).flatten.length +
        (sp.cells.map Cell.edges).flatten.length +
        (sp.D.map Cycle.verts).flatten.length +
        (sp.D.map Cycle.edges).flatten.length +
        sp.Γ.flatten.length) + G.n + 9 * n + 15 := by
  obtain ⟨hPorts, _, hPartsLen, hOrd⟩ := bandSphere_words_parts_eq sph sp hW
  have hOpLe : sp.ports.length ≤ G.n := by
    rw [hPorts]; exact bandSphere_ports_len_le sph
  have hRefLe : ((List.range sp.cells.length).map (lpRefWords sp)).flatten.length ≤
      11 * sp.cells.length := by
    have h := list_flatten_map_range_le (n := sp.cells.length) (B := 11)
      (f := lpRefWords sp) (fun k hk => lpRefWords_len_le sp k (hOrd k hk))
    have hmul : sp.cells.length * 11 = 11 * sp.cells.length := by ring
    wr_omega
  rw [lpSphereWords_length_decomp sp, hPartsLen, cell_encode_flatten_len]
  have hMenc : sp.M.encode.length = 4 * sp.M.F + 1 := by
    unfold NodeMap.encode Map.encode; simp; wr_omega
  wr_omega

section BudgetProof

attribute [local irreducible] letterCrossCropDet letterCrossRectDet letterCrossRefineDet
  letterCrossSphereDet letterCrossHostDet letterCrossOutDet

public section

/-- Computability of `lcRunSphereCapC C_strip` from `Computable C_strip`. -/
theorem lcRunSphereCapC_computable {C_strip : ℕ → ℕ}
    (hCstrip : Computable C_strip) : Computable (lcRunSphereCapC C_strip) := by
  unfold lcRunSphereCapC
  have h1 : Computable fun pn : ℕ × ℕ => 500000 * pn.2 + 2000000 :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 500000) Computable.snd)
      (Computable.const 2000000)
  have h2 : Computable fun pn : ℕ × ℕ => 700000 * C_strip pn.1 + 4100000 :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 700000) (hCstrip.comp Computable.fst))
      (Computable.const 4100000)
  exact Primrec.nat_mul.to_comp.comp h1 h2

/-- Pure linear space and time bounds for Stage (d) (`lcRunSphereSpace` and `lcRunSphereCost`)
in terms of `lemma107Cost (lcRunSphereCapC C_strip) idx`, given the Stage (a)–(c) heap footprints.
-/
theorem lcRunSphere_budget_of_bounds {C_strip : ℕ → ℕ}
    (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (hCropCard : lcCropTabsCard idx ≤ lcRunCropSpace idx.cylEnc.length idx.linkEnc.length)
    (hCropSpB : lcRunCropSpace idx.cylEnc.length idx.linkEnc.length ≤
      200 * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1))
    (hBCCard : lcRectTabsCard idx st + lcRefineTabsCard idx st ≤
      (670000 * C_strip idx.p + 4025000) * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1)) :
    lcRunSphereSpace idx st ≤ lemma107Cost (lcRunSphereCapC C_strip) idx ∧
    lcRunSphereCost idx st ≤ lemma107Cost (lcRunSphereCapC C_strip) idx := by
  wr_set inSz := idx.cylEnc.length + idx.linkEnc.length + idx.n + 1
  have hSzLe : lcRunSphereSize idx st ≤
      inSz + lcCropTabsCard idx + (lcRectTabsCard idx st + lcRefineTabsCard idx st) := by
    unfold lcRunSphereSize lcCropTabsCard lcRectTabsCard lcRefineTabsCard
    dsimp only [inSz]; wr_omega
  have hSzCap : lcRunSphereSize idx st ≤ (700000 * C_strip idx.p + 4100000) * inSz := by
    have hlin : (700000 * C_strip idx.p + 4100000) * inSz =
        (670000 * C_strip idx.p + 4025000) * inSz +
        (30000 * C_strip idx.p + 75000) * inSz := by ring
    have h201 : 1 * inSz + 200 * inSz ≤ (30000 * C_strip idx.p + 75000) * inSz := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right inSz (by wr_omega)
    wr_omega
  have hCostLe : lcRunSphereCost idx st ≤ lemma107Cost (lcRunSphereCapC C_strip) idx := by
    unfold lcRunSphereCost lemma107Cost lcRunSphereCapC
    calc (500000 * idx.n + 2000000) * lcRunSphereSize idx st
        ≤ (500000 * idx.n + 2000000) * ((700000 * C_strip idx.p + 4100000) * inSz) :=
          Nat.mul_le_mul_left _ hSzCap
      _ = (500000 * idx.n + 2000000) * (700000 * C_strip idx.p + 4100000) * inSz := by ring
  have hSpLeCost : lcRunSphereSpace idx st ≤ lcRunSphereCost idx st := by
    unfold lcRunSphereSpace lcRunSphereCost
    exact Nat.mul_le_mul_right _ (by wr_omega)
  exact ⟨hSpLeCost.trans hCostLe, hCostLe⟩

/-- Computability of `lcRunHostCapC C_strip` from `Computable C_strip`. -/
theorem lcRunHostCapC_computable {C_strip : ℕ → ℕ}
    (hCstrip : Computable C_strip) : Computable (lcRunHostCapC C_strip) := by
  unfold lcRunHostCapC
  have h2 : Computable fun pn : ℕ × ℕ => 700000 * C_strip pn.1 + 4100000 :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 700000) (hCstrip.comp Computable.fst))
      (Computable.const 4100000)
  exact Primrec.nat_mul.to_comp.comp (Computable.const 1850000) h2

/-- Pure linear space and time bounds for Stage (e) (`lcRunHostSpace` and `lcRunHostCost`)
in terms of `lemma107Cost (lcRunHostCapC C_strip) idx`, given the Stage (a)–(c) heap footprints. -/
theorem lcRunHost_budget_of_bounds {C_strip : ℕ → ℕ}
    (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (hCropCard : lcCropTabsCard idx ≤ lcRunCropSpace idx.cylEnc.length idx.linkEnc.length)
    (hCropSpB : lcRunCropSpace idx.cylEnc.length idx.linkEnc.length ≤
      200 * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1))
    (hBCCard : lcRectTabsCard idx st + lcRefineTabsCard idx st ≤
      (670000 * C_strip idx.p + 4025000) * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1)) :
    lcRunHostSpace idx st ≤ lemma107Cost (lcRunHostCapC C_strip) idx ∧
    lcRunHostCost idx st ≤ lemma107Cost (lcRunHostCapC C_strip) idx := by
  wr_set inSz := idx.cylEnc.length + idx.linkEnc.length + idx.n + 1
  have hHostLeSph : lcRunHostSize idx st ≤ lcRunSphereSize idx st := by
    unfold lcRunHostSize lcRunSphereSize; dsimp only; wr_omega
  have hSzLe : lcRunSphereSize idx st ≤
      inSz + lcCropTabsCard idx + (lcRectTabsCard idx st + lcRefineTabsCard idx st) := by
    unfold lcRunSphereSize lcCropTabsCard lcRectTabsCard lcRefineTabsCard
    dsimp only [inSz]; wr_omega
  have hSzCap : lcRunHostSize idx st ≤ (700000 * C_strip idx.p + 4100000) * inSz := by
    have hlin : (700000 * C_strip idx.p + 4100000) * inSz =
        (670000 * C_strip idx.p + 4025000) * inSz +
        (30000 * C_strip idx.p + 75000) * inSz := by ring
    have h201 : 1 * inSz + 200 * inSz ≤ (30000 * C_strip idx.p + 75000) * inSz := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right inSz (by wr_omega)
    wr_omega
  have hCostLe : lcRunHostCost idx st ≤ lemma107Cost (lcRunHostCapC C_strip) idx := by
    unfold lcRunHostCost lemma107Cost lcRunHostCapC
    calc 1850000 * lcRunHostSize idx st
        ≤ 1850000 * ((700000 * C_strip idx.p + 4100000) * inSz) :=
          Nat.mul_le_mul_left _ hSzCap
      _ = 1850000 * (700000 * C_strip idx.p + 4100000) * inSz := by ring
  have hSpLeCost : lcRunHostSpace idx st ≤ lcRunHostCost idx st := by
    have hSpos : 1 ≤ lcRunHostSize idx st := by unfold lcRunHostSize; dsimp only; wr_omega
    unfold lcRunHostSpace lcRunHostCost; wr_omega
  exact ⟨hSpLeCost.trans hCostLe, hCostLe⟩

/-- Computability of `lcRunOutCapC C_sph C_host` from `Computable C_sph` and `Computable C_host`. -/
theorem lcRunOutCapC_computable {C_sph C_host : ℕ × ℕ → ℕ}
    (hCsph : Computable C_sph) (hChost : Computable C_host) :
    Computable (lcRunOutCapC C_sph C_host) := by
  unfold lcRunOutCapC
  have hnp1 : Computable fun pn : ℕ × ℕ => pn.2 + 1 :=
    Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 1)
  have h1 : Computable fun pn : ℕ × ℕ => 3060000 * (pn.2 + 1) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 3060000) hnp1
  have h2 : Computable fun pn : ℕ × ℕ => 3060000 * (pn.2 + 1) * C_sph pn :=
    Primrec.nat_mul.to_comp.comp h1 hCsph
  have h3 : Computable fun pn : ℕ × ℕ => 1000 * C_host pn :=
    Primrec.nat_mul.to_comp.comp (Computable.const 1000) hChost
  have h4 : Computable fun pn : ℕ × ℕ => 3065000 * (pn.2 + 1) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 3065000) hnp1
  exact Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp h2 h3) h4

/-- Pure linear space and time bounds for Stage (f) (`lcRunOutSpace` and `lcRunOutCost`) in terms
of `lemma107Cost (lcRunOutCapC C_sph C_host) idx`, given the Stage (d) and Stage (e) footprint
bounds extracted by `lcRunSphere_bound` and `lcRunHost_bound`. -/
theorem lcRunOut_budget_of_bounds {C_sph C_host : ℕ × ℕ → ℕ}
    (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (hℓ : idx.ℓ = .crosscap) (hpre : Lemma107Pre wallBandStepD idx)
    (hval : LcRunValidStrip idx st)
    (hSphFoot : lcRunSphCoreSize idx st ≤ lemma107Cost C_sph idx)
    (hHostFoot : (letterCrossHostDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st))
        (letterCrossSphereDet idx (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st)
          (letterCrossRefineDet (letterCrossCropDet idx)
            (letterCrossRectDet idx (letterCrossCropDet idx) st)))).H.encode.length ≤
      lemma107Cost C_host idx) :
    lcRunOutSpace idx st ≤ lemma107Cost (lcRunOutCapC C_sph C_host) idx ∧
    lcRunOutCost idx st ≤ lemma107Cost (lcRunOutCapC C_sph C_host) idx := by
  obtain ⟨hn, hs, hc_room, hK, cc, hValid⟩ := hval
  obtain ⟨d, hA, hWords, -⟩ := letterCrossDet_childParts idx hℓ hpre cc st hValid
  wr_set cr := letterCrossCropDet idx
  wr_set rc2 := letterCrossRectDet idx cr st
  wr_set rf := letterCrossRefineDet cr rc2
  wr_set sp := letterCrossSphereDet idx cr rc2 rf
  wr_set hsD := letterCrossHostDet cr rc2 rf sp
  wr_set out := letterCrossOutDet idx cr rc2 sp
  wr_set sphRec := lcSphRec idx.n sp out.opening
  obtain ⟨hPorts, _, hPartsLen, hOrd⟩ := bandSphere_words_parts_eq (d.sph ⟨0, Nat.one_pos⟩) sphRec hWords
  have hOpLe : out.opening.length ≤ idx.S.graph.n := by
    have h1 : sphRec.ports = out.opening := rfl
    rw [← h1, hPorts]
    exact bandSphere_ports_len_le (d.sph ⟨0, Nat.one_pos⟩)
  have hGnLe : idx.S.graph.n ≤ idx.cylEnc.length :=
    (lcRunMain_crop_bounds (fun _ => 0) idx hℓ hpre).2.1
  have hRefLe : ((List.range sphRec.cells.length).map (lpRefWords sphRec)).flatten.length ≤
      11 * sp.sphCells.length := by
    have h := list_flatten_map_range_le (n := sphRec.cells.length) (B := 11)
      (f := lpRefWords sphRec) (fun k hk => lpRefWords_len_le sphRec k (hOrd k hk))
    have hmul : sphRec.cells.length * 11 = 11 * sp.sphCells.length := by
      change sp.sphCells.length * 11 = 11 * sp.sphCells.length; ring
    wr_omega
  have hSphWLen : (lpSphereWords sphRec).length ≤
      17 * lcRunSphCoreSize idx st + idx.cylEnc.length + 9 * idx.n + 15 := by
    rw [lpSphereWords_length_decomp sphRec, hPartsLen, cell_encode_flatten_len]
    have hMenc : sphRec.M.encode.length = 4 * sp.A_sph.F + 1 := by
      change sp.A_sph.encode.length = 4 * sp.A_sph.F + 1
      unfold NodeMap.encode Map.encode
      simp; wr_omega
    have hcore : lcRunSphCoreSize idx st =
        sp.A_sph.F + sp.sphCells.length +
        (sp.sphCells.map Cell.ports).flatten.length +
        (sp.sphCells.map Cell.verts).flatten.length +
        (sp.sphCells.map Cell.edges).flatten.length +
        (sp.D.map Cycle.verts).flatten.length +
        (sp.D.map Cycle.edges).flatten.length +
        sp.Γ.flatten.length := rfl
    change 3 + 2 * sp.sphCells.length + 9 * idx.n + 6 + 2 + sphRec.M.encode.length + 3 +
      out.opening.length +
      (4 * sp.sphCells.length + (sp.sphCells.map Cell.ports).flatten.length +
        (sp.sphCells.map Cell.verts).flatten.length + (sp.sphCells.map Cell.edges).flatten.length) +
      ((List.range sphRec.cells.length).map (lpRefWords sphRec)).flatten.length +
      (sp.D.map Cycle.verts).flatten.length + (sp.D.map Cycle.edges).flatten.length +
      sp.Γ.flatten.length ≤ _
    wr_omega
  wr_set inSz := idx.cylEnc.length + idx.linkEnc.length + idx.n + 1
  have hSphLe : (lpSphereWords sphRec).length ≤ 17 * lemma107Cost C_sph idx + 15 * inSz := by
    dsimp only [inSz] at *; wr_omega
  have hSumLe : idx.cylEnc.length + (lpSphereWords sphRec).length + idx.n + 1 ≤
      17 * lemma107Cost C_sph idx + 17 * inSz := by
    dsimp only [inSz] at *; wr_omega
  have hCylCostLe : 3 * lcRunChildCylCost idx.n idx.cylEnc.length (lpSphereWords sphRec).length idx.n ≤
      3060000 * (idx.n + 1) * lemma107Cost C_sph idx + 3060000 * (idx.n + 1) * inSz := by
    unfold lcRunChildCylCost
    have hmul := Nat.mul_le_mul_left (180000 * (idx.n + 1)) hSumLe
    calc 3 * (60000 * (idx.n + 1) * (idx.cylEnc.length + (lpSphereWords sphRec).length + idx.n + 1))
        = 180000 * (idx.n + 1) * (idx.cylEnc.length + (lpSphereWords sphRec).length + idx.n + 1) := by ring
      _ ≤ 180000 * (idx.n + 1) * (17 * lemma107Cost C_sph idx + 17 * inSz) := hmul
      _ = 3060000 * (idx.n + 1) * lemma107Cost C_sph idx + 3060000 * (idx.n + 1) * inSz := by ring
  have hSpaceLeCost : lcRunOutSpace idx st ≤ lcRunOutCost idx st := by
    change 2 * lcRunChildCylSpace idx.n idx.cylEnc.length (lpSphereWords sphRec).length idx.n +
        2 * hsD.H.encode.length + 30 * idx.cylEnc.length + 10 * idx.n + 100 ≤
      3 * lcRunChildCylCost idx.n idx.cylEnc.length (lpSphereWords sphRec).length idx.n +
        1000 * hsD.H.encode.length + 3000 * idx.cylEnc.length + 1000 * idx.n + 5000
    have h1 : 2 * lcRunChildCylSpace idx.n idx.cylEnc.length (lpSphereWords sphRec).length idx.n ≤
        3 * lcRunChildCylCost idx.n idx.cylEnc.length (lpSphereWords sphRec).length idx.n := by
      unfold lcRunChildCylSpace lcRunChildCylCost
      have h : 800 ≤ 180000 := by decide
      calc 2 * (400 * (idx.n + 1) * (idx.cylEnc.length + (lpSphereWords sphRec).length + idx.n + 1))
          = 800 * ((idx.n + 1) * (idx.cylEnc.length + (lpSphereWords sphRec).length + idx.n + 1)) := by ring
        _ ≤ 180000 * ((idx.n + 1) * (idx.cylEnc.length + (lpSphereWords sphRec).length + idx.n + 1)) :=
            Nat.mul_le_mul_right _ h
        _ = 3 * (60000 * (idx.n + 1) * (idx.cylEnc.length + (lpSphereWords sphRec).length + idx.n + 1)) := by ring
    wr_omega
  have hCapEq : lemma107Cost (lcRunOutCapC C_sph C_host) idx =
      3060000 * (idx.n + 1) * lemma107Cost C_sph idx +
      1000 * lemma107Cost C_host idx +
      3065000 * (idx.n + 1) * inSz := by
    dsimp only [lemma107Cost, lcRunOutCapC, inSz]; ring
  have hTailLe : 3000 * idx.cylEnc.length + 1000 * idx.n + 5000 ≤ 5000 * (idx.n + 1) * inSz := by
    have h1 : 3000 * idx.cylEnc.length + 1000 * idx.n + 5000 ≤ 5000 * inSz := by
      dsimp only [inSz]; wr_omega
    have h2 : 1 ≤ idx.n + 1 := by wr_omega
    calc 3000 * idx.cylEnc.length + 1000 * idx.n + 5000
        ≤ 5000 * inSz := h1
      _ = 5000 * 1 * inSz := by ring
      _ ≤ 5000 * (idx.n + 1) * inSz := Nat.mul_le_mul_right inSz (Nat.mul_le_mul_left 5000 h2)
  have hCostLe : lcRunOutCost idx st ≤ lemma107Cost (lcRunOutCapC C_sph C_host) idx := by
    rw [hCapEq]
    change 3 * lcRunChildCylCost idx.n idx.cylEnc.length (lpSphereWords sphRec).length idx.n +
        1000 * hsD.H.encode.length + 3000 * idx.cylEnc.length + 1000 * idx.n + 5000 ≤ _
    have hH : 1000 * hsD.H.encode.length ≤ 1000 * lemma107Cost C_host idx :=
      Nat.mul_le_mul_left 1000 hHostFoot
    have h3065 : 3065000 * (idx.n + 1) * inSz =
        3060000 * (idx.n + 1) * inSz + 5000 * (idx.n + 1) * inSz := by ring
    rw [h3065]
    have hcomb := Nat.add_le_add (Nat.add_le_add hCylCostLe hH) hTailLe
    calc _ = (3 * lcRunChildCylCost idx.n idx.cylEnc.length (lpSphereWords sphRec).length idx.n +
              1000 * hsD.H.encode.length) +
             (3000 * idx.cylEnc.length + 1000 * idx.n + 5000) := by ring
      _ ≤ (3060000 * (idx.n + 1) * lemma107Cost C_sph idx + 3060000 * (idx.n + 1) * inSz +
           1000 * lemma107Cost C_host idx) +
          5000 * (idx.n + 1) * inSz := hcomb
      _ = _ := by ring
  exact ⟨hSpaceLeCost.trans hCostLe, hCostLe⟩

end

end BudgetProof

end MinorDecomp
