module

public import MinorDecomp.Dyn.WramStrengthenGeom1

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Geometry Prep Stage 2 & Driver for `dynStrengthen` (`WramStrengthenGeomP`, `[Dyn2023, §7.1]`)

Completes the pre-rebuild geometry update stage of `dynStrengthen` on top of
`WramStrengthenGeom1`:
* `dynStrengthenRelocP`: relocates incident `u`-edges from old `top[u]` via `stRelocateUEdges`.
* `dynStrengthenPlaceP`: places `{u, v}` via `tdPlaceEdgeH`.
* `dynStrengthenGeomP`: saves `tuId := top[u]` and composes `dynStrengthenBuildInsP`,
  `dynStrengthenRelocP`, and `dynStrengthenPlaceP` in `O((2 * heightL + 1) * (B² + 1))` time.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

section StrengthenGeomP

/-- Stage 2a of geometry prep: relocates incident `u`-edges from `tuId` via `stRelocateUEdges`. -/
wram_def dynStrengthenRelocP (relocP : ℕ) (b, u, tuId) {
  B := mem[b + 4]
  pBagLen := mem[b + 18]
  pBag := mem[b + 19]
  pEdges := mem[b + 20]
  pHeight := mem[b + 22]
  pTop := mem[b + 25]
  _r2 := relocP(pTop, pHeight, pBagLen, pBag, pEdges, B, tuId, u)
  return 0
}

/-- Stage 2b of geometry prep: places edge `{u, v}` via `tdPlaceEdgeH`. -/
wram_def dynStrengthenPlaceP (placeEdgeHP : ℕ) (b, u, v) {
  B := mem[b + 4]
  pBagLen := mem[b + 18]
  pBag := mem[b + 19]
  pEdges := mem[b + 20]
  pHeight := mem[b + 22]
  pTop := mem[b + 25]
  _r3 := placeEdgeHP(pTop, pHeight, pBagLen, pBag, pEdges, B, u, v)
  return 0
}

/-- Full geometry-update stage of `dynStrengthen`: saves `tuId := top[u]`, runs
`dynStrengthenBuildP`, `dynStrengthenInsP`, `dynStrengthenRelocP`, and `dynStrengthenPlaceP`,
returning `kW = |W|`. -/
wram_def dynStrengthenGeomP (buildWrapP insWrapP relocWrapP placeWrapP : ℕ)
    (b, u, v, pMark, pW, pTmp, pTmpBag, pTmpMat) {
  pTop := mem[b + 25]
  tuId := mem[pTop + u]
  kW := buildWrapP(b, u, v, pMark, pW, pTmp)
  _r0 := insWrapP(b, u, pW, kW, pTmpBag, pTmpMat)
  _r1 := relocWrapP(b, u, tuId)
  _r2 := placeWrapP(b, u, v)
  return kW
}

/-- Intermediate postcondition after `dynStrengthenRelocP`. -/
def DynStrengthenRelocPost (d : DynStrengthenGeomIn) (kW : ℕ)
    (bl1 bag1 edg2 top1 : List ℕ) : Prop :=
  ∃ hv : DynTDCoreValid d.M d.k d.φ d.hdr d.a d.s d.D d.nid,
    let tu := d.D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr d.hu)
    let tv := d.D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr d.hv)
    let W_fin := treePathPrefixBU d.D.tree tu tv
    let resIns := insertVertOnPrefixModel (dynBagCap d.k) d.u
      (annSlotFinGraph d.D d.nid) (W_fin.map d.nid) d.a.bagLen d.a.bag d.a.edges
    let H1 := stInsSlotFinGraph d.D hv.isAnn d.hu d.hv d.nid
    let vs := (H1 (d.nid tu)).verts.sort (· ≤ ·)
    let top1' := d.a.top.set d.u d.hdr.root
    kW = W_fin.length ∧ W_fin.length ≤ d.hdr.cap ∧
    bl1 = resIns.1 ∧ bag1 = resIns.2.1 ∧ top1 = top1' ∧
    edg2 = (relocModel (dynBagCap d.k) (d.nid tu) d.u top1' vs H1 resIns.2.2 vs.length).2

/-- Input bundle for `dynStrengthenRelocSpec`. -/
structure DynStrengthenRelocIn where
  g : DynStrengthenGeomIn
  kW : ℕ
  bl1 : List ℕ
  bag1 : List ℕ
  edg1 : List ℕ
  top1 : List ℕ
  W_ids : List ℕ
  tuId : ℕ

/-- Specification of `dynStrengthenRelocP`. -/
noncomputable def dynStrengthenRelocSpec (ws : ℕ) : Spec DynStrengthenRelocIn where
  pre := fun r args =>
    ⨆ (b : ℕ),
      ⌜args = [b, r.g.u, r.tuId] ∧
        DynStrengthenBuildInsPost r.g r.kW r.bl1 r.bag1 r.edg1 r.top1 r.W_ids ∧
        (∀ hv : DynTDCoreValid r.g.M r.g.k r.g.φ r.g.hdr r.g.a r.g.s r.g.D r.g.nid,
          r.tuId = r.g.nid (r.g.D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr r.g.hu))) ∧
        r.g.hdr.cap * (dynBagCap r.g.k * dynBagCap r.g.k) + dynBagCap r.g.k * dynBagCap r.g.k +
          4 * r.g.hdr.cap + r.g.s.n + 64 < 2 ^ ws⌝ *
      Assn.list b r.g.hdr.toList *
      Assn.list r.g.hdr.pBagLen r.bl1 *
      Assn.list r.g.hdr.pBag r.bag1 *
      Assn.list r.g.hdr.pEdges r.edg1 *
      Assn.list r.g.hdr.pHeight r.g.a.height *
      Assn.list r.g.hdr.pTop r.top1
  post := fun r args ret =>
    ⨆ (b : ℕ) (edg2 : List ℕ),
      ⌜args = [b, r.g.u, r.tuId] ∧ ret = 0 ∧
        DynStrengthenRelocPost r.g r.kW r.bl1 r.bag1 edg2 r.top1⌝ *
      Assn.list b r.g.hdr.toList *
      Assn.list r.g.hdr.pBagLen r.bl1 *
      Assn.list r.g.hdr.pBag r.bag1 *
      Assn.list r.g.hdr.pEdges edg2 *
      Assn.list r.g.hdr.pHeight r.g.a.height *
      Assn.list r.g.hdr.pTop r.top1

/-- Input bundle for `dynStrengthenPlaceSpec`. -/
structure DynStrengthenPlaceIn where
  g : DynStrengthenGeomIn
  kW : ℕ
  bl1 : List ℕ
  bag1 : List ℕ
  edg2 : List ℕ
  top1 : List ℕ

/-- Specification of `dynStrengthenPlaceP`. -/
noncomputable def dynStrengthenPlaceSpec (ws : ℕ) : Spec DynStrengthenPlaceIn where
  pre := fun p args =>
    ⨆ (b : ℕ),
      ⌜args = [b, p.g.u, p.g.v] ∧
        DynStrengthenRelocPost p.g p.kW p.bl1 p.bag1 p.edg2 p.top1 ∧
        p.g.hdr.cap * (dynBagCap p.g.k * dynBagCap p.g.k) + dynBagCap p.g.k * dynBagCap p.g.k +
          4 * p.g.hdr.cap + p.g.s.n + 64 < 2 ^ ws⌝ *
      Assn.list b p.g.hdr.toList *
      Assn.list p.g.hdr.pBagLen p.bl1 *
      Assn.list p.g.hdr.pBag p.bag1 *
      Assn.list p.g.hdr.pEdges p.edg2 *
      Assn.list p.g.hdr.pHeight p.g.a.height *
      Assn.list p.g.hdr.pTop p.top1
  post := fun p args ret =>
    ⨆ (b : ℕ) (edgesFlat : List ℕ),
      ⌜args = [b, p.g.u, p.g.v] ∧ ret = 0 ∧
        DynStrengthenGeomPost p.g p.kW p.bl1 p.bag1 edgesFlat p.top1⌝ *
      Assn.list b p.g.hdr.toList *
      Assn.list p.g.hdr.pBagLen p.bl1 *
      Assn.list p.g.hdr.pBag p.bag1 *
      Assn.list p.g.hdr.pEdges edgesFlat *
      Assn.list p.g.hdr.pHeight p.g.a.height *
      Assn.list p.g.hdr.pTop p.top1

/-- Specification of `dynStrengthenGeomP`. -/
noncomputable def dynStrengthenGeomSpec (ws : ℕ) : Spec DynStrengthenGeomIn where
  pre := fun d args =>
    ⨆ (b : ℕ) (pMark : ℕ) (pW : ℕ) (pTmp : ℕ) (pTmpBag : ℕ) (pTmpMat : ℕ),
      ⌜args = [b, d.u, d.v, pMark, pW, pTmp, pTmpBag, pTmpMat] ∧
        DynTDCoreValid d.M d.k d.φ d.hdr d.a d.s d.D d.nid ∧
        d.m < leanShrinkThreshLin d.M d.k d.s.n ∧
        d.D.tree.height d.D.tree.root < leanHeightLimitLin d.M d.k d.s.n ∧
        d.hdr.cap * (dynBagCap d.k * dynBagCap d.k) + dynBagCap d.k * dynBagCap d.k +
          4 * d.hdr.cap + d.s.n + 64 < 2 ^ ws⌝ *
      Assn.list b d.hdr.toList *
      Assn.list d.hdr.pPar d.a.par *
      Assn.list d.hdr.pBagLen d.a.bagLen *
      Assn.list d.hdr.pBag d.a.bag *
      Assn.list d.hdr.pEdges d.a.edges *
      Assn.list d.hdr.pHeight d.a.height *
      Assn.list d.hdr.pTop d.a.top *
      Assn.list pMark (List.replicate d.hdr.cap 0) *
      Assn.block pW d.hdr.cap *
      Assn.block pTmp d.hdr.cap *
      Assn.block pTmpBag (dynBagCap d.k) *
      Assn.block pTmpMat (dynBagCap d.k * dynBagCap d.k)
  post := fun d args kW =>
    ⨆ (b : ℕ) (pMark : ℕ) (pW : ℕ) (pTmp : ℕ) (pTmpBag : ℕ) (pTmpMat : ℕ)
      (blList : List ℕ) (bagFlat : List ℕ) (edgesFlat : List ℕ) (top1 : List ℕ) (W_ids : List ℕ),
      ⌜args = [b, d.u, d.v, pMark, pW, pTmp, pTmpBag, pTmpMat] ∧
        DynStrengthenGeomPost d kW blList bagFlat edgesFlat top1 ∧
        DynStrengthenGeomWOk d kW W_ids⌝ *
      Assn.list b d.hdr.toList *
      Assn.list d.hdr.pPar d.a.par *
      Assn.list d.hdr.pBagLen blList *
      Assn.list d.hdr.pBag bagFlat *
      Assn.list d.hdr.pEdges edgesFlat *
      Assn.list d.hdr.pHeight d.a.height *
      Assn.list d.hdr.pTop top1 *
      Assn.list pMark (List.replicate d.hdr.cap 0) *
      Assn.list pW W_ids *
      Assn.block (pW + kW) (d.hdr.cap - kW) *
      Assn.block pTmp d.hdr.cap *
      Assn.block pTmpBag (dynBagCap d.k) *
      Assn.block pTmpMat (dynBagCap d.k * dynBagCap d.k)

private lemma cost_add_60 (K x : ℕ) : K * (x + 1) + 60 ≤ (K + 60) * (x + 1) := by wr_nlinarith

private lemma geomP_total_cost_le {Kins Krel Kpl B H : ℕ} (hB1 : 1 ≤ B) :
    (170 * (2 * H) + 260) + (Kins + 100) * ((2 * H + 1) * (B * B + 1)) +
      (Krel + 60) * (B * B + 1) + (Kpl + 60) * (B + 1) + 60 ≤
      (Kins + Krel + Kpl + 560) * ((2 * H + 1) * (B * B + 1)) := by
  have h2 : B + 1 ≤ B * B + 1 := by wr_nlinarith
  have h3 : 1 ≤ B * B + 1 := by wr_omega
  have h4 : 1 ≤ 2 * H + 1 := by wr_omega
  have h5 : B * B + 1 ≤ (2 * H + 1) * (B * B + 1) := Nat.le_mul_of_pos_left _ h4
  have h6 : 1 ≤ (2 * H + 1) * (B * B + 1) := le_trans h3 h5
  have h7 : 2 * H + 1 ≤ (2 * H + 1) * (B * B + 1) := Nat.le_mul_of_pos_right _ h3
  wr_nlinarith

/-- Verification of `dynStrengthenRelocP`. -/
theorem dynStrengthenRelocP_meets {ws : ℕ} {prog : Program}
    {f relocP : ℕ} {Krel : ℕ}
    (hf : prog.procs[f]? = some (dynStrengthenRelocP relocP))
    (hrel : Meets ws prog relocP ((stRelocateUEdgesSpec ws).withCost fun d _ =>
      Krel * (d.B * d.B + 1))) :
    Meets ws prog f ((dynStrengthenRelocSpec ws).withCost fun r _ =>
      let B := dynBagCap r.g.k
      (Krel + 60) * (B * B + 1)) := by
  sep_enter r with hbi htuId_eq hws
  sep_words
  rcases hbi with ⟨hv, hkW_eq, hW_le_cap, hW_ids_eq, hbl1_eq, hbag1_eq, hedg1_eq, htop1_eq⟩
  have hcl := hv.clRep
  have hB_eq : r.g.hdr.B = dynBagCap r.g.k := hv.params.2.2.2.2.1
  have hhdr_len : r.g.hdr.toList.length = 36 := r.g.hdr.toList_length
  have hpHdr_end : b + 36 ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_step; change B = r.g.hdr.B at hB; rw [hB_eq] at hB; subst B
  sep_step; change pBagLen = r.g.hdr.pBagLen at hpBagLen; subst pBagLen
  sep_step; change pBag = r.g.hdr.pBag at hpBag; subst pBag
  sep_step; change pEdges = r.g.hdr.pEdges at hpEdges; subst pEdges
  sep_step; change pHeight = r.g.hdr.pHeight at hpHeight; subst pHeight
  sep_step; change pTop = r.g.hdr.pTop at hpTop; subst pTop
  wr_set d := r.g
  wr_set tu := d.D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr d.hu)
  wr_set B := dynBagCap d.k
  have hB1 : 1 ≤ B := by have := dynBagCap_ge_19 d.k; wr_omega
  have hu := d.hu
  have htu_id : r.tuId = d.nid tu := htuId_eq hv
  have htu_lt : d.nid tu < d.hdr.cap := hcl.nid_lt tu
  have hht_l : d.a.height.length = d.hdr.cap := hcl.wellSized.2.2.2.2.2.2.2.1
  have hgeom := strengthen_geom_agree hv d.hu d.hv d.huv
  dsimp only at hgeom
  rw [← hbl1_eq, ← hbag1_eq, ← hedg1_eq, ← htop1_eq] at hgeom
  wr_set H1 := stInsSlotFinGraph d.D hv.isAnn d.hu d.hv d.nid
  have hH1_can : ∀ x : ℕ, (H1 x).IsCanonical := fun x =>
    stInsSlotFinGraph_isCanonical hv.isAnn d.hu d.hv d.nid x
  obtain ⟨hins_bl_l, hins_bag_l, _, _, htop1_l, hnbr_rel, _⟩ := hgeom
  have htu_ok := geomP_ins_tu_ok hv d.hu d.hv
  dsimp only at htu_ok
  rw [← hbl1_eq, ← hbag1_eq, ← hedg1_eq] at htu_ok
  obtain ⟨_, hH1_tu_card, hH1_tu_u, hins_tu_bl, hins_tu_bag, hins_tu_edg⟩ := htu_ok
  have hins_tu_bl' : r.bl1.getD r.tuId 0 = (H1 r.tuId).verts.card := by rw [htu_id]; exact hins_tu_bl
  have hins_tu_bag' : flatRow r.bag1 B r.tuId = encodeBagRow B (H1 r.tuId).verts := by rw [htu_id]; exact hins_tu_bag
  have hins_tu_edg' : flatRow r.edg1 (B * B) r.tuId = encodeClAdj B (H1 r.tuId) := by rw [htu_id]; exact hins_tu_edg
  have hins_edg1_l : r.edg1.length = d.hdr.cap * (B * B) := by
    rw [hedg1_eq]
    exact (insertVertOnPrefixModel_lengths B d.u (annSlotFinGraph d.D d.nid)
      ((treePathPrefixBU d.D.tree tu (d.D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr d.hv))).map d.nid)
      d.a.bagLen d.a.bag d.a.edges d.hdr.cap
      hcl.wellSized.2.2.2.2.1 hcl.wellSized.2.2.2.2.2.1 hcl.wellSized.2.2.2.2.2.2.1
      (fun x hx => by rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; exact hcl.nid_lt y)
      (fun idx hidx => by
        rcases List.mem_map.mp hidx with ⟨y, _, rfl⟩
        rw [annSlotFinGraph_nid hcl.nid_inj y]
        change (d.D.bag y).card + 1 ≤ B; have := hv.width_le y; unfold B dynBagCap dynEllAut; wr_omega)).2.2
  wr_set dRel : StRelocIn := ⟨d.hdr.cap, d.s.n, B, r.tuId, d.u, r.top1, d.a.height, r.bl1, r.bag1, r.edg1, H1⟩
  have htu_lt' : r.tuId < d.hdr.cap := htu_id ▸ htu_lt
  have hH1_tu_card' : (H1 r.tuId).verts.card ≤ B := htu_id ▸ hH1_tu_card
  have hH1_tu_u' : d.u ∈ (H1 r.tuId).verts := htu_id ▸ hH1_tu_u
  have hnbr_rel' : ∀ w ∈ (H1 r.tuId).verts, (H1 r.tuId).toSimpleGraph.Adj d.u w →
      w < d.s.n ∧ r.top1.getD w 0 < d.hdr.cap ∧
      (r.top1.getD w 0 ≠ r.tuId →
        (H1 (r.top1.getD w 0)).verts.card ≤ B ∧
        d.u ∈ (H1 (r.top1.getD w 0)).verts ∧
        w ∈ (H1 (r.top1.getD w 0)).verts ∧
        (r.top1.getD w 0 = r.top1.getD d.u 0 ∨
          d.a.height.getD (r.top1.getD w 0) 0 < d.a.height.getD (r.top1.getD d.u 0) 0) ∧
        r.bl1.getD (r.top1.getD w 0) 0 = (H1 (r.top1.getD w 0)).verts.card ∧
        flatRow r.bag1 B (r.top1.getD w 0) = encodeBagRow B (H1 (r.top1.getD w 0)).verts ∧
        flatRow r.edg1 (B * B) (r.top1.getD w 0) = encodeClAdj B (H1 (r.top1.getD w 0))) := by
    rw [htu_id]; exact hnbr_rel
  have hdRel_topu_lt : dRel.topList.getD dRel.u 0 < dRel.cap := by
    change r.top1.getD d.u 0 < d.hdr.cap
    have htop_l : d.a.top.length = d.s.n := hcl.wellSized.2.2.2.2.2.2.2.2.2.2.1
    rw [htop1_eq, List.getD_eq_getElem _ _ (by simp [htop_l, d.hu])]; simp; exact hcl.wellSized.1
  have hdRel_ws : dRel.cap * (dRel.B * dRel.B) + dRel.n + 64 < 2 ^ ws := by
    change d.hdr.cap * (B * B) + d.s.n + 64 < 2 ^ ws
    have hws' : d.hdr.cap * (B * B) + B * B + 4 * d.hdr.cap + d.s.n + 64 < 2 ^ ws := hws
    wr_omega
  sep_step from dRel
  obtain ⟨edg2, hedg2_eq⟩ : ∃ e2, (relocModel B r.tuId d.u r.top1
      ((H1 r.tuId).verts.sort (· ≤ ·)) H1 r.edg1 ((H1 r.tuId).verts.sort (· ≤ ·)).length).2 = e2 :=
    ⟨_, rfl⟩
  sep_apply (show Assn.list d.hdr.pEdges (relocModel B r.tuId d.u r.top1
        ((H1 r.tuId).verts.sort (· ≤ ·)) H1 r.edg1 ((H1 r.tuId).verts.sort (· ≤ ·)).length).2 =
      Assn.list r.g.hdr.pEdges edg2 from congrArg (Assn.list d.hdr.pEdges) hedg2_eq)
  have hcost : Krel * (dRel.B * dRel.B + 1) + 60 ≤ (Krel + 60) * (B * B + 1) := cost_add_60 Krel (B * B)
  have hpost : DynStrengthenRelocPost r.g r.kW r.bl1 r.bag1 edg2 r.top1 := by
    refine ⟨hv, hkW_eq, hW_le_cap, hbl1_eq, hbag1_eq, htop1_eq, ?_⟩
    rw [← hedg2_eq, htu_id, htop1_eq, hedg1_eq]
  sep_step -- return 0

/-- Verification of `dynStrengthenPlaceP`. -/
theorem dynStrengthenPlaceP_meets {ws : ℕ} {prog : Program}
    {f placeEdgeHP : ℕ} {Kpl : ℕ}
    (hf : prog.procs[f]? = some (dynStrengthenPlaceP placeEdgeHP))
    (hpl : Meets ws prog placeEdgeHP ((tdPlaceEdgeHSpec ws).withCost fun d _ =>
      Kpl * (d.B + 1))) :
    Meets ws prog f ((dynStrengthenPlaceSpec ws).withCost fun p _ =>
      let B := dynBagCap p.g.k
      (Kpl + 60) * (B + 1)) := by
  sep_enter p with hrelP hws
  sep_words
  rcases hrelP with ⟨hv, hkW_eq, hW_le_cap, hbl1_eq, hbag1_eq, htop1_eq, hedg2_eq⟩
  have hcl := hv.clRep
  have hB_eq : p.g.hdr.B = dynBagCap p.g.k := hv.params.2.2.2.2.1
  have hhdr_len : p.g.hdr.toList.length = 36 := p.g.hdr.toList_length
  have hpHdr_end : b + 36 ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_step; change B = p.g.hdr.B at hB; rw [hB_eq] at hB; subst B
  sep_step; change pBagLen = p.g.hdr.pBagLen at hpBagLen; subst pBagLen
  sep_step; change pBag = p.g.hdr.pBag at hpBag; subst pBag
  sep_step; change pEdges = p.g.hdr.pEdges at hpEdges; subst pEdges
  sep_step; change pHeight = p.g.hdr.pHeight at hpHeight; subst pHeight
  sep_step; change pTop = p.g.hdr.pTop at hpTop; subst pTop
  wr_set d := p.g
  wr_set tu := d.D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr d.hu)
  wr_set tv := d.D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr d.hv)
  wr_set B := dynBagCap d.k
  have hB1 : 1 ≤ B := by have := dynBagCap_ge_19 d.k; wr_omega
  have hu := d.hu
  have hv_lt := d.hv
  have huv := d.huv
  have hroot_eq : d.hdr.root = d.nid d.D.tree.root := hcl.root_eq
  have hroot_lt : d.hdr.root < d.hdr.cap := hcl.wellSized.1
  have htv_lt : d.nid tv < d.hdr.cap := hcl.nid_lt tv
  have hht_l : d.a.height.length = d.hdr.cap := hcl.wellSized.2.2.2.2.2.2.2.1
  have htop_l : d.a.top.length = d.s.n := hcl.wellSized.2.2.2.2.2.2.2.2.2.2.1
  have htop_v : d.a.top.getD d.v 0 = d.nid tv := by
    have h1 := hcl.top_eq d.v d.hv
    change d.a.top.getD d.v d.hdr.cap = d.nid tv at h1
    rw [List.getD_eq_getElem _ _ (by wr_omega)] at h1 ⊢; exact h1
  have hgeom := strengthen_geom_agree hv d.hu d.hv d.huv
  dsimp only at hgeom
  wr_set resIns := insertVertOnPrefixModel B d.u (annSlotFinGraph d.D d.nid)
    ((treePathPrefixBU d.D.tree tu tv).map d.nid) d.a.bagLen d.a.bag d.a.edges
  wr_set H1 := stInsSlotFinGraph d.D hv.isAnn d.hu d.hv d.nid
  wr_set vs := (H1 (d.nid tu)).verts.sort (· ≤ ·)
  obtain ⟨H2, edg2', hrel_eq⟩ : ∃ H2 edg2', relocModel B (d.nid tu) d.u (d.a.top.set d.u d.hdr.root)
      vs H1 resIns.2.2 vs.length = (H2, edg2') := ⟨_, _, rfl⟩
  have hedg2'_eq : edg2' = p.edg2 := by rw [hedg2_eq]; exact (congrArg Prod.snd hrel_eq).symm
  rw [hrel_eq] at hgeom
  dsimp only at hgeom
  rw [hedg2'_eq, ← hbl1_eq, ← hbag1_eq, ← htop1_eq] at hgeom
  obtain ⟨hins_bl_l, hins_bag_l, hrel_edg_l, hedgF_l, htop1_l, _, hgeom_all,
    hrel_can_tv, hrel_verts_tv, hu_tv, hv_tv, htop1_D₁, hret_zero⟩ := hgeom
  have htop1_u : p.top1.getD d.u 0 = d.hdr.root := by
    rw [htop1_eq, List.getD_eq_getElem _ _ (by simp [htop_l, d.hu])]; simp
  have htop1_v : p.top1.getD d.v 0 = d.nid tv := by
    rw [htop1_eq, List.getD_eq_getElem _ _ (by simp [htop_l, d.hv]), List.getElem_set_ne d.huv (by simp [htop_l, d.hv])]
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact htop_v
  wr_set dPl : TdPlaceEdgeHIn :=
    ⟨d.hdr.cap, d.s.n, B, d.u, d.v, p.top1, d.a.height, p.bl1, p.bag1, p.edg2, H2 (d.nid tv)⟩
  have hdPl_node : tdPlaceEdgeHNode dPl = d.nid tv := by
    unfold tdPlaceEdgeHNode; dsimp only [dPl]
    rw [htop1_u, htop1_v, hroot_eq]
    by_cases hrt : tv = d.D.tree.root
    · rw [hrt]; simp
    · have hht_tv : d.a.height.getD (d.nid tv) 0 = d.D.tree.height tv := hcl.height_eq tv
      have hht_rt : d.a.height.getD (d.nid d.D.tree.root) 0 = d.D.tree.height d.D.tree.root :=
        hcl.height_eq d.D.tree.root
      rw [hht_tv, hht_rt]
      exact ite_eq_left (height_lt_of_proper_ancestor (d.D.tree.root_ancestor tv) (Ne.symm hrt))
  have hdPl_card : (H2 (d.nid tv)).verts.card ≤ B := by
    change (H2 (d.nid tv)).verts = (strengthenAnnTD d.D hv.isAnn d.hu d.hv).bag tv at hrel_verts_tv
    rw [hrel_verts_tv]
    have h1 := hv.width_le tv
    dsimp only [strengthenAnnTD, addVertexOnPrefix]
    split_ifs
    · have := Finset.card_insert_le d.u (d.D.bag tv); unfold B dynBagCap dynEllAut; wr_omega
    · unfold B dynBagCap dynEllAut; wr_omega
  have hdPl_bl : dPl.blList.getD (tdPlaceEdgeHNode dPl) 0 = dPl.H.verts.card := by
    rw [hdPl_node]; dsimp only [dPl]; rw [hrel_verts_tv]; exact (hgeom_all tv).1
  have hdPl_bag : flatRow dPl.bagFlat dPl.B (tdPlaceEdgeHNode dPl) = encodeBagRow dPl.B dPl.H.verts := by
    rw [hdPl_node]; dsimp only [dPl]; rw [hrel_verts_tv]; exact (hgeom_all tv).2.1
  have hdPl_edg : flatRow dPl.edgesFlat (dPl.B * dPl.B) (tdPlaceEdgeHNode dPl) = encodeClAdj dPl.B dPl.H := by
    rw [hdPl_node]; exact (hgeom_all tv).2.2.1
  have hdPl_topu_lt : dPl.topList.getD dPl.u 0 < dPl.cap := by
    change p.top1.getD d.u 0 < d.hdr.cap; rw [htop1_u]; exact hroot_lt
  have hdPl_topv_lt : dPl.topList.getD dPl.v 0 < dPl.cap := by
    change p.top1.getD d.v 0 < d.hdr.cap; rw [htop1_v]; exact htv_lt
  have hdPl_u : dPl.u ∈ dPl.H.verts := by change d.u ∈ (H2 (d.nid tv)).verts; rw [hrel_verts_tv]; exact hu_tv
  have hdPl_v : dPl.v ∈ dPl.H.verts := by change d.v ∈ (H2 (d.nid tv)).verts; rw [hrel_verts_tv]; exact hv_tv
  have hdPl_ws : dPl.cap * (dPl.B * dPl.B) + dPl.n + 32 < 2 ^ ws := by
    change d.hdr.cap * (B * B) + d.s.n + 32 < 2 ^ ws
    have hws' : d.hdr.cap * (B * B) + B * B + 4 * d.hdr.cap + d.s.n + 64 < 2 ^ ws := hws
    wr_omega
  sep_step from dPl
  obtain ⟨edg3, hedg3_eq⟩ : ∃ e3, flatSetRow p.edg2 (B * B) (tdPlaceEdgeHNode dPl)
      (encodeClAdj B ⟨dPl.H.verts, insert s(dPl.u, dPl.v) dPl.H.edges⟩) = e3 := ⟨_, rfl⟩
  sep_apply (show Assn.list d.hdr.pEdges (flatSetRow p.edg2 (B * B) (tdPlaceEdgeHNode dPl)
        (encodeClAdj B ⟨dPl.H.verts, insert s(dPl.u, dPl.v) dPl.H.edges⟩)) =
      Assn.list p.g.hdr.pEdges edg3 from by rw [hedg3_eq])
  have hcost : Kpl * (dPl.B + 1) + 60 ≤ (Kpl + 60) * (B + 1) := cost_add_60 Kpl B
  have hpost : DynStrengthenGeomPost p.g p.kW p.bl1 p.bag1 edg3 p.top1 := by
    rw [← hedg3_eq]
    refine ⟨hv, hkW_eq, hW_le_cap, hins_bl_l, hins_bag_l, ?_, htop1_l, ?_, htop1_D₁, hret_zero⟩
    · rw [hdPl_node]; exact hedgF_l
    · intro x; rw [hdPl_node]; exact ⟨(hgeom_all x).1, (hgeom_all x).2.1, (hgeom_all x).2.2.2⟩
  sep_step -- return 0

/-- Verification of `dynStrengthenGeomP` in `O((2 * heightL + 1) * (B² + 1))` time. -/
theorem dynStrengthenGeomP_meets {ws : ℕ} {prog : Program}
    {f buildWrapP insWrapP relocWrapP placeWrapP : ℕ} {Kins Krel Kpl : ℕ}
    (hf : prog.procs[f]? = some (dynStrengthenGeomP buildWrapP insWrapP relocWrapP placeWrapP))
    (hbw : Meets ws prog buildWrapP ((dynStrengthenBuildSpec ws).withCost fun d _ =>
      let H := leanHeightLimitLin d.M d.k d.s.n
      170 * (2 * H) + 260))
    (hiw : Meets ws prog insWrapP ((dynStrengthenInsSpec ws).withCost fun r _ =>
      let H := leanHeightLimitLin r.g.M r.g.k r.g.s.n
      let B := dynBagCap r.g.k
      (Kins + 100) * ((2 * H + 1) * (B * B + 1))))
    (hrel : Meets ws prog relocWrapP ((dynStrengthenRelocSpec ws).withCost fun r _ =>
      let B := dynBagCap r.g.k
      (Krel + 60) * (B * B + 1)))
    (hpl : Meets ws prog placeWrapP ((dynStrengthenPlaceSpec ws).withCost fun p _ =>
      let B := dynBagCap p.g.k
      (Kpl + 60) * (B + 1))) :
    Meets ws prog f ((dynStrengthenGeomSpec ws).withCost fun d _ =>
      let H := leanHeightLimitLin d.M d.k d.s.n
      let B := dynBagCap d.k
      (Kins + Krel + Kpl + 560) * ((2 * H + 1) * (B * B + 1))) := by
  sep_enter d with hv hm hh hws
  sep_words
  have hcl := hv.clRep
  have hu := d.hu
  have htop_l : d.a.top.length = d.s.n := hcl.wellSized.2.2.2.2.2.2.2.2.2.2.1
  have hhdr_len : d.hdr.toList.length = 36 := d.hdr.toList_length
  have hpHdr_end : b + 36 ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpTop_end : d.hdr.pTop + d.s.n ≤ 2 ^ ws := by
    have := hwords_7 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_step; change pTop = d.hdr.pTop at hpTop; subst pTop
  sep_step -- tuId := mem[pTop + u]
  have htuId_eq : ∀ hv' : DynTDCoreValid d.M d.k d.φ d.hdr d.a d.s d.D d.nid,
      tuId = d.nid (d.D.toRootedTD.topNode hv'.isAnn.1 (Finset.mem_range.mpr d.hu)) := fun hv' => by
    rw [htuId]
    have h1 := hv'.clRep.top_eq d.u d.hu
    change d.a.top.getD d.u d.hdr.cap = _ at h1
    rw [List.getD_eq_getElem _ _ (by wr_omega)] at h1; exact h1
  sep_step from d
  have hWok : DynStrengthenGeomWOk d kW W_ids := by
    rcases h with ⟨hv', hkW, _, _, hW_ids⟩
    exact ⟨by simp [hW_ids, hkW], fun _ => hW_ids⟩
  sep_step from (⟨d, kW, W_ids⟩ : DynStrengthenInsIn)
  sep_step from (⟨d, kW, bl1, bag1, edg1, top1, W_ids, tuId⟩ : DynStrengthenRelocIn)
  sep_step from (⟨d, kW, bl1, bag1, edg2, top1⟩ : DynStrengthenPlaceIn)
  have hB1 : 1 ≤ dynBagCap d.k := by have := dynBagCap_ge_19 d.k; wr_omega
  have hcost := geomP_total_cost_le (Kins := Kins) (Krel := Krel) (Kpl := Kpl)
    (H := leanHeightLimitLin d.M d.k d.s.n) hB1
  sep_step -- return kW

end StrengthenGeomP

end MinorDecomp.Dyn
