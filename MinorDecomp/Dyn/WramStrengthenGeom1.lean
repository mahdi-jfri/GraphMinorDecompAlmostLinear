module

public import MinorDecomp.Dyn.WramStrengthenBridge

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Geometry Prep Stage 1 for `dynStrengthen` (`WramStrengthenGeom1`, `[Dyn2023, §7.1]`)

Implements and verifies the first two sub-procedures of the pre-rebuild geometry update for
`dynStrengthen`:
* `dynStrengthenBuildP`: reads header fields from `b` and builds the bottom-up path prefix
  `W = (pv.takeWhile (· ∉ pu)) ++ pu` into `pW` via `stBuildPathPrefixBU` (leaving `pMark`
  all-zero), returning `kW = |W|`.
* `dynStrengthenInsP`: inserts `u` along `W` and updates `top[u] := root` via
  `stInsertVertOnPrefix`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

section StrengthenGeom1

/-- Stage 1a: reads `cap, pPar, pTop` and builds bottom-up path prefix `W` into `pW`,
restoring `pMark[0..cap)` to zero and returning `kW = |W|`. -/
wram_def dynStrengthenBuildP (buildP : ℕ) (b, u, v, pMark, pW, pTmp) {
  cap := mem[b + 6]
  pPar := mem[b + 15]
  pTop := mem[b + 25]
  kW := buildP(pPar, pTop, cap, u, v, pW, pTmp, pMark)
  return kW
}

/-- Stage 1b: reads `B, root, pBagLen, pBag, pEdges, pTop` and inserts `u` along `W`,
updating `top[u] := root`. -/
wram_def dynStrengthenInsP (insPrefP : ℕ) (b, u, pW, kW, pTmpBag, pTmpMat) {
  B := mem[b + 4]
  root := mem[b + 8]
  pBagLen := mem[b + 18]
  pBag := mem[b + 19]
  pEdges := mem[b + 20]
  pTop := mem[b + 25]
  _r1 := insPrefP(pBagLen, pBag, pEdges, pTop, B, root, u, pW, kW, pTmpBag, pTmpMat)
  return 0
}

/-- Input bundle for `dynStrengthenGeomSpec` and its stage wrappers. -/
structure DynStrengthenGeomIn where
  numColors : ℕ
  φ : MSO2Formula numColors
  s : ColoredGraph numColors
  M : ℕ
  k : ℕ
  m : ℕ
  D : AnnotatedTD (Fin m)
  hdr : DynHdr
  a : DynTDArrays
  nid : Fin m → ℕ
  u : ℕ
  v : ℕ
  hu : u < s.n
  hv : v < s.n
  huv : u ≠ v

/-- Pure postcondition predicate for `dynStrengthenGeomP`. -/
def DynStrengthenGeomPost (d : DynStrengthenGeomIn) (kW : ℕ)
    (blList bagFlat edgesFlat top1 : List ℕ) : Prop :=
  ∃ hv : DynTDCoreValid d.M d.k d.φ d.hdr d.a d.s d.D d.nid,
    let tu := d.D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr d.hu)
    let tv := d.D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr d.hv)
    let W_fin := treePathPrefixBU d.D.tree tu tv
    let D₁ := strengthenAnnTD d.D hv.isAnn d.hu d.hv
    let hD₁ := strengthenAnnTD_isAnnotatedTD d.D hv.isAnn d.hu d.hv d.huv
    kW = W_fin.length ∧ W_fin.length ≤ d.hdr.cap ∧
    blList.length = d.hdr.cap ∧
    bagFlat.length = d.hdr.cap * dynBagCap d.k ∧
    edgesFlat.length = d.hdr.cap * (dynBagCap d.k * dynBagCap d.k) ∧
    top1.length = d.s.n ∧
    (∀ x : Fin d.m,
      blList.getD (d.nid x) 0 = (D₁.bag x).card ∧
      flatRow bagFlat (dynBagCap d.k) (d.nid x) = encodeBagRow (dynBagCap d.k) (D₁.bag x) ∧
      flatRow edgesFlat (dynBagCap d.k * dynBagCap d.k) (d.nid x) =
        encodeClAdj (dynBagCap d.k) (bagFinGraph (D₁.bag x) (D₁.edges x))) ∧
    (∀ w (hw : w < d.s.n),
      top1.getD w d.hdr.cap =
        d.nid (D₁.toRootedTD.topNode hD₁.1 (Finset.mem_range.mpr hw))) ∧
    (∀ idx < d.hdr.cap, (∀ x : Fin d.m, d.nid x ≠ idx) → blList.getD idx 0 = 0)

/-- Predicate characterizing the bottom-up path prefix `W_ids` written to `pW`. -/
def DynStrengthenGeomWOk (d : DynStrengthenGeomIn) (kW : ℕ) (W_ids : List ℕ) : Prop :=
  W_ids.length = kW ∧
  ∀ hv : DynTDCoreValid d.M d.k d.φ d.hdr d.a d.s d.D d.nid,
    W_ids = (treePathPrefixBU d.D.tree
      (d.D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr d.hu))
      (d.D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr d.hv))).map d.nid

/-- Intermediate postcondition predicate after `dynStrengthenBuildP`. -/
def DynStrengthenBuildPost (d : DynStrengthenGeomIn) (kW : ℕ) (W_ids : List ℕ) : Prop :=
  ∃ hv : DynTDCoreValid d.M d.k d.φ d.hdr d.a d.s d.D d.nid,
    let tu := d.D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr d.hu)
    let tv := d.D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr d.hv)
    let W_fin := treePathPrefixBU d.D.tree tu tv
    kW = W_fin.length ∧ W_fin.length ≤ d.hdr.cap ∧
    W_fin.length ≤ 2 * leanHeightLimitLin d.M d.k d.s.n ∧
    W_ids = W_fin.map d.nid

/-- Intermediate postcondition predicate after `dynStrengthenInsP`. -/
def DynStrengthenBuildInsPost (d : DynStrengthenGeomIn) (kW : ℕ)
    (bl1 bag1 edg1 top1 W_ids : List ℕ) : Prop :=
  ∃ hv : DynTDCoreValid d.M d.k d.φ d.hdr d.a d.s d.D d.nid,
    let tu := d.D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr d.hu)
    let tv := d.D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr d.hv)
    let W_fin := treePathPrefixBU d.D.tree tu tv
    let resIns := insertVertOnPrefixModel (dynBagCap d.k) d.u
      (annSlotFinGraph d.D d.nid) (W_fin.map d.nid) d.a.bagLen d.a.bag d.a.edges
    kW = W_fin.length ∧ W_fin.length ≤ d.hdr.cap ∧
    W_ids = W_fin.map d.nid ∧
    bl1 = resIns.1 ∧ bag1 = resIns.2.1 ∧ edg1 = resIns.2.2 ∧
    top1 = d.a.top.set d.u d.hdr.root

/-- Specification of `dynStrengthenBuildP`. -/
noncomputable def dynStrengthenBuildSpec (ws : ℕ) : Spec DynStrengthenGeomIn where
  pre := fun d args =>
    ⨆ (b : ℕ) (pMark : ℕ) (pW : ℕ) (pTmp : ℕ),
      ⌜args = [b, d.u, d.v, pMark, pW, pTmp] ∧
        DynTDCoreValid d.M d.k d.φ d.hdr d.a d.s d.D d.nid ∧
        d.m < leanShrinkThreshLin d.M d.k d.s.n ∧
        d.D.tree.height d.D.tree.root < leanHeightLimitLin d.M d.k d.s.n ∧
        d.hdr.cap * (dynBagCap d.k * dynBagCap d.k) + dynBagCap d.k * dynBagCap d.k +
          4 * d.hdr.cap + d.s.n + 64 < 2 ^ ws⌝ *
      Assn.list b d.hdr.toList *
      Assn.list d.hdr.pPar d.a.par *
      Assn.list d.hdr.pTop d.a.top *
      Assn.list pMark (List.replicate d.hdr.cap 0) *
      Assn.block pW d.hdr.cap *
      Assn.block pTmp d.hdr.cap
  post := fun d args kW =>
    ⨆ (b : ℕ) (pMark : ℕ) (pW : ℕ) (pTmp : ℕ) (W_ids : List ℕ),
      ⌜args = [b, d.u, d.v, pMark, pW, pTmp] ∧
        DynStrengthenBuildPost d kW W_ids⌝ *
      Assn.list b d.hdr.toList *
      Assn.list d.hdr.pPar d.a.par *
      Assn.list d.hdr.pTop d.a.top *
      Assn.list pMark (List.replicate d.hdr.cap 0) *
      Assn.list pW W_ids *
      Assn.block (pW + kW) (d.hdr.cap - kW) *
      Assn.block pTmp d.hdr.cap

/-- Input bundle for `dynStrengthenInsSpec`. -/
structure DynStrengthenInsIn where
  g : DynStrengthenGeomIn
  kW : ℕ
  W_ids : List ℕ

/-- Specification of `dynStrengthenInsP`. -/
noncomputable def dynStrengthenInsSpec (ws : ℕ) : Spec DynStrengthenInsIn where
  pre := fun r args =>
    ⨆ (b : ℕ) (pW : ℕ) (pTmpBag : ℕ) (pTmpMat : ℕ),
      ⌜args = [b, r.g.u, pW, r.kW, pTmpBag, pTmpMat] ∧
        DynStrengthenBuildPost r.g r.kW r.W_ids ∧
        r.g.hdr.cap * (dynBagCap r.g.k * dynBagCap r.g.k) + dynBagCap r.g.k * dynBagCap r.g.k +
          4 * r.g.hdr.cap + r.g.s.n + 64 < 2 ^ ws⌝ *
      Assn.list b r.g.hdr.toList *
      Assn.list r.g.hdr.pBagLen r.g.a.bagLen *
      Assn.list r.g.hdr.pBag r.g.a.bag *
      Assn.list r.g.hdr.pEdges r.g.a.edges *
      Assn.list r.g.hdr.pTop r.g.a.top *
      Assn.list pW r.W_ids *
      Assn.block pTmpBag (dynBagCap r.g.k) *
      Assn.block pTmpMat (dynBagCap r.g.k * dynBagCap r.g.k)
  post := fun r args ret =>
    ⨆ (b : ℕ) (pW : ℕ) (pTmpBag : ℕ) (pTmpMat : ℕ)
      (bl1 : List ℕ) (bag1 : List ℕ) (edg1 : List ℕ) (top1 : List ℕ),
      ⌜args = [b, r.g.u, pW, r.kW, pTmpBag, pTmpMat] ∧ ret = 0 ∧
        DynStrengthenBuildInsPost r.g r.kW bl1 bag1 edg1 top1 r.W_ids⌝ *
      Assn.list b r.g.hdr.toList *
      Assn.list r.g.hdr.pBagLen bl1 *
      Assn.list r.g.hdr.pBag bag1 *
      Assn.list r.g.hdr.pEdges edg1 *
      Assn.list r.g.hdr.pTop top1 *
      Assn.list pW r.W_ids *
      Assn.block pTmpBag (dynBagCap r.g.k) *
      Assn.block pTmpMat (dynBagCap r.g.k * dynBagCap r.g.k)

/-- Ghost depth array matching `D.tree.depth` on live node slots. -/
private noncomputable def ghostDepList {m : ℕ} (D : AnnotatedTD (Fin m)) (nid : Fin m → ℕ)
    (cap : ℕ) : List ℕ :=
  List.ofFn fun i : Fin cap =>
    if hex : ∃ x : Fin m, nid x = i.1 then D.tree.depth (Classical.choose hex) else 0

private lemma ghostDepList_length {m : ℕ} (D : AnnotatedTD (Fin m)) (nid : Fin m → ℕ) (cap : ℕ) :
    (ghostDepList D nid cap).length = cap := List.length_ofFn

private lemma ghostDepList_getD {m : ℕ} {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ} {cap : ℕ}
    (hinj : Function.Injective nid) (hlt : ∀ x : Fin m, nid x < cap) (x : Fin m) :
    (ghostDepList D nid cap).getD (nid x) 0 = D.tree.depth x := by
  have hx : nid x < (ghostDepList D nid cap).length := by rw [ghostDepList_length]; exact hlt x
  rw [List.getD_eq_getElem _ _ hx]
  simp only [ghostDepList, List.getElem_ofFn]
  have hex : ∃ y : Fin m, nid y = nid x := ⟨x, rfl⟩
  rw [dite_eq_left hex, hinj (Classical.choose_spec hex)]

private lemma ghostDepList_dec {m : ℕ} {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ} {cap : ℕ}
    {par : List ℕ}
    (hinj : Function.Injective nid) (hlt : ∀ x : Fin m, nid x < cap)
    (hpar : ∀ x : Fin m, (D.tree.parent x = none → par.getD (nid x) cap = cap) ∧
      (∀ p, D.tree.parent x = some p → par.getD (nid x) cap = nid p))
    (hret : ∀ idx < cap, (∀ x : Fin m, nid x ≠ idx) → par.getD idx cap = cap) :
    ∀ idx < cap, par.getD idx cap < cap →
      (ghostDepList D nid cap).getD (par.getD idx cap) 0 < (ghostDepList D nid cap).getD idx 0 := by
  intro idx hidx hplt
  by_cases hex : ∃ x : Fin m, nid x = idx
  · obtain ⟨x, rfl⟩ := hex
    cases hp : D.tree.parent x with
    | none => rw [(hpar x).1 hp] at hplt; wr_omega
    | some p =>
      rw [(hpar x).2 p hp, ghostDepList_getD hinj hlt p, ghostDepList_getD hinj hlt x]
      have := D.tree.depth_eq_succ_of_parent hp; wr_omega
  · exfalso
    have := hret idx hidx (fun x hx => hex ⟨x, hx⟩)
    wr_omega

private lemma two_mul_shrinkThresh_le_dynCap (M k n : ℕ) :
    2 * leanShrinkThreshLin M k n ≤ dynCap M k n := by
  unfold dynCap; dsimp only
  exact Nat.mul_le_mul_right _ (Nat.le_trans (by decide : 2 ≤ 16) (Nat.le_add_left 16 _))

private lemma treePathToRootList_length_le {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) : ∀ fuel (v : V), (treePathToRootList T fuel v).length ≤ fuel
  | 0, _ => by simp [treePathToRootList]
  | fuel + 1, v => by
    simp only [treePathToRootList]
    cases T.parent v with
    | none => simp
    | some p => simp only [List.length_cons]; have := treePathToRootList_length_le T fuel p; wr_omega

private lemma treePathPrefixBU_length_le {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) (tu tv : V) :
    (treePathPrefixBU T tu tv).length ≤ (T.depth tu + 1) + (T.depth tv + 1) := by
  unfold treePathPrefixBU
  rw [List.length_append]
  have h1 : (List.takeWhile (fun x => decide (x ∉ treePathToRootList T (T.depth tu + 1) tu))
      (treePathToRootList T (T.depth tv + 1) tv)).length ≤
      (treePathToRootList T (T.depth tv + 1) tv).length :=
    (List.takeWhile_sublist _).length_le
  have h2 := treePathToRootList_length_le T (T.depth tv + 1) tv
  have h3 := treePathToRootList_length_le T (T.depth tu + 1) tu
  wr_omega

private lemma insP_cost_le {Kins B H wLen : ℕ} (hB1 : 1 ≤ B) (hw : wLen ≤ 2 * H) :
    (wLen * (Kins * (B * B + 1) + 40) + 40) + 60 ≤
      (Kins + 100) * ((2 * H + 1) * (B * B + 1)) := by
  have h3 : 2 ≤ B * B + 1 := by wr_nlinarith
  have h6 : wLen * (Kins * (B * B + 1) + 40) ≤ (2 * H) * (Kins * (B * B + 1) + 40) :=
    Nat.mul_le_mul_right _ hw
  have h7 : (2 * H) * (Kins * (B * B + 1) + 40) ≤ (Kins + 40) * ((2 * H + 1) * (B * B + 1)) := by
    have ha : (2 * H) * (B * B + 1) ≤ (2 * H + 1) * (B * B + 1) := Nat.mul_le_mul_right _ (by wr_omega)
    have hb : 2 * H ≤ (2 * H + 1) * (B * B + 1) := le_trans (by wr_omega) (Nat.le_mul_of_pos_right _ (by wr_omega))
    wr_nlinarith
  have h8 : 100 ≤ 60 * ((2 * H + 1) * (B * B + 1)) := by
    have : 2 ≤ (2 * H + 1) * (B * B + 1) := by wr_nlinarith
    wr_omega
  wr_nlinarith

/-- Slot-graph agreement at `old top[u]` after `insertVertOnPrefixModel`. -/
lemma geomP_ins_tu_ok {numColors M k m : ℕ} {φ : MSO2Formula numColors}
    {s : ColoredGraph numColors} {hdr : DynHdr} {a : DynTDArrays} {D : AnnotatedTD (Fin m)}
    {nid : Fin m → ℕ} {u v : ℕ}
    (hv : DynTDCoreValid M k φ hdr a s D nid) (hu : u < s.n) (hv_lt : v < s.n) :
    let B := dynBagCap k
    let tu := D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hu)
    let tv := D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hv_lt)
    let W_ids := (treePathPrefixBU D.tree tu tv).map nid
    let H0 := annSlotFinGraph D nid
    let resIns := insertVertOnPrefixModel B u H0 W_ids a.bagLen a.bag a.edges
    let H1 := stInsSlotFinGraph D hv.isAnn hu hv_lt nid
    (H1 (nid tu)).verts = D.bag tu ∧
    (H1 (nid tu)).verts.card ≤ B ∧
    u ∈ (H1 (nid tu)).verts ∧
    resIns.1.getD (nid tu) 0 = (H1 (nid tu)).verts.card ∧
    flatRow resIns.2.1 B (nid tu) = encodeBagRow B (H1 (nid tu)).verts ∧
    flatRow resIns.2.2 (B * B) (nid tu) = encodeClAdj B (H1 (nid tu)) := by
  intro B tu tv W_ids H0 resIns H1
  have hcl := hv.clRep
  have hws0 := hcl.wellSized
  have hmem : u ∈ D.bag tu := D.toRootedTD.topNode_mem_bag hv.isAnn.1 (Finset.mem_range.mpr hu)
  have htuW : tu ∈ pathToRoot D.tree tu ∪ pathToRoot D.tree tv :=
    Finset.mem_union_left _ (by simp [pathToRoot]; exact D.tree.ancestor_refl _)
  have hverts : (H1 (nid tu)).verts = D.bag tu := by
    dsimp only [H1]; rw [stInsSlotFinGraph_nid hv.isAnn hu hv_lt hcl.nid_inj tu]
    change (strengthenAnnTD D hv.isAnn hu hv_lt).bag tu = D.bag tu
    dsimp only [strengthenAnnTD, addVertexOnPrefix]
    rw [ite_eq_left htuW, Finset.insert_eq_of_mem hmem]
  have hcard : (H1 (nid tu)).verts.card ≤ B := by
    rw [hverts]; have := hv.width_le tu; unfold B dynBagCap dynEllAut; wr_omega
  have hu_mem : u ∈ (H1 (nid tu)).verts := by rw [hverts]; exact hmem
  have hW_ok := treePathPrefixBU_refPrefixOk D tu tv
  have htu_mem : nid tu ∈ W_ids :=
    List.mem_map.mpr ⟨tu, List.mem_toFinset.mp (by rw [treePathPrefixBU_toFinset]; exact htuW), rfl⟩
  have hslots := insertVertOnPrefixModel_slot_eq B u H0 W_ids a.bagLen a.bag a.edges hdr.cap
    hws0.2.2.2.2.1 hws0.2.2.2.2.2.1 hws0.2.2.2.2.2.2.1
    (fun x hx => by rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; exact hcl.nid_lt y)
    (hW_ok.nodup.map hcl.nid_inj)
    (fun idx hidx => by
      rcases List.mem_map.mp hidx with ⟨y, _, rfl⟩
      dsimp only [H0]; rw [annSlotFinGraph_nid hcl.nid_inj y]
      change (D.bag y).card + 1 ≤ B; have := hv.width_le y; unfold B dynBagCap dynEllAut; wr_omega)
    (fun idx hidx => by
      rcases List.mem_map.mp hidx with ⟨y, _, rfl⟩
      dsimp only [H0]; rw [annSlotFinGraph_nid hcl.nid_inj y]
      exact ⟨hcl.bagLen_eq y, hcl.bag_eq y, hcl.edgeMat_eq y⟩)
  have h1 := hslots.2 (nid tu) htu_mem
  have hH1_eq : (⟨insert u (H0 (nid tu)).verts, (H0 (nid tu)).edges⟩ : FinGraph) = H1 (nid tu) := by
    dsimp only [H0, H1]
    rw [annSlotFinGraph_nid hcl.nid_inj tu, stInsSlotFinGraph_nid hv.isAnn hu hv_lt hcl.nid_inj tu]
    rw [bagFinGraph_eq_mk_of_isAnnotatedTD hv.isAnn tu]
    dsimp only [strengthenAnnTD, addVertexOnPrefix]
    rw [ite_eq_left htuW]
  rw [hH1_eq] at h1
  exact ⟨hverts, hcard, hu_mem, h1.1, h1.2.1, h1.2.2⟩

/-- Verification of `dynStrengthenBuildP`. -/
theorem dynStrengthenBuildP_meets {ws : ℕ} {prog : Program}
    {f buildP : ℕ}
    (hf : prog.procs[f]? = some (dynStrengthenBuildP buildP))
    (hbuild : Meets ws prog buildP ((stBuildPathPrefixBUSpec ws).withCost fun d _ =>
      let fu := d.depList.getD (d.topList.getD d.u 0) 0 + 1
      let fv := d.depList.getD (d.topList.getD d.v 0) 0 + 1
      170 * (fu + fv) + 180)) :
    Meets ws prog f ((dynStrengthenBuildSpec ws).withCost fun d _ =>
      let H := leanHeightLimitLin d.M d.k d.s.n
      170 * (2 * H) + 260) := by
  sep_enter d with hv hm hh hws
  sep_words
  have hcl := hv.clRep
  have hhdr_len : d.hdr.toList.length = 36 := d.hdr.toList_length
  have hpHdr_end : b + 36 ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_step; change cap = d.hdr.cap at hcap; subst cap
  sep_step; change pPar = d.hdr.pPar at hpPar; subst pPar
  sep_step; change pTop = d.hdr.pTop at hpTop; subst pTop
  have hu := d.hu
  have hv_lt := d.hv
  have hpar_l : d.a.par.length = d.hdr.cap := hcl.wellSized.2.1
  have htop_l : d.a.top.length = d.s.n := hcl.wellSized.2.2.2.2.2.2.2.2.2.2.1
  wr_set tu := d.D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr d.hu)
  wr_set tv := d.D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr d.hv)
  wr_set W_fin := treePathPrefixBU d.D.tree tu tv
  wr_set W_ids := W_fin.map d.nid
  wr_set H := leanHeightLimitLin d.M d.k d.s.n
  have htop_u : d.a.top.getD d.u 0 = d.nid tu := by
    have h1 := hcl.top_eq d.u d.hu
    change d.a.top.getD d.u d.hdr.cap = d.nid tu at h1
    rw [List.getD_eq_getElem _ _ (by wr_omega)] at h1 ⊢; exact h1
  have htop_v : d.a.top.getD d.v 0 = d.nid tv := by
    have h1 := hcl.top_eq d.v d.hv
    change d.a.top.getD d.v d.hdr.cap = d.nid tv at h1
    rw [List.getD_eq_getElem _ _ (by wr_omega)] at h1 ⊢; exact h1
  have hpar_eq : ∀ x : Fin d.m, d.a.par.getD (d.nid x) d.hdr.cap =
      match d.D.tree.parent x with | none => d.hdr.cap | some p => d.nid p := fun x => by
    have hp := hcl.parent_eq x
    cases hpx : d.D.tree.parent x <;> simpa [hpx, DynTDArrays.toClFlatTD] using hp
  have hpar_le : ∀ idx < d.hdr.cap, d.a.par.getD idx d.hdr.cap ≤ d.hdr.cap := by
    intro idx hidx
    by_cases hex : ∃ x : Fin d.m, d.nid x = idx
    · obtain ⟨x, rfl⟩ := hex; rw [hpar_eq x]
      cases d.D.tree.parent x with
      | none => exact le_rfl
      | some p => exact le_of_lt (hcl.nid_lt p)
    · rw [(hv.retired_zero idx hidx (fun x hx => hex ⟨x, hx⟩)).2]
  have hnid_lt : ∀ x : Fin d.m, d.nid x < d.hdr.cap := hcl.nid_lt
  have htu_lt : d.nid tu < d.hdr.cap := hnid_lt tu
  have htv_lt : d.nid tv < d.hdr.cap := hnid_lt tv
  have hm_le_cap : d.m ≤ d.hdr.cap := by have := hv.mLive_eq; have := hv.free_sum; wr_omega
  have hdep_tu : d.D.tree.depth tu + 1 ≤ d.D.tree.height d.D.tree.root := by
    have h1 : d.D.tree.depth tu - d.D.tree.depth d.D.tree.root + 1 ≤ d.D.tree.height d.D.tree.root :=
      Finset.le_sup (f := fun q => d.D.tree.depth q - d.D.tree.depth d.D.tree.root + 1)
        ((d.D.tree.mem_subtree_iff).mpr (d.D.tree.root_ancestor tu))
    have h0 : d.D.tree.depth d.D.tree.root = 0 := d.D.tree.depth_root; wr_omega
  have hdep_tv : d.D.tree.depth tv + 1 ≤ d.D.tree.height d.D.tree.root := by
    have h1 : d.D.tree.depth tv - d.D.tree.depth d.D.tree.root + 1 ≤ d.D.tree.height d.D.tree.root :=
      Finset.le_sup (f := fun q => d.D.tree.depth q - d.D.tree.depth d.D.tree.root + 1)
        ((d.D.tree.mem_subtree_iff).mpr (d.D.tree.root_ancestor tv))
    have h0 : d.D.tree.depth d.D.tree.root = 0 := d.D.tree.depth_root; wr_omega
  have hdep_le_m : d.D.tree.depth tu + 1 ≤ d.m ∧ d.D.tree.depth tv + 1 ≤ d.m := by
    have hhs := d.D.tree.height_le_size d.D.tree.root
    have hsm : d.D.tree.size d.D.tree.root ≤ Fintype.card (Fin d.m) := Finset.card_le_univ _
    simp only [Fintype.card_fin] at hsm; wr_omega
  have h2m_cap : 2 * d.m ≤ d.hdr.cap := by
    have hcap_eq : d.hdr.cap = dynCap d.M d.k d.s.n := hv.params.2.2.2.2.2.2.1
    have := two_mul_shrinkThresh_le_dynCap d.M d.k d.s.n; wr_omega
  wr_set gDep := ghostDepList d.D d.nid d.hdr.cap
  have hgDep_l : gDep.length = d.hdr.cap := ghostDepList_length _ _ _
  have hgDep_tu : gDep.getD (d.nid tu) 0 = d.D.tree.depth tu := ghostDepList_getD hcl.nid_inj hnid_lt tu
  have hgDep_tv : gDep.getD (d.nid tv) 0 = d.D.tree.depth tv := ghostDepList_getD hcl.nid_inj hnid_lt tv
  wr_set dBuild : StBuildPrefIn := ⟨d.s.n, d.hdr.cap, d.hdr.cap, d.hdr.cap, d.u, d.v, d.a.par, gDep, d.a.top⟩
  have hdBuild_tu : dBuild.topList.getD dBuild.u 0 = d.nid tu := htop_u
  have hdBuild_tv : dBuild.topList.getD dBuild.v 0 = d.nid tv := htop_v
  have hdBuild_fu : dBuild.depList.getD (dBuild.topList.getD dBuild.u 0) 0 + 1 = d.D.tree.depth tu + 1 := by
    dsimp only [dBuild]; rw [htop_u, hgDep_tu]
  have hdBuild_fv : dBuild.depList.getD (dBuild.topList.getD dBuild.v 0) 0 + 1 = d.D.tree.depth tv + 1 := by
    dsimp only [dBuild]; rw [htop_v, hgDep_tv]
  have hdBuild_dec : ∀ x < dBuild.cap, dBuild.parList.getD x dBuild.cap < dBuild.cap →
      dBuild.depList.getD (dBuild.parList.getD x dBuild.cap) 0 < dBuild.depList.getD x 0 :=
    ghostDepList_dec (D := d.D) hcl.nid_inj hnid_lt
      (fun x => ⟨fun hp => by simpa [hp] using hpar_eq x, fun p hp => by simpa [hp] using hpar_eq x⟩)
      (fun idx hidx hno => (hv.retired_zero idx hidx hno).2)
  have hbuild_eq : buildPathPrefixBUModel dBuild = W_ids :=
    (treePathPrefixBU_map_nid d.D.tree dBuild d.nid tu tv hcl.nid_inj hnid_lt
      (fun x hp => by simpa [hp] using hpar_eq x)
      (fun x p hp => by simpa [hp] using hpar_eq x)
      (fun x => ghostDepList_getD hcl.nid_inj hnid_lt x)
      htop_u htop_v).symm
  have hW_ok := treePathPrefixBU_refPrefixOk d.D tu tv
  have hW_fin_le_2H : W_fin.length ≤ 2 * H := by
    have hlen : W_fin.length ≤ (d.D.tree.depth tu + 1) + (d.D.tree.depth tv + 1) :=
      treePathPrefixBU_length_le d.D.tree tu tv
    wr_omega
  have hW_fin_le_cap : W_fin.length ≤ d.hdr.cap := by
    have h1 : W_fin.length = W_fin.toFinset.card := (List.toFinset_card_of_nodup hW_ok.nodup).symm
    have h2 : W_fin.toFinset.card ≤ Fintype.card (Fin d.m) := Finset.card_le_univ _
    simp only [Fintype.card_fin] at h2; wr_omega
  have hdBuild_tu_lt : dBuild.topList.getD dBuild.u 0 < dBuild.cap := by rw [hdBuild_tu]; exact htu_lt
  have hdBuild_tv_lt : dBuild.topList.getD dBuild.v 0 < dBuild.cap := by rw [hdBuild_tv]; exact htv_lt
  have hdBuild_capTmp : dBuild.depList.getD (dBuild.topList.getD dBuild.u 0) 0 + 1 ≤ dBuild.capTmp := by
    rw [hdBuild_fu]; dsimp only [dBuild]; wr_omega
  have hdBuild_capW : (dBuild.depList.getD (dBuild.topList.getD dBuild.u 0) 0 + 1) +
      (dBuild.depList.getD (dBuild.topList.getD dBuild.v 0) 0 + 1) ≤ dBuild.capW := by
    rw [hdBuild_fu, hdBuild_fv]; dsimp only [dBuild]; wr_omega
  have hdBuild_ws : dBuild.cap + dBuild.capTmp + dBuild.capW + dBuild.n + 64 < 2 ^ ws := by
    dsimp only [dBuild]; wr_omega
  sep_step from dBuild
  have hkW_eq : kW = W_ids.length := by rw [hkW, hbuild_eq]
  subst hkW_eq
  sep_apply (show Assn.list pW (buildPathPrefixBUModel dBuild) *
      Assn.block (pW + (buildPathPrefixBUModel dBuild).length) (d.hdr.cap - (buildPathPrefixBUModel dBuild).length) =
    Assn.list pW W_ids * Assn.block (pW + W_ids.length) (d.hdr.cap - W_ids.length) from by rw [hbuild_eq])
  have hfuv_le : (dBuild.depList.getD (dBuild.topList.getD dBuild.u 0) 0 + 1) +
      (dBuild.depList.getD (dBuild.topList.getD dBuild.v 0) 0 + 1) ≤ 2 * H := by
    rw [hdBuild_fu, hdBuild_fv]; wr_omega
  have hpost : DynStrengthenBuildPost d W_ids.length W_ids :=
    ⟨hv, List.length_map d.nid, hW_fin_le_cap, hW_fin_le_2H, rfl⟩
  sep_step -- return kW

/-- Verification of `dynStrengthenInsP`. -/
theorem dynStrengthenInsP_meets {ws : ℕ} {prog : Program}
    {f insPrefP : ℕ} {Kins : ℕ}
    (hf : prog.procs[f]? = some (dynStrengthenInsP insPrefP))
    (hins : Meets ws prog insPrefP ((stInsertVertOnPrefixSpec ws).withCost fun d _ =>
      d.W.length * (Kins * (d.B * d.B + 1) + 40) + 40)) :
    Meets ws prog f ((dynStrengthenInsSpec ws).withCost fun r _ =>
      let H := leanHeightLimitLin r.g.M r.g.k r.g.s.n
      let B := dynBagCap r.g.k
      (Kins + 100) * ((2 * H + 1) * (B * B + 1))) := by
  sep_enter r with hbp hws
  sep_words
  rcases hbp with ⟨hv, hkW_eq, hW_le_cap, hW_le_2H, hW_ids_eq⟩
  have hcl := hv.clRep
  have hB_eq : r.g.hdr.B = dynBagCap r.g.k := hv.params.2.2.2.2.1
  have hhdr_len : r.g.hdr.toList.length = 36 := r.g.hdr.toList_length
  have hpHdr_end : b + 36 ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_step; change B = r.g.hdr.B at hB; rw [hB_eq] at hB; subst B
  sep_step; change root = r.g.hdr.root at hroot; subst root
  sep_step; change pBagLen = r.g.hdr.pBagLen at hpBagLen; subst pBagLen
  sep_step; change pBag = r.g.hdr.pBag at hpBag; subst pBag
  sep_step; change pEdges = r.g.hdr.pEdges at hpEdges; subst pEdges
  sep_step; change pTop = r.g.hdr.pTop at hpTop; subst pTop
  wr_set d := r.g
  wr_set B := dynBagCap d.k
  wr_set H := leanHeightLimitLin d.M d.k d.s.n
  wr_set tu := d.D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr d.hu)
  wr_set tv := d.D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr d.hv)
  wr_set W_fin := treePathPrefixBU d.D.tree tu tv
  have hu := d.hu
  have hB1 : 1 ≤ B := by have := dynBagCap_ge_19 d.k; wr_omega
  have hroot_lt : d.hdr.root < d.hdr.cap := hcl.wellSized.1
  have hbl_l : d.a.bagLen.length = d.hdr.cap := hcl.wellSized.2.2.2.2.1
  have hbag_l : d.a.bag.length = d.hdr.cap * B := hcl.wellSized.2.2.2.2.2.1
  have hedg_l : d.a.edges.length = d.hdr.cap * (B * B) := hcl.wellSized.2.2.2.2.2.2.1
  have htop_l : d.a.top.length = d.s.n := hcl.wellSized.2.2.2.2.2.2.2.2.2.2.1
  have hW_ok := treePathPrefixBU_refPrefixOk d.D tu tv
  have hW_nd : r.W_ids.Nodup := by rw [hW_ids_eq]; exact hW_ok.nodup.map hcl.nid_inj
  have hW_lt : ∀ x ∈ r.W_ids, x < d.hdr.cap := fun x hx => by
    rw [hW_ids_eq] at hx; rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; exact hcl.nid_lt y
  have hW_len_eq : r.W_ids.length = r.kW := by rw [hW_ids_eq, List.length_map, hkW_eq]
  have hW_len_le_2H : r.W_ids.length ≤ 2 * H := by rw [hW_ids_eq, List.length_map]; exact hW_le_2H
  wr_set H0 := annSlotFinGraph d.D d.nid
  wr_set dIns : StInsPrefixIn := ⟨d.s.n, d.hdr.cap, B, d.hdr.root, d.u, r.W_ids, H0, d.a.bagLen, d.a.bag, d.a.edges, d.a.top⟩
  have hdIns_ok : ∀ x ∈ dIns.W,
      (dIns.HOf x).IsCanonical ∧ (dIns.HOf x).verts.card + 1 ≤ dIns.B ∧
      dIns.blList.getD x 0 = (dIns.HOf x).verts.card ∧
      flatRow dIns.bagFlat dIns.B x = encodeBagRow dIns.B (dIns.HOf x).verts ∧
      flatRow dIns.edgesFlat (dIns.B * dIns.B) x = encodeClAdj dIns.B (dIns.HOf x) := by
    intro x hx; dsimp only [dIns, H0] at hx ⊢
    rw [hW_ids_eq] at hx; rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
    rw [annSlotFinGraph_nid hcl.nid_inj y]
    have hwy := hv.width_le y
    refine ⟨bagFinGraph_isCanonical _ _, by change (d.D.bag y).card + 1 ≤ B; unfold B dynBagCap dynEllAut; wr_omega,
      hcl.bagLen_eq y, hcl.bag_eq y, hcl.edgeMat_eq y⟩
  have hW_len_le_cap : r.W_ids.length ≤ d.hdr.cap := by rw [hW_ids_eq, List.length_map]; exact hW_le_cap
  have hdIns_ws : dIns.cap * (dIns.B * dIns.B) + dIns.B * dIns.B + dIns.n + dIns.W.length + 64 < 2 ^ ws := by
    change d.hdr.cap * (B * B) + B * B + d.s.n + r.W_ids.length + 64 < 2 ^ ws
    have hws' : d.hdr.cap * (B * B) + B * B + 4 * d.hdr.cap + d.s.n + 64 < 2 ^ ws := hws
    wr_omega
  have hdIns_len : r.kW = dIns.W.length := hW_len_eq.symm
  sep_step from dIns
  obtain ⟨bl1, bag1, edg1, hins_eq⟩ : ∃ bl1 bag1 edg1,
      insertVertOnPrefixModel B d.u H0 r.W_ids d.a.bagLen d.a.bag d.a.edges = (bl1, bag1, edg1) :=
    ⟨_, _, _, rfl⟩
  obtain ⟨top1, htop1_eq⟩ : ∃ top1, d.a.top.set d.u d.hdr.root = top1 := ⟨_, rfl⟩
  sep_apply (show Assn.list d.hdr.pBagLen (insertVertOnPrefixModel B d.u H0 r.W_ids d.a.bagLen d.a.bag d.a.edges).1 *
      Assn.list d.hdr.pBag (insertVertOnPrefixModel B d.u H0 r.W_ids d.a.bagLen d.a.bag d.a.edges).2.1 *
      Assn.list d.hdr.pEdges (insertVertOnPrefixModel B d.u H0 r.W_ids d.a.bagLen d.a.bag d.a.edges).2.2 *
      Assn.list d.hdr.pTop (d.a.top.set d.u d.hdr.root) =
    Assn.list r.g.hdr.pBagLen bl1 * Assn.list r.g.hdr.pBag bag1 * Assn.list r.g.hdr.pEdges edg1 *
      Assn.list r.g.hdr.pTop top1 from by rw [hins_eq, htop1_eq])
  have hcost : (dIns.W.length * (Kins * (dIns.B * dIns.B + 1) + 40) + 40) + 60 ≤
      (Kins + 100) * ((2 * H + 1) * (B * B + 1)) := insP_cost_le hB1 hW_len_le_2H
  have hpost : DynStrengthenBuildInsPost r.g r.kW bl1 bag1 edg1 top1 r.W_ids := by
    refine ⟨hv, hkW_eq, hW_le_cap, hW_ids_eq, ?_, ?_, ?_, htop1_eq.symm⟩
    · rw [← hW_ids_eq]; exact (congrArg Prod.fst hins_eq).symm
    · rw [← hW_ids_eq]; exact (congrArg (fun p => p.2.1) hins_eq).symm
    · rw [← hW_ids_eq]; exact (congrArg (fun p => p.2.2) hins_eq).symm
  sep_step -- return 0

end StrengthenGeom1

end MinorDecomp.Dyn
