module

public import MinorDecomp.Dyn.WramRefineGraftModChain4
public import MinorDecomp.Dyn.WramRefineGraftInstall3a
public import MinorDecomp.Dyn.WramRefineGraftInstall3b
public import MinorDecomp.Dyn.WramStrengthenMath

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# The pre of the two installations, and the post of the graft (`WramRefineGraftModChain5`)

Phase 4 of the graft runs two composites of rs9. The first (`refGraftInstallGeom`) writes the
new nodes into the active arrays, and the second (`refGraftInstallAux`) fixes the depths, the
heights, the top nodes of the vertices and the edges of the bags. This file states their inputs
in terms of a run (`RefGraftRun.dGeom`, `RefGraftRun.dAux`), proves their pres
(`RefGraftRun.validGeom`, `RefGraftRun.validAux`), and proves the facts `RefGraftOut` of the post
of the graft for the arrays that the second composite leaves (`RefGraftRun.out_spec`).

The facts come from the bridges of phase 4 of rs9: `refGraft_phase4a_spec` (through
`RefGraftRun.p4a_spec`) and `refGraft_phase4b_spec`. The second bridge needs that the refined
decomposition is valid, which Lemma 5.23 gives for the choice of phase 3
(`RefGraftRun.choice`, `RefGraftPre.final_props`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open RootedTD
open scoped Classical

/-- The clear of the rows of the bags (`refGraftClearMapVSModel`) sets an entry to zero when one
of the first `k` rows lists it, and keeps it otherwise. -/
lemma refGraftMod_clearMapVS_getD (B : ℕ) (BL Bag : List ℕ) (k : ℕ) (mv : List ℕ) :
    ∀ v < mv.length, (refGraftClearMapVSModel B BL Bag k mv).getD v 0 =
      if ∃ r < k, ∃ j < BL.getD r 0, (flatRow Bag B r).getD j 0 = v then 0 else mv.getD v 0 := by
  induction k with
  | zero => intro v _; simp [refGraftClearMapVSModel]
  | succ k ih =>
    intro v hv
    have hl : v < (refGraftClearMapVSModel B BL Bag k mv).length := by
      rw [refGraftClearMapVSModel_length]; exact hv
    simp only [refGraftClearMapVSModel]
    rw [refGraftClearBagMapVModel_getD _ _ _ v hl, ih v hv]
    have e : (∃ r < k + 1, ∃ j < BL.getD r 0, (flatRow Bag B r).getD j 0 = v) ↔
        (∃ j < BL.getD k 0, (flatRow Bag B k).getD j 0 = v) ∨
          ∃ r < k, ∃ j < BL.getD r 0, (flatRow Bag B r).getD j 0 = v := by
      constructor
      · rintro ⟨r, hr, h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | rfl
        · exact Or.inr ⟨r, hr, h⟩
        · exact Or.inl h
      · rintro (h | ⟨r, hr, h⟩)
        · exact ⟨k, by wr_omega, h⟩
        · exact ⟨r, by wr_omega, h⟩
    split_ifs with h1 h2 h3 h4 h5 <;> try (first | rfl | exact absurd (e.mpr (Or.inl h1)) ‹_› |
      exact absurd (e.mpr (Or.inr ‹_›)) ‹_›)
    rcases e.mp ‹_› with h | h
    · exact absurd h h1
    · exact absurd h ‹_›

namespace RefGraftRun

variable {ws : ℕ} (R : RefGraftRun ws)

/-! ## Sizes -/

/-- The word size, with the number `n` of vertices. -/
lemma hws5 :
    64 * R.d.bufLen + 64 * (R.d.h.cap * ((dynBagCap R.d.k) * (dynBagCap R.d.k))) + 64 * R.d.h.cap +
      64 * R.d.n + 64 * (dynBagCap R.d.k * dynBagCap R.d.k) + 64 < 2 ^ ws := by
  have hW := R.hws
  unfold refGraftWordNeed refGraftScrWords at hW
  have w1 : 256 * (R.d.size + 1) * (dynBagCap R.d.k * dynBagCap R.d.k + 1) =
      64 * R.d.bufLen := by unfold RefGraftIn.bufLen; ring
  have w2 : 64 * (R.d.h.cap + R.d.n + refExpandCap R.d.ms (dynEllAut R.d.k) + 1) *
      (dynBagCap R.d.k * dynBagCap R.d.k + 1) =
    64 * (R.d.h.cap * (dynBagCap R.d.k * dynBagCap R.d.k)) + 64 * R.d.h.cap +
      64 * (R.d.n * (dynBagCap R.d.k * dynBagCap R.d.k)) + 64 * R.d.n +
      64 * (refExpandCap R.d.ms (dynEllAut R.d.k) * (dynBagCap R.d.k * dynBagCap R.d.k)) +
      64 * refExpandCap R.d.ms (dynEllAut R.d.k) + 64 * (dynBagCap R.d.k * dynBagCap R.d.k) +
      64 := by ring
  rw [w1, w2] at hW
  wr_omega

/-- The number of new nodes: `mX + nCN + numComps`, at most `sBase`, so at most `localCap` and a
buffer. -/
lemma kNew_le : R.out3b.kNew ≤ R.d.sBase ∧ R.out3b.kNew ≤ R.d.localCap ∧
    R.out3b.kNew ≤ R.d.bufLen ∧ R.out3b.kNew * dynBagCap R.d.k ≤ R.d.bufLen := by
  have h1 := R.out3b.hkNew_le
  have h2 : R.d.localCap = R.d.sBase + R.d.BV.length := rfl
  obtain ⟨-, -, -, -, b5, b6, -⟩ := R.buf2
  have h3 : R.out3b.kNew * dynBagCap R.d.k ≤ R.d.localCap * dynBagCap R.d.k :=
    Nat.mul_le_mul_right _ (by wr_omega)
  wr_omega

/-- The number of new nodes is at most `mX + (2 B + 2) (|W| + |EV|) + 2`, the bound of the post. -/
lemma kNew_bound : R.out3b.kNew ≤
    R.d.mX + (2 * dynBagCap R.d.k + 2) * (R.d.W.length + R.d.EV.length) + 2 := by
  have h1 := R.out3b_spec.1
  have hcn := R.cn.hnCN_le
  obtain ⟨-, -, -, hnV, -, hnC⟩ := R.p1_lens
  have hP := R.size_prods
  have hmx := R.hp.mX_eq
  have e : (2 * dynBagCap R.d.k + 2) * (R.d.W.length + R.d.EV.length) =
      2 * (R.d.nReach * dynBagCap R.d.k) + 2 * R.d.nReach := by
    unfold RefGraftIn.nReach; ring
  have hTB : R.d.nTot * dynBagCap R.d.k ≤ R.d.nReach * dynBagCap R.d.k :=
    Nat.mul_le_mul_right _ hP.2.2.2.2.1
  have hM : R.d.maxNodes = R.d.nReach * dynBagCap R.d.k := rfl
  wr_omega

/-! ## The installation of the new nodes -/

/-- The input of `refGraftInstallGeom`: the local decomposition of phase 3, the active arrays,
the queue of the explored nodes, the slots of the blockages, and five work buffers. -/
noncomputable def dGeom : RefGraftInstallGeomIn where
  kNew := R.out3b.kNew
  rootLoc := R.out3b.rootLoc.1
  nTot := R.d.nTot
  nBlk := R.d.BV.length
  sBase := R.d.sBase
  localCap := R.d.localCap
  B := dynBagCap R.d.k
  cap := R.d.h.cap
  nFree := R.d.h.nFree
  g0 := R.d.a.toGeom
  free0 := R.d.a.freeStack
  locPar := R.out3b.locPar
  locLeft := R.out3b.locLeft
  locRight := R.out3b.locRight
  locBL := R.out3b.locBL
  locBag := R.out3b.locBag
  expOrd := R.p1.expOrd
  blkL := R.d.blkL
  alloc0 := (R.s 46).take R.out3b.kNew
  nPar0 := (R.s 47).take R.out3b.kNew
  nLeft0 := (R.s 48).take R.out3b.kNew
  nRight0 := (R.s 49).take R.out3b.kNew
  appNewPar0 := (R.s 50).take R.d.BV.length

/-- **The pre of `refGraftInstallGeom` holds.** The facts on the links of the local arrays and on
the slots come from the bridge of phase 4a (`p4a_spec`), the lengths from the facts of the
active arrays and of the local decomposition. -/
theorem validGeom : RefGraftInstallGeomValid ws R.dGeom := by
  obtain ⟨g1, g2, g3, g4, ⟨g5, g6, g7⟩, -⟩ := R.p4a_spec
  obtain ⟨k1, k2, k3, k4⟩ := R.kNew_le
  have hP := R.size_prods
  obtain ⟨b1, -, -, -, b5, b6, -⟩ := R.buf2
  have hW := R.hws3
  have hbuf := R.bufLen_eq
  have hsum := R.hp.rep.free_sum
  have hblk := R.hblk_len
  have hbL := R.hp.blk_len
  have hcB : R.d.BV.length ≤ R.d.bufLen := by wr_omega
  rw [RefGraftInstallGeomValid_def]
  refine ⟨R.out3b.rootLoc.2, R.kNew_le_nFree, by change R.d.h.nFree ≤ R.d.h.cap; wr_omega, g6,
    R.hp.rep.par_len, R.hp.rep.left_len, R.hp.rep.right_len, R.hp.rep.bagLen_len,
    R.hp.rep.bag_len, R.hp.rep.edges_len, R.hp.rep.free_len, R.out3b.hpar_len,
    R.out3b.hleft_len, R.out3b.hright_len, R.out3b.hbl_len, R.out3b.hbag_len, k2, le_rfl, g5,
    hblk, R.take_len 46 _ k3, R.take_len 47 _ k3, R.take_len 48 _ k3, R.take_len 49 _ k3,
    R.take_len 50 _ hcB, g1, g2, g3, g4, g7, ?_⟩
  change R.d.h.cap * (dynBagCap R.d.k * dynBagCap R.d.k) + R.out3b.kNew * dynBagCap R.d.k +
    R.d.localCap + R.d.blkL.length + R.d.nTot + R.d.BV.length +
    dynBagCap R.d.k * dynBagCap R.d.k + R.d.h.cap + R.out3b.kNew + 64 < 2 ^ ws
  wr_omega

/-! ## The fix of the auxiliary arrays -/

/-- The leaves and the lists of units of phase 3 are a choice of the graft
(`RefGraftPre.Choice`). -/
lemma choice : R.hp.Choice R.p3a.leafOf R.p3a.xsOf :=
  ⟨R.p3a.hleafOf_spec, R.p3a.hxsOf_nd, R.p3a.hxsOf_mem⟩

/-- The first `kNew` words of buffer `51`: the queue of the search of the new nodes. -/
noncomputable def topOrd0 : List ℕ := (R.s 51).take R.out3b.kNew

/-- The bag of a slot of the new decomposition, and `∅` for a free slot. -/
noncomputable def bagOf : ℕ → Finset ℕ := fun s =>
  if h : ∃ y : Fin R.out4a.m', R.out4a.nid' y = s then R.out4a.D'_td.bag h.choose else ∅

/-- The input of `refGraftInstallAux`, for the content `ord0` of the order at `pOrderOut`. -/
noncomputable def dAux (ord0 : List ℕ) : RefGraftInstallAuxIn where
  kNew := R.out3b.kNew
  rootG := R.rootG
  cap := R.d.h.cap
  n := R.d.n
  B := dynBagCap R.d.k
  nEdges := R.p1.nEdges
  g := R.g2
  dep0 := R.d.a.dep
  height0 := R.d.a.height
  top0 := R.d.a.top
  inBlk := R.p1.inBlk
  edgeU := R.p1.edgeU
  edgeV := R.p1.edgeV
  topOrd0 := R.topOrd0
  ordOut0 := ord0
  bagOf := R.bagOf
  edgeOf0 := fun _ => ∅

/-- The queue of the new nodes, top down. -/
noncomputable def topOrd : List ℕ :=
  (refGraftBfsOrdModel R.d.h.cap R.g2.leftList R.g2.rightList R.p1.inBlk R.out3b.kNew
    (1, R.topOrd0.set 0 R.rootG)).2

/-- The order at `pOrderOut` after phase 4b: the new nodes bottom up, then the rest of `ord0`. -/
noncomputable def ordOut (ord0 : List ℕ) : List ℕ :=
  (R.topOrd.take R.out3b.kNew).reverse ++ ord0.drop R.out3b.kNew

/-- The depths after phase 4b. -/
noncomputable def dep1 : List ℕ :=
  computeDepthsModel R.d.h.cap R.topOrd R.g2.parList R.d.a.dep R.out3b.kNew

/-- The heights after phase 4b. -/
noncomputable def height1 (ord0 : List ℕ) : List ℕ :=
  refGraftUpdateHeightsModel R.d.h.cap (R.ordOut ord0) R.g2.leftList R.g2.rightList R.out3b.kNew
    R.d.a.height

/-- The top nodes of the vertices after phase 4b. -/
noncomputable def top1 (ord0 : List ℕ) : List ℕ :=
  updateTopListModel R.d.h.cap ((R.ordOut ord0).take R.out3b.kNew) R.g2.parList R.bagOf R.d.a.top
    R.out3b.kNew

/-- The arrays of the tree after phase 4b: the edges of the bags are placed. -/
noncomputable def g3 (ord0 : List ℕ) : TdGeomArrays :=
  ⟨R.g2.parList, R.g2.leftList, R.g2.rightList, R.g2.blList, R.g2.bagFlat,
    refGraftPlaceEdgesFlat (dynBagCap R.d.k) (R.top1 ord0) R.dep1 R.p1.edgeU R.p1.edgeV R.bagOf
      (fun _ => ∅) R.g2.edgesFlat R.p1.nEdges⟩

/-- The queue has `kNew` entries. -/
lemma topOrd_len : R.topOrd.length = R.out3b.kNew := by
  unfold topOrd topOrd0
  rw [refGraftBfsOrdModel_length, List.length_set, R.take_len 51 _ R.kNew_le.2.2.1]

/-- The order has `cap` entries. -/
lemma ordOut_len {ord0 : List ℕ} (hord : ord0.length = R.d.h.cap) :
    (R.ordOut ord0).length = R.d.h.cap := by
  have h1 := R.kNew_le_nFree
  have h2 := R.hp.rep.free_sum
  unfold ordOut
  rw [List.length_append, List.length_reverse, List.length_take, R.topOrd_len, List.length_drop,
    hord]
  wr_omega

/-- The bridge of phase 4b (`refGraft_phase4b_spec`) on the run, with the queue of the new nodes
written as `RefGraftRun.topOrd`. -/
theorem p4b_spec {ord0 : List ℕ} (hord : ord0.length = R.d.h.cap) :
    RefGraftBfsOrderValid ⟨R.out3b.kNew, R.rootG, R.d.h.cap, R.g2.leftList, R.g2.rightList,
      R.p1.inBlk, R.topOrd0⟩ ∧
    (∀ i (hi : i < R.topOrd.length), R.topOrd[i]'hi < R.d.h.cap ∧
      R.g2.parList.getD (R.topOrd[i]'hi) R.d.h.cap ≤ R.d.h.cap) ∧
    (∀ i (hi : i < R.topOrd.length),
      R.g2.parList.getD (R.topOrd[i]'hi) R.d.h.cap < R.d.h.cap →
      (computeDepthsModel R.d.h.cap R.topOrd R.g2.parList R.d.a.dep i).getD
        (R.g2.parList.getD (R.topOrd[i]'hi) R.d.h.cap) 0 + 1 ≤ R.d.h.cap) ∧
    (∀ i < R.out3b.kNew, (R.ordOut ord0).getD i 0 < R.d.h.cap) ∧
    (∀ i < R.out3b.kNew,
      (refGraftUpdateHeightsModel R.d.h.cap (R.ordOut ord0) R.g2.leftList R.g2.rightList (i + 1)
        R.d.a.height).getD ((R.ordOut ord0).getD i 0) 0 ≤ R.d.h.cap) ∧
    (∀ i (hi : i < ((R.ordOut ord0).take R.out3b.kNew).length),
      let x := ((R.ordOut ord0).take R.out3b.kNew)[i]'hi
      let p := R.g2.parList.getD x R.d.h.cap
      x < R.d.h.cap ∧ p ≤ R.d.h.cap ∧
      R.g2.blList.getD x 0 = (R.bagOf x).card ∧ (R.bagOf x).card ≤ dynBagCap R.d.k ∧
      flatRow R.g2.bagFlat (dynBagCap R.d.k) x = encodeBagRow (dynBagCap R.d.k) (R.bagOf x) ∧
      (∀ u ∈ R.bagOf x, u < R.d.n) ∧
      (p < R.d.h.cap → p ≠ x ∧ R.g2.blList.getD p 0 = (R.bagOf p).card ∧
        (R.bagOf p).card ≤ dynBagCap R.d.k ∧
        flatRow R.g2.bagFlat (dynBagCap R.d.k) p = encodeBagRow (dynBagCap R.d.k) (R.bagOf p))) ∧
    RefGraftPlaceEdgesValid ⟨R.p1.nEdges, R.d.h.cap, R.d.n, dynBagCap R.d.k, R.p1.edgeU,
      R.p1.edgeV, R.top1 ord0, R.dep1, R.g2.blList, R.g2.bagFlat, R.g2.edgesFlat, R.bagOf,
      fun _ => ∅⟩ ∧
    ∃ D' : AnnotatedTD (Fin R.out4a.m'),
      D'.toRootedTD = R.out4a.D'_td ∧
      RefGraftActiveTD R.d.G (Finset.range R.d.n) R.d.n (dynBagCap R.d.k) R.d.h.cap R.out4a.m'
        R.rootG R.nFree' (R.g3 ord0) R.dep1 (R.height1 ord0) (R.top1 ord0) R.free2 D'
        R.out4a.nid' ∧
      (∀ y : Fin R.out4a.m', (R.g3 ord0).leftList.getD (R.out4a.nid' y) R.d.h.cap ≤ R.d.h.cap ∧
        (R.g3 ord0).rightList.getD (R.out4a.nid' y) R.d.h.cap ≤ R.d.h.cap) ∧
      RefNewOrderOk R.d.D R.d.nid D' R.out4a.nid' ((R.ordOut ord0).take R.out3b.kNew) := by
  have hc := R.choice
  have hfin := R.hp.final_props hc
  obtain ⟨-, -, -, -, -, hU, hV, -⟩ := R.p1_eq
  obtain ⟨hUl, hVl, -⟩ := R.p1_lens
  have hk := R.kNew_le
  have htl : R.out3b.kNew ≤ R.topOrd0.length := (R.take_len 51 _ hk.2.2.1).ge
  have hol : R.out3b.kNew ≤ ord0.length := by
    have h1 := R.kNew_le_nFree; have h2 := R.hp.rep.free_sum; wr_omega
  have h := refGraft_phase4b_spec R.hAT R.hp.isBin R.hpref R.hne R.hp.closure R.hactive
    R.hblk_len R.hblk_mem R.hp.ds_in R.hp.ds_exp R.hp.mX_le R.hp.DX_isBinary R.p1 R.p3a R.out3b
    R.out4a ⟨hfin.1, hfin.2.1⟩ hUl hVl htl hol
  have htake : (refGraftBfsOrdModel R.d.h.cap R.g2.leftList R.g2.rightList R.p1.inBlk
      R.out3b.kNew (1, R.topOrd0.set 0 R.rootG)).2.take R.out3b.kNew = R.topOrd :=
    List.take_of_length_le R.topOrd_len.le
  dsimp only at h
  obtain ⟨h1, -, -, h2, h3, -, h4, h5, h6, h7, D', e1, e2, e3, e4, e5⟩ := h
  have hdep : computeDepthsModel R.d.h.cap ((refGraftBfsOrdModel R.d.h.cap R.g2.leftList
      R.g2.rightList R.p1.inBlk R.out3b.kNew (1, R.topOrd0.set 0 R.rootG)).2.take R.out3b.kNew)
      R.g2.parList R.d.a.dep R.out3b.kNew = R.dep1 := by
    rw [htake]; rfl
  rw [htake] at h2 h3
  rw [hdep, e5] at h7 e2
  exact ⟨h1, h2, h3, h4, h5, h6, h7, D', e1, e2, e3, e4⟩

/-- **The pre of `refGraftInstallAux` holds**, for any content of length `cap` at `pOrderOut`.
The bounds of the depths and the heights by `cap` from the bridge are words, since `cap` is. -/
theorem validAux {ord0 : List ℕ} (hord : ord0.length = R.d.h.cap) :
    RefGraftInstallAuxValid ws (R.dAux ord0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := R.p4b_spec hord
  have hW := R.hws5
  have hk := R.kNew_le
  have hl : R.out3b.kNew ≤ ord0.length := by
    have := R.kNew_le_nFree; have := R.hp.rep.free_sum; wr_omega
  obtain ⟨hUl, hVl, -, -, hE, -⟩ := R.p1_lens
  have hBB : dynBagCap R.d.k ≤ dynBagCap R.d.k * dynBagCap R.d.k := Nat.le_mul_self _
  have hcB : R.d.h.cap * dynBagCap R.d.k ≤ R.d.h.cap * (dynBagCap R.d.k * dynBagCap R.d.k) :=
    Nat.mul_le_mul_left _ hBB
  have hP := R.size_prods
  have hEb : R.p1.nEdges ≤ R.d.bufLen := by have := R.bufLen_eq; wr_omega
  rw [RefGraftInstallAuxValid_def]
  have htl : R.topOrd0.length = R.out3b.kNew := R.take_len 51 _ hk.2.2.1
  refine ⟨htl, hl, R.out4a.hpar_len, R.out4a.hleft_len, R.out4a.hright_len, R.out4a.hbl_len,
    R.out4a.hbag_len, R.out4a.hedges_len, R.hp.rep.dep_len, R.hp.rep.height_len,
    R.hp.rep.top_len, R.p1.hinBlk_len, h1, h2,
    fun i hi hp => lt_of_le_of_lt (h3 i hi hp) (by wr_omega), h4,
    fun i hi => lt_of_le_of_lt (h5 i hi) (by wr_omega), h6, h7, ?_⟩
  change R.d.h.cap * (dynBagCap R.d.k * dynBagCap R.d.k) + R.d.h.cap * dynBagCap R.d.k +
    R.d.h.cap + R.d.n + dynBagCap R.d.k + ord0.length + R.out3b.kNew + R.p1.nEdges + 64 < 2 ^ ws
  wr_omega

/-! ## The post of the graft -/

/-- The header after the graft: the new number of live nodes, the slot of the new root and the
new number of free slots. -/
noncomputable def hdr' : DynHdr :=
  (R.d.h.toRefGraft.withLive R.out4a.m' R.rootG R.nFree').toDyn

/-- The arrays after the graft. The arrays that the graft does not own come from `D`. -/
noncomputable def arr' (ord0 : List ℕ) : DynTDArrays :=
  DynTDArrays.ofRefGraft (R.g3 ord0) R.dep1 (R.height1 ord0) (R.top1 ord0) R.free2 R.d.a

/-- **The post of the graft.** For any content of length `cap` at `pOrderOut`, the arrays after
phase 4 hold a decomposition `D'` with the facts `RefGraftOut`: it is the refined decomposition
of the choice of phase 3, and the first `kNew` entries of the order list its new nodes bottom
up. -/
theorem out_spec {ord0 : List ℕ} (hord : ord0.length = R.d.h.cap) :
    ∃ D' : AnnotatedTD (Fin R.out4a.m'),
      RefGraftOut R.d R.hdr' (R.arr' ord0) D' R.out4a.nid'
        ((R.ordOut ord0).take R.out3b.kNew) := by
  obtain ⟨-, -, -, -, -, -, -, D', e1, e2, e3, e4⟩ := R.p4b_spec hord
  have hrep : RefActiveRep R.d.n R.d.k R.d.G R.hdr' (R.arr' ord0) D' R.out4a.nid' :=
    RefGraftActiveTD.toActiveRep e2 e3
  have hlen : ((R.ordOut ord0).take R.out3b.kNew).length = R.out3b.kNew := by
    have := R.kNew_le_nFree; have := R.hp.rep.free_sum
    rw [List.length_take, R.ordOut_len hord]; wr_omega
  refine ⟨D', DynHdr.fixedEq_withLive _ _ _ _, hrep, e2.1, fun hp => ⟨R.p3a.leafOf, R.p3a.xsOf,
    R.choice, ?_⟩, e4, by rw [hlen]; exact R.kNew_bound⟩
  rw [e1]
  exact R.out4a.hiso

/-- The new number of live nodes is `m - nTot + kNew` (`RefGraftPhase4aOut.hm'_eq`). -/
lemma m'_eq : R.out4a.m' = R.d.h.mLive - R.d.nTot + R.out3b.kNew := by
  rw [R.out4a.hm'_eq, R.hp.rep.mLive_eq]

/-- The header after the graft is the header with the words `7`, `8` and `32` set. -/
lemma hdr'_toList : R.hdr'.toList =
    ((R.d.h.toList.set 7 R.out4a.m').set 8 R.rootG).set 32 R.nFree' := rfl

/-- The marks of `inF` are zero outside the slots of `W` and `EV`: they mark the explored nodes,
which lie in `W` or in `EV` (`RefGraftPre.EV_mem`). -/
lemma inF_zero : ∀ s < R.d.h.cap, s ∉ (R.d.W ++ R.d.EV).map R.d.nid → R.d.inF.getD s 0 = 0 := by
  intro s hs hn
  rw [R.hp.inF_eq s hs]
  refine ite_eq_right_iff.mpr ?_
  rintro ⟨x, hx, rfl⟩
  exfalso
  apply hn
  rw [List.map_append, List.mem_append]
  by_cases hW : x ∈ R.d.W
  · exact Or.inl (List.mem_map_of_mem hW)
  · refine Or.inr (List.mem_map_of_mem ((R.hp.EV_mem x).mpr ?_))
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, fun h => hW (List.mem_toFinset.mp h)⟩)

/-- The marks of the blockages are zero outside the slots of `BV` (`RefGraftPhase1Out`). -/
lemma inBlk_zero : ∀ s < R.d.h.cap, s ∉ R.d.BV.map R.d.nid → R.p1.inBlk.getD s 0 = 0 := by
  intro s hs hn
  refine R.p1.hinBlk_zero s hs fun bIdx hb he => hn ?_
  rw [← R.hp.blk_take, ← he]
  have hl := R.hblk_len
  have hb' : bIdx < (R.d.blkL.take R.d.BV.length).length := by rw [List.length_take]; wr_omega
  have hm := List.getElem_mem hb'
  rw [List.getElem_take] at hm
  rwa [List.getD_eq_getElem _ _ (by wr_omega)]

/-! ## The clear of `mapV` -/

/-- Each vertex of a bag of `Ds` is listed in the row of its node in the local arrays. -/
lemma ds_row_mem : ∀ r (hr : r < R.d.ms), ∀ v ∈ R.d.Ds.bag ⟨r, hr⟩,
    ∃ j < R.lBL.getD r 0, (flatRow R.lBag (dynBagCap R.d.k) r).getD j 0 = v := by
  intro r hr v hv
  obtain ⟨-, hBL, hT, -⟩ := R.dx_spec.2.2.2.2.2.2.1 ⟨r, hr⟩
  obtain ⟨c1, c2, -⟩ := R.hp.ds_in.2.2.2.2.2.2 ⟨r, hr⟩
  have hcard : R.lBL.getD r 0 = (R.d.Ds.bag ⟨r, hr⟩).card := hBL.trans c2
  obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hv)
  rw [Finset.length_sort] at hj
  refine ⟨j, by wr_omega, ?_⟩
  have hlen : ((flatRow R.lBag (dynBagCap R.d.k) r).take (R.lBL.getD r 0)).length =
      R.lBL.getD r 0 := by
    rw [hT, Finset.length_sort, hcard]
  conv_lhs => rw [← List.take_append_drop (R.lBL.getD r 0) (flatRow R.lBag (dynBagCap R.d.k) r)]
  rw [List.getD_append _ _ _ _ (by wr_omega), hT, List.getD_eq_getElem _ _ (by
    rw [Finset.length_sort]; exact hj)]
  exact hjv

/-- **The clear of `mapV`.** After phase 3, `mapV` is zero on `X` and keeps the numbers of the
vertices of phase 1 elsewhere (`RefGraftRun.bfs_spec`, `refGraftMod_clearMapVS_getD`). The
numbered vertices are the first `numV` entries of `vOf` (`RefGraftPhase1Out.hmapV_inv`), so
clearing them gives the zero array again. -/
theorem mapV_clear :
    clearMarksModel (R.p1.vOf.take R.p1.numV) R.d3.mapV2 = List.replicate R.d.n 0 := by
  obtain ⟨-, -, -, hmL, -, -, hout⟩ := R.bfs_spec
  have hlen : R.d3.mapV2.length = R.d.n := by
    unfold RefGraftPhase3In.mapV2; rw [refGraftClearMapVSModel_length, hmL]
  suffices key : ∀ v < R.d3.mapV2.length, R.d3.mapV2.getD v 0 ≠ 0 →
      v ∈ R.p1.vOf.take R.p1.numV by
    have h := clearMarksModel_eq_replicate_zero key
    rwa [hlen] at h
  intro v hv hne
  rw [hlen] at hv
  have hg := refGraftMod_clearMapVS_getD (dynBagCap R.d.k) R.lBL R.lBag R.d.ms
    R.d3.bfs.2.2.2 v (by rw [hmL]; exact hv)
  change (refGraftClearMapVSModel (dynBagCap R.d.k) R.lBL R.lBag R.d.ms
    R.d3.bfs.2.2.2).getD v 0 ≠ 0 at hne
  rw [hg] at hne
  split_ifs at hne with hc
  · exact absurd rfl hne
  · by_cases hX : v ∈ R.d.X
    · exfalso
      obtain ⟨r, hvr⟩ := R.hp.ds_td.2.1 v hX
      exact hc ⟨r.1, r.2, R.ds_row_mem r.1 r.2 v hvr⟩
    · rw [hout v hv hX] at hne
      obtain ⟨h1, h2⟩ := R.p1.hmapV_inv v hv (Nat.pos_of_ne_zero hne)
      rw [← h2, ← refGraftP1_getD_take h1]
      have hlt : R.p1.mapV.getD v 0 - 1 < (R.p1.vOf.take R.p1.numV).length := by
        rw [List.length_take]
        have := R.p1.hvOf_len
        have := R.p1.hnumV_le
        wr_omega
      rw [List.getD_eq_getElem _ _ hlt]
      exact List.getElem_mem hlt

end RefGraftRun

end MinorDecomp.Dyn
