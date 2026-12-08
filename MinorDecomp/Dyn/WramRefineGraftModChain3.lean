module

public import MinorDecomp.Dyn.WramRefineGraftModChain2
public import MinorDecomp.Dyn.WramRefineGraftPhase3
public import MinorDecomp.Dyn.WramRefineGraftBridge3b
public import MinorDecomp.Dyn.WramRefineGraftBridge3c
public import MinorDecomp.Dyn.WramRefineGraftBridge3k

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# The bridge chain of phase 3 of a graft run (`WramRefineGraftModChain3`)

Phase 3 copies `D_X` into the local arrays, searches `Ds` from its root, finds a leaf of `D_X`
for each unit, and builds the weighted trees that hang the units below their leaves. This file
builds the input `RefGraftRun.d3` of `refGraftPhase3` from the outputs of phases 1 and 2, and
proves its facts (`RefGraftRun.valid3`).

The facts of the copy, of the search and of the leaves come from the bridges of rs9
(`refGraft_dx_copy_spec`, `refGraft_bfsS_spec`, `refGraft_phase3a_spec`). The builder of the
weighted trees also asks that each unit weighs at least `1` and at most the number of slots: a
weight is the height of a node of `D` (`refGraftMod_height_le_card`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open RootedTD
open scoped Classical

/-- The height of a node is at most the number of nodes. The subtree of a node has at least
as many nodes as its height. -/
lemma refGraftMod_height_le_card {V : Type*} [Fintype V] [DecidableEq V]
    (D : RootedTD V) (t : V) : D.tree.height t ≤ Fintype.card V := by
  suffices h : ∀ n : ℕ, ∀ u : V, D.tree.height u ≤ n →
      D.tree.height u ≤ (D.tree.subtree u).card from
    le_trans (h (D.tree.height t) t le_rfl) (Finset.card_le_univ _)
  intro n
  induction n with
  | zero => intro u hu; have := D.tree.one_le_height u; wr_omega
  | succ n ih =>
    intro u hu
    by_cases hch : (D.tree.children u).Nonempty
    · rw [D.tree.height_eq_succ_sup_children hch] at hu ⊢
      obtain ⟨c', hc', hmax⟩ := Finset.exists_mem_eq_sup (D.tree.children u) hch D.tree.height
      rw [hmax]
      have ihc := ih c' (by wr_omega)
      have hpc' := (D.tree.mem_children_iff).mp hc'
      have hsub : D.tree.subtree c' ⊆ (D.tree.subtree u).erase u := fun z hz =>
        Finset.mem_erase.mpr ⟨fun hzu => by
          have := D.tree.depth_le_of_ancestor ((D.tree.mem_subtree_iff).mp (hzu ▸ hz))
          have := D.tree.depth_eq_succ_of_parent hpc'
          wr_omega,
          (D.tree.mem_subtree_iff).mpr (D.tree.ancestor_trans (D.tree.ancestor_of_parent hpc')
            ((D.tree.mem_subtree_iff).mp hz))⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (D.tree.self_mem_subtree u)] at hc
      have hpos := Finset.card_pos.mpr ⟨u, D.tree.self_mem_subtree u⟩
      wr_omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hch
      rw [D.tree.height_leaf hch]
      exact Finset.card_pos.mpr ⟨u, D.tree.self_mem_subtree u⟩

/-- `2 ^ ⌈log₂ k⌉ ≤ 2 k` for `k ≥ 1`. -/
lemma refGraftMod_two_pow_ceilLog2_le {k : ℕ} (hk : 1 ≤ k) : 2 ^ LTree.ceilLog2 k ≤ 2 * k := by
  unfold LTree.ceilLog2
  split_ifs with h
  · simp only [pow_zero]; wr_omega
  · have := Nat.pow_log_le_self 2 (show k - 1 ≠ 0 by wr_omega)
    rw [pow_succ]
    wr_omega

namespace RefGraftRun

variable {ws : ℕ} (R : RefGraftRun ws)

/-! ## The input of phase 3 -/

/-- The length of the table of `log₂`: room for `2 ^ ⌈log₂ k⌉` for every count `k` of units. -/
noncomputable def nLog : ℕ := 2 * R.p1.numComps + 2

/-- The input of phase 3. The local arrays are those of `p2b`, and `mapV` is that of `p1`. The
array of the items of the buckets is a buffer filled with zeros. -/
noncomputable def d3 : RefGraftPhase3In where
  mX := expandSubBase R.d.sBL R.d.ms R.d.ms
  capX := refExpandCap R.d.ms (dynEllAut R.d.k)
  localCap := R.d.localCap
  BX := dynEllAut R.d.k
  B := dynBagCap R.d.k
  ms := R.d.ms
  rootX := R.d.Ds.tree.root.1
  numComps := R.p1.numComps
  nLog := R.nLog
  nf0 := expandSubBase R.d.sBL R.d.ms R.d.ms + R.cn.nCN
  cap := R.d.h.cap
  xPar := R.d.xPar
  xLeft := R.d.xLeft
  xRight := R.d.xRight
  xBL := R.d.xBL
  xBag := R.d.xBag
  locPar0 := R.p2b.locPar
  locLeft0 := R.p2b.locLeft
  locRight0 := R.p2b.locRight
  locBL0 := R.p2b.locBL
  locBag0 := R.p2b.locBag
  queue0 := (R.s 33).take R.d.ms
  depS0 := (R.s 34).take R.d.ms
  mapV0 := R.p1.mapV
  ifaceLen := R.d2.rIf.1
  ifaceFlat := R.d2.rIf.2
  targetLeaf0 := (R.s 35).take R.p1.numComps
  leafHead0 := (R.s 36).take (expandSubBase R.d.sBL R.d.ms R.d.ms)
  leafNext0 := (R.s 37).take R.p1.numComps
  leafCount0 := (R.s 38).take (expandSubBase R.d.sBL R.d.ms R.d.ms)
  unitWeight := R.p2b.unitWeight
  unitRoot := R.p2b.unitRoot
  logTbl0 := (R.s 39).take R.nLog
  out3 := (R.s 40).take 3
  bCount0 := R.s 41
  bOff0 := R.s 42
  bCur0 := R.s 43
  bItems0 := List.replicate R.d.bufLen 0
  bRoots0 := R.s 45

/-- The sizes of phase 3 fit in a buffer and in the local arrays. -/
lemma sizes3 :
    2 * R.d.ms ≤ expandSubBase R.d.sBL R.d.ms R.d.ms ∧
    expandSubBase R.d.sBL R.d.ms R.d.ms ≤ R.d.localCap ∧
    expandSubBase R.d.sBL R.d.ms R.d.ms + R.cn.nCN + R.p1.numComps ≤ R.d.localCap ∧
    expandSubBase R.d.sBL R.d.ms R.d.ms ≤ R.d.bufLen ∧ R.nLog ≤ R.d.bufLen ∧
    2 * R.p1.numComps + 2 ≤ R.d.bufLen ∧ 1 ≤ R.d.localCap := by
  have h1 := expandSubBase_ge R.d.sBL R.d.ms R.d.ms
  have h2 := R.hS_base3
  have h3 : R.d.localCap = R.d.sBase + R.d.BV.length := rfl
  have h4 := R.hp.mX_eq
  have hbuf := R.bufLen_eq
  have hB := R.B_ge
  have z1 := R.sizes2.1
  have hn := R.nReach_pos
  have hsb : R.d.sBase = R.d.mX + 2 * R.d.maxNodes + R.d.nReach := rfl
  have hBB : 19 ≤ dynBagCap R.d.k * dynBagCap R.d.k :=
    le_trans hB (Nat.le_mul_self _)
  have hN : R.d.nReach ≤ R.d.nReach * (dynBagCap R.d.k * dynBagCap R.d.k) :=
    Nat.le_mul_of_pos_right _ (by wr_omega)
  unfold nLog
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩


/-! ## The copy of `D_X` -/

/-- The decomposition `D_X` that the arrays of `D_X` hold. -/
noncomputable abbrev DXe : RootedTD (Fin (expandSubBase R.d.sBL R.d.ms R.d.ms)) :=
  expandedTD R.hp.ds_in R.hp.ds_exp R.hp.mX_le

/-- The local parents after the copy of `D_X`. -/
noncomputable abbrev lPar : List ℕ := R.d3.dxMeta.1

/-- The local left children after the copy of `D_X`. -/
noncomputable abbrev lLeft : List ℕ := R.d3.dxMeta.2.1

/-- The local right children after the copy of `D_X`. -/
noncomputable abbrev lRight : List ℕ := R.d3.locRight1

/-- The local bag sizes after the copy of `D_X`. -/
noncomputable abbrev lBL : List ℕ := R.d3.dxMeta.2.2.2

/-- The local bags after the copy of `D_X`. -/
noncomputable abbrev lBag : List ℕ := R.d3.locBag1

/-- **The copy of `D_X`** (`refGraft_dx_copy_spec`). The local arrays below `mX` hold `D_X`, the
rows of the nodes of `Ds` hold their bags and their children, and the rows from `mX` on are
those of `p2b`. -/
theorem dx_spec :
    R.lPar.length = R.d.localCap ∧ R.lLeft.length = R.d.localCap ∧
    R.lRight.length = R.d.localCap ∧ R.lBL.length = R.d.localCap ∧
    R.lBag.length = R.d.localCap * (dynBagCap R.d.k) ∧
    (∀ u : Fin (expandSubBase R.d.sBL R.d.ms R.d.ms),
      (match R.DXe.tree.parent u with
        | none => R.lPar.getD u.1 R.d.localCap = R.d.localCap
        | some p => R.lPar.getD u.1 R.d.localCap = p.1) ∧
      (R.lLeft.getD u.1 R.d.localCap < R.d.localCap →
        ∃ c : Fin (expandSubBase R.d.sBL R.d.ms R.d.ms), c.1 = R.lLeft.getD u.1 R.d.localCap ∧
            R.DXe.tree.parent c = some u) ∧
      (R.lRight.getD u.1 R.d.localCap < R.d.localCap →
        ∃ c : Fin (expandSubBase R.d.sBL R.d.ms R.d.ms), c.1 = R.lRight.getD u.1 R.d.localCap ∧
            R.DXe.tree.parent c = some u) ∧
      (R.lLeft.getD u.1 R.d.localCap < R.d.localCap →
        R.lRight.getD u.1 R.d.localCap < R.d.localCap →
        R.lLeft.getD u.1 R.d.localCap ≠ R.lRight.getD u.1 R.d.localCap) ∧
      (∀ c : Fin (expandSubBase R.d.sBL R.d.ms R.d.ms), R.DXe.tree.parent c = some u →
        c.1 = R.lLeft.getD u.1 R.d.localCap ∨ c.1 = R.lRight.getD u.1 R.d.localCap) ∧
      R.lLeft.getD u.1 R.d.localCap ≤ R.d.localCap ∧
      R.lRight.getD u.1 R.d.localCap ≤ R.d.localCap ∧
      R.lBL.getD u.1 0 = (R.DXe.bag u).card ∧ (R.DXe.bag u).card ≤ (dynBagCap R.d.k) ∧
      flatRow R.lBag (dynBagCap R.d.k) u.1 = encodeBagRow (dynBagCap R.d.k) (R.DXe.bag u)) ∧
    (∀ r : Fin R.d.ms,
      R.lRight.getD r.1 R.d.localCap = expandSubBase R.d.sBL R.d.ms r.1 ∧
      R.lBL.getD r.1 0 = R.d.sBL.getD r.1 0 ∧
      (flatRow R.lBag (dynBagCap R.d.k) r.1).take (R.lBL.getD r.1 0) = (R.d.Ds.bag r).sort (· ≤ ·) ∧
      (R.lLeft.getD (R.d.ms + r.1) R.d.localCap < R.d.localCap →
        ∃ c : Fin R.d.ms, c.1 = R.lLeft.getD (R.d.ms + r.1) R.d.localCap ∧
          R.d.Ds.tree.parent c = some r) ∧
      (R.lRight.getD (R.d.ms + r.1) R.d.localCap < R.d.localCap →
        ∃ c : Fin R.d.ms, c.1 = R.lRight.getD (R.d.ms + r.1) R.d.localCap ∧
          R.d.Ds.tree.parent c = some r) ∧
      (R.lLeft.getD (R.d.ms + r.1) R.d.localCap < R.d.localCap →
        R.lRight.getD (R.d.ms + r.1) R.d.localCap < R.d.localCap →
        R.lLeft.getD (R.d.ms + r.1) R.d.localCap ≠ R.lRight.getD (R.d.ms + r.1) R.d.localCap) ∧
      (∀ c : Fin R.d.ms, R.d.Ds.tree.parent c = some r →
        c.1 = R.lLeft.getD (R.d.ms + r.1) R.d.localCap ∨
          c.1 = R.lRight.getD (R.d.ms + r.1) R.d.localCap)) ∧
    (∀ u < R.d.localCap, (expandSubBase R.d.sBL R.d.ms R.d.ms) ≤ u →
      R.lPar.getD u R.d.localCap = R.p2b.locPar.getD u R.d.localCap ∧
      R.lLeft.getD u R.d.localCap = R.p2b.locLeft.getD u R.d.localCap ∧
      R.lRight.getD u R.d.localCap = R.p2b.locRight.getD u R.d.localCap ∧
      R.lBL.getD u 0 = R.p2b.locBL.getD u 0 ∧
      flatRow R.lBag (dynBagCap R.d.k) u = flatRow R.p2b.locBag (dynBagCap R.d.k) u) := by
  have h := refGraft_dx_copy_spec (B := dynBagCap R.d.k) (localCap := R.d.localCap)
    (locPar0 := R.p2b.locPar) (locLeft0 := R.p2b.locLeft) (locRight0 := R.p2b.locRight)
    (locBL0 := R.p2b.locBL) (locBag0 := R.p2b.locBag) R.hp.ds_in R.hp.ds_exp R.hp.mX_le
    R.sizes3.2.1 (by unfold dynBagCap; wr_omega) R.p2b.hpar_len R.p2b.hleft_len
    R.p2b.hright_len R.p2b.hbl_len R.p2b.hbag_len
    (fun u hu => (R.p2b.hdx_untouched u hu).2.2.2.2)
  dsimp only at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨h1, h2, h3, h4, h5, fun u => ?_, h7, h8⟩
  have hu := h6 u
  refine ⟨?_, hu.2⟩
  have hu1 := hu.1
  cases hpu : (expandedTD R.hp.ds_in R.hp.ds_exp R.hp.mX_le).tree.parent u <;>
    simp only [hpu] at hu1 ⊢ <;> exact hu1

/-! ## The search of `Ds` -/

/-- The vertices of `X` are vertices of `G`. -/
lemma hXn : ∀ v ∈ R.d.X, v < R.d.n := fun _ hv =>
  Finset.mem_range.mp (R.hp.closure.1.2.1 hv)

/-- **The search of `Ds`** (`refGraft_bfsS_spec`). It reaches all `ms` nodes, gives their
depths, and marks each vertex of `X` with its top node in `Ds`. -/
theorem bfs_spec :
    RefGraftBfsSValid R.d3.bfsIn ∧ R.d3.bfs.1 = R.d.ms ∧ R.d3.bfs.2.2.1.length = R.d.ms ∧
    R.d3.bfs.2.2.2.length = R.d.n ∧
    (∀ r : Fin R.d.ms, R.d3.bfs.2.2.1.getD r.1 0 = R.d.Ds.tree.depth r) ∧
    (∀ v (hv : v ∈ R.d.X), R.d3.bfs.2.2.2.getD v 0 = (R.d.Ds.topNode R.hp.ds_td hv).1 + 1) ∧
    (∀ v < R.d.n, v ∉ R.d.X → R.d3.bfs.2.2.2.getD v 0 = R.p1.mapV.getD v 0) := by
  obtain ⟨h1, h2, h3, h4, h5, -, hr, -⟩ := R.dx_spec
  have hsz := R.sizes3
  have hbuf := R.bufLen_eq
  have hqL : R.d3.queue0.length = R.d.ms := R.take_len 33 _ (by wr_omega)
  have hdL : R.d3.depS0.length = R.d.ms := R.take_len 34 _ (by wr_omega)
  have hmv0 : ∀ v ∈ R.d.X, R.p1.mapV.getD v 0 = 0 := fun v hv => by
    by_contra hne
    have := (R.p1.hmapV_pos_iff v (R.hXn v hv)).mp (Nat.pos_of_ne_zero hne)
    exact (Finset.mem_sdiff.mp this).2 hv
  have hbag_r : ∀ r : Fin R.d.ms,
      R.lBL.getD r.1 0 = (R.d.Ds.bag r).card ∧ (R.d.Ds.bag r).card ≤ (dynBagCap R.d.k) ∧
      (flatRow R.lBag (dynBagCap R.d.k) r.1).take (R.lBL.getD r.1 0) =
        (R.d.Ds.bag r).sort (· ≤ ·) :=
    fun r => by
      obtain ⟨-, a2, a3, -⟩ := hr r
      obtain ⟨c1, c2, -⟩ := R.hp.ds_in.2.2.2.2.2.2 r
      refine ⟨a2.trans c2, ?_, a3⟩
      unfold dynBagCap; wr_omega
  have h2ms : 2 * R.d.ms ≤ R.d.localCap := le_trans hsz.1 hsz.2.1
  exact refGraft_bfsS_spec (n := R.d.n) R.hp.ds_td h2ms h2 h3 h4 h5 hqL hdL
    R.p1.hmapV_len R.hXn hmv0 hbag_r (fun r => (hr r).2.2.2)

/-! ## The leaves of the units -/

/-- The target leaves and the lists of units of the leaves (`refGraft_phase3a_spec`). -/
noncomputable def p3aSub :=
  refGraft_phase3a_spec (n := R.d.n) (B := dynBagCap R.d.k) (BX := dynEllAut R.d.k)
    (localCap := R.d.localCap)
    (locRight := R.lRight) (locBL := R.lBL) (locBag := R.lBag) (ifaceLen := R.d2.rIf.1)
    (ifaceFlat := R.d2.rIf.2) (mapV := R.d3.bfs.2.2.2) (depS := R.d3.bfs.2.2.1)
    (targetLeaf0 := R.d3.targetLeaf0) (leafHead0 := R.d3.leafHead0)
    (leafNext0 := R.d3.leafNext0)
    (leafCount0 := List.replicate (expandSubBase R.d.sBL R.d.ms R.d.ms) 0)
    R.hAT R.hpref R.hne R.hp.closure R.hp.ds_td R.hp.ds_in R.hp.ds_exp R.hp.mX_le
    R.sizes3.2.1 (Nat.le_succ _) R.dx_spec.2.2.1 R.dx_spec.2.2.2.1
    R.dx_spec.2.2.2.2.1
    (fun r => ⟨(R.dx_spec.2.2.2.2.2.2.1 r).1, (R.dx_spec.2.2.2.2.2.2.1 r).2.1,
      (R.dx_spec.2.2.2.2.2.2.1 r).2.2.1⟩)
    R.hXn R.bfs_spec.2.2.2.1 R.bfs_spec.2.2.1
    R.bfs_spec.2.2.2.2.1 R.bfs_spec.2.2.2.2.2.1 R.p1 R.if2.1 R.if2.2.1 R.if2.2.2
    (R.take_len 35 _ R.buf2.1) (R.take_len 36 _ R.sizes3.2.2.2.1)
    (R.take_len 37 _ R.buf2.1) List.length_replicate
    (fun ell _ => by simp)

/-- The target leaves and the lists of units of the leaves. -/
noncomputable def p3a : RefGraftPhase3aOut R.d.G (Finset.range R.d.n) R.d.D R.d.W.toFinset R.d.X
    R.d.n (dynBagCap R.d.k) (dynEllAut R.d.k) R.d.h.cap R.d.nTot R.d.BV.length R.d.ms R.d.capS
    (refExpandCap R.d.ms (dynEllAut R.d.k)) R.d.nid R.d.blkL R.d.Ds R.d.sPar R.d.sLeft R.d.sRight
    R.d.sBL R.d.sBag R.d.xPar R.d.xLeft R.d.xRight R.d.xBL R.d.xBag R.d.subBase R.hp.ds_in
    R.hp.ds_exp R.hp.mX_le R.p1 :=
  R.p3aSub.1

/-- The lists of `p3a` are the models of `d3`, and each step of the search of the leaves has the
facts that it asks for. -/
lemma p3a_spec :
    R.p3a.targetLeaf = R.d3.tl ∧ R.p3a.leafHead = R.d3.grp.1 ∧
    R.p3a.leafNext = R.d3.grp.2.1 ∧ R.p3a.leafCount = R.d3.grp.2.2 ∧
    (∀ cid < R.p1.numComps,
      RefGraftFindOneLeafValid ⟨cid, R.d3.rootX, R.d3.B, R.d3.localCap, R.d3.numComps,
        R.d3.locRight1, R.d3.dxMeta.2.2.2, R.d3.locBag1, R.d3.ifaceLen, R.d3.ifaceFlat,
        R.d3.bfs.2.2.2, R.d3.bfs.2.2.1, R.d3.tlAt cid⟩) :=
  R.p3aSub.2

/-! ## The units in the weighted trees -/

/-- There are at most `cap` nodes, since `nid` maps them one to one below `cap`. -/
lemma m_le_cap : R.d.m ≤ R.d.h.cap := by
  have h := Fintype.card_le_of_injective
    (fun x : Fin R.d.m => (⟨R.d.nid x, R.hlt x⟩ : Fin R.d.h.cap))
    (fun a b hab => R.hinj (congrArg Fin.val hab))
  simpa using h

/-- Each unit weighs at least `1` and at most `cap`: its weight is the height of a node of `D`
(`RefGraftPhase2bOut.hweight_eq`). -/
lemma unit_weight : ∀ cid < R.p1.numComps,
    1 ≤ R.p2b.unitWeight.getD cid 0 ∧ R.p2b.unitWeight.getD cid 0 ≤ R.d.h.cap := by
  intro cid hcid
  rw [R.p2b.hweight_eq cid hcid]
  have hm := R.m_le_cap
  cases (R.p1.eUnit ⟨cid, hcid⟩).1 with
  | unblocked C =>
    have := refGraftMod_height_le_card R.d.D.toRootedTD (homeBag R.d.G (Finset.range R.d.n)
      R.d.D.toRootedTD R.d.W.toFinset R.d.X C)
    rw [Fintype.card_fin] at this
    exact ⟨R.d.D.tree.one_le_height _, le_trans this hm⟩
  | blocked b =>
    have := refGraftMod_height_le_card R.d.D.toRootedTD b
    rw [Fintype.card_fin] at this
    exact ⟨R.d.D.tree.one_le_height _, le_trans this hm⟩

/-- The root of the tree of each unit is a local slot: a node of a chain or the slot of a
blockage (`RefGraftPhase2bOut.hroot_unb`, `RefGraftPhase2bOut.hroot_blk`). -/
lemma unit_root : ∀ cid < R.p1.numComps, R.p2b.unitRoot.getD cid 0 < R.d.localCap := by
  intro cid hcid
  have hS := R.hS_base3
  have hlc : R.d.localCap = R.d.sBase + R.d.BV.length := rfl
  cases hU : (R.p1.eUnit ⟨cid, hcid⟩).1 with
  | unblocked C =>
    have hpos := R.cn.hunb_pos cid hcid C hU
    have hlt := R.cn.hchain_lt cid hcid (R.cn.compCount.getD cid 0 - 1) (by wr_omega)
    rw [(R.p2b.hroot_unb cid hcid C hU).1]
    wr_omega
  | blocked b =>
    have hb : R.p1.isUnb.getD cid 0 = 0 := by
      rcases R.p1.hisUnb_bool cid hcid with h1 | h0
      · obtain ⟨C, hC⟩ := (R.p1.hisUnb_iff cid hcid).mp h1
        rw [hU] at hC
        exact absurd hC (by simp)
      · exact h0
    obtain ⟨b', hb', hlt, hblk, -⟩ := (R.p1.hisUnb_zero_iff cid hcid).mp hb
    rw [hU] at hb'
    cases hb'
    rw [(R.p2b.hroot_blk cid hcid b hU _ hlt hblk).1]
    wr_omega

/-- The target leaf of each unit is a node of `D_X` (`RefGraftPhase3aOut.htgt_eq`). -/
lemma tl_lt : ∀ cid < R.p1.numComps,
    R.d3.tl.getD cid 0 < (expandSubBase R.d.sBL R.d.ms R.d.ms) := fun cid hcid => by
  rw [← R.p3a_spec.1, R.p3a.htgt_eq cid hcid]
  exact Fin.is_lt _

/-- The counts of the leaves add up to the number of units (`refGraftLeafCountSum_eq_numComps`). -/
lemma count_sum :
    refGraftLeafCountSum R.d3.grp.2.2 (expandSubBase R.d.sBL R.d.ms R.d.ms) = R.p1.numComps := by
  rw [← R.p3a_spec.2.2.2.1]
  exact refGraftLeafCountSum_eq_numComps
    (fun cid hcid => by rw [R.p3a_spec.1]; exact R.tl_lt cid hcid) R.p3a.hgroup_cnt

/-- The count of one leaf is at most the number of units. -/
lemma count_le : ∀ ell < (expandSubBase R.d.sBL R.d.ms R.d.ms),
    R.d3.grp.2.2.getD ell 0 ≤ R.p1.numComps := fun ell hell => by
  have h1 := refGraftLeafCountSum_mono R.d3.grp.2.2 (Nat.succ_le_of_lt hell)
  rw [refGraftLeafCountSum_succ, R.count_sum] at h1
  wr_omega

/-- A leaf with units is a leaf of `D_X` (`RefGraftPhase3aOut.hgroup_xsOf`,
`RefGraftPhase3aOut.hleafOf_spec`), so its left child is empty: the copy of `D_X` keeps a left
child only for a child in `D_X`. -/
lemma leaf_left : ∀ ell < (expandSubBase R.d.sBL R.d.ms R.d.ms), 0 < R.d3.grp.2.2.getD ell 0 →
    R.lLeft.getD ell R.d.localCap = R.d.localCap := fun ell hell hpos => by
  rw [← R.p3a_spec.2.2.2.1] at hpos
  obtain ⟨hmem, hleaf, -⟩ := R.p3a.hgroup_xsOf ell hell hpos
  have hch := (R.p3a.hleafOf_spec _ hmem).1
  rw [hleaf] at hch
  obtain ⟨-, hL, -, -, -, hLe, -⟩ := (R.dx_spec.2.2.2.2.2.1 ⟨ell, hell⟩)
  by_contra hne
  obtain ⟨c, -, hc⟩ := hL (lt_of_le_of_ne hLe hne)
  have : c ∈ R.DXe.tree.children ⟨ell, hell⟩ := (R.DXe.tree.mem_children_iff).mpr hc
  rw [hch] at this
  exact absurd this (Finset.notMem_empty _)

/-- The units in the list of a leaf are units (`RefGraftPhase3aOut.hgroup_walk`). -/
lemma walk_lt : ∀ ell < (expandSubBase R.d.sBL R.d.ms R.d.ms),
    ∀ cid ∈ refGraftWalkLeaf R.d3.grp.2.1 (R.d3.grp.1.getD ell 0)
    (R.d3.grp.2.2.getD ell 0), cid < R.p1.numComps := fun ell hell cid hcid => by
  rw [← R.p3a_spec.2.2.1, ← R.p3a_spec.2.1, ← R.p3a_spec.2.2.2.1, R.p3a.hgroup_walk ell hell]
    at hcid
  exact ((refGraftLeafComps_mem_iff _ _ _ _).mp hcid).1

/-! ## The facts that phase 3 asks for -/

/-- The word size, written out with the products that the bounds use. -/
lemma hws3 :
    64 * R.d.bufLen + 64 * (R.d.h.cap * ((dynBagCap R.d.k) * (dynBagCap R.d.k))) + 64 * R.d.h.cap +
      64 * (refExpandCap R.d.ms (dynEllAut R.d.k) * ((dynBagCap R.d.k) * (dynBagCap R.d.k))) +
      64 * refExpandCap R.d.ms (dynEllAut R.d.k) + 64 * (dynBagCap R.d.k * dynBagCap R.d.k) +
      64 < 2 ^ ws := by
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

/-- **The pre of the builder of the weighted trees holds.** -/
theorem treesValid : RefGraftBuildWeightedUValid ws R.d3.treesIn := by
  obtain ⟨hpL, hlL, hrL, hbL, hbfL, hnode, -, -⟩ := R.dx_spec
  obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := R.sizes3
  obtain ⟨b1, b2, b3, b4, b5, b6, b24⟩ := R.buf2
  have hW := R.hws3
  have hbuf := R.bufLen_eq
  have hcap1 : 1 ≤ R.d.h.cap := by have := R.hlt R.d.D.tree.root; wr_omega
  have hBB : (dynBagCap R.d.k) ≤ (dynBagCap R.d.k) * (dynBagCap R.d.k) := Nat.le_mul_self _
  have hcB : R.d.h.cap ≤ R.d.h.cap * ((dynBagCap R.d.k) * (dynBagCap R.d.k)) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos (R.B_pos) (R.B_pos))
  have hsum := R.count_sum
  have hlog : R.nLog = 2 * R.p1.numComps + 2 := rfl
  rw [RefGraftBuildWeightedUValid_def]
  refine ⟨hcap1, ?_, ?_, ?_, ?_, fun q hq => ?_, R.take_len 40 _ (by wr_omega), by
    change expandSubBase R.d.sBL R.d.ms R.d.ms ≤
      expandSubBase R.d.sBL R.d.ms R.d.ms + R.cn.nCN; wr_omega,
    ?_, hpL, hlL, hrL, hbL, hbfL,
    fun ell hell => ?_, fun x hx => ?_, fun ell hell hpos => ?_, ?_⟩
  · change R.d3.grp.1.length = (expandSubBase R.d.sBL R.d.ms R.d.ms)
    rw [← R.p3a_spec.2.1]; exact R.p3a.hhead_len
  · change R.d3.grp.2.2.length = (expandSubBase R.d.sBL R.d.ms R.d.ms)
    rw [← R.p3a_spec.2.2.2.1]; exact R.p3a.hcnt_len
  · change R.d3.grp.2.1.length = R.p2b.unitWeight.length
    rw [← R.p3a_spec.2.2.1, R.p3a.hnext_len, R.p2b.hweight_len]
  · change R.p2b.unitRoot.length = R.d3.grp.2.1.length
    rw [← R.p3a_spec.2.2.1, R.p3a.hnext_len, R.p2b.hroot_len]
  · change q < (refGraftLogTblList R.nLog).length at hq
    rw [refGraftLogTblList_length] at hq
    exact refGraftLogTblList_getD hq
  · change (expandSubBase R.d.sBL R.d.ms R.d.ms) + R.cn.nCN +
      refGraftLeafCountSum R.d3.grp.2.2 (expandSubBase R.d.sBL R.d.ms R.d.ms) ≤ R.d.localCap
    wr_omega
  · have h8 := (hnode ⟨ell, hell⟩).2.2.2.2.2.2.2
    exact h8.1.trans_le h8.2.1
  · change x ∈ List.replicate R.d.bufLen 0 at hx
    rw [(List.mem_replicate.mp hx).2]; exact hs7
  · change ell < expandSubBase R.d.sBL R.d.ms R.d.ms at hell
    change 0 < R.d3.grp.2.2.getD ell 0 at hpos
    have hk := R.count_le ell hell
    have hp2 := refGraftMod_two_pow_ceilLog2_le hpos
    have hC : LTree.ceilLog2 (R.d3.grp.2.2.getD ell 0) <
        2 ^ LTree.ceilLog2 (R.d3.grp.2.2.getD ell 0) := Nat.lt_two_pow_self
    change R.lLeft.getD ell R.d.localCap = R.d.localCap ∧
      2 ^ LTree.ceilLog2 (R.d3.grp.2.2.getD ell 0) ≤ (refGraftLogTblList R.nLog).length ∧
      LTree.ceilLog2 (R.d3.grp.2.2.getD ell 0) + 1 ≤ (R.s 41).length ∧
      LTree.ceilLog2 (R.d3.grp.2.2.getD ell 0) + 1 ≤ (R.s 42).length ∧
      LTree.ceilLog2 (R.d3.grp.2.2.getD ell 0) + 1 ≤ (R.s 43).length ∧
      R.d3.grp.2.2.getD ell 0 ≤ (List.replicate R.d.bufLen 0).length ∧
      LTree.ceilLog2 (R.d3.grp.2.2.getD ell 0) + 1 ≤ (R.s 45).length ∧
      (∀ cid ∈ refGraftWalkLeaf R.d3.grp.2.1 (R.d3.grp.1.getD ell 0)
          (R.d3.grp.2.2.getD ell 0),
        cid < R.d3.grp.2.1.length ∧ 1 ≤ R.p2b.unitWeight.getD cid 0 ∧
        R.p2b.unitWeight.getD cid 0 ≤ R.d.h.cap ∧ R.p2b.unitRoot.getD cid 0 < R.d.localCap) ∧
      3 * R.d.h.cap + 2 ^ LTree.ceilLog2 (R.d3.grp.2.2.getD ell 0) + 3 * R.d.localCap +
        R.d.localCap * dynBagCap R.d.k + (List.replicate R.d.bufLen 0).length +
        2 * R.d3.grp.2.2.getD ell 0 + dynBagCap R.d.k + 96 < 2 ^ ws
    rw [refGraftLogTblList_length, List.length_replicate, R.sL 41, R.sL 42, R.sL 43, R.sL 45,
      ← R.p3a_spec.2.2.1, R.p3a.hnext_len]
    refine ⟨R.leaf_left ell hell hpos, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
      by wr_omega, fun cid hcid => ?_, by wr_omega⟩
    rw [R.p3a_spec.2.2.1] at hcid
    have hc := R.walk_lt ell hell cid hcid
    exact ⟨hc, (R.unit_weight cid hc).1, (R.unit_weight cid hc).2, R.unit_root cid hc⟩
  · change (expandSubBase R.d.sBL R.d.ms R.d.ms) + R.d.localCap + R.d.h.cap + 32 < 2 ^ ws
    wr_omega

/-- The bag rows of the nodes of `Ds` in the local arrays: at most `B` entries, each a vertex
of `X`, so below the length of `mapV`. -/
lemma ds_rows : ∀ r < R.d.ms, R.lBL.getD r 0 ≤ dynBagCap R.d.k ∧
    ∀ j < R.lBL.getD r 0, (flatRow R.lBag (dynBagCap R.d.k) r).getD j 0 < R.d3.bfs.2.2.2.length :=
  fun r hr => by
  obtain ⟨-, hBL, hT, -⟩ := R.dx_spec.2.2.2.2.2.2.1 ⟨r, hr⟩
  obtain ⟨c1, c2, -⟩ := R.hp.ds_in.2.2.2.2.2.2 ⟨r, hr⟩
  have hcard : R.lBL.getD r 0 = (R.d.Ds.bag ⟨r, hr⟩).card := hBL.trans c2
  refine ⟨by rw [hcard]; unfold dynBagCap; wr_omega, fun j hj => ?_⟩
  have hlen : ((flatRow R.lBag (dynBagCap R.d.k) r).take (R.lBL.getD r 0)).length =
      R.lBL.getD r 0 := by
    rw [hT, Finset.length_sort, hcard]
  have e : (flatRow R.lBag (dynBagCap R.d.k) r).getD j 0 =
      ((R.d.Ds.bag ⟨r, hr⟩).sort (· ≤ ·)).getD j 0 := by
    conv_lhs => rw [← List.take_append_drop (R.lBL.getD r 0) (flatRow R.lBag (dynBagCap R.d.k) r)]
    rw [List.getD_append _ _ _ _ (by wr_omega), hT]
  have hmem : ((R.d.Ds.bag ⟨r, hr⟩).sort (· ≤ ·)).getD j 0 ∈ R.d.Ds.bag ⟨r, hr⟩ := by
    rw [List.getD_eq_getElem _ _ (by rw [Finset.length_sort]; wr_omega)]
    exact (Finset.mem_sort _).mp (List.getElem_mem _)
  rw [e, R.bfs_spec.2.2.2.1]
  exact R.hXn _ (R.hp.ds_td.1 _ hmem)

/-- The word size covers the arrays of phase 3. -/
lemma v3_word :
    refExpandCap R.d.ms (dynEllAut R.d.k) * dynEllAut R.d.k + R.d.localCap * dynBagCap R.d.k +
      R.p1.numComps * dynBagCap R.d.k + refExpandCap R.d.ms (dynEllAut R.d.k) +
      3 * R.d.localCap + R.p1.numComps + expandSubBase R.d.sBL R.d.ms R.d.ms + R.nLog +
      dynBagCap R.d.k + 64 < 2 ^ ws := by
  obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := R.sizes3
  obtain ⟨b1, b2, b3, b4, b5, b6, b24⟩ := R.buf2
  have hW := R.hws3
  have hBB : dynBagCap R.d.k ≤ dynBagCap R.d.k * dynBagCap R.d.k := Nat.le_mul_self _
  have hX : refExpandCap R.d.ms (dynEllAut R.d.k) * dynEllAut R.d.k ≤
      refExpandCap R.d.ms (dynEllAut R.d.k) * (dynBagCap R.d.k * dynBagCap R.d.k) :=
    Nat.mul_le_mul_left _ (le_trans (Nat.le_succ _) hBB)
  wr_omega

/-- **The pre of phase 3 holds.** -/
theorem valid3 : RefGraftPhase3Valid ws R.d3 := by
  obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := R.sizes3
  obtain ⟨b1, -⟩ := R.buf2
  have hx := R.hp.ds_exp
  have hmx := R.hp.mX_le
  rw [RefGraftPhase3Valid_def]
  have hms : R.d.ms ≤ R.d.localCap := by wr_omega
  refine ⟨hmx.trans_eq hx.1.symm, hmx.trans_eq hx.2.1.symm, hmx.trans_eq hx.2.2.1.symm,
    hmx.trans_eq hx.2.2.2.1.symm, hx.2.2.2.2.1, hmx, hs2, Nat.le_succ _, hms,
    R.p2b.hpar_len, R.p2b.hleft_len, R.p2b.hright_len, R.p2b.hbl_len, R.p2b.hbag_len,
    fun u hu => ?_, R.bfs_spec.1, R.take_len 35 _ b1, R.p3a_spec.2.2.2.2, R.ds_rows,
    R.take_len 36 _ hs4, R.take_len 37 _ b1, R.take_len 38 _ hs4, R.tl_lt,
    by change 2 ≤ R.nLog; unfold nLog; wr_omega, R.take_len 39 _ hs5, R.treesValid,
    R.count_sum.le, R.v3_word⟩
  have hrs := expandedTD_row_sort R.hp.ds_in R.hp.ds_exp R.hp.mX_le ⟨u, hu⟩
  exact hrs.1.trans_le hrs.2.1

end RefGraftRun

end MinorDecomp.Dyn
