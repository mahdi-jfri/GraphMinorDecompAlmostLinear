module

public import MinorDecomp.Dyn.WramRefineGraftModChain3
public import MinorDecomp.Dyn.WramRefineGraftBridge4aSpec
public import MinorDecomp.Dyn.WramRefineGraftBridge4bSpec

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# The local decomposition and the bridges of phase 4 (`WramRefineGraftModChain4`)

After phase 3 the local arrays hold a decomposition of the new part of the tree
(`refGraft_phase3b_spec`). This file names it (`RefGraftRun.out3b`), and then the outputs of the
two bridges of phase 4 of rs9: the installation of the new nodes in the active arrays
(`refGraft_phase4a_spec`, `RefGraftRun.out4a`) and the fix of the auxiliary arrays
(`refGraft_phase4b_spec`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open RootedTD
open scoped Classical

/-- `⌈log₂ k⌉ ≤ 2 k`. -/
lemma refGraftMod_ceilLog2_le (k : ℕ) : LTree.ceilLog2 k ≤ 2 * k := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; simp [LTree.ceilLog2]
  · exact le_trans (Nat.lt_two_pow_self).le (refGraftMod_two_pow_ceilLog2_le h)

namespace RefGraftRun

variable {ws : ℕ} (R : RefGraftRun ws)

/-! ## The local decomposition -/

/-- The trees of the units keep the children of the local arrays at most `localCap`
(`refGraftBuildCompTreesModel_lr_le`). -/
lemma p2b_lr : ∀ u < R.d.localCap,
    R.p2b.locLeft.getD u R.d.localCap ≤ R.d.localCap ∧
    R.p2b.locRight.getD u R.d.localCap ≤ R.d.localCap := by
  have hl0 : R.d2.os0.2.1.2.1.length = R.d.localCap := List.length_replicate
  have hr0 : R.d2.os0.2.1.2.2.1.length = R.d.localCap := List.length_replicate
  have hle0 : ∀ u < R.d.localCap, R.d2.os0.2.1.2.1.getD u R.d.localCap ≤ R.d.localCap ∧
      R.d2.os0.2.1.2.2.1.getD u R.d.localCap ≤ R.d.localCap := fun u _ => by
    change (List.replicate R.d.localCap R.d.localCap).getD u R.d.localCap ≤ R.d.localCap ∧
      (List.replicate R.d.localCap R.d.localCap).getD u R.d.localCap ≤ R.d.localCap
    simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs
    simp
  have h := refGraftBuildCompTreesModel_lr_le (maxNodes := R.d.maxNodes) hl0 hr0 hle0
    (fun cid hcid => (R.p2b_spec.2.2.2.2.2.2.2.2 cid hcid).1) R.p1.numComps le_rfl
  obtain ⟨-, -, e3, e4, -⟩ := R.p2b_spec
  rw [e3, e4]
  exact h.2.2

/-- The type of the local decomposition of phase 3. -/
abbrev LocOut :=
  RefGraftLocalTDOut R.d.G (Finset.range R.d.n) R.d.D R.hAT R.hp.isBin R.d.W.toFinset R.hpref
    R.hne R.d.X R.hp.closure R.d.n (dynBagCap R.d.k) (dynEllAut R.d.k) R.d.h.cap R.d.nTot
    R.d.BV.length R.d.sBase R.d.localCap R.d.nid R.d.blkL R.d.Ds R.d.sPar R.d.sLeft R.d.sRight
    R.d.sBL R.d.sBag R.d.xPar R.d.xLeft R.d.xRight R.d.xBL R.d.xBag R.d.subBase R.hp.ds_in
    R.hp.ds_exp R.hp.mX_le R.hp.DX_isBinary R.p1 R.p3a

/-- **The local decomposition** (`refGraft_phase3b_spec`). Phase 3 leaves it in the local arrays
of `d3`: it has `mX + nCN + numComps` nodes, and its root is the root of `D_X`. -/
theorem p3bEx : ∃ out : R.LocOut,
    out.kNew = expandSubBase R.d.sBL R.d.ms R.d.ms + R.cn.nCN + R.p1.numComps ∧
    out.rootLoc.1 = R.DXe.tree.root.1 ∧
    out.locPar = R.d3.stF.locPar ∧ out.locLeft = R.d3.stF.locLeft ∧
    out.locRight = R.d3.stF.locRight ∧ out.locBL = R.d3.stF.locBL ∧
    out.locBag = R.d3.stF.locBag := by
  obtain ⟨hpL, hlL, hrL, hbL, hbfL, hnode, -, hhi⟩ := R.dx_spec
  obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := R.sizes3
  have hC := refGraftMod_ceilLog2_le R.p1.numComps
  have h := refGraft_phase3b_spec (st0 := R.d3.st0) R.hAT R.hp.isBin R.hpref R.hne R.hp.closure
    R.hinj R.hblk_len R.hblk_nd R.hblk_mem R.hp.ds_in R.hp.ds_exp R.hp.mX_le R.hp.DX_isBinary
    R.p1 R.cn R.p2b
    (fun e he => R.p2b_lr _ (by have := R.hS_base3; have := R.sizes3.2.2.1; wr_omega))
    R.p3a R.hS_base3 rfl rfl
    (by change _ ≤ (R.s 41).length; rw [R.sL 41]; wr_omega)
    (by change _ ≤ (R.s 42).length; rw [R.sL 42]; wr_omega)
    (by change _ ≤ (R.s 43).length; rw [R.sL 43]; wr_omega)
    (by change _ ≤ (List.replicate R.d.bufLen 0).length; rw [List.length_replicate]; wr_omega)
    (by change _ ≤ (R.s 45).length; rw [R.sL 45]; wr_omega)
    hpL hlL hrL hbL hbfL
    (fun u => by
      have hu := hnode u
      dsimp only
      refine ⟨?_, hu.2⟩
      have hu1 := hu.1
      cases hpu : (expandedTD R.hp.ds_in R.hp.ds_exp R.hp.mX_le).tree.parent u <;>
        simp only [hpu, DXe] at hu1 ⊢ <;> exact hu1)
    hhi
  obtain ⟨out, h1, h2, h3, h4, h5, h6, h7⟩ := h
  rw [R.p3a_spec.2.1, R.p3a_spec.2.2.2.1, R.p3a_spec.2.2.1] at h3 h4 h5 h6 h7
  exact ⟨out, h1, h2, h3, h4, h5, h6, h7⟩

/-- The local decomposition of phase 3. -/
noncomputable def out3b : R.LocOut := R.p3bEx.choose

/-- The facts of `out3b`. -/
lemma out3b_spec :
    R.out3b.kNew = expandSubBase R.d.sBL R.d.ms R.d.ms + R.cn.nCN + R.p1.numComps ∧
    R.out3b.rootLoc.1 = R.DXe.tree.root.1 ∧
    R.out3b.locPar = R.d3.stF.locPar ∧ R.out3b.locLeft = R.d3.stF.locLeft ∧
    R.out3b.locRight = R.d3.stF.locRight ∧ R.out3b.locBL = R.d3.stF.locBL ∧
    R.out3b.locBag = R.d3.stF.locBag :=
  R.p3bEx.choose_spec

/-! ## The installation of the new nodes -/

/-- The slots of the new nodes: the top `kNew` entries of the free stack. -/
noncomputable def allocIds : List ℕ :=
  (R.d.a.freeStack.drop (R.d.h.nFree - R.out3b.kNew)).take R.out3b.kNew

/-- The parents of the new nodes, as slots. -/
noncomputable def nPar : List ℕ := (List.range R.out3b.kNew).map fun i =>
  refGraftRemapOne R.out3b.kNew R.d.localCap R.d.sBase R.d.h.cap R.allocIds R.d.blkL
    (R.out3b.locPar.getD i 0)

/-- The left children of the new nodes, as slots. -/
noncomputable def nLeft : List ℕ := (List.range R.out3b.kNew).map fun i =>
  refGraftRemapOne R.out3b.kNew R.d.localCap R.d.sBase R.d.h.cap R.allocIds R.d.blkL
    (R.out3b.locLeft.getD i 0)

/-- The right children of the new nodes, as slots. -/
noncomputable def nRight : List ℕ := (List.range R.out3b.kNew).map fun i =>
  refGraftRemapOne R.out3b.kNew R.d.localCap R.d.sBase R.d.h.cap R.allocIds R.d.blkL
    (R.out3b.locRight.getD i 0)

/-- The arrays after the new nodes are written. -/
noncomputable def g1 : TdGeomArrays :=
  installNodesModel (dynBagCap R.d.k) R.allocIds R.nPar R.nLeft R.nRight
    (R.out3b.locBL.take R.out3b.kNew) (R.out3b.locBag.take (R.out3b.kNew * dynBagCap R.d.k))
    (List.replicate (R.out3b.kNew * (dynBagCap R.d.k * dynBagCap R.d.k)) 0) R.d.a.toGeom
    R.out3b.kNew

/-- The new parents of the blockages, as slots. -/
noncomputable def appNewPar : List ℕ := (List.range R.d.BV.length).map fun bIdx =>
  R.allocIds.getD (R.out3b.locPar.getD (R.d.sBase + bIdx) 0) 0

/-- The parents after the blockages are hung below the new nodes. -/
noncomputable def par2 : List ℕ :=
  reattachAppsModel (R.d.blkL.take R.d.BV.length) R.appNewPar R.g1.parList R.d.BV.length

/-- The arrays after the explored nodes are retired. -/
noncomputable def ret : List ℕ × List ℕ × List ℕ × List ℕ × List ℕ :=
  refGraftRetireExpModel (R.d.h.nFree - R.out3b.kNew) R.d.h.cap R.p1.expOrd R.d.nTot
    (R.g1.blList, R.par2, R.g1.leftList, R.g1.rightList, R.d.a.freeStack)

/-- The arrays of the tree after phase 4a. -/
noncomputable def g2 : TdGeomArrays :=
  ⟨R.ret.2.1, R.ret.2.2.1, R.ret.2.2.2.1, R.ret.1, R.g1.bagFlat, R.g1.edgesFlat⟩

/-- The free stack after phase 4a. -/
noncomputable def free2 : List ℕ := R.ret.2.2.2.2

/-- The number of free slots after phase 4a. -/
noncomputable def nFree' : ℕ := R.d.h.nFree - R.out3b.kNew + R.d.nTot

/-- The slot of the new root. -/
noncomputable def rootG : ℕ := R.allocIds.getD R.out3b.rootLoc.1 0

/-- The free slots have room for the new nodes (`RefGraftPre.room`). -/
lemma kNew_le_nFree : R.out3b.kNew ≤ R.d.h.nFree := by
  have h1 := R.out3b_spec.1
  have hroom := R.hp.room
  have hsum := R.hactive.2.2.2.2.1
  have hcn := R.cn.hnCN_le
  obtain ⟨-, -, -, hnV, -, hnC⟩ := R.p1_lens
  have hP := R.size_prods
  have hmx := R.hp.mX_eq
  have e : (2 * dynBagCap R.d.k + 2) * (R.d.W.length + R.d.EV.length) =
      2 * (R.d.nReach * dynBagCap R.d.k) + 2 * R.d.nReach := by
    unfold RefGraftIn.nReach; ring
  have hTB : R.d.nTot * dynBagCap R.d.k ≤ R.d.nReach * dynBagCap R.d.k :=
    Nat.mul_le_mul_right _ hP.2.2.2.2.1
  wr_omega

/-- The type of the output of phase 4a. -/
abbrev P4aOut :=
  RefGraftPhase4aOut R.d.G (Finset.range R.d.n) R.d.D R.hAT R.hp.isBin R.d.W.toFinset R.hpref
    R.hne R.d.X R.hp.closure R.d.n (dynBagCap R.d.k) (dynEllAut R.d.k) R.d.h.cap R.d.h.mLive
    R.d.h.root R.d.h.nFree R.d.nTot R.d.BV.length R.d.sBase R.d.localCap R.d.nid R.d.blkL R.d.Ds
    R.d.sPar R.d.sLeft R.d.sRight R.d.sBL R.d.sBag R.d.xPar R.d.xLeft R.d.xRight R.d.xBL R.d.xBag
    R.d.subBase R.hp.ds_in R.hp.ds_exp R.hp.mX_le R.hp.DX_isBinary R.p1 R.p3a R.out3b R.g2
    R.d.a.height R.free2 R.nFree' R.rootG

/-- **The installation of the new nodes** (`refGraft_phase4a_spec`): the facts that the
composite of the installation asks for, and the output of phase 4a. -/
theorem p4a_spec :
    (∀ i < R.out3b.kNew,
      (let x := R.out3b.locPar.getD i 0
       x = R.d.localCap ∨ x < R.out3b.kNew ∨ (R.d.sBase ≤ x ∧ x - R.d.sBase < R.d.blkL.length)) ∧
      (let x := R.out3b.locLeft.getD i 0
       x = R.d.localCap ∨ x < R.out3b.kNew ∨ (R.d.sBase ≤ x ∧ x - R.d.sBase < R.d.blkL.length)) ∧
      (let x := R.out3b.locRight.getD i 0
       x = R.d.localCap ∨ x < R.out3b.kNew ∨
        (R.d.sBase ≤ x ∧ x - R.d.sBase < R.d.blkL.length))) ∧
    (∀ bIdx < R.d.BV.length, R.out3b.locPar.getD (R.d.sBase + bIdx) 0 < R.out3b.kNew) ∧
    (∀ i (hi : i < R.allocIds.length), R.allocIds[i]'hi < R.d.h.cap) ∧
    (∀ i (hi : i < (R.d.blkL.take R.d.BV.length).length),
      (R.d.blkL.take R.d.BV.length)[i]'hi < R.d.h.cap) ∧
    (R.d.nTot ≤ R.p1.expOrd.length ∧ R.d.h.nFree - R.out3b.kNew + R.d.nTot ≤ R.d.h.cap ∧
      ∀ i < R.d.nTot, R.p1.expOrd.getD i 0 < R.d.h.cap) ∧
    Nonempty R.P4aOut :=
  refGraft_phase4a_spec R.hAT R.hp.isBin R.hpref R.hne R.hp.closure R.hactive R.hlr
    R.hblk_len R.hblk_nd R.hblk_mem R.hp.ds_in R.hp.ds_exp R.hp.mX_le R.hp.DX_isBinary R.p1
    R.p3a R.out3b rfl R.kNew_le_nFree

/-- The output of phase 4a. -/
noncomputable def out4a : R.P4aOut := Classical.choice R.p4a_spec.2.2.2.2.2

end RefGraftRun

end MinorDecomp.Dyn
