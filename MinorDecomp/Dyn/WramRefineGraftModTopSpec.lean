module

public import MinorDecomp.Dyn.WramRefineGraftModTop

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Bridge

/-!
# The graft meets its spec (`refGraftComponents_meets`)

`refGraftComponentsRaw_meets` (`WramRefineGraftModTop`) runs `refGraftComponents` on a run `R`
and the content `ord0` of the order. This file turns it into `refGraftComponentsSpec`:

* the pre of the spec, with its scratch and its order as blocks, is the raw pre of some pair
  `(R, ord0)` with `R.d = d` (`refGraftComponents_pre_le`, from `refGraftMod_pre_ex`);
* the raw post gives the post of the spec, with the header `RefGraftRun.hdr'`, the arrays
  `RefGraftRun.arr'` and the decomposition of `RefGraftRun.out_spec`; the buffers of the scratch
  are blocks again (`refGraftComponents_post_le`);
* the costs of the five stages add up to a constant times `refGraftCost d`
  (`RefGraftRun.top_cost_le`, from the arithmetic of `refGraftMod_cost_arith`).

`refGraftComponents_meets` gives the cost `K * refGraftCost d` for an explicit `K` in the
constants of the stages.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

/-! ## The cost -/

set_option maxHeartbeats 400000 in
/-- **The arithmetic of the cost of the graft.** With `s = r + mX` and `P = (B + 1) (B² + 1)`,
the costs of the stages, with counts bounded as in a run, add up to at most a constant times
`s P + 1`. -/
lemma refGraftMod_cost_arith {B P s r mX nTot nBlk numV nEdges numComps ms kNew : ℕ}
    (K1 K2 K3 Kf Kg Ka : ℕ) (hs : s = r + mX) (hP : P = (B + 1) * (B * B + 1))
    (hT : nTot ≤ r) (hBl : nBlk ≤ r) (hr : 1 ≤ r) (hms : 2 * ms ≤ mX)
    (hV : numV ≤ nTot * B) (hE : nEdges ≤ nTot * (B * B)) (hC : numComps ≤ numV + nBlk)
    (hk : kNew ≤ mX + 2 * (r * B) + r) :
    K1 * (nTot * (B * B + 1) + nBlk * (B + 1) + 1) +
      K2 * (numComps + nEdges * (B + 1) + nBlk * (B * B + 1) + nTot * P +
        (mX + 3 * (r * B) + r + nBlk) * (B + 1) + 1) +
      K3 * ((mX + ms) * (B + 1) + numComps * (B * B + 1) + (2 * numComps + 2) + 1) +
      Kf * (4 * (s + 1) * (B * B + 1) + 1) +
      Kg * (kNew * (B * B + 1) + nBlk + nTot + 1) +
      Ka * (kNew * (B * B + 1) + nEdges * (B + 1) + 1) + 45 * numV + 2000 ≤
    (2 * K1 + 7 * K2 + 8 * K3 + 9 * Kf + 5 * Kg + 4 * Ka + 2045) * (s * P + 1) := by
  -- `P` is at least each of the factors that the costs multiply the counts by
  have hBB : B ≤ B * B := Nat.le_mul_self B
  have hP1 : B * B + 1 ≤ P := hP ▸ Nat.le_mul_of_pos_left _ (Nat.succ_pos B)
  have hP2 : B + 1 ≤ P := hP ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hP3 : (B + 1) * (B + 1) ≤ P := hP ▸ Nat.mul_le_mul_left _ (by wr_omega)
  have hP4 : B * B * (B + 1) ≤ P := by
    rw [hP, Nat.mul_comm (B * B)]
    exact Nat.mul_le_mul_left _ (by wr_omega)
  have hsP : 1 ≤ s * P := Nat.mul_le_mul (by wr_omega : 1 ≤ s) (by wr_omega : 1 ≤ P)
  -- each count is at most `s P`
  have hsB : s * B + s = s * (B + 1) := by ring
  have hs1 : s * (B + 1) ≤ s * P := Nat.mul_le_mul_left _ hP2
  have hrB : r * B ≤ s * B := Nat.mul_le_mul_right _ (by wr_omega)
  have hTB : nTot * B ≤ s * B := Nat.mul_le_mul_right _ (by wr_omega)
  have a1 : nTot * (B * B + 1) ≤ s * P := Nat.mul_le_mul (by wr_omega) hP1
  have a2 : nBlk * (B + 1) ≤ s * P := Nat.mul_le_mul (by wr_omega) hP2
  have a3 : nBlk * (B * B + 1) ≤ s * P := Nat.mul_le_mul (by wr_omega) hP1
  have a4 : nTot * P ≤ s * P := Nat.mul_le_mul_right _ (by wr_omega)
  have aV : numV ≤ s * P := by wr_omega
  have aC : numComps ≤ s * (B + 1) := by wr_omega
  have a5 : nEdges * (B + 1) ≤ s * P := calc
    nEdges * (B + 1) ≤ nTot * (B * B) * (B + 1) := Nat.mul_le_mul_right _ hE
    _ = nTot * (B * B * (B + 1)) := by ring
    _ ≤ s * P := Nat.mul_le_mul (by wr_omega) hP4
  have a6 : (mX + 3 * (r * B) + r + nBlk) * (B + 1) ≤ 3 * (s * P) := calc
    (mX + 3 * (r * B) + r + nBlk) * (B + 1) ≤ (3 * (s * (B + 1))) * (B + 1) :=
      Nat.mul_le_mul_right _ (by wr_omega)
    _ = 3 * (s * ((B + 1) * (B + 1))) := by ring
    _ ≤ 3 * (s * P) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hP3)
  have a7 : (mX + ms) * (B + 1) ≤ 2 * (s * P) := calc
    (mX + ms) * (B + 1) ≤ (2 * s) * (B + 1) := Nat.mul_le_mul_right _ (by wr_omega)
    _ = 2 * (s * (B + 1)) := by ring
    _ ≤ 2 * (s * P) := Nat.mul_le_mul_left _ hs1
  have a8 : numComps * (B * B + 1) ≤ s * P := calc
    numComps * (B * B + 1) ≤ (s * (B + 1)) * (B * B + 1) := Nat.mul_le_mul_right _ aC
    _ = s * P := by rw [hP, Nat.mul_assoc]
  have a9 : 4 * (s + 1) * (B * B + 1) ≤ 8 * (s * P) := calc
    4 * (s + 1) * (B * B + 1) ≤ (8 * s) * (B * B + 1) := Nat.mul_le_mul_right _ (by wr_omega)
    _ = 8 * (s * (B * B + 1)) := by ring
    _ ≤ 8 * (s * P) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hP1)
  have a10 : kNew * (B * B + 1) ≤ 3 * (s * P) := calc
    kNew * (B * B + 1) ≤ (3 * (s * (B + 1))) * (B * B + 1) := Nat.mul_le_mul_right _ (by wr_omega)
    _ = 3 * (s * ((B + 1) * (B * B + 1))) := by ring
    _ = 3 * (s * P) := by rw [hP]
  -- the cost of each stage
  have t1 : nTot * (B * B + 1) + nBlk * (B + 1) + 1 ≤ 2 * (s * P + 1) := by wr_omega
  have t2 : numComps + nEdges * (B + 1) + nBlk * (B * B + 1) + nTot * P +
      (mX + 3 * (r * B) + r + nBlk) * (B + 1) + 1 ≤ 7 * (s * P + 1) := by wr_omega
  have t3 : (mX + ms) * (B + 1) + numComps * (B * B + 1) + (2 * numComps + 2) + 1 ≤
      8 * (s * P + 1) := by wr_omega
  have t4 : 4 * (s + 1) * (B * B + 1) + 1 ≤ 9 * (s * P + 1) := by wr_omega
  have t5 : kNew * (B * B + 1) + nBlk + nTot + 1 ≤ 5 * (s * P + 1) := by wr_omega
  have t6 : kNew * (B * B + 1) + nEdges * (B + 1) + 1 ≤ 4 * (s * P + 1) := by wr_omega
  have m1 := Nat.mul_le_mul_left K1 t1
  have m2 := Nat.mul_le_mul_left K2 t2
  have m3 := Nat.mul_le_mul_left K3 t3
  have m4 := Nat.mul_le_mul_left Kf t4
  have m5 := Nat.mul_le_mul_left Kg t5
  have m6 := Nat.mul_le_mul_left Ka t6
  wr_linarith [m1, m2, m3, m4, m5, m6, aV, hsP]


/-- **The costs of the stages of a run** add up to at most a constant times `refGraftCost`. -/
lemma RefGraftRun.top_cost_le {ws : ℕ} (R : RefGraftRun ws) (K1 K2 K3 Kf Kg Ka : ℕ) :
    K1 * refGraftPhase1Cost R.d1 + K2 * refGraftPhase2Cost R.d2 +
        K3 * refGraftPhase3Cost R.d3 + Kf * (R.d.bufLen + 1) + Kg * R.cost4a +
        Ka * R.cost4b + 45 * R.p1.numV + 2000 ≤
      (2 * K1 + 7 * K2 + 8 * K3 + 9 * Kf + 5 * Kg + 4 * Ka + 2045) * refGraftCost R.d := by
  have e1 : refGraftPhase1Cost R.d1 = R.d.nTot * (dynBagCap R.d.k * dynBagCap R.d.k + 1) +
      R.d.BV.length * (dynBagCap R.d.k + 1) + 1 := rfl
  have e2 : refGraftPhase2Cost R.d2 = R.p1.numComps + R.p1.nEdges * (dynBagCap R.d.k + 1) +
      R.d.BV.length * (dynBagCap R.d.k * dynBagCap R.d.k + 1) + R.d.nTot *
        ((dynBagCap R.d.k + 1) * (dynBagCap R.d.k * dynBagCap R.d.k + 1)) +
      (R.d.localCap + R.d.maxNodes) * (dynBagCap R.d.k + 1) + 1 := rfl
  have e2' : R.d.localCap + R.d.maxNodes =
      R.d.mX + 3 * (R.d.nReach * dynBagCap R.d.k) + R.d.nReach + R.d.BV.length := by
    unfold RefGraftIn.localCap RefGraftIn.sBase RefGraftIn.maxNodes; wr_omega
  have e3 : refGraftPhase3Cost R.d3 = (expandSubBase R.d.sBL R.d.ms R.d.ms + R.d.ms) *
    (dynBagCap R.d.k + 1) +
      R.p1.numComps * (dynBagCap R.d.k * dynBagCap R.d.k + 1) + (2 * R.p1.numComps + 2) + 1 := rfl
  have e4 : R.d.bufLen = 4 * (R.d.nReach + R.d.mX + 1) *
    (dynBagCap R.d.k * dynBagCap R.d.k + 1) := rfl
  have e5 : R.cost4a = R.out3b.kNew *
    (dynBagCap R.d.k * dynBagCap R.d.k + 1) + R.d.BV.length + R.d.nTot + 1 := rfl
  have e6 : R.cost4b = R.out3b.kNew * (dynBagCap R.d.k * dynBagCap R.d.k + 1) + R.p1.nEdges *
    (dynBagCap R.d.k + 1) + 1 := rfl
  have e7 : refGraftCost R.d = (R.d.nReach + R.d.mX) * ((dynBagCap R.d.k + 1) *
    (dynBagCap R.d.k * dynBagCap R.d.k + 1)) + 1 := rfl
  rw [e1, e2, e2', e3, ← R.hp.mX_eq, e4, e5, e6, e7]
  have hms := R.sizes3.1
  rw [← R.hp.mX_eq] at hms
  exact refGraftMod_cost_arith K1 K2 K3 Kf Kg Ka rfl rfl R.nTot_le R.size_prods.2.2.2.2.2
    R.nReach_pos hms R.p1.hnumV_le R.p1.hnEdges_le R.p1.hnumComps_le R.kNew_le.1

/-! ## The pre -/

section Irr

attribute [local irreducible] refExpandCap


set_option maxHeartbeats 1000000 in
/-- **The pre of the graft is the raw pre of a run.** The order and the scratch are blocks in
the pre of `refGraftComponentsSpec`; their contents and the facts of the pre make a run `R` with
`R.d = d` (`refGraftMod_pre_ex`). -/
theorem refGraftComponents_pre_le {ws : ℕ} (d : RefGraftIn) (args : List ℕ) :
    (refGraftComponentsSpec ws).pre d args ≤
      ⨆ x : RefGraftRun ws × List ℕ, ⌜x.1.d = d⌝ * (refGraftComponentsRawSpec ws).pre x args := by
  dsimp only [refGraftComponentsSpec]
  refine iSup_le fun pCfgG =>
    iSup_le fun pPref =>
    iSup_le fun pExp =>
    iSup_le fun pBlk =>
    iSup_le fun pDXHdr =>
    iSup_le fun pActiveHdr =>
    iSup_le fun pOrderOut =>
    iSup_le fun pScr => ?_
  have e : refGraftScrWords d = 53 * d.bufLen + 11 * d.bufLen := by
    unfold refGraftScrWords RefGraftIn.bufLen; ring
  calc _ = ⌜args = [pCfgG, pPref, d.W.length, pExp, d.EV.length, pBlk, d.BV.length, pDXHdr,
          pActiveHdr, pOrderOut, pScr] ∧ RefGraftPre d ∧ pScr + refGraftWordNeed d < 2 ^ ws⌝ *
      (Assn.list pCfgG [d.pInX, d.pInF, d.pInBlk, d.pProfFlat, d.pMapV, d.pCompBuf] *
        Assn.list pPref (d.W.map d.nid) *
        Assn.list pExp d.expL *
        Assn.list pBlk d.blkL *
        Assn.list pDXHdr (refXHdrList d.rootX d.mX d.ms (dynEllAut d.k) d.hpX) *
        Assn.list (d.hpX) d.xPar *
        Assn.list (d.hpX + refExpandCap d.ms (dynEllAut d.k)) d.xLeft *
        Assn.list (d.hpX + refExpandCap d.ms (dynEllAut d.k) + refExpandCap d.ms
          (dynEllAut d.k)) d.xRight *
        Assn.list (d.hpX + refExpandCap d.ms (dynEllAut d.k) + refExpandCap d.ms
          (dynEllAut d.k) + refExpandCap d.ms (dynEllAut d.k)) d.xBL *
        Assn.list (d.hpX + refExpandCap d.ms (dynEllAut d.k) + refExpandCap d.ms
          (dynEllAut d.k) + refExpandCap d.ms (dynEllAut d.k) + refExpandCap d.ms
            (dynEllAut d.k)) d.xBag *
        Assn.list (d.hpX + refExpandCap d.ms (dynEllAut d.k) + refExpandCap d.ms
          (dynEllAut d.k) + refExpandCap d.ms (dynEllAut d.k) + refExpandCap d.ms
            (dynEllAut d.k) + refExpandCap d.ms (dynEllAut d.k) * dynEllAut d.k) d.subBase *
        Assn.list pActiveHdr d.h.toList *
        Assn.list d.h.pPar d.a.par *
        Assn.list d.h.pLeft d.a.left *
        Assn.list d.h.pRight d.a.right *
        Assn.list d.h.pBagLen d.a.bagLen *
        Assn.list d.h.pBag d.a.bag *
        Assn.list d.h.pEdges d.a.edges *
        Assn.list d.h.pDep d.a.dep *
        Assn.list d.h.pHeight d.a.height *
        Assn.list d.h.pTop d.a.top *
        Assn.list d.h.pFree d.a.freeStack *
        Assn.list d.pInX d.inX *
        Assn.list d.pInF d.inF *
        Assn.list d.pInBlk (List.replicate d.h.cap 0) *
        Assn.list d.pProfFlat d.profF *
        Assn.list d.pMapV (List.replicate d.n 0) *
        Assn.block d.pCompBuf d.h.cap *
        Assn.block pOrderOut d.h.cap * Assn.block pScr (53 * d.bufLen) *
        Assn.block (pScr + 53 * d.bufLen) (11 * d.bufLen)) := by
        rw [e, Assn.block_add]; ac_rfl
    _ ≤ _ := by
      rw [Assn.pure_mul_le]
      rintro ⟨hargs, hp, hws⟩
      refine refGraftMod_pre_ex hp (by wr_omega) fun ⟨R, ord0⟩ hx hl => ?_
      dsimp only at hx hl
      subst hx
      dsimp only [refGraftComponentsRawSpec]
      refine Assn.le_iSup_of pCfgG (Assn.le_iSup_of pPref (Assn.le_iSup_of pExp
        (Assn.le_iSup_of pBlk (Assn.le_iSup_of pDXHdr (Assn.le_iSup_of pActiveHdr
          (Assn.le_iSup_of pOrderOut (Assn.le_iSup_of pScr
            (Assn.le_pure_mul ⟨hargs, hws, hl⟩ ?_))))))))
      rw [refGraftScrBufs_53, R.hdrL_eq, R.xHdrL_eq]

/-! ## The post -/

/-- A list of length `k` and a list after it make a block. -/
lemma refGraftMod_list_join {p k N : ℕ} {a b : List ℕ} (ha : a.length = k)
    (h : k + b.length = N) : Assn.list p a * Assn.list (p + k) b ≤ Assn.block p N := by
  subst ha
  rw [← Assn.list_append]
  exact Assn.list_le_block (by rw [List.length_append]; exact h)

/-- The rest of a buffer after its first `k` words. -/
lemma RefGraftRun.drop_len {ws : ℕ} (R : RefGraftRun ws) (i : ℕ) {k : ℕ} (hk : k ≤ R.d.bufLen)
    (hi : i < 53 := by wr_omega) : k + ((R.s i).drop k).length = R.d.bufLen := by
  rw [List.length_drop, R.sL i hi]
  wr_omega

/-- The queue of Phase 1 fills buffer `0`. -/
lemma RefGraftRun.expOrd_len {ws : ℕ} (R : RefGraftRun ws) :
    R.p1.expOrd.length = R.d.bufLen := by
  rw [R.p1_eq.1, RefGraftPhase1In.expOrd_length]
  exact R.sL 0

/-- The vertices of Phase 1 fill buffer `1`. -/
lemma RefGraftRun.vOf_len {ws : ℕ} (R : RefGraftRun ws) : R.p1.vOf.length = R.d.bufLen := by
  rw [R.p1_eq.2.2.2.1, R.ids_facts.2.2.1]
  exact R.sL 1

/-- The first ends of the edges of Phase 1 fill buffer `2`. -/
lemma RefGraftRun.edgeU_len {ws : ℕ} (R : RefGraftRun ws) : R.p1.edgeU.length = R.d.bufLen := by
  rw [R.p1_eq.2.2.2.2.2.1, R.edges_facts.2.1]
  exact R.sL 2

/-- The second ends of the edges of Phase 1 fill buffer `3`. -/
lemma RefGraftRun.edgeV_len {ws : ℕ} (R : RefGraftRun ws) : R.p1.edgeV.length = R.d.bufLen := by
  rw [R.p1_eq.2.2.2.2.2.2.1, R.edges_facts.2.2.1]
  exact R.sL 3

set_option maxHeartbeats 1000000 in
/-- **The raw post of a run gives the post of the graft**, with the header `RefGraftRun.hdr'`,
the arrays `RefGraftRun.arr'`, the decomposition of `RefGraftRun.out_spec` and the order
`RefGraftRun.ordOut`. The buffers of the scratch are blocks again. -/
theorem refGraftComponents_post_le {ws : ℕ} (x : RefGraftRun ws × List ℕ) (args : List ℕ)
    (r : ℕ) :
    (refGraftComponentsRawSpec ws).post x args r ≤
      (refGraftComponentsSpec ws).post x.1.d args r := by
  obtain ⟨R, ord0⟩ := x
  dsimp only [refGraftComponentsRawSpec, refGraftComponentsSpec]
  refine iSup_le fun pCfgG =>
    iSup_le fun pPref =>
    iSup_le fun pExp =>
    iSup_le fun pBlk =>
    iSup_le fun pDXHdr =>
    iSup_le fun pActiveHdr =>
    iSup_le fun pOrderOut =>
    iSup_le fun pScr => ?_
  rw [Assn.pure_mul_le]
  rintro ⟨hargs, rfl, hord⟩
  obtain ⟨D', hD'⟩ := R.out_spec hord
  have hψ : args = [pCfgG, pPref, R.d.W.length, pExp, R.d.EV.length, pBlk, R.d.BV.length, pDXHdr,
          pActiveHdr, pOrderOut, pScr] ∧
        R.out3b.kNew ≤ R.d.h.cap ∧ (R.ordOut ord0).length = R.d.h.cap ∧
        RefGraftOut R.d R.hdr' (R.arr' ord0) D' R.out4a.nid'
          ((R.ordOut ord0).take R.out3b.kNew) ∧
        R.d.inF.length = R.d.h.cap ∧
        (∀ s < R.d.h.cap, s ∉ (R.d.W ++ R.d.EV).map R.d.nid → R.d.inF.getD s 0 = 0) ∧
        R.p1.inBlk.length = R.d.h.cap ∧
        (∀ s < R.d.h.cap, s ∉ R.d.BV.map R.d.nid → R.p1.inBlk.getD s 0 = 0) ∧
        R.d.xPar.length = R.d.xPar.length ∧ R.d.xLeft.length = R.d.xLeft.length ∧
        R.d.xRight.length = R.d.xRight.length ∧ R.d.xBL.length = R.d.xBL.length ∧
        R.d.xBag.length = R.d.xBag.length ∧ R.d.subBase.length = R.d.subBase.length := by
    refine ⟨hargs, ?_, R.ordOut_len hord, hD', R.hp.inF_len, R.inF_zero, R.p1.hinBlk_len,
      R.inBlk_zero, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have := R.kNew_le_nFree; have := R.hp.rep.free_sum; wr_omega
  obtain ⟨-, -, -, -, hcL, hcBL, -⟩ := R.buf2
  have hb4 : 4 ≤ R.d.bufLen := by have := R.bufLen_eq; wr_omega
  have h3L : 3 ≤ R.d.bufLen := by wr_omega
  have hBL : dynBagCap R.d.k ≤ R.d.bufLen := by
    have := R.bufLen_eq; have := Nat.le_mul_self (dynBagCap R.d.k); wr_omega
  have hG : (Assn.list (pScr) R.p1.expOrd *
        Assn.list (pScr + R.d.bufLen) R.p1.vOf *
        Assn.list (pScr + 2 * R.d.bufLen) R.p1.edgeU *
        Assn.list (pScr + 3 * R.d.bufLen) R.p1.edgeV *
        Assn.block (pScr + 4 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 5 * R.d.bufLen) R.d.bufLen *
        (Assn.block (pScr + 6 * R.d.bufLen) (dynBagCap R.d.k) *
        Assn.list (pScr + 6 * R.d.bufLen + dynBagCap R.d.k) ((R.s 6).drop (dynBagCap R.d.k))) *
        Assn.block (pScr + 7 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 8 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 9 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 10 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 11 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 12 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 13 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 14 * R.d.bufLen) R.d.bufLen *
        (Assn.list (pScr + 15 * R.d.bufLen) [R.d.nTot, R.p1.numV, R.p1.nEdges] *
        Assn.list (pScr + 15 * R.d.bufLen + 3) ((R.s 15).drop 3)) *
        Assn.block (pScr + 16 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 17 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 18 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 19 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 20 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 21 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 22 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 23 * R.d.bufLen) R.d.bufLen *
        (Assn.list (pScr + 24 * R.d.bufLen) R.out3b.locPar *
        Assn.list (pScr + 24 * R.d.bufLen + R.d.localCap) ((R.s 24).drop R.d.localCap)) *
        (Assn.list (pScr + 25 * R.d.bufLen) R.out3b.locLeft *
        Assn.list (pScr + 25 * R.d.bufLen + R.d.localCap) ((R.s 25).drop R.d.localCap)) *
        (Assn.list (pScr + 26 * R.d.bufLen) R.out3b.locRight *
        Assn.list (pScr + 26 * R.d.bufLen + R.d.localCap) ((R.s 26).drop R.d.localCap)) *
        (Assn.list (pScr + 27 * R.d.bufLen) R.out3b.locBL *
        Assn.list (pScr + 27 * R.d.bufLen + R.d.localCap) ((R.s 27).drop R.d.localCap)) *
        (Assn.list (pScr + 28 * R.d.bufLen) R.out3b.locBag *
        Assn.list (pScr + 28 * R.d.bufLen + R.d.localCap * dynBagCap R.d.k)
          ((R.s 28).drop (R.d.localCap * dynBagCap R.d.k))) *
        Assn.block (pScr + 29 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 30 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 31 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 32 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 33 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 34 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 35 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 36 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 37 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 38 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 39 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 40 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 41 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 42 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 43 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 44 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 45 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 46 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 47 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 48 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 49 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 50 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 51 * R.d.bufLen) R.d.bufLen *
        Assn.list (pScr + 52 * R.d.bufLen) (R.s 52)) ≤
      (Assn.block (pScr) R.d.bufLen *
        Assn.block (pScr + R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 2 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 3 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 4 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 5 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 6 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 7 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 8 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 9 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 10 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 11 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 12 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 13 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 14 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 15 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 16 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 17 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 18 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 19 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 20 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 21 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 22 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 23 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 24 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 25 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 26 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 27 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 28 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 29 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 30 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 31 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 32 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 33 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 34 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 35 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 36 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 37 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 38 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 39 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 40 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 41 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 42 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 43 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 44 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 45 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 46 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 47 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 48 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 49 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 50 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 51 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 52 * R.d.bufLen) R.d.bufLen) :=
    Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
            (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
              (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
                (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
                  (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
                    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
                      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
                        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
                          (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
                            (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
                              (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
                                (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
                                  (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
                                    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
                                      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
                                        (Assn.list_le_block R.expOrd_len)
      (Assn.list_le_block R.vOf_len))
      (Assn.list_le_block R.edgeU_len))
      (Assn.list_le_block R.edgeV_len))
      (le_rfl))
      (le_rfl))
      (refGraftMod_block_join (R.drop_len 6 hBL)))
      (le_rfl))
      (le_rfl))
      (le_rfl))
      (le_rfl))
      (le_rfl))
      (le_rfl))
      (le_rfl))
      (le_rfl))
      (refGraftMod_list_join rfl (R.drop_len 15 h3L)))
      (le_rfl))
      (le_rfl))
      (le_rfl))
      (le_rfl))
      (le_rfl))
      (le_rfl))
      (le_rfl))
      (le_rfl))
      (refGraftMod_list_join R.out3b.hpar_len (R.drop_len 24 hcL)))
      (refGraftMod_list_join R.out3b.hleft_len (R.drop_len 25 hcL)))
      (refGraftMod_list_join R.out3b.hright_len (R.drop_len 26 hcL)))
      (refGraftMod_list_join R.out3b.hbl_len (R.drop_len 27 hcL)))
      (refGraftMod_list_join R.out3b.hbag_len (R.drop_len 28 hcBL)))
      (le_rfl))
      (le_rfl))
      (le_rfl))
      (le_rfl))
      (le_rfl))
      (le_rfl))
      (le_rfl))
      (le_rfl))
      (le_rfl))
      (le_rfl))
      (le_rfl))
      (le_rfl))
      (le_rfl))
      (le_rfl))
      (le_rfl))
      (le_rfl))
      (le_rfl))
      (le_rfl))
      (le_rfl))
      (le_rfl))
      (le_rfl))
      (le_rfl))
      (le_rfl))
      (Assn.list_le_block (R.sL 52))
  have e : 53 * R.d.bufLen + 11 * R.d.bufLen = refGraftScrWords R.d := by
    unfold refGraftScrWords RefGraftIn.bufLen; ring
  have hle :
      Assn.list pCfgG [R.d.pInX, R.d.pInF, R.d.pInBlk, R.d.pProfFlat, R.d.pMapV, R.d.pCompBuf] *
      Assn.list pPref (R.d.W.map R.d.nid) *
      Assn.list pExp R.d.expL *
      Assn.list pBlk R.d.blkL *
      Assn.list pDXHdr R.xHdrL *
      Assn.list (R.d.hpX) R.d.xPar *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k)) R.d.xLeft *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
        (dynEllAut R.d.k)) R.d.xRight *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
        (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k)) R.d.xBL *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
        (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
          (dynEllAut R.d.k)) R.d.xBag *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
        (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
          (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) * dynEllAut R.d.k) R.d.subBase *
      Assn.list pActiveHdr R.hdr'.toList *
      RefGraftAuxActiveAssn R.d.h.pPar R.d.h.pLeft R.d.h.pRight R.d.h.pBagLen R.d.h.pBag
        R.d.h.pEdges R.d.h.pDep R.d.h.pHeight R.d.h.pTop (R.g3 ord0) R.dep1 (R.height1 ord0)
        (R.top1 ord0) *
      Assn.list R.d.h.pFree R.free2 *
      Assn.list R.d.pInX R.d.inX *
      Assn.list R.d.pInF R.d.inF *
      Assn.list R.d.pInBlk R.p1.inBlk *
      Assn.list R.d.pProfFlat R.d.profF *
      Assn.list R.d.pMapV (List.replicate R.d.n 0) *
      Assn.block R.d.pCompBuf R.d.h.cap *
      Assn.list pOrderOut (R.ordOut ord0) *
      (Assn.block (pScr) R.d.bufLen *
        Assn.block (pScr + R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 2 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 3 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 4 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 5 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 6 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 7 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 8 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 9 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 10 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 11 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 12 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 13 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 14 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 15 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 16 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 17 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 18 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 19 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 20 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 21 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 22 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 23 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 24 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 25 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 26 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 27 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 28 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 29 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 30 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 31 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 32 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 33 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 34 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 35 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 36 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 37 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 38 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 39 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 40 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 41 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 42 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 43 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 44 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 45 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 46 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 47 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 48 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 49 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 50 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 51 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 52 * R.d.bufLen) R.d.bufLen) *
      Assn.block (pScr + 53 * R.d.bufLen) (11 * R.d.bufLen) ≤
      Assn.list pCfgG [R.d.pInX, R.d.pInF, R.d.pInBlk, R.d.pProfFlat, R.d.pMapV, R.d.pCompBuf] *
      Assn.list pPref (R.d.W.map R.d.nid) *
      Assn.list pExp R.d.expL *
      Assn.list pBlk R.d.blkL *
      Assn.list pDXHdr (refXHdrList R.d.rootX R.d.mX R.d.ms (dynEllAut R.d.k) R.d.hpX) *
      Assn.list (R.d.hpX) R.d.xPar *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k)) R.d.xLeft *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
        (dynEllAut R.d.k)) R.d.xRight *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
        (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k)) R.d.xBL *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
        (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
          (dynEllAut R.d.k)) R.d.xBag *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
        (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
          (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) * dynEllAut R.d.k) R.d.subBase *
      Assn.list pActiveHdr R.hdr'.toList *
      Assn.list R.d.h.pPar (R.g3 ord0).parList *
      Assn.list R.d.h.pLeft (R.g3 ord0).leftList *
      Assn.list R.d.h.pRight (R.g3 ord0).rightList *
      Assn.list R.d.h.pBagLen (R.g3 ord0).blList *
      Assn.list R.d.h.pBag (R.g3 ord0).bagFlat *
      Assn.list R.d.h.pEdges (R.g3 ord0).edgesFlat *
      Assn.list R.d.h.pDep R.dep1 *
      Assn.list R.d.h.pHeight (R.height1 ord0) *
      Assn.list R.d.h.pTop (R.top1 ord0) *
      Assn.list R.d.h.pFree R.free2 *
      Assn.list R.d.pInX R.d.inX *
      Assn.list R.d.pInF R.d.inF *
      Assn.list R.d.pInBlk R.p1.inBlk *
      Assn.list R.d.pProfFlat R.d.profF *
      Assn.list R.d.pMapV (List.replicate R.d.n 0) *
      Assn.block R.d.pCompBuf R.d.h.cap *
      Assn.list pOrderOut (R.ordOut ord0) *
      Assn.block pScr (refGraftScrWords R.d) := by
    rw [refGraftScrBlocks_53, mul_assoc _ (Assn.block pScr (53 * R.d.bufLen)), ← Assn.block_add, e,
      RefGraftAuxActiveAssn_def, ← R.xHdrL_eq]
    exact le_of_eq (by ac_rfl)
  have key := Assn.le_pure_mul hψ (le_trans (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hG)
    le_rfl) hle)
  refine Assn.le_iSup_of pCfgG (Assn.le_iSup_of pPref (Assn.le_iSup_of pExp (Assn.le_iSup_of pBlk
    (Assn.le_iSup_of pDXHdr (Assn.le_iSup_of pActiveHdr (Assn.le_iSup_of pOrderOut
      (Assn.le_iSup_of pScr (Assn.le_iSup_of R.hdr' (Assn.le_iSup_of (R.arr' ord0)
        (Assn.le_iSup_of R.out4a.m' (Assn.le_iSup_of D' (Assn.le_iSup_of R.out4a.nid'
          (Assn.le_iSup_of (R.ordOut ord0) (Assn.le_iSup_of R.d.inF (Assn.le_iSup_of R.p1.inBlk
            (Assn.le_iSup_of R.d.xPar (Assn.le_iSup_of R.d.xLeft (Assn.le_iSup_of R.d.xRight
              (Assn.le_iSup_of R.d.xBL (Assn.le_iSup_of R.d.xBag (Assn.le_iSup_of R.d.subBase
                (?_))))))))))))))))))))))
  dsimp only [RefGraftRun.arr', DynTDArrays.ofRefGraft] at key ⊢
  simpa only [mul_assoc] using key

/-! ## The graft -/

set_option maxHeartbeats 1000000 in
/-- **`refGraftComponents` meets `refGraftComponentsSpec`**, for stages with the constants
`K1`, `K2`, `K3` (the three phases), `Kf` (the fill of stage 3), `Kg` and `Ka` (the two parts
of phase 4), with the cost `K * refGraftCost d` for the constant
`K = 2 K1 + 7 K2 + 8 K3 + 9 Kf + 5 Kg + 4 Ka + 2045`. -/
theorem refGraftComponents_meets {ws : ℕ} {prog : Program}
    {f st1P st2P st3P st4aP st4bP K1 K2 K3 Kf Kg Ka : ℕ}
    (hp : prog.procs[f]? = some (refGraftComponents st1P st2P st3P st4aP st4bP))
    (h1 : Meets ws prog st1P ((refGraftStage1Spec ws).withCost fun R _ =>
      K1 * refGraftPhase1Cost R.d1 + 200))
    (h2 : Meets ws prog st2P ((refGraftStage2Spec ws).withCost fun R _ =>
      K2 * refGraftPhase2Cost R.d2 + 300))
    (h3 : Meets ws prog st3P ((refGraftStage3Spec ws).withCost fun R _ =>
      K3 * refGraftPhase3Cost R.d3 + Kf * (R.d.bufLen + 1) + 250))
    (h4a : Meets ws prog st4aP ((refGraftStage4aSpec ws).withCost fun R _ =>
      Kg * R.cost4a + 150))
    (h4b : Meets ws prog st4bP ((refGraftStage4bSpec ws).withCost fun x _ =>
      Ka * x.1.cost4b + 45 * x.1.p1.numV + 200)) :
    Meets ws prog f ((refGraftComponentsSpec ws).withCost fun d _ =>
      (2 * K1 + 7 * K2 + 8 * K3 + 9 * Kf + 5 * Kg + 4 * Ka + 2045) * refGraftCost d) := by
  have hT : ∀ (x : RefGraftRun ws × List ℕ) (_ : List ℕ),
      K1 * refGraftPhase1Cost x.1.d1 + K2 * refGraftPhase2Cost x.1.d2 +
        K3 * refGraftPhase3Cost x.1.d3 + Kf * (x.1.d.bufLen + 1) + Kg * x.1.cost4a +
        Ka * x.1.cost4b + 45 * x.1.p1.numV + 2000 ≤
      (2 * K1 + 7 * K2 + 8 * K3 + 9 * Kf + 5 * Kg + 4 * Ka + 2045) * refGraftCost x.1.d :=
    fun x _ => RefGraftRun.top_cost_le x.1 K1 K2 K3 Kf Kg Ka
  have hraw := (refGraftComponentsRaw_meets hp h1 h2 h3 h4a h4b).withCost_mono hT
  exact refGraftMod_weaken_ex (S := refGraftComponentsRawSpec ws)
    (S' := refGraftComponentsSpec ws) (fun x => x.1.d)
    (T := fun d _ => (2 * K1 + 7 * K2 + 8 * K3 + 9 * Kf + 5 * Kg + 4 * Ka + 2045) * refGraftCost d)
    hraw refGraftComponents_pre_le refGraftComponents_post_le

end Irr

end MinorDecomp.Dyn
