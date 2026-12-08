/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereSpecs
import MinorDecomp.Nest.BandAlgoLetterHandleRunSpherePrims
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d): The Descriptor of the Sphere (`lhRunSphereWriteDesc`)

At the end of stage (d), the handle program writes a descriptor of 66 words at `pDesc`. It holds
the scalars of the chord pieces, the size of the sphere map, the counts of its cells and of its
level cycles, and the pointers to all tables that later stages read. `lhRunSphereWriteDesc`
copies these words from the outputs of the earlier steps. It makes no calls.

`lhRunSphereWriteDesc_meets` proves the published spec `lhRunSphereWriteDescSpec` with the cost
`lhRunSphWriteDescCost` (`BandAlgoLetterHandleRunSphereSpecs.lean`). The proof splits the 66
words into the eight parts that the program fills one after another (`lhRunSphWD_free`). Six
parts are filled by copy loops. The invariant of each loop says that the first `i` words of its
part are copied and the others are still `0`, and `lhRunSphWD_copy_set` is one turn. At the end,
`lhRunSphWD_join` puts the eight parts back together. As in
`BandAlgoLetterHandleRunSpherePackLvlIn.lean`, the large lists are hidden behind variables, so
that no side goal of `sep_step` unfolds them.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-- The 66 free words at `pDesc` as the eight parts that the program fills one after another. -/
private lemma lhRunSphWD_free (q : ℕ) :
    Assn.free q 66 = Assn.list q (List.replicate 12 0) *
      (Assn.list (q + 12) [0, 0, 0] * (Assn.list (q + 15) (List.replicate 4 0) *
      (Assn.list (q + 19) (List.replicate 4 0) * (Assn.list (q + 23) (List.replicate 12 0) *
      (Assn.list (q + 35) (List.replicate 6 0) *
      (Assn.list (q + 41) [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] *
      Assn.list (q + 53) (List.replicate 13 0))))))) := by
  rw [show (66 : ℕ) = 12 + (3 + (4 + (4 + (12 + (6 + (12 + 13)))))) from rfl,
    lhRunSph_free_peel q 12, lhRunSph_free_peel (q + 12) 3, lhRunSph_free_peel (q + 12 + 3) 4,
    lhRunSph_free_peel (q + 12 + 3 + 4) 4, lhRunSph_free_peel (q + 12 + 3 + 4 + 4) 12,
    lhRunSph_free_peel (q + 12 + 3 + 4 + 4 + 12) 6,
    lhRunSph_free_peel (q + 12 + 3 + 4 + 4 + 12 + 6) 12,
    show q + 12 + 3 = q + 15 by wr_omega, show q + 15 + 4 = q + 19 by wr_omega,
    show q + 19 + 4 = q + 23 by wr_omega, show q + 23 + 12 = q + 35 by wr_omega,
    show q + 35 + 6 = q + 41 by wr_omega, show q + 41 + 12 = q + 53 by wr_omega]
  rfl

/-- One turn of a copy loop: writing word `i` of `src` after the first `i` words. -/
private lemma lhRunSphWD_copy_set (src : List ℕ) (n i : ℕ) (hi : i < n) (hs : i < src.length) :
    (src.take i ++ List.replicate (n - i) 0).set i src[i] =
      src.take (i + 1) ++ List.replicate (n - (i + 1)) 0 := by
  have hti : (src.take i).length = i := by simp; wr_omega
  rw [List.set_append_right _ _ (by wr_omega), hti, Nat.sub_self,
    show n - i = (n - (i + 1)) + 1 by wr_omega, List.replicate_succ, List.set_cons_zero,
    List.take_add_one, List.getElem?_eq_getElem hs]
  simp only [Option.toList_some, List.append_assoc, List.singleton_append]

/-- One turn of a copy loop that reads `src` from word `k` on. -/
private lemma lhRunSphWD_copy_set_drop (src : List ℕ) (k n i : ℕ) (hi : i < n)
    (hs : i + k < src.length) :
    ((src.drop k).take i ++ List.replicate (n - i) 0).set i src[i + k] =
      (src.drop k).take (i + 1) ++ List.replicate (n - (i + 1)) 0 := by
  have e : src[i + k] = (src.drop k)[i]'(by simp; wr_omega) := by
    rw [List.getElem_drop]; congr 1; wr_omega
  rw [e]
  exact lhRunSphWD_copy_set (src.drop k) n i hi (by simp; wr_omega)

/-- Word `0` of a map with labels is its number of flags. -/
private lemma lhRunSphWD_nodeMap (M : NodeMap) :
    0 < M.encode.length ∧ M.encode.getD 0 0 = M.F := by
  refine ⟨by simp [NodeMap.encode, Map.encode], ?_⟩
  simp [NodeMap.encode, Map.encode]

/-- The eight parts at `pDesc`, once filled, form one list of 66 words. -/
private lemma lhRunSphWD_join (q : ℕ) (l1 l2 l3 l4 l5 l6 l7 l8 : List ℕ) (h1 : l1.length = 12)
    (h2 : l2.length = 3) (h3 : l3.length = 4) (h4 : l4.length = 4) (h5 : l5.length = 12)
    (h6 : l6.length = 6) (h7 : l7.length = 12) :
    Assn.list q l1 * (Assn.list (q + 12) l2 * (Assn.list (q + 15) l3 *
      (Assn.list (q + 19) l4 * (Assn.list (q + 23) l5 * (Assn.list (q + 35) l6 *
      (Assn.list (q + 41) l7 * Assn.list (q + 53) l8)))))) =
    Assn.list q (l1 ++ (l2 ++ (l3 ++ (l4 ++ (l5 ++ (l6 ++ (l7 ++ l8))))))) := by
  rw [Assn.list_append, Assn.list_append, Assn.list_append, Assn.list_append, Assn.list_append,
    Assn.list_append, Assn.list_append, h1, h2, h3, h4, h5, h6, h7]

set_option maxHeartbeats 1000000 in
/-- Verification of `lhRunSphereWriteDesc` against its published spec and cost. -/
public theorem lhRunSphereWriteDesc_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hfn : p.procs[fn]? = some lhRunSphereWriteDesc) :
    Meets w p fn ((lhRunSphereWriteDescSpec w).withCost fun _ _ => lhRunSphWriteDescCost) := by
  sep_enter x with hlv hmeta hsk hun hco hsb hlo hdesc hsph hq hw1
  rcases x with ⟨x, lv⟩
  dsimp only at *
  obtain ⟨hsp0, hspF⟩ := lhRunSphWD_nodeMap (lhSpD x.idx x.st).A_sph
  have hMWL : (x.po.metaWords (lhRcD x.idx x.st) (lhSpD x.idx x.st)).length = 32 := rfl
  have hLVL : x.lvlOut.length = 17 := by rw [hlv]; rfl
  have hq' : x.hpCells + 25 + 16 * x.capN + x.capP + x.capV + x.capE + x.capN + 1 < 2 ^ w := hq
  clear hq
  -- Hide the large terms, so that no side goal below unfolds them.
  generalize hMW : x.po.metaWords (lhRcD x.idx x.st) (lhSpD x.idx x.st) = MW at *
  generalize hA : (lhSpD x.idx x.st).A_sph.encode = A at *
  generalize hS : lhSpD x.idx x.st = S at *
  generalize hC4 : [S.sphCells.length, (S.sphCells.map Cell.ports).flatten.length,
    (S.sphCells.map Cell.verts).flatten.length,
    (S.sphCells.map Cell.edges).flatten.length] = C4 at *
  have hC4L : C4.length = 4 := by rw [← hC4]; rfl
  generalize hU6 : [x.pSphT0, x.pSphT1, x.pSphT2, x.pSphLb, x.pSphLabTab, x.pSphIsNode] = U6 at *
  have hU6L : U6.length = 6 := by rw [← hU6]; rfl
  generalize hLV : x.lvlOut = LV at *
  have eA : A[0] = S.A_sph.F := (List.getD_eq_getElem A 0 hsp0).symm.trans hspF
  -- Keep the equations of the hidden terms away from `subst_vars` inside `sep_step`.
  have hG : Unit → x.po.metaWords (lhRcD x.idx x.st) S = MW ∧ S.A_sph.encode = A ∧
      lhSpD x.idx x.st = S ∧
      [S.sphCells.length, (S.sphCells.map Cell.ports).flatten.length,
        (S.sphCells.map Cell.verts).flatten.length,
        (S.sphCells.map Cell.edges).flatten.length] = C4 ∧
      [x.pSphT0, x.pSphT1, x.pSphT2, x.pSphLb, x.pSphLabTab, x.pSphIsNode] = U6 ∧
      x.lvlOut = LV ∧
      LV = [(S.lv.Γ.getD (3 * x.idx.n + 1) []).length,
        (S.D.getD (3 * x.idx.n + 1) ⟨[], []⟩).verts.length,
        (S.D.map Cycle.verts).flatten.length, S.lv.Γ.flatten.length,
        lv.pDVFlat, lv.pDVOffs, lv.pDEFlat, lv.pDEOffs,
        lv.pGamFlat, lv.pGamOffs, lv.pInV, lv.pInE, lv.pCoreE,
        lv.pCoreVTop, lv.pCoreETop, lv.pGamTop, lv.pDTopV] :=
    fun _ => ⟨hMW, hA, hS, hC4, hU6, hLV, hlv⟩
  clear hMW hA hS hC4 hU6 hLV hlv
  sep_apply lhRunSphWD_free x.pDesc
  -- The credits of each loop: the cost of its body times the turns left, plus the cost of the
  -- rest of the program. The first loop also gets the 98 steps to spare.
  -- Words `0` to `11`: the scalars of the chord pieces.
  sep_for (fun i (t0 : ℕ) =>
    ⟨[pMeta, pSkelOut, pUnpackOut, pCellsOut, pSrcsBuf, x.hpCells, pLvlOut, x.pDesc, i, t0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     i ≤ 12, (12 - i) * 11 + 1252,
     [Assn.list pMeta MW, Assn.list x.pSphEnc A,
      Assn.list pSkelOut [x.pSphEnc, S.fOpen, S.fOut, x.pLifted], Assn.list pUnpackOut U6,
      Assn.list pCellsOut C4, Assn.list (pSrcsBuf + 33) [x.capN, x.capP, x.capV, x.capE],
      Assn.list pLvlOut LV,
      Assn.list x.pDesc (MW.take i ++ List.replicate (12 - i) 0),
      Assn.list (x.pDesc + 12) [0, 0, 0], Assn.list (x.pDesc + 15) (List.replicate 4 0),
      Assn.list (x.pDesc + 19) (List.replicate 4 0), Assn.list (x.pDesc + 23) (List.replicate 12 0),
      Assn.list (x.pDesc + 35) (List.replicate 6 0),
      Assn.list (x.pDesc + 41) [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      Assn.list (x.pDesc + 53) (List.replicate 13 0)]⟩) with t0
  · sep_step
    sep_step
    exact lhRunSphWD_copy_set MW 12 i (by wr_omega) (by wr_omega)
  pick_goal 2
  · dsimp only [lhRunSphWriteDescCost]
    wr_omega
  -- Words `12` to `14`: the size of the sphere map and its two faces.
  sep_step
  have e1 : pSphEnc = x.pSphEnc := hpSphEnc
  subst e1
  sep_step
  rw [eA]
  iterate 2 sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hfOpen hfOut
  subst hfOpen hfOut
  sep_step; simp only [List.set_cons_zero]
  iterate 2 (sep_step; simp only [List.set_cons_succ, List.set_cons_zero])
  -- Words `15` to `18`: the four counts of the cells.
  sep_for (fun i (t0 : ℕ) =>
    ⟨[pMeta, pSkelOut, pUnpackOut, pCellsOut, pSrcsBuf, x.hpCells, pLvlOut, x.pDesc, i, t0,
      x.pSphEnc, S.A_sph.F, S.fOpen, S.fOut, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     i ≤ 4, (4 - i) * 13 + 1115,
     [Assn.list pMeta MW, Assn.list x.pSphEnc A,
      Assn.list pSkelOut [x.pSphEnc, S.fOpen, S.fOut, x.pLifted], Assn.list pUnpackOut U6,
      Assn.list pCellsOut C4, Assn.list (pSrcsBuf + 33) [x.capN, x.capP, x.capV, x.capE],
      Assn.list pLvlOut LV,
      Assn.list x.pDesc (MW.take 12 ++ List.replicate (12 - 12) 0),
      Assn.list (x.pDesc + 12) [S.A_sph.F, S.fOpen, S.fOut],
      Assn.list (x.pDesc + 15) (C4.take i ++ List.replicate (4 - i) 0),
      Assn.list (x.pDesc + 19) (List.replicate 4 0), Assn.list (x.pDesc + 23) (List.replicate 12 0),
      Assn.list (x.pDesc + 35) (List.replicate 6 0),
      Assn.list (x.pDesc + 41) [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      Assn.list (x.pDesc + 53) (List.replicate 13 0)]⟩) with t0
  · sep_step
    sep_step
    exact lhRunSphWD_copy_set C4 4 i (by wr_omega) (by wr_omega)
  -- Words `19` to `22`: the four counts of the level cycles.
  sep_for (fun i (t0 : ℕ) =>
    ⟨[pMeta, pSkelOut, pUnpackOut, pCellsOut, pSrcsBuf, x.hpCells, pLvlOut, x.pDesc, i, t0,
      x.pSphEnc, S.A_sph.F, S.fOpen, S.fOut, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     i ≤ 4, (4 - i) * 13 + 1018,
     [Assn.list pMeta MW, Assn.list x.pSphEnc A,
      Assn.list pSkelOut [x.pSphEnc, S.fOpen, S.fOut, x.pLifted], Assn.list pUnpackOut U6,
      Assn.list pCellsOut C4, Assn.list (pSrcsBuf + 33) [x.capN, x.capP, x.capV, x.capE],
      Assn.list pLvlOut LV,
      Assn.list x.pDesc (MW.take 12 ++ List.replicate (12 - 12) 0),
      Assn.list (x.pDesc + 12) [S.A_sph.F, S.fOpen, S.fOut],
      Assn.list (x.pDesc + 15) (C4.take 4 ++ List.replicate (4 - 4) 0),
      Assn.list (x.pDesc + 19) (LV.take i ++ List.replicate (4 - i) 0),
      Assn.list (x.pDesc + 23) (List.replicate 12 0),
      Assn.list (x.pDesc + 35) (List.replicate 6 0),
      Assn.list (x.pDesc + 41) [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      Assn.list (x.pDesc + 53) (List.replicate 13 0)]⟩) with t0
  · sep_step
    sep_step
    exact lhRunSphWD_copy_set LV 4 i (by wr_omega) (by wr_omega)
  -- Words `23` to `34`: the pointers to the chord tables.
  sep_for (fun i (t0 : ℕ) =>
    ⟨[pMeta, pSkelOut, pUnpackOut, pCellsOut, pSrcsBuf, x.hpCells, pLvlOut, x.pDesc, i, t0,
      x.pSphEnc, S.A_sph.F, S.fOpen, S.fOut, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     i ≤ 12, (12 - i) * 15 + 721,
     [Assn.list pMeta MW, Assn.list x.pSphEnc A,
      Assn.list pSkelOut [x.pSphEnc, S.fOpen, S.fOut, x.pLifted], Assn.list pUnpackOut U6,
      Assn.list pCellsOut C4, Assn.list (pSrcsBuf + 33) [x.capN, x.capP, x.capV, x.capE],
      Assn.list pLvlOut LV,
      Assn.list x.pDesc (MW.take 12 ++ List.replicate (12 - 12) 0),
      Assn.list (x.pDesc + 12) [S.A_sph.F, S.fOpen, S.fOut],
      Assn.list (x.pDesc + 15) (C4.take 4 ++ List.replicate (4 - 4) 0),
      Assn.list (x.pDesc + 19) (LV.take 4 ++ List.replicate (4 - 4) 0),
      Assn.list (x.pDesc + 23) ((MW.drop 13).take i ++ List.replicate (12 - i) 0),
      Assn.list (x.pDesc + 35) (List.replicate 6 0),
      Assn.list (x.pDesc + 41) [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      Assn.list (x.pDesc + 53) (List.replicate 13 0)]⟩) with t0
  · sep_step
    sep_step
    subst ht
    exact lhRunSphWD_copy_set_drop MW 13 12 i (by wr_omega) (by wr_omega)
  -- Words `35` to `40`: the tables of the sphere map.
  sep_for (fun i (t0 : ℕ) =>
    ⟨[pMeta, pSkelOut, pUnpackOut, pCellsOut, pSrcsBuf, x.hpCells, pLvlOut, x.pDesc, i, t0,
      x.pSphEnc, S.A_sph.F, S.fOpen, S.fOut, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     i ≤ 6, (6 - i) * 13 + 580,
     [Assn.list pMeta MW, Assn.list x.pSphEnc A,
      Assn.list pSkelOut [x.pSphEnc, S.fOpen, S.fOut, x.pLifted], Assn.list pUnpackOut U6,
      Assn.list pCellsOut C4, Assn.list (pSrcsBuf + 33) [x.capN, x.capP, x.capV, x.capE],
      Assn.list pLvlOut LV,
      Assn.list x.pDesc (MW.take 12 ++ List.replicate (12 - 12) 0),
      Assn.list (x.pDesc + 12) [S.A_sph.F, S.fOpen, S.fOut],
      Assn.list (x.pDesc + 15) (C4.take 4 ++ List.replicate (4 - 4) 0),
      Assn.list (x.pDesc + 19) (LV.take 4 ++ List.replicate (4 - 4) 0),
      Assn.list (x.pDesc + 23) ((MW.drop 13).take 12 ++ List.replicate (12 - 12) 0),
      Assn.list (x.pDesc + 35) (U6.take i ++ List.replicate (6 - i) 0),
      Assn.list (x.pDesc + 41) [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      Assn.list (x.pDesc + 53) (List.replicate 13 0)]⟩) with t0
  · sep_step
    sep_step
    exact lhRunSphWD_copy_set U6 6 i (by wr_omega) (by wr_omega)
  -- Words `41` to `52`: the pointers into the cell tables of the sphere.
  iterate 4 sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hcapN hcapP hcapV hcapE
  subst hcapN hcapP hcapV hcapE
  iterate 12 sep_step
  obtain ⟨q, hqd⟩ : ∃ q, lhRunSphCellsQPtrs x.hpCells x.capN x.capP x.capV x.capE = q :=
    ⟨_, rfl⟩
  have fFace : qFace = q.qFace := by subst hqd; exact hqFace
  have fNp : qNp = q.qNp := by subst hqd; simp only [lhRunSphCellsQPtrs]; wr_omega
  have fFA : qFA = q.qFA := by subst hqd; simp only [lhRunSphCellsQPtrs]; wr_omega
  have fFB : qFB = q.qFB := by subst hqd; simp only [lhRunSphCellsQPtrs]; wr_omega
  have fCh : qCh = q.qCh := by subst hqd; simp only [lhRunSphCellsQPtrs]; wr_omega
  have fPF : qPF = q.qPF := by subst hqd; simp only [lhRunSphCellsQPtrs]; wr_omega
  have fPO : qPO = q.qPO := by subst hqd; simp only [lhRunSphCellsQPtrs]; wr_omega
  have fVF : qVF = q.qVF := by subst hqd; simp only [lhRunSphCellsQPtrs]; wr_omega
  have fVO : qVO = q.qVO := by subst hqd; simp only [lhRunSphCellsQPtrs]; wr_omega
  have fEF : qEF = q.qEF := by subst hqd; simp only [lhRunSphCellsQPtrs]; wr_omega
  have fEO : qEO = q.qEO := by subst hqd; simp only [lhRunSphCellsQPtrs]; wr_omega
  have fEC : qEdgeCell = q.qEO + x.capN + 1 := by subst hqd; simp only [lhRunSphCellsQPtrs]; wr_omega
  clear hqFace hqNp hqFA hqFB hqCh hqPF hqPO hqVF hqVO hqEF hqEO hqEdgeCell
  subst fFace fNp fFA fFB fCh fPF fPO fVF fVO fEF fEO fEC
  sep_step; simp only [List.set_cons_zero]
  iterate 11 (sep_step; simp only [List.set_cons_succ, List.set_cons_zero])
  -- Words `53` to `65`: the pointers to the level tables.
  sep_for (fun i (t0 : ℕ) =>
    ⟨[pMeta, pSkelOut, pUnpackOut, pCellsOut, pSrcsBuf, x.hpCells, pLvlOut, x.pDesc, i, t0,
      x.pSphEnc, S.A_sph.F, S.fOpen, S.fOut, x.capN, x.capP, x.capV, x.capE,
      q.qFace, q.qNp, q.qFA, q.qFB, q.qCh, q.qPF, q.qPO, q.qVF, q.qVO, q.qEF, q.qEO,
      q.qEO + x.capN + 1],
     i ≤ 13, (13 - i) * 15 + 95,
     [Assn.list pMeta MW, Assn.list x.pSphEnc A,
      Assn.list pSkelOut [x.pSphEnc, S.fOpen, S.fOut, x.pLifted], Assn.list pUnpackOut U6,
      Assn.list pCellsOut C4, Assn.list (pSrcsBuf + 33) [x.capN, x.capP, x.capV, x.capE],
      Assn.list pLvlOut LV,
      Assn.list x.pDesc (MW.take 12 ++ List.replicate (12 - 12) 0),
      Assn.list (x.pDesc + 12) [S.A_sph.F, S.fOpen, S.fOut],
      Assn.list (x.pDesc + 15) (C4.take 4 ++ List.replicate (4 - 4) 0),
      Assn.list (x.pDesc + 19) (LV.take 4 ++ List.replicate (4 - 4) 0),
      Assn.list (x.pDesc + 23) ((MW.drop 13).take 12 ++ List.replicate (12 - 12) 0),
      Assn.list (x.pDesc + 35) (U6.take 6 ++ List.replicate (6 - 6) 0),
      Assn.list (x.pDesc + 41) [q.qFace, q.qNp, q.qPF, q.qPO, q.qVF, q.qVO, q.qEF, q.qEO,
        q.qFA, q.qFB, q.qCh, q.qEO + x.capN + 1],
      Assn.list (x.pDesc + 53) ((LV.drop 4).take i ++ List.replicate (13 - i) 0)]⟩) with t0
  · sep_step
    sep_step
    subst ht
    exact lhRunSphWD_copy_set_drop LV 4 13 i (by wr_omega) (by wr_omega)
  -- The eight parts form the descriptor of the post.
  obtain ⟨hMW, hA, hS, hC4, hU6, hLV, hlv⟩ := hG ()
  sep_apply lhRunSphWD_join x.pDesc (MW.take 12 ++ List.replicate (12 - 12) 0)
    [S.A_sph.F, S.fOpen, S.fOut] (C4.take 4 ++ List.replicate (4 - 4) 0)
    (LV.take 4 ++ List.replicate (4 - 4) 0) ((MW.drop 13).take 12 ++ List.replicate (12 - 12) 0)
    (U6.take 6 ++ List.replicate (6 - 6) 0)
    [q.qFace, q.qNp, q.qPF, q.qPO, q.qVF, q.qVO, q.qEF, q.qEO, q.qFA, q.qFB, q.qCh,
      q.qEO + x.capN + 1]
    ((LV.drop 4).take 13 ++ List.replicate (13 - 13) 0)
    (by simp; wr_omega) rfl (by simp; wr_omega) (by simp; wr_omega) (by simp; wr_omega) (by simp; wr_omega) rfl
  have hD : (x.toSpherePtrs lv).desc x.idx S =
      (MW.take 12 ++ List.replicate (12 - 12) 0) ++ ([S.A_sph.F, S.fOpen, S.fOut] ++
      ((C4.take 4 ++ List.replicate (4 - 4) 0) ++ ((LV.take 4 ++ List.replicate (4 - 4) 0) ++
      (((MW.drop 13).take 12 ++ List.replicate (12 - 12) 0) ++
      ((U6.take 6 ++ List.replicate (6 - 6) 0) ++
      ([q.qFace, q.qNp, q.qPF, q.qPO, q.qVF, q.qVO, q.qEF, q.qEO, q.qFA, q.qFB, q.qCh,
        q.qEO + x.capN + 1] ++
      ((LV.drop 4).take 13 ++ List.replicate (13 - 13) 0))))))) := by
    subst hMW hC4 hU6 hlv hqd
    rfl
  rw [← hD]
  subst hLV hMW hC4 hU6 hA hS hqd
  sep_step

end MinorDecomp
