/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereLvlSegsA
import MinorDecomp.Nest.BandAlgoGlueChords
import MinorDecomp.Nest.BandAlgoGlueChordsDefs
import MinorDecomp.Nest.BandAlgoLetterCrossRunCropMath
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Per-Level Segment Builder — Second Half (`BandAlgoLetterCrossRunSphereLvlSegsB`)

Implements and verifies `lcRunSphereLvlSegsB`: starting from `lcRunLvlSegsMidOut` (which holds
`midA` and `arcG.reverse` plus offsets `0..2`), builds `midB` via `lcRunMidPath` and `arcW` via
`lcCycleArcAvoiding`, writes the remaining CSR offsets `pSegVO[3..4]` and `pSegEO[3..4]`, and
returns `|midA.edges| + |arcG.edges| + |midB.edges| + |arcW.edges|` (2 calls total, `O(S)` time).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Program and Specification -/

@[expose] public section

/-- Second half of `lcRunSphereLvlSegs`: builds `midB` and `arcW` after `midA ++ arcG.reverse`
and completes `pSegVO[3..4]` and `pSegEO[3..4]` (2 calls: `lcRunMidPath`, `lcCycleArcAvoiding`). -/
wram_def lcRunSphereLvlSegsB (arcAvoidP midPathP : ℕ)
    (pCyl, pCropDesc, pRectDesc, pPrepBuf, s, K, r, n, nG, mG, S, i, pCutOut, pSegBuf) {
  g := mem[pCropDesc + 26]
  pBX0 := mem[pCropDesc + 20]
  pBY0 := mem[pCropDesc + 21]
  pSelAll := mem[pRectDesc + 2]
  pRailsS := mem[pRectDesc + 3]
  pRailOffs := pPrepBuf + 3 * nG + 2 * mG
  rB := 8 * n - 3 - i
  jB := mem[pSelAll + rB]
  axB := mem[pCutOut + 2]
  ayB := mem[pCutOut + 3]
  uA := mem[pCutOut + 4]
  vA := mem[pCutOut + 5]
  uB := mem[pCutOut + 6]
  vB := mem[pCutOut + 7]
  bxB := mem[pBX0 + jB]
  byB := mem[pBY0 + jB]
  pSegVF := pSegBuf + 2 * S + 1
  pSegEF := pSegBuf + 10 * S + 5
  pSegVO := pSegBuf + 18 * S + 5
  pSegEO := pSegBuf + 18 * S + 10
  v12 := mem[pSegVO + 2]
  e12 := mem[pSegEO + 2]
  stXbV := mem[pCyl + 1 + (9 + 2 * s + jB)]
  stYbV := mem[pCyl + 1 + (9 + 2 * s + r + jB)]
  stXbE := mem[pCyl + 1 + (9 + 2 * s + K + jB)]
  stYbE := mem[pCyl + 1 + (9 + 2 * s + K + r + jB)]
  offB := mem[pRailOffs + rB]
  vLB := mem[pRailsS + offB]
  eLB := mem[pRailsS + offB + 1 + vLB]
  lB := midPathP(pCyl + stXbV, pCyl + stXbE, axB, bxB,
    pRailsS + offB + 1, pRailsS + offB + 2 + vLB, eLB,
    pCyl + stYbV, pCyl + stYbE, ayB, byB,
    pSegVF + v12, pSegEF + e12)
  cVIdx := 9 + g + 1 + i
  cEIdx := 9 + s + g + 1 + i
  stCV := mem[pCyl + 1 + cVIdx]
  enCV := mem[pCyl + 2 + cVIdx]
  lenC := enCV - stCV
  stCE := mem[pCyl + 1 + cEIdx]
  lW := arcAvoidP(pCyl + stCV, pCyl + stCE, lenC, vB, uA, uB, vA,
    pSegVF + v12 + lB + 1, pSegEF + e12 + lB)
  mem[pSegVO + 3] := v12 + lB + 1
  mem[pSegVO + 4] := v12 + lB + 1 + lW + 1
  mem[pSegEO + 3] := e12 + lB
  mem[pSegEO + 4] := e12 + lB + lW
  return e12 + lB + lW
}

/-- Explicit linear cost of `lcRunSphereLvlSegsB`: `O(S + 1)`. -/
def lcRunSphereLvlSegsBCost (S : ℕ) : ℕ := 1600 * S + 1100

/-- Specification of `lcRunSphereLvlSegsB`. -/
def lcRunSphereLvlSegsBSpec (w : ℕ) : Spec LcRunLvlSegsInput where
  pre := fun u args =>
    ⨆ (pCyl : ℕ) (pCropDesc : ℕ) (pRectDesc : ℕ) (pPrepBuf : ℕ) (pCutOut : ℕ) (pSegBuf : ℕ),
      ⌜args = [pCyl, pCropDesc, pRectDesc, pPrepBuf, u.s, u.K, u.r, u.n, u.nG, u.mG, u.S, u.i,
          pCutOut, pSegBuf] ∧
        LcRunLvlSegsPre w u pCyl pCropDesc pRectDesc pPrepBuf pCutOut pSegBuf⌝ *
      lcRunLvlSegsRO u pCyl pCropDesc pRectDesc pPrepBuf pCutOut *
      lcRunLvlSegsMidOut u pSegBuf
  post := fun u args ret =>
    ⨆ (pCyl : ℕ) (pCropDesc : ℕ) (pRectDesc : ℕ) (pPrepBuf : ℕ) (pCutOut : ℕ) (pSegBuf : ℕ),
      ⌜args = [pCyl, pCropDesc, pRectDesc, pPrepBuf, u.s, u.K, u.r, u.n, u.nG, u.mG, u.S, u.i,
          pCutOut, pSegBuf] ∧
        ret = (gluePathsToCycle u.segs).edges.length⌝ *
      lcRunLvlSegsRO u pCyl pCropDesc pRectDesc pPrepBuf pCutOut *
      lcRunLvlSegsOut u pSegBuf

end

/-! ## 2. Proof of `lcRunSphereLvlSegsB_meets` -/

private lemma midB_lengths (u : LcRunLvlSegsInput)
    (hRbEL : (u.rails_S.getD (8 * u.n - 3 - u.i) ⟨[], []⟩).edges.length + 1 =
      (u.rails_S.getD (8 * u.n - 3 - u.i) ⟨[], []⟩).verts.length)
    (_haxB : u.axB ≤ u.bX0.getD (u.selAll.getD (8 * u.n - 3 - u.i) 0) 0)
    (_hbxBV : u.bX0.getD (u.selAll.getD (8 * u.n - 3 - u.i) 0) 0 <
      (u.ls.getD (9 + 2 * u.s + u.selAll.getD (8 * u.n - 3 - u.i) 0) []).length)
    (_hbxBE : u.bX0.getD (u.selAll.getD (8 * u.n - 3 - u.i) 0) 0 ≤
      (u.ls.getD (9 + 2 * u.s + u.K + u.selAll.getD (8 * u.n - 3 - u.i) 0) []).length)
    (hayB : u.ayB ≤ u.bY0.getD (u.selAll.getD (8 * u.n - 3 - u.i) 0) 0)
    (_hbyBV : u.bY0.getD (u.selAll.getD (8 * u.n - 3 - u.i) 0) 0 <
      (u.ls.getD (9 + 2 * u.s + u.r + u.selAll.getD (8 * u.n - 3 - u.i) 0) []).length)
    (_hbyBE : u.bY0.getD (u.selAll.getD (8 * u.n - 3 - u.i) 0) 0 ≤
      (u.ls.getD (9 + 2 * u.s + u.K + u.r + u.selAll.getD (8 * u.n - 3 - u.i) 0) []).length) :
    u.midB.edges.length =
      (u.bX0.getD (u.selAll.getD (8 * u.n - 3 - u.i) 0) 0 - u.axB) +
      (u.rails_S.getD (8 * u.n - 3 - u.i) ⟨[], []⟩).edges.length +
      (u.bY0.getD (u.selAll.getD (8 * u.n - 3 - u.i) 0) 0 - u.ayB) ∧
    u.midB.verts.length = u.midB.edges.length + 1 := by
  constructor
  · simp only [LcRunLvlSegsInput.midB, lcMidPath, Path.append, Path.reverse,
      Path.subpath_edges_length, List.length_append, List.length_reverse]
  · simp only [LcRunLvlSegsInput.midB, lcMidPath, Path.append, Path.reverse,
      Path.subpath_verts_length, Path.subpath_edges_length, List.length_append,
      List.length_reverse, List.length_tail]
    wr_omega

private lemma arcW_lengths (u : LcRunLvlSegsInput)
    (hvB : u.vB ∈ u.ls.getD (9 + u.g + 1 + u.i) [])
    (huA : u.uA ∈ u.ls.getD (9 + u.g + 1 + u.i) []) :
    u.arcW.edges.length + 1 = u.arcW.verts.length ∧
    u.arcW.edges.length ≤ (u.ls.getD (9 + u.g + 1 + u.i) []).length :=
  ⟨lcCycleArcAvoiding_edges_add_one, lcCycleArcAvoiding_edges_le hvB huA⟩

private lemma glueSegOffs4 (P0 P1 P2 P3 : Path) :
    glueSegVOffs [P0, P1, P2, P3] =
      [0, P0.verts.length, P0.verts.length + P1.verts.length,
        P0.verts.length + P1.verts.length + P2.verts.length,
        P0.verts.length + P1.verts.length + P2.verts.length + P3.verts.length] ∧
    glueSegEOffs [P0, P1, P2, P3] =
      [0, P0.edges.length, P0.edges.length + P1.edges.length,
        P0.edges.length + P1.edges.length + P2.edges.length,
        P0.edges.length + P1.edges.length + P2.edges.length + P3.edges.length] := by
  constructor <;>
    simp only [glueSegVOffs, glueSegEOffs, List.ofFn_succ, List.ofFn_zero, Fin.val_zero,
      Fin.val_succ, List.take_zero, List.take_succ_cons, List.flatMap_nil, List.flatMap_cons,
      List.length_nil, List.length_append, Nat.add_zero, Nat.add_assoc]

private lemma list_set_tail2 (a b c d e : ℕ) :
    (([a, b, c, 0, 0].set 3 d).set 4 e) = [a, b, c, d, e] := rfl

private lemma merge_3_lists (p : ℕ) (xs ys zs : List ℕ) :
    Assn.list p xs * Assn.list (p + xs.length) ys * Assn.list (p + xs.length + ys.length) zs =
      Assn.list p (xs ++ ys ++ zs) := by
  rw [Assn.list_append, Assn.list_append, List.length_append]
  ac_rfl

private lemma merge_tail_block (base used cap aLen cLen : ℕ) (h1 : aLen ≤ cLen) (h2 : used + cLen ≤ cap) :
    Assn.block (base + used + aLen) (cLen - aLen) *
      Assn.free (base + used + cLen) (cap - used - cLen) ≤
      Assn.block (base + (used + aLen)) (cap - (used + aLen)) := by
  refine (Assn.mul_le_mul_of_le le_rfl (lcRunLvlSegs_free_le_block _ _)).trans ?_
  have hb := lcRunLvlSegs_block_merge (base + (used + aLen)) (cLen - aLen) (cap - used - cLen)
  rw [show base + (used + aLen) + (cLen - aLen) = base + used + cLen by wr_omega,
    show cLen - aLen + (cap - used - cLen) = cap - (used + aLen) by wr_omega] at hb
  rwa [show base + used + aLen = base + (used + aLen) by wr_omega]

private lemma segsB_pre_extract {w : ℕ} {u : LcRunLvlSegsInput}
    {pCyl pCropDesc pRectDesc pPrepBuf pCutOut pSegBuf : ℕ}
    (h : LcRunLvlSegsPre w u pCyl pCropDesc pRectDesc pPrepBuf pCutOut pSegBuf) :
    let rB := 8 * u.n - 3 - u.i
    let jB := u.selAll.getD rB 0
    let Ci : Cycle := ⟨u.ls.getD (9 + u.g + 1 + u.i) [], u.ls.getD (9 + u.s + u.g + 1 + u.i) []⟩
    let radXb : Path := ⟨u.ls.getD (9 + 2 * u.s + jB) [], u.ls.getD (9 + 2 * u.s + u.K + jB) []⟩
    let radYb : Path := ⟨u.ls.getD (9 + 2 * u.s + u.r + jB) [], u.ls.getD (9 + 2 * u.s + u.K + u.r + jB) []⟩
    let railB := u.rails_S.getD rB ⟨[], []⟩
    10 ≤ u.n ∧ u.i < 3 * u.n + 2 ∧ 0 < u.s ∧ 2 * u.r ≤ u.K ∧
    u.g + 1 + u.i < u.s ∧ jB < u.r ∧
    9 + 2 * u.s + 2 * u.K ≤ u.ls.length ∧
    u.bX0.length = u.r ∧ u.bY0.length = u.r ∧
    u.selAll.length = 8 * u.n ∧ u.rails_S.length = 8 * u.n ∧
    0 < Ci.verts.length ∧ Ci.edges.length = Ci.verts.length ∧ Ci.verts.length ≤ u.S ∧
    u.uA ∈ Ci.verts ∧ u.vB ∈ Ci.verts ∧
    u.uA < 2 ^ w ∧ u.vA < 2 ^ w ∧ u.uB < 2 ^ w ∧ u.vB < 2 ^ w ∧
    u.midA.edges.length ≤ 3 * u.S ∧ u.midA.verts.length = u.midA.edges.length + 1 ∧
    u.arcG.edges.length ≤ u.S ∧ u.arcG.verts.length = u.arcG.edges.length + 1 ∧
    u.axB ≤ u.bX0.getD jB 0 ∧ u.bX0.getD jB 0 < radXb.verts.length ∧ u.bX0.getD jB 0 ≤ radXb.edges.length ∧
    u.ayB ≤ u.bY0.getD jB 0 ∧ u.bY0.getD jB 0 < radYb.verts.length ∧ u.bY0.getD jB 0 ≤ radYb.edges.length ∧
    railB.edges.length + 1 = railB.verts.length ∧
    radXb.verts.length ≤ u.S ∧ radXb.edges.length ≤ u.S ∧
    radYb.verts.length ≤ u.S ∧ radYb.edges.length ≤ u.S ∧
    railB.verts.length ≤ u.S ∧ railB.edges.length ≤ u.S ∧
    u.dCrop.length = 46 ∧ u.dCrop[20]! = u.pBX0 ∧ u.dCrop[21]! = u.pBY0 ∧ u.dCrop[26]! = u.g ∧
    u.dRect.length = 38 ∧ u.dRect[2]! = u.pSelAll ∧ u.dRect[3]! = u.pRailsS ∧
    pCyl + (encParts u.ls).length < 2 ^ w ∧
    pCropDesc + 46 < 2 ^ w ∧ pRectDesc + 38 < 2 ^ w ∧
    pPrepBuf + 3 * u.nG + 2 * u.mG + u.rails_S.length < 2 ^ w ∧
    u.pBX0 + u.r < 2 ^ w ∧ u.pBY0 + u.r < 2 ^ w ∧
    u.pSelAll + u.selAll.length < 2 ^ w ∧
    u.pRailsS + (Transaction.mk u.rails_S).encode.length < 2 ^ w ∧
    pCutOut + 8 < 2 ^ w ∧
    pSegBuf + (18 * u.S + 15) < 2 ^ w ∧
    8 * u.n < 2 ^ w ∧ 2 * u.S + 2 < 2 ^ w := by
  rcases h with ⟨hn10, hi, hsPos, h2rK, hgLt, _, hjBLt, hlsL,
    hbXL, hbYL, hSelL, hRlL, hCiPos, hCiEL, hCiS, huAIn, hvAIn, huBIn, hvBIn,
    huAw, hvAw, huBw, hvBw,
    haxA, hbxAV, hbxAE, hayA, hbyAV, hbyAE, hRaEL,
    hXaVS, hXaES, hYaVS, hYaES, hRaVS, hRaES,
    haxB, hbxBV, hbxBE, hayB, hbyBV, hbyBE, hRbEL,
    hXbVS, hXbES, hYbVS, hYbES, hRbVS, hRbES,
    hCrL, hCr20, hCr21, hCr26, hRcL, hRc2, hRc3,
    hpCyl, hpCr, hpRc, hpPrep, hpBX, hpBY, hpSel, hpRlS, hpCut, hpSeg, h8n, h2S2⟩
  obtain ⟨hMidAE, hMidAV⟩ := lcRunLvlSegs_midA_lengths u hRaEL haxA hbxAV hbxAE hayA hbyAV hbyAE
  obtain ⟨harcGEV, harcGE⟩ := lcRunLvlSegs_arcG_lengths u huBIn hvAIn
  exact ⟨hn10, hi, hsPos, h2rK, hgLt, hjBLt, hlsL,
    hbXL, hbYL, hSelL, hRlL, hCiPos, hCiEL, hCiS, huAIn, hvBIn,
    huAw, hvAw, huBw, hvBw,
    by wr_omega, by wr_omega, harcGE.trans hCiS, by wr_omega,
    haxB, hbxBV, hbxBE, hayB, hbyBV, hbyBE, hRbEL,
    hXbVS, hXbES, hYbVS, hYbES, hRbVS, hRbES,
    hCrL, hCr20, hCr21, hCr26, hRcL, hRc2, hRc3,
    hpCyl, hpCr, hpRc, hpPrep, hpBX, hpBY, hpSel, hpRlS, hpCut, hpSeg, h8n, h2S2⟩

attribute [local irreducible] lcRunLvlSegsRO lcRunLvlSegsMidOut lcRunLvlSegsOut
  LcRunLvlSegsInput.midA LcRunLvlSegsInput.arcG LcRunLvlSegsInput.midB LcRunLvlSegsInput.arcW
  lcCycleArcAvoiding lcMidPath

set_option maxHeartbeats 1600000 in
public theorem lcRunSphereLvlSegsB_meets {w : ℕ} {p : Program}
    {fn arcAvoidP midPathP : ℕ}
    (hp : p.procs[fn]? = some (lcRunSphereLvlSegsB arcAvoidP midPathP))
    (hAA : Meets w p arcAvoidP ((lcCycleArcAvoidingSpec w).withCost fun x _ =>
      lcCycleArcAvoidingCost x.C.verts.length))
    (hMP : Meets w p midPathP ((lcRunMidPathSpec w).withCost fun x _ => lcRunMidPathCost x)) :
    Meets w p fn ((lcRunSphereLvlSegsBSpec w).withCost fun u _ => lcRunSphereLvlSegsBCost u.S) := by
  sep_enter u with hPre
  dsimp only [lcRunSphereLvlSegsBCost]
  obtain ⟨hn10, hi, hsPos, h2rK, hgLt, hjBLt, hlsL,
    hbXL, hbYL, hSelL, hRlL, hCiPos, hCiEL, hCiS, huAIn, hvBIn,
    huAw, hvAw, huBw, hvBw,
    hMidAE_S, hMidAV, harcGE_S, harcGEV,
    haxB, hbxBV, hbxBE, hayB, hbyBV, hbyBE, hRbEL,
    hXbVS, hXbES, hYbVS, hYbES, hRbVS, hRbES,
    hCrL, hCr20, hCr21, hCr26, hRcL, hRc2, hRc3,
    hpCyl, hpCr, hpRc, hpPrep, hpBX, hpBY, hpSel, hpRlS, hpCut, hpSeg, h8n, h2S2⟩ :=
    segsB_pre_extract hPre
  clear hPre
  obtain ⟨hMidBE, hMidBV⟩ := midB_lengths u hRbEL haxB hbxBV hbxBE hayB hbyBV hbyBE
  obtain ⟨harcWEV, harcWE⟩ := arcW_lengths u hvBIn huAIn
  have harcWE_S : u.arcW.edges.length ≤ u.S := harcWE.trans hCiS
  have harcWV_S : u.arcW.verts.length ≤ u.S + 1 := by wr_omega
  have hEL : (encParts u.ls).length = 2 + u.ls.length + u.ls.flatten.length := by
    rw [encParts_length, List.length_flatten]; wr_omega
  wr_set rB := 8 * u.n - 3 - u.i
  wr_set jB := u.selAll.getD rB 0
  wr_set Ci : Cycle := ⟨u.ls.getD (9 + u.g + 1 + u.i) [], u.ls.getD (9 + u.s + u.g + 1 + u.i) []⟩
  wr_set radXb : Path := ⟨u.ls.getD (9 + 2 * u.s + jB) [], u.ls.getD (9 + 2 * u.s + u.K + jB) []⟩
  wr_set radYb : Path := ⟨u.ls.getD (9 + 2 * u.s + u.r + jB) [], u.ls.getD (9 + 2 * u.s + u.K + u.r + jB) []⟩
  wr_set railB := u.rails_S.getD rB ⟨[], []⟩
  wr_set bxB := u.bX0.getD jB 0; wr_set byB := u.bY0.getD jB 0
  wr_set v12 := u.midA.verts ++ u.arcG.reverse.verts
  wr_set e12 := u.midA.edges ++ u.arcG.reverse.edges
  have hv12L : v12.length = u.midA.verts.length + u.arcG.verts.length := by
    simp [v12, Path.reverse]
  have he12L : e12.length = u.midA.edges.length + u.arcG.edges.length := by
    simp [e12, Path.reverse]
  have hMidB_eq : u.midB = lcMidPath radXb u.axB bxB railB radYb u.ayB byB := by
    unfold LcRunLvlSegsInput.midB; rfl
  have harcW_eq : u.arcW = lcCycleArcAvoiding Ci u.vB u.uA [u.uB, u.vA] := by
    unfold LcRunLvlSegsInput.arcW; rfl
  have hv12_le : v12.length ≤ 4 * u.S + 2 := by wr_omega
  have he12_le : e12.length ≤ 4 * u.S := by wr_omega
  have hMidB_le : u.midB.edges.length ≤ 3 * u.S := by wr_omega
  have hMidBV_le : u.midB.verts.length ≤ 3 * u.S + 1 := by wr_omega
  have hUnfRO : lcRunLvlSegsRO u pCyl pCropDesc pRectDesc pPrepBuf pCutOut =
      Assn.list pCyl (encParts u.ls) * Assn.list pCropDesc u.dCrop * Assn.list pRectDesc u.dRect *
      Assn.list u.pBX0 u.bX0 * Assn.list u.pBY0 u.bY0 * Assn.list u.pSelAll u.selAll *
      Assn.list u.pRailsS (Transaction.mk u.rails_S).encode *
      Assn.list (pPrepBuf + 3 * u.nG + 2 * u.mG) (lcRunTxPathOffs u.rails_S) *
      Assn.list pCutOut [u.axA, u.ayA, u.axB, u.ayB, u.uA, u.vA, u.uB, u.vB] := by
    unfold lcRunLvlSegsRO; rfl
  have hUnfMid : lcRunLvlSegsMidOut u pSegBuf =
      Assn.block pSegBuf (2 * u.S + 1) *
      Assn.list (pSegBuf + 2 * u.S + 1) v12 *
      Assn.free (pSegBuf + 2 * u.S + 1 + v12.length) (8 * u.S + 4 - v12.length) *
      Assn.list (pSegBuf + 10 * u.S + 5) e12 *
      Assn.free (pSegBuf + 10 * u.S + 5 + e12.length) (8 * u.S - e12.length) *
      Assn.list (pSegBuf + 18 * u.S + 5) [0, u.midA.verts.length, v12.length, 0, 0] *
      Assn.list (pSegBuf + 18 * u.S + 10) [0, u.midA.edges.length, e12.length, 0, 0] := by
    unfold lcRunLvlSegsMidOut; rfl
  sep_apply hUnfRO
  sep_apply hUnfMid
  -- Read scalars from descriptors, selAll, cutOut, bX0, bY0, pSegVO[2], pSegEO[2]
  have hCr26' : u.dCrop[26]'(by wr_omega) = u.g := by rw [← getElem!_pos u.dCrop 26 (by wr_omega)]; exact hCr26
  have hCr20' : u.dCrop[20]'(by wr_omega) = u.pBX0 := by rw [← getElem!_pos u.dCrop 20 (by wr_omega)]; exact hCr20
  have hCr21' : u.dCrop[21]'(by wr_omega) = u.pBY0 := by rw [← getElem!_pos u.dCrop 21 (by wr_omega)]; exact hCr21
  have hRc2' : u.dRect[2]'(by wr_omega) = u.pSelAll := by rw [← getElem!_pos u.dRect 2 (by wr_omega)]; exact hRc2
  have hRc3' : u.dRect[3]'(by wr_omega) = u.pRailsS := by rw [← getElem!_pos u.dRect 3 (by wr_omega)]; exact hRc3
  sep_step; rw [hCr26'] at hg; subst g
  sep_step; rw [hCr20'] at hpBX0; subst pBX0
  sep_step; rw [hCr21'] at hpBY0; subst pBY0
  sep_step; rw [hRc2'] at hpSelAll; subst pSelAll
  sep_step; rw [hRc3'] at hpRailsS; subst pRailsS
  sep_step; subst pRailOffs
  sep_step; subst rB_1
  sep_step; have hjB_e : jB_1 = jB := by rw [hjB_1]; exact (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  subst hjB_e
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at haxB_1; subst axB
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hayB_1; subst ayB
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at huA; subst uA
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hvA; subst vA
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at huB; subst uB
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hvB; subst vB
  sep_step; have hbxB_e : bxB_1 = bxB := by rw [hbxB_1]; exact (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  subst hbxB_e
  sep_step; have hbyB_e : byB_1 = byB := by rw [hbyB_1]; exact (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  subst hbyB_e
  clear hCr26' hCr20' hCr21' hRc2' hRc3'
  have hBox := (lcSepBox_eq (Assn.list pCropDesc u.dCrop * Assn.list pRectDesc u.dRect *
    Assn.list u.pBX0 u.bX0 * Assn.list u.pBY0 u.bY0 * Assn.list u.pSelAll u.selAll *
    Assn.list pCutOut [u.axA, u.ayA, u.axB, u.ayB, u.uA, u.vA, u.uB, u.vB])).symm
  sep_apply hBox
  sep_step; subst pSegVF
  sep_step; subst pSegEF
  sep_step; subst pSegVO
  sep_step; subst pSegEO
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hv12_1; subst v12_1
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at he12_1; subst e12_1
  -- Call 1: midB via `lcRunMidPath`
  have hXbV_le : partStart u.ls (9 + 2 * u.s + jB) + radXb.verts.length ≤ (encParts u.ls).length :=
    partStart_add_le u.ls (show 9 + 2 * u.s + jB < u.ls.length by wr_omega)
  have hYbV_le : partStart u.ls (9 + 2 * u.s + u.r + jB) + radYb.verts.length ≤ (encParts u.ls).length :=
    partStart_add_le u.ls (show 9 + 2 * u.s + u.r + jB < u.ls.length by wr_omega)
  have hXbE_le : partStart u.ls (9 + 2 * u.s + u.K + jB) + radXb.edges.length ≤ (encParts u.ls).length :=
    partStart_add_le u.ls (show 9 + 2 * u.s + u.K + jB < u.ls.length by wr_omega)
  have hYbE_le : partStart u.ls (9 + 2 * u.s + u.K + u.r + jB) + radYb.edges.length ≤ (encParts u.ls).length :=
    partStart_add_le u.ls (show 9 + 2 * u.s + u.K + u.r + jB < u.ls.length by wr_omega)
  sep_step; have hstXbV' : stXbV = partStart u.ls (9 + 2 * u.s + jB) := by
    rw [hstXbV]; convert lcRunLvlSegs_encParts_start u.ls (show 9 + 2 * u.s + jB < u.ls.length by wr_omega) using 2; wr_omega
  subst hstXbV'
  sep_step; have hstYbV' : stYbV = partStart u.ls (9 + 2 * u.s + u.r + jB) := by
    rw [hstYbV]; convert lcRunLvlSegs_encParts_start u.ls (show 9 + 2 * u.s + u.r + jB < u.ls.length by wr_omega) using 2; wr_omega
  subst hstYbV'
  sep_step; have hstXbE' : stXbE = partStart u.ls (9 + 2 * u.s + u.K + jB) := by
    rw [hstXbE]; convert lcRunLvlSegs_encParts_start u.ls (show 9 + 2 * u.s + u.K + jB < u.ls.length by wr_omega) using 2; wr_omega
  subst hstXbE'
  sep_step; have hstYbE' : stYbE = partStart u.ls (9 + 2 * u.s + u.K + u.r + jB) := by
    rw [hstYbE]; convert lcRunLvlSegs_encParts_start u.ls (show 9 + 2 * u.s + u.K + u.r + jB < u.ls.length by wr_omega) using 2; wr_omega
  subst hstYbE'
  have hOffsL : (lcRunTxPathOffs u.rails_S).length = 8 * u.n := by simp [lcRunTxPathOffs, hRlL]
  have hTxB := lcRunLvlSegs_tx_split_path u.pRailsS u.rails_S (k := rB) (by wr_omega)
  have hoffB_le := lcRunLvlSegs_tx_off_le u.rails_S (k := rB) (by wr_omega)
  wr_set offBv := (lcRunTxPathOffs u.rails_S).getD rB 0
  sep_step; have hoffB' : offB = offBv := by
    rw [hoffB]; exact (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  subst hoffB'
  sep_apply hTxB
  sep_step; subst vLB
  sep_step; subst eLB
  have hSpB := lcRunLvlSegs_encParts_split4 pCyl u.ls
    (show 9 + 2 * u.s + jB < 9 + 2 * u.s + u.r + jB by wr_omega)
    (show 9 + 2 * u.s + u.r + jB < 9 + 2 * u.s + u.K + jB by wr_omega)
    (show 9 + 2 * u.s + u.K + jB < 9 + 2 * u.s + u.K + u.r + jB by wr_omega)
    (show 9 + 2 * u.s + u.K + u.r + jB < u.ls.length by wr_omega)
  sep_apply hSpB
  have hPeelVF3 : Assn.free (pSegBuf + 2 * u.S + 1 + v12.length) (8 * u.S + 4 - v12.length) =
      Assn.free (pSegBuf + 2 * u.S + 1 + v12.length) u.midB.verts.length *
      Assn.free (pSegBuf + 2 * u.S + 1 + v12.length + u.midB.verts.length)
        (8 * u.S + 4 - v12.length - u.midB.verts.length) := by
    rw [← lcRunLvlSegs_free_peel]; congr 1; wr_omega
  have hPeelEF3 : Assn.free (pSegBuf + 10 * u.S + 5 + e12.length) (8 * u.S - e12.length) =
      Assn.free (pSegBuf + 10 * u.S + 5 + e12.length) u.midB.edges.length *
      Assn.free (pSegBuf + 10 * u.S + 5 + e12.length + u.midB.edges.length)
        (8 * u.S - e12.length - u.midB.edges.length) := by
    rw [← lcRunLvlSegs_free_peel]; congr 1; wr_omega
  sep_apply hPeelVF3
  sep_apply hPeelEF3
  have hMidB_V_lt : u.pRailsS + offBv + 1 + railB.verts.length < 2 ^ w := by
    change u.pRailsS + offBv + 1 + (u.rails_S.getD rB ⟨[], []⟩).verts.length < 2 ^ w; wr_omega
  have hMidB_E_lt : u.pRailsS + offBv + 2 + (u.rails_S.getD rB ⟨[], []⟩).verts.length + railB.edges.length < 2 ^ w := by
    change u.pRailsS + offBv + 2 + (u.rails_S.getD rB ⟨[], []⟩).verts.length +
      (u.rails_S.getD rB ⟨[], []⟩).edges.length < 2 ^ w; wr_omega
  sep_step from (⟨radXb, u.axB, bxB, railB, radYb, u.ayB, byB, u.midB.verts.length, u.midB.edges.length⟩ : LcRunMidPathInput)
  sep_apply hSpB.symm
  sep_apply hTxB.symm
  have hMidBV_rw : Assn.list (pSegBuf + 2 * u.S + 1 + v12.length)
      (lcMidPath radXb u.axB bxB railB radYb u.ayB byB).verts =
      Assn.list (pSegBuf + 2 * u.S + 1 + v12.length) u.midB.verts := by rw [hMidB_eq]
  have hMidBE_rw : Assn.list (pSegBuf + 10 * u.S + 5 + e12.length)
      (lcMidPath radXb u.axB bxB railB radYb u.ayB byB).edges =
      Assn.list (pSegBuf + 10 * u.S + 5 + e12.length) u.midB.edges := by rw [hMidB_eq]
  have hMidBBV_rw : Assn.free (pSegBuf + 2 * u.S + 1 + v12.length + (lcMidPath radXb u.axB bxB railB radYb u.ayB byB).verts.length)
      (u.midB.verts.length - (lcMidPath radXb u.axB bxB railB radYb u.ayB byB).verts.length) = Assn.emp := by
    rw [← hMidB_eq, Nat.sub_self]; rfl
  have hMidBBE_rw : Assn.free (pSegBuf + 10 * u.S + 5 + e12.length + (lcMidPath radXb u.axB bxB railB radYb u.ayB byB).edges.length)
      (u.midB.edges.length - (lcMidPath radXb u.axB bxB railB radYb u.ayB byB).edges.length) = Assn.emp := by
    rw [← hMidB_eq, Nat.sub_self]; rfl
  rw [← hMidB_eq] at hlB
  sep_apply hMidBV_rw; sep_apply hMidBE_rw; sep_apply hMidBBV_rw; sep_apply hMidBBE_rw
  -- Call 2: arcW via `lcCycleArcAvoiding`
  sep_step; subst cVIdx
  sep_step; subst cEIdx
  have hstCV_g := lcRunLvlSegs_encParts_start u.ls (show 9 + u.g + 1 + u.i < u.ls.length by wr_omega)
  have henCV_g := lcRunLvlSegs_encParts_end u.ls (show 9 + u.g + 1 + u.i < u.ls.length by wr_omega)
  have hstCE_g := lcRunLvlSegs_encParts_start u.ls (show 9 + u.s + u.g + 1 + u.i < u.ls.length by wr_omega)
  have hCV_le : partStart u.ls (9 + u.g + 1 + u.i) + Ci.verts.length ≤ (encParts u.ls).length :=
    partStart_add_le u.ls (show 9 + u.g + 1 + u.i < u.ls.length by wr_omega)
  have hCE_le : partStart u.ls (9 + u.s + u.g + 1 + u.i) + Ci.edges.length ≤ (encParts u.ls).length :=
    partStart_add_le u.ls (show 9 + u.s + u.g + 1 + u.i < u.ls.length by wr_omega)
  sep_step; have hstCV' : stCV = partStart u.ls (9 + u.g + 1 + u.i) := by
    rw [hstCV]; convert hstCV_g using 2; wr_omega
  subst hstCV'
  sep_step; have henCV' : enCV = partStart u.ls (9 + u.g + 1 + u.i) + Ci.verts.length := by
    rw [henCV]; convert henCV_g using 2; wr_omega
  subst henCV'
  sep_step; subst lenC
  sep_step; have hstCE' : stCE = partStart u.ls (9 + u.s + u.g + 1 + u.i) := by
    rw [hstCE]; convert hstCE_g using 2; wr_omega
  subst hstCE'
  have hSpCi := lcRun_encParts_split2 pCyl u.ls
    (show 9 + u.g + 1 + u.i < 9 + u.s + u.g + 1 + u.i by wr_omega)
    (show 9 + u.s + u.g + 1 + u.i < u.ls.length by wr_omega)
  sep_apply hSpCi
  have hPeelVF4 : Assn.free (pSegBuf + 2 * u.S + 1 + v12.length + u.midB.verts.length)
      (8 * u.S + 4 - v12.length - u.midB.verts.length) =
      Assn.free (pSegBuf + 2 * u.S + 1 + v12.length + u.midB.verts.length) (Ci.verts.length + 1) *
      Assn.free (pSegBuf + 2 * u.S + 1 + v12.length + u.midB.verts.length + (Ci.verts.length + 1))
        (8 * u.S + 4 - v12.length - u.midB.verts.length - (Ci.verts.length + 1)) := by
    rw [← lcRunLvlSegs_free_peel]; congr 1; wr_omega
  have hPeelEF4 : Assn.free (pSegBuf + 10 * u.S + 5 + e12.length + u.midB.edges.length)
      (8 * u.S - e12.length - u.midB.edges.length) =
      Assn.free (pSegBuf + 10 * u.S + 5 + e12.length + u.midB.edges.length) Ci.verts.length *
      Assn.free (pSegBuf + 10 * u.S + 5 + e12.length + u.midB.edges.length + Ci.verts.length)
        (8 * u.S - e12.length - u.midB.edges.length - Ci.verts.length) := by
    rw [← lcRunLvlSegs_free_peel]; congr 1; wr_omega
  sep_apply hPeelVF4
  sep_apply hPeelEF4
  sep_step from (⟨Ci, u.vB, u.uA, u.uB, u.vA⟩ : CycleArcInput)
  sep_apply hSpCi.symm
  have hArcWV_rw : Assn.list (pSegBuf + 2 * u.S + 1 + v12.length + u.midB.verts.length)
      (lcCycleArcAvoiding Ci u.vB u.uA [u.uB, u.vA]).verts =
      Assn.list (pSegBuf + 2 * u.S + 1 + v12.length + u.midB.verts.length) u.arcW.verts := by rw [harcW_eq]
  have hArcWE_rw : Assn.list (pSegBuf + 10 * u.S + 5 + e12.length + u.midB.edges.length)
      (lcCycleArcAvoiding Ci u.vB u.uA [u.uB, u.vA]).edges =
      Assn.list (pSegBuf + 10 * u.S + 5 + e12.length + u.midB.edges.length) u.arcW.edges := by rw [harcW_eq]
  have hArcWBV_rw : Assn.block (pSegBuf + 2 * u.S + 1 + v12.length + u.midB.verts.length +
      (lcCycleArcAvoiding Ci u.vB u.uA [u.uB, u.vA]).verts.length)
      (Ci.verts.length + 1 - (lcCycleArcAvoiding Ci u.vB u.uA [u.uB, u.vA]).verts.length) =
      Assn.block (pSegBuf + 2 * u.S + 1 + (v12.length + u.midB.verts.length) + u.arcW.verts.length)
      (Ci.verts.length + 1 - u.arcW.verts.length) := by rw [harcW_eq]; congr 1; wr_omega
  have hArcWBE_rw : Assn.block (pSegBuf + 10 * u.S + 5 + e12.length + u.midB.edges.length +
      (lcCycleArcAvoiding Ci u.vB u.uA [u.uB, u.vA]).edges.length)
      (Ci.verts.length - (lcCycleArcAvoiding Ci u.vB u.uA [u.uB, u.vA]).edges.length) =
      Assn.block (pSegBuf + 10 * u.S + 5 + (e12.length + u.midB.edges.length) + u.arcW.edges.length)
      (Ci.verts.length - u.arcW.edges.length) := by rw [harcW_eq]; congr 1; wr_omega
  rw [← harcW_eq] at hlW
  sep_apply hArcWV_rw; sep_apply hArcWE_rw; sep_apply hArcWBV_rw; sep_apply hArcWBE_rw
  -- Write `pSegVO[3..4]` and `pSegEO[3..4]`
  sep_step; sep_step; sep_step; sep_step
  -- Merge into `lcRunLvlSegsOut`, unbox RO, and return `e12 + lB + lW`
  sep_apply merge_3_lists (pSegBuf + 2 * u.S + 1) v12 u.midB.verts u.arcW.verts
  sep_apply merge_3_lists (pSegBuf + 10 * u.S + 5) e12 u.midB.edges u.arcW.edges
  have hFreeV_rw : Assn.free (pSegBuf + 2 * u.S + 1 + v12.length + u.midB.verts.length + (Ci.verts.length + 1))
      (8 * u.S + 4 - v12.length - u.midB.verts.length - (Ci.verts.length + 1)) =
      Assn.free (pSegBuf + 2 * u.S + 1 + (v12.length + u.midB.verts.length) + (Ci.verts.length + 1))
      (8 * u.S + 4 - (v12.length + u.midB.verts.length) - (Ci.verts.length + 1)) := by
    congr 1 <;> wr_omega
  have hFreeE_rw : Assn.free (pSegBuf + 10 * u.S + 5 + e12.length + u.midB.edges.length + Ci.verts.length)
      (8 * u.S - e12.length - u.midB.edges.length - Ci.verts.length) =
      Assn.free (pSegBuf + 10 * u.S + 5 + (e12.length + u.midB.edges.length) + Ci.verts.length)
      (8 * u.S - (e12.length + u.midB.edges.length) - Ci.verts.length) := by
    congr 1 <;> wr_omega
  sep_apply hFreeV_rw; sep_apply hFreeE_rw
  sep_apply merge_tail_block (pSegBuf + 2 * u.S + 1) (v12.length + u.midB.verts.length) (8 * u.S + 4)
    u.arcW.verts.length (Ci.verts.length + 1) (by dsimp only [Ci] at *; wr_omega) (by wr_omega)
  sep_apply merge_tail_block (pSegBuf + 10 * u.S + 5) (e12.length + u.midB.edges.length) (8 * u.S)
    u.arcW.edges.length Ci.verts.length harcWE (by wr_omega)
  sep_apply hBox.symm
  sep_apply hUnfRO.symm
  have hPackOut :
      Assn.block pSegBuf (2 * u.S + 1) *
      Assn.list (pSegBuf + 2 * u.S + 1) (v12 ++ u.midB.verts ++ u.arcW.verts) *
      Assn.block (pSegBuf + 2 * u.S + 1 + (v12.length + u.midB.verts.length + u.arcW.verts.length))
        (8 * u.S + 4 - (v12.length + u.midB.verts.length + u.arcW.verts.length)) *
      Assn.list (pSegBuf + 10 * u.S + 5) (e12 ++ u.midB.edges ++ u.arcW.edges) *
      Assn.block (pSegBuf + 10 * u.S + 5 + (e12.length + u.midB.edges.length + u.arcW.edges.length))
        (8 * u.S - (e12.length + u.midB.edges.length + u.arcW.edges.length)) *
      Assn.list (pSegBuf + 18 * u.S + 5)
        (([0, u.midA.verts.length, v12.length, 0, 0].set 3 (v12.length + u.midB.edges.length + 1)).set 4
          (v12.length + u.midB.edges.length + 1 + u.arcW.edges.length + 1)) *
      Assn.list (pSegBuf + 18 * u.S + 10)
        (([0, u.midA.edges.length, e12.length, 0, 0].set 3 (e12.length + u.midB.edges.length)).set 4
          (e12.length + u.midB.edges.length + u.arcW.edges.length)) =
      lcRunLvlSegsOut u pSegBuf := by
    rw [list_set_tail2, list_set_tail2]
    unfold lcRunLvlSegsOut LcRunLvlSegsInput.segs
    have hOffs := glueSegOffs4 u.midA u.arcG.reverse u.midB u.arcW
    simp only [hOffs.1, hOffs.2, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hVF : v12 ++ u.midB.verts ++ u.arcW.verts =
        u.midA.verts ++ (u.arcG.reverse.verts ++ (u.midB.verts ++ u.arcW.verts)) := by
      simp [v12, List.append_assoc]
    have hEF : e12 ++ u.midB.edges ++ u.arcW.edges =
        u.midA.edges ++ (u.arcG.reverse.edges ++ (u.midB.edges ++ u.arcW.edges)) := by
      simp [e12, List.append_assoc]
    have hVL : v12.length + u.midB.verts.length + u.arcW.verts.length =
        (u.midA.verts ++ (u.arcG.reverse.verts ++ (u.midB.verts ++ u.arcW.verts))).length := by
      rw [← hVF]; simp only [List.length_append]
    have hEL' : e12.length + u.midB.edges.length + u.arcW.edges.length =
        (u.midA.edges ++ (u.arcG.reverse.edges ++ (u.midB.edges ++ u.arcW.edges))).length := by
      rw [← hEF]; simp only [List.length_append]
    have hVOffEq :
        [0, u.midA.verts.length, v12.length, v12.length + u.midB.edges.length + 1,
          v12.length + u.midB.edges.length + 1 + u.arcW.edges.length + 1] =
        [0, u.midA.verts.length, u.midA.verts.length + u.arcG.reverse.verts.length,
          u.midA.verts.length + u.arcG.reverse.verts.length + u.midB.verts.length,
          u.midA.verts.length + u.arcG.reverse.verts.length + u.midB.verts.length + u.arcW.verts.length] := by
      simp only [Path.reverse, List.length_reverse, List.cons.injEq, true_and, and_true]
      exact ⟨by wr_omega, by wr_omega, by wr_omega⟩
    have hEOffEq :
        [0, u.midA.edges.length, e12.length, e12.length + u.midB.edges.length,
          e12.length + u.midB.edges.length + u.arcW.edges.length] =
        [0, u.midA.edges.length, u.midA.edges.length + u.arcG.reverse.edges.length,
          u.midA.edges.length + u.arcG.reverse.edges.length + u.midB.edges.length,
          u.midA.edges.length + u.arcG.reverse.edges.length + u.midB.edges.length + u.arcW.edges.length] := by
      simp only [Path.reverse, List.length_reverse, List.cons.injEq, true_and, and_true]
      exact ⟨by wr_omega, by wr_omega, by wr_omega⟩
    rw [hVOffEq, hEOffEq, hVF, hEF, hVL, hEL']
  sep_apply hPackOut
  have hRetEq : (gluePathsToCycle u.segs).edges.length =
      e12.length + u.midB.edges.length + u.arcW.edges.length := by
    simp [LcRunLvlSegsInput.segs, gluePathsToCycle, e12, Path.reverse, List.length_append]
    wr_omega
  dsimp only [lcCycleArcAvoidingCost, lcRunMidPathCost]
  sep_step

end MinorDecomp
