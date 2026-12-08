/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGluePiece
public import MinorDecomp.Nest.BandAlgoGlueHandle2Prims
public import MinorDecomp.Nest.BandAlgoPasteProcs
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Single-Chord Peeler, Glue-Flag Finder, and Map Emitter (`lhRunSphPeelEmitChord`)

Three-call reusable sub-procedure for Stage (d) of the handle letter program:
1. `lcPeelCycle`: peel map `M` along cycle `C` toward `f_side`, producing `(piece, side, otn, bdry)`.
2. `lhGlueFlagProc`: compute the handle glue flag `g = lhGlueFlag pc corner rev` on `piece`.
3. `bandEmitEncodedMap`: emit `piece.encode` at `pEnc`.

Carves `13 * M.F + C.length + 2` words from `hp`, writes `[pEnc, pSide, pOtn, g]` at `pOut4`,
and preserves every allocated word inside `Assn.block hp (13 * M.F + C.length + 2)` with zero
dropped cells.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Input index for `lhRunSphPeelEmitChord`. -/
structure LhRunSphPeelEmitChordInput where
  M : NodeMap
  C : List (Fin M.F)
  f_side : Fin M.F
  corner : ℕ
  rev : Bool

/-- Helper converting `lcPeelDet M C f_side` into a `LetterCrossChordDet` with identical `piece`,
`side`, `otn`, and `bdry` (so `lhGlueFlag` agrees identically with `lcBuildChordPiece`). -/
noncomputable def lhPeelToChord (M : NodeMap) (C : List (Fin M.F)) (f_side : Fin M.F) :
    LetterCrossChordDet :=
  let pl := lcPeelDet M C f_side
  { Φ := [], nds := [], i1 := 0, i2 := 0,
    piece := pl.1, side := pl.2.1, otn := pl.2.2.1, bdry := pl.2.2.2 }

/-- Heap space carved by `lhRunSphPeelEmitChord`: `13 * F + cycLen + 2`. -/
def lhRunSphPeelEmitChordSpace (F cycLen : ℕ) : ℕ :=
  13 * F + cycLen + 2

/-- Linear time bound of `lhRunSphPeelEmitChord` (including `2 * F` tank credits for `lcPeelCycle`). -/
def lhRunSphPeelEmitChordCost (F cycLen : ℕ) : ℕ :=
  lcPeelCycleCost F cycLen + lhGlueFlagProcCost F + (140 * F + 50) + 2 * F + 300

/-- Three-call chord peeler, glue-flag finder, and encoded-map emitter: peels `(M, C, f_side)`,
computes `g`, emits `piece.encode`, writes `[pEnc, pSide, pOtn, g]` at `pOut4`, and returns
`hp + 13 * F + cycLen + 2`. -/
wram_def lhRunSphPeelEmitChord (peelCycleP glueFlagP emitMapP : ℕ)
    (pT0, pT1, pT2, pLab, F, pCyc, cycLen, fSide, corner, rev, hp, pOut4) {
  pSide := hp
  pOtn := hp + 2 * F
  pEnc := pOtn + F
  pOnC := pEnc + (1 + 4 * F)
  pCycA := pOnC + F
  pKept := pCycA + cycLen
  pNT0 := pKept + F
  pNT1 := pNT0 + F
  pNT2 := pNT1 + F
  pNLab := pNT2 + F
  pBdry := pNLab + F
  pF := peelCycleP(pT0, pT1, pT2, pLab, F, pCyc, cycLen, fSide,
    pOnC, pSide, pCycA, pKept, pOtn, pNT0, pNT1, pNT2, pNLab, pBdry)
  bdry := mem[pBdry + 0]
  g := glueFlagP(pNT0, pNT1, pNLab, pF, bdry, corner, rev)
  encLen := emitMapP(pNT0, pNT1, pNT2, pNLab, pF, pEnc)
  mem[pOut4 + 0] := pEnc
  mem[pOut4 + 1] := pSide
  mem[pOut4 + 2] := pOtn
  mem[pOut4 + 3] := g
  ret := pBdry + 1
  return ret
}

/-- Specification of `lhRunSphPeelEmitChord`: preserves every allocated word inside
`Assn.block hp (13 * M.F + C.length + 2)` with zero dropped memory. -/
noncomputable def lhRunSphPeelEmitChordSpec (w : ℕ) : Spec LhRunSphPeelEmitChordInput where
  pre := fun x args =>
    let F := x.M.F
    let pl := lcPeelDet x.M x.C x.f_side
    let space := lhRunSphPeelEmitChordSpace F x.C.length
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pCyc : ℕ) (hp : ℕ) (pOut4 : ℕ),
      ⌜args = [pT0, pT1, pT2, pLab, F, pCyc, x.C.length, x.f_side.1,
          x.corner, x.rev.toNat, hp, pOut4] ∧
        x.M.IsValid ∧ x.M.eulerChar = 2 ∧ x.M.toMap.IsCycle x.C ∧
        pl.2.2.2 < pl.1.F ∧ pl.1.F ≤ F ∧
        pT0 + F < 2 ^ w ∧ pT1 + F < 2 ^ w ∧ pT2 + F < 2 ^ w ∧ pLab + F < 2 ^ w ∧
        pCyc + x.C.length < 2 ^ w ∧
        hp + space < 2 ^ w ∧ pOut4 + 4 < 2 ^ w ∧
        x.corner + 1 < 2 ^ w ∧ F + 4 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list pT0 (mapT0Table x.M.toMap) * Assn.list pT1 (mapT1Table x.M.toMap) *
      Assn.list pT2 (mapT2Table x.M.toMap) * Assn.list pLab (nodeMapLabEnc x.M) *
      Assn.list pCyc (x.C.map Fin.val) *
      Assn.free hp space * Assn.free pOut4 4
  post := fun x args ret =>
    let F := x.M.F
    let pc := lhPeelToChord x.M x.C x.f_side
    let g := lhGlueFlag pc x.corner x.rev
    let space := lhRunSphPeelEmitChordSpace F x.C.length
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pCyc : ℕ) (hp : ℕ) (pOut4 : ℕ) (junk : Assn),
      let pSide := hp
      let pOtn := hp + 2 * F
      let pEnc := hp + 3 * F
      ⌜args = [pT0, pT1, pT2, pLab, F, pCyc, x.C.length, x.f_side.1,
          x.corner, x.rev.toNat, hp, pOut4] ∧
        ret = hp + space ∧
        Assn.list pEnc pc.piece.encode * Assn.list pSide pc.side * Assn.list pOtn pc.otn * junk ≤
          Assn.block hp space⌝ *
      Assn.list pT0 (mapT0Table x.M.toMap) * Assn.list pT1 (mapT1Table x.M.toMap) *
      Assn.list pT2 (mapT2Table x.M.toMap) * Assn.list pLab (nodeMapLabEnc x.M) *
      Assn.list pCyc (x.C.map Fin.val) *
      Assn.list pEnc pc.piece.encode * Assn.list pSide pc.side * Assn.list pOtn pc.otn *
      junk *
      Assn.list pOut4 [pEnc, pSide, pOtn, g]

end

private lemma tab_eq_mapT0_cp (M : NodeMap) : tab M.F M.t0N = mapT0Table M.toMap := by
  apply List.ext_getElem (by simp [tab, mapT0Table])
  intro i hi _
  have hlt : i < M.F := by simpa [tab] using hi
  simp [tab, mapT0Table, Map.t0N, hlt]

private lemma tab_eq_mapT1_cp (M : NodeMap) : tab M.F M.t1N = mapT1Table M.toMap := by
  apply List.ext_getElem (by simp [tab, mapT1Table])
  intro i hi _
  have hlt : i < M.F := by simpa [tab] using hi
  simp [tab, mapT1Table, Map.t1N, hlt]

private lemma tab_eq_mapT2_cp (M : NodeMap) : tab M.F M.t2N = mapT2Table M.toMap := by
  apply List.ext_getElem (by simp [tab, mapT2Table])
  intro i hi _
  have hlt : i < M.F := by simpa [tab] using hi
  simp [tab, mapT2Table, Map.t2N, hlt]

private lemma tab_eq_labEnc_cp (M : NodeMap) : tab M.F M.labN = nodeMapLabEnc M := by
  apply List.ext_getElem (by simp [tab, nodeMapLabEnc])
  intro i hi _
  have hlt : i < M.F := by simpa [tab] using hi
  simp [tab, nodeMapLabEnc, NodeMap.labN, hlt]

private lemma free_split_cp (hp F cycLen pF : ℕ) (hpF : pF ≤ F) :
    Assn.free hp (13 * F + cycLen + 2) =
      Assn.free hp (F + F + 0) *
      Assn.free (hp + 2 * F) F *
      Assn.free (hp + 2 * F + F) (1 + 4 * pF) *
      Assn.free (hp + 2 * F + F + (1 + 4 * pF)) (4 * (F - pF)) *
      Assn.free (hp + 2 * F + F + (1 + 4 * F)) F *
      Assn.free (hp + 2 * F + F + (1 + 4 * F) + F) cycLen *
      Assn.free (hp + 2 * F + F + (1 + 4 * F) + F + cycLen) F *
      Assn.free (hp + 2 * F + F + (1 + 4 * F) + F + cycLen + F) F *
      Assn.free (hp + 2 * F + F + (1 + 4 * F) + F + cycLen + F + F) F *
      Assn.free (hp + 2 * F + F + (1 + 4 * F) + F + cycLen + F + F + F) F *
      Assn.free (hp + 2 * F + F + (1 + 4 * F) + F + cycLen + F + F + F + F) F *
      Assn.free (hp + 2 * F + F + (1 + 4 * F) + F + cycLen + F + F + F + F + F) 1 := by
  simp only [mul_assoc]
  rw [← Assn.free_add' (hp + 2 * F + F + (1 + 4 * F) + F + cycLen + F + F + F + F) F 1,
    ← Assn.free_add' (hp + 2 * F + F + (1 + 4 * F) + F + cycLen + F + F + F) F (F + 1),
    ← Assn.free_add' (hp + 2 * F + F + (1 + 4 * F) + F + cycLen + F + F) F (F + (F + 1)),
    ← Assn.free_add' (hp + 2 * F + F + (1 + 4 * F) + F + cycLen + F) F (F + (F + (F + 1))),
    ← Assn.free_add' (hp + 2 * F + F + (1 + 4 * F) + F + cycLen) F (F + (F + (F + (F + 1)))),
    ← Assn.free_add' (hp + 2 * F + F + (1 + 4 * F) + F) cycLen (F + (F + (F + (F + (F + 1))))),
    ← Assn.free_add' (hp + 2 * F + F + (1 + 4 * F)) F (cycLen + (F + (F + (F + (F + (F + 1)))))),
    ← mul_assoc (Assn.free (hp + 2 * F + F) (1 + 4 * pF)),
    ← Assn.free_add' (hp + 2 * F + F) (1 + 4 * pF) (4 * (F - pF)),
    show 1 + 4 * pF + 4 * (F - pF) = 1 + 4 * F by wr_omega,
    ← Assn.free_add' (hp + 2 * F + F) (1 + 4 * F) (F + (cycLen + (F + (F + (F + (F + (F + 1))))))),
    ← Assn.free_add' (hp + 2 * F) F ((1 + 4 * F) + (F + (cycLen + (F + (F + (F + (F + (F + 1)))))))),
    show F + F + 0 = 2 * F by wr_omega,
    ← Assn.free_add' hp (2 * F) (F + ((1 + 4 * F) + (F + (cycLen + (F + (F + (F + (F + (F + 1)))))))))]
  congr 1; wr_omega

private lemma free4_split_cp (p : ℕ) :
    Assn.free p 4 = (p ↦ 0) * ((p + 1) ↦ 0) * ((p + 2) ↦ 0) * ((p + 3) ↦ 0) := by
  simp [Assn.free, Assn.list, mul_assoc]

private lemma list4_eq_cp (p a0 a1 a2 a3 : ℕ) :
    (p ↦ a0) * ((p + 1) ↦ a1) * ((p + 2) ↦ a2) * ((p + 3) ↦ a3) =
      Assn.list p [a0, a1, a2, a3] := by
  simp [Assn.list, mul_assoc]

private lemma list_free_le_block_cp (a k n : ℕ) (l : List ℕ) (hl : l.length = k) (hkn : k ≤ n) :
    Assn.list a l * Assn.free (a + k) (n - k) ≤ Assn.block a n := by
  have h1 : Assn.list a l ≤ Assn.block a k := Assn.list_le_block hl
  have h2 : Assn.free (a + k) (n - k) ≤ Assn.block (a + k) (n - k) :=
    Assn.list_le_block List.length_replicate
  exact (Assn.mul_le_mul_of_le h1 h2).trans (by rw [← Assn.block_add, Nat.add_sub_of_le hkn])

private lemma block_pack_cp (hp F cycLen pF : ℕ) (hpF : pF ≤ F)
    (lSide lOtn lEnc lOnC lCycA lKept lNT0 lNT1 lNT2 lNLab lBdry : List ℕ)
    (hSide : lSide.length = F) (hOtn : lOtn.length = F)
    (hEnc : lEnc.length = 1 + 4 * pF) (hOnC : lOnC.length = F)
    (hCycA : lCycA.length = cycLen) (hKept : lKept.length = pF)
    (hT0 : lNT0.length = pF) (hT1 : lNT1.length = pF)
    (hT2 : lNT2.length = pF) (hLb : lNLab.length = pF) (hBd : lBdry.length = 1) :
    Assn.list (hp + 3 * F) lEnc * Assn.list hp lSide * Assn.list (hp + 2 * F) lOtn *
      (Assn.block (hp + F) F *
       Assn.free (hp + 3 * F + (1 + 4 * pF)) (4 * (F - pF)) *
       Assn.list (hp + 7 * F + 1) lOnC *
       Assn.list (hp + 8 * F + 1) lCycA *
       (Assn.list (hp + 8 * F + 1 + cycLen) lKept *
        Assn.free (hp + 8 * F + 1 + cycLen + pF) (F - pF)) *
       (Assn.list (hp + 9 * F + 1 + cycLen) lNT0 *
        Assn.free (hp + 9 * F + 1 + cycLen + pF) (F - pF)) *
       (Assn.list (hp + 10 * F + 1 + cycLen) lNT1 *
        Assn.free (hp + 10 * F + 1 + cycLen + pF) (F - pF)) *
       (Assn.list (hp + 11 * F + 1 + cycLen) lNT2 *
        Assn.free (hp + 11 * F + 1 + cycLen + pF) (F - pF)) *
       (Assn.list (hp + 12 * F + 1 + cycLen) lNLab *
        Assn.free (hp + 12 * F + 1 + cycLen + pF) (F - pF)) *
       Assn.list (hp + 13 * F + 1 + cycLen) lBdry) ≤
      Assn.block hp (13 * F + cycLen + 2) := by
  have hB0 : Assn.list hp lSide ≤ Assn.block hp F := Assn.list_le_block hSide
  have hB1 : Assn.list (hp + 2 * F) lOtn ≤ Assn.block (hp + 2 * F) F := Assn.list_le_block hOtn
  have hB2 : Assn.list (hp + 3 * F) lEnc * Assn.free (hp + 3 * F + (1 + 4 * pF)) (4 * (F - pF)) ≤
      Assn.block (hp + 3 * F) (1 + 4 * F) := by
    have h := list_free_le_block_cp (hp + 3 * F) (1 + 4 * pF) (1 + 4 * F) lEnc hEnc (by wr_omega)
    simpa only [show 1 + 4 * F - (1 + 4 * pF) = 4 * (F - pF) by wr_omega] using h
  have hB3 : Assn.list (hp + 7 * F + 1) lOnC ≤ Assn.block (hp + 7 * F + 1) F :=
    Assn.list_le_block hOnC
  have hB4 : Assn.list (hp + 8 * F + 1) lCycA ≤ Assn.block (hp + 8 * F + 1) cycLen :=
    Assn.list_le_block hCycA
  have hB5 := list_free_le_block_cp (hp + 8 * F + 1 + cycLen) pF F lKept hKept hpF
  have hB6 := list_free_le_block_cp (hp + 9 * F + 1 + cycLen) pF F lNT0 hT0 hpF
  have hB7 := list_free_le_block_cp (hp + 10 * F + 1 + cycLen) pF F lNT1 hT1 hpF
  have hB8 := list_free_le_block_cp (hp + 11 * F + 1 + cycLen) pF F lNT2 hT2 hpF
  have hB9 := list_free_le_block_cp (hp + 12 * F + 1 + cycLen) pF F lNLab hLb hpF
  have hB10 : Assn.list (hp + 13 * F + 1 + cycLen) lBdry ≤
      Assn.block (hp + 13 * F + 1 + cycLen) 1 := Assn.list_le_block hBd
  have hcomb :
      Assn.block hp F * Assn.block (hp + F) F * Assn.block (hp + 2 * F) F *
      Assn.block (hp + 3 * F) (1 + 4 * F) * Assn.block (hp + 7 * F + 1) F *
      Assn.block (hp + 8 * F + 1) cycLen * Assn.block (hp + 8 * F + 1 + cycLen) F *
      Assn.block (hp + 9 * F + 1 + cycLen) F * Assn.block (hp + 10 * F + 1 + cycLen) F *
      Assn.block (hp + 11 * F + 1 + cycLen) F * Assn.block (hp + 12 * F + 1 + cycLen) F *
      Assn.block (hp + 13 * F + 1 + cycLen) 1 =
      Assn.block hp (13 * F + cycLen + 2) := by
    rw [← Assn.block_add hp F F,
      show F + F = 2 * F by wr_omega,
      ← Assn.block_add hp (2 * F) F,
      show 2 * F + F = 3 * F by wr_omega,
      ← Assn.block_add hp (3 * F) (1 + 4 * F),
      show 3 * F + (1 + 4 * F) = 7 * F + 1 by wr_omega,
      show hp + 7 * F + 1 = hp + (7 * F + 1) by wr_omega,
      ← Assn.block_add hp (7 * F + 1) F,
      show 7 * F + 1 + F = 8 * F + 1 by wr_omega,
      show hp + 8 * F + 1 = hp + (8 * F + 1) by wr_omega,
      ← Assn.block_add hp (8 * F + 1) cycLen,
      show hp + (8 * F + 1) + cycLen = hp + (8 * F + 1 + cycLen) by wr_omega,
      ← Assn.block_add hp (8 * F + 1 + cycLen) F,
      show 8 * F + 1 + cycLen + F = 9 * F + 1 + cycLen by wr_omega,
      show hp + 9 * F + 1 + cycLen = hp + (9 * F + 1 + cycLen) by wr_omega,
      ← Assn.block_add hp (9 * F + 1 + cycLen) F,
      show 9 * F + 1 + cycLen + F = 10 * F + 1 + cycLen by wr_omega,
      show hp + 10 * F + 1 + cycLen = hp + (10 * F + 1 + cycLen) by wr_omega,
      ← Assn.block_add hp (10 * F + 1 + cycLen) F,
      show 10 * F + 1 + cycLen + F = 11 * F + 1 + cycLen by wr_omega,
      show hp + 11 * F + 1 + cycLen = hp + (11 * F + 1 + cycLen) by wr_omega,
      ← Assn.block_add hp (11 * F + 1 + cycLen) F,
      show 11 * F + 1 + cycLen + F = 12 * F + 1 + cycLen by wr_omega,
      show hp + 12 * F + 1 + cycLen = hp + (12 * F + 1 + cycLen) by wr_omega,
      ← Assn.block_add hp (12 * F + 1 + cycLen) F,
      show 12 * F + 1 + cycLen + F = 13 * F + 1 + cycLen by wr_omega,
      show hp + 13 * F + 1 + cycLen = hp + (13 * F + 1 + cycLen) by wr_omega,
      ← Assn.block_add hp (13 * F + 1 + cycLen) 1]
    congr 1; wr_omega
  calc _ = Assn.list hp lSide * Assn.block (hp + F) F * Assn.list (hp + 2 * F) lOtn *
          (Assn.list (hp + 3 * F) lEnc * Assn.free (hp + 3 * F + (1 + 4 * pF)) (4 * (F - pF))) *
          Assn.list (hp + 7 * F + 1) lOnC * Assn.list (hp + 8 * F + 1) lCycA *
          (Assn.list (hp + 8 * F + 1 + cycLen) lKept *
            Assn.free (hp + 8 * F + 1 + cycLen + pF) (F - pF)) *
          (Assn.list (hp + 9 * F + 1 + cycLen) lNT0 *
            Assn.free (hp + 9 * F + 1 + cycLen + pF) (F - pF)) *
          (Assn.list (hp + 10 * F + 1 + cycLen) lNT1 *
            Assn.free (hp + 10 * F + 1 + cycLen + pF) (F - pF)) *
          (Assn.list (hp + 11 * F + 1 + cycLen) lNT2 *
            Assn.free (hp + 11 * F + 1 + cycLen + pF) (F - pF)) *
          (Assn.list (hp + 12 * F + 1 + cycLen) lNLab *
            Assn.free (hp + 12 * F + 1 + cycLen + pF) (F - pF)) *
          Assn.list (hp + 13 * F + 1 + cycLen) lBdry := by ac_rfl
    _ ≤ _ :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
            (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le hB0 le_rfl) hB1)
            hB2) hB3) hB4) hB5) hB6) hB7) hB8) hB9) hB10
    _ = Assn.block hp (13 * F + cycLen + 2) := hcomb

public section

set_option maxHeartbeats 1200000 in
/-- Correctness and linear cost of `lhRunSphPeelEmitChord`. -/
theorem lhRunSphPeelEmitChord_meets {w : ℕ} {p : Program} {fn peelCycleP glueFlagP emitMapP : ℕ}
    (hproc : p.procs[fn]? = some (lhRunSphPeelEmitChord peelCycleP glueFlagP emitMapP))
    (hPeel : Meets w p peelCycleP ((lcPeelCycleSpec w).withCost fun s _ =>
      lcPeelCycleCost s.M.F s.C.length))
    (hGlue : Meets w p glueFlagP ((lhGlueFlagProcSpec w).withCost fun x _ =>
      lhGlueFlagProcCost x.pc.piece.F))
    (hEmit : Meets w p emitMapP ((bandEmitEncodedMapSpec w).withCost fun x _ =>
      140 * x.1.F + 50)) :
    Meets w p fn ((lhRunSphPeelEmitChordSpec w).withCost fun x _ =>
      lhRunSphPeelEmitChordCost x.M.F x.C.length) := by
  sep_enter x with hMval hMchi hCcyc hBdryLt hPFle hpT0 hpT1 hpT2 hpLb hpCyc hhpW hpOutW
    hCorW hF4W hw4
  rcases x with ⟨M, C, f_side, corner, rev⟩
  dsimp only [lhRunSphPeelEmitChordSpace, lhRunSphPeelEmitChordCost] at *
  wr_set pl := lcPeelDet M C f_side with hplDef
  wr_set pc := lhPeelToChord M C f_side with hpcDef
  have hpcPiece : pc.piece = pl.1 := rfl
  have hpcSide : pc.side = pl.2.1 := rfl
  have hpcOtn : pc.otn = pl.2.2.1 := rfl
  have hpcBdry : pc.bdry = pl.2.2.2 := rfl
  sep_apply free_split_cp hp M.F C.length pl.1.F hPFle
  sep_apply free4_split_cp pOut4
  -- Convert `Assn.free hp (M.F + M.F + 0)` into `Assn.tank hp (M.F + M.F + 0)` using `2 * M.F` credits
  sep_apply (show Assn.free hp (M.F + M.F + 0) =
      Assn.tank hp (M.F + M.F + 0) * $ (-((M.F + M.F + 0 : ℕ) : ℤ)) by
    rw [Assn.tank, mul_assoc, Assn.credits_mul_credits_neg, mul_one])
  sep_step -- pSide := hp
  sep_step -- pOtn := hp + 2 * F
  sep_step -- pEnc := pOtn + F
  sep_step -- pOnC := pEnc + (1 + 4 * F)
  sep_step -- pCycA := pOnC + F
  sep_step -- pKept := pCycA + cycLen
  sep_step -- pNT0 := pKept + F
  sep_step -- pNT1 := pNT0 + F
  sep_step -- pNT2 := pNT1 + F
  sep_step -- pNLab := pNT2 + F
  sep_step -- pBdry := pNLab + F
  -- Call 1: lcPeelCycle
  sep_step from (⟨M, C, f_side, 0⟩ : PeelMapInput)
  sep_step -- bdry := mem[pBdry + 0]
  -- Rewrite peeled tables to `tab pl.1.F pl.1.*` for `lhGlueFlagProc` and `bandEmitEncodedMap`
  rw [← tab_eq_mapT0_cp pl.1, ← tab_eq_mapT1_cp pl.1, ← tab_eq_mapT2_cp pl.1,
    ← tab_eq_labEnc_cp pl.1]
  -- Call 2: lhGlueFlagProc
  have hBdryLt' : pc.bdry < pc.piece.F := hBdryLt
  have hpF_eq : pF = pc.piece.F := hpF
  have hbdry_eq : bdry = pc.bdry := by simpa [hpcBdry] using hbdry
  have hpNT0W : pNT0 + pc.piece.F < 2 ^ w := by rw [hpcPiece]; wr_omega
  have hpNT1W : pNT1 + pc.piece.F < 2 ^ w := by rw [hpcPiece]; wr_omega
  have hpNLabW : pNLab + pc.piece.F < 2 ^ w := by rw [hpcPiece]; wr_omega
  have hpFW : pc.piece.F < 2 ^ w := by rw [hpcPiece]; wr_omega
  sep_step from (⟨pc, hBdryLt', pc.piece.F, corner, rev⟩ : HandleGlueFlagInput)
  -- Call 3: bandEmitEncodedMap
  have hEmitW1 : pl.1.F + 4 < 2 ^ w := by wr_omega
  have hEmitW2 : pEnc + 1 + 4 * pl.1.F < 2 ^ w := by wr_omega
  sep_step from (pl.1, pl.1.F)
  sep_step -- mem[pOut4 + 0] := pEnc
  sep_step -- mem[pOut4 + 1] := pSide
  sep_step -- mem[pOut4 + 2] := pOtn
  sep_step -- mem[pOut4 + 3] := g
  sep_step -- ret := pBdry + 1
  -- Package 4-word output and junk block
  have hpOtnEq : pOtn = hp + 2 * M.F := by wr_omega
  have hpEncEq : pEnc = hp + 3 * M.F := by wr_omega
  have hpOnCEq : pOnC = hp + 7 * M.F + 1 := by wr_omega
  have hpCycAEq : pCycA = hp + 8 * M.F + 1 := by wr_omega
  have hpKeptEq : pKept = hp + 8 * M.F + 1 + C.length := by wr_omega
  have hpNT0Eq : pNT0 = hp + 9 * M.F + 1 + C.length := by wr_omega
  have hpNT1Eq : pNT1 = hp + 10 * M.F + 1 + C.length := by wr_omega
  have hpNT2Eq : pNT2 = hp + 11 * M.F + 1 + C.length := by wr_omega
  have hpNLabEq : pNLab = hp + 12 * M.F + 1 + C.length := by wr_omega
  have hpBdryEq : pBdry = hp + 13 * M.F + 1 + C.length := by wr_omega
  have hRetEq : pBdry + 1 = hp + (13 * M.F + C.length + 2) := by wr_omega
  sep_apply list4_eq_cp pOut4 pEnc hp pOtn (lhGlueFlag pc corner rev)
  rw [hpEncEq, hpOtnEq, hpOnCEq, hpCycAEq, hpKeptEq, hpNT0Eq, hpNT1Eq, hpNT2Eq,
    hpNLabEq, hpBdryEq]
  -- Length facts for block packing
  have hSideL : pl.2.1.length = M.F := by simp [pl, lcPeelDet, lcSideMaskDet]
  have hOtnL : pl.2.2.1.length = M.F := by
    change (oldToNewPrefix M.toMap (lcSideMaskDet M.toMap C f_side) M.F).length = M.F
    exact oldToNewPrefix_length M.toMap _ M.F
  have hEncL : pl.1.encode.length = 1 + 4 * pl.1.F := by simp [NodeMap.encode, Map.encode]; wr_omega
  have hOnCL : (cycleMarkArray M.toMap C).length = M.F := by simp [cycleMarkArray]
  have hCycAL : ((alignCycleBySideDet M.toMap C pl.2.1).map Fin.val).length = C.length := by
    simp [alignCycleBySideDet]
  have hKeptL : ((keptFlagsBySide M.toMap pl.2.1).map Fin.val).length = pl.1.F := by
    simp [pl, lcPeelDet, concretePeelMap]
  have hT0L : (tab pl.1.F pl.1.t0N).length = pl.1.F := by simp [tab]
  have hT1L : (tab pl.1.F pl.1.t1N).length = pl.1.F := by simp [tab]
  have hT2L : (tab pl.1.F pl.1.t2N).length = pl.1.F := by simp [tab]
  have hLbL : (tab pl.1.F pl.1.labN).length = pl.1.F := by simp [tab]
  have hBlk := block_pack_cp hp M.F C.length pl.1.F hPFle
    pl.2.1 pl.2.2.1 pl.1.encode (cycleMarkArray M.toMap C)
    ((alignCycleBySideDet M.toMap C pl.2.1).map Fin.val)
    ((keptFlagsBySide M.toMap pl.2.1).map Fin.val)
    (tab pl.1.F pl.1.t0N) (tab pl.1.F pl.1.t1N) (tab pl.1.F pl.1.t2N) (tab pl.1.F pl.1.labN)
    [pl.2.2.2] hSideL hOtnL hEncL hOnCL hCycAL hKeptL hT0L hT1L hT2L hLbL rfl
  have hGlueMono : lhGlueFlagProcCost pl.1.F ≤ lhGlueFlagProcCost M.F := by
    unfold lhGlueFlagProcCost; wr_omega
  have hTank0 : Assn.tank (hp + (M.F + M.F)) 0 = (1 : Assn) := by
    simp [Assn.tank, Assn.free]
  sep_apply hTank0
  let junk : Assn :=
    Assn.block (hp + M.F) M.F *
    Assn.free (hp + 3 * M.F + (1 + 4 * pl.1.F)) (4 * (M.F - pl.1.F)) *
    Assn.list (hp + 7 * M.F + 1) (cycleMarkArray M.toMap C) *
    Assn.list (hp + 8 * M.F + 1) ((alignCycleBySideDet M.toMap C pl.2.1).map Fin.val) *
    (Assn.list (hp + 8 * M.F + 1 + C.length) ((keptFlagsBySide M.toMap pl.2.1).map Fin.val) *
     Assn.free (hp + 8 * M.F + 1 + C.length + pl.1.F) (M.F - pl.1.F)) *
    (Assn.list (hp + 9 * M.F + 1 + C.length) (tab pl.1.F pl.1.t0N) *
     Assn.free (hp + 9 * M.F + 1 + C.length + pl.1.F) (M.F - pl.1.F)) *
    (Assn.list (hp + 10 * M.F + 1 + C.length) (tab pl.1.F pl.1.t1N) *
     Assn.free (hp + 10 * M.F + 1 + C.length + pl.1.F) (M.F - pl.1.F)) *
    (Assn.list (hp + 11 * M.F + 1 + C.length) (tab pl.1.F pl.1.t2N) *
     Assn.free (hp + 11 * M.F + 1 + C.length + pl.1.F) (M.F - pl.1.F)) *
    (Assn.list (hp + 12 * M.F + 1 + C.length) (tab pl.1.F pl.1.labN) *
     Assn.free (hp + 12 * M.F + 1 + C.length + pl.1.F) (M.F - pl.1.F)) *
    Assn.list (hp + 13 * M.F + 1 + C.length) [pl.2.2.2]
  sep_apply (show Assn.block (hp + M.F) M.F *
      Assn.free (hp + 2 * M.F + M.F + (1 + 4 * pl.1.F)) (4 * (M.F - pl.1.F)) *
      Assn.list (hp + 7 * M.F + 1) (cycleMarkArray M.toMap C) *
      Assn.list (hp + 8 * M.F + 1) ((alignCycleBySideDet M.toMap C pl.2.1).map Fin.val) *
      Assn.list (hp + 8 * M.F + 1 + C.length) ((keptFlagsBySide M.toMap pl.2.1).map Fin.val) *
      Assn.free (hp + 8 * M.F + 1 + C.length + pl.1.F) (M.F - pl.1.F) *
      Assn.list (hp + 9 * M.F + 1 + C.length) (tab pl.1.F pl.1.t0N) *
      Assn.free (hp + 9 * M.F + 1 + C.length + pl.1.F) (M.F - pl.1.F) *
      Assn.list (hp + 10 * M.F + 1 + C.length) (tab pl.1.F pl.1.t1N) *
      Assn.free (hp + 10 * M.F + 1 + C.length + pl.1.F) (M.F - pl.1.F) *
      Assn.list (hp + 11 * M.F + 1 + C.length) (tab pl.1.F pl.1.t2N) *
      Assn.free (hp + 11 * M.F + 1 + C.length + pl.1.F) (M.F - pl.1.F) *
      Assn.list (hp + 12 * M.F + 1 + C.length) (tab pl.1.F pl.1.labN) *
      Assn.free (hp + 12 * M.F + 1 + C.length + pl.1.F) (M.F - pl.1.F) *
      Assn.list (hp + 13 * M.F + 1 + C.length) [pl.2.2.2] = junk by
    dsimp only [junk]
    rw [show hp + 2 * M.F + M.F = hp + 3 * M.F by wr_omega]
    ac_rfl)
  refine SE.ret (v := hp + (13 * M.F + C.length + 2)) (n := 2)
    ((EvalsTo.reg _).congr_val (by simp [argRegs]; wr_omega)) rfl rfl ?_
  sep_exists pT0, pT1, pT2, pLab, pCyc, hp, pOut4, junk
  rw [hpcPiece]; wr_omega

end

end MinorDecomp
