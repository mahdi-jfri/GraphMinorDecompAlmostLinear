/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunCropFam
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Header Reader and Descriptor Writers (`BandAlgoLetterHandleRunCropHdr`)

Implements and verifies three small, callee-free helper procedures for Stage (a) (`lhRunCrop`):

1. `lhRunCropReadHdr`: reads the 19 cylinder header scalars and part pointers from `idx.cylEnc`
   into a 19-word array `pHdr`.
2. `lhRunCropWriteScalars`: writes the 23 scalar entries (`0..22`) of `pt.desc idx` at `pDesc`.
3. `lhRunCropWritePtrs`: writes the 29 pointer entries (`23..51`) of `pt.desc idx` at `pDesc + 23`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. `lhRunCropReadHdr`: Read Cylinder Header Scalars and Part Pointers -/

@[expose] public section

/-- The 19-word header list extracted from `idx.cylEnc` at base `pCyl`. -/
noncomputable def lhRunCropHdrList (idx : Lemma107Idx) (hf : LhRunCropFacts idx) (pCyl : ℕ) : List ℕ :=
  let ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
  let g := idx.c + Wall.lemma106L idx.p + 1
  let r0 := idx.c + 1
  [idx.s, idx.K, idx.R.cells.length, idx.S.graph.n, idx.S.graph.m,
   pCyl + partStart ls 1, pCyl + partStart ls 3, idx.R.encode.length,
   1 + 4 * idx.R.map.F + 2,
   pCyl + partStart ls 4, idx.T.map.F, idx.T.outerFlag.1, idx.T.centerFlag.1,
   pCyl + partStart ls (9 + g), pCyl + partStart ls (9 + idx.s + g),
   (idx.C ⟨g, hf.hg_lt⟩).verts.length,
   pCyl + partStart ls (9 + r0), pCyl + partStart ls (9 + idx.s + r0),
   (idx.C ⟨r0, hf.hr0_lt⟩).verts.length]

/-- Read cylinder header scalars and part pointers from `pCyl` into `pHdr[0..18]`. -/
wram_def lhRunCropReadHdr (p, c, pCyl, pHdr) {
  st0 := mem[pCyl + 1]
  s := mem[pCyl + st0 + 0]
  K := mem[pCyl + st0 + 1]
  nc := mem[pCyl + st0 + 2]
  st1 := mem[pCyl + 2]
  pG := pCyl + st1
  n := mem[pCyl + st1 + 0]
  m := mem[pCyl + st1 + 1]
  st3 := mem[pCyl + 4]
  en3 := mem[pCyl + 5]
  rLen := en3 - st3
  pR := pCyl + st3
  fR := mem[pCyl + st3 + 0]
  cellsStart := 1 + 4 * fR + 2
  st4 := mem[pCyl + 5]
  pTM := pCyl + st4
  FT := mem[pCyl + st4 + 0]
  st5 := mem[pCyl + 6]
  outerFlag := mem[pCyl + st5 + 0]
  centerFlag := mem[pCyl + st5 + 1]
  g := c + p + 20
  r0 := c + 1
  stCgV := mem[pCyl + (9 + g) + 1]
  enCgV := mem[pCyl + (9 + g) + 2]
  lenCg := enCgV - stCgV
  pCgV := pCyl + stCgV
  stCgE := mem[pCyl + (9 + s + g) + 1]
  pCgE := pCyl + stCgE
  stCr0V := mem[pCyl + (9 + r0) + 1]
  enCr0V := mem[pCyl + (9 + r0) + 2]
  lenCr0 := enCr0V - stCr0V
  pCr0V := pCyl + stCr0V
  stCr0E := mem[pCyl + (9 + s + r0) + 1]
  pCr0E := pCyl + stCr0E
  mem[pHdr + 0] := s
  mem[pHdr + 1] := K
  mem[pHdr + 2] := nc
  mem[pHdr + 3] := n
  mem[pHdr + 4] := m
  mem[pHdr + 5] := pG
  mem[pHdr + 6] := pR
  mem[pHdr + 7] := rLen
  mem[pHdr + 8] := cellsStart
  mem[pHdr + 9] := pTM
  mem[pHdr + 10] := FT
  mem[pHdr + 11] := outerFlag
  mem[pHdr + 12] := centerFlag
  mem[pHdr + 13] := pCgV
  mem[pHdr + 14] := pCgE
  mem[pHdr + 15] := lenCg
  mem[pHdr + 16] := pCr0V
  mem[pHdr + 17] := pCr0E
  mem[pHdr + 18] := lenCr0
  return 0
}

/-- Cost of `lhRunCropReadHdr`: constant. -/
def lhRunCropReadHdrCost : ℕ := 400

/-- Specification of `lhRunCropReadHdr`. -/
noncomputable def lhRunCropReadHdrSpec (w : ℕ) : Spec LhRunCropTraceGIn where
  pre := fun x args =>
    let idx := x.idx
    ⨆ (pCyl : ℕ) (pHdr : ℕ),
      ⌜args = [idx.p, idx.c, pCyl, pHdr] ∧
        pCyl + idx.cylEnc.length < 2 ^ w ∧ pHdr + 19 < 2 ^ w ∧ 20 < 2 ^ w⌝ *
      Assn.list pCyl idx.cylEnc * Assn.free pHdr 19
  post := fun x args ret =>
    let idx := x.idx
    ⨆ (pCyl : ℕ) (pHdr : ℕ),
      ⌜args = [idx.p, idx.c, pCyl, pHdr] ∧ ret = 0⌝ *
      Assn.list pCyl idx.cylEnc * Assn.list pHdr (lhRunCropHdrList idx x.facts pCyl)

end

private lemma encParts_getElem_start (ls : List (List ℕ)) {i : ℕ} (hi : i ≤ ls.length)
    (hlt : i + 1 < (encParts ls).length) :
    (encParts ls)[i + 1]'hlt = partStart ls i := by
  rw [← List.getD_eq_getElem _ 0 hlt]
  exact encParts_getD_start ls hi

private lemma encParts_getElem_part (ls : List (List ℕ)) {i j : ℕ} (hi : i < ls.length)
    (hj : j < (ls.getD i []).length) (hlt : partStart ls i + j < (encParts ls).length) :
    (encParts ls)[partStart ls i + j]'hlt = (ls.getD i []).getD j 0 := by
  rw [← List.getD_eq_getElem _ 0 hlt]
  exact encParts_getD_part ls hi hj

private lemma encParts_partStart_sub (ls : List (List ℕ)) {i : ℕ} (hi : i < ls.length) :
    partStart ls (i + 1) - partStart ls i = (ls.getD i []).length := by
  rw [partStart_succ ls hi]; wr_omega

private lemma lhRun_graph_encode_length (G : Graph) : G.encode.length = 2 + 2 * G.m := by
  have hfm : ∀ ps : List (ℕ × ℕ), (ps.flatMap fun p => [p.1, p.2]).length = 2 * ps.length := by
    intro ps; induction ps with
    | nil => simp
    | cons a tl ih => simp [ih]; wr_omega
  unfold Graph.encode encPairs Graph.m
  simp only [List.length_cons, hfm]; wr_omega

private lemma lhRun_list_join4 (p : ℕ) (a b c d : List ℕ)
    (ha : a.length = 5) (hb : b.length = 5) (hc : c.length = 5) :
    Assn.list p a * Assn.list (p + 5) b * Assn.list (p + 10) c * Assn.list (p + 15) d =
      Assn.list p (a ++ b ++ c ++ d) := by
  rw [show p + 5 = p + a.length by wr_omega, ← Assn.list_append,
    show p + 10 = p + (a ++ b).length by simp [ha, hb], ← Assn.list_append,
    show p + 15 = p + (a ++ b ++ c).length by simp [ha, hb, hc], ← Assn.list_append]

private lemma lhRun_free_chunk4 (p : ℕ) :
    Assn.free p 19 =
      Assn.list p [0, 0, 0, 0, 0] * Assn.list (p + 5) [0, 0, 0, 0, 0] *
      Assn.list (p + 10) [0, 0, 0, 0, 0] * Assn.list (p + 15) [0, 0, 0, 0] := by
  rw [lhRun_list_join4 p _ _ _ _ rfl rfl rfl]; rfl

set_option maxHeartbeats 800000 in
public theorem lhRunCropReadHdr_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lhRunCropReadHdr) :
    Meets w p fn ((lhRunCropReadHdrSpec w).withCost fun _ _ => lhRunCropReadHdrCost) := by
  sep_enter x with hpCyl hpHdr hw20
  rcases x with ⟨idx, hf⟩
  dsimp only [lhRunCropReadHdrSpec, Spec.withCost, lhRunCropReadHdrCost, lhRunCropHdrList] at *
  have hlsLen : (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P).length =
      9 + 3 * idx.s + 2 * idx.K + idx.R.cells.length :=
    cylParts_length idx.T idx.hR idx.arcChoice idx.hN idx.P
  have hg_lt := hf.hg_lt
  have hr0_lt := hf.hr0_lt
  have hg_eq : idx.c + idx.p + 20 = idx.c + Wall.lemma106L idx.p + 1 := by
    simp [Wall.lemma106L]; wr_omega
  -- Part contents & lengths
  have hp0 : (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P).getD 0 [] =
      [idx.s, idx.K, idx.R.cells.length] := cylParts_getD_counts ..
  have hp1 : (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P).getD 1 [] =
      idx.S.graph.encode := cylParts_getD_graph ..
  have hp3 : (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P).getD 3 [] =
      idx.R.encode := cylParts_getD_rendition ..
  have hp4 : (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P).getD 4 [] =
      idx.T.map.encode := cylParts_getD_map ..
  have hp5 : (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P).getD 5 [] =
      [idx.T.outerFlag.1, idx.T.centerFlag.1] := cylParts_getD_flags ..
  have hpCgV : (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P).getD (9 + (idx.c + Wall.lemma106L idx.p + 1)) [] =
      (idx.C ⟨idx.c + Wall.lemma106L idx.p + 1, hg_lt⟩).verts :=
    cylParts_getD_ringVerts idx.T idx.hR idx.arcChoice idx.hN idx.P ⟨idx.c + Wall.lemma106L idx.p + 1, hg_lt⟩
  have hpCr0V : (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P).getD (9 + (idx.c + 1)) [] =
      (idx.C ⟨idx.c + 1, hr0_lt⟩).verts :=
    cylParts_getD_ringVerts idx.T idx.hR idx.arcChoice idx.hN idx.P ⟨idx.c + 1, hr0_lt⟩
  have hcyl_eq : idx.cylEnc = encParts (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) := rfl
  rw [hcyl_eq] at hpCyl ⊢
  generalize cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P = ls at *
  have hEL := encParts_length ls
  have hGenc : idx.S.graph.encode.length = 2 + 2 * idx.S.graph.m := lhRun_graph_encode_length idx.S.graph
  have hRenc : idx.R.encode.length = 1 + 4 * idx.R.map.F + 2 + (idx.R.cells.flatMap Cell.encode).length + 1 :=
    (lhRun_cells_flat_le_rend idx.R).2.2.2.2.2.symm
  have hTenc : idx.T.map.encode.length = 1 + 4 * idx.T.map.F := glueNodeMap_encode_length idx.T.map
  have hpsLe : ∀ i < ls.length, partStart ls i + (ls.getD i []).length ≤ (encParts ls).length :=
    fun i hi => partStart_add_le ls hi
  have hps0 := hpsLe 0 (by wr_omega); rw [hp0] at hps0
  have hps1 := hpsLe 1 (by wr_omega); rw [hp1, hGenc] at hps1
  have hps3 := hpsLe 3 (by wr_omega); rw [hp3, hRenc] at hps3
  have hps4 := hpsLe 4 (by wr_omega); rw [hp4, hTenc] at hps4
  have hps5 := hpsLe 5 (by wr_omega); rw [hp5] at hps5
  have hpsCgV := hpsLe (9 + (idx.c + Wall.lemma106L idx.p + 1)) (by wr_omega)
  have hpsCgE := hpsLe (9 + idx.s + (idx.c + Wall.lemma106L idx.p + 1)) (by wr_omega)
  have hpsCr0V := hpsLe (9 + (idx.c + 1)) (by wr_omega)
  have hpsCr0E := hpsLe (9 + idx.s + (idx.c + 1)) (by wr_omega)
  -- Step through reads
  sep_step; subst st0
  rw [encParts_getElem_start ls (by wr_omega)]
  sep_step; subst s
  rw [show (encParts ls)[partStart ls 0]'(by simp at hps0; wr_omega) = idx.s by
      have h := encParts_getElem_part ls (i := 0) (j := 0) (by wr_omega) (by rw [hp0]; simp) (by simp at hps0; wr_omega)
      rw [hp0] at h; simpa using h]
  sep_step; subst K
  rw [encParts_getElem_part ls (i := 0) (j := 1) (by wr_omega) (by rw [hp0]; simp) (by simp at hps0; wr_omega), hp0]
  dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  sep_step; subst nc
  rw [encParts_getElem_part ls (i := 0) (j := 2) (by wr_omega) (by rw [hp0]; simp) (by simp at hps0; wr_omega), hp0]
  dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  sep_step; subst st1
  rw [encParts_getElem_start ls (by wr_omega)]
  sep_step; subst pG
  sep_step; subst n
  rw [show (encParts ls)[partStart ls 1]'(by wr_omega) = idx.S.graph.n by
    have h := encParts_getElem_part ls (i := 1) (j := 0) (by wr_omega) (by rw [hp1, hGenc]; wr_omega) (by wr_omega)
    rw [hp1] at h; simpa [Graph.encode] using h]
  sep_step; subst m
  rw [show (encParts ls)[partStart ls 1 + 1]'(by wr_omega) = idx.S.graph.m by
    have h := encParts_getElem_part ls (i := 1) (j := 1) (by wr_omega) (by rw [hp1, hGenc]; wr_omega) (by wr_omega)
    rw [hp1] at h; simpa [Graph.encode, encPairs, Graph.m] using h]
  sep_step; subst st3
  rw [encParts_getElem_start ls (by wr_omega)]
  sep_step; subst en3
  rw [encParts_getElem_start ls (by wr_omega)]
  sep_step; subst rLen
  rw [encParts_partStart_sub ls (by wr_omega), hp3]
  sep_step; subst pR
  sep_step; subst fR
  rw [show (encParts ls)[partStart ls 3]'(by wr_omega) = idx.R.map.F by
    have h := encParts_getElem_part ls (i := 3) (j := 0) (by wr_omega) (by rw [hp3, hRenc]; wr_omega) (by wr_omega)
    rw [hp3] at h; simpa [Rendition.encode, NodeMap.encode, Map.encode] using h]
  sep_step; subst cellsStart
  sep_step; subst st4
  rw [encParts_getElem_start ls (by wr_omega)]
  sep_step; subst pTM
  sep_step; subst FT
  rw [show (encParts ls)[partStart ls 4]'(by wr_omega) = idx.T.map.F by
    have h := encParts_getElem_part ls (i := 4) (j := 0) (by wr_omega) (by rw [hp4, hTenc]; wr_omega) (by wr_omega)
    rw [hp4] at h; simpa [NodeMap.encode, Map.encode] using h]
  sep_step; subst st5
  rw [encParts_getElem_start ls (by wr_omega)]
  sep_step; subst outerFlag
  rw [show (encParts ls)[partStart ls 5]'(by simp at hps5; wr_omega) = idx.T.outerFlag.1 by
    have h := encParts_getElem_part ls (i := 5) (j := 0) (by wr_omega) (by rw [hp5]; simp) (by simp at hps5; wr_omega)
    rw [hp5] at h; simpa using h]
  sep_step; subst centerFlag
  rw [show (encParts ls)[partStart ls 5 + 1]'(by simp at hps5; wr_omega) = idx.T.centerFlag.1 by
    have h := encParts_getElem_part ls (i := 5) (j := 1) (by wr_omega) (by rw [hp5]; simp) (by simp at hps5; wr_omega)
    rw [hp5] at h; simpa using h]
  sep_step; subst g
  rw [hg_eq]
  sep_step; subst r0
  sep_step; subst stCgV
  rw [encParts_getElem_start ls (by wr_omega)]
  sep_step; subst enCgV
  rw [encParts_getElem_start ls (by wr_omega)]
  sep_step; subst lenCg
  rw [encParts_partStart_sub ls (by wr_omega),
    show idx.c + Wall.lemma106L idx.p + 10 = 9 + (idx.c + Wall.lemma106L idx.p + 1) by wr_omega, hpCgV]
  sep_step; subst pCgV
  sep_step; subst stCgE
  rw [encParts_getElem_start ls (by wr_omega),
    show idx.s + idx.c + Wall.lemma106L idx.p + 10 = 9 + idx.s + (idx.c + Wall.lemma106L idx.p + 1) by wr_omega]
  sep_step; subst pCgE
  sep_step; subst stCr0V
  rw [encParts_getElem_start ls (by wr_omega)]
  sep_step; subst enCr0V
  rw [encParts_getElem_start ls (by wr_omega)]
  sep_step; subst lenCr0
  rw [encParts_partStart_sub ls (by wr_omega),
    show idx.c + 10 = 9 + (idx.c + 1) by wr_omega, hpCr0V]
  sep_step; subst pCr0V
  sep_step; subst stCr0E
  rw [encParts_getElem_start ls (by wr_omega),
    show idx.s + idx.c + 10 = 9 + idx.s + (idx.c + 1) by wr_omega]
  sep_step; subst pCr0E
  -- Write 19 words to pHdr in 4 chunks
  sep_apply (lhRun_free_chunk4 pHdr)
  iterate 19 sep_step
  sep_apply (lhRun_list_join4 pHdr _ _ _ _ rfl rfl rfl)
  dsimp only [List.set, List.cons_append, List.nil_append]
  sep_step

/-! ## 2. `lhRunCropWriteScalars` & `lhRunCropWritePtrs`: Write the 52-Word Descriptor -/

@[expose] public section

/-- Write the 23 scalar fields (`0..22`) of `pt.desc idx` into `pDesc[0..22]`. -/
wram_def lhRunCropWriteScalars
    (g, gLen, pHdr, pMeta, pOutHdr, pOCHdr, pLensA, pLensB, pCropLens, pDesc) {
  v1 := mem[pHdr + 0]
  v2 := mem[pHdr + 1]
  v3 := mem[pHdr + 2]
  v4 := mem[pHdr + 3]
  v5 := mem[pHdr + 4]
  v6 := mem[pMeta + 0]
  v7 := mem[pOutHdr + 0]
  v8 := mem[pOutHdr + 1]
  v9 := mem[pOCHdr + 0]
  v10 := mem[pMeta + 1]
  v11 := mem[pMeta + 2]
  v13 := mem[pLensA + 0]
  v14 := mem[pLensA + 1]
  v15 := mem[pCropLens + 0]
  v16 := mem[pLensB + 0]
  v17 := mem[pLensB + 1]
  v18 := mem[pCropLens + 1]
  v19 := mem[pHdr + 18]
  v20 := mem[pOCHdr + 1]
  v21 := mem[pOCHdr + 2]
  v22 := mem[pOCHdr + 3]
  mem[pDesc + 0] := g
  mem[pDesc + 1] := v1
  mem[pDesc + 2] := v2
  mem[pDesc + 3] := v3
  mem[pDesc + 4] := v4
  mem[pDesc + 5] := v5
  mem[pDesc + 6] := v6
  mem[pDesc + 7] := v7
  mem[pDesc + 8] := v8
  mem[pDesc + 9] := v9
  mem[pDesc + 10] := v10
  mem[pDesc + 11] := v11
  mem[pDesc + 12] := gLen
  mem[pDesc + 13] := v13
  mem[pDesc + 14] := v14
  mem[pDesc + 15] := v15
  mem[pDesc + 16] := v16
  mem[pDesc + 17] := v17
  mem[pDesc + 18] := v18
  mem[pDesc + 19] := v19
  mem[pDesc + 20] := v20
  mem[pDesc + 21] := v21
  mem[pDesc + 22] := v22
  return 0
}

/-- Cost of `lhRunCropWriteScalars`: constant. -/
def lhRunCropWriteScalarsCost : ℕ := 350

/-- Specification of `lhRunCropWriteScalars`. -/
noncomputable def lhRunCropWriteScalarsSpec (w : ℕ) : Spec (LhRunCropTraceGIn × ℕ) where
  pre := fun ⟨x, pCyl⟩ args =>
    let idx := x.idx
    let hf := x.facts
    let cr := letterHandleCropDet idx
    let rc := cr.ring
    let ops := rc.outerCells.map Cell.ports
    let ovs := rc.outerCells.map Cell.verts
    let oes := rc.outerCells.map Cell.edges
    ⨆ (pHdr : ℕ) (pMeta : ℕ) (pOutHdr : ℕ) (pOCHdr : ℕ)
      (pLensA : ℕ) (pLensB : ℕ) (pCropLens : ℕ) (pDesc : ℕ),
      ⌜args = [idx.c + Wall.lemma106L idx.p + 1, rc.Ω_g.length,
               pHdr, pMeta, pOutHdr, pOCHdr, pLensA, pLensB, pCropLens, pDesc] ∧
        pHdr + 19 < 2 ^ w ∧ pMeta + 4 < 2 ^ w ∧ pOutHdr + 2 < 2 ^ w ∧ pOCHdr + 4 < 2 ^ w ∧
        pLensA + 2 < 2 ^ w ∧ pLensB + 2 < 2 ^ w ∧ pCropLens + 2 < 2 ^ w ∧
        pDesc + 23 < 2 ^ w ∧ 25 < 2 ^ w⌝ *
      Assn.list pHdr (lhRunCropHdrList idx hf pCyl) *
      Assn.list pMeta [rc.M_out.F, rc.keptV.length, rc.keptE.length, 2 + 2 * rc.keptE.length] *
      Assn.list pOutHdr [rc.outer_out, rc.hole_out] *
      Assn.list pOCHdr [rc.outerCells.length, ops.flatten.length, ovs.flatten.length, oes.flatten.length] *
      Assn.list pLensA [(cr.X_sub 0).length, (cr.Y_sub 0).length] *
      Assn.list pLensB [(cr.X_sub 1).length, (cr.Y_sub 1).length] *
      Assn.list pCropLens [(cr.P_crop 0).encode.length, (cr.P_crop 1).encode.length] *
      Assn.free pDesc 23
  post := fun ⟨x, pCyl⟩ args ret =>
    let idx := x.idx
    let hf := x.facts
    let cr := letterHandleCropDet idx
    let rc := cr.ring
    let r0VertsLen := (lhRing idx (idx.c + 1)).verts.length
    let ops := rc.outerCells.map Cell.ports
    let ovs := rc.outerCells.map Cell.verts
    let oes := rc.outerCells.map Cell.edges
    ⨆ (pHdr : ℕ) (pMeta : ℕ) (pOutHdr : ℕ) (pOCHdr : ℕ)
      (pLensA : ℕ) (pLensB : ℕ) (pCropLens : ℕ) (pDesc : ℕ),
      ⌜args = [idx.c + Wall.lemma106L idx.p + 1, rc.Ω_g.length,
               pHdr, pMeta, pOutHdr, pOCHdr, pLensA, pLensB, pCropLens, pDesc] ∧ ret = 0⌝ *
      Assn.list pHdr (lhRunCropHdrList idx hf pCyl) *
      Assn.list pMeta [rc.M_out.F, rc.keptV.length, rc.keptE.length, 2 + 2 * rc.keptE.length] *
      Assn.list pOutHdr [rc.outer_out, rc.hole_out] *
      Assn.list pOCHdr [rc.outerCells.length, ops.flatten.length, ovs.flatten.length, oes.flatten.length] *
      Assn.list pLensA [(cr.X_sub 0).length, (cr.Y_sub 0).length] *
      Assn.list pLensB [(cr.X_sub 1).length, (cr.Y_sub 1).length] *
      Assn.list pCropLens [(cr.P_crop 0).encode.length, (cr.P_crop 1).encode.length] *
      Assn.list pDesc [rc.g, idx.s, idx.K, idx.R.cells.length, idx.S.graph.n, idx.S.graph.m,
        rc.M_out.F, rc.outer_out, rc.hole_out, rc.outerCells.length,
        rc.keptV.length, rc.keptE.length, rc.Ω_g.length,
        (cr.X_sub 0).length, (cr.Y_sub 0).length, (cr.P_crop 0).encode.length,
        (cr.X_sub 1).length, (cr.Y_sub 1).length, (cr.P_crop 1).encode.length,
        r0VertsLen, ops.flatten.length, ovs.flatten.length, oes.flatten.length]

/-- Write the 29 output pointers (`23..51`) of `pt.desc idx` into `pDesc[23..51]`. -/
wram_def lhRunCropWritePtrs
    (pDesc, pOutT0, pOutT1, pOutT2, pOutLb,
     pOCFace, pOCNp, pOCPF, pOCPO, pOCVF, pOCVO, pOCEF, pOCEO,
     pSgG, pSgSites, pXSubA, pYSubA, pXSubB, pYSubB,
     pPcropA, pPcropB, pR0Verts, pMCI0,
     pKeptV, pKeptE, pOmG, pOmMask, pB0, pVMask, pEMask) {
  mem[pDesc + 23] := pOutT0
  mem[pDesc + 24] := pOutT1
  mem[pDesc + 25] := pOutT2
  mem[pDesc + 26] := pOutLb
  mem[pDesc + 27] := pOCFace
  mem[pDesc + 28] := pOCNp
  mem[pDesc + 29] := pOCPF
  mem[pDesc + 30] := pOCPO
  mem[pDesc + 31] := pOCVF
  mem[pDesc + 32] := pOCVO
  mem[pDesc + 33] := pOCEF
  mem[pDesc + 34] := pOCEO
  mem[pDesc + 35] := pSgG
  mem[pDesc + 36] := pSgSites
  mem[pDesc + 37] := pXSubA
  mem[pDesc + 38] := pYSubA
  mem[pDesc + 39] := pXSubB
  mem[pDesc + 40] := pYSubB
  mem[pDesc + 41] := pPcropA
  mem[pDesc + 42] := pPcropB
  mem[pDesc + 43] := pR0Verts
  mem[pDesc + 44] := pMCI0
  mem[pDesc + 45] := pKeptV
  mem[pDesc + 46] := pKeptE
  mem[pDesc + 47] := pOmG
  mem[pDesc + 48] := pOmMask
  mem[pDesc + 49] := pB0
  mem[pDesc + 50] := pVMask
  mem[pDesc + 51] := pEMask
  return 0
}

/-- Cost of `lhRunCropWritePtrs`: constant. -/
def lhRunCropWritePtrsCost : ℕ := 250

/-- Specification of `lhRunCropWritePtrs`. -/
def lhRunCropWritePtrsSpec (w : ℕ) : Spec LhRunCropPtrs where
  pre := fun pt args =>
    ⌜args = [pt.pDesc, pt.pOutT0, pt.pOutT1, pt.pOutT2, pt.pOutLb,
             pt.pOCFace, pt.pOCNp, pt.pOCPF, pt.pOCPO, pt.pOCVF, pt.pOCVO, pt.pOCEF, pt.pOCEO,
             pt.pSgG, pt.pSgSites, pt.pXSubA, pt.pYSubA, pt.pXSubB, pt.pYSubB,
             pt.pPcropA, pt.pPcropB, pt.pR0Verts, pt.pMCI0,
             pt.pKeptV, pt.pKeptE, pt.pOmG, pt.pOmMask, pt.pB0, pt.pVMask, pt.pEMask] ∧
      pt.pDesc + 52 < 2 ^ w ∧ 52 < 2 ^ w ∧
      pt.pOutT0 < 2 ^ w ∧ pt.pOutT1 < 2 ^ w ∧ pt.pOutT2 < 2 ^ w ∧ pt.pOutLb < 2 ^ w ∧
      pt.pOCFace < 2 ^ w ∧ pt.pOCNp < 2 ^ w ∧ pt.pOCPF < 2 ^ w ∧ pt.pOCPO < 2 ^ w ∧
      pt.pOCVF < 2 ^ w ∧ pt.pOCVO < 2 ^ w ∧ pt.pOCEF < 2 ^ w ∧ pt.pOCEO < 2 ^ w ∧
      pt.pSgG < 2 ^ w ∧ pt.pSgSites < 2 ^ w ∧ pt.pXSubA < 2 ^ w ∧ pt.pYSubA < 2 ^ w ∧
      pt.pXSubB < 2 ^ w ∧ pt.pYSubB < 2 ^ w ∧ pt.pPcropA < 2 ^ w ∧ pt.pPcropB < 2 ^ w ∧
      pt.pR0Verts < 2 ^ w ∧ pt.pMCI0 < 2 ^ w ∧ pt.pKeptV < 2 ^ w ∧ pt.pKeptE < 2 ^ w ∧
      pt.pOmG < 2 ^ w ∧ pt.pOmMask < 2 ^ w ∧ pt.pB0 < 2 ^ w ∧ pt.pVMask < 2 ^ w ∧ pt.pEMask < 2 ^ w⌝ *
    Assn.free (pt.pDesc + 23) 29
  post := fun pt args ret =>
    ⌜args = [pt.pDesc, pt.pOutT0, pt.pOutT1, pt.pOutT2, pt.pOutLb,
             pt.pOCFace, pt.pOCNp, pt.pOCPF, pt.pOCPO, pt.pOCVF, pt.pOCVO, pt.pOCEF, pt.pOCEO,
             pt.pSgG, pt.pSgSites, pt.pXSubA, pt.pYSubA, pt.pXSubB, pt.pYSubB,
             pt.pPcropA, pt.pPcropB, pt.pR0Verts, pt.pMCI0,
             pt.pKeptV, pt.pKeptE, pt.pOmG, pt.pOmMask, pt.pB0, pt.pVMask, pt.pEMask] ∧ ret = 0⌝ *
    Assn.list (pt.pDesc + 23)
      [pt.pOutT0, pt.pOutT1, pt.pOutT2, pt.pOutLb,
       pt.pOCFace, pt.pOCNp, pt.pOCPF, pt.pOCPO, pt.pOCVF, pt.pOCVO, pt.pOCEF, pt.pOCEO,
       pt.pSgG, pt.pSgSites, pt.pXSubA, pt.pYSubA, pt.pXSubB, pt.pYSubB,
       pt.pPcropA, pt.pPcropB, pt.pR0Verts, pt.pMCI0,
       pt.pKeptV, pt.pKeptE, pt.pOmG, pt.pOmMask, pt.pB0, pt.pVMask, pt.pEMask]

end

private lemma lhRun_list_join23 (p : ℕ) (a b c d : List ℕ)
    (ha : a.length = 6) (hb : b.length = 6) (hc : c.length = 6) :
    Assn.list p a * Assn.list (p + 6) b * Assn.list (p + 12) c * Assn.list (p + 18) d =
      Assn.list p (a ++ b ++ c ++ d) := by
  rw [show p + 6 = p + a.length by wr_omega, ← Assn.list_append,
    show p + 12 = p + (a ++ b).length by simp [ha, hb], ← Assn.list_append,
    show p + 18 = p + (a ++ b ++ c).length by simp [ha, hb, hc], ← Assn.list_append]

private lemma lhRun_free_chunk23 (p : ℕ) :
    Assn.free p 23 =
      Assn.list p [0, 0, 0, 0, 0, 0] * Assn.list (p + 6) [0, 0, 0, 0, 0, 0] *
      Assn.list (p + 12) [0, 0, 0, 0, 0, 0] * Assn.list (p + 18) [0, 0, 0, 0, 0] := by
  rw [lhRun_list_join23 p _ _ _ _ rfl rfl rfl]; rfl

private lemma lhRun_list_join29 (p : ℕ) (a b c d e : List ℕ)
    (ha : a.length = 6) (hb : b.length = 6) (hc : c.length = 6) (hd : d.length = 6) :
    Assn.list p a * Assn.list (p + 6) b * Assn.list (p + 12) c *
      Assn.list (p + 18) d * Assn.list (p + 24) e =
      Assn.list p (a ++ b ++ c ++ d ++ e) := by
  rw [show p + 6 = p + a.length by wr_omega, ← Assn.list_append,
    show p + 12 = p + (a ++ b).length by simp [ha, hb], ← Assn.list_append,
    show p + 18 = p + (a ++ b ++ c).length by simp [ha, hb, hc], ← Assn.list_append,
    show p + 24 = p + (a ++ b ++ c ++ d).length by simp [ha, hb, hc, hd], ← Assn.list_append]

private lemma lhRun_free_chunk29 (p : ℕ) :
    Assn.free p 29 =
      Assn.list p [0, 0, 0, 0, 0, 0] * Assn.list (p + 6) [0, 0, 0, 0, 0, 0] *
      Assn.list (p + 12) [0, 0, 0, 0, 0, 0] * Assn.list (p + 18) [0, 0, 0, 0, 0, 0] *
      Assn.list (p + 24) [0, 0, 0, 0, 0] := by
  rw [lhRun_list_join29 p _ _ _ _ _ rfl rfl rfl rfl]; rfl

set_option maxHeartbeats 800000 in
public theorem lhRunCropWriteScalars_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lhRunCropWriteScalars) :
    Meets w p fn ((lhRunCropWriteScalarsSpec w).withCost fun _ _ => lhRunCropWriteScalarsCost) := by
  sep_enter x with hpHdr hpMeta hpOutHdr hpOCHdr hpLA hpLB hpCL hpDesc hw25
  rcases x with ⟨⟨idx, hf⟩, pCyl⟩
  dsimp only [lhRunCropWriteScalarsSpec, Spec.withCost, lhRunCropWriteScalarsCost, lhRunCropHdrList] at *
  have hrc_g := hf.hCrop.2.2.2.1
  have hr0_eq : (lhRing idx (idx.c + 1)).verts.length = (idx.C ⟨idx.c + 1, hf.hr0_lt⟩).verts.length := by
    simp [lhRing, hf.hr0_lt]
  generalize hcr_def : letterHandleCropDet idx = cr at *
  generalize hrc_def : cr.ring = rc at *
  clear hcr_def hrc_def
  sep_apply (lhRun_free_chunk23 pDesc)
  sep_step; subst v1
  sep_step; subst v2
  sep_step; subst v3
  sep_step; subst v4
  sep_step; subst v5
  sep_step; subst v6
  sep_step; subst v7
  sep_step; subst v8
  sep_step; subst v9
  sep_step; subst v10
  sep_step; subst v11
  sep_step; subst v13
  sep_step; subst v14
  sep_step; subst v15
  sep_step; subst v16
  sep_step; subst v17
  sep_step; subst v18
  sep_step; subst v19
  sep_step; subst v20
  sep_step; subst v21
  sep_step; subst v22
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
  iterate 23 sep_step
  sep_apply (lhRun_list_join23 pDesc _ _ _ _ rfl rfl rfl)
  dsimp only [List.set]
  have hdesc_eq : ([idx.c + Wall.lemma106L idx.p + 1, idx.s, idx.K, idx.R.cells.length, idx.S.graph.n, idx.S.graph.m] ++
      [rc.M_out.F, rc.outer_out, rc.hole_out, rc.outerCells.length, rc.keptV.length, rc.keptE.length] ++
      [rc.Ω_g.length, (cr.X_sub 0).length, (cr.Y_sub 0).length, (cr.P_crop 0).encode.length,
       (cr.X_sub 1).length, (cr.Y_sub 1).length] ++
      [(cr.P_crop 1).encode.length, (idx.C ⟨idx.c + 1, hf.hr0_lt⟩).verts.length,
       (rc.outerCells.map Cell.ports).flatten.length, (rc.outerCells.map Cell.verts).flatten.length,
       (rc.outerCells.map Cell.edges).flatten.length]) =
      [rc.g, idx.s, idx.K, idx.R.cells.length, idx.S.graph.n, idx.S.graph.m,
       rc.M_out.F, rc.outer_out, rc.hole_out, rc.outerCells.length,
       rc.keptV.length, rc.keptE.length, rc.Ω_g.length,
       (cr.X_sub 0).length, (cr.Y_sub 0).length, (cr.P_crop 0).encode.length,
       (cr.X_sub 1).length, (cr.Y_sub 1).length, (cr.P_crop 1).encode.length,
       (lhRing idx (idx.c + 1)).verts.length,
       (rc.outerCells.map Cell.ports).flatten.length, (rc.outerCells.map Cell.verts).flatten.length,
       (rc.outerCells.map Cell.edges).flatten.length] := by
    rw [hrc_g, hr0_eq]; rfl
  rw [hdesc_eq]
  sep_step

set_option maxHeartbeats 800000 in
public theorem lhRunCropWritePtrs_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lhRunCropWritePtrs) :
    Meets w p fn ((lhRunCropWritePtrsSpec w).withCost fun _ _ => lhRunCropWritePtrsCost) := by
  sep_enter pt with hpD hw52 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
    h20 h21 h22 h23 h24 h25 h26 h27 h28
  dsimp only [lhRunCropWritePtrsSpec, Spec.withCost, lhRunCropWritePtrsCost] at *
  sep_apply (lhRun_free_chunk29 (pt.pDesc + 23))
  iterate 29 sep_step
  sep_apply (lhRun_list_join29 (pt.pDesc + 23) _ _ _ _ _ rfl rfl rfl rfl)
  sep_step

end MinorDecomp
