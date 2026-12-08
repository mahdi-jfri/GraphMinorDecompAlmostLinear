/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunCropFacts
public import MinorDecomp.Nest.BandAlgoGlueChordTab
public import MinorDecomp.Nest.BandAlgoRectMain
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Part 1A: Header, Map Unpack, and Cell Tables (`BandAlgoPlanarRunCrop1A`)

Defines the shared setup descriptor `LpCropSetupPtrs` / `lpCropSetupDesc` / `lpCropSetupTabs` and
implements the first two setup sub-procedures:
- `lpCropSetupA`: reads cylinder header fields and unpacks `I.T.map` (`lcUnpackMap`,
  `rectUnpackPeelTables`, `lcNodeMask`).
- `lpCropSetupB`: reads `I.R.cells` (`lcReadCells`, `lcPortCodes`, `lcEdgeCellTab`,
  `lcCylChordTab`, `lcSelectShrunk`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Shared Setup Descriptor, Space, and Cost -/

@[expose] public section

/-- Pointers produced by `lpCropSetup` and consumed by `lpCropMain`. -/
structure LpCropSetupPtrs where
  pSD : ℕ
  pT0 : ℕ
  pT1 : ℕ
  pT2 : ℕ
  pLab : ℕ
  pLbN : ℕ
  pPF : ℕ
  pPO : ℕ
  pVF : ℕ
  pVO : ℕ
  pEF : ℕ
  pEO : ℕ
  pShrunk : ℕ
  pRawG : ℕ
  pRawR0 : ℕ

/-- 24-word setup descriptor at `pt.pSD`:
- `0..13`: `pT0, pT1, pT2, pLab, pLbN, pPF, pPO, pVF, pVO, pEF, pEO, pShrunk, pRawG, pRawR0`;
- `14..23`: `s, K, nc, nG, mG, F, outerF, centerF, |F_g|, |F_r0|`. -/
noncomputable def lpCropSetupDesc (I : Lemma107PlanarInput) (pt : LpCropSetupPtrs)
    (hg : I.c + Wall.lemma106L I.p + 1 < I.s) (hr0 : I.c + 1 < I.s) : List ℕ :=
  let Fg := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
    (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
  let Fr0 := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + 1, hr0⟩)
    (I.hN.avoids_center ⟨I.c + 1, hr0⟩)
  [ pt.pT0, pt.pT1, pt.pT2, pt.pLab, pt.pLbN,
    pt.pPF, pt.pPO, pt.pVF, pt.pVO, pt.pEF, pt.pEO, pt.pShrunk, pt.pRawG, pt.pRawR0,
    I.s, I.K, I.R.cells.length, I.S.graph.n, I.S.graph.m, I.T.map.F,
    I.T.outerFlag.1, I.T.centerFlag.1, Fg.length, Fr0.length ]

/-- Live memory tables owned after `lpCropSetup`. -/
noncomputable def lpCropSetupTabs (I : Lemma107PlanarInput) (pt : LpCropSetupPtrs)
    (hg : I.c + Wall.lemma106L I.p + 1 < I.s) (hr0 : I.c + 1 < I.s) : Assn :=
  let Fg := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
    (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
  let Fr0 := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + 1, hr0⟩)
    (I.hN.avoids_center ⟨I.c + 1, hr0⟩)
  let E := I.enc.length
  let ps := I.R.cells.map Cell.ports
  let vs := I.R.cells.map Cell.verts
  let es := I.R.cells.map Cell.edges
  Assn.list pt.pSD (lpCropSetupDesc I pt hg hr0) *
  Assn.list pt.pT0 (mapT0Table I.T.map.toMap) *
  Assn.list pt.pT1 (mapT1Table I.T.map.toMap) *
  Assn.list pt.pT2 (mapT2Table I.T.map.toMap) *
  Assn.list pt.pLab (nodeMapLabTable I.T.map) *
  Assn.list pt.pLbN (tab I.T.map.F I.T.map.labN) *
  Assn.list pt.pPF (ps.flatten ++ List.replicate (E - ps.flatten.length) 0) *
  Assn.list pt.pPO (csrListOffs ps) *
  Assn.list pt.pVF (vs.flatten ++ List.replicate (E - vs.flatten.length) 0) *
  Assn.list pt.pVO (csrListOffs vs) *
  Assn.list pt.pEF (es.flatten ++ List.replicate (E - es.flatten.length) 0) *
  Assn.list pt.pEO (csrListOffs es) *
  Assn.list pt.pShrunk (List.ofFn fun i : Fin I.R.cells.length => (I.T.shrunkFace I.arcChoice i).1) *
  Assn.list pt.pRawG (Fg.map Fin.val) *
  Assn.list pt.pRawR0 (Fr0.map Fin.val)

/-- Word-size bounds for all `LpCropSetupPtrs` tables. -/
def LpCropSetupPtrs.Fits (pt : LpCropSetupPtrs) (I : Lemma107PlanarInput)
    (hg : I.c + Wall.lemma106L I.p + 1 < I.s) (hr0 : I.c + 1 < I.s) (w : ℕ) : Prop :=
  let Fg := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
    (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
  let Fr0 := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + 1, hr0⟩)
    (I.hN.avoids_center ⟨I.c + 1, hr0⟩)
  let E := I.enc.length
  let nc := I.R.cells.length
  pt.pSD + 24 < 2 ^ w ∧
  pt.pT0 + I.T.map.F < 2 ^ w ∧ pt.pT1 + I.T.map.F < 2 ^ w ∧
  pt.pT2 + I.T.map.F < 2 ^ w ∧ pt.pLab + I.T.map.F < 2 ^ w ∧
  pt.pLbN + I.T.map.F < 2 ^ w ∧
  pt.pPF + E < 2 ^ w ∧ pt.pPO + nc + 1 < 2 ^ w ∧
  pt.pVF + E < 2 ^ w ∧ pt.pVO + nc + 1 < 2 ^ w ∧
  pt.pEF + E < 2 ^ w ∧ pt.pEO + nc + 1 < 2 ^ w ∧
  pt.pShrunk + nc < 2 ^ w ∧ pt.pRawG + Fg.length < 2 ^ w ∧ pt.pRawR0 + Fr0.length < 2 ^ w

/-- Linear heap space of `lpCropSetup`: `36 * E + 40`. -/
def lpCropSetupSpace (E : ℕ) : ℕ := 36 * E + 40

/-- Linear time cost of `lpCropSetup`: `4000 * E + 2000`. -/
def lpCropSetupCost (E : ℕ) : ℕ := 4000 * E + 2000

end

/-! ## 2. Pure Read and Collapse Helpers -/

public section

lemma lpCS_cyl_len (I : Lemma107PlanarInput) :
    (cylParts I.T I.hR I.arcChoice I.hN I.P).length = 9 + 3 * I.s + 2 * I.K + I.R.cells.length := by
  simp [cylParts]; wr_omega

lemma lpCS_I_parts_len (I : Lemma107PlanarInput) : I.parts.length = 7 := by
  simp [Lemma107PlanarInput.parts, BandKind.openings]

lemma lpCS_cyl_part_eq (I : Lemma107PlanarInput) :
    I.parts.getD 0 [] = encParts (cylParts I.T I.hR I.arcChoice I.hN I.P) := by
  simp [Lemma107PlanarInput.parts, encodeCylinder]

lemma lpCS_fstep {a b c d : ℕ} (h : a + b = d) :
    Assn.free a b * Assn.free d c = Assn.free a (b + c) := by
  subst h; exact (Assn.free_add' a b c).symm

lemma lpCS_bstep {a b c : ℕ} {P Q : Assn}
    (h1 : P ≤ Assn.block a b) (h2 : Q ≤ Assn.block (a + b) c) :
    P * Q ≤ Assn.block a (b + c) :=
  le_trans (Assn.mul_le_mul_of_le h1 h2) (le_of_eq (lp_block_add a b c).symm)

lemma lpCS_bstep' {a b c d : ℕ} {P Q : Assn}
    (h1 : P ≤ Assn.block a b) (h2 : Q ≤ Assn.block d c) (hd : a + b = d) :
    P * Q ≤ Assn.block a (b + c) := by
  subst hd; exact lpCS_bstep h1 h2

lemma lpCS_ps_get (ps : List (List ℕ)) {i : ℕ} (hi : i ≤ ps.length)
    (h : i + 1 < (encParts ps).length) :
    (encParts ps)[i + 1]'h = partStart ps i := by
  rw [← List.getD_eq_getElem _ 0 h]; exact encParts_getD_start ps hi

lemma lpCS_rend_cells_prefix (R : Rendition) :
    R.cells.flatMap Cell.encode <+: R.encode.drop (3 + 4 * R.map.F) := by
  have hml : R.map.encode.length = 1 + 4 * R.map.F := glueNodeMap_encode_length R.map
  have h1 : R.encode = (R.map.encode ++ [R.outer, R.cells.length]) ++
      (R.cells.flatMap Cell.encode ++ [R.center]) := by
    simp [Rendition.encode, List.append_assoc]
  have h2 : (R.map.encode ++ [R.outer, R.cells.length]).length = 3 + 4 * R.map.F := by
    simp [hml]; wr_omega
  rw [h1, ← h2, List.drop_left]
  exact List.prefix_append _ _

lemma lpCS_rend_F_get (R : Rendition) (h : 0 < R.encode.length) :
    R.encode[0]'h = R.map.F := by
  have h0 := glueNodeMap_encode_getD_zero R.map
  have hml : 0 < R.map.encode.length := by rw [glueNodeMap_encode_length]; wr_omega
  have heq : R.encode[0]'h = R.map.encode[0]'hml := by
    simp [Rendition.encode, List.getElem_append_left hml]
  rw [heq, ← List.getD_eq_getElem _ 0 hml]
  exact h0

lemma lpCS_ports_lt (I : Lemma107PlanarInput)
    (a : ℕ) (ha : a ∈ (I.R.cells.map Cell.ports).flatten) : a < I.S.graph.n := by
  rw [List.mem_flatten] at ha
  obtain ⟨ps, hps, haps⟩ := ha
  rw [List.mem_map] at hps
  obtain ⟨c, hc, rfl⟩ := hps
  have hcell := I.hR.2.2.2.2.1 c hc
  exact hcell.2.2.1 a (hcell.2.1 a haps)

lemma lpCS_rd_cyl (ps : List (List ℕ)) {idx : ℕ} (hi : idx < ps.length)
    {off : ℕ} (ho : off < (ps.getD idx []).length) (h : partStart ps idx + off < (encParts ps).length) :
    (encParts ps)[partStart ps idx + off]'h = (ps.getD idx [])[off]'ho := by
  have hdt := encParts_drop_take ps hi
  have h1 : (encParts ps)[partStart ps idx + off]'h =
      (((encParts ps).drop (partStart ps idx)).take (ps.getD idx []).length)[off]'(by
        rw [hdt]; exact ho) := by simp [List.getElem_take, List.getElem_drop]
  rw [h1]; simp only [hdt]

lemma lpCS_rd_cyl0 (ps : List (List ℕ)) {idx : ℕ} (hi : idx < ps.length)
    (ho : 0 < (ps.getD idx []).length) (h : partStart ps idx < (encParts ps).length) :
    (encParts ps)[partStart ps idx]'h = (ps.getD idx [])[0]'ho := by
  simpa using lpCS_rd_cyl ps hi ho (by wr_omega)

end

private lemma lpCS_graph_header (G : Graph) :
    (∀ h : 0 < G.encode.length, G.encode[0]'h = G.n) ∧
    (∀ h : 1 < G.encode.length, G.encode[1]'h = G.m) := by
  constructor <;> intro h <;> simp [Graph.encode, encPairs, Graph.m]

/-! ## 3. Sub-Procedure A: Header Reads and Map Unpack (`lpCropSetupA`) -/

@[expose] public section

/-- Read cylinder header fields, unpack `I.T.map` (`lcUnpackMap`, `rectUnpackPeelTables`),
and build `lcNodeMask`. Writes descriptor slices `hp+0..4`, `hp+14..21`, `hp+24`. -/
wram_def lpCropSetupA (unpackMapP unpackPeelP nodeMaskP : ℕ) (pCyl, hp) {
  a := mem[pCyl + 1]
  s := mem[pCyl + a]
  K := mem[pCyl + a + 1]
  nc := mem[pCyl + a + 2]
  mem[hp + 14] := s
  mem[hp + 15] := K
  mem[hp + 16] := nc
  a := mem[pCyl + 2]
  nG := mem[pCyl + a]
  mG := mem[pCyl + a + 1]
  mem[hp + 17] := nG
  mem[hp + 18] := mG
  a := mem[pCyl + 6]
  b := mem[pCyl + a]
  mem[hp + 20] := b
  b := mem[pCyl + a + 1]
  mem[hp + 21] := b
  a := mem[pCyl + 5]
  pM := pCyl + a
  F := mem[pM]
  mem[hp + 19] := F
  cur := hp + 27
  pT0N := cur; cur := cur + F
  pT1N := cur; cur := cur + F
  pT2N := cur; cur := cur + F
  pLbN := cur; cur := cur + F
  mem[hp + 4] := pLbN
  t := unpackMapP(pM, pT0N, pT1N, pT2N, pLbN)
  a := cur; cur := cur + F
  b := cur; cur := cur + F
  d := cur; cur := cur + F
  e := cur; cur := cur + F
  mem[hp + 0] := a
  mem[hp + 1] := b
  mem[hp + 2] := d
  mem[hp + 3] := e
  t := unpackPeelP(pT0N, pT1N, pT2N, pLbN, F, a, b, d, e)
  a := cur; cur := cur + nG
  mem[hp + 24] := a
  t := nodeMaskP(pLbN, F, nG, a)
  return cur
}

def lpCropSetupACost (F nG : ℕ) : ℕ := 350 * F + 50 * nG + 600

/-- Spec of `lpCropSetupA`. -/
def lpCropSetupASpec (w : ℕ) : Spec Lemma107PlanarInput where
  pre := fun I args =>
    let cylPs := cylParts I.T I.hR I.arcChoice I.hN I.P
    let F := I.T.map.F
    let nG := I.S.graph.n
    ⨆ (pCyl : ℕ) (hp : ℕ),
      ⌜args = [pCyl, hp] ∧ I.Pre lemma107PlanarD ∧
        pCyl + (encParts cylPs).length < 2 ^ w ∧
        hp + 27 + 8 * F + nG < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      Assn.list pCyl (encParts cylPs) *
      Assn.free hp 5 * Assn.free (hp + 14) 8 * Assn.free (hp + 24) 1 *
      Assn.free (hp + 27) (8 * F + nG)
  post := fun I args ret =>
    ⨆ (pCyl : ℕ) (hp : ℕ) (QA : Assn),
      let cylPs := cylParts I.T I.hR I.arcChoice I.hN I.P
      let F := I.T.map.F
      let nG := I.S.graph.n
      ⌜args = [pCyl, hp] ∧ ret = hp + 27 + 8 * F + nG ∧
        (Assn.list (hp + 27 + 3 * F) (tab F I.T.map.labN) *
         Assn.list (hp + 27 + 4 * F) (mapT0Table I.T.map.toMap) *
         Assn.list (hp + 27 + 5 * F) (mapT1Table I.T.map.toMap) *
         Assn.list (hp + 27 + 6 * F) (mapT2Table I.T.map.toMap) *
         Assn.list (hp + 27 + 7 * F) (nodeMapLabTable I.T.map) *
         Assn.list (hp + 27 + 8 * F) (lcNodeMaskDet I.T.map nG) * QA ≤
           Assn.block (hp + 27) (8 * F + nG))⌝ *
      Assn.list pCyl (encParts cylPs) *
      Assn.list hp [hp + 27 + 4 * F, hp + 27 + 5 * F, hp + 27 + 6 * F,
        hp + 27 + 7 * F, hp + 27 + 3 * F] *
      Assn.list (hp + 14) [I.s, I.K, I.R.cells.length, nG, I.S.graph.m, F,
        I.T.outerFlag.1, I.T.centerFlag.1] *
      Assn.list (hp + 24) [hp + 27 + 8 * F] *
      Assn.list (hp + 27 + 3 * F) (tab F I.T.map.labN) *
      Assn.list (hp + 27 + 4 * F) (mapT0Table I.T.map.toMap) *
      Assn.list (hp + 27 + 5 * F) (mapT1Table I.T.map.toMap) *
      Assn.list (hp + 27 + 6 * F) (mapT2Table I.T.map.toMap) *
      Assn.list (hp + 27 + 7 * F) (nodeMapLabTable I.T.map) *
      Assn.list (hp + 27 + 8 * F) (lcNodeMaskDet I.T.map nG) * QA

end

private lemma lpCS_rearrA (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Assn) :
    a3 * a4 * a5 * a6 * a7 * a8 * (a0 * a1 * a2) =
      a0 * a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 := by ac_rfl

set_option maxHeartbeats 2000000 in
public theorem lpCropSetupA_meets {w : ℕ} {prog : Program}
    {fn unpackMapP unpackPeelP nodeMaskP : ℕ}
    (hp : prog.procs[fn]? = some (lpCropSetupA unpackMapP unpackPeelP nodeMaskP))
    (hUnpack : Meets w prog unpackMapP ((lcUnpackMapSpec w).withCost fun x _ => lcUnpackMapCost x.1.F))
    (hPeelT : Meets w prog unpackPeelP ((rectUnpackPeelTablesSpec w).withCost fun x _ =>
      rectUnpackPeelTablesCost x.1.F))
    (hNode : Meets w prog nodeMaskP ((lcNodeMaskSpec w).withCost fun x _ => lcNodeMaskCost x.1.F)) :
    Meets w prog fn ((lpCropSetupASpec w).withCost fun I _ =>
      lpCropSetupACost I.T.map.F I.S.graph.n) := by
  sep_enter I with hpre hpCylFit hhpFit hw10
  dsimp only [lpCropSetupACost, lcUnpackMapCost, rectUnpackPeelTablesCost, lcNodeMaskCost]
  wr_set cylPs := cylParts I.T I.hR I.arcChoice I.hN I.P with hcyl_def
  wr_set s := I.s; wr_set K := I.K; wr_set nc := I.R.cells.length
  wr_set nG := I.S.graph.n; wr_set mG := I.S.graph.m; wr_set F := I.T.map.F
  have hCpL : cylPs.length = 9 + 3 * s + 2 * K + nc := lpCS_cyl_len I
  have hCpEncL := encParts_length cylPs
  have hC0 : cylPs.getD 0 [] = [s, K, nc] := by simp [cylPs, cylParts, s, K, nc]
  have hC1 : cylPs.getD 1 [] = I.S.graph.encode := by simp [cylPs, cylParts]
  have hC4 : cylPs.getD 4 [] = I.T.map.encode := by simp [cylPs, cylParts]
  have hC5 : cylPs.getD 5 [] = [I.T.outerFlag.1, I.T.centerFlag.1] := by simp [cylPs, cylParts]
  have hC0L : (cylPs.getD 0 []).length = 3 := by rw [hC0]; rfl
  have hC1L : 2 ≤ (cylPs.getD 1 []).length := by rw [hC1]; simp [Graph.encode, encPairs]
  have hC4L : 1 ≤ (cylPs.getD 4 []).length := by rw [hC4, glueNodeMap_encode_length]; wr_omega
  have hC5L : (cylPs.getD 5 []).length = 2 := by rw [hC5]; rfl
  have hle0 : partStart cylPs 0 + 3 ≤ (encParts cylPs).length := by
    have := partStart_add_le cylPs (i := 0) (by wr_omega); wr_omega
  have hle1 : partStart cylPs 1 + 2 ≤ (encParts cylPs).length := by
    have := partStart_add_le cylPs (i := 1) (by wr_omega); wr_omega
  have hle4 : partStart cylPs 4 + I.T.map.encode.length ≤ (encParts cylPs).length := by
    rw [← hC4]; exact partStart_add_le cylPs (i := 4) (by wr_omega)
  have hle5 : partStart cylPs 5 + 2 ≤ (encParts cylPs).length := by
    have := partStart_add_le cylPs (i := 5) (by wr_omega); wr_omega
  have hF_encL : 1 ≤ I.T.map.encode.length := by rw [glueNodeMap_encode_length]; wr_omega
  have hMF0 : ∀ h : 0 < I.T.map.encode.length, I.T.map.encode[0]'h = F := fun h => by
    rw [← List.getD_eq_getElem _ 0 h]; exact glueNodeMap_encode_getD_zero I.T.map
  have hnmL : (lcNodeMaskDet I.T.map nG).length = nG := by
    have hfold : ∀ (ls : List ℕ) (acc : List ℕ),
        (ls.foldl (fun a z => let c := I.T.map.labN z;
          if c = 0 then a else if c - 1 < a.length then a.set (c - 1) 1 else a) acc).length = acc.length := by
      intro ls; induction ls with
      | nil => intro acc; rfl
      | cons _ _ ih => intro acc; simp only [List.foldl_cons]; rw [ih]; split_ifs <;> simp
    exact (hfold _ _).trans (List.length_replicate ..)
  clear_value cylPs
  sep_apply (show Assn.free hp_1 5 = Assn.list hp_1 [0, 0, 0, 0, 0] from rfl)
  sep_apply (show Assn.free (hp_1 + 14) 8 = Assn.list (hp_1 + 14) [0, 0, 0, 0, 0, 0, 0, 0] from rfl)
  sep_apply (show Assn.free (hp_1 + 24) 1 = Assn.list (hp_1 + 24) [0] from rfl)
  sep_apply (show Assn.free (hp_1 + 27) (8 * F + nG) =
      Assn.free (hp_1 + 27) F * Assn.free (hp_1 + 27 + F) F * Assn.free (hp_1 + 27 + 2 * F) F *
      Assn.free (hp_1 + 27 + 3 * F) F * Assn.free (hp_1 + 27 + 4 * F) F *
      Assn.free (hp_1 + 27 + 5 * F) F * Assn.free (hp_1 + 27 + 6 * F) F *
      Assn.free (hp_1 + 27 + 7 * F) F * Assn.free (hp_1 + 27 + 8 * F) nG by
    symm; repeat rw [lpCS_fstep (by wr_omega)]
    congr 1; wr_omega)
  -- Header reads
  sep_step; have ha' : a = partStart cylPs 0 := ha.trans (lpCS_ps_get cylPs (by wr_omega) _); subst ha'; clear ha
  sep_step; have hs' : s_1 = s := hs_1.trans ((lpCS_rd_cyl0 cylPs (by wr_omega) (by wr_omega) _).trans (by simp only [hC0, List.getElem_cons_zero])); subst hs'; clear hs_1
  sep_step; have hK' : K_1 = K := hK_1.trans ((lpCS_rd_cyl cylPs (by wr_omega) (by wr_omega) _).trans (by simp only [hC0, List.getElem_cons_succ, List.getElem_cons_zero])); subst hK'; clear hK_1
  sep_step; have hnc' : nc_1 = nc := hnc_1.trans ((lpCS_rd_cyl cylPs (by wr_omega) (by wr_omega) _).trans (by simp only [hC0, List.getElem_cons_succ, List.getElem_cons_zero])); subst hnc'; clear hnc_1
  sep_step; sep_step; sep_step
  sep_step; have ha' : a = partStart cylPs 1 := ha.trans (lpCS_ps_get cylPs (by wr_omega) _); subst ha'; clear ha
  sep_step; have hn' : nG_1 = nG := hnG_1.trans ((lpCS_rd_cyl0 cylPs (by wr_omega) (by wr_omega) _).trans (by simp only [hC1, (lpCS_graph_header I.S.graph).1]; rfl)); subst hn'; clear hnG_1
  sep_step; have hm' : mG_1 = mG := hmG_1.trans ((lpCS_rd_cyl cylPs (by wr_omega) (by wr_omega) _).trans (by simp only [hC1, (lpCS_graph_header I.S.graph).2]; rfl)); subst hm'; clear hmG_1
  sep_step; sep_step
  sep_step; have ha' : a = partStart cylPs 5 := ha.trans (lpCS_ps_get cylPs (by wr_omega) _); subst ha'; clear ha
  sep_step; have hb' : b = I.T.outerFlag.1 := hb.trans ((lpCS_rd_cyl0 cylPs (by wr_omega) (by wr_omega) _).trans (by simp only [hC5, List.getElem_cons_zero])); subst hb'; clear hb
  sep_step
  sep_step; have hb' : b = I.T.centerFlag.1 := hb.trans ((lpCS_rd_cyl cylPs (by wr_omega) (by wr_omega) _).trans (by simp only [hC5, List.getElem_cons_succ, List.getElem_cons_zero])); subst hb'; clear hb
  sep_step
  sep_step; have ha' : a = partStart cylPs 4 := ha.trans (lpCS_ps_get cylPs (by wr_omega) _); subst ha'; clear ha
  sep_step; subst hpM
  sep_step; have hF' : F_1 = F := hF_1.trans ((lpCS_rd_cyl0 cylPs (by wr_omega) (by wr_omega) _).trans (by simp only [hC4, hMF0])); subst hF'; clear hF_1
  sep_step
  dsimp only [List.set_cons_succ, List.set_cons_zero]
  -- Call 1: `lcUnpackMap`
  sep_step; sep_step; sep_step
  have : cur = hp_1 + 27 + F := by wr_omega
  subst this; clear hcur
  sep_step; sep_step
  have : cur = hp_1 + 27 + 2 * F := by wr_omega
  subst this; clear hcur
  sep_step; sep_step
  have : cur = hp_1 + 27 + 3 * F := by wr_omega
  subst this; clear hcur
  sep_step; sep_step
  have : cur = hp_1 + 27 + 4 * F := by wr_omega
  subst this; clear hcur
  sep_step
  dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_apply (lp_encParts_focus pCyl cylPs (i := 4) (by wr_omega))
  rw [hC4]
  sep_step from (I.T.map, F)
  rw [← hC4]; sep_apply (lp_encParts_focus pCyl cylPs (i := 4) (by wr_omega)).symm
  -- Call 2: `rectUnpackPeelTables`
  sep_step; sep_step
  have : cur = hp_1 + 27 + 5 * F := by wr_omega
  subst this; clear hcur
  sep_step; sep_step
  have : cur = hp_1 + 27 + 6 * F := by wr_omega
  subst this; clear hcur
  sep_step; sep_step
  have : cur = hp_1 + 27 + 7 * F := by wr_omega
  subst this; clear hcur
  sep_step; sep_step
  have : cur = hp_1 + 27 + 8 * F := by wr_omega
  subst this; clear hcur
  sep_step; sep_step; sep_step; sep_step
  dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step from (I.T.map, F)
  -- Call 3: `lcNodeMask`
  sep_step; sep_step
  have : cur = hp_1 + 27 + 8 * F + nG := by wr_omega
  subst this; clear hcur
  sep_step
  dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step from (I.T.map, F, nG)
  -- Return
  subst hpT1N hpT2N hpLbN ha hb hd he ha_1
  refine SE.ret (v := hp_1 + 27 + 8 * F + nG) (EvalsTo.reg _) rfl rfl ?_
  dsimp only [Expr.size, Spec.withCost, lpCropSetupASpec]
  let QA : Assn := Assn.list (hp_1 + 27) (tab F I.T.map.t0N) *
    Assn.list (hp_1 + 27 + F) (tab F I.T.map.t1N) *
    Assn.list (hp_1 + 27 + 2 * F) (tab F I.T.map.t2N)
  have hQA_blk :
      Assn.list (hp_1 + 27 + 3 * F) (tab F I.T.map.labN) *
      Assn.list (hp_1 + 27 + 4 * F) (mapT0Table I.T.map.toMap) *
      Assn.list (hp_1 + 27 + 5 * F) (mapT1Table I.T.map.toMap) *
      Assn.list (hp_1 + 27 + 6 * F) (mapT2Table I.T.map.toMap) *
      Assn.list (hp_1 + 27 + 7 * F) (nodeMapLabTable I.T.map) *
      Assn.list (hp_1 + 27 + 8 * F) (lcNodeMaskDet I.T.map nG) * QA ≤
        Assn.block (hp_1 + 27) (8 * F + nG) := by
    have h0 : Assn.list (hp_1 + 27) (tab F I.T.map.t0N) ≤ Assn.block (hp_1 + 27) F := Assn.list_le_block (by simp)
    have h1 : Assn.list (hp_1 + 27 + F) (tab F I.T.map.t1N) ≤ Assn.block (hp_1 + 27 + F) F := Assn.list_le_block (by simp)
    have h2 : Assn.list (hp_1 + 27 + 2 * F) (tab F I.T.map.t2N) ≤ Assn.block (hp_1 + 27 + 2 * F) F := Assn.list_le_block (by simp)
    have h3 : Assn.list (hp_1 + 27 + 3 * F) (tab F I.T.map.labN) ≤ Assn.block (hp_1 + 27 + 3 * F) F := Assn.list_le_block (by simp)
    have h4 : Assn.list (hp_1 + 27 + 4 * F) (mapT0Table I.T.map.toMap) ≤ Assn.block (hp_1 + 27 + 4 * F) F := Assn.list_le_block (by simp [mapT0Table, F])
    have h5 : Assn.list (hp_1 + 27 + 5 * F) (mapT1Table I.T.map.toMap) ≤ Assn.block (hp_1 + 27 + 5 * F) F := Assn.list_le_block (by simp [mapT1Table, F])
    have h6 : Assn.list (hp_1 + 27 + 6 * F) (mapT2Table I.T.map.toMap) ≤ Assn.block (hp_1 + 27 + 6 * F) F := Assn.list_le_block (by simp [mapT2Table, F])
    have h7 : Assn.list (hp_1 + 27 + 7 * F) (nodeMapLabTable I.T.map) ≤ Assn.block (hp_1 + 27 + 7 * F) F := Assn.list_le_block (by simp [nodeMapLabTable, F])
    have h8 : Assn.list (hp_1 + 27 + 8 * F) (lcNodeMaskDet I.T.map nG) ≤ Assn.block (hp_1 + 27 + 8 * F) nG := Assn.list_le_block hnmL
    rw [lpCS_rearrA, show 8 * F + nG = F + F + F + F + F + F + F + F + nG by wr_omega]
    exact lpCS_bstep' (lpCS_bstep' (lpCS_bstep' (lpCS_bstep' (lpCS_bstep' (lpCS_bstep'
      (lpCS_bstep' (lpCS_bstep' h0 h1 (by wr_omega)) h2 (by wr_omega)) h3 (by wr_omega)) h4 (by wr_omega))
      h5 (by wr_omega)) h6 (by wr_omega)) h7 (by wr_omega)) h8 (by wr_omega)
  sep_exists pCyl, hp_1, QA
  dsimp only [QA, lcUnpackMapCost, rectUnpackPeelTablesCost, lcNodeMaskCost]
  sep_entail

end MinorDecomp
