/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunCrop1A
import all MinorDecomp.Nest.BandAlgoGlueChordTab
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Part 1B: Cell Tables, Edge Map, Chords, and Shrunk Faces (`BandAlgoPlanarRunCrop1B`)

Splits Stage (a) cell setup into two small procedures and combines them:
- `lpCropSetupB1`: reads `I.R.cells` (`lcReadCells`) and terminal codes (`lcPortCodes`).
- `lpCropSetupB2`: builds the edge-cell table (`lcEdgeCellTab`), chord table (`lcCylChordTab`),
  and shrunk face list (`lcSelectShrunk`).
- `lpCropSetupB`: runs `lpCropSetupB1` followed by `lpCropSetupB2`, collapsing all cell scratch
  into `Assn.block cur (lpCropSetupBSpace E nc mG)`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Sub-Procedure B1: Cell Arrays and Terminal Codes (`lpCropSetupB1`) -/

@[expose] public section

def lpCropSetupB1Space (E nc : ℕ) : ℕ := 3 * E + 8 * nc + 3
def lpCropSetupB2Space (nc mG : ℕ) : ℕ := 11 * nc + mG
def lpCropSetupBSpace (E nc mG : ℕ) : ℕ := 3 * E + 19 * nc + 3 + mG

def lpCropSetupB1Cost (E : ℕ) : ℕ := 650 * E + 500
def lpCropSetupB2Cost (E : ℕ) : ℕ := 750 * E + 500
def lpCropSetupBCost (E : ℕ) : ℕ := 1500 * E + 1200

/-- Read `I.R.cells` and compute the 3 terminal-code tables `pC0, pC1, pC2`.
Writes `hp+5..10` (`pPF, pPO, pVF, pVO, pEF, pEO`) and returns `cur + lpCropSetupB1Space`. -/
wram_def lpCropSetupB1 (readCellsP portCodesP : ℕ) (pCyl, hp, cur, cap) {
  nc := mem[hp + 16]
  a := mem[pCyl + 4]
  pR := pCyl + a
  rF := mem[pR]
  cSt := 3 + 4 * rF
  pFace := cur; cur := cur + nc
  pNp := cur; cur := cur + nc
  pPF := cur; cur := cur + cap
  pPO := cur; cur := cur + nc + 1
  pVF := cur; cur := cur + cap
  pVO := cur; cur := cur + nc + 1
  pEF := cur; cur := cur + cap
  pEO := cur; cur := cur + nc + 1
  mem[hp + 5] := pPF; mem[hp + 6] := pPO
  mem[hp + 7] := pVF; mem[hp + 8] := pVO
  mem[hp + 9] := pEF; mem[hp + 10] := pEO
  t := readCellsP(pR, cSt, nc, pFace, pNp, pPF, pPO, pVF, pVO, pEF, pEO)
  pC0 := cur; cur := cur + nc
  pC1 := cur; cur := cur + nc
  pC2 := cur; cur := cur + nc
  t := portCodesP(pNp, pPF, pPO, nc, pC0, pC1, pC2)
  return cur
}

/-- Spec of `lpCropSetupB1`. -/
def lpCropSetupB1Spec (w : ℕ) : Spec Lemma107PlanarInput where
  pre := fun I args =>
    let cylPs := cylParts I.T I.hR I.arcChoice I.hN I.P
    let E := I.enc.length
    let nc := I.R.cells.length
    ⨆ (pCyl : ℕ) (hp : ℕ) (cur : ℕ),
      ⌜args = [pCyl, hp, cur, E] ∧ I.Pre lemma107PlanarD ∧
        pCyl + (encParts cylPs).length < 2 ^ w ∧
        hp + 27 < 2 ^ w ∧ cur + lpCropSetupB1Space E nc < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      Assn.list pCyl (encParts cylPs) *
      Assn.list (hp + 14) [I.s, I.K, nc, I.S.graph.n, I.S.graph.m, I.T.map.F,
        I.T.outerFlag.1, I.T.centerFlag.1] *
      Assn.free (hp + 5) 6 *
      Assn.free cur (lpCropSetupB1Space E nc)
  post := fun I args ret =>
    ⨆ (pCyl : ℕ) (hp : ℕ) (cur : ℕ) (QB1 : Assn),
      let cylPs := cylParts I.T I.hR I.arcChoice I.hN I.P
      let E := I.enc.length
      let nc := I.R.cells.length
      let ps := I.R.cells.map Cell.ports
      let vs := I.R.cells.map Cell.verts
      let es := I.R.cells.map Cell.edges
      let pNp := cur + nc
      let pPF := cur + 2 * nc
      let pPO := pPF + E
      let pVF := pPO + nc + 1
      let pVO := pVF + E
      let pEF := pVO + nc + 1
      let pEO := pEF + E
      let pC0 := pEO + nc + 1
      let pC1 := pC0 + nc
      let pC2 := pC1 + nc
      ⌜args = [pCyl, hp, cur, E] ∧ ret = cur + lpCropSetupB1Space E nc ∧
        (Assn.list pNp (I.R.cells.map fun c => c.ports.length) *
         Assn.list pPF (ps.flatten ++ List.replicate (E - ps.flatten.length) 0) *
         Assn.list pPO (csrListOffs ps) *
         Assn.list pVF (vs.flatten ++ List.replicate (E - vs.flatten.length) 0) *
         Assn.list pVO (csrListOffs vs) *
         Assn.list pEF (es.flatten ++ List.replicate (E - es.flatten.length) 0) *
         Assn.list pEO (csrListOffs es) *
         Assn.list pC0 (I.R.cells.map fun c => cellPortCode c 0) *
         Assn.list pC1 (I.R.cells.map fun c => cellPortCode c 1) *
         Assn.list pC2 (I.R.cells.map fun c => cellPortCode c 2) * QB1 ≤
           Assn.block cur (lpCropSetupB1Space E nc))⌝ *
      Assn.list pCyl (encParts cylPs) *
      Assn.list (hp + 14) [I.s, I.K, nc, I.S.graph.n, I.S.graph.m, I.T.map.F,
        I.T.outerFlag.1, I.T.centerFlag.1] *
      Assn.list (hp + 5) [pPF, pPO, pVF, pVO, pEF, pEO] *
      Assn.list pNp (I.R.cells.map fun c => c.ports.length) *
      Assn.list pPF (ps.flatten ++ List.replicate (E - ps.flatten.length) 0) *
      Assn.list pPO (csrListOffs ps) *
      Assn.list pVF (vs.flatten ++ List.replicate (E - vs.flatten.length) 0) *
      Assn.list pVO (csrListOffs vs) *
      Assn.list pEF (es.flatten ++ List.replicate (E - es.flatten.length) 0) *
      Assn.list pEO (csrListOffs es) *
      Assn.list pC0 (I.R.cells.map fun c => cellPortCode c 0) *
      Assn.list pC1 (I.R.cells.map fun c => cellPortCode c 1) *
      Assn.list pC2 (I.R.cells.map fun c => cellPortCode c 2) * QB1

end

private lemma lpCS_splitB1_free (cur E nc : ℕ) :
    let pNp := cur + nc
    let pPF := cur + 2 * nc
    let pPO := pPF + E
    let pVF := pPO + nc + 1
    let pVO := pVF + E
    let pEF := pVO + nc + 1
    let pEO := pEF + E
    let pC0 := pEO + nc + 1
    let pC1 := pC0 + nc
    let pC2 := pC1 + nc
    Assn.free cur (lpCropSetupB1Space E nc) =
      Assn.free cur nc * Assn.free pNp nc *
      Assn.free pPF E * Assn.free pPO (nc + 1) * Assn.free pVF E * Assn.free pVO (nc + 1) *
      Assn.free pEF E * Assn.free pEO (nc + 1) *
      Assn.free pC0 nc * Assn.free pC1 nc * Assn.free pC2 nc := by
  dsimp only
  symm; repeat rw [lpCS_fstep (by wr_omega)]
  congr 1; dsimp [lpCropSetupB1Space]; wr_omega

private lemma lpCS_rearrB1 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Assn) :
    a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 * a10 * a0 =
      a0 * a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 * a10 := by ac_rfl

set_option maxHeartbeats 2500000 in
public theorem lpCropSetupB1_meets {w : ℕ} {prog : Program} {fn readCellsP portCodesP : ℕ}
    (hp : prog.procs[fn]? = some (lpCropSetupB1 readCellsP portCodesP))
    (hCells : Meets w prog readCellsP ((lcReadCellsSpec w).withCost fun x _ =>
      lcReadCellsCost x.cells.length (x.cells.flatMap Cell.encode).length))
    (hPorts : Meets w prog portCodesP ((lcPortCodesSpec w).withCost fun x _ =>
      lcPortCodesCost x.1.length)) :
    Meets w prog fn ((lpCropSetupB1Spec w).withCost fun I _ => lpCropSetupB1Cost I.enc.length) := by
  sep_enter I with hpre hpCylFit hhpFit hcurFit hw10
  dsimp only [lpCropSetupB1Cost, lcReadCellsCost, lcPortCodesCost]
  have hcurFit' : cur + (3 * I.enc.length + 8 * I.R.cells.length + 3) < 2 ^ w := hcurFit
  have hb : PlanarInputBounds I := planarInputBounds I
  wr_set E := I.enc.length with hE_def
  wr_set cylPs := cylParts I.T I.hR I.arcChoice I.hN I.P with hcyl_def
  wr_set nc := I.R.cells.length
  have hCpL : cylPs.length = 9 + 3 * I.s + 2 * I.K + nc := lpCS_cyl_len I
  have hCpEncL := encParts_length cylPs
  have hcyl4 : 4 < (encParts cylPs).length := by wr_omega
  have hC3 : cylPs.getD 3 [] = I.R.encode := by simp [cylPs, cylParts]
  have hC3L : 1 ≤ (cylPs.getD 3 []).length := by rw [hC3]; simp [Rendition.encode]; wr_omega
  have hR_pos : 1 ≤ I.R.encode.length := by simp [Rendition.encode]; wr_omega
  have hle3 : partStart cylPs 3 + I.R.encode.length ≤ (encParts cylPs).length := by
    rw [← hC3]; exact partStart_add_le cylPs (i := 3) (by wr_omega)
  have hle3_0 : partStart cylPs 3 < (encParts cylPs).length := by wr_omega
  have hps_le : (I.R.cells.map Cell.ports).flatten.length ≤ E := hb.hports_flat
  have hvs_le : (I.R.cells.map Cell.verts).flatten.length ≤ E := hb.hverts_flat
  have hes_le : (I.R.cells.map Cell.edges).flatten.length ≤ E := hb.hedges_flat
  have hce_le : (I.R.cells.flatMap Cell.encode).length ≤ E := hb.hcells_enc
  have hR_enc_le : I.R.encode.length ≤ E := hb.hR_enc
  have hnc_le : nc ≤ E := hb.hnc
  have hcSt_le : 3 + 4 * I.R.map.F ≤ I.R.encode.length := by
    have := glueNodeMap_encode_length I.R.map; simp [Rendition.encode]; wr_omega
  have h34F_lt : 3 + 4 * I.R.map.F + I.R.encode.length < 2 ^ w := by wr_omega
  have hcells_pre := lpCS_rend_cells_prefix I.R
  have hports_fit : ∀ a ∈ (I.R.cells.map Cell.ports).flatten, a + 1 < 2 ^ w := fun a ha => by
    have := lpCS_ports_lt I a ha; have := hb.hn; dsimp [lpCropSetupB1Space] at hcurFit; wr_omega
  clear_value cylPs
  sep_apply (show Assn.free (hp_1 + 5) 6 = Assn.list (hp_1 + 5) [0, 0, 0, 0, 0, 0] from rfl)
  wr_set pNp := cur + nc with hpNp_d
  wr_set pPF := cur + 2 * nc with hpPF_d
  wr_set pPO := pPF + E with hpPO_d
  wr_set pVF := pPO + nc + 1 with hpVF_d
  wr_set pVO := pVF + E with hpVO_d
  wr_set pEF := pVO + nc + 1 with hpEF_d
  wr_set pEO := pEF + E with hpEO_d
  wr_set pC0 := pEO + nc + 1 with hpC0_d
  wr_set pC1 := pC0 + nc with hpC1_d
  wr_set pC2 := pC1 + nc with hpC2_d
  clear_value pNp pPF pPO pVF pVO pEF pEO pC0 pC1 pC2
  sep_apply (show Assn.free cur (lpCropSetupB1Space E nc) =
      Assn.free cur nc * Assn.free pNp nc *
      Assn.free pPF E * Assn.free pPO (nc + 1) * Assn.free pVF E * Assn.free pVO (nc + 1) *
      Assn.free pEF E * Assn.free pEO (nc + 1) *
      Assn.free pC0 nc * Assn.free pC1 nc * Assn.free pC2 nc by
    simpa [hpNp_d, hpPF_d, hpPO_d, hpVF_d, hpVO_d, hpEF_d, hpEO_d, hpC0_d, hpC1_d, hpC2_d] using
      lpCS_splitB1_free cur E nc)
  -- Read `nc`, `pR`, `cSt`
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hnc_1; subst hnc_1
  sep_step; have ha' : a = partStart cylPs 3 := ha.trans (lpCS_ps_get cylPs (by wr_omega) _); subst ha'; clear ha
  sep_step; subst hpR
  sep_step; have hrF' : rF = I.R.map.F := hrF.trans ((lpCS_rd_cyl0 cylPs (by wr_omega) (by wr_omega) _).trans (by simp only [hC3, lpCS_rend_F_get I.R])); subst hrF'; clear hrF
  sep_step
  -- Allocations + Call 1: `lcReadCells`
  sep_step; sep_step
  sep_step; sep_step; have : pPF = cur_1 := by wr_omega
  subst this; clear hcur_1
  sep_step; sep_step
  sep_step; sep_step; have : pVF = cur_1 := by wr_omega
  subst this; clear hcur_1
  sep_step; sep_step
  sep_step; sep_step; have : pEF = cur_1 := by wr_omega
  subst this; clear hcur_1
  sep_step; sep_step
  sep_step; sep_step; have : pC0 = cur_1 := by wr_omega
  subst this; clear hcur_1
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_apply (lp_encParts_focus pCyl cylPs (i := 3) (by wr_omega))
  rw [hC3]
  sep_step from ⟨I.R.encode, 3 + 4 * I.R.map.F, I.R.cells, E⟩
  rw [← hC3]; sep_apply (lp_encParts_focus pCyl cylPs (i := 3) (by wr_omega)).symm
  -- Call 2: `lcPortCodes`
  sep_step; sep_step
  sep_step; sep_step; have : pC2 = cur_1 := by wr_omega
  subst this; clear hcur_1
  sep_step; sep_step
  sep_step from (I.R.cells, E)
  -- Normalize descriptor slice `[pPF, pPF + E, pVF, pVF + E, pEF, pEF + E]`
  sep_apply (show Assn.list (hp_1 + 5) [pPF, pPF + E, pVF, pVF + E, pEF, pEF + E] =
      Assn.list (hp_1 + 5) [pPF, pPO, pVF, pVO, pEF, pEO] by
    rw [hpPO_d, hpVO_d, hpEO_d])
  -- Return
  refine SE.ret (v := pC2 + nc) (EvalsTo.reg _) rfl rfl ?_
  dsimp only [Expr.size, Spec.withCost, lpCropSetupB1Spec]
  let QB1 : Assn := Assn.list cur (I.R.cells.map Cell.face)
  wr_set ps := I.R.cells.map Cell.ports
  wr_set vs := I.R.cells.map Cell.verts
  wr_set es := I.R.cells.map Cell.edges
  have hQB1_blk :
      Assn.list pNp (I.R.cells.map fun c => c.ports.length) *
      Assn.list pPF (ps.flatten ++ List.replicate (E - ps.flatten.length) 0) *
      Assn.list pPO (csrListOffs ps) *
      Assn.list pVF (vs.flatten ++ List.replicate (E - vs.flatten.length) 0) *
      Assn.list pVO (csrListOffs vs) *
      Assn.list pEF (es.flatten ++ List.replicate (E - es.flatten.length) 0) *
      Assn.list pEO (csrListOffs es) *
      Assn.list pC0 (I.R.cells.map fun c => cellPortCode c 0) *
      Assn.list pC1 (I.R.cells.map fun c => cellPortCode c 1) *
      Assn.list pC2 (I.R.cells.map fun c => cellPortCode c 2) * QB1 ≤
        Assn.block cur (lpCropSetupB1Space E nc) := by
    have h0 : Assn.list cur (I.R.cells.map Cell.face) ≤ Assn.block cur nc := Assn.list_le_block (by simp [nc])
    have h1 : Assn.list pNp (I.R.cells.map fun c => c.ports.length) ≤ Assn.block pNp nc := Assn.list_le_block (by simp [nc])
    have h2 : Assn.list pPF (ps.flatten ++ List.replicate (E - ps.flatten.length) 0) ≤ Assn.block pPF E :=
      Assn.list_le_block (by rw [List.length_append, List.length_replicate]; wr_omega)
    have h3 : Assn.list pPO (csrListOffs ps) ≤ Assn.block pPO (nc + 1) := Assn.list_le_block (by simp [csrListOffs, ps, nc])
    have h4 : Assn.list pVF (vs.flatten ++ List.replicate (E - vs.flatten.length) 0) ≤ Assn.block pVF E :=
      Assn.list_le_block (by rw [List.length_append, List.length_replicate]; wr_omega)
    have h5 : Assn.list pVO (csrListOffs vs) ≤ Assn.block pVO (nc + 1) := Assn.list_le_block (by simp [csrListOffs, vs, nc])
    have h6 : Assn.list pEF (es.flatten ++ List.replicate (E - es.flatten.length) 0) ≤ Assn.block pEF E :=
      Assn.list_le_block (by rw [List.length_append, List.length_replicate]; wr_omega)
    have h7 : Assn.list pEO (csrListOffs es) ≤ Assn.block pEO (nc + 1) := Assn.list_le_block (by simp [csrListOffs, es, nc])
    have h8 : Assn.list pC0 (I.R.cells.map fun c => cellPortCode c 0) ≤ Assn.block pC0 nc := Assn.list_le_block (by simp [nc])
    have h9 : Assn.list pC1 (I.R.cells.map fun c => cellPortCode c 1) ≤ Assn.block pC1 nc := Assn.list_le_block (by simp [nc])
    have h10 : Assn.list pC2 (I.R.cells.map fun c => cellPortCode c 2) ≤ Assn.block pC2 nc := Assn.list_le_block (by simp [nc])
    rw [lpCS_rearrB1, show lpCropSetupB1Space E nc = nc + nc + E + (nc + 1) + E + (nc + 1) +
      E + (nc + 1) + nc + nc + nc by dsimp [lpCropSetupB1Space]; wr_omega]
    exact lpCS_bstep' (lpCS_bstep' (lpCS_bstep' (lpCS_bstep' (lpCS_bstep' (lpCS_bstep'
      (lpCS_bstep' (lpCS_bstep' (lpCS_bstep' (lpCS_bstep' h0 h1 (by wr_omega)) h2 (by wr_omega))
      h3 (by wr_omega)) h4 (by wr_omega)) h5 (by wr_omega)) h6 (by wr_omega)) h7 (by wr_omega))
      h8 (by wr_omega)) h9 (by wr_omega)) h10 (by wr_omega)
  have hret1 : pC2 + nc = cur + lpCropSetupB1Space E nc := by dsimp [lpCropSetupB1Space]; wr_omega
  simp only [hpNp_d, hpPF_d, hpPO_d, hpVF_d, hpVO_d, hpEF_d, hpEO_d, hpC0_d, hpC1_d, hpC2_d] at hQB1_blk hret1 ⊢
  sep_exists pCyl, hp_1, cur, QB1
  unfold lcReadCellsCost lcPortCodesCost; wr_omega

/-! ## 2. Sub-Procedure B2: Edge-Cell Table, Chord Table, and Shrunk Faces (`lpCropSetupB2`) -/

@[expose] public section

/-- Build `lcEdgeCellTab`, `lcCylChordTab`, and `lcSelectShrunk`.
Reads `s, K, nc, mG` from `hp+14..18` and `pPF, pEF, pEO` from `hp+5, hp+9, hp+10`; derives
`pNp = pPF - nc` and `pC0, pC1, pC2` immediately before `cur`. Writes `hp+11` and `hp+25..26`. -/
wram_def lpCropSetupB2 (edgeCellP chordTabP selShrunkP : ℕ) (pCyl, hp, cur) {
  s := mem[hp + 14]
  K := mem[hp + 15]
  nc := mem[hp + 16]
  mG := mem[hp + 18]
  pPF := mem[hp + 5]
  pEF := mem[hp + 9]
  pEO := mem[hp + 10]
  pNp := pPF - nc
  pC2 := cur - nc
  pC1 := cur - 2 * nc
  pC0 := cur - 3 * nc
  pEdge := cur; cur := cur + mG
  mem[hp + 25] := pEdge
  t := edgeCellP(pEF, pEO, nc, pEdge, mG)
  pChord := cur; cur := cur + 10 * nc
  mem[hp + 26] := pChord
  t := chordTabP(pCyl, 9 + 3 * s + 2 * K, nc, pNp, pC0, pC1, pC2, pChord)
  pShr := cur; cur := cur + nc
  mem[hp + 11] := pShr
  t := selShrunkP(pCyl, nc, pShr)
  return cur
}

/-- Spec of `lpCropSetupB2`. -/
def lpCropSetupB2Spec (w : ℕ) : Spec (Lemma107PlanarInput × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun ⟨I, pPF, pPO, pVF, pVO, pEF, pEO⟩ args =>
    let cylPs := cylParts I.T I.hR I.arcChoice I.hN I.P
    let E := I.enc.length
    let nc := I.R.cells.length
    let mG := I.S.graph.m
    let es := I.R.cells.map Cell.edges
    ⨆ (pCyl : ℕ) (hp : ℕ) (cur : ℕ),
      ⌜args = [pCyl, hp, cur] ∧ I.Pre lemma107PlanarD ∧ nc ≤ pPF ∧ 3 * nc ≤ cur ∧
        pCyl + (encParts cylPs).length < 2 ^ w ∧ 2 * (encParts cylPs).length < 2 ^ w ∧
        hp + 27 < 2 ^ w ∧ pPF < 2 ^ w ∧ pEF + E < 2 ^ w ∧ pEO + nc + 1 < 2 ^ w ∧
        cur + lpCropSetupB2Space nc mG < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      Assn.list pCyl (encParts cylPs) *
      Assn.list (hp + 14) [I.s, I.K, nc, I.S.graph.n, mG, I.T.map.F,
        I.T.outerFlag.1, I.T.centerFlag.1] *
      Assn.list (hp + 5) [pPF, pPO, pVF, pVO, pEF, pEO] *
      Assn.list (pPF - nc) (I.R.cells.map fun c => c.ports.length) *
      Assn.list pEF (es.flatten ++ List.replicate (E - es.flatten.length) 0) *
      Assn.list pEO (csrListOffs es) *
      Assn.list (cur - 3 * nc) (I.R.cells.map fun c => cellPortCode c 0) *
      Assn.list (cur - 2 * nc) (I.R.cells.map fun c => cellPortCode c 1) *
      Assn.list (cur - nc) (I.R.cells.map fun c => cellPortCode c 2) *
      Assn.free (hp + 11) 1 * Assn.free (hp + 25) 2 *
      Assn.free cur (lpCropSetupB2Space nc mG)
  post := fun ⟨I, pPF, pPO, pVF, pVO, pEF, pEO⟩ args ret =>
    ⨆ (pCyl : ℕ) (hp : ℕ) (cur : ℕ),
      let cylPs := cylParts I.T I.hR I.arcChoice I.hN I.P
      let E := I.enc.length
      let nc := I.R.cells.length
      let mG := I.S.graph.m
      let es := I.R.cells.map Cell.edges
      let pChord := cur + mG
      let pShr := cur + mG + 10 * nc
      ⌜args = [pCyl, hp, cur] ∧ ret = cur + lpCropSetupB2Space nc mG ∧
        (Assn.list cur (lcEdgeCellTabDet I.R.cells mG) *
         Assn.list pChord (lcChordTabDet I.R.cells fun k => cylPs.getD (9 + 3 * I.s + 2 * I.K + k) []) *
         Assn.list pShr (List.ofFn fun i : Fin nc => (I.T.shrunkFace I.arcChoice i).1) ≤
           Assn.block cur (lpCropSetupB2Space nc mG))⌝ *
      Assn.list pCyl (encParts cylPs) *
      Assn.list (hp + 14) [I.s, I.K, nc, I.S.graph.n, mG, I.T.map.F,
        I.T.outerFlag.1, I.T.centerFlag.1] *
      Assn.list (hp + 5) [pPF, pPO, pVF, pVO, pEF, pEO] *
      Assn.list (pPF - nc) (I.R.cells.map fun c => c.ports.length) *
      Assn.list pEF (es.flatten ++ List.replicate (E - es.flatten.length) 0) *
      Assn.list pEO (csrListOffs es) *
      Assn.list (cur - 3 * nc) (I.R.cells.map fun c => cellPortCode c 0) *
      Assn.list (cur - 2 * nc) (I.R.cells.map fun c => cellPortCode c 1) *
      Assn.list (cur - nc) (I.R.cells.map fun c => cellPortCode c 2) *
      Assn.list (hp + 11) [pShr] * Assn.list (hp + 25) [cur, pChord] *
      Assn.list cur (lcEdgeCellTabDet I.R.cells mG) *
      Assn.list pChord (lcChordTabDet I.R.cells fun k => cylPs.getD (9 + 3 * I.s + 2 * I.K + k) []) *
      Assn.list pShr (List.ofFn fun i : Fin nc => (I.T.shrunkFace I.arcChoice i).1)

end

set_option maxHeartbeats 1500000 in
public theorem lpCropSetupB2_meets {w : ℕ} {prog : Program} {fn edgeCellP chordTabP selShrunkP : ℕ}
    (hp : prog.procs[fn]? = some (lpCropSetupB2 edgeCellP chordTabP selShrunkP))
    (hEdgeC : Meets w prog edgeCellP ((lcEdgeCellTabSpec w).withCost fun x _ =>
      lcEdgeCellTabCost (x.1.map Cell.edges).flatten.length x.1.length))
    (hChord : Meets w prog chordTabP ((lcCylChordTabSpec w).withCost fun x _ =>
      lcCylChordTabCost x.cells.length))
    (hShr : Meets w prog selShrunkP ((lcSelectShrunkSpec w).withCost fun x _ =>
      lcSelectShrunkCost x.2)) :
    Meets w prog fn ((lpCropSetupB2Spec w).withCost fun x _ => lpCropSetupB2Cost x.1.enc.length) := by
  sep_enter ⟨I, pPF, pPO, pVF, pVO, pEF, pEO⟩ with hpre hncpPF h3nc hpCylFit h2CylFit hhpFit hpPFFit hpEFFit hpEOFit hcurFit hw10
  dsimp only [lpCropSetupB2Cost, lcEdgeCellTabCost, lcCylChordTabCost, lcSelectShrunkCost]
  have hcurFit' : cur + (11 * I.R.cells.length + I.S.graph.m) < 2 ^ w := hcurFit
  have hb : PlanarInputBounds I := planarInputBounds I
  wr_set E := I.enc.length with hE_def
  wr_set cylPs := cylParts I.T I.hR I.arcChoice I.hN I.P with hcyl_def
  wr_set s := I.s; wr_set K := I.K; wr_set nc := I.R.cells.length; wr_set mG := I.S.graph.m
  have hCpL : cylPs.length = 9 + 3 * s + 2 * K + nc := lpCS_cyl_len I
  have hCpEncL := encParts_length cylPs
  have hC6L : (cylPs.getD 6 []).length = nc := by simp [cylPs, cylParts, nc]
  have hC7L : (cylPs.getD 7 []).length = nc := by simp [cylPs, cylParts, nc]
  have hC8L : (cylPs.getD 8 []).length = nc := by simp [cylPs, cylParts, nc]
  have hshrEq : lcSelectShrunkDet (cylPs.getD 6 []) (cylPs.getD 7 []) (cylPs.getD 8 []) nc =
      List.ofFn fun i : Fin nc => (I.T.shrunkFace I.arcChoice i).1 :=
    lcSelectShrunkDet_cylParts I.T I.hR I.arcChoice I.hN I.P
  have hes_le : (I.R.cells.map Cell.edges).flatten.length ≤ E := hb.hedges_flat
  have hnc_le : nc ≤ E := hb.hnc
  have hm_le : mG ≤ E := hb.hm
  have hecL : (lcEdgeCellTabDet I.R.cells mG).length = mG := by
    have hinner : ∀ (es : List ℕ) (k : ℕ) (a : List ℕ),
        (es.foldl (fun a e => if e < a.length then a.set e k else a) a).length = a.length := by
      intro es k; induction es with
      | nil => intro a; rfl
      | cons _ _ ih => intro a; simp only [List.foldl_cons]; rw [ih]; split_ifs <;> simp
    have houter : ∀ (ks : List ℕ) (a : List ℕ),
        (ks.foldl (fun acc k => (I.R.cells.getD k emptyCell).edges.foldl
          (fun a e => if e < a.length then a.set e k else a) acc) a).length = a.length := by
      intro ks; induction ks with
      | nil => intro a; rfl
      | cons k _ ih => intro a; simp only [List.foldl_cons]; rw [ih, hinner]
    exact (houter _ _).trans (List.length_replicate ..)
  clear_value cylPs
  sep_apply (show Assn.free (hp_1 + 11) 1 = Assn.list (hp_1 + 11) [0] from rfl)
  sep_apply (show Assn.free (hp_1 + 25) 2 = Assn.list (hp_1 + 25) [0, 0] from rfl)
  sep_apply (show Assn.free cur (lpCropSetupB2Space nc mG) =
      Assn.free cur mG * Assn.free (cur + mG) (10 * nc) * Assn.free (cur + mG + 10 * nc) nc by
    symm; repeat rw [lpCS_fstep (by wr_omega)]
    congr 1; dsimp [lpCropSetupB2Space]; wr_omega)
  -- Read scalars and pointers
  sep_step; simp only [List.getElem_cons_zero] at hs_1; subst hs_1
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hK_1; subst hK_1
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hnc_1; subst hnc_1
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hmG_1; subst hmG_1
  sep_step; have : pPF = pPF_1 := (by simp only [List.getElem_cons_zero] at hpPF_1; exact hpPF_1.symm); subst this; clear hpPF_1
  sep_step; have : pEF = pEF_1 := (by simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpEF_1; exact hpEF_1.symm); subst this; clear hpEF_1
  sep_step; have : pEO = pEO_1 := (by simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpEO_1; exact hpEO_1.symm); subst this; clear hpEO_1
  sep_step; sep_step; sep_step; sep_step
  subst hpC1 hpC0
  -- Call 1: `lcEdgeCellTab`
  sep_step; sep_step; sep_step
  dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_apply (Assn.list_append pEF (I.R.cells.map Cell.edges).flatten
    (List.replicate (E - (I.R.cells.map Cell.edges).flatten.length) 0))
  sep_step from (I.R.cells, mG)
  sep_apply (Assn.list_append pEF (I.R.cells.map Cell.edges).flatten
    (List.replicate (E - (I.R.cells.map Cell.edges).flatten.length) 0)).symm
  -- Call 2: `lcCylChordTab`
  sep_step; sep_step; sep_step
  dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step from ⟨cylPs, 9 + 3 * s + 2 * K, I.R.cells⟩
  -- Call 3: `lcSelectShrunk`
  sep_step; sep_step; sep_step
  dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step from (cylPs, nc)
  rw [hshrEq]
  -- Return
  have hcur1_eq : cur_1 = cur + mG + 10 * nc := by wr_omega
  subst hcur1_eq
  have hret2 : cur + mG + 10 * nc + nc = cur + lpCropSetupB2Space nc mG := by
    dsimp [lpCropSetupB2Space]; wr_omega
  refine SE.ret (v := cur + mG + 10 * nc + nc) (EvalsTo.reg _) rfl rfl ?_
  dsimp only [Expr.size, Spec.withCost, lpCropSetupB2Spec]
  have hB2_blk :
      Assn.list cur (lcEdgeCellTabDet I.R.cells mG) *
      Assn.list (cur + mG) (lcChordTabDet I.R.cells fun k => cylPs.getD (9 + 3 * s + 2 * K + k) []) *
      Assn.list (cur + mG + 10 * nc) (List.ofFn fun i : Fin nc => (I.T.shrunkFace I.arcChoice i).1) ≤
        Assn.block cur (lpCropSetupB2Space nc mG) := by
    have h0 : Assn.list cur (lcEdgeCellTabDet I.R.cells mG) ≤ Assn.block cur mG := Assn.list_le_block hecL
    have h1 : Assn.list (cur + mG)
        (lcChordTabDet I.R.cells fun k => cylPs.getD (9 + 3 * s + 2 * K + k) []) ≤
        Assn.block (cur + mG) (10 * nc) := Assn.list_le_block (by simp [lcChordTabDet, nc])
    have h2 : Assn.list (cur + mG + 10 * nc)
        (List.ofFn fun i : Fin nc => (I.T.shrunkFace I.arcChoice i).1) ≤
        Assn.block (cur + mG + 10 * nc) nc := Assn.list_le_block (by simp [nc])
    rw [show lpCropSetupB2Space nc mG = mG + 10 * nc + nc by dsimp [lpCropSetupB2Space]; wr_omega]
    exact lpCS_bstep' (lpCS_bstep' h0 h1 (by wr_omega)) h2 (by wr_omega)
  rw [hcyl_def] at hB2_blk
  sep_exists pCyl, hp_1, cur
  · rw [hcyl_def]
  · unfold lcEdgeCellTabCost lcCylChordTabCost lcSelectShrunkCost; wr_omega

/-! ## 3. Combined Cell Setup (`lpCropSetupB`) -/

@[expose] public section

/-- Combined cell setup: calls `lpCropSetupB1` then `lpCropSetupB2`. -/
wram_def lpCropSetupB (b1P b2P : ℕ) (pCyl, hp, cur, cap) {
  c1 := b1P(pCyl, hp, cur, cap)
  c2 := b2P(pCyl, hp, c1)
  return c2
}

/-- Spec of `lpCropSetupB`. -/
def lpCropSetupBSpec (w : ℕ) : Spec Lemma107PlanarInput where
  pre := fun I args =>
    let cylPs := cylParts I.T I.hR I.arcChoice I.hN I.P
    let E := I.enc.length
    let nc := I.R.cells.length
    let mG := I.S.graph.m
    ⨆ (pCyl : ℕ) (hp : ℕ) (cur : ℕ),
      ⌜args = [pCyl, hp, cur, E] ∧ I.Pre lemma107PlanarD ∧
        pCyl + (encParts cylPs).length < 2 ^ w ∧
        hp + 27 < 2 ^ w ∧ cur + lpCropSetupBSpace E nc mG < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      Assn.list pCyl (encParts cylPs) *
      Assn.list (hp + 14) [I.s, I.K, nc, I.S.graph.n, mG, I.T.map.F,
        I.T.outerFlag.1, I.T.centerFlag.1] *
      Assn.free (hp + 5) 7 * Assn.free (hp + 25) 2 *
      Assn.free cur (lpCropSetupBSpace E nc mG)
  post := fun I args ret =>
    ⨆ (pCyl : ℕ) (hp : ℕ) (cur : ℕ) (QB : Assn),
      let cylPs := cylParts I.T I.hR I.arcChoice I.hN I.P
      let E := I.enc.length
      let nc := I.R.cells.length
      let mG := I.S.graph.m
      let ps := I.R.cells.map Cell.ports
      let vs := I.R.cells.map Cell.verts
      let es := I.R.cells.map Cell.edges
      let pPF := cur + 2 * nc
      let pPO := pPF + E
      let pVF := pPO + nc + 1
      let pVO := pVF + E
      let pEF := pVO + nc + 1
      let pEO := pEF + E
      let pEdge := pEO + 4 * nc + 1
      let pChord := pEdge + mG
      let pShr := pChord + 10 * nc
      ⌜args = [pCyl, hp, cur, E] ∧ ret = cur + lpCropSetupBSpace E nc mG ∧
        (Assn.list pPF (ps.flatten ++ List.replicate (E - ps.flatten.length) 0) *
         Assn.list pPO (csrListOffs ps) *
         Assn.list pVF (vs.flatten ++ List.replicate (E - vs.flatten.length) 0) *
         Assn.list pVO (csrListOffs vs) *
         Assn.list pEF (es.flatten ++ List.replicate (E - es.flatten.length) 0) *
         Assn.list pEO (csrListOffs es) *
         Assn.list pEdge (lcEdgeCellTabDet I.R.cells mG) *
         Assn.list pChord (lcChordTabDet I.R.cells fun k => cylPs.getD (9 + 3 * I.s + 2 * I.K + k) []) *
         Assn.list pShr (List.ofFn fun i : Fin nc => (I.T.shrunkFace I.arcChoice i).1) * QB ≤
           Assn.block cur (lpCropSetupBSpace E nc mG))⌝ *
      Assn.list pCyl (encParts cylPs) *
      Assn.list (hp + 14) [I.s, I.K, nc, I.S.graph.n, mG, I.T.map.F,
        I.T.outerFlag.1, I.T.centerFlag.1] *
      Assn.list (hp + 5) [pPF, pPO, pVF, pVO, pEF, pEO, pShr] *
      Assn.list (hp + 25) [pEdge, pChord] *
      Assn.list pPF (ps.flatten ++ List.replicate (E - ps.flatten.length) 0) *
      Assn.list pPO (csrListOffs ps) *
      Assn.list pVF (vs.flatten ++ List.replicate (E - vs.flatten.length) 0) *
      Assn.list pVO (csrListOffs vs) *
      Assn.list pEF (es.flatten ++ List.replicate (E - es.flatten.length) 0) *
      Assn.list pEO (csrListOffs es) *
      Assn.list pEdge (lcEdgeCellTabDet I.R.cells mG) *
      Assn.list pChord (lcChordTabDet I.R.cells fun k => cylPs.getD (9 + 3 * I.s + 2 * I.K + k) []) *
      Assn.list pShr (List.ofFn fun i : Fin nc => (I.T.shrunkFace I.arcChoice i).1) * QB

end

private lemma lpCS_rearrB_comb (np pf po vf vo ef eo ed ch sh c0 c1 c2 qb1 : Assn) :
    pf * po * vf * vo * ef * eo * ed * ch * sh * (np * c0 * c1 * c2 * qb1) =
      (np * pf * po * vf * vo * ef * eo * c0 * c1 * c2 * qb1) * (ed * ch * sh) := by ac_rfl

set_option maxHeartbeats 1000000 in
public theorem lpCropSetupB_meets {w : ℕ} {prog : Program} {fn b1P b2P : ℕ}
    (hp : prog.procs[fn]? = some (lpCropSetupB b1P b2P))
    (hB1 : Meets w prog b1P ((lpCropSetupB1Spec w).withCost fun I _ => lpCropSetupB1Cost I.enc.length))
    (hB2 : Meets w prog b2P ((lpCropSetupB2Spec w).withCost fun x _ => lpCropSetupB2Cost x.1.enc.length)) :
    Meets w prog fn ((lpCropSetupBSpec w).withCost fun I _ => lpCropSetupBCost I.enc.length) := by
  sep_enter I with hpre hpCylFit hhpFit hcurFit hw10
  dsimp only [lpCropSetupBCost, lpCropSetupB1Cost, lpCropSetupB2Cost]
  wr_set E := I.enc.length
  wr_set nc := I.R.cells.length
  wr_set mG := I.S.graph.m
  wr_set cur1 := cur + lpCropSetupB1Space E nc
  have hcurFit1 : cur + lpCropSetupB1Space E nc < 2 ^ w := by
    dsimp [lpCropSetupBSpace, lpCropSetupB1Space] at hcurFit ⊢; wr_omega
  have hcurFit2 : cur1 + lpCropSetupB2Space nc mG < 2 ^ w := by
    dsimp [cur1, lpCropSetupBSpace, lpCropSetupB1Space, lpCropSetupB2Space] at hcurFit ⊢; wr_omega
  have hcurFit_raw : cur + (3 * E + 19 * nc + 3 + mG) < 2 ^ w := hcurFit
  have h3nc_B : 3 * nc ≤ cur1 := by dsimp [cur1, lpCropSetupB1Space]; wr_omega
  have hcyl_le_E : (encParts (cylParts I.T I.hR I.arcChoice I.hN I.P)).length ≤ E := by
    have h1 := partStart_add_le I.parts (i := 0) (by rw [lpCS_I_parts_len]; wr_omega)
    rw [lpCS_cyl_part_eq I] at h1
    change _ ≤ (encParts I.parts).length
    wr_omega
  sep_apply (show Assn.free (hp_1 + 5) 7 = Assn.free (hp_1 + 5) 6 * Assn.free (hp_1 + 11) 1 by
    rw [lpCS_fstep (by wr_omega)])
  sep_apply (show Assn.free cur (lpCropSetupBSpace E nc mG) =
      Assn.free cur (lpCropSetupB1Space E nc) * Assn.free cur1 (lpCropSetupB2Space nc mG) by
    rw [lpCS_fstep (by rfl)]; congr 1
    dsimp [lpCropSetupBSpace, lpCropSetupB1Space, lpCropSetupB2Space]; wr_omega)
  -- Call B1
  sep_step from I
  have hc1_def : c1 = cur1 := hc1
  subst hc1_def
  -- Rewrite `pNp, pC0, pC1, pC2` addresses to `pPF - nc`, `cur1 - 3 * nc`, `cur1 - 2 * nc`, `cur1 - nc`
  have hnp_eq : cur + nc = cur + 2 * nc - nc := by wr_omega
  have hc0_eq : cur + 2 * nc + E + nc + 1 + E + nc + 1 + E + nc + 1 = cur1 - 3 * nc := by
    dsimp [cur1, lpCropSetupB1Space]; wr_omega
  have hc1_eq : cur + 2 * nc + E + nc + 1 + E + nc + 1 + E + nc + 1 + nc = cur1 - 2 * nc := by
    dsimp [cur1, lpCropSetupB1Space]; wr_omega
  have hc2_eq : cur + 2 * nc + E + nc + 1 + E + nc + 1 + E + nc + 1 + nc + nc = cur1 - nc := by
    dsimp [cur1, lpCropSetupB1Space]; wr_omega
  have hcur1_edge : cur1 = cur + 2 * nc + E + nc + 1 + E + nc + 1 + E + 4 * nc + 1 := by
    dsimp [cur1, lpCropSetupB1Space]; wr_omega
  sep_apply (show Assn.list (cur + nc) _ = Assn.list (cur + 2 * nc - nc) _ by rw [hnp_eq])
  sep_apply (show Assn.list (cur + 2 * nc + E + nc + 1 + E + nc + 1 + E + nc + 1) _ =
      Assn.list (cur1 - 3 * nc) _ by rw [hc0_eq])
  sep_apply (show Assn.list (cur + 2 * nc + E + nc + 1 + E + nc + 1 + E + nc + 1 + nc) _ =
      Assn.list (cur1 - 2 * nc) _ by rw [hc1_eq])
  sep_apply (show Assn.list (cur + 2 * nc + E + nc + 1 + E + nc + 1 + E + nc + 1 + nc + nc) _ =
      Assn.list (cur1 - nc) _ by rw [hc2_eq])
  -- Call B2
  sep_step from (I, cur + 2 * nc, cur + 2 * nc + E, cur + 2 * nc + E + nc + 1,
    cur + 2 * nc + E + nc + 1 + E, cur + 2 * nc + E + nc + 1 + E + nc + 1,
    cur + 2 * nc + E + nc + 1 + E + nc + 1 + E)
  subst hc2
  -- Join `[pPF..pEO]` and `[pShr]` and normalize `cur1` inside descriptors
  wr_set pEdgeB := cur + 2 * nc + E + nc + 1 + E + nc + 1 + E + 4 * nc + 1
  sep_apply (show Assn.list (hp_1 + 5) [cur + 2 * nc, cur + 2 * nc + E, cur + 2 * nc + E + nc + 1,
      cur + 2 * nc + E + nc + 1 + E, cur + 2 * nc + E + nc + 1 + E + nc + 1,
      cur + 2 * nc + E + nc + 1 + E + nc + 1 + E] *
      Assn.list (hp_1 + 11) [cur1 + mG + 10 * nc] =
      Assn.list (hp_1 + 5) [cur + 2 * nc, cur + 2 * nc + E, cur + 2 * nc + E + nc + 1,
        cur + 2 * nc + E + nc + 1 + E, cur + 2 * nc + E + nc + 1 + E + nc + 1,
        cur + 2 * nc + E + nc + 1 + E + nc + 1 + E, pEdgeB + mG + 10 * nc] by
    rw [show hp_1 + 11 = (hp_1 + 5) + [cur + 2 * nc, cur + 2 * nc + E, cur + 2 * nc + E + nc + 1,
      cur + 2 * nc + E + nc + 1 + E, cur + 2 * nc + E + nc + 1 + E + nc + 1,
      cur + 2 * nc + E + nc + 1 + E + nc + 1 + E].length by simp, ← Assn.list_append]
    simp only [List.cons_append, List.nil_append, hcur1_edge])
  sep_apply (show Assn.list (hp_1 + 25) [cur1, cur1 + mG] =
      Assn.list (hp_1 + 25) [pEdgeB, pEdgeB + mG] by rw [hcur1_edge])
  have hc2_ret : cur1 + lpCropSetupB2Space nc mG = cur + lpCropSetupBSpace E nc mG := by
    dsimp [cur1, lpCropSetupBSpace, lpCropSetupB1Space, lpCropSetupB2Space]; wr_omega
  refine SE.ret (v := cur1 + lpCropSetupB2Space nc mG) (EvalsTo.reg _) rfl rfl ?_
  dsimp only [Expr.size, Spec.withCost, lpCropSetupBSpec]
  let QB : Assn :=
    Assn.list (cur + 2 * nc - nc) (I.R.cells.map fun c => c.ports.length) *
    Assn.list (cur1 - 3 * nc) (I.R.cells.map fun c => cellPortCode c 0) *
    Assn.list (cur1 - 2 * nc) (I.R.cells.map fun c => cellPortCode c 1) *
    Assn.list (cur1 - nc) (I.R.cells.map fun c => cellPortCode c 2) * QB1
  wr_set ps := I.R.cells.map Cell.ports
  wr_set vs := I.R.cells.map Cell.verts
  wr_set es := I.R.cells.map Cell.edges
  have hQB_blk :
      Assn.list (cur + 2 * nc) (ps.flatten ++ List.replicate (E - ps.flatten.length) 0) *
      Assn.list (cur + 2 * nc + E) (csrListOffs ps) *
      Assn.list (cur + 2 * nc + E + nc + 1) (vs.flatten ++ List.replicate (E - vs.flatten.length) 0) *
      Assn.list (cur + 2 * nc + E + nc + 1 + E) (csrListOffs vs) *
      Assn.list (cur + 2 * nc + E + nc + 1 + E + nc + 1) (es.flatten ++ List.replicate (E - es.flatten.length) 0) *
      Assn.list (cur + 2 * nc + E + nc + 1 + E + nc + 1 + E) (csrListOffs es) *
      Assn.list pEdgeB (lcEdgeCellTabDet I.R.cells mG) *
      Assn.list (pEdgeB + mG) (lcChordTabDet I.R.cells fun k =>
        (cylParts I.T I.hR I.arcChoice I.hN I.P).getD (9 + 3 * I.s + 2 * I.K + k) []) *
      Assn.list (pEdgeB + mG + 10 * nc) (List.ofFn fun i : Fin nc => (I.T.shrunkFace I.arcChoice i).1) * QB ≤
        Assn.block cur (lpCropSetupBSpace E nc mG) := by
    dsimp only [QB]
    rw [lpCS_rearrB_comb, show lpCropSetupBSpace E nc mG = lpCropSetupB1Space E nc + lpCropSetupB2Space nc mG by
      dsimp [lpCropSetupBSpace, lpCropSetupB1Space, lpCropSetupB2Space]; wr_omega]
    rw [← hnp_eq, ← hc0_eq, ← hc1_eq, ← hc2_eq, ← hcur1_edge]
    exact lpCS_bstep' (by assumption) (by assumption) (by rfl)
  sep_exists pCyl, hp_1, cur, QB
  dsimp only [QB]; sep_entail
  dsimp only [lpCropSetupB1Cost, lpCropSetupB2Cost]; wr_omega

end MinorDecomp
