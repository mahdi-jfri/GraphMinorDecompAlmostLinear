/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunCrop3C
public import MinorDecomp.Nest.BandAlgoGlueOuter
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Part 3D: Outer Cells Extraction (`BandAlgoPlanarRunCrop3D`)

Implements `lpCropOuterCells`: invokes `lcFilterOuterCells` to build the CSR arrays of
`cr.outerCells`, reads the three flat totals `ops.flatten.length`, `ovs.flatten.length`,
`oes.flatten.length`, writes the 12-word descriptor `[qFace, qNp, qPF, qPO, qVF, qVO, qEF, qEO,
kc, tp, tv, te]` at `hp`, and splits the trailing zero padding into `Q` so the postcondition owns
the exact unpadded arrays required by `lpRunCropTabs`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Pure Helpers -/

private lemma lpC3D_csr_last (yss : List (List ℕ)) (h : yss.length < (csrListOffs yss).length) :
    (csrListOffs yss)[yss.length]'h = yss.flatten.length := by
  simp only [csrListOffs, List.getElem_ofFn, List.take_length]

private lemma lpC3D_outer_bounds (cells : List Cell) (shrunk : List ℕ) (M : Map) (side : List ℕ) :
    let O := cropOuterCellsDet cells shrunk M side
    O.length ≤ cells.length ∧
    (O.map Cell.ports).flatten.length ≤ (cells.map Cell.ports).flatten.length ∧
    (O.map Cell.verts).flatten.length ≤ (cells.map Cell.verts).flatten.length ∧
    (O.map Cell.edges).flatten.length ≤ (cells.map Cell.edges).flatten.length := by
  refine ⟨lcOuterPref_length_le cells shrunk M side cells.length, ?_, ?_, ?_⟩
  · simpa [lcOuterPref_full, List.take_of_length_le] using lcOuterPref_flat_le cells shrunk M side Cell.ports
      (fun _ _ h => (lcOuterCell_lists h).1) cells.length le_rfl
  · simpa [lcOuterPref_full, List.take_of_length_le] using lcOuterPref_flat_le cells shrunk M side Cell.verts
      (fun _ _ h => (lcOuterCell_lists h).2.1) cells.length le_rfl
  · simpa [lcOuterPref_full, List.take_of_length_le] using lcOuterPref_flat_le cells shrunk M side Cell.edges
      (fun _ _ h => (lcOuterCell_lists h).2.2) cells.length le_rfl

private lemma lpC3D_free_split (hp nc E : ℕ) :
    Assn.free hp (15 + 5 * nc + 3 * E) =
      Assn.list hp (List.replicate 12 0) *
      Assn.free (hp + 12) nc * Assn.free (hp + 12 + nc) nc *
      Assn.free (hp + 12 + 2 * nc) E * Assn.free (hp + 12 + 2 * nc + E) (nc + 1) *
      Assn.free (hp + 13 + 3 * nc + E) E * Assn.free (hp + 13 + 3 * nc + 2 * E) (nc + 1) *
      Assn.free (hp + 14 + 4 * nc + 2 * E) E * Assn.free (hp + 14 + 4 * nc + 3 * E) (nc + 1) := by
  have h12 : Assn.list hp (List.replicate 12 0) = Assn.free hp 12 := rfl
  rw [h12]; symm; repeat rw [lpCS_fstep (by wr_omega)]
  congr 1; wr_omega

private lemma lpC3D_rearr
    (d f0 f1 n0 n1 pf0 pf1 po0 po1 vf0 vf1 vo0 vo1 ef0 ef1 eo0 eo1 : Assn) :
    (d * f0 * n0 * pf0 * po0 * vf0 * vo0 * ef0 * eo0) *
      (f1 * n1 * pf1 * po1 * vf1 * vo1 * ef1 * eo1) =
    d * (f0 * f1) * (n0 * n1) * (pf0 * pf1) * (po0 * po1) *
      (vf0 * vf1) * (vo0 * vo1) * (ef0 * ef1) * (eo0 * eo1) := by ac_rfl

private lemma lpC3D_pad_blk {p cap : ℕ} {xs : List ℕ} (h : xs.length ≤ cap) :
    Assn.list p xs * Assn.list (p + xs.length) (List.replicate (cap - xs.length) 0) ≤
      Assn.block p cap := by
  rw [← Assn.list_append]
  exact Assn.list_le_block (by simp; wr_omega)

/-! ## 2. Sub-Procedure `lpCropOuterCells` (1 Call: `lcFilterOuterCells`) -/

@[expose] public section

/-- Index for `lpCropOuterCellsSpec`. -/
structure LpCropOuterCellsInput where
  I : Lemma107PlanarInput
  hg : I.c + Wall.lemma106L I.p + 1 < I.s
  hr0 : I.c + 1 < I.s
  ptS : LpCropSetupPtrs
  d27 : List ℕ
  pSideOut : ℕ
  pOTN : ℕ
  side : List ℕ

/-- Heap space of `lpCropOuterCells`. -/
def lpCropOuterCellsSpace (E nc : ℕ) : ℕ := 15 + 5 * nc + 3 * E

/-- Extracts `cr.outerCells` via `lcFilterOuterCells`, writes `[qFace, qNp, qPF, qPO, qVF, qVO,
qEF, qEO, kc, tp, tv, te]` at `hp + 0..11`, and returns `hp + lpCropOuterCellsSpace E nc`. -/
wram_def lpCropOuterCells (filterOuterP : ℕ) (E, pSD, pCD, hp) {
  pPF := mem[pSD + 5]
  pPO := mem[pSD + 6]
  pVF := mem[pSD + 7]
  pVO := mem[pSD + 8]
  pEF := mem[pSD + 9]
  pEO := mem[pSD + 10]
  pShr := mem[pSD + 11]
  nc := mem[pSD + 16]
  pSide := mem[pCD + 3]
  pOTN := mem[pCD + 4]
  qFace := hp + 12
  qNp := qFace + nc
  qPF := qNp + nc
  qPO := qPF + E
  qVF := qPO + nc + 1
  qVO := qVF + E
  qEF := qVO + nc + 1
  qEO := qEF + E
  retCur := qEO + nc + 1
  kc := filterOuterP(nc, pShr, pSide, pOTN, pPF, pPO, pVF, pVO, pEF, pEO,
    qFace, qNp, qPF, qPO, qVF, qVO, qEF, qEO)
  tp := mem[qPO + kc]
  tv := mem[qVO + kc]
  te := mem[qEO + kc]
  mem[hp] := qFace
  mem[hp + 1] := qNp
  mem[hp + 2] := qPF
  mem[hp + 3] := qPO
  mem[hp + 4] := qVF
  mem[hp + 5] := qVO
  mem[hp + 6] := qEF
  mem[hp + 7] := qEO
  mem[hp + 8] := kc
  mem[hp + 9] := tp
  mem[hp + 10] := tv
  mem[hp + 11] := te
  return retCur
}

def lpCropOuterCellsCost (E : ℕ) : ℕ := 550 * E + 300

/-- Spec of `lpCropOuterCells`. -/
def lpCropOuterCellsSpec (w : ℕ) : Spec LpCropOuterCellsInput where
  pre := fun x args =>
    let I := x.I
    let E := I.enc.length
    let F := I.T.map.F
    let nc := I.R.cells.length
    let cr := planarCropDet I
    let Γg := lcFlagsFin I.T.map cr.Γ_gFlags
    let pss := I.R.cells.map Cell.ports
    let vss := I.R.cells.map Cell.verts
    let ess := I.R.cells.map Cell.edges
    ⨆ (pCD : ℕ) (hp : ℕ),
      ⌜args = [E, x.ptS.pSD, pCD, hp] ∧ I.Pre lemma107PlanarD ∧
        x.d27.length = 27 ∧ x.d27.getD 3 0 = x.pSideOut ∧ x.d27.getD 4 0 = x.pOTN ∧
        x.side.length = F ∧
        (∀ z : Fin F, x.side.getD z.1 0 = 1 ↔ I.T.map.toMap.SameFaceSide Γg I.T.outerFlag z) ∧
        x.ptS.pSD + 24 < 2 ^ w ∧ x.ptS.pPF + E < 2 ^ w ∧ x.ptS.pPO + nc + 1 < 2 ^ w ∧
        x.ptS.pVF + E < 2 ^ w ∧ x.ptS.pVO + nc + 1 < 2 ^ w ∧
        x.ptS.pEF + E < 2 ^ w ∧ x.ptS.pEO + nc + 1 < 2 ^ w ∧
        x.ptS.pShrunk + nc < 2 ^ w ∧
        pCD + 27 < 2 ^ w ∧ x.pSideOut + F < 2 ^ w ∧ x.pOTN + F < 2 ^ w ∧
        hp + lpCropOuterCellsSpace E nc < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list x.ptS.pSD (lpCropSetupDesc I x.ptS x.hg x.hr0) *
      Assn.list x.ptS.pPF (pss.flatten ++ List.replicate (E - pss.flatten.length) 0) *
      Assn.list x.ptS.pPO (csrListOffs pss) *
      Assn.list x.ptS.pVF (vss.flatten ++ List.replicate (E - vss.flatten.length) 0) *
      Assn.list x.ptS.pVO (csrListOffs vss) *
      Assn.list x.ptS.pEF (ess.flatten ++ List.replicate (E - ess.flatten.length) 0) *
      Assn.list x.ptS.pEO (csrListOffs ess) *
      Assn.list x.ptS.pShrunk (List.ofFn fun i : Fin nc => (I.T.shrunkFace I.arcChoice i).1) *
      Assn.list pCD x.d27 *
      Assn.list x.pSideOut x.side *
      Assn.list x.pOTN (oldToNewTable I.T.map.toMap cr.sideOut_g) *
      Assn.free hp (lpCropOuterCellsSpace E nc)
  post := fun x args ret =>
    let I := x.I
    let E := I.enc.length
    let nc := I.R.cells.length
    let cr := planarCropDet I
    let pss := I.R.cells.map Cell.ports
    let vss := I.R.cells.map Cell.verts
    let ess := I.R.cells.map Cell.edges
    let O := cr.outerCells
    let ops := O.map Cell.ports
    let ovs := O.map Cell.verts
    let oes := O.map Cell.edges
    ⨆ (pCD : ℕ) (hp : ℕ) (Q : Assn),
      let qFace := hp + 12
      let qNp := hp + 12 + nc
      let qPF := hp + 12 + 2 * nc
      let qPO := hp + 12 + 2 * nc + E
      let qVF := hp + 13 + 3 * nc + E
      let qVO := hp + 13 + 3 * nc + 2 * E
      let qEF := hp + 14 + 4 * nc + 2 * E
      let qEO := hp + 14 + 4 * nc + 3 * E
      let desc := [qFace, qNp, qPF, qPO, qVF, qVO, qEF, qEO, O.length,
        ops.flatten.length, ovs.flatten.length, oes.flatten.length]
      ⌜args = [E, x.ptS.pSD, pCD, hp] ∧ ret = hp + lpCropOuterCellsSpace E nc ∧
        (Assn.list hp desc *
         Assn.list qFace (O.map Cell.face) *
         Assn.list qNp (O.map fun c => c.ports.length) *
         Assn.list qPF ops.flatten * Assn.list qPO (csrListOffs ops) *
         Assn.list qVF ovs.flatten * Assn.list qVO (csrListOffs ovs) *
         Assn.list qEF oes.flatten * Assn.list qEO (csrListOffs oes) *
         Q ≤ Assn.block hp (lpCropOuterCellsSpace E nc))⌝ *
      Assn.list x.ptS.pSD (lpCropSetupDesc I x.ptS x.hg x.hr0) *
      Assn.list x.ptS.pPF (pss.flatten ++ List.replicate (E - pss.flatten.length) 0) *
      Assn.list x.ptS.pPO (csrListOffs pss) *
      Assn.list x.ptS.pVF (vss.flatten ++ List.replicate (E - vss.flatten.length) 0) *
      Assn.list x.ptS.pVO (csrListOffs vss) *
      Assn.list x.ptS.pEF (ess.flatten ++ List.replicate (E - ess.flatten.length) 0) *
      Assn.list x.ptS.pEO (csrListOffs ess) *
      Assn.list x.ptS.pShrunk (List.ofFn fun i : Fin nc => (I.T.shrunkFace I.arcChoice i).1) *
      Assn.list pCD x.d27 *
      Assn.list x.pSideOut x.side *
      Assn.list x.pOTN (oldToNewTable I.T.map.toMap cr.sideOut_g) *
      Assn.list hp desc *
      Assn.list qFace (O.map Cell.face) *
      Assn.list qNp (O.map fun c => c.ports.length) *
      Assn.list qPF ops.flatten * Assn.list qPO (csrListOffs ops) *
      Assn.list qVF ovs.flatten * Assn.list qVO (csrListOffs ovs) *
      Assn.list qEF oes.flatten * Assn.list qEO (csrListOffs oes) * Q

end

set_option maxHeartbeats 1200000 in
public theorem lpCropOuterCells_meets {w : ℕ} {prog : Program} {fn filterOuterP : ℕ}
    (hp : prog.procs[fn]? = some (lpCropOuterCells filterOuterP))
    (hFO : Meets w prog filterOuterP ((lcFilterOuterCellsSpec w).withCost fun x _ =>
      lcFilterOuterCellsCost x)) :
    Meets w prog fn ((lpCropOuterCellsSpec w).withCost fun x _ => lpCropOuterCellsCost x.I.enc.length) := by
  sep_enter ⟨I, hg, hr0, ptS, d27, pSide0, pOTN0, side⟩ with
    hpre hd27L hd3 hd4 hsideL hsideIff hpSD hpPF hpPO hpVF hpVO hpEF hpEO hpSh hpCD hpSd hpOT hhpFit hw2
  dsimp only [lpCropOuterCellsCost]
  have hb := planarInputBounds I
  obtain ⟨rf⟩ := planarCropRunFacts_of_pre I hpre
  wr_set E := I.enc.length; wr_set F := I.T.map.F; wr_set nc := I.R.cells.length
  wr_set cr := planarCropDet I with hcr_def
  wr_set shrunk : List ℕ := List.ofFn fun i : Fin nc => (I.T.shrunkFace I.arcChoice i).1
  wr_set pss := I.R.cells.map Cell.ports
  wr_set vss := I.R.cells.map Cell.verts
  wr_set ess := I.R.cells.map Cell.edges
  have hnc_le : nc ≤ E := hb.hnc
  have hpfl_le : (I.R.cells.map Cell.ports).flatten.length ≤ E := hb.hports_flat
  have hvfl_le : (I.R.cells.map Cell.verts).flatten.length ≤ E := hb.hverts_flat
  have hefl_le : (I.R.cells.map Cell.edges).flatten.length ≤ E := hb.hedges_flat
  have hshL : shrunk.length = nc := by simp [shrunk]
  have hshF : ∀ u ∈ shrunk, u < F := by
    intro u hu; simp [shrunk] at hu; rcases hu with ⟨i, rfl⟩; exact (I.T.shrunkFace I.arcChoice i).2
  obtain ⟨-, hOTN_eq, -, hOC_eq, -, -⟩ := rf.hsideOut_bridge side hsideL hsideIff
  rw [← hcr_def] at hOTN_eq hOC_eq
  obtain ⟨hOlen_le, hops_le, hovs_le, hoes_le⟩ := lpC3D_outer_bounds I.R.cells shrunk I.T.map.toMap side
  rw [hOC_eq] at hOlen_le hops_le hovs_le hoes_le
  have hsp : lpCropOuterCellsSpace E nc = 15 + 5 * nc + 3 * E := rfl
  have hhpW : hp_1 + 15 + 5 * nc + 3 * E < 2 ^ w := by rw [hsp] at hhpFit; wr_omega
  have hd3' : d27[3]'(by wr_omega) = pSide0 := by rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hd3
  have hd4' : d27[4]'(by wr_omega) = pOTN0 := by rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hd4
  -- Freeze `cr`
  dsimp only [lpCropSetupDesc]
  clear_value cr
  -- Read `pSD`, `pCD`, compute buffer pointers
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpPF_1; subst hpPF_1
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpPO_1; subst hpPO_1
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpVF_1; subst hpVF_1
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpVO_1; subst hpVO_1
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpEF_1; subst hpEF_1
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpEO_1; subst hpEO_1
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpShr; subst hpShr
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hnc_1; subst hnc_1
  sep_step; rw [hd3']
  sep_step; rw [hd4']
  sep_step
  sep_step; have hqNp' : qNp = hp_1 + 12 + nc := by wr_omega
  subst hqNp'; clear hqNp
  sep_step; have hqPF' : qPF = hp_1 + 12 + 2 * nc := by wr_omega
  subst hqPF'; clear hqPF
  sep_step; have hqPO' : qPO = hp_1 + 12 + 2 * nc + E := by wr_omega
  subst hqPO'; clear hqPO
  sep_step; have hqVF' : qVF = hp_1 + 13 + 3 * nc + E := by wr_omega
  subst hqVF'; clear hqVF
  sep_step; have hqVO' : qVO = hp_1 + 13 + 3 * nc + 2 * E := by wr_omega
  subst hqVO'; clear hqVO
  sep_step; have hqEF' : qEF = hp_1 + 14 + 4 * nc + 2 * E := by wr_omega
  subst hqEF'; clear hqEF
  sep_step; have hqEO' : qEO = hp_1 + 14 + 4 * nc + 3 * E := by wr_omega
  subst hqEO'; clear hqEO
  sep_step; have hret' : retCur = hp_1 + 15 + 5 * nc + 3 * E := by wr_omega
  subst hret'; clear hretCur
  -- Split `Assn.free hp_1` right before `lcFilterOuterCells`
  sep_apply (show Assn.free hp_1 (lpCropOuterCellsSpace E nc) =
      Assn.list hp_1 (List.replicate 12 0) *
      Assn.free (hp_1 + 12) nc * Assn.free (hp_1 + 12 + nc) nc *
      Assn.free (hp_1 + 12 + 2 * nc) E * Assn.free (hp_1 + 12 + 2 * nc + E) (nc + 1) *
      Assn.free (hp_1 + 13 + 3 * nc + E) E * Assn.free (hp_1 + 13 + 3 * nc + 2 * E) (nc + 1) *
      Assn.free (hp_1 + 14 + 4 * nc + 2 * E) E * Assn.free (hp_1 + 14 + 4 * nc + 3 * E) (nc + 1) from
    lpC3D_free_split hp_1 nc E)
  sep_apply (show Assn.list pOTN0 (oldToNewTable I.T.map.toMap cr.sideOut_g) =
      Assn.list pOTN0 (oldToNewTable I.T.map.toMap side) by rw [hOTN_eq])
  -- Call `lcFilterOuterCells`
  sep_step from (⟨I.R.cells, shrunk, I.T.map.toMap, side, E⟩ : FilterOuterInput)
  rw [hOC_eq, hOTN_eq]
  -- Split trailing zeros off the 8 output arrays
  wr_set O := cr.outerCells
  wr_set ops := O.map Cell.ports
  wr_set ovs := O.map Cell.verts
  wr_set oes := O.map Cell.edges
  wr_set qFace := hp_1 + 12
  wr_set qNp := hp_1 + 12 + nc
  wr_set qPF := hp_1 + 12 + 2 * nc
  wr_set qPO := hp_1 + 12 + 2 * nc + E
  wr_set qVF := hp_1 + 13 + 3 * nc + E
  wr_set qVO := hp_1 + 13 + 3 * nc + 2 * E
  wr_set qEF := hp_1 + 14 + 4 * nc + 2 * E
  wr_set qEO := hp_1 + 14 + 4 * nc + 3 * E
  sep_apply (Assn.list_append qFace (O.map Cell.face) (List.replicate (nc - O.length) 0))
  sep_apply (Assn.list_append qNp (O.map fun c => c.ports.length) (List.replicate (nc - O.length) 0))
  sep_apply (Assn.list_append qPF ops.flatten (List.replicate (E - ops.flatten.length) 0))
  sep_apply (Assn.list_append qPO (csrListOffs ops) (List.replicate (nc - O.length) 0))
  sep_apply (Assn.list_append qVF ovs.flatten (List.replicate (E - ovs.flatten.length) 0))
  sep_apply (Assn.list_append qVO (csrListOffs ovs) (List.replicate (nc - O.length) 0))
  sep_apply (Assn.list_append qEF oes.flatten (List.replicate (E - oes.flatten.length) 0))
  sep_apply (Assn.list_append qEO (csrListOffs oes) (List.replicate (nc - O.length) 0))
  -- Read `tp, tv, te` from `qPO[kc], qVO[kc], qEO[kc]`
  have hkc_eq : kc = O.length := by rw [hOC_eq] at hkc; exact hkc
  subst hkc_eq; clear hkc
  have hpoL : (csrListOffs ops).length = O.length + 1 := by simp [csrListOffs, ops]
  have hvoL : (csrListOffs ovs).length = O.length + 1 := by simp [csrListOffs, ovs]
  have heoL : (csrListOffs oes).length = O.length + 1 := by simp [csrListOffs, oes]
  sep_step
  have htp' : tp = ops.flatten.length := htp.trans (by
    have h := lpC3D_csr_last ops (by simp [csrListOffs])
    simpa [ops] using h)
  subst htp'; clear htp
  sep_step
  have htv' : tv = ovs.flatten.length := htv.trans (by
    have h := lpC3D_csr_last ovs (by simp [csrListOffs])
    simpa [ovs] using h)
  subst htv'; clear htv
  sep_step
  have hte' : te = oes.flatten.length := hte.trans (by
    have h := lpC3D_csr_last oes (by simp [csrListOffs])
    simpa [oes] using h)
  subst hte'; clear hte
  -- Store 12 descriptor words at `hp_1 + 0..11`
  dsimp only [List.replicate]
  sep_step; dsimp only [List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  -- Build `Q` and block witness
  wr_set Q : Assn :=
    Assn.list (qFace + (O.map Cell.face).length) (List.replicate (nc - O.length) 0) *
    Assn.list (qNp + (O.map fun c => c.ports.length).length) (List.replicate (nc - O.length) 0) *
    Assn.list (qPF + ops.flatten.length) (List.replicate (E - ops.flatten.length) 0) *
    Assn.list (qPO + (csrListOffs ops).length) (List.replicate (nc - O.length) 0) *
    Assn.list (qVF + ovs.flatten.length) (List.replicate (E - ovs.flatten.length) 0) *
    Assn.list (qVO + (csrListOffs ovs).length) (List.replicate (nc - O.length) 0) *
    Assn.list (qEF + oes.flatten.length) (List.replicate (E - oes.flatten.length) 0) *
    Assn.list (qEO + (csrListOffs oes).length) (List.replicate (nc - O.length) 0)
  wr_set desc := [qFace, qNp, qPF, qPO, qVF, qVO, qEF, qEO, O.length,
    ops.flatten.length, ovs.flatten.length, oes.flatten.length]
  have hQ_blk : Assn.list hp_1 desc *
      Assn.list qFace (O.map Cell.face) * Assn.list qNp (O.map fun c => c.ports.length) *
      Assn.list qPF ops.flatten * Assn.list qPO (csrListOffs ops) *
      Assn.list qVF ovs.flatten * Assn.list qVO (csrListOffs ovs) *
      Assn.list qEF oes.flatten * Assn.list qEO (csrListOffs oes) * Q ≤
      Assn.block hp_1 (lpCropOuterCellsSpace E nc) := by
    have b0 : Assn.list hp_1 desc ≤ Assn.block hp_1 12 := Assn.list_le_block rfl
    have b1 : Assn.list qFace (O.map Cell.face) *
        Assn.list (qFace + (O.map Cell.face).length) (List.replicate (nc - O.length) 0) ≤
        Assn.block qFace nc := by
      simpa only [List.length_map] using lpC3D_pad_blk (p := qFace) (cap := nc) (xs := O.map Cell.face) (by simp; wr_omega)
    have b2 : Assn.list qNp (O.map fun c => c.ports.length) *
        Assn.list (qNp + (O.map fun c => c.ports.length).length) (List.replicate (nc - O.length) 0) ≤
        Assn.block qNp nc := by
      simpa only [List.length_map] using lpC3D_pad_blk (p := qNp) (cap := nc) (xs := O.map fun c => c.ports.length) (by simp; wr_omega)
    have b3 : Assn.list qPF ops.flatten *
        Assn.list (qPF + ops.flatten.length) (List.replicate (E - ops.flatten.length) 0) ≤
        Assn.block qPF E := lpC3D_pad_blk (by wr_omega)
    have b4 : Assn.list qPO (csrListOffs ops) *
        Assn.list (qPO + (csrListOffs ops).length) (List.replicate (nc - O.length) 0) ≤
        Assn.block qPO (nc + 1) := by
      have hsub : nc + 1 - (csrListOffs ops).length = nc - O.length := by wr_omega
      rw [← hsub]; exact lpC3D_pad_blk (by wr_omega)
    have b5 : Assn.list qVF ovs.flatten *
        Assn.list (qVF + ovs.flatten.length) (List.replicate (E - ovs.flatten.length) 0) ≤
        Assn.block qVF E := lpC3D_pad_blk (by wr_omega)
    have b6 : Assn.list qVO (csrListOffs ovs) *
        Assn.list (qVO + (csrListOffs ovs).length) (List.replicate (nc - O.length) 0) ≤
        Assn.block qVO (nc + 1) := by
      have hsub : nc + 1 - (csrListOffs ovs).length = nc - O.length := by wr_omega
      rw [← hsub]; exact lpC3D_pad_blk (by wr_omega)
    have b7 : Assn.list qEF oes.flatten *
        Assn.list (qEF + oes.flatten.length) (List.replicate (E - oes.flatten.length) 0) ≤
        Assn.block qEF E := lpC3D_pad_blk (by wr_omega)
    have b8 : Assn.list qEO (csrListOffs oes) *
        Assn.list (qEO + (csrListOffs oes).length) (List.replicate (nc - O.length) 0) ≤
        Assn.block qEO (nc + 1) := by
      have hsub : nc + 1 - (csrListOffs oes).length = nc - O.length := by wr_omega
      rw [← hsub]; exact lpC3D_pad_blk (by wr_omega)
    dsimp only [Q]; rw [lpC3D_rearr]
    rw [hsp, show 15 + 5 * nc + 3 * E = 12 + nc + nc + E + (nc + 1) + E + (nc + 1) + E + (nc + 1) by wr_omega]
    exact lpCS_bstep' (lpCS_bstep' (lpCS_bstep' (lpCS_bstep' (lpCS_bstep' (lpCS_bstep'
      (lpCS_bstep' (lpCS_bstep' b0 b1 (by wr_omega)) b2 (by wr_omega)) b3 (by wr_omega)) b4 (by wr_omega))
      b5 (by wr_omega)) b6 (by wr_omega)) b7 (by wr_omega)) b8 (by wr_omega)
  refine SE.ret (v := hp_1 + 15 + 5 * nc + 3 * E) (EvalsTo.reg _) rfl rfl ?_
  dsimp only [Expr.size, Spec.withCost, lpCropOuterCellsSpec]
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (Assn.le_iSup_of pCD (Assn.le_iSup_of hp_1 (Assn.le_iSup_of Q le_rfl))) le_rfl)
  dsimp only [lpCropSetupDesc, Q, desc]
  rw [← hcr_def]
  sep_entail
  all_goals
    try dsimp only [lcFilterOuterCellsCost, lpCropOuterCellsSpace]
    try wr_omega

end MinorDecomp
