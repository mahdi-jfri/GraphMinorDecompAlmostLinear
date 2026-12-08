/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresDefs
import MinorDecomp.Nest.BandAlgoGluePiece
import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereFacts4
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The Masks of One Level (`lpRunSpheresLevel`)

`lpRunSpheresLevel` computes the four masks of level `i` of an opening sphere
(`LpRunSphLvIn.inV`, `inE`, `cV`, `cE`). It copies the trace of the level and the vertices and
edges of its cycle out of their CSR tables (`lpRunSpheresFetch`), and calls `layerSideMasks`
on them. The side mask that `layerSideMasks` finds is the side mask of the sphere
(`lcRun_side_eq_of_isFaceSideArray`), since the sphere map is valid.

The scratch block at `scr` has five slots of `S` words: the cycle marks, the scan tank, the
trace, and the vertices and edges of the cycle.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- The tables that the masks of a level read: the four tables of the sphere map at `pM` (one
slot of `S` words each), the vertex and edge CSR tables of the cells at `qV` (one slot each),
the faces of the cells, and the CSR tables of the traces and of the cycles of the levels. -/
def lpRunSphLvTabs (y : LpRunSphLvIn) (pM qV qFA qGF pGO pDVF pDVO pDEF pDEO : ℕ) : Assn :=
  let cvL := y.cells.map Cell.verts
  let ceL := y.cells.map Cell.edges
  let dvL := y.Ds.map Cycle.verts
  let deL := y.Ds.map Cycle.edges
  Assn.list pM (mapT0Table y.M.toMap) * Assn.list (pM + y.S) (mapT1Table y.M.toMap) *
  Assn.list (pM + 2 * y.S) (mapT2Table y.M.toMap) * Assn.list (pM + 3 * y.S) (nodeMapLabEnc y.M) *
  Assn.list qV cvL.flatten * Assn.list (qV + y.S) (csrListOffs cvL) *
  Assn.list (qV + 2 * y.S) ceL.flatten * Assn.list (qV + 3 * y.S) (csrListOffs ceL) *
  Assn.list qFA y.faceAs * Assn.list qGF y.Γs.flatten * Assn.list pGO (csrListOffs y.Γs) *
  Assn.list pDVF dvL.flatten * Assn.list pDVO (csrListOffs dvL) *
  Assn.list pDEF deL.flatten * Assn.list pDEO (csrListOffs deL)

/-- The pointers of the tables of `lpRunSphLvTabs` fit in a word. -/
def LpRunSphLvFits (y : LpRunSphLvIn) (w pM qV qFA qGF pGO pDVF pDVO pDEF pDEO : ℕ) : Prop :=
  pM + 3 * y.S + y.M.F < 2 ^ w ∧ qV + 4 * y.S < 2 ^ w ∧ qFA + y.faceAs.length < 2 ^ w ∧
  qGF + y.Γs.flatten.length < 2 ^ w ∧ pGO + y.Γs.length + 1 < 2 ^ w ∧
  pDVF + (y.Ds.map Cycle.verts).flatten.length < 2 ^ w ∧ pDVO + y.Ds.length + 1 < 2 ^ w ∧
  pDEF + (y.Ds.map Cycle.edges).flatten.length < 2 ^ w ∧ pDEO + y.Ds.length + 1 < 2 ^ w

/-- Compute the four masks of level `i`, after the masks of the levels below it in the four
tables at `pInV`, `pInE`, `pCV`, `pCE`. -/
wram_def lpRunSpheresLevel (fetchP sideP : ℕ)
    (pM, F, fOpen, kc, qV, qFA, qGF, pGO, pDVF, pDVO, pDEF, pDEO, n, m, pInV, pInE, pCV, pCE,
      scr, S, i) {
  lc := fetchP(qGF, pGO, i, scr + 2 * S)
  ld := fetchP(pDVF, pDVO, i, scr + 3 * S)
  le := fetchP(pDEF, pDEO, i, scr + 4 * S)
  r := sideP(pM, pM + S, pM + 2 * S, pM + 3 * S, F, scr + 2 * S, lc, fOpen,
    qV, qV + S, qV + 2 * S, qV + 3 * S, qFA, kc, scr + 3 * S, scr + 4 * S, ld, n, m,
    scr, scr + S, pInV + i * n, pInE + i * m, pCV + i * n, pCE + i * m)
  return 0
}

/-- Spec of `lpRunSpheresLevel`: the input is the data and the level `i`. -/
def lpRunSpheresLevelSpec (w : ℕ) : Spec (LpRunSphLvIn × ℕ) where
  pre := fun (y, i) args =>
    ⨆ (pM : ℕ) (qV : ℕ) (qFA : ℕ) (qGF : ℕ) (pGO : ℕ) (pDVF : ℕ) (pDVO : ℕ) (pDEF : ℕ)
      (pDEO : ℕ) (pInV : ℕ) (pInE : ℕ) (pCV : ℕ) (pCE : ℕ) (scr : ℕ),
      ⌜args = [pM, y.M.F, y.fOpen, y.cells.length, qV, qFA, qGF, pGO, pDVF, pDVO, pDEF, pDEO,
          y.n, y.m, pInV, pInE, pCV, pCE, scr, y.S, i] ∧ y.Ok i ∧
        LpRunSphLvFits y w pM qV qFA qGF pGO pDVF pDVO pDEF pDEO ∧
        pInV + (i + 1) * y.n < 2 ^ w ∧ pInE + (i + 1) * y.m < 2 ^ w ∧
        pCV + (i + 1) * y.n < 2 ^ w ∧ pCE + (i + 1) * y.m < 2 ^ w ∧
        scr + 5 * y.S < 2 ^ w ∧ 5 < 2 ^ w⌝ *
      lpRunSphLvTabs y pM qV qFA qGF pGO pDVF pDVO pDEF pDEO *
      Assn.list pInV (LpRunSphLvIn.flat y.inV i) * Assn.free (pInV + i * y.n) y.n *
      Assn.list pInE (LpRunSphLvIn.flat y.inE i) * Assn.free (pInE + i * y.m) y.m *
      Assn.list pCV (LpRunSphLvIn.flat y.cV i) * Assn.free (pCV + i * y.n) y.n *
      Assn.list pCE (LpRunSphLvIn.flat y.cE i) * Assn.free (pCE + i * y.m) y.m *
      Assn.free scr (5 * y.S)
  post := fun (y, i) args ret =>
    ⨆ (pM : ℕ) (qV : ℕ) (qFA : ℕ) (qGF : ℕ) (pGO : ℕ) (pDVF : ℕ) (pDVO : ℕ) (pDEF : ℕ)
      (pDEO : ℕ) (pInV : ℕ) (pInE : ℕ) (pCV : ℕ) (pCE : ℕ) (scr : ℕ),
      ⌜args = [pM, y.M.F, y.fOpen, y.cells.length, qV, qFA, qGF, pGO, pDVF, pDVO, pDEF, pDEO,
          y.n, y.m, pInV, pInE, pCV, pCE, scr, y.S, i] ∧ ret = 0⌝ *
      lpRunSphLvTabs y pM qV qFA qGF pGO pDVF pDVO pDEF pDEO *
      Assn.list pInV (LpRunSphLvIn.flat y.inV (i + 1)) *
      Assn.list pInE (LpRunSphLvIn.flat y.inE (i + 1)) *
      Assn.list pCV (LpRunSphLvIn.flat y.cV (i + 1)) *
      Assn.list pCE (LpRunSphLvIn.flat y.cE (i + 1))

/-- Time of `lpRunSpheresLevel`. -/
def lpRunSpheresLevelCost (S : ℕ) : ℕ := 1500 * S + 1500

end

/-- The scratch block in its five slots. -/
private theorem lpRunSphLv_free5 (scr S a b c d e : ℕ) (ha : a ≤ S) (hb : b ≤ S) (hc : c ≤ S)
    (hd : d ≤ S) (he : e ≤ S) :
    Assn.free scr (5 * S) =
      Assn.free scr a * Assn.free (scr + a) (S - a) * Assn.free (scr + S) b *
      Assn.free (scr + S + b) (S - b) * Assn.free (scr + 2 * S) c *
      Assn.free (scr + 2 * S + c) (S - c) * Assn.free (scr + 3 * S) d *
      Assn.free (scr + 3 * S + d) (S - d) * Assn.free (scr + 4 * S) e *
      Assn.free (scr + 4 * S + e) (S - e) := by
  have h5 : 5 * S = a + (S - a) + (b + (S - b)) + (c + (S - c)) + (d + (S - d)) +
      (e + (S - e)) := by wr_omega
  rw [h5]
  simp only [Assn.free_add']
  have e1 : scr + a + (S - a) = scr + S := by wr_omega
  have e2 : scr + (a + (S - a)) = scr + S := by wr_omega
  have e3 : scr + (a + (S - a) + (b + (S - b))) = scr + 2 * S := by wr_omega
  have e4 : scr + (a + (S - a) + (b + (S - b)) + (c + (S - c))) = scr + 3 * S := by wr_omega
  have e5 : scr + (a + (S - a) + (b + (S - b)) + (c + (S - c)) + (d + (S - d))) =
      scr + 4 * S := by wr_omega
  rw [e5, e4, e3, e2]
  ac_rfl

private instance lpRunSphLv_affine_block {a n : ℕ} : Affine (Assn.block a n) :=
  ⟨Assn.noDebt_block a n⟩

set_option maxHeartbeats 2000000 in
public theorem lpRunSpheresLevel_meets {w : ℕ} {p : Program} {fn fetchP sideP : ℕ}
    (hp : p.procs[fn]? = some (lpRunSpheresLevel fetchP sideP))
    (hf : Meets w p fetchP ((lpRunSpheresFetchSpec w).withCost fun x _ =>
      lpRunSpheresFetchCost (x.1.getD x.2 []).length))
    (hs : Meets w p sideP ((layerSideMasksSpec w).withCost fun x _ => layerSideMasksCost x)) :
    Meets w p fn ((lpRunSpheresLevelSpec w).withCost fun x _ =>
      lpRunSpheresLevelCost x.1.S) := by
  sep_enter ⟨y, i⟩ with hok hfit hoV hoE hoCV hoCE hscr hw2
  have f1 : pInV + i * y.n + y.n < 2 ^ w := by have := Nat.add_mul i 1 y.n; wr_omega
  have f2 : pInE + i * y.m + y.m < 2 ^ w := by have := Nat.add_mul i 1 y.m; wr_omega
  have f3 : pCV + i * y.n + y.n < 2 ^ w := by have := Nat.add_mul i 1 y.n; wr_omega
  have f4 : pCE + i * y.m + y.m < 2 ^ w := by have := Nat.add_mul i 1 y.m; wr_omega
  obtain ⟨hM, hfo, hiG, hiD, hG, hD, hfaL, hfaF, hSF, hSG, hSD, hSV, hSE, hSC⟩ := hok
  obtain ⟨hpM, hqV, hqFA, hqGF, hpGO, hpDVF, hpDVO, hpDEF, hpDEO⟩ := hfit
  dsimp only [lpRunSpheresLevelCost, lpRunSpheresFetchCost, layerSideMasksCost] at *
  simp only [lpRunSphLvTabs]
  have hdv : (y.Ds.map Cycle.verts).getD i [] = (y.Ds.getD i ⟨[], []⟩).verts :=
    lpRunSph_getD_map_verts y.Ds i
  have hde : (y.Ds.map Cycle.edges).getD i [] = (y.Ds.getD i ⟨[], []⟩).edges :=
    lpRunSph_getD_map_edges y.Ds i
  have hDL : (y.Ds.map Cycle.verts).length = y.Ds.length := List.length_map ..
  have hDL' : (y.Ds.map Cycle.edges).length = y.Ds.length := List.length_map ..
  have hγ := glue_lcFlagsFin_map_val y.M (y.Γs.getD i []) hG
  have hγL : (lcFlagsFin y.M (y.Γs.getD i [])).length = (y.Γs.getD i []).length := by
    rw [← List.length_map (f := Fin.val), hγ]
  have hdvS : ((y.Ds.map Cycle.verts).getD i []).length ≤ y.S := by rw [hdv]; exact hSD
  have hdeS : ((y.Ds.map Cycle.edges).getD i []).length ≤ y.S := by rw [hde, hD]; exact hSD
  sep_apply (lpRunSphLv_free5 scr y.S y.M.F (y.M.F + y.M.F) (y.Γs.getD i []).length
    ((y.Ds.map Cycle.verts).getD i []).length ((y.Ds.map Cycle.edges).getD i []).length
    (by wr_omega) (by wr_omega) hSG hdvS hdeS)
  sep_step from (y.Γs, i)
  sep_step from (y.Ds.map Cycle.verts, i)
  sep_step from (y.Ds.map Cycle.edges, i)
  rw [hdv, hde]
  sep_apply (show Assn.list (scr + 2 * y.S) (y.Γs.getD i []) =
      Assn.list (scr + 2 * y.S) ((lcFlagsFin y.M (y.Γs.getD i [])).map Fin.val) by rw [hγ])
  sep_apply (show Assn.list (pM + 3 * y.S) (nodeMapLabEnc y.M) =
      Assn.list (pM + 3 * y.S) (tab y.M.F y.M.labN) from rfl)
  sep_apply (show Assn.free (scr + y.S) (y.M.F + y.M.F) =
      Assn.tank (scr + y.S) (y.M.F + y.M.F + 0) * $ (-((y.M.F + y.M.F : ℕ) : ℤ)) by
    simp only [Nat.add_zero, Assn.tank, mul_assoc, Assn.credits_mul_credits_neg, mul_one])
  sep_step from (⟨y.M, lcFlagsFin y.M (y.Γs.getD i []), ⟨y.fOpen, hfo⟩, y.cells, y.faceAs,
    y.Ds.getD i ⟨[], []⟩, y.n, y.m, 0⟩ : SideMasksInput)
  have hsd : side = y.side i := by
    rw [lcRun_side_eq_of_isFaceSideArray hM (y.Γs.getD i []) hfo h_1]
    simp [LpRunSphLvIn.side, lpRunSphSide, hfo]
  subst hsd
  rw [hγL, hD]
  sep_apply (show Assn.tank (scr + y.S + (y.M.F + y.M.F)) 0 = 1 by simp [Assn.tank, Assn.free])
  sep_apply (show Assn.list (pM + 3 * y.S) (tab y.M.F y.M.labN) =
      Assn.list (pM + 3 * y.S) (nodeMapLabEnc y.M) from rfl)
  have e1 : bandInsideVertMaskDet y.n y.M (y.side i) y.cells y.faceAs (y.Ds.getD i ⟨[], []⟩) =
    y.inV i := rfl
  have e2 : bandInsideEdgeMaskDet y.m (y.side i) y.cells y.faceAs (y.Ds.getD i ⟨[], []⟩) =
    y.inE i := rfl
  have e3 : bandCoreVertMaskDet y.n y.M (y.side i)
      (cycleMarkArray y.M.toMap (lcFlagsFin y.M (y.Γs.getD i []))) y.cells y.faceAs =
    y.cV i := rfl
  have e4 : bandCoreEdgeMaskDet y.m (y.side i) y.cells y.faceAs = y.cE i := rfl
  rw [e1, e2, e3, e4]
  sep_apply (LpRunSphLvIn.flat_snoc y.inV_length pInV i)
  sep_apply (LpRunSphLvIn.flat_snoc y.inE_length pInE i)
  sep_apply (LpRunSphLvIn.flat_snoc y.cV_length pCV i)
  sep_apply (LpRunSphLvIn.flat_snoc y.cE_length pCE i)
  sep_run
  all_goals simp only [lpRunSphLvTabs]
  all_goals sep_entail

end MinorDecomp
