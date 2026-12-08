/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresCutStep
public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereHelpers
public import MinorDecomp.Nest.BandAlgoLetterCrossRunCropA
public import MinorDecomp.Nest.BandAlgoGlueAlign
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The Out Masks of the Band (`lpRunSpheresOut`)

The out masks `Vout` and `Eout` of the band (`bandVoutMaskDet`, `bandEoutMaskDet`) are computed
by `layerOutMasks` from the two endpoint tables of the edges of `G`, four masks of the earlier
stages, and the mask of all terminals of both openings. `lpRunSpheresOut` prepares the missing
tables in a scratch region:

1. the words `G.encode`, which are part `1` of the input cylinder (`lpRunSpheresCylPart`);
2. the endpoint tables, unpacked from them (`lcRunUnpackGraphEdges`);
3. the mask of the terminals of opening `0`, then of opening `1` (`layerMarkSlice` twice).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- The data of the out masks: the input, the terminals of both openings, and the masks of the
earlier stages. -/
structure LpRunOutIn where
  I : Lemma107PlanarInput
  ports0 : List ℕ
  ports1 : List ℕ
  vMask : List ℕ
  zMask : List ℕ
  rectVMask : List ℕ
  eMask : List ℕ
  rectEMask : List ℕ

namespace LpRunOutIn

variable (x : LpRunOutIn)

/-- The graph of the input. -/
abbrev G : Graph := x.I.S.graph

/-- The facts that the out masks need. -/
structure Ok : Prop where
  hE : ∀ e : Fin x.G.m, (x.G.edge e).1 < x.G.n ∧ (x.G.edge e).2 < x.G.n
  hvL : x.vMask.length = x.G.n
  hzL : x.zMask.length = x.G.n
  hrvL : x.rectVMask.length = x.G.n
  heL : x.eMask.length = x.G.m
  hreL : x.rectEMask.length = x.G.m

end LpRunOutIn

/-- Write the out masks of the band at `outV` and `outE`. -/
wram_def lpRunSpheresOut (cylP unpackP markP outP : ℕ)
    (pIn, pP0, n0, pP1, n1, n, m, pVM, pZM, pRVM, pEM, pREM, pScr, outV, outE) {
  r := cylP(pIn, 1, pScr)
  r := unpackP(pScr, m, pScr + 2 + 2 * m, pScr + 2 + 3 * m)
  r := markP(pP0, 0, n0, pScr + 2 + 4 * m, n)
  r := markP(pP1, 0, n1, pScr + 2 + 4 * m, n)
  r := outP(n, m, pScr + 2 + 2 * m, pScr + 2 + 3 * m, pVM, pZM, pRVM, pScr + 2 + 4 * m, pEM,
    pREM, outV, outE)
  return 0
}

/-- Spec of `lpRunSpheresOut`. -/
noncomputable def lpRunSpheresOutSpec (w : ℕ) : Spec LpRunOutIn where
  pre := fun x args =>
    ⨆ (pIn : ℕ) (pP0 : ℕ) (pP1 : ℕ) (pVM : ℕ) (pZM : ℕ) (pRVM : ℕ) (pEM : ℕ) (pREM : ℕ)
      (pScr : ℕ) (outV : ℕ) (outE : ℕ),
      ⌜args = [pIn, pP0, x.ports0.length, pP1, x.ports1.length, x.G.n, x.G.m, pVM, pZM, pRVM,
          pEM, pREM, pScr, outV, outE] ∧ x.Ok ∧
        pIn + x.I.enc.length < 2 ^ w ∧ pP0 + x.ports0.length < 2 ^ w ∧
        pP1 + x.ports1.length < 2 ^ w ∧ pVM + x.G.n < 2 ^ w ∧ pZM + x.G.n < 2 ^ w ∧
        pRVM + x.G.n < 2 ^ w ∧ pEM + x.G.m < 2 ^ w ∧ pREM + x.G.m < 2 ^ w ∧
        pScr + 2 + 4 * x.G.m + x.G.n < 2 ^ w ∧ outV + x.G.n < 2 ^ w ∧
        outE + x.G.m < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list pIn x.I.enc * Assn.list pP0 x.ports0 * Assn.list pP1 x.ports1 *
      Assn.list pVM x.vMask * Assn.list pZM x.zMask * Assn.list pRVM x.rectVMask *
      Assn.list pEM x.eMask * Assn.list pREM x.rectEMask *
      Assn.free pScr (2 + 4 * x.G.m + x.G.n) * Assn.free outV x.G.n * Assn.free outE x.G.m
  post := fun x args ret =>
    ⨆ (pIn : ℕ) (pP0 : ℕ) (pP1 : ℕ) (pVM : ℕ) (pZM : ℕ) (pRVM : ℕ) (pEM : ℕ) (pREM : ℕ)
      (pScr : ℕ) (outV : ℕ) (outE : ℕ),
      ⌜args = [pIn, pP0, x.ports0.length, pP1, x.ports1.length, x.G.n, x.G.m, pVM, pZM, pRVM,
          pEM, pREM, pScr, outV, outE] ∧ ret = 0⌝ *
      Assn.list pIn x.I.enc * Assn.list pP0 x.ports0 * Assn.list pP1 x.ports1 *
      Assn.list pVM x.vMask * Assn.list pZM x.zMask * Assn.list pRVM x.rectVMask *
      Assn.list pEM x.eMask * Assn.list pREM x.rectEMask *
      Assn.list outV (bandVoutMaskDet x.G.n x.vMask x.zMask x.rectVMask
        (markListMask x.G.n (x.ports0 ++ x.ports1))) *
      Assn.list outE (bandEoutMaskDet x.G x.eMask x.zMask x.rectEMask)

/-- Time of `lpRunSpheresOut`. -/
def lpRunSpheresOutCost (n m n0 n1 : ℕ) : ℕ := 110 * n + 300 * m + 55 * (n0 + n1) + 500

end

/-- Part `1` of the cylinder is the words of the graph. -/
public theorem lpRunOut_part1 (I : Lemma107PlanarInput) :
    (lpRunCylParts I).getD 1 [] = I.S.graph.encode := rfl

/-- The scratch region: the graph words, the two endpoint tables, and the mask of the terminals. -/
private theorem lpRunOut_scr (p m n : ℕ) :
    Assn.free p (2 + 4 * m + n) = Assn.free p (2 + 2 * m) * Assn.free (p + 2 + 2 * m) m *
      Assn.free (p + 2 + 3 * m) m * Assn.list (p + 2 + 4 * m) (List.replicate n 0) := by
  rw [show 2 + 4 * m + n = (2 + 2 * m) + m + m + n by ring, Assn.free_add', Assn.free_add',
    Assn.free_add', show p + (2 + 2 * m) = p + 2 + 2 * m by ring,
    show p + (2 + 2 * m + m) = p + 2 + 3 * m by ring,
    show p + (2 + 2 * m + m + m) = p + 2 + 4 * m by ring]
  rfl

private theorem lpRunOut_mark (n : ℕ) (xs : List ℕ) (A : List ℕ) :
    ((xs.drop 0).take xs.length).foldl (fun a v => if v < a.length then a.set v 1 else a)
      (markListMask n A) = markListMask n (A ++ xs) := by
  rw [List.drop_zero, List.take_length]
  exact lcSetFold_markListMask_append n xs A

set_option maxHeartbeats 1000000 in
public theorem lpRunSpheresOut_meets {w : ℕ} {p : Program} {fn cylP unpackP markP outP : ℕ}
    (hp : p.procs[fn]? = some (lpRunSpheresOut cylP unpackP markP outP))
    (hcy : Meets w p cylP ((lpRunSpheresCylPartSpec w).withCost fun x _ =>
      lpRunSpheresCylPartCost ((lpRunCylParts x.1).getD x.2 []).length))
    (hun : Meets w p unpackP ((lcRunUnpackGraphEdgesSpec w).withCost fun G _ =>
      lcRunUnpackGraphEdgesCost G.m))
    (hmk : Meets w p markP ((layerMarkSliceSpec w).withCost fun x _ => 55 * x.2.2.1 + 30))
    (hou : Meets w p outP ((layerOutMasksSpec w).withCost fun x _ =>
      110 * x.G.n + 130 * x.G.m + 60)) :
    Meets w p fn ((lpRunSpheresOutSpec w).withCost fun x _ =>
      lpRunSpheresOutCost x.G.n x.G.m x.ports0.length x.ports1.length) := by
  sep_enter x with hok hpI hp0 hp1 hpV hpZ hpR hpE hpRE hpS hoV hoE hw
  obtain ⟨hE, hvL, hzL, hrvL, heL, hreL⟩ := hok
  dsimp only [lpRunSpheresOutCost, lpRunSpheresCylPartCost, lcRunUnpackGraphEdgesCost] at *
  have hGL := lcRun_graph_encode_len x.G
  have hcpl := lpRunCyl_cylParts_length x.I
  have hm0 := markListMask_length x.G.n x.ports0
  have hGL' : x.I.S.graph.encode.length = 2 + 2 * x.G.m := lcRun_graph_encode_len _
  have hp1 : ((lpRunCylParts x.I).getD 1 []).length = 2 + 2 * x.G.m := by
    rw [lpRunOut_part1, hGL']
  have hm00 := markListMask_length x.G.n []
  sep_apply (lpRunOut_scr pScr x.G.m x.G.n)
  sep_apply (show Assn.free pScr (2 + 2 * x.G.m) =
    Assn.free pScr ((lpRunCylParts x.I).getD 1 []).length by rw [lpRunOut_part1, hGL])
  sep_step from (x.I, 1)
  rw [lpRunOut_part1]
  sep_step from x.G
  sep_apply (show Assn.list (pScr + 2 + 4 * x.G.m) (List.replicate x.G.n 0) =
    Assn.list (pScr + 2 + 4 * x.G.m) (markListMask x.G.n []) by
      rw [replicate_eq_markListMask_nil])
  sep_step from (x.ports0, 0, x.ports0.length, markListMask x.G.n [])
  rw [lpRunOut_mark]
  sep_step from (x.ports1, 0, x.ports1.length, markListMask x.G.n ([] ++ x.ports0))
  rw [lpRunOut_mark]
  have hpmL := markListMask_length x.G.n (x.ports0 ++ x.ports1)
  sep_step from (⟨x.G, x.vMask, x.zMask, x.rectVMask, markListMask x.G.n (x.ports0 ++ x.ports1),
    x.eMask, x.rectEMask⟩ : OutMasksInput)
  sep_run

end MinorDecomp
