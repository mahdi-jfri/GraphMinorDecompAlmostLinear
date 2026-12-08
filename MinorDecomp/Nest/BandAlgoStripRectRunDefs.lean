/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoStripRectRunSpec
public import MinorDecomp.Nest.BandAlgoStripRectRunMath
import MinorDecomp.Wram.FastArithHook

/-!
# The steps of the rectangle of a strip, as values (`BandStripRectInput.MtrG`, …)

The rectangle `x.rect = letterStripRectDet …` is a chain of steps: the strip society `Sst`, the
corners `cs1G` of the drawing, the traced map `MtrG` (the cells of the drawing refined, behind a
dummy cell `cellsTrG`), the boundary cycle map `MrimH` of the traced map, the traces `trRG`, `trLG`
of the two paths, the boundary `ΓG` of the rectangle, its side mask `sideG`, and the peeled map
`MrectG` with its cells `rectCellsG`.

The program computes these steps one by one. Here we give each step a name, so that the specs of
the parts of the program can say what they compute, and we unfold `x.rect` into these names
(`rect_main`). Some steps need a fact to be defined (that a flag exists in a map). These facts are
collected in `Guards`, and the steps after them take a proof of `Guards`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

namespace BandStripRectInput

variable (x : BandStripRectInput)

/-- The society of the strip, renumbered. -/
def Sst : Society := stripRenumberedSociety x.Sg.graph x.sp.M_V x.sp.M_E x.sp.XQ x.YQd

/-- The vertices of `Sg` in the strip, in increasing order. -/
def origV : List ℕ := subOrigV x.Sg.graph.n (markPred x.sp.M_V)

/-- The edges of `Sg` in the strip, in increasing order. -/
def origE : List ℕ := maskOrigE x.Sg.graph x.sp.M_E

/-- A vertex of the strip society, as a vertex of `G`. -/
def embVf : ℕ → ℕ := fun u => x.keptV.getD (x.origV.getD u 0) 0

/-- An edge of the strip society, as an edge of `G`. -/
def embEf : ℕ → ℕ := fun i => x.keptE.getD (x.origE.getD i 0) 0

/-- The new number of each vertex of `Sg` in the strip society. -/
def vInvT : List ℕ := ascInvTable x.Sg.graph.n x.origV

/-- The new number of each edge of `Sg` in the strip society. -/
def eInvT : List ℕ := ascInvTable x.Sg.graph.m x.origE

/-- The paths of the strip: path `k` of the strip program, with its edges renumbered back to `Sg`
and turned to start on the boundary `XQ`. -/
def railsG : List Path :=
  let Z_g : Finset ℕ := (Finset.range x.Sg.graph.n).filter fun v => x.M_Z.getD v 0 ≠ 0
  let dOrig := delEdgeOrig x.Sg.graph Z_g
  let orientRail (P : Path) : Path :=
    let P_fix : Path :=
      ⟨P.verts, P.edges.map fun e => dOrig.getD (delEdgeNewId x.Sg.graph Z_g e) 0⟩
    if P_fix.first ∈ x.sp.XQ then P_fix else P_fix.reverse
  (List.range (8 * x.n)).map fun k => orientRail (x.sp.Q_orig.paths.getD k ⟨[], []⟩)

/-- Path `1` of the strip. -/
def rail1 : Path := x.railsG.getD 1 ⟨[], []⟩

/-- Path `8 n - 2` of the strip. -/
def railR : Path := x.railsG.getD (8 * x.n - 2) ⟨[], []⟩

/-- The place of the first end of path `1` in the boundary `XQ`. -/
noncomputable def i1 : ℕ := x.sp.XQ.idxOf x.rail1.first

/-- The place of the first end of path `8 n - 2` in the boundary `XQ`. -/
noncomputable def iR : ℕ := x.sp.XQ.idxOf x.railR.first

/-- The place of the last end of path `8 n - 2` in the boundary `YQd`. -/
noncomputable def jR : ℕ := x.YQd.idxOf x.railR.last

/-- The place of the last end of path `1` in the boundary `YQd`. -/
noncomputable def j1 : ℕ := x.YQd.idxOf x.rail1.last

/-- Path `8 n - 2` in the strip society. -/
noncomputable def pullR : Path :=
  pullPath (fun u => x.vInvT.getD u 0) (fun e => x.eInvT.getD e 0) x.railR

/-- Path `1` in the strip society, read backwards. -/
noncomputable def pullL : Path :=
  (pullPath (fun u => x.vInvT.getD u 0) (fun e => x.eInvT.getD e 0) x.rail1).reverse

/-! ### The steps, given the facts that make them defined -/

/-- The corners of the society vertices on the outer face of the drawing. -/
def cs1G (h : x.sp.R_st.outer < x.sp.R_st.map.F) : List ℕ :=
  findRimCornersDet x.sp.R_st.map ⟨x.sp.R_st.outer, h⟩ x.Sst.sites

/-- The traced map: the drawing with the boundary cycle of the society vertices, with its cells
refined. -/
def MtrG (h : x.sp.R_st.outer < x.sp.R_st.map.F) : NodeMap :=
  stripTracedMapDet x.sp.R_st (x.cs1G h)

/-- The corners of the society vertices on the outer face of the traced map. -/
def csTrH (h : x.sp.R_st.outer < x.sp.R_st.map.F) (hftr : x.sp.R_st.map.F + 2 < (x.MtrG h).F) :
    List ℕ :=
  findRimCornersDet (x.MtrG h) ⟨x.sp.R_st.map.F + 2, hftr⟩ x.Sst.sites

/-- The traced map with the boundary cycle of the society vertices. -/
def MrimH (h : x.sp.R_st.outer < x.sp.R_st.map.F) (hftr : x.sp.R_st.map.F + 2 < (x.MtrG h).F) :
    NodeMap :=
  (x.MtrG h).rimFold (x.csTrH h hftr)

/-- The facts that make the steps of the rectangle defined: the drawing has its outer flag, and
the two boundary cycle maps have their first boundary cycle flags. -/
structure Guards : Prop where
  hOut : x.sp.R_st.outer < x.sp.R_st.map.F
  hf1 : x.sp.R_st.map.F + 2 < (x.sp.R_st.map.rimFold (x.cs1G hOut)).F
  hftr : x.sp.R_st.map.F + 2 < (x.MtrG hOut).F
  hrim : (x.MtrG hOut).F + 2 < (x.MrimH hOut hftr).F

variable {x}

/-- The cells of the drawing behind the dummy cell, whose face is across the first boundary cycle
flag. -/
def cellsTrG (g : x.Guards) : List Cell :=
  { ports := [], verts := [], edges := [],
    face := ((x.sp.R_st.map.rimFold (x.cs1G g.hOut)).t2 ⟨x.sp.R_st.map.F + 2, g.hf1⟩).1 } ::
    x.sp.R_st.cells

/-- The first boundary cycle flag of the boundary cycle map `MrimH` of the traced map. -/
noncomputable def rRimG (g : x.Guards) : Fin (x.MrimH g.hOut g.hftr).F := ⟨_, g.hrim⟩

/-- The faces `A` of the refined cells. -/
def faceAsG (g : x.Guards) : List ℕ :=
  lcRefineFaceAs (x.sp.R_st.map.rimFold (x.cs1G g.hOut)).F (x.MtrG g.hOut) (cellsTrG g) 0

/-- The trace of path `8 n - 2` in the traced map. -/
noncomputable def trRG (g : x.Guards) : List ℕ × List ℕ :=
  tracePathDet x.pullR (lcIsNodeFn (x.MtrG g.hOut) x.Sst.graph.n)
    (lcEdgeCellFn x.sp.R_st.cells x.Sst.graph.m)
    (fun k a b => lcRefineChordFn (x.sp.R_st.map.rimFold (x.cs1G g.hOut)).F (x.MtrG g.hOut)
      (cellsTrG g) 0 (k + 1) a b)

/-- The trace of path `1`, read backwards, in the traced map. -/
noncomputable def trLG (g : x.Guards) : List ℕ × List ℕ :=
  tracePathDet x.pullL (lcIsNodeFn (x.MtrG g.hOut) x.Sst.graph.n)
    (lcEdgeCellFn x.sp.R_st.cells x.Sst.graph.m)
    (fun k a b => lcRefineChordFn (x.sp.R_st.map.rimFold (x.cs1G g.hOut)).F (x.MtrG g.hOut)
      (cellsTrG g) 0 (k + 1) a b)

/-- The boundary of the rectangle in the boundary cycle map `MrimH`. -/
noncomputable def ΓG (g : x.Guards) : List (Fin (x.MrimH g.hOut g.hftr).F) :=
  rectBoundaryCycleDet (x.MrimH g.hOut g.hftr) (rRimG g) x.sp.XQ.length x.i1 x.iR x.jR x.j1
    (lcFlagsFin (x.MrimH g.hOut g.hftr) (trRG g).1)
    (lcFlagsFin (x.MrimH g.hOut g.hftr) (trLG g).1)

/-- The inner flag of the rectangle. -/
noncomputable def fSideG (g : x.Guards) : Fin (x.MrimH g.hOut g.hftr).F :=
  rectInteriorSeedDet (x.MrimH g.hOut g.hftr) (rRimG g) x.i1

/-- The side of the rectangle: the flags on the side of its inner flag. -/
noncomputable def sideG (g : x.Guards) : List ℕ :=
  lcSideMaskDet (x.MrimH g.hOut g.hftr).toMap (ΓG g) (fSideG g)

/-- The boundary, turned to the side of the rectangle. -/
noncomputable def CG (g : x.Guards) : List (Fin (x.MrimH g.hOut g.hftr).F) :=
  alignCycleBySideDet (x.MrimH g.hOut g.hftr).toMap (ΓG g) (sideG g)

/-- The flags kept by the peel. -/
noncomputable def keptG (g : x.Guards) : List (Fin (x.MrimH g.hOut g.hftr).F) :=
  keptFlagsBySide (x.MrimH g.hOut g.hftr).toMap (sideG g)

/-- The new number of each kept flag. -/
noncomputable def otnG (g : x.Guards) : List ℕ :=
  oldToNewTable (x.MrimH g.hOut g.hftr).toMap (sideG g)

/-- The peeled map of the rectangle, with the labels of `G`. -/
noncomputable def MrectG (g : x.Guards) : NodeMap :=
  rectPeelMapDet (x.MrimH g.hOut g.hftr) (ΓG g) (sideG g) x.embVf

/-- The outer flag of the rectangle. -/
noncomputable def fRectG (g : x.Guards) : ℕ :=
  (keptG g).idxOf ((x.MrimH g.hOut g.hftr).t2 ((CG g).getD 0 (fSideG g)))

/-- The cells of the rectangle. -/
noncomputable def rectCellsG (g : x.Guards) : List Cell :=
  rectKeptCellsDet x.sp.R_st.cells (fun k => (faceAsG g).getD (k + 1) 0) (sideG g) (otnG g) x.embVf
    x.embEf

variable (x)

/-! ### The fields of `x.rect` that do not depend on the case -/

/-- The paths of `x.rect` are `railsG`. -/
theorem rect_rails_g : x.rect.rails_g = x.railsG := by
  simp only [rect, letterStripRectDet, railsG]; split_ifs <;> rfl

/-- The list `Zl` of `x.rect` is the zero set of `M_Z`, as vertices of `G`. -/
theorem rect_Zl :
    x.rect.Zl = (ascCompactList x.Sg.graph.n x.M_Z).map fun u => x.keptV.getD u 0 := by
  simp only [rect, letterStripRectDet]; split_ifs <;> rfl

/-- The paths of `x.rect`, as places in the restricted paths. -/
theorem rect_selAll :
    x.rect.selAll = x.rect.rails_g.map fun P => (x.P_crop.paths.map Path.first).idxOf P.first := by
  simp only [rect, letterStripRectDet]; split_ifs <;> rfl

/-- The paths of `x.rect` in `G`. -/
theorem rect_rails_S : x.rect.rails_S = x.rect.rails_g.map fun P =>
    ⟨P.verts.map (fun u => x.keptV.getD u 0), P.edges.map (fun e => x.keptE.getD e 0)⟩ := by
  simp only [rect, letterStripRectDet]; split_ifs <;> rfl

/-- The four corners of `x.rect` are the ends of paths `1` and `8 n - 2`. -/
theorem rect_corners :
    x.rect.x1 = (x.rect.rails_S.getD 1 ⟨[], []⟩).first ∧
      x.rect.xR = (x.rect.rails_S.getD (8 * x.n - 2) ⟨[], []⟩).first ∧
      x.rect.yR = (x.rect.rails_S.getD (8 * x.n - 2) ⟨[], []⟩).last ∧
      x.rect.y1 = (x.rect.rails_S.getD 1 ⟨[], []⟩).last := by
  simp only [rect, letterStripRectDet]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- The society vertices of `x.rect` on the boundary `XQ` between the two paths. -/
theorem rect_inX :
    x.rect.inX =
      ((x.sp.XQ.drop (x.i1 + 1)).take (x.iR - x.i1 - 1)).map fun u => x.keptV.getD u 0 := by
  simp only [rect, letterStripRectDet, i1, iR, rail1, railR, railsG]; split_ifs <;> rfl

/-- The society vertices of `x.rect` on the boundary `YQd` between the two paths. -/
theorem rect_inY :
    x.rect.inY =
      ((x.YQd.drop (x.jR + 1)).take (x.j1 - x.jR - 1)).map fun u => x.keptV.getD u 0 := by
  simp only [rect, letterStripRectDet, jR, j1, rail1, railR, railsG]; split_ifs <;> rfl

/-! ### The fields of `x.rect` in the main case -/

set_option maxHeartbeats 1000000 in
/-- **The rectangle in the main case.** When the guards hold, the fields of `x.rect` that the cut
computes are the values named above. -/
theorem rect_main (g : x.Guards) :
    x.rect.M_rect = MrectG g ∧ x.rect.f_rect = fRectG g ∧ x.rect.rectCells = rectCellsG g ∧
      x.rect.rectVMask =
        markListMask x.G.n (lcNodeList (MrectG g) ++ (rectCellsG g).flatMap Cell.verts) ∧
      x.rect.rectEMask = markListMask x.G.m ((rectCellsG g).flatMap Cell.edges) ∧
      x.rect.inR = (trRG g).2.tail.dropLast.map x.embVf ∧
      x.rect.inL = (trLG g).2.tail.dropLast.map x.embVf := by
  obtain ⟨hOut, hf1, hftr, hrim⟩ := g
  dsimp only [cs1G, MtrG, csTrH, MrimH, Sst] at hf1 hftr hrim
  simp only [rect, letterStripRectDet, lcRectPeelStage]
  split_ifs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    dsimp only [embVf, embEf, MrectG, fRectG, rectCellsG, trRG, trLG] <;>
    (try delta embVf embEf) <;>
    dsimp only [Sst, origV, origE, embVf, embEf, vInvT, eInvT, railsG, rail1, railR, i1, iR, jR,
      j1, pullR, pullL, cs1G, MtrG, csTrH, MrimH, cellsTrG, rRimG, faceAsG, trRG,
      trLG, ΓG, fSideG, sideG, CG, keptG, otnG, MrectG, fRectG, rectCellsG]
  -- Only the outer flag is left: its two sides differ only in proofs.
  rfl

end BandStripRectInput

end

end MinorDecomp
