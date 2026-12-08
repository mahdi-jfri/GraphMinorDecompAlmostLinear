/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunTabs
public import MinorDecomp.Nest.Lemma106Hyp
public import MinorDecomp.Wall.StripCutsTrim
public import MinorDecomp.Wall.FlatTransAlgoStripMath
import MinorDecomp.Wram.FastArithHook

/-!
# The rectangle of one strip: the spec of `bandStripRect`

Each band program (handle, crosscap, planar) cuts each strip that the strip program returns to a
rectangle (`letterStripRectDet`). This computation does not depend on the band. It reads the
restricted society `S_g` with its tables `keptV`, `keptE` to `G`, the cut transaction of the family,
the deletions `M_Z`, one strip of the strip program (`LetterStripPart`), and the boundary `Y` of the
strip in the order of the boundary of its drawing (`YQd`). The crosscap program writes the reversed
boundary there, and the other programs write the boundary itself.

So we state the procedure `bandStripRect` once for all bands:

* `BandStripRectInput` is its input, and `BandStripRectInput.rect` the rectangle it computes;
* `bandStripPartTabs` are the tables it reads, each one a list at a pointer of its own;
* `BandStripFacts` are its pure hypotheses: the facts that each band has on its strips, the same
  as the hypotheses of `stripRectDet_cert`, and the sizes of the tables;
* `bandStripRectSpec` is the spec. Its post owns the tables `lhRunRectTabs` of the rectangle,
  written from the heap pointer `hp` on, inside `bandStripRectSpace` words.

The procedure and its proof are in the files `Nest/BandAlgoStripRectRun*.lean`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- The input of `bandStripRect`: the number `n` (the strip has `8 n` paths), the graph `G`, the
restricted society `Sg` with its tables `keptV`, `keptE` to `G`, the cut transaction `P_crop` of the
family, the deletion mask `M_Z`, one strip `sp`, and the boundary `Y` of the strip in the order of
the boundary of its drawing. -/
structure BandStripRectInput where
  n : ℕ
  G : Graph
  Sg : Society
  keptV : List ℕ
  keptE : List ℕ
  P_crop : Transaction
  M_Z : List ℕ
  sp : LetterStripPart
  YQd : List ℕ

/-- The rectangle of the strip, as the band programs compute it. -/
noncomputable abbrev BandStripRectInput.rect (x : BandStripRectInput) : LetterCrossRectDet :=
  letterStripRectDet x.n x.G x.Sg x.keptV x.keptE x.P_crop x.M_Z x.sp x.YQd

/-- The deleted vertices: the vertices of `Sg` marked in `M_Z`. -/
abbrev BandStripRectInput.Z (x : BandStripRectInput) : Finset ℕ :=
  (Finset.range x.Sg.graph.n).filter fun v => x.M_Z.getD v 0 ≠ 0

/-- A strip with `8 n` paths has at least two paths. -/
theorem bandStrip_two_le {n : ℕ} (h : 1 ≤ n) : 2 ≤ 8 * n := by wr_omega

/-- **The drawn strip of the input.** The drawn strip `st` has the paths of the strip program,
turned to start on the boundary `XQ` (`stripRail`), the boundaries `XQ` and `YQd`, the vertices
marked in `M_V` and the edges marked in `M_E`. Its paths are paths of `Sg` whose inner vertices are
not society vertices, and two paths have no common vertex. -/
structure BandStripDrawn (x : BandStripRectInput) (hn : 2 ≤ 8 * x.n)
    (st : DrawnIsolatedStrip x.Sg x.Z (8 * x.n) hn) : Prop where
  rails : ∀ k : Fin (8 * x.n), st.rails k = stripRail x.Sg.graph x.Z
    (canonicalLiftTx x.Sg.graph x.Z x.sp.Q_orig) x.sp.XQ k.1
  hX : st.X' = x.sp.XQ
  hY : st.Y' = x.YQd
  hV : ∀ v, v ∈ st.V_st ↔ v < x.Sg.graph.n ∧ x.sp.M_V.getD v 0 ≠ 0
  hE : ∀ e, e ∈ st.E_st ↔ e < x.Sg.graph.m ∧ x.sp.M_E.getD e 0 ≠ 0
  rails_path : ∀ k : Fin (8 * x.n),
    (st.rails k).IsPathIn x.Sg.graph {v | v < x.Sg.graph.n} {e | e < x.Sg.graph.m}
  rails_proper : ∀ k : Fin (8 * x.n), ∀ v ∈ (st.rails k).inner, v ∉ x.Sg.sites
  rails_disj : ∀ a b : Fin (8 * x.n), a ≠ b →
    Disjoint {v | v ∈ (st.rails a).verts} {v | v ∈ (st.rails b).verts}

/-- **The pure hypotheses of `bandStripRect`.** The society `Sg` is valid, and there is a drawn
strip with the paths, boundaries, vertices and edges of the input (`BandStripDrawn`). The drawing
`R_st` of the strip is an vortex-free drawing of the renumbered strip society on the boundaries `XQ`
and `YQd`. The paths of the strip program have `8 n` entries, each a path with at least two vertices
in `Sg` whose edges miss `Z`, and the paths of `P_crop` are not empty and start in `Sg`. The masks
have the sizes of `Sg`, and the tables `keptV`, `keptE` send `Sg` into `G`. -/
structure BandStripFacts (x : BandStripRectInput) : Prop where
  hn : 1 ≤ x.n
  hS : x.Sg.IsValid
  strip : ∃ st : DrawnIsolatedStrip x.Sg x.Z (8 * x.n) (bandStrip_two_le hn),
    BandStripDrawn x (bandStrip_two_le hn) st
  hR : x.sp.R_st.IsRendition
    (stripRenumberedSociety x.Sg.graph x.sp.M_V x.sp.M_E x.sp.XQ x.YQd)
  hR_ord : x.sp.R_st.IsOrdinary
  hQ_len : x.sp.Q_orig.paths.length = 8 * x.n
  hQ : ∀ P ∈ x.sp.Q_orig.paths, P.edges.length + 1 = P.verts.length ∧ 1 < P.verts.length ∧
    (∀ v ∈ P.verts, v < x.Sg.graph.n) ∧ (∀ e ∈ P.edges, e < x.Sg.graph.m)
  hQ_miss : ∀ P ∈ x.sp.Q_orig.paths, ∀ e ∈ P.edges, edgeMissesZ x.Sg.graph x.Z e = true
  hP_crop : ∀ P ∈ x.P_crop.paths, 0 < P.verts.length ∧ P.first < x.Sg.graph.n
  hMZ_len : x.M_Z.length = x.Sg.graph.n
  hMV_len : x.sp.M_V.length = x.Sg.graph.n
  hME_len : x.sp.M_E.length = x.Sg.graph.m
  hkeptV_len : x.Sg.graph.n ≤ x.keptV.length
  hkeptE_len : x.Sg.graph.m ≤ x.keptE.length
  hkeptV_lt : ∀ u < x.Sg.graph.n, x.keptV.getD u 0 < x.G.n
  hkeptE_lt : ∀ i < x.Sg.graph.m, x.keptE.getD i 0 < x.G.m

/-- The pointers of the tables that `bandStripRect` reads. -/
structure BandStripPartPtrs where
  pSgG : ℕ
  pKeptV : ℕ
  pKeptE : ℕ
  pPcrop : ℕ
  pMZ : ℕ
  pQOrig : ℕ
  pXQ : ℕ
  pYQd : ℕ
  pMV : ℕ
  pME : ℕ
  pR : ℕ

/-- **The tables that `bandStripRect` reads**, each a list at a pointer of its own: the graph of
`Sg`, the tables `keptV`, `keptE`, the cut transaction, the deletion mask, and the parts of the
strip (the paths `Q_orig`, the boundaries `XQ` and `YQd`, the masks `M_V`, `M_E`, and the drawing
`R_st`). -/
def bandStripPartTabs (x : BandStripRectInput) (pt : BandStripPartPtrs) : Assn :=
  Assn.list pt.pSgG x.Sg.graph.encode *
  Assn.list pt.pKeptV x.keptV * Assn.list pt.pKeptE x.keptE *
  Assn.list pt.pPcrop x.P_crop.encode * Assn.list pt.pMZ x.M_Z *
  Assn.list pt.pQOrig x.sp.Q_orig.encode *
  Assn.list pt.pXQ x.sp.XQ * Assn.list pt.pYQd x.YQd *
  Assn.list pt.pMV x.sp.M_V * Assn.list pt.pME x.sp.M_E *
  Assn.list pt.pR x.sp.R_st.encode

/-- Each table that `bandStripRect` reads ends below `2 ^ w`. -/
def BandStripPartPtrs.Fits (pt : BandStripPartPtrs) (x : BandStripRectInput) (w : ℕ) : Prop :=
  pt.pSgG + x.Sg.graph.encode.length < 2 ^ w ∧
  pt.pKeptV + x.keptV.length < 2 ^ w ∧ pt.pKeptE + x.keptE.length < 2 ^ w ∧
  pt.pPcrop + x.P_crop.encode.length < 2 ^ w ∧ pt.pMZ + x.M_Z.length < 2 ^ w ∧
  pt.pQOrig + x.sp.Q_orig.encode.length < 2 ^ w ∧
  pt.pXQ + x.sp.XQ.length < 2 ^ w ∧ pt.pYQd + x.YQd.length < 2 ^ w ∧
  pt.pMV + x.sp.M_V.length < 2 ^ w ∧ pt.pME + x.sp.M_E.length < 2 ^ w ∧
  pt.pR + x.sp.R_st.encode.length < 2 ^ w

/-- The size of the input of `bandStripRect`: the lengths of the tables it reads, the sizes of
`G`, and `n`. -/
def bandStripRectSize (x : BandStripRectInput) : ℕ :=
  x.Sg.graph.encode.length + x.keptV.length + x.keptE.length + x.P_crop.encode.length +
    x.M_Z.length + x.sp.Q_orig.encode.length + x.sp.XQ.length + x.YQd.length +
    x.sp.M_V.length + x.sp.M_E.length + x.sp.R_st.encode.length + x.G.n + x.G.m + x.n + 1

/-- The words that `bandStripRect` uses from its heap pointer: its output tables and its work
space. -/
def bandStripRectSpace (x : BandStripRectInput) : ℕ := 2000 * bandStripRectSize x

/-- The cost of `bandStripRect`: linear in the size of its input. -/
def bandStripRectCost (x : BandStripRectInput) : ℕ := 500000 * bandStripRectSize x

/-- **The spec of `bandStripRect`.** The arguments are the pointers of the tables it reads
(`bandStripPartTabs`), the lengths of the boundaries, `n`, the sizes of `G`, and a heap pointer `hp`
with `bandStripRectSpace x` free words. The post keeps the input tables and owns the tables of
the rectangle `x.rect` (`lhRunRectTabs`), with its descriptor at `hp`, inside these words. The
procedure returns `hp`. -/
def bandStripRectSpec (w : ℕ) : Spec BandStripRectInput where
  pre := fun x args =>
    ⨆ (pSgG : ℕ) (pKeptV : ℕ) (pKeptE : ℕ) (pPcrop : ℕ) (pMZ : ℕ) (pQOrig : ℕ) (pXQ : ℕ)
      (pYQd : ℕ) (pMV : ℕ) (pME : ℕ) (pR : ℕ) (hp : ℕ),
      let pt : BandStripPartPtrs := ⟨pSgG, pKeptV, pKeptE, pPcrop, pMZ, pQOrig, pXQ, pYQd, pMV,
        pME, pR⟩
      ⌜args = [pSgG, pKeptV, pKeptE, pPcrop, pMZ, pQOrig, pXQ, x.sp.XQ.length, pYQd,
          x.YQd.length, pMV, pME, pR, x.n, x.G.n, x.G.m, hp] ∧
        BandStripFacts x ∧ pt.Fits x w ∧ hp + bandStripRectSpace x < 2 ^ w⌝ *
      bandStripPartTabs x pt * Assn.free hp (bandStripRectSpace x)
  post := fun x args ret =>
    ⨆ (pSgG : ℕ) (pKeptV : ℕ) (pKeptE : ℕ) (pPcrop : ℕ) (pMZ : ℕ) (pQOrig : ℕ) (pXQ : ℕ)
      (pYQd : ℕ) (pMV : ℕ) (pME : ℕ) (pR : ℕ) (hp : ℕ) (po : LhRunRectPtrs),
      let pt : BandStripPartPtrs := ⟨pSgG, pKeptV, pKeptE, pPcrop, pMZ, pQOrig, pXQ, pYQd, pMV,
        pME, pR⟩
      ⌜args = [pSgG, pKeptV, pKeptE, pPcrop, pMZ, pQOrig, pXQ, x.sp.XQ.length, pYQd,
          x.YQd.length, pMV, pME, pR, x.n, x.G.n, x.G.m, hp] ∧
        ret = hp ∧ po.pDesc = hp ∧ po.Fits x.G x.rect w⌝ *
      bandStripPartTabs x pt * lhRunRectTabs x.G x.rect po

end

end MinorDecomp
