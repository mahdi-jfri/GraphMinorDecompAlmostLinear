/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostDefs
public import MinorDecomp.Nest.BandAlgoLetterCrossRunOutFootprint
import MinorDecomp.Wram.FastArithHook

/-!
# Handle Stage (d) Table Footprint for the Stage (e) Budget (`BandAlgoLetterHandleRunHostFoot`)

Stage (e) (`lhRunHost`) of the handle letter program runs in space and time linear in
`lhRunHostSize idx st`. That size adds up lengths of the outputs of Stages (a)–(d). The run
bounds the Stage (a)–(c) part through the heap footprints of their tables. This file gives the
Stage (d) part in the same way.

- `lhRunSphTabsSize idx st`: the lengths of the Stage (d) lists that Stage (e) reads (map size,
  sphere cells, cycles, traces, boundaries, the rotated hole and the eight chord pieces).
- `lhHeapCardGe_sphereTabs_full`: every heap that satisfies `lhRunSphereTabs` has at least
  `lhRunSphTabsSize idx st` cells. Since Stage (d) writes its tables inside its own block, this
  bounds `lhRunSphTabsSize idx st` by the Stage (d) budget.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Sum of the lengths of the Stage (d) lists read by Stage (e): the size of the sphere map, the
sphere cells with their terminals, vertices and edges, all level cycles and traces, the two
boundaries with their gaps, the rotated hole, the eight chord pieces, and the top trace. -/
noncomputable def lhRunSphTabsSize (idx : Lemma107Idx) (st : LetterHandleStripOut) : ℕ :=
  let cr := letterHandleCropDet idx
  let rc := lhRcD idx st
  let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
  let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
  let sp := letterHandleSphereDet idx cr rc rfA rfR
  let chTot (pc : LetterCrossChordDet) : ℕ := pc.Φ.length + pc.nds.length
  sp.A_sph.F + sp.sphCells.length +
    (sp.sphCells.map Cell.ports).flatten.length +
    (sp.sphCells.map Cell.verts).flatten.length +
    (sp.sphCells.map Cell.edges).flatten.length +
    (sp.D.map Cycle.verts).flatten.length +
    (sp.D.map Cycle.edges).flatten.length +
    sp.lv.Γ.flatten.length +
    (sp.Xb 0).length + (sp.Yb 0).length + (sp.Λ 0).length +
    (sp.Xb 1).length + (sp.Yb 1).length + (sp.Λ 1).length + sp.Ωc.length +
    chTot sp.W1 + chTot sp.W2 + chTot sp.W3 + chTot sp.W4 +
    chTot (sp.S1 0) + chTot (sp.S2 0) + chTot (sp.S1 1) + chTot (sp.S2 1) +
    (sp.lv.Γ.getD (3 * idx.n + 1) []).length

end

attribute [local irreducible] letterHandleCropDet letterHandleRectDet letterRefineDet
  letterHandleSphereDet

/-- A heap of the tables of one chord piece has at least as many cells as the piece has flags
and nodes. -/
private lemma lhHeapCardGe_chordTabs (pc : LetterCrossChordDet) (pt : LhRunChordPtrs) :
    LcHeapCardGe (pc.Φ.length + pc.nds.length) (lhRunChordTabs pc pt) := by
  unfold lhRunChordTabs
  exact lcHeapCardGe_mul (lcHeapCardGe_list _ _) (lcHeapCardGe_list _ _)

/-- **Footprint of the Stage (d) tables.** Every heap that satisfies
`lhRunSphereTabs idx cr rc rfA rfR pt` has at least `lhRunSphTabsSize idx st` cells.

The proof counts every list of the tables, which gives a lower bound with one term for each
list. Each term of `lhRunSphTabsSize idx st` is one of these terms (the map size is the length
of the first map table, and the number of sphere cells is the length of the face list). -/
public theorem lhHeapCardGe_sphereTabs_full (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (pt : LhRunSpherePtrs) :
    let cr := letterHandleCropDet idx
    let rc := lhRcD idx st
    let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
    let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
    LcHeapCardGe (lhRunSphTabsSize idx st) (lhRunSphereTabs idx cr rc rfA rfR pt) := by
  unfold lhRunSphereTabs
  dsimp only
  refine lcHeapCardGe_mono ?_ (by
    repeat first
      | exact lhHeapCardGe_chordTabs _ _
      | exact lcHeapCardGe_list _ _
      | apply lcHeapCardGe_mul : LcHeapCardGe _ _)
  unfold lhRunSphTabsSize
  dsimp only
  simp only [mapT0Table_length, List.length_map]
  wr_omega

end MinorDecomp
