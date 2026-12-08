/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresSt
public import MinorDecomp.Nest.BandAlgoGluePlanar2
import MinorDecomp.Wram.FastArithHook

/-!
# The Tables of an Opening Sphere Fit in a Word

The tables of an opening sphere lie in slots of `S` words from its base `b`, then the masks of
the levels. Each table has at most `S` words, so each pointer plus the length of its table stays
below the end of the space of the sphere (`lpRunSph_fits`). The cells of the sphere are some of
the cells of the refined band (`lpRunSphPeel_cells_le`), which bounds the lists of their terminals
and their chord rows.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-- The cells of a peeled sphere are some of the cells of the refined band, with the same
terminals. -/
public theorem lpRunSphPeel_cells_le (x : LpRunSphPeelIn) :
    x.sp.cells.length ≤ x.rb.surfCells.length ∧
      (x.sp.cells.map Cell.ports).flatten.length ≤
        (x.rb.surfCells.map Cell.ports).flatten.length := by
  obtain ⟨-, -, -, hc, -⟩ := lpPeelSphereDet_fields x.G x.n x.rb x.hout x.fOpenRef x.ports x.Ds
    x.Γs x.Γo x.chTab
  rw [show x.sp = lpPeelSphereDet x.G x.n x.rb x.fOpenRef x.ports x.Ds x.Γs x.Γo from rfl, hc]
  refine ⟨?_, ?_⟩
  · rw [List.length_map]
    exact lpSphereRecsPref_length_le _ _ _ _ _ _ _
  · have h := lpSphereRecsPref_flat_le x.rb.surfCells x.rb.surfFaceAs x.rb.surfFaceBs
      (lcPeelDet x.rb.M_ref (lcFlagsFin x.rb.M_ref x.Γo) ⟨x.rb.outer_ref, x.hout⟩).2.1
      (lcPeelDet x.rb.M_ref (lcFlagsFin x.rb.M_ref x.Γo) ⟨x.rb.outer_ref, x.hout⟩).2.2.1
      x.chTab Cell.ports (fun k r hr => (lpSphereCellRec_lists hr).1) x.rb.surfCells.length
      le_rfl
    rw [List.take_of_length_le (by simp)] at h
    simpa only [List.map_map, Function.comp_def] using h

/-- The tables of an opening sphere at the pointers `x.ptrsAt b` fit in a word. -/
public theorem lpRunSph_fits {w : ℕ} (x : LpRunSphIn) (hok : x.Ok) (b : ℕ)
    (hb : b + lpRunSphSpace x.pl.S x.pl.n x.pl.G.n x.pl.G.m < 2 ^ w) :
    (x.ptrsAt b).Fits x.pl.G x.pl.n x.pl.sp w := by
  have hE := glueNodeMap_encode_length x.pl.sp.M
  have hSE := hok.hSE
  have hSO := hok.hSO
  have hSL := hok.hSL
  have hP : x.pl.sp.ports.length = 2 + x.inSide.length + x.inGap.length := by
    rw [show x.pl.sp.ports = x.pl.ports from lpRunSph_ports_eq .., hok.hports, bandOpeningDet]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_reverse]
    wr_omega
  have hlv := hok.hlv 0 (by wr_omega)
  have hSC : x.pl.sp.cells.length + 1 ≤ x.pl.S := hlv.hSC
  have hSV : (x.pl.sp.cells.map Cell.verts).flatten.length ≤ x.pl.S := hlv.hSV
  have hSEd : (x.pl.sp.cells.map Cell.edges).flatten.length ≤ x.pl.S := hlv.hSE
  obtain ⟨hcl, hpl⟩ := lpRunSphPeel_cells_le x.pl
  have hSc := hok.hpl.hSc
  have hSP := hok.hpl.hSP
  have hSG := hok.hpl.hSG
  have hG : x.pl.sp.Γ.flatten.length ≤ x.pl.S := by
    rw [show x.pl.sp.Γ.flatten.length = x.pl.Γs.flatten.length from
      lpRunSph_Γ_flatten_length ..]
    exact hSG
  have hmn : (3 * x.pl.n + 1) * x.pl.G.n + x.pl.G.n = (3 * x.pl.n + 2) * x.pl.G.n := by ring
  have hmm : (3 * x.pl.n + 1) * x.pl.G.m + x.pl.G.m = (3 * x.pl.n + 2) * x.pl.G.m := by ring
  unfold lpRunSphSpace at hb
  simp only [LpRunSphPtrs.Fits, LpRunSphIn.ptrsAt, LpRunSphIn.ptrs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wr_omega

end MinorDecomp
