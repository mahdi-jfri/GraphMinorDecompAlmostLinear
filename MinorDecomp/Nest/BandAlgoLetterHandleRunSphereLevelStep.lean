/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereLevelSpecs
import MinorDecomp.Nest.BandAlgoSepPack
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d): one level of the sphere loop (`lhRunSphLevelStep_meets`)

`lhRunSphLevelStep` runs one level `i` of the loop of `lhRunSphereLevels`. It copies the cycle
`C_i` and its 8 radial paths into its scratch (`lhRunSphPrepRays`), copies the 4 paths of the level
(`lhRunSphPrepRails`), builds the level cycle `D_i` (`lhRunSphOneCycle`), and traces `D_i` in the
sphere map and computes its 4 masks (`lhRunSphTraceAndMask`).

We prove it meets `lhRunSphLevelStepSpec` from the published specs of its 4 callees. The proof
has three parts.

1. We cut the per-level scratch into the pieces the callees use (`lhRunSphStep_scr_split`).
2. We call the 4 callees in order. The output of each call is the input of the next. The cycle
   built by `lhRunSphOneCycle` does not depend on the pointer fields of its input, so it is the
   cycle `lhRunSphLevelsDAt x i` of the spec (`lhRunSphStep_oneOut_eq`).
3. We fold every piece of scratch back into one block (`lhRunSphStep_scr_glue` and the `_fold`
   lemmas).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## Scratch layout -/

/-- Cut the per-level scratch into the pieces used by the callees. The cycle has `L ≤ capCi`
vertices and the cycle `D_i` has `L2 ≤ capD` vertices. -/
private lemma lhRunSphStep_scr_split (a c1 c2 N L capCi capMid capD F L2 : ℕ)
    (hL : L ≤ capCi) (hL2 : L2 ≤ capD) :
    Assn.free a (lhRunSphLevelStepScratch c1 c2 capMid capD capCi N F) =
    Assn.free a 79 * Assn.free (a + 79) c1 * Assn.free (a + 79 + c1) 12 *
    Assn.free (a + 79 + c1 + 12) c2 * Assn.free (a + 79 + c1 + 12 + c2) N *
    Assn.free (a + 79 + c1 + 12 + c2 + N) (lhRunSphOneCycleScratch L capMid) *
    Assn.free (a + 79 + c1 + 12 + c2 + N + lhRunSphOneCycleScratch L capMid) (8 * (capCi - L)) *
    Assn.free (a + 79 + c1 + 12 + c2 + N + 70 + 4 * (2 * capCi + 1) + capMid)
      (lhRunSphTraceScratch L2 F) *
    Assn.free (a + 79 + c1 + 12 + c2 + N + 70 + 4 * (2 * capCi + 1) + capMid +
      lhRunSphTraceScratch L2 F) (capD - L2) := by
  have hsum : lhRunSphLevelStepScratch c1 c2 capMid capD capCi N F =
      79 + (c1 + (12 + (c2 + (N + (lhRunSphOneCycleScratch L capMid + (8 * (capCi - L) +
        (lhRunSphTraceScratch L2 F + (capD - L2)))))))) := by
    simp only [lhRunSphLevelStepScratch, lhRunSphOneCycleScratch, lhRunSphTraceScratch]; wr_omega
  have hTr : a + 79 + c1 + 12 + c2 + N + 70 + 4 * (2 * capCi + 1) + capMid =
      a + 79 + c1 + 12 + c2 + N + lhRunSphOneCycleScratch L capMid + 8 * (capCi - L) := by
    simp only [lhRunSphOneCycleScratch]; wr_omega
  rw [hsum, hTr, Assn.free_add' a 79, Assn.free_add' (a + 79) c1,
    Assn.free_add' (a + 79 + c1) 12, Assn.free_add' (a + 79 + c1 + 12) c2,
    Assn.free_add' (a + 79 + c1 + 12 + c2) N,
    Assn.free_add' (a + 79 + c1 + 12 + c2 + N) (lhRunSphOneCycleScratch L capMid),
    Assn.free_add' (a + 79 + c1 + 12 + c2 + N + lhRunSphOneCycleScratch L capMid)
      (8 * (capCi - L)),
    Assn.free_add' (a + 79 + c1 + 12 + c2 + N + lhRunSphOneCycleScratch L capMid +
      8 * (capCi - L)) (lhRunSphTraceScratch L2 F)]
  simp only [mul_assoc]

/-- Glue the pieces of `lhRunSphStep_scr_split`, now as blocks, back into one block. -/
private lemma lhRunSphStep_scr_glue (a c1 c2 N L capCi capMid capD F L2 : ℕ)
    (hL : L ≤ capCi) (hL2 : L2 ≤ capD) :
    Assn.block a 79 * Assn.block (a + 79) c1 * Assn.block (a + 79 + c1) 12 *
    Assn.block (a + 79 + c1 + 12) c2 * Assn.block (a + 79 + c1 + 12 + c2) N *
    Assn.block (a + 79 + c1 + 12 + c2 + N) (lhRunSphOneCycleScratch L capMid) *
    Assn.block (a + 79 + c1 + 12 + c2 + N + lhRunSphOneCycleScratch L capMid) (8 * (capCi - L)) *
    Assn.block (a + 79 + c1 + 12 + c2 + N + 70 + 4 * (2 * capCi + 1) + capMid)
      (lhRunSphTraceScratch L2 F) *
    Assn.block (a + 79 + c1 + 12 + c2 + N + 70 + 4 * (2 * capCi + 1) + capMid +
      lhRunSphTraceScratch L2 F) (capD - L2) =
    Assn.block a (lhRunSphLevelStepScratch c1 c2 capMid capD capCi N F) := by
  have hsum : lhRunSphLevelStepScratch c1 c2 capMid capD capCi N F =
      79 + (c1 + (12 + (c2 + (N + (lhRunSphOneCycleScratch L capMid + (8 * (capCi - L) +
        (lhRunSphTraceScratch L2 F + (capD - L2)))))))) := by
    simp only [lhRunSphLevelStepScratch, lhRunSphOneCycleScratch, lhRunSphTraceScratch]; wr_omega
  have hTr : a + 79 + c1 + 12 + c2 + N + 70 + 4 * (2 * capCi + 1) + capMid =
      a + 79 + c1 + 12 + c2 + N + lhRunSphOneCycleScratch L capMid + 8 * (capCi - L) := by
    simp only [lhRunSphOneCycleScratch]; wr_omega
  rw [hsum, hTr, Assn.block_add a 79, Assn.block_add (a + 79) c1,
    Assn.block_add (a + 79 + c1) 12, Assn.block_add (a + 79 + c1 + 12) c2,
    Assn.block_add (a + 79 + c1 + 12 + c2) N,
    Assn.block_add (a + 79 + c1 + 12 + c2 + N) (lhRunSphOneCycleScratch L capMid),
    Assn.block_add (a + 79 + c1 + 12 + c2 + N + lhRunSphOneCycleScratch L capMid)
      (8 * (capCi - L)),
    Assn.block_add (a + 79 + c1 + 12 + c2 + N + lhRunSphOneCycleScratch L capMid +
      8 * (capCi - L)) (lhRunSphTraceScratch L2 F)]
  simp only [mul_assoc]

/-! ## Folding the outputs of the copy procedures back into blocks -/

/-- Paths stored one after the other, each as its vertices followed by its edges, fill a block.
`lhRunSphPrepRailOff Ps k` is the number of words used by the first `k` paths. -/
private lemma lhRunSphStep_paths_le_block (Ps : List Path) (b : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ k < Ps.length, f k = b + lhRunSphPrepRailOff Ps k)
    (hg : ∀ k < Ps.length,
      g k = b + lhRunSphPrepRailOff Ps k + (Ps.getD k ⟨[], []⟩).verts.length) :
    lhRunListArrAssn ((List.range Ps.length).map f) (Ps.map Path.verts) *
    lhRunListArrAssn ((List.range Ps.length).map g) (Ps.map Path.edges) ≤
    Assn.block b (lhRunSphPrepRailOff Ps Ps.length) := by
  induction Ps generalizing b f g with
  | nil =>
    simp only [List.length_nil, List.range_zero, List.map_nil, lhRunListArrAssn,
      lhRunSphPrepRailOff, List.take_nil, List.sum_nil, Assn.block_zero]
    exact le_of_eq (by rw [← Assn.one_def, one_mul])
  | cons P Ps ih =>
    have h0 := hf 0 (by simp)
    have g0 := hg 0 (by simp)
    simp only [lhRunSphPrepRailOff, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero,
      List.getD_cons_zero] at h0 g0
    have hoff : ∀ k, lhRunSphPrepRailOff (P :: Ps) (k + 1) =
        P.verts.length + P.edges.length + lhRunSphPrepRailOff Ps k := by
      intro k; simp only [lhRunSphPrepRailOff, List.take_succ_cons, List.map_cons, List.sum_cons]
    have ih' := ih (b + (P.verts.length + P.edges.length)) (fun k => f (k + 1))
      (fun k => g (k + 1))
      (fun k hk => by
        rw [hf (k + 1) (by simp only [List.length_cons]; wr_omega), hoff]; wr_omega)
      (fun k hk => by
        rw [hg (k + 1) (by simp only [List.length_cons]; wr_omega), hoff]
        simp only [List.getD_cons_succ]; wr_omega)
    rw [List.length_cons, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, lhRunListArrAssn]
    rw [hoff, h0, g0, Nat.add_assoc, Assn.block_add, Assn.block_add]
    have e1 : (f ∘ Nat.succ) = fun k => f (k + 1) := rfl
    have e2 : (g ∘ Nat.succ) = fun k => g (k + 1) := rfl
    rw [e1, e2]
    calc _ = Assn.list b P.verts * (Assn.list (b + P.verts.length) P.edges *
          (lhRunListArrAssn (List.map (fun k => f (k + 1)) (List.range Ps.length))
            (List.map Path.verts Ps) *
          lhRunListArrAssn (List.map (fun k => g (k + 1)) (List.range Ps.length))
            (List.map Path.edges Ps))) := by ac_rfl
      _ ≤ _ := by
        refine mul_le_mul' (Assn.list_le_block rfl) (mul_le_mul' (Assn.list_le_block rfl) ?_)
        rw [Nat.add_assoc]
        exact ih'

/-- The output buffer of `lhRunSphPrepRays` (cycle, then the 8 radial paths, then the unused tail)
fills its block. -/
private lemma lhRunSphStep_rays_fold (rIn : LhRunSphPrepRaysInput) (b : ℕ)
    (hCap : lhRunSphPrepRayOff rIn 8 ≤ rIn.cap) :
    Assn.list b (lhRunSphPrepRing rIn).verts *
    Assn.list (b + (lhRunSphPrepRing rIn).verts.length) (lhRunSphPrepRing rIn).edges *
    lhRunListArrAssn (lhRunSphPrepRadVPtrs rIn b) ((lhRunSphPrepRads rIn).map Path.verts) *
    lhRunListArrAssn (lhRunSphPrepRadEPtrs rIn b) ((lhRunSphPrepRads rIn).map Path.edges) *
    Assn.free (b + lhRunSphPrepRayOff rIn 8) (rIn.cap - lhRunSphPrepRayOff rIn 8) ≤
    Assn.block b rIn.cap := by
  wr_set Ci := lhRunSphPrepRing rIn
  wr_set rads := lhRunSphPrepRads rIn
  have hR8 : rads.length = 8 := by
    simp only [rads, lhRunSphPrepRads, List.length_map]; rfl
  have hOff : ∀ k, lhRunSphPrepRayOff rIn k =
      Ci.verts.length + Ci.edges.length + lhRunSphPrepRailOff rads k := fun _ => rfl
  have hArr := lhRunSphStep_paths_le_block rads (b + (Ci.verts.length + Ci.edges.length))
    (fun k => b + lhRunSphPrepRayOff rIn k)
    (fun k => b + lhRunSphPrepRayOff rIn k + (rads.getD k ⟨[], []⟩).verts.length)
    (fun k _ => by rw [hOff]; wr_omega) (fun k _ => by rw [hOff]; wr_omega)
  rw [hR8] at hArr
  have hcap : rIn.cap = Ci.verts.length + (Ci.edges.length +
      (lhRunSphPrepRailOff rads 8 + (rIn.cap - lhRunSphPrepRayOff rIn 8))) := by
    rw [hOff] at hCap ⊢; wr_omega
  conv_rhs => rw [hcap, Assn.block_add, Assn.block_add, Assn.block_add]
  calc _ = Assn.list b Ci.verts * (Assn.list (b + Ci.verts.length) Ci.edges *
        ((lhRunListArrAssn (lhRunSphPrepRadVPtrs rIn b) (rads.map Path.verts) *
          lhRunListArrAssn (lhRunSphPrepRadEPtrs rIn b) (rads.map Path.edges)) *
        Assn.free (b + lhRunSphPrepRayOff rIn 8) (rIn.cap - lhRunSphPrepRayOff rIn 8))) := by
        ac_rfl
    _ ≤ _ := by
      refine mul_le_mul' (Assn.list_le_block rfl) (mul_le_mul' (Assn.list_le_block rfl)
        (mul_le_mul' ?_ ?_))
      · rw [show b + Ci.verts.length + Ci.edges.length =
          b + (Ci.verts.length + Ci.edges.length) by wr_omega]
        exact hArr
      · rw [show b + Ci.verts.length + Ci.edges.length + lhRunSphPrepRailOff rads 8 =
          b + lhRunSphPrepRayOff rIn 8 by rw [hOff]; wr_omega]
        exact Assn.free_le_block _ _

/-- The output buffer of `lhRunSphPrepRails` (the 4 paths, then the unused tail) fills its
block. -/
private lemma lhRunSphStep_rails_fold (rails : List Path) (b cap : ℕ) (h4 : rails.length = 4)
    (hCap : lhRunSphPrepRailOff rails 4 ≤ cap) :
    lhRunListArrAssn (lhRunSphPrepRailVPtrs rails b) (rails.map Path.verts) *
    lhRunListArrAssn (lhRunSphPrepRailEPtrs rails b) (rails.map Path.edges) *
    Assn.free (b + lhRunSphPrepRailOff rails 4) (cap - lhRunSphPrepRailOff rails 4) ≤
    Assn.block b cap := by
  have hArr := lhRunSphStep_paths_le_block rails b
    (fun k => b + lhRunSphPrepRailOff rails k)
    (fun k => b + lhRunSphPrepRailOff rails k + (rails.getD k ⟨[], []⟩).verts.length)
    (fun _ _ => rfl) (fun _ _ => rfl)
  rw [h4] at hArr
  conv_rhs => rw [show cap = lhRunSphPrepRailOff rails 4 + (cap - lhRunSphPrepRailOff rails 4) by
    wr_omega, Assn.block_add]
  exact mul_le_mul' hArr (Assn.free_le_block _ _)

/-- The 79 metadata words written by `lhRunSphPrepRays` fill their block. -/
private lemma lhRunSphStep_meta_fold (a : ℕ) (h3 l1 l2 l3 l4 : List ℕ) (e0 : h3.length = 3)
    (e1 : l1.length = 8) (e2 : l2.length = 8) (e3 : l3.length = 8) (e4 : l4.length = 8) :
    Assn.list a h3 * Assn.list (a + 3) l1 * Assn.list (a + 11) l2 * Assn.list (a + 19) l3 *
    Assn.list (a + 27) l4 * Assn.block (a + 35) 44 ≤ Assn.block a 79 := by
  rw [show (79 : ℕ) = 3 + (8 + (8 + (8 + (8 + 44)))) from rfl, Assn.block_add a 3,
    Assn.block_add (a + 3) 8, Assn.block_add (a + 3 + 8) 8, Assn.block_add (a + 3 + 8 + 8) 8,
    Assn.block_add (a + 3 + 8 + 8 + 8) 8]
  simp only [Nat.add_assoc, Nat.reduceAdd, ← mul_assoc]
  refine mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul'
    (Assn.list_le_block e0) (Assn.list_le_block e1)) (Assn.list_le_block e2))
    (Assn.list_le_block e3)) (Assn.list_le_block e4)) le_rfl

/-- The 12 words written by `lhRunSphPrepRails` fill their block. -/
private lemma lhRunSphStep_railOut_fold (a : ℕ) (l1 l2 l3 : List ℕ)
    (e1 : l1.length = 4) (e2 : l2.length = 4) (e3 : l3.length = 4) :
    Assn.list a l1 * Assn.list (a + 4) l2 * Assn.list (a + 8) l3 ≤ Assn.block a 12 := by
  rw [show (12 : ℕ) = 4 + (4 + 4) from rfl, Assn.block_add a 4, Assn.block_add (a + 4) 4]
  simp only [Nat.add_assoc, Nat.reduceAdd, ← mul_assoc]
  exact mul_le_mul' (mul_le_mul' (Assn.list_le_block e1) (Assn.list_le_block e2))
    (Assn.list_le_block e3)

/-- The metadata written by `lhRunSphPrepRays` at `a`, with its buffer at `a + 79`, fills a
block of 79 words. -/
private lemma lhRunSphStep_rayMeta_fold (rIn : LhRunSphPrepRaysInput) (a : ℕ) :
    Assn.list a [a + 79, a + 79 + (lhRunSphPrepRing rIn).verts.length,
      (lhRunSphPrepRing rIn).verts.length] *
    Assn.list (a + 3) (lhRunSphPrepRadVPtrs rIn (a + 79)) *
    Assn.list (a + 11) (((lhRunSphPrepRads rIn).map Path.verts).map List.length) *
    Assn.list (a + 19) (lhRunSphPrepRadEPtrs rIn (a + 79)) *
    Assn.list (a + 27) (lhRunSphPrepBVals rIn) * Assn.block (a + 35) 44 ≤ Assn.block a 79 := by
  have hR8 : (lhRunSphPrepRads rIn).length = 8 := by
    simp only [lhRunSphPrepRads, List.length_map]; rfl
  refine lhRunSphStep_meta_fold a _ _ _ _ _ rfl (by simp [lhRunSphPrepRadVPtrs])
    (by simp [hR8]) (by simp [lhRunSphPrepRadEPtrs]) ?_
  simp only [lhRunSphPrepBVals, List.length_map]; rfl

/-- The pointer words written by `lhRunSphPrepRails` at `a` fill a block of 12 words. -/
private lemma lhRunSphStep_railMeta_fold (rails : List Path) (h4 : rails.length = 4) (a b : ℕ) :
    Assn.list a (lhRunSphPrepRailVPtrs rails b) *
    Assn.list (a + 4) (lhRunSphPrepRailEPtrs rails b) *
    Assn.list (a + 8) (rails.map fun P => P.edges.length) ≤ Assn.block a 12 :=
  lhRunSphStep_railOut_fold a _ _ _ (by simp [lhRunSphPrepRailVPtrs])
    (by simp [lhRunSphPrepRailEPtrs]) (by simp [h4])

/-- Two words of any value can be read and written as a list. -/
private lemma lhRunSphStep_block_two (p : ℕ) :
    Assn.block p 2 ≤ ⨆ (v0 : ℕ) (v1 : ℕ), Assn.list p [v0, v1] :=
  Assn.block_le_iff.mpr fun l hl => by
    rcases l with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩ <;> try (simp at hl)
    exact Assn.le_iSup_of v0 (Assn.le_iSup_of v1 le_rfl)

/-! ## The cycle of the level -/

/-- The cycle built by `lhRunSphOneCycle` does not read the pointer fields of its input. So it is
the cycle `lhRunSphLevelsDAt x i`, whose input has empty pointer lists. -/
private lemma lhRunSphStep_oneOut_eq (C : Cycle) (N : ℕ) (rads : List Path)
    (a1 b1 a2 b2 : List ℕ) (bVals : List ℕ) (rails : List Path) (capD capMid : ℕ) :
    lhRunSphOneCycleOut ⟨C, N, rads, a1, b1, bVals, rails, a2, b2, capD, capMid⟩ =
    lhRunSphOneCycleOut ⟨C, N, rads, [], [], bVals, rails, [], [], capD, capMid⟩ := rfl

/-- The cost of `lhRunSphOneCycle` does not depend on the pointer fields of its input either. -/
private lemma lhRunSphStep_oneCost_eq (C : Cycle) (N : ℕ) (rads : List Path)
    (a1 b1 a2 b2 : List ℕ) (bVals : List ℕ) (rails : List Path) (capD capMid : ℕ) :
    lhRunSphOneCycleCost ⟨C, N, rads, a1, b1, bVals, rails, a2, b2, capD, capMid⟩ =
    lhRunSphOneCycleCost ⟨C, N, rads, [], [], bVals, rails, [], [], capD, capMid⟩ := rfl

/-- The four masks that `lhRunSphTraceAndMask` returns at level `i`, written as the spec of
`lhRunSphLevelStep` writes them. -/
private lemma lhRunSphStep_masks_fold (x : LhRunSphLevelsInput) (i a b c d : ℕ) :
    Assn.list a (bandInsideVertMaskDet x.N x.A_sph (lcSideMaskDet x.A_sph.toMap
      (lcFlagsFin x.A_sph (lhRunSphTraceRaw
      (⟨x.A_sph, x.fOpen, x.cells, x.faceAs, lcNodeMaskDet x.A_sph x.N,
      lcEdgeCellTabDet x.cells x.M, x.chordTab, lhRunSphLevelsDAt x i, x.N, x.M, x.capD⟩ :
      LhRunSphTraceMaskInput))) x.fOpen) x.cells x.faceAs (lhRunSphLevelsDAt x i)) *
    Assn.list b (bandInsideEdgeMaskDet x.M (lcSideMaskDet x.A_sph.toMap
      (lcFlagsFin x.A_sph (lhRunSphTraceRaw
      (⟨x.A_sph, x.fOpen, x.cells, x.faceAs, lcNodeMaskDet x.A_sph x.N,
      lcEdgeCellTabDet x.cells x.M, x.chordTab, lhRunSphLevelsDAt x i, x.N, x.M, x.capD⟩ :
      LhRunSphTraceMaskInput))) x.fOpen) x.cells x.faceAs (lhRunSphLevelsDAt x i)) *
    Assn.list c (bandCoreVertMaskDet x.N x.A_sph (lcSideMaskDet x.A_sph.toMap
      (lcFlagsFin x.A_sph (lhRunSphTraceRaw
      (⟨x.A_sph, x.fOpen, x.cells, x.faceAs, lcNodeMaskDet x.A_sph x.N,
      lcEdgeCellTabDet x.cells x.M, x.chordTab, lhRunSphLevelsDAt x i, x.N, x.M, x.capD⟩ :
      LhRunSphTraceMaskInput))) x.fOpen) (lcOnCycleMaskDet x.A_sph.toMap
      (lcFlagsFin x.A_sph (lhRunSphTraceRaw
      (⟨x.A_sph, x.fOpen, x.cells, x.faceAs, lcNodeMaskDet x.A_sph x.N,
      lcEdgeCellTabDet x.cells x.M, x.chordTab, lhRunSphLevelsDAt x i, x.N, x.M, x.capD⟩ :
      LhRunSphTraceMaskInput)))) x.cells x.faceAs) *
    Assn.list d (bandCoreEdgeMaskDet x.M (lcSideMaskDet x.A_sph.toMap
      (lcFlagsFin x.A_sph (lhRunSphTraceRaw
      (⟨x.A_sph, x.fOpen, x.cells, x.faceAs, lcNodeMaskDet x.A_sph x.N,
      lcEdgeCellTabDet x.cells x.M, x.chordTab, lhRunSphLevelsDAt x i, x.N, x.M, x.capD⟩ :
      LhRunSphTraceMaskInput))) x.fOpen) x.cells x.faceAs) =
    Assn.list a (lhRunSphLevelsMasksAt x i).1 * Assn.list b (lhRunSphLevelsMasksAt x i).2.1 *
      Assn.list c (lhRunSphLevelsMasksAt x i).2.2.1 *
      Assn.list d (lhRunSphLevelsMasksAt x i).2.2.2 := rfl

/-- The 3 read-only input table bundles for `prepRays`, `prepRails`, and `traceMask`. -/
private def lhRunSphStepRaysIn (x : LhRunSphLevelsInput) : Assn :=
  Assn.list x.pt.pCyl (encParts x.cylPs) *
  Assn.list x.pt.pSel0 x.sel0 * Assn.list x.pt.pSel1 x.sel1 * Assn.list x.pt.pB0 x.b0

private def lhRunSphStepRailsIn (x : LhRunSphLevelsInput) : Assn :=
  Assn.list x.pt.pRails0 (Transaction.mk x.rails0).encode *
  Assn.list x.pt.pRails1 (Transaction.mk x.rails1).encode

private def lhRunSphStepTraceIn (x : LhRunSphLevelsInput) : Assn :=
  Assn.list x.pt.pSphT0 (mapT0Table x.A_sph.toMap) *
  Assn.list x.pt.pSphT1 (mapT1Table x.A_sph.toMap) *
  Assn.list x.pt.pSphT2 (mapT2Table x.A_sph.toMap) *
  Assn.list x.pt.pSphLb (tab x.A_sph.F x.A_sph.labN) *
  Assn.list x.pt.pSphIsNode (lcNodeMaskDet x.A_sph x.N) *
  Assn.list x.pt.pSphEdgeCell (lcEdgeCellTabDet x.cells x.M) *
  Assn.list x.pt.pSCVF (x.cells.map Cell.verts).flatten *
  Assn.list x.pt.pSCVO (csrListOffs (x.cells.map Cell.verts)) *
  Assn.list x.pt.pSCEF (x.cells.map Cell.edges).flatten *
  Assn.list x.pt.pSCEO (csrListOffs (x.cells.map Cell.edges)) *
  Assn.list x.pt.pSCFA x.faceAs * Assn.list x.pt.pSCCh x.chordTab

private lemma lhRunSphStep_inAssn_split3 (x : LhRunSphLevelsInput) :
    lhRunSphLevelsInAssn x =
      lhRunSphStepRaysIn x * lhRunSphStepRailsIn x * lhRunSphStepTraceIn x := by
  dsimp only [lhRunSphLevelsInAssn, lhRunSphStepRaysIn, lhRunSphStepRailsIn, lhRunSphStepTraceIn,
    nodeMapLabEnc]
  simp only [mul_assoc]

/-! ## Main proof -/

-- The inputs of the callees at level `i`, in the proof below.
set_option hygiene false in
local notation "LsR" =>
  (⟨x.cylPs, x.s, x.K, x.r, x.n, x.g, i, x.sel0, x.sel1, x.b0, x.capRayBuf⟩ :
    LhRunSphPrepRaysInput)

set_option hygiene false in
local notation "LsM" => (⟨x.rails0, x.rails1, x.n, i, x.capRailBuf⟩ : LhRunSphPrepRailsInput)

set_option hygiene false in
local notation "LsT" =>
  (⟨x.A_sph, x.fOpen, x.cells, x.faceAs, lcNodeMaskDet x.A_sph x.N,
    lcEdgeCellTabDet x.cells x.M, x.chordTab, lhRunSphLevelsDAt x i, x.N, x.M, x.capD⟩ :
    LhRunSphTraceMaskInput)

set_option hygiene false in
local notation "LsO" =>
  (⟨lhRunSphPrepRing LsR, x.N, lhRunSphPrepRads LsR, lhRunSphPrepRadVPtrs LsR (pStepScr + 79),
    lhRunSphPrepRadEPtrs LsR (pStepScr + 79), lhRunSphPrepBVals LsR, lhRunSphPrepRailsList LsM,
    lhRunSphPrepRailVPtrs (lhRunSphPrepRailsList LsM) (pStepScr + 79 + x.capRayBuf + 12),
    lhRunSphPrepRailEPtrs (lhRunSphPrepRailsList LsM) (pStepScr + 79 + x.capRayBuf + 12),
    x.capD, x.capMid⟩ : LhRunSphOneCycleInput)

set_option maxHeartbeats 2000000 in
/-- `lhRunSphLevelStep` meets its published spec, given the published specs of its 4 callees. -/
public theorem lhRunSphLevelStep_meets {w : ℕ} {p : Program}
    {fn prepRaysP prepRailsP oneCycleP traceMaskP : ℕ}
    (hfn : p.procs[fn]? = some (lhRunSphLevelStep prepRaysP prepRailsP oneCycleP traceMaskP))
    (hRays : Meets w p prepRaysP ((lhRunSphPrepRaysSpec w).withCost fun x _ =>
      lhRunSphPrepRaysCost x))
    (hRails : Meets w p prepRailsP ((lhRunSphPrepRailsSpec w).withCost fun x _ =>
      lhRunSphPrepRailsCost x))
    (hOne : Meets w p oneCycleP ((lhRunSphOneCycleSpec w).withCost fun x _ =>
      lhRunSphOneCycleCost x))
    (hTr : Meets w p traceMaskP ((lhRunSphTraceAndMaskSpec w).withCost fun x _ =>
      lhRunSphTraceMaskCost x)) :
    Meets w p fn ((lhRunSphLevelStepSpec w).withCost fun y _ =>
      lhRunSphLevelStepCost y.1 y.2) := by
  sep_enter ⟨x, i⟩ with hVal
  obtain ⟨hi, hRaysV, hRailsV, hCiLe, hOneV, hTrV, hpLvlIn, hpStepScr, hpStepOut⟩ := hVal
  have hDCap : (lhRunSphLevelsDAt x i).verts.length ≤ x.capD := hTrV.hCapGam
  have hDEL : (lhRunSphLevelsDAt x i).edges.length = (lhRunSphLevelsDAt x i).verts.length :=
    hTrV.hEL
  have hTrV' : LhRunSphTraceMaskValid w
      LsT
      x.pt.pSphT0 x.pt.pSphT1 x.pt.pSphT2 x.pt.pSphLb
      x.pt.pSCVF x.pt.pSCVO x.pt.pSCEF x.pt.pSCEO x.pt.pSCFA
      x.pt.pSphIsNode x.pt.pSphEdgeCell x.pt.pSCCh pDV pDE pGam pInV pInE pCoreV pCoreE
      (pStepScr + 79 + x.capRayBuf + 12 + x.capRailBuf + x.N + 70 + 4 * (2 * x.capCi + 1) +
        x.capMid) := by
    have e : pStepScr + 79 + x.capRayBuf + 12 + x.capRailBuf + x.N +
        lhRunSphOneCycleScratch x.capCi x.capMid =
        pStepScr + 79 + x.capRayBuf + 12 + x.capRailBuf + x.N + 70 + 4 * (2 * x.capCi + 1) +
          x.capMid := by
      simp only [lhRunSphOneCycleScratch]; wr_omega
    rw [← e]; exact hTrV
  have hRayCap := hRaysV.hCap
  have hScr := hpStepScr
  simp only [lhRunSphLevelStepScratch, lhRunSphOneCycleScratch] at hScr
  have hRailCap := hRailsV.hCap
  clear hTrV
  dsimp only [lhRunSphLevelStepCost] at *
  have hwlen : x.words.length = 33 := rfl
  refine se_abstract_post fun Q' hQ => ?_
  -- Phase 1a: 32 descriptor loads over 2 atoms, keeping `x.words` folded.
  refine se_hide_mask [true] fun H0 hH0 => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hH0 ⊢
  iterate 32 sep_step
  have hn' : n = x.n := hn
  have hg' : g = x.g := hg
  have hs' : s = x.s := hs
  have hK' : K = x.K := hK
  have hr' : r = x.r := hr
  have hN' : N = x.N := hN
  have hM' : M = x.M := hM
  have hF' : F = x.A_sph.F := hF
  have hfOpen' : fOpen = x.fOpen := hfOpen
  have hnCells' : nCells = x.cells.length := hnCells
  have hcapRayBuf' : capRayBuf = x.capRayBuf := hcapRayBuf
  have hcapRailBuf' : capRailBuf = x.capRailBuf := hcapRailBuf
  have hcapMid' : capMid = x.capMid := hcapMid
  have hcapCi' : capCi = x.capCi := hcapCi
  have hpCyl' : pCyl = x.pt.pCyl := hpCyl
  have hpSel0' : pSel0 = x.pt.pSel0 := hpSel0
  have hpSel1' : pSel1 = x.pt.pSel1 := hpSel1
  have hpB0' : pB0 = x.pt.pB0 := hpB0
  have hpRails0' : pRails0 = x.pt.pRails0 := hpRails0
  have hpRails1' : pRails1 = x.pt.pRails1 := hpRails1
  have hpSphT0' : pSphT0 = x.pt.pSphT0 := hpSphT0
  have hpSphT1' : pSphT1 = x.pt.pSphT1 := hpSphT1
  have hpSphT2' : pSphT2 = x.pt.pSphT2 := hpSphT2
  have hpSphLb' : pSphLb = x.pt.pSphLb := hpSphLb
  have hpSphIsNode' : pSphIsNode = x.pt.pSphIsNode := hpSphIsNode
  have hpSphEdgeCell' : pSphEdgeCell = x.pt.pSphEdgeCell := hpSphEdgeCell
  have hpSCVF' : pSCVF = x.pt.pSCVF := hpSCVF
  have hpSCVO' : pSCVO = x.pt.pSCVO := hpSCVO
  have hpSCEF' : pSCEF = x.pt.pSCEF := hpSCEF
  have hpSCEO' : pSCEO = x.pt.pSCEO := hpSCEO
  have hpSCFA' : pSCFA = x.pt.pSCFA := hpSCFA
  have hpSCCh' : pSCCh = x.pt.pSCCh := hpSCCh
  clear hn hg hs hK hr hN hM hF hfOpen hnCells hcapRayBuf hcapRailBuf hcapMid hcapCi
    hpCyl hpSel0 hpSel1 hpB0 hpRails0 hpRails1 hpSphT0 hpSphT1 hpSphT2 hpSphLb
    hpSphIsNode hpSphEdgeCell hpSCVF hpSCVO hpSCEF hpSCEO hpSCFA hpSCCh
  subst hn' hg' hs' hK' hr' hN' hM' hF' hfOpen' hnCells' hcapRayBuf' hcapRailBuf' hcapMid' hcapCi'
    hpCyl' hpSel0' hpSel1' hpB0' hpRails0' hpRails1' hpSphT0' hpSphT1' hpSphT2' hpSphLb'
    hpSphIsNode' hpSphEdgeCell' hpSCVF' hpSCVO' hpSCEF' hpSCEO' hpSCFA' hpSCCh'
  -- Phase 1b: 7 pointer bumps over 1 atom.
  refine se_hide_mask [] fun H0b hH0b => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hH0b ⊢
  iterate 7 sep_step
  subst pRailOut pMask pOneScr pTrScr
  refine se_unpack_idx 0 rfl hH0b ?_; clear hH0b
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  refine se_unpack_idx 1 rfl hH0 ?_; clear hH0
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  -- Split input tables into 3 chunks and scratch into 9 chunks.
  sep_apply lhRunSphStep_inAssn_split3 x
  sep_apply lhRunSphStep_scr_split pStepScr x.capRayBuf x.capRailBuf x.N
    (lhRunSphPrepRing LsR).verts.length x.capCi x.capMid x.capD x.A_sph.F
    (lhRunSphLevelsDAt x i).verts.length hCiLe hDCap
  -- Call 1: copy the cycle and the 8 radial paths (7 atoms).
  refine se_hide_mask [false, true, false, false, false, false, false, false, false, false,
    false, false, false, true, true] fun H1 hH1 => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hH1 ⊢
  sep_apply (show lhRunSphStepRaysIn x = Assn.list x.pt.pCyl (encParts x.cylPs) *
    Assn.list x.pt.pSel0 x.sel0 * Assn.list x.pt.pSel1 x.sel1 * Assn.list x.pt.pB0 x.b0 from rfl)
  sep_step from LsR
  sep_apply (show Assn.list x.pt.pCyl (encParts x.cylPs) * Assn.list x.pt.pSel0 x.sel0 *
    Assn.list x.pt.pSel1 x.sel1 * Assn.list x.pt.pB0 x.b0 = lhRunSphStepRaysIn x from rfl)
  refine se_unpack_idx 0 rfl hH1 ?_; clear hH1
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  -- Call 2: copy the 4 paths (7 atoms).
  refine se_hide_mask [false, true, false, true, true, false, false, false, false, false,
    false, false, true, true] fun H2 hH2 => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hH2 ⊢
  sep_apply (show lhRunSphStepRailsIn x =
    Assn.list x.pt.pRails0 (Transaction.mk x.rails0).encode *
    Assn.list x.pt.pRails1 (Transaction.mk x.rails1).encode from rfl)
  sep_step from LsM
  sep_apply (show Assn.list x.pt.pRails0 (Transaction.mk x.rails0).encode *
    Assn.list x.pt.pRails1 (Transaction.mk x.rails1).encode = lhRunSphStepRailsIn x from rfl)
  refine se_unpack_idx 0 rfl hH2 ?_; clear hH2
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  -- Call 3: 3 loads + build the level cycle `D_i` + fold ray/rail/N scratch.
  refine se_hide_mask [false, false, true, true, false, false, false, false, false,
    true, true, false, false, false, false, false,
    true, true, true, true, true, true, true, true, true, true, true,
    false, false, false, true, true, true, true, true, true] fun H3 hH3 => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hH3 ⊢
  iterate 3 sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hpCV hpCE hlenC
  subst hpCV hpCE hlenC
  sep_step from LsO
  have hDeq : lhRunSphOneCycleOut LsO = lhRunSphLevelsDAt x i :=
    lhRunSphStep_oneOut_eq _ _ _ _ _ _ _ _ _ _ _
  have hCostEq : lhRunSphOneCycleCost LsO =
      lhRunSphOneCycleCost ⟨lhRunSphPrepRing LsR, x.N, lhRunSphPrepRads LsR, [], [],
        lhRunSphPrepBVals LsR, lhRunSphPrepRailsList LsM, [], [], x.capD, x.capMid⟩ :=
    lhRunSphStep_oneCost_eq _ _ _ _ _ _ _ _ _ _ _
  have hlenD' : lenD = (lhRunSphLevelsDAt x i).verts.length := by
    rw [← hDEL, ← hDeq]; exact hlenD
  clear hlenD h_1 h_2
  subst hlenD'
  rw [hDeq]
  sep_apply lhRunSphStep_rayMeta_fold LsR pStepScr
  sep_apply lhRunSphStep_rays_fold LsR (pStepScr + 79) hRayCap
  sep_apply lhRunSphStep_railMeta_fold (lhRunSphPrepRailsList LsM) rfl
    (pStepScr + 79 + x.capRayBuf) (pStepScr + 79 + x.capRayBuf + 12)
  sep_apply lhRunSphStep_rails_fold (lhRunSphPrepRailsList LsM)
    (pStepScr + 79 + x.capRayBuf + 12) x.capRailBuf rfl hRailCap
  sep_apply Assn.free_le_block (pStepScr + 79 + x.capRayBuf + 12 + x.capRailBuf) x.N
  refine se_unpack_idx 3 rfl hH3 ?_; clear hH3
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  -- Call 4: trace `D_i` and compute its masks (21 atoms).
  refine se_hide_mask [false, false, false, false, true, true, true, true, true, true,
    false, true, false, false, false, false, false, false, false, false, true, false, true]
    fun H4 hH4 => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hH4 ⊢
  sep_apply (show lhRunSphStepTraceIn x =
    Assn.list x.pt.pSphT0 (mapT0Table x.A_sph.toMap) *
    Assn.list x.pt.pSphT1 (mapT1Table x.A_sph.toMap) *
    Assn.list x.pt.pSphT2 (mapT2Table x.A_sph.toMap) *
    Assn.list x.pt.pSphLb (tab x.A_sph.F x.A_sph.labN) *
    Assn.list x.pt.pSphIsNode (lcNodeMaskDet x.A_sph x.N) *
    Assn.list x.pt.pSphEdgeCell (lcEdgeCellTabDet x.cells x.M) *
    Assn.list x.pt.pSCVF (x.cells.map Cell.verts).flatten *
    Assn.list x.pt.pSCVO (csrListOffs (x.cells.map Cell.verts)) *
    Assn.list x.pt.pSCEF (x.cells.map Cell.edges).flatten *
    Assn.list x.pt.pSCEO (csrListOffs (x.cells.map Cell.edges)) *
    Assn.list x.pt.pSCFA x.faceAs * Assn.list x.pt.pSCCh x.chordTab from rfl)
  sep_step from LsT
  have hT : LsT = lhRunSphLevelsTrIn x i := rfl
  sep_apply lhRunSphStep_masks_fold x i pInV pInE pCoreV pCoreE
  rw [hT] at h_1 hlenG
  subst hlenG
  sep_apply (show Assn.list pGam (lhRunSphTraceRaw LsT) *
      Assn.free (pGam + (lhRunSphTraceRaw LsT).length)
        (x.capD - (lhRunSphTraceRaw LsT).length) =
      Assn.list pGam (lhRunSphTraceRaw (lhRunSphLevelsTrIn x i)) *
      Assn.free (pGam + (lhRunSphTraceRaw (lhRunSphLevelsTrIn x i)).length)
        (x.capD - (lhRunSphTraceRaw (lhRunSphLevelsTrIn x i)).length) from rfl)
  have hTrCost : lhRunSphTraceMaskCost LsT =
      lhRunSphTraceMaskCost (lhRunSphLevelsTrIn x i) := rfl
  sep_apply (show Assn.list x.pt.pSphT0 (mapT0Table x.A_sph.toMap) *
    Assn.list x.pt.pSphT1 (mapT1Table x.A_sph.toMap) *
    Assn.list x.pt.pSphT2 (mapT2Table x.A_sph.toMap) *
    Assn.list x.pt.pSphLb (tab x.A_sph.F x.A_sph.labN) *
    Assn.list x.pt.pSphIsNode (lcNodeMaskDet x.A_sph x.N) *
    Assn.list x.pt.pSphEdgeCell (lcEdgeCellTabDet x.cells x.M) *
    Assn.list x.pt.pSCVF (x.cells.map Cell.verts).flatten *
    Assn.list x.pt.pSCVO (csrListOffs (x.cells.map Cell.verts)) *
    Assn.list x.pt.pSCEF (x.cells.map Cell.edges).flatten *
    Assn.list x.pt.pSCEO (csrListOffs (x.cells.map Cell.edges)) *
    Assn.list x.pt.pSCFA x.faceAs * Assn.list x.pt.pSCCh x.chordTab =
    lhRunSphStepTraceIn x from rfl)
  refine se_unpack_idx 0 rfl hH4 ?_; clear hH4
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  -- Glue remaining scratch blocks and input tables.
  sep_apply Assn.free_le_block (pStepScr + 79 + x.capRayBuf + 12 + x.capRailBuf + x.N +
    lhRunSphOneCycleScratch (lhRunSphPrepRing LsR).verts.length x.capMid)
    (8 * (x.capCi - (lhRunSphPrepRing LsR).verts.length))
  sep_apply Assn.free_le_block (pStepScr + 79 + x.capRayBuf + 12 + x.capRailBuf + x.N + 70 +
    4 * (2 * x.capCi + 1) + x.capMid +
    lhRunSphTraceScratch (lhRunSphLevelsDAt x i).verts.length x.A_sph.F)
    (x.capD - (lhRunSphLevelsDAt x i).verts.length)
  sep_apply lhRunSphStep_scr_glue pStepScr x.capRayBuf x.capRailBuf x.N
    (lhRunSphPrepRing LsR).verts.length x.capCi x.capMid x.capD x.A_sph.F
    (lhRunSphLevelsDAt x i).verts.length hCiLe hDCap
  sep_apply (lhRunSphStep_inAssn_split3 x).symm
  -- Write the two lengths and return.
  sep_apply lhRunSphStep_block_two pStepOut
  sep_step
  sep_step
  rw [hQ]
  sep_step

end MinorDecomp
