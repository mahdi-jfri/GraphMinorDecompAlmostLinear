/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunMainFootprint
public import MinorDecomp.Nest.BandAlgoPlanarRunMainCyclesKeep
public import MinorDecomp.Nest.BandAlgoPlanarRunMainSpecs
public import MinorDecomp.Nest.BandAlgoPlanarRunPackMainFacts
public import MinorDecomp.Nest.BandAlgoPlanarRunCropFacts
public import MinorDecomp.Nest.BandAlgoPlanarRunRefBandFacts
public import MinorDecomp.Surface.Contract
import all MinorDecomp.Nest.BandAlgoPlanarCertStrip
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Top-Level Planar Run Allocations, Size/Cost Bounds, and Reclamation (`BandAlgoPlanarRunMainAux`)

Supports `bandPlanarPictureRun` (`Nest/BandAlgoPlanarRunMain.lean`):

1. **Computed allocation sizes & combined factor:** `lpRunMainRectSz`, `lpRunMainRectAlloc`,
   `lpRunMainRefAlloc`, and `bandPlanarPictureRunC C_crop C_strip C_sh C_pack`.
2. **GC-post variant and memory reclamation:** `LpRunOutWitness`, `lemma107PlanarRunGcSpec`, and
   `bandPlanarPictureRun_reclaim` (via `surf_meets_reclaim` and `surf_cells_two_blocks`).
3. **Descriptor-split lemmas:** fast `sep_apply` splitting of `lpRunCropTabs`, `lpRunRectTabs`,
   and `lpRunStripHitMem` to expose descriptors without unfolding `planar*Det`.
4. **Stage (a)–(d) linear size and cost bounds:** bounds every stage's heap allocation and
   runtime linearly in `I.enc.length + 1` (with `(I.p, I.n)`-dependent multiplier), showing both
   total space and total time fit within `planarPictureCost (bandPlanarPictureRunC ...) I`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ## 1. Computed Allocation Sizes and Combined Cost/Space Factor -/

/-- Upper bound on `bandStripRectSize (lpRunRectInput I st)` using `cr.P_crop.encode.length` in
place of `st.Q_orig.encode.length`, computable directly from `lpRunCropDesc` and `outBuf`. -/
noncomputable def lpRunMainRectSz (I : Lemma107PlanarInput) (st : PlanarStripOut) : ℕ :=
  let cr := planarCropDet I
  3 + 4 * cr.S_g.graph.m + 3 * cr.S_g.graph.n + 2 * cr.P_crop.encode.length +
    st.XQ.length + st.YQ.length + st.R_st.encode.length +
    I.S.graph.n + I.S.graph.m + I.n

/-- Heap block carved by `lpRunMainStageB` for Stage (b) (`lpRunRect`). -/
noncomputable def lpRunMainRectAlloc (I : Lemma107PlanarInput) (st : PlanarStripOut) : ℕ :=
  38 + 2000 * lpRunMainRectSz I st

/-- Heap block carved by `lpRunMainStageC` for Stage (c) (`lpRunRefBand`), computable directly
from `lpRunCropDesc` and `lpRunRectDesc`. -/
noncomputable def lpRunMainRefAlloc (I : Lemma107PlanarInput) (st : PlanarStripOut) : ℕ :=
  let cr := planarCropDet I
  let rc2 := planarRectDet I cr st
  let FA0 := cr.M_out.F
  let nA := cr.outerCells.length
  let omLen := cr.Ω_g.length
  let FR0 := rc2.M_rect.F
  let nR := rc2.rectCells.length
  let flat1 := omLen + rc2.inR.length + rc2.inL.length
  let BF1 := 24 + 4 * flat1
  let FA1 := FA0 + 12 * nA
  let FR1 := FR0 + 12 * nR
  let aFlat := (cr.outerCells.map Cell.ports).flatten.length +
    (cr.outerCells.map Cell.verts).flatten.length +
    (cr.outerCells.map Cell.edges).flatten.length
  let rFlat := (rc2.rectCells.map Cell.ports).flatten.length +
    (rc2.rectCells.map Cell.verts).flatten.length +
    (rc2.rectCells.map Cell.edges).flatten.length
  200 + 2 * I.S.graph.n + 2 * I.S.graph.m +
    27 * FA1 + 20 * FR1 + 26 * BF1 + 83 * (nA + nR) + 2 * omLen + flat1 + aFlat + rFlat

/-- Computable `(p, n)` factor bounding Stage (c)'s table footprint `lpRefBandTabsCard`. -/
def lpRunMainRefC (C_strip : ℕ → ℕ) : ℕ × ℕ → ℕ :=
  fun (p, _) => 3960000 * C_strip p + 16502100

/-- Computable `(p, n)` factor bounding Stage (f)'s exact space `lpRunPackMainSpace` and time
`lpRunPackMainCost`. -/
def lpRunMainPackC (C_strip : ℕ → ℕ) : ℕ × ℕ → ℕ :=
  lpRunPackCapC (lpRunMainRefC C_strip)

/-- Combined computable `(p, n)` factor for `bandPlanarPictureRun` in `lemma107PlanarRunSpec` and
`planarPictureSpec`. -/
def bandPlanarPictureRunC (C_crop : ℕ × ℕ → ℕ) (C_strip : ℕ → ℕ)
    (C_sh : ℕ × ℕ → ℕ) : ℕ × ℕ → ℕ :=
  fun (p, n) =>
    C_crop (p, n) + C_sh (p, n) + lpRunMainPackC C_strip (p, n) +
      (3 * n + 2) * (80000000 * C_strip p + 350000000) +
      1100000000 * C_strip p + 5000000000

/-- `bandPlanarPictureRunC` is computable whenever `C_crop`, `C_strip`, and `C_sh` are. -/
theorem bandPlanarPictureRunC_computable
    {C_crop : ℕ × ℕ → ℕ} {C_strip : ℕ → ℕ} {C_sh : ℕ × ℕ → ℕ}
    (hCcrop : Computable C_crop) (hCstrip : Computable C_strip) (hCsh : Computable C_sh) :
    Computable (bandPlanarPictureRunC C_crop C_strip C_sh) := by
  have hCp : Computable (fun pn : ℕ × ℕ => C_strip pn.1) := hCstrip.comp Computable.fst
  have hRefC : Computable (lpRunMainRefC C_strip) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 3960000) hCp)
      (Computable.const 16502100)
  have hPackC : Computable (lpRunMainPackC C_strip) := lpRunPackCapC_computable hRefC
  have hn3 : Computable (fun pn : ℕ × ℕ => 3 * pn.2 + 2) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 3) Computable.snd)
      (Computable.const 2)
  have hL1 : Computable (fun pn : ℕ × ℕ => 80000000 * C_strip pn.1 + 350000000) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 80000000) hCp)
      (Computable.const 350000000)
  have hL2 : Computable (fun pn : ℕ × ℕ => 1100000000 * C_strip pn.1) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 1100000000) hCp
  unfold bandPlanarPictureRunC
  exact Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp
          (Primrec.nat_add.to_comp.comp hCcrop hCsh) hPackC)
        (Primrec.nat_mul.to_comp.comp hn3 hL1))
      hL2)
    (Computable.const 5000000000)

/-! ## 2. GC-Post Variant of `lemma107PlanarRunSpec` and Reclaim Record -/

/-- Witness bundle for reclaiming work memory around the emitted answer of
`bandPlanarPictureRun`. -/
structure LpRunOutWitness where
  inPtr : ℕ
  hp : ℕ
  outPtr : ℕ
  out : List ℕ

/-- Core postcondition of `bandPlanarPictureRun` before reclaiming work memory into two blocks. -/
noncomputable def lpRunPostCore (c : ℕ × ℕ → ℕ) (x : Lemma107PlanarInput × ℕ) (args : List ℕ)
    (v : ℕ) (z : LpRunOutWitness) : Assn :=
  let (I, rem) := x
  ⌜args = [I.p, I.n, I.c, I.r, z.inPtr, I.enc.length, z.hp] ∧
    z.hp + 2 ≤ z.outPtr ∧ z.outPtr + z.out.length ≤ v ∧
    v ≤ z.hp + planarPictureCost c I ∧
    lemma107PlanarRunPost I z.out⌝ *
  Assn.list z.inPtr I.enc *
  Assn.list z.hp [z.outPtr, z.out.length] *
  Assn.list z.outPtr z.out *
  Assn.free v rem

/-- Work-memory address region around `z.outPtr` to be reclaimed into two `Assn.block`s. -/
def lpRunReclaimGap (z : LpRunOutWitness) (v : ℕ) : Set ℕ :=
  Set.Ico (z.hp + 2) z.outPtr ∪ Set.Ico (z.outPtr + z.out.length) v

/-- Variant of `lemma107PlanarRunSpec` whose postcondition drops internal work memory into
`Assn.gc`. Upgraded to `lemma107PlanarRunSpec` by `bandPlanarPictureRun_reclaim`. -/
noncomputable def lemma107PlanarRunGcSpec (w : ℕ) (c : ℕ × ℕ → ℕ) :
    Spec (Lemma107PlanarInput × ℕ) where
  pre := (lemma107PlanarRunSpec w c).pre
  post := fun x args v => (⨆ z : LpRunOutWitness, lpRunPostCore c x args v z) * Assn.gc

/-! ## 3. Descriptor Split Helpers -/

@[irreducible] noncomputable def lpRunMainCropTail (I : Lemma107PlanarInput) (pt : LpRunCropPtrs) :
    Assn :=
  let cr := planarCropDet I
  let r0 := I.c + 1
  let r0Verts := (if h : r0 < I.s then (I.C ⟨r0, h⟩).verts else []).map fun v => cr.vInv.getD v 0
  let ops := cr.outerCells.map Cell.ports
  let ovs := cr.outerCells.map Cell.verts
  let oes := cr.outerCells.map Cell.edges
  Assn.list pt.pOmG cr.Ω_g * Assn.list pt.pVMask cr.vMask_g * Assn.list pt.pEMask cr.eMask_g *
  Assn.list pt.pOutT0 (mapT0Table cr.M_out.toMap) *
  Assn.list pt.pOutT1 (mapT1Table cr.M_out.toMap) *
  Assn.list pt.pOutT2 (mapT2Table cr.M_out.toMap) *
  Assn.list pt.pOutLb (nodeMapLabEnc cr.M_out) *
  Assn.list pt.pOutFace (cr.outerCells.map Cell.face) *
  Assn.list pt.pOutNp (cr.outerCells.map fun c => c.ports.length) *
  Assn.list pt.pOutPF ops.flatten * Assn.list pt.pOutPO (csrListOffs ops) *
  Assn.list pt.pOutVF ovs.flatten * Assn.list pt.pOutVO (csrListOffs ovs) *
  Assn.list pt.pOutEF oes.flatten * Assn.list pt.pOutEO (csrListOffs oes) *
  Assn.list pt.pSgG cr.S_g.graph.encode * Assn.list pt.pSgSites cr.S_g.sites *
  Assn.list pt.pR0Verts r0Verts * Assn.list pt.pKeptV cr.keptV * Assn.list pt.pKeptE cr.keptE *
  Assn.list pt.pBRay cr.bRay * Assn.list pt.pBX0 cr.bX0 * Assn.list pt.pBY0 cr.bY0 *
  Assn.list pt.pXsub cr.X_sub * Assn.list pt.pYsub cr.Y_sub *
  Assn.list pt.pPcrop cr.P_crop.encode * Assn.list pt.pGdcrop cr.Gd_crop.encode *
  Assn.list pt.pMCI0 cr.mCI0

@[irreducible] noncomputable def lpRunMainRectTail (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (pt : LpRunRectPtrs) : Assn :=
  let cr := planarCropDet I
  let rc2 := planarRectDet I cr st
  let rps := rc2.rectCells.map Cell.ports
  let rvs := rc2.rectCells.map Cell.verts
  let res := rc2.rectCells.map Cell.edges
  Assn.list pt.pZl rc2.Zl * Assn.list pt.pZMask rc2.zMask * Assn.list pt.pSelAll rc2.selAll *
  Assn.list pt.pRailsS (Transaction.mk rc2.rails_S).encode *
  Assn.list pt.pRectT0 (mapT0Table rc2.M_rect.toMap) *
  Assn.list pt.pRectT1 (mapT1Table rc2.M_rect.toMap) *
  Assn.list pt.pRectT2 (mapT2Table rc2.M_rect.toMap) *
  Assn.list pt.pRectLb (nodeMapLabEnc rc2.M_rect) *
  Assn.list pt.pRectFace (rc2.rectCells.map Cell.face) *
  Assn.list pt.pRectNp (rc2.rectCells.map fun c => c.ports.length) *
  Assn.list pt.pRectPF rps.flatten * Assn.list pt.pRectPO (csrListOffs rps) *
  Assn.list pt.pRectVF rvs.flatten * Assn.list pt.pRectVO (csrListOffs rvs) *
  Assn.list pt.pRectEF res.flatten * Assn.list pt.pRectEO (csrListOffs res) *
  Assn.list pt.pRectVMask rc2.rectVMask * Assn.list pt.pRectEMask rc2.rectEMask *
  Assn.list pt.pInX rc2.inX * Assn.list pt.pInR rc2.inR *
  Assn.list pt.pInY rc2.inY * Assn.list pt.pInL rc2.inL

@[irreducible] noncomputable def lpRunMainHitTail (outBuf : ℕ) (S : Society)
    (st : PlanarStripOut) (rPtr : ℕ) : Assn :=
  let n := S.graph.n; let m := S.graph.m; let sLen := S.sites.length
  let origV := subOrigV n (markPred st.M_V); let origE := maskOrigE S.graph st.M_E
  Assn.list (outBuf + 8) st.XQ * Assn.block (outBuf + 8 + st.XQ.length) (sLen - st.XQ.length) *
  Assn.list (outBuf + 8 + sLen) st.YQ *
  Assn.block (outBuf + 8 + sLen + st.YQ.length) (sLen - st.YQ.length) *
  Assn.list (outBuf + 8 + 2 * sLen) st.M_V *
  Assn.list (outBuf + 8 + 2 * sLen + n) st.M_E *
  Assn.list (outBuf + 8 + 2 * sLen + n + m) origV *
  Assn.block (outBuf + 8 + 2 * sLen + n + m + origV.length) (n - origV.length) *
  Assn.list (outBuf + 8 + 2 * sLen + 2 * n + m) origE *
  Assn.block (outBuf + 8 + 2 * sLen + 2 * n + m + origE.length) (m - origE.length) *
  Assn.list rPtr st.R_st.encode

end

public theorem lpRunMain_crop_split (I : Lemma107PlanarInput) (pt : LpRunCropPtrs) :
    lpRunCropTabs I pt = Assn.list pt.pDesc (lpRunCropDesc I pt) * lpRunMainCropTail I pt := by
  unfold lpRunCropTabs lpRunMainCropTail
  generalize planarCropDet I = cr
  dsimp only
  ac_rfl

public theorem lpRunMain_rect_split (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (pt : LpRunRectPtrs) :
    lpRunRectTabs I st pt = Assn.list pt.pDesc (lpRunRectDesc I st pt) * lpRunMainRectTail I st pt := by
  unfold lpRunRectTabs lpRunMainRectTail
  generalize planarCropDet I = cr
  dsimp only
  generalize planarRectDet I cr st = rc2
  ac_rfl

private lemma list8_eq_pts (a x0 x1 x2 x3 x4 x5 x6 x7 : ℕ) :
    Assn.list a [x0, x1, x2, x3, x4, x5, x6, x7] =
      (a ↦ x0) * (a + 1 ↦ x1) * (a + 2 ↦ x2) * (a + 3 ↦ x3) *
      (a + 4 ↦ x4) * (a + 5 ↦ x5) * (a + 6 ↦ x6) * (a + 7 ↦ x7) := by
  simp only [Assn.list, mul_one]
  have h2 : a + 1 + 1 = a + 2 := by wr_omega
  have h3 : a + 2 + 1 = a + 3 := by wr_omega
  have h4 : a + 3 + 1 = a + 4 := by wr_omega
  have h5 : a + 4 + 1 = a + 5 := by wr_omega
  have h6 : a + 5 + 1 = a + 6 := by wr_omega
  have h7 : a + 6 + 1 = a + 7 := by wr_omega
  rw [h2, h3, h4, h5, h6, h7]
  ac_rfl

public theorem lpRunMain_hit_split (outBuf newHp : ℕ) (S : Society) (st : PlanarStripOut)
    (rPtr : ℕ) :
    lpRunStripHitMem outBuf newHp S st rPtr =
      Assn.list outBuf [st.XQ.length, st.YQ.length, 1,
        (subOrigV S.graph.n (markPred st.M_V)).length,
        (maskOrigE S.graph st.M_E).length, rPtr, st.R_st.encode.length, newHp] *
      lpRunMainHitTail outBuf S st rPtr := by
  rw [list8_eq_pts]
  unfold lpRunStripHitMem lpRunMainHitTail; dsimp only; ac_rfl

/-! ## 4. Pure Size and Cost Bounds for Stages (a)–(d) -/

private lemma refineCellDet_F_le (M : NodeMap) (c : Cell) : (refineCellDet M c).F ≤ M.F + 12 := by
  unfold refineCellDet
  split_ifs with h
  · cases hcs : (scanFaceCornersDet M ⟨c.face, h.1⟩ c.ports).map fun t => t.2.1 with
    | nil => simp [refineCellAtCorners]
    | cons a l1 =>
      cases l1 with
      | nil => simp [refineCellAtCorners]
      | cons b l2 =>
        cases l2 with
        | nil =>
          simp only [refineCellAtCorners, NodeMap.addEdge, Map.addEdge]
          wr_omega
        | cons d l3 =>
          cases l3 with
          | nil =>
            simp only [refineCellAtCorners, NodeMap.addEdge, Map.addEdge]
            wr_omega
          | cons _ _ => simp [refineCellAtCorners]
  · wr_omega

private lemma refineCellsListDet_F_le (M : NodeMap) (cs : List Cell) :
    (refineCellsListDet M cs).F ≤ M.F + 12 * cs.length := by
  induction cs generalizing M with
  | nil => simp [refineCellsListDet]
  | cons c rest ih =>
    simp only [refineCellsListDet, List.length_cons]
    have h1 := ih (refineCellDet M c)
    have h2 := refineCellDet_F_le M c
    wr_omega

private lemma refineOrdCellsDet_F_le (M : NodeMap) (cells : List Cell) (center : ℕ) :
    (refineOrdCellsDet M cells center).F ≤ M.F + 12 * cells.length := by
  unfold refineOrdCellsDet
  dsimp only
  wr_set ordCells := ((List.finRange cells.length).filter fun i => decide (i.1 ≠ center)).map
    fun i => cells[i]
  have h1 := refineCellsListDet_F_le M ordCells
  have hlen : ordCells.length ≤ cells.length := by
    dsimp only [ordCells]
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  wr_omega

private lemma lcPasteNDet_F_le (M₁ M₂ : NodeMap) (x₁ x₂ : ℕ) :
    (lcPasteNDet M₁ M₂ x₁ x₂).1.F ≤ M₁.F + M₂.F := by
  unfold lcPasteNDet
  split_ifs with h
  · dsimp only [NodeMap.pasteN, NodeMap.renumber, Map.renumber, NodeMap.pasteSimpleFace]
    have h1 := surfCount_le (M₁.outFace ⟨x₁, h.choose⟩) M₁.F
    have h2 := surfCount_le (M₂.outFace ⟨x₂, h.choose_spec.choose⟩) M₂.F
    wr_omega
  · dsimp only; wr_omega

private lemma ascCompactList_len_le (n : ℕ) (mask : List ℕ) :
    (ascCompactList n mask).length ≤ n := by
  unfold ascCompactList
  exact (List.length_filter_le _ _).trans (by simp)

private lemma cropOuterCellsDet_bounds (cells : List Cell) (shrunk : List ℕ)
    (M : Map) (side : List ℕ) :
    let out := cropOuterCellsDet cells shrunk M side
    out.length ≤ cells.length ∧
    (out.map Cell.ports).flatten.length ≤ (cells.map Cell.ports).flatten.length ∧
    (out.map Cell.verts).flatten.length ≤ (cells.map Cell.verts).flatten.length ∧
    (out.map Cell.edges).flatten.length ≤ (cells.map Cell.edges).flatten.length := by
  unfold cropOuterCellsDet
  dsimp only
  wr_set keptOut := (keptFlagsBySide M side).map Fin.val
  wr_set f : ℕ → Option Cell := fun i =>
    let sf := shrunk.getD i 0
    if side.getD sf 0 == 1 then
      let c := cells.getD i emptyCell
      some (Cell.mk c.ports c.verts c.edges (keptOut.idxOf sf))
    else none
  have hlen : ((List.range cells.length).filterMap f).length ≤ cells.length :=
    (List.length_filterMap_le _ _).trans (by simp)
  have hflat : ∀ (g : Cell → List ℕ),
      (∀ ps vs es fc, g (Cell.mk ps vs es fc) = g (Cell.mk ps vs es 0)) →
      (((List.range cells.length).filterMap f).map g).flatten.length ≤
        (cells.map g).flatten.length := fun g hg => by
    have haux : ∀ (l : List ℕ),
        ((l.filterMap f).map g).flatten.length ≤
          ((l.map fun i => cells.getD i emptyCell).map g).flatten.length := by
      intro l
      induction l with
      | nil => simp
      | cons i rest ih =>
        simp only [List.filterMap_cons, List.map_cons, List.flatten_cons, List.length_append]
        cases hfi : f i with
        | none => simp only; wr_omega
        | some c' =>
          simp only [List.map_cons, List.flatten_cons, List.length_append]
          have hgc : g c' = g (cells.getD i emptyCell) := by
            dsimp only [f] at hfi
            split_ifs at hfi
            cases hfi
            cases hc : cells.getD i emptyCell
            simp [hg]
          rw [hgc]; wr_omega
    have hmap : (List.range cells.length).map (fun i => cells.getD i emptyCell) = cells := by
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp only [List.getElem_map, List.getElem_range]
      exact List.getD_eq_getElem cells emptyCell h2
    have h := haux (List.range cells.length)
    rwa [hmap] at h
  exact ⟨hlen, hflat Cell.ports (fun _ _ _ _ => rfl), hflat Cell.verts (fun _ _ _ _ => rfl),
    hflat Cell.edges (fun _ _ _ _ => rfl)⟩

private lemma cropOuterMapDet_F_le (M : NodeMap) (Γ : List (Fin M.F)) (side : List ℕ) :
    (cropOuterMapDet M Γ side).F ≤ M.F := by
  unfold cropOuterMapDet concretePeelMap keptFlagsBySide
  dsimp only
  exact (List.length_filter_le _ _).trans (by simp)

/-- All Stage (a) restriction sizes are bounded linearly by `E := I.enc.length`. -/
public theorem lpRunMain_crop_bounds (I : Lemma107PlanarInput) (hpre : I.Pre lemma107PlanarD) :
    let cr := planarCropDet I
    let E := I.enc.length
    let r0Len := if h : I.c + 1 < I.s then (I.C ⟨I.c + 1, h⟩).verts.length else 0
    10 ≤ E ∧ I.n ≤ E ∧ I.S.graph.n ≤ E ∧ I.S.graph.m ≤ E ∧
    cr.S_g.graph.n ≤ E ∧ cr.S_g.graph.m ≤ E ∧ cr.S_g.sites.length ≤ E ∧
    cr.Ω_g.length ≤ E ∧ cr.P_crop.encode.length ≤ E ∧ cr.Gd_crop.encode.length ≤ E ∧
    r0Len ≤ E ∧ cr.M_out.F ≤ E ∧ cr.outerCells.length ≤ E ∧
    (cr.outerCells.map Cell.ports).flatten.length ≤ E ∧
    (cr.outerCells.map Cell.verts).flatten.length ≤ E ∧
    (cr.outerCells.map Cell.edges).flatten.length ≤ E ∧
    cr.keptV.length = cr.S_g.graph.n ∧ cr.keptE.length = cr.S_g.graph.m ∧
    cr.S_g.graph.encode.length = 2 + 2 * cr.S_g.graph.m := by
  obtain ⟨hf⟩ := planarCropRunFacts_of_pre I hpre
  have hB := planarInputBounds I
  have hn_le_r : I.n ≤ I.r := by
    have hD : 1 ≤ wallBandStepD I.p := by
      unfold wallBandStepD bandStepD
      have := le_max_right I.p (Wall.lemma106L I.p + 8 * Wall.lemma106A I.p + 8); wr_omega
    have hr := hf.cc.hr
    have hmul : 1 * I.n ≤ lemma107PlanarD I.p * I.n := Nat.mul_le_mul_right I.n hD
    wr_omega
  have hS_n : (planarCropDet I).S_g.graph.n = (planarCropDet I).keptV.length := by
    simp [planarCropDet, compactSocietyDet, compactGraphDet]
  have hS_m : (planarCropDet I).S_g.graph.m = (planarCropDet I).keptE.length := by
    simp [planarCropDet, compactSocietyDet, compactGraphDet, Graph.m]
  have hS_sites : (planarCropDet I).S_g.sites.length = (planarCropDet I).Ω_g.length := by
    simp [planarCropDet, compactSocietyDet]
  have hkeptV_le : (planarCropDet I).keptV.length ≤ I.S.graph.n := by
    simp only [planarCropDet]; exact ascCompactList_len_le _ _
  have hkeptE_le : (planarCropDet I).keptE.length ≤ I.S.graph.m := by
    simp only [planarCropDet]; exact ascCompactList_len_le _ _
  have hΩ_le : (planarCropDet I).Ω_g.length ≤ I.T.map.F := by
    rw [hf.hΩg_len]; exact hf.hΓg_len
  have hMout_le : (planarCropDet I).M_out.F ≤ I.T.map.F := by
    simp only [planarCropDet]; exact cropOuterMapDet_F_le _ _ _
  have hoc := cropOuterCellsDet_bounds I.R.cells
    (List.ofFn fun i : Fin I.R.cells.length => (I.T.shrunkFace I.arcChoice i).1)
    I.T.map.toMap (planarCropDet I).sideOut_g
  have hGenc : (planarCropDet I).S_g.graph.encode.length = 2 + 2 * (planarCropDet I).S_g.graph.m := by
    unfold Graph.encode Graph.m encPairs
    simp only [List.length_cons]
    have hfm : ∀ ls : List (ℕ × ℕ), (ls.flatMap fun p => [p.1, p.2]).length = 2 * ls.length := by
      intro ls; induction ls with
      | nil => simp
      | cons _ _ ih => simp [ih]; wr_omega
    rw [hfm]; wr_omega
  have hr0_le : (if h : I.c + 1 < I.s then (I.C ⟨I.c + 1, h⟩).verts.length else 0) ≤ I.enc.length := by
    split_ifs with h
    · exact hB.hring_v ⟨I.c + 1, h⟩
    · wr_omega
  refine ⟨hB.hE_pos, by have := hB.hr; wr_omega, hB.hn, hB.hm,
    by have := hB.hn; wr_omega, by have := hB.hm; wr_omega,
    by have := hB.hF; wr_omega, by have := hB.hF; wr_omega,
    le_trans hf.hP_crop_enc_le hB.hL_enc, le_trans hf.hGd_crop_enc_le hB.hGd_enc,
    hr0_le, le_trans hMout_le hB.hF,
    le_trans hoc.1 hB.hnc, le_trans hoc.2.1 hB.hports_flat,
    le_trans hoc.2.2.1 hB.hverts_flat, le_trans hoc.2.2.2 hB.hedges_flat,
    hS_n.symm, hS_m.symm, hGenc⟩

private lemma lpRefBand_MA_F_le (cr : PlanarCropDet) (rc2 : PlanarRectDet) :
    (planarRefBandDet cr rc2).M_A.F ≤ cr.M_out.F + 12 * cr.outerCells.length :=
  refineOrdCellsDet_F_le cr.M_out cr.outerCells cr.outerCells.length

private lemma lpRefBand_MR_F_le (cr : PlanarCropDet) (rc2 : PlanarRectDet) :
    (planarRefBandDet cr rc2).M_R.F ≤ rc2.M_rect.F + 12 * rc2.rectCells.length :=
  refineOrdCellsDet_F_le rc2.M_rect rc2.rectCells rc2.rectCells.length

private lemma lpRefBand_skel_inG1 (cr : PlanarCropDet) (rc2 : PlanarRectDet) :
    (lpRunRefBandSkelInputAt cr rc2 (planarRefBandDet cr rc2)).inG1 =
      (planarRefBandDet cr rc2).inG1 := rfl

private lemma lpRefBand_skel_inG2 (cr : PlanarCropDet) (rc2 : PlanarRectDet) :
    (lpRunRefBandSkelInputAt cr rc2 (planarRefBandDet cr rc2)).inG2 =
      (planarRefBandDet cr rc2).inG2 := rfl

private lemma lpRefBand_skel_flatL (cr : PlanarCropDet) (rc2 : PlanarRectDet) :
    (lpRunRefBandSkelInputAt cr rc2 (planarRefBandDet cr rc2)).flatL.length =
      rc2.inX.length + (planarRefBandDet cr rc2).inG1.length + rc2.inY.length +
        (planarRefBandDet cr rc2).inG2.length + rc2.inR.length + rc2.inL.length := by
  have hg1 := lpRefBand_skel_inG1 cr rc2
  have hg2 := lpRefBand_skel_inG2 cr rc2
  unfold LpRunRefBandSkelInput.flatL
  rw [List.length_append, List.length_append, List.length_append, List.length_append,
    List.length_append, hg1, hg2]
  rfl

section PlanarSizeBounds

attribute [local irreducible] planarCropDet planarRectDet planarRefBandDet planarCyclesDet
  cylParts encParts Lemma107PlanarInput.enc

/-- Stage 2a (`lpRunStrip`) linear size and cost bounds. -/
public theorem lpRunMain_strip_bounds (C_strip : ℕ → ℕ) (I : Lemma107PlanarInput)
    (hpre : I.Pre lemma107PlanarD) :
    let E := I.enc.length
    lpRunStripInSz I ≤ 6 * (E + 1) ∧
    lpRunStripSpace C_strip I ≤ (6 * C_strip I.p + 10) * (E + 1) ∧
    lpRunStripCost C_strip I ≤ (6 * C_strip I.p + 50) * (E + 1) := by
  obtain ⟨hE10, _, _, _, hng, hmg, hsL, _, htx, hgd, hr0, _⟩ := lpRunMain_crop_bounds I hpre
  have hIn : lpRunStripInSz I ≤ 6 * (I.enc.length + 1) := by
    unfold lpRunStripInSz stripSingleInputSize; dsimp only; wr_omega
  have hSp : lpRunStripSpace C_strip I ≤ (6 * C_strip I.p + 10) * (I.enc.length + 1) := by
    unfold lpRunStripSpace flatBlockOutSpace; dsimp only
    have hmul : C_strip I.p * lpRunStripInSz I ≤ 6 * C_strip I.p * (I.enc.length + 1) := by
      calc C_strip I.p * lpRunStripInSz I ≤ C_strip I.p * (6 * (I.enc.length + 1)) :=
            Nat.mul_le_mul_left _ hIn
        _ = 6 * C_strip I.p * (I.enc.length + 1) := by ring
    have h10 : (6 * C_strip I.p + 10) * (I.enc.length + 1) =
        6 * C_strip I.p * (I.enc.length + 1) + 10 * (I.enc.length + 1) := by ring
    wr_omega
  have hCo : lpRunStripCost C_strip I ≤ (6 * C_strip I.p + 50) * (I.enc.length + 1) := by
    unfold lpRunStripCost
    have hmul : C_strip I.p * lpRunStripInSz I ≤ 6 * C_strip I.p * (I.enc.length + 1) := by
      calc C_strip I.p * lpRunStripInSz I ≤ C_strip I.p * (6 * (I.enc.length + 1)) :=
            Nat.mul_le_mul_left _ hIn
        _ = 6 * C_strip I.p * (I.enc.length + 1) := by ring
    have h50 : (6 * C_strip I.p + 50) * (I.enc.length + 1) =
        6 * C_strip I.p * (I.enc.length + 1) + 50 * (I.enc.length + 1) := by ring
    wr_omega
  exact ⟨hIn, hSp, hCo⟩

private lemma planarCropBankXSub_len_le {I : Lemma107PlanarInput} (cc : PlanarCropCert I) :
    (planarCropBankXSub cc.hn cc.hr cc.rc cc.bRay).length ≤ cc.rc.S_g.sites.length := by
  have hsites : cc.rc.S_g.sites.length = cc.rc.Ω_g.length := by
    rw [← cc.hS_g_eq, ← cc.hΩ_eq]; simp [planarCropDet, compactSocietyDet]
  rw [hsites]
  unfold planarCropBankXSub planarCropBankX
  simp only [List.length_map, List.length_take, List.length_rotate]
  exact Nat.min_le_right _ _

private lemma planarCropBankYSub_len_le {I : Lemma107PlanarInput} (cc : PlanarCropCert I) :
    (planarCropBankYSub cc.hn cc.hr cc.rc cc.bRay).length ≤ cc.rc.S_g.sites.length := by
  have hsites : cc.rc.S_g.sites.length = cc.rc.Ω_g.length := by
    rw [← cc.hS_g_eq, ← cc.hΩ_eq]; simp [planarCropDet, compactSocietyDet]
  rw [hsites]
  unfold planarCropBankYSub planarCropBankY
  simp only [List.length_map, List.length_take, List.length_drop, List.length_rotate]
  exact (Nat.min_le_right _ _).trans (Nat.sub_le _ _)

/-- Strip output list length bounds from `PlanarStripPost`. -/
public theorem lpRunMain_strip_out_lens {I : Lemma107PlanarInput} {st : PlanarStripOut}
    {cc : PlanarCropCert I} {srem : ℕ}
    (hst : PlanarStripPost (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 srem) st) :
    let cr := planarCropDet I
    st.M_Z.length = cr.S_g.graph.n ∧
    st.M_V.length = cr.S_g.graph.n ∧
    st.M_E.length = cr.S_g.graph.m ∧
    st.Q_orig.encode.length ≤ cr.P_crop.encode.length ∧
    st.XQ.length ≤ cr.S_g.sites.length ∧
    st.YQ.length ≤ cr.S_g.sites.length ∧
    (subOrigV cr.S_g.graph.n (markPred st.M_V)).length ≤ cr.S_g.graph.n ∧
    (maskOrigE cr.S_g.graph st.M_E).length ≤ cr.S_g.graph.m := by
  have hsf := lpRunRectStripFacts_of_post cc hst
  have hQ_le : st.Q_orig.encode.length ≤ (planarCropDet I).P_crop.encode.length := by
    have h := hst.1.holds.2.2.2.2.2.1
    change st.Q_orig.encode.length ≤ (planarCropTx cc.rc cc.bRay).encode.length at h
    rw [cc.hP_crop_eq]; exact h
  have hX_le : st.XQ.length ≤ (planarCropDet I).S_g.sites.length := by
    have h := hst.1.holds.2.2.2.2.2.2.2.2.2.1.length_le
    change st.XQ.length ≤ (planarCropBankXSub cc.hn cc.hr cc.rc cc.bRay).length at h
    rw [cc.hS_g_eq]; exact le_trans h (planarCropBankXSub_len_le cc)
  have hY_le : st.YQ.length ≤ (planarCropDet I).S_g.sites.length := by
    have h := hst.1.holds.2.2.2.2.2.2.2.2.2.2.1.length_le
    change st.YQ.length ≤ (planarCropBankYSub cc.hn cc.hr cc.rc cc.bRay).length at h
    rw [cc.hS_g_eq]; exact le_trans h (planarCropBankYSub_len_le cc)
  have hOV_le : (subOrigV (planarCropDet I).S_g.graph.n (markPred st.M_V)).length ≤
      (planarCropDet I).S_g.graph.n := by
    unfold subOrigV; exact (List.length_filter_le _ _).trans (by simp)
  have hOE_le : (maskOrigE (planarCropDet I).S_g.graph st.M_E).length ≤
      (planarCropDet I).S_g.graph.m := by
    unfold maskOrigE; exact (List.length_filter_le _ _).trans (by simp)
  exact ⟨hsf.hMZ_len, hsf.hMV_len, hsf.hME_len, hQ_le, hX_le, hY_le, hOV_le, hOE_le⟩

/-- Stage (b) (`lpRunRect`) space, allocation, and cost bounds. -/
public theorem lpRunMain_rect_bounds (C_strip : ℕ → ℕ) {I : Lemma107PlanarInput}
    {st : PlanarStripOut} {cc : PlanarCropCert I} {srem : ℕ}
    (hpre : I.Pre lemma107PlanarD)
    (hst : PlanarStripPost (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 srem) st)
    (hRle : st.R_st.encode.length ≤ lpRunStripSpace C_strip I) :
    let E := I.enc.length
    lpRunRectSpace I st ≤ lpRunMainRectAlloc I st ∧
    lpRunMainRectAlloc I st ≤ (12000 * C_strip I.p + 50004) * (E + 1) ∧
    lpRunRectCost I st ≤ (3000000 * C_strip I.p + 12500300) * (E + 1) := by
  obtain ⟨hE10, hnE, hgn, hgm, hng, hmg, hsL, _, htx, _, _, _, _, _, _, _, hKV, hKE, hSgEnc⟩ :=
    lpRunMain_crop_bounds I hpre
  obtain ⟨_, hStSp, _⟩ := lpRunMain_strip_bounds C_strip I hpre
  obtain ⟨hMZ, hMV, hME, hQle, hXle, hYle, _, _⟩ := lpRunMain_strip_out_lens hst
  have hSzLe : bandStripRectSize (lpRunRectInput I st) ≤ lpRunMainRectSz I st := by
    unfold bandStripRectSize lpRunRectInput lpRunRectStripPart lpRunMainRectSz
    dsimp only
    rw [hSgEnc, hKV, hKE, hMZ, hMV, hME]
    wr_omega
  have hSpLe : lpRunRectSpace I st ≤ lpRunMainRectAlloc I st := by
    unfold lpRunRectSpace bandStripRectSpace lpRunMainRectAlloc; wr_omega
  have hSzLin : lpRunMainRectSz I st ≤ (6 * C_strip I.p + 25) * (I.enc.length + 1) := by
    unfold lpRunMainRectSz; dsimp only
    have h1 : (6 * C_strip I.p + 25) * (I.enc.length + 1) =
        (6 * C_strip I.p + 10) * (I.enc.length + 1) + 15 * (I.enc.length + 1) := by ring
    wr_omega
  have hAllocLin : lpRunMainRectAlloc I st ≤ (12000 * C_strip I.p + 50004) * (I.enc.length + 1) := by
    unfold lpRunMainRectAlloc
    have hmul : 2000 * lpRunMainRectSz I st ≤ 2000 * ((6 * C_strip I.p + 25) * (I.enc.length + 1)) :=
      Nat.mul_le_mul_left 2000 hSzLin
    have h2 : (12000 * C_strip I.p + 50004) * (I.enc.length + 1) =
        2000 * ((6 * C_strip I.p + 25) * (I.enc.length + 1)) + 4 * (I.enc.length + 1) := by ring
    wr_omega
  have hCostLin : lpRunRectCost I st ≤ (3000000 * C_strip I.p + 12500300) * (I.enc.length + 1) := by
    unfold lpRunRectCost bandStripRectCost lpRunRectDescPermCost
    have hmul : 500000 * bandStripRectSize (lpRunRectInput I st) ≤
        500000 * ((6 * C_strip I.p + 25) * (I.enc.length + 1)) :=
      Nat.mul_le_mul_left 500000 (le_trans hSzLe hSzLin)
    have h3 : (3000000 * C_strip I.p + 12500300) * (I.enc.length + 1) =
        500000 * ((6 * C_strip I.p + 25) * (I.enc.length + 1)) + 300 * (I.enc.length + 1) := by ring
    wr_omega
  exact ⟨hSpLe, hAllocLin, hCostLin⟩

/-- Helper lemma extracting the Stage (c) refined-map and paste flag-count upper bounds without
unfolding `planarCropDet` or `planarRectDet`. -/
private lemma lpRunMain_ref_flag_bounds {I : Lemma107PlanarInput} {st : PlanarStripOut}
    {cc : PlanarCropCert I} {srem : ℕ}
    (hpre : I.Pre lemma107PlanarD)
    (hst : PlanarStripPost (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 srem) st) :
    let cr := planarCropDet I
    let rc2 := planarRectDet I cr st
    let rb := planarRefBandDet cr rc2
    let xP := lpRunRefBandPasteInputAt cr rc2 rb
    let flat1 := cr.Ω_g.length + rc2.inR.length + rc2.inL.length
    rb.inG1.length + rb.inG2.length ≤ cr.Ω_g.length ∧
    (lpRunRefBandSkelInputAt cr rc2 rb).flatL.length ≤ flat1 ∧
    (lpRunRefBandSkelInputAt cr rc2 rb).BF ≤ 24 + 4 * flat1 ∧
    rb.B.F ≤ 24 + 4 * flat1 ∧
    rb.M_A.F ≤ cr.M_out.F + 12 * cr.outerCells.length ∧
    rb.M_R.F ≤ rc2.M_rect.F + 12 * rc2.rectCells.length ∧
    xP.p1.1.F ≤ rb.M_A.F + rb.B.F ∧
    xP.M_ref.F ≤ xP.p1.1.F + rb.M_R.F := by
  have hrf := lpRunRefBandFacts_of_pre hpre ⟨cc, srem, hst⟩
  have hgap := hrf.hOmLenEq
  have hBF := hrf.hB_F
  have hMA : (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st)).M_A.F ≤
      (planarCropDet I).M_out.F + 12 * (planarCropDet I).outerCells.length :=
    lpRefBand_MA_F_le _ _
  have hMR : (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st)).M_R.F ≤
      (planarRectDet I (planarCropDet I) st).M_rect.F +
        12 * (planarRectDet I (planarCropDet I) st).rectCells.length :=
    lpRefBand_MR_F_le _ _
  have hP1 : (lpRunRefBandPasteInputAt (planarCropDet I)
        (planarRectDet I (planarCropDet I) st)
        (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st))).p1.1.F ≤
      (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st)).M_A.F +
        (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st)).B.F := by
    unfold lpRunRefBandPasteInputAt; dsimp only
    exact lcPasteNDet_F_le _ _ _ _
  have hMref : (lpRunRefBandPasteInputAt (planarCropDet I)
        (planarRectDet I (planarCropDet I) st)
        (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st))).M_ref.F ≤
      (lpRunRefBandPasteInputAt (planarCropDet I)
        (planarRectDet I (planarCropDet I) st)
        (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st))).p1.1.F +
      (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st)).M_R.F := by
    unfold LpRunRefBandPasteInput.M_ref lpRunRefBandPasteInputAt; dsimp only
    exact lcPasteNDet_F_le _ _ _ _
  have hflat := lpRefBand_skel_flatL (planarCropDet I) (planarRectDet I (planarCropDet I) st)
  have hSkBF : (lpRunRefBandSkelInputAt (planarCropDet I)
        (planarRectDet I (planarCropDet I) st)
        (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st))).BF =
      24 + 4 * (lpRunRefBandSkelInputAt (planarCropDet I)
        (planarRectDet I (planarCropDet I) st)
        (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st))).flatL.length :=
    rfl
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, hMA, hMR, hP1, hMref⟩

/-- Stage (c) (`lpRunRefBand`) space, allocation, and cost bounds. -/
public theorem lpRunMain_ref_bounds (C_strip : ℕ → ℕ) {I : Lemma107PlanarInput}
    {st : PlanarStripOut} {cc : PlanarCropCert I} {srem : ℕ}
    (hpre : I.Pre lemma107PlanarD)
    (hst : PlanarStripPost (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 srem) st)
    (hRle : st.R_st.encode.length ≤ lpRunStripSpace C_strip I)
    (hRectCard : lpRectTabsCard I st ≤ lpRunRectSpace I st) :
    let E := I.enc.length
    lpRunRefBandSpace I st ≤ lpRunMainRefAlloc I st ∧
    lpRunMainRefAlloc I st ≤ (3960000 * C_strip I.p + 16502100) * (E + 1) ∧
    lpRunRefBandCost I st ≤ (540000000 * C_strip I.p + 2250300000) * (E + 1) := by
  obtain ⟨hE10, _, hgn, hgm, _, _, _, hΩ, _, _, _, hMout, hnA, haPF, haVF, haEF, _, _, _⟩ :=
    lpRunMain_crop_bounds I hpre
  obtain ⟨hRectSp, hRectAlloc, _⟩ := lpRunMain_rect_bounds C_strip hpre hst hRle
  obtain ⟨hG12, hflat, hSkBF, hBF, hMA, hMR, hP1, hMref⟩ := lpRunMain_ref_flag_bounds hpre hst
  wr_set cr := planarCropDet I
  wr_set rc2 := planarRectDet I cr st
  wr_set rb := planarRefBandDet cr rc2
  wr_set xP := lpRunRefBandPasteInputAt cr rc2 rb
  wr_set xS := lpRunRefBandSkelInputAt cr rc2 rb
  have hxP_MA : xP.M_A.F = rb.M_A.F := rfl
  have hxP_B : xP.B.F = rb.B.F := rfl
  have hxP_MR : xP.M_R.F = rb.M_R.F := rfl
  have hxS_om : xS.Ω.length = cr.Ω_g.length := rfl
  have hxS_g1 : xS.inG1.length = rb.inG1.length := congrArg List.length (lpRefBand_skel_inG1 cr rc2)
  have hxS_g2 : xS.inG2.length = rb.inG2.length := congrArg List.length (lpRefBand_skel_inG2 cr rc2)
  have hCardLe : lpRectTabsCard I st ≤ lpRunMainRectAlloc I st := le_trans hRectCard hRectSp
  have hRsum : rc2.M_rect.F + rc2.rectCells.length +
      (rc2.rectCells.map Cell.ports).flatten.length +
      (rc2.rectCells.map Cell.verts).flatten.length +
      (rc2.rectCells.map Cell.edges).flatten.length +
      rc2.inR.length + rc2.inL.length ≤ lpRunMainRectAlloc I st := by
    have hC : 38 + rc2.Zl.length + rc2.zMask.length + rc2.selAll.length +
        (Transaction.mk rc2.rails_S).encode.length +
        rc2.M_rect.F + rc2.M_rect.F + rc2.M_rect.F + rc2.M_rect.F +
        rc2.rectCells.length + rc2.rectCells.length +
        (rc2.rectCells.map Cell.ports).flatten.length + (rc2.rectCells.length + 1) +
        (rc2.rectCells.map Cell.verts).flatten.length + (rc2.rectCells.length + 1) +
        (rc2.rectCells.map Cell.edges).flatten.length + (rc2.rectCells.length + 1) +
        rc2.rectVMask.length + rc2.rectEMask.length +
        rc2.inX.length + rc2.inR.length + rc2.inY.length + rc2.inL.length ≤
        lpRunMainRectAlloc I st := hCardLe
    wr_omega
  have hRefDef : lpRunMainRefAlloc I st =
      200 + 2 * I.S.graph.n + 2 * I.S.graph.m +
      27 * (cr.M_out.F + 12 * cr.outerCells.length) +
      20 * (rc2.M_rect.F + 12 * rc2.rectCells.length) +
      26 * (24 + 4 * (cr.Ω_g.length + rc2.inR.length + rc2.inL.length)) +
      83 * (cr.outerCells.length + rc2.rectCells.length) +
      2 * cr.Ω_g.length + (cr.Ω_g.length + rc2.inR.length + rc2.inL.length) +
      ((cr.outerCells.map Cell.ports).flatten.length +
        (cr.outerCells.map Cell.verts).flatten.length +
        (cr.outerCells.map Cell.edges).flatten.length) +
      ((rc2.rectCells.map Cell.ports).flatten.length +
        (rc2.rectCells.map Cell.verts).flatten.length +
        (rc2.rectCells.map Cell.edges).flatten.length) := rfl
  have hSp : lpRunRefBandSpace I st ≤ lpRunMainRefAlloc I st := by
    have hSp1 : lpRunRefBandSpace I st =
        28 + (19 + bandRefineMapSpace ⟨I.S.graph, cr.M_out, cr.outerCells⟩ +
          bandRefineMapSpace ⟨I.S.graph, rc2.M_rect, rc2.rectCells⟩ +
          lpRunRefBandSkelSpace xS + lpRunRefBandPasteSpace xP) +
        lpRunRefBandSpaceB cr rc2 := rfl
    rw [hSp1, hRefDef]
    unfold bandRefineMapSpace lpRunRefBandSkelSpace lpRunRefBandPasteSpace lpRunRefBandSpaceB
    dsimp only
    rw [hxP_MA, hxP_B, hxP_MR, hxS_om, hxS_g1, hxS_g2]
    wr_omega
  have hRefAlloc : lpRunMainRefAlloc I st ≤ (3960000 * C_strip I.p + 16502100) * (I.enc.length + 1) := by
    have hA : lpRunMainRefAlloc I st ≤ 330 * lpRunMainRectAlloc I st + 700 * (I.enc.length + 1) := by
      rw [hRefDef]; wr_omega
    have hm := Nat.mul_le_mul_left 330 hRectAlloc
    have heq : 330 * ((12000 * C_strip I.p + 50004) * (I.enc.length + 1)) +
        700 * (I.enc.length + 1) =
        (3960000 * C_strip I.p + 16502020) * (I.enc.length + 1) := by ring
    have heq2 : (3960000 * C_strip I.p + 16502100) * (I.enc.length + 1) =
        (3960000 * C_strip I.p + 16502020) * (I.enc.length + 1) + 80 * (I.enc.length + 1) := by ring
    calc lpRunMainRefAlloc I st ≤ 330 * lpRunMainRectAlloc I st + 700 * (I.enc.length + 1) := hA
      _ ≤ 330 * ((12000 * C_strip I.p + 50004) * (I.enc.length + 1)) +
            700 * (I.enc.length + 1) := Nat.add_le_add_right hm _
      _ = (3960000 * C_strip I.p + 16502020) * (I.enc.length + 1) := heq
      _ ≤ (3960000 * C_strip I.p + 16502100) * (I.enc.length + 1) := by
          rw [heq2]; exact Nat.le_add_right _ _
  have hRefCost : lpRunRefBandCost I st ≤ (540000000 * C_strip I.p + 2250300000) * (I.enc.length + 1) := by
    have hC1 : lpRunRefBandCost I st ≤ 45000 * lpRunMainRectAlloc I st + 106000 * (I.enc.length + 1) := by
      have hFlagSum : rb.M_A.F + rb.B.F + rb.M_R.F + xP.p1.1.F + xP.M_ref.F ≤
          24 * lpRunMainRectAlloc I st + 51 * I.enc.length + 72 := by wr_omega
      have hA1 : lpRunRefBandA1Cost I.S.graph cr rc2 ≤
          4000 * lpRunMainRectAlloc I st + 6000 * (I.enc.length + 1) := by
        unfold lpRunRefBandA1Cost lpRunRefBandRefAnnCost lpRunRefBandRefRectCost bandRefineMapCost
        dsimp only; wr_omega
      have hA2a : lpRunRefBandA2aCost cr rc2 rb ≤
          1200 * lpRunMainRectAlloc I st + 3000 * (I.enc.length + 1) := by
        unfold lpRunRefBandA2aCost lpRunRefBandCallSkelCost lpRunRefBandSkelCost
        change 600 * xS.Ω.length + 1200 * xS.flatL.length + 8200 + 200 + 60 ≤ _
        rw [hxS_om]; wr_omega
      have hA2b : lpRunRefBandA2bCost xP ≤
          38400 * lpRunMainRectAlloc I st + 93000 * (I.enc.length + 1) := by
        unfold lpRunRefBandA2bCost lpRunRefBandCallPasteCost lpRunRefBandPasteCost
        rw [hxP_MA, hxP_B, hxP_MR]; wr_omega
      have hB1 : lpRunRefBandB1Cost cr rc2 ≤
          200 * lpRunMainRectAlloc I st + 1000 * (I.enc.length + 1) := by
        unfold lpRunRefBandB1Cost lpRunRefBandWriteDescCost lpRunRefBandConcatCsrCost
        simp only [List.length_map]; wr_omega
      have hB2 : lpRunRefBandB2Cost cr rc2 ≤
          950 * lpRunMainRectAlloc I st + 2000 * (I.enc.length + 1) := by
        unfold lpRunRefBandB2Cost lpRunRefBandFinishMetaCost lpRunRefBandSurfMetaCost; wr_omega
      have hTot : lpRunRefBandCost I st =
          lpRunRefBandA1Cost I.S.graph cr rc2 + lpRunRefBandA2aCost cr rc2 rb +
          lpRunRefBandA2bCost xP + 80 + (lpRunRefBandB1Cost cr rc2 + lpRunRefBandB2Cost cr rc2 + 60) + 60 := rfl
      rw [hTot]; wr_omega
    have hm := Nat.mul_le_mul_left 45000 hRectAlloc
    have heq : 45000 * ((12000 * C_strip I.p + 50004) * (I.enc.length + 1)) +
        106000 * (I.enc.length + 1) =
        (540000000 * C_strip I.p + 2250286000) * (I.enc.length + 1) := by ring
    have heq2 : (540000000 * C_strip I.p + 2250300000) * (I.enc.length + 1) =
        (540000000 * C_strip I.p + 2250286000) * (I.enc.length + 1) +
          14000 * (I.enc.length + 1) := by ring
    calc lpRunRefBandCost I st ≤ 45000 * lpRunMainRectAlloc I st + 106000 * (I.enc.length + 1) := hC1
      _ ≤ 45000 * ((12000 * C_strip I.p + 50004) * (I.enc.length + 1)) +
            106000 * (I.enc.length + 1) := Nat.add_le_add_right hm _
      _ = (540000000 * C_strip I.p + 2250286000) * (I.enc.length + 1) := heq
      _ ≤ (540000000 * C_strip I.p + 2250300000) * (I.enc.length + 1) := by
          rw [heq2]; exact Nat.le_add_right _ _
  exact ⟨hSp, hRefAlloc, hRefCost⟩

private lemma lpRect_railsS_len_aux (I : Lemma107PlanarInput) (st : PlanarStripOut) :
    (planarRectDet I (planarCropDet I) st).rails_S.length = 8 * I.n := by
  unfold planarRectDet; simp

/-- Stage (d) (`lpRunCycles`) linear space and cost bounds. -/
public theorem lpRunMain_cyc_bounds (C_strip : ℕ → ℕ) {I : Lemma107PlanarInput}
    {st : PlanarStripOut} {surfCh : List ℕ} {cc : PlanarCropCert I} {srem : ℕ}
    (hpre : I.Pre lemma107PlanarD)
    (hst : PlanarStripPost (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 srem) st)
    (hRle : st.R_st.encode.length ≤ lpRunStripSpace C_strip I)
    (hRectCard : lpRectTabsCard I st ≤ lpRunRectSpace I st)
    (hRefCard : lpRefBandTabsCard I st surfCh ≤ lpRunRefBandSpace I st) :
    let E := I.enc.length
    lpRunCyclesSpace I st ≤
      ((3 * I.n + 2) * (400000 * C_strip I.p + 1660000) + 15) * (E + 1) ∧
    lpRunCyclesCost I st ≤
      ((3 * I.n + 2) * (75000000 * C_strip I.p + 320000000) +
        520000000 * C_strip I.p + 2150000000) * (E + 1) := by
  obtain ⟨hE10, hnE, hgn, hgm, _⟩ := lpRunMain_crop_bounds I hpre
  obtain ⟨hRectSp, hRectAlloc, _⟩ := lpRunMain_rect_bounds C_strip hpre hst hRle
  obtain ⟨hRefSp, hRefAlloc, _⟩ := lpRunMain_ref_bounds C_strip hpre hst hRle hRectCard
  have hCardR : lpRectTabsCard I st ≤ lpRunMainRectAlloc I st := le_trans hRectCard hRectSp
  have hCardRb : lpRefBandTabsCard I st surfCh ≤ lpRunMainRefAlloc I st := le_trans hRefCard hRefSp
  have hRailsLen : (planarRectDet I (planarCropDet I) st).rails_S.length = 8 * I.n :=
    lpRect_railsS_len_aux I st
  have hTxLe : (Transaction.mk (planarRectDet I (planarCropDet I) st).rails_S).encode.length ≤
      lpRunMainRectAlloc I st := by
    unfold lpRectTabsCard at hCardR; dsimp only at hCardR; wr_omega
  have hCapLe : lpRunCyclesCap I st ≤ (12000 * C_strip I.p + 50010) * (I.enc.length + 1) := by
    unfold lpRunCyclesCap
    have heq : (12000 * C_strip I.p + 50010) * (I.enc.length + 1) =
        (12000 * C_strip I.p + 50004) * (I.enc.length + 1) + 6 * (I.enc.length + 1) := by ring
    wr_omega
  have hSp : lpRunCyclesSpace I st ≤
      ((3 * I.n + 2) * (400000 * C_strip I.p + 1660000) + 15) * (I.enc.length + 1) := by
    unfold lpRunCyclesSpace
    have hmul : (3 * I.n + 2) * (33 * lpRunCyclesCap I st + 6) ≤
        (3 * I.n + 2) * ((400000 * C_strip I.p + 1660000) * (I.enc.length + 1)) := by
      apply Nat.mul_le_mul_left
      have hm := Nat.mul_le_mul_left 33 hCapLe
      have heq : (400000 * C_strip I.p + 1660000) * (I.enc.length + 1) =
          33 * ((12000 * C_strip I.p + 50010) * (I.enc.length + 1)) +
            (4000 * C_strip I.p + 9670) * (I.enc.length + 1) := by ring
      have hge6 : 6 ≤ (4000 * C_strip I.p + 9670) * (I.enc.length + 1) := by
        calc 6 ≤ 9670 * 1 := by wr_omega
          _ ≤ (4000 * C_strip I.p + 9670) * (I.enc.length + 1) :=
            Nat.mul_le_mul (by wr_omega) (by wr_omega)
      wr_omega
    have h1 : 6 * ((3 * I.n + 2) * lpRunCyclesCap I st + (3 * I.n + 2) + 1) +
        (3 * I.n + 2) * (27 * lpRunCyclesCap I st) =
        (3 * I.n + 2) * (33 * lpRunCyclesCap I st + 6) + 6 := by ring
    have h2 : ((3 * I.n + 2) * (400000 * C_strip I.p + 1660000) + 15) * (I.enc.length + 1) =
        (3 * I.n + 2) * ((400000 * C_strip I.p + 1660000) * (I.enc.length + 1)) +
          15 * (I.enc.length + 1) := by ring
    wr_omega
  have hCo : lpRunCyclesCost I st ≤
      ((3 * I.n + 2) * (75000000 * C_strip I.p + 320000000) +
        520000000 * C_strip I.p + 2150000000) * (I.enc.length + 1) := by
    have hRbSum :
        let rb := planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st)
        rb.M_ref.F + rb.surfCells.length + (rb.surfCells.map Cell.edges).flatten.length ≤
          lpRunMainRefAlloc I st := by
      unfold lpRefBandTabsCard at hCardRb; dsimp only at hCardRb; wr_omega
    have hRbLin :
        let rb := planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st)
        60 * rb.M_ref.F + 70 * (rb.surfCells.map Cell.edges).flatten.length + 130 * rb.surfCells.length ≤
          130 * lpRunMainRefAlloc I st := by
      dsimp only at hRbSum ⊢; wr_omega
    have hmul1 : 130 * lpRunMainRefAlloc I st ≤
        (514800000 * C_strip I.p + 2145273000) * (I.enc.length + 1) := by
      have hm := Nat.mul_le_mul_left 130 hRefAlloc
      have heq : 130 * ((3960000 * C_strip I.p + 16502100) * (I.enc.length + 1)) =
          (514800000 * C_strip I.p + 2145273000) * (I.enc.length + 1) := by ring
      rwa [heq] at hm
    have hmul2 : (3 * I.n + 2) * (6200 * lpRunCyclesCap I st + 5000) ≤
        (3 * I.n + 2) * ((75000000 * C_strip I.p + 320000000) * (I.enc.length + 1)) := by
      apply Nat.mul_le_mul_left
      have hm := Nat.mul_le_mul_left 6200 hCapLe
      have heq : (75000000 * C_strip I.p + 320000000) * (I.enc.length + 1) =
          6200 * ((12000 * C_strip I.p + 50010) * (I.enc.length + 1)) +
            (600000 * C_strip I.p + 9938000) * (I.enc.length + 1) := by ring
      have hge5k : 5000 ≤ (600000 * C_strip I.p + 9938000) * (I.enc.length + 1) := by
        calc 5000 ≤ 9938000 * 1 := by wr_omega
          _ ≤ (600000 * C_strip I.p + 9938000) * (I.enc.length + 1) :=
            Nat.mul_le_mul (by wr_omega) (by wr_omega)
      wr_omega
    have hge800 : 80 * (8 * I.n) + 1500 ≤
        (5200000 * C_strip I.p + 4727000) * (I.enc.length + 1) := by
      have h1 : 80 * (8 * I.n) + 1500 ≤ 4727000 * (I.enc.length + 1) := by wr_omega
      exact le_trans h1 (Nat.mul_le_mul_right _ (by wr_omega))
    have h3 : ((3 * I.n + 2) * (75000000 * C_strip I.p + 320000000) +
          520000000 * C_strip I.p + 2150000000) * (I.enc.length + 1) =
        (3 * I.n + 2) * ((75000000 * C_strip I.p + 320000000) * (I.enc.length + 1)) +
          (514800000 * C_strip I.p + 2145273000) * (I.enc.length + 1) +
          (5200000 * C_strip I.p + 4727000) * (I.enc.length + 1) := by ring
    unfold lpRunCyclesCost
    dsimp only at hRbLin ⊢
    rw [hRailsLen]
    calc _ ≤ 130 * lpRunMainRefAlloc I st + (80 * (8 * I.n) + 1500) +
          (3 * I.n + 2) * (6200 * lpRunCyclesCap I st + 5000) := by wr_omega
      _ ≤ _ := by wr_omega
  exact ⟨hSp, hCo⟩

/-- Total space and total runtime of all 7 stages fit within
`planarPictureCost (bandPlanarPictureRunC C_crop C_strip C_sh) I`. -/
public theorem lpRunMain_total_bounds (C_crop : ℕ × ℕ → ℕ) (C_strip : ℕ → ℕ)
    (C_sh : ℕ × ℕ → ℕ) {I : Lemma107PlanarInput} {st : PlanarStripOut}
    {surfCh : List ℕ} {cc : PlanarCropCert I} {srem : ℕ}
    (hpre : I.Pre lemma107PlanarD)
    (hst : PlanarStripPost (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 srem) st)
    (hRle : st.R_st.encode.length ≤ lpRunStripSpace C_strip I)
    (hRectCard : lpRectTabsCard I st ≤ lpRunRectSpace I st)
    (hRefCard : lpRefBandTabsCard I st surfCh ≤ lpRunRefBandSpace I st) :
    let tot := planarPictureCost (bandPlanarPictureRunC C_crop C_strip C_sh) I
    1 + planarPictureCost C_crop I + lpRunStripSpace C_strip I +
      lpRunMainRectAlloc I st + lpRunMainRefAlloc I st + lpRunCyclesSpace I st +
      planarPictureCost C_sh I + lpRunPackMainSpace I st ≤ tot ∧
    planarPictureCost C_crop I + lpRunStripCost C_strip I +
      lpRunRectCost I st + lpRunRefBandCost I st + lpRunCyclesCost I st +
      planarPictureCost C_sh I + lpRunPackMainCost I st + 10000 ≤ tot := by
  obtain ⟨hE10, _⟩ := lpRunMain_crop_bounds I hpre
  obtain ⟨_, hStSp, hStCo⟩ := lpRunMain_strip_bounds C_strip I hpre
  obtain ⟨_, hRcAl, hRcCo⟩ := lpRunMain_rect_bounds C_strip hpre hst hRle
  obtain ⟨hRefSp, hRfAl, hRfCo⟩ := lpRunMain_ref_bounds C_strip hpre hst hRle hRectCard
  obtain ⟨hCySp, hCyCo⟩ := lpRunMain_cyc_bounds C_strip hpre hst hRle hRectCard hRefCard
  have hRefCardC : lpRefBandTabsCard I st surfCh ≤ planarPictureCost (lpRunMainRefC C_strip) I := by
    unfold planarPictureCost lpRunMainRefC; dsimp only
    exact (hRefCard.trans hRefSp).trans hRfAl
  obtain ⟨hPkSp, hPkCo⟩ :=
    lpRunPackMain_budget_le_planarPictureCost surfCh hpre ⟨cc, srem, hst⟩ hRefCardC
  unfold planarPictureCost at hPkSp hPkCo ⊢
  unfold bandPlanarPictureRunC
  change lpRunPackMainSpace I st ≤ lpRunMainPackC C_strip (I.p, I.n) * (I.enc.length + 1) at hPkSp
  change lpRunPackMainCost I st ≤ lpRunMainPackC C_strip (I.p, I.n) * (I.enc.length + 1) at hPkCo
  dsimp only
  have h1 : (C_crop (I.p, I.n) + C_sh (I.p, I.n) + lpRunMainPackC C_strip (I.p, I.n) +
        (3 * I.n + 2) * (80000000 * C_strip I.p + 350000000) +
        1100000000 * C_strip I.p + 5000000000) * (I.enc.length + 1) =
      C_crop (I.p, I.n) * (I.enc.length + 1) +
      C_sh (I.p, I.n) * (I.enc.length + 1) +
      lpRunMainPackC C_strip (I.p, I.n) * (I.enc.length + 1) +
      ((3 * I.n + 2) * (400000 * C_strip I.p + 1660000) + 15) * (I.enc.length + 1) +
      (6 * C_strip I.p + 10) * (I.enc.length + 1) +
      (12000 * C_strip I.p + 50004) * (I.enc.length + 1) +
      (3960000 * C_strip I.p + 16502100) * (I.enc.length + 1) +
      ((3 * I.n + 2) * (79600000 * C_strip I.p + 348340000) +
        1096027994 * C_strip I.p + 4983447871) * (I.enc.length + 1) := by ring
  have h2 : (C_crop (I.p, I.n) + C_sh (I.p, I.n) + lpRunMainPackC C_strip (I.p, I.n) +
        (3 * I.n + 2) * (80000000 * C_strip I.p + 350000000) +
        1100000000 * C_strip I.p + 5000000000) * (I.enc.length + 1) =
      C_crop (I.p, I.n) * (I.enc.length + 1) +
      C_sh (I.p, I.n) * (I.enc.length + 1) +
      lpRunMainPackC C_strip (I.p, I.n) * (I.enc.length + 1) +
      (6 * C_strip I.p + 50) * (I.enc.length + 1) +
      (3000000 * C_strip I.p + 12500300) * (I.enc.length + 1) +
      (540000000 * C_strip I.p + 2250300000) * (I.enc.length + 1) +
      ((3 * I.n + 2) * (75000000 * C_strip I.p + 320000000) +
        520000000 * C_strip I.p + 2150000000) * (I.enc.length + 1) +
      ((3 * I.n + 2) * (5000000 * C_strip I.p + 30000000) +
        36999994 * C_strip I.p + 587199650) * (I.enc.length + 1) := by ring
  have hge1 : 1 ≤ ((3 * I.n + 2) * (79600000 * C_strip I.p + 348340000) +
      1096027994 * C_strip I.p + 4983447871) * (I.enc.length + 1) :=
    le_trans (by wr_omega : 1 ≤ 4983447871 * 1) (Nat.mul_le_mul (by wr_omega) (by wr_omega))
  have hge10k : 10000 ≤ ((3 * I.n + 2) * (5000000 * C_strip I.p + 30000000) +
      36999994 * C_strip I.p + 587199650) * (I.enc.length + 1) :=
    le_trans (by wr_omega : 10000 ≤ 587199650 * 1) (Nat.mul_le_mul (by wr_omega) (by wr_omega))
  constructor <;> wr_omega

end PlanarSizeBounds

/-! ## 5. Reclaiming Work Memory into `lemma107PlanarRunSpec` -/

/-- Upgrade any `Meets` proof for `lemma107PlanarRunGcSpec w c` (dropping work memory into
`Assn.gc`) to `lemma107PlanarRunSpec w c` (returning the two `Assn.block`s around `outPtr`). -/
public theorem bandPlanarPictureRun_reclaim {w : ℕ} {c : ℕ × ℕ → ℕ} {p : Program} {fn : ℕ}
    (hGc : Meets w p fn (lemma107PlanarRunGcSpec w c)) :
    Meets w p fn (lemma107PlanarRunSpec w c) := by
  have hRec := surf_meets_reclaim hGc (Q := lpRunPostCore c) (D := fun _ _ v z => lpRunReclaimGap z v)
    (fun _ _ _ => le_rfl)
    (fun x args h cr hpre v z h' c' hq => by
      rcases x with ⟨I, rem⟩
      dsimp only [lemma107PlanarRunGcSpec, lemma107PlanarRunSpec] at hpre
      obtain ⟨inPtr0, hpre⟩ := (Assn.iSup_apply _ _ _).mp hpre
      obtain ⟨hp0, hX⟩ := (Assn.iSup_apply _ _ _).mp hpre
      obtain ⟨h1, _hB, c1, _cB, -, rfl, -, hX1, -⟩ := hX
      obtain ⟨h2, hfr, c2, cfr, hd2, rfl, -, hX2, hfrL⟩ := hX1
      obtain ⟨hφ, hinL⟩ := Assn.pure_mul_apply.mp hX2
      simp only [lpRunPostCore] at hq
      have hq' : (⌜args = [I.p, I.n, I.c, I.r, z.inPtr, I.enc.length, z.hp] ∧
          z.hp + 2 ≤ z.outPtr ∧ z.outPtr + z.out.length ≤ v ∧
          v ≤ z.hp + planarPictureCost c I ∧
          lemma107PlanarRunPost I z.out⌝ *
        (Assn.list z.inPtr I.enc * Assn.list z.hp [z.outPtr, z.out.length] *
          Assn.list z.outPtr z.out * Assn.free v rem)) h' c' := by
        simpa only [mul_assoc] using hq
      obtain ⟨hψ, hrest⟩ := Assn.pure_mul_apply.mp hq'
      have e := hφ.1.symm.trans hψ.1
      simp only [List.cons.injEq, and_true, true_and] at e
      obtain ⟨ein, ehp⟩ := e
      obtain ⟨-, hout1, hout2, hvC, -⟩ := hψ
      have ofr := owns_list hp0 (List.replicate (planarPictureCost c I + rem) 0) hfr cfr hfrL
      have oin := owns_list inPtr0 I.enc h2 c2 hinL
      simp only [List.length_replicate] at ofr
      have hsub : lpRunReclaimGap z v ⊆ Set.Ico hp0 (hp0 + (planarPictureCost c I + rem)) := by
        intro b hb
        simp only [lpRunReclaimGap, Set.mem_union, Set.mem_Ico] at hb
        simp only [Set.mem_Ico]; wr_omega
      have dIn : Disjoint (lpRunReclaimGap z v) (Set.Ico z.inPtr (z.inPtr + I.enc.length)) := by
        rw [← ein]
        refine Set.disjoint_left.mpr fun b hb hb' => ?_
        rcases hd2 b with hn | hn
        · exact oin b hb' hn
        · exact ofr b (hsub hb) hn
      have dHp : Disjoint (lpRunReclaimGap z v) (Set.Ico z.hp (z.hp + [z.outPtr, z.out.length].length)) := by
        refine Set.disjoint_left.mpr fun b hb hb' => ?_
        simp only [lpRunReclaimGap, Set.mem_union, Set.mem_Ico, List.length_cons, List.length_nil] at hb hb'
        wr_omega
      have dOut : Disjoint (lpRunReclaimGap z v) (Set.Ico z.outPtr (z.outPtr + z.out.length)) := by
        refine Set.disjoint_left.mpr fun b hb hb' => ?_
        simp only [lpRunReclaimGap, Set.mem_union, Set.mem_Ico] at hb hb'; wr_omega
      have dFree : Disjoint (lpRunReclaimGap z v) (Set.Ico v (v + (List.replicate rem 0).length)) := by
        refine Set.disjoint_left.mpr fun b hb hb' => ?_
        simp only [lpRunReclaimGap, Set.mem_union, Set.mem_Ico] at hb hb'; wr_omega
      have av := Avoids.mul (Avoids.mul (Avoids.mul
        (avoids_list _ _ dIn) (avoids_list _ _ dHp)) (avoids_list _ _ dOut))
        (avoids_list v (List.replicate rem 0) dFree)
      intro b hb
      exact ⟨lcUnion_ne_none_left (lcUnion_ne_none_right (ofr b (hsub hb))), av h' c' hrest b hb⟩)
  obtain ⟨body, hb, ht⟩ := hRec
  refine ⟨body, hb, fun x args => (ht x args).mono_post fun o _ => ?_⟩
  rcases x with ⟨I, rem⟩
  refine iSup_le fun z => ?_
  dsimp only [lpRunPostCore, lpRunReclaimGap, lemma107PlanarRunSpec]
  have hAssoc : ⌜args = [I.p, I.n, I.c, I.r, z.inPtr, I.enc.length, z.hp] ∧
      z.hp + 2 ≤ z.outPtr ∧ z.outPtr + z.out.length ≤ o.value ∧
      o.value ≤ z.hp + planarPictureCost c I ∧
      lemma107PlanarRunPost I z.out⌝ *
    Assn.list z.inPtr I.enc * Assn.list z.hp [z.outPtr, z.out.length] *
    Assn.list z.outPtr z.out * Assn.free o.value rem *
    (⨆ m, Assn.cells (Set.Ico (z.hp + 2) z.outPtr ∪ Set.Ico (z.outPtr + z.out.length) o.value) m) =
    ⌜args = [I.p, I.n, I.c, I.r, z.inPtr, I.enc.length, z.hp] ∧
      z.hp + 2 ≤ z.outPtr ∧ z.outPtr + z.out.length ≤ o.value ∧
      o.value ≤ z.hp + planarPictureCost c I ∧
      lemma107PlanarRunPost I z.out⌝ *
    ((Assn.list z.inPtr I.enc * Assn.list z.hp [z.outPtr, z.out.length] *
      Assn.list z.outPtr z.out * Assn.free o.value rem) *
      (⨆ m, Assn.cells (Set.Ico (z.hp + 2) z.outPtr ∪ Set.Ico (z.outPtr + z.out.length) o.value) m)) := by
    ac_rfl
  rw [hAssoc, Assn.pure_mul_le]
  rintro ⟨hargs, hout1, hout2, hvC, hpost⟩
  refine le_trans (Assn.mul_le_mul_of_le le_rfl (surf_cells_two_blocks (by wr_omega))) ?_
  simp only [Assn.list_cons, Assn.list_nil, mul_one]
  refine le_iSup_of_le z.inPtr (le_iSup_of_le z.hp (le_iSup_of_le z.outPtr (le_iSup_of_le z.out ?_)))
  refine le_trans
    (Assn.le_pure_mul (And.intro hargs (And.intro hout1 (And.intro hout2 (And.intro hvC hpost)))) le_rfl)
    (le_of_eq (by ac_rfl))

end MinorDecomp
