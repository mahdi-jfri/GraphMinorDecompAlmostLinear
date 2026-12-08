module

public import MinorDecomp.Nest.L107ChildPrepInner
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# W2 Single Inner-Mask Row Builder (`L107ChildPrepInner2`)

Verified deterministic Word-RAM procedure `l107BuildOneInnerMask` that computes one inner-graph edge
mask row `l107ChildInnerMask B m q hmq E_ctr eList i` for a single child cycle `i : Fin q` in time
`O(B.M.F + ∑ |B.cells[k].encode| + eList.length + 1)`, using `4 * B.M.F` words of reusable zeroed
scratch (`pWork`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep
open scoped Classical

/-! ## 0. Separation-logic helpers for `Assn.tank` and `Assn.block` -/

private lemma l107p_pull_free_to_tank {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {a n : ℕ} {Hs Hs' : List Assn}
    (hperm : Hs.Perm (Assn.free a n :: Hs'))
    {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : SE w p names l (c - (n : ℤ)) (Assn.tank a n :: Hs') s Q) :
    SE w p names l c Hs s Q := by
  unfold SE at h ⊢
  have hprod : Hs.prod = Assn.free a n * Hs'.prod := by
    rw [hperm.prod_eq, List.prod_cons]
  have heq : (fun ρ => ⌜ρ = argRegs l⌝ * $ c * Hs.prod) =
      (fun ρ => ⌜ρ = argRegs l⌝ * $ (c - (n : ℤ)) * (Assn.tank a n :: Hs').prod) := by
    funext ρ
    rw [hprod, List.prod_cons, Assn.tank]
    have hcr : $ c = $ (c - (n : ℤ)) * $ (n : ℤ) := by
      rw [← Assn.credits_add]; congr 1; wr_omega
    rw [hcr]
    ac_rfl
  rw [heq]
  exact h

private lemma l107p_merge_work_block (pWork F : ℕ) (xs onC side : List ℕ)
    (hx_le : xs.length ≤ F) (honC : onC.length = F) (hside : side.length = F) :
    Assn.list pWork xs * Assn.free (pWork + xs.length) (F - xs.length) *
      Assn.list (pWork + F) onC * Assn.list (pWork + 2 * F) side *
      Assn.block (pWork + 2 * F + F) F ≤ Assn.block pWork (4 * F) := by
  have h1 : Assn.list pWork xs * Assn.free (pWork + xs.length) (F - xs.length) ≤
      Assn.block pWork F := by
      calc Assn.list pWork xs * Assn.free (pWork + xs.length) (F - xs.length)
          ≤ Assn.block pWork xs.length * Assn.block (pWork + xs.length) (F - xs.length) :=
            Assn.mul_le_mul_of_le (Assn.list_le_block rfl) (Assn.free_le_block _ _)
        _ = Assn.block pWork (xs.length + (F - xs.length)) := (Assn.block_add _ _ _).symm
        _ = Assn.block pWork F := by congr 1; wr_omega
  have h2 : Assn.list (pWork + F) onC ≤ Assn.block (pWork + F) F := Assn.list_le_block honC
  have h3 : Assn.list (pWork + 2 * F) side ≤ Assn.block (pWork + 2 * F) F := Assn.list_le_block hside
  calc Assn.list pWork xs * Assn.free (pWork + xs.length) (F - xs.length) *
        Assn.list (pWork + F) onC * Assn.list (pWork + 2 * F) side *
        Assn.block (pWork + 2 * F + F) F
      ≤ Assn.block pWork F * Assn.block (pWork + F) F * Assn.block (pWork + 2 * F) F *
        Assn.block (pWork + 2 * F + F) F := by
          exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h1 h2) h3) le_rfl
    _ = Assn.block pWork (4 * F) := by
          rw [show (4 * F : ℕ) = F + F + F + F by wr_omega,
            Assn.block_add, Assn.block_add, Assn.block_add]
          simp only [show pWork + (F + F) = pWork + 2 * F by wr_omega,
            show pWork + (F + F + F) = pWork + 2 * F + F by wr_omega]

/-! ## 1. `l107BuildOneInnerMask` -/

@[expose] public section

/-- Build one inner-mask row `l107ChildInnerMask B m q hmq E_ctr eList i` at `rowP`, using
`4 * B.M.F` words of reusable zeroed scratch at `pWork`. -/
wram_def l107BuildOneInnerMask (copySliceP markCycP sideScanP initRowP scanRowP zeroP : ℕ)
    (m, i, sphP, pT0, pT1, pT2, pWork, survKsP, nSurv, eCtrMaskP, eListP, eListLen, eInvP, rowP) {
  p0 := mem[sphP + 1]
  F := mem[sphP + p0]
  p1 := mem[sphP + 2]
  fOpen := mem[sphP + p1]
  nc := mem[sphP + (p1 + 2)]
  numParts := mem[sphP]
  numLvls := (numParts - 3 - 2 * nc) / 3
  gPart := 3 + 2 * nc + 2 * numLvls + m + i
  gStart := mem[sphP + (gPart + 1)]
  gEnd := mem[sphP + (gPart + 2)]
  gLen := gEnd - gStart
  pOnC := pWork + F
  pScan := pOnC + F
  t1 := copySliceP(sphP, gStart, pWork, gLen)
  t2 := markCycP(pT0, pT2, pWork, gLen, pOnC)
  t3 := sideScanP(pT0, pT1, pT2, pOnC, F, fOpen, pScan)
  t4 := initRowP(eCtrMaskP, eListP, eListLen, rowP)
  t5 := scanRowP(sphP, survKsP, nSurv, pScan, eInvP, rowP)
  f4 := 4 * F
  t6 := zeroP(pWork, f4)
  return 0
}

def l107BuildOneInnerMaskCost (F encLen eListLen : ℕ) : ℕ :=
  492 * F + 100 * encLen + 45 * eListLen + 480

structure L107OneInnerMaskInput where
  G : Graph
  n : ℕ
  B : BandSphere G n
  m : ℕ
  q : ℕ
  hmq : m + q ≤ 3 * n
  E_ctr : List ℕ
  eCtrMask : List ℕ
  eList : List ℕ
  hnd : eList.Nodup
  hsub : ∀ k ∈ B.l107PeelSurvKs m, ∀ e ∈ B.cells[k].edges, e ∈ eList
  hmask : ∀ idx < eList.length, eList.getD idx 0 < eCtrMask.length ∧
    eCtrMask.getD (eList.getD idx 0) 0 = if eList.getD idx 0 ∈ E_ctr then 1 else 0
  i : Fin q

def l107BuildOneInnerMaskSpec (w : ℕ) : Spec L107OneInnerMaskInput where
  pre := fun x args =>
    let F := x.B.M.F
    let survKs := (x.B.l107PeelSurvKs x.m).map Fin.val
    let eInv := l107ChildInvTable x.G.m x.eList
    ⨆ (pSph : ℕ) (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pWork : ℕ) (pSurv : ℕ)
      (pECtrM : ℕ) (pEList : ℕ) (pEInv : ℕ) (pRow : ℕ),
      ⌜args = [x.m, x.i.1, pSph, pT0, pT1, pT2, pWork, pSurv, survKs.length,
        pECtrM, pEList, x.eList.length, pEInv, pRow] ∧ 4 < 2 ^ w ∧
        pSph + x.B.words.length < 2 ^ w ∧
        pT0 + F < 2 ^ w ∧ pT1 + F < 2 ^ w ∧ pT2 + F < 2 ^ w ∧
        pWork + 4 * F < 2 ^ w ∧ pSurv + survKs.length < 2 ^ w ∧
        pECtrM + x.eCtrMask.length < 2 ^ w ∧ pEList + x.eList.length < 2 ^ w ∧
        pEInv + x.G.m < 2 ^ w ∧ pRow + x.eList.length < 2 ^ w⌝ *
      Assn.list pSph x.B.words *
      Assn.list pT0 (mapT0Table x.B.M.toMap) *
      Assn.list pT1 (mapT1Table x.B.M.toMap) *
      Assn.list pT2 (mapT2Table x.B.M.toMap) *
      Assn.free pWork (4 * F) *
      Assn.list pSurv survKs * Assn.list pECtrM x.eCtrMask *
      Assn.list pEList x.eList * Assn.list pEInv eInv * Assn.free pRow x.eList.length
  post := fun x args ret =>
    let F := x.B.M.F
    let survKs := (x.B.l107PeelSurvKs x.m).map Fin.val
    let eInv := l107ChildInvTable x.G.m x.eList
    ⨆ (pSph : ℕ) (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pWork : ℕ) (pSurv : ℕ)
      (pECtrM : ℕ) (pEList : ℕ) (pEInv : ℕ) (pRow : ℕ),
      ⌜args = [x.m, x.i.1, pSph, pT0, pT1, pT2, pWork, pSurv, survKs.length,
        pECtrM, pEList, x.eList.length, pEInv, pRow] ∧ ret = 0⌝ *
      Assn.list pSph x.B.words *
      Assn.list pT0 (mapT0Table x.B.M.toMap) *
      Assn.list pT1 (mapT1Table x.B.M.toMap) *
      Assn.list pT2 (mapT2Table x.B.M.toMap) *
      Assn.free pWork (4 * F) *
      Assn.list pSurv survKs * Assn.list pECtrM x.eCtrMask *
      Assn.list pEList x.eList * Assn.list pEInv eInv *
      Assn.list pRow (l107ChildInnerMask x.B x.m x.q x.hmq x.E_ctr x.eList x.i)

end

set_option maxHeartbeats 400000 in
public theorem l107BuildOneInnerMask_meets {w : ℕ} {p : Program}
    {f copySliceP markCycP sideScanP initRowP scanRowP zeroP : ℕ}
    (hp : p.procs[f]? = some (l107BuildOneInnerMask copySliceP markCycP sideScanP initRowP scanRowP zeroP))
    (hCopy : Meets w p copySliceP ((l107CopySliceSpec w).withCost fun s _ => l107CopySliceCost s.len))
    (hMark : Meets w p markCycP ((Wall.markCycleFlagsSpec w).withCost fun s _ =>
      Wall.markCycleFlagsCost s.2.length))
    (hScan : Meets w p sideScanP ((traceSideScanSpec w).withCost fun s _ => traceSideScanCost s.1))
    (hInit : Meets w p initRowP ((l107InitInnerRowSpec w).withCost fun s _ =>
      l107InitInnerRowCost s.eList.length))
    (hRow : Meets w p scanRowP ((l107ScanSurvInnerRowSpec w).withCost fun s _ =>
      l107ScanSurvInnerRowCost (s.B.cells.flatMap Cell.encode).length))
    (hZero : Meets w p zeroP ((l107ZeroBlockSpec w).withCost fun len _ => l107ZeroBlockCost len)) :
    Meets w p f ((l107BuildOneInnerMaskSpec w).withCost fun x _ =>
      l107BuildOneInnerMaskCost x.B.M.F (x.B.cells.flatMap Cell.encode).length x.eList.length) := by
  sep_enter x with hw4 hpSph hpT0 hpT1 hpT2 hpWork hpSurv hpECtrM hpEList hpEInv hpRow
  rcases x with ⟨G, n, B, m, q, hmq, E_ctr, eCtrMask, eList, hnd, hsub, hmask, i⟩
  dsimp only [l107BuildOneInnerMaskCost] at *
  have hplen := B.l107p_parts_length
  have hwlen_ge := l107p_words_len_ge B
  have hmeta := l107p_words_meta_bounds B
  have hp0_g := l107p_words_get_start B (i := 0) (by wr_omega)
  have hF_g := l107p_words_get_F B
  have hp1_g := l107p_words_get_start B (i := 1) (by wr_omega)
  have hnc_g := l107p_words_get_nc B
  have hfOpen_g : B.words[partStart B.parts 1]'(by wr_omega) = B.fOpen.1 := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]
    have h := encParts_getD_part B.parts (i := 1) (j := 0) (by wr_omega)
      (by rw [B.l107p_parts_getD_meta]; simp)
    rw [Nat.add_zero, B.l107p_parts_getD_meta] at h; exact h
  have hnp_g : B.words[0]'(by wr_omega) = B.parts.length := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact encParts_getD_zero B.parts
  have hnl_eq : (B.parts.length - 3 - 2 * B.cells.length) / 3 = 3 * n + 2 := by wr_omega
  let iM : Fin (3 * n + 2) := ⟨m + i.1, by wr_omega⟩
  let gPart := 3 + 2 * B.cells.length + 2 * (3 * n + 2) + m + i.1
  have hgPart_eq : gPart = 3 + 2 * B.cells.length + 2 * (3 * n + 2) + iM.1 := by
    dsimp only [gPart, iM]; wr_omega
  have hgPart_lt : gPart < B.parts.length := by dsimp only [gPart]; wr_omega
  have hgStart_g := l107p_words_get_start B (i := gPart) (by wr_omega)
  have hgEnd_g := l107p_words_get_start B (i := gPart + 1) (by wr_omega)
  have hgSucc : partStart B.parts (gPart + 1) = partStart B.parts gPart + (B.Γ iM).length := by
    have h := partStart_succ B.parts hgPart_lt
    rw [hgPart_eq, B.l107p_parts_getD_Gamma iM, List.length_map, ← hgPart_eq] at h; exact h
  have hgAdd : partStart B.parts gPart + (B.Γ iM).length ≤ B.words.length := by
    have h := partStart_add_le B.parts hgPart_lt
    rw [hgPart_eq, B.l107p_parts_getD_Gamma iM, List.length_map, ← hgPart_eq] at h; exact h
  have hgSlice : (B.words.drop (partStart B.parts gPart)).take (B.Γ iM).length =
      (B.Γ iM).map Fin.val := by
    have h := encParts_drop_take B.parts hgPart_lt
    rw [hgPart_eq, B.l107p_parts_getD_Gamma iM, List.length_map, ← hgPart_eq] at h; exact h
  have hgLen_le : (B.Γ iM).length ≤ B.M.F := B.l107p_Gamma_length_le iM
  have h2nc : 2 * B.cells.length < 2 ^ w := by wr_omega
  have h2nl : 2 * (3 * n + 2) < 2 ^ w := by wr_omega
  have hgp_fit : gPart + 2 < 2 ^ w := by wr_omega
  have h4F : 4 * B.M.F < 2 ^ w := by wr_omega
  sep_step; (try subst p0); rw [hp0_g]
  sep_step; (try subst F); rw [hF_g]
  sep_step; (try subst p1); rw [hp1_g]
  sep_step; (try subst fOpen); rw [hfOpen_g]
  sep_step; (try subst nc); rw [hnc_g]
  sep_step; (try subst numParts); rw [hnp_g]
  sep_step; (try subst numLvls); rw [hnl_eq]
  sep_step; (try subst gPart_1)
  sep_step; (try subst gStart); rw [hgStart_g]
  sep_step; (try subst gEnd); rw [hgEnd_g]
  sep_step; (try subst gLen)
  rw [show partStart B.parts (gPart + 1) - partStart B.parts gPart = (B.Γ iM).length by wr_omega]
  sep_step; sep_step
  subst pOnC pScan
  rw [show pWork + B.M.F + B.M.F = pWork + 2 * B.M.F by wr_omega]
  have hwork_split : Assn.free pWork (4 * B.M.F) =
      Assn.free pWork (B.Γ iM).length *
      Assn.free (pWork + (B.Γ iM).length) (B.M.F - (B.Γ iM).length) *
      Assn.free (pWork + B.M.F) B.M.F *
      Assn.free (pWork + 2 * B.M.F) (B.M.F + B.M.F + 0) := by
    rw [show 4 * B.M.F = (B.Γ iM).length + (B.M.F - (B.Γ iM).length) + B.M.F + (B.M.F + B.M.F + 0) by wr_omega,
      Assn.free_add', Assn.free_add', Assn.free_add']
    simp only [show pWork + ((B.Γ iM).length + (B.M.F - (B.Γ iM).length)) = pWork + B.M.F by wr_omega,
      show pWork + ((B.Γ iM).length + (B.M.F - (B.Γ iM).length) + B.M.F) = pWork + 2 * B.M.F by wr_omega]
  sep_apply hwork_split
  sep_step from (⟨B.words, partStart B.parts gPart, (B.Γ iM).length⟩ : L107CopySliceInput)
  rw [hgSlice]
  sep_step from (⟨B.M.toMap, B.Γ iM⟩ : Σ M : Map, List (Fin M.F))
  have ht0L : (mapT0Table B.M.toMap).length = B.M.F := by simp [mapT0Table]
  have ht1L : (mapT1Table B.M.toMap).length = B.M.F := by simp [mapT1Table]
  have ht2L : (mapT2Table B.M.toMap).length = B.M.F := by simp [mapT2Table]
  have honCL : (cycleMarkArray B.M.toMap (B.Γ iM)).length = B.M.F := by
    simp [cycleMarkArray]
  have htbl_lt : ∀ u < B.M.F,
      (mapT0Table B.M.toMap).getD u 0 < B.M.F ∧
      (mapT1Table B.M.toMap).getD u 0 < B.M.F ∧
      (mapT2Table B.M.toMap).getD u 0 < B.M.F := fun u hu => by
    let zu : Fin B.M.F := ⟨u, hu⟩
    rw [l107p_mapT0Table_getD B.M.toMap zu, l107p_mapT1Table_getD B.M.toMap zu,
      l107p_mapT2Table_getD B.M.toMap zu]
    exact ⟨(B.M.t0 zu).2, (B.M.t1 zu).2, (B.M.t2 zu).2⟩
  apply l107p_pull_free_to_tank (a := pWork + 2 * B.M.F) (n := B.M.F + B.M.F + 0)
    (by
      refine List.Perm.trans (List.Perm.swap _ _ _) ?_
      refine List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) ?_
      refine List.Perm.trans (List.Perm.swap _ _ _) ?_
      exact List.Perm.refl _)
  · sep_step from (B.M.F, mapT0Table B.M.toMap, mapT1Table B.M.toMap,
      mapT2Table B.M.toMap, cycleMarkArray B.M.toMap (B.Γ iM), B.fOpen.1, 0)
    have htank0 : Assn.tank (pWork + 2 * B.M.F + (B.M.F + B.M.F)) 0 = 1 := by
      simp [Assn.tank, Assn.free]
    sep_apply htank0
    sep_step from (⟨eCtrMask, eList, E_ctr⟩ : L107InitRowInput)
    have hside_sfs : ∀ z : Fin B.M.F, side.getD z.1 0 = 1 ↔
        B.M.SameFaceSide (B.Γ iM) z B.fOpen := by
      have hfs := isFaceSideArray_iff_sameFaceSide B.valid.1 (B.Γ iM) B.fOpen
        (l107p_mapT0Table_getD B.M.toMap) (l107p_mapT1Table_getD B.M.toMap)
        (l107p_mapT2Table_getD B.M.toMap)
        (fun z => ((cycleMarkArray_spec B.valid.1 (B.Γ iM)).2 z).1) h
      intro z
      rw [hfs z]
      exact ⟨fun h1 => h1.symm, fun h1 => h1.symm⟩
    have hsideL : side.length = B.M.F := h.1
    sep_step from (⟨G, n, B, m, q, hmq, E_ctr, eList, hnd, hsub, i, side⟩ : L107ScanInnerRowInput)
    sep_step; (try subst f4)
    have hmerge := l107p_merge_work_block pWork B.M.F ((B.Γ iM).map Fin.val)
      (cycleMarkArray B.M.toMap (B.Γ iM)) side (by simp [hgLen_le]) honCL hsideL
    rw [List.length_map] at hmerge
    sep_apply hmerge
    unfold Assn.block
    sep_step
    dsimp only [l107CopySliceCost, Wall.markCycleFlagsCost, traceSideScanCost,
      l107InitInnerRowCost, l107ScanSurvInnerRowCost, l107ZeroBlockCost]
    sep_step

end MinorDecomp
