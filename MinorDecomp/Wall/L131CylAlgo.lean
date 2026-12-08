module

public import MinorDecomp.Wall.L131CylAlgoEmit
public import MinorDecomp.Wall.L131CylTables
public import MinorDecomp.Wall.L131CylMasksSpec
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Top-Level Cylinder-Words Driver of Lemma 13.1 (`l131Cyl`, Piece c-5)

Assembles pieces c-1 (`L131CylPin`), c-2 (`l131CylTables`), c-3 (`l131CylMasks`), and c-4
(`l131CylEmit`) into the single deterministic driver `l131Cyl` meeting `l131CylSpec`
(`L131CylSpec.lean`) for **Lemma 13.1** (`lem:wall-state`, Section 13) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026).

In one bump-allocated buffer `Assn.free hp (l131CylSpace x + x.rem)`:
1. Reads the encoding lengths `sLen`, `rLen`, `cLen`, `pLen`, sets `Lmax = 20 * (σ + 1) * (inLen + 1)`,
   and places the tables at `pTab = hp + Lmax`, the `σ * m` cycle masks at `pMask = pTab + tabSp`,
   and the cycle-mask scratch at `pScr = pMask + σ * m`.
2. Calls `l131CylTables` at `pTab`, `l131CylMasks` writing into `pMask` using `pScr`, and
   `l131CylEmit` writing `encodeCylinder T hR (fun _ => false) (x.hN T) x.P` at `hp`.
3. Reclaims the tables and masks into `Assn.block pTab (tabSp + σ * m)`, zeroes it with
   `l131ZeroBlock`, merges all free regions after `hp + out.length` into
   `Assn.free (hp + out.length) x.rem * gc`, and returns `hp + out.length`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## 1. Top-Level Driver `l131Cyl` -/

@[expose] public section

/-- Top-level cylinder-words driver `l131Cyl`: computes layout sizes from the inputs, builds the
refined map and cell tables at `hp + Lmax`, computes the `σ` inner-edge cycle masks at
`hp + Lmax + tabSp`, emits `encodeCylinder` at `hp`, zeroes the working tables and masks so all
memory after `hp + out.length` is free again, and returns `hp + out.length`. -/
wram_def l131Cyl (rendLenP pairLenP tablesP masksP emitP zeroP : ℕ)
    (pS, pR, pC, pP, σ, hp) {
  m := mem[pS + 1]
  gLen := 2 + 2 * m
  sSites := mem[pS + gLen]
  sLen := gLen + 1 + sSites
  rLen := rendLenP(pR)
  ctr := mem[pR + rLen - 1]
  cLen := pairLenP(pC, σ)
  pLen := pairLenP(pP, σ)
  inLen := sLen + rLen + cLen + pLen
  lMax := 20 * (σ + 1) * (inLen + 1)
  tabSp := 100 * (rLen + sLen + 1)
  mLen := σ * m
  pTab := hp + lMax
  pMask := pTab + tabSp
  pScr := pMask + mLen
  fFin := tablesP(pR, pS, pTab)
  tmp := masksP(pTab, pC, σ, m, ctr, pMask, pScr)
  ret := emitP(pTab, pS, pR, pC, pP, pMask, σ, hp)
  zLen := tabSp + mLen
  tmp := zeroP(pTab, zLen)
  return ret
}

end

/-! ## 2. Verification of `l131Cyl` (`l131Cyl_meets`) -/

private lemma l131Cyl_reclaim_tab_masks {S : Society} {R : Rendition}
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (pTab : ℕ)
    {σ : ℕ} (masks : Fin σ → List ℕ) (hm : ∀ i : Fin σ, (masks i).length = S.graph.m) :
    let M' := l131PinMap R
    let nC := R.cells.length
    let fP := fun k => (R.cells.getD k emptyCell).ports
    let pt := l131CylTabPtrs R S pTab
    let tabSp := l131CylTablesSpace R S
    Assn.list pTab (pt.desc M'.F) *
    Assn.list pt.pT0 (mapT0Table M'.toMap) *
    Assn.list pt.pT1 (mapT1Table M'.toMap) *
    Assn.list pt.pT2 (mapT2Table M'.toMap) *
    Assn.list pt.pLab (nodeMapLabTable M') *
    Assn.list pt.pLabC (List.ofFn fun z => labCode (M'.lab z)) *
    Assn.list pt.pPO (offsets nC fP) *
    Assn.list pt.pPD (R.cells.flatMap Cell.ports) *
    Assn.list pt.pFace (R.cells.map Cell.face) *
    Assn.list pt.pBase ((List.range nC).map (l131PinBase R)) *
    Assn.list pt.pEC (edgeToCellPrefix R.cells S.graph.m nC) *
    Assn.list pt.pIsN (l131IsNodeTable R.map S.graph.n) *
    l131CylTablesRest R S pTab *
    Assn.list (pTab + tabSp) (List.flatten (List.ofFn masks)) ≤
      Assn.block pTab (tabSp + σ * S.graph.m) := by
  intro M' nC fP pt tabSp
  rw [Assn.block_add]
  refine Assn.mul_le_mul_of_le (l131CylTables_reclaim_block hR hCyl pTab) ?_
  exact Assn.list_le_block (flatten_ofFn_masks_length masks hm)

private def l131CylFrameMask (x : L131CylInput) (hp lMax pTab : ℕ) : Assn :=
  let M' := l131PinMap x.R
  let pt := l131CylTabPtrs x.R x.S pTab
  Assn.list x.pS x.S.encode * Assn.list x.pR x.R.encode *
  Assn.list x.pP (Transaction.encode ⟨List.ofFn x.P⟩) *
  Assn.list pt.pLabC (List.ofFn fun z => labCode (M'.lab z)) *
  Assn.list pt.pPD (x.R.cells.flatMap Cell.ports) *
  l131CylTablesRest x.R x.S pTab * Assn.free hp lMax

private def l131CylFrameEmit (x : L131CylInput) (pTab pScr maskSp remScr : ℕ) : Assn :=
  let nC := x.R.cells.length
  let pt := l131CylTabPtrs x.R x.S pTab
  Assn.list pt.pEC (edgeToCellPrefix x.R.cells x.S.graph.m nC) *
  Assn.list pt.pIsN (l131IsNodeTable x.R.map x.S.graph.n) *
  l131CylTablesRest x.R x.S pTab *
  Assn.free pScr (maskSp + remScr)

attribute [local irreducible] l131CylFrameMask l131CylFrameEmit

set_option maxHeartbeats 600000 in
/-- `l131Cyl` meets `l131CylSpec w` given verified callees `l131RendLen`, `l131PairEncLen`,
`l131CylTables`, `l131CylMasks`, `l131CylEmit`, and `l131ZeroBlock`. -/
public theorem l131Cyl_meets {w : ℕ} {p : Program}
    {f rendLenP pairLenP tablesP masksP emitP zeroP : ℕ}
    (hp_proc : p.procs[f]? = some (l131Cyl rendLenP pairLenP tablesP masksP emitP zeroP))
    (hRendLen : Meets w p rendLenP ((l131RendLenSpec w).withCost fun R _ => l131RendLenCost R.cells.length))
    (hPairLen : Meets w p pairLenP ((l131PairEncLenSpec w).withCost fun xs _ => l131PairEncLenCost xs.length))
    (hTables : Meets w p tablesP (l131CylTablesSpec w))
    (hMasks : Meets w p masksP (l131CylMasksSpec w))
    (hEmit : Meets w p emitP (l131CylEmitSpec w))
    (hZero : Meets w p zeroP ((l131ZeroBlockSpec w).withCost fun n _ => l131ZeroBlockCost n)) :
    Meets w p f (l131CylSpec w) := by
  sep_enter x with hpS hpR hpC hpP hbuf
  obtain ⟨T, hPin⟩ := l131Pinned_exists x.hR x.hCyl
  wr_set M' := l131PinMap x.R
  wr_set nC := x.R.cells.length
  wr_set m := x.S.graph.m
  wr_set sLen := x.S.encode.length
  wr_set rLen := x.R.encode.length
  wr_set encC := (encodeCycles (List.ofFn x.C)).length
  wr_set encP := (Transaction.encode ⟨List.ofFn x.P⟩).length
  wr_set inLen := l131CylLen x
  wr_set lMax := l131CylLmax x.σ inLen
  wr_set tabSp := l131CylTablesSpace x.R x.S
  wr_set mLen := x.σ * m
  wr_set maskSp := l131CylMasksSpace x.σ encC M'.F
  wr_set tot := l131CylSpace x
  wr_set masksT : Fin x.σ → List ℕ := fun i =>
    T.innerMask (fun _ => false)
      (T.fullTrace x.hR ((x.hN T).grounded i) ((x.hN T).avoids_center i))
  have hmT : ∀ i : Fin x.σ, (masksT i).length = m := fun i => by
    simp [masksT, TracedMap.innerMask, m]
  have hS_len : sLen = 3 + 2 * m + x.S.sites.length := society_encode_length x.S
  have hS_m : x.S.encode[1]'(by wr_omega) = m := society_encode_getElem_one x.S
  have hS_sites : x.S.encode[2 + 2 * m]'(by wr_omega) = x.S.sites.length :=
    (society_encode_slices x.S).2.1
  have hR_pos : 0 < rLen := by have := rendition_encode_length x.R; wr_omega
  have hCtr_get' : x.R.encode[rLen - 1]'(by wr_omega) = x.R.center := by
    obtain ⟨hR_len_eq, _, _, _, _, hCtr_get⟩ := rendition_encode_map_getElem x.R
    have hCtr_idx : rLen - 1 = 1 + 4 * x.R.map.F + 2 + (x.R.cells.flatMap Cell.encode).length := by
      dsimp only [rLen]; wr_omega
    simp only [hCtr_idx]; exact hCtr_get
  have hSp_le : lMax + tabSp + mLen + maskSp ≤ tot := l131Cyl_space_le x
  have htot_ge : 200 ≤ tot := by
    dsimp only [tot, l131CylSpace]
    have h1 : 1 ≤ (x.σ + 1) * (l131CylLen x + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have h2 : 200 * (x.σ + 1) * (l131CylLen x + 1) = 200 * ((x.σ + 1) * (l131CylLen x + 1)) :=
      Nat.mul_assoc ..
    wr_omega
  have hw200 : 200 < 2 ^ w := by wr_omega
  have hw1 : 1 < 2 ^ w := by wr_omega
  have h_inLen_w : inLen + 1 < 2 ^ w := by
    have h1 : inLen + 1 ≤ (x.σ + 1) * (inLen + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have h200 : 200 * (x.σ + 1) * (inLen + 1) = 200 * ((x.σ + 1) * (inLen + 1)) := Nat.mul_assoc ..
    have htot_eq : tot = 200 * (x.σ + 1) * (inLen + 1) := rfl
    wr_omega
  have h_sig_w : 20 * (x.σ + 1) < 2 ^ w := by
    have h1 : x.σ + 1 ≤ (x.σ + 1) * (inLen + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h200 : 200 * (x.σ + 1) * (inLen + 1) = 200 * ((x.σ + 1) * (inLen + 1)) := Nat.mul_assoc ..
    have htot_eq : tot = 200 * (x.σ + 1) * (inLen + 1) := rfl
    wr_omega
  have h_lMax_w : 20 * (x.σ + 1) * (inLen + 1) < 2 ^ w := by
    change lMax < 2 ^ w; wr_omega
  have h_tabSp_w : 100 * (rLen + sLen + 1) < 2 ^ w := by
    change tabSp < 2 ^ w; wr_omega
  have h_mLen_w : x.σ * m < 2 ^ w := by
    change mLen < 2 ^ w; wr_omega
  -- Split `Assn.free hp (tot + x.rem)` into output, tables, masks, and masks-scratch regions
  wr_set remScr := tot - (lMax + tabSp + mLen + maskSp) + x.rem
  sep_apply l131Cyl_buf_split hp lMax tabSp mLen maskSp tot x.rem hSp_le
  -- 1. Compute layout lengths from inputs
  sep_step; subst m_1; rw [hS_m]
  sep_step; subst gLen
  sep_step; subst sSites; rw [hS_sites]
  sep_step; subst sLen_1
  have hsLen_eq : 2 + 2 * m + 1 + x.S.sites.length = sLen := by wr_omega
  rw [hsLen_eq]
  sep_step from x.R
  subst rLen_1
  sep_step; subst ctr; rw [hCtr_get']
  let xsC : List (List ℕ × List ℕ) := List.ofFn fun i => ((x.C i).verts, (x.C i).edges)
  let xsP : List (List ℕ × List ℕ) := List.ofFn fun k => ((x.P k).verts, (x.P k).edges)
  have hxsC_len : xsC.length = x.σ := List.length_ofFn
  have hxsP_len : xsP.length = x.σ := List.length_ofFn
  have hEncC : encodeCycles (List.ofFn x.C) = l131PairEnc xsC := encodeCycles_eq_l131PairEnc x.σ x.C
  have hEncP : Transaction.encode ⟨List.ofFn x.P⟩ = l131PairEnc xsP :=
    transaction_encode_eq_l131PairEnc x.σ x.P
  have hEncC_len : (l131PairEnc xsC).length = encC := by rw [← hEncC]
  have hEncP_len : (l131PairEnc xsP).length = encP := by rw [← hEncP]
  sep_apply (show Assn.list x.pC (encodeCycles (List.ofFn x.C)) = Assn.list x.pC (l131PairEnc xsC) by rw [hEncC])
  sep_step from xsC
  subst cLen; rw [hEncC_len]
  sep_apply (show Assn.list x.pC (l131PairEnc xsC) = Assn.list x.pC (encodeCycles (List.ofFn x.C)) by rw [hEncC])
  sep_apply (show Assn.list x.pP (Transaction.encode ⟨List.ofFn x.P⟩) = Assn.list x.pP (l131PairEnc xsP) by rw [hEncP])
  sep_step from xsP
  subst pLen; rw [hEncP_len]
  sep_apply (show Assn.list x.pP (l131PairEnc xsP) = Assn.list x.pP (Transaction.encode ⟨List.ofFn x.P⟩) by rw [hEncP])
  have hinLen_eq : sLen + rLen + encC + encP = inLen := rfl
  sep_step; subst inLen_1; rw [hinLen_eq]
  sep_step; subst lMax_1
  have hlMax_eq : 20 * (x.σ + 1) * (inLen + 1) = lMax := rfl
  rw [hlMax_eq]
  sep_step; subst tabSp_1
  have htabSp_eq : 100 * (rLen + sLen + 1) = tabSp := rfl
  rw [htabSp_eq]
  sep_step; subst mLen_1
  have hmLen_eq : x.σ * m = mLen := rfl
  rw [hmLen_eq]
  wr_set pTab := hp + lMax
  wr_set pMask := pTab + tabSp
  wr_set pScr := pMask + mLen
  sep_step
  sep_step; (try subst pMask_1)
  sep_step; (try subst pScr_1)
  clear hS_len hS_m hS_sites hCtr_get'
    hsLen_eq hEncC hEncP hEncC_len hEncP_len hinLen_eq hlMax_eq htabSp_eq hmLen_eq
  -- 2. Call `l131CylTables(pR, pS, pTab)`
  have hpTab_tab_w : pTab + tabSp + 0 < 2 ^ w := by wr_omega
  sep_step from (⟨x.S, x.R, x.hR, x.hCyl, x.pR, x.pS, pTab, 0⟩ : L131CylTablesInput) with hptFits hpTab12 hF'_le
  subst fFin
  -- Drop `Assn.free (pTab + tabSp) 0` (empty list)
  sep_apply (show Assn.free (pTab + tabSp) 0 = (1 : Assn) by simp [Assn.free])
  -- 3. Call `l131CylMasks(pTab, pC, σ, m, ctr, pMask, pScr)`
  wr_set pt := l131CylTabPtrs x.R x.S pTab
  have hfold_mask :
      Assn.list x.pS x.S.encode * Assn.list x.pR x.R.encode *
      Assn.list x.pP (Transaction.encode ⟨List.ofFn x.P⟩) *
      Assn.list pt.pLabC (List.ofFn fun z => labCode (M'.lab z)) *
      Assn.list pt.pPD (x.R.cells.flatMap Cell.ports) *
      l131CylTablesRest x.R x.S pTab * Assn.free hp lMax = l131CylFrameMask x hp lMax pTab := by
    unfold l131CylFrameMask; rfl
  sep_apply hfold_mask
  have hpT0 : pt.pT0 + M'.F < 2 ^ w := hptFits.1
  have hpT1 : pt.pT1 + M'.F < 2 ^ w := hptFits.2.1
  have hpT2 : pt.pT2 + M'.F < 2 ^ w := hptFits.2.2.1
  have hpLab : pt.pLab + M'.F < 2 ^ w := hptFits.2.2.2.1
  have hpPO : pt.pPO + nC + 1 < 2 ^ w := hptFits.2.2.2.2.2.1
  have hpFace : pt.pFace + nC < 2 ^ w := hptFits.2.2.2.2.2.2.2.1
  have hpBase : pt.pBase + nC < 2 ^ w := hptFits.2.2.2.2.2.2.2.2.1
  have hpEC : pt.pEC + m < 2 ^ w := hptFits.2.2.2.2.2.2.2.2.2.1
  have hpIsN : pt.pIsN + x.S.graph.n < 2 ^ w := hptFits.2.2.2.2.2.2.2.2.2.2
  have hpMask_out_w : pMask + x.σ * m < 2 ^ w := by change pMask + mLen < 2 ^ w; wr_omega
  have hpScr_buf_w : pScr + maskSp + remScr < 2 ^ w := by dsimp only [pScr, pMask, pTab, remScr]; wr_omega
  sep_step from (⟨x.S, x.R, x.hR, x.hCyl, x.σ, x.C,
      fun i => (x.hN T).grounded i, fun i => (x.hN T).avoids_center i,
      pTab, pt.pT0, pt.pT1, pt.pT2, pt.pLab, pt.pLabC, pt.pPO, pt.pPD, pt.pFace, pt.pBase,
      pt.pEC, pt.pIsN, x.pC, pMask, pScr, remScr⟩ : L131CylMasksInput) with hside_ok
  clear hpT0 hpT1 hpT2 hpLab hpPO hpFace hpBase hpEC hpIsN hpMask_out_w hpScr_buf_w
  sep_apply hfold_mask.symm
  -- Bridge the cycle masks from `l131MaskRow ... (side i)` to `masksT`
  have hmask_eq :
      List.flatten (List.ofFn fun i => l131MaskRow x.R m (side i)) =
        List.flatten (List.ofFn masksT) :=
    l131CylMasks_flatten_eq x.hR x.hCyl hPin (x.hN T) side hside_ok
  sep_apply (show Assn.list pMask (List.flatten (List.ofFn fun i => l131MaskRow x.R m (side i))) =
      Assn.list pMask (List.flatten (List.ofFn masksT)) by rw [hmask_eq])
  -- Split `Assn.free hp lMax` into `Assn.free hp (L + (lMax - L))`
  wr_set out := encParts (l131CylPartsForm x.S x.R x.σ x.C x.P masksT)
  wr_set L := out.length
  have hL_le : L ≤ lMax := l131Cyl_outLen_le_Lmax x masksT hmT
  have hout_eq : out = encodeCylinder T x.hR (fun _ => false) (x.hN T) x.P :=
    l131CylPartsForm_encParts_eq_encodeCylinder x.hR x.hCyl hPin (x.hN T) x.P
  sep_apply (show Assn.free hp lMax = Assn.free hp (L + (lMax - L)) by rw [Nat.add_sub_of_le hL_le])
  -- Fold untouched atoms during `l131CylEmit`
  have hfold_emit :
      Assn.list pt.pEC (edgeToCellPrefix x.R.cells m nC) *
      Assn.list pt.pIsN (l131IsNodeTable x.R.map x.S.graph.n) *
      l131CylTablesRest x.R x.S pTab *
      Assn.free pScr (maskSp + remScr) = l131CylFrameEmit x pTab pScr maskSp remScr := by
    unfold l131CylFrameEmit; rfl
  sep_apply hfold_emit
  -- 4. Call `l131CylEmit(pTab, pS, pR, pC, pP, pMask, σ, hp)`
  have hpMask_w : pMask + (List.flatten (List.ofFn masksT)).length < 2 ^ w := by
    rw [flatten_ofFn_masks_length masksT hmT]; wr_omega
  have hhpL_w : hp + L + (lMax - L) < 2 ^ w := by wr_omega
  sep_step from (⟨x.S, x.R, x.hR, x.hCyl, x.σ, x.C, x.P, masksT,
      pTab, x.pS, x.pR, x.pC, x.pP, pMask, hp, lMax - L⟩ : L131CylEmitInput)
  (try subst ret)
  sep_apply hfold_emit.symm
  have hout_len : out.length = L := rfl
  -- 5. Reclaim tables + masks into `Assn.block pTab (tabSp + mLen)` and zero with `l131ZeroBlock`
  have hz_w : pTab + (tabSp + mLen) < 2 ^ w := by wr_omega
  sep_apply l131Cyl_reclaim_tab_masks x.hR x.hCyl pTab masksT hmT
  sep_step
  sep_step from (tabSp + mLen)
  -- 6. Merge all free regions after `hp + L` into `Assn.free (hp + L) x.rem * gc`
  sep_apply l131Cyl_post_free_reclaim hp L lMax tabSp mLen maskSp tot x.rem hL_le hSp_le
  -- 7. Return `hp + L` and close `l131CylSpec.post`
  have hout_le : out.length ≤ tot := by rw [hout_len]; exact le_trans hL_le (by wr_omega)
  have hex_T : ∃ T' : TracedMap x.S x.R, out = encodeCylinder T' x.hR (fun _ => false) (x.hN T') x.P :=
    ⟨T, hout_eq⟩
  sep_step
  have hcost := l131Cyl_cost_le x
  have hemit_len : l131CylEmitLen
      (⟨x.S, x.R, x.hR, x.hCyl, x.σ, x.C, x.P, masksT,
        pTab, x.pS, x.pR, x.pC, x.pP, pMask, hp, lMax - L⟩ : L131CylEmitInput) =
      l131CylLen x + x.σ * x.S.graph.m := by
    dsimp only [l131CylEmitLen, l131CylLen]
    rw [flatten_ofFn_masks_length masksT hmT]
  have hcost' :
      l131RendLenCost nC + l131PairEncLenCost xsC.length + l131PairEncLenCost xsP.length +
        l131CylTablesCost x.R x.S + l131CylMasksCost x.σ M'.F m encC +
        l131CylEmitCost
          (⟨x.S, x.R, x.hR, x.hCyl, x.σ, x.C, x.P, masksT,
            pTab, x.pS, x.pR, x.pC, x.pP, pMask, hp, lMax - L⟩ : L131CylEmitInput) +
        l131ZeroBlockCost (tabSp + mLen) + 400 ≤
        l131CylCost x := by
    dsimp only [l131PairEncLenCost, l131CylMasksCost, l131CylEmitCost, l131ZeroBlockCost]
    rw [hxsC_len, hxsP_len, hemit_len]
    dsimp only [nC, M', m, encC, tabSp, mLen] at hcost ⊢
    refine le_trans ?_ hcost
    wr_linarith only []
  have hcz :
      ((l131RendLenCost nC + l131PairEncLenCost xsC.length + l131PairEncLenCost xsP.length +
        l131CylTablesCost x.R x.S + l131CylMasksCost x.σ M'.F m encC +
        l131CylEmitCost
          (⟨x.S, x.R, x.hR, x.hCyl, x.σ, x.C, x.P, masksT,
            pTab, x.pS, x.pR, x.pC, x.pP, pMask, hp, lMax - L⟩ : L131CylEmitInput) +
        l131ZeroBlockCost (tabSp + mLen) + 400 : ℕ) : ℤ) ≤
      ((l131CylCost x : ℕ) : ℤ) := Nat.cast_le.mpr hcost'
  push_cast at hcz
  wr_linarith only [hcz]

end MinorDecomp.Wall
