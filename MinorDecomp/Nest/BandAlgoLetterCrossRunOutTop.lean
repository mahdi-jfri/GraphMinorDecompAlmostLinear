/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunOutMath
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Crosscap Stage (f) Helper 3a: Top-Level Cycle and Node Masks (`BandAlgoLetterCrossRunOutTop`)

Builds the two vertex indicator masks at level `top = 3 * n + 1` from the Stage (d) sphere
descriptor and CSR tables:
- `topDMask = markListMask nVerts (dvs.getD top [])`
- `topNodeMask = markListMask nVerts ((gam.getD top []).map fun f => sphLb.getD f 0 - 1)`
in `O(nVerts + |dvs[top]| + |gam[top]|)` time with zero callees.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

@[expose] public section

/-- Pure input bundle for `lcRunOutTopMasks`. -/
structure LcRunOutTopIn where
  n : ℕ
  nVerts : ℕ
  spDesc : List ℕ
  dvs : List (List ℕ)
  gam : List (List ℕ)
  sphLb : List ℕ

/-- Time cost of `lcRunOutTopMasks`. -/
def lcRunOutTopMasksCost (nVerts dTopLen gTopLen : ℕ) : ℕ :=
  60 * nVerts + 40 * dTopLen + 60 * gTopLen + 220

/-- Build `topDMask` and `topNodeMask` at level `top = 3 * n + 1`. -/
wram_def lcRunOutTopMasks (pSpDesc, n, nVerts, pTopD, pTopNode) {
  for i in 0 .. nVerts {
    mem[pTopD + i] := 0
  }
  for i in 0 .. nVerts {
    mem[pTopNode + i] := 0
  }
  top := 3 * n + 1
  pDVFlat := mem[pSpDesc + 31]
  pDVOffs := mem[pSpDesc + 32]
  pGamFlat := mem[pSpDesc + 35]
  pGamOffs := mem[pSpDesc + 36]
  pSphLb := mem[pSpDesc + 17]
  dLo := mem[pDVOffs + top]
  dHi := mem[pDVOffs + top + 1]
  dLen := dHi - dLo
  for i in 0 .. dLen {
    v := mem[pDVFlat + dLo + i]
    mem[pTopD + v] := 1
  }
  gLo := mem[pGamOffs + top]
  gHi := mem[pGamOffs + top + 1]
  gLen := gHi - gLo
  for i in 0 .. gLen {
    f := mem[pGamFlat + gLo + i]
    l := mem[pSphLb + f]
    v := 0
    if 0 < l {
      v := l - 1
    }
    mem[pTopNode + v] := 1
  }
  return 0
}

/-- Specification of `lcRunOutTopMasks`. -/
def lcRunOutTopMasksSpec (w : ℕ) : Spec LcRunOutTopIn where
  pre := fun x args =>
    let top := 3 * x.n + 1
    ⨆ (pSpDesc : ℕ) (pTopD : ℕ) (pTopNode : ℕ)
      (pDVF : ℕ) (pDVO : ℕ) (pGF : ℕ) (pGO : ℕ) (pLb : ℕ),
      ⌜args = [pSpDesc, x.n, x.nVerts, pTopD, pTopNode] ∧
        x.spDesc.length = 75 ∧
        x.spDesc.getD 31 0 = pDVF ∧ x.spDesc.getD 32 0 = pDVO ∧
        x.spDesc.getD 35 0 = pGF ∧ x.spDesc.getD 36 0 = pGO ∧
        x.spDesc.getD 17 0 = pLb ∧
        x.dvs.length = 3 * x.n + 2 ∧ x.gam.length = 3 * x.n + 2 ∧
        (∀ v ∈ x.dvs.getD top [], v < x.nVerts) ∧
        (∀ f ∈ x.gam.getD top [], f < x.sphLb.length ∧ x.sphLb.getD f 0 - 1 < x.nVerts) ∧
        pSpDesc + 75 < 2 ^ w ∧
        pDVF + x.dvs.flatten.length < 2 ^ w ∧ pDVO + (3 * x.n + 2) + 1 < 2 ^ w ∧
        pGF + x.gam.flatten.length < 2 ^ w ∧ pGO + (3 * x.n + 2) + 1 < 2 ^ w ∧
        pLb + x.sphLb.length < 2 ^ w ∧
        pTopD + x.nVerts < 2 ^ w ∧ pTopNode + x.nVerts < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list pSpDesc x.spDesc *
      Assn.list pDVF x.dvs.flatten * Assn.list pDVO (csrListOffs x.dvs) *
      Assn.list pGF x.gam.flatten * Assn.list pGO (csrListOffs x.gam) *
      Assn.list pLb x.sphLb *
      Assn.free pTopD x.nVerts * Assn.free pTopNode x.nVerts
  post := fun x args ret =>
    let top := 3 * x.n + 1
    ⨆ (pSpDesc : ℕ) (pTopD : ℕ) (pTopNode : ℕ)
      (pDVF : ℕ) (pDVO : ℕ) (pGF : ℕ) (pGO : ℕ) (pLb : ℕ),
      ⌜args = [pSpDesc, x.n, x.nVerts, pTopD, pTopNode] ∧ ret = 0 ∧
        x.spDesc.getD 31 0 = pDVF ∧ x.spDesc.getD 32 0 = pDVO ∧
        x.spDesc.getD 35 0 = pGF ∧ x.spDesc.getD 36 0 = pGO ∧ x.spDesc.getD 17 0 = pLb⌝ *
      Assn.list pSpDesc x.spDesc *
      Assn.list pDVF x.dvs.flatten * Assn.list pDVO (csrListOffs x.dvs) *
      Assn.list pGF x.gam.flatten * Assn.list pGO (csrListOffs x.gam) *
      Assn.list pLb x.sphLb *
      Assn.list pTopD (markListMask x.nVerts (x.dvs.getD top [])) *
      Assn.list pTopNode (markListMask x.nVerts ((x.gam.getD top []).map fun f => x.sphLb.getD f 0 - 1))

end

private lemma csrListOffs_len (xss : List (List ℕ)) :
    (csrListOffs xss).length = xss.length + 1 := by
  simp [csrListOffs]

private lemma csrListOffs_getElem (xss : List (List ℕ)) {k : ℕ} (hk : k ≤ xss.length) :
    (csrListOffs xss)[k]'(by rw [csrListOffs_len]; wr_omega) = (xss.take k).flatten.length := by
  simp only [csrListOffs, List.getElem_ofFn]

private lemma csr_take_succ_len (xss : List (List ℕ)) {k : ℕ} (hk : k < xss.length) :
    (xss.take (k + 1)).flatten.length = (xss.take k).flatten.length + (xss.getD k []).length := by
  rw [List.take_succ_eq_append_getElem hk, List.flatten_append, List.flatten_singleton,
    List.length_append, List.getD_eq_getElem _ _ hk]

private lemma csr_flatten_getElem (xss : List (List ℕ)) {k i : ℕ} (hk : k < xss.length)
    (hi : i < (xss.getD k []).length) :
    xss.flatten[(xss.take k).flatten.length + i]'(by
      have h1 : xss = xss.take k ++ [xss[k]'hk] ++ xss.drop (k + 1) := by
        have hd := List.drop_eq_getElem_cons hk
        conv_lhs => rw [← List.take_append_drop k xss, hd]
        simp
      have h2 := congrArg (fun l => l.flatten.length) h1
      simp only [List.flatten_append, List.flatten_singleton, List.length_append] at h2
      rw [List.getD_eq_getElem _ _ hk] at hi
      wr_omega) = (xss.getD k [])[i]'hi := by
  have hsplit : xss.flatten =
      (xss.take k).flatten ++ (xss.getD k []) ++ (xss.drop (k + 1)).flatten := by
    have h1 : xss = xss.take k ++ [xss[k]'hk] ++ xss.drop (k + 1) := by
      have hd := List.drop_eq_getElem_cons hk
      conv_lhs => rw [← List.take_append_drop k xss, hd]
      simp
    have h2 := congrArg List.flatten h1
    rw [List.getD_eq_getElem _ _ hk]
    simp only [List.flatten_append, List.flatten_singleton, List.append_assoc] at h2 ⊢
    exact h2
  wr_set lhs := (xss.take k).flatten ++ (xss.getD k []) ++ (xss.drop (k + 1)).flatten
  have hget : lhs[(xss.take k).flatten.length + i]'(by
      simp only [lhs, List.length_append]; wr_omega) = (xss.getD k [])[i]'hi := by
    simp only [lhs]
    rw [List.getElem_append_left (by simp only [List.length_append]; wr_omega),
      List.getElem_append_right (by wr_omega)]
    simp
  simpa only [hsplit] using hget

private lemma csr_take_le_flatten (xss : List (List ℕ)) (k : ℕ) :
    (xss.take k).flatten.length ≤ xss.flatten.length := by
  have h := congrArg (fun l => l.flatten.length) (List.take_append_drop k xss)
  simp only [List.flatten_append, List.length_append] at h
  wr_omega

set_option maxHeartbeats 1000000 in
public theorem lcRunOutTopMasks_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lcRunOutTopMasks) :
    Meets w p fn ((lcRunOutTopMasksSpec w).withCost fun x _ =>
      lcRunOutTopMasksCost x.nVerts
        (x.dvs.getD (3 * x.n + 1) []).length
        (x.gam.getD (3 * x.n + 1) []).length) := by
  sep_enter x with hSL hs31 hs32 hs35 hs36 hs17 hDL hGL hDLt hGLt
    hpSW hpDVFW hpDVOW hpGFW hpGOW hpLbW hpTDW hpTNW hw4
  dsimp only [lcRunOutTopMasksCost]
  wr_set top := 3 * x.n + 1
  wr_set dTop := x.dvs.getD top []
  wr_set gTop := x.gam.getD top []
  wr_set gNodes := gTop.map fun f => x.sphLb.getD f 0 - 1
  have hgetS : ∀ k (hk : k < 75), x.spDesc[k]'(by wr_omega) = x.spDesc.getD k 0 := fun k hk =>
    (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  have hDVOlen : (csrListOffs x.dvs).length = 3 * x.n + 3 := by rw [csrListOffs_len, hDL]
  have hGOlen : (csrListOffs x.gam).length = 3 * x.n + 3 := by rw [csrListOffs_len, hGL]
  have hdLoEq : (csrListOffs x.dvs)[top]'(by wr_omega) =
      (x.dvs.take top).flatten.length := csrListOffs_getElem x.dvs (by wr_omega)
  have hdHiEq : (csrListOffs x.dvs)[top + 1]'(by rw [csrListOffs_len]; wr_omega) =
      (x.dvs.take top).flatten.length + dTop.length := by
    rw [csrListOffs_getElem x.dvs (by wr_omega), csr_take_succ_len x.dvs (by wr_omega)]
  have hgLoEq : (csrListOffs x.gam)[top]'(by rw [csrListOffs_len]; wr_omega) =
      (x.gam.take top).flatten.length := csrListOffs_getElem x.gam (by wr_omega)
  have hgHiEq : (csrListOffs x.gam)[top + 1]'(by rw [csrListOffs_len]; wr_omega) =
      (x.gam.take top).flatten.length + gTop.length := by
    rw [csrListOffs_getElem x.gam (by wr_omega), csr_take_succ_len x.gam (by wr_omega)]
  have hdHiLe : (x.dvs.take top).flatten.length + dTop.length ≤ x.dvs.flatten.length := by
    rw [← csr_take_succ_len x.dvs (by wr_omega)]
    exact csr_take_le_flatten x.dvs (top + 1)
  have hgHiLe : (x.gam.take top).flatten.length + gTop.length ≤ x.gam.flatten.length := by
    rw [← csr_take_succ_len x.gam (by wr_omega)]
    exact csr_take_le_flatten x.gam (top + 1)
  -- Zero pTopD
  sep_apply (show Assn.free pTopD x.nVerts = Assn.list pTopD (List.replicate x.nVerts 0) by rfl)
  sep_for (fun i =>
    ⟨[pSpDesc, x.n, x.nVerts, pTopD, pTopNode,
      i, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     i ≤ x.nVerts,
     20 * (x.nVerts - i) + 30 * x.nVerts + 40 * dTop.length + 60 * gTop.length + 190,
     [Assn.list pSpDesc x.spDesc,
      Assn.list pDVF x.dvs.flatten, Assn.list pDVO (csrListOffs x.dvs),
      Assn.list pGF x.gam.flatten, Assn.list pGO (csrListOffs x.gam),
      Assn.list pLb x.sphLb,
      Assn.list pTopD (List.replicate x.nVerts 0), Assn.free pTopNode x.nVerts]⟩)
  · sep_step
  · -- Zero pTopNode
    sep_apply (show Assn.free pTopNode x.nVerts = Assn.list pTopNode (List.replicate x.nVerts 0) by
      rfl)
    sep_for (fun i =>
      ⟨[pSpDesc, x.n, x.nVerts, pTopD, pTopNode,
        i, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
       i ≤ x.nVerts,
       20 * (x.nVerts - i) + 40 * dTop.length + 60 * gTop.length + 160,
       [Assn.list pSpDesc x.spDesc,
        Assn.list pDVF x.dvs.flatten, Assn.list pDVO (csrListOffs x.dvs),
        Assn.list pGF x.gam.flatten, Assn.list pGO (csrListOffs x.gam),
        Assn.list pLb x.sphLb,
        Assn.list pTopD (List.replicate x.nVerts 0),
        Assn.list pTopNode (List.replicate x.nVerts 0)]⟩)
    · sep_step
    · -- Read top, descriptor fields, and dLo/dHi/dLen
      sep_step; obtain rfl : top_1 = top := htop_1
      sep_step; obtain rfl : pDVF = pDVFlat := Eq.symm (by rw [hpDVFlat, hgetS 31 (by wr_omega), hs31])
      sep_step; obtain rfl : pDVO = pDVOffs := Eq.symm (by rw [hpDVOffs, hgetS 32 (by wr_omega), hs32])
      sep_step; obtain rfl : pGF = pGamFlat := Eq.symm (by rw [hpGamFlat, hgetS 35 (by wr_omega), hs35])
      sep_step; obtain rfl : pGO = pGamOffs := Eq.symm (by rw [hpGamOffs, hgetS 36 (by wr_omega), hs36])
      sep_step; obtain rfl : pLb = pSphLb := Eq.symm (by rw [hpSphLb, hgetS 17 (by wr_omega), hs17])
      sep_step; obtain rfl : dLo = (x.dvs.take top).flatten.length := hdLo.trans hdLoEq
      sep_step; obtain rfl : dHi = (x.dvs.take top).flatten.length + dTop.length := hdHi.trans hdHiEq
      sep_step; obtain rfl : dLen = dTop.length := by wr_omega
      -- Mark topDMask
      sep_apply (show Assn.list pTopD (List.replicate x.nVerts 0) =
          Assn.list pTopD (markListMask x.nVerts (dTop.take 0)) by
        simp [lcRunOut_markListMask_zero])
      sep_for (fun i (v0 : ℕ) =>
        ⟨[pSpDesc, x.n, x.nVerts, pTopD, pTopNode,
          i, top, pDVF, pDVO, pGF, pGO, pLb,
          (x.dvs.take top).flatten.length, (x.dvs.take top).flatten.length + dTop.length,
          dTop.length, v0, 0, 0, 0, 0, 0],
         i ≤ dTop.length,
         25 * (dTop.length - i) + 60 * gTop.length + 70,
         [Assn.list pSpDesc x.spDesc,
          Assn.list pDVF x.dvs.flatten, Assn.list pDVO (csrListOffs x.dvs),
          Assn.list pGF x.gam.flatten, Assn.list pGO (csrListOffs x.gam),
          Assn.list pLb x.sphLb,
          Assn.list pTopD (markListMask x.nVerts (dTop.take i)),
          Assn.list pTopNode (List.replicate x.nVerts 0)]⟩) with v0
      · have hi : i < dTop.length := by wr_omega
        have hvEq : x.dvs.flatten[(x.dvs.take top).flatten.length + i]'(by wr_omega) = dTop[i]'hi :=
          csr_flatten_getElem x.dvs (by wr_omega) hi
        have hvLt : dTop[i]'hi < x.nVerts := hDLt _ (List.getElem_mem hi)
        have hML : (markListMask x.nVerts (dTop.take i)).length = x.nVerts := by simp [markListMask]
        sep_step
        sep_step
        rw [hv, hvEq, lcRunOut_markListMask_append_singleton x.nVerts (dTop.take i) hvLt,
          ← List.take_succ_eq_append_getElem hi]
      · rw [List.take_length]
        -- Read gLo/gHi/gLen and mark topNodeMask
        sep_step; obtain rfl : gLo = (x.gam.take top).flatten.length := hgLo.trans hgLoEq
        sep_step; obtain rfl : gHi = (x.gam.take top).flatten.length + gTop.length := hgHi.trans hgHiEq
        sep_step; obtain rfl : gLen = gTop.length := by wr_omega
        sep_apply (show Assn.list pTopNode (List.replicate x.nVerts 0) =
            Assn.list pTopNode (markListMask x.nVerts (gNodes.take 0)) by
          simp [lcRunOut_markListMask_zero])
        sep_for (fun i (st : ℕ × ℕ × ℕ) =>
          ⟨[pSpDesc, x.n, x.nVerts, pTopD, pTopNode,
            i, top, pDVF, pDVO, pGF, pGO, pLb,
            (x.dvs.take top).flatten.length, (x.dvs.take top).flatten.length + dTop.length,
            dTop.length, st.1,
            (x.gam.take top).flatten.length, (x.gam.take top).flatten.length + gTop.length,
            gTop.length, st.2.1, st.2.2],
           i ≤ gTop.length,
           45 * (gTop.length - i) + 20,
           [Assn.list pSpDesc x.spDesc,
            Assn.list pDVF x.dvs.flatten, Assn.list pDVO (csrListOffs x.dvs),
            Assn.list pGF x.gam.flatten, Assn.list pGO (csrListOffs x.gam),
            Assn.list pLb x.sphLb,
            Assn.list pTopD (markListMask x.nVerts dTop),
            Assn.list pTopNode (markListMask x.nVerts (gNodes.take i))]⟩) with ⟨v0, f0, l0⟩
        · have hi : i < gTop.length := by wr_omega
          have hfEq : x.gam.flatten[(x.gam.take top).flatten.length + i]'(by wr_omega) = gTop[i]'hi :=
            csr_flatten_getElem x.gam (by wr_omega) hi
          have ⟨hfLt, hvLt⟩ := hGLt (gTop[i]'hi) (List.getElem_mem hi)
          have hlEq : x.sphLb[gTop[i]'hi]'hfLt = x.sphLb.getD (gTop[i]'hi) 0 :=
            (List.getD_eq_getElem _ 0 hfLt).symm
          have hGNLen : gNodes.length = gTop.length := by simp [gNodes]
          have hGNGet : gNodes[i]'(by wr_omega) = x.sphLb.getD (gTop[i]'hi) 0 - 1 := by
            simp [gNodes]
          have hML : (markListMask x.nVerts (gNodes.take i)).length = x.nVerts := by
            simp [markListMask]
          sep_step; obtain rfl : f = gTop[i]'hi := hf.trans hfEq
          sep_step; obtain rfl : l = x.sphLb.getD (gTop[i]'hi) 0 := hl.trans hlEq
          sep_step
          sep_step
          · sep_step
            sep_step
            rw [hv, ← hGNGet, lcRunOut_markListMask_append_singleton x.nVerts (gNodes.take i)
                (hGNGet ▸ hvLt),
              ← List.take_succ_eq_append_getElem (by wr_omega)]
          · have hzero : (0 : ℕ) = gNodes[i]'(by wr_omega) := by rw [hGNGet]; wr_omega
            sep_step
            sep_step
            rw [hzero,
              lcRunOut_markListMask_append_singleton x.nVerts (gNodes.take i) (hGNGet ▸ hvLt),
              ← List.take_succ_eq_append_getElem (by wr_omega)]
        · rw [show gNodes.take gTop.length = gNodes by
              rw [← show gNodes.length = gTop.length by simp [gNodes], List.take_length]]
          sep_run

end MinorDecomp
