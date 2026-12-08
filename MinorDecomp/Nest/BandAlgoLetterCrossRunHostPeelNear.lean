/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGluePiece2
public import MinorDecomp.Nest.BandAlgoPasteProcs
public import MinorDecomp.Nest.BandAlgoLayersCycleProcs
import MinorDecomp.Nest.BandAlgoGlueMap
import MinorDecomp.Nest.BandAlgoGlueCells
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Near-Side Peel (`BandAlgoLetterCrossRunHostPeelNear`)

Word-RAM procedure `lcRunHostPeelNear`: extracts `Γ_top = Γ.getD topIdx []` from the CSR table
`(pGamFlat, pGamOffs)` via `layerCopyOff`, peels `A_sph` along `Γ_top` via `lcPeelNearMap`, and
emits the peeled near-map encoding via `bandEmitEncodedMap` (3 calls).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Extract `Γ_top` from `(pGamFlat, pGamOffs)` at `topIdx`, peel `A_sph` along `Γ_top` with
outer seed `fOut`, emit the peeled map encoding to `pEnc`, and write `[bdry, |Γ_top|]` to `pMeta`.
Keeps `pGamTop`, `pSide`, `pOTN`, `pNT0`, `pNT1`, `pNLab`, `pMeta`, and `pEnc`. Returns `F'`. -/
wram_def lcRunHostPeelNear (copyOff peelNear emitMap : ℕ)
    (pT0, pT1, pT2, pLab, F, fOut, pGamFlat, pGamOffs, topIdx,
     pGamTop, capGam, pSide, pOTN, pNT0, pNT1, pNLab, pMeta, pEnc, pScr) {
  lo := mem[pGamOffs + topIdx]
  hi := mem[pGamOffs + (topIdx + 1)]
  gLen := hi - lo
  d1 := copyOff(pGamFlat, lo, pGamTop, 0, gLen)
  pCycA := pScr
  pOnC := pCycA + capGam
  pKept := pOnC + F
  pNT2 := pKept + F
  F' := peelNear(pT0, pT1, pT2, pLab, F, pGamTop, gLen, fOut,
    pOnC, pSide, pCycA, pKept, pOTN, pNT0, pNT1, pNT2, pNLab, pMeta)
  encLen := emitMap(pNT0, pNT1, pNT2, pNLab, F', pEnc)
  mem[pMeta + 1] := gLen
  return F'
}

/-- Pure input record for `lcRunHostPeelNear`. -/
structure LcRunHostPeelNearIn where
  A_sph : NodeMap
  Γ : List (List ℕ)
  topIdx : ℕ
  fOut : ℕ
  hfOut : fOut < A_sph.F
  capGam : ℕ

/-- Top cycle `Γ_top = x.Γ.getD x.topIdx []`. -/
def LcRunHostPeelNearIn.Γ_top (x : LcRunHostPeelNearIn) : List ℕ :=
  x.Γ.getD x.topIdx []

/-- Output tuple `lcPeelDet x.A_sph (lcFlagsFin x.A_sph x.Γ_top) ⟨x.fOut, x.hfOut⟩`. -/
noncomputable def LcRunHostPeelNearIn.peel (x : LcRunHostPeelNearIn) :
    NodeMap × List ℕ × List ℕ × ℕ :=
  lcPeelDet x.A_sph (lcFlagsFin x.A_sph x.Γ_top) ⟨x.fOut, x.hfOut⟩

/-- Scratch size required by `lcRunHostPeelNear`. -/
def lcRunHostPeelNearScrSize (x : LcRunHostPeelNearIn) : ℕ :=
  x.capGam + 3 * x.A_sph.F

/-- Linear cost of `lcRunHostPeelNear`. -/
def lcRunHostPeelNearCost (x : LcRunHostPeelNearIn) : ℕ :=
  45 * x.Γ_top.length + lcPeelNearMapCost x.A_sph.F x.Γ_top.length + 142 * x.A_sph.F + 400

/-- Specification of `lcRunHostPeelNear`. -/
def lcRunHostPeelNearSpec (w : ℕ) : Spec LcRunHostPeelNearIn where
  pre := fun x args =>
    let F := x.A_sph.F
    let gt := x.Γ_top
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pGamFlat : ℕ) (pGamOffs : ℕ)
      (pGamTop : ℕ) (pSide : ℕ) (pOTN : ℕ) (pNT0 : ℕ) (pNT1 : ℕ) (pNLab : ℕ)
      (pMeta : ℕ) (pEnc : ℕ) (pScr : ℕ),
      ⌜args = [pT0, pT1, pT2, pLab, F, x.fOut, pGamFlat, pGamOffs, x.topIdx,
          pGamTop, x.capGam, pSide, pOTN, pNT0, pNT1, pNLab, pMeta, pEnc, pScr] ∧
        x.A_sph.IsValid ∧ x.A_sph.eulerChar = 2 ∧
        x.topIdx < x.Γ.length ∧ gt.length ≤ x.capGam ∧
        (∀ z ∈ gt, z < F) ∧ x.A_sph.toMap.IsCycle (lcFlagsFin x.A_sph gt) ∧
        F + 4 < 2 ^ w ∧
        pT0 + F < 2 ^ w ∧ pT1 + F < 2 ^ w ∧ pT2 + F < 2 ^ w ∧ pLab + F < 2 ^ w ∧
        pGamFlat + x.Γ.flatten.length < 2 ^ w ∧ pGamOffs + (x.Γ.length + 1) < 2 ^ w ∧
        pGamTop + x.capGam < 2 ^ w ∧
        pSide + F + F < 2 ^ w ∧ pOTN + F < 2 ^ w ∧
        pNT0 + F < 2 ^ w ∧ pNT1 + F < 2 ^ w ∧ pNLab + F < 2 ^ w ∧
        pMeta + 2 < 2 ^ w ∧ pEnc + (1 + 4 * F) < 2 ^ w ∧
        pScr + lcRunHostPeelNearScrSize x < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pT0 (mapT0Table x.A_sph.toMap) * Assn.list pT1 (mapT1Table x.A_sph.toMap) *
      Assn.list pT2 (mapT2Table x.A_sph.toMap) * Assn.list pLab (nodeMapLabEnc x.A_sph) *
      Assn.list pGamFlat x.Γ.flatten * Assn.list pGamOffs (csrListOffs x.Γ) *
      Assn.free pGamTop x.capGam *
      Assn.free pSide (F + F) * Assn.free pOTN F *
      Assn.free pNT0 F * Assn.free pNT1 F * Assn.free pNLab F *
      Assn.free pMeta 2 * Assn.free pEnc (1 + 4 * F) *
      Assn.free pScr (lcRunHostPeelNearScrSize x)
  post := fun x args ret =>
    let F := x.A_sph.F
    let gt := x.Γ_top
    let pl := x.peel
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pGamFlat : ℕ) (pGamOffs : ℕ)
      (pGamTop : ℕ) (pSide : ℕ) (pOTN : ℕ) (pNT0 : ℕ) (pNT1 : ℕ) (pNLab : ℕ)
      (pMeta : ℕ) (pEnc : ℕ) (pScr : ℕ),
      ⌜args = [pT0, pT1, pT2, pLab, F, x.fOut, pGamFlat, pGamOffs, x.topIdx,
          pGamTop, x.capGam, pSide, pOTN, pNT0, pNT1, pNLab, pMeta, pEnc, pScr] ∧
        ret = pl.1.F ∧ pl.1.F ≤ F ∧ pl.1.encode.length = 1 + 4 * pl.1.F⌝ *
      Assn.list pT0 (mapT0Table x.A_sph.toMap) * Assn.list pT1 (mapT1Table x.A_sph.toMap) *
      Assn.list pT2 (mapT2Table x.A_sph.toMap) * Assn.list pLab (nodeMapLabEnc x.A_sph) *
      Assn.list pGamFlat x.Γ.flatten * Assn.list pGamOffs (csrListOffs x.Γ) *
      Assn.list pGamTop gt * Assn.block (pGamTop + gt.length) (x.capGam - gt.length) *
      Assn.list pSide pl.2.1 * Assn.block (pSide + F) F *
      Assn.list pOTN pl.2.2.1 *
      Assn.list pNT0 (tab pl.1.F pl.1.t0N) * Assn.block (pNT0 + pl.1.F) (F - pl.1.F) *
      Assn.list pNT1 (tab pl.1.F pl.1.t1N) * Assn.block (pNT1 + pl.1.F) (F - pl.1.F) *
      Assn.list pNLab (tab pl.1.F pl.1.labN) * Assn.block (pNLab + pl.1.F) (F - pl.1.F) *
      Assn.list pMeta [pl.2.2.2, gt.length] *
      Assn.list pEnc pl.1.encode *
      Assn.block (pEnc + pl.1.encode.length) (1 + 4 * F - pl.1.encode.length) *
      Assn.block pScr (lcRunHostPeelNearScrSize x)

end

private lemma csr_slice_eq (xss : List (List ℕ)) {i : ℕ} (hi : i < xss.length) :
    ((xss.flatten).drop ((xss.take i).flatten.length)).take (xss.getD i []).length =
      xss.getD i [] := by
  rw [List.getD_eq_getElem xss [] hi]
  have hfl : xss.flatten = (xss.take i).flatten ++ (xss[i] ++ (xss.drop (i + 1)).flatten) := by
    have h1 : xss = xss.take i ++ xss[i] :: xss.drop (i + 1) := by
      have h2 := List.take_append_drop i xss
      rw [List.drop_eq_getElem_cons hi] at h2
      exact h2.symm
    conv_lhs => rw [h1]
    simp only [List.flatten_append, List.flatten_cons]
  rw [hfl, List.drop_left, List.take_left]

private lemma csrListOffs_getElem_eq (xss : List (List ℕ)) {i : ℕ} (hi : i ≤ xss.length) :
    (csrListOffs xss)[i]'(by simp [csrListOffs]; wr_omega) = (xss.take i).flatten.length := by
  have h1 := congrArg (fun l => l[i]?) (glue_tab_csrListOffs xss)
  simp only [List.getElem?_eq_getElem (show i < (tab (xss.length + 1) _).length by simp [tab]; wr_omega),
    List.getElem?_eq_getElem (show i < (csrListOffs xss).length by simp [csrListOffs]; wr_omega),
    Option.some.injEq] at h1
  rw [← h1]; simp [tab]

private lemma peel_F_le'' (M : NodeMap) (C : List (Fin M.F)) (f : Fin M.F) :
    (lcPeelDet M C f).1.F ≤ M.F := by
  unfold lcPeelDet; dsimp only [concretePeelMap, keptFlagsBySide]
  calc ((List.finRange M.F).filter _).length ≤ (List.finRange M.F).length :=
        List.length_filter_le _ _
    _ = M.F := List.length_finRange

private lemma lcFlagsFin_len_of_lt' (M : NodeMap) (Φ : List ℕ) (hΦ : ∀ z ∈ Φ, z < M.F) :
    (lcFlagsFin M Φ).length = Φ.length := by
  induction Φ with
  | nil => simp [lcFlagsFin]
  | cons a tl _ =>
    have ha : a < M.F := hΦ a (by simp)
    have htl : ∀ z ∈ tl, z < M.F := fun z hz => hΦ z (by simp [hz])
    simp [lcFlagsFin, ha]; exact htl

set_option maxHeartbeats 2400000 in
public theorem lcRunHostPeelNear_meets {w : ℕ} {p : Program}
    {fn copyOff peelNear emitMap : ℕ}
    (hp : p.procs[fn]? = some (lcRunHostPeelNear copyOff peelNear emitMap))
    (hCopy : Meets w p copyOff ((layerCopyOffSpec w).withCost fun x _ => 45 * x.2.2.1 + 20))
    (hNear : Meets w p peelNear ((lcPeelNearMapSpec w).withCost fun x _ =>
      lcPeelNearMapCost x.A_sph.F x.Γ_top.length))
    (hEmit : Meets w p emitMap ((bandEmitEncodedMapSpec w).withCost fun x _ => 140 * x.1.F + 50)) :
    Meets w p fn ((lcRunHostPeelNearSpec w).withCost fun x _ => lcRunHostPeelNearCost x) := by
  sep_enter x with hVal hχ hTop hgtCap hgtF hCyc hFw
    hp0 hp1 hp2 hpL hpGF hpGO hpGT hpSi hpOT hpN0 hpN1 hpNL hpMt hpEn hpScr hw2
  wr_set F := x.A_sph.F
  wr_set gt := x.Γ_top
  wr_set C := lcFlagsFin x.A_sph gt
  wr_set pl := lcPeelDet x.A_sph C ⟨x.fOut, x.hfOut⟩
  have hgtL : C.length = gt.length := lcFlagsFin_len_of_lt' x.A_sph gt hgtF
  have hplF : pl.1.F ≤ F := peel_F_le'' x.A_sph C ⟨x.fOut, x.hfOut⟩
  have hEncL : pl.1.encode.length = 1 + 4 * pl.1.F := by
    simp [NodeMap.encode, Map.encode]; wr_omega
  have hOffsL : (csrListOffs x.Γ).length = x.Γ.length + 1 := by simp [csrListOffs]
  have hloEq : (csrListOffs x.Γ)[x.topIdx]'(by wr_omega) = (x.Γ.take x.topIdx).flatten.length :=
    csrListOffs_getElem_eq x.Γ (le_of_lt hTop)
  have hgtEq : x.Γ[x.topIdx] = gt := by
    simp only [gt, LcRunHostPeelNearIn.Γ_top, List.getD_eq_getElem x.Γ [] hTop]
  have hhiEq : (csrListOffs x.Γ)[x.topIdx + 1]'(by wr_omega) =
      (x.Γ.take x.topIdx).flatten.length + gt.length := by
    rw [csrListOffs_getElem_eq x.Γ (Nat.succ_le_of_lt hTop),
      List.take_succ_eq_append_getElem hTop, List.flatten_append, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.length_append, hgtEq]
  have hhiLe : (x.Γ.take x.topIdx).flatten.length + gt.length ≤ x.Γ.flatten.length := by
    have h1 : x.Γ = x.Γ.take (x.topIdx + 1) ++ x.Γ.drop (x.topIdx + 1) :=
      (List.take_append_drop _ _).symm
    have h2 := congrArg (fun l => l.flatten.length) h1
    rw [List.flatten_append, List.length_append, List.take_succ_eq_append_getElem hTop,
      List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.length_append, hgtEq] at h2
    wr_omega
  -- Split `pGamTop`, `pMeta`, `pEnc`, `pScr` and convert `pSide` to `Assn.tank`
  sep_apply (show Assn.free pGamTop x.capGam =
      Assn.list pGamTop (List.replicate gt.length 0) *
      Assn.free (pGamTop + gt.length) (x.capGam - gt.length) by
    have hsz : x.capGam = gt.length + (x.capGam - gt.length) := by wr_omega
    conv_lhs => rw [hsz]
    simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate])
  sep_apply (show Assn.free pMeta 2 = Assn.free pMeta 1 * Assn.free (pMeta + 1) 1 by
    simp only [Assn.free, show (2 : ℕ) = 1 + 1 from rfl, List.replicate_add, Assn.list_append,
      List.length_replicate])
  sep_apply (show Assn.free pSide (F + F) = Assn.tank pSide (F + F + 0) * $ (-((F + F : ℕ) : ℤ)) by
    rw [Nat.add_zero, Assn.tank, mul_assoc, Assn.credits_mul_credits_neg, mul_one])
  sep_apply (show Assn.free pEnc (1 + 4 * F) =
      Assn.free pEnc (1 + 4 * pl.1.F) *
      Assn.free (pEnc + (1 + 4 * pl.1.F)) (1 + 4 * F - (1 + 4 * pl.1.F)) by
    have hsz : 1 + 4 * F = (1 + 4 * pl.1.F) + (1 + 4 * F - (1 + 4 * pl.1.F)) := by wr_omega
    conv_lhs => rw [hsz]
    simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate,
      List.length_append])
  sep_apply (show Assn.free pScr (lcRunHostPeelNearScrSize x) =
      Assn.free pScr x.capGam *
      Assn.free (pScr + x.capGam) F *
      Assn.free (pScr + x.capGam + F) F *
      Assn.free (pScr + x.capGam + F + F) F by
    have hsz : lcRunHostPeelNearScrSize x = x.capGam + F + F + F := by
      simp [lcRunHostPeelNearScrSize, F]; wr_omega
    rw [hsz]
    simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate, Nat.add_assoc]
    ac_rfl)
  sep_apply (show Assn.free pScr x.capGam =
      Assn.free pScr gt.length * Assn.free (pScr + gt.length) (x.capGam - gt.length) by
    have hsz : x.capGam = gt.length + (x.capGam - gt.length) := by wr_omega
    conv_lhs => rw [hsz]
    simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate])
  -- 1. Read `lo`, `hi`, `gLen` and call `copyOff`
  have hScrUnf : lcRunHostPeelNearScrSize x = x.capGam + 3 * F := rfl
  sep_step; sep_step; sep_step
  rw [hloEq, hhiEq] at *
  have hsubEq : (x.Γ.take x.topIdx).flatten.length + gt.length - (x.Γ.take x.topIdx).flatten.length =
      gt.length := by wr_omega
  sep_step from (x.Γ.flatten, (x.Γ.take x.topIdx).flatten.length, gt.length,
    List.replicate gt.length 0, 0)
  -- Simplify copied buffer to `gt`
  have hcopied : (List.replicate gt.length 0).take 0 ++
      (x.Γ.flatten.drop (x.Γ.take x.topIdx).flatten.length).take gt.length ++
      (List.replicate gt.length 0).drop (0 + gt.length) = gt := by
    simp only [List.take_zero, List.nil_append, Nat.zero_add, List.drop_replicate, Nat.sub_self,
      List.replicate_zero, List.append_nil]
    exact csr_slice_eq x.Γ hTop
  rw [hcopied]
  -- 2. Compute scratch pointers & call `peelNear`
  sep_step; sep_step; sep_step; sep_step
  sep_step from (⟨x.A_sph, gt, x.fOut, x.hfOut, 0⟩ : PeelNearInput)
  sep_apply (show Assn.tank (pSide + (F + F)) 0 = 1 by simp [Assn.tank, Assn.free])
  sep_apply (show Assn.list pNT0 (mapT0Table pl.1.toMap) = Assn.list pNT0 (tab pl.1.F pl.1.t0N) by
    rw [mapT0Table_eq_tab])
  sep_apply (show Assn.list pNT1 (mapT1Table pl.1.toMap) = Assn.list pNT1 (tab pl.1.F pl.1.t1N) by
    rw [mapT1Table_eq_tab])
  sep_apply (show Assn.list pNT2 (mapT2Table pl.1.toMap) = Assn.list pNT2 (tab pl.1.F pl.1.t2N) by
    rw [mapT2Table_eq_tab])
  sep_apply (show Assn.list pNLab (nodeMapLabEnc pl.1) = Assn.list pNLab (tab pl.1.F pl.1.labN) from rfl)
  -- 3. Call `emitMap`
  sep_step from (pl.1, pl.1.F)
  -- 4. Store `gLen` at `pMeta + 1`
  sep_apply (show Assn.free (pMeta + 1) 1 = Assn.list (pMeta + 1) [0] from rfl)
  sep_step
  sep_apply (show Assn.list pMeta [pl.2.2.2] * Assn.list (pMeta + 1) [gt.length] =
      Assn.list pMeta [pl.2.2.2, gt.length] by
    exact (Assn.list_append pMeta [pl.2.2.2] [gt.length]).symm)
  -- Fold kept tails and scratch into `Assn.block`
  have hfb : ∀ a n, Assn.free a n ≤ Assn.block a n := fun a n =>
    Assn.list_le_block (a := a) (l := List.replicate n 0) List.length_replicate
  sep_apply (hfb (pGamTop + gt.length) (x.capGam - gt.length))
  sep_apply (hfb (pNT0 + pl.1.F) (F - pl.1.F))
  sep_apply (hfb (pNT1 + pl.1.F) (F - pl.1.F))
  sep_apply (hfb (pNLab + pl.1.F) (F - pl.1.F))
  sep_apply (show Assn.free (pEnc + (1 + 4 * pl.1.F)) (1 + 4 * F - (1 + 4 * pl.1.F)) ≤
      Assn.block (pEnc + pl.1.encode.length) (1 + 4 * F - pl.1.encode.length) by
    rw [hEncL]; exact hfb _ _)
  have hcycAL : ((alignCycleBySideDet x.A_sph.toMap C pl.2.1).map Fin.val).length = gt.length := by
    simp only [List.length_map, alignCycleBySideDet]; exact hgtL
  have honCL : (cycleMarkArray x.A_sph.toMap C).length = F := by
    simp [cycleMarkArray, F]
  have hkeptL : ((keptFlagsBySide x.A_sph.toMap pl.2.1).map Fin.val).length = pl.1.F := by
    simp [pl, lcPeelDet, concretePeelMap]
  sep_apply (Assn.list_le_block (a := pScr) (n := gt.length) hcycAL)
  sep_apply (hfb (pScr + gt.length) (x.capGam - gt.length))
  sep_apply (Assn.list_le_block (a := pScr + x.capGam) (n := F) honCL)
  sep_apply (Assn.list_le_block (a := pScr + x.capGam + F) (n := pl.1.F) hkeptL)
  sep_apply (hfb (pScr + x.capGam + F + pl.1.F) (F - pl.1.F))
  sep_apply (Assn.list_le_block (a := pNT2) (n := pl.1.F) (surf_length_tab _ _))
  sep_apply (hfb (pNT2 + pl.1.F) (F - pl.1.F))
  sep_apply (show Assn.block pScr gt.length * Assn.block (pScr + gt.length) (x.capGam - gt.length) =
      Assn.block pScr x.capGam by rw [← Assn.block_add]; congr 1; wr_omega)
  sep_apply (show Assn.block (pScr + x.capGam + F) pl.1.F *
        Assn.block (pScr + x.capGam + F + pl.1.F) (F - pl.1.F) =
      Assn.block (pScr + x.capGam + F) F by rw [← Assn.block_add]; congr 1; wr_omega)
  sep_apply (show Assn.block pNT2 pl.1.F * Assn.block (pNT2 + pl.1.F) (F - pl.1.F) =
      Assn.block pNT2 F by rw [← Assn.block_add]; congr 1; wr_omega)
  sep_apply (show
      Assn.block pScr x.capGam *
      Assn.block (pScr + x.capGam) F *
      Assn.block (pScr + x.capGam + F) F *
      Assn.block pNT2 F =
      Assn.block pScr (lcRunHostPeelNearScrSize x) by
    rw [hpNT2, hpOnC]
    rw [← Assn.block_add pScr x.capGam F,
      Nat.add_assoc pScr x.capGam F, ← Assn.block_add pScr _ F,
      Nat.add_assoc pScr _ F, ← Assn.block_add pScr _ F]
    congr 1; simp [lcRunHostPeelNearScrSize, F]; wr_omega)
  dsimp only [lcRunHostPeelNearSpec, LcRunHostPeelNearIn.peel, lcRunHostPeelNearCost]
  sep_run
  dsimp only [gt]; wr_omega

end MinorDecomp
