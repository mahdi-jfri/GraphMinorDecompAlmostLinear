module

public import MinorDecomp.Nest.BandAlgoLetterBuildPaste
public import MinorDecomp.Nest.BandAlgoCropMain
public import MinorDecomp.Nest.BandAlgoRectMain
public import WordRAM.Module
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax

/-!
# Self-Contained Deterministic Word-RAM Module for the letter build (`BandAlgoLetterBuildMain`)

Completes the letter build of the deterministic linear-time Word-RAM program of Lemma 10.7
(`lem:band-step` of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026)):

1. `lbSplitChild` (`"lb.splitChild"`): splits child sphere `A` at `Γ 0 (3n+1)` via
   `Wall.peelMapSide` (certified `NodeMapIso` to `A.splitSide` by `peelMapDetIso`), compacts the
   child society `(S_c, vEmb, eEmb)` in ascending vertex/edge order (`cropAscCompact`,
   `cropCompactGraph`, `cropMapIdxSlice`), and pulls back the peeled map's node labels to
   `Fin S_c.graph.n` (`rectRelabelLab`).
2. `bandLetterBuild` (`"bandLetterBuild"`): orchestrates `lbSplitChild`, in-place host hole fill
   (`lbFillHostHole` emitting `(letterFillHostDet H holeIdx Vh Eh).encode`), and
   `lbEmitEncParts5` emitting `lemma107Words Zl B_det vEmb eEmb cyl'`.
3. `bandLetterBuildMod : Module String`: uniform deterministic module exporting `"lb.pasteStep"`,
   `"lb.paste3"`, `"lb.paste4"`, `"lb.paste8"`, `"lb.splitChild"`, `"lb.fillHostHole"`,
   `"lb.emitEncParts5"`, and `"bandLetterBuild"`, with `NoRand`, `names.Nodup`, computable linear
   time, and direct `< 2 ^ w` preconditions.
4. `bandLetterBuild_certifies_cross` / `bandLetterBuild_certifies_handle`: connects Item 1's
   `LetterCrossGiven` / `LetterHandleGiven` and `bandLetterBuild`'s emitted word list directly to
   `IsLemma107Answer wallBandStepD idx out`.
-/

namespace MinorDecomp.Nest

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp MinorDecomp.Wall

private lemma free_split_le (p a b : ℕ) (hab : a ≤ b) :
    Assn.free p b = Assn.free p a * Assn.free (p + a) (b - a) := by
  have hrep : List.replicate b 0 = List.replicate a 0 ++ List.replicate (b - a) 0 := by
    rw [← List.replicate_add, Nat.add_sub_cancel' hab]
  rw [Assn.free, Assn.free, Assn.free, hrep, Assn.list_append, List.length_replicate]

/-! ## 3. `lbSplitChild`: Split Child Sphere at `Γ 0 (3n+1)` and Compact Child Society -/

@[expose] public section

/-- Split child sphere `A` along `Γ = Γ 0 (3n+1)` toward `f_side` (`Wall.peelMapSide`), compact
the child society `(S_c, vEmb, eEmb)` in ascending vertex/edge order (`cropAscCompact`,
`cropCompactGraph`, `cropMapIdxSlice`), and relabel the peeled map's node labels to `Fin S_c.graph.n`
(`rectRelabelLab`). Writes `[F', n', m', gOutLen]` to `pMeta` and returns `F'`. -/
wram_def lbSplitChild (peelSideP ascCompactP compactGraphP mapSliceP relabelLabP : ℕ)
    (pT0, pT1, pT2, pLab, F, pCyc, cLen, fSide,
     pOnC, pTank, pCycA, pKeptF, pOTN, pNT0, pNT1, pNT2, pNLab, pRelLab,
     pG, n, m, pVMask, pEMask, pKeptV, pVInv, pKeptE, pEInv, pGOut,
     pOm, omLen, pSitesOut, pMeta) {
  F' := peelSideP(pT0, pT1, pT2, pLab, F, pCyc, cLen, fSide,
    pOnC, pTank, pCycA, pKeptF, pOTN, pNT0, pNT1, pNT2, pNLab)
  n' := ascCompactP(pVMask, n, pKeptV, pVInv)
  if 0 < n {
    mem[pVInv + 0] := 0
  }
  m' := ascCompactP(pEMask, m, pKeptE, pEInv)
  gOutLen := compactGraphP(pG, pKeptE, m', n', pVInv, pGOut)
  tmpS := mapSliceP(pOm, 0, omLen, pVInv, pSitesOut)
  tmpL := relabelLabP(pNLab, F', pVInv, pRelLab)
  mem[pMeta + 0] := F'
  mem[pMeta + 1] := n'
  mem[pMeta + 2] := m'
  mem[pMeta + 3] := gOutLen
  return F'
}

structure SplitChildInput where
  A : NodeMap
  Γ : List (Fin A.F)
  f_side : Fin A.F
  rTank : ℕ
  G : Graph
  vMask : List ℕ
  eMask : List ℕ
  Ω_c : List ℕ

def lbSplitChildCost (x : SplitChildInput) : ℕ :=
  peelMapSideCost x.A.F x.Γ.length +
  cropAscCompactCost x.G.n + cropAscCompactCost x.G.m +
  cropCompactGraphCost x.G.m + cropMapIdxSliceCost x.Ω_c.length +
  rectRelabelLabCost x.A.F + 400

def lbSplitChildSpec (w : ℕ) : Spec SplitChildInput where
  pre := fun x args =>
    let F := x.A.F
    let keptE := ascCompactList x.G.m x.eMask
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pCyc : ℕ)
      (pOnC : ℕ) (pTank : ℕ) (pCycA : ℕ) (pKeptF : ℕ) (pOTN : ℕ)
      (pNT0 : ℕ) (pNT1 : ℕ) (pNT2 : ℕ) (pNLab : ℕ) (pRelLab : ℕ)
      (pG : ℕ) (pVMask : ℕ) (pEMask : ℕ) (pKeptV : ℕ) (pVInv : ℕ)
      (pKeptE : ℕ) (pEInv : ℕ) (pGOut : ℕ)
      (pOm : ℕ) (pSitesOut : ℕ) (pMeta : ℕ),
      ⌜args = [pT0, pT1, pT2, pLab, F, pCyc, x.Γ.length, x.f_side.1,
               pOnC, pTank, pCycA, pKeptF, pOTN, pNT0, pNT1, pNT2, pNLab, pRelLab,
               pG, x.G.n, x.G.m, pVMask, pEMask, pKeptV, pVInv, pKeptE, pEInv, pGOut,
               pOm, x.Ω_c.length, pSitesOut, pMeta] ∧
        2 < 2 ^ w ∧
        x.A.IsValid ∧ x.A.eulerChar = 2 ∧ x.A.toMap.IsCycle x.Γ ∧
        x.vMask.length = x.G.n ∧ x.eMask.length = x.G.m ∧
        (∀ z : Fin F, (x.A.lab z).getD 0 < x.G.n) ∧
        (∀ e ∈ keptE, ∃ h : e < x.G.m,
          (x.G.edge ⟨e, h⟩).1 < x.G.n ∧ (x.G.edge ⟨e, h⟩).2 < x.G.n ∧
          x.vMask.getD (x.G.edge ⟨e, h⟩).1 0 ≠ 0 ∧ x.vMask.getD (x.G.edge ⟨e, h⟩).2 0 ≠ 0) ∧
        (∀ v ∈ x.Ω_c, v < x.G.n ∧ x.vMask.getD v 0 ≠ 0) ∧
        pT0 + F < 2 ^ w ∧ pT1 + F < 2 ^ w ∧ pT2 + F < 2 ^ w ∧ pLab + F < 2 ^ w ∧
        pCyc + x.Γ.length < 2 ^ w ∧ pOnC + F < 2 ^ w ∧ pTank + F + F < 2 ^ w ∧
        pCycA + x.Γ.length < 2 ^ w ∧ pKeptF + F < 2 ^ w ∧ pOTN + F < 2 ^ w ∧
        pNT0 + F < 2 ^ w ∧ pNT1 + F < 2 ^ w ∧ pNT2 + F < 2 ^ w ∧ pNLab + F < 2 ^ w ∧
        pRelLab + F < 2 ^ w ∧
        pG + x.G.encode.length < 2 ^ w ∧ pVMask + x.G.n < 2 ^ w ∧ pEMask + x.G.m < 2 ^ w ∧
        pKeptV + x.G.n < 2 ^ w ∧ pVInv + x.G.n < 2 ^ w ∧
        pKeptE + x.G.m < 2 ^ w ∧ pEInv + x.G.m < 2 ^ w ∧
        pGOut + (2 + 2 * x.G.m) < 2 ^ w ∧
        pOm + x.Ω_c.length < 2 ^ w ∧ pSitesOut + x.Ω_c.length < 2 ^ w ∧
        pMeta + 4 < 2 ^ w⌝ *
      Assn.list pT0 (mapT0Table x.A.toMap) * Assn.list pT1 (mapT1Table x.A.toMap) *
      Assn.list pT2 (mapT2Table x.A.toMap) * Assn.list pLab (nodeMapLabTable x.A) *
      Assn.list pCyc (x.Γ.map Fin.val) *
      Assn.free pOnC F * Assn.tank pTank (F + F + x.rTank) *
      Assn.free pCycA x.Γ.length * Assn.free pKeptF F * Assn.free pOTN F *
      Assn.free pNT0 F * Assn.free pNT1 F * Assn.free pNT2 F * Assn.free pNLab F *
      Assn.free pRelLab F *
      Assn.list pG x.G.encode * Assn.list pVMask x.vMask * Assn.list pEMask x.eMask *
      Assn.free pKeptV x.G.n * Assn.free pVInv x.G.n *
      Assn.free pKeptE x.G.m * Assn.free pEInv x.G.m *
      Assn.free pGOut (2 + 2 * x.G.m) *
      Assn.list pOm x.Ω_c * Assn.free pSitesOut x.Ω_c.length * Assn.free pMeta 4
  post := fun x args ret =>
    let F := x.A.F
    let C' := x.A.toMap.alignCycleToSide x.Γ x.f_side
    let keptV := ascCompactList x.G.n x.vMask
    let keptE := ascCompactList x.G.m x.eMask
    let S_c := compactSocietyDet x.G x.vMask x.eMask x.Ω_c
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pCyc : ℕ)
      (pOnC : ℕ) (pTank : ℕ) (pCycA : ℕ) (pKeptF : ℕ) (pOTN : ℕ)
      (pNT0 : ℕ) (pNT1 : ℕ) (pNT2 : ℕ) (pNLab : ℕ) (pRelLab : ℕ)
      (pG : ℕ) (pVMask : ℕ) (pEMask : ℕ) (pKeptV : ℕ) (pVInv : ℕ)
      (pKeptE : ℕ) (pEInv : ℕ) (pGOut : ℕ)
      (pOm : ℕ) (pSitesOut : ℕ) (pMeta : ℕ)
      (side : List ℕ) (vInv : List ℕ) (eInv : List ℕ),
      let keptF := keptFlagsBySide x.A.toMap side
      let M_c := concretePeelMap x.A C' keptF
      ⌜args = [pT0, pT1, pT2, pLab, F, pCyc, x.Γ.length, x.f_side.1,
               pOnC, pTank, pCycA, pKeptF, pOTN, pNT0, pNT1, pNT2, pNLab, pRelLab,
               pG, x.G.n, x.G.m, pVMask, pEMask, pKeptV, pVInv, pKeptE, pEInv, pGOut,
               pOm, x.Ω_c.length, pSitesOut, pMeta] ∧
        ret = M_c.F ∧ side.length = F ∧
        (∀ z : Fin F, side.getD z.1 0 = 1 ↔ x.A.toMap.SameFaceSide x.Γ x.f_side z) ∧
        vInv.length = x.G.n ∧ eInv.length = x.G.m ∧
        (∀ v < x.G.n, x.vMask.getD v 0 ≠ 0 → vInv.getD v 0 = keptV.idxOf v) ∧
        (∀ e < x.G.m, x.eMask.getD e 0 ≠ 0 → eInv.getD e 0 = keptE.idxOf e)⌝ *
      Assn.list pT0 (mapT0Table x.A.toMap) * Assn.list pT1 (mapT1Table x.A.toMap) *
      Assn.list pT2 (mapT2Table x.A.toMap) * Assn.list pLab (nodeMapLabTable x.A) *
      Assn.list pCyc (x.Γ.map Fin.val) *
      Assn.list pOnC (cycleMarkArray x.A.toMap x.Γ) *
      Assn.list pTank side * Assn.block (pTank + F) F * Assn.tank (pTank + (F + F)) x.rTank *
      Assn.list pCycA (C'.map Fin.val) *
      Assn.list pKeptF (keptF.map Fin.val) * Assn.free (pKeptF + M_c.F) (F - M_c.F) *
      Assn.list pOTN (oldToNewTable x.A.toMap side) *
      Assn.list pNT0 (mapT0Table M_c.toMap) * Assn.free (pNT0 + M_c.F) (F - M_c.F) *
      Assn.list pNT1 (mapT1Table M_c.toMap) * Assn.free (pNT1 + M_c.F) (F - M_c.F) *
      Assn.list pNT2 (mapT2Table M_c.toMap) * Assn.free (pNT2 + M_c.F) (F - M_c.F) *
      Assn.list pNLab (nodeMapLabTable M_c) * Assn.free (pNLab + M_c.F) (F - M_c.F) *
      Assn.list pRelLab (nodeMapLabTable (relabelNodeMap M_c fun u => vInv.getD u 0)) *
      Assn.free (pRelLab + M_c.F) (F - M_c.F) *
      Assn.list pG x.G.encode * Assn.list pVMask x.vMask * Assn.list pEMask x.eMask *
      Assn.list pKeptV keptV * Assn.free (pKeptV + keptV.length) (x.G.n - keptV.length) *
      Assn.list pVInv vInv *
      Assn.list pKeptE keptE * Assn.free (pKeptE + keptE.length) (x.G.m - keptE.length) *
      Assn.list pEInv eInv *
      Assn.list pGOut S_c.graph.encode *
      Assn.free (pGOut + (2 + 2 * keptE.length)) (2 + 2 * x.G.m - (2 + 2 * keptE.length)) *
      Assn.list pOm x.Ω_c * Assn.list pSitesOut S_c.sites *
      Assn.list pMeta [M_c.F, keptV.length, keptE.length, 2 + 2 * keptE.length]

end

set_option maxHeartbeats 800000 in
public theorem lbSplitChild_meets {w : ℕ} {p : Program}
    {fn peelSideP ascCompactP compactGraphP mapSliceP relabelLabP : ℕ}
    (hp : p.procs[fn]? = some (lbSplitChild peelSideP ascCompactP compactGraphP mapSliceP relabelLabP))
    (hPeel : 2 < 2 ^ w → Meets w p peelSideP ((peelMapSideSpec w).withCost fun s _ =>
      peelMapSideCost s.M.F s.C.length))
    (hAsc : 2 < 2 ^ w → Meets w p ascCompactP ((cropAscCompactSpec w).withCost fun x _ =>
      cropAscCompactCost x.1))
    (hCG : 2 < 2 ^ w → Meets w p compactGraphP ((cropCompactGraphSpec w).withCost fun x _ =>
      cropCompactGraphCost (ascCompactList x.G.m x.eMask).length))
    (hMap : 2 < 2 ^ w → Meets w p mapSliceP ((cropMapIdxSliceSpec w).withCost fun x _ =>
      cropMapIdxSliceCost x.len))
    (hRel : Meets w p relabelLabP ((rectRelabelLabSpec w).withCost fun x _ =>
      rectRelabelLabCost x.1.F)) :
    Meets w p fn ((lbSplitChildSpec w).withCost fun x _ => lbSplitChildCost x) := by
  sep_enter x with hw2 hAval hAchi hAcyc hvMaskL heMaskL hAlabLt hkeptE hΩok
    hpT0 hpT1 hpT2 hpLab hpCyc hpOnC hpTank hpCycA hpKeptF hpOTN
    hpNT0 hpNT1 hpNT2 hpNLab hpRelLab hpG hpVM hpEM hpKV hpVI hpKE hpEI hpGOut
    hpOm hpSOut hpMeta
  have hPeel' := hPeel hw2
  have hAsc' := hAsc hw2
  have hCG' := hCG hw2
  have hMap' := hMap hw2
  dsimp only [lbSplitChildCost]
  wr_set keptV := ascCompactList x.G.n x.vMask
  wr_set keptE := ascCompactList x.G.m x.eMask
  have hKV_le : keptV.length ≤ x.G.n := by
    dsimp only [keptV, ascCompactList]; exact le_trans (List.length_filter_le _ _) (by simp)
  have hKE_le : keptE.length ≤ x.G.m := by
    dsimp only [keptE, ascCompactList]; exact le_trans (List.length_filter_le _ _) (by simp)
  have hKE_le' : (ascCompactList x.G.m x.eMask).length ≤ x.G.m := hKE_le
  have hsplitGOut := free_split_le pGOut (2 + 2 * keptE.length) (2 + 2 * x.G.m) (by wr_omega)
  have hfreeMeta : Assn.free pMeta 4 = Assn.list pMeta [0, 0, 0, 0] := by simp [Assn.free]
  sep_apply hsplitGOut; sep_apply hfreeMeta
  sep_step from (⟨x.A, x.Γ, x.f_side, x.rTank⟩ : PeelMapInput)
  sep_step from (⟨x.G.n, x.vMask⟩ : ℕ × List ℕ)
  -- Helper: setting `inv[0] := 0` when `0 < x.G.n` preserves `inv[v] = keptV.idxOf v` for all kept `v`
  -- and guarantees `inv'[0] = 0` unconditionally for `rectRelabelLab`.
  have hidx0 : 0 < x.G.n → x.vMask.getD 0 0 ≠ 0 → keptV.idxOf 0 = 0 := fun h0 hm0 => by
    have hmem0 : 0 ∈ keptV := (mem_ascCompactList x.G.n x.vMask 0).mpr ⟨h0, hm0⟩
    have hsort : keptV.Pairwise (· < ·) := by
      dsimp only [keptV, ascCompactList]; exact List.pairwise_lt_range.filter _
    have h0_lt := List.idxOf_lt_length_of_mem hmem0
    by_contra hne
    have hlt := List.pairwise_iff_getElem.mp hsort 0 (keptV.idxOf 0)
      (List.length_pos_of_mem hmem0) h0_lt (by wr_omega)
    rw [List.getElem_idxOf h0_lt] at hlt
    wr_omega
  wr_set vInv0 : List ℕ := if 0 < x.G.n then inv.set 0 0 else inv
  have hvInv0_len : vInv0.length = x.G.n := by
    dsimp only [vInv0]; split_ifs <;> simp [h_4]
  have hvInv0_get0 : vInv0.getD 0 0 = 0 := by
    dsimp only [vInv0]
    split_ifs with h0
    · rw [List.getD_eq_getElem _ _ (by simp [h_4, h0]), List.getElem_set_self]
    · rw [List.getD_eq_default _ _ (by wr_omega)]
  have hvInv0_spec : ∀ v < x.G.n, x.vMask.getD v 0 ≠ 0 → vInv0.getD v 0 = keptV.idxOf v := by
    intro v hv hmv
    dsimp only [vInv0]
    split_ifs with h0
    · by_cases hv0 : v = 0
      · subst hv0
        rw [List.getD_eq_getElem _ _ (by simp [h_4, h0]), List.getElem_set_self, hidx0 h0 hmv]
      · rw [List.getD_eq_getElem _ _ (by simp [h_4, hv]), List.getElem_set_ne (by wr_omega),
          ← List.getD_eq_getElem inv 0 (by wr_omega)]
        exact h_5 v hv hmv
    · exact h_5 v hv hmv
  sep_step
  · -- Branch `0 < x.G.n`: store `0` at `pVInv + 0`, then normalize `inv.set 0 0` to `vInv0`.
    have hvInv0_eq : inv.set 0 0 = vInv0 := by simp [vInv0, hcond]
    sep_step
    rw [hvInv0_eq]
    sep_step from (⟨x.G.m, x.eMask⟩ : ℕ × List ℕ)
    have hCG_edges : ∀ e ∈ keptE, ∃ h : e < x.G.m,
        (x.G.edge ⟨e, h⟩).1 < x.G.n ∧ (x.G.edge ⟨e, h⟩).2 < x.G.n ∧
        vInv0.getD (x.G.edge ⟨e, h⟩).1 0 = keptV.idxOf (x.G.edge ⟨e, h⟩).1 ∧
        vInv0.getD (x.G.edge ⟨e, h⟩).2 0 = keptV.idxOf (x.G.edge ⟨e, h⟩).2 := by
      intro e he
      obtain ⟨h, h1, h2, hm1, hm2⟩ := hkeptE e he
      exact ⟨h, h1, h2, hvInv0_spec _ h1 hm1, hvInv0_spec _ h2 hm2⟩
    sep_step from (⟨x.G, x.vMask, x.eMask, vInv0⟩ : CompactGraphInput)
    have hΩ_lt_inv : ∀ v ∈ (x.Ω_c.drop 0).take x.Ω_c.length, v < vInv0.length := fun v hv => by
      have hv' : v ∈ x.Ω_c := List.mem_of_mem_drop (List.mem_of_mem_take hv)
      have := (hΩok v hv').1; wr_omega
    sep_step from (⟨x.Ω_c, 0, x.Ω_c.length, vInv0⟩ : MapIdxSliceInput)
    wr_set keptF := keptFlagsBySide x.A.toMap side
    wr_set M_c := concretePeelMap x.A (x.A.toMap.alignCycleToSide x.Γ x.f_side) keptF
    have hMc_le : M_c.F ≤ x.A.F := by
      dsimp only [M_c, concretePeelMap, keptF]
      rw [← keptFlagsPrefix_full]; exact keptFlagsPrefix_length_le x.A.toMap side x.A.F
    sep_apply (free_split_le pRelLab M_c.F x.A.F hMc_le)
    have hMc_labLt : ∀ z : Fin M_c.F, (M_c.lab z).getD 0 < vInv0.length := fun z => by
      change (x.A.lab keptF[z]).getD 0 < vInv0.length
      have := hAlabLt keptF[z]; wr_omega
    have hMc_none : ∀ z : Fin M_c.F, M_c.lab z = none → vInv0.getD 0 0 = 0 := fun _ _ => hvInv0_get0
    sep_step from (M_c, vInv0)
    sep_step; sep_step; sep_step; sep_step
    have hsites_eq : (((x.Ω_c.drop 0).take x.Ω_c.length).map fun v => vInv0.getD v 0) =
        (compactSocietyDet x.G x.vMask x.eMask x.Ω_c).sites := by
      simp only [List.drop_zero, List.take_length, compactSocietyDet]
      apply List.map_congr_left
      intro v hv
      exact hvInv0_spec v (hΩok v hv).1 (hΩok v hv).2
    have hMetaEq : (((([0, 0, 0, 0].set 0 F').set 1 n').set 2 m').set 3 gOutLen) =
        [M_c.F, keptV.length, keptE.length, 2 + 2 * keptE.length] := by
      simp [hF', hn', hm', hgOutLen, M_c, keptV, keptE]
    rw [hsites_eq, hMetaEq]
    have hcost_cg : cropCompactGraphCost (ascCompactList x.G.m x.eMask).length ≤ cropCompactGraphCost x.G.m := by
      dsimp only [cropCompactGraphCost]; wr_omega
    have hcost_rel : rectRelabelLabCost M_c.F ≤ rectRelabelLabCost x.A.F := by
      dsimp only [rectRelabelLabCost]; wr_omega
    sep_step
  · -- Branch `¬ (0 < x.G.n)`: `inv = vInv0`.
    have hvInv0_eq : inv = vInv0 := by simp [vInv0, hcond]
    sep_step
    rw [hvInv0_eq]
    sep_step from (⟨x.G.m, x.eMask⟩ : ℕ × List ℕ)
    have hCG_edges : ∀ e ∈ keptE, ∃ h : e < x.G.m,
        (x.G.edge ⟨e, h⟩).1 < x.G.n ∧ (x.G.edge ⟨e, h⟩).2 < x.G.n ∧
        vInv0.getD (x.G.edge ⟨e, h⟩).1 0 = keptV.idxOf (x.G.edge ⟨e, h⟩).1 ∧
        vInv0.getD (x.G.edge ⟨e, h⟩).2 0 = keptV.idxOf (x.G.edge ⟨e, h⟩).2 := by
      intro e he
      obtain ⟨h, h1, h2, hm1, hm2⟩ := hkeptE e he
      exact ⟨h, h1, h2, hvInv0_spec _ h1 hm1, hvInv0_spec _ h2 hm2⟩
    sep_step from (⟨x.G, x.vMask, x.eMask, vInv0⟩ : CompactGraphInput)
    have hΩ_lt_inv : ∀ v ∈ (x.Ω_c.drop 0).take x.Ω_c.length, v < vInv0.length := fun v hv => by
      have hv' : v ∈ x.Ω_c := List.mem_of_mem_drop (List.mem_of_mem_take hv)
      have := (hΩok v hv').1; wr_omega
    sep_step from (⟨x.Ω_c, 0, x.Ω_c.length, vInv0⟩ : MapIdxSliceInput)
    wr_set keptF := keptFlagsBySide x.A.toMap side
    wr_set M_c := concretePeelMap x.A (x.A.toMap.alignCycleToSide x.Γ x.f_side) keptF
    have hMc_le : M_c.F ≤ x.A.F := by
      dsimp only [M_c, concretePeelMap, keptF]
      rw [← keptFlagsPrefix_full]; exact keptFlagsPrefix_length_le x.A.toMap side x.A.F
    sep_apply (free_split_le pRelLab M_c.F x.A.F hMc_le)
    have hMc_labLt : ∀ z : Fin M_c.F, (M_c.lab z).getD 0 < vInv0.length := fun z => by
      change (x.A.lab keptF[z]).getD 0 < vInv0.length
      have := hAlabLt keptF[z]; wr_omega
    have hMc_none : ∀ z : Fin M_c.F, M_c.lab z = none → vInv0.getD 0 0 = 0 := fun _ _ => hvInv0_get0
    sep_step from (M_c, vInv0)
    sep_step; sep_step; sep_step; sep_step
    have hsites_eq : (((x.Ω_c.drop 0).take x.Ω_c.length).map fun v => vInv0.getD v 0) =
        (compactSocietyDet x.G x.vMask x.eMask x.Ω_c).sites := by
      simp only [List.drop_zero, List.take_length, compactSocietyDet]
      apply List.map_congr_left
      intro v hv
      exact hvInv0_spec v (hΩok v hv).1 (hΩok v hv).2
    have hMetaEq : (((([0, 0, 0, 0].set 0 F').set 1 n').set 2 m').set 3 gOutLen) =
        [M_c.F, keptV.length, keptE.length, 2 + 2 * keptE.length] := by
      simp [hF', hn', hm', hgOutLen, M_c, keptV, keptE]
    rw [hsites_eq, hMetaEq]
    have hcost_cg : cropCompactGraphCost (ascCompactList x.G.m x.eMask).length ≤ cropCompactGraphCost x.G.m := by
      dsimp only [cropCompactGraphCost]; wr_omega
    have hcost_rel : rectRelabelLabCost M_c.F ≤ rectRelabelLabCost x.A.F := by
      dsimp only [rectRelabelLabCost]; wr_omega
    sep_step

/-! ## 4. `bandLetterBuild`: The Letter-Build Driver -/

@[expose] public section

/-- The letter-build driver:
1. splits child sphere `A` at `Γ 0 (3n+1)` and compacts `(S_c, vEmb, eEmb)` (`lbSplitChild`),
2. fills the unique vortex cell `holeIdx` of host `H` in place with `(Vh, Eh)` (`lbFillHostHole`),
3. serializes `lemma107Words Zl B_det vEmb eEmb cyl'` (`lbEmitEncParts5`), returning its length. -/
wram_def bandLetterBuild (splitP fillP emit5P : ℕ)
    (pT0, pT1, pT2, pLab, F, pCyc, cLen, fSide,
     pOnC, pTank, pCycA, pKeptF, pOTN, pNT0, pNT1, pNT2, pNLab, pRelLab,
     pG, n, m, pVMask, pEMask, pKeptV, pVInv, pKeptE, pEInv, pGOut,
     pOm, omLen, pSitesOut, pMeta,
     pH, hLen, holeIdx, pVh, lenVh, pEh, lenEh, pBOut,
     pZl, lenZl, pCyl, lenCyl, pAnsOut) {
  F' := splitP(pT0, pT1, pT2, pLab, F, pCyc, cLen, fSide,
    pOnC, pTank, pCycA, pKeptF, pOTN, pNT0, pNT1, pNT2, pNLab, pRelLab,
    pG, n, m, pVMask, pEMask, pKeptV, pVInv, pKeptE, pEInv, pGOut,
    pOm, omLen, pSitesOut, pMeta)
  n' := mem[pMeta + 1]
  m' := mem[pMeta + 2]
  bLen := fillP(pH, hLen, holeIdx, pVh, lenVh, pEh, lenEh, pBOut)
  ansLen := emit5P(pZl, lenZl, pBOut, bLen, pKeptV, n', pKeptE, m', pCyl, lenCyl, pAnsOut)
  return ansLen
}

structure BandLetterBuildInput where
  split : SplitChildInput
  fill : FillHostHoleInput
  Zl : List ℕ
  cyl' : List ℕ

def BandLetterBuildInput.filledHost (x : BandLetterBuildInput) : Rendition :=
  letterFillHostDet x.fill.H x.fill.holeIdx.1 x.fill.Vh x.fill.Eh

def BandLetterBuildInput.answerWords (x : BandLetterBuildInput) : List ℕ :=
  lemma107Words x.Zl x.filledHost
    (ascCompactList x.split.G.n x.split.vMask)
    (ascCompactList x.split.G.m x.split.eMask)
    x.cyl'

def bandLetterBuildCost (x : BandLetterBuildInput) : ℕ :=
  lbSplitChildCost x.split +
  lbFillHostHoleCost x.fill.H.encode.length x.fill.Vh.length x.fill.Eh.length +
  lbEmitEncParts5Cost x.Zl.length x.filledHost.encode.length
    x.split.G.n x.split.G.m x.cyl'.length + 200

def bandLetterBuildSpec (w : ℕ) : Spec BandLetterBuildInput where
  pre := fun x args =>
    let F := x.split.A.F
    let keptE := ascCompactList x.split.G.m x.split.eMask
    let B := x.filledHost
    let ans := x.answerWords
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pCyc : ℕ)
      (pOnC : ℕ) (pTank : ℕ) (pCycA : ℕ) (pKeptF : ℕ) (pOTN : ℕ)
      (pNT0 : ℕ) (pNT1 : ℕ) (pNT2 : ℕ) (pNLab : ℕ) (pRelLab : ℕ)
      (pG : ℕ) (pVMask : ℕ) (pEMask : ℕ) (pKeptV : ℕ) (pVInv : ℕ)
      (pKeptE : ℕ) (pEInv : ℕ) (pGOut : ℕ)
      (pOm : ℕ) (pSitesOut : ℕ) (pMeta : ℕ)
      (pH : ℕ) (pVh : ℕ) (pEh : ℕ) (pBOut : ℕ)
      (pZl : ℕ) (pCyl : ℕ) (pAnsOut : ℕ),
      ⌜args = [pT0, pT1, pT2, pLab, F, pCyc, x.split.Γ.length, x.split.f_side.1,
               pOnC, pTank, pCycA, pKeptF, pOTN, pNT0, pNT1, pNT2, pNLab, pRelLab,
               pG, x.split.G.n, x.split.G.m, pVMask, pEMask, pKeptV, pVInv, pKeptE, pEInv, pGOut,
               pOm, x.split.Ω_c.length, pSitesOut, pMeta,
               pH, x.fill.H.encode.length, x.fill.holeIdx.1, pVh, x.fill.Vh.length,
               pEh, x.fill.Eh.length, pBOut,
               pZl, x.Zl.length, pCyl, x.cyl'.length, pAnsOut] ∧
        2 < 2 ^ w ∧
        x.split.A.IsValid ∧ x.split.A.eulerChar = 2 ∧ x.split.A.toMap.IsCycle x.split.Γ ∧
        x.split.vMask.length = x.split.G.n ∧ x.split.eMask.length = x.split.G.m ∧
        (∀ z : Fin F, (x.split.A.lab z).getD 0 < x.split.G.n) ∧
        (∀ e ∈ keptE, ∃ h : e < x.split.G.m,
          (x.split.G.edge ⟨e, h⟩).1 < x.split.G.n ∧ (x.split.G.edge ⟨e, h⟩).2 < x.split.G.n ∧
          x.split.vMask.getD (x.split.G.edge ⟨e, h⟩).1 0 ≠ 0 ∧
          x.split.vMask.getD (x.split.G.edge ⟨e, h⟩).2 0 ≠ 0) ∧
        (∀ v ∈ x.split.Ω_c, v < x.split.G.n ∧ x.split.vMask.getD v 0 ≠ 0) ∧
        pT0 + F < 2 ^ w ∧ pT1 + F < 2 ^ w ∧ pT2 + F < 2 ^ w ∧ pLab + F < 2 ^ w ∧
        pCyc + x.split.Γ.length < 2 ^ w ∧ pOnC + F < 2 ^ w ∧ pTank + F + F < 2 ^ w ∧
        pCycA + x.split.Γ.length < 2 ^ w ∧ pKeptF + F < 2 ^ w ∧ pOTN + F < 2 ^ w ∧
        pNT0 + F < 2 ^ w ∧ pNT1 + F < 2 ^ w ∧ pNT2 + F < 2 ^ w ∧ pNLab + F < 2 ^ w ∧
        pRelLab + F < 2 ^ w ∧
        pG + x.split.G.encode.length < 2 ^ w ∧ pVMask + x.split.G.n < 2 ^ w ∧
        pEMask + x.split.G.m < 2 ^ w ∧
        pKeptV + x.split.G.n < 2 ^ w ∧ pVInv + x.split.G.n < 2 ^ w ∧
        pKeptE + x.split.G.m < 2 ^ w ∧ pEInv + x.split.G.m < 2 ^ w ∧
        pGOut + (2 + 2 * x.split.G.m) < 2 ^ w ∧
        pOm + x.split.Ω_c.length < 2 ^ w ∧ pSitesOut + x.split.Ω_c.length < 2 ^ w ∧
        pMeta + 4 < 2 ^ w ∧
        pH + x.fill.H.encode.length < 2 ^ w ∧ pVh + x.fill.Vh.length < 2 ^ w ∧
        pEh + x.fill.Eh.length < 2 ^ w ∧ pBOut + B.encode.length < 2 ^ w ∧
        pZl + x.Zl.length < 2 ^ w ∧ pCyl + x.cyl'.length < 2 ^ w ∧
        pAnsOut + ans.length < 2 ^ w⌝ *
      Assn.list pT0 (mapT0Table x.split.A.toMap) * Assn.list pT1 (mapT1Table x.split.A.toMap) *
      Assn.list pT2 (mapT2Table x.split.A.toMap) * Assn.list pLab (nodeMapLabTable x.split.A) *
      Assn.list pCyc (x.split.Γ.map Fin.val) *
      Assn.free pOnC F * Assn.tank pTank (F + F + x.split.rTank) *
      Assn.free pCycA x.split.Γ.length * Assn.free pKeptF F * Assn.free pOTN F *
      Assn.free pNT0 F * Assn.free pNT1 F * Assn.free pNT2 F * Assn.free pNLab F *
      Assn.free pRelLab F *
      Assn.list pG x.split.G.encode * Assn.list pVMask x.split.vMask * Assn.list pEMask x.split.eMask *
      Assn.free pKeptV x.split.G.n * Assn.free pVInv x.split.G.n *
      Assn.free pKeptE x.split.G.m * Assn.free pEInv x.split.G.m *
      Assn.free pGOut (2 + 2 * x.split.G.m) *
      Assn.list pOm x.split.Ω_c * Assn.free pSitesOut x.split.Ω_c.length * Assn.free pMeta 4 *
      Assn.list pH x.fill.H.encode * Assn.list pVh x.fill.Vh * Assn.list pEh x.fill.Eh *
      Assn.free pBOut B.encode.length *
      Assn.list pZl x.Zl * Assn.list pCyl x.cyl' * Assn.free pAnsOut ans.length
  post := fun x args ret =>
    let F := x.split.A.F
    let C' := x.split.A.toMap.alignCycleToSide x.split.Γ x.split.f_side
    let keptV := ascCompactList x.split.G.n x.split.vMask
    let keptE := ascCompactList x.split.G.m x.split.eMask
    let S_c := compactSocietyDet x.split.G x.split.vMask x.split.eMask x.split.Ω_c
    let B := x.filledHost
    let ans := x.answerWords
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pCyc : ℕ)
      (pOnC : ℕ) (pTank : ℕ) (pCycA : ℕ) (pKeptF : ℕ) (pOTN : ℕ)
      (pNT0 : ℕ) (pNT1 : ℕ) (pNT2 : ℕ) (pNLab : ℕ) (pRelLab : ℕ)
      (pG : ℕ) (pVMask : ℕ) (pEMask : ℕ) (pKeptV : ℕ) (pVInv : ℕ)
      (pKeptE : ℕ) (pEInv : ℕ) (pGOut : ℕ)
      (pOm : ℕ) (pSitesOut : ℕ) (pMeta : ℕ)
      (pH : ℕ) (pVh : ℕ) (pEh : ℕ) (pBOut : ℕ)
      (pZl : ℕ) (pCyl : ℕ) (pAnsOut : ℕ)
      (side : List ℕ) (vInv : List ℕ) (eInv : List ℕ),
      let keptF := keptFlagsBySide x.split.A.toMap side
      let M_c := concretePeelMap x.split.A C' keptF
      ⌜args = [pT0, pT1, pT2, pLab, F, pCyc, x.split.Γ.length, x.split.f_side.1,
               pOnC, pTank, pCycA, pKeptF, pOTN, pNT0, pNT1, pNT2, pNLab, pRelLab,
               pG, x.split.G.n, x.split.G.m, pVMask, pEMask, pKeptV, pVInv, pKeptE, pEInv, pGOut,
               pOm, x.split.Ω_c.length, pSitesOut, pMeta,
               pH, x.fill.H.encode.length, x.fill.holeIdx.1, pVh, x.fill.Vh.length,
               pEh, x.fill.Eh.length, pBOut,
               pZl, x.Zl.length, pCyl, x.cyl'.length, pAnsOut] ∧
        ret = ans.length ∧ side.length = F ∧
        (∀ z : Fin F, side.getD z.1 0 = 1 ↔ x.split.A.toMap.SameFaceSide x.split.Γ x.split.f_side z) ∧
        vInv.length = x.split.G.n ∧ eInv.length = x.split.G.m ∧
        (∀ v < x.split.G.n, x.split.vMask.getD v 0 ≠ 0 → vInv.getD v 0 = keptV.idxOf v) ∧
        (∀ e < x.split.G.m, x.split.eMask.getD e 0 ≠ 0 → eInv.getD e 0 = keptE.idxOf e)⌝ *
      Assn.list pT0 (mapT0Table x.split.A.toMap) * Assn.list pT1 (mapT1Table x.split.A.toMap) *
      Assn.list pT2 (mapT2Table x.split.A.toMap) * Assn.list pLab (nodeMapLabTable x.split.A) *
      Assn.list pCyc (x.split.Γ.map Fin.val) *
      Assn.list pOnC (cycleMarkArray x.split.A.toMap x.split.Γ) *
      Assn.list pTank side * Assn.block (pTank + F) F * Assn.tank (pTank + (F + F)) x.split.rTank *
      Assn.list pCycA (C'.map Fin.val) *
      Assn.list pKeptF (keptF.map Fin.val) * Assn.free (pKeptF + M_c.F) (F - M_c.F) *
      Assn.list pOTN (oldToNewTable x.split.A.toMap side) *
      Assn.list pNT0 (mapT0Table M_c.toMap) * Assn.free (pNT0 + M_c.F) (F - M_c.F) *
      Assn.list pNT1 (mapT1Table M_c.toMap) * Assn.free (pNT1 + M_c.F) (F - M_c.F) *
      Assn.list pNT2 (mapT2Table M_c.toMap) * Assn.free (pNT2 + M_c.F) (F - M_c.F) *
      Assn.list pNLab (nodeMapLabTable M_c) * Assn.free (pNLab + M_c.F) (F - M_c.F) *
      Assn.list pRelLab (nodeMapLabTable (relabelNodeMap M_c fun u => vInv.getD u 0)) *
      Assn.free (pRelLab + M_c.F) (F - M_c.F) *
      Assn.list pG x.split.G.encode * Assn.list pVMask x.split.vMask * Assn.list pEMask x.split.eMask *
      Assn.list pKeptV keptV * Assn.free (pKeptV + keptV.length) (x.split.G.n - keptV.length) *
      Assn.list pVInv vInv *
      Assn.list pKeptE keptE * Assn.free (pKeptE + keptE.length) (x.split.G.m - keptE.length) *
      Assn.list pEInv eInv *
      Assn.list pGOut S_c.graph.encode *
      Assn.free (pGOut + (2 + 2 * keptE.length)) (2 + 2 * x.split.G.m - (2 + 2 * keptE.length)) *
      Assn.list pOm x.split.Ω_c * Assn.list pSitesOut S_c.sites *
      Assn.list pMeta [M_c.F, keptV.length, keptE.length, 2 + 2 * keptE.length] *
      Assn.list pH x.fill.H.encode * Assn.list pVh x.fill.Vh * Assn.list pEh x.fill.Eh *
      Assn.list pBOut B.encode *
      Assn.list pZl x.Zl * Assn.list pCyl x.cyl' * Assn.list pAnsOut ans

end

set_option maxHeartbeats 800000 in
public theorem bandLetterBuild_meets {w : ℕ} {p : Program} {fn splitP fillP emit5P : ℕ}
    (hp : p.procs[fn]? = some (bandLetterBuild splitP fillP emit5P))
    (hSplit : Meets w p splitP ((lbSplitChildSpec w).withCost fun x _ => lbSplitChildCost x))
    (hFill : Meets w p fillP ((lbFillHostHoleSpec w).withCost fun x _ =>
      lbFillHostHoleCost x.H.encode.length x.Vh.length x.Eh.length))
    (hEmit5 : Meets w p emit5P ((lbEmitEncParts5Spec w).withCost fun x _ =>
      lbEmitEncParts5Cost x.W0.length x.W1.length x.W2.length x.W3.length x.W4.length)) :
    Meets w p fn ((bandLetterBuildSpec w).withCost fun x _ => bandLetterBuildCost x) := by
  sep_enter x with hw2 hAval hAchi hAcyc hvMaskL heMaskL hAlabLt hkeptE hΩok
    hpT0 hpT1 hpT2 hpLab hpCyc hpOnC hpTank hpCycA hpKeptF hpOTN
    hpNT0 hpNT1 hpNT2 hpNLab hpRelLab hpG hpVM hpEM hpKV hpVI hpKE hpEI hpGOut
    hpOm hpSOut hpMeta hpH hpVh hpEh hpBOut hpZl hpCyl hpAnsOut
  dsimp only [bandLetterBuildCost]
  wr_set keptV := ascCompactList x.split.G.n x.split.vMask
  wr_set keptE := ascCompactList x.split.G.m x.split.eMask
  have hKV_le : keptV.length ≤ x.split.G.n := by
    dsimp only [keptV, ascCompactList]; exact le_trans (List.length_filter_le _ _) (by simp)
  have hKE_le : keptE.length ≤ x.split.G.m := by
    dsimp only [keptE, ascCompactList]; exact le_trans (List.length_filter_le _ _) (by simp)
  sep_step from x.split
  sep_step; subst n'
  sep_step; subst m'
  sep_apply (show Assn.free pBOut x.filledHost.encode.length =
      Assn.free pBOut (letterFillHostDet x.fill.H x.fill.holeIdx.1 x.fill.Vh x.fill.Eh).encode.length from rfl)
  -- buffer fits the filled host encoding
  have hpBOut' : pBOut + (letterFillHostDet x.fill.H (↑x.fill.holeIdx) x.fill.Vh x.fill.Eh).encode.length < 2 ^ w := hpBOut
  sep_step from x.fill
  try subst bLen
  sep_apply (show Assn.list pBOut (letterFillHostDet x.fill.H x.fill.holeIdx.1 x.fill.Vh x.fill.Eh).encode =
      Assn.list pBOut x.filledHost.encode from rfl)
  sep_apply (show Assn.free pAnsOut x.answerWords.length =
      Assn.free pAnsOut (encParts [x.Zl, x.filledHost.encode, keptV, keptE, x.cyl']).length from rfl)
  -- buffer fits the emitted answer words
  have hpAnsOut' : pAnsOut + (encParts [x.Zl, x.filledHost.encode, keptV, keptE, x.cyl']).length < 2 ^ w := hpAnsOut
  sep_step from (⟨x.Zl, x.filledHost.encode, keptV, keptE, x.cyl'⟩ : EmitParts5Input)
  -- returned length equals answerWords length
  have hansLen' : ansLen = x.answerWords.length := by
    change ansLen = (encParts [x.Zl, x.filledHost.encode, keptV, keptE, x.cyl']).length; assumption
  sep_apply (show Assn.list pAnsOut (encParts [x.Zl, x.filledHost.encode, keptV, keptE, x.cyl']) =
      Assn.list pAnsOut x.answerWords from rfl)
  have hcost_em : lbEmitEncParts5Cost x.Zl.length x.filledHost.encode.length keptV.length keptE.length x.cyl'.length ≤
      lbEmitEncParts5Cost x.Zl.length x.filledHost.encode.length x.split.G.n x.split.G.m x.cyl'.length := by
    dsimp only [lbEmitEncParts5Cost]; wr_omega
  sep_step

/-! ## 5. Uniform Deterministic Module `bandLetterBuildMod` -/

@[expose] public section

/-- Self-contained uniform deterministic Word-RAM module for the letter build of Lemma 10.7.
Exports:
* `"lb.pasteStep"`, `"lb.paste3"`, `"lb.paste4"`, `"lb.paste8"` (sequential simple-face pastes with
  in-place flag remapping for crosscap/handle child spheres and hosts),
* `"lb.splitChild"` (child sphere split at `Γ 0 (3n+1)` + ascending society compaction + relabel),
* `"lb.fillHostHole"` (in-place host hole fill → `B_det.encode`),
* `"lb.emitEncParts5"` (`lemma107Words`), and
* `"bandLetterBuild"` (end-to-end child split + host hole fill + `lemma107Words` emission). -/
def bandLetterBuildMod : Module String :=
  ⟨[("lb.pcMark", fun _ => pcMark),
    ("lb.pcRank", fun _ => pcRank),
    ("lb.pcEmitA", fun _ => pcEmitA),
    ("lb.pcEmitT2", fun _ => pcEmitT2),
    ("lb.pcEmitL", fun _ => pcEmitL),
    ("lb.pcEmitMap", fun idx => pcEmitMap (idx "lb.pcEmitA") (idx "lb.pcEmitT2") (idx "lb.pcEmitL")),
    ("lb.pcLocate", fun _ => pcLocate),
    ("lb.copySlice", fun _ => lbCopySlice),
    ("lb.remapFlags", fun _ => lbRemapFlags),
    ("lb.simplePaste", fun idx => lbSimplePaste
      (idx "lb.pcMark") (idx "lb.pcRank") (idx "lb.pcEmitMap")),
    ("lb.pasteStep", fun idx => lbPasteStep (idx "lb.simplePaste") (idx "lb.remapFlags")),
    ("lb.paste3", fun idx => lbPaste3 (idx "lb.pasteStep")),
    ("lb.paste4", fun idx => lbPaste4 (idx "lb.paste3") (idx "lb.pasteStep")),
    ("lb.paste8", fun idx => lbPaste8 (idx "lb.paste4")),
    ("lb.traceRelaxFlag", fun _ => traceRelaxFlag),
    ("lb.traceSideScan", fun idx => traceSideScan (idx "lb.traceRelaxFlag")),
    ("lb.markCycleFlags", fun _ => markCycleFlags),
    ("lb.alignCycleBySide", fun _ => alignCycleBySideAlgo),
    ("lb.collectKeptFlags", fun _ => collectKeptFlags),
    ("lb.copyPeeledTables", fun _ => copyPeeledTables),
    ("lb.rewirePeelT1", fun _ => rewirePeelT1),
    ("lb.peelMapScan", fun idx => peelMapScan
      (idx "lb.markCycleFlags") (idx "lb.traceSideScan") (idx "lb.alignCycleBySide")),
    ("lb.peelMapBuild", fun idx => peelMapBuild
      (idx "lb.collectKeptFlags") (idx "lb.copyPeeledTables") (idx "lb.rewirePeelT1")),
    ("lb.peelMapSide", fun idx => peelMapSide (idx "lb.peelMapScan") (idx "lb.peelMapBuild")),
    ("lb.ascCompact", fun _ => cropAscCompact),
    ("lb.compactGraph", fun _ => cropCompactGraph),
    ("lb.mapIdxSlice", fun _ => cropMapIdxSlice),
    ("lb.relabelLab", fun _ => rectRelabelLab),
    ("lb.splitChild", fun idx => lbSplitChild
      (idx "lb.peelMapSide") (idx "lb.ascCompact") (idx "lb.compactGraph")
      (idx "lb.mapIdxSlice") (idx "lb.relabelLab")),
    ("lb.fillHostHole", fun idx => lbFillHostHole (idx "lb.pcLocate") (idx "lb.copySlice")),
    ("lb.emitEncParts5", fun idx => lbEmitEncParts5 (idx "lb.copySlice")),
    ("bandLetterBuild", fun idx => bandLetterBuild
      (idx "lb.splitChild") (idx "lb.fillHostHole") (idx "lb.emitEncParts5"))]⟩

end

public theorem bandLetterBuildMod_noRand : bandLetterBuildMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

/-- **P7 main module theorem:** whenever `bandLetterBuildMod` is placed in `p`, `"bandLetterBuild"`,
`"lb.splitChild"`, `"lb.fillHostHole"`, and `"lb.emitEncParts5"` all meet their linear-time
specifications. -/
public theorem bandLetterBuildMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : bandLetterBuildMod.Placed p idx) :
    Meets w p (idx "bandLetterBuild") ((bandLetterBuildSpec w).withCost fun x _ =>
      bandLetterBuildCost x) ∧
    Meets w p (idx "lb.splitChild") ((lbSplitChildSpec w).withCost fun x _ =>
      lbSplitChildCost x) ∧
    Meets w p (idx "lb.fillHostHole") ((lbFillHostHoleSpec w).withCost fun x _ =>
      lbFillHostHoleCost x.H.encode.length x.Vh.length x.Eh.length) ∧
    Meets w p (idx "lb.emitEncParts5") ((lbEmitEncParts5Spec w).withCost fun x _ =>
      lbEmitEncParts5Cost x.W0.length x.W1.length x.W2.length x.W3.length x.W4.length) := by
  have hSplit : Meets w p (idx "lb.splitChild")
      ((lbSplitChildSpec w).withCost fun x _ => lbSplitChildCost x) := by
    refine lbSplitChild_meets (hpl.get (n := "lb.splitChild") (by simp [bandLetterBuildMod]; rfl))
      ?_ ?_ ?_ ?_ ?_
    · intro hw2
      have hw1 : 1 < 2 ^ w := by wr_omega
      refine peelMapSide_meets (hpl.get (n := "lb.peelMapSide") (by simp [bandLetterBuildMod]; rfl)) ?_ ?_
      · refine peelMapScan_meets (hpl.get (n := "lb.peelMapScan") (by simp [bandLetterBuildMod]; rfl))
          (markCycleFlags_meets hw2 (hpl.get (n := "lb.markCycleFlags") (by simp [bandLetterBuildMod]; rfl)))
          (traceSideScan_meets hw1 (hpl.get (n := "lb.traceSideScan") (by simp [bandLetterBuildMod]; rfl))
            (traceRelaxFlag_meets hw1 (hpl.get (n := "lb.traceRelaxFlag") (by simp [bandLetterBuildMod]; rfl))))
          (alignCycleBySide_meets hw2 (hpl.get (n := "lb.alignCycleBySide") (by simp [bandLetterBuildMod]; rfl)))
      · refine peelMapBuild_meets hw2 (hpl.get (n := "lb.peelMapBuild") (by simp [bandLetterBuildMod]; rfl))
          (collectKeptFlags_meets hw2 (hpl.get (n := "lb.collectKeptFlags") (by simp [bandLetterBuildMod]; rfl)))
          (copyPeeledTables_meets hw1 (hpl.get (n := "lb.copyPeeledTables") (by simp [bandLetterBuildMod]; rfl)))
          (rewirePeelT1_meets hw1 (hpl.get (n := "lb.rewirePeelT1") (by simp [bandLetterBuildMod]; rfl)))
    · intro hw2
      exact cropAscCompact_meets (by wr_omega) (hpl.get (n := "lb.ascCompact") (by simp [bandLetterBuildMod]; rfl))
    · intro hw2
      exact cropCompactGraph_meets (by wr_omega) (hpl.get (n := "lb.compactGraph") (by simp [bandLetterBuildMod]; rfl))
    · intro hw2
      exact cropMapIdxSlice_meets (by wr_omega) (hpl.get (n := "lb.mapIdxSlice") (by simp [bandLetterBuildMod]; rfl))
    · exact rectRelabelLab_meets (w := w) (hpl.get (n := "lb.relabelLab") (by simp [bandLetterBuildMod]; rfl))
  have hCopy := lbCopySlice_meets (w := w) (hpl.get (n := "lb.copySlice") (by simp [bandLetterBuildMod]; rfl))
  have hLoc := pcLocate_meets (w := w) (hpl.get (n := "lb.pcLocate") (by simp [bandLetterBuildMod]; rfl))
  have hFill := lbFillHostHole_meets (w := w)
    (hpl.get (n := "lb.fillHostHole") (by simp [bandLetterBuildMod]; rfl)) hLoc hCopy
  have hEmit5 := lbEmitEncParts5_meets (w := w)
    (hpl.get (n := "lb.emitEncParts5") (by simp [bandLetterBuildMod]; rfl)) hCopy
  have hMain := bandLetterBuild_meets (w := w)
    (hpl.get (n := "bandLetterBuild") (by simp [bandLetterBuildMod]; rfl)) hSplit hFill hEmit5
  exact ⟨hMain, hSplit, hFill, hEmit5⟩

/-! ## 6. End-to-End Certification: Item 1 + `bandLetterBuild` → `IsLemma107Answer` -/

/-- **Crosscap P7 end-to-end certification:** given Item 1's `G : LetterCrossGiven ...` (whose
`G.sph` and `G.H` are the exact child sphere and host built by `"lb.paste4"` / `"lb.paste3"`),
the exact word list `x.answerWords` emitted by `"bandLetterBuild"` satisfies
`IsLemma107Answer wallBandStepD idx x.answerWords`. -/
public theorem bandLetterBuild_certifies_cross (idx : Lemma107Idx)
    (hℓ : idx.ℓ = .crosscap)
    (hn : 10 ≤ idx.n) (hCyl : idx.R.IsCylindrical) (hs : 0 < idx.s)
    (hc : idx.c + wallBandStepD idx.p * idx.n < idx.s)
    (hP : idx.T.IsRays idx.hR idx.arcChoice idx.hN hs idx.P)
    (hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K)
    (hlink : IsRayLinkage idx.S idx.P
      (bandRayPairs (.letter .crosscap) idx.r (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩))
      idx.L (idx.T.ringOuter idx.hR idx.arcChoice idx.hN ⟨idx.c, by wr_omega⟩))
    (hgap : StrictMono idx.gap)
    (su : LetterCrossSetup idx.T idx.hR idx.arcChoice hn hs idx.hN (c := idx.c) hc
      (fun j : Fin idx.r => idx.L.getD j.1 ⟨[], []⟩)
      (fun j => idx.P (letterBlkX (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) j))
      (fun j => idx.P (letterBlkY (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) j))
      Fin.elim0 (fun k => idx.P (idx.gap k)))
    (G : LetterCrossGiven hn idx.T idx.hR idx.arcChoice hs idx.hN idx.P ⟨idx.c, by wr_omega⟩ hc
      (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) idx.L (fun _ => idx.n) (fun _ => idx.gap) su)
    (x : BandLetterBuildInput)
    (hHost : x.fill.H = G.H.host) (hHole : x.fill.holeIdx.1 = G.H.hole.1)
    (hZl_nd : x.Zl.Nodup) (hZl_set : x.Zl.toFinset = su.Zs)
    (hV_hole : ∀ v, v ∈ x.fill.Vh ↔
      v ∈ (letterCrossData_of_given hn idx.T idx.hR idx.arcChoice hs idx.hN idx.P ⟨idx.c, by wr_omega⟩ hc
        (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) hlink (fun _ => idx.n) (fun _ => idx.gap) su G).holeV
        0 ∅ (fun _ => some ⟨0, Nat.one_pos⟩) ⟨0, Nat.one_pos⟩)
    (hE_hole : ∀ e, e ∈ x.fill.Eh ↔
      e ∈ (letterCrossData_of_given hn idx.T idx.hR idx.arcChoice hs idx.hN idx.P ⟨idx.c, by wr_omega⟩ hc
        (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) hlink (fun _ => idx.n) (fun _ => idx.gap) su G).holeE
        0 ∅ (fun _ => some ⟨0, Nat.one_pos⟩) ⟨0, Nat.one_pos⟩)
    (ch : (letterCrossData_of_given hn idx.T idx.hR idx.arcChoice hs idx.hN idx.P ⟨idx.c, by wr_omega⟩ hc
      (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) hlink (fun _ => idx.n) (fun _ => idx.gap) su G).ChildOf
      (m := 0) (q := 3 * idx.n) (by wr_omega) ∅ (fun _ => some ⟨0, Nat.one_pos⟩) ⟨0, Nat.one_pos⟩)
    (hvEmb : ascCompactList x.split.G.n x.split.vMask =
      List.ofFn fun u : Fin ch.S_c.graph.n => ch.emb.vEmb u)
    (heEmb : ascCompactList x.split.G.m x.split.eMask =
      List.ofFn fun i : Fin ch.S_c.graph.m => ch.emb.eEmb i)
    (hcyl : x.cyl' = encodeCylinder ch.T_c ch.hR_c ch.arcChoice_c ch.hN_c
      ((letterCrossData_of_given hn idx.T idx.hR idx.arcChoice hs idx.hN idx.P ⟨idx.c, by wr_omega⟩ hc
        (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) hlink (fun _ => idx.n) (fun _ => idx.gap) su G).childRay
        (hP := hP) (hmq := (by wr_omega : 0 + 3 * idx.n = 3 * idx.n)) ch)) :
    IsLemma107Answer wallBandStepD idx x.answerWords := by
  rcases idx with ⟨p, n, S, R, T, hR, arcChoice, s, C, hN, K, P, c, ℓ, r, L, gap, rem⟩
  dsimp only at hℓ
  subst hℓ
  let d := letterCrossData_of_given hn T hR arcChoice hs hN P ⟨c, Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc⟩ hc
    (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) hlink (fun _ => n) (fun _ => gap) su G
  have hB_eq : x.filledHost = letterFillHostDet d.host (d.hole ⟨0, Nat.one_pos⟩).1 x.fill.Vh x.fill.Eh := by
    simp only [BandLetterBuildInput.filledHost, hHost, hHole, d, letterCrossData_of_given]
  have hans : x.answerWords = lemma107Words x.Zl
      (letterFillHostDet d.host (d.hole ⟨0, Nat.one_pos⟩).1 x.fill.Vh x.fill.Eh)
      (List.ofFn fun u : Fin ch.S_c.graph.n => ch.emb.vEmb u)
      (List.ofFn fun i : Fin ch.S_c.graph.m => ch.emb.eEmb i)
      (encodeCylinder ch.T_c ch.hR_c ch.arcChoice_c ch.hN_c
        (d.childRay (hP := hP) (hmq := (by wr_omega : 0 + 3 * n = 3 * n)) ch)) := by
    simp only [BandLetterBuildInput.answerWords, hB_eq, hvEmb, heEmb, hcyl]; rfl
  rw [hans]
  exact letterBuildOut_isLemma107Answer
    ⟨p, n, S, R, T, hR, arcChoice, s, C, hN, K, P, c, .crosscap, r, L, gap, rem⟩
    hn hCyl hs hP hK hgap d x.Zl hZl_nd hZl_set x.fill.Vh x.fill.Eh hV_hole hE_hole ch

/-- **Handle P7 end-to-end certification:** given Item 1's `G : LetterHandleGiven ...` (whose
`G.sph` and `G.H` are the exact child sphere and host built by `"lb.paste8"` / `"lb.paste4"`),
the exact word list `x.answerWords` emitted by `"bandLetterBuild"` satisfies
`IsLemma107Answer wallBandStepD idx x.answerWords`. -/
public theorem bandLetterBuild_certifies_handle (idx : Lemma107Idx)
    (hℓ : idx.ℓ = .handle)
    (hn : 10 ≤ idx.n) (hCyl : idx.R.IsCylindrical) (hs : 0 < idx.s)
    (hc : idx.c + wallBandStepD idx.p * idx.n < idx.s)
    (hP : idx.T.IsRays idx.hR idx.arcChoice idx.hN hs idx.P)
    (hK : (BandKind.letter .handle).blocks * idx.r ≤ idx.K)
    (hlink : IsRayLinkage idx.S idx.P
      (bandRayPairs (.letter .handle) idx.r (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩))
      idx.L (idx.T.ringOuter idx.hR idx.arcChoice idx.hN ⟨idx.c, by wr_omega⟩))
    (hgap : StrictMono idx.gap)
    (su : LetterHandleSetup idx.T idx.hR idx.arcChoice hn hs idx.hN (c := idx.c) hc
      (fun φ (j : Fin idx.r) => idx.L.getD (φ.1 * idx.r + j.1) ⟨[], []⟩)
      (fun φ j => idx.P (letterHBlkX (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) φ j))
      (fun φ j => idx.P (letterHBlkY (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) φ j))
      (fun k => idx.P (idx.gap k)))
    (G : LetterHandleGiven hn idx.T idx.hR idx.arcChoice hs idx.hN idx.P ⟨idx.c, by wr_omega⟩ hc
      (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) idx.L (fun _ => idx.n) (fun _ => idx.gap) su)
    (x : BandLetterBuildInput)
    (hHost : x.fill.H = G.H.host) (hHole : x.fill.holeIdx.1 = G.H.hole.1)
    (hZl_nd : x.Zl.Nodup) (hZl_set : x.Zl.toFinset = su.Zs)
    (hV_hole : ∀ v, v ∈ x.fill.Vh ↔
      v ∈ (letterHandleData_of_given hn idx.T idx.hR idx.arcChoice hs idx.hN idx.P ⟨idx.c, by wr_omega⟩ hc
        (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) hlink (fun _ => idx.n) (fun _ => idx.gap) su G).holeV
        0 ∅ (fun _ => some ⟨0, Nat.one_pos⟩) ⟨0, Nat.one_pos⟩)
    (hE_hole : ∀ e, e ∈ x.fill.Eh ↔
      e ∈ (letterHandleData_of_given hn idx.T idx.hR idx.arcChoice hs idx.hN idx.P ⟨idx.c, by wr_omega⟩ hc
        (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) hlink (fun _ => idx.n) (fun _ => idx.gap) su G).holeE
        0 ∅ (fun _ => some ⟨0, Nat.one_pos⟩) ⟨0, Nat.one_pos⟩)
    (ch : (letterHandleData_of_given hn idx.T idx.hR idx.arcChoice hs idx.hN idx.P ⟨idx.c, by wr_omega⟩ hc
      (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) hlink (fun _ => idx.n) (fun _ => idx.gap) su G).ChildOf
      (m := 0) (q := 3 * idx.n) (by wr_omega) ∅ (fun _ => some ⟨0, Nat.one_pos⟩) ⟨0, Nat.one_pos⟩)
    (hvEmb : ascCompactList x.split.G.n x.split.vMask =
      List.ofFn fun u : Fin ch.S_c.graph.n => ch.emb.vEmb u)
    (heEmb : ascCompactList x.split.G.m x.split.eMask =
      List.ofFn fun i : Fin ch.S_c.graph.m => ch.emb.eEmb i)
    (hcyl : x.cyl' = encodeCylinder ch.T_c ch.hR_c ch.arcChoice_c ch.hN_c
      ((letterHandleData_of_given hn idx.T idx.hR idx.arcChoice hs idx.hN idx.P ⟨idx.c, by wr_omega⟩ hc
        (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) hlink (fun _ => idx.n) (fun _ => idx.gap) su G).childRay
        (hP := hP) (hmq := (by wr_omega : 0 + 3 * idx.n = 3 * idx.n)) ch)) :
    IsLemma107Answer wallBandStepD idx x.answerWords := by
  rcases idx with ⟨p, n, S, R, T, hR, arcChoice, s, C, hN, K, P, c, ℓ, r, L, gap, rem⟩
  dsimp only at hℓ
  subst hℓ
  let d := letterHandleData_of_given hn T hR arcChoice hs hN P ⟨c, Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc⟩ hc
    (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) hlink (fun _ => n) (fun _ => gap) su G
  have hB_eq : x.filledHost = letterFillHostDet d.host (d.hole ⟨0, Nat.one_pos⟩).1 x.fill.Vh x.fill.Eh := by
    simp only [BandLetterBuildInput.filledHost, hHost, hHole, d, letterHandleData_of_given]
  have hans : x.answerWords = lemma107Words x.Zl
      (letterFillHostDet d.host (d.hole ⟨0, Nat.one_pos⟩).1 x.fill.Vh x.fill.Eh)
      (List.ofFn fun u : Fin ch.S_c.graph.n => ch.emb.vEmb u)
      (List.ofFn fun i : Fin ch.S_c.graph.m => ch.emb.eEmb i)
      (encodeCylinder ch.T_c ch.hR_c ch.arcChoice_c ch.hN_c
        (d.childRay (hP := hP) (hmq := (by wr_omega : 0 + 3 * n = 3 * n)) ch)) := by
    simp only [BandLetterBuildInput.answerWords, hB_eq, hvEmb, heEmb, hcyl]; rfl
  rw [hans]
  exact letterBuildOut_isLemma107Answer
    ⟨p, n, S, R, T, hR, arcChoice, s, C, hN, K, P, c, .handle, r, L, gap, rem⟩
    hn hCyl hs hP hK hgap d x.Zl hZl_nd hZl_set x.fill.Vh x.fill.Eh hV_hole hE_hole ch

end MinorDecomp.Nest
