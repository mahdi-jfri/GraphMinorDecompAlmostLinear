/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresPtrs
public import MinorDecomp.Nest.BandAlgoGluePlanar2
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Peeling One Opening Sphere (`lpRunSpheresPeel`)

`lpRunSpheresPeel` peels one opening sphere off the refined band map along the top trace of the
other opening (call 21, `lpPeelSphere`). Its tables are in slots of `S` words from the base `b`
(`lpRunSpheresPtrs`): the trace to peel along is in slot `3`, and the peel writes the sphere map
to slots `9` to `12`, the numbers `[F, fOpen, fOut, kc]` to slot `14`, the cells of the sphere
to slots `15` to `24`, its traces to slot `25` and its top list to slot `26`. The other slots
are scratch.

The data is `LpRunSphPeelIn`; the sphere is `lpPeelSphereDet` of it (`LpRunSphPeelIn.sp`), with
the chord table `LpRunSphPeelIn.ch`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- The data of a sphere peel: the graph, `n`, the refined band, the opening flag, the opening
terminals, the cycles and traces of the levels of the opening, the top trace of the other opening,
the chord table of the cells of the band, and the slot size. -/
structure LpRunSphPeelIn where
  G : Graph
  n : ℕ
  rb : PlanarRefBandDet
  hout : rb.outer_ref < rb.M_ref.F
  fOpenRef : ℕ
  ports : List ℕ
  Ds : List Cycle
  Γs : List (List ℕ)
  Γo : List ℕ
  chTab : List ℕ
  S : ℕ

namespace LpRunSphPeelIn

variable (x : LpRunSphPeelIn)

/-- The peeled sphere. -/
noncomputable def sp : PlanarSphereDet :=
  lpPeelSphereDet x.G x.n x.rb x.fOpenRef x.ports x.Ds x.Γs x.Γo

/-- The chord table of the peeled sphere. -/
noncomputable def ch : List ℕ :=
  let pl := lcPeelDet x.rb.M_ref (lcFlagsFin x.rb.M_ref x.Γo) ⟨x.rb.outer_ref, x.hout⟩
  ((lpSphereRecsPref x.rb.surfCells x.rb.surfFaceAs x.rb.surfFaceBs pl.2.1 pl.2.2.1 x.chTab
    x.rb.surfCells.length).map (·.2.2)).flatten

/-- The facts that the peel needs. -/
structure Ok : Prop where
  hM : x.rb.M_ref.IsValid
  hχ : x.rb.M_ref.eulerChar = 2
  hC : x.rb.M_ref.toMap.IsCycle (lcFlagsFin x.rb.M_ref x.Γo)
  hGo : ∀ z ∈ x.Γo, z < x.rb.M_ref.F
  hfo : x.fOpenRef < x.rb.M_ref.F
  htop : 3 * x.n + 1 < x.Γs.length
  hGs : ∀ z ∈ x.Γs.flatten, z < x.rb.M_ref.F
  hfaL : x.rb.surfFaceAs.length = x.rb.surfCells.length
  hfbL : x.rb.surfFaceBs.length = x.rb.surfCells.length
  hch : 10 * x.rb.surfCells.length ≤ x.chTab.length
  hfaF : ∀ f ∈ x.rb.surfFaceAs, f < x.rb.M_ref.F
  hfbF : ∀ f ∈ x.rb.surfFaceBs, f < x.rb.M_ref.F
  hchF : ∀ k < x.rb.surfCells.length, ∀ z ∈ (x.chTab.drop (10 * k + 4)).take 6,
    z < x.rb.M_ref.F
  hS19 : 19 ≤ x.S
  hSo : x.Γo.length ≤ x.S
  hSF : 2 * x.rb.M_ref.F ≤ x.S
  hSc : 10 * x.rb.surfCells.length + 10 ≤ x.S
  hSP : (x.rb.surfCells.map Cell.ports).flatten.length ≤ x.S
  hSV : (x.rb.surfCells.map Cell.verts).flatten.length ≤ x.S
  hSE : (x.rb.surfCells.map Cell.edges).flatten.length ≤ x.S
  hSG : x.Γs.flatten.length ≤ x.S
  hST : (x.Γs.getD (3 * x.n + 1) []).length ≤ x.S

end LpRunSphPeelIn

/-- The tables of the refined band that a sphere peel reads: the map, the cells with their
faces, and the chord table. -/
def lpRunSphRefTabs (rb : PlanarRefBandDet) (chTab : List ℕ)
    (pT0 pT1 pT2 pLab pFA pFB pPF pPO pVF pVO pEF pEO pCh : ℕ) : Assn :=
  let M := rb.M_ref
  let ps := rb.surfCells.map Cell.ports
  let vs := rb.surfCells.map Cell.verts
  let es := rb.surfCells.map Cell.edges
  Assn.list pT0 (mapT0Table M.toMap) * Assn.list pT1 (mapT1Table M.toMap) *
  Assn.list pT2 (mapT2Table M.toMap) * Assn.list pLab (nodeMapLabEnc M) *
  Assn.list pFA rb.surfFaceAs * Assn.list pFB rb.surfFaceBs *
  Assn.list pPF ps.flatten * Assn.list pPO (csrListOffs ps) *
  Assn.list pVF vs.flatten * Assn.list pVO (csrListOffs vs) *
  Assn.list pEF es.flatten * Assn.list pEO (csrListOffs es) * Assn.list pCh chTab

/-- The pointers of the tables of the refined band fit in a word. -/
def LpRunSphRefFits (rb : PlanarRefBandDet) (chTab : List ℕ) (w : ℕ)
    (pT0 pT1 pT2 pLab pFA pFB pPF pPO pVF pVO pEF pEO pCh : ℕ) : Prop :=
  let F := rb.M_ref.F
  let nc := rb.surfCells.length
  pT0 + F < 2 ^ w ∧ pT1 + F < 2 ^ w ∧ pT2 + F < 2 ^ w ∧ pLab + F < 2 ^ w ∧
  pFA + nc < 2 ^ w ∧ pFB + nc < 2 ^ w ∧
  pPF + (rb.surfCells.map Cell.ports).flatten.length < 2 ^ w ∧ pPO + nc + 1 < 2 ^ w ∧
  pVF + (rb.surfCells.map Cell.verts).flatten.length < 2 ^ w ∧ pVO + nc + 1 < 2 ^ w ∧
  pEF + (rb.surfCells.map Cell.edges).flatten.length < 2 ^ w ∧ pEO + nc + 1 < 2 ^ w ∧
  pCh + chTab.length < 2 ^ w

/-- The tables of the peeled sphere in its slots from `b`: the map (slots `9` to `12`), the
numbers `[F, fOpen, fOut, kc]` (slot `14`), the cells (slots `15` to `24`), the traces (slot
`25`) and the top list (slot `26`). -/
def lpRunSphPeelTabs (sp : PlanarSphereDet) (ch : List ℕ) (b S : ℕ) : Assn :=
  let ps := sp.cells.map Cell.ports
  let vs := sp.cells.map Cell.verts
  let es := sp.cells.map Cell.edges
  Assn.list (b + 9 * S) (mapT0Table sp.M.toMap) * Assn.list (b + 10 * S) (mapT1Table sp.M.toMap) *
  Assn.list (b + 11 * S) (mapT2Table sp.M.toMap) * Assn.list (b + 12 * S) (nodeMapLabEnc sp.M) *
  Assn.list (b + 14 * S) [sp.M.F, sp.fOpen, sp.fOut, sp.cells.length] *
  Assn.list (b + 15 * S) sp.faceAs * Assn.list (b + 16 * S) sp.faceBs *
  Assn.list (b + 17 * S) (sp.cells.map fun c => c.ports.length) *
  Assn.list (b + 18 * S) ps.flatten * Assn.list (b + 19 * S) (csrListOffs ps) *
  Assn.list (b + 20 * S) vs.flatten * Assn.list (b + 21 * S) (csrListOffs vs) *
  Assn.list (b + 22 * S) es.flatten * Assn.list (b + 23 * S) (csrListOffs es) *
  Assn.list (b + 24 * S) ch *
  Assn.list (b + 25 * S) sp.Γ.flatten * Assn.list (b + 26 * S) sp.topList

/-- Peel one opening sphere into the slots from `b`. -/
wram_def lpRunSpheresPeel (ptrsP peelP : ℕ)
    (b, S, pT0, pT1, pT2, pLab, pFA, pFB, pPF, pPO, pVF, pVO, pEF, pEO, pCh, pGF, pGO,
      F, oth, outerRef, fOpenRef, nc, gL, topIdx) {
  z := ptrsP(b, S, pT0, pT1, pT2, pLab, pFA, pFB, pPF, pPO, pVF, pVO, pEF, pEO, pCh, pGF, pGO)
  F2 := peelP(b, b + S, b + 2 * S, F, oth, outerRef, fOpenRef, nc, gL, topIdx)
  return F2
}

/-- Spec of `lpRunSpheresPeel`. -/
def lpRunSpheresPeelSpec (w : ℕ) : Spec LpRunSphPeelIn where
  pre := fun x args =>
    ⨆ (b : ℕ) (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pFA : ℕ) (pFB : ℕ) (pPF : ℕ) (pPO : ℕ)
      (pVF : ℕ) (pVO : ℕ) (pEF : ℕ) (pEO : ℕ) (pCh : ℕ) (pGF : ℕ) (pGO : ℕ),
      ⌜args = [b, x.S, pT0, pT1, pT2, pLab, pFA, pFB, pPF, pPO, pVF, pVO, pEF, pEO, pCh, pGF,
          pGO, x.rb.M_ref.F, x.Γo.length, x.rb.outer_ref, x.fOpenRef, x.rb.surfCells.length,
          x.Γs.flatten.length, 3 * x.n + 1] ∧ x.Ok ∧
        LpRunSphRefFits x.rb x.chTab w pT0 pT1 pT2 pLab pFA pFB pPF pPO pVF pVO pEF pEO pCh ∧
        pGF + x.Γs.flatten.length < 2 ^ w ∧ pGO + x.Γs.length + 1 < 2 ^ w ∧
        b + 27 * x.S < 2 ^ w⌝ *
      lpRunSphRefTabs x.rb x.chTab pT0 pT1 pT2 pLab pFA pFB pPF pPO pVF pVO pEF pEO pCh *
      Assn.list pGF x.Γs.flatten * Assn.list pGO (csrListOffs x.Γs) *
      Assn.free b (3 * x.S) * Assn.list (b + 3 * x.S) x.Γo * Assn.free (b + 4 * x.S) (23 * x.S)
  post := fun x args ret =>
    ⨆ (b : ℕ) (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pFA : ℕ) (pFB : ℕ) (pPF : ℕ) (pPO : ℕ)
      (pVF : ℕ) (pVO : ℕ) (pEF : ℕ) (pEO : ℕ) (pCh : ℕ) (pGF : ℕ) (pGO : ℕ),
      ⌜args = [b, x.S, pT0, pT1, pT2, pLab, pFA, pFB, pPF, pPO, pVF, pVO, pEF, pEO, pCh, pGF,
          pGO, x.rb.M_ref.F, x.Γo.length, x.rb.outer_ref, x.fOpenRef, x.rb.surfCells.length,
          x.Γs.flatten.length, 3 * x.n + 1] ∧ ret = x.sp.M.F⌝ *
      lpRunSphRefTabs x.rb x.chTab pT0 pT1 pT2 pLab pFA pFB pPF pPO pVF pVO pEF pEO pCh *
      Assn.list pGF x.Γs.flatten * Assn.list pGO (csrListOffs x.Γs) *
      lpRunSphPeelTabs x.sp x.ch b x.S

/-- Time of `lpRunSpheresPeel`. -/
def lpRunSpheresPeelCost (S : ℕ) : ℕ := 4000 * S + 2000

end

/-- The first slot of `N` slots of `S` words, cut to `r` words; the rest of the slot is junk. -/
private theorem lpRunSphPl_slot {a a' S r N N' : ℕ} (hr : r ≤ S) (ha : a' = a + S)
    (hN : N = N' + 1) :
    Assn.free a (N * S) = Assn.free a r * (Assn.free (a + r) (S - r) * Assn.free a' (N' * S)) := by
  rw [hN, Nat.succ_mul, Nat.add_comm (N' * S) S, Assn.free_add', lp_free_split hr,
    ← ha, mul_assoc]

private instance lpRunSphPl_affine_block {a n : ℕ} : Affine (Assn.block a n) :=
  ⟨Assn.noDebt_block a n⟩

set_option maxHeartbeats 2000000 in
public theorem lpRunSpheresPeel_meets {w : ℕ} {p : Program} {fn ptrsP peelP : ℕ}
    (hp : p.procs[fn]? = some (lpRunSpheresPeel ptrsP peelP))
    (hpt : Meets w p ptrsP ((lpRunSpheresPtrsSpec w).withCost fun _ _ => lpRunSpheresPtrsCost))
    (hpl : Meets w p peelP ((lpPeelSphereSpec w).withCost fun x _ => lpPeelSphereCost x)) :
    Meets w p fn ((lpRunSpheresPeelSpec w).withCost fun x _ => lpRunSpheresPeelCost x.S) := by
  sep_enter x with hok hfit hpGF hpGO hb
  obtain ⟨hM, hχ, hC, hGo, hfo, htop, hGs, hfaL, hfbL, hch, hfaF, hfbF, hchF, hS19, hSo, hSF,
    hSc, hSP, hSV, hSE, hSG, hST⟩ := hok
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hfit
  dsimp only [lpRunSpheresPeelCost, lpRunSpheresPtrsCost, lpPeelSphereCost, lcPeelCycleCost,
    peelMapSideCost, peelMapScanCost, peelMapBuildCost, markCycleFlagsCost, traceSideScanCost,
    alignCycleBySideCost, collectKeptFlagsCost, copyPeeledTablesCost, rewirePeelT1Cost] at *
  simp only [lpRunSphRefTabs]
  have hF : x.rb.M_ref.F ≤ x.S := by wr_omega
  have hFF : x.rb.M_ref.F + x.rb.M_ref.F ≤ x.S := by wr_omega
  have hnc : x.rb.surfCells.length ≤ x.S := by wr_omega
  have hnc1 : x.rb.surfCells.length + 1 ≤ x.S := by wr_omega
  have hnc10 : 10 * x.rb.surfCells.length ≤ x.S := by wr_omega
  sep_apply (lpRunSphPl_slot (a := b) (a' := b + x.S) (N' := 2) (by wr_omega : 16 ≤ x.S) (by ring)
    rfl)
  sep_apply (lpRunSphPl_slot (a := b + x.S) (a' := b + 2 * x.S) (N' := 1) hS19 (by ring) rfl)
  sep_apply (lpRunSphPl_slot (a := b + 2 * x.S) (a' := b + 3 * x.S) (N' := 0)
    (by wr_omega : 4 ≤ x.S) (by ring) rfl)
  sep_step from x.S
  sep_apply (lpRunSphPl_slot (a := b + 4 * x.S) (a' := b + 5 * x.S) (N' := 22) hF (by ring) rfl)
  sep_apply (lpRunSphPl_slot (a := b + 5 * x.S) (a' := b + 6 * x.S) (N' := 21) hFF (by ring) rfl)
  sep_apply (lpRunSphPl_slot (a := b + 6 * x.S) (a' := b + 7 * x.S) (N' := 20) hSo (by ring) rfl)
  sep_apply (lpRunSphPl_slot (a := b + 7 * x.S) (a' := b + 8 * x.S) (N' := 19) hF (by ring) rfl)
  sep_apply (lpRunSphPl_slot (a := b + 8 * x.S) (a' := b + 9 * x.S) (N' := 18) hF (by ring) rfl)
  sep_apply (lpRunSphPl_slot (a := b + 9 * x.S) (a' := b + 10 * x.S) (N' := 17) hF (by ring) rfl)
  sep_apply (lpRunSphPl_slot (a := b + 10 * x.S) (a' := b + 11 * x.S) (N' := 16) hF (by ring)
    rfl)
  sep_apply (lpRunSphPl_slot (a := b + 11 * x.S) (a' := b + 12 * x.S) (N' := 15) hF (by ring)
    rfl)
  sep_apply (lpRunSphPl_slot (a := b + 12 * x.S) (a' := b + 13 * x.S) (N' := 14) hF (by ring)
    rfl)
  sep_apply (lpRunSphPl_slot (a := b + 13 * x.S) (a' := b + 14 * x.S) (N' := 13)
    (by wr_omega : 1 ≤ x.S) (by ring) rfl)
  sep_apply (lpRunSphPl_slot (a := b + 14 * x.S) (a' := b + 15 * x.S) (N' := 12)
    (by wr_omega : 4 ≤ x.S) (by ring) rfl)
  sep_apply (lpRunSphPl_slot (a := b + 15 * x.S) (a' := b + 16 * x.S) (N' := 11) hnc (by ring)
    rfl)
  sep_apply (lpRunSphPl_slot (a := b + 16 * x.S) (a' := b + 17 * x.S) (N' := 10) hnc (by ring)
    rfl)
  sep_apply (lpRunSphPl_slot (a := b + 17 * x.S) (a' := b + 18 * x.S) (N' := 9) hnc (by ring)
    rfl)
  sep_apply (lpRunSphPl_slot (a := b + 18 * x.S) (a' := b + 19 * x.S) (N' := 8) hSP (by ring)
    rfl)
  sep_apply (lpRunSphPl_slot (a := b + 19 * x.S) (a' := b + 20 * x.S) (N' := 7) hnc1 (by ring)
    rfl)
  sep_apply (lpRunSphPl_slot (a := b + 20 * x.S) (a' := b + 21 * x.S) (N' := 6) hSV (by ring)
    rfl)
  sep_apply (lpRunSphPl_slot (a := b + 21 * x.S) (a' := b + 22 * x.S) (N' := 5) hnc1 (by ring)
    rfl)
  sep_apply (lpRunSphPl_slot (a := b + 22 * x.S) (a' := b + 23 * x.S) (N' := 4) hSE (by ring)
    rfl)
  sep_apply (lpRunSphPl_slot (a := b + 23 * x.S) (a' := b + 24 * x.S) (N' := 3) hnc1 (by ring)
    rfl)
  sep_apply (lpRunSphPl_slot (a := b + 24 * x.S) (a' := b + 25 * x.S) (N' := 2) hnc10 (by ring)
    rfl)
  sep_apply (lpRunSphPl_slot (a := b + 25 * x.S) (a' := b + 26 * x.S) (N' := 1) hSG (by ring)
    rfl)
  sep_apply (lpRunSphPl_slot (a := b + 26 * x.S) (a' := b + 27 * x.S) (N' := 0) hST (by ring)
    rfl)
  sep_apply (show Assn.free (b + 5 * x.S) (x.rb.M_ref.F + x.rb.M_ref.F) =
      Assn.tank (b + 5 * x.S) (x.rb.M_ref.F + x.rb.M_ref.F + 0) *
        $ (-((x.rb.M_ref.F + x.rb.M_ref.F : ℕ) : ℤ)) by
    simp only [Nat.add_zero, Assn.tank, mul_assoc, Assn.credits_mul_credits_neg, mul_one])
  sep_apply (show Assn.list pPF (x.rb.surfCells.map Cell.ports).flatten =
      Assn.list pPF ((x.rb.surfCells.map Cell.ports).flatten ++ List.replicate
        ((x.rb.surfCells.map Cell.ports).flatten.length -
          (x.rb.surfCells.map Cell.ports).flatten.length) 0) by simp)
  sep_apply (show Assn.list pVF (x.rb.surfCells.map Cell.verts).flatten =
      Assn.list pVF ((x.rb.surfCells.map Cell.verts).flatten ++ List.replicate
        ((x.rb.surfCells.map Cell.verts).flatten.length -
          (x.rb.surfCells.map Cell.verts).flatten.length) 0) by simp)
  sep_apply (show Assn.list pEF (x.rb.surfCells.map Cell.edges).flatten =
      Assn.list pEF ((x.rb.surfCells.map Cell.edges).flatten ++ List.replicate
        ((x.rb.surfCells.map Cell.edges).flatten.length -
          (x.rb.surfCells.map Cell.edges).flatten.length) 0) by simp)
  simp only [lpRunSphMapPtrs, lpRunSphCellPtrs, lpRunSphTrPtrs]
  sep_step from (⟨x.G, x.n, x.rb, x.hout, x.fOpenRef, x.ports, x.Ds, x.Γs, x.Γo, x.chTab,
    (x.rb.surfCells.map Cell.ports).flatten.length, (x.rb.surfCells.map Cell.verts).flatten.length,
    (x.rb.surfCells.map Cell.edges).flatten.length, 0,
    pT0, pT1, pT2, pLab, b + 3 * x.S, b + 4 * x.S, b + 5 * x.S, b + 6 * x.S, b + 7 * x.S,
    b + 8 * x.S, b + 9 * x.S, b + 10 * x.S, b + 11 * x.S, b + 12 * x.S, b + 13 * x.S,
    b + 14 * x.S, pFA, pFB, pPF, pPO, pVF, pVO, pEF, pEO, pCh,
    b + 15 * x.S, b + 16 * x.S, b + 17 * x.S, b + 18 * x.S, b + 19 * x.S, b + 20 * x.S,
    b + 21 * x.S, b + 22 * x.S, b + 23 * x.S, b + 24 * x.S, pGF, pGO, b + 25 * x.S,
    b + 26 * x.S⟩ : PeelSphereInput)
  simp only [Assn.list_append]
  sep_apply (show Assn.tank (b + 5 * x.S + (x.rb.M_ref.F + x.rb.M_ref.F)) 0 = 1 by
    simp [Assn.tank, Assn.free])
  subst hF2
  sep_run
  all_goals simp only [lpRunSphPeelTabs, LpRunSphPeelIn.sp, LpRunSphPeelIn.ch, lpRunSphRefTabs]
  all_goals sep_entail

end MinorDecomp
