/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunHostPtrs
public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresFetch
public import MinorDecomp.Nest.BandAlgoGluePlanarHost
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The Host Peel of Stage (e) (`lpRunHost`)

The host rendition of the band is the refined band map peeled twice: along the top trace of
opening `1`, then along the top trace of opening `2` (call 24, `lpPeelHost`). `lpRunHost` puts
the two top traces into slots `3` and `4` (`lpRunSpheresFetch`), writes the pointer tables of
`lpPeelHost` (`lpRunHostPtrs`), and calls it. The words `host.encode` land at `pOut`, and the two
hole numbers in slot `27`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- The data of the host peel: the input, the outputs of stages (b) to (d), and the slot size. -/
structure LpRunHostIn where
  I : Lemma107PlanarInput
  rc2 : PlanarRectDet
  rb : PlanarRefBandDet
  cyc : PlanarCyclesDet
  hout : rb.outer_ref < rb.M_ref.F
  S : ℕ

namespace LpRunHostIn

variable (x : LpRunHostIn)

/-- The top level. -/
def top : ℕ := 3 * x.I.n + 1

/-- The top trace of opening `1`. -/
def Γ1Top : List ℕ := x.cyc.Γ1.getD x.top []

/-- The top trace of opening `2`. -/
def Γ2Top : List ℕ := x.cyc.Γ2.getD x.top []

/-- The first peel. -/
noncomputable def pl1 := lcPeelDet x.rb.M_ref (lcFlagsFin x.rb.M_ref x.Γ1Top)
  ⟨x.rb.outer_ref, x.hout⟩

/-- The spheres and the host. -/
noncomputable def sh : PlanarSpheresHostDet := planarSpheresHostDet x.I x.rc2 x.rb x.cyc

/-- The facts that the host peel needs. -/
structure Ok : Prop where
  hM : x.rb.M_ref.IsValid
  hχ : x.rb.M_ref.eulerChar = 2
  hC1 : x.rb.M_ref.toMap.IsCycle (lcFlagsFin x.rb.M_ref x.Γ1Top)
  hM1 : x.pl1.1.IsValid
  hχ1 : x.pl1.1.eulerChar = 2
  hC2 : x.pl1.1.toMap.IsCycle (lcFlagsFin x.pl1.1 (x.Γ2Top.map fun z => x.pl1.2.2.1.getD z 0))
  hG1 : ∀ z ∈ x.Γ1Top, z < x.rb.M_ref.F
  hG2 : ∀ z ∈ x.Γ2Top, z < x.rb.M_ref.F
  hfaL : x.rb.surfFaceAs.length = x.rb.surfCells.length
  hfaF : ∀ f ∈ x.rb.surfFaceAs, f < x.rb.M_ref.F
  hmC : (x.rb.surfCells.flatMap Cell.encode).length + (2 * x.sh.sph0.topList.length + 4) +
    (2 * x.sh.sph1.topList.length + 4) ≤ x.S
  hT1 : x.top < x.cyc.Γ1.length
  hT2 : x.top < x.cyc.Γ2.length
  hS17 : 17 ≤ x.S
  hSF : 2 * x.rb.M_ref.F ≤ x.S
  hSF1 : 2 * x.pl1.1.F ≤ x.S
  hSG1 : x.Γ1Top.length ≤ x.S
  hSG2 : x.Γ2Top.length ≤ x.S
  hSH : 4 * x.sh.host.map.F + 4 ≤ 4 * x.S
  hSnc : x.rb.surfCells.length + 2 ≤ x.S

end LpRunHostIn

/-- The tables of the refined band that the host peel reads. -/
def lpRunHostRefTabs (rb : PlanarRefBandDet) (pT0 pT1 pT2 pLab pFA pPF pPO pVF pVO pEF pEO : ℕ) :
    Assn :=
  let ps := rb.surfCells.map Cell.ports
  let vs := rb.surfCells.map Cell.verts
  let es := rb.surfCells.map Cell.edges
  Assn.list pT0 (mapT0Table rb.M_ref.toMap) * Assn.list pT1 (mapT1Table rb.M_ref.toMap) *
  Assn.list pT2 (mapT2Table rb.M_ref.toMap) * Assn.list pLab (nodeMapLabEnc rb.M_ref) *
  Assn.list pFA rb.surfFaceAs *
  Assn.list pPF ps.flatten * Assn.list pPO (csrListOffs ps) *
  Assn.list pVF vs.flatten * Assn.list pVO (csrListOffs vs) *
  Assn.list pEF es.flatten * Assn.list pEO (csrListOffs es)

/-- The pointers of `lpRunHostRefTabs` fit in a word. -/
def LpRunHostRefFits (rb : PlanarRefBandDet) (w pT0 pT1 pT2 pLab pFA pPF pPO pVF pVO pEF pEO : ℕ) :
    Prop :=
  let F := rb.M_ref.F
  let nc := rb.surfCells.length
  pT0 + F < 2 ^ w ∧ pT1 + F < 2 ^ w ∧ pT2 + F < 2 ^ w ∧ pLab + F < 2 ^ w ∧
  pFA + nc < 2 ^ w ∧ pPF + (rb.surfCells.map Cell.ports).flatten.length < 2 ^ w ∧
  pPO + nc + 1 < 2 ^ w ∧ pVF + (rb.surfCells.map Cell.verts).flatten.length < 2 ^ w ∧
  pVO + nc + 1 < 2 ^ w ∧ pEF + (rb.surfCells.map Cell.edges).flatten.length < 2 ^ w ∧
  pEO + nc + 1 < 2 ^ w

/-- Peel the host of the band. -/
wram_def lpRunHost (fetchP ptrsP hostP : ℕ)
    (b, S, pT0, pT1, pT2, pLab, pFA, pPF, pPO, pVF, pVO, pEF, pEO, pG1F, pG1O, pG2F, pG2O,
      pTop0, pTop1, F, nI, outerRef, nc, pOut) {
  l1 := fetchP(pG1F, pG1O, 3 * nI + 1, b + 3 * S)
  l2 := fetchP(pG2F, pG2O, 3 * nI + 1, b + 4 * S)
  r := ptrsP(b, S, pT0, pT1, pT2, pLab, pFA, pPF, pPO, pVF, pVO, pEF, pEO, pTop0, pTop1)
  len := hostP(b, b + S, b + 2 * S, F, l1, l2, outerRef, nc, l1, l2, pOut)
  return len
}

/-- Spec of `lpRunHost`. -/
noncomputable def lpRunHostSpec (w : ℕ) : Spec LpRunHostIn where
  pre := fun x args =>
    let S := x.S
    ⨆ (b : ℕ) (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pFA : ℕ) (pPF : ℕ) (pPO : ℕ)
      (pVF : ℕ) (pVO : ℕ) (pEF : ℕ) (pEO : ℕ) (pG1F : ℕ) (pG1O : ℕ) (pG2F : ℕ) (pG2O : ℕ)
      (pTop0 : ℕ) (pTop1 : ℕ) (pOut : ℕ),
      ⌜args = [b, S, pT0, pT1, pT2, pLab, pFA, pPF, pPO, pVF, pVO, pEF, pEO, pG1F, pG1O, pG2F,
          pG2O, pTop0, pTop1, x.rb.M_ref.F, x.I.n, x.rb.outer_ref, x.rb.surfCells.length,
          pOut] ∧ x.Ok ∧
        LpRunHostRefFits x.rb w pT0 pT1 pT2 pLab pFA pPF pPO pVF pVO pEF pEO ∧
        pG1F + x.cyc.Γ1.flatten.length < 2 ^ w ∧ pG1O + x.cyc.Γ1.length + 1 < 2 ^ w ∧
        pG2F + x.cyc.Γ2.flatten.length < 2 ^ w ∧ pG2O + x.cyc.Γ2.length + 1 < 2 ^ w ∧
        pTop0 + x.sh.sph0.topList.length < 2 ^ w ∧ pTop1 + x.sh.sph1.topList.length < 2 ^ w ∧
        b + 29 * S < 2 ^ w ∧ pOut + 5 * S < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      lpRunHostRefTabs x.rb pT0 pT1 pT2 pLab pFA pPF pPO pVF pVO pEF pEO *
      Assn.list pG1F x.cyc.Γ1.flatten * Assn.list pG1O (csrListOffs x.cyc.Γ1) *
      Assn.list pG2F x.cyc.Γ2.flatten * Assn.list pG2O (csrListOffs x.cyc.Γ2) *
      Assn.list pTop0 x.sh.sph0.topList * Assn.list pTop1 x.sh.sph1.topList *
      Assn.free b (29 * S) * Assn.free pOut (5 * S)
  post := fun x args ret =>
    let S := x.S
    ⨆ (b : ℕ) (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pFA : ℕ) (pPF : ℕ) (pPO : ℕ)
      (pVF : ℕ) (pVO : ℕ) (pEF : ℕ) (pEO : ℕ) (pG1F : ℕ) (pG1O : ℕ) (pG2F : ℕ) (pG2O : ℕ)
      (pTop0 : ℕ) (pTop1 : ℕ) (pOut : ℕ),
      ⌜args = [b, S, pT0, pT1, pT2, pLab, pFA, pPF, pPO, pVF, pVO, pEF, pEO, pG1F, pG1O, pG2F,
          pG2O, pTop0, pTop1, x.rb.M_ref.F, x.I.n, x.rb.outer_ref, x.rb.surfCells.length,
          pOut] ∧
        ret = x.sh.host.encode.length ∧ x.sh.rev0 = false ∧ x.sh.rev1 = false⌝ *
      lpRunHostRefTabs x.rb pT0 pT1 pT2 pLab pFA pPF pPO pVF pVO pEF pEO *
      Assn.list pG1F x.cyc.Γ1.flatten * Assn.list pG1O (csrListOffs x.cyc.Γ1) *
      Assn.list pG2F x.cyc.Γ2.flatten * Assn.list pG2O (csrListOffs x.cyc.Γ2) *
      Assn.list pTop0 x.sh.sph0.topList * Assn.list pTop1 x.sh.sph1.topList *
      Assn.list pOut x.sh.host.encode * Assn.list (b + 27 * S) [x.sh.hole0, x.sh.hole1]

/-- Time of `lpRunHost`: the time of `lpPeelHost`, the two tanks, and the copies. -/
noncomputable def lpRunHostCost (x : LpRunHostIn) : ℕ :=
  let F := x.rb.M_ref.F
  lcPeelCycleCost F x.Γ1Top.length + lcPeelCycleCost F x.Γ2Top.length +
    50 * x.Γ2Top.length + 140 * F + 280 * x.rb.surfCells.length +
    60 * (x.rb.surfCells.flatMap Cell.encode).length +
    120 * (x.sh.sph0.topList.length + x.sh.sph1.topList.length) + 100 * x.S + 2000

end

/-- The top list of a sphere peel has the length of the top trace. -/
public theorem lpRunSph_topList_length (G : Graph) (n : ℕ) (rb : PlanarRefBandDet) (f : ℕ)
    (ports : List ℕ) (Ds : List Cycle) (Γs : List (List ℕ)) (Γo : List ℕ)
    (hout : rb.outer_ref < rb.M_ref.F) :
    (lpPeelSphereDet G n rb f ports Ds Γs Γo).topList.length =
      (Γs.getD (3 * n + 1) []).length := by
  unfold lpPeelSphereDet
  rw [dite_eq_left hout]
  dsimp only
  split_ifs <;>
  · simp only [List.length_map, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases Γs[3 * n + 1]? <;> simp

/-- The first sphere of `planarSpheresHostDet`. -/
public theorem lpRunHost_sph0 (I : Lemma107PlanarInput) (rc2 : PlanarRectDet)
    (rb : PlanarRefBandDet) (cyc : PlanarCyclesDet) :
    (planarSpheresHostDet I rc2 rb cyc).sph0 = lpPeelSphereDet I.S.graph I.n rb rb.f_open1
      (bandOpeningDet rc2.xR rc2.yR rc2.inR rb.inG1) cyc.D1 cyc.Γ1
      (cyc.Γ2.getD (3 * I.n + 1) []) := by
  unfold planarSpheresHostDet
  dsimp only
  split_ifs <;> rfl

/-- The second sphere of `planarSpheresHostDet`. -/
public theorem lpRunHost_sph1 (I : Lemma107PlanarInput) (rc2 : PlanarRectDet)
    (rb : PlanarRefBandDet) (cyc : PlanarCyclesDet) :
    (planarSpheresHostDet I rc2 rb cyc).sph1 = lpPeelSphereDet I.S.graph I.n rb rb.f_open2
      (bandOpeningDet rc2.y1 rc2.x1 rc2.inL rb.inG2) cyc.D2 cyc.Γ2
      (cyc.Γ1.getD (3 * I.n + 1) []) := by
  unfold planarSpheresHostDet
  dsimp only
  split_ifs <;> rfl

/-- The first slot of `N + 1` slots of `S` words, and the other `N` slots. -/
private theorem lpRunHost_slot (a S N : ℕ) :
    Assn.free a ((N + 1) * S) = Assn.free a S * Assn.free (a + S) (N * S) := by
  rw [Nat.succ_mul, Nat.add_comm (N * S) S, Assn.free_add']

/-- Free words as a tank with a debt of the same size. -/
private theorem lpRunHost_tank (a F : ℕ) :
    Assn.free a (F + F) = Assn.tank a (F + F + 0) * $ (-((F + F : ℕ) : ℤ)) := by
  simp only [Nat.add_zero, Assn.tank, mul_assoc, Assn.credits_mul_credits_neg, mul_one]

set_option maxHeartbeats 2000000 in
public theorem lpRunHost_meets {w : ℕ} {p : Program} {fn fetchP ptrsP hostP : ℕ}
    (hp : p.procs[fn]? = some (lpRunHost fetchP ptrsP hostP))
    (hfe : Meets w p fetchP ((lpRunSpheresFetchSpec w).withCost fun x _ =>
      lpRunSpheresFetchCost (x.1.getD x.2 []).length))
    (hpt : Meets w p ptrsP ((lpRunHostPtrsSpec w).withCost fun _ _ => lpRunHostPtrsCost))
    (hho : Meets w p hostP ((lpPeelHostSpec w).withCost fun x _ => lpPeelHostCost x)) :
    Meets w p fn ((lpRunHostSpec w).withCost fun x _ => lpRunHostCost x) := by
  sep_enter x with hok hfit hG1F hG1O hG2F hG2O hT0 hT1' hb hpO hw
  obtain ⟨hM, hχ, hC1, hM1, hχ1, hC2, hG1, hG2, hfaL, hfaF, hmC, hT1, hT2, hS17, hSF, hSF1, hSG1,
    hSG2, hSH, hSnc⟩ := hok
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := hfit
  dsimp only [lpRunHostCost, lpPeelHostCost, lpRunSpheresFetchCost, lpRunHostPtrsCost] at *
  simp only [LpRunHostIn.Γ1Top, LpRunHostIn.Γ2Top, LpRunHostIn.top, LpRunHostIn.pl1,
    LpRunHostIn.sh] at *
  have ht0 : (planarSpheresHostDet x.I x.rc2 x.rb x.cyc).sph0.topList.length =
      (x.cyc.Γ1.getD (3 * x.I.n + 1) []).length := by
    rw [lpRunHost_sph0, lpRunSph_topList_length _ _ _ _ _ _ _ _ x.hout]
  have ht1 : (planarSpheresHostDet x.I x.rc2 x.rb x.cyc).sph1.topList.length =
      (x.cyc.Γ2.getD (3 * x.I.n + 1) []).length := by
    rw [lpRunHost_sph1, lpRunSph_topList_length _ _ _ _ _ _ _ _ x.hout]
  simp only [lpRunHostRefTabs]
  sep_apply (lpRunHost_slot b x.S 28)
  sep_apply (lpRunHost_slot (b + x.S) x.S 27)
  sep_apply (lpRunHost_slot (b + 2 * x.S) x.S 26)
  sep_apply (lpRunHost_slot (b + 3 * x.S) x.S 25)
  sep_apply (lpRunHost_slot (b + 4 * x.S) x.S 24)
  sep_apply (lpRunHost_slot (b + 5 * x.S) x.S 23)
  sep_apply (lpRunHost_slot (b + 6 * x.S) x.S 22)
  sep_apply (lpRunHost_slot (b + 7 * x.S) x.S 21)
  sep_apply (lpRunHost_slot (b + 8 * x.S) x.S 20)
  sep_apply (lpRunHost_slot (b + 9 * x.S) x.S 19)
  sep_apply (lpRunHost_slot (b + 10 * x.S) x.S 18)
  sep_apply (lpRunHost_slot (b + 11 * x.S) x.S 17)
  sep_apply (lpRunHost_slot (b + 12 * x.S) x.S 16)
  sep_apply (lpRunHost_slot (b + 13 * x.S) x.S 15)
  sep_apply (lpRunHost_slot (b + 14 * x.S) x.S 14)
  sep_apply (lpRunHost_slot (b + 15 * x.S) x.S 13)
  sep_apply (lpRunHost_slot (b + 16 * x.S) x.S 12)
  sep_apply (lpRunHost_slot (b + 17 * x.S) x.S 11)
  sep_apply (lpRunHost_slot (b + 18 * x.S) x.S 10)
  sep_apply (lpRunHost_slot (b + 19 * x.S) x.S 9)
  sep_apply (lpRunHost_slot (b + 20 * x.S) x.S 8)
  sep_apply (lpRunHost_slot (b + 21 * x.S) x.S 7)
  sep_apply (lpRunHost_slot (b + 22 * x.S) x.S 6)
  sep_apply (lpRunHost_slot (b + 23 * x.S) x.S 5)
  sep_apply (lpRunHost_slot (b + 24 * x.S) x.S 4)
  sep_apply (lpRunHost_slot (b + 25 * x.S) x.S 3)
  sep_apply (lpRunHost_slot (b + 26 * x.S) x.S 2)
  sep_apply (lpRunHost_slot (b + 27 * x.S) x.S 1)
  sep_apply (lp_free_split (h := b) (n := x.S)
    (k := 17) (by wr_omega))
  sep_apply (lp_free_split (h := b + x.S) (n := x.S)
    (k := 10) (by wr_omega))
  sep_apply (lp_free_split (h := b + 2 * x.S) (n := x.S)
    (k := 12) (by wr_omega))
  sep_apply (lp_free_split (h := b + 3 * x.S) (n := x.S)
    (k := (x.cyc.Γ1.getD (3 * x.I.n + 1) []).length) (by wr_omega))
  sep_apply (lp_free_split (h := b + 4 * x.S) (n := x.S)
    (k := (x.cyc.Γ2.getD (3 * x.I.n + 1) []).length) (by wr_omega))
  sep_apply (lp_free_split (h := b + 5 * x.S) (n := x.S)
    (k := x.rb.M_ref.F) (by wr_omega))
  sep_apply (lp_free_split (h := b + 6 * x.S) (n := x.S)
    (k := x.rb.M_ref.F + x.rb.M_ref.F) (by wr_omega))
  sep_apply (lp_free_split (h := b + 7 * x.S) (n := x.S)
    (k := (x.cyc.Γ1.getD (3 * x.I.n + 1) []).length) (by wr_omega))
  sep_apply (lp_free_split (h := b + 8 * x.S) (n := x.S)
    (k := x.rb.M_ref.F) (by wr_omega))
  sep_apply (lp_free_split (h := b + 9 * x.S) (n := x.S)
    (k := x.rb.M_ref.F) (by wr_omega))
  sep_apply (lp_free_split (h := b + 10 * x.S) (n := x.S)
    (k := x.rb.M_ref.F) (by wr_omega))
  sep_apply (lp_free_split (h := b + 11 * x.S) (n := x.S)
    (k := x.rb.M_ref.F) (by wr_omega))
  sep_apply (lp_free_split (h := b + 12 * x.S) (n := x.S)
    (k := x.rb.M_ref.F) (by wr_omega))
  sep_apply (lp_free_split (h := b + 13 * x.S) (n := x.S)
    (k := x.rb.M_ref.F) (by wr_omega))
  sep_apply (lp_free_split (h := b + 14 * x.S) (n := x.S)
    (k := 1) (by wr_omega))
  sep_apply (lp_free_split (h := b + 15 * x.S) (n := x.S)
    (k := (x.cyc.Γ2.getD (3 * x.I.n + 1) []).length) (by wr_omega))
  sep_apply (lp_free_split (h := b + 16 * x.S) (n := x.S)
    (k := (lcPeelDet x.rb.M_ref (lcFlagsFin x.rb.M_ref (x.cyc.Γ1.getD (3 * x.I.n + 1) []))
      ⟨x.rb.outer_ref, x.hout⟩).1.F) (by wr_omega))
  sep_apply (lp_free_split (h := b + 17 * x.S) (n := x.S)
    (k := (lcPeelDet x.rb.M_ref (lcFlagsFin x.rb.M_ref (x.cyc.Γ1.getD (3 * x.I.n + 1) []))
      ⟨x.rb.outer_ref, x.hout⟩).1.F +
      (lcPeelDet x.rb.M_ref (lcFlagsFin x.rb.M_ref (x.cyc.Γ1.getD (3 * x.I.n + 1) []))
      ⟨x.rb.outer_ref, x.hout⟩).1.F) (by wr_omega))
  sep_apply (lp_free_split (h := b + 18 * x.S) (n := x.S)
    (k := (x.cyc.Γ2.getD (3 * x.I.n + 1) []).length) (by wr_omega))
  sep_apply (lp_free_split (h := b + 19 * x.S) (n := x.S)
    (k := (lcPeelDet x.rb.M_ref (lcFlagsFin x.rb.M_ref (x.cyc.Γ1.getD (3 * x.I.n + 1) []))
      ⟨x.rb.outer_ref, x.hout⟩).1.F) (by wr_omega))
  sep_apply (lp_free_split (h := b + 20 * x.S) (n := x.S)
    (k := (lcPeelDet x.rb.M_ref (lcFlagsFin x.rb.M_ref (x.cyc.Γ1.getD (3 * x.I.n + 1) []))
      ⟨x.rb.outer_ref, x.hout⟩).1.F) (by wr_omega))
  sep_apply (lp_free_split (h := b + 21 * x.S) (n := x.S)
    (k := (lcPeelDet x.rb.M_ref (lcFlagsFin x.rb.M_ref (x.cyc.Γ1.getD (3 * x.I.n + 1) []))
      ⟨x.rb.outer_ref, x.hout⟩).1.F) (by wr_omega))
  sep_apply (lp_free_split (h := b + 22 * x.S) (n := x.S)
    (k := (lcPeelDet x.rb.M_ref (lcFlagsFin x.rb.M_ref (x.cyc.Γ1.getD (3 * x.I.n + 1) []))
      ⟨x.rb.outer_ref, x.hout⟩).1.F) (by wr_omega))
  sep_apply (lp_free_split (h := b + 23 * x.S) (n := x.S)
    (k := (lcPeelDet x.rb.M_ref (lcFlagsFin x.rb.M_ref (x.cyc.Γ1.getD (3 * x.I.n + 1) []))
      ⟨x.rb.outer_ref, x.hout⟩).1.F) (by wr_omega))
  sep_apply (lp_free_split (h := b + 24 * x.S) (n := x.S)
    (k := (lcPeelDet x.rb.M_ref (lcFlagsFin x.rb.M_ref (x.cyc.Γ1.getD (3 * x.I.n + 1) []))
      ⟨x.rb.outer_ref, x.hout⟩).1.F) (by wr_omega))
  sep_apply (lp_free_split (h := b + 25 * x.S) (n := x.S)
    (k := 1) (by wr_omega))
  sep_apply (lp_free_split (h := b + 26 * x.S) (n := x.S)
    (k := 1) (by wr_omega))
  sep_apply (lp_free_split (h := b + 27 * x.S) (n := x.S)
    (k := 2) (by wr_omega))
  sep_apply (lp_free_split (h := b + 28 * x.S) (n := x.S)
    (k := 2) (by wr_omega))
  sep_step from (x.cyc.Γ1, 3 * x.I.n + 1)
  sep_step from (x.cyc.Γ2, 3 * x.I.n + 1)
  sep_step from x.S
  simp only [lpRunHostPeel1Ptrs, lpRunHostPeel2Ptrs, lpRunHostOutPtrs]
  sep_apply (lpRunHost_tank (b + 6 * x.S) x.rb.M_ref.F)
  sep_apply (lpRunHost_tank (b + 17 * x.S) ((lcPeelDet x.rb.M_ref
    (lcFlagsFin x.rb.M_ref (x.cyc.Γ1.getD (3 * x.I.n + 1) [])) ⟨x.rb.outer_ref, x.hout⟩).1.F))
  sep_apply (show Assn.list pPF (x.rb.surfCells.map Cell.ports).flatten =
    Assn.list pPF ((x.rb.surfCells.map Cell.ports).flatten ++ []) by rw [List.append_nil])
  sep_apply (show Assn.list pVF (x.rb.surfCells.map Cell.verts).flatten =
    Assn.list pVF ((x.rb.surfCells.map Cell.verts).flatten ++ []) by rw [List.append_nil])
  sep_apply (show Assn.list pEF (x.rb.surfCells.map Cell.edges).flatten =
    Assn.list pEF ((x.rb.surfCells.map Cell.edges).flatten ++ []) by rw [List.append_nil])
  sep_apply (lp_free_split (h := pOut) (n := 5 * x.S)
    (k := 1 + 4 * (planarSpheresHostDet x.I x.rc2 x.rb x.cyc).host.map.F + 2 + x.S + 1)
    (by wr_omega))
  sep_step from (⟨x.I, x.rc2, x.rb, x.cyc, x.hout, [], [], [], 0, 0, x.S, pT0, pT1, pT2, pLab,
    b + 3 * x.S, b + 5 * x.S, b + 6 * x.S, b + 7 * x.S, b + 8 * x.S, b + 9 * x.S, b + 10 * x.S,
    b + 11 * x.S, b + 12 * x.S, b + 13 * x.S, b + 14 * x.S, b + 4 * x.S, b + 15 * x.S,
    b + 16 * x.S, b + 17 * x.S, b + 18 * x.S, b + 19 * x.S, b + 20 * x.S, b + 21 * x.S,
    b + 22 * x.S, b + 23 * x.S, b + 24 * x.S, b + 25 * x.S,
    pFA, pPF, pPO, pVF, pVO, pEF, pEO, pTop0, pTop1, b + 26 * x.S, b + 27 * x.S,
    b + 28 * x.S⟩ : PeelHostInput)
  sep_apply (show Assn.list pPF ((x.rb.surfCells.map Cell.ports).flatten ++ []) =
    Assn.list pPF (x.rb.surfCells.map Cell.ports).flatten by rw [List.append_nil])
  sep_apply (show Assn.list pVF ((x.rb.surfCells.map Cell.verts).flatten ++ []) =
    Assn.list pVF (x.rb.surfCells.map Cell.verts).flatten by rw [List.append_nil])
  sep_apply (show Assn.list pEF ((x.rb.surfCells.map Cell.edges).flatten ++ []) =
    Assn.list pEF (x.rb.surfCells.map Cell.edges).flatten by rw [List.append_nil])
  sep_apply (Assn.list_append pOut (planarSpheresHostDet x.I x.rc2 x.rb x.cyc).host.encode _)
  have hlen' : len = x.sh.host.encode.length := by dsimp only [LpRunHostIn.sh]; assumption
  sep_run
  simp only [lpRunHostRefTabs]
  sep_entail

end MinorDecomp
