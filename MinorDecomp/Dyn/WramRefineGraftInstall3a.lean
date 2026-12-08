module

public import MinorDecomp.Dyn.WramRefineGraftInstall1
public import MinorDecomp.Dyn.WramPrefixEngine
import MinorDecomp.Wram.FastArithHook

/-!
# Refinement Component Grafting — Phase 4a Composite (`refGraftInstallNodesZero`, `refGraftInstallGeom`)

Implements and verifies:
1. `refGraftInstallNodesZero`: installs `kNew` new nodes' geometry (`par, left, right, bagLen, bag`)
   and zeroes their `B * B`-word edge-matrix rows directly in place via `refGraftCopyRow` and
   `refGraftZeroRange` (avoiding any `O(kNew * B²)` zero-buffer scratch allocation), matching
   `installNodesModel B allocIds nPar nLeft nRight nBL nBag (List.replicate (kNew * (B * B)) 0) g0 kNew`
   in `O(kNew * (B² + 1) + 1)` time.
2. `refGraftInstallGeom`: composes `refGraftPopFreeIds`, 3× `refGraftRemapPtrArr`,
   `refGraftFillAppNewPar`, `refGraftInstallNodesZero`, `tdReattachApps`, and `refGraftRetireExp`,
   returning `rootG = allocIds[rootLoc]` in `O(kNew * (B² + 1) + nBlk + nTot + 1)` time. Its
   postcondition matches the exact pure state `(g2, free2, rootG)` verified by
   `refGraft_phase4a_spec` (`WramRefineGraftBridge4aSpec.lean`).
-/

open WordRAM
open scoped WordRAM.Sep

namespace MinorDecomp.Dyn

@[expose] public section

/-! ### 1. `refGraftInstallNodesZero` (In-Place Zero-Edge Node Installation) -/

private lemma flatRow_replicate_zero {m BB i : ℕ} (hi : i < m) :
    flatRow (List.replicate (m * BB) 0) BB i = List.replicate BB 0 := by
  unfold flatRow
  rw [List.drop_replicate, List.take_replicate, Nat.min_eq_left]
  have h1 : (i + 1) * BB ≤ m * BB := Nat.mul_le_mul_right BB hi
  have h2 : (i + 1) * BB = i * BB + BB := by ring
  wr_omega

/-- Installs `kNew` nodes' `(par, left, right, bagLen, bag)` into the active arrays and zeroes
each installed node's `B * B`-word edge row in place, in `O(kNew * (B² + 1) + 1)` time. -/
wram_def refGraftInstallNodesZero (copyRowP zeroP : ℕ)
    (pPar, pLeft, pRight, pBagLen, pBag, pEdges,
     pNodes, m, pNPar, pNLeft, pNRight, pNBL, pNBag, B) {
  BB := B * B
  i := 0
  while i < m {
    x := mem[pNodes + i]
    v := mem[pNPar + i]
    mem[pPar + x] := v
    v := mem[pNLeft + i]
    mem[pLeft + x] := v
    v := mem[pNRight + i]
    mem[pRight + x] := v
    v := mem[pNBL + i]
    mem[pBagLen + x] := v
    sB := pNBag + i * B
    dB := pBag + x * B
    _r := copyRowP(sB, dB, B)
    dE := pEdges + x * BB
    _r := zeroP(BB, dE)
    i := i + 1
  }
  return 0
}

structure RefGraftInstallZeroIn where
  cap : ℕ
  B : ℕ
  g : TdGeomArrays
  nodes : List ℕ
  nPar : List ℕ
  nLeft : List ℕ
  nRight : List ℕ
  nBL : List ℕ
  nBag : List ℕ

def refGraftInstallNodesZeroSpec (ws : ℕ) : Spec RefGraftInstallZeroIn where
  pre := fun d args =>
    ⨆ (pPar : ℕ) (pLeft : ℕ) (pRight : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ)
      (pNodes : ℕ) (pNPar : ℕ) (pNLeft : ℕ) (pNRight : ℕ) (pNBL : ℕ) (pNBag : ℕ),
      ⌜args = [pPar, pLeft, pRight, pBagLen, pBag, pEdges,
               pNodes, d.nodes.length, pNPar, pNLeft, pNRight, pNBL, pNBag, d.B] ∧
        d.g.parList.length = d.cap ∧ d.g.leftList.length = d.cap ∧
        d.g.rightList.length = d.cap ∧ d.g.blList.length = d.cap ∧
        d.g.bagFlat.length = d.cap * d.B ∧ d.g.edgesFlat.length = d.cap * (d.B * d.B) ∧
        d.nPar.length = d.nodes.length ∧ d.nLeft.length = d.nodes.length ∧
        d.nRight.length = d.nodes.length ∧ d.nBL.length = d.nodes.length ∧
        d.nBag.length = d.nodes.length * d.B ∧
        (∀ i (hi : i < d.nodes.length), d.nodes[i]'hi < d.cap) ∧
        d.cap * (d.B * d.B) + d.nodes.length * d.B + d.B * d.B + d.cap + d.nodes.length + 32 < 2 ^ ws⌝ *
      Assn.list pPar d.g.parList * Assn.list pLeft d.g.leftList * Assn.list pRight d.g.rightList *
      Assn.list pBagLen d.g.blList * Assn.list pBag d.g.bagFlat * Assn.list pEdges d.g.edgesFlat *
      Assn.list pNodes d.nodes * Assn.list pNPar d.nPar * Assn.list pNLeft d.nLeft *
      Assn.list pNRight d.nRight * Assn.list pNBL d.nBL * Assn.list pNBag d.nBag
  post := fun d args o =>
    ⨆ (pPar : ℕ) (pLeft : ℕ) (pRight : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ)
      (pNodes : ℕ) (pNPar : ℕ) (pNLeft : ℕ) (pNRight : ℕ) (pNBL : ℕ) (pNBag : ℕ),
      let nEdg := List.replicate (d.nodes.length * (d.B * d.B)) 0
      let g' := installNodesModel d.B d.nodes d.nPar d.nLeft d.nRight d.nBL d.nBag nEdg d.g d.nodes.length
      ⌜args = [pPar, pLeft, pRight, pBagLen, pBag, pEdges,
               pNodes, d.nodes.length, pNPar, pNLeft, pNRight, pNBL, pNBag, d.B] ∧ o = 0⌝ *
      Assn.list pPar g'.parList * Assn.list pLeft g'.leftList * Assn.list pRight g'.rightList *
      Assn.list pBagLen g'.blList * Assn.list pBag g'.bagFlat * Assn.list pEdges g'.edgesFlat *
      Assn.list pNodes d.nodes * Assn.list pNPar d.nPar * Assn.list pNLeft d.nLeft *
      Assn.list pNRight d.nRight * Assn.list pNBL d.nBL * Assn.list pNBag d.nBag

private irreducible_def RefGraftInstallZeroInv (d : RefGraftInstallZeroIn)
    (i : ℕ) (gCur : TdGeomArrays) : Prop :=
  i ≤ d.nodes.length ∧
  gCur = installNodesModel d.B d.nodes d.nPar d.nLeft d.nRight d.nBL d.nBag
    (List.replicate (d.nodes.length * (d.B * d.B)) 0) d.g i

set_option maxHeartbeats 800000 in
theorem refGraftInstallNodesZero_meets {ws : ℕ} {prog : Program} {f copyRowP zeroP : ℕ}
    (hp : prog.procs[f]? = some (refGraftInstallNodesZero copyRowP zeroP))
    (hcopy : Meets ws prog copyRowP ((refGraftCopyRowSpec ws).withCost fun (len, _, _) _ => 35 * len + 25))
    (hzero : Meets ws prog zeroP ((refGraftZeroRangeSpec ws).withCost fun (len, _) _ => 25 * len + 25)) :
    Meets ws prog f ((refGraftInstallNodesZeroSpec ws).withCost fun d _ =>
      d.nodes.length * (35 * d.B + 25 * (d.B * d.B) + 170) + 40) := by
  sep_enter d with hpar hl hr hbl hbag hedg hnP hnL hnR hnBL hnBag hxlt hws
  sep_words
  wr_set m := d.nodes.length
  wr_set BB := d.B * d.B
  have hxlt' : ∀ i < m, d.nodes.getD i 0 < d.cap := fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]; exact hxlt i hi
  have hB_le_BB : d.B ≤ BB := Nat.le_mul_self d.B
  have hBB_ws : BB < 2 ^ ws := by wr_omega
  have hcapB_le : d.cap * d.B ≤ d.cap * BB := Nat.mul_le_mul_left d.cap hB_le_BB
  sep_step -- BB := B * B
  have hBB1 : BB_1 = BB := hBB_1; subst hBB1
  sep_step -- i := 0
  wr_set stepC := 35 * d.B + 25 * BB + 170 with hsc_def
  sep_while (fun st : ℕ × TdGeomArrays × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[pPar, pLeft, pRight, pBagLen, pBag, pEdges,
        pNodes, m, pNPar, pNLeft, pNRight, pNBL, pNBag, d.B,
        BB, st.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1,
        st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2],
      RefGraftInstallZeroInv d st.1 st.2.1,
      (m - st.1) * stepC + 12,
      [Assn.list pPar st.2.1.parList, Assn.list pLeft st.2.1.leftList, Assn.list pRight st.2.1.rightList,
       Assn.list pBagLen st.2.1.blList, Assn.list pBag st.2.1.bagFlat, Assn.list pEdges st.2.1.edgesFlat,
       Assn.list pNodes d.nodes, Assn.list pNPar d.nPar, Assn.list pNLeft d.nLeft,
       Assn.list pNRight d.nRight, Assn.list pNBL d.nBL, Assn.list pNBag d.nBag]⟩ : SInv))
    (fun st => m - st.1)
    from (0, d.g, 0, 0, 0, 0, 0, 0)
    with ⟨i, gCur, x0, v0, sB0, dB0, dE0, r0⟩
  · rw [RefGraftInstallZeroInv_def] at hinv
    rcases hinv with ⟨hi_le, hgCur⟩
    have hi_lt : i < m := by wr_omega
    obtain ⟨hgPar, hgL, hgR, hgBL, hgBag, hgEdg⟩ :=
      hgCur ▸ installNodesModel_lengths hpar hl hr hbl hbag hedg hnBag List.length_replicate hxlt' hi_le
    wr_set x := d.nodes[i]'hi_lt
    have hx_cap : x < d.cap := hxlt i hi_lt
    have hx_get : d.nodes.getD i 0 = x := List.getD_eq_getElem _ _ hi_lt
    have hpN_i : pNodes + i < 2 ^ ws := by have := hwords_7 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hpNP_i : pNPar + i < 2 ^ ws := by have := hwords_8 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hpNL_i : pNLeft + i < 2 ^ ws := by have := hwords_9 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hpNR_i : pNRight + i < 2 ^ ws := by have := hwords_10 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hpNBL_i : pNBL + i < 2 ^ ws := by have := hwords_11 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hpP_x : pPar + x < 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hpL_x : pLeft + x < 2 ^ ws := by have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hpR_x : pRight + x < 2 ^ ws := by have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hpBL_x : pBagLen + x < 2 ^ ws := by have := hwords_4 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hiB_ws : i * d.B < 2 ^ ws := by
      have : i * d.B ≤ m * d.B := Nat.mul_le_mul_right d.B (le_of_lt hi_lt); wr_omega
    have hxB_ws : x * d.B < 2 ^ ws := by
      have : x * d.B ≤ d.cap * d.B := Nat.mul_le_mul_right d.B (le_of_lt hx_cap); wr_omega
    have hxBB_ws : x * BB < 2 ^ ws := by
      have : x * BB ≤ d.cap * BB := Nat.mul_le_mul_right BB (le_of_lt hx_cap); wr_omega
    have hsB_ws : pNBag + i * d.B < 2 ^ ws := by
      by_cases hB0 : d.B = 0
      · simp [hB0]; exact hwords_25
      · have := hwords_12 (List.ne_nil_of_length_pos (by rw [hnBag]; exact Nat.mul_pos (by wr_omega) (by wr_omega)))
        have : i * d.B < m * d.B := Nat.mul_lt_mul_of_pos_right hi_lt (by wr_omega); wr_omega
    have hdB_ws : pBag + x * d.B < 2 ^ ws := by
      by_cases hB0 : d.B = 0
      · simp [hB0]; exact hwords_17
      · have := hwords_5 (List.ne_nil_of_length_pos (by rw [hbag]; exact Nat.mul_pos (by wr_omega) (by wr_omega)))
        have : x * d.B < d.cap * d.B := Nat.mul_lt_mul_of_pos_right hx_cap (by wr_omega); wr_omega
    have hdE_ws : pEdges + x * BB < 2 ^ ws := by
      by_cases hB0 : BB = 0
      · simp [hB0]; exact hwords_18
      · have := hwords_6 (List.ne_nil_of_length_pos (by rw [hedg]; exact Nat.mul_pos (by wr_omega) (by wr_omega)))
        have : x * BB < d.cap * BB := Nat.mul_lt_mul_of_pos_right hx_cap (by wr_omega); wr_omega
    sep_step -- x := mem[pNodes + i]
    have hx1 : x_1 = x := hx_1; subst hx1
    sep_step -- v := mem[pNPar + i]
    subst hv
    sep_step -- mem[pPar + x] := v
    sep_step -- v := mem[pNLeft + i]
    subst hv
    sep_step -- mem[pLeft + x] := v
    sep_step -- v := mem[pNRight + i]
    subst hv
    sep_step -- mem[pRight + x] := v
    sep_step -- v := mem[pNBL + i]
    subst hv
    sep_step -- mem[pBagLen + x] := v
    sep_step -- sB := pNBag + i * B
    have hsB1 : sB = pNBag + i * d.B := hsB; subst hsB1
    sep_step -- dB := pBag + x * B
    have hdB1 : dB = pBag + x * d.B := hdB; subst hdB1
    have hlen_nB : (flatRow d.nBag d.B i).length = d.B := flatRow_length hnBag hi_lt
    have hlen_gB : (flatRow gCur.bagFlat d.B x).length = d.B := flatRow_length hgBag hx_cap
    sep_apply (assn_flat_split_row pNBag hnBag hi_lt)
    sep_apply (assn_flat_split_row pBag hgBag hx_cap)
    sep_step from ((d.B, flatRow d.nBag d.B i, flatRow gCur.bagFlat d.B x))
    have hbag_row_eq : (flatRow d.nBag d.B i).take d.B ++ (flatRow gCur.bagFlat d.B x).drop d.B =
        flatRow d.nBag d.B i := by
      rw [List.take_of_length_le (le_of_eq hlen_nB), List.drop_of_length_le (le_of_eq hlen_gB), List.append_nil]
    rw [hbag_row_eq]
    sep_apply (assn_flat_split_row pNBag hnBag hi_lt).symm
    sep_apply (assn_flat_set_row pBag hgBag hlen_nB hx_cap).symm
    sep_step -- dE := pEdges + x * BB
    have hdE1 : dE = pEdges + x * BB := hdE; subst hdE1
    have hlen_gE : (flatRow gCur.edgesFlat BB x).length = BB := flatRow_length hgEdg hx_cap
    sep_apply (assn_flat_split_row pEdges hgEdg hx_cap)
    sep_step from ((BB, flatRow gCur.edgesFlat BB x))
    have hedg_row_eq : List.replicate BB 0 ++ (flatRow gCur.edgesFlat BB x).drop BB =
        flatRow (List.replicate (m * BB) 0) BB i := by
      rw [List.drop_of_length_le (le_of_eq hlen_gE), List.append_nil, flatRow_replicate_zero hi_lt]
    rw [hedg_row_eq]
    have hlen_nE : (flatRow (List.replicate (m * BB) 0) BB i).length = BB :=
      flatRow_length List.length_replicate hi_lt
    sep_apply (assn_flat_set_row pEdges hgEdg hlen_nE hx_cap).symm
    have hnp_get : d.nPar[i]'(by wr_omega) = d.nPar.getD i 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hnl_get : d.nLeft[i]'(by wr_omega) = d.nLeft.getD i 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hnr_get : d.nRight[i]'(by wr_omega) = d.nRight.getD i 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hnbl_get : d.nBL[i]'(by wr_omega) = d.nBL.getD i 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    wr_set gNext := installOneNode d.B d.nodes d.nPar d.nLeft d.nRight d.nBL d.nBag
      (List.replicate (m * BB) 0) i gCur
    have hinv' : RefGraftInstallZeroInv d (i + 1) gNext := by
      rw [RefGraftInstallZeroInv_def]
      exact ⟨by wr_omega, by dsimp only [gNext, installNodesModel]; rw [← hgCur]⟩
    sep_apply (show Assn.list pPar (gCur.parList.set x (d.nPar[i]'(by wr_omega))) = Assn.list pPar gNext.parList from by
      simp only [gNext, installOneNode, hx_get, hnp_get])
    sep_apply (show Assn.list pLeft (gCur.leftList.set x (d.nLeft[i]'(by wr_omega))) = Assn.list pLeft gNext.leftList from by
      simp only [gNext, installOneNode, hx_get, hnl_get])
    sep_apply (show Assn.list pRight (gCur.rightList.set x (d.nRight[i]'(by wr_omega))) = Assn.list pRight gNext.rightList from by
      simp only [gNext, installOneNode, hx_get, hnr_get])
    sep_apply (show Assn.list pBagLen (gCur.blList.set x (d.nBL[i]'(by wr_omega))) = Assn.list pBagLen gNext.blList from by
      simp only [gNext, installOneNode, hx_get, hnbl_get])
    sep_apply (show Assn.list pBag (flatSetRow gCur.bagFlat d.B x (flatRow d.nBag d.B i)) = Assn.list pBag gNext.bagFlat from by
      simp only [gNext, installOneNode, hx_get])
    sep_apply (show Assn.list pEdges (flatSetRow gCur.edgesFlat BB x (flatRow (List.replicate (m * BB) 0) BB i)) =
        Assn.list pEdges gNext.edgesFlat from by
      simp only [gNext, installOneNode, hx_get, BB])
    sep_step -- i := i + 1
  · rw [RefGraftInstallZeroInv_def] at hinv
    rcases hinv with ⟨hi_le, hgCur⟩
    have hi_eq : i = m := by wr_omega
    subst hi_eq; subst hgCur
    sep_step -- return 0
  · rw [RefGraftInstallZeroInv_def]; exact ⟨Nat.zero_le _, rfl⟩

/-! ### 2. `refGraftInstallGeom` (Full Phase 4a Composite) -/

/-- Bundled active geometry + free-stack arrays for `refGraftInstallGeom`. -/
irreducible_def RefGraftGeomFreeAssn
    (pPar pLeft pRight pBagLen pBag pEdges pFree : ℕ)
    (g : TdGeomArrays) (freeList : List ℕ) : Assn :=
  Assn.list pPar g.parList * Assn.list pLeft g.leftList * Assn.list pRight g.rightList *
  Assn.list pBagLen g.blList * Assn.list pBag g.bagFlat * Assn.list pEdges g.edgesFlat *
  Assn.list pFree freeList

/-- Bundled 6-array active geometry (excluding `free`). -/
irreducible_def RefGraftGeomOnlyAssn
    (pPar pLeft pRight pBagLen pBag pEdges : ℕ) (g : TdGeomArrays) : Assn :=
  Assn.list pPar g.parList * Assn.list pLeft g.leftList * Assn.list pRight g.rightList *
  Assn.list pBagLen g.blList * Assn.list pBag g.bagFlat * Assn.list pEdges g.edgesFlat

/-- Bundled local tree + bag arrays (read-only during Phase 4a). -/
irreducible_def RefGraftLocReadAssn
    (pLocPar pLocLeft pLocRight pLocBL pLocBag : ℕ)
    (locPar locLeft locRight locBL locBag : List ℕ) : Assn :=
  Assn.list pLocPar locPar * Assn.list pLocLeft locLeft * Assn.list pLocRight locRight *
  Assn.list pLocBL locBL * Assn.list pLocBag locBag

/-- Bundled local pointer arrays `(locPar, locLeft, locRight)`. -/
irreducible_def RefGraftLocPtrAssn
    (pLocPar pLocLeft pLocRight : ℕ) (locPar locLeft locRight : List ℕ) : Assn :=
  Assn.list pLocPar locPar * Assn.list pLocLeft locLeft * Assn.list pLocRight locRight

/-- Bundled local bag arrays `(locBL, locBag)`. -/
irreducible_def RefGraftLocBagAssn
    (pLocBL pLocBag : ℕ) (locBL locBag : List ℕ) : Assn :=
  Assn.list pLocBL locBL * Assn.list pLocBag locBag

/-- Bundled Phase 4a scratch arrays `(allocIds, nPar, nLeft, nRight, appNewPar)`. -/
irreducible_def RefGraftPhase4aScrAssn
    (pAllocIds pNPar pNLeft pNRight pAppNewPar : ℕ)
    (allocIds nPar nLeft nRight appNewPar : List ℕ) : Assn :=
  Assn.list pAllocIds allocIds * Assn.list pNPar nPar * Assn.list pNLeft nLeft *
  Assn.list pNRight nRight * Assn.list pAppNewPar appNewPar

/-! ### 2a. `refGraftInstallGeomPrep` (Stage A: Pop IDs, Remap Pointers, Compute Blockage Parents) -/

/-- Pops `kNew` free node IDs, remaps `locPar/locLeft/locRight` into `nPar/nLeft/nRight`,
computes `appNewPar[0..nBlk-1]`, and returns `nFreeMid = nFree - kNew`. -/
wram_def refGraftInstallGeomPrep
    (popP remapP appParP : ℕ)
    (kNew, nBlk, sBase, localCap, cap, nFree,
     pFree, pLocPar, pLocLeft, pLocRight, pBlk,
     pAllocIds, pNPar, pNLeft, pNRight, pAppNewPar) {
  nFreeMid := popP(kNew, nFree, pFree, pAllocIds)
  _u := remapP(kNew, localCap, sBase, cap, pAllocIds, pBlk, pLocPar, pNPar)
  _u := remapP(kNew, localCap, sBase, cap, pAllocIds, pBlk, pLocLeft, pNLeft)
  _u := remapP(kNew, localCap, sBase, cap, pAllocIds, pBlk, pLocRight, pNRight)
  _u := appParP(nBlk, sBase, pAllocIds, pLocPar, pAppNewPar)
  return nFreeMid
}

structure RefGraftInstallGeomPrepIn where
  kNew : ℕ
  nBlk : ℕ
  sBase : ℕ
  localCap : ℕ
  cap : ℕ
  nFree : ℕ
  free0 : List ℕ
  locPar : List ℕ
  locLeft : List ℕ
  locRight : List ℕ
  blkL : List ℕ
  alloc0 : List ℕ
  nPar0 : List ℕ
  nLeft0 : List ℕ
  nRight0 : List ℕ
  appNewPar0 : List ℕ

irreducible_def RefGraftInstallGeomPrepValid (ws : ℕ) (d : RefGraftInstallGeomPrepIn) : Prop :=
  d.kNew ≤ d.nFree ∧
  d.nFree ≤ d.cap ∧
  d.free0.length = d.cap ∧
  d.locPar.length = d.localCap ∧
  d.locLeft.length = d.localCap ∧
  d.locRight.length = d.localCap ∧
  d.kNew ≤ d.localCap ∧
  d.sBase + d.nBlk ≤ d.localCap ∧
  d.nBlk ≤ d.blkL.length ∧
  d.alloc0.length = d.kNew ∧
  d.nPar0.length = d.kNew ∧
  d.nLeft0.length = d.kNew ∧
  d.nRight0.length = d.kNew ∧
  d.appNewPar0.length = d.nBlk ∧
  (∀ i < d.kNew,
    (let x := d.locPar.getD i 0; x = d.localCap ∨ x < d.kNew ∨ (d.sBase ≤ x ∧ x - d.sBase < d.blkL.length)) ∧
    (let x := d.locLeft.getD i 0; x = d.localCap ∨ x < d.kNew ∨ (d.sBase ≤ x ∧ x - d.sBase < d.blkL.length)) ∧
    (let x := d.locRight.getD i 0; x = d.localCap ∨ x < d.kNew ∨ (d.sBase ≤ x ∧ x - d.sBase < d.blkL.length))) ∧
  (∀ bIdx < d.nBlk, d.locPar.getD (d.sBase + bIdx) 0 < d.kNew) ∧
  d.localCap + d.blkL.length + d.nBlk + d.cap + d.kNew + 64 < 2 ^ ws

def refGraftInstallGeomPrepSpec (ws : ℕ) : Spec RefGraftInstallGeomPrepIn where
  pre := fun d args =>
    ⨆ (pFree : ℕ) (pLocPar : ℕ) (pLocLeft : ℕ) (pLocRight : ℕ) (pBlk : ℕ)
      (pAllocIds : ℕ) (pNPar : ℕ) (pNLeft : ℕ) (pNRight : ℕ) (pAppNewPar : ℕ),
      ⌜args = [d.kNew, d.nBlk, d.sBase, d.localCap, d.cap, d.nFree,
          pFree, pLocPar, pLocLeft, pLocRight, pBlk,
          pAllocIds, pNPar, pNLeft, pNRight, pAppNewPar] ∧
        RefGraftInstallGeomPrepValid ws d⌝ *
      Assn.list pFree d.free0 *
      RefGraftLocPtrAssn pLocPar pLocLeft pLocRight d.locPar d.locLeft d.locRight *
      Assn.list pBlk d.blkL *
      RefGraftPhase4aScrAssn pAllocIds pNPar pNLeft pNRight pAppNewPar
        d.alloc0 d.nPar0 d.nLeft0 d.nRight0 d.appNewPar0
  post := fun d args o =>
    ⨆ (pFree : ℕ) (pLocPar : ℕ) (pLocLeft : ℕ) (pLocRight : ℕ) (pBlk : ℕ)
      (pAllocIds : ℕ) (pNPar : ℕ) (pNLeft : ℕ) (pNRight : ℕ) (pAppNewPar : ℕ),
      let allocIds := (d.free0.drop (d.nFree - d.kNew)).take d.kNew
      let nPar := (List.range d.kNew).map fun i =>
        refGraftRemapOne d.kNew d.localCap d.sBase d.cap allocIds d.blkL (d.locPar.getD i 0)
      let nLeft := (List.range d.kNew).map fun i =>
        refGraftRemapOne d.kNew d.localCap d.sBase d.cap allocIds d.blkL (d.locLeft.getD i 0)
      let nRight := (List.range d.kNew).map fun i =>
        refGraftRemapOne d.kNew d.localCap d.sBase d.cap allocIds d.blkL (d.locRight.getD i 0)
      let appNewPar := (List.range d.nBlk).map fun bIdx =>
        allocIds.getD (d.locPar.getD (d.sBase + bIdx) 0) 0
      ⌜args = [d.kNew, d.nBlk, d.sBase, d.localCap, d.cap, d.nFree,
          pFree, pLocPar, pLocLeft, pLocRight, pBlk,
          pAllocIds, pNPar, pNLeft, pNRight, pAppNewPar] ∧
        o = d.nFree - d.kNew⌝ *
      Assn.list pFree d.free0 *
      RefGraftLocPtrAssn pLocPar pLocLeft pLocRight d.locPar d.locLeft d.locRight *
      Assn.list pBlk d.blkL *
      RefGraftPhase4aScrAssn pAllocIds pNPar pNLeft pNRight pAppNewPar
        allocIds nPar nLeft nRight appNewPar

set_option maxHeartbeats 600000 in
theorem refGraftInstallGeomPrep_meets {ws : ℕ} {prog : Program}
    {f popP remapP appParP : ℕ}
    (hp : prog.procs[f]? = some (refGraftInstallGeomPrep popP remapP appParP))
    (hpop : Meets ws prog popP ((refGraftPopFreeIdsSpec ws).withCost fun (kNew, _, _, _) _ => 45 * kNew + 30))
    (hremap : Meets ws prog remapP ((refGraftRemapPtrArrSpec ws).withCost fun d _ => 70 * d.kNew + 30))
    (happ : Meets ws prog appParP ((refGraftFillAppNewParSpec ws).withCost fun d _ => 55 * d.nBlk + 30)) :
    Meets ws prog f ((refGraftInstallGeomPrepSpec ws).withCost fun d _ =>
      300 * d.kNew + 60 * d.nBlk + 250) := by
  sep_enter d with hvalid
  rw [RefGraftInstallGeomPrepValid_def] at hvalid
  rcases hvalid with ⟨hk_le_free, hfree_le_cap, hfreeL, hlpL, hllL, hlrL, hk_le_loc, hsBase_le,
    hnBlk_le, halloc0L, hnPar0L, hnLeft0L, hnRight0L, happ0L, hremap_ok, happ_ok, hws⟩
  obtain ⟨allocIds, halloc_def⟩ : ∃ v, v = (d.free0.drop (d.nFree - d.kNew)).take d.kNew := ⟨_, rfl⟩
  obtain ⟨nPar, hnPar_def⟩ : ∃ v, v = (List.range d.kNew).map fun i =>
    refGraftRemapOne d.kNew d.localCap d.sBase d.cap allocIds d.blkL (d.locPar.getD i 0) := ⟨_, rfl⟩
  obtain ⟨nLeft, hnLeft_def⟩ : ∃ v, v = (List.range d.kNew).map fun i =>
    refGraftRemapOne d.kNew d.localCap d.sBase d.cap allocIds d.blkL (d.locLeft.getD i 0) := ⟨_, rfl⟩
  obtain ⟨nRight, hnRight_def⟩ : ∃ v, v = (List.range d.kNew).map fun i =>
    refGraftRemapOne d.kNew d.localCap d.sBase d.cap allocIds d.blkL (d.locRight.getD i 0) := ⟨_, rfl⟩
  obtain ⟨appNewPar, happ_def⟩ : ∃ v, v = (List.range d.nBlk).map fun bIdx =>
    allocIds.getD (d.locPar.getD (d.sBase + bIdx) 0) 0 := ⟨_, rfl⟩
  have hallocL : allocIds.length = d.kNew := by
    rw [halloc_def, List.length_take, List.length_drop, hfreeL]; wr_omega
  sep_apply (show RefGraftLocPtrAssn pLocPar pLocLeft pLocRight d.locPar d.locLeft d.locRight =
      Assn.list pLocPar d.locPar * Assn.list pLocLeft d.locLeft * Assn.list pLocRight d.locRight from by
    rw [RefGraftLocPtrAssn_def])
  sep_apply (show RefGraftPhase4aScrAssn pAllocIds pNPar pNLeft pNRight pAppNewPar
      d.alloc0 d.nPar0 d.nLeft0 d.nRight0 d.appNewPar0 =
      Assn.list pAllocIds d.alloc0 * Assn.list pNPar d.nPar0 * Assn.list pNLeft d.nLeft0 *
      Assn.list pNRight d.nRight0 * Assn.list pAppNewPar d.appNewPar0 from by
    rw [RefGraftPhase4aScrAssn_def])
  sep_words
  sep_step from ((d.kNew, d.nFree, d.free0, d.alloc0))
  have hnfMid : nFreeMid = d.nFree - d.kNew := hnFreeMid; subst hnfMid
  have hdrop_alloc : d.alloc0.drop d.kNew = [] := List.drop_eq_nil_of_le (le_of_eq halloc0L)
  rw [hdrop_alloc, List.append_nil, ← halloc_def]
  have hremapP : ∀ i < d.kNew, d.locPar.getD i 0 = d.localCap ∨ d.locPar.getD i 0 < d.kNew ∨
      (d.sBase ≤ d.locPar.getD i 0 ∧ d.locPar.getD i 0 - d.sBase < d.blkL.length) :=
    fun i hi => (hremap_ok i hi).1
  have hremapL : ∀ i < d.kNew, d.locLeft.getD i 0 = d.localCap ∨ d.locLeft.getD i 0 < d.kNew ∨
      (d.sBase ≤ d.locLeft.getD i 0 ∧ d.locLeft.getD i 0 - d.sBase < d.blkL.length) :=
    fun i hi => (hremap_ok i hi).2.1
  have hremapR : ∀ i < d.kNew, d.locRight.getD i 0 = d.localCap ∨ d.locRight.getD i 0 < d.kNew ∨
      (d.sBase ≤ d.locRight.getD i 0 ∧ d.locRight.getD i 0 - d.sBase < d.blkL.length) :=
    fun i hi => (hremap_ok i hi).2.2
  sep_step from ((⟨d.kNew, d.localCap, d.sBase, d.cap, allocIds, d.blkL, d.locPar, d.nPar0⟩ : RefGraftRemapPtrIn))
  have hdrop_nP : d.nPar0.drop d.kNew = [] := List.drop_eq_nil_of_le (le_of_eq hnPar0L)
  rw [hdrop_nP, List.append_nil, ← hnPar_def]
  sep_step from ((⟨d.kNew, d.localCap, d.sBase, d.cap, allocIds, d.blkL, d.locLeft, d.nLeft0⟩ : RefGraftRemapPtrIn))
  have hdrop_nL : d.nLeft0.drop d.kNew = [] := List.drop_eq_nil_of_le (le_of_eq hnLeft0L)
  rw [hdrop_nL, List.append_nil, ← hnLeft_def]
  sep_step from ((⟨d.kNew, d.localCap, d.sBase, d.cap, allocIds, d.blkL, d.locRight, d.nRight0⟩ : RefGraftRemapPtrIn))
  have hdrop_nR : d.nRight0.drop d.kNew = [] := List.drop_eq_nil_of_le (le_of_eq hnRight0L)
  rw [hdrop_nR, List.append_nil, ← hnRight_def]
  have happ_ok' : ∀ i < d.nBlk, d.locPar.getD (d.sBase + i) 0 < allocIds.length := fun i hi => by
    rw [hallocL]; exact happ_ok i hi
  sep_step from ((⟨d.nBlk, d.sBase, allocIds, d.locPar, d.appNewPar0⟩ : RefGraftFillAppParIn))
  have hdrop_app : d.appNewPar0.drop d.nBlk = [] := List.drop_eq_nil_of_le (le_of_eq happ0L)
  rw [hdrop_app, List.append_nil, ← happ_def]
  sep_apply (show Assn.list pLocPar d.locPar * Assn.list pLocLeft d.locLeft * Assn.list pLocRight d.locRight =
      RefGraftLocPtrAssn pLocPar pLocLeft pLocRight d.locPar d.locLeft d.locRight from by
    rw [RefGraftLocPtrAssn_def])
  sep_apply (show Assn.list pAllocIds allocIds * Assn.list pNPar nPar * Assn.list pNLeft nLeft *
      Assn.list pNRight nRight * Assn.list pAppNewPar appNewPar =
      RefGraftPhase4aScrAssn pAllocIds pNPar pNLeft pNRight pAppNewPar
        allocIds nPar nLeft nRight appNewPar from by
    rw [RefGraftPhase4aScrAssn_def])
  clear halloc_def hnPar_def hnLeft_def hnRight_def happ_def
  sep_step -- return nFreeMid

/-! ### 2b. `refGraftInstallGeomApply` (Stages B+C: Install Nodes, Reattach Blockages, Retire Explored) -/

/-- Installs `kNew` new nodes (with zeroed edge rows), reattaches `nBlk` blockages, retires
`nTot` explored nodes, and returns `rootG = allocIds[rootLoc]`. -/
wram_def refGraftInstallGeomApply
    (instZeroP reattP retP : ℕ)
    (kNew, rootLoc, nTot, nBlk, B, cap, nFreeMid,
     pPar, pLeft, pRight, pBagLen, pBag, pEdges, pFree,
     pLocBL, pLocBag, pExpOrd, pBlk,
     pAllocIds, pNPar, pNLeft, pNRight, pAppNewPar) {
  _u := instZeroP(pPar, pLeft, pRight, pBagLen, pBag, pEdges,
    pAllocIds, kNew, pNPar, pNLeft, pNRight, pLocBL, pLocBag, B)
  _u := reattP(pPar, pBlk, pAppNewPar, nBlk)
  _u := retP(nTot, nFreeMid, cap, pExpOrd, pBagLen, pPar, pLeft, pRight, pFree)
  rootG := mem[pAllocIds + rootLoc]
  return rootG
}

structure RefGraftInstallGeomApplyIn where
  kNew : ℕ
  rootLoc : ℕ
  nTot : ℕ
  nBlk : ℕ
  B : ℕ
  cap : ℕ
  nFreeMid : ℕ
  g0 : TdGeomArrays
  free0 : List ℕ
  locBL : List ℕ
  locBag : List ℕ
  expOrd : List ℕ
  blkL : List ℕ
  allocIds : List ℕ
  nPar : List ℕ
  nLeft : List ℕ
  nRight : List ℕ
  appNewPar : List ℕ

irreducible_def RefGraftInstallGeomApplyValid (ws : ℕ) (d : RefGraftInstallGeomApplyIn) : Prop :=
  d.rootLoc < d.kNew ∧
  d.nFreeMid + d.nTot ≤ d.cap ∧
  d.g0.parList.length = d.cap ∧
  d.g0.leftList.length = d.cap ∧
  d.g0.rightList.length = d.cap ∧
  d.g0.blList.length = d.cap ∧
  d.g0.bagFlat.length = d.cap * d.B ∧
  d.g0.edgesFlat.length = d.cap * (d.B * d.B) ∧
  d.free0.length = d.cap ∧
  d.kNew ≤ d.locBL.length ∧
  d.kNew * d.B ≤ d.locBag.length ∧
  d.nTot ≤ d.expOrd.length ∧
  d.nBlk ≤ d.blkL.length ∧
  d.allocIds.length = d.kNew ∧
  d.nPar.length = d.kNew ∧
  d.nLeft.length = d.kNew ∧
  d.nRight.length = d.kNew ∧
  d.appNewPar.length = d.nBlk ∧
  (∀ i (hi : i < d.allocIds.length), d.allocIds[i]'hi < d.cap) ∧
  (∀ i (hi : i < (d.blkL.take d.nBlk).length), (d.blkL.take d.nBlk)[i]'hi < d.cap) ∧
  (∀ i < d.nTot, d.expOrd.getD i 0 < d.cap) ∧
  d.cap * (d.B * d.B) + d.kNew * d.B + d.nTot + d.nBlk + d.B * d.B + d.cap + d.kNew + 64 < 2 ^ ws

def refGraftInstallGeomApplySpec (ws : ℕ) : Spec RefGraftInstallGeomApplyIn where
  pre := fun d args =>
    ⨆ (pPar : ℕ) (pLeft : ℕ) (pRight : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ) (pFree : ℕ)
      (pLocBL : ℕ) (pLocBag : ℕ) (pExpOrd : ℕ) (pBlk : ℕ)
      (pAllocIds : ℕ) (pNPar : ℕ) (pNLeft : ℕ) (pNRight : ℕ) (pAppNewPar : ℕ),
      ⌜args = [d.kNew, d.rootLoc, d.nTot, d.nBlk, d.B, d.cap, d.nFreeMid,
          pPar, pLeft, pRight, pBagLen, pBag, pEdges, pFree,
          pLocBL, pLocBag, pExpOrd, pBlk,
          pAllocIds, pNPar, pNLeft, pNRight, pAppNewPar] ∧
        RefGraftInstallGeomApplyValid ws d⌝ *
      RefGraftGeomFreeAssn pPar pLeft pRight pBagLen pBag pEdges pFree d.g0 d.free0 *
      RefGraftLocBagAssn pLocBL pLocBag d.locBL d.locBag *
      Assn.list pExpOrd d.expOrd * Assn.list pBlk d.blkL *
      RefGraftPhase4aScrAssn pAllocIds pNPar pNLeft pNRight pAppNewPar
        d.allocIds d.nPar d.nLeft d.nRight d.appNewPar
  post := fun d args o =>
    ⨆ (pPar : ℕ) (pLeft : ℕ) (pRight : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ) (pFree : ℕ)
      (pLocBL : ℕ) (pLocBag : ℕ) (pExpOrd : ℕ) (pBlk : ℕ)
      (pAllocIds : ℕ) (pNPar : ℕ) (pNLeft : ℕ) (pNRight : ℕ) (pAppNewPar : ℕ),
      let nBL := d.locBL.take d.kNew
      let nBag := d.locBag.take (d.kNew * d.B)
      let nEdg := List.replicate (d.kNew * (d.B * d.B)) 0
      let g1 := installNodesModel d.B d.allocIds d.nPar d.nLeft d.nRight nBL nBag nEdg d.g0 d.kNew
      let par2 := reattachAppsModel (d.blkL.take d.nBlk) d.appNewPar g1.parList d.nBlk
      let ret := refGraftRetireExpModel d.nFreeMid d.cap d.expOrd d.nTot
        (g1.blList, par2, g1.leftList, g1.rightList, d.free0)
      let g2 : TdGeomArrays := ⟨ret.2.1, ret.2.2.1, ret.2.2.2.1, ret.1, g1.bagFlat, g1.edgesFlat⟩
      let free2 := ret.2.2.2.2
      ⌜args = [d.kNew, d.rootLoc, d.nTot, d.nBlk, d.B, d.cap, d.nFreeMid,
          pPar, pLeft, pRight, pBagLen, pBag, pEdges, pFree,
          pLocBL, pLocBag, pExpOrd, pBlk,
          pAllocIds, pNPar, pNLeft, pNRight, pAppNewPar] ∧
        o = d.allocIds.getD d.rootLoc 0⌝ *
      RefGraftGeomFreeAssn pPar pLeft pRight pBagLen pBag pEdges pFree g2 free2 *
      RefGraftLocBagAssn pLocBL pLocBag d.locBL d.locBag *
      Assn.list pExpOrd d.expOrd * Assn.list pBlk d.blkL *
      RefGraftPhase4aScrAssn pAllocIds pNPar pNLeft pNRight pAppNewPar
        d.allocIds d.nPar d.nLeft d.nRight d.appNewPar

private irreducible_def RefGraftStageBFrameAssn (pFree pBlk pExpOrd pAppNewPar : ℕ)
    (free blk exp app : List ℕ) : Assn :=
  Assn.list pFree free * Assn.list pBlk blk * Assn.list pExpOrd exp * Assn.list pAppNewPar app

set_option maxHeartbeats 800000 in
theorem refGraftInstallGeomApply_meets {ws : ℕ} {prog : Program}
    {f instZeroP reattP retP : ℕ}
    (hp : prog.procs[f]? = some (refGraftInstallGeomApply instZeroP reattP retP))
    (hinst : Meets ws prog instZeroP ((refGraftInstallNodesZeroSpec ws).withCost fun d _ =>
      d.nodes.length * (35 * d.B + 25 * (d.B * d.B) + 170) + 40))
    (hreatt : Meets ws prog reattP ((tdReattachAppsSpec ws).withCost fun (_, appNodes, _) _ => 50 * appNodes.length + 30))
    (hret : Meets ws prog retP ((refGraftRetireExpSpec ws).withCost fun d _ => 80 * d.nExp + 30)) :
    Meets ws prog f ((refGraftInstallGeomApplySpec ws).withCost fun d _ =>
      d.kNew * (35 * d.B + 25 * (d.B * d.B) + 170) + 55 * d.nBlk + 85 * d.nTot + 200) := by
  sep_enter d with hvalid
  rw [RefGraftInstallGeomApplyValid_def] at hvalid
  rcases hvalid with ⟨hroot_lt, hnFree'_le, hparL, hleftL, hrightL, hblL, hbagL, hedgL, hfreeL,
    hk_le_lbl, hkB_le, hnTot_le, hnBlk_le, hallocL, hnParL, hnLeftL, hnRightL, happL,
    halloc_lt, hblk_lt, hexp_lt, hws⟩
  obtain ⟨nBL, hnBL_def⟩ : ∃ v, v = d.locBL.take d.kNew := ⟨_, rfl⟩
  obtain ⟨nBag, hnBag_def⟩ : ∃ v, v = d.locBag.take (d.kNew * d.B) := ⟨_, rfl⟩
  obtain ⟨g1, hg1_def⟩ : ∃ v, v = installNodesModel d.B d.allocIds d.nPar d.nLeft d.nRight nBL nBag
    (List.replicate (d.kNew * (d.B * d.B)) 0) d.g0 d.kNew := ⟨_, rfl⟩
  obtain ⟨par2, hpar2_def⟩ : ∃ v, v = reattachAppsModel (d.blkL.take d.nBlk) d.appNewPar g1.parList d.nBlk := ⟨_, rfl⟩
  obtain ⟨ret, hret_def⟩ : ∃ v, v = refGraftRetireExpModel d.nFreeMid d.cap d.expOrd d.nTot
    (g1.blList, par2, g1.leftList, g1.rightList, d.free0) := ⟨_, rfl⟩
  have hnBLL : nBL.length = d.kNew := by simp [hnBL_def, Nat.min_eq_left hk_le_lbl]
  have hnBagL : nBag.length = d.kNew * d.B := by simp [hnBag_def, Nat.min_eq_left hkB_le]
  have hblkT_len : (d.blkL.take d.nBlk).length = d.nBlk := by simp [Nat.min_eq_left hnBlk_le]
  have halloc_get_lt : ∀ i < d.kNew, d.allocIds.getD i 0 < d.cap := fun i hi => by
    rw [List.getD_eq_getElem _ _ (hallocL.symm ▸ hi)]; exact halloc_lt i (hallocL.symm ▸ hi)
  have hg1L : g1.parList.length = d.cap ∧ g1.leftList.length = d.cap ∧ g1.rightList.length = d.cap ∧
      g1.blList.length = d.cap ∧ g1.bagFlat.length = d.cap * d.B ∧ g1.edgesFlat.length = d.cap * (d.B * d.B) := by
    rw [hg1_def]
    exact installNodesModel_lengths (nPar := d.nPar) (nLeft := d.nLeft) (nRight := d.nRight) (nBL := nBL)
      hparL hleftL hrightL hblL hbagL hedgL hnBagL List.length_replicate
      halloc_get_lt (k := d.kNew) le_rfl
  have hpar2L : par2.length = d.cap := by rw [hpar2_def, reattachAppsModel_length, hg1L.1]
  -- Unpack for `instZeroP`, packing `(pFree, pBlk, pExpOrd, pAppNewPar)` into `StageBFrame`
  sep_apply (show RefGraftGeomFreeAssn pPar pLeft pRight pBagLen pBag pEdges pFree d.g0 d.free0 *
      Assn.list pExpOrd d.expOrd * Assn.list pBlk d.blkL *
      RefGraftPhase4aScrAssn pAllocIds pNPar pNLeft pNRight pAppNewPar
        d.allocIds d.nPar d.nLeft d.nRight d.appNewPar =
      Assn.list pPar d.g0.parList * Assn.list pLeft d.g0.leftList * Assn.list pRight d.g0.rightList *
      Assn.list pBagLen d.g0.blList * Assn.list pBag d.g0.bagFlat * Assn.list pEdges d.g0.edgesFlat *
      Assn.list pAllocIds d.allocIds * Assn.list pNPar d.nPar * Assn.list pNLeft d.nLeft *
      Assn.list pNRight d.nRight *
      RefGraftStageBFrameAssn pFree pBlk pExpOrd pAppNewPar d.free0 d.blkL d.expOrd d.appNewPar from by
    rw [RefGraftGeomFreeAssn_def, RefGraftPhase4aScrAssn_def, RefGraftStageBFrameAssn_def]; ac_rfl)
  sep_apply (show RefGraftLocBagAssn pLocBL pLocBag d.locBL d.locBag =
      Assn.list pLocBL d.locBL * Assn.list pLocBag d.locBag from by
    rw [RefGraftLocBagAssn_def])
  sep_words
  sep_apply (refGraft_assn_split_take (p := pLocBL) (xs := d.locBL) (k := d.kNew) hk_le_lbl)
  sep_apply (refGraft_assn_split_take (p := pLocBag) (xs := d.locBag) (k := d.kNew * d.B) hkB_le)
  rw [← hnBL_def, ← hnBag_def]
  have hws_inst : d.cap * (d.B * d.B) + d.allocIds.length * d.B + d.B * d.B + d.cap + d.allocIds.length + 32 < 2 ^ ws := by
    rw [hallocL]; wr_omega
  sep_step from ((⟨d.cap, d.B, d.g0, d.allocIds, d.nPar, d.nLeft, d.nRight, nBL, nBag⟩ : RefGraftInstallZeroIn))
  rw [hallocL, ← hg1_def, hnBL_def, hnBag_def]
  sep_apply (refGraft_assn_split_take (p := pLocBL) (xs := d.locBL) (k := d.kNew) hk_le_lbl).symm
  sep_apply (refGraft_assn_split_take (p := pLocBag) (xs := d.locBag) (k := d.kNew * d.B) hkB_le).symm
  -- Repack untouched arrays for `reattP` & `retP`
  sep_apply (show Assn.list pLocBL d.locBL * Assn.list pLocBag d.locBag =
      RefGraftLocBagAssn pLocBL pLocBag d.locBL d.locBag from by
    rw [RefGraftLocBagAssn_def])
  sep_apply (show Assn.list pNPar d.nPar * Assn.list pNLeft d.nLeft * Assn.list pNRight d.nRight =
      RefGraftLocPtrAssn pNPar pNLeft pNRight d.nPar d.nLeft d.nRight from by
    rw [RefGraftLocPtrAssn_def])
  sep_apply (show Assn.list pBag g1.bagFlat * Assn.list pEdges g1.edgesFlat =
      RefGraftLocBagAssn pBag pEdges g1.bagFlat g1.edgesFlat from by
    rw [RefGraftLocBagAssn_def])
  sep_apply (show RefGraftStageBFrameAssn pFree pBlk pExpOrd pAppNewPar d.free0 d.blkL d.expOrd d.appNewPar =
      Assn.list pFree d.free0 * Assn.list pBlk d.blkL * Assn.list pExpOrd d.expOrd *
      Assn.list pAppNewPar d.appNewPar from by
    rw [RefGraftStageBFrameAssn_def])
  -- Call `reattP`
  sep_apply (refGraft_assn_split_take (p := pBlk) (xs := d.blkL) (k := d.nBlk) hnBlk_le)
  have hblk_lt_g1 : ∀ i (hi : i < (d.blkL.take d.nBlk).length),
      (d.blkL.take d.nBlk)[i]'hi < g1.parList.length := fun i hi => by
    rw [hg1L.1]; exact hblk_lt i hi
  have hws_reatt : g1.parList.length + (d.blkL.take d.nBlk).length + 16 < 2 ^ ws := by
    rw [hg1L.1, hblkT_len]; wr_omega
  sep_step from ((g1.parList, d.blkL.take d.nBlk, d.appNewPar))
  rw [hblkT_len, ← hpar2_def]
  sep_apply (refGraft_assn_split_take (p := pBlk) (xs := d.blkL) (k := d.nBlk) hnBlk_le).symm
  -- Call `retP`
  sep_step from ((⟨d.nTot, d.nFreeMid, d.cap, d.expOrd,
    g1.blList, par2, g1.leftList, g1.rightList, d.free0⟩ : RefGraftRetireExpIn))
  rw [← hret_def]
  -- Load `rootG := mem[pAllocIds + rootLoc]` and repack
  have hpA_end : pAllocIds + d.kNew ≤ 2 ^ ws := by
    have := ‹d.allocIds ≠ [] → pAllocIds + d.allocIds.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by wr_omega : 0 < d.allocIds.length))
    wr_omega
  have hpA_r : pAllocIds + d.rootLoc < 2 ^ ws := by wr_omega
  sep_step -- rootG := mem[pAllocIds + rootLoc]
  have hroot_get : d.allocIds[d.rootLoc]'(by wr_omega) = d.allocIds.getD d.rootLoc 0 :=
    (List.getD_eq_getElem _ _ (by wr_omega)).symm
  rw [hroot_get] at hrootG
  sep_apply (show Assn.list pPar ret.2.1 * Assn.list pLeft ret.2.2.1 * Assn.list pRight ret.2.2.2.1 *
      Assn.list pBagLen ret.1 * RefGraftLocBagAssn pBag pEdges g1.bagFlat g1.edgesFlat *
      Assn.list pFree ret.2.2.2.2 =
      RefGraftGeomFreeAssn pPar pLeft pRight pBagLen pBag pEdges pFree
        ⟨ret.2.1, ret.2.2.1, ret.2.2.2.1, ret.1, g1.bagFlat, g1.edgesFlat⟩ ret.2.2.2.2 from by
    rw [RefGraftGeomFreeAssn_def, RefGraftLocBagAssn_def]; ac_rfl)
  sep_apply (show Assn.list pAllocIds d.allocIds *
      RefGraftLocPtrAssn pNPar pNLeft pNRight d.nPar d.nLeft d.nRight *
      Assn.list pAppNewPar d.appNewPar =
      RefGraftPhase4aScrAssn pAllocIds pNPar pNLeft pNRight pAppNewPar
        d.allocIds d.nPar d.nLeft d.nRight d.appNewPar from by
    rw [RefGraftPhase4aScrAssn_def, RefGraftLocPtrAssn_def]; ac_rfl)
  clear hnBL_def hnBag_def hg1_def hpar2_def hret_def
  sep_step -- return rootG

/-! ### 2c. `refGraftInstallGeom` (Full Phase 4a Composite) -/

/-- Installs the `kNew` new nodes of `T★`, reattaches the `nBlk` blockages, retires `nTot`
explored nodes onto `free`, and returns `rootG = allocIds[rootLoc]`. -/
wram_def refGraftInstallGeom
    (prepP applyP : ℕ)
    (kNew, rootLoc, nTot, nBlk, sBase, localCap, B, cap, nFree,
     pPar, pLeft, pRight, pBagLen, pBag, pEdges, pFree,
     pLocPar, pLocLeft, pLocRight, pLocBL, pLocBag,
     pExpOrd, pBlk,
     pAllocIds, pNPar, pNLeft, pNRight, pAppNewPar) {
  nFreeMid := prepP(kNew, nBlk, sBase, localCap, cap, nFree,
    pFree, pLocPar, pLocLeft, pLocRight, pBlk,
    pAllocIds, pNPar, pNLeft, pNRight, pAppNewPar)
  rootG := applyP(kNew, rootLoc, nTot, nBlk, B, cap, nFreeMid,
    pPar, pLeft, pRight, pBagLen, pBag, pEdges, pFree,
    pLocBL, pLocBag, pExpOrd, pBlk,
    pAllocIds, pNPar, pNLeft, pNRight, pAppNewPar)
  return rootG
}

structure RefGraftInstallGeomIn where
  kNew : ℕ
  rootLoc : ℕ
  nTot : ℕ
  nBlk : ℕ
  sBase : ℕ
  localCap : ℕ
  B : ℕ
  cap : ℕ
  nFree : ℕ
  g0 : TdGeomArrays
  free0 : List ℕ
  locPar : List ℕ
  locLeft : List ℕ
  locRight : List ℕ
  locBL : List ℕ
  locBag : List ℕ
  expOrd : List ℕ
  blkL : List ℕ
  alloc0 : List ℕ
  nPar0 : List ℕ
  nLeft0 : List ℕ
  nRight0 : List ℕ
  appNewPar0 : List ℕ

irreducible_def RefGraftInstallGeomValid (ws : ℕ) (d : RefGraftInstallGeomIn) : Prop :=
  d.rootLoc < d.kNew ∧
  d.kNew ≤ d.nFree ∧
  d.nFree ≤ d.cap ∧
  d.nFree - d.kNew + d.nTot ≤ d.cap ∧
  d.g0.parList.length = d.cap ∧
  d.g0.leftList.length = d.cap ∧
  d.g0.rightList.length = d.cap ∧
  d.g0.blList.length = d.cap ∧
  d.g0.bagFlat.length = d.cap * d.B ∧
  d.g0.edgesFlat.length = d.cap * (d.B * d.B) ∧
  d.free0.length = d.cap ∧
  d.locPar.length = d.localCap ∧
  d.locLeft.length = d.localCap ∧
  d.locRight.length = d.localCap ∧
  d.locBL.length = d.localCap ∧
  d.locBag.length = d.localCap * d.B ∧
  d.kNew ≤ d.localCap ∧
  d.sBase + d.nBlk ≤ d.localCap ∧
  d.nTot ≤ d.expOrd.length ∧
  d.nBlk ≤ d.blkL.length ∧
  d.alloc0.length = d.kNew ∧
  d.nPar0.length = d.kNew ∧
  d.nLeft0.length = d.kNew ∧
  d.nRight0.length = d.kNew ∧
  d.appNewPar0.length = d.nBlk ∧
  (∀ i < d.kNew,
    (let x := d.locPar.getD i 0; x = d.localCap ∨ x < d.kNew ∨ (d.sBase ≤ x ∧ x - d.sBase < d.blkL.length)) ∧
    (let x := d.locLeft.getD i 0; x = d.localCap ∨ x < d.kNew ∨ (d.sBase ≤ x ∧ x - d.sBase < d.blkL.length)) ∧
    (let x := d.locRight.getD i 0; x = d.localCap ∨ x < d.kNew ∨ (d.sBase ≤ x ∧ x - d.sBase < d.blkL.length))) ∧
  (∀ bIdx < d.nBlk, d.locPar.getD (d.sBase + bIdx) 0 < d.kNew) ∧
  (∀ i (hi : i < ((d.free0.drop (d.nFree - d.kNew)).take d.kNew).length),
    ((d.free0.drop (d.nFree - d.kNew)).take d.kNew)[i]'hi < d.cap) ∧
  (∀ i (hi : i < (d.blkL.take d.nBlk).length), (d.blkL.take d.nBlk)[i]'hi < d.cap) ∧
  (∀ i < d.nTot, d.expOrd.getD i 0 < d.cap) ∧
  d.cap * (d.B * d.B) + d.kNew * d.B + d.localCap + d.blkL.length +
    d.nTot + d.nBlk + d.B * d.B + d.cap + d.kNew + 64 < 2 ^ ws

def refGraftInstallGeomSpec (ws : ℕ) : Spec RefGraftInstallGeomIn where
  pre := fun d args =>
    ⨆ (pPar : ℕ) (pLeft : ℕ) (pRight : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ) (pFree : ℕ)
      (pLocPar : ℕ) (pLocLeft : ℕ) (pLocRight : ℕ) (pLocBL : ℕ) (pLocBag : ℕ)
      (pExpOrd : ℕ) (pBlk : ℕ)
      (pAllocIds : ℕ) (pNPar : ℕ) (pNLeft : ℕ) (pNRight : ℕ) (pAppNewPar : ℕ),
      ⌜args = [d.kNew, d.rootLoc, d.nTot, d.nBlk, d.sBase, d.localCap, d.B, d.cap, d.nFree,
          pPar, pLeft, pRight, pBagLen, pBag, pEdges, pFree,
          pLocPar, pLocLeft, pLocRight, pLocBL, pLocBag,
          pExpOrd, pBlk,
          pAllocIds, pNPar, pNLeft, pNRight, pAppNewPar] ∧
        RefGraftInstallGeomValid ws d⌝ *
      RefGraftGeomFreeAssn pPar pLeft pRight pBagLen pBag pEdges pFree d.g0 d.free0 *
      RefGraftLocReadAssn pLocPar pLocLeft pLocRight pLocBL pLocBag
        d.locPar d.locLeft d.locRight d.locBL d.locBag *
      Assn.list pExpOrd d.expOrd * Assn.list pBlk d.blkL *
      RefGraftPhase4aScrAssn pAllocIds pNPar pNLeft pNRight pAppNewPar
        d.alloc0 d.nPar0 d.nLeft0 d.nRight0 d.appNewPar0
  post := fun d args o =>
    ⨆ (pPar : ℕ) (pLeft : ℕ) (pRight : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ) (pFree : ℕ)
      (pLocPar : ℕ) (pLocLeft : ℕ) (pLocRight : ℕ) (pLocBL : ℕ) (pLocBag : ℕ)
      (pExpOrd : ℕ) (pBlk : ℕ)
      (pAllocIds : ℕ) (pNPar : ℕ) (pNLeft : ℕ) (pNRight : ℕ) (pAppNewPar : ℕ),
      let allocIds := (d.free0.drop (d.nFree - d.kNew)).take d.kNew
      let nPar := (List.range d.kNew).map fun i =>
        refGraftRemapOne d.kNew d.localCap d.sBase d.cap allocIds d.blkL (d.locPar.getD i 0)
      let nLeft := (List.range d.kNew).map fun i =>
        refGraftRemapOne d.kNew d.localCap d.sBase d.cap allocIds d.blkL (d.locLeft.getD i 0)
      let nRight := (List.range d.kNew).map fun i =>
        refGraftRemapOne d.kNew d.localCap d.sBase d.cap allocIds d.blkL (d.locRight.getD i 0)
      let nBL := d.locBL.take d.kNew
      let nBag := d.locBag.take (d.kNew * d.B)
      let nEdg := List.replicate (d.kNew * (d.B * d.B)) 0
      let g1 := installNodesModel d.B allocIds nPar nLeft nRight nBL nBag nEdg d.g0 d.kNew
      let appNewPar := (List.range d.nBlk).map fun bIdx =>
        allocIds.getD (d.locPar.getD (d.sBase + bIdx) 0) 0
      let par2 := reattachAppsModel (d.blkL.take d.nBlk) appNewPar g1.parList d.nBlk
      let ret := refGraftRetireExpModel (d.nFree - d.kNew) d.cap d.expOrd d.nTot
        (g1.blList, par2, g1.leftList, g1.rightList, d.free0)
      let g2 : TdGeomArrays := ⟨ret.2.1, ret.2.2.1, ret.2.2.2.1, ret.1, g1.bagFlat, g1.edgesFlat⟩
      let free2 := ret.2.2.2.2
      ⌜args = [d.kNew, d.rootLoc, d.nTot, d.nBlk, d.sBase, d.localCap, d.B, d.cap, d.nFree,
          pPar, pLeft, pRight, pBagLen, pBag, pEdges, pFree,
          pLocPar, pLocLeft, pLocRight, pLocBL, pLocBag,
          pExpOrd, pBlk,
          pAllocIds, pNPar, pNLeft, pNRight, pAppNewPar] ∧
        o = allocIds.getD d.rootLoc 0⌝ *
      RefGraftGeomFreeAssn pPar pLeft pRight pBagLen pBag pEdges pFree g2 free2 *
      RefGraftLocReadAssn pLocPar pLocLeft pLocRight pLocBL pLocBag
        d.locPar d.locLeft d.locRight d.locBL d.locBag *
      Assn.list pExpOrd d.expOrd * Assn.list pBlk d.blkL *
      RefGraftPhase4aScrAssn pAllocIds pNPar pNLeft pNRight pAppNewPar
        allocIds nPar nLeft nRight appNewPar

set_option maxHeartbeats 600000 in
theorem refGraftInstallGeom_meets {ws : ℕ} {prog : Program}
    {f prepP applyP : ℕ}
    (hp : prog.procs[f]? = some (refGraftInstallGeom prepP applyP))
    (hprep : Meets ws prog prepP ((refGraftInstallGeomPrepSpec ws).withCost fun d _ =>
      300 * d.kNew + 60 * d.nBlk + 250))
    (happly : Meets ws prog applyP ((refGraftInstallGeomApplySpec ws).withCost fun d _ =>
      d.kNew * (35 * d.B + 25 * (d.B * d.B) + 170) + 55 * d.nBlk + 85 * d.nTot + 200)) :
    Meets ws prog f ((refGraftInstallGeomSpec ws).withCost fun d _ =>
      550 * (d.kNew * (d.B * d.B + 1) + 1) + 120 * d.nBlk + 90 * d.nTot + 300) := by
  sep_enter d with hvalid
  rw [RefGraftInstallGeomValid_def] at hvalid
  rcases hvalid with ⟨hroot_lt, hk_le_free, hfree_le_cap, hnFree'_le,
    hparL, hleftL, hrightL, hblL, hbagL, hedgL, hfreeL,
    hlpL, hllL, hlrL, hlblL, hlbagL, hk_le_loc, hsBase_le,
    hnTot_le, hnBlk_le, halloc0L, hnPar0L, hnLeft0L, hnRight0L, happ0L,
    hremap_ok, happ_ok, halloc_lt, hblk_lt, hexp_lt, hws⟩
  obtain ⟨allocIds, halloc_def⟩ : ∃ v, v = (d.free0.drop (d.nFree - d.kNew)).take d.kNew := ⟨_, rfl⟩
  obtain ⟨nPar, hnPar_def⟩ : ∃ v, v = (List.range d.kNew).map fun i =>
    refGraftRemapOne d.kNew d.localCap d.sBase d.cap allocIds d.blkL (d.locPar.getD i 0) := ⟨_, rfl⟩
  obtain ⟨nLeft, hnLeft_def⟩ : ∃ v, v = (List.range d.kNew).map fun i =>
    refGraftRemapOne d.kNew d.localCap d.sBase d.cap allocIds d.blkL (d.locLeft.getD i 0) := ⟨_, rfl⟩
  obtain ⟨nRight, hnRight_def⟩ : ∃ v, v = (List.range d.kNew).map fun i =>
    refGraftRemapOne d.kNew d.localCap d.sBase d.cap allocIds d.blkL (d.locRight.getD i 0) := ⟨_, rfl⟩
  obtain ⟨appNewPar, happ_def⟩ : ∃ v, v = (List.range d.nBlk).map fun bIdx =>
    allocIds.getD (d.locPar.getD (d.sBase + bIdx) 0) 0 := ⟨_, rfl⟩
  obtain ⟨g1, hg1_def⟩ : ∃ v, v = installNodesModel d.B allocIds nPar nLeft nRight
    (d.locBL.take d.kNew) (d.locBag.take (d.kNew * d.B))
    (List.replicate (d.kNew * (d.B * d.B)) 0) d.g0 d.kNew := ⟨_, rfl⟩
  obtain ⟨par2, hpar2_def⟩ : ∃ v, v = reattachAppsModel (d.blkL.take d.nBlk) appNewPar g1.parList d.nBlk := ⟨_, rfl⟩
  obtain ⟨ret, hret_def⟩ : ∃ v, v = refGraftRetireExpModel (d.nFree - d.kNew) d.cap d.expOrd d.nTot
    (g1.blList, par2, g1.leftList, g1.rightList, d.free0) := ⟨_, rfl⟩
  rw [← halloc_def] at halloc_lt
  have hallocL : allocIds.length = d.kNew := by
    rw [halloc_def, List.length_take, List.length_drop, hfreeL]; wr_omega
  have hnParL : nPar.length = d.kNew := by simp [hnPar_def]
  have hnLeftL : nLeft.length = d.kNew := by simp [hnLeft_def]
  have hnRightL : nRight.length = d.kNew := by simp [hnRight_def]
  have happL : appNewPar.length = d.nBlk := by simp [happ_def]
  have hkB_le : d.kNew * d.B ≤ d.locBag.length := by
    rw [hlbagL]; exact Nat.mul_le_mul_right d.B hk_le_loc
  have hprep_valid : RefGraftInstallGeomPrepValid ws
      ⟨d.kNew, d.nBlk, d.sBase, d.localCap, d.cap, d.nFree, d.free0,
        d.locPar, d.locLeft, d.locRight, d.blkL,
        d.alloc0, d.nPar0, d.nLeft0, d.nRight0, d.appNewPar0⟩ := by
    rw [RefGraftInstallGeomPrepValid_def]; dsimp only
    exact ⟨hk_le_free, hfree_le_cap, hfreeL, hlpL, hllL, hlrL, hk_le_loc, hsBase_le,
      hnBlk_le, halloc0L, hnPar0L, hnLeft0L, hnRight0L, happ0L, hremap_ok, happ_ok, by wr_omega⟩
  have happly_valid : RefGraftInstallGeomApplyValid ws
      ⟨d.kNew, d.rootLoc, d.nTot, d.nBlk, d.B, d.cap, d.nFree - d.kNew, d.g0, d.free0,
        d.locBL, d.locBag, d.expOrd, d.blkL, allocIds, nPar, nLeft, nRight, appNewPar⟩ := by
    rw [RefGraftInstallGeomApplyValid_def]; dsimp only
    exact ⟨hroot_lt, hnFree'_le, hparL, hleftL, hrightL, hblL, hbagL, hedgL, hfreeL,
      by wr_omega, hkB_le, hnTot_le, hnBlk_le, hallocL, hnParL, hnLeftL, hnRightL, happL,
      halloc_lt, hblk_lt, hexp_lt, by wr_omega⟩
  sep_apply (show RefGraftGeomFreeAssn pPar pLeft pRight pBagLen pBag pEdges pFree d.g0 d.free0 =
      RefGraftGeomOnlyAssn pPar pLeft pRight pBagLen pBag pEdges d.g0 * Assn.list pFree d.free0 from by
    rw [RefGraftGeomFreeAssn_def, RefGraftGeomOnlyAssn_def])
  sep_apply (show RefGraftLocReadAssn pLocPar pLocLeft pLocRight pLocBL pLocBag
      d.locPar d.locLeft d.locRight d.locBL d.locBag =
      RefGraftLocPtrAssn pLocPar pLocLeft pLocRight d.locPar d.locLeft d.locRight *
      RefGraftLocBagAssn pLocBL pLocBag d.locBL d.locBag from by
    rw [RefGraftLocReadAssn_def, RefGraftLocPtrAssn_def, RefGraftLocBagAssn_def]; ac_rfl)
  sep_step from ((⟨d.kNew, d.nBlk, d.sBase, d.localCap, d.cap, d.nFree, d.free0,
    d.locPar, d.locLeft, d.locRight, d.blkL,
    d.alloc0, d.nPar0, d.nLeft0, d.nRight0, d.appNewPar0⟩ : RefGraftInstallGeomPrepIn))
  have hnfMid : nFreeMid = d.nFree - d.kNew := hnFreeMid; subst hnfMid
  rw [← halloc_def, ← hnPar_def, ← hnLeft_def, ← hnRight_def, ← happ_def]
  sep_apply (show RefGraftGeomOnlyAssn pPar pLeft pRight pBagLen pBag pEdges d.g0 * Assn.list pFree d.free0 =
      RefGraftGeomFreeAssn pPar pLeft pRight pBagLen pBag pEdges pFree d.g0 d.free0 from by
    rw [RefGraftGeomFreeAssn_def, RefGraftGeomOnlyAssn_def])
  sep_step from ((⟨d.kNew, d.rootLoc, d.nTot, d.nBlk, d.B, d.cap, d.nFree - d.kNew, d.g0, d.free0,
    d.locBL, d.locBag, d.expOrd, d.blkL, allocIds, nPar, nLeft, nRight, appNewPar⟩ :
    RefGraftInstallGeomApplyIn))
  rw [← hg1_def, ← hpar2_def, ← hret_def]
  sep_apply (show RefGraftLocPtrAssn pLocPar pLocLeft pLocRight d.locPar d.locLeft d.locRight *
      RefGraftLocBagAssn pLocBL pLocBag d.locBL d.locBag =
      RefGraftLocReadAssn pLocPar pLocLeft pLocRight pLocBL pLocBag
        d.locPar d.locLeft d.locRight d.locBL d.locBag from by
    rw [RefGraftLocReadAssn_def, RefGraftLocPtrAssn_def, RefGraftLocBagAssn_def]; ac_rfl)
  dsimp only [Spec.withCost, refGraftInstallGeomSpec]
  rw [← halloc_def, ← hnPar_def, ← hnLeft_def, ← hnRight_def, ← happ_def,
      ← hg1_def, ← hpar2_def, ← hret_def]
  clear halloc_def hnPar_def hnLeft_def hnRight_def happ_def hg1_def hpar2_def hret_def
  sep_step -- return rootG
  · have hB_le : d.B ≤ d.B * d.B := Nat.le_mul_self d.B
    have hBB_ge : 35 * d.B + 25 * (d.B * d.B) + 170 ≤ 230 * (d.B * d.B + 1) := by wr_omega
    have h1 : ((d.kNew : ℕ) : ℤ) ≤ ((d.kNew * (d.B * d.B + 1) : ℕ) : ℤ) :=
      Int.ofNat_le.mpr (Nat.le_mul_of_pos_right _ (by wr_omega))
    have h2 : ((d.kNew * (35 * d.B + 25 * (d.B * d.B) + 170) : ℕ) : ℤ) ≤
        ((230 * (d.kNew * (d.B * d.B + 1)) : ℕ) : ℤ) :=
      Int.ofNat_le.mpr (by
        calc d.kNew * (35 * d.B + 25 * (d.B * d.B) + 170)
            ≤ d.kNew * (230 * (d.B * d.B + 1)) := Nat.mul_le_mul_left _ hBB_ge
          _ = 230 * (d.kNew * (d.B * d.B + 1)) := by ring)
    push_cast at h1 h2 ⊢
    wr_linarith

end

end MinorDecomp.Dyn
