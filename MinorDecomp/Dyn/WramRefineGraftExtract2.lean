module

public import MinorDecomp.Dyn.WramRefineGraftExtract1

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 1b of Refinement Grafting: Edge Collection, Sorted Intersection & Blockage Edges (`WramRefineGraftExtract2`)

Implements and verifies:
* `refGraftCollectBagEdgeRow` / `refGraftCollectBagEdges` / `refGraftCollectGEdges`:
  scans `0 ≤ a < b < bl` in each bag of `expOrd` and collects all undirected `G`-edges
  `s(u, v) ∈ ⋃_{t ∈ F} D.edges t` (`u < v`) into `(pEdgeU, pEdgeV)` (`O(nExp · (B² + 1) + 1)`).
* `refGraftEmitHxFromEdges`: emits symmetric directed `H - X` edges `(id(u), id(v))` and
  `(id(v), id(u))` for all collected `G`-edges with both endpoints outside `X` (`O(nEdges + 1)`).
* `refGraftSortedInter`: two-pointer intersection of two strictly increasing lists (`O(la + lb + 1)`).
* `refGraftEmitBlkAdh` / `refGraftAddBlkEdges`: tags `pInBlk[blk[bIdx]] := bIdx + 1`,
  computes `D.adhesion b = D.bag b ∩ D.bag (par[b])`, and emits symmetric `H - X` edges between
  `numV + bIdx` and `D.adhesion b \ X` (`O(nBlk · (B + 1) + 1)`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

/-! ## Section 1: Collecting `G`-Edges from `F` (`refGraftCollectGEdges`) -/

section RefGraftCollectGEdges

/-- Innermost model: for fixed `a < bl`, scans `b = a + 1 + j` (`j = 0 .. bl - (a + 1) - 1`),
appending `(bagRow[a], bagRow[b])` whenever `edgeRow[a * B + b] = 1`. -/
def refGraftEdgeRowModel (B a : ℕ) (bagRow edgeRow : List ℕ) :
    ℕ → ℕ → List ℕ → List ℕ → ℕ × List ℕ × List ℕ
  | 0, nE, eU, eV => (nE, eU, eV)
  | j + 1, nE, eU, eV =>
    let r := refGraftEdgeRowModel B a bagRow edgeRow j nE eU eV
    let b := a + 1 + j
    if edgeRow.getD (a * B + b) 0 = 1 then
      (r.1 + 1, r.2.1.set r.1 (bagRow.getD a 0), r.2.2.set r.1 (bagRow.getD b 0))
    else r

lemma refGraftEdgeRowModel_props (B a : ℕ) (bagRow edgeRow : List ℕ)
    (j nE : ℕ) (eU eV : List ℕ) :
    let r := refGraftEdgeRowModel B a bagRow edgeRow j nE eU eV
    r.1 ≤ nE + j ∧ nE ≤ r.1 ∧ r.2.1.length = eU.length ∧ r.2.2.length = eV.length := by
  induction j with
  | zero => exact ⟨le_rfl, le_rfl, rfl, rfl⟩
  | succ j ih =>
    simp only [refGraftEdgeRowModel]
    split_ifs <;> (try simp only [List.length_set]) <;> wr_omega

lemma refGraftEdgeRowModel_succ (B a : ℕ) (bagRow edgeRow : List ℕ)
    (j nE : ℕ) (eU eV : List ℕ) :
    refGraftEdgeRowModel B a bagRow edgeRow (j + 1) nE eU eV =
      let r := refGraftEdgeRowModel B a bagRow edgeRow j nE eU eV
      let b := a + 1 + j
      if edgeRow.getD (a * B + b) 0 = 1 then
        (r.1 + 1, r.2.1.set r.1 (bagRow.getD a 0), r.2.2.set r.1 (bagRow.getD b 0))
      else r := rfl

wram_def refGraftCollectBagEdgeRow (pBagRow, pEdgeRow, B, bl, a, pEdgeU, pEdgeV, nE0) {
  nE := nE0
  u := mem[pBagRow + a]
  rowOff := a * B
  b := a + 1
  while b < bl {
    e := mem[pEdgeRow + rowOff + b]
    if e == 1 {
      v := mem[pBagRow + b]
      mem[pEdgeU + nE] := u
      mem[pEdgeV + nE] := v
      nE := nE + 1
    }
    b := b + 1
  }
  return nE
}

structure RefGraftEdgeRowIn where
  B : ℕ
  bl : ℕ
  a : ℕ
  nE0 : ℕ
  bagRow : List ℕ
  edgeRow : List ℕ
  eU : List ℕ
  eV : List ℕ

def refGraftCollectBagEdgeRowSpec (ws : ℕ) : Spec RefGraftEdgeRowIn where
  pre := fun d args =>
    ⨆ (pBagRow : ℕ) (pEdgeRow : ℕ) (pEdgeU : ℕ) (pEdgeV : ℕ),
      ⌜args = [pBagRow, pEdgeRow, d.B, d.bl, d.a, pEdgeU, pEdgeV, d.nE0] ∧
        d.a < d.bl ∧ d.bl ≤ d.B ∧
        d.bagRow.length = d.B ∧ d.edgeRow.length = d.B * d.B ∧
        d.eU.length = d.eV.length ∧
        d.nE0 + (d.bl - (d.a + 1)) ≤ d.eU.length ∧
        d.B * d.B + d.eU.length + 32 < 2 ^ ws⌝ *
      Assn.list pBagRow d.bagRow * Assn.list pEdgeRow d.edgeRow *
      Assn.list pEdgeU d.eU * Assn.list pEdgeV d.eV
  post := fun d args outNE =>
    ⨆ (pBagRow : ℕ) (pEdgeRow : ℕ) (pEdgeU : ℕ) (pEdgeV : ℕ),
      let r := refGraftEdgeRowModel d.B d.a d.bagRow d.edgeRow (d.bl - (d.a + 1)) d.nE0 d.eU d.eV
      ⌜args = [pBagRow, pEdgeRow, d.B, d.bl, d.a, pEdgeU, pEdgeV, d.nE0] ∧ outNE = r.1⌝ *
      Assn.list pBagRow d.bagRow * Assn.list pEdgeRow d.edgeRow *
      Assn.list pEdgeU r.2.1 * Assn.list pEdgeV r.2.2

private irreducible_def RefGraftEdgeRowInv (d : RefGraftEdgeRowIn)
    (b nE : ℕ) (eUCur eVCur : List ℕ) : Prop :=
  let j := b - (d.a + 1)
  let r := refGraftEdgeRowModel d.B d.a d.bagRow d.edgeRow j d.nE0 d.eU d.eV
  d.a + 1 ≤ b ∧ b ≤ d.bl ∧ nE = r.1 ∧ eUCur = r.2.1 ∧ eVCur = r.2.2

set_option maxHeartbeats 500000 in
theorem refGraftCollectBagEdgeRow_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refGraftCollectBagEdgeRow) :
    Meets ws prog f ((refGraftCollectBagEdgeRowSpec ws).withCost fun d _ => 75 * (d.bl - (d.a + 1)) + 45) := by
  sep_enter d with ha_bl hbl_B hbagL hedgL heUV hcapE hws
  sep_words
  have hB_pos : 0 < d.B := by wr_omega
  have hB_le_BB : d.B ≤ d.B * d.B := Nat.le_mul_self d.B
  have haB_lt : d.a * d.B + d.B ≤ d.B * d.B := by
    have : (d.a + 1) * d.B ≤ d.B * d.B := Nat.mul_le_mul_right d.B (by wr_omega)
    wr_linarith
  have hpBag_end : pBagRow + d.B ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpEdg_end : pEdgeRow + d.B * d.B ≤ 2 ^ ws := by
    have := hwords_2 (List.ne_nil_of_length_pos (by rw [hedgL]; exact Nat.mul_pos hB_pos hB_pos)); wr_omega
  have hpEU_end : 0 < d.eU.length → pEdgeU + d.eU.length ≤ 2 ^ ws := fun h => by
    have := hwords_3 (List.ne_nil_of_length_pos h); wr_omega
  have hpEV_end : 0 < d.eV.length → pEdgeV + d.eV.length ≤ 2 ^ ws := fun h => by
    have := hwords_4 (List.ne_nil_of_length_pos h); wr_omega
  wr_set uVal := d.bagRow[d.a]'(by wr_omega)
  have hu_get : d.bagRow.getD d.a 0 = uVal := List.getD_eq_getElem _ _ (by wr_omega)
  sep_step -- nE := nE0
  sep_step -- u := mem[pBagRow + a]
  have hu1 : u = uVal := hu; subst hu1
  sep_step -- rowOff := a * B
  sep_step -- b := a + 1
  sep_while (fun st : ℕ × ℕ × List ℕ × List ℕ × ℕ × ℕ =>
    (⟨[pBagRow, pEdgeRow, d.B, d.bl, d.a, pEdgeU, pEdgeV, d.nE0,
       st.2.1, uVal, d.a * d.B, st.1, st.2.2.2.2.1, st.2.2.2.2.2],
      RefGraftEdgeRowInv d st.1 st.2.1 st.2.2.1 st.2.2.2.1,
      75 * (d.bl - st.1) + 12,
      [Assn.list pBagRow d.bagRow, Assn.list pEdgeRow d.edgeRow,
       Assn.list pEdgeU st.2.2.1, Assn.list pEdgeV st.2.2.2.1]⟩ : SInv))
    (fun st => d.bl - st.1)
    from (d.a + 1, d.nE0, d.eU, d.eV, 0, 0) with ⟨b, nE, eUCur, eVCur, e0, v0⟩
  · rw [RefGraftEdgeRowInv_def] at hinv
    rcases hinv with ⟨hb_ge, hb_le, hnE, heUCur, heVCur⟩
    have hb_lt : b < d.bl := by wr_omega
    wr_set j := b - (d.a + 1)
    have hb_eq : d.a + 1 + j = b := by wr_omega
    have hj1 : b + 1 - (d.a + 1) = j + 1 := by wr_omega
    have hprops := refGraftEdgeRowModel_props d.B d.a d.bagRow d.edgeRow j d.nE0 d.eU d.eV
    have heU_len : eUCur.length = d.eU.length := by rw [heUCur, hprops.2.2.1]
    have heV_len : eVCur.length = d.eV.length := by rw [heVCur, hprops.2.2.2]
    have hnE_le : nE ≤ d.nE0 + j := by rw [hnE]; exact hprops.1
    have hnE_lt : nE < d.eU.length := by wr_omega
    have hidx_lt : d.a * d.B + b < d.B * d.B := by wr_omega
    have he_get : d.edgeRow[d.a * d.B + b]'(by wr_omega) = d.edgeRow.getD (d.a * d.B + b) 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    wr_set vVal := d.bagRow[b]'(by wr_omega)
    have hv_get : d.bagRow.getD b 0 = vVal := List.getD_eq_getElem _ _ (by wr_omega)
    have hpEdg_ab : pEdgeRow + (d.a * d.B + b) < 2 ^ ws := by wr_omega
    have hpBag_b : pBagRow + b < 2 ^ ws := by wr_omega
    have hpEU_n : pEdgeU + nE < 2 ^ ws := by have := hpEU_end (by wr_omega); wr_omega
    have hpEV_n : pEdgeV + nE < 2 ^ ws := by have := hpEV_end (by wr_omega); wr_omega
    sep_step -- e := mem[pEdgeRow + rowOff + b]
    subst e
    sep_step -- if e == 1
    · have he1 : d.edgeRow.getD (d.a * d.B + b) 0 = 1 := by rw [← he_get]; exact hcond_1
      sep_step -- seq_assoc
      sep_step -- seq_assoc
      sep_step -- seq_assoc
      sep_step -- v := mem[pBagRow + b]
      have hv1 : v = vVal := hv; subst hv1
      sep_step -- mem[pEdgeU + nE] := u
      sep_step -- mem[pEdgeV + nE] := v
      sep_step -- nE := nE + 1
      have hinv' : RefGraftEdgeRowInv d (b + 1) (nE + 1) (eUCur.set nE uVal) (eVCur.set nE vVal) := by
        rw [RefGraftEdgeRowInv_def]; dsimp only
        rw [hj1, refGraftEdgeRowModel_succ]; dsimp only
        rw [hb_eq, ← hnE, ← heUCur, ← heVCur, hu_get, hv_get,
          ite_eq_left_iff.mpr fun h => absurd he1 h]
        exact ⟨by wr_omega, by wr_omega, rfl, rfl, rfl⟩
      sep_step -- b := b + 1
    · have he0' : d.edgeRow.getD (d.a * d.B + b) 0 ≠ 1 := by rw [← he_get]; exact hcond_1
      sep_step -- skip
      have hinv' : RefGraftEdgeRowInv d (b + 1) nE eUCur eVCur := by
        rw [RefGraftEdgeRowInv_def]; dsimp only
        rw [hj1, refGraftEdgeRowModel_succ]; dsimp only
        rw [hb_eq, ite_eq_right_iff.mpr fun h => absurd h he0']
        exact ⟨by wr_omega, by wr_omega, hnE, heUCur, heVCur⟩
      sep_step -- b := b + 1
  · rw [RefGraftEdgeRowInv_def] at hinv
    rcases hinv with ⟨hb_ge, hb_le, hnE, heUCur, heVCur⟩
    have hb_eq : b = d.bl := by wr_omega
    subst hb_eq; subst hnE; subst heUCur; subst heVCur
    sep_step -- return nE
  · rw [RefGraftEdgeRowInv_def]; dsimp only; rw [Nat.sub_self]
    exact ⟨le_rfl, by wr_omega, rfl, rfl, rfl⟩

/-- Middle model: scans `a = 0 .. k - 1` of one bag `bagRow[0..bl)`. -/
def refGraftBagEdgesModel (B bl : ℕ) (bagRow edgeRow : List ℕ) :
    ℕ → ℕ → List ℕ → List ℕ → ℕ × List ℕ × List ℕ
  | 0, nE, eU, eV => (nE, eU, eV)
  | a + 1, nE, eU, eV =>
    let r := refGraftBagEdgesModel B bl bagRow edgeRow a nE eU eV
    refGraftEdgeRowModel B a bagRow edgeRow (bl - (a + 1)) r.1 r.2.1 r.2.2

lemma refGraftBagEdgesModel_props (B bl : ℕ) (bagRow edgeRow : List ℕ)
    (a nE : ℕ) (eU eV : List ℕ) :
    let r := refGraftBagEdgesModel B bl bagRow edgeRow a nE eU eV
    r.1 ≤ nE + a * bl ∧ nE ≤ r.1 ∧ r.2.1.length = eU.length ∧ r.2.2.length = eV.length := by
  induction a with
  | zero => exact ⟨by simp [refGraftBagEdgesModel], le_rfl, rfl, rfl⟩
  | succ a ih =>
    simp only [refGraftBagEdgesModel]
    wr_set r := refGraftBagEdgesModel B bl bagRow edgeRow a nE eU eV
    have hp := refGraftEdgeRowModel_props B a bagRow edgeRow (bl - (a + 1)) r.1 r.2.1 r.2.2
    refine ⟨?_, le_trans ih.2.1 hp.2.1, by rw [hp.2.2.1, ih.2.2.1], by rw [hp.2.2.2, ih.2.2.2]⟩
    have hmul : (a + 1) * bl = a * bl + bl := by ring
    wr_omega

wram_def refGraftCollectBagEdges (rowP : ℕ) (pBagRow, pEdgeRow, B, bl, pEdgeU, pEdgeV, nE0) {
  nE := nE0
  a := 0
  while a < bl {
    nE := rowP(pBagRow, pEdgeRow, B, bl, a, pEdgeU, pEdgeV, nE)
    a := a + 1
  }
  return nE
}

structure RefGraftBagEdgesIn where
  B : ℕ
  bl : ℕ
  nE0 : ℕ
  bagRow : List ℕ
  edgeRow : List ℕ
  eU : List ℕ
  eV : List ℕ

def refGraftCollectBagEdgesSpec (ws : ℕ) : Spec RefGraftBagEdgesIn where
  pre := fun d args =>
    ⨆ (pBagRow : ℕ) (pEdgeRow : ℕ) (pEdgeU : ℕ) (pEdgeV : ℕ),
      ⌜args = [pBagRow, pEdgeRow, d.B, d.bl, pEdgeU, pEdgeV, d.nE0] ∧
        d.bl ≤ d.B ∧ d.bagRow.length = d.B ∧ d.edgeRow.length = d.B * d.B ∧
        d.eU.length = d.eV.length ∧
        d.nE0 + d.bl * d.bl ≤ d.eU.length ∧
        d.B * d.B + d.eU.length + 32 < 2 ^ ws⌝ *
      Assn.list pBagRow d.bagRow * Assn.list pEdgeRow d.edgeRow *
      Assn.list pEdgeU d.eU * Assn.list pEdgeV d.eV
  post := fun d args outNE =>
    ⨆ (pBagRow : ℕ) (pEdgeRow : ℕ) (pEdgeU : ℕ) (pEdgeV : ℕ),
      let r := refGraftBagEdgesModel d.B d.bl d.bagRow d.edgeRow d.bl d.nE0 d.eU d.eV
      ⌜args = [pBagRow, pEdgeRow, d.B, d.bl, pEdgeU, pEdgeV, d.nE0] ∧ outNE = r.1⌝ *
      Assn.list pBagRow d.bagRow * Assn.list pEdgeRow d.edgeRow *
      Assn.list pEdgeU r.2.1 * Assn.list pEdgeV r.2.2

private irreducible_def RefGraftBagEdgesInv (d : RefGraftBagEdgesIn)
    (a nE : ℕ) (eUCur eVCur : List ℕ) : Prop :=
  let r := refGraftBagEdgesModel d.B d.bl d.bagRow d.edgeRow a d.nE0 d.eU d.eV
  a ≤ d.bl ∧ nE = r.1 ∧ eUCur = r.2.1 ∧ eVCur = r.2.2

set_option maxHeartbeats 500000 in
theorem refGraftCollectBagEdges_meets {ws : ℕ} {prog : Program} {f rowP : ℕ}
    (hp : prog.procs[f]? = some (refGraftCollectBagEdges rowP))
    (hrow : Meets ws prog rowP ((refGraftCollectBagEdgeRowSpec ws).withCost fun d _ => 75 * (d.bl - (d.a + 1)) + 45)) :
    Meets ws prog f ((refGraftCollectBagEdgesSpec ws).withCost fun d _ => d.bl * (75 * d.bl + 95) + 30) := by
  sep_enter d with hbl_B hbagL hedgL heUV hcapE hws
  sep_words
  wr_set stepC := 75 * d.bl + 95 with hstepC_def
  sep_step -- nE := nE0
  sep_step -- a := 0
  sep_while (fun st : ℕ × ℕ × List ℕ × List ℕ =>
    (⟨[pBagRow, pEdgeRow, d.B, d.bl, pEdgeU, pEdgeV, d.nE0, st.2.1, st.1],
      RefGraftBagEdgesInv d st.1 st.2.1 st.2.2.1 st.2.2.2,
      (d.bl - st.1) * stepC + 12,
      [Assn.list pBagRow d.bagRow, Assn.list pEdgeRow d.edgeRow,
       Assn.list pEdgeU st.2.2.1, Assn.list pEdgeV st.2.2.2]⟩ : SInv))
    (fun st => d.bl - st.1)
    from (0, d.nE0, d.eU, d.eV) with ⟨a, nE, eUCur, eVCur⟩
  · rw [RefGraftBagEdgesInv_def] at hinv
    rcases hinv with ⟨ha_le, hnE, heUCur, heVCur⟩
    have ha_lt : a < d.bl := by wr_omega
    have hprops := refGraftBagEdgesModel_props d.B d.bl d.bagRow d.edgeRow a d.nE0 d.eU d.eV
    have heU_len : eUCur.length = d.eU.length := by rw [heUCur, hprops.2.2.1]
    have heV_len : eVCur.length = d.eV.length := by rw [heVCur, hprops.2.2.2]
    have hnE_cap : nE + (d.bl - (a + 1)) ≤ eUCur.length := by
      have h1 : (a + 1) * d.bl ≤ d.bl * d.bl := Nat.mul_le_mul_right d.bl (by wr_omega)
      have h2 : a * d.bl + d.bl = (a + 1) * d.bl := by ring
      rw [heU_len, hnE]; have := hprops.1; wr_omega
    have hcost : 75 * (d.bl - (a + 1)) + 45 + ((d.bl - (a + 1)) * stepC + 12) + 50 ≤ (d.bl - a) * stepC + 12 := by
      have hsub : d.bl - a = (d.bl - (a + 1)) + 1 := by wr_omega
      rw [hsub, Nat.add_mul, one_mul, hstepC_def]
      have : 75 * (d.bl - (a + 1)) ≤ 75 * d.bl := Nat.mul_le_mul_left 75 (by wr_omega)
      wr_omega
    sep_step from (RefGraftEdgeRowIn.mk d.B d.bl a nE d.bagRow d.edgeRow eUCur eVCur)
    have hinv' : RefGraftBagEdgesInv d (a + 1)
        (refGraftEdgeRowModel d.B a d.bagRow d.edgeRow (d.bl - (a + 1)) nE eUCur eVCur).1
        (refGraftEdgeRowModel d.B a d.bagRow d.edgeRow (d.bl - (a + 1)) nE eUCur eVCur).2.1
        (refGraftEdgeRowModel d.B a d.bagRow d.edgeRow (d.bl - (a + 1)) nE eUCur eVCur).2.2 := by
      rw [RefGraftBagEdgesInv_def]; dsimp only [refGraftBagEdgesModel]
      rw [← hnE, ← heUCur, ← heVCur]; exact ⟨by wr_omega, rfl, rfl, rfl⟩
    sep_step -- a := a + 1
  · rw [RefGraftBagEdgesInv_def] at hinv
    rcases hinv with ⟨ha_le, hnE, heUCur, heVCur⟩
    have ha_eq : a = d.bl := by wr_omega
    subst ha_eq; subst hnE; subst heUCur; subst heVCur
    sep_step -- return nE
  · rw [RefGraftBagEdgesInv_def]; exact ⟨Nat.zero_le _, rfl, rfl, rfl⟩

/-- Outer model: collects all `G`-edges across `expOrd[0..i)`. -/
def refGraftCollectGEdgesModel (B : ℕ) (expOrd blL bagFlat edgesFlat : List ℕ) :
    ℕ → List ℕ → List ℕ → ℕ × List ℕ × List ℕ
  | 0, eU, eV => (0, eU, eV)
  | i + 1, eU, eV =>
    let r := refGraftCollectGEdgesModel B expOrd blL bagFlat edgesFlat i eU eV
    let t := expOrd.getD i 0
    let bl := blL.getD t 0
    refGraftBagEdgesModel B bl (flatRow bagFlat B t) (flatRow edgesFlat (B * B) t) bl r.1 r.2.1 r.2.2

lemma refGraftCollectGEdgesModel_props (B : ℕ) (expOrd blL bagFlat edgesFlat : List ℕ)
    (hbl : ∀ i < expOrd.length, blL.getD (expOrd.getD i 0) 0 ≤ B)
    (i : ℕ) (hi : i ≤ expOrd.length) (eU eV : List ℕ) :
    let r := refGraftCollectGEdgesModel B expOrd blL bagFlat edgesFlat i eU eV
    r.1 ≤ i * (B * B) ∧ r.2.1.length = eU.length ∧ r.2.2.length = eV.length := by
  induction i with
  | zero => exact ⟨by simp [refGraftCollectGEdgesModel], rfl, rfl⟩
  | succ i ih =>
    have ih' := ih (by wr_omega)
    simp only [refGraftCollectGEdgesModel]
    wr_set r := refGraftCollectGEdgesModel B expOrd blL bagFlat edgesFlat i eU eV
    wr_set t := expOrd.getD i 0
    wr_set bl := blL.getD t 0
    have hp := refGraftBagEdgesModel_props B bl (flatRow bagFlat B t) (flatRow edgesFlat (B * B) t) bl r.1 r.2.1 r.2.2
    have hbl_B : bl ≤ B := hbl i (by wr_omega)
    have hbb : bl * bl ≤ B * B := Nat.mul_le_mul hbl_B hbl_B
    refine ⟨?_, by rw [hp.2.2.1, ih'.2.1], by rw [hp.2.2.2, ih'.2.2]⟩
    have hmul : (i + 1) * (B * B) = i * (B * B) + B * B := by ring
    wr_omega

wram_def refGraftCollectGEdges (bagEP : ℕ) (pExpOrd, nExp, pBagLen, pBag, pEdges, pEdgeU, pEdgeV, B) {
  BB := B * B
  nE := 0
  i := 0
  while i < nExp {
    t := mem[pExpOrd + i]
    bl := mem[pBagLen + t]
    nE := bagEP(pBag + t * B, pEdges + t * BB, B, bl, pEdgeU, pEdgeV, nE)
    i := i + 1
  }
  return nE
}

structure RefGraftCollectGEdgesIn where
  cap : ℕ
  B : ℕ
  expOrd : List ℕ
  blL : List ℕ
  bagFlat : List ℕ
  edgesFlat : List ℕ
  eU : List ℕ
  eV : List ℕ

def refGraftCollectGEdgesSpec (ws : ℕ) : Spec RefGraftCollectGEdgesIn where
  pre := fun d args =>
    ⨆ (pExpOrd : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ) (pEdgeU : ℕ) (pEdgeV : ℕ),
      ⌜args = [pExpOrd, d.expOrd.length, pBagLen, pBag, pEdges, pEdgeU, pEdgeV, d.B] ∧
        1 ≤ d.B ∧ d.blL.length = d.cap ∧ d.bagFlat.length = d.cap * d.B ∧
        d.edgesFlat.length = d.cap * (d.B * d.B) ∧
        d.eU.length = d.eV.length ∧
        d.expOrd.length * (d.B * d.B) ≤ d.eU.length ∧
        (∀ i < d.expOrd.length,
          let t := d.expOrd.getD i 0
          t < d.cap ∧ d.blL.getD t 0 ≤ d.B) ∧
        d.cap * (d.B * d.B) + d.B * d.B + d.eU.length + d.expOrd.length + 32 < 2 ^ ws⌝ *
      Assn.list pExpOrd d.expOrd * Assn.list pBagLen d.blL *
      Assn.list pBag d.bagFlat * Assn.list pEdges d.edgesFlat *
      Assn.list pEdgeU d.eU * Assn.list pEdgeV d.eV
  post := fun d args outNE =>
    ⨆ (pExpOrd : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ) (pEdgeU : ℕ) (pEdgeV : ℕ),
      let r := refGraftCollectGEdgesModel d.B d.expOrd d.blL d.bagFlat d.edgesFlat d.expOrd.length d.eU d.eV
      ⌜args = [pExpOrd, d.expOrd.length, pBagLen, pBag, pEdges, pEdgeU, pEdgeV, d.B] ∧ outNE = r.1⌝ *
      Assn.list pExpOrd d.expOrd * Assn.list pBagLen d.blL *
      Assn.list pBag d.bagFlat * Assn.list pEdges d.edgesFlat *
      Assn.list pEdgeU r.2.1 * Assn.list pEdgeV r.2.2

private irreducible_def RefGraftCollectGEdgesInv (d : RefGraftCollectGEdgesIn)
    (i nE : ℕ) (eUCur eVCur : List ℕ) : Prop :=
  let r := refGraftCollectGEdgesModel d.B d.expOrd d.blL d.bagFlat d.edgesFlat i d.eU d.eV
  i ≤ d.expOrd.length ∧ nE = r.1 ∧ eUCur = r.2.1 ∧ eVCur = r.2.2

set_option maxHeartbeats 600000 in
theorem refGraftCollectGEdges_meets {ws : ℕ} {prog : Program} {f bagEP : ℕ}
    (hp : prog.procs[f]? = some (refGraftCollectGEdges bagEP))
    (hbagE : Meets ws prog bagEP ((refGraftCollectBagEdgesSpec ws).withCost fun d _ => d.bl * (75 * d.bl + 95) + 30)) :
    Meets ws prog f ((refGraftCollectGEdgesSpec ws).withCost fun d _ =>
      d.expOrd.length * (d.B * (75 * d.B + 95) + 90) + 60) := by
  sep_enter d with hB hblL hbagL hedgL heUV hcapE hexp hws
  sep_words
  wr_set nExp := d.expOrd.length
  wr_set BB := d.B * d.B
  wr_set stepC := d.B * (75 * d.B + 95) + 90 with hstepC_def
  have hB_le_BB : d.B ≤ BB := Nat.le_mul_self d.B
  have hcapB_le : d.cap * d.B ≤ d.cap * BB := Nat.mul_le_mul_left d.cap hB_le_BB
  have hpExp_end : 0 < nExp → pExpOrd + nExp ≤ 2 ^ ws := fun h => by
    have := hwords (List.ne_nil_of_length_pos h); wr_omega
  have hpBL_end : 0 < d.cap → pBagLen + d.cap ≤ 2 ^ ws := fun h => by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpBag_end : 0 < d.cap * d.B → pBag + d.cap * d.B ≤ 2 ^ ws := fun h => by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpEdg_end : 0 < d.cap * BB → pEdges + d.cap * BB ≤ 2 ^ ws := fun h => by
    have := hwords_4 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_step -- BB := B * B
  have hBB1 : BB_1 = BB := hBB_1; subst hBB1
  sep_step -- nE := 0
  sep_step -- i := 0
  sep_while (fun st : ℕ × ℕ × List ℕ × List ℕ × ℕ × ℕ =>
    (⟨[pExpOrd, nExp, pBagLen, pBag, pEdges, pEdgeU, pEdgeV, d.B,
       BB, st.2.1, st.1, st.2.2.2.2.1, st.2.2.2.2.2],
      RefGraftCollectGEdgesInv d st.1 st.2.1 st.2.2.1 st.2.2.2.1,
      (nExp - st.1) * stepC + 12,
      [Assn.list pExpOrd d.expOrd, Assn.list pBagLen d.blL,
       Assn.list pBag d.bagFlat, Assn.list pEdges d.edgesFlat,
       Assn.list pEdgeU st.2.2.1, Assn.list pEdgeV st.2.2.2.1]⟩ : SInv))
    (fun st => nExp - st.1)
    from (0, 0, d.eU, d.eV, 0, 0) with ⟨i, nE, eUCur, eVCur, t0, bl0⟩
  · rw [RefGraftCollectGEdgesInv_def] at hinv
    rcases hinv with ⟨hi_le, hnE, heUCur, heVCur⟩
    have hi_lt : i < nExp := by wr_omega
    obtain ⟨ht_cap, hbl_le⟩ := hexp i hi_lt
    have hprops := refGraftCollectGEdgesModel_props d.B d.expOrd d.blL d.bagFlat d.edgesFlat
      (fun j hj => (hexp j hj).2) i (by wr_omega) d.eU d.eV
    wr_set tVal := d.expOrd[i]'hi_lt
    have ht_get : d.expOrd.getD i 0 = tVal := List.getD_eq_getElem _ _ hi_lt
    have ht_lt : tVal < d.cap := by rw [← ht_get]; exact ht_cap
    wr_set blVal := d.blL[tVal]'(by wr_omega)
    have hbl_get : d.blL.getD tVal 0 = blVal := List.getD_eq_getElem _ _ (by wr_omega)
    have hbl_B : blVal ≤ d.B := by rw [← hbl_get, ← ht_get]; exact hbl_le
    have hbb_le : blVal * blVal ≤ BB := Nat.mul_le_mul hbl_B hbl_B
    have heU_len : eUCur.length = d.eU.length := by rw [heUCur, hprops.2.1]
    have heV_len : eVCur.length = d.eV.length := by rw [heVCur, hprops.2.2]
    have hnE_cap : nE + blVal * blVal ≤ eUCur.length := by
      have h1 : (i + 1) * BB ≤ nExp * BB := Nat.mul_le_mul_right BB (by wr_omega)
      have h2 : i * BB + BB = (i + 1) * BB := by ring
      rw [heU_len, hnE]; have h0 : (refGraftCollectGEdgesModel d.B d.expOrd d.blL d.bagFlat d.edgesFlat i d.eU d.eV).1 ≤ i * BB := hprops.1
      wr_omega
    have htB_lt : tVal * d.B + d.B ≤ d.cap * d.B := by
      have : (tVal + 1) * d.B ≤ d.cap * d.B := Nat.mul_le_mul_right d.B (by wr_omega); wr_linarith
    have htBB_lt : tVal * BB + BB ≤ d.cap * BB := by
      have : (tVal + 1) * BB ≤ d.cap * BB := Nat.mul_le_mul_right BB (by wr_omega); wr_linarith
    have htB_ws : tVal * d.B < 2 ^ ws := by wr_omega
    have htBB_ws : tVal * BB < 2 ^ ws := by wr_omega
    have hpExp_i : pExpOrd + i < 2 ^ ws := by have := hpExp_end (by wr_omega); wr_omega
    have hpBL_t : pBagLen + tVal < 2 ^ ws := by have := hpBL_end (by wr_omega); wr_omega
    have hpBag_t : pBag + tVal * d.B < 2 ^ ws := by
      have := hpBag_end (Nat.mul_pos (by wr_omega) (by wr_omega)); wr_omega
    have hpEdg_t : pEdges + tVal * BB < 2 ^ ws := by
      have := hpEdg_end (Nat.mul_pos (by wr_omega) (Nat.mul_pos (by wr_omega) (by wr_omega))); wr_omega
    have hbag_rlen : (flatRow d.bagFlat d.B tVal).length = d.B := flatRow_length hbagL ht_lt
    have hedg_rlen : (flatRow d.edgesFlat BB tVal).length = BB := flatRow_length hedgL ht_lt
    have hcost : blVal * (75 * blVal + 95) + 30 + ((nExp - (i + 1)) * stepC + 12) + 60 ≤ (nExp - i) * stepC + 12 := by
      have hsub : nExp - i = (nExp - (i + 1)) + 1 := by wr_omega
      rw [hsub, Nat.add_mul, one_mul, hstepC_def]
      have : blVal * (75 * blVal + 95) ≤ d.B * (75 * d.B + 95) :=
        Nat.mul_le_mul hbl_B (by wr_omega)
      wr_omega
    sep_step -- t := mem[pExpOrd + i]
    have ht1 : t = tVal := ht; subst ht1
    sep_step -- bl := mem[pBagLen + t]
    have hbl1 : bl = blVal := hbl; subst hbl1
    sep_apply (assn_flat_split_row pBag hbagL ht_lt)
    sep_apply (assn_flat_split_row pEdges hedgL ht_lt)
    sep_step from (RefGraftBagEdgesIn.mk d.B blVal nE
      (flatRow d.bagFlat d.B tVal) (flatRow d.edgesFlat BB tVal) eUCur eVCur)
    sep_apply (assn_flat_split_row pEdges hedgL ht_lt).symm
    sep_apply (assn_flat_split_row pBag hbagL ht_lt).symm
    have hinv' : RefGraftCollectGEdgesInv d (i + 1)
        (refGraftBagEdgesModel d.B blVal (flatRow d.bagFlat d.B tVal) (flatRow d.edgesFlat BB tVal) blVal nE eUCur eVCur).1
        (refGraftBagEdgesModel d.B blVal (flatRow d.bagFlat d.B tVal) (flatRow d.edgesFlat BB tVal) blVal nE eUCur eVCur).2.1
        (refGraftBagEdgesModel d.B blVal (flatRow d.bagFlat d.B tVal) (flatRow d.edgesFlat BB tVal) blVal nE eUCur eVCur).2.2 := by
      rw [RefGraftCollectGEdgesInv_def]; dsimp only [refGraftCollectGEdgesModel]
      rw [ht_get, hbl_get, ← hnE, ← heUCur, ← heVCur]; exact ⟨by wr_omega, rfl, rfl, rfl⟩
    sep_step -- i := i + 1
    · have hsub : (nExp : ℤ) - (i : ℤ) = ((nExp : ℤ) - ((i + 1 : ℕ) : ℤ)) + 1 := by wr_omega
      have hbl_c : blVal * (75 * blVal + 95) ≤ d.B * (75 * d.B + 95) := Nat.mul_le_mul hbl_B (by wr_omega)
      have hcost_z : ((blVal * (75 * blVal + 95) + 30 : ℕ) : ℤ) + 37 ≤ (stepC : ℤ) := by
        rw [hstepC_def]; exact_mod_cast (show blVal * (75 * blVal + 95) + 30 + 37 ≤ d.B * (75 * d.B + 95) + 90 by wr_omega)
      have hmul_sub : ((nExp : ℤ) - (i : ℤ)) * (stepC : ℤ) - ((nExp : ℤ) - ((i + 1 : ℕ) : ℤ)) * (stepC : ℤ) =
          (stepC : ℤ) := by rw [hsub]; ring
      wr_omega
  · rw [RefGraftCollectGEdgesInv_def] at hinv
    rcases hinv with ⟨hi_le, hnE, heUCur, heVCur⟩
    have hi_eq : i = nExp := by wr_omega
    subst hi_eq; subst hnE; subst heUCur; subst heVCur
    sep_step -- return nE
  · rw [RefGraftCollectGEdgesInv_def]; exact ⟨Nat.zero_le _, rfl, rfl, rfl⟩

end RefGraftCollectGEdges

/-! ## Section 2: Emitting `H - X` Edges from Collected `G`-Edges (`refGraftEmitHxFromEdges`) -/

section RefGraftEmitHxFromEdges

def refGraftEmitHxEdgesModel (edgeU edgeV mapV : List ℕ) :
    ℕ → List ℕ → List ℕ → ℕ × List ℕ × List ℕ
  | 0, hxU, hxV => (0, hxU, hxV)
  | e + 1, hxU, hxV =>
    let r := refGraftEmitHxEdgesModel edgeU edgeV mapV e hxU hxV
    let mu := mapV.getD (edgeU.getD e 0) 0
    let mv := mapV.getD (edgeV.getD e 0) 0
    if 0 < mu ∧ 0 < mv then
      let iu := mu - 1
      let iv := mv - 1
      (r.1 + 2, (r.2.1.set r.1 iu).set (r.1 + 1) iv, (r.2.2.set r.1 iv).set (r.1 + 1) iu)
    else r

lemma refGraftEmitHxEdgesModel_props (edgeU edgeV mapV : List ℕ)
    (e : ℕ) (hxU hxV : List ℕ) :
    let r := refGraftEmitHxEdgesModel edgeU edgeV mapV e hxU hxV
    r.1 ≤ 2 * e ∧ r.2.1.length = hxU.length ∧ r.2.2.length = hxV.length := by
  induction e with
  | zero => exact ⟨by simp [refGraftEmitHxEdgesModel], rfl, rfl⟩
  | succ e ih =>
    simp only [refGraftEmitHxEdgesModel]
    split_ifs <;> (try simp only [List.length_set]) <;> wr_omega

lemma refGraftEmitHxEdgesModel_succ (edgeU edgeV mapV : List ℕ)
    (e : ℕ) (hxU hxV : List ℕ) :
    refGraftEmitHxEdgesModel edgeU edgeV mapV (e + 1) hxU hxV =
      let r := refGraftEmitHxEdgesModel edgeU edgeV mapV e hxU hxV
      let mu := mapV.getD (edgeU.getD e 0) 0
      let mv := mapV.getD (edgeV.getD e 0) 0
      if 0 < mu ∧ 0 < mv then
        let iu := mu - 1
        let iv := mv - 1
        (r.1 + 2, (r.2.1.set r.1 iu).set (r.1 + 1) iv, (r.2.2.set r.1 iv).set (r.1 + 1) iu)
      else r := rfl

wram_def refGraftEmitHxFromEdges (pEdgeU, pEdgeV, nEdges, pMapV, pHxU, pHxV) {
  nHx := 0
  e := 0
  while e < nEdges {
    u := mem[pEdgeU + e]
    v := mem[pEdgeV + e]
    mu := mem[pMapV + u]
    if 0 < mu {
      mv := mem[pMapV + v]
      if 0 < mv {
        iu := mu - 1
        iv := mv - 1
        mem[pHxU + nHx] := iu
        mem[pHxV + nHx] := iv
        mem[pHxU + nHx + 1] := iv
        mem[pHxV + nHx + 1] := iu
        nHx := nHx + 2
      }
    }
    e := e + 1
  }
  return nHx
}

structure RefGraftEmitHxEdgesIn where
  n : ℕ
  nEdges : ℕ
  edgeU : List ℕ
  edgeV : List ℕ
  mapV : List ℕ
  hxU : List ℕ
  hxV : List ℕ

def refGraftEmitHxFromEdgesSpec (ws : ℕ) : Spec RefGraftEmitHxEdgesIn where
  pre := fun d args =>
    ⨆ (pEdgeU : ℕ) (pEdgeV : ℕ) (pMapV : ℕ) (pHxU : ℕ) (pHxV : ℕ),
      ⌜args = [pEdgeU, pEdgeV, d.nEdges, pMapV, pHxU, pHxV] ∧
        d.nEdges ≤ d.edgeU.length ∧ d.nEdges ≤ d.edgeV.length ∧
        d.mapV.length = d.n ∧
        d.hxU.length = d.hxV.length ∧ 2 * d.nEdges ≤ d.hxU.length ∧
        (∀ e < d.nEdges, d.edgeU.getD e 0 < d.n ∧ d.edgeV.getD e 0 < d.n) ∧
        d.n + d.hxU.length + d.edgeU.length + d.edgeV.length + 32 < 2 ^ ws⌝ *
      Assn.list pEdgeU d.edgeU * Assn.list pEdgeV d.edgeV *
      Assn.list pMapV d.mapV * Assn.list pHxU d.hxU * Assn.list pHxV d.hxV
  post := fun d args outNHx =>
    ⨆ (pEdgeU : ℕ) (pEdgeV : ℕ) (pMapV : ℕ) (pHxU : ℕ) (pHxV : ℕ),
      let r := refGraftEmitHxEdgesModel d.edgeU d.edgeV d.mapV d.nEdges d.hxU d.hxV
      ⌜args = [pEdgeU, pEdgeV, d.nEdges, pMapV, pHxU, pHxV] ∧ outNHx = r.1⌝ *
      Assn.list pEdgeU d.edgeU * Assn.list pEdgeV d.edgeV *
      Assn.list pMapV d.mapV * Assn.list pHxU r.2.1 * Assn.list pHxV r.2.2

private irreducible_def RefGraftEmitHxEdgesInv (d : RefGraftEmitHxEdgesIn)
    (e nHx : ℕ) (hxUCur hxVCur : List ℕ) : Prop :=
  let r := refGraftEmitHxEdgesModel d.edgeU d.edgeV d.mapV e d.hxU d.hxV
  e ≤ d.nEdges ∧ nHx = r.1 ∧ hxUCur = r.2.1 ∧ hxVCur = r.2.2

set_option maxHeartbeats 600000 in
theorem refGraftEmitHxFromEdges_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refGraftEmitHxFromEdges) :
    Meets ws prog f ((refGraftEmitHxFromEdgesSpec ws).withCost fun d _ => 115 * d.nEdges + 30) := by
  sep_enter d with heUL heVL hmapL hhxL hcapHx hedgN hws
  sep_words
  have hpEU_end : 0 < d.edgeU.length → pEdgeU + d.edgeU.length ≤ 2 ^ ws := fun h => by
    have := hwords (List.ne_nil_of_length_pos h); wr_omega
  have hpEV_end : 0 < d.edgeV.length → pEdgeV + d.edgeV.length ≤ 2 ^ ws := fun h => by
    have := hwords_2 (List.ne_nil_of_length_pos h); wr_omega
  have hpMap_end : 0 < d.n → pMapV + d.n ≤ 2 ^ ws := fun h => by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpHxU_end : 0 < d.hxU.length → pHxU + d.hxU.length ≤ 2 ^ ws := fun h => by
    have := hwords_4 (List.ne_nil_of_length_pos h); wr_omega
  have hpHxV_end : 0 < d.hxV.length → pHxV + d.hxV.length ≤ 2 ^ ws := fun h => by
    have := hwords_5 (List.ne_nil_of_length_pos h); wr_omega
  sep_step -- nHx := 0
  sep_step -- e := 0
  sep_while (fun st : ℕ × ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[pEdgeU, pEdgeV, d.nEdges, pMapV, pHxU, pHxV, st.2.1, st.1,
       st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.1,
       st.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2],
      RefGraftEmitHxEdgesInv d st.1 st.2.1 st.2.2.1 st.2.2.2.1,
      115 * (d.nEdges - st.1) + 12,
      [Assn.list pEdgeU d.edgeU, Assn.list pEdgeV d.edgeV, Assn.list pMapV d.mapV,
       Assn.list pHxU st.2.2.1, Assn.list pHxV st.2.2.2.1]⟩ : SInv))
    (fun st => d.nEdges - st.1)
    from (0, 0, d.hxU, d.hxV, 0, 0, 0, 0, 0, 0) with ⟨e, nHx, hxUCur, hxVCur, u0, v0, mu0, mv0, iu0, iv0⟩
  · rw [RefGraftEmitHxEdgesInv_def] at hinv
    rcases hinv with ⟨he_le, hnHx, hhxUCur, hhxVCur⟩
    have he_lt : e < d.nEdges := by wr_omega
    have hprops := refGraftEmitHxEdgesModel_props d.edgeU d.edgeV d.mapV e d.hxU d.hxV
    have hhxU_len : hxUCur.length = d.hxU.length := by rw [hhxUCur, hprops.2.1]
    have hhxV_len : hxVCur.length = d.hxV.length := by rw [hhxVCur, hprops.2.2]
    have hnHx_le : nHx ≤ 2 * e := by rw [hnHx]; exact hprops.1
    wr_set uVal := d.edgeU[e]'(by wr_omega)
    wr_set vVal := d.edgeV[e]'(by wr_omega)
    have hu_get : d.edgeU.getD e 0 = uVal := List.getD_eq_getElem _ _ (by wr_omega)
    have hv_get : d.edgeV.getD e 0 = vVal := List.getD_eq_getElem _ _ (by wr_omega)
    obtain ⟨hu_n, hv_n⟩ := hedgN e he_lt
    have hu_lt : uVal < d.n := by rw [← hu_get]; exact hu_n
    have hv_lt : vVal < d.n := by rw [← hv_get]; exact hv_n
    wr_set muVal := d.mapV[uVal]'(by wr_omega)
    wr_set mvVal := d.mapV[vVal]'(by wr_omega)
    have hmu_get : d.mapV.getD uVal 0 = muVal := List.getD_eq_getElem _ _ (by wr_omega)
    have hmv_get : d.mapV.getD vVal 0 = mvVal := List.getD_eq_getElem _ _ (by wr_omega)
    have hpEU_e : pEdgeU + e < 2 ^ ws := by have := hpEU_end (by wr_omega); wr_omega
    have hpEV_e : pEdgeV + e < 2 ^ ws := by have := hpEV_end (by wr_omega); wr_omega
    have hpMap_u : pMapV + uVal < 2 ^ ws := by have := hpMap_end (by wr_omega); wr_omega
    have hpMap_v : pMapV + vVal < 2 ^ ws := by have := hpMap_end (by wr_omega); wr_omega
    have hpHxU_n1 : pHxU + nHx + 1 < 2 ^ ws := by have := hpHxU_end (by wr_omega); wr_omega
    have hpHxV_n1 : pHxV + nHx + 1 < 2 ^ ws := by have := hpHxV_end (by wr_omega); wr_omega
    sep_step -- u := mem[pEdgeU + e]
    have hu1 : u = uVal := hu; subst hu1
    sep_step -- v := mem[pEdgeV + e]
    have hv1 : v = vVal := hv; subst hv1
    sep_step -- mu := mem[pMapV + u]
    have hmu1 : mu = muVal := hmu; subst hmu1
    sep_step -- if 0 < mu
    · have hmu_pos : 0 < d.mapV.getD uVal 0 := by rw [hmu_get]; exact hcond_1
      sep_step -- seq_assoc
      sep_step -- mv := mem[pMapV + v]
      have hmv1 : mv = mvVal := hmv; subst hmv1
      sep_step -- if 0 < mv
      · have hmv_pos : 0 < d.mapV.getD vVal 0 := by rw [hmv_get]; exact hcond_2
        sep_step -- seq_assoc
        sep_step -- seq_assoc
        sep_step -- seq_assoc
        sep_step -- seq_assoc
        sep_step -- seq_assoc
        sep_step -- seq_assoc
        sep_step -- iu := mu - 1
        sep_step -- iv := mv - 1
        sep_step -- mem[pHxU + nHx] := iu
        sep_step -- mem[pHxV + nHx] := iv
        sep_step -- mem[pHxU + nHx + 1] := iv
        sep_step -- mem[pHxV + nHx + 1] := iu
        sep_step -- nHx := nHx + 2
        have hinv' : RefGraftEmitHxEdgesInv d (e + 1) (nHx + 2)
            ((hxUCur.set nHx (muVal - 1)).set (nHx + 1) (mvVal - 1))
            ((hxVCur.set nHx (mvVal - 1)).set (nHx + 1) (muVal - 1)) := by
          rw [RefGraftEmitHxEdgesInv_def, refGraftEmitHxEdgesModel_succ]; dsimp only
          rw [hu_get, hv_get, ← hnHx, ← hhxUCur, ← hhxVCur,
            ite_eq_left_iff.mpr fun h => absurd ⟨hmu_pos, hmv_pos⟩ h, hmu_get, hmv_get]
          exact ⟨by wr_omega, rfl, rfl, rfl⟩
        sep_step -- e := e + 1
      · have hmv_np : ¬ 0 < d.mapV.getD vVal 0 := by rw [hmv_get]; wr_omega
        sep_step -- skip
        have hinv' : RefGraftEmitHxEdgesInv d (e + 1) nHx hxUCur hxVCur := by
          rw [RefGraftEmitHxEdgesInv_def, refGraftEmitHxEdgesModel_succ]; dsimp only
          rw [hu_get, hv_get, ite_eq_right_iff.mpr fun h => absurd h.2 hmv_np]
          exact ⟨by wr_omega, hnHx, hhxUCur, hhxVCur⟩
        sep_step -- e := e + 1
    · have hmu_np : ¬ 0 < d.mapV.getD uVal 0 := by rw [hmu_get]; wr_omega
      sep_step -- skip
      have hinv' : RefGraftEmitHxEdgesInv d (e + 1) nHx hxUCur hxVCur := by
        rw [RefGraftEmitHxEdgesInv_def, refGraftEmitHxEdgesModel_succ]; dsimp only
        rw [hu_get, hv_get, ite_eq_right_iff.mpr fun h => absurd h.1 hmu_np]
        exact ⟨by wr_omega, hnHx, hhxUCur, hhxVCur⟩
      sep_step -- e := e + 1
  · rw [RefGraftEmitHxEdgesInv_def] at hinv
    rcases hinv with ⟨he_le, hnHx, hhxUCur, hhxVCur⟩
    have he_eq : e = d.nEdges := by wr_omega
    subst he_eq; subst hnHx; subst hhxUCur; subst hhxVCur
    sep_step -- return nHx
  · rw [RefGraftEmitHxEdgesInv_def]; exact ⟨Nat.zero_le _, rfl, rfl, rfl⟩

end RefGraftEmitHxFromEdges

/-! ## Section 3: Sorted Two-Pointer Intersection (`refGraftSortedInter`) -/

section RefGraftSortedInter

/-- Pure recursive intersection of two strictly increasing lists. -/
def refGraftSortedInterList : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs =>
    if a = b then a :: refGraftSortedInterList as bs
    else if a < b then refGraftSortedInterList as (b :: bs)
    else refGraftSortedInterList (a :: as) bs

lemma refGraftSortedInterList_len_le : ∀ as bs : List ℕ,
    (refGraftSortedInterList as bs).length ≤ as.length ∧
    (refGraftSortedInterList as bs).length ≤ bs.length
  | [], _ => by simp [refGraftSortedInterList]
  | _ :: _, [] => by simp [refGraftSortedInterList]
  | a :: as, b :: bs => by
    simp only [refGraftSortedInterList]
    split_ifs
    · have ih := refGraftSortedInterList_len_le as bs; simp only [List.length_cons]; wr_omega
    · have ih := refGraftSortedInterList_len_le as (b :: bs); simp only [List.length_cons] at ih ⊢; wr_omega
    · have ih := refGraftSortedInterList_len_le (a :: as) bs; simp only [List.length_cons] at ih ⊢; wr_omega

lemma refGraftSortedInterList_mem_of_strict : ∀ {as bs : List ℕ},
    as.Pairwise (· < ·) → bs.Pairwise (· < ·) →
    ∀ x, x ∈ refGraftSortedInterList as bs ↔ x ∈ as ∧ x ∈ bs
  | [], _, _, _, x => by simp [refGraftSortedInterList]
  | _ :: _, [], _, _, x => by simp [refGraftSortedInterList]
  | a :: as, b :: bs, ha, hb, x => by
    obtain ⟨ha_lt, ha_pw⟩ := List.pairwise_cons.mp ha
    obtain ⟨hb_lt, hb_pw⟩ := List.pairwise_cons.mp hb
    simp only [refGraftSortedInterList]
    split_ifs with heq hlt
    · rw [heq]
      simp only [List.mem_cons, refGraftSortedInterList_mem_of_strict ha_pw hb_pw]
      constructor
      · rintro (rfl | ⟨h1, h2⟩); · exact ⟨Or.inl rfl, Or.inl rfl⟩
        · exact ⟨Or.inr h1, Or.inr h2⟩
      · rintro ⟨hx1 | h1, hx2 | h2⟩
        · exact Or.inl hx1
        · exact Or.inl hx1
        · exact Or.inl hx2
        · exact Or.inr ⟨h1, h2⟩
    · rw [refGraftSortedInterList_mem_of_strict ha_pw hb]
      simp only [List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, rfl | h2⟩
        · wr_omega
        · exact absurd (hb_lt _ h2) (by wr_omega)
        · exact ⟨h1, Or.inl rfl⟩
        · exact ⟨h1, Or.inr h2⟩
    · rw [refGraftSortedInterList_mem_of_strict ha hb_pw]
      simp only [List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inr h2⟩
      · rintro ⟨rfl | h1, rfl | h2⟩
        · wr_omega
        · exact ⟨Or.inl rfl, h2⟩
        · exact absurd (ha_lt _ h1) (by wr_omega)
        · exact ⟨Or.inr h1, h2⟩

wram_def refGraftSortedInter (pa, la, pb, lb, pOut) {
  i := 0
  j := 0
  out := 0
  while i < la {
    if j < lb {
      va := mem[pa + i]
      vb := mem[pb + j]
      if va == vb {
        mem[pOut + out] := va
        out := out + 1
        i := i + 1
        j := j + 1
      } else {
        if va < vb {
          i := i + 1
        } else {
          j := j + 1
        }
      }
    } else {
      i := la
    }
  }
  return out
}

structure RefGraftSortedInterIn where
  as : List ℕ
  bs : List ℕ
  outBuf : List ℕ

def refGraftSortedInterSpec (ws : ℕ) : Spec RefGraftSortedInterIn where
  pre := fun d args =>
    ⨆ (pa : ℕ) (pb : ℕ) (pOut : ℕ),
      ⌜args = [pa, d.as.length, pb, d.bs.length, pOut] ∧
        d.as.length ≤ d.outBuf.length ∧
        d.as.length + d.bs.length + d.outBuf.length + 32 < 2 ^ ws⌝ *
      Assn.list pa d.as * Assn.list pb d.bs * Assn.list pOut d.outBuf
  post := fun d args outLen =>
    ⨆ (pa : ℕ) (pb : ℕ) (pOut : ℕ) (outFinal : List ℕ),
      let res := refGraftSortedInterList d.as d.bs
      ⌜args = [pa, d.as.length, pb, d.bs.length, pOut] ∧
        outLen = res.length ∧ outFinal.length = d.outBuf.length ∧
        outFinal.take res.length = res⌝ *
      Assn.list pa d.as * Assn.list pb d.bs * Assn.list pOut outFinal

private irreducible_def RefGraftSortedInterInv (d : RefGraftSortedInterIn)
    (i j out : ℕ) (outCur : List ℕ) : Prop :=
  i ≤ d.as.length ∧ j ≤ d.bs.length ∧ outCur.length = d.outBuf.length ∧
  out ≤ i ∧ out ≤ j ∧
  outCur.take out ++ refGraftSortedInterList (d.as.drop i) (d.bs.drop j) =
    refGraftSortedInterList d.as d.bs

private lemma take_set_append_one {xs : List ℕ} {k v : ℕ} (hk : k < xs.length) :
    (xs.set k v).take (k + 1) = xs.take k ++ [v] := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_set]; wr_omega
  · intro m hm1 hm2
    rw [List.getElem_take, List.getElem_set]
    by_cases hmk : m = k
    · subst hmk; rw [List.getElem_append_right (by simp)]; simp
    · have hmlt : m < k := by simp [List.length_take, List.length_set] at hm1; wr_omega
      simp only [Ne.symm hmk, ↓reduceIte]
      rw [List.getElem_append_left (by simp; wr_omega), List.getElem_take]

set_option maxHeartbeats 600000 in
theorem refGraftSortedInter_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refGraftSortedInter) :
    Meets ws prog f ((refGraftSortedInterSpec ws).withCost fun d _ => 90 * (d.as.length + d.bs.length) + 40) := by
  sep_enter d with hout_cap hws
  sep_words
  have hpa_end : 0 < d.as.length → pa + d.as.length ≤ 2 ^ ws := fun h => by
    have := hwords (List.ne_nil_of_length_pos h); wr_omega
  have hpb_end : 0 < d.bs.length → pb + d.bs.length ≤ 2 ^ ws := fun h => by
    have := hwords_2 (List.ne_nil_of_length_pos h); wr_omega
  have hpO_end : 0 < d.outBuf.length → pOut + d.outBuf.length ≤ 2 ^ ws := fun h => by
    have := hwords_3 (List.ne_nil_of_length_pos h); wr_omega
  sep_step -- i := 0
  sep_step -- j := 0
  sep_step -- out := 0
  sep_while (fun st : ℕ × ℕ × ℕ × List ℕ × ℕ × ℕ =>
    (⟨[pa, d.as.length, pb, d.bs.length, pOut, st.1, st.2.1, st.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2],
      RefGraftSortedInterInv d st.1 st.2.1 st.2.2.1 st.2.2.2.1,
      90 * ((d.as.length - st.1) + (d.bs.length - st.2.1)) + 12,
      [Assn.list pa d.as, Assn.list pb d.bs, Assn.list pOut st.2.2.2.1]⟩ : SInv))
    (fun st => (d.as.length - st.1) + (d.bs.length - st.2.1))
    from (0, 0, 0, d.outBuf, 0, 0) with ⟨i, j, out, outCur, va0, vb0⟩
  · rw [RefGraftSortedInterInv_def] at hinv
    rcases hinv with ⟨hi_le, hj_le, hout_len, hout_i, hout_j, hacc⟩
    have hi_lt : i < d.as.length := by wr_omega
    sep_step -- if j < lb
    · have hj_lt : j < d.bs.length := hcond_1
      wr_set vaVal := d.as[i]'hi_lt
      wr_set vbVal := d.bs[j]'hj_lt
      have hdropA : d.as.drop i = vaVal :: d.as.drop (i + 1) := List.drop_eq_getElem_cons hi_lt
      have hdropB : d.bs.drop j = vbVal :: d.bs.drop (j + 1) := List.drop_eq_getElem_cons hj_lt
      have hpa_i : pa + i < 2 ^ ws := by have := hpa_end (by wr_omega); wr_omega
      have hpb_j : pb + j < 2 ^ ws := by have := hpb_end (by wr_omega); wr_omega
      have hpO_o : pOut + out < 2 ^ ws := by have := hpO_end (by wr_omega); wr_omega
      sep_step -- va := mem[pa + i]
      have hva1 : va = vaVal := hva; subst hva1
      sep_step -- vb := mem[pb + j]
      have hvb1 : vb = vbVal := hvb; subst hvb1
      sep_step -- if va == vb
      · have heq : vaVal = vbVal := hcond_2
        sep_step -- mem[pOut + out] := va
        sep_step -- out := out + 1
        sep_step -- i := i + 1
        have hinv' : RefGraftSortedInterInv d (i + 1) (j + 1) (out + 1) (outCur.set out vaVal) := by
          rw [RefGraftSortedInterInv_def]
          refine ⟨by wr_omega, by wr_omega, by simp [hout_len], by wr_omega, by wr_omega, ?_⟩
          rw [take_set_append_one (by wr_omega), List.append_assoc, List.singleton_append]
          rw [hdropA, hdropB, refGraftSortedInterList, ite_eq_left_iff.mpr fun h => absurd heq h] at hacc
          exact hacc
        sep_step -- j := j + 1
      · have hne : vaVal ≠ vbVal := hcond_2
        sep_step -- if va < vb
        · have hlt : vaVal < vbVal := hcond_3
          have hinv' : RefGraftSortedInterInv d (i + 1) j out outCur := by
            rw [RefGraftSortedInterInv_def]
            refine ⟨by wr_omega, by wr_omega, hout_len, by wr_omega, by wr_omega, ?_⟩
            rw [hdropA, hdropB, refGraftSortedInterList,
              ite_eq_right_iff.mpr fun h => absurd h hne,
              ite_eq_left_iff.mpr fun h => absurd hlt h, ← hdropB] at hacc
            exact hacc
          sep_step -- i := i + 1
        · have hgt : ¬ vaVal < vbVal := by wr_omega
          have hinv' : RefGraftSortedInterInv d i (j + 1) out outCur := by
            rw [RefGraftSortedInterInv_def]
            refine ⟨by wr_omega, by wr_omega, hout_len, by wr_omega, by wr_omega, ?_⟩
            rw [hdropA, hdropB, refGraftSortedInterList,
              ite_eq_right_iff.mpr fun h => absurd h hne,
              ite_eq_right_iff.mpr fun h => absurd h hgt, ← hdropA] at hacc
            exact hacc
          sep_step -- j := j + 1
    · have hj_eq : j = d.bs.length := by wr_omega
      have hinv' : RefGraftSortedInterInv d d.as.length j out outCur := by
        rw [RefGraftSortedInterInv_def]
        refine ⟨le_rfl, hj_le, hout_len, by wr_omega, hout_j, ?_⟩
        rw [hj_eq, List.drop_length] at hacc ⊢
        cases hda : d.as.drop i <;> rw [hda] at hacc <;> simp [refGraftSortedInterList] at hacc ⊢ <;> exact hacc
      sep_step -- i := la
  · rw [RefGraftSortedInterInv_def] at hinv
    rcases hinv with ⟨hi_le, hj_le, hout_len, hout_i, hout_j, hacc⟩
    have hi_eq : i = d.as.length := by wr_omega
    rw [hi_eq, List.drop_length] at hacc
    simp only [refGraftSortedInterList, List.append_nil] at hacc
    have hout_eq : out = (refGraftSortedInterList d.as d.bs).length := by
      have h1 := congrArg List.length hacc
      rw [List.length_take, hout_len, Nat.min_eq_left (by wr_omega)] at h1
      exact h1
    have hout_take : outCur.take (refGraftSortedInterList d.as d.bs).length =
        refGraftSortedInterList d.as d.bs := by rw [← hout_eq]; exact hacc
    sep_step -- return out

end RefGraftSortedInter

/-! ## Section 4: Emitting Blockage Adhesion `H - X` Edges (`refGraftEmitBlkAdh`, `refGraftAddBlkEdges`) -/

section RefGraftAddBlkEdges

def refGraftEmitBlkAdhModel (adhBuf mapV : List ℕ) (blkNode : ℕ) :
    ℕ → ℕ → List ℕ → List ℕ → ℕ × List ℕ × List ℕ
  | 0, nHx, hxU, hxV => (nHx, hxU, hxV)
  | j + 1, nHx, hxU, hxV =>
    let r := refGraftEmitBlkAdhModel adhBuf mapV blkNode j nHx hxU hxV
    let m := mapV.getD (adhBuf.getD j 0) 0
    if 0 < m then
      let iv := m - 1
      (r.1 + 2, (r.2.1.set r.1 blkNode).set (r.1 + 1) iv,
                (r.2.2.set r.1 iv).set (r.1 + 1) blkNode)
    else r

lemma refGraftEmitBlkAdhModel_props (adhBuf mapV : List ℕ) (blkNode j nHx : ℕ) (hxU hxV : List ℕ) :
    let r := refGraftEmitBlkAdhModel adhBuf mapV blkNode j nHx hxU hxV
    r.1 ≤ nHx + 2 * j ∧ nHx ≤ r.1 ∧ r.2.1.length = hxU.length ∧ r.2.2.length = hxV.length := by
  induction j with
  | zero => exact ⟨by simp [refGraftEmitBlkAdhModel], le_rfl, rfl, rfl⟩
  | succ j ih =>
    simp only [refGraftEmitBlkAdhModel]
    split_ifs <;> (try simp only [List.length_set]) <;> wr_omega

lemma refGraftEmitBlkAdhModel_succ (adhBuf mapV : List ℕ) (blkNode j nHx : ℕ) (hxU hxV : List ℕ) :
    refGraftEmitBlkAdhModel adhBuf mapV blkNode (j + 1) nHx hxU hxV =
      let r := refGraftEmitBlkAdhModel adhBuf mapV blkNode j nHx hxU hxV
      let m := mapV.getD (adhBuf.getD j 0) 0
      if 0 < m then
        let iv := m - 1
        (r.1 + 2, (r.2.1.set r.1 blkNode).set (r.1 + 1) iv,
                  (r.2.2.set r.1 iv).set (r.1 + 1) blkNode)
      else r := rfl

wram_def refGraftEmitBlkAdh (pAdh, len, pMapV, pHxU, pHxV, blkNode, nHx0) {
  nHx := nHx0
  j := 0
  while j < len {
    v := mem[pAdh + j]
    m := mem[pMapV + v]
    if 0 < m {
      iv := m - 1
      mem[pHxU + nHx] := blkNode
      mem[pHxV + nHx] := iv
      mem[pHxU + nHx + 1] := iv
      mem[pHxV + nHx + 1] := blkNode
      nHx := nHx + 2
    }
    j := j + 1
  }
  return nHx
}

structure RefGraftEmitBlkAdhIn where
  n : ℕ
  len : ℕ
  blkNode : ℕ
  nHx0 : ℕ
  adhBuf : List ℕ
  mapV : List ℕ
  hxU : List ℕ
  hxV : List ℕ

def refGraftEmitBlkAdhSpec (ws : ℕ) : Spec RefGraftEmitBlkAdhIn where
  pre := fun d args =>
    ⨆ (pAdh : ℕ) (pMapV : ℕ) (pHxU : ℕ) (pHxV : ℕ),
      ⌜args = [pAdh, d.len, pMapV, pHxU, pHxV, d.blkNode, d.nHx0] ∧
        d.len ≤ d.adhBuf.length ∧ d.mapV.length = d.n ∧
        d.hxU.length = d.hxV.length ∧ d.nHx0 + 2 * d.len ≤ d.hxU.length ∧
        (∀ j < d.len, d.adhBuf.getD j 0 < d.n) ∧
        d.n + d.hxU.length + d.adhBuf.length + d.blkNode + 32 < 2 ^ ws⌝ *
      Assn.list pAdh d.adhBuf * Assn.list pMapV d.mapV *
      Assn.list pHxU d.hxU * Assn.list pHxV d.hxV
  post := fun d args outNHx =>
    ⨆ (pAdh : ℕ) (pMapV : ℕ) (pHxU : ℕ) (pHxV : ℕ),
      let r := refGraftEmitBlkAdhModel d.adhBuf d.mapV d.blkNode d.len d.nHx0 d.hxU d.hxV
      ⌜args = [pAdh, d.len, pMapV, pHxU, pHxV, d.blkNode, d.nHx0] ∧ outNHx = r.1⌝ *
      Assn.list pAdh d.adhBuf * Assn.list pMapV d.mapV *
      Assn.list pHxU r.2.1 * Assn.list pHxV r.2.2

private irreducible_def RefGraftEmitBlkAdhInv (d : RefGraftEmitBlkAdhIn)
    (j nHx : ℕ) (hxUCur hxVCur : List ℕ) : Prop :=
  let r := refGraftEmitBlkAdhModel d.adhBuf d.mapV d.blkNode j d.nHx0 d.hxU d.hxV
  j ≤ d.len ∧ nHx = r.1 ∧ hxUCur = r.2.1 ∧ hxVCur = r.2.2

set_option maxHeartbeats 500000 in
theorem refGraftEmitBlkAdh_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refGraftEmitBlkAdh) :
    Meets ws prog f ((refGraftEmitBlkAdhSpec ws).withCost fun d _ => 100 * d.len + 30) := by
  sep_enter d with hlenL hmapL hhxL hcapHx hadhN hws
  sep_words
  have hpA_end : 0 < d.adhBuf.length → pAdh + d.adhBuf.length ≤ 2 ^ ws := fun h => by
    have := hwords (List.ne_nil_of_length_pos h); wr_omega
  have hpM_end : 0 < d.n → pMapV + d.n ≤ 2 ^ ws := fun h => by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpU_end : 0 < d.hxU.length → pHxU + d.hxU.length ≤ 2 ^ ws := fun h => by
    have := hwords_3 (List.ne_nil_of_length_pos h); wr_omega
  have hpV_end : 0 < d.hxV.length → pHxV + d.hxV.length ≤ 2 ^ ws := fun h => by
    have := hwords_4 (List.ne_nil_of_length_pos h); wr_omega
  sep_step -- nHx := nHx0
  sep_step -- j := 0
  sep_while (fun st : ℕ × ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ =>
    (⟨[pAdh, d.len, pMapV, pHxU, pHxV, d.blkNode, d.nHx0, st.2.1, st.1,
       st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2],
      RefGraftEmitBlkAdhInv d st.1 st.2.1 st.2.2.1 st.2.2.2.1,
      100 * (d.len - st.1) + 12,
      [Assn.list pAdh d.adhBuf, Assn.list pMapV d.mapV,
       Assn.list pHxU st.2.2.1, Assn.list pHxV st.2.2.2.1]⟩ : SInv))
    (fun st => d.len - st.1)
    from (0, d.nHx0, d.hxU, d.hxV, 0, 0, 0) with ⟨j, nHx, hxUCur, hxVCur, v0, m0, iv0⟩
  · rw [RefGraftEmitBlkAdhInv_def] at hinv
    rcases hinv with ⟨hj_le, hnHx, hhxUCur, hhxVCur⟩
    have hj_lt : j < d.len := by wr_omega
    have hprops := refGraftEmitBlkAdhModel_props d.adhBuf d.mapV d.blkNode j d.nHx0 d.hxU d.hxV
    have hhxU_len : hxUCur.length = d.hxU.length := by rw [hhxUCur, hprops.2.2.1]
    have hhxV_len : hxVCur.length = d.hxV.length := by rw [hhxVCur, hprops.2.2.2]
    have hnHx_le : nHx ≤ d.nHx0 + 2 * j := by rw [hnHx]; exact hprops.1
    wr_set vVal := d.adhBuf[j]'(by wr_omega)
    have hv_get : d.adhBuf.getD j 0 = vVal := List.getD_eq_getElem _ _ (by wr_omega)
    have hv_lt : vVal < d.n := by rw [← hv_get]; exact hadhN j hj_lt
    wr_set mVal := d.mapV[vVal]'(by wr_omega)
    have hm_get : d.mapV.getD vVal 0 = mVal := List.getD_eq_getElem _ _ (by wr_omega)
    have hpA_j : pAdh + j < 2 ^ ws := by have := hpA_end (by wr_omega); wr_omega
    have hpM_v : pMapV + vVal < 2 ^ ws := by have := hpM_end (by wr_omega); wr_omega
    have hpU_n1 : pHxU + nHx + 1 < 2 ^ ws := by have := hpU_end (by wr_omega); wr_omega
    have hpV_n1 : pHxV + nHx + 1 < 2 ^ ws := by have := hpV_end (by wr_omega); wr_omega
    sep_step -- v := mem[pAdh + j]
    have hv1 : v = vVal := hv; subst hv1
    sep_step -- m := mem[pMapV + v]
    have hm1 : m = mVal := hm; subst hm1
    sep_step -- if 0 < m
    · have hm_pos : 0 < d.mapV.getD vVal 0 := by rw [hm_get]; exact hcond_1
      sep_step -- seq_assoc
      sep_step -- seq_assoc
      sep_step -- seq_assoc
      sep_step -- seq_assoc
      sep_step -- seq_assoc
      sep_step -- iv := m - 1
      sep_step -- mem[pHxU + nHx] := blkNode
      sep_step -- mem[pHxV + nHx] := iv
      sep_step -- mem[pHxU + nHx + 1] := iv
      sep_step -- mem[pHxV + nHx + 1] := blkNode
      sep_step -- nHx := nHx + 2
      have hinv' : RefGraftEmitBlkAdhInv d (j + 1) (nHx + 2)
          ((hxUCur.set nHx d.blkNode).set (nHx + 1) (mVal - 1))
          ((hxVCur.set nHx (mVal - 1)).set (nHx + 1) d.blkNode) := by
        rw [RefGraftEmitBlkAdhInv_def, refGraftEmitBlkAdhModel_succ]; dsimp only
        rw [hv_get, ← hnHx, ← hhxUCur, ← hhxVCur,
          ite_eq_left_iff.mpr fun h => absurd hm_pos h, hm_get]
        exact ⟨by wr_omega, rfl, rfl, rfl⟩
      sep_step -- j := j + 1
    · have hm_np : ¬ 0 < d.mapV.getD vVal 0 := by rw [hm_get]; wr_omega
      sep_step -- skip
      have hinv' : RefGraftEmitBlkAdhInv d (j + 1) nHx hxUCur hxVCur := by
        rw [RefGraftEmitBlkAdhInv_def, refGraftEmitBlkAdhModel_succ]; dsimp only
        rw [hv_get, ite_eq_right_iff.mpr fun h => absurd h hm_np]
        exact ⟨by wr_omega, hnHx, hhxUCur, hhxVCur⟩
      sep_step -- j := j + 1
  · rw [RefGraftEmitBlkAdhInv_def] at hinv
    rcases hinv with ⟨hj_le, hnHx, hhxUCur, hhxVCur⟩
    have hj_eq : j = d.len := by wr_omega
    subst hj_eq; subst hnHx; subst hhxUCur; subst hhxVCur
    sep_step -- return nHx
  · rw [RefGraftEmitBlkAdhInv_def]; exact ⟨Nat.zero_le _, rfl, rfl, rfl⟩

/-- Outer model: for `bIdx = 0 .. k - 1`, tags `inBlk[blk[bIdx]] := bIdx + 1` and emits
adhesion `H - X` edges from `refGraftSortedInterList (bag b) (bag (par b))`. -/
def refGraftAddBlkEdgesModel (B numV : ℕ) (blkL parL blL bagFlat mapV : List ℕ) :
    ℕ → ℕ → List ℕ → List ℕ → List ℕ → ℕ × List ℕ × List ℕ × List ℕ
  | 0, nHx, inBlk, hxU, hxV => (nHx, inBlk, hxU, hxV)
  | k + 1, nHx, inBlk, hxU, hxV =>
    let r := refGraftAddBlkEdgesModel B numV blkL parL blL bagFlat mapV k nHx inBlk hxU hxV
    let b := blkL.getD k 0
    let p := parL.getD b 0
    let bagB := (flatRow bagFlat B b).take (blL.getD b 0)
    let bagP := (flatRow bagFlat B p).take (blL.getD p 0)
    let adh := refGraftSortedInterList bagB bagP
    let r2 := refGraftEmitBlkAdhModel adh mapV (numV + k) adh.length r.1 r.2.2.1 r.2.2.2
    (r2.1, r.2.1.set b (k + 1), r2.2.1, r2.2.2)

lemma refGraftEmitBlkAdhModel_take_eq (adhBuf mapV : List ℕ) (blkNode : ℕ) :
    ∀ j len (_hj : j ≤ len) (_hlen : len ≤ adhBuf.length) (nHx : ℕ) (hxU hxV : List ℕ),
      refGraftEmitBlkAdhModel adhBuf mapV blkNode j nHx hxU hxV =
      refGraftEmitBlkAdhModel (adhBuf.take len) mapV blkNode j nHx hxU hxV
  | 0, _, _, _, _, _, _ => rfl
  | j + 1, len, hj, hlen, nHx, hxU, hxV => by
    simp only [refGraftEmitBlkAdhModel]
    rw [refGraftEmitBlkAdhModel_take_eq adhBuf mapV blkNode j len (by wr_omega) hlen nHx hxU hxV]
    have hget : adhBuf.getD j 0 = (adhBuf.take len).getD j 0 := by
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by simp; wr_omega),
        List.getElem_take]
    rw [hget]

lemma refGraftAddBlkEdgesModel_props (B numV : ℕ) (blkL parL blL bagFlat mapV : List ℕ)
    (hbl : ∀ i < blkL.length, blL.getD (blkL.getD i 0) 0 ≤ B)
    (k : ℕ) (hk : k ≤ blkL.length) (nHx0 : ℕ) (inBlk hxU hxV : List ℕ) :
    let r := refGraftAddBlkEdgesModel B numV blkL parL blL bagFlat mapV k nHx0 inBlk hxU hxV
    r.1 ≤ nHx0 + 2 * k * B ∧ r.2.1.length = inBlk.length ∧
    r.2.2.1.length = hxU.length ∧ r.2.2.2.length = hxV.length := by
  induction k with
  | zero => exact ⟨by simp [refGraftAddBlkEdgesModel], rfl, rfl, rfl⟩
  | succ k ih =>
    have ih' := ih (by wr_omega)
    simp only [refGraftAddBlkEdgesModel]
    wr_set r := refGraftAddBlkEdgesModel B numV blkL parL blL bagFlat mapV k nHx0 inBlk hxU hxV
    wr_set b := blkL.getD k 0
    wr_set p := parL.getD b 0
    wr_set bagB := (flatRow bagFlat B b).take (blL.getD b 0)
    wr_set bagP := (flatRow bagFlat B p).take (blL.getD p 0)
    wr_set adh := refGraftSortedInterList bagB bagP
    have hp := refGraftEmitBlkAdhModel_props adh mapV (numV + k) adh.length r.1 r.2.2.1 r.2.2.2
    have hadh_le : adh.length ≤ B :=
      le_trans (refGraftSortedInterList_len_le bagB bagP).1
        (le_trans (List.length_take_le _ _) (hbl k (by wr_omega)))
    refine ⟨?_, by simp [ih'.2.1], by rw [hp.2.2.1, ih'.2.2.1], by rw [hp.2.2.2, ih'.2.2.2]⟩
    have hmul : 2 * (k + 1) * B = 2 * k * B + 2 * B := by ring
    wr_omega

wram_def refGraftAddBlkEdges (interP emitP : ℕ)
    (pBlk, nBlk, pPar, pBagLen, pBag, pInBlk, pMapV, pHxU, pHxV, pTmp, B, numV, nHx0) {
  nHx := nHx0
  k := 0
  while k < nBlk {
    b := mem[pBlk + k]
    mem[pInBlk + b] := k + 1
    p := mem[pPar + b]
    lb := mem[pBagLen + b]
    lp := mem[pBagLen + p]
    len := interP(pBag + b * B, lb, pBag + p * B, lp, pTmp)
    nHx := emitP(pTmp, len, pMapV, pHxU, pHxV, numV + k, nHx)
    k := k + 1
  }
  return nHx
}

structure RefGraftAddBlkEdgesIn where
  cap : ℕ
  n : ℕ
  B : ℕ
  numV : ℕ
  nHx0 : ℕ
  blkL : List ℕ
  parL : List ℕ
  blL : List ℕ
  bagFlat : List ℕ
  inBlk : List ℕ
  mapV : List ℕ
  hxU : List ℕ
  hxV : List ℕ
  tmpBuf : List ℕ

def refGraftAddBlkEdgesSpec (ws : ℕ) : Spec RefGraftAddBlkEdgesIn where
  pre := fun d args =>
    ⨆ (pBlk : ℕ) (pPar : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pInBlk : ℕ)
      (pMapV : ℕ) (pHxU : ℕ) (pHxV : ℕ) (pTmp : ℕ),
      ⌜args = [pBlk, d.blkL.length, pPar, pBagLen, pBag, pInBlk, pMapV, pHxU, pHxV, pTmp, d.B, d.numV, d.nHx0] ∧
        1 ≤ d.B ∧ d.parL.length = d.cap ∧ d.blL.length = d.cap ∧
        d.bagFlat.length = d.cap * d.B ∧ d.inBlk.length = d.cap ∧ d.mapV.length = d.n ∧
        d.hxU.length = d.hxV.length ∧ d.nHx0 + 2 * d.blkL.length * d.B ≤ d.hxU.length ∧
        d.tmpBuf.length = d.B ∧
        (∀ k < d.blkL.length,
          let b := d.blkL.getD k 0
          let p := d.parL.getD b 0
          b < d.cap ∧ p < d.cap ∧ b ≠ p ∧
          d.blL.getD b 0 ≤ d.B ∧ d.blL.getD p 0 ≤ d.B ∧
          (∀ j < d.blL.getD b 0, (flatRow d.bagFlat d.B b).getD j 0 < d.n) ∧
          ((flatRow d.bagFlat d.B b).take (d.blL.getD b 0)).Pairwise (· < ·) ∧
          ((flatRow d.bagFlat d.B p).take (d.blL.getD p 0)).Pairwise (· < ·)) ∧
        d.cap * d.B + d.n + d.hxU.length + d.numV + d.blkL.length + 3 * d.B + 32 < 2 ^ ws⌝ *
      Assn.list pBlk d.blkL * Assn.list pPar d.parL * Assn.list pBagLen d.blL *
      Assn.list pBag d.bagFlat * Assn.list pInBlk d.inBlk * Assn.list pMapV d.mapV *
      Assn.list pHxU d.hxU * Assn.list pHxV d.hxV * Assn.list pTmp d.tmpBuf
  post := fun d args outNHx =>
    ⨆ (pBlk : ℕ) (pPar : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pInBlk : ℕ)
      (pMapV : ℕ) (pHxU : ℕ) (pHxV : ℕ) (pTmp : ℕ) (tmpFinal : List ℕ),
      let r := refGraftAddBlkEdgesModel d.B d.numV d.blkL d.parL d.blL d.bagFlat d.mapV
        d.blkL.length d.nHx0 d.inBlk d.hxU d.hxV
      ⌜args = [pBlk, d.blkL.length, pPar, pBagLen, pBag, pInBlk, pMapV, pHxU, pHxV, pTmp, d.B, d.numV, d.nHx0] ∧
        outNHx = r.1 ∧ tmpFinal.length = d.B⌝ *
      Assn.list pBlk d.blkL * Assn.list pPar d.parL * Assn.list pBagLen d.blL *
      Assn.list pBag d.bagFlat * Assn.list pInBlk r.2.1 * Assn.list pMapV d.mapV *
      Assn.list pHxU r.2.2.1 * Assn.list pHxV r.2.2.2 * Assn.list pTmp tmpFinal

private lemma assn_flat_split_two_ne (p : ℕ) {xs : List ℕ} {cap stride a b : ℕ}
    (hlen : xs.length = cap * stride) (ha : a < cap) (hb : b < cap) (hne : a ≠ b) :
    ∃ F : Assn,
      Assn.list p xs =
        F * Assn.list (p + a * stride) (flatRow xs stride a) *
        Assn.list (p + b * stride) (flatRow xs stride b) := by
  rcases lt_or_gt_of_ne hne with hab | hba
  · refine ⟨Assn.list p (xs.take (a * stride)) *
      Assn.list (p + (a + 1) * stride) ((xs.drop ((a + 1) * stride)).take ((b - (a + 1)) * stride)) *
      Assn.list (p + (b + 1) * stride) (xs.drop ((b + 1) * stride)), ?_⟩
    rw [assn_flat_split_two_lt p hlen hab hb]; ac_rfl
  · refine ⟨Assn.list p (xs.take (b * stride)) *
      Assn.list (p + (b + 1) * stride) ((xs.drop ((b + 1) * stride)).take ((a - (b + 1)) * stride)) *
      Assn.list (p + (a + 1) * stride) (xs.drop ((a + 1) * stride)), ?_⟩
    rw [assn_flat_split_two_lt p hlen hba ha]; ac_rfl

private lemma assn_row_take_drop (p : ℕ) (row : List ℕ) (k : ℕ) (hk : k ≤ row.length) :
    Assn.list p row = Assn.list p (row.take k) * Assn.list (p + k) (row.drop k) := by
  conv_lhs => rw [← List.take_append_drop k row]
  rw [Assn.list_append, List.length_take, Nat.min_eq_left hk]

private irreducible_def RefGraftAddBlkInv (d : RefGraftAddBlkEdgesIn)
    (k nHx : ℕ) (inBlkCur hxUCur hxVCur tmpCur : List ℕ) : Prop :=
  let r := refGraftAddBlkEdgesModel d.B d.numV d.blkL d.parL d.blL d.bagFlat d.mapV
    k d.nHx0 d.inBlk d.hxU d.hxV
  k ≤ d.blkL.length ∧ nHx = r.1 ∧ inBlkCur = r.2.1 ∧ hxUCur = r.2.2.1 ∧ hxVCur = r.2.2.2 ∧
  tmpCur.length = d.B

set_option maxHeartbeats 800000 in
theorem refGraftAddBlkEdges_meets {ws : ℕ} {prog : Program} {f interP emitP : ℕ}
    (hp : prog.procs[f]? = some (refGraftAddBlkEdges interP emitP))
    (hinter : Meets ws prog interP ((refGraftSortedInterSpec ws).withCost fun d _ => 90 * (d.as.length + d.bs.length) + 40))
    (hemit : Meets ws prog emitP ((refGraftEmitBlkAdhSpec ws).withCost fun d _ => 100 * d.len + 30)) :
    Meets ws prog f ((refGraftAddBlkEdgesSpec ws).withCost fun d _ =>
      d.blkL.length * (280 * d.B + 150) + 30) := by
  sep_enter d with hB hparL hblL hbagL hinBL hmapL hhxL hcapHx htmpL hblks hws
  sep_words
  wr_set nBlk := d.blkL.length
  wr_set stepC := 280 * d.B + 150 with hstepC_def
  have hcap_le_capB : d.cap ≤ d.cap * d.B := Nat.le_mul_of_pos_right d.cap (by wr_omega)
  have hpBlk_end : 0 < nBlk → pBlk + nBlk ≤ 2 ^ ws := fun h => by
    have := hwords (List.ne_nil_of_length_pos h); wr_omega
  have hpPar_end : 0 < d.cap → pPar + d.cap ≤ 2 ^ ws := fun h => by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpBL_end : 0 < d.cap → pBagLen + d.cap ≤ 2 ^ ws := fun h => by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpBag_end : 0 < d.cap * d.B → pBag + d.cap * d.B ≤ 2 ^ ws := fun h => by
    have := hwords_4 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpInB_end : 0 < d.cap → pInBlk + d.cap ≤ 2 ^ ws := fun h => by
    have := hwords_5 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_step -- nHx := nHx0
  sep_step -- k := 0
  sep_while (fun st : ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[pBlk, nBlk, pPar, pBagLen, pBag, pInBlk, pMapV, pHxU, pHxV, pTmp, d.B, d.numV, d.nHx0,
       st.2.1, st.1, st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.1,
       st.2.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2.2],
      RefGraftAddBlkInv d st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2.1,
      (nBlk - st.1) * stepC + 12,
      [Assn.list pBlk d.blkL, Assn.list pPar d.parL, Assn.list pBagLen d.blL,
       Assn.list pBag d.bagFlat, Assn.list pInBlk st.2.2.1, Assn.list pMapV d.mapV,
       Assn.list pHxU st.2.2.2.1, Assn.list pHxV st.2.2.2.2.1, Assn.list pTmp st.2.2.2.2.2.1]⟩ : SInv))
    (fun st => nBlk - st.1)
    from (0, d.nHx0, d.inBlk, d.hxU, d.hxV, d.tmpBuf, 0, 0, 0, 0, 0)
    with ⟨k, nHx, inBlkCur, hxUCur, hxVCur, tmpCur, b0, p0, lb0, lp0, len0⟩
  · rw [RefGraftAddBlkInv_def] at hinv
    rcases hinv with ⟨hk_le, hnHx, hinCur, hhxUCur, hhxVCur, htmp_len⟩
    have hk_lt : k < nBlk := by wr_omega
    obtain ⟨hb_cap, hp_cap, hbp_ne, hlb_B, hlp_B, hb_n, hpwB, hpwP⟩ := hblks k hk_lt
    have hprops := refGraftAddBlkEdgesModel_props d.B d.numV d.blkL d.parL d.blL d.bagFlat d.mapV
      (fun i hi => (hblks i hi).2.2.2.1) k (by wr_omega) d.nHx0 d.inBlk d.hxU d.hxV
    wr_set bVal := d.blkL[k]'hk_lt
    have hb_get : d.blkL.getD k 0 = bVal := List.getD_eq_getElem _ _ hk_lt
    have hb_lt : bVal < d.cap := by rw [← hb_get]; exact hb_cap
    wr_set pVal := d.parL[bVal]'(by wr_omega)
    have hp_get : d.parL.getD bVal 0 = pVal := List.getD_eq_getElem _ _ (by wr_omega)
    have hp_lt : pVal < d.cap := by rw [← hp_get, ← hb_get]; exact hp_cap
    have hbp_ne' : bVal ≠ pVal := by rw [← hb_get, ← hp_get, ← hb_get]; exact hbp_ne
    wr_set lbVal := d.blL[bVal]'(by wr_omega)
    wr_set lpVal := d.blL[pVal]'(by wr_omega)
    have hlb_get : d.blL.getD bVal 0 = lbVal := List.getD_eq_getElem _ _ (by wr_omega)
    have hlp_get : d.blL.getD pVal 0 = lpVal := List.getD_eq_getElem _ _ (by wr_omega)
    have hlb_le : lbVal ≤ d.B := by rw [← hlb_get, ← hb_get]; exact hlb_B
    have hlp_le : lpVal ≤ d.B := by rw [← hlp_get, ← hp_get, ← hb_get]; exact hlp_B
    have hin_len : inBlkCur.length = d.cap := by rw [hinCur, hprops.2.1, hinBL]
    have hhxU_len : hxUCur.length = d.hxU.length := by rw [hhxUCur, hprops.2.2.1]
    have hhxV_len : hxVCur.length = d.hxV.length := by rw [hhxVCur, hprops.2.2.2]
    wr_set rowB := flatRow d.bagFlat d.B bVal
    wr_set rowP := flatRow d.bagFlat d.B pVal
    have hrowB_len : rowB.length = d.B := flatRow_length hbagL hb_lt
    have hrowP_len : rowP.length = d.B := flatRow_length hbagL hp_lt
    wr_set bagB := rowB.take lbVal
    wr_set bagP := rowP.take lpVal
    have hbagB_len : bagB.length = lbVal := by rw [List.length_take, hrowB_len]; wr_omega
    have hbagP_len : bagP.length = lpVal := by rw [List.length_take, hrowP_len]; wr_omega
    wr_set adh := refGraftSortedInterList bagB bagP
    have hadh_le : adh.length ≤ d.B :=
      le_trans (refGraftSortedInterList_len_le bagB bagP).1 (by wr_omega)
    have hbB_ws : bVal * d.B < 2 ^ ws := by
      have : bVal * d.B ≤ d.cap * d.B := Nat.mul_le_mul_right d.B (by wr_omega); wr_omega
    have hpB_ws : pVal * d.B < 2 ^ ws := by
      have : pVal * d.B ≤ d.cap * d.B := Nat.mul_le_mul_right d.B (by wr_omega); wr_omega
    have hpBlk_k : pBlk + k < 2 ^ ws := by have := hpBlk_end (by wr_omega); wr_omega
    have hpInB_b : pInBlk + bVal < 2 ^ ws := by have := hpInB_end (by wr_omega); wr_omega
    have hpPar_b : pPar + bVal < 2 ^ ws := by have := hpPar_end (by wr_omega); wr_omega
    have hpBL_b : pBagLen + bVal < 2 ^ ws := by have := hpBL_end (by wr_omega); wr_omega
    have hpBL_p : pBagLen + pVal < 2 ^ ws := by have := hpBL_end (by wr_omega); wr_omega
    have hpBag_b : pBag + bVal * d.B < 2 ^ ws := by
      have : (bVal + 1) * d.B ≤ d.cap * d.B := Nat.mul_le_mul_right d.B (by wr_omega)
      have := hpBag_end (Nat.mul_pos (by wr_omega) (by wr_omega)); wr_linarith
    have hpBag_p : pBag + pVal * d.B < 2 ^ ws := by
      have : (pVal + 1) * d.B ≤ d.cap * d.B := Nat.mul_le_mul_right d.B (by wr_omega)
      have := hpBag_end (Nat.mul_pos (by wr_omega) (by wr_omega)); wr_linarith
    sep_step -- b := mem[pBlk + k]
    have hb1 : b = bVal := hb; subst hb1
    sep_step -- mem[pInBlk + b] := k + 1
    sep_step -- p := mem[pPar + b]
    have hp1 : p = pVal := hp_1; subst hp1
    sep_step -- lb := mem[pBagLen + b]
    have hlb1 : lb = lbVal := hlb; subst hlb1
    sep_step -- lp := mem[pBagLen + p]
    have hlp1 : lp = lpVal := hlp; subst hlp1
    obtain ⟨Fbag, hFbag⟩ := assn_flat_split_two_ne pBag hbagL hb_lt hp_lt hbp_ne'
    sep_apply (show Assn.list pBag d.bagFlat =
      flatFrameAtom Fbag * Assn.list (pBag + bVal * d.B) bagB * Assn.list (pBag + bVal * d.B + lbVal) (rowB.drop lbVal) *
      Assn.list (pBag + pVal * d.B) bagP * Assn.list (pBag + pVal * d.B + lpVal) (rowP.drop lpVal) from by
      rw [flatFrameAtom_def, hFbag, assn_row_take_drop (pBag + bVal * d.B) rowB lbVal (by wr_omega),
        assn_row_take_drop (pBag + pVal * d.B) rowP lpVal (by wr_omega)]; ac_rfl)
    have hws_inter : bagB.length + bagP.length + tmpCur.length + 32 < 2 ^ ws := by wr_omega
    sep_step from (RefGraftSortedInterIn.mk bagB bagP tmpCur)
    sep_apply (show flatFrameAtom Fbag * Assn.list (pBag + bVal * d.B) bagB * Assn.list (pBag + bVal * d.B + lbVal) (rowB.drop lbVal) *
        Assn.list (pBag + pVal * d.B) bagP * Assn.list (pBag + pVal * d.B + lpVal) (rowP.drop lpVal) =
      Assn.list pBag d.bagFlat from by
      rw [flatFrameAtom_def, hFbag, assn_row_take_drop (pBag + bVal * d.B) rowB lbVal (by wr_omega),
        assn_row_take_drop (pBag + pVal * d.B) rowP lpVal (by wr_omega)]; ac_rfl)
    have hlen1 : len = adh.length := hlen; subst hlen1
    have hadh_verts : ∀ j < adh.length, outFinal.getD j 0 < d.n := fun j hj => by
      have htake_eq : outFinal.getD j 0 = adh[j]'hj := by
        have h1 : (outFinal.take adh.length).getD j 0 = adh.getD j 0 := congrArg (fun l => l.getD j 0) h_4
        rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_take,
          List.getD_eq_getElem _ _ hj] at h1
        rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact h1
      rw [htake_eq]
      have hpwB' : bagB.Pairwise (· < ·) := by rw [hb_get, hlb_get] at hpwB; exact hpwB
      have hpwP' : bagP.Pairwise (· < ·) := by rw [hb_get, hp_get, hlp_get] at hpwP; exact hpwP
      have hmemB : adh[j]'hj ∈ bagB :=
        ((refGraftSortedInterList_mem_of_strict hpwB' hpwP' _).mp (List.getElem_mem hj)).1
      obtain ⟨j', hj', hjeq⟩ := List.getElem_of_mem hmemB
      rw [← hjeq, List.getElem_take]
      have hj'_lt : j' < lbVal := by rw [hbagB_len] at hj'; exact hj'
      rw [hb_get, hlb_get] at hb_n
      have := hb_n j' hj'_lt
      rwa [List.getD_eq_getElem _ _ (by change j' < rowB.length; wr_omega)] at this
    have hnHx_cap : nHx + 2 * adh.length ≤ hxUCur.length := by
      have h1 : (k + 1) * d.B ≤ nBlk * d.B := Nat.mul_le_mul_right d.B (by wr_omega)
      have h2 : 2 * (k + 1) * d.B = 2 * k * d.B + 2 * d.B := by ring
      have h3 : 2 * ((k + 1) * d.B) = 2 * (k + 1) * d.B := by ring
      have h4 : 2 * (nBlk * d.B) = 2 * nBlk * d.B := by ring
      rw [hhxU_len, hnHx]; have := hprops.1; wr_omega
    have hcost_tot : (90 * (bagB.length + bagP.length) + 40) + (100 * adh.length + 30) +
        ((nBlk - (k + 1)) * stepC + 12) + 80 ≤ (nBlk - k) * stepC + 12 := by
      have hsub : nBlk - k = (nBlk - (k + 1)) + 1 := by wr_omega
      rw [hsub, Nat.add_mul, one_mul, hstepC_def, hbagB_len, hbagP_len]; wr_omega
    sep_step from (RefGraftEmitBlkAdhIn.mk d.n adh.length (d.numV + k) nHx outFinal d.mapV hxUCur hxVCur)
    have hemit_eq : refGraftEmitBlkAdhModel outFinal d.mapV (d.numV + k) adh.length nHx hxUCur hxVCur =
        refGraftEmitBlkAdhModel adh d.mapV (d.numV + k) adh.length nHx hxUCur hxVCur := by
      rw [refGraftEmitBlkAdhModel_take_eq outFinal d.mapV (d.numV + k) adh.length adh.length le_rfl (by wr_omega),
        h_4]
    have hinv' : RefGraftAddBlkInv d (k + 1)
        (refGraftEmitBlkAdhModel outFinal d.mapV (d.numV + k) adh.length nHx hxUCur hxVCur).1
        (inBlkCur.set bVal (k + 1))
        (refGraftEmitBlkAdhModel outFinal d.mapV (d.numV + k) adh.length nHx hxUCur hxVCur).2.1
        (refGraftEmitBlkAdhModel outFinal d.mapV (d.numV + k) adh.length nHx hxUCur hxVCur).2.2
        outFinal := by
      rw [RefGraftAddBlkInv_def]; dsimp only [refGraftAddBlkEdgesModel]
      rw [hb_get, hp_get, hlb_get, hlp_get, ← hnHx, ← hinCur, ← hhxUCur, ← hhxVCur, hemit_eq]
      exact ⟨by wr_omega, rfl, rfl, rfl, rfl, by wr_omega⟩
    sep_step -- k := k + 1
  · rw [RefGraftAddBlkInv_def] at hinv
    rcases hinv with ⟨hk_le, hnHx, hinCur, hhxUCur, hhxVCur, htmp_len⟩
    have hk_eq : k = nBlk := by wr_omega
    subst hk_eq; subst hnHx; subst hinCur; subst hhxUCur; subst hhxVCur
    sep_step -- return nHx
  · rw [RefGraftAddBlkInv_def]; exact ⟨Nat.zero_le _, rfl, rfl, rfl, rfl, htmpL⟩

end RefGraftAddBlkEdges

end MinorDecomp.Dyn
