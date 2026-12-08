module

public import MinorDecomp.Dyn.WramZetaTrace
public import MinorDecomp.Dyn.WramRefineDedup
public import MinorDecomp.Dyn.WramLeanShallow
public import MinorDecomp.Dyn.WramRefine

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Torso Graph Extraction & Subset-Tree Expansion (`WramRefineTorso`)

Implements and verifies the graph-extraction and subset-expansion stages of Step 2 of refinement
(`[Dyn2023, Lemma 4.23 & Lemma 5.6]`):

* `refCollectMappedAdj` & `refCollectTorsoRaw` (`O(ordLen · M² + 1)`): collects all normalized
  edges `(min(vToX[u], vToX[v]), max(vToX[u], vToX[v]))` of `lambdaGraph AT Tpref lam`
  (`= torso G VG X` via `zetaTrace_root_optimal`) from `T_pref` bags and appendix representatives
  `pLamIdx[a]`.
* `refDedupGraph` (`O(nX + mRaw + 1)`): 1-pass bucket deduplicator emitting a simple encoded
  `Graph` (`G_torso.IsSimple`, `G_torso.n = nX`) representing `torso G VG X` on `Fin nX`.
* `refInsertSort` & `refRemapBags` (`O(ms · B² + 1)`): remaps `D_out` bag vertices back through
  `xToV` and sorts each bag in place.
* `refBuildSubsetSubtree` & `refExpandAllSubsets` (`O(ms · 2^(B+1) · B + 1)`): expands a binary
  shallow TD `D_out` (`tdLeanToShallow(2*k+1)`) into `D_X` with a leaf carrying every subset of
  every bag of `D_out` (`[Dyn2023, Lemma 5.5]`).
* Composed deterministic module `refineTorsoMod`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp
open scoped Classical

/-! ## Section 1: Mapped Adjacency Collection & 1-Pass Bucket Deduplicator -/

section RefTorsoExtract

/-- Inner row loop of `refCollectMappedAdj`: collects all edges `(r, s)` with `r < s < lx` and
`pAdj[r * stride + s] == 1`, mapping endpoints through `pVToX` and normalizing `a < b`, appending
to `(pRawA, pRawB)` from `cnt`. -/
wram_def refCollectMappedRow (pVerts, pAdj, stride, lx, r, ur, pVToX, pRawA, pRawB, cnt) {
  out := cnt
  s := r + 1
  while s < lx {
    e := mem[pAdj + r * stride + s]
    if e == 1 {
      vs := mem[pVerts + s]
      us := mem[pVToX + vs]
      if ur < us {
        mem[pRawA + out] := ur
        mem[pRawB + out] := us
        out := out + 1
      } else {
        if us < ur {
          mem[pRawA + out] := us
          mem[pRawB + out] := ur
          out := out + 1
        }
      }
    }
    s := s + 1
  }
  return out
}

/-- Collects all edges `(r, s)` with `r < s < lx` and `pAdj[r * stride + s] == 1`, mapping endpoints
through `pVToX` and normalizing `a < b`, appending to `(pRawA, pRawB)` from `cnt`. -/
wram_def refCollectMappedAdj (rowP : ℕ) (pVerts, pAdj, stride, lx, pVToX, pRawA, pRawB, cnt) {
  out := cnt
  r := 0
  while r < lx {
    vr := mem[pVerts + r]
    ur := mem[pVToX + vr]
    out := rowP(pVerts, pAdj, stride, lx, r, ur, pVToX, pRawA, pRawB, out)
    r := r + 1
  }
  return out
}

/-- Pure model of normalized mapped pairs emitted by one `(r, s)` range of `refCollectMappedAdj`. -/
def mappedAdjPairsRow (verts adj vToX : List ℕ) (stride lx r : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | s + 1 =>
    mappedAdjPairsRow verts adj vToX stride lx r s ++
      if r < s ∧ adj.getD (r * stride + s) 0 = 1 then
        let ur := vToX.getD (verts.getD r 0) 0
        let us := vToX.getD (verts.getD s 0) 0
        if ur < us then [(ur, us)] else if us < ur then [(us, ur)] else []
      else []

def mappedAdjPairs (verts adj vToX : List ℕ) (stride lx : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | r + 1 => mappedAdjPairs verts adj vToX stride lx r ++ mappedAdjPairsRow verts adj vToX stride lx r lx

lemma mappedAdjPairsRow_len_le (verts adj vToX : List ℕ) (stride lx r : ℕ) :
    ∀ k, (mappedAdjPairsRow verts adj vToX stride lx r k).length ≤ k
  | 0 => le_rfl
  | k + 1 => by
    dsimp only [mappedAdjPairsRow]
    have ih := mappedAdjPairsRow_len_le verts adj vToX stride lx r k
    split_ifs <;> simp <;> wr_omega

lemma mappedAdjPairs_len_le (verts adj vToX : List ℕ) (stride lx : ℕ) :
    ∀ r, (mappedAdjPairs verts adj vToX stride lx r).length ≤ r * lx
  | 0 => by simp [mappedAdjPairs]
  | r + 1 => by
    dsimp only [mappedAdjPairs]
    rw [List.length_append]
    have ih := mappedAdjPairs_len_le verts adj vToX stride lx r
    have hrow := mappedAdjPairsRow_len_le verts adj vToX stride lx r lx
    have hmul : (r + 1) * lx = r * lx + lx := by ring
    wr_omega

lemma mem_mappedAdjPairsRow_iff (verts adj vToX : List ℕ) (stride lx r : ℕ) :
    ∀ k p, p ∈ mappedAdjPairsRow verts adj vToX stride lx r k ↔
      ∃ s, r < s ∧ s < k ∧ adj.getD (r * stride + s) 0 = 1 ∧
        let ur := vToX.getD (verts.getD r 0) 0
        let us := vToX.getD (verts.getD s 0) 0
        (ur < us ∧ p = (ur, us)) ∨ (us < ur ∧ p = (us, ur))
  | 0, _ => by simp [mappedAdjPairsRow]
  | k + 1, p => by
    simp only [mappedAdjPairsRow, List.mem_append, mem_mappedAdjPairsRow_iff verts adj vToX stride lx r k]
    constructor
    · rintro (⟨s, h1, h2, h3, h4⟩ | h)
      · exact ⟨s, h1, by wr_omega, h3, h4⟩
      · split_ifs at h with hc hlt hgt
        · simp only [List.mem_singleton] at h; exact ⟨k, hc.1, by wr_omega, hc.2, Or.inl ⟨hlt, h⟩⟩
        · simp only [List.mem_singleton] at h; exact ⟨k, hc.1, by wr_omega, hc.2, Or.inr ⟨hgt, h⟩⟩
        · simp at h
        · simp at h
    · rintro ⟨s, h1, h2, h3, h4⟩
      by_cases hsk : s < k
      · exact Or.inl ⟨s, h1, hsk, h3, h4⟩
      · have hseq : s = k := by wr_omega
        subst hseq; right
        simp only [h1, h3, and_self, ↓reduceIte]
        rcases h4 with ⟨hlt, hp⟩ | ⟨hgt, hp⟩
        · rw [if_pos hlt, hp]; simp
        · have hnot : ¬ vToX.getD (verts.getD r 0) 0 < vToX.getD (verts.getD s 0) 0 := by wr_omega
          rw [if_neg hnot, if_pos hgt, hp]; simp

lemma mem_mappedAdjPairs_iff (verts adj vToX : List ℕ) (stride lx : ℕ) :
    ∀ m p, p ∈ mappedAdjPairs verts adj vToX stride lx m ↔
      ∃ r s, r < m ∧ r < s ∧ s < lx ∧ adj.getD (r * stride + s) 0 = 1 ∧
        let ur := vToX.getD (verts.getD r 0) 0
        let us := vToX.getD (verts.getD s 0) 0
        (ur < us ∧ p = (ur, us)) ∨ (us < ur ∧ p = (us, ur))
  | 0, _ => by simp [mappedAdjPairs]
  | m + 1, p => by
    simp only [mappedAdjPairs, List.mem_append, mem_mappedAdjPairs_iff verts adj vToX stride lx m,
      mem_mappedAdjPairsRow_iff]
    constructor
    · rintro (⟨r, s, h1, h2, h3, h4, h5⟩ | ⟨s, h2, h3, h4, h5⟩)
      · exact ⟨r, s, by wr_omega, h2, h3, h4, h5⟩
      · exact ⟨m, s, by wr_omega, h2, h3, h4, h5⟩
    · rintro ⟨r, s, h1, h2, h3, h4, h5⟩
      by_cases hrm : r < m
      · exact Or.inl ⟨r, s, hrm, h2, h3, h4, h5⟩
      · have hreq : r = m := by wr_omega
        subst hreq; exact Or.inr ⟨s, h2, h3, h4, h5⟩

lemma mappedAdjPairs_finGraph_iff {stride n : ℕ} {H : FinGraph} (hcan : H.IsCanonical)
    (hcard : H.verts.card ≤ stride) {inX xToV vToX : List ℕ} {X : Finset ℕ}
    (hmark : MarkSetRep n inX xToV vToX X) (hsub : H.verts ⊆ X) (a b : ℕ) :
    (a, b) ∈ mappedAdjPairs (H.verts.sort (· ≤ ·)) (encodeClAdj stride H) vToX stride H.verts.card H.verts.card ↔
      a < b ∧ a < xToV.length ∧ b < xToV.length ∧
      s(xToV.getD a 0, xToV.getD b 0) ∈ H.edges := by
  rw [mem_mappedAdjPairs_iff]
  have hsort_len : (H.verts.sort (· ≤ ·)).length = H.verts.card := Finset.length_sort _
  have hbi : ∀ v ∈ H.verts, ∃ i, ∃ hi : i < xToV.length, xToV[i]'hi = v ∧ vToX.getD v 0 = i := by
    intro v hv
    have hvX : v ∈ X := hsub hv
    obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem ((hmark.2.2.2.2.2.1 v).mpr hvX)
    exact ⟨i, hi, hxi, hxi ▸ hmark.2.2.2.2.2.2 i hi⟩
  constructor
  · rintro ⟨r, s, hr, hrs, hs, hadj, hcase⟩
    have hr' : r < (H.verts.sort (· ≤ ·)).length := by wr_omega
    have hs' : s < (H.verts.sort (· ≤ ·)).length := by wr_omega
    have hgr : (H.verts.sort (· ≤ ·)).getD r 0 = (H.verts.sort (· ≤ ·))[r]'hr' :=
      List.getD_eq_getElem _ 0 hr'
    have hgs : (H.verts.sort (· ≤ ·)).getD s 0 = (H.verts.sort (· ≤ ·))[s]'hs' :=
      List.getD_eq_getElem _ 0 hs'
    have hvr_mem : (H.verts.sort (· ≤ ·))[r]'hr' ∈ H.verts :=
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hr')
    have hvs_mem : (H.verts.sort (· ≤ ·))[s]'hs' ∈ H.verts :=
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hs')
    obtain ⟨ir, hir, hxir, hvir⟩ := hbi _ hvr_mem
    obtain ⟨is_, his, hxis, Hvis⟩ := hbi _ hvs_mem
    have hedge : s((H.verts.sort (· ≤ ·))[r]'hr', (H.verts.sort (· ≤ ·))[s]'hs') ∈ H.edges := by
      rw [encodeClAdj_getD_lt hcard hr hs] at hadj
      rw [hgr, hgs] at hadj
      by_contra hnot
      have hna : ¬ H.toSimpleGraph.Adj ((H.verts.sort (· ≤ ·))[r]'hr') ((H.verts.sort (· ≤ ·))[s]'hs') :=
        fun h => hnot h.2.2.2
      simp [hna] at hadj
    rw [hgr, hgs, hvir, Hvis] at hcase
    rcases hcase with ⟨hlt, hp⟩ | ⟨hgt, hp⟩
    · cases hp
      refine ⟨hlt, hir, his, ?_⟩
      rw [List.getD_eq_getElem _ 0 hir, List.getD_eq_getElem _ 0 his, hxir, hxis]; exact hedge
    · cases hp
      refine ⟨hgt, his, hir, ?_⟩
      rw [List.getD_eq_getElem _ 0 his, List.getD_eq_getElem _ 0 hir, hxis, hxir, Sym2.eq_swap]; exact hedge
  · rintro ⟨hab, ha, hb, hedge⟩
    have hxa : xToV.getD a 0 = xToV[a]'ha := List.getD_eq_getElem _ 0 ha
    have hxb : xToV.getD b 0 = xToV[b]'hb := List.getD_eq_getElem _ 0 hb
    rw [hxa, hxb] at hedge
    have hva_mem : xToV[a]'ha ∈ H.verts := (hcan _ hedge).2 _ (Sym2.mem_mk_left _ _)
    have hvb_mem : xToV[b]'hb ∈ H.verts := (hcan _ hedge).2 _ (Sym2.mem_mk_right _ _)
    have hne_v : xToV[a]'ha ≠ xToV[b]'hb := fun heq =>
      (hcan _ hedge).1 (Sym2.mk_isDiag_iff.mpr heq)
    obtain ⟨ra, hra, hgra⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hva_mem)
    obtain ⟨rb, hrb, hgrb⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hvb_mem)
    have hne_r : ra ≠ rb := fun heq => hne_v (by rw [← hgra, ← hgrb]; congr 1)
    have hva_inv : vToX.getD (xToV[a]'ha) 0 = a := hmark.2.2.2.2.2.2 a ha
    have hvb_inv : vToX.getD (xToV[b]'hb) 0 = b := hmark.2.2.2.2.2.2 b hb
    rcases lt_or_gt_of_ne hne_r with hlt | hgt
    · refine ⟨ra, rb, by wr_omega, hlt, by wr_omega, ?_, ?_⟩
      · rw [encodeClAdj_getD_lt hcard (by wr_omega) (by wr_omega),
            List.getD_eq_getElem _ 0 hra, List.getD_eq_getElem _ 0 hrb, hgra, hgrb]
        exact if_pos ⟨hne_v, hva_mem, hvb_mem, hedge⟩
      · rw [List.getD_eq_getElem _ 0 hra, List.getD_eq_getElem _ 0 hrb, hgra, hgrb, hva_inv, hvb_inv]
        exact Or.inl ⟨hab, rfl⟩
    · refine ⟨rb, ra, by wr_omega, hgt, by wr_omega, ?_, ?_⟩
      · rw [encodeClAdj_getD_lt hcard (by wr_omega) (by wr_omega),
            List.getD_eq_getElem _ 0 hrb, List.getD_eq_getElem _ 0 hra, hgrb, hgra]
        exact if_pos ⟨Ne.symm hne_v, hvb_mem, hva_mem, Sym2.eq_swap ▸ hedge⟩
      · rw [List.getD_eq_getElem _ 0 hrb, List.getD_eq_getElem _ 0 hra, hgrb, hgra, hvb_inv, hva_inv]
        exact Or.inr ⟨hab, rfl⟩

/-- Bijection between `Fin nX` (under `xToV`) and `X` implies `¬ G_torso.TreewidthGt w`
whenever `TreewidthAtMost H X w` and `G_torso.adj` matches `H` via `xToV`. -/
theorem torsoGraph_not_treewidthGt {n nX w : ℕ} {H : SimpleGraph ℕ} {X : Finset ℕ}
    {inX xToV vToX : List ℕ} {Gt : Graph}
    (hmark : MarkSetRep n inX xToV vToX X) (hnX : Gt.n = xToV.length)
    (hsimp : Gt.IsSimple)
    (hadj : ∀ a < xToV.length, ∀ b < xToV.length, Gt.adj.Adj a b ↔ H.Adj (xToV.getD a 0) (xToV.getD b 0))
    (htw : TreewidthAtMost H X w) :
    ¬ Gt.TreewidthGt w := by
  intro hgt
  rcases htw with ⟨m, D, hD, hW⟩
  have hcard_lt : ∀ v ∈ X, vToX.getD v 0 < Gt.n := by
    intro v hv
    obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem ((hmark.2.2.2.2.2.1 v).mpr hv)
    rw [← hxi, hmark.2.2.2.2.2.2 i hi, hnX]; exact hi
  have hinj_on : ∀ v ∈ X, xToV.getD (vToX.getD v 0) 0 = v := by
    intro v hv
    obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem ((hmark.2.2.2.2.2.1 v).mpr hv)
    rw [← hxi, hmark.2.2.2.2.2.2 i hi, List.getD_eq_getElem _ 0 hi]
  have hbij_a : ∀ a < xToV.length, vToX.getD (xToV.getD a 0) 0 = a := by
    intro a ha
    rw [List.getD_eq_getElem _ 0 ha]
    exact hmark.2.2.2.2.2.2 a ha
  -- Build a `RootedTD (Fin m)` for `(Gt.adj, Finset.range Gt.n)` of width `≤ w`:
  let bag' : Fin m → Finset ℕ := fun t => (D.bag t).image fun v => vToX.getD v 0
  let D' : RootedTD (Fin m) := ⟨D.tree, bag'⟩
  have hD' : D'.IsRootedTD Gt.adj (Finset.range Gt.n) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t a ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_range.mpr (hcard_lt v (hD.1 t hv))
    · intro a ha
      have ha_lt : a < xToV.length := by rw [← hnX]; exact Finset.mem_range.mp ha
      have hva_X : xToV.getD a 0 ∈ X := by
        rw [List.getD_eq_getElem _ 0 ha_lt]
        exact (hmark.2.2.2.2.2.1 _).mp (List.getElem_mem ha_lt)
      obtain ⟨t, ht⟩ := hD.2.1 _ hva_X
      exact ⟨t, Finset.mem_image.mpr ⟨xToV.getD a 0, ht, hbij_a a ha_lt⟩⟩
    · intro a ha b hb hab
      have ha_lt : a < xToV.length := by rw [← hnX]; exact Finset.mem_range.mp ha
      have hb_lt : b < xToV.length := by rw [← hnX]; exact Finset.mem_range.mp hb
      have hva_X : xToV.getD a 0 ∈ X := by
        rw [List.getD_eq_getElem _ 0 ha_lt]
        exact (hmark.2.2.2.2.2.1 _).mp (List.getElem_mem ha_lt)
      have hvb_X : xToV.getD b 0 ∈ X := by
        rw [List.getD_eq_getElem _ 0 hb_lt]
        exact (hmark.2.2.2.2.2.1 _).mp (List.getElem_mem hb_lt)
      have hH := (hadj a ha_lt b hb_lt).mp hab
      obtain ⟨t, hta, htb⟩ := hD.2.2.1 _ hva_X _ hvb_X hH
      exact ⟨t, Finset.mem_image.mpr ⟨_, hta, hbij_a a ha_lt⟩,
        Finset.mem_image.mpr ⟨_, htb, hbij_a b hb_lt⟩⟩
    · intro a ha
      have ha_lt : a < xToV.length := by rw [← hnX]; exact Finset.mem_range.mp ha
      have hva_X : xToV.getD a 0 ∈ X := by
        rw [List.getD_eq_getElem _ 0 ha_lt]
        exact (hmark.2.2.2.2.2.1 _).mp (List.getElem_mem ha_lt)
      have hset_eq : {t : Fin m | a ∈ D'.bag t} = {t : Fin m | xToV.getD a 0 ∈ D.bag t} := by
        ext t; simp only [Set.mem_ofPred_eq, D', bag', Finset.mem_image]
        constructor
        · rintro ⟨v, hv, heq⟩
          have hvX : v ∈ X := hD.1 t hv
          have := hinj_on v hvX
          rw [heq] at this; rwa [this]
        · intro h; exact ⟨xToV.getD a 0, h, hbij_a a ha_lt⟩
      rw [hset_eq]
      exact hD.2.2.2 _ hva_X
  have hW' : D'.WidthAtMost w := fun t => le_trans Finset.card_image_le (hW t)
  exact (Graph.treewidthGt_iff_not_exists_widthAtMost.mp hgt)
    ((treewidthAtMost_iff_exists_treeDecomp hsimp.1 w).mp ⟨m, D', hD', hW'⟩)

lemma mappedAdjPairsRow_le (verts adj vToX : List ℕ) (stride lx r : ℕ) :
    ∀ k ≤ r + 1, mappedAdjPairsRow verts adj vToX stride lx r k = []
  | 0, _ => rfl
  | k + 1, hk => by
    dsimp only [mappedAdjPairsRow]
    have hnot : ¬ (r < k ∧ adj.getD (r * stride + k) 0 = 1) := by wr_omega
    simp only [hnot, ↓reduceIte, List.append_nil]
    exact mappedAdjPairsRow_le verts adj vToX stride lx r k (by wr_omega)

lemma mappedAdjPairsRow_len_le_sub (verts adj vToX : List ℕ) (stride lx r : ℕ) :
    ∀ k, (mappedAdjPairsRow verts adj vToX stride lx r k).length ≤ k - (r + 1)
  | 0 => by simp [mappedAdjPairsRow]
  | k + 1 => by
    dsimp only [mappedAdjPairsRow]
    by_cases hk : r < k
    · have ih := mappedAdjPairsRow_len_le_sub verts adj vToX stride lx r k
      split_ifs <;> simp <;> wr_omega
    · have hnot : ¬ (r < k ∧ adj.getD (r * stride + k) 0 = 1) := by wr_omega
      simp only [hnot, ↓reduceIte, List.append_nil]
      rw [mappedAdjPairsRow_le verts adj vToX stride lx r k (by wr_omega)]
      simp

private lemma block_pop_one_rt (p k : ℕ) (h : 0 < k) :
    Assn.block p k = (⨆ v : ℕ, Assn.list p [v]) * Assn.block (p + 1) (k - 1) := by
  have hk : k = 1 + (k - 1) := by wr_omega
  conv_lhs => rw [hk, Assn.block_add]
  congr 1
  simp only [Assn.block]
  apply le_antisymm
  · rw [iSup_le_iff]; intro l
    by_cases hl : l.length = 1
    · cases l with
      | nil => simp at hl
      | cons a t =>
        cases t with
        | nil => simp only [hl, Assn.pure_true, one_mul]; exact le_iSup (fun v : ℕ => Assn.list p [v]) a
        | cons _ _ => simp at hl
    · simp only [hl, Assn.pure_false_mul]; exact bot_le
  · rw [iSup_le_iff]; intro v
    exact le_trans (by simp) (le_iSup (fun l : List ℕ => ⌜l.length = 1⌝ * Assn.list p l) [v])

structure RefCollectRowIn where
  verts : List ℕ
  adj : List ℕ
  vToX : List ℕ
  stride : ℕ
  lx : ℕ
  r : ℕ
  cnt : ℕ
  capRaw : ℕ

def refCollectMappedRowSpec (ws : ℕ) : Spec RefCollectRowIn where
  pre := fun d args =>
    ⨆ (pVerts : ℕ) (pAdj : ℕ) (pVToX : ℕ) (pRawA : ℕ) (pRawB : ℕ),
      let ur := d.vToX.getD (d.verts.getD d.r 0) 0
      ⌜args = [pVerts, pAdj, d.stride, d.lx, d.r, ur, pVToX, pRawA, pRawB, d.cnt] ∧
        d.r < d.lx ∧ d.lx ≤ d.verts.length ∧ d.lx ≤ d.stride ∧
        d.adj.length = d.stride * d.stride ∧
        (∀ s < d.lx, d.verts.getD s 0 < d.vToX.length) ∧
        d.cnt + (d.lx - (d.r + 1)) ≤ d.capRaw ∧
        d.stride * d.stride + d.vToX.length + d.capRaw + 32 < 2 ^ ws ∧
        pRawA + d.capRaw ≤ 2 ^ ws ∧ pRawB + d.capRaw ≤ 2 ^ ws⌝ *
      Assn.list pVerts d.verts *
      Assn.list pAdj d.adj *
      Assn.list pVToX d.vToX *
      Assn.block (pRawA + d.cnt) (d.capRaw - d.cnt) *
      Assn.block (pRawB + d.cnt) (d.capRaw - d.cnt)
  post := fun d args out =>
    ⨆ (pVerts : ℕ) (pAdj : ℕ) (pVToX : ℕ) (pRawA : ℕ) (pRawB : ℕ),
      let ur := d.vToX.getD (d.verts.getD d.r 0) 0
      let ps := mappedAdjPairsRow d.verts d.adj d.vToX d.stride d.lx d.r d.lx
      ⌜args = [pVerts, pAdj, d.stride, d.lx, d.r, ur, pVToX, pRawA, pRawB, d.cnt] ∧
        out = d.cnt + ps.length⌝ *
      Assn.list pVerts d.verts *
      Assn.list pAdj d.adj *
      Assn.list pVToX d.vToX *
      Assn.list (pRawA + d.cnt) (ps.map Prod.fst) *
      Assn.block (pRawA + (d.cnt + ps.length)) (d.capRaw - (d.cnt + ps.length)) *
      Assn.list (pRawB + d.cnt) (ps.map Prod.snd) *
      Assn.block (pRawB + (d.cnt + ps.length)) (d.capRaw - (d.cnt + ps.length))

theorem refCollectMappedRow_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hf : prog.procs[f]? = some refCollectMappedRow) :
    Meets ws prog f ((refCollectMappedRowSpec ws).withCost fun d _ => 80 * (d.lx - (d.r + 1)) + 30) := by
  sep_enter d with hr hlv hls hadj hvlt hcap hws hpA_end hpB_end
  sep_words
  wr_set ur := d.vToX.getD (d.verts.getD d.r 0) 0
  have hps0 : mappedAdjPairsRow d.verts d.adj d.vToX d.stride d.lx d.r (d.r + 1) = [] :=
    mappedAdjPairsRow_le _ _ _ _ _ _ _ le_rfl
  sep_apply (show Assn.block (pRawA + d.cnt) (d.capRaw - d.cnt) =
    Assn.list (pRawA + d.cnt) ((mappedAdjPairsRow d.verts d.adj d.vToX d.stride d.lx d.r (d.r + 1)).map Prod.fst) *
    Assn.block (pRawA + (d.cnt + (mappedAdjPairsRow d.verts d.adj d.vToX d.stride d.lx d.r (d.r + 1)).length))
      (d.capRaw - (d.cnt + (mappedAdjPairsRow d.verts d.adj d.vToX d.stride d.lx d.r (d.r + 1)).length)) from by simp [hps0])
  sep_apply (show Assn.block (pRawB + d.cnt) (d.capRaw - d.cnt) =
    Assn.list (pRawB + d.cnt) ((mappedAdjPairsRow d.verts d.adj d.vToX d.stride d.lx d.r (d.r + 1)).map Prod.snd) *
    Assn.block (pRawB + (d.cnt + (mappedAdjPairsRow d.verts d.adj d.vToX d.stride d.lx d.r (d.r + 1)).length))
      (d.capRaw - (d.cnt + (mappedAdjPairsRow d.verts d.adj d.vToX d.stride d.lx d.r (d.r + 1)).length)) from by simp [hps0])
  sep_step -- out := cnt
  sep_step -- s := r + 1
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ =>
    let s := st.1
    let ps := mappedAdjPairsRow d.verts d.adj d.vToX d.stride d.lx d.r s
    (⟨[pVerts, pAdj, d.stride, d.lx, d.r, ur, pVToX, pRawA, pRawB, d.cnt,
       d.cnt + ps.length, s, st.2.1, st.2.2.1, st.2.2.2],
      d.r + 1 ≤ s ∧ s ≤ d.lx,
      80 * (d.lx - s) + 12,
      [Assn.list pVerts d.verts, Assn.list pAdj d.adj, Assn.list pVToX d.vToX,
       Assn.list (pRawA + d.cnt) (ps.map Prod.fst),
       Assn.block (pRawA + (d.cnt + ps.length)) (d.capRaw - (d.cnt + ps.length)),
       Assn.list (pRawB + d.cnt) (ps.map Prod.snd),
       Assn.block (pRawB + (d.cnt + ps.length)) (d.capRaw - (d.cnt + ps.length))]⟩ : SInv))
    (fun st => d.lx - st.1)
    from (d.r + 1, 0, 0, 0) with ⟨s, e0, vs0, us0⟩
  · wr_set ps := mappedAdjPairsRow d.verts d.adj d.vToX d.stride d.lx d.r s
    have hs_lt : s < d.lx := by wr_omega
    have hrs : d.r < s := by wr_omega
    have hps_le : ps.length ≤ s - (d.r + 1) := mappedAdjPairsRow_len_le_sub _ _ _ _ _ _ s
    have hidx_lt : d.r * d.stride + s < d.adj.length := by
      rw [hadj]
      have h1 : d.r * d.stride + d.stride = (d.r + 1) * d.stride := by ring
      have h2 : (d.r + 1) * d.stride ≤ d.stride * d.stride := Nat.mul_le_mul_right d.stride (by wr_omega)
      wr_omega
    have hrs_ws : d.r * d.stride < 2 ^ ws := by wr_omega
    sep_step -- e := mem[pAdj + r * stride + s]
    subst e
    have he_eq : d.adj[d.r * d.stride + s]'hidx_lt = d.adj.getD (d.r * d.stride + s) 0 :=
      (List.getD_eq_getElem _ 0 hidx_lt).symm
    sep_step -- if e == 1
    · have he1 : d.adj.getD (d.r * d.stride + s) 0 = 1 := by rw [← he_eq]; exact hcond_1
      have hvs_lt : d.verts[s]'(by wr_omega) < d.vToX.length := by
        rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hvlt s hs_lt
      sep_step -- seq_assoc
      sep_step -- vs := mem[pVerts + s]
      subst vs
      sep_step -- seq_assoc
      sep_step -- us := mem[pVToX + vs]
      subst us
      have hus_eq : d.vToX[d.verts[s]'(by wr_omega)]'hvs_lt = d.vToX.getD (d.verts.getD s 0) 0 := by
        rw [List.getD_eq_getElem _ 0 (by wr_omega : s < d.verts.length), List.getD_eq_getElem _ 0 hvs_lt]
      sep_step -- if ur < us
      · have hlt : ur < d.vToX.getD (d.verts.getD s 0) 0 := by rw [← hus_eq]; exact hcond_2
        have hps_nxt : mappedAdjPairsRow d.verts d.adj d.vToX d.stride d.lx d.r (s + 1) =
            ps ++ [(ur, d.vToX.getD (d.verts.getD s 0) 0)] := by
          dsimp only [mappedAdjPairsRow, ps, ur]
          rw [if_pos ⟨hrs, he1⟩, if_pos hlt]
        sep_apply (block_pop_one_rt (pRawA + (d.cnt + ps.length)) (d.capRaw - (d.cnt + ps.length)) (by wr_omega))
        sep_apply (block_pop_one_rt (pRawB + (d.cnt + ps.length)) (d.capRaw - (d.cnt + ps.length)) (by wr_omega))
        sep_step -- seq_assoc
        sep_step -- mem[pRawA + out] := ur
        sep_step -- seq_assoc
        sep_step -- mem[pRawB + out] := us
        sep_step -- out := out + 1
        subst out
        have hA_m : Assn.list (pRawA + d.cnt) (ps.map Prod.fst) * Assn.list (pRawA + (d.cnt + ps.length)) [ur] =
            Assn.list (pRawA + d.cnt) ((mappedAdjPairsRow d.verts d.adj d.vToX d.stride d.lx d.r (s + 1)).map Prod.fst) := by
          rw [hps_nxt, List.map_append, List.map_cons, List.map_nil, Assn.list_append, List.length_map]
          congr 2; wr_omega
        have hB_m : Assn.list (pRawB + d.cnt) (ps.map Prod.snd) * Assn.list (pRawB + (d.cnt + ps.length)) [d.vToX[d.verts[s]'(by wr_omega)]'hvs_lt] =
            Assn.list (pRawB + d.cnt) ((mappedAdjPairsRow d.verts d.adj d.vToX d.stride d.lx d.r (s + 1)).map Prod.snd) := by
          rw [hus_eq, hps_nxt, List.map_append, List.map_cons, List.map_nil, Assn.list_append, List.length_map]
          congr 2; wr_omega
        sep_apply hA_m
        sep_apply hB_m
        have hlen_nxt : (mappedAdjPairsRow d.verts d.adj d.vToX d.stride d.lx d.r (s + 1)).length = ps.length + 1 := by
          rw [hps_nxt]; simp
        have hpa_nxt : pRawA + (d.cnt + ps.length) + 1 = pRawA + (d.cnt + (mappedAdjPairsRow d.verts d.adj d.vToX d.stride d.lx d.r (s + 1)).length) := by wr_omega
        have hpb_nxt : pRawB + (d.cnt + ps.length) + 1 = pRawB + (d.cnt + (mappedAdjPairsRow d.verts d.adj d.vToX d.stride d.lx d.r (s + 1)).length) := by wr_omega
        have hrem_nxt : d.capRaw - (d.cnt + ps.length) - 1 = d.capRaw - (d.cnt + (mappedAdjPairsRow d.verts d.adj d.vToX d.stride d.lx d.r (s + 1)).length) := by wr_omega
        have hout_nxt : d.cnt + ps.length + 1 = d.cnt + (mappedAdjPairsRow d.verts d.adj d.vToX d.stride d.lx d.r (s + 1)).length := by wr_omega
        rw [hpa_nxt, hpb_nxt, hrem_nxt, hout_nxt]
        sep_step -- s := s + 1
      · have hnot_lt : ¬ ur < d.vToX.getD (d.verts.getD s 0) 0 := by rw [← hus_eq]; wr_omega
        sep_step -- if us < ur
        · have hgt : d.vToX.getD (d.verts.getD s 0) 0 < ur := by rw [← hus_eq]; exact hcond_3
          have hps_nxt : mappedAdjPairsRow d.verts d.adj d.vToX d.stride d.lx d.r (s + 1) =
              ps ++ [(d.vToX.getD (d.verts.getD s 0) 0, ur)] := by
            dsimp only [mappedAdjPairsRow, ps, ur]
            rw [if_pos ⟨hrs, he1⟩, if_neg hnot_lt, if_pos hgt]
          sep_apply (block_pop_one_rt (pRawA + (d.cnt + ps.length)) (d.capRaw - (d.cnt + ps.length)) (by wr_omega))
          sep_apply (block_pop_one_rt (pRawB + (d.cnt + ps.length)) (d.capRaw - (d.cnt + ps.length)) (by wr_omega))
          sep_step -- seq_assoc
          sep_step -- mem[pRawA + out] := us
          sep_step -- seq_assoc
          sep_step -- mem[pRawB + out] := ur
          sep_step -- out := out + 1
          subst out
          have hA_m : Assn.list (pRawA + d.cnt) (ps.map Prod.fst) * Assn.list (pRawA + (d.cnt + ps.length)) [d.vToX[d.verts[s]'(by wr_omega)]'hvs_lt] =
              Assn.list (pRawA + d.cnt) ((mappedAdjPairsRow d.verts d.adj d.vToX d.stride d.lx d.r (s + 1)).map Prod.fst) := by
            rw [hus_eq, hps_nxt, List.map_append, List.map_cons, List.map_nil, Assn.list_append, List.length_map]
            congr 2; wr_omega
          have hB_m : Assn.list (pRawB + d.cnt) (ps.map Prod.snd) * Assn.list (pRawB + (d.cnt + ps.length)) [ur] =
              Assn.list (pRawB + d.cnt) ((mappedAdjPairsRow d.verts d.adj d.vToX d.stride d.lx d.r (s + 1)).map Prod.snd) := by
            rw [hps_nxt, List.map_append, List.map_cons, List.map_nil, Assn.list_append, List.length_map]
            congr 2; wr_omega
          sep_apply hA_m
          sep_apply hB_m
          have hlen_nxt : (mappedAdjPairsRow d.verts d.adj d.vToX d.stride d.lx d.r (s + 1)).length = ps.length + 1 := by
            rw [hps_nxt]; simp
          have hpa_nxt : pRawA + (d.cnt + ps.length) + 1 = pRawA + (d.cnt + (mappedAdjPairsRow d.verts d.adj d.vToX d.stride d.lx d.r (s + 1)).length) := by wr_omega
          have hpb_nxt : pRawB + (d.cnt + ps.length) + 1 = pRawB + (d.cnt + (mappedAdjPairsRow d.verts d.adj d.vToX d.stride d.lx d.r (s + 1)).length) := by wr_omega
          have hrem_nxt : d.capRaw - (d.cnt + ps.length) - 1 = d.capRaw - (d.cnt + (mappedAdjPairsRow d.verts d.adj d.vToX d.stride d.lx d.r (s + 1)).length) := by wr_omega
          have hout_nxt : d.cnt + ps.length + 1 = d.cnt + (mappedAdjPairsRow d.verts d.adj d.vToX d.stride d.lx d.r (s + 1)).length := by wr_omega
          rw [hpa_nxt, hpb_nxt, hrem_nxt, hout_nxt]
          sep_step -- s := s + 1
        · have hnot_gt : ¬ d.vToX.getD (d.verts.getD s 0) 0 < ur := by rw [← hus_eq]; wr_omega
          have hps_nxt : mappedAdjPairsRow d.verts d.adj d.vToX d.stride d.lx d.r (s + 1) = ps := by
            dsimp only [mappedAdjPairsRow, ps, ur]
            rw [if_pos ⟨hrs, he1⟩, if_neg hnot_lt, if_neg hnot_gt, List.append_nil]
          sep_step -- skip
          rw [← hps_nxt]
          sep_step -- s := s + 1
    · have hne1 : d.adj.getD (d.r * d.stride + s) 0 ≠ 1 := by rw [← he_eq]; exact hcond_1
      have hps_nxt : mappedAdjPairsRow d.verts d.adj d.vToX d.stride d.lx d.r (s + 1) = ps := by
        dsimp only [mappedAdjPairsRow, ps]
        have hnot : ¬ (d.r < s ∧ d.adj.getD (d.r * d.stride + s) 0 = 1) := fun h => hne1 h.2
        simp only [hnot, ↓reduceIte, List.append_nil]
      sep_step -- skip
      rw [← hps_nxt]
      sep_step -- s := s + 1
  · have hseq : s = d.lx := by wr_omega
    subst hseq
    sep_step -- return out

structure RefCollectAdjIn where
  verts : List ℕ
  adj : List ℕ
  vToX : List ℕ
  stride : ℕ
  lx : ℕ
  cnt : ℕ
  capRaw : ℕ

def refCollectMappedAdjSpec (ws : ℕ) : Spec RefCollectAdjIn where
  pre := fun d args =>
    ⨆ (pVerts : ℕ) (pAdj : ℕ) (pVToX : ℕ) (pRawA : ℕ) (pRawB : ℕ),
      ⌜args = [pVerts, pAdj, d.stride, d.lx, pVToX, pRawA, pRawB, d.cnt] ∧
        d.lx ≤ d.verts.length ∧ d.lx ≤ d.stride ∧
        d.adj.length = d.stride * d.stride ∧
        (∀ s < d.lx, d.verts.getD s 0 < d.vToX.length) ∧
        d.cnt + d.lx * d.lx ≤ d.capRaw ∧
        d.stride * d.stride + d.vToX.length + d.capRaw + 32 < 2 ^ ws ∧
        pRawA + d.capRaw ≤ 2 ^ ws ∧ pRawB + d.capRaw ≤ 2 ^ ws⌝ *
      Assn.list pVerts d.verts *
      Assn.list pAdj d.adj *
      Assn.list pVToX d.vToX *
      Assn.block (pRawA + d.cnt) (d.capRaw - d.cnt) *
      Assn.block (pRawB + d.cnt) (d.capRaw - d.cnt)
  post := fun d args out =>
    ⨆ (pVerts : ℕ) (pAdj : ℕ) (pVToX : ℕ) (pRawA : ℕ) (pRawB : ℕ),
      let ps := mappedAdjPairs d.verts d.adj d.vToX d.stride d.lx d.lx
      ⌜args = [pVerts, pAdj, d.stride, d.lx, pVToX, pRawA, pRawB, d.cnt] ∧
        out = d.cnt + ps.length⌝ *
      Assn.list pVerts d.verts *
      Assn.list pAdj d.adj *
      Assn.list pVToX d.vToX *
      Assn.list (pRawA + d.cnt) (ps.map Prod.fst) *
      Assn.block (pRawA + (d.cnt + ps.length)) (d.capRaw - (d.cnt + ps.length)) *
      Assn.list (pRawB + d.cnt) (ps.map Prod.snd) *
      Assn.block (pRawB + (d.cnt + ps.length)) (d.capRaw - (d.cnt + ps.length))

theorem refCollectMappedAdj_meets {ws : ℕ} {prog : Program} {f rowP : ℕ} {Krow : ℕ}
    (hf : prog.procs[f]? = some (refCollectMappedAdj rowP))
    (hrow : Meets ws prog rowP ((refCollectMappedRowSpec ws).withCost fun d _ => Krow * (d.lx - (d.r + 1)) + 30)) :
    Meets ws prog f ((refCollectMappedAdjSpec ws).withCost fun d _ =>
      (Krow + 80) * d.lx * d.lx + 80 * d.lx + 35) := by
  sep_enter d with hlv hls hadj hvlt hcap hws hpA_end hpB_end
  sep_words
  wr_set stepC := Krow * d.lx + 80 with hsc_def
  sep_apply (show Assn.block (pRawA + d.cnt) (d.capRaw - d.cnt) =
    Assn.list (pRawA + d.cnt) ((mappedAdjPairs d.verts d.adj d.vToX d.stride d.lx 0).map Prod.fst) *
    Assn.block (pRawA + (d.cnt + (mappedAdjPairs d.verts d.adj d.vToX d.stride d.lx 0).length))
      (d.capRaw - (d.cnt + (mappedAdjPairs d.verts d.adj d.vToX d.stride d.lx 0).length)) from by simp [mappedAdjPairs])
  sep_apply (show Assn.block (pRawB + d.cnt) (d.capRaw - d.cnt) =
    Assn.list (pRawB + d.cnt) ((mappedAdjPairs d.verts d.adj d.vToX d.stride d.lx 0).map Prod.snd) *
    Assn.block (pRawB + (d.cnt + (mappedAdjPairs d.verts d.adj d.vToX d.stride d.lx 0).length))
      (d.capRaw - (d.cnt + (mappedAdjPairs d.verts d.adj d.vToX d.stride d.lx 0).length)) from by simp [mappedAdjPairs])
  sep_step -- out := cnt
  sep_step -- r := 0
  sep_while (fun st : ℕ × ℕ × ℕ =>
    let r := st.1
    let ps := mappedAdjPairs d.verts d.adj d.vToX d.stride d.lx r
    (⟨[pVerts, pAdj, d.stride, d.lx, pVToX, pRawA, pRawB, d.cnt, d.cnt + ps.length, r, st.2.1, st.2.2],
      r ≤ d.lx,
      stepC * (d.lx - r) + 12,
      [Assn.list pVerts d.verts, Assn.list pAdj d.adj, Assn.list pVToX d.vToX,
       Assn.list (pRawA + d.cnt) (ps.map Prod.fst),
       Assn.block (pRawA + (d.cnt + ps.length)) (d.capRaw - (d.cnt + ps.length)),
       Assn.list (pRawB + d.cnt) (ps.map Prod.snd),
       Assn.block (pRawB + (d.cnt + ps.length)) (d.capRaw - (d.cnt + ps.length))]⟩ : SInv))
    (fun st => d.lx - st.1)
    from (0, 0, 0) with ⟨r, vr0, ur0⟩
  · wr_set ps := mappedAdjPairs d.verts d.adj d.vToX d.stride d.lx r
    have hr_lt : r < d.lx := by wr_omega
    have hps_le : ps.length ≤ r * d.lx := mappedAdjPairs_len_le _ _ _ _ _ r
    have hmul_le : (r + 1) * d.lx ≤ d.lx * d.lx := Nat.mul_le_mul_right d.lx (by wr_omega)
    have hmul_eq : (r + 1) * d.lx = r * d.lx + d.lx := by ring
    have hvr_lt : d.verts[r]'(by wr_omega) < d.vToX.length := by
      rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hvlt r hr_lt
    sep_step -- vr := mem[pVerts + r]
    subst vr
    sep_step -- ur := mem[pVToX + vr]
    subst ur
    have hur_eq : d.vToX[d.verts[r]'(by wr_omega)]'hvr_lt = d.vToX.getD (d.verts.getD r 0) 0 := by
      rw [List.getD_eq_getElem _ 0 (by wr_omega : r < d.verts.length), List.getD_eq_getElem _ 0 hvr_lt]
    rw [hur_eq]
    sep_step from (⟨d.verts, d.adj, d.vToX, d.stride, d.lx, r, d.cnt + ps.length, d.capRaw⟩ : RefCollectRowIn)
    wr_set rowPs := mappedAdjPairsRow d.verts d.adj d.vToX d.stride d.lx r d.lx
    have hA_m : Assn.list (pRawA + d.cnt) (ps.map Prod.fst) *
        Assn.list (pRawA + (d.cnt + ps.length)) (rowPs.map Prod.fst) =
        Assn.list (pRawA + d.cnt) ((mappedAdjPairs d.verts d.adj d.vToX d.stride d.lx (r + 1)).map Prod.fst) := by
      simp only [mappedAdjPairs, ps, rowPs, List.map_append, Assn.list_append, List.length_map]
      congr 2; wr_omega
    have hB_m : Assn.list (pRawB + d.cnt) (ps.map Prod.snd) *
        Assn.list (pRawB + (d.cnt + ps.length)) (rowPs.map Prod.snd) =
        Assn.list (pRawB + d.cnt) ((mappedAdjPairs d.verts d.adj d.vToX d.stride d.lx (r + 1)).map Prod.snd) := by
      simp only [mappedAdjPairs, ps, rowPs, List.map_append, Assn.list_append, List.length_map]
      congr 2; wr_omega
    sep_apply hA_m
    sep_apply hB_m
    have hlen_eq : d.cnt + ps.length + rowPs.length =
        d.cnt + (mappedAdjPairs d.verts d.adj d.vToX d.stride d.lx (r + 1)).length := by
      simp only [mappedAdjPairs, ps, rowPs, List.length_append]; wr_omega
    rw [hlen_eq]
    have hcr : (stepC : ℤ) * ((d.lx : ℤ) - ((r + 1 : ℕ) : ℤ)) + 12 ≤
        (stepC : ℤ) * ((d.lx : ℤ) - (r : ℤ)) + 12 - 16 - (Krow * (d.lx - (r + 1)) + 30 : ℕ) - 16 := by
      have hmul : (stepC : ℤ) * ((d.lx : ℤ) - (r : ℤ)) =
          (stepC : ℤ) * ((d.lx : ℤ) - ((r + 1 : ℕ) : ℤ)) + (stepC : ℤ) := by push_cast; ring
      have hk_le : Krow * (d.lx - (r + 1)) ≤ Krow * d.lx := Nat.mul_le_mul_left Krow (by wr_omega)
      rw [hmul, hsc_def]; push_cast; wr_linarith
    sep_step -- r := r + 1
  · have hreq : r = d.lx := by wr_omega
    subst hreq
    sep_step -- return out
  · dsimp only [stepC]; push_cast; wr_nlinarith

/-- Processes one appendix node `u` (`isApp[u] = 1`), appending its mapped edges via `collectAdjP`. -/
wram_def refCollectTorsoApp (collectAdjP : ℕ)
    (pClState, pLamIdx, pVToX, pRawA, pRawB, M, E, S_cl, u, cnt) {
  best := mem[pLamIdx + u]
  pEnt := pClState + u * S_cl + 1 + best * E
  kH := mem[pEnt + 1]
  cnt := collectAdjP(pEnt + 2, pEnt + 2 + M, M, kH, pVToX, pRawA, pRawB, cnt)
  return cnt
}

/-- Processes one prefix bag node `u` (`isApp[u] ≠ 1`), appending its mapped edges via `collectAdjP`. -/
wram_def refCollectTorsoBag (collectAdjP : ℕ)
    (pBagLen, pBag, pEdges, pVToX, pRawA, pRawB, B, u, cnt) {
  lx := mem[pBagLen + u]
  cnt := collectAdjP(pBag + u * B, pEdges + u * (B * B), B, lx, pVToX, pRawA, pRawB, cnt)
  return cnt
}

/-- Processes one node `u` of `lambdaGraph AT Tpref lam`, dispatching to `appP` or `bagP`. -/
wram_def refCollectTorsoOne (appP bagP : ℕ)
    (pIsApp, pBagLen, pBag, pEdges, pClState, pLamIdx,
     pVToX, pRawA, pRawB, B, M, E, S_cl, u, cnt) {
  app := mem[pIsApp + u]
  if app == 1 {
    cnt := appP(pClState, pLamIdx, pVToX, pRawA, pRawB, M, E, S_cl, u, cnt)
    return cnt
  } else {
    cnt := bagP(pBagLen, pBag, pEdges, pVToX, pRawA, pRawB, B, u, cnt)
    return cnt
  }
}

/-- Collects all normalized mapped edges of `lambdaGraph AT Tpref lam` over `pOrder[0..ordLen)`. -/
wram_def refCollectTorsoRaw (collectOneP : ℕ)
    (pOrder, ordLen, pIsApp, pBagLen, pBag, pEdges, pClState, pLamIdx,
     pVToX, pRawA, pRawB, B, M, E, S_cl) {
  cnt := 0
  i := 0
  while i < ordLen {
    u := mem[pOrder + i]
    cnt := collectOneP(pIsApp, pBagLen, pBag, pEdges, pClState, pLamIdx,
                       pVToX, pRawA, pRawB, B, M, E, S_cl, u, cnt)
    i := i + 1
  }
  return cnt
}

/-- Pure model of the raw edge pairs collected across `order[0..i)` in `refCollectTorsoRaw`. -/
noncomputable def torsoRawPairs (order isApp vToX : List ℕ) (B M : ℕ) (nodeGraph : ℕ → FinGraph) :
    ℕ → List (ℕ × ℕ)
  | 0 => []
  | i + 1 =>
    let u := order.getD i 0
    let H := nodeGraph u
    let stride := if isApp.getD u 0 = 1 then M else B
    torsoRawPairs order isApp vToX B M nodeGraph i ++
      mappedAdjPairs (H.verts.sort (· ≤ ·)) (encodeClAdj stride H) vToX stride H.verts.card H.verts.card

lemma torsoRawPairs_len_le (order isApp vToX : List ℕ) (B M : ℕ) (hBM : B ≤ M)
    (nodeGraph : ℕ → FinGraph)
    (hcard : ∀ i < order.length,
      let u := order.getD i 0
      (nodeGraph u).verts.card ≤ if isApp.getD u 0 = 1 then M else B) :
    ∀ k ≤ order.length, (torsoRawPairs order isApp vToX B M nodeGraph k).length ≤ k * (M * M)
  | 0, _ => by simp [torsoRawPairs]
  | k + 1, hk => by
    dsimp only [torsoRawPairs]
    rw [List.length_append]
    have ih := torsoRawPairs_len_le order isApp vToX B M hBM nodeGraph hcard k (by wr_omega)
    have hcu := hcard k (by wr_omega)
    have hcM : (nodeGraph (order.getD k 0)).verts.card ≤ M := by
      dsimp only at hcu; split_ifs at hcu <;> wr_omega
    have hmap := mappedAdjPairs_len_le
      ((nodeGraph (order.getD k 0)).verts.sort (· ≤ ·))
      (encodeClAdj (if isApp.getD (order.getD k 0) 0 = 1 then M else B) (nodeGraph (order.getD k 0)))
      vToX (if isApp.getD (order.getD k 0) 0 = 1 then M else B)
      (nodeGraph (order.getD k 0)).verts.card (nodeGraph (order.getD k 0)).verts.card
    have hsq : (nodeGraph (order.getD k 0)).verts.card * (nodeGraph (order.getD k 0)).verts.card ≤ M * M :=
      Nat.mul_le_mul hcM hcM
    have hmul : (k + 1) * (M * M) = k * (M * M) + M * M := by ring
    wr_omega

lemma mem_torsoRawPairs_iff (order isApp vToX : List ℕ) (B M : ℕ) (nodeGraph : ℕ → FinGraph) :
    ∀ k p, p ∈ torsoRawPairs order isApp vToX B M nodeGraph k ↔
      ∃ i < k,
        let u := order.getD i 0
        let H := nodeGraph u
        let stride := if isApp.getD u 0 = 1 then M else B
        p ∈ mappedAdjPairs (H.verts.sort (· ≤ ·)) (encodeClAdj stride H) vToX stride H.verts.card H.verts.card
  | 0, _ => by simp [torsoRawPairs]
  | k + 1, p => by
    simp only [torsoRawPairs, List.mem_append, mem_torsoRawPairs_iff order isApp vToX B M nodeGraph k]
    constructor
    · rintro (⟨i, hi, hp⟩ | hp)
      · exact ⟨i, by wr_omega, hp⟩
      · exact ⟨k, by wr_omega, hp⟩
    · rintro ⟨i, hi, hp⟩
      by_cases hik : i < k
      · exact Or.inl ⟨i, hik, hp⟩
      · have heq : i = k := by wr_omega
        subst heq; exact Or.inr hp

/-- Connects `torsoRawPairs` directly to the union of edges of `nodeGraph (order[i])` mapped by
`MarkSetRep n inX xToV vToX X`. -/
lemma mem_torsoRawPairs_finGraph_iff {n B M : ℕ} {order isApp inX xToV vToX : List ℕ}
    {X : Finset ℕ} {nodeGraph : ℕ → FinGraph}
    (hmark : MarkSetRep n inX xToV vToX X)
    (hnodes : ∀ i < order.length,
      let u := order.getD i 0
      let stride := if isApp.getD u 0 = 1 then M else B
      (nodeGraph u).IsCanonical ∧ (nodeGraph u).verts.card ≤ stride ∧ (nodeGraph u).verts ⊆ X)
    (a b : ℕ) :
    (a, b) ∈ torsoRawPairs order isApp vToX B M nodeGraph order.length ↔
      a < b ∧ a < xToV.length ∧ b < xToV.length ∧
      ∃ i < order.length, s(xToV.getD a 0, xToV.getD b 0) ∈ (nodeGraph (order.getD i 0)).edges := by
  rw [mem_torsoRawPairs_iff]
  constructor
  · rintro ⟨i, hi, hmem⟩
    obtain ⟨hcan, hcard, hsub⟩ := hnodes i hi
    obtain ⟨h1, h2, h3, h4⟩ := (mappedAdjPairs_finGraph_iff hcan hcard hmark hsub a b).mp hmem
    exact ⟨h1, h2, h3, i, hi, h4⟩
  · rintro ⟨h1, h2, h3, i, hi, h4⟩
    obtain ⟨hcan, hcard, hsub⟩ := hnodes i hi
    exact ⟨i, hi, (mappedAdjPairs_finGraph_iff hcan hcard hmark hsub a b).mpr ⟨h1, h2, h3, h4⟩⟩

private lemma clState_focus_entry_adj {c ell cap u best : ℕ} {X : Finset ℕ} {R : ClosureState}
    {clStateFlat : List ℕ} {qs : List (ℕ × FinGraph)} (pClState : ℕ)
    (hu : u < cap) (hcllen : clStateFlat.length = cap * clStateRowWords c ell)
    (hXleB : X.card ≤ ell + 1) (hqs_rep : ClStateRep c ell X qs R)
    (h0 : (flatRow clStateFlat (clStateRowWords c ell) u).getD 0 0 = qs.length)
    (htake : ((flatRow clStateFlat (clStateRowWords c ell) u).drop 1).take
      (qs.length * clEntryWords c ell) = encodeClState c ell qs)
    (hbest_lt : best < qs.length) :
    let Scl := clStateRowWords c ell
    let E := clEntryWords c ell
    let M := clMaxVerts c ell
    let pE := pClState + u * Scl + 1 + best * E
    let q := qs[best]'hbest_lt
    ∃ F : Assn,
      Assn.list pClState clStateFlat =
        flatFrameAtom F * Assn.list pE [q.1, q.2.verts.card] *
          Assn.list (pE + 2) (q.2.verts.sort (· ≤ ·)) *
          Assn.list (pE + 2 + M) (encodeClAdj M q.2) := by
  intro Scl E M pE q
  have hScl_pos : 2 ≤ Scl := clStateRowWords_ge_two c ell
  have hcard_all : ∀ p ∈ qs, p.2.verts.card ≤ M :=
    fun p hp => clEntryValid_card_le hXleB (hqs_rep.2.2 p hp)
  have hq_card : q.2.verts.card ≤ M := hcard_all q (List.getElem_mem hbest_lt)
  have henc_len : (encodeClState c ell qs).length = qs.length * E := encodeClState_length hcard_all
  have hrow_eq : flatRow clStateFlat Scl u =
      [qs.length] ++ encodeClState c ell qs ++
      ((flatRow clStateFlat Scl u).drop 1).drop (qs.length * E) := by
    have hrow_pos : 0 < (flatRow clStateFlat Scl u).length := by rw [flatRow_length hcllen hu]; wr_omega
    have h1 : flatRow clStateFlat Scl u =
        [(flatRow clStateFlat Scl u).getD 0 0] ++ (flatRow clStateFlat Scl u).drop 1 := by
      cases h : flatRow clStateFlat Scl u with
      | nil => simp [h] at hrow_pos
      | cons a tl => simp
    rw [h0] at h1
    conv_lhs => rw [h1, ← List.take_append_drop (qs.length * E) ((flatRow clStateFlat Scl u).drop 1), htake]
    simp
  have hrow_split : Assn.list (pClState + u * Scl) (flatRow clStateFlat Scl u) =
      Assn.list (pClState + u * Scl) [qs.length] *
      Assn.list (pClState + u * Scl + 1) (encodeClState c ell qs) *
      Assn.list (pClState + u * Scl + 1 + qs.length * E)
        (((flatRow clStateFlat Scl u).drop 1).drop (qs.length * E)) := by
    conv_lhs => rw [hrow_eq]
    rw [Assn.list_append, Assn.list_append, List.length_append, List.length_singleton, henc_len]
    congr 2; wr_omega
  have hfull := assn_flat_split_row pClState hcllen hu
  rw [hrow_split, assn_encodeClState_split_at (pClState + u * Scl + 1) hXleB hqs_rep.2.2 hbest_lt,
      assn_encodeClEntry_split pE hq_card] at hfull
  wr_set A1 := Assn.list pClState (clStateFlat.take (u * Scl))
  wr_set A2 := Assn.list (pClState + u * Scl) [qs.length]
  wr_set A3 := Assn.list (pClState + u * Scl + 1) (encodeClState c ell (qs.take best))
  wr_set B1 := Assn.list pE [q.1, q.2.verts.card]
  wr_set B2 := Assn.list (pE + 2) (q.2.verts.sort (· ≤ ·))
  wr_set A4 := Assn.list (pE + 2 + q.2.verts.card) (List.replicate (M - q.2.verts.card) 0)
  wr_set B3 := Assn.list (pE + 2 + M) (encodeClAdj M q.2)
  wr_set A5 := Assn.list (pClState + u * Scl + 1 + (best + 1) * E) (encodeClState c ell (qs.drop (best + 1)))
  wr_set A6 := Assn.list (pClState + u * Scl + 1 + qs.length * E) (((flatRow clStateFlat Scl u).drop 1).drop (qs.length * E))
  wr_set A7 := Assn.list (pClState + (u + 1) * Scl) (clStateFlat.drop ((u + 1) * Scl))
  refine ⟨A1 * A2 * A3 * A4 * A5 * A6 * A7, ?_⟩
  rw [flatFrameAtom_def, hfull]; ac_rfl

private lemma bag_focus_node_rt {cap B u : ℕ} {bagFlat : List ℕ} {S : Finset ℕ} (pBag : ℕ)
    (hu : u < cap) (hbaglen : bagFlat.length = cap * B) (hcard : S.card ≤ B)
    (hrow : flatRow bagFlat B u = encodeBagRow B S) :
    ∃ F : Assn,
      Assn.list pBag bagFlat =
        flatFrameAtom F * Assn.list (pBag + u * B) (S.sort (· ≤ ·)) := by
  have hfull := assn_flat_split_row pBag hbaglen hu
  rw [hrow] at hfull
  unfold encodeBagRow at hfull
  rw [Assn.list_append, Finset.length_sort] at hfull
  refine ⟨Assn.list pBag (bagFlat.take (u * B)) *
      Assn.list (pBag + u * B + S.card) (List.replicate (B - S.card) 0) *
      Assn.list (pBag + (u + 1) * B) (bagFlat.drop ((u + 1) * B)), ?_⟩
  rw [flatFrameAtom_def, hfull]; ac_rfl

private lemma edges_focus_node_rt {cap B u : ℕ} {edgesFlat : List ℕ} {H : FinGraph} (pEdges : ℕ)
    (hu : u < cap) (hedgelen : edgesFlat.length = cap * (B * B))
    (hrow : flatRow edgesFlat (B * B) u = encodeClAdj B H) :
    ∃ F : Assn,
      Assn.list pEdges edgesFlat =
        flatFrameAtom F * Assn.list (pEdges + u * (B * B)) (encodeClAdj B H) := by
  have hfull := assn_flat_split_row pEdges hedgelen hu
  rw [hrow] at hfull
  refine ⟨Assn.list pEdges (edgesFlat.take (u * (B * B))) *
      Assn.list (pEdges + (u + 1) * (B * B)) (edgesFlat.drop ((u + 1) * (B * B))), ?_⟩
  rw [flatFrameAtom_def, hfull]; ac_rfl

/-- Input data for `refCollectTorsoRaw` and `refExtractTorso`. -/
structure RefCollectTorsoIn where
  c : ℕ
  ell : ℕ
  cap : ℕ
  n : ℕ
  capRaw : ℕ
  order : List ℕ
  isApp : List ℕ
  blList : List ℕ
  bagFlat : List ℕ
  edgesFlat : List ℕ
  clStateFlat : List ℕ
  lamIdx : List ℕ
  vToX : List ℕ
  nodeGraph : ℕ → FinGraph
  appAdh : ℕ → Finset ℕ
  appR : ℕ → ClosureState
  appQs : ℕ → List (ℕ × FinGraph)

def RefCollectTorsoIn.Pre (ws : ℕ) (d : RefCollectTorsoIn) : Prop :=
  let B := d.ell + 1
  let M := clMaxVerts d.c d.ell
  let E := clEntryWords d.c d.ell
  let S_cl := clStateRowWords d.c d.ell
  d.isApp.length = d.cap ∧ d.blList.length = d.cap ∧
  d.bagFlat.length = d.cap * B ∧ d.edgesFlat.length = d.cap * (B * B) ∧
  d.clStateFlat.length = d.cap * S_cl ∧ d.lamIdx.length = d.cap ∧
  d.vToX.length = d.n ∧
  d.order.length * (M * M) ≤ d.capRaw ∧
  (∀ i < d.order.length,
    let u := d.order.getD i 0
    u < d.cap ∧
    (∀ v ∈ (d.nodeGraph u).verts, v < d.n) ∧
    (d.isApp.getD u 0 = 1 →
      let best := d.lamIdx.getD u 0
      (d.appAdh u).card ≤ B ∧
      ClStateRep d.c d.ell (d.appAdh u) (d.appQs u) (d.appR u) ∧
      (flatRow d.clStateFlat S_cl u).getD 0 0 = (d.appQs u).length ∧
      ((flatRow d.clStateFlat S_cl u).drop 1).take ((d.appQs u).length * E) =
        encodeClState d.c d.ell (d.appQs u) ∧
      ∃ hlt : best < (d.appQs u).length, ((d.appQs u)[best]'hlt).2 = d.nodeGraph u) ∧
    (d.isApp.getD u 0 ≠ 1 →
      (d.nodeGraph u).verts.card ≤ B ∧
      d.blList.getD u 0 = (d.nodeGraph u).verts.card ∧
      flatRow d.bagFlat B u = encodeBagRow B (d.nodeGraph u).verts ∧
      flatRow d.edgesFlat (B * B) u = encodeClAdj B (d.nodeGraph u))) ∧
  d.order.length + d.cap * (B * B) + d.cap * S_cl + M * M + d.n + d.capRaw + 64 < 2 ^ ws

def refCollectTorsoRawSpec (ws : ℕ) : Spec RefCollectTorsoIn where
  pre := fun d args =>
    ⨆ (pOrder : ℕ) (pIsApp : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ)
      (pClState : ℕ) (pLamIdx : ℕ) (pVToX : ℕ) (pRawA : ℕ) (pRawB : ℕ),
      let B := d.ell + 1
      let M := clMaxVerts d.c d.ell
      let E := clEntryWords d.c d.ell
      let S_cl := clStateRowWords d.c d.ell
      ⌜args = [pOrder, d.order.length, pIsApp, pBagLen, pBag, pEdges, pClState, pLamIdx,
          pVToX, pRawA, pRawB, B, M, E, S_cl] ∧
        d.Pre ws ∧
        pRawA + d.capRaw ≤ 2 ^ ws ∧ pRawB + d.capRaw ≤ 2 ^ ws⌝ *
      Assn.list pOrder d.order *
      Assn.list pIsApp d.isApp *
      Assn.list pBagLen d.blList *
      Assn.list pBag d.bagFlat *
      Assn.list pEdges d.edgesFlat *
      Assn.list pClState d.clStateFlat *
      Assn.list pLamIdx d.lamIdx *
      Assn.list pVToX d.vToX *
      Assn.block pRawA d.capRaw *
      Assn.block pRawB d.capRaw
  post := fun d args mRaw =>
    ⨆ (pOrder : ℕ) (pIsApp : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ)
      (pClState : ℕ) (pLamIdx : ℕ) (pVToX : ℕ) (pRawA : ℕ) (pRawB : ℕ),
      let B := d.ell + 1
      let M := clMaxVerts d.c d.ell
      let E := clEntryWords d.c d.ell
      let S_cl := clStateRowWords d.c d.ell
      let ps := torsoRawPairs d.order d.isApp d.vToX B M d.nodeGraph d.order.length
      ⌜args = [pOrder, d.order.length, pIsApp, pBagLen, pBag, pEdges, pClState, pLamIdx,
          pVToX, pRawA, pRawB, B, M, E, S_cl] ∧
        mRaw = ps.length ∧ ps.length ≤ d.capRaw⌝ *
      Assn.list pOrder d.order *
      Assn.list pIsApp d.isApp *
      Assn.list pBagLen d.blList *
      Assn.list pBag d.bagFlat *
      Assn.list pEdges d.edgesFlat *
      Assn.list pClState d.clStateFlat *
      Assn.list pLamIdx d.lamIdx *
      Assn.list pVToX d.vToX *
      Assn.list pRawA (ps.map Prod.fst) *
      Assn.block (pRawA + ps.length) (d.capRaw - ps.length) *
      Assn.list pRawB (ps.map Prod.snd) *
      Assn.block (pRawB + ps.length) (d.capRaw - ps.length)

structure RefCollectOneIn where
  base : RefCollectTorsoIn
  u : ℕ
  cnt : ℕ

def refCollectTorsoOneSpec (ws : ℕ) : Spec RefCollectOneIn where
  pre := fun d args =>
    ⨆ (pIsApp : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ)
      (pClState : ℕ) (pLamIdx : ℕ) (pVToX : ℕ) (pRawA : ℕ) (pRawB : ℕ),
      let B := d.base.ell + 1
      let M := clMaxVerts d.base.c d.base.ell
      let E := clEntryWords d.base.c d.base.ell
      let S_cl := clStateRowWords d.base.c d.base.ell
      ⌜args = [pIsApp, pBagLen, pBag, pEdges, pClState, pLamIdx,
          pVToX, pRawA, pRawB, B, M, E, S_cl, d.u, d.cnt] ∧
        d.base.isApp.length = d.base.cap ∧ d.base.blList.length = d.base.cap ∧
        d.base.bagFlat.length = d.base.cap * B ∧ d.base.edgesFlat.length = d.base.cap * (B * B) ∧
        d.base.clStateFlat.length = d.base.cap * S_cl ∧ d.base.lamIdx.length = d.base.cap ∧
        d.base.vToX.length = d.base.n ∧
        d.u < d.base.cap ∧ d.cnt + M * M ≤ d.base.capRaw ∧
        (∀ v ∈ (d.base.nodeGraph d.u).verts, v < d.base.n) ∧
        (d.base.isApp.getD d.u 0 = 1 →
          let best := d.base.lamIdx.getD d.u 0
          (d.base.appAdh d.u).card ≤ B ∧
          ClStateRep d.base.c d.base.ell (d.base.appAdh d.u) (d.base.appQs d.u) (d.base.appR d.u) ∧
          (flatRow d.base.clStateFlat S_cl d.u).getD 0 0 = (d.base.appQs d.u).length ∧
          ((flatRow d.base.clStateFlat S_cl d.u).drop 1).take ((d.base.appQs d.u).length * E) =
            encodeClState d.base.c d.base.ell (d.base.appQs d.u) ∧
          ∃ hlt : best < (d.base.appQs d.u).length, ((d.base.appQs d.u)[best]'hlt).2 = d.base.nodeGraph d.u) ∧
        (d.base.isApp.getD d.u 0 ≠ 1 →
          (d.base.nodeGraph d.u).verts.card ≤ B ∧
          d.base.blList.getD d.u 0 = (d.base.nodeGraph d.u).verts.card ∧
          flatRow d.base.bagFlat B d.u = encodeBagRow B (d.base.nodeGraph d.u).verts ∧
          flatRow d.base.edgesFlat (B * B) d.u = encodeClAdj B (d.base.nodeGraph d.u)) ∧
        d.base.cap * (B * B) + d.base.cap * S_cl + M * M + d.base.n + d.base.capRaw + 64 < 2 ^ ws ∧
        pRawA + d.base.capRaw ≤ 2 ^ ws ∧ pRawB + d.base.capRaw ≤ 2 ^ ws⌝ *
      Assn.list pIsApp d.base.isApp *
      Assn.list pBagLen d.base.blList *
      Assn.list pBag d.base.bagFlat *
      Assn.list pEdges d.base.edgesFlat *
      Assn.list pClState d.base.clStateFlat *
      Assn.list pLamIdx d.base.lamIdx *
      Assn.list pVToX d.base.vToX *
      Assn.block (pRawA + d.cnt) (d.base.capRaw - d.cnt) *
      Assn.block (pRawB + d.cnt) (d.base.capRaw - d.cnt)
  post := fun d args out =>
    ⨆ (pIsApp : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ)
      (pClState : ℕ) (pLamIdx : ℕ) (pVToX : ℕ) (pRawA : ℕ) (pRawB : ℕ),
      let B := d.base.ell + 1
      let M := clMaxVerts d.base.c d.base.ell
      let E := clEntryWords d.base.c d.base.ell
      let S_cl := clStateRowWords d.base.c d.base.ell
      let H := d.base.nodeGraph d.u
      let stride := if d.base.isApp.getD d.u 0 = 1 then M else B
      let ps := mappedAdjPairs (H.verts.sort (· ≤ ·)) (encodeClAdj stride H) d.base.vToX stride H.verts.card H.verts.card
      ⌜args = [pIsApp, pBagLen, pBag, pEdges, pClState, pLamIdx,
          pVToX, pRawA, pRawB, B, M, E, S_cl, d.u, d.cnt] ∧
        out = d.cnt + ps.length⌝ *
      Assn.list pIsApp d.base.isApp *
      Assn.list pBagLen d.base.blList *
      Assn.list pBag d.base.bagFlat *
      Assn.list pEdges d.base.edgesFlat *
      Assn.list pClState d.base.clStateFlat *
      Assn.list pLamIdx d.base.lamIdx *
      Assn.list pVToX d.base.vToX *
      Assn.list (pRawA + d.cnt) (ps.map Prod.fst) *
      Assn.block (pRawA + (d.cnt + ps.length)) (d.base.capRaw - (d.cnt + ps.length)) *
      Assn.list (pRawB + d.cnt) (ps.map Prod.snd) *
      Assn.block (pRawB + (d.cnt + ps.length)) (d.base.capRaw - (d.cnt + ps.length))

def refCollectTorsoAppSpec (ws : ℕ) : Spec RefCollectOneIn where
  pre := fun d args =>
    ⨆ (pClState : ℕ) (pLamIdx : ℕ) (pVToX : ℕ) (pRawA : ℕ) (pRawB : ℕ),
      let B := d.base.ell + 1
      let M := clMaxVerts d.base.c d.base.ell
      let E := clEntryWords d.base.c d.base.ell
      let S_cl := clStateRowWords d.base.c d.base.ell
      let best := d.base.lamIdx.getD d.u 0
      ⌜args = [pClState, pLamIdx, pVToX, pRawA, pRawB, M, E, S_cl, d.u, d.cnt] ∧
        d.base.clStateFlat.length = d.base.cap * S_cl ∧ d.base.lamIdx.length = d.base.cap ∧
        d.base.vToX.length = d.base.n ∧
        d.u < d.base.cap ∧ d.cnt + M * M ≤ d.base.capRaw ∧
        (∀ v ∈ (d.base.nodeGraph d.u).verts, v < d.base.n) ∧
        (d.base.appAdh d.u).card ≤ B ∧
        ClStateRep d.base.c d.base.ell (d.base.appAdh d.u) (d.base.appQs d.u) (d.base.appR d.u) ∧
        (flatRow d.base.clStateFlat S_cl d.u).getD 0 0 = (d.base.appQs d.u).length ∧
        ((flatRow d.base.clStateFlat S_cl d.u).drop 1).take ((d.base.appQs d.u).length * E) =
          encodeClState d.base.c d.base.ell (d.base.appQs d.u) ∧
        (∃ hlt : best < (d.base.appQs d.u).length, ((d.base.appQs d.u)[best]'hlt).2 = d.base.nodeGraph d.u) ∧
        d.base.cap * S_cl + M * M + d.base.n + d.base.capRaw + 64 < 2 ^ ws ∧
        pRawA + d.base.capRaw ≤ 2 ^ ws ∧ pRawB + d.base.capRaw ≤ 2 ^ ws⌝ *
      Assn.list pClState d.base.clStateFlat *
      Assn.list pLamIdx d.base.lamIdx *
      Assn.list pVToX d.base.vToX *
      Assn.block (pRawA + d.cnt) (d.base.capRaw - d.cnt) *
      Assn.block (pRawB + d.cnt) (d.base.capRaw - d.cnt)
  post := fun d args out =>
    ⨆ (pClState : ℕ) (pLamIdx : ℕ) (pVToX : ℕ) (pRawA : ℕ) (pRawB : ℕ),
      let M := clMaxVerts d.base.c d.base.ell
      let E := clEntryWords d.base.c d.base.ell
      let S_cl := clStateRowWords d.base.c d.base.ell
      let H := d.base.nodeGraph d.u
      let ps := mappedAdjPairs (H.verts.sort (· ≤ ·)) (encodeClAdj M H) d.base.vToX M H.verts.card H.verts.card
      ⌜args = [pClState, pLamIdx, pVToX, pRawA, pRawB, M, E, S_cl, d.u, d.cnt] ∧
        out = d.cnt + ps.length⌝ *
      Assn.list pClState d.base.clStateFlat *
      Assn.list pLamIdx d.base.lamIdx *
      Assn.list pVToX d.base.vToX *
      Assn.list (pRawA + d.cnt) (ps.map Prod.fst) *
      Assn.block (pRawA + (d.cnt + ps.length)) (d.base.capRaw - (d.cnt + ps.length)) *
      Assn.list (pRawB + d.cnt) (ps.map Prod.snd) *
      Assn.block (pRawB + (d.cnt + ps.length)) (d.base.capRaw - (d.cnt + ps.length))

theorem refCollectTorsoApp_meets {ws : ℕ} {prog : Program} {f collectAdjP : ℕ} {Kadj : ℕ}
    (hf : prog.procs[f]? = some (refCollectTorsoApp collectAdjP))
    (hadj : Meets ws prog collectAdjP ((refCollectMappedAdjSpec ws).withCost fun d _ =>
      Kadj * (d.lx * d.lx + 1))) :
    Meets ws prog f ((refCollectTorsoAppSpec ws).withCost fun d _ =>
      Kadj * (clMaxVerts d.base.c d.base.ell * clMaxVerts d.base.c d.base.ell + 1) + 55) := by
  sep_enter d with hcllen hlamlen hvlen hu_cap hcnt_cap hverts_n
    hadhB hqs_rep h0 htake hbest_ex hws hpA_end hpB_end
  sep_words
  rcases hbest_ex with ⟨hbest_lt, hgeq⟩
  wr_set M := clMaxVerts d.base.c d.base.ell
  wr_set E := clEntryWords d.base.c d.base.ell
  wr_set S_cl := clStateRowWords d.base.c d.base.ell
  wr_set H := d.base.nodeGraph d.u
  wr_set best := d.base.lamIdx.getD d.u 0
  have hM_pos : 1 ≤ M := by dsimp only [M, clMaxVerts]; wr_omega
  have hMM_pos : 1 ≤ M * M := Nat.mul_pos hM_pos hM_pos
  have hS_pos : 2 ≤ S_cl := clStateRowWords_ge_two d.base.c d.base.ell
  have hE_def : E = 2 + M + M * M := rfl
  have hcap_pos : 1 ≤ d.base.cap := by wr_omega
  have hbest_eq : d.base.lamIdx[d.u]'(by wr_omega) = best := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  have hH_card : H.verts.card ≤ M := by
    rw [← hgeq]; exact clEntryValid_card_le hadhB (hqs_rep.2.2 _ (List.getElem_mem hbest_lt))
  have hqs_le : (d.base.appQs d.u).length ≤ clMaxStates d.base.c d.base.ell := clStateRep_length_le hadhB hqs_rep
  have hpCl_end : pClState + d.base.cap * S_cl ≤ 2 ^ ws := by
    have := ‹d.base.clStateFlat ≠ [] → pClState + d.base.clStateFlat.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by rw [hcllen]; exact Nat.mul_pos hcap_pos (by wr_omega)))
    rwa [hcllen] at this
  have hbest_lt' : best < (d.base.appQs d.u).length := hbest_lt
  have hbestE_lt : (best + 1) * E ≤ clMaxStates d.base.c d.base.ell * E := Nat.mul_le_mul_right E (by wr_omega)
  have hbestE_eq : (best + 1) * E = best * E + E := by ring
  have huS_le : (d.u + 1) * S_cl ≤ d.base.cap * S_cl := Nat.mul_le_mul_right S_cl hu_cap
  have huS_eq : (d.u + 1) * S_cl = d.u * S_cl + S_cl := by ring
  have hS_def : S_cl = 1 + clMaxStates d.base.c d.base.ell * E := rfl
  have huS_ws : d.u * S_cl < 2 ^ ws := by wr_omega
  have hbestE_ws : best * E < 2 ^ ws := by wr_omega
  have hpEnt_end : pClState + d.u * S_cl + 1 + best * E + E ≤ 2 ^ ws := by wr_omega
  have hpEnt_ws : pClState + d.u * S_cl + 1 + best * E < 2 ^ ws := by wr_omega
  have hpEnt1_ws : pClState + d.u * S_cl + 1 + best * E + 1 < 2 ^ ws := by wr_omega
  have hpEnt2_ws : pClState + d.u * S_cl + 1 + best * E + 2 < 2 ^ ws := by wr_omega
  have hpEnt2M_ws : pClState + d.u * S_cl + 1 + best * E + 2 + M < 2 ^ ws := by wr_omega
  sep_step -- best := mem[pLamIdx + u]
  have hbest_sub : best_1 = best := hbest_1.trans hbest_eq
  subst hbest_sub
  sep_step -- pEnt := pClState + u * S_cl + 1 + best * E
  obtain ⟨Fcl, hFcl0⟩ := clState_focus_entry_adj (c := d.base.c) (ell := d.base.ell) pClState hu_cap hcllen hadhB hqs_rep h0 htake hbest_lt
  have hFcl : Assn.list pClState d.base.clStateFlat =
      flatFrameAtom Fcl * Assn.list pEnt [((d.base.appQs d.u)[best]'hbest_lt).1, H.verts.card] *
      Assn.list (pEnt + 2) (H.verts.sort (· ≤ ·)) *
      Assn.list (pEnt + 2 + M) (encodeClAdj M H) := by
    rw [hgeq] at hFcl0
    have hpE : pClState + d.u * clStateRowWords d.base.c d.base.ell + 1 + best * clEntryWords d.base.c d.base.ell = pEnt := hpEnt.symm
    rw [hpE] at hFcl0
    exact hFcl0
  sep_apply hFcl
  sep_step -- kH := mem[pEnt + 1]
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hkH
  subst kH
  have hsort_len : H.verts.card ≤ (H.verts.sort (· ≤ ·)).length := by rw [Finset.length_sort]
  have hv_lt : ∀ s < H.verts.card, (H.verts.sort (· ≤ ·)).getD s 0 < d.base.vToX.length := fun s hs => by
    have hs' : s < (H.verts.sort (· ≤ ·)).length := by rw [Finset.length_sort]; exact hs
    rw [List.getD_eq_getElem _ 0 hs', hvlen]
    exact hverts_n _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hs'))
  have hcap_nxt : d.cnt + H.verts.card * H.verts.card ≤ d.base.capRaw := by
    have : H.verts.card * H.verts.card ≤ M * M := Nat.mul_le_mul hH_card hH_card; wr_omega
  have hadj_len : (encodeClAdj M H).length = M * M := encodeClAdj_length M H
  have hws_adj : M * M + d.base.vToX.length + d.base.capRaw + 32 < 2 ^ ws := by
    have h1 : M * M + d.base.n + d.base.capRaw + 32 < 2 ^ ws := by dsimp only [M] at hws ⊢; wr_omega
    wr_omega
  sep_step from (⟨H.verts.sort (· ≤ ·), encodeClAdj M H, d.base.vToX, M, H.verts.card, d.cnt, d.base.capRaw⟩ : RefCollectAdjIn)
  sep_apply hFcl.symm
  have hcost_le : Kadj * (H.verts.card * H.verts.card + 1) ≤ Kadj * (M * M + 1) :=
    Nat.mul_le_mul_left Kadj (by have := Nat.mul_le_mul hH_card hH_card; wr_omega)
  sep_step -- return cnt

def refCollectTorsoBagSpec (ws : ℕ) : Spec RefCollectOneIn where
  pre := fun d args =>
    ⨆ (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ) (pVToX : ℕ) (pRawA : ℕ) (pRawB : ℕ),
      let B := d.base.ell + 1
      ⌜args = [pBagLen, pBag, pEdges, pVToX, pRawA, pRawB, B, d.u, d.cnt] ∧
        d.base.blList.length = d.base.cap ∧ d.base.bagFlat.length = d.base.cap * B ∧
        d.base.edgesFlat.length = d.base.cap * (B * B) ∧ d.base.vToX.length = d.base.n ∧
        d.u < d.base.cap ∧ d.cnt + B * B ≤ d.base.capRaw ∧
        (∀ v ∈ (d.base.nodeGraph d.u).verts, v < d.base.n) ∧
        (d.base.nodeGraph d.u).verts.card ≤ B ∧
        d.base.blList.getD d.u 0 = (d.base.nodeGraph d.u).verts.card ∧
        flatRow d.base.bagFlat B d.u = encodeBagRow B (d.base.nodeGraph d.u).verts ∧
        flatRow d.base.edgesFlat (B * B) d.u = encodeClAdj B (d.base.nodeGraph d.u) ∧
        d.base.cap * (B * B) + B * B + d.base.n + d.base.capRaw + 64 < 2 ^ ws ∧
        pRawA + d.base.capRaw ≤ 2 ^ ws ∧ pRawB + d.base.capRaw ≤ 2 ^ ws⌝ *
      Assn.list pBagLen d.base.blList *
      Assn.list pBag d.base.bagFlat *
      Assn.list pEdges d.base.edgesFlat *
      Assn.list pVToX d.base.vToX *
      Assn.block (pRawA + d.cnt) (d.base.capRaw - d.cnt) *
      Assn.block (pRawB + d.cnt) (d.base.capRaw - d.cnt)
  post := fun d args out =>
    ⨆ (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ) (pVToX : ℕ) (pRawA : ℕ) (pRawB : ℕ),
      let B := d.base.ell + 1
      let H := d.base.nodeGraph d.u
      let ps := mappedAdjPairs (H.verts.sort (· ≤ ·)) (encodeClAdj B H) d.base.vToX B H.verts.card H.verts.card
      ⌜args = [pBagLen, pBag, pEdges, pVToX, pRawA, pRawB, B, d.u, d.cnt] ∧
        out = d.cnt + ps.length⌝ *
      Assn.list pBagLen d.base.blList *
      Assn.list pBag d.base.bagFlat *
      Assn.list pEdges d.base.edgesFlat *
      Assn.list pVToX d.base.vToX *
      Assn.list (pRawA + d.cnt) (ps.map Prod.fst) *
      Assn.block (pRawA + (d.cnt + ps.length)) (d.base.capRaw - (d.cnt + ps.length)) *
      Assn.list (pRawB + d.cnt) (ps.map Prod.snd) *
      Assn.block (pRawB + (d.cnt + ps.length)) (d.base.capRaw - (d.cnt + ps.length))

theorem refCollectTorsoBag_meets {ws : ℕ} {prog : Program} {f collectAdjP : ℕ} {Kadj : ℕ}
    (hf : prog.procs[f]? = some (refCollectTorsoBag collectAdjP))
    (hadj : Meets ws prog collectAdjP ((refCollectMappedAdjSpec ws).withCost fun d _ =>
      Kadj * (d.lx * d.lx + 1))) :
    Meets ws prog f ((refCollectTorsoBagSpec ws).withCost fun d _ =>
      Kadj * ((d.base.ell + 1) * (d.base.ell + 1) + 1) + 55) := by
  sep_enter d with hbllen hbaglen hedgelen hvlen hu_cap hcnt_cap hverts_n
    hH_card hblu hbagu hedgu hws hpA_end hpB_end
  sep_words
  wr_set B := d.base.ell + 1
  wr_set H := d.base.nodeGraph d.u
  have hcap_pos : 1 ≤ d.base.cap := by wr_omega
  have hB_pos : 1 ≤ B := by wr_omega
  have hB_le_BB : B ≤ B * B := Nat.le_mul_self B
  have hcapB_le : d.base.cap * B ≤ d.base.cap * (B * B) := Nat.mul_le_mul_left d.base.cap hB_le_BB
  have hpBag_end : pBag + d.base.cap * B ≤ 2 ^ ws := by
    have := ‹d.base.bagFlat ≠ [] → pBag + d.base.bagFlat.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by rw [hbaglen]; exact Nat.mul_pos hcap_pos hB_pos))
    rwa [hbaglen] at this
  have hpEdg_end : pEdges + d.base.cap * (B * B) ≤ 2 ^ ws := by
    have := ‹d.base.edgesFlat ≠ [] → pEdges + d.base.edgesFlat.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by rw [hedgelen]; exact Nat.mul_pos hcap_pos (Nat.mul_pos hB_pos hB_pos)))
    rwa [hedgelen] at this
  have huB_lt : d.u * B < d.base.cap * B := Nat.mul_lt_mul_of_pos_right hu_cap hB_pos
  have huBB_lt : d.u * (B * B) < d.base.cap * (B * B) := Nat.mul_lt_mul_of_pos_right hu_cap (Nat.mul_pos hB_pos hB_pos)
  sep_step -- lx := mem[pBagLen + u]
  have hlx_eq : lx = H.verts.card := by rw [hlx, ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hblu
  subst hlx_eq
  obtain ⟨Fbag, hFbag⟩ := bag_focus_node_rt pBag hu_cap hbaglen hH_card hbagu
  obtain ⟨Fedg, hFedg⟩ := edges_focus_node_rt pEdges hu_cap hedgelen hedgu
  sep_apply hFbag
  sep_apply hFedg
  have hsort_len : H.verts.card ≤ (H.verts.sort (· ≤ ·)).length := by rw [Finset.length_sort]
  have hv_lt : ∀ s < H.verts.card, (H.verts.sort (· ≤ ·)).getD s 0 < d.base.vToX.length := fun s hs => by
    have hs' : s < (H.verts.sort (· ≤ ·)).length := by rw [Finset.length_sort]; exact hs
    rw [List.getD_eq_getElem _ 0 hs', hvlen]
    exact hverts_n _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hs'))
  have hcap_nxt : d.cnt + H.verts.card * H.verts.card ≤ d.base.capRaw := by
    have : H.verts.card * H.verts.card ≤ B * B := Nat.mul_le_mul hH_card hH_card; wr_omega
  have hadj_len : (encodeClAdj B H).length = B * B := encodeClAdj_length B H
  have hws_adj : B * B + d.base.vToX.length + d.base.capRaw + 32 < 2 ^ ws := by wr_omega
  sep_step from (⟨H.verts.sort (· ≤ ·), encodeClAdj B H, d.base.vToX, B, H.verts.card, d.cnt, d.base.capRaw⟩ : RefCollectAdjIn)
  sep_apply hFedg.symm
  sep_apply hFbag.symm
  have hcost_le : Kadj * (H.verts.card * H.verts.card + 1) ≤ Kadj * (B * B + 1) :=
    Nat.mul_le_mul_left Kadj (by have := Nat.mul_le_mul hH_card hH_card; wr_omega)
  sep_step -- return cnt

theorem refCollectTorsoOne_meets {ws : ℕ} {prog : Program} {f appP bagP : ℕ} {Kapp Kbag : ℕ}
    (hf : prog.procs[f]? = some (refCollectTorsoOne appP bagP))
    (happM : Meets ws prog appP ((refCollectTorsoAppSpec ws).withCost fun d _ =>
      Kapp * (clMaxVerts d.base.c d.base.ell * clMaxVerts d.base.c d.base.ell + 1)))
    (hbagM : Meets ws prog bagP ((refCollectTorsoBagSpec ws).withCost fun d _ =>
      Kbag * ((d.base.ell + 1) * (d.base.ell + 1) + 1))) :
    Meets ws prog f ((refCollectTorsoOneSpec ws).withCost fun d _ =>
      (Kapp + Kbag + 60) * (clMaxVerts d.base.c d.base.ell * clMaxVerts d.base.c d.base.ell + 1)) := by
  sep_enter d with happlen hbllen hbaglen hedgelen hcllen hlamlen hvlen hu_cap hcnt_cap hverts_n
    happ_data hbag_data hws hpA_end hpB_end
  sep_words
  wr_set B := d.base.ell + 1
  wr_set M := clMaxVerts d.base.c d.base.ell
  have hBM : B ≤ M := by dsimp only [B, M, clMaxVerts]; wr_omega
  have hBB_le_MM : B * B ≤ M * M := Nat.mul_le_mul hBM hBM
  sep_step -- app := mem[pIsApp + u]
  have happ_eq : d.base.isApp[d.u]'(by wr_omega) = d.base.isApp.getD d.u 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  have happ_sub : app = d.base.isApp.getD d.u 0 := happ.trans happ_eq
  subst happ_sub
  sep_step -- if app == 1
  · obtain ⟨hadhB, hqs_rep, h0, htake, hbest_ex⟩ := happ_data hcond
    have hws_A : d.base.cap * clStateRowWords d.base.c d.base.ell +
        clMaxVerts d.base.c d.base.ell * clMaxVerts d.base.c d.base.ell +
        d.base.n + d.base.capRaw + 64 < 2 ^ ws := by
      dsimp only [B, M] at hws; wr_omega
    sep_step from d
    have hstr : (if d.base.isApp.getD d.u 0 = 1 then M else B) = M :=
      ite_eq_left_iff.mpr fun h => absurd hcond h
    simp only [hstr]
    have hcr : Kapp * (clMaxVerts d.base.c d.base.ell * clMaxVerts d.base.c d.base.ell + 1) + 60 ≤
        (Kapp + Kbag + 60) * (M * M + 1) := by
      change Kapp * (M * M + 1) + 60 ≤ (Kapp + Kbag + 60) * (M * M + 1)
      have h1 : 60 ≤ 60 * (M * M + 1) := Nat.le_mul_of_pos_right 60 (by wr_omega)
      have h2 : (Kapp + Kbag + 60) * (M * M + 1) = Kapp * (M * M + 1) + Kbag * (M * M + 1) + 60 * (M * M + 1) := by ring
      wr_omega
    sep_step -- return cnt
  · obtain ⟨hH_card, hblu, hbagu, hedgu⟩ := hbag_data hcond
    have hcnt_B : d.cnt + (d.base.ell + 1) * (d.base.ell + 1) ≤ d.base.capRaw := by
      dsimp only [B, M] at hcnt_cap hBB_le_MM; wr_omega
    have hws_B : d.base.cap * ((d.base.ell + 1) * (d.base.ell + 1)) +
        (d.base.ell + 1) * (d.base.ell + 1) + d.base.n + d.base.capRaw + 64 < 2 ^ ws := by
      dsimp only [B, M] at hws hBB_le_MM; wr_omega
    sep_step from d
    have hstr : (if d.base.isApp.getD d.u 0 = 1 then M else B) = B :=
      ite_eq_right_iff.mpr fun h => absurd h hcond
    simp only [hstr]
    have hcr : Kbag * ((d.base.ell + 1) * (d.base.ell + 1) + 1) + 60 ≤
        (Kapp + Kbag + 60) * (M * M + 1) := by
      have h0 : Kbag * ((d.base.ell + 1) * (d.base.ell + 1) + 1) ≤ Kbag * (M * M + 1) :=
        Nat.mul_le_mul_left Kbag (by dsimp only [B] at hBB_le_MM; wr_omega)
      have h1 : 60 ≤ 60 * (M * M + 1) := Nat.le_mul_of_pos_right 60 (by wr_omega)
      have h2 : (Kapp + Kbag + 60) * (M * M + 1) = Kapp * (M * M + 1) + Kbag * (M * M + 1) + 60 * (M * M + 1) := by ring
      wr_omega
    sep_step -- return cnt

theorem refCollectTorsoRaw_meets {ws : ℕ} {prog : Program} {f collectOneP : ℕ} {Kone : ℕ}
    (hf : prog.procs[f]? = some (refCollectTorsoRaw collectOneP))
    (hone : Meets ws prog collectOneP ((refCollectTorsoOneSpec ws).withCost fun d _ =>
      Kone * (clMaxVerts d.base.c d.base.ell * clMaxVerts d.base.c d.base.ell + 1))) :
    Meets ws prog f ((refCollectTorsoRawSpec ws).withCost fun d _ =>
      d.order.length * (Kone * (clMaxVerts d.c d.ell * clMaxVerts d.c d.ell + 1) + 45) + 45) := by
  sep_enter d with hpre hpA_end hpB_end
  sep_words
  wr_set B := d.ell + 1
  wr_set M := clMaxVerts d.c d.ell
  wr_set E := clEntryWords d.c d.ell
  wr_set S_cl := clStateRowWords d.c d.ell
  rcases hpre with ⟨happlen, hbllen, hbaglen, hedgelen, hcllen, hlamlen, hvlen, hcapRaw, hnodes, hws⟩
  have hBM : B ≤ M := by dsimp only [B, M, clMaxVerts]; wr_omega
  have hcard_all : ∀ i < d.order.length,
      (d.nodeGraph (d.order.getD i 0)).verts.card ≤ if d.isApp.getD (d.order.getD i 0) 0 = 1 then M else B := by
    intro i hi
    obtain ⟨_, _, happ, hbag⟩ := hnodes i hi
    split_ifs with h1
    · obtain ⟨hadhB, hrep, _, _, hlt, hgeq⟩ := happ h1
      rw [← hgeq]
      exact clEntryValid_card_le hadhB (hrep.2.2 _ (List.getElem_mem hlt))
    · exact (hbag h1).1
  wr_set stepC := Kone * (M * M + 1) + 45 with hsc_def
  sep_apply (show Assn.block pRawA d.capRaw =
    Assn.list pRawA ((torsoRawPairs d.order d.isApp d.vToX B M d.nodeGraph 0).map Prod.fst) *
    Assn.block (pRawA + (torsoRawPairs d.order d.isApp d.vToX B M d.nodeGraph 0).length)
      (d.capRaw - (torsoRawPairs d.order d.isApp d.vToX B M d.nodeGraph 0).length) from by simp [torsoRawPairs])
  sep_apply (show Assn.block pRawB d.capRaw =
    Assn.list pRawB ((torsoRawPairs d.order d.isApp d.vToX B M d.nodeGraph 0).map Prod.snd) *
    Assn.block (pRawB + (torsoRawPairs d.order d.isApp d.vToX B M d.nodeGraph 0).length)
      (d.capRaw - (torsoRawPairs d.order d.isApp d.vToX B M d.nodeGraph 0).length) from by simp [torsoRawPairs])
  sep_step -- cnt := 0
  sep_step -- i := 0
  sep_while (fun st : ℕ × ℕ =>
    let i := st.1
    let ps := torsoRawPairs d.order d.isApp d.vToX B M d.nodeGraph i
    (⟨[pOrder, d.order.length, pIsApp, pBagLen, pBag, pEdges, pClState, pLamIdx,
        pVToX, pRawA, pRawB, B, M, E, S_cl, ps.length, i, st.2],
      i ≤ d.order.length,
      (d.order.length - i) * stepC + 14,
      [Assn.list pOrder d.order, Assn.list pIsApp d.isApp, Assn.list pBagLen d.blList,
       Assn.list pBag d.bagFlat, Assn.list pEdges d.edgesFlat, Assn.list pClState d.clStateFlat,
       Assn.list pLamIdx d.lamIdx, Assn.list pVToX d.vToX,
       Assn.list pRawA (ps.map Prod.fst),
       Assn.block (pRawA + ps.length) (d.capRaw - ps.length),
       Assn.list pRawB (ps.map Prod.snd),
       Assn.block (pRawB + ps.length) (d.capRaw - ps.length)]⟩ : SInv))
    (fun st => d.order.length - st.1)
    from (0, 0) with ⟨i, u0⟩
  · wr_set ps := torsoRawPairs d.order d.isApp d.vToX B M d.nodeGraph i
    have hi_lt : i < d.order.length := by wr_omega
    have hps_le : ps.length ≤ i * (M * M) := torsoRawPairs_len_le d.order d.isApp d.vToX B M hBM d.nodeGraph hcard_all i (by wr_omega)
    have hmul_le : (i + 1) * (M * M) ≤ d.order.length * (M * M) := Nat.mul_le_mul_right _ hi_lt
    have hmul_eq : (i + 1) * (M * M) = i * (M * M) + M * M := by ring
    have hcapRaw' : d.order.length * (M * M) ≤ d.capRaw := hcapRaw
    wr_set u := d.order.getD i 0
    obtain ⟨hu_cap, hverts_n, happ_data, hbag_data⟩ := hnodes i hi_lt
    have hu_eq : d.order[i]'hi_lt = u := (List.getD_eq_getElem _ 0 hi_lt).symm
    have hstep_split : ((d.order.length : ℤ) - (i : ℤ)) * (stepC : ℤ) =
        ((d.order.length : ℤ) - ((i + 1 : ℕ) : ℤ)) * (stepC : ℤ) + (stepC : ℤ) := by push_cast; ring
    sep_step -- u := mem[pOrder + i]
    have hu_sub : u_1 = u := hu_1.trans hu_eq
    subst hu_sub
    have hps_cap : ps.length + clMaxVerts d.c d.ell * clMaxVerts d.c d.ell ≤ d.capRaw := by
      dsimp only [M] at hps_le hmul_le hmul_eq hcapRaw'; wr_omega
    sep_step from (⟨d, u, ps.length⟩ : RefCollectOneIn)
    wr_set H := d.nodeGraph u
    wr_set stride := if d.isApp.getD u 0 = 1 then M else B
    wr_set nodePs := mappedAdjPairs (H.verts.sort (· ≤ ·)) (encodeClAdj stride H) d.vToX stride H.verts.card H.verts.card
    have hps_nxt : torsoRawPairs d.order d.isApp d.vToX B M d.nodeGraph (i + 1) = ps ++ nodePs := rfl
    have hA_m : Assn.list pRawA (ps.map Prod.fst) * Assn.list (pRawA + ps.length) (nodePs.map Prod.fst) =
        Assn.list pRawA ((torsoRawPairs d.order d.isApp d.vToX B M d.nodeGraph (i + 1)).map Prod.fst) := by
      rw [hps_nxt, List.map_append, Assn.list_append, List.length_map]
    have hB_m : Assn.list pRawB (ps.map Prod.snd) * Assn.list (pRawB + ps.length) (nodePs.map Prod.snd) =
        Assn.list pRawB ((torsoRawPairs d.order d.isApp d.vToX B M d.nodeGraph (i + 1)).map Prod.snd) := by
      rw [hps_nxt, List.map_append, Assn.list_append, List.length_map]
    sep_apply hA_m
    sep_apply hB_m
    have hlen_nxt : ps.length + nodePs.length = (torsoRawPairs d.order d.isApp d.vToX B M d.nodeGraph (i + 1)).length := by
      rw [hps_nxt, List.length_append]
    rw [hlen_nxt]
    have hcost_eq : Kone * (clMaxVerts d.c d.ell * clMaxVerts d.c d.ell + 1) = Kone * (M * M + 1) := rfl
    sep_step -- i := i + 1
  · have hieq : i = d.order.length := by wr_omega
    subst hieq
    have hps_le : (torsoRawPairs d.order d.isApp d.vToX B M d.nodeGraph d.order.length).length ≤ d.capRaw :=
      le_trans (torsoRawPairs_len_le d.order d.isApp d.vToX B M hBM d.nodeGraph hcard_all d.order.length le_rfl) hcapRaw
    sep_step -- return cnt

/-- Top-level torso graph extractor: collects raw edges via `collectRawP` and deduplicates via
`dedupP` (`refDedupGraph`) into `Graph.encode G_torso` at `pGOut`, returning `G_torso.m`. -/
wram_def refExtractTorso (collectRawP dedupP : ℕ)
    (pOrder, ordLen, pIsApp, pBagLen, pBag, pEdges, pClState, pLamIdx,
     nX, pVToX, pRawA, pRawB, pCnt, pHead, pBuf, pSeen, pGOut, B, M, E, S_cl) {
  mRaw := collectRawP(pOrder, ordLen, pIsApp, pBagLen, pBag, pEdges, pClState, pLamIdx,
    pVToX, pRawA, pRawB, B, M, E, S_cl)
  mOut := dedupP(nX, pRawA, pRawB, mRaw, pCnt, pHead, pBuf, pSeen, pGOut)
  return mOut
}

structure RefExtractTorsoIn where
  base : RefCollectTorsoIn
  inX : List ℕ
  xToV : List ℕ
  X : Finset ℕ

def refExtractTorsoSpec (ws : ℕ) : Spec RefExtractTorsoIn where
  pre := fun d args =>
    ⨆ (pOrder : ℕ) (pIsApp : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ)
      (pClState : ℕ) (pLamIdx : ℕ) (pVToX : ℕ) (pRawA : ℕ) (pRawB : ℕ)
      (pCnt : ℕ) (pHead : ℕ) (pBuf : ℕ) (pSeen : ℕ) (pGOut : ℕ),
      let B := d.base.ell + 1
      let M := clMaxVerts d.base.c d.base.ell
      let E := clEntryWords d.base.c d.base.ell
      let S_cl := clStateRowWords d.base.c d.base.ell
      ⌜args = [pOrder, d.base.order.length, pIsApp, pBagLen, pBag, pEdges, pClState, pLamIdx,
          d.xToV.length, pVToX, pRawA, pRawB, pCnt, pHead, pBuf, pSeen, pGOut, B, M, E, S_cl] ∧
        d.base.Pre ws ∧
        MarkSetRep d.base.n d.inX d.xToV d.base.vToX d.X ∧
        (∀ i < d.base.order.length,
          let u := d.base.order.getD i 0
          (d.base.nodeGraph u).IsCanonical ∧ (d.base.nodeGraph u).verts ⊆ d.X) ∧
        d.xToV.length + 3 * d.base.capRaw + 32 < 2 ^ ws ∧
        pRawA + d.base.capRaw ≤ 2 ^ ws ∧ pRawB + d.base.capRaw ≤ 2 ^ ws ∧
        pGOut + 2 + 2 * d.base.capRaw < 2 ^ ws⌝ *
      Assn.list pOrder d.base.order *
      Assn.list pIsApp d.base.isApp *
      Assn.list pBagLen d.base.blList *
      Assn.list pBag d.base.bagFlat *
      Assn.list pEdges d.base.edgesFlat *
      Assn.list pClState d.base.clStateFlat *
      Assn.list pLamIdx d.base.lamIdx *
      Assn.list pVToX d.base.vToX *
      Assn.block pRawA d.base.capRaw *
      Assn.block pRawB d.base.capRaw *
      Assn.block pCnt d.xToV.length *
      Assn.block pHead (d.xToV.length + 1) *
      Assn.block pBuf d.base.capRaw *
      Assn.block pSeen d.xToV.length *
      Assn.block pGOut (2 + 2 * d.base.capRaw)
  post := fun d args mOut =>
    ⨆ (pOrder : ℕ) (pIsApp : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ)
      (pClState : ℕ) (pLamIdx : ℕ) (pVToX : ℕ) (pRawA : ℕ) (pRawB : ℕ)
      (pCnt : ℕ) (pHead : ℕ) (pBuf : ℕ) (pSeen : ℕ) (pGOut : ℕ) (G : Graph),
      let B := d.base.ell + 1
      let M := clMaxVerts d.base.c d.base.ell
      let E := clEntryWords d.base.c d.base.ell
      let S_cl := clStateRowWords d.base.c d.base.ell
      ⌜args = [pOrder, d.base.order.length, pIsApp, pBagLen, pBag, pEdges, pClState, pLamIdx,
          d.xToV.length, pVToX, pRawA, pRawB, pCnt, pHead, pBuf, pSeen, pGOut, B, M, E, S_cl] ∧
        G.n = d.xToV.length ∧ mOut = G.m ∧ G.m ≤ d.base.capRaw ∧ G.IsSimple ∧
        (∀ a b, G.adj.Adj a b ↔
          a < d.xToV.length ∧ b < d.xToV.length ∧
          ∃ i < d.base.order.length,
            s(d.xToV.getD a 0, d.xToV.getD b 0) ∈ (d.base.nodeGraph (d.base.order.getD i 0)).edges)⌝ *
      Assn.list pOrder d.base.order *
      Assn.list pIsApp d.base.isApp *
      Assn.list pBagLen d.base.blList *
      Assn.list pBag d.base.bagFlat *
      Assn.list pEdges d.base.edgesFlat *
      Assn.list pClState d.base.clStateFlat *
      Assn.list pLamIdx d.base.lamIdx *
      Assn.list pVToX d.base.vToX *
      Assn.block pRawA d.base.capRaw *
      Assn.block pRawB d.base.capRaw *
      Assn.block pCnt d.xToV.length *
      Assn.block pHead (d.xToV.length + 1) *
      Assn.block pBuf d.base.capRaw *
      Assn.block pSeen d.xToV.length *
      Assn.list pGOut (Graph.encode G) *
      Assn.block (pGOut + 2 + 2 * G.m) (2 * (d.base.capRaw - G.m))

theorem refExtractTorso_meets {ws : ℕ} {prog : Program} {f collectRawP dedupP : ℕ}
    {Kcol Kded : ℕ}
    (hf : prog.procs[f]? = some (refExtractTorso collectRawP dedupP))
    (hcol : Meets ws prog collectRawP ((refCollectTorsoRawSpec ws).withCost fun d _ =>
      Kcol * (d.order.length * (clMaxVerts d.c d.ell * clMaxVerts d.c d.ell + 1) + 1)))
    (hded : Meets ws prog dedupP ((refDedupGraphSpec ws).withCost fun d _ =>
      Kded * (d.nX + d.rawA.length + 1))) :
    Meets ws prog f ((refExtractTorsoSpec ws).withCost fun d _ =>
      Kcol * (d.base.order.length * (clMaxVerts d.base.c d.base.ell * clMaxVerts d.base.c d.base.ell + 1) + 1) +
      Kded * (d.xToV.length + d.base.capRaw + 1) + 60) := by
  sep_enter d with hpre hmark hcan_sub hws_ded hpA_end hpB_end hpG_lt
  sep_words
  wr_set B := d.base.ell + 1
  wr_set M := clMaxVerts d.base.c d.base.ell
  wr_set ps := torsoRawPairs d.base.order d.base.isApp d.base.vToX B M d.base.nodeGraph d.base.order.length
  sep_step from d.base -- mRaw := collectRawP(...)
  have hps_le : ps.length ≤ d.base.capRaw := by assumption
  have hnodes_full : ∀ i < d.base.order.length,
      let u := d.base.order.getD i 0
      let stride := if d.base.isApp.getD u 0 = 1 then M else B
      (d.base.nodeGraph u).IsCanonical ∧ (d.base.nodeGraph u).verts.card ≤ stride ∧ (d.base.nodeGraph u).verts ⊆ d.X := by
    intro i hi
    obtain ⟨hcan, hsub⟩ := hcan_sub i hi
    obtain ⟨_, _, happ, hbag⟩ := hpre.2.2.2.2.2.2.2.2.1 i hi
    refine ⟨hcan, ?_, hsub⟩
    split_ifs with h1
    · obtain ⟨hadhB, hrep, _, _, hlt, hgeq⟩ := happ h1
      rw [← hgeq]; exact clEntryValid_card_le hadhB (hrep.2.2 _ (List.getElem_mem hlt))
    · exact (hbag h1).1
  have hps_iff := fun a b => mem_torsoRawPairs_finGraph_iff hmark hnodes_full a b
  have hraw_rng : ∀ i < (ps.map Prod.fst).length,
      (ps.map Prod.fst).getD i 0 < (ps.map Prod.snd).getD i 0 ∧ (ps.map Prod.snd).getD i 0 < d.xToV.length := by
    intro i hi
    simp only [List.length_map] at hi
    rw [List.getD_eq_getElem _ 0 (by simp; exact hi), List.getD_eq_getElem _ 0 (by simp; exact hi),
        List.getElem_map, List.getElem_map]
    have hmem : ((ps[i]'hi).1, (ps[i]'hi).2) ∈ ps := List.getElem_mem hi
    obtain ⟨h1, _, h3, _⟩ := (hps_iff _ _).mp hmem
    exact ⟨h1, h3⟩
  have hbuf_split : Assn.block pBuf d.base.capRaw =
      Assn.block pBuf ps.length * Assn.block (pBuf + ps.length) (d.base.capRaw - ps.length) := by
    conv_lhs => rw [← Nat.add_sub_of_le hps_le]
    exact Assn.block_add pBuf ps.length (d.base.capRaw - ps.length)
  have hG_split : Assn.block pGOut (2 + 2 * d.base.capRaw) =
      Assn.block pGOut (2 + 2 * ps.length) * Assn.block (pGOut + 2 + 2 * ps.length) (2 * (d.base.capRaw - ps.length)) := by
    have h1 : 2 + 2 * d.base.capRaw = (2 + 2 * ps.length) + 2 * (d.base.capRaw - ps.length) := by wr_omega
    conv_lhs => rw [h1, Assn.block_add]
    rw [← Nat.add_assoc]
  sep_apply hbuf_split
  sep_apply hG_split
  have hmap_len : (ps.map Prod.fst).length = ps.length := List.length_map _
  have hmapB_len : (ps.map Prod.snd).length = (ps.map Prod.fst).length := by simp
  have hws_ded' : d.xToV.length + 3 * (ps.map Prod.fst).length + 32 < 2 ^ ws := by
    rw [hmap_len]; wr_omega
  have hpG_lt' : pGOut + 2 + 2 * (ps.map Prod.fst).length < 2 ^ ws := by
    rw [hmap_len]; wr_omega
  have hmRaw_map : mRaw = (ps.map Prod.fst).length := hmRaw.trans hmap_len.symm
  sep_step from (⟨d.xToV.length, ps.map Prod.fst, ps.map Prod.snd⟩ : RefDedupGraphIn) -- mOut := dedupP(...)
  have hGm_le_ps : G.m ≤ ps.length := by simpa [hmap_len] using ‹G.m ≤ (ps.map Prod.fst).length›
  have hrawA_repack : Assn.list pRawA (ps.map Prod.fst) * Assn.block (pRawA + ps.length) (d.base.capRaw - ps.length) ≤
      Assn.block pRawA d.base.capRaw := by
    have h1 : Assn.list pRawA (ps.map Prod.fst) * Assn.block (pRawA + ps.length) (d.base.capRaw - ps.length) ≤
        Assn.block pRawA ps.length * Assn.block (pRawA + ps.length) (d.base.capRaw - ps.length) :=
      Assn.mul_le_mul_of_le (Assn.list_le_block (a := pRawA) hmap_len) le_rfl
    rwa [← Assn.block_add, Nat.add_sub_of_le hps_le] at h1
  have hrawB_repack : Assn.list pRawB (ps.map Prod.snd) * Assn.block (pRawB + ps.length) (d.base.capRaw - ps.length) ≤
      Assn.block pRawB d.base.capRaw := by
    have h1 : Assn.list pRawB (ps.map Prod.snd) * Assn.block (pRawB + ps.length) (d.base.capRaw - ps.length) ≤
        Assn.block pRawB ps.length * Assn.block (pRawB + ps.length) (d.base.capRaw - ps.length) :=
      Assn.mul_le_mul_of_le (Assn.list_le_block (a := pRawB) (by simp : (ps.map Prod.snd).length = ps.length)) le_rfl
    rwa [← Assn.block_add, Nat.add_sub_of_le hps_le] at h1
  have hG_tail_repack : Assn.block (pGOut + 2 + 2 * G.m) (2 * ((ps.map Prod.fst).length - G.m)) *
      Assn.block (pGOut + 2 + 2 * ps.length) (2 * (d.base.capRaw - ps.length)) =
      Assn.block (pGOut + 2 + 2 * G.m) (2 * (d.base.capRaw - G.m)) := by
    rw [hmap_len]
    have ha : pGOut + 2 + 2 * ps.length = (pGOut + 2 + 2 * G.m) + 2 * (ps.length - G.m) := by wr_omega
    rw [ha, ← Assn.block_add]
    congr 1; wr_omega
  sep_apply hrawA_repack
  sep_apply hrawB_repack
  sep_apply hbuf_split.symm
  sep_apply hG_tail_repack
  have hG_adj_iff : ∀ a b, G.adj.Adj a b ↔
      a < d.xToV.length ∧ b < d.xToV.length ∧
      ∃ i < d.base.order.length,
        s(d.xToV.getD a 0, d.xToV.getD b 0) ∈ (d.base.nodeGraph (d.base.order.getD i 0)).edges := by
    intro a b
    rw [‹∀ a b, G.adj.Adj a b ↔ _›]
    constructor
    · rintro ⟨i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · simp only [List.length_map] at hi
        rw [List.getD_eq_getElem _ 0 (by simp; exact hi), List.getElem_map] at h1
        rw [List.getD_eq_getElem _ 0 (by simp; exact hi), List.getElem_map] at h2
        have hmem : (a, b) ∈ ps := by rw [← h1, ← h2]; exact List.getElem_mem hi
        obtain ⟨_, ha, hb, hex⟩ := (hps_iff a b).mp hmem
        exact ⟨ha, hb, hex⟩
      · simp only [List.length_map] at hi
        rw [List.getD_eq_getElem _ 0 (by simp; exact hi), List.getElem_map] at h1
        rw [List.getD_eq_getElem _ 0 (by simp; exact hi), List.getElem_map] at h2
        have hmem : (b, a) ∈ ps := by rw [← h1, ← h2]; exact List.getElem_mem hi
        obtain ⟨_, hb, ha, j, hj, hedge⟩ := (hps_iff b a).mp hmem
        exact ⟨ha, hb, j, hj, Sym2.eq_swap ▸ hedge⟩
    · rintro ⟨ha, hb, j, hj, hedge⟩
      have hne : a ≠ b := by
        intro heq; subst heq
        exact ((hcan_sub j hj).1 _ hedge).1 (Sym2.mk_isDiag_iff.mpr rfl)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmem : (a, b) ∈ ps := (hps_iff a b).mpr ⟨hlt, ha, hb, j, hj, hedge⟩
        obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem hmem
        refine ⟨i, by simp; exact hi, Or.inl ⟨?_, ?_⟩⟩
        · rw [List.getD_eq_getElem _ 0 (by simp; exact hi), List.getElem_map, hgi]
        · rw [List.getD_eq_getElem _ 0 (by simp; exact hi), List.getElem_map, hgi]
      · have hmem : (b, a) ∈ ps := (hps_iff b a).mpr ⟨hgt, hb, ha, j, hj, Sym2.eq_swap ▸ hedge⟩
        obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem hmem
        refine ⟨i, by simp; exact hi, Or.inr ⟨?_, ?_⟩⟩
        · rw [List.getD_eq_getElem _ 0 (by simp; exact hi), List.getElem_map, hgi]
        · rw [List.getD_eq_getElem _ 0 (by simp; exact hi), List.getElem_map, hgi]
  have hcost_ded : Kded * (d.xToV.length + (ps.map Prod.fst).length + 1) ≤
      Kded * (d.xToV.length + d.base.capRaw + 1) :=
    Nat.mul_le_mul_left Kded (by rw [hmap_len]; wr_omega)
  have hcost_col : Kcol * (d.base.order.length * (clMaxVerts d.base.c d.base.ell * clMaxVerts d.base.c d.base.ell + 1) + 1) =
      Kcol * (d.base.order.length * (M * M + 1) + 1) := rfl
  sep_step -- return mOut

/-- Deterministic Word-RAM module for torso graph edge collection (`refCollectMappedRow`,
`refCollectMappedAdj`, `refCollectTorsoRaw`, `refExtractTorso`). -/
def refineTorsoMod : WordRAM.Module String :=
  ⟨[("refCollectMappedRow", fun _ => refCollectMappedRow),
    ("refCollectMappedAdj", fun idx => refCollectMappedAdj (idx "refCollectMappedRow")),
    ("refCollectTorsoApp", fun idx => refCollectTorsoApp (idx "refCollectMappedAdj")),
    ("refCollectTorsoBag", fun idx => refCollectTorsoBag (idx "refCollectMappedAdj")),
    ("refCollectTorsoOne", fun idx => refCollectTorsoOne (idx "refCollectTorsoApp") (idx "refCollectTorsoBag")),
    ("refCollectTorsoRaw", fun idx => refCollectTorsoRaw (idx "refCollectTorsoOne")),
    ("refExtractTorso", fun idx => refExtractTorso (idx "refCollectTorsoRaw") (idx "refDedupGraph"))]⟩

theorem refineTorsoMod_noRand : refineTorsoMod.NoRand := by
  intro ⟨name, body⟩ hmem idx
  simp only [refineTorsoMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h <;> cases h <;>
    simp [refCollectMappedRow, refCollectMappedAdj, refCollectTorsoApp, refCollectTorsoBag,
      refCollectTorsoOne, refCollectTorsoRaw, refExtractTorso, Stmt.NoRand]

theorem refineTorsoMod_meetsO (Kded : ℕ) :
    ∃ Ktor : ℕ, ∀ {ws : ℕ} {prog : Program} {idx : String → ℕ},
      refineTorsoMod.Placed prog idx →
      Meets ws prog (idx "refDedupGraph")
        ((refDedupGraphSpec ws).withCost fun d _ => Kded * (d.nX + d.rawA.length + 1)) →
      Meets ws prog (idx "refExtractTorso")
        ((refExtractTorsoSpec ws).withCost fun d _ =>
          Ktor * (d.base.order.length *
            (clMaxVerts d.base.c d.base.ell * clMaxVerts d.base.c d.base.ell + 1) +
            d.xToV.length + d.base.capRaw + 1)) := by
  refine ⟨870 + Kded + 60, fun {ws prog idx} hpl hKded => ?_⟩
  have hrow := refCollectMappedRow_meets (ws := ws)
    (hpl "refCollectMappedRow" (fun _ => refCollectMappedRow) (by first | mem_step | simp [refineTorsoMod]))
  have hadj := refCollectMappedAdj_meets
    (hpl "refCollectMappedAdj" (fun idx => refCollectMappedAdj (idx "refCollectMappedRow")) (by first | mem_step | simp [refineTorsoMod]))
    hrow
  have hadj' : Meets ws prog (idx "refCollectMappedAdj")
      ((refCollectMappedAdjSpec ws).withCost fun d _ => 300 * (d.lx * d.lx + 1)) :=
    hadj.withCost_mono fun d _ => by wr_nlinarith
  have happ := refCollectTorsoApp_meets
    (hpl "refCollectTorsoApp" (fun idx => refCollectTorsoApp (idx "refCollectMappedAdj")) (by first | mem_step | simp [refineTorsoMod]))
    hadj'
  have happ' : Meets ws prog (idx "refCollectTorsoApp")
      ((refCollectTorsoAppSpec ws).withCost fun d _ =>
        360 * (clMaxVerts d.base.c d.base.ell * clMaxVerts d.base.c d.base.ell + 1)) :=
    happ.withCost_mono fun d _ => by wr_nlinarith
  have hbag := refCollectTorsoBag_meets
    (hpl "refCollectTorsoBag" (fun idx => refCollectTorsoBag (idx "refCollectMappedAdj")) (by first | mem_step | simp [refineTorsoMod]))
    hadj'
  have hbag' : Meets ws prog (idx "refCollectTorsoBag")
      ((refCollectTorsoBagSpec ws).withCost fun d _ =>
        360 * ((d.base.ell + 1) * (d.base.ell + 1) + 1)) :=
    hbag.withCost_mono fun d _ => by wr_nlinarith
  have hone := refCollectTorsoOne_meets
    (hpl "refCollectTorsoOne" (fun idx => refCollectTorsoOne (idx "refCollectTorsoApp") (idx "refCollectTorsoBag")) (by first | mem_step | simp [refineTorsoMod]))
    happ' hbag'
  have hcol := refCollectTorsoRaw_meets
    (hpl "refCollectTorsoRaw" (fun idx => refCollectTorsoRaw (idx "refCollectTorsoOne")) (by first | mem_step | simp [refineTorsoMod]))
    hone
  have hcol' : Meets ws prog (idx "refCollectTorsoRaw")
      ((refCollectTorsoRawSpec ws).withCost fun d _ =>
        870 * (d.order.length * (clMaxVerts d.c d.ell * clMaxVerts d.c d.ell + 1) + 1)) :=
    hcol.withCost_mono fun d _ => by
      have h1 : (360 + 360 + 60) * (clMaxVerts d.c d.ell * clMaxVerts d.c d.ell + 1) + 45 ≤
          825 * (clMaxVerts d.c d.ell * clMaxVerts d.c d.ell + 1) := by wr_nlinarith
      have h2 := Nat.mul_le_mul_left d.order.length h1
      wr_nlinarith
  have hext := refExtractTorso_meets
    (hpl "refExtractTorso" (fun idx => refExtractTorso (idx "refCollectTorsoRaw") (idx "refDedupGraph"))
      (by first | mem_step | simp [refineTorsoMod])) hcol' hKded
  refine hext.withCost_mono fun d _ => ?_
  wr_set A := d.base.order.length * (clMaxVerts d.base.c d.base.ell * clMaxVerts d.base.c d.base.ell + 1)
  wr_set B := d.xToV.length + d.base.capRaw
  have h1 : 870 * (A + 1) ≤ 870 * (A + B + 1) := Nat.mul_le_mul_left 870 (by wr_omega)
  have h2 : Kded * (B + 1) ≤ Kded * (A + B + 1) := Nat.mul_le_mul_left Kded (by wr_omega)
  have h3 : 60 ≤ 60 * (A + B + 1) := Nat.le_mul_of_pos_right 60 (by wr_omega)
  have h4 : (870 + Kded + 60) * (A + B + 1) = 870 * (A + B + 1) + Kded * (A + B + 1) + 60 * (A + B + 1) := by ring
  have h5 : A + d.xToV.length + d.base.capRaw + 1 = A + B + 1 := by wr_omega
  rw [h5]; wr_omega

end RefTorsoExtract

end MinorDecomp.Dyn
