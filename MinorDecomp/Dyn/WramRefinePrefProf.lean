module

public import MinorDecomp.Dyn.WramRefineDFS
public import MinorDecomp.Dyn.WramDynamicTD

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Prefix-Node Profile Initialization via Shallow TD Edge Lookup (`WramRefinePrefProf`)

Implements and verifies the `O(|T_pref| · B³ + 1)` prefix-profile initialization stage of Step 2
of Lemma 4.23 (`[Dyn2023, §4.4, App. A.3]`):
* `refLookupEdgeInTD` (`O(BOut + 1)`): tests `H.Adj u v` in `O(BOut)` time by looking up `(u, v)`
  in the edge matrix of the deeper of `top[u]` and `top[v]` in a valid annotated TD of `H`
  (applied to the shallow TD `D_out` of `torso G VG X`).
* `refInitPrefProfRow` & `refInitPrefProfOne` (`O(kB² · (BOut + 1) + 1)`): fills the dense
  `kB × kB` profile matrix of a single prefix node `x ∈ T_pref` (`bag(x) ⊆ X`), matching
  `profile G VG X AT x` via `mem_profile_iff_torso_of_bag_subset`.
* `refInitPrefProfs` (`O(kPref · (B² · (BOut + 1) + 1) + 1)`): initializes `pProfFlat[x]` for
  every prefix node `x ∈ pPref[0..kPref)`.
* Composed deterministic module `refinePrefProfMod`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical

/-! ## Section 1: Pure Bridge (`refLookupEdge` on Annotated TDs) -/

section RefLookupMath

/-- Pure lookup predicate: the deeper of `top[u]` and `top[v]` decides `H.Adj u v` via `edgesFlat`. -/
def TdEdgeLookupOk (cap B n : ℕ) (topList depList blList bagFlat edgesFlat : List ℕ)
    (H : SimpleGraph ℕ) (u v : ℕ) : Prop :=
  let tu := topList.getD u 0
  let tv := topList.getD v 0
  let t := if depList.getD tu 0 < depList.getD tv 0 then tv else tu
  let bt := (flatRow bagFlat B t).take (blList.getD t 0)
  let et := flatRow edgesFlat (B * B) t
  u < n ∧ v < n ∧ tu < cap ∧ tv < cap ∧ blList.getD t 0 ≤ B ∧
  (bt.idxOf u < bt.length ∧ bt.idxOf v < bt.length →
    et.getD (bt.idxOf u * B + bt.idxOf v) 0 = if H.Adj u v then 1 else 0) ∧
  (H.Adj u v → bt.idxOf u < bt.length ∧ bt.idxOf v < bt.length)

end RefLookupMath

/-! ## Section 2: `refLookupEdgeInTD` (`O(B + 1)`) -/

section RefLookupProc

/-- Looks up edge `(u, v)` inside bag `t`'s edge matrix (`O(B + 1)`). -/
wram_def refLookupInBag (idxOfP : ℕ) (pBL, pBag, pEdges, B, t, u, v) {
  kt := mem[pBL + t]
  pbt := pBag + t * B
  iu := idxOfP(pbt, kt, u)
  if iu < kt {
    iv := idxOfP(pbt, kt, v)
    if iv < kt {
      e := mem[pEdges + t * (B * B) + iu * B + iv]
      return e
    } else {
      return 0
    }
  } else {
    return 0
  }
}

/-- Looks up whether `(u, v)` is an edge in a flat annotated TD via `top`, `dep`, `bag`, `edges`. -/
wram_def refLookupEdgeInTD (inBagP : ℕ) (pTop, pDep, pBL, pBag, pEdges, B, u, v) {
  tu := mem[pTop + u]
  tv := mem[pTop + v]
  du := mem[pDep + tu]
  dv := mem[pDep + tv]
  if du < dv {
    e := inBagP(pBL, pBag, pEdges, B, tv, u, v)
    return e
  } else {
    e := inBagP(pBL, pBag, pEdges, B, tu, u, v)
    return e
  }
}

structure RefLookupTdData where
  cap : ℕ
  B : ℕ
  n : ℕ
  topList : List ℕ
  depList : List ℕ
  blList : List ℕ
  bagFlat : List ℕ
  edgesFlat : List ℕ
  H : SimpleGraph ℕ

/-- Bundled read-only heap atom for `refLookupEdgeInTD` and `refInitPrefProfs`. -/
irreducible_def RefLookupTdHeap (pTop pDep pBL pBag pEdges : ℕ) (td : RefLookupTdData) : Assn :=
  Assn.list pTop td.topList * Assn.list pDep td.depList * Assn.list pBL td.blList *
  Assn.list pBag td.bagFlat * Assn.list pEdges td.edgesFlat

def RefLookupTdValid (ws : ℕ) (td : RefLookupTdData) : Prop :=
  td.topList.length = td.n ∧ td.depList.length = td.cap ∧ td.blList.length = td.cap ∧
  td.bagFlat.length = td.cap * td.B ∧ td.edgesFlat.length = td.cap * (td.B * td.B) ∧
  td.cap * (td.B * td.B) + td.n + td.B + 32 < 2 ^ ws

def refLookupInBagSpec (ws : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × SimpleGraph ℕ) where
  pre := fun (cap, B, t, u, v, blList, bagFlat, edgesFlat, H) args =>
    ⨆ (pBL : ℕ) (pBag : ℕ) (pEdges : ℕ),
      let kt := blList.getD t 0
      let bt := (flatRow bagFlat B t).take kt
      let et := flatRow edgesFlat (B * B) t
      ⌜args = [pBL, pBag, pEdges, B, t, u, v] ∧
        blList.length = cap ∧ bagFlat.length = cap * B ∧ edgesFlat.length = cap * (B * B) ∧
        t < cap ∧ kt ≤ B ∧
        (bt.idxOf u < bt.length ∧ bt.idxOf v < bt.length →
          et.getD (bt.idxOf u * B + bt.idxOf v) 0 = if H.Adj u v then 1 else 0) ∧
        (H.Adj u v → bt.idxOf u < bt.length ∧ bt.idxOf v < bt.length) ∧
        cap * (B * B) + B + 32 < 2 ^ ws⌝ *
      Assn.list pBL blList * Assn.list pBag bagFlat * Assn.list pEdges edgesFlat
  post := fun (cap, B, t, u, v, blList, bagFlat, edgesFlat, H) args r =>
    ⨆ (pBL : ℕ) (pBag : ℕ) (pEdges : ℕ),
      ⌜args = [pBL, pBag, pEdges, B, t, u, v] ∧ r = if H.Adj u v then 1 else 0⌝ *
      Assn.list pBL blList * Assn.list pBag bagFlat * Assn.list pEdges edgesFlat

def refLookupEdgeInTDSpec (ws : ℕ) : Spec (RefLookupTdData × ℕ × ℕ) where
  pre := fun (td, u, v) args =>
    ⨆ (pTop : ℕ) (pDep : ℕ) (pBL : ℕ) (pBag : ℕ) (pEdges : ℕ),
      ⌜args = [pTop, pDep, pBL, pBag, pEdges, td.B, u, v] ∧
        RefLookupTdValid ws td ∧
        TdEdgeLookupOk td.cap td.B td.n td.topList td.depList td.blList td.bagFlat td.edgesFlat td.H u v⌝ *
      RefLookupTdHeap pTop pDep pBL pBag pEdges td
  post := fun (td, u, v) args r =>
    ⨆ (pTop : ℕ) (pDep : ℕ) (pBL : ℕ) (pBag : ℕ) (pEdges : ℕ),
      ⌜args = [pTop, pDep, pBL, pBag, pEdges, td.B, u, v] ∧
        r = if td.H.Adj u v then 1 else 0⌝ *
      RefLookupTdHeap pTop pDep pBL pBag pEdges td

private lemma list_split_flatRow_pp (p u stride k : ℕ) (xs : List ℕ)
    (hfit : u * stride + stride ≤ xs.length) (hk : k ≤ stride) :
    Assn.list p xs =
      Assn.list p (xs.take (u * stride)) *
      Assn.list (p + u * stride) ((flatRow xs stride u).take k) *
      Assn.list (p + u * stride + k) ((flatRow xs stride u).drop k) *
      Assn.list (p + u * stride + stride) (xs.drop (u * stride + stride)) := by
  have hrow_len : (flatRow xs stride u).length = stride := by
    unfold flatRow; rw [List.length_take, List.length_drop]; wr_omega
  have h1 : xs = xs.take (u * stride) ++ flatRow xs stride u ++ xs.drop (u * stride + stride) := by
    unfold flatRow
    have : xs.drop (u * stride) = (xs.drop (u * stride)).take stride ++ xs.drop (u * stride + stride) := by
      conv_lhs => rw [← List.take_append_drop stride (xs.drop (u * stride))]
      rw [List.drop_drop]
    rw [List.append_assoc, ← this, List.take_append_drop]
  conv_lhs => rw [h1, Assn.list_append, Assn.list_append]
  rw [List.length_append, List.length_take, Nat.min_eq_left (by wr_omega), hrow_len]
  conv_lhs =>
    arg 1; arg 2
    rw [← List.take_append_drop k (flatRow xs stride u), Assn.list_append, List.length_take,
      Nat.min_eq_left (by wr_omega)]
  ac_rfl

theorem refLookupInBag_meets {ws : ℕ} {prog : Program} {f idxOfP : ℕ} {Kidx : ℕ}
    (hf : prog.procs[f]? = some (refLookupInBag idxOfP))
    (hidx : Meets ws prog idxOfP ((clIdxOfSpec ws).withCost fun (as, _) _ => Kidx * (as.length + 1))) :
    Meets ws prog f ((refLookupInBagSpec ws).withCost fun (_, B, _, _, _, _, _, _, _) _ =>
      2 * (Kidx * (B + 1)) + 80) := by
  sep_enter ⟨cap, B, t, u, v, blList, bagFlat, edgesFlat, H⟩ with hbl_len hbag_len hedges_len ht_cap hkt_B he_ok hadj_ok hws
  sep_words
  wr_set kt0 := blList.getD t 0
  wr_set bt := (flatRow bagFlat B t).take kt0
  have hkt_get : blList[t]'(by wr_omega) = kt0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  have hbt_len : bt.length = kt0 := by rw [List.length_take, flatRow_length hbag_len ht_cap]; wr_omega
  have hpBL_end : pBL + cap ≤ 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hcapB_le : cap * B ≤ cap * (B * B) := Nat.mul_le_mul_left cap (Nat.le_mul_self B)
  have htB_lt : t * B + B ≤ cap * B := by
    have : (t + 1) * B ≤ cap * B := Nat.mul_le_mul_right B ht_cap
    have : (t + 1) * B = t * B + B := by ring
    wr_omega
  have hpBag_t : pBag + t * B < 2 ^ ws := by
    rcases Nat.eq_zero_or_pos B with hB0 | hB
    · rw [hB0]; simp; exact hwords_5
    · have := hwords_2 (List.ne_nil_of_length_pos (by rw [hbag_len]; exact Nat.mul_pos (by wr_omega) hB))
      have : t * B < cap * B := Nat.mul_lt_mul_of_pos_right ht_cap hB
      wr_omega
  have hpEdges_end : 0 < B → pEdges + cap * (B * B) ≤ 2 ^ ws := fun hB => by
    have := hwords_3 (List.ne_nil_of_length_pos (by rw [hedges_len]; exact Nat.mul_pos (by wr_omega) (Nat.mul_pos hB hB))); wr_omega
  have hcost : Kidx * (bt.length + 1) ≤ Kidx * (B + 1) := Nat.mul_le_mul_left Kidx (by wr_omega)
  sep_step -- kt := mem[pBL + t]
  try rw [hkt_get] at hkt; try subst hkt
  try subst kt
  sep_step -- pbt := pBag + t * B
  subst pbt
  sep_apply (list_split_flatRow_pp pBag t B kt0 bagFlat (by wr_omega) hkt_B)
  have hws_idx : bt.length + 2 < 2 ^ ws := by wr_omega
  sep_step from (bt, u) -- iu := idxOfP(pbt, kt, u)
  try subst iu
  sep_step -- if iu < kt
  · have hiu_lt : bt.idxOf u < bt.length := by wr_omega
    sep_step from (bt, v) -- iv := idxOfP(pbt, kt, v)
    try subst iv
    sep_step -- if iv < kt
    · have hiv_lt : bt.idxOf v < bt.length := by wr_omega
      have hB_pos : 0 < B := by wr_omega
      have hB2_ws : B * B < 2 ^ ws := by
        have : B * B ≤ cap * (B * B) := Nat.le_mul_of_pos_left _ (by wr_omega); wr_omega
      have hiu_B : bt.idxOf u < B := by wr_omega
      have hiv_B : bt.idxOf v < B := by wr_omega
      have hloc_lt : bt.idxOf u * B + bt.idxOf v < B * B := by
        have : (bt.idxOf u + 1) * B ≤ B * B := Nat.mul_le_mul_right B hiu_B
        have : (bt.idxOf u + 1) * B = bt.idxOf u * B + B := by ring
        wr_omega
      have hflat_lt : t * (B * B) + bt.idxOf u * B + bt.idxOf v < cap * (B * B) := by
        have : (t + 1) * (B * B) ≤ cap * (B * B) := Nat.mul_le_mul_right _ ht_cap
        have : (t + 1) * (B * B) = t * (B * B) + B * B := by ring
        wr_omega
      have hpE_end := hpEdges_end hB_pos
      have he_get : edgesFlat[t * (B * B) + bt.idxOf u * B + bt.idxOf v]'(by wr_omega) =
          (flatRow edgesFlat (B * B) t).getD (bt.idxOf u * B + bt.idxOf v) 0 := by
        rw [List.getD_eq_getElem _ 0 (by rw [flatRow_length hedges_len ht_cap]; exact hloc_lt)]
        simp [flatRow, Nat.add_assoc]
      sep_step -- e := mem[pEdges + t * (B * B) + iu * B + iv]
      rw [he_get, he_ok ⟨hiu_lt, hiv_lt⟩] at he; subst he
      sep_apply (list_split_flatRow_pp pBag t B kt0 bagFlat (by wr_omega) hkt_B).symm
      sep_step -- return e
    · have hnot_adj : ¬ H.Adj u v := fun h => by have := (hadj_ok h).2; wr_omega
      have hite0 : (if H.Adj u v then 1 else 0) = 0 := if_neg hnot_adj
      sep_apply (list_split_flatRow_pp pBag t B kt0 bagFlat (by wr_omega) hkt_B).symm
      rw [hite0]; sep_step -- return 0
  · have hnot_adj : ¬ H.Adj u v := fun h => by have := (hadj_ok h).1; wr_omega
    have hite0 : (if H.Adj u v then 1 else 0) = 0 := if_neg hnot_adj
    sep_apply (list_split_flatRow_pp pBag t B kt0 bagFlat (by wr_omega) hkt_B).symm
    rw [hite0]; sep_step -- return 0

theorem refLookupEdgeInTD_meets {ws : ℕ} {prog : Program} {f inBagP : ℕ} {Kin : ℕ}
    (hf : prog.procs[f]? = some (refLookupEdgeInTD inBagP))
    (hin : Meets ws prog inBagP ((refLookupInBagSpec ws).withCost fun (_, B, _, _, _, _, _, _, _) _ => Kin * (B + 1))) :
    Meets ws prog f ((refLookupEdgeInTDSpec ws).withCost fun (td, _, _) _ =>
      Kin * (td.B + 1) + 80) := by
  sep_enter ⟨td, u, v⟩ with hval hok
  rcases hval with ⟨htop_len, hdep_len, hbl_len, hbag_len, hedges_len, hws⟩
  rcases hok with ⟨hu_n, hv_n, htu_cap, htv_cap, hkt_B, he_ok, hadj_ok⟩
  sep_apply (RefLookupTdHeap_def pTop pDep pBL pBag pEdges td)
  sep_words
  wr_set tu0 := td.topList.getD u 0
  wr_set tv0 := td.topList.getD v 0
  have htu_get : td.topList[u]'(by wr_omega) = tu0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  have htv_get : td.topList[v]'(by wr_omega) = tv0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  have hdu_get : td.depList[tu0]'(by wr_omega) = td.depList.getD tu0 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  have hdv_get : td.depList[tv0]'(by wr_omega) = td.depList.getD tv0 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  have hpTop_end : pTop + td.n ≤ 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpDep_end : pDep + td.cap ≤ 2 ^ ws := by have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_step -- tu := mem[pTop + u]
  rw [htu_get] at htu; subst htu
  sep_step -- tv := mem[pTop + v]
  rw [htv_get] at htv; subst htv
  sep_step -- du := mem[pDep + tu]
  rw [hdu_get] at hdu; subst hdu
  sep_step -- dv := mem[pDep + tv]
  rw [hdv_get] at hdv; subst hdv
  sep_step -- if du < dv
  · have hite : (if td.depList.getD tu0 0 < td.depList.getD tv0 0 then tv0 else tu0) = tv0 := if_pos hcond
    rw [hite] at hkt_B he_ok hadj_ok
    sep_step from (td.cap, td.B, tv0, u, v, td.blList, td.bagFlat, td.edgesFlat, td.H)
    sep_apply (RefLookupTdHeap_def pTop pDep pBL pBag pEdges td).symm
    sep_step -- return e
  · have hite : (if td.depList.getD tu0 0 < td.depList.getD tv0 0 then tv0 else tu0) = tu0 := if_neg (by wr_omega)
    rw [hite] at hkt_B he_ok hadj_ok
    sep_step from (td.cap, td.B, tu0, u, v, td.blList, td.bagFlat, td.edgesFlat, td.H)
    sep_apply (RefLookupTdHeap_def pTop pDep pBL pBag pEdges td).symm
    sep_step -- return e

end RefLookupProc

/-! ## Section 3: Prefix-Node Profile Initialization (`refInitPrefProfOne`, `refInitPrefProfs`) -/

section RefInitPrefProfs

/-- Inner row loop: fills row `i` of `pProfRow` (`kB × kB`) with `lookupP(u, bag[j])`. -/
wram_def refInitPrefProfRow (lookupP : ℕ)
    (pTop, pDep, pBLOut, pBagOut, pEdgesOut, BOut, pBagX, kB, pProfRow, i) {
  u := mem[pBagX + i]
  j := 0
  while j < kB {
    v := mem[pBagX + j]
    e := lookupP(pTop, pDep, pBLOut, pBagOut, pEdgesOut, BOut, u, v)
    mem[pProfRow + i * kB + j] := e
    j := j + 1
  }
  return 0
}

/-- Fills the dense `kB × kB` profile matrix `pProfRow` of one prefix node bag `pBagX[0..kB)`. -/
wram_def refInitPrefProfOne (rowP : ℕ)
    (pTop, pDep, pBLOut, pBagOut, pEdgesOut, BOut, pBagX, kB, pProfRow) {
  i := 0
  while i < kB {
    _r := rowP(pTop, pDep, pBLOut, pBagOut, pEdgesOut, BOut, pBagX, kB, pProfRow, i)
    i := i + 1
  }
  return 0
}

/-- Initializes `pProfFlat[x]` (`kB × kB` dense prefix) for every prefix node `x ∈ pPref[0..kPref)`. -/
wram_def refInitPrefProfs (oneP : ℕ)
    (pTop, pDep, pBLOut, pBagOut, pEdgesOut, BOut, pBL, pBag, pProfFlat, B, pPref, kPref) {
  idx := 0
  while idx < kPref {
    x := mem[pPref + idx]
    kB := mem[pBL + x]
    _r := oneP(pTop, pDep, pBLOut, pBagOut, pEdgesOut, BOut,
               pBag + x * B, kB, pProfFlat + x * (B * B))
    idx := idx + 1
  }
  return 0
}

/-- Pure dense `kB × kB` adjacency matrix of `H` induced on `bs`. -/
noncomputable def inducedAdjMat (H : SimpleGraph ℕ) (bs : List ℕ) : List ℕ :=
  encodeBoolMat bs.length fun i j => decide (H.Adj (bs.getD i 0) (bs.getD j 0))

/-- List after filling row `i` columns `< j` of `dst` (`kB × kB`) with `H.Adj`. -/
noncomputable def fillPrefRowList (H : SimpleGraph ℕ) (bs dst : List ℕ) (i j : ℕ) : List ℕ :=
  let k := bs.length
  (List.range (k * k)).map fun idx =>
    if idx / k = i ∧ idx % k < j then
      if H.Adj (bs.getD i 0) (bs.getD (idx % k) 0) then 1 else 0
    else dst.getD idx 0

/-- List after filling rows `< r` of `dst` (`kB × kB`) with `H.Adj`. -/
noncomputable def fillPrefMatList (H : SimpleGraph ℕ) (bs dst : List ℕ) (r : ℕ) : List ℕ :=
  let k := bs.length
  (List.range (k * k)).map fun idx =>
    if idx / k < r then
      if H.Adj (bs.getD (idx / k) 0) (bs.getD (idx % k) 0) then 1 else 0
    else dst.getD idx 0

lemma fillPrefRowList_length (H : SimpleGraph ℕ) (bs dst : List ℕ) (i j : ℕ) :
    (fillPrefRowList H bs dst i j).length = bs.length * bs.length := by
  simp [fillPrefRowList]

lemma fillPrefRowList_zero (H : SimpleGraph ℕ) (bs dst : List ℕ) (i : ℕ)
    (hdst : dst.length = bs.length * bs.length) :
    fillPrefRowList H bs dst i 0 = dst := by
  apply List.ext_getElem (by rw [fillPrefRowList_length, hdst])
  intro idx h1 h2
  simp only [fillPrefRowList, List.getElem_map, List.getElem_range, Nat.not_lt_zero, and_false, ↓reduceIte]
  exact List.getD_eq_getElem _ 0 h2

lemma fillPrefRowList_succ (H : SimpleGraph ℕ) {bs dst : List ℕ} {i j : ℕ}
    (hi : i < bs.length) (hj : j < bs.length) :
    (fillPrefRowList H bs dst i j).set (i * bs.length + j)
        (if H.Adj (bs.getD i 0) (bs.getD j 0) then 1 else 0) =
      fillPrefRowList H bs dst i (j + 1) := by
  apply List.ext_getElem (by simp [fillPrefRowList_length])
  intro idx h1 h2
  have hidx : idx < bs.length * bs.length := by simpa [fillPrefRowList_length] using h2
  have hk : 0 < bs.length := by wr_omega
  by_cases heq : idx = i * bs.length + j
  · subst heq
    rw [List.getElem_set_self h1]
    simp only [fillPrefRowList, List.getElem_map, List.getElem_range]
    have hdiv : (i * bs.length + j) / bs.length = i := by
      rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt hj, Nat.add_zero]
    have hmod : (i * bs.length + j) % bs.length = j := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    simp only [hdiv, hmod, Nat.lt_succ_self, and_self, ↓reduceIte]
  · rw [List.getElem_set_ne (Ne.symm heq) h1]
    simp only [fillPrefRowList, List.getElem_map, List.getElem_range]
    have hne : ¬ (idx / bs.length = i ∧ idx % bs.length = j) := by
      rintro ⟨h1', h2'⟩
      have hdm := Nat.div_add_mod idx bs.length
      rw [h1', h2', Nat.mul_comm] at hdm; exact heq hdm.symm
    have hiff : (idx / bs.length = i ∧ idx % bs.length < j) ↔
        (idx / bs.length = i ∧ idx % bs.length < j + 1) := by
      constructor <;> rintro ⟨a, b⟩
      · exact ⟨a, by wr_omega⟩
      · exact ⟨a, by have : idx % bs.length ≠ j := fun h => hne ⟨a, h⟩; wr_omega⟩
    simp only [hiff]

lemma fillPrefMatList_length (H : SimpleGraph ℕ) (bs dst : List ℕ) (r : ℕ) :
    (fillPrefMatList H bs dst r).length = bs.length * bs.length := by
  simp [fillPrefMatList]

lemma fillPrefMatList_zero (H : SimpleGraph ℕ) (bs dst : List ℕ)
    (hdst : dst.length = bs.length * bs.length) :
    fillPrefMatList H bs dst 0 = dst := by
  apply List.ext_getElem (by rw [fillPrefMatList_length, hdst])
  intro idx h1 h2
  simp only [fillPrefMatList, List.getElem_map, List.getElem_range, Nat.not_lt_zero, ↓reduceIte]
  exact List.getD_eq_getElem _ 0 h2

lemma fillPrefMatList_succ (H : SimpleGraph ℕ) (bs dst : List ℕ) (r : ℕ) :
    fillPrefRowList H bs (fillPrefMatList H bs dst r) r bs.length =
      fillPrefMatList H bs dst (r + 1) := by
  apply List.ext_getElem (by simp [fillPrefRowList_length, fillPrefMatList_length])
  intro idx h1 h2
  have hidx : idx < bs.length * bs.length := by simpa [fillPrefMatList_length] using h2
  have hk : 0 < bs.length := by
    rcases Nat.eq_zero_or_pos bs.length with h0 | h
    · rw [h0] at hidx; simp at hidx
    · exact h
  have hr : idx % bs.length < bs.length := Nat.mod_lt _ hk
  simp only [fillPrefRowList, List.getElem_map, List.getElem_range]
  by_cases heq : idx / bs.length = r
  · simp only [heq, hr, and_self, ↓reduceIte]
    simp only [fillPrefMatList, List.getElem_map, List.getElem_range, heq, Nat.lt_succ_self, ↓reduceIte]
  · simp only [heq, false_and, ↓reduceIte]
    rw [List.getD_eq_getElem _ 0 (by rw [fillPrefMatList_length]; exact hidx)]
    simp only [fillPrefMatList, List.getElem_map, List.getElem_range]
    have hiff : (idx / bs.length < r) ↔ (idx / bs.length < r + 1) := by wr_omega
    simp only [hiff]

lemma fillPrefMatList_full (H : SimpleGraph ℕ) (bs dst : List ℕ) :
    fillPrefMatList H bs dst bs.length = inducedAdjMat H bs := by
  apply List.ext_getElem (by simp [fillPrefMatList_length, inducedAdjMat, encodeBoolMat_length])
  intro idx h1 h2
  have hidx : idx < bs.length * bs.length := by simpa [inducedAdjMat, encodeBoolMat_length] using h2
  have hk : 0 < bs.length := by
    rcases Nat.eq_zero_or_pos bs.length with h0 | h
    · rw [h0] at hidx; simp at hidx
    · exact h
  have hq : idx / bs.length < bs.length := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hidx)
  simp only [fillPrefMatList, inducedAdjMat, encodeBoolMat, List.getElem_map, List.getElem_range,
    hq, ↓reduceIte, decide_eq_true_eq]

structure RefInitPrefRowIn where
  td : RefLookupTdData
  bs : List ℕ
  dst : List ℕ
  i : ℕ

def refInitPrefProfRowSpec (ws : ℕ) : Spec RefInitPrefRowIn where
  pre := fun d args =>
    ⨆ (pTop : ℕ) (pDep : ℕ) (pBLOut : ℕ) (pBagOut : ℕ) (pEdgesOut : ℕ) (pBagX : ℕ) (pProfRow : ℕ),
      ⌜args = [pTop, pDep, pBLOut, pBagOut, pEdgesOut, d.td.B, pBagX, d.bs.length, pProfRow, d.i] ∧
        RefLookupTdValid ws d.td ∧ d.i < d.bs.length ∧ d.dst.length = d.bs.length * d.bs.length ∧
        (∀ u ∈ d.bs, ∀ v ∈ d.bs,
          TdEdgeLookupOk d.td.cap d.td.B d.td.n d.td.topList d.td.depList d.td.blList
            d.td.bagFlat d.td.edgesFlat d.td.H u v) ∧
        d.bs.length * d.bs.length + 32 < 2 ^ ws⌝ *
      RefLookupTdHeap pTop pDep pBLOut pBagOut pEdgesOut d.td *
      Assn.list pBagX d.bs * Assn.list pProfRow d.dst
  post := fun d args r =>
    ⨆ (pTop : ℕ) (pDep : ℕ) (pBLOut : ℕ) (pBagOut : ℕ) (pEdgesOut : ℕ) (pBagX : ℕ) (pProfRow : ℕ),
      ⌜args = [pTop, pDep, pBLOut, pBagOut, pEdgesOut, d.td.B, pBagX, d.bs.length, pProfRow, d.i] ∧ r = 0⌝ *
      RefLookupTdHeap pTop pDep pBLOut pBagOut pEdgesOut d.td *
      Assn.list pBagX d.bs *
      Assn.list pProfRow (fillPrefRowList d.td.H d.bs d.dst d.i d.bs.length)

theorem refInitPrefProfRow_meets {ws : ℕ} {prog : Program} {f lookupP : ℕ} {Klu : ℕ}
    (hf : prog.procs[f]? = some (refInitPrefProfRow lookupP))
    (hlu : Meets ws prog lookupP ((refLookupEdgeInTDSpec ws).withCost fun (td, _, _) _ => Klu * (td.B + 1))) :
    Meets ws prog f ((refInitPrefProfRowSpec ws).withCost fun d _ =>
      d.bs.length * (Klu * (d.td.B + 1) + 55) + 40) := by
  sep_enter d with hval hi hdst hok hws
  sep_words
  have hkB_pos : 0 < d.bs.length := by wr_omega
  have hpBagX_end : pBagX + d.bs.length ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos hkB_pos); wr_omega
  have hpProf_end : pProfRow + d.bs.length * d.bs.length ≤ 2 ^ ws := by
    have := hwords_2 (List.ne_nil_of_length_pos (by rw [hdst]; exact Nat.mul_pos hkB_pos hkB_pos)); wr_omega
  have hu_get : d.bs[d.i]'hi = d.bs.getD d.i 0 := (List.getD_eq_getElem _ 0 hi).symm
  wr_set stepC := Klu * (d.td.B + 1) + 55 with hsc_def
  sep_step -- u := mem[pBagX + i]
  subst u
  sep_step -- j := 0
  sep_apply (show Assn.list pProfRow d.dst = Assn.list pProfRow (fillPrefRowList d.td.H d.bs d.dst d.i 0) from
    (fillPrefRowList_zero d.td.H d.bs d.dst d.i hdst).symm ▸ rfl)
  sep_while (fun st : ℕ × ℕ × ℕ =>
    (⟨[pTop, pDep, pBLOut, pBagOut, pEdgesOut, d.td.B, pBagX, d.bs.length, pProfRow, d.i,
        d.bs[d.i]'hi, st.1, st.2.1, st.2.2],
      st.1 ≤ d.bs.length,
      (d.bs.length - st.1) * stepC + 12,
      [RefLookupTdHeap pTop pDep pBLOut pBagOut pEdgesOut d.td,
       Assn.list pBagX d.bs,
       Assn.list pProfRow (fillPrefRowList d.td.H d.bs d.dst d.i st.1)]⟩ : SInv))
    (fun st => d.bs.length - st.1)
    from (0, 0, 0) with ⟨j, v0, e0⟩
  · have hj_lt : j < d.bs.length := by wr_omega
    have hidx_lt : d.i * d.bs.length + j < d.bs.length * d.bs.length := by
      have : (d.i + 1) * d.bs.length ≤ d.bs.length * d.bs.length := Nat.mul_le_mul_right _ hi
      have : (d.i + 1) * d.bs.length = d.i * d.bs.length + d.bs.length := by ring
      wr_omega
    have hstep_split : ((d.bs.length : ℤ) - (j : ℤ)) * (stepC : ℤ) =
        ((d.bs.length : ℤ) - ((j + 1 : ℕ) : ℤ)) * (stepC : ℤ) + (stepC : ℤ) := by push_cast; ring
    have hv_get : d.bs[j]'hj_lt = d.bs.getD j 0 := (List.getD_eq_getElem _ 0 hj_lt).symm
    have hok_uv := hok _ (List.getElem_mem hi) _ (List.getElem_mem hj_lt)
    sep_step -- v := mem[pBagX + j]
    subst v
    sep_step from (d.td, d.bs[d.i]'hi, d.bs[j]'hj_lt) -- e := lookupP(...)
    subst e
    have hlen_cur : (fillPrefRowList d.td.H d.bs d.dst d.i j).length = d.bs.length * d.bs.length :=
      fillPrefRowList_length ..
    sep_step -- mem[pProfRow + i * kB + j] := e
    rw [hu_get, hv_get, fillPrefRowList_succ d.td.H hi hj_lt]
    sep_step -- j := j + 1
  · have hjeq : j = d.bs.length := by wr_omega
    subst hjeq
    sep_step -- return 0

def refInitPrefProfOneSpec (ws : ℕ) : Spec (RefLookupTdData × List ℕ) where
  pre := fun (td, bs) args =>
    ⨆ (pTop : ℕ) (pDep : ℕ) (pBLOut : ℕ) (pBagOut : ℕ) (pEdgesOut : ℕ) (pBagX : ℕ) (pProfRow : ℕ),
      ⌜args = [pTop, pDep, pBLOut, pBagOut, pEdgesOut, td.B, pBagX, bs.length, pProfRow] ∧
        RefLookupTdValid ws td ∧
        (∀ u ∈ bs, ∀ v ∈ bs,
          TdEdgeLookupOk td.cap td.B td.n td.topList td.depList td.blList td.bagFlat td.edgesFlat td.H u v) ∧
        bs.length * bs.length + 32 < 2 ^ ws⌝ *
      RefLookupTdHeap pTop pDep pBLOut pBagOut pEdgesOut td *
      Assn.list pBagX bs * Assn.block pProfRow (bs.length * bs.length)
  post := fun (td, bs) args r =>
    ⨆ (pTop : ℕ) (pDep : ℕ) (pBLOut : ℕ) (pBagOut : ℕ) (pEdgesOut : ℕ) (pBagX : ℕ) (pProfRow : ℕ),
      ⌜args = [pTop, pDep, pBLOut, pBagOut, pEdgesOut, td.B, pBagX, bs.length, pProfRow] ∧ r = 0⌝ *
      RefLookupTdHeap pTop pDep pBLOut pBagOut pEdgesOut td *
      Assn.list pBagX bs * Assn.list pProfRow (inducedAdjMat td.H bs)

theorem refInitPrefProfOne_meets {ws : ℕ} {prog : Program} {f rowP : ℕ} {Krow : ℕ}
    (hf : prog.procs[f]? = some (refInitPrefProfOne rowP))
    (hrow : Meets ws prog rowP ((refInitPrefProfRowSpec ws).withCost fun d _ =>
      Krow * (d.bs.length * (d.td.B + 1) + 1))) :
    Meets ws prog f ((refInitPrefProfOneSpec ws).withCost fun (td, bs) _ =>
      bs.length * (Krow * (bs.length * (td.B + 1) + 1) + 45) + 35) := by
  sep_enter ⟨td, bs⟩ with hval hok hws
  sep_apply (show Assn.block pProfRow (bs.length * bs.length) =
    ⨆ dst0 : List ℕ, ⌜dst0.length = bs.length * bs.length⌝ * Assn.list pProfRow dst0 from rfl)
  sep_words
  wr_set stepC := Krow * (bs.length * (td.B + 1) + 1) + 45 with hsc_def
  sep_step -- i := 0
  sep_apply (show Assn.list pProfRow dst0 = Assn.list pProfRow (fillPrefMatList td.H bs dst0 0) from
    (fillPrefMatList_zero td.H bs dst0 ‹dst0.length = bs.length * bs.length›).symm ▸ rfl)
  sep_while (fun st : ℕ × ℕ =>
    (⟨[pTop, pDep, pBLOut, pBagOut, pEdgesOut, td.B, pBagX, bs.length, pProfRow, st.1, st.2],
      st.1 ≤ bs.length,
      (bs.length - st.1) * stepC + 12,
      [RefLookupTdHeap pTop pDep pBLOut pBagOut pEdgesOut td,
       Assn.list pBagX bs,
       Assn.list pProfRow (fillPrefMatList td.H bs dst0 st.1)]⟩ : SInv))
    (fun st => bs.length - st.1)
    from (0, 0) with ⟨i, r0⟩
  · have hi_lt : i < bs.length := by wr_omega
    have hstep_split : ((bs.length : ℤ) - (i : ℤ)) * (stepC : ℤ) =
        ((bs.length : ℤ) - ((i + 1 : ℕ) : ℤ)) * (stepC : ℤ) + (stepC : ℤ) := by push_cast; ring
    have hlen_cur : (fillPrefMatList td.H bs dst0 i).length = bs.length * bs.length :=
      fillPrefMatList_length ..
    sep_step from (⟨td, bs, fillPrefMatList td.H bs dst0 i, i⟩ : RefInitPrefRowIn)
    rw [fillPrefMatList_succ td.H bs dst0 i]
    sep_step -- i := i + 1
  · have hieq : i = bs.length := by wr_omega
    subst hieq
    rw [fillPrefMatList_full]
    sep_step -- return 0

/-- Pure `profFlat` update after initializing prefix nodes `pref[0..k)`. -/
noncomputable def initPrefProfsModel (H : SimpleGraph ℕ) (B : ℕ)
    (blList bagFlat pref : List ℕ) (prof0 : List ℕ) : ℕ → List ℕ
  | 0 => prof0
  | k + 1 =>
    let cur := initPrefProfsModel H B blList bagFlat pref prof0 k
    let x := pref.getD k 0
    let kB := blList.getD x 0
    let bs := (flatRow bagFlat B x).take kB
    let rowOld := flatRow cur (B * B) x
    let rowNew := inducedAdjMat H bs ++ rowOld.drop (kB * kB)
    flatSetRow cur (B * B) x rowNew

lemma initPrefProfsModel_length (H : SimpleGraph ℕ) (cap B : ℕ)
    (blList bagFlat pref prof0 : List ℕ)
    (hprof0 : prof0.length = cap * (B * B))
    (hpref_lt : ∀ i < pref.length, pref.getD i 0 < cap)
    (hbl_le : ∀ x < cap, blList.getD x 0 ≤ B)
    (hbag_len : bagFlat.length = cap * B) :
    ∀ k ≤ pref.length, (initPrefProfsModel H B blList bagFlat pref prof0 k).length = cap * (B * B)
  | 0, _ => hprof0
  | k + 1, hk => by
    have ih := initPrefProfsModel_length H cap B blList bagFlat pref prof0 hprof0 hpref_lt hbl_le hbag_len k (by wr_omega)
    dsimp only [initPrefProfsModel]
    have hx := hpref_lt k (by wr_omega)
    have hkB := hbl_le _ hx
    have hbs_len : ((flatRow bagFlat B (pref.getD k 0)).take (blList.getD (pref.getD k 0) 0)).length =
        blList.getD (pref.getD k 0) 0 := by
      rw [List.length_take, flatRow_length hbag_len hx]; wr_omega
    have hrow_len : (inducedAdjMat H ((flatRow bagFlat B (pref.getD k 0)).take (blList.getD (pref.getD k 0) 0)) ++
        (flatRow (initPrefProfsModel H B blList bagFlat pref prof0 k) (B * B) (pref.getD k 0)).drop
          (blList.getD (pref.getD k 0) 0 * blList.getD (pref.getD k 0) 0)).length = B * B := by
      rw [List.length_append, inducedAdjMat, encodeBoolMat_length, hbs_len, List.length_drop,
        flatRow_length ih hx]
      have : blList.getD (pref.getD k 0) 0 * blList.getD (pref.getD k 0) 0 ≤ B * B := Nat.mul_le_mul hkB hkB
      wr_omega
    exact flatSetRow_length ih hrow_len hx

lemma initPrefProfsModel_row_at (H : SimpleGraph ℕ) (cap B : ℕ)
    (blList bagFlat pref prof0 : List ℕ)
    (hprof0 : prof0.length = cap * (B * B))
    (hpref_lt : ∀ i < pref.length, pref.getD i 0 < cap)
    (hpref_nd : pref.Nodup)
    (hbl_le : ∀ x < cap, blList.getD x 0 ≤ B)
    (hbag_len : bagFlat.length = cap * B) :
    ∀ k ≤ pref.length, ∀ i < k,
      let x := pref.getD i 0
      let kB := blList.getD x 0
      (flatRow (initPrefProfsModel H B blList bagFlat pref prof0 k) (B * B) x).take (kB * kB) =
        inducedAdjMat H ((flatRow bagFlat B x).take kB)
  | 0, _, _, hi => by wr_omega
  | k + 1, hk, i, hi => by
    have hlen_k := initPrefProfsModel_length H cap B blList bagFlat pref prof0 hprof0 hpref_lt hbl_le hbag_len k (by wr_omega)
    have hxk := hpref_lt k (by wr_omega)
    have hkBk := hbl_le _ hxk
    have hbs_len : ((flatRow bagFlat B (pref.getD k 0)).take (blList.getD (pref.getD k 0) 0)).length =
        blList.getD (pref.getD k 0) 0 := by
      rw [List.length_take, flatRow_length hbag_len hxk]; wr_omega
    have hrow_len : (inducedAdjMat H ((flatRow bagFlat B (pref.getD k 0)).take (blList.getD (pref.getD k 0) 0)) ++
        (flatRow (initPrefProfsModel H B blList bagFlat pref prof0 k) (B * B) (pref.getD k 0)).drop
          (blList.getD (pref.getD k 0) 0 * blList.getD (pref.getD k 0) 0)).length = B * B := by
      rw [List.length_append, inducedAdjMat, encodeBoolMat_length, hbs_len, List.length_drop,
        flatRow_length hlen_k hxk]
      have : blList.getD (pref.getD k 0) 0 * blList.getD (pref.getD k 0) 0 ≤ B * B := Nat.mul_le_mul hkBk hkBk
      wr_omega
    dsimp only [initPrefProfsModel]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
    · have hne : pref.getD i 0 ≠ pref.getD k 0 := by
        rw [List.getD_eq_getElem _ 0 (by wr_omega), List.getD_eq_getElem _ 0 (by wr_omega)]
        intro heq; have := (List.Nodup.getElem_inj_iff hpref_nd).mp heq; wr_omega
      rw [flatRow_flatSetRow_ne hlen_k hrow_len hxk (hpref_lt i (by wr_omega)) hne]
      exact initPrefProfsModel_row_at H cap B blList bagFlat pref prof0 hprof0 hpref_lt hpref_nd hbl_le hbag_len k (by wr_omega) i hilt
    · rw [flatRow_flatSetRow_self hlen_k hrow_len hxk,
        List.take_append_of_le_length (by rw [inducedAdjMat, encodeBoolMat_length, hbs_len])]
      rw [show blList.getD (pref.getD i 0) 0 * blList.getD (pref.getD i 0) 0 =
        (inducedAdjMat H ((flatRow bagFlat B (pref.getD i 0)).take (blList.getD (pref.getD i 0) 0))).length from
        by rw [inducedAdjMat, encodeBoolMat_length, hbs_len], List.take_length]

structure RefInitPrefProfsIn where
  td : RefLookupTdData
  cap : ℕ
  B : ℕ
  blList : List ℕ
  bagFlat : List ℕ
  profFlat : List ℕ
  pref : List ℕ

def refInitPrefProfsSpec (ws : ℕ) : Spec RefInitPrefProfsIn where
  pre := fun d args =>
    ⨆ (pTop : ℕ) (pDep : ℕ) (pBLOut : ℕ) (pBagOut : ℕ) (pEdgesOut : ℕ)
      (pBL : ℕ) (pBag : ℕ) (pProfFlat : ℕ) (pPref : ℕ),
      ⌜args = [pTop, pDep, pBLOut, pBagOut, pEdgesOut, d.td.B,
          pBL, pBag, pProfFlat, d.B, pPref, d.pref.length] ∧
        RefLookupTdValid ws d.td ∧
        d.blList.length = d.cap ∧ d.bagFlat.length = d.cap * d.B ∧ d.profFlat.length = d.cap * (d.B * d.B) ∧
        (∀ i < d.pref.length, d.pref.getD i 0 < d.cap) ∧
        (∀ x < d.cap, d.blList.getD x 0 ≤ d.B) ∧
        (∀ i < d.pref.length,
          let x := d.pref.getD i 0
          let bs := (flatRow d.bagFlat d.B x).take (d.blList.getD x 0)
          ∀ u ∈ bs, ∀ v ∈ bs,
            TdEdgeLookupOk d.td.cap d.td.B d.td.n d.td.topList d.td.depList d.td.blList
              d.td.bagFlat d.td.edgesFlat d.td.H u v) ∧
        d.cap * (d.B * d.B) + d.pref.length + d.B * d.B + 32 < 2 ^ ws⌝ *
      RefLookupTdHeap pTop pDep pBLOut pBagOut pEdgesOut d.td *
      Assn.list pBL d.blList * Assn.list pBag d.bagFlat *
      Assn.list pProfFlat d.profFlat * Assn.list pPref d.pref
  post := fun d args r =>
    ⨆ (pTop : ℕ) (pDep : ℕ) (pBLOut : ℕ) (pBagOut : ℕ) (pEdgesOut : ℕ)
      (pBL : ℕ) (pBag : ℕ) (pProfFlat : ℕ) (pPref : ℕ),
      ⌜args = [pTop, pDep, pBLOut, pBagOut, pEdgesOut, d.td.B,
          pBL, pBag, pProfFlat, d.B, pPref, d.pref.length] ∧ r = 0⌝ *
      RefLookupTdHeap pTop pDep pBLOut pBagOut pEdgesOut d.td *
      Assn.list pBL d.blList * Assn.list pBag d.bagFlat *
      Assn.list pProfFlat (initPrefProfsModel d.td.H d.B d.blList d.bagFlat d.pref d.profFlat d.pref.length) *
      Assn.list pPref d.pref

theorem refInitPrefProfs_meets {ws : ℕ} {prog : Program} {f oneP : ℕ} {Kone : ℕ}
    (hf : prog.procs[f]? = some (refInitPrefProfs oneP))
    (hone : Meets ws prog oneP ((refInitPrefProfOneSpec ws).withCost fun (td, bs) _ =>
      Kone * (bs.length * (bs.length * (td.B + 1) + 1) + 1))) :
    Meets ws prog f ((refInitPrefProfsSpec ws).withCost fun d _ =>
      d.pref.length * (Kone * (d.B * (d.B * (d.td.B + 1) + 1) + 1) + 70) + 35) := by
  sep_enter d with hval hbl_len hbag_len hprof_len hpref_lt hbl_le hok hws
  sep_words
  have hcapB_le : d.cap * d.B ≤ d.cap * (d.B * d.B) := Nat.mul_le_mul_left d.cap (Nat.le_mul_self d.B)
  have hcap_le : d.cap ≤ d.cap * (d.B * d.B) ∨ d.B = 0 := by
    rcases Nat.eq_zero_or_pos d.B with h0 | hpos
    · exact Or.inr h0
    · exact Or.inl (Nat.le_mul_of_pos_right d.cap (Nat.mul_pos hpos hpos))
  wr_set stepC := Kone * (d.B * (d.B * (d.td.B + 1) + 1) + 1) + 70 with hsc_def
  sep_step -- idx := 0
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ =>
    (⟨[pTop, pDep, pBLOut, pBagOut, pEdgesOut, d.td.B,
        pBL, pBag, pProfFlat, d.B, pPref, d.pref.length,
        st.1, st.2.1, st.2.2.1, st.2.2.2],
      st.1 ≤ d.pref.length,
      (d.pref.length - st.1) * stepC + 12,
      [RefLookupTdHeap pTop pDep pBLOut pBagOut pEdgesOut d.td,
       Assn.list pBL d.blList, Assn.list pBag d.bagFlat,
       Assn.list pProfFlat (initPrefProfsModel d.td.H d.B d.blList d.bagFlat d.pref d.profFlat st.1),
       Assn.list pPref d.pref]⟩ : SInv))
    (fun st => d.pref.length - st.1)
    from (0, 0, 0, 0) with ⟨idx, x0, kB0, r0⟩
  · have hidx_lt : idx < d.pref.length := by wr_omega
    wr_set x := d.pref.getD idx 0
    have hx_get : d.pref[idx]'hidx_lt = x := (List.getD_eq_getElem _ 0 hidx_lt).symm
    have hx_cap : x < d.cap := hpref_lt idx hidx_lt
    wr_set kB := d.blList.getD x 0
    have hkB_get : d.blList[x]'(by wr_omega) = kB := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hkB_le : kB ≤ d.B := hbl_le x hx_cap
    have hkB2_le : kB * kB ≤ d.B * d.B := Nat.mul_le_mul hkB_le hkB_le
    wr_set cur := initPrefProfsModel d.td.H d.B d.blList d.bagFlat d.pref d.profFlat idx
    have hcur_len : cur.length = d.cap * (d.B * d.B) :=
      initPrefProfsModel_length d.td.H d.cap d.B d.blList d.bagFlat d.pref d.profFlat
        hprof_len hpref_lt hbl_le hbag_len idx (by wr_omega)
    wr_set bs := (flatRow d.bagFlat d.B x).take kB
    have hbs_len : bs.length = kB := by rw [List.length_take, flatRow_length hbag_len hx_cap]; wr_omega
    have hxB_fit : x * d.B + d.B ≤ d.bagFlat.length := by
      have : (x + 1) * d.B ≤ d.cap * d.B := Nat.mul_le_mul_right d.B hx_cap
      have : (x + 1) * d.B = x * d.B + d.B := by ring
      wr_omega
    have hxB2_fit : x * (d.B * d.B) + d.B * d.B ≤ cur.length := by
      have : (x + 1) * (d.B * d.B) ≤ d.cap * (d.B * d.B) := Nat.mul_le_mul_right _ hx_cap
      have : (x + 1) * (d.B * d.B) = x * (d.B * d.B) + d.B * d.B := by ring
      wr_omega
    have hpPref_end : pPref + d.pref.length ≤ 2 ^ ws := by
      have := hwords_4 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hpBL_end : pBL + d.cap ≤ 2 ^ ws := by
      have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hpBag_x : pBag + x * d.B < 2 ^ ws := by
      rcases Nat.eq_zero_or_pos d.B with hB0 | hB
      · rw [hB0]; simp; exact hwords_12
      · have := hwords_2 (List.ne_nil_of_length_pos (by rw [hbag_len]; exact Nat.mul_pos (by wr_omega) hB))
        have : x * d.B < d.cap * d.B := Nat.mul_lt_mul_of_pos_right hx_cap hB
        wr_omega
    have hpProf_x : pProfFlat + x * (d.B * d.B) < 2 ^ ws := by
      rcases Nat.eq_zero_or_pos d.B with hB0 | hB
      · rw [hB0]; simp; exact hwords_13
      · have := hwords_3 (List.ne_nil_of_length_pos (by rw [hprof_len]; exact Nat.mul_pos (by wr_omega) (Nat.mul_pos hB hB)))
        have : x * (d.B * d.B) < d.cap * (d.B * d.B) := Nat.mul_lt_mul_of_pos_right hx_cap (Nat.mul_pos hB hB)
        wr_omega
    have hstep_split : ((d.pref.length : ℤ) - (idx : ℤ)) * (stepC : ℤ) =
        ((d.pref.length : ℤ) - ((idx + 1 : ℕ) : ℤ)) * (stepC : ℤ) + (stepC : ℤ) := by push_cast; ring
    sep_step -- x := mem[pPref + idx]
    rw [hx_get] at hx_1; subst hx_1
    sep_step -- kB := mem[pBL + x]
    rw [hkB_get] at hkB_1; subst hkB_1
    sep_apply (list_split_flatRow_pp pBag x d.B kB d.bagFlat hxB_fit hkB_le)
    sep_apply (list_split_flatRow_pp pProfFlat x (d.B * d.B) (kB * kB) cur hxB2_fit hkB2_le)
    have htake_len : ((flatRow cur (d.B * d.B) x).take (kB * kB)).length = bs.length * bs.length := by
      rw [List.length_take, flatRow_length hcur_len hx_cap, hbs_len]; wr_omega
    sep_apply (Assn.list_le_block (a := pProfFlat + x * (d.B * d.B)) htake_len)
    have hws_one : bs.length * bs.length + 32 < 2 ^ ws := by rw [hbs_len]; wr_omega
    have hok_x := hok idx hidx_lt
    sep_step from (d.td, bs) -- _r := oneP(...)
    sep_apply (list_split_flatRow_pp pBag x d.B kB d.bagFlat hxB_fit hkB_le).symm
    have hrow_new_len : (inducedAdjMat d.td.H bs ++ (flatRow cur (d.B * d.B) x).drop (kB * kB)).length =
        d.B * d.B := by
      rw [List.length_append, inducedAdjMat, encodeBoolMat_length, hbs_len, List.length_drop,
        flatRow_length hcur_len hx_cap]; wr_omega
    have hreasm : Assn.list pProfFlat (cur.take (x * (d.B * d.B))) *
        Assn.list (pProfFlat + x * (d.B * d.B)) (inducedAdjMat d.td.H bs) *
        Assn.list (pProfFlat + x * (d.B * d.B) + kB * kB) ((flatRow cur (d.B * d.B) x).drop (kB * kB)) *
        Assn.list (pProfFlat + x * (d.B * d.B) + d.B * d.B) (cur.drop (x * (d.B * d.B) + d.B * d.B)) =
        Assn.list pProfFlat (initPrefProfsModel d.td.H d.B d.blList d.bagFlat d.pref d.profFlat (idx + 1)) := by
      have h1 : Assn.list (pProfFlat + x * (d.B * d.B)) (inducedAdjMat d.td.H bs) *
          Assn.list (pProfFlat + x * (d.B * d.B) + kB * kB) ((flatRow cur (d.B * d.B) x).drop (kB * kB)) =
          Assn.list (pProfFlat + x * (d.B * d.B))
            (inducedAdjMat d.td.H bs ++ (flatRow cur (d.B * d.B) x).drop (kB * kB)) := by
        rw [Assn.list_append, inducedAdjMat, encodeBoolMat_length, hbs_len]
      have h2 : x * (d.B * d.B) + d.B * d.B = (x + 1) * (d.B * d.B) := by ring
      calc _ = Assn.list pProfFlat (cur.take (x * (d.B * d.B))) *
              (Assn.list (pProfFlat + x * (d.B * d.B)) (inducedAdjMat d.td.H bs) *
               Assn.list (pProfFlat + x * (d.B * d.B) + kB * kB) ((flatRow cur (d.B * d.B) x).drop (kB * kB))) *
              Assn.list (pProfFlat + (x + 1) * (d.B * d.B)) (cur.drop ((x + 1) * (d.B * d.B))) := by
            rw [← h2]; ac_rfl
        _ = Assn.list pProfFlat (cur.take (x * (d.B * d.B))) *
              Assn.list (pProfFlat + x * (d.B * d.B))
                (inducedAdjMat d.td.H bs ++ (flatRow cur (d.B * d.B) x).drop (kB * kB)) *
              Assn.list (pProfFlat + (x + 1) * (d.B * d.B)) (cur.drop ((x + 1) * (d.B * d.B))) := by rw [h1]
        _ = _ := (assn_flat_set_row pProfFlat hcur_len hrow_new_len hx_cap).symm
    sep_apply hreasm
    have hcost_le : Kone * (bs.length * (bs.length * (d.td.B + 1) + 1) + 1) ≤
        Kone * (d.B * (d.B * (d.td.B + 1) + 1) + 1) := by
      apply Nat.mul_le_mul_left Kone
      have : bs.length * (d.td.B + 1) ≤ d.B * (d.td.B + 1) := Nat.mul_le_mul_right _ (by wr_omega)
      have : bs.length * (bs.length * (d.td.B + 1) + 1) ≤ d.B * (d.B * (d.td.B + 1) + 1) :=
        Nat.mul_le_mul (by wr_omega) (by wr_omega)
      wr_omega
    sep_step -- idx := idx + 1
  · have heq : idx = d.pref.length := by wr_omega
    subst heq
    sep_step -- return 0

/-- Deterministic module for prefix-node profile initialization. -/
def refinePrefProfMod : WordRAM.Module String :=
  ⟨[("refLookupInBag", fun i => refLookupInBag (i "clIdxOf")),
    ("refLookupEdgeInTD", fun i => refLookupEdgeInTD (i "refLookupInBag")),
    ("refInitPrefProfRow", fun i => refInitPrefProfRow (i "refLookupEdgeInTD")),
    ("refInitPrefProfOne", fun i => refInitPrefProfOne (i "refInitPrefProfRow")),
    ("refInitPrefProfs", fun i => refInitPrefProfs (i "refInitPrefProfOne"))]⟩

theorem refinePrefProfMod_noRand : refinePrefProfMod.NoRand := by
  intro ⟨name, body⟩ hmem idx
  simp only [refinePrefProfMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h <;> cases h <;>
    simp [refLookupInBag, refLookupEdgeInTD, refInitPrefProfRow, refInitPrefProfOne,
      refInitPrefProfs, Stmt.NoRand]

theorem refinePrefProfMod_meetsO :
    ∃ Klu Kinit : ℕ, ∀ {ws : ℕ} {prog : Program} {idx : String → ℕ},
      clCoreMod.Placed prog idx →
      refinePrefProfMod.Placed prog idx →
      Meets ws prog (idx "refLookupEdgeInTD")
        ((refLookupEdgeInTDSpec ws).withCost fun (td, _, _) _ => Klu * (td.B + 1)) ∧
      Meets ws prog (idx "refInitPrefProfs")
        ((refInitPrefProfsSpec ws).withCost fun d _ =>
          Kinit * (d.pref.length * (d.B * (d.B * (d.td.B + 1) + 1) + 1) + 1)) := by
  let Kidx : ℕ := 30
  let K1 : ℕ := 2 * Kidx + 160
  let K2 : ℕ := K1 + 95
  let K3 : ℕ := K2 + 80
  refine ⟨K1, K3 + 105, fun {ws prog idx} hc hp => ?_⟩
  have hidx : Meets ws prog (idx "clIdxOf")
      ((clIdxOfSpec ws).withCost fun (xs, _) _ => Kidx * (xs.length + 1)) :=
    (clIdxOf_meets (hc "clIdxOf" (fun _ => clIdxOf) (by first | mem_step | simp [clCoreMod]))).withCost_mono
      fun (xs, _) _ => by dsimp only [Kidx]; wr_omega
  have hin := refLookupInBag_meets
    (hp "refLookupInBag" (fun i => refLookupInBag (i "clIdxOf")) (by first | mem_step | simp [refinePrefProfMod])) hidx
  have hin' : Meets ws prog (idx "refLookupInBag")
      ((refLookupInBagSpec ws).withCost fun (_, B, _, _, _, _, _, _, _) _ => (2 * Kidx + 80) * (B + 1)) :=
    hin.withCost_mono fun (_, B, _, _, _, _, _, _, _) _ => by
      dsimp only; have : 80 ≤ 80 * (B + 1) := by wr_omega
      have : (2 * Kidx + 80) * (B + 1) = 2 * (Kidx * (B + 1)) + 80 * (B + 1) := by ring
      wr_omega
  have hlu := refLookupEdgeInTD_meets
    (hp "refLookupEdgeInTD" (fun i => refLookupEdgeInTD (i "refLookupInBag")) (by first | mem_step | simp [refinePrefProfMod])) hin'
  have hlu' : Meets ws prog (idx "refLookupEdgeInTD")
      ((refLookupEdgeInTDSpec ws).withCost fun (td, _, _) _ => K1 * (td.B + 1)) :=
    hlu.withCost_mono fun (td, _, _) _ => by
      dsimp only [K1]; have : 80 ≤ 80 * (td.B + 1) := by wr_omega
      have : (2 * Kidx + 160) * (td.B + 1) = (2 * Kidx + 80) * (td.B + 1) + 80 * (td.B + 1) := by ring
      wr_omega
  have hrow := refInitPrefProfRow_meets
    (hp "refInitPrefProfRow" (fun i => refInitPrefProfRow (i "refLookupEdgeInTD")) (by first | mem_step | simp [refinePrefProfMod])) hlu'
  have hrow' : Meets ws prog (idx "refInitPrefProfRow")
      ((refInitPrefProfRowSpec ws).withCost fun d _ => K2 * (d.bs.length * (d.td.B + 1) + 1)) :=
    hrow.withCost_mono fun d _ => by
      dsimp only [K2]
      have h1 : K1 * (d.td.B + 1) + 55 ≤ (K1 + 55) * (d.td.B + 1) := by wr_nlinarith
      have h2 := Nat.mul_le_mul_left d.bs.length h1
      wr_nlinarith
  have hone := refInitPrefProfOne_meets
    (hp "refInitPrefProfOne" (fun i => refInitPrefProfOne (i "refInitPrefProfRow")) (by first | mem_step | simp [refinePrefProfMod])) hrow'
  have hone' : Meets ws prog (idx "refInitPrefProfOne")
      ((refInitPrefProfOneSpec ws).withCost fun (td, bs) _ =>
        K3 * (bs.length * (bs.length * (td.B + 1) + 1) + 1)) :=
    hone.withCost_mono fun (td, bs) _ => by
      dsimp only [K3]
      have h1 : K2 * (bs.length * (td.B + 1) + 1) + 45 ≤ (K2 + 45) * (bs.length * (td.B + 1) + 1) := by wr_nlinarith
      have h2 := Nat.mul_le_mul_left bs.length h1
      wr_nlinarith
  have hall := refInitPrefProfs_meets
    (hp "refInitPrefProfs" (fun i => refInitPrefProfs (i "refInitPrefProfOne")) (by first | mem_step | simp [refinePrefProfMod])) hone'
  refine ⟨hlu', hall.withCost_mono fun d _ => ?_⟩
  wr_set U := d.B * (d.B * (d.td.B + 1) + 1) + 1
  have hU : 1 ≤ U := by wr_omega
  have h1 : K3 * U + 70 ≤ (K3 + 70) * U := by wr_nlinarith
  have h2 := Nat.mul_le_mul_left d.pref.length h1
  wr_nlinarith

end RefInitPrefProfs

end MinorDecomp.Dyn
