module

public import MinorDecomp.Dyn.WramPrefixData

import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# The bags of the prefix in the names of the torso, for `refRefine`

The profiles of the nodes of the prefix `W` are adjacency matrices of the torso `G_c` of the
closure on the bags of `W`. The torso stage names a vertex `v` of `X` by its index `vToX[v]`, so
`refInitPrefProfs` must read the bags of `W` in these names. The procedure `refMapPrefBags`
writes, for each node `x` of `W`, the row `vToX[bag(x)]` into a copy `cb` of the bag array, at
the row of `x`. Its cost is `O(|W| * (B + 1) + 1)`, since it touches only the rows of `W`.

* `refMapBagRow`: one row.
* `refMapPrefBags`: all rows of `W`.
* `refMapPrefModel_row`: the row of each node of `W` after the run.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std

section RefMapBags

/-! ## One row -/

/-- Writes `cb[x * B + j] := vToX[bag[x * B + j]]` for `j < kB` (`O(kB + 1)`). -/
wram_def refMapBagRow (pBag, x, B, kB, pVToX, pCBag) {
  base := x * B
  j := 0
  while j < kB {
    u := mem[pBag + base + j]
    v := mem[pVToX + u]
    mem[pCBag + base + j] := v
    j := j + 1
  }
  return 0
}

/-- The array `cb` after the first `j` steps of `refMapBagRow`. -/
def refMapRowModel (bagFlat vToX cb : List ℕ) (B x : ℕ) : ℕ → List ℕ
  | 0 => cb
  | j + 1 => (refMapRowModel bagFlat vToX cb B x j).set (x * B + j)
      (vToX.getD (bagFlat.getD (x * B + j) 0) 0)

lemma refMapRowModel_length (bagFlat vToX cb : List ℕ) (B x j : ℕ) :
    (refMapRowModel bagFlat vToX cb B x j).length = cb.length := by
  induction j with
  | zero => rfl
  | succ j ih => simp [refMapRowModel, ih]

/-- An entry of `cb` after `j` steps: the image of the bag entry inside the first `j` places of
row `x`, and the old entry elsewhere. -/
lemma refMapRowModel_getD (bagFlat vToX cb : List ℕ) (B x j : ℕ) {p : ℕ} (hp : p < cb.length) :
    (refMapRowModel bagFlat vToX cb B x j).getD p 0 =
      if x * B ≤ p ∧ p < x * B + j then vToX.getD (bagFlat.getD p 0) 0 else cb.getD p 0 := by
  induction j with
  | zero =>
    have hn : ¬ (x * B ≤ p ∧ p < x * B + 0) := by wr_omega
    simp only [refMapRowModel, hn, ↓reduceIte]
  | succ j ih =>
    simp only [refMapRowModel]
    by_cases hpj : p = x * B + j
    · subst hpj
      rw [List.getD_eq_getElem _ 0 (by rw [List.length_set, refMapRowModel_length]; exact hp),
        List.getElem_set_self]
      simp
    · rw [List.getD_eq_getElem _ 0 (by rw [List.length_set, refMapRowModel_length]; exact hp),
        List.getElem_set_ne (Ne.symm hpj), ← List.getD_eq_getElem _ 0, ih]
      by_cases hin : x * B ≤ p ∧ p < x * B + j
      · have hin2 : x * B ≤ p ∧ p < x * B + (j + 1) := ⟨hin.1, by wr_omega⟩
        simp only [hin, hin2]
      · have hin' : ¬ (x * B ≤ p ∧ p < x * B + (j + 1)) := by wr_omega
        simp only [hin, hin', ↓reduceIte]

/-- The input of `refMapBagRow`: the bag array, the map `vToX`, the target `cb`, the stride `B`,
the row `x` and its length `kB`. -/
structure RefMapRowIn where
  bagFlat : List ℕ
  vToX : List ℕ
  cb : List ℕ
  B : ℕ
  x : ℕ
  kB : ℕ

/-- Specification of `refMapBagRow`. -/
def refMapBagRowSpec (ws : ℕ) : Spec RefMapRowIn where
  pre := fun d args =>
    ⨆ (pBag : ℕ) (pVToX : ℕ) (pCBag : ℕ),
      ⌜args = [pBag, d.x, d.B, d.kB, pVToX, pCBag] ∧
        d.x * d.B + d.kB ≤ d.bagFlat.length ∧ d.x * d.B + d.kB ≤ d.cb.length ∧
        (∀ j < d.kB, d.bagFlat.getD (d.x * d.B + j) 0 < d.vToX.length) ∧
        d.bagFlat.length + d.cb.length + 16 < 2 ^ ws⌝ *
      Assn.list pBag d.bagFlat * Assn.list pVToX d.vToX * Assn.list pCBag d.cb
  post := fun d args r =>
    ⨆ (pBag : ℕ) (pVToX : ℕ) (pCBag : ℕ),
      ⌜args = [pBag, d.x, d.B, d.kB, pVToX, pCBag] ∧ r = 0⌝ *
      Assn.list pBag d.bagFlat * Assn.list pVToX d.vToX *
      Assn.list pCBag (refMapRowModel d.bagFlat d.vToX d.cb d.B d.x d.kB)

private irreducible_def RefMapRowInv (d : RefMapRowIn) (j : ℕ) (cCur : List ℕ) : Prop :=
  j ≤ d.kB ∧ cCur = refMapRowModel d.bagFlat d.vToX d.cb d.B d.x j

theorem refMapBagRow_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refMapBagRow) :
    Meets ws prog f ((refMapBagRowSpec ws).withCost fun d _ => 40 * d.kB + 30) := by
  sep_enter d with hbag hcb hu hws
  sep_words
  sep_step -- base := x * B
  sep_step -- j := 0
  sep_while (fun st : ℕ × List ℕ × ℕ × ℕ =>
    (⟨[pBag, d.x, d.B, d.kB, pVToX, pCBag, d.x * d.B, st.1, st.2.2.1, st.2.2.2],
      RefMapRowInv d st.1 st.2.1,
      40 * (d.kB - st.1) + 12,
      [Assn.list pBag d.bagFlat, Assn.list pVToX d.vToX, Assn.list pCBag st.2.1]⟩ : SInv))
    (fun st => d.kB - st.1)
    from (0, d.cb, 0, 0)
    with ⟨j, cCur, u0, v0⟩
  · rw [RefMapRowInv_def] at hinv
    rcases hinv with ⟨hj_le, hcCur⟩
    have hj_lt : j < d.kB := by wr_omega
    have hcLen : cCur.length = d.cb.length := by rw [hcCur, refMapRowModel_length]
    have hidx_bag : d.x * d.B + j < d.bagFlat.length := by wr_omega
    have hidx_cb : d.x * d.B + j < cCur.length := by wr_omega
    have hu_lt : d.bagFlat[d.x * d.B + j]'hidx_bag < d.vToX.length := by
      have := hu j hj_lt
      rwa [List.getD_eq_getElem _ 0 hidx_bag] at this
    have hpB : pBag + (d.x * d.B + j) < 2 ^ ws := by
      have := hwords (List.ne_nil_of_length_pos (show 0 < d.bagFlat.length by wr_omega)); wr_omega
    have hpC : pCBag + (d.x * d.B + j) < 2 ^ ws := by
      have := hwords_3 (List.ne_nil_of_length_pos (show 0 < d.cb.length by wr_omega)); wr_omega
    have hpV : pVToX + d.bagFlat[d.x * d.B + j]'hidx_bag < 2 ^ ws := by
      have := hwords_2 (List.ne_nil_of_length_pos (show 0 < d.vToX.length by wr_omega)); wr_omega
    have hj1 : j + 1 < 2 ^ ws := by wr_omega
    sep_step -- u := mem[pBag + base + j]
    sep_step -- v := mem[pVToX + u]
    sep_step -- mem[pCBag + base + j] := v
    have hinv' : RefMapRowInv d (j + 1) (cCur.set (d.x * d.B + j)
        (d.vToX[d.bagFlat[d.x * d.B + j]'hidx_bag]'hu_lt)) := by
      rw [RefMapRowInv_def]
      refine ⟨by wr_omega, ?_⟩
      rw [hcCur, List.getD_eq_getElem _ 0 hu_lt |>.symm, List.getD_eq_getElem _ 0 hidx_bag |>.symm]
      rfl
    sep_step -- j := j + 1
  · rw [RefMapRowInv_def] at hinv
    rcases hinv with ⟨hj_le, hcCur⟩
    have hj_eq : j = d.kB := by wr_omega
    subst hj_eq; subst hcCur
    sep_step -- return 0
  · rw [RefMapRowInv_def]; exact ⟨Nat.zero_le _, rfl⟩

/-! ## All rows of the prefix -/

/-- Maps the bag row of each node `x = W[i]` (`O(|W| * (B + 1) + 1)`). -/
wram_def refMapPrefBags (rowP : ℕ) (pW, kW, pBagLen, pBag, B, pVToX, pCBag) {
  i := 0
  while i < kW {
    x := mem[pW + i]
    kB := mem[pBagLen + x]
    _r := rowP(pBag, x, B, kB, pVToX, pCBag)
    i := i + 1
  }
  return 0
}

/-- The array `cb` after the rows of the first `i` nodes of `W`. -/
def refMapPrefModel (W blList bagFlat vToX cb : List ℕ) (B : ℕ) : ℕ → List ℕ
  | 0 => cb
  | i + 1 => refMapRowModel bagFlat vToX (refMapPrefModel W blList bagFlat vToX cb B i) B
      (W.getD i 0) (blList.getD (W.getD i 0) 0)

lemma refMapPrefModel_length (W blList bagFlat vToX cb : List ℕ) (B i : ℕ) :
    (refMapPrefModel W blList bagFlat vToX cb B i).length = cb.length := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [refMapPrefModel, refMapRowModel_length, ih]

/-- An entry of `cb` after the rows of the first `i` nodes: the image of the bag entry inside one
of these rows, and the old entry elsewhere. -/
lemma refMapPrefModel_getD (W blList bagFlat vToX cb : List ℕ) (B i : ℕ) {p : ℕ}
    (hp : p < cb.length) :
    (refMapPrefModel W blList bagFlat vToX cb B i).getD p 0 =
      if ∃ i' < i, W.getD i' 0 * B ≤ p ∧ p < W.getD i' 0 * B + blList.getD (W.getD i' 0) 0
      then vToX.getD (bagFlat.getD p 0) 0 else cb.getD p 0 := by
  induction i with
  | zero => simp [refMapPrefModel]
  | succ i ih =>
    simp only [refMapPrefModel]
    rw [refMapRowModel_getD _ _ _ _ _ _ (by rw [refMapPrefModel_length]; exact hp), ih]
    by_cases hnew : W.getD i 0 * B ≤ p ∧ p < W.getD i 0 * B + blList.getD (W.getD i 0) 0
    · have hex : ∃ i' < i + 1, W.getD i' 0 * B ≤ p ∧
          p < W.getD i' 0 * B + blList.getD (W.getD i' 0) 0 := ⟨i, by wr_omega, hnew⟩
      simp only [hnew, hex, and_self, ↓reduceIte]
    · have hiff : (∃ i' < i + 1, W.getD i' 0 * B ≤ p ∧
          p < W.getD i' 0 * B + blList.getD (W.getD i' 0) 0) ↔
          ∃ i' < i, W.getD i' 0 * B ≤ p ∧ p < W.getD i' 0 * B + blList.getD (W.getD i' 0) 0 := by
        constructor
        · rintro ⟨i', hi', h'⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | rfl
          · exact ⟨i', hlt, h'⟩
          · exact absurd h' hnew
        · rintro ⟨i', hi', h'⟩
          exact ⟨i', by wr_omega, h'⟩
      simp only [hnew, hiff, ↓reduceIte]

/-- An entry of a row of a flat array. -/
lemma refFlatRow_getElem {l : List ℕ} {B x j : ℕ} (hj : j < B) (hlen : x * B + B ≤ l.length)
    (h1 : j < (flatRow l B x).length) :
    (flatRow l B x)[j]'h1 = l[x * B + j]'(by wr_omega) := by
  simp only [flatRow, List.getElem_take, List.getElem_drop]

/-- **The row of a node of `W` after `refMapPrefBags`.** It is the row of the bag array, with
each vertex `u` replaced by `vToX[u]`. -/
lemma refMapPrefModel_row {W blList bagFlat vToX cb : List ℕ} {cap B : ℕ}
    (hbag : bagFlat.length = cap * B) (hcb : cb.length = cap * B) {x : ℕ} (hx : x ∈ W)
    (hxc : x < cap) (hbl : blList.getD x 0 ≤ B) :
    (flatRow (refMapPrefModel W blList bagFlat vToX cb B W.length) B x).take
        (blList.getD x 0) =
      ((flatRow bagFlat B x).take (blList.getD x 0)).map fun u => vToX.getD u 0 := by
  have hrow : x * B + B ≤ cap * B := by
    have := Nat.mul_le_mul_right B hxc
    rw [Nat.succ_mul] at this
    exact this
  have hmlen : (refMapPrefModel W blList bagFlat vToX cb B W.length).length = cap * B := by
    rw [refMapPrefModel_length, hcb]
  apply List.ext_getElem
  · rw [List.length_take, List.length_map, List.length_take, flatRow_length hmlen hxc,
      flatRow_length hbag hxc]
  · intro j h1 h2
    have hjl : j < blList.getD x 0 := by
      rw [List.length_take] at h1; wr_omega
    have hjB : j < B := by wr_omega
    have hidx : x * B + j < cap * B := by wr_omega
    have hex : ∃ i'' < W.length, W.getD i'' 0 * B ≤ x * B + j ∧
        x * B + j < W.getD i'' 0 * B + blList.getD (W.getD i'' 0) 0 := by
      obtain ⟨i', hi', hix⟩ := List.getElem_of_mem hx
      refine ⟨i', hi', ?_⟩
      rw [List.getD_eq_getElem _ 0 hi', hix]
      wr_omega
    have hL : (refMapPrefModel W blList bagFlat vToX cb B W.length)[x * B + j]'(by wr_omega) =
        vToX.getD (bagFlat.getD (x * B + j) 0) 0 := by
      rw [← List.getD_eq_getElem _ 0 (by wr_omega),
        refMapPrefModel_getD _ _ _ _ _ _ _ (by rw [hcb]; exact hidx)]
      simp only [hex, ↓reduceIte]
    rw [List.getElem_take, List.getElem_map, List.getElem_take,
      refFlatRow_getElem hjB (by rw [hmlen]; exact hrow),
      refFlatRow_getElem hjB (by rw [hbag]; exact hrow), hL,
      List.getD_eq_getElem _ 0 (show x * B + j < bagFlat.length by wr_omega)]

/-- The input of `refMapPrefBags`: the prefix `W` (node ids), the bag lengths and the bag array
of capacity `cap` and stride `B`, the map `vToX`, and the target `cb`. -/
structure RefMapPrefIn where
  W : List ℕ
  blList : List ℕ
  bagFlat : List ℕ
  vToX : List ℕ
  cb : List ℕ
  cap : ℕ
  B : ℕ

/-- Specification of `refMapPrefBags`. -/
def refMapPrefBagsSpec (ws : ℕ) : Spec RefMapPrefIn where
  pre := fun d args =>
    ⨆ (pW : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pVToX : ℕ) (pCBag : ℕ),
      ⌜args = [pW, d.W.length, pBagLen, pBag, d.B, pVToX, pCBag] ∧
        d.blList.length = d.cap ∧ d.bagFlat.length = d.cap * d.B ∧
        d.cb.length = d.cap * d.B ∧ (∀ x ∈ d.W, x < d.cap) ∧
        (∀ x ∈ d.W, d.blList.getD x 0 ≤ d.B) ∧
        (∀ x ∈ d.W, ∀ j < d.blList.getD x 0, d.bagFlat.getD (x * d.B + j) 0 < d.vToX.length) ∧
        2 * (d.cap * d.B) + d.W.length + d.cap + 16 < 2 ^ ws⌝ *
      Assn.list pW d.W * Assn.list pBagLen d.blList * Assn.list pBag d.bagFlat *
      Assn.list pVToX d.vToX * Assn.list pCBag d.cb
  post := fun d args r =>
    ⨆ (pW : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pVToX : ℕ) (pCBag : ℕ),
      ⌜args = [pW, d.W.length, pBagLen, pBag, d.B, pVToX, pCBag] ∧ r = 0⌝ *
      Assn.list pW d.W * Assn.list pBagLen d.blList * Assn.list pBag d.bagFlat *
      Assn.list pVToX d.vToX *
      Assn.list pCBag (refMapPrefModel d.W d.blList d.bagFlat d.vToX d.cb d.B d.W.length)

theorem refMapPrefBags_meets {ws : ℕ} {prog : Program} {f rowP : ℕ} {Krow : ℕ}
    (hp : prog.procs[f]? = some (refMapPrefBags rowP))
    (hrow : Meets ws prog rowP ((refMapBagRowSpec ws).withCost fun d _ => Krow * (d.kB + 1))) :
    Meets ws prog f ((refMapPrefBagsSpec ws).withCost fun d _ =>
      d.W.length * (Krow * (d.B + 1) + 40) + 30) := by
  sep_enter d with hblL hbagL hcbL hWlt hbl hu hws
  sep_words
  wr_set stepC := Krow * (d.B + 1) + 40 with hsc_def
  sep_step -- i := 0
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ =>
    (⟨[pW, d.W.length, pBagLen, pBag, d.B, pVToX, pCBag, st.1, st.2.1, st.2.2.1, st.2.2.2],
      st.1 ≤ d.W.length,
      (d.W.length - st.1) * stepC + 12,
      [Assn.list pW d.W, Assn.list pBagLen d.blList, Assn.list pBag d.bagFlat,
       Assn.list pVToX d.vToX,
       Assn.list pCBag (refMapPrefModel d.W d.blList d.bagFlat d.vToX d.cb d.B st.1)]⟩ : SInv))
    (fun st => d.W.length - st.1)
    from (0, 0, 0, 0) with ⟨i, x0, kB0, r0⟩
  · have hi_lt : i < d.W.length := by wr_omega
    have hxW : d.W[i]'hi_lt ∈ d.W := List.getElem_mem hi_lt
    have hxc : d.W[i]'hi_lt < d.cap := hWlt _ hxW
    have hx_get : d.W.getD i 0 = d.W[i]'hi_lt := List.getD_eq_getElem _ 0 hi_lt
    have hkB_get : d.blList.getD (d.W[i]'hi_lt) 0 = d.blList[d.W[i]'hi_lt]'(by wr_omega) :=
      List.getD_eq_getElem _ 0 (by wr_omega)
    have hkB_le : d.blList[d.W[i]'hi_lt]'(by wr_omega) ≤ d.B := hkB_get ▸ hbl _ hxW
    have hrowfit : d.W[i]'hi_lt * d.B + d.B ≤ d.cap * d.B := by
      have := Nat.mul_le_mul_right d.B hxc
      rw [Nat.succ_mul] at this
      exact this
    have hcurL : (refMapPrefModel d.W d.blList d.bagFlat d.vToX d.cb d.B i).length =
        d.cap * d.B := by rw [refMapPrefModel_length, hcbL]
    have hpW : pW + i < 2 ^ ws := by
      have := hwords (List.ne_nil_of_length_pos (show 0 < d.W.length by wr_omega)); wr_omega
    have hpBL : pBagLen + d.W[i]'hi_lt < 2 ^ ws := by
      have := hwords_2 (List.ne_nil_of_length_pos (show 0 < d.blList.length by wr_omega)); wr_omega
    have hstep_split : ((d.W.length : ℤ) - (i : ℤ)) * (stepC : ℤ) =
        ((d.W.length : ℤ) - ((i + 1 : ℕ) : ℤ)) * (stepC : ℤ) + (stepC : ℤ) := by
      push_cast; ring
    have hcost_le : Krow * (d.blList[d.W[i]'hi_lt]'(by wr_omega) + 1) ≤ Krow * (d.B + 1) :=
      Nat.mul_le_mul_left Krow (by wr_omega)
    have hu' : ∀ j < d.blList[d.W[i]'hi_lt]'(by wr_omega),
        d.bagFlat.getD (d.W[i]'hi_lt * d.B + j) 0 < d.vToX.length := by
      intro j hj
      exact hu _ hxW j (by rw [hkB_get]; exact hj)
    have hi1 : i + 1 < 2 ^ ws := by wr_omega
    sep_step -- x := mem[pW + i]
    sep_step -- kB := mem[pBagLen + x]
    sep_step from (⟨d.bagFlat, d.vToX,
      refMapPrefModel d.W d.blList d.bagFlat d.vToX d.cb d.B i, d.B, d.W[i]'hi_lt,
      d.blList[d.W[i]'hi_lt]'(by wr_omega)⟩ : RefMapRowIn)
    have hmodel : refMapRowModel d.bagFlat d.vToX
        (refMapPrefModel d.W d.blList d.bagFlat d.vToX d.cb d.B i) d.B (d.W[i]'hi_lt)
        (d.blList[d.W[i]'hi_lt]'(by wr_omega)) =
        refMapPrefModel d.W d.blList d.bagFlat d.vToX d.cb d.B (i + 1) := by
      simp only [refMapPrefModel, hx_get, hkB_get]
    rw [hmodel]
    sep_step -- i := i + 1
  · have heq : i = d.W.length := by wr_omega
    subst heq
    sep_step -- return 0

/-- The cost of `refMapPrefBags`, `O(|W| (B + 1) + 1)`, with one constant for every word size and
program. -/
theorem refMapPrefBags_meetsO :
    ∃ K, ∀ {ws : ℕ} {prog : Program} {f rowP : ℕ},
      prog.procs[f]? = some (refMapPrefBags rowP) → prog.procs[rowP]? = some refMapBagRow →
      Meets ws prog f ((refMapPrefBagsSpec ws).withCost fun d _ =>
        K * (d.W.length * (d.B + 1) + 1)) := by
  refine ⟨110, fun {ws prog f rowP} hp hrow => ?_⟩
  have hm := refMapPrefBags_meets (ws := ws) (Krow := 70) hp
    ((refMapBagRow_meets (ws := ws) hrow).withCost_mono fun d _ => by wr_omega)
  refine hm.withCost_mono fun d _ => ?_
  have h1 : d.W.length * (70 * (d.B + 1) + 40) ≤ 110 * (d.W.length * (d.B + 1)) := by
    have : d.W.length * (70 * (d.B + 1) + 40) =
        70 * (d.W.length * (d.B + 1)) + 40 * d.W.length := by ring
    have : d.W.length ≤ d.W.length * (d.B + 1) := Nat.le_mul_of_pos_right _ (by wr_omega)
    wr_omega
  wr_omega

end RefMapBags

end MinorDecomp.Dyn
