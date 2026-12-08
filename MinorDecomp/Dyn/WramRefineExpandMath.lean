module

public import MinorDecomp.Dyn.WramRefineExpand
public import MinorDecomp.Dyn.LeanRefineDyn

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# From `refExpandAllSubsets` to the Expanded Decomposition (`WramRefineExpandMath`)

Constructs the rooted binary tree decomposition `expandedTD : RootedTD (Fin mX)` directly from
`ExpandAllInv` (`WramRefineExpand.lean`) and proves the six properties of the prefix
decomposition `T^X` that Lemma 5.23 of `[Dyn2023]` uses:
1. `expandedTD_isRootedTD`: valid rooted tree decomposition of `(H, X)` (in particular `torso G VG X`);
2. `expandedTD_isBinary`: binary rooted tree;
3. `expandedTD_width`: width at most `ℓ` (`B = ℓ + 1`);
4. `expandedTD_height_le`: `height ≤ 2 * height(D_s) + ℓ + 2`;
5. `expandedTD_size_le`: `mX ≤ (2 ^ (ℓ + 2) + 1) * ms`;
6. `expandedTD_leaf_of_subset`: for every `r : Fin ms` and `Sub ⊆ D_s.bag r`, the exact leaf
   `subBase[r] + subsetMaskLeafGo (subsetBitmaskOf ((D_s.bag r).sort (· ≤ ·)) (Sub.sort (· ≤ ·))) (D_s.bag r).card`
   computed by `refFindSubsetLeaf` is a leaf of `expandedTD` whose bag equals `Sub`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open RootedTD
open scoped Classical

section ExpandAllMath

/-- Partition of `[2 * ms, expandSubBase inBL ms t)`: every index `u` in this range lies in a unique
subset-tree block `[expandSubBase inBL ms r, expandSubBase inBL ms (r + 1))` for some `r < t`. -/
lemma expandSubBase_exists_block (inBL : List ℕ) (ms : ℕ) :
    ∀ t u, 2 * ms ≤ u → u < expandSubBase inBL ms t →
      ∃ r < t, expandSubBase inBL ms r ≤ u ∧ u < expandSubBase inBL ms (r + 1)
  | 0, u, hge, hlt => by simp [expandSubBase] at hlt; wr_omega
  | t + 1, u, hge, hlt => by
      by_cases hprev : u < expandSubBase inBL ms t
      · obtain ⟨r, hr, h1, h2⟩ := expandSubBase_exists_block inBL ms t u hge hprev
        exact ⟨r, by wr_omega, h1, h2⟩
      · exact ⟨t, Nat.lt_succ_self t, by wr_omega, hlt⟩

lemma expandSubBase_sub_lt {inBL : List ℕ} {ms r u : ℕ}
    (h1 : expandSubBase inBL ms r ≤ u) (h2 : u < expandSubBase inBL ms (r + 1)) :
    u - expandSubBase inBL ms r < 2 ^ (inBL.getD r 0 + 1) - 1 := by
  dsimp only [expandSubBase] at h2; wr_omega

lemma expandSubBase_block_unique (inBL : List ℕ) (ms : ℕ) {r₁ r₂ u : ℕ}
    (h1l : expandSubBase inBL ms r₁ ≤ u) (h1r : u < expandSubBase inBL ms (r₁ + 1))
    (h2l : expandSubBase inBL ms r₂ ≤ u) (h2r : u < expandSubBase inBL ms (r₂ + 1)) :
    r₁ = r₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := expandSubBase_mono inBL ms (show r₁ + 1 ≤ r₂ by wr_omega); wr_omega
  · have := expandSubBase_mono inBL ms (show r₂ + 1 ≤ r₁ by wr_omega); wr_omega

/-- For every node `j < 2 ^ (bl + 1) - 1`, all bits `k` with `Nat.log 2 (j + 1) ≤ k < bl` are set
in `subsetNodeMask bl j`. -/
lemma subsetNodeMask_testBit_ge_log (bl : ℕ) :
    ∀ j k, Nat.log 2 (j + 1) ≤ k → k < bl → (subsetNodeMask bl j).testBit k = true := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro k hk hkb
    rw [subsetNodeMask]
    split_ifs with h0 hodd
    · rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]; simp [hkb]
    · have hp_lt : (j - 1) / 2 < j := by wr_omega
      have hlog_p : Nat.log 2 ((j - 1) / 2 + 1) < Nat.log 2 (j + 1) := by
        have hj2 : 2 ≤ j + 1 := by wr_omega
        have hdiv : (j + 1) / 2 = (j - 1) / 2 + 1 := by wr_omega
        rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) hj2, hdiv]; wr_omega
      exact ih ((j - 1) / 2) hp_lt k (by wr_omega) hkb
    · have hp_lt : (j - 1) / 2 < j := by wr_omega
      have hlog_p : Nat.log 2 ((j - 1) / 2 + 1) < Nat.log 2 (j + 1) := by
        have hj2 : 2 ≤ j + 1 := by wr_omega
        have hdiv : (j + 1) / 2 = (j - 1) / 2 + 1 := by wr_omega
        rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) hj2, hdiv]; wr_omega
      have hprev := ih ((j - 1) / 2) hp_lt k (by wr_omega) hkb
      have hne : Nat.log 2 ((j - 1) / 2 + 1) ≠ k := by wr_omega
      rw [Nat.testBit_xor, hprev, Nat.one_shiftLeft, Nat.testBit_two_pow]
      simp [hne]

/-- Monotonicity of subset-tree bitmasks up the tree: for any `j > 0`, every bit set in
`subsetNodeMask bl j` is set in `subsetNodeMask bl ((j - 1) / 2)`. -/
lemma subsetNodeMask_bit_mono (bl j : ℕ) (hj : 0 < j) (hj_lt : j < 2 ^ (bl + 1) - 1) (k : ℕ)
    (hb : (subsetNodeMask bl j).testBit k = true) :
    (subsetNodeMask bl ((j - 1) / 2)).testBit k = true := by
  have hne : j ≠ 0 := by wr_omega
  rw [subsetNodeMask] at hb
  simp only [hne, ↓reduceDIte] at hb
  split_ifs at hb with hodd
  · exact hb
  · rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow] at hb
    by_cases heq : Nat.log 2 ((j - 1) / 2 + 1) = k
    · subst heq
      have hlog_lt : Nat.log 2 ((j - 1) / 2 + 1) < bl := by
        have h2 : 2 * ((j - 1) / 2 + 1) ≤ j + 1 := by wr_omega
        have hlt2 : 2 * ((j - 1) / 2 + 1) < 2 ^ (bl + 1) := by wr_omega
        have hlt1 : (j - 1) / 2 + 1 < 2 ^ bl := by rw [Nat.pow_succ] at hlt2; wr_omega
        exact (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by wr_omega)).mpr hlt1
      exact subsetNodeMask_testBit_ge_log bl ((j - 1) / 2) _ le_rfl hlog_lt
    · simp only [heq, decide_false, Bool.bne_false] at hb
      exact hb

/-- Elements of `maskSubList src m` are monotone in the bitmask `m`. -/
lemma mem_maskSubList_of_bit_imp {src : List ℕ} {m₁ m₂ : ℕ}
    (himp : ∀ k < src.length, m₁.testBit k = true → m₂.testBit k = true)
    {v : ℕ} (hv : v ∈ maskSubList src m₁) : v ∈ maskSubList src m₂ := by
  unfold maskSubList at hv ⊢
  rw [List.mem_filterMap] at hv ⊢
  rcases hv with ⟨i, hi, hopt⟩
  rw [List.mem_range] at hi
  split_ifs at hopt with hb1
  injection hopt with hv_eq
  have htb1 : m₁.testBit i = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
    exact decide_eq_true (by rwa [Nat.and_one_is_mod] at hb1)
  have htb2 := himp i hi htb1
  have hb2 : m₂ >>> i % 2 = 1 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow] at htb2
    exact of_decide_eq_true htb2
  refine ⟨i, List.mem_range.mpr hi, ?_⟩
  simp only [Nat.and_one_is_mod, hb2, ↓reduceIte, hv_eq]

lemma mem_maskSubList_subset {src : List ℕ} {m : ℕ} {v : ℕ} (hv : v ∈ maskSubList src m) :
    v ∈ src := by
  unfold maskSubList at hv
  rw [List.mem_filterMap] at hv
  rcases hv with ⟨i, hi, hopt⟩
  rw [List.mem_range] at hi
  split_ifs at hopt with hb
  injection hopt with hv_eq
  rw [← hv_eq, List.getD_eq_getElem _ 0 hi]
  exact List.getElem_mem hi

/-- Flat input TD arrays matching a rooted binary TD `D_s : RootedTD (Fin ms)` of width `≤ B - 1`. -/
def FlatInputTDMatches {ms : ℕ} (D_s : RootedTD (Fin ms)) (B capIn : ℕ)
    (inPar inLeft inRight inBL inBag : List ℕ) : Prop :=
  ms ≤ capIn ∧
  inPar.length = capIn ∧ inLeft.length = capIn ∧ inRight.length = capIn ∧
  inBL.length = capIn ∧ inBag.length = capIn * B ∧
  (∀ r : Fin ms,
    (D_s.bag r).card ≤ B ∧
    inBL.getD r.1 0 = (D_s.bag r).card ∧
    flatRow inBag B r.1 = encodeBagRow B (D_s.bag r) ∧
    (match D_s.tree.parent r with
      | none => inPar.getD r.1 capIn = capIn
      | some p => inPar.getD r.1 capIn = p.1) ∧
    (inLeft.getD r.1 capIn < capIn → ∃ c : Fin ms, c.1 = inLeft.getD r.1 capIn ∧ D_s.tree.parent c = some r) ∧
    (inRight.getD r.1 capIn < capIn → ∃ c : Fin ms, c.1 = inRight.getD r.1 capIn ∧ D_s.tree.parent c = some r) ∧
    (∀ c : Fin ms, D_s.tree.parent c = some r →
      c.1 = inLeft.getD r.1 capIn ∨ c.1 = inRight.getD r.1 capIn))

/-- Parent function on `Fin mX` decoded from `xPar` under `ExpandAllInv`. -/
def expandedParent {ms B capIn capX : ℕ} {D_s : RootedTD (Fin ms)}
    {inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase : List ℕ}
    (_hIn : FlatInputTDMatches D_s B capIn inPar inLeft inRight inBL inBag)
    (_hExp : ExpandAllInv ms B capIn capX inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase ms)
    (u : Fin (expandSubBase inBL ms ms)) : Option (Fin (expandSubBase inBL ms ms)) :=
  let mX := expandSubBase inBL ms ms
  let p := xPar.getD u.1 capX
  if hp : p < mX then some ⟨p, hp⟩ else none

/-- Explicit depth formula for every node of the Lemma 5.5 expanded tree:
* upper copy `r < ms`: `2 * D_s.tree.depth r`
* lower copy `ms + r`: `2 * D_s.tree.depth r + 1`
* subset node `base_r + j`: `2 * D_s.tree.depth r + 1 + Nat.log 2 (j + 1)`. -/
noncomputable def expandedDepth {ms : ℕ} (D_s : RootedTD (Fin ms)) (inBL : List ℕ)
    (u : Fin (expandSubBase inBL ms ms)) : ℕ :=
  if h1 : u.1 < ms then
    2 * D_s.tree.depth ⟨u.1, h1⟩
  else if h2 : u.1 < 2 * ms then
    2 * D_s.tree.depth ⟨u.1 - ms, by wr_omega⟩ + 1
  else
    let hex := expandSubBase_exists_block inBL ms ms u.1 (by wr_omega) u.2
    let r := hex.choose
    let hr : r < ms := hex.choose_spec.1
    let j := u.1 - expandSubBase inBL ms r
    2 * D_s.tree.depth ⟨r, hr⟩ + 1 + Nat.log 2 (j + 1)

lemma expandedParent_lt_mX {ms B capIn capX : ℕ} {D_s : RootedTD (Fin ms)}
    {inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase : List ℕ}
    (hIn : FlatInputTDMatches D_s B capIn inPar inLeft inRight inBL inBag)
    (hExp : ExpandAllInv ms B capIn capX inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase ms)
    (hmX_le : expandSubBase inBL ms ms ≤ capX)
    (u : Fin (expandSubBase inBL ms ms)) :
    (u.1 = D_s.tree.root.1 → expandedParent hIn hExp u = none) ∧
    (u.1 ≠ D_s.tree.root.1 →
      ∃ p : Fin (expandSubBase inBL ms ms), expandedParent hIn hExp u = some p ∧
        expandedDepth D_s inBL p + 1 = expandedDepth D_s inBL u) := by
  let mX := expandSubBase inBL ms ms
  have h2ms_le : 2 * ms ≤ mX := expandSubBase_ge inBL ms ms
  constructor
  · intro hroot
    have hu_lt : u.1 < ms := by rw [hroot]; exact D_s.tree.root.2
    have hinv_r := hExp.2.2.2.2.2.2 u.1 hu_lt
    have hpar_none : inPar.getD u.1 capIn = capIn := by
      have h1 := (hIn.2.2.2.2.2.2 ⟨u.1, hu_lt⟩).2.2.2.1
      have hr_eq : (⟨u.1, hu_lt⟩ : Fin ms) = D_s.tree.root := Fin.ext hroot
      rw [hr_eq, D_s.tree.parent_root] at h1
      dsimp only at h1; rwa [← hroot] at h1
    have hxpar : xPar.getD u.1 capX = capX := by
      rw [hinv_r.2.1, hpar_none]; simp
    unfold expandedParent
    dsimp only
    rw [hxpar]
    exact dif_neg (by wr_omega)
  · intro hne_root
    by_cases h1 : u.1 < ms
    · -- Upper copy `r ≠ root`
      let r : Fin ms := ⟨u.1, h1⟩
      have hr_ne : r ≠ D_s.tree.root := fun h => hne_root (congrArg Fin.val h)
      obtain ⟨q, hq⟩ : ∃ q, D_s.tree.parent r = some q := by
        cases hp : D_s.tree.parent r with
        | none => exact absurd (D_s.tree.parent_eq_none_iff.mp hp) hr_ne
        | some q => exact ⟨q, rfl⟩
      have hpar_eq : inPar.getD u.1 capIn = q.1 := by
        have h0 := (hIn.2.2.2.2.2.2 r).2.2.2.1
        rw [hq] at h0; exact h0
      have hxpar : xPar.getD u.1 capX = ms + q.1 := by
        have hinv_r := hExp.2.2.2.2.2.2 u.1 h1
        rw [hinv_r.2.1, hpar_eq]
        have hq_cap : q.1 < capIn := lt_of_lt_of_le q.2 hIn.1
        simp [hq_cap]
      have hp_lt : ms + q.1 < mX := by have := q.2; wr_omega
      refine ⟨⟨ms + q.1, hp_lt⟩, ?_, ?_⟩
      · unfold expandedParent; dsimp only; rw [hxpar]; exact dif_pos hp_lt
      · unfold expandedDepth
        have hn1 : ¬ ms + q.1 < ms := by wr_omega
        have hn2 : ms + q.1 < 2 * ms := by have := q.2; wr_omega
        simp only [h1, hn1, hn2, ↓reduceDIte]
        have hq_fin : (⟨ms + q.1 - ms, by wr_omega⟩ : Fin ms) = q := Fin.ext (by dsimp only; wr_omega)
        have hu_fin : (⟨u.1, h1⟩ : Fin ms) = r := rfl
        rw [hq_fin, hu_fin, D_s.tree.depth_eq_succ_of_parent hq]
        wr_omega
    · by_cases h2 : u.1 < 2 * ms
      · -- Lower copy `ms + r`, parent is upper copy `r`
        let r : Fin ms := ⟨u.1 - ms, by wr_omega⟩
        have hinv_r := hExp.2.2.2.2.2.2 r.1 r.2
        have hms_r : ms + r.1 = u.1 := by dsimp only [r]; wr_omega
        have hxpar : xPar.getD u.1 capX = r.1 := by rw [← hms_r]; exact hinv_r.2.2.2.2.2.2.1
        have hp_lt : r.1 < mX := by have := r.2; wr_omega
        refine ⟨⟨r.1, hp_lt⟩, ?_, ?_⟩
        · unfold expandedParent; dsimp only; rw [hxpar]; exact dif_pos hp_lt
        · unfold expandedDepth
          simp only [h1, h2, r.2, ↓reduceDIte]
          rfl
      · -- Subset-tree node `base_r + j`
        have hex := expandSubBase_exists_block inBL ms ms u.1 (by wr_omega) u.2
        wr_set r := hex.choose
        have hr : r < ms := hex.choose_spec.1
        have hbl_r := hex.choose_spec.2.1
        have hbr_r := hex.choose_spec.2.2
        wr_set base := expandSubBase inBL ms r
        wr_set bl := inBL.getD r 0
        wr_set j := u.1 - base
        have hsz : j < 2 ^ (bl + 1) - 1 := by
          change u.1 < base + (2 ^ (bl + 1) - 1) at hbr_r; wr_omega
        have hinv_r := hExp.2.2.2.2.2.2 r hr
        have hsub_j := hinv_r.2.2.2.2.2.2.2.2.2.2.2 j hsz
        have hu_eq : base + j = u.1 := by wr_omega
        have hxpar : xPar.getD u.1 capX = if j = 0 then r else base + (j - 1) / 2 := by
          rw [← hu_eq]; exact hsub_j.1
        by_cases hj0 : j = 0
        · -- Root of `r`'s subset tree: parent is upper copy `r`
          have hp_lt : r < mX := by wr_omega
          refine ⟨⟨r, hp_lt⟩, ?_, ?_⟩
          · unfold expandedParent; dsimp only; rw [hxpar, if_pos hj0]; exact dif_pos hp_lt
          · unfold expandedDepth
            simp only [hr, h1, h2, ↓reduceDIte]
            have huniq : (expandSubBase_exists_block inBL ms ms u.1 (by wr_omega) u.2).choose = r :=
              expandSubBase_block_unique inBL ms
                (expandSubBase_exists_block inBL ms ms u.1 (by wr_omega) u.2).choose_spec.2.1
                (expandSubBase_exists_block inBL ms ms u.1 (by wr_omega) u.2).choose_spec.2.2 hbl_r hbr_r
            simp only [huniq]
            have hj_eq : u.1 - expandSubBase inBL ms r = 0 := by wr_omega
            rw [hj_eq]; simp
        · -- Internal/leaf node of `r`'s subset tree: parent is `base + (j - 1) / 2`
          have hp_ge : 2 * ms ≤ base + (j - 1) / 2 := by
            have := expandSubBase_ge inBL ms r; wr_omega
          have hp_lt_br : base + (j - 1) / 2 < expandSubBase inBL ms (r + 1) := by
            change base + (j - 1) / 2 < base + (2 ^ (bl + 1) - 1); wr_omega
          have hp_lt : base + (j - 1) / 2 < mX :=
            lt_of_lt_of_le hp_lt_br (expandSubBase_mono inBL ms (by wr_omega))
          refine ⟨⟨base + (j - 1) / 2, hp_lt⟩, ?_, ?_⟩
          · unfold expandedParent; dsimp only; rw [hxpar, if_neg hj0]; exact dif_pos hp_lt
          · unfold expandedDepth
            have hn1 : ¬ base + (j - 1) / 2 < ms := by wr_omega
            have hn2 : ¬ base + (j - 1) / 2 < 2 * ms := by wr_omega
            simp only [h1, h2, hn1, hn2, ↓reduceDIte]
            have huniq_u : (expandSubBase_exists_block inBL ms ms u.1 (by wr_omega) u.2).choose = r :=
              expandSubBase_block_unique inBL ms
                (expandSubBase_exists_block inBL ms ms u.1 (by wr_omega) u.2).choose_spec.2.1
                (expandSubBase_exists_block inBL ms ms u.1 (by wr_omega) u.2).choose_spec.2.2 hbl_r hbr_r
            have huniq_p : (expandSubBase_exists_block inBL ms ms (base + (j - 1) / 2) (by wr_omega) hp_lt).choose = r :=
              expandSubBase_block_unique inBL ms
                (expandSubBase_exists_block inBL ms ms (base + (j - 1) / 2) (by wr_omega) hp_lt).choose_spec.2.1
                (expandSubBase_exists_block inBL ms ms (base + (j - 1) / 2) (by wr_omega) hp_lt).choose_spec.2.2
                (by wr_omega) hp_lt_br
            simp only [huniq_u, huniq_p]
            have hj1 : base + (j - 1) / 2 - expandSubBase inBL ms r = (j - 1) / 2 := by wr_omega
            have hj2 : u.1 - expandSubBase inBL ms r = j := rfl
            rw [hj1, hj2]
            have hdiv : (j + 1) / 2 = (j - 1) / 2 + 1 := by wr_omega
            have hlog := Nat.log_of_one_lt_of_le (by decide : 1 < 2) (by wr_omega : 2 ≤ j + 1)
            rw [hdiv] at hlog
            wr_omega

/-- The rooted tree structure on `Fin mX` constructed from `ExpandAllInv`. -/
def expandedRootedTree {ms B capIn capX : ℕ} {D_s : RootedTD (Fin ms)}
    {inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase : List ℕ}
    (hIn : FlatInputTDMatches D_s B capIn inPar inLeft inRight inBL inBag)
    (hExp : ExpandAllInv ms B capIn capX inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase ms)
    (hmX_le : expandSubBase inBL ms ms ≤ capX) :
    RootedTree (Fin (expandSubBase inBL ms ms)) :=
  let rt : Fin (expandSubBase inBL ms ms) :=
    ⟨D_s.tree.root.1, lt_of_lt_of_le (lt_of_lt_of_le D_s.tree.root.2 (by wr_omega : ms ≤ 2 * ms))
      (expandSubBase_ge inBL ms ms)⟩
  { root := rt
    parent := expandedParent hIn hExp
    parent_root := (expandedParent_lt_mX hIn hExp hmX_le rt).1 rfl
    reaches_root := by
      intro u
      suffices ∀ d (v : Fin (expandSubBase inBL ms ms)), expandedDepth D_s inBL v = d →
          (parentStep (expandedParent hIn hExp))^[d] (some v) = some rt from
        ⟨expandedDepth D_s inBL u, this _ u rfl⟩
      intro d
      induction d with
      | zero =>
        intro v hv
        have hv_root : v.1 = D_s.tree.root.1 := by
          by_contra hne
          obtain ⟨p, _, hp⟩ := (expandedParent_lt_mX hIn hExp hmX_le v).2 hne
          wr_omega
        exact congrArg some (Fin.ext hv_root)
      | succ d ih =>
        intro v hv
        have hne : v.1 ≠ D_s.tree.root.1 := by
          intro hroot
          have hdepth0 : expandedDepth D_s inBL v = 0 := by
            unfold expandedDepth
            have hv_lt : v.1 < ms := by rw [hroot]; exact D_s.tree.root.2
            simp only [hv_lt, ↓reduceDIte]
            have : (⟨v.1, hv_lt⟩ : Fin ms) = D_s.tree.root := Fin.ext hroot
            rw [this, D_s.tree.depth_root]
          wr_omega
        obtain ⟨p, hp, hdp⟩ := (expandedParent_lt_mX hIn hExp hmX_le v).2 hne
        rw [Function.iterate_succ_apply]
        change (parentStep (expandedParent hIn hExp))^[d] (expandedParent hIn hExp v) = _
        rw [hp]
        exact ih p (by wr_omega) }

/-- The rooted tree decomposition `DX : RootedTD (Fin mX)` decoded from `ExpandAllInv`. -/
def expandedTD {ms B capIn capX : ℕ} {D_s : RootedTD (Fin ms)}
    {inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase : List ℕ}
    (hIn : FlatInputTDMatches D_s B capIn inPar inLeft inRight inBL inBag)
    (hExp : ExpandAllInv ms B capIn capX inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase ms)
    (hmX_le : expandSubBase inBL ms ms ≤ capX) :
    RootedTD (Fin (expandSubBase inBL ms ms)) where
  tree := expandedRootedTree hIn hExp hmX_le
  bag u := ((flatRow xBag B u.1).take (xBL.getD u.1 0)).toFinset

lemma expandedTD_depth_eq {ms B capIn capX : ℕ} {D_s : RootedTD (Fin ms)}
    {inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase : List ℕ}
    (hIn : FlatInputTDMatches D_s B capIn inPar inLeft inRight inBL inBag)
    (hExp : ExpandAllInv ms B capIn capX inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase ms)
    (hmX_le : expandSubBase inBL ms ms ≤ capX)
    (u : Fin (expandSubBase inBL ms ms)) :
    (expandedTD hIn hExp hmX_le).tree.depth u = expandedDepth D_s inBL u := by
  apply (expandedTD hIn hExp hmX_le).tree.depth_eq_of_reaches
  suffices ∀ d (v : Fin (expandSubBase inBL ms ms)), expandedDepth D_s inBL v = d →
      (expandedTD hIn hExp hmX_le).tree.step^[d] (some v) = some (expandedTD hIn hExp hmX_le).tree.root from
    this _ u rfl
  intro d
  induction d with
  | zero =>
    intro v hv
    have hv_root : v.1 = D_s.tree.root.1 := by
      by_contra hne
      obtain ⟨p, _, hp⟩ := (expandedParent_lt_mX hIn hExp hmX_le v).2 hne
      wr_omega
    exact congrArg some (Fin.ext hv_root)
  | succ d ih =>
    intro v hv
    have hne : v.1 ≠ D_s.tree.root.1 := by
      intro hroot
      have hdepth0 : expandedDepth D_s inBL v = 0 := by
        unfold expandedDepth
        have hv_lt : v.1 < ms := by rw [hroot]; exact D_s.tree.root.2
        simp only [hv_lt, ↓reduceDIte]
        have : (⟨v.1, hv_lt⟩ : Fin ms) = D_s.tree.root := Fin.ext hroot
        rw [this, D_s.tree.depth_root]
      wr_omega
    obtain ⟨p, hp, hdp⟩ := (expandedParent_lt_mX hIn hExp hmX_le v).2 hne
    rw [Function.iterate_succ_apply]
    change (expandedTD hIn hExp hmX_le).tree.step^[d] (expandedParent hIn hExp v) = _
    rw [hp]
    exact ih p (by wr_omega)

lemma expandedTD_bag_upper {ms B capIn capX : ℕ} {D_s : RootedTD (Fin ms)}
    {inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase : List ℕ}
    (hIn : FlatInputTDMatches D_s B capIn inPar inLeft inRight inBL inBag)
    (hExp : ExpandAllInv ms B capIn capX inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase ms)
    (hmX_le : expandSubBase inBL ms ms ≤ capX)
    (r : Fin ms) :
    (expandedTD hIn hExp hmX_le).bag ⟨r.1, lt_of_lt_of_le (by have := r.2; wr_omega) (expandSubBase_ge inBL ms ms)⟩ =
      D_s.bag r := by
  have hinv_r := hExp.2.2.2.2.2.2 r.1 r.2
  have hin_r := hIn.2.2.2.2.2.2 r
  dsimp only [expandedTD]
  rw [hinv_r.2.2.2.2.2.1, hinv_r.2.2.2.2.1, hin_r.2.1, hin_r.2.2.1]
  unfold encodeBagRow
  rw [List.take_append_of_le_length (by rw [Finset.length_sort]),
      List.take_of_length_le (by rw [Finset.length_sort])]
  ext v; simp

lemma expandedTD_bag_lower {ms B capIn capX : ℕ} {D_s : RootedTD (Fin ms)}
    {inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase : List ℕ}
    (hIn : FlatInputTDMatches D_s B capIn inPar inLeft inRight inBL inBag)
    (hExp : ExpandAllInv ms B capIn capX inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase ms)
    (hmX_le : expandSubBase inBL ms ms ≤ capX)
    (r : Fin ms) :
    (expandedTD hIn hExp hmX_le).bag ⟨ms + r.1, lt_of_lt_of_le (by have := r.2; wr_omega) (expandSubBase_ge inBL ms ms)⟩ =
      D_s.bag r := by
  have hinv_r := hExp.2.2.2.2.2.2 r.1 r.2
  have hin_r := hIn.2.2.2.2.2.2 r
  dsimp only [expandedTD]
  rw [hinv_r.2.2.2.2.2.2.2.2.2.2.1, hinv_r.2.2.2.2.2.2.2.2.2.1, hin_r.2.1, hin_r.2.2.1]
  unfold encodeBagRow
  rw [List.take_append_of_le_length (by rw [Finset.length_sort]),
      List.take_of_length_le (by rw [Finset.length_sort])]
  ext v; simp

lemma expandSubBase_slot_lt (inBL : List ℕ) {ms r j : ℕ} (hr : r < ms)
    (hj : j < 2 ^ (inBL.getD r 0 + 1) - 1) :
    expandSubBase inBL ms r + j < expandSubBase inBL ms ms :=
  lt_of_lt_of_le (show expandSubBase inBL ms r + j < expandSubBase inBL ms (r + 1) by
    dsimp only [expandSubBase]; wr_omega) (expandSubBase_mono inBL ms (by wr_omega))

lemma expandedTD_bag_subset_node {ms B capIn capX : ℕ} {D_s : RootedTD (Fin ms)}
    {inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase : List ℕ}
    (hIn : FlatInputTDMatches D_s B capIn inPar inLeft inRight inBL inBag)
    (hExp : ExpandAllInv ms B capIn capX inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase ms)
    (hmX_le : expandSubBase inBL ms ms ≤ capX)
    (r : Fin ms) {j : ℕ} (hj : j < 2 ^ ((D_s.bag r).card + 1) - 1)
    (hu : expandSubBase inBL ms r.1 + j < expandSubBase inBL ms ms) :
    (expandedTD hIn hExp hmX_le).bag ⟨expandSubBase inBL ms r.1 + j, hu⟩ =
      (maskSubList ((D_s.bag r).sort (· ≤ ·)) (subsetNodeMask (D_s.bag r).card j)).toFinset := by
  have hinv_r := hExp.2.2.2.2.2.2 r.1 r.2
  have hin_r := hIn.2.2.2.2.2.2 r
  have hbl_eq : inBL.getD r.1 0 = (D_s.bag r).card := hin_r.2.1
  have hsub := hinv_r.2.2.2.2.2.2.2.2.2.2.2 j (by rwa [hbl_eq])
  have hsrc : (flatRow inBag B r.1).take (inBL.getD r.1 0) = (D_s.bag r).sort (· ≤ ·) := by
    rw [hin_r.2.2.1, hbl_eq]
    unfold encodeBagRow
    rw [List.take_append_of_le_length (by rw [Finset.length_sort]),
        List.take_of_length_le (by rw [Finset.length_sort])]
  dsimp only [expandedTD]
  rw [hsub.2.2.2.1, hsub.2.2.2.2, hsrc, hbl_eq]

/-- Every node of `expandedTD` has at most 2 children (`IsBinary`). -/
theorem expandedTD_isBinary {ms B capIn capX : ℕ} {D_s : RootedTD (Fin ms)}
    {inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase : List ℕ}
    (hIn : FlatInputTDMatches D_s B capIn inPar inLeft inRight inBL inBag)
    (hExp : ExpandAllInv ms B capIn capX inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase ms)
    (hmX_le : expandSubBase inBL ms ms ≤ capX) :
    (expandedTD hIn hExp hmX_le).tree.IsBinary := by
  let T := (expandedTD hIn hExp hmX_le).tree
  let mX := expandSubBase inBL ms ms
  have h2ms_le : 2 * ms ≤ mX := expandSubBase_ge inBL ms ms
  intro u
  by_cases h1 : u.1 < ms
  · -- Upper copy `r`: children are at most `{ms + r, expandSubBase inBL ms r}`
    have hbl_pos : 1 ≤ 2 ^ (inBL.getD u.1 0 + 1) - 1 := by
      have := Nat.two_pow_pos (inBL.getD u.1 0); rw [Nat.pow_succ]; wr_omega
    have hsub_lt : expandSubBase inBL ms u.1 < mX :=
      lt_of_lt_of_le (show expandSubBase inBL ms u.1 < expandSubBase inBL ms (u.1 + 1) by
          dsimp only [expandSubBase]; wr_omega)
        (expandSubBase_mono inBL ms (by wr_omega))
    have hch_sub : T.children u ⊆
        {⟨ms + u.1, by wr_omega⟩, ⟨expandSubBase inBL ms u.1, hsub_lt⟩} := by
      intro c hc
      rw [RootedTree.mem_children_iff] at hc
      have hpar_c : xPar.getD c.1 capX = u.1 := by
        unfold T expandedTD expandedRootedTree expandedParent at hc
        dsimp only at hc
        split_ifs at hc with hlt
        exact congrArg Fin.val (Option.some.inj hc)
      by_cases hc1 : c.1 < ms
      · have hinv := hExp.2.2.2.2.2.2 c.1 hc1
        rw [hinv.2.1] at hpar_c; split_ifs at hpar_c <;> wr_omega
      · by_cases hc2 : c.1 < 2 * ms
        · have hinv := hExp.2.2.2.2.2.2 (c.1 - ms) (by wr_omega)
          have hms : ms + (c.1 - ms) = c.1 := by wr_omega
          have := hinv.2.2.2.2.2.2.1; rw [hms, hpar_c] at this
          exact Finset.mem_insert.mpr (Or.inl (Fin.ext (by dsimp only; wr_omega)))
        · have hex := expandSubBase_exists_block inBL ms ms c.1 (by wr_omega) c.2
          wr_set r := hex.choose
          have hr : r < ms := hex.choose_spec.1
          have hsz : c.1 - expandSubBase inBL ms r < 2 ^ (inBL.getD r 0 + 1) - 1 :=
            expandSubBase_sub_lt hex.choose_spec.2.1 hex.choose_spec.2.2
          wr_set j := c.1 - expandSubBase inBL ms r
          have hinv := hExp.2.2.2.2.2.2 r hr
          have hsub := hinv.2.2.2.2.2.2.2.2.2.2.2 j hsz
          have hc_eq : expandSubBase inBL ms r + j = c.1 := Nat.add_sub_of_le hex.choose_spec.2.1
          have hpar_sub : xPar.getD c.1 capX = if j = 0 then r else expandSubBase inBL ms r + (j - 1) / 2 := by
            rw [← hc_eq]; exact hsub.1
          rw [hpar_c] at hpar_sub
          by_cases hj0 : j = 0
          · rw [ite_eq_left_iff.mpr (fun h => absurd hj0 h)] at hpar_sub
            have hru : r = u.1 := hpar_sub.symm
            exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext (by dsimp only; rw [← hc_eq, hru, hj0]; wr_omega))))
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hj0)] at hpar_sub
            have := expandSubBase_ge inBL ms r; wr_omega
    calc (T.children u).card ≤ ({⟨ms + u.1, by wr_omega⟩, ⟨expandSubBase inBL ms u.1, hsub_lt⟩} : Finset (Fin mX)).card :=
          Finset.card_le_card hch_sub
      _ ≤ 2 := Finset.card_le_two
  · by_cases h2 : u.1 < 2 * ms
    · -- Lower copy `ms + r`: children are upper copies `c < ms` with `D_s.tree.parent c = some r`
      let r : Fin ms := ⟨u.1 - ms, by wr_omega⟩
      let S : Finset (Fin mX) := (D_s.tree.children r).image fun c =>
        ⟨c.1, lt_of_lt_of_le (by have := c.2; wr_omega) h2ms_le⟩
      have hch_sub : T.children u ⊆ S := by
        intro c hc
        rw [RootedTree.mem_children_iff] at hc
        have hpar_c : xPar.getD c.1 capX = u.1 := by
          unfold T expandedTD expandedRootedTree expandedParent at hc
          dsimp only at hc
          split_ifs at hc with hlt
          exact congrArg Fin.val (Option.some.inj hc)
        by_cases hc1 : c.1 < ms
        · have hinv := hExp.2.2.2.2.2.2 c.1 hc1
          rw [hinv.2.1] at hpar_c
          split_ifs at hpar_c with hlt_in
          · have hp_eq : inPar.getD c.1 capIn = r.1 := by dsimp only [r]; wr_omega
            have hpar_Ds : D_s.tree.parent ⟨c.1, hc1⟩ = some r := by
              have h0 := (hIn.2.2.2.2.2.2 ⟨c.1, hc1⟩).2.2.2.1
              cases hpd : D_s.tree.parent ⟨c.1, hc1⟩ with
              | none => rw [hpd] at h0; dsimp only at h0; wr_omega
              | some p => rw [hpd] at h0; dsimp only at h0; exact congrArg some (Fin.ext (by wr_omega))
            exact Finset.mem_image.mpr ⟨⟨c.1, hc1⟩, (D_s.tree.mem_children_iff).mpr hpar_Ds, rfl⟩
          · wr_omega
        · by_cases hc2 : c.1 < 2 * ms
          · have hinv := hExp.2.2.2.2.2.2 (c.1 - ms) (by wr_omega)
            have hms : ms + (c.1 - ms) = c.1 := by wr_omega
            have := hinv.2.2.2.2.2.2.1; rw [hms, hpar_c] at this; wr_omega
          · have hex := expandSubBase_exists_block inBL ms ms c.1 (by wr_omega) c.2
            wr_set r' := hex.choose
            have hr' : r' < ms := hex.choose_spec.1
            have hsz : c.1 - expandSubBase inBL ms r' < 2 ^ (inBL.getD r' 0 + 1) - 1 :=
              expandSubBase_sub_lt hex.choose_spec.2.1 hex.choose_spec.2.2
            wr_set j := c.1 - expandSubBase inBL ms r'
            have hinv := hExp.2.2.2.2.2.2 r' hr'
            have hsub := hinv.2.2.2.2.2.2.2.2.2.2.2 j hsz
            have hc_eq : expandSubBase inBL ms r' + j = c.1 := Nat.add_sub_of_le hex.choose_spec.2.1
            have hpar_sub : xPar.getD c.1 capX = if j = 0 then r' else expandSubBase inBL ms r' + (j - 1) / 2 := by
              rw [← hc_eq]; exact hsub.1
            rw [hpar_c] at hpar_sub
            split_ifs at hpar_sub
            · wr_omega
            · have := expandSubBase_ge inBL ms r'; wr_omega
      have hcard_r : (D_s.tree.children r).card ≤ 2 := by
        let l := inLeft.getD r.1 capIn
        let rt := inRight.getD r.1 capIn
        have hsub_lr : (D_s.tree.children r).image Fin.val ⊆ {l, rt} := by
          intro x hx
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
          rcases (hIn.2.2.2.2.2.2 r).2.2.2.2.2.2 c ((D_s.tree.mem_children_iff).mp hc) with h | h <;> simp [h, l, rt]
        have h1 : (D_s.tree.children r).card = ((D_s.tree.children r).image Fin.val).card :=
          (Finset.card_image_of_injective _ Fin.val_injective).symm
        rw [h1]
        exact le_trans (Finset.card_le_card hsub_lr) Finset.card_le_two
      calc (T.children u).card ≤ S.card := Finset.card_le_card hch_sub
        _ ≤ (D_s.tree.children r).card := Finset.card_image_le
        _ ≤ 2 := hcard_r
    · -- Subset-tree node `base + j`: children are at most `{base + 2*j + 1, base + 2*j + 2}`
      have hex := expandSubBase_exists_block inBL ms ms u.1 (by wr_omega) u.2
      wr_set r := hex.choose
      have hr : r < ms := hex.choose_spec.1
      let base := expandSubBase inBL ms r
      wr_set j := u.1 - base
      have hch_sub : (T.children u).image Fin.val ⊆ {base + (2 * j + 1), base + (2 * j + 2)} := by
        intro x hx
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
        rw [RootedTree.mem_children_iff] at hc
        have hpar_c : xPar.getD c.1 capX = u.1 := by
          unfold T expandedTD expandedRootedTree expandedParent at hc
          dsimp only at hc
          split_ifs at hc with hlt
          exact congrArg Fin.val (Option.some.inj hc)
        by_cases hc1 : c.1 < ms
        · have hinv := hExp.2.2.2.2.2.2 c.1 hc1
          have hpar_in := (hIn.2.2.2.2.2.2 ⟨c.1, hc1⟩).2.2.2.1
          rw [hinv.2.1] at hpar_c
          cases hp : D_s.tree.parent ⟨c.1, hc1⟩ with
          | none => rw [hp] at hpar_in; dsimp only at hpar_in; rw [hpar_in] at hpar_c; simp at hpar_c; wr_omega
          | some p =>
            rw [hp] at hpar_in; dsimp only at hpar_in; rw [hpar_in] at hpar_c
            have hp_cap : p.1 < capIn := lt_of_lt_of_le p.2 hIn.1
            rw [ite_eq_left_iff.mpr (fun h => absurd hp_cap h)] at hpar_c; have := p.2; wr_omega
        · by_cases hc2 : c.1 < 2 * ms
          · have hinv := hExp.2.2.2.2.2.2 (c.1 - ms) (by wr_omega)
            have hms : ms + (c.1 - ms) = c.1 := by wr_omega
            have := hinv.2.2.2.2.2.2.1; rw [hms, hpar_c] at this; wr_omega
          · have hex_c := expandSubBase_exists_block inBL ms ms c.1 (by wr_omega) c.2
            wr_set rc := hex_c.choose
            have hrc : rc < ms := hex_c.choose_spec.1
            have hsz_c : c.1 - expandSubBase inBL ms rc < 2 ^ (inBL.getD rc 0 + 1) - 1 :=
              expandSubBase_sub_lt hex_c.choose_spec.2.1 hex_c.choose_spec.2.2
            wr_set jc := c.1 - expandSubBase inBL ms rc
            have hinv_c := hExp.2.2.2.2.2.2 rc hrc
            have hsub_c := hinv_c.2.2.2.2.2.2.2.2.2.2.2 jc hsz_c
            have hc_eq : expandSubBase inBL ms rc + jc = c.1 := Nat.add_sub_of_le hex_c.choose_spec.2.1
            have hpar_sub : xPar.getD c.1 capX = if jc = 0 then rc else expandSubBase inBL ms rc + (jc - 1) / 2 := by
              rw [← hc_eq]; exact hsub_c.1
            rw [hpar_c] at hpar_sub
            by_cases hjc0 : jc = 0
            · rw [ite_eq_left_iff.mpr (fun h => absurd hjc0 h)] at hpar_sub; wr_omega
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hjc0)] at hpar_sub
              have hu_eq' : u.1 = expandSubBase inBL ms rc + (jc - 1) / 2 := hpar_sub
              have hrc_eq : rc = r := expandSubBase_block_unique inBL ms
                (by wr_omega : expandSubBase inBL ms rc ≤ u.1)
                (show u.1 < expandSubBase inBL ms (rc + 1) by
                  change u.1 < expandSubBase inBL ms rc + (2 ^ (inBL.getD rc 0 + 1) - 1); wr_omega)
                hex.choose_spec.2.1 hex.choose_spec.2.2
              rw [hrc_eq] at hu_eq' hc_eq
              have hj_eq : j = (jc - 1) / 2 := by dsimp only [j, base] at hu_eq' ⊢; wr_omega
              have hcases : jc = 2 * j + 1 ∨ jc = 2 * j + 2 := by wr_omega
              rcases hcases with h | h <;> simp [← hc_eq, h, base]
      have h1 : (T.children u).card = ((T.children u).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
      rw [h1]
      exact le_trans (Finset.card_le_card hch_sub) Finset.card_le_two

/-- Every bag of `expandedTD` is a subset of the bag of its host `D_s` node, so `WidthAtMost ℓ`. -/
theorem expandedTD_width {ms ℓ capIn capX : ℕ} {D_s : RootedTD (Fin ms)}
    {inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase : List ℕ}
    (hIn : FlatInputTDMatches D_s (ℓ + 1) capIn inPar inLeft inRight inBL inBag)
    (hExp : ExpandAllInv ms (ℓ + 1) capIn capX inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase ms)
    (hmX_le : expandSubBase inBL ms ms ≤ capX) :
    (expandedTD hIn hExp hmX_le).WidthAtMost ℓ := by
  intro u
  by_cases h1 : u.1 < ms
  · have := expandedTD_bag_upper hIn hExp hmX_le ⟨u.1, h1⟩
    convert (hIn.2.2.2.2.2.2 ⟨u.1, h1⟩).1 using 2
  · by_cases h2 : u.1 < 2 * ms
    · let r : Fin ms := ⟨u.1 - ms, by wr_omega⟩
      have hu_eq : u = ⟨ms + r.1, lt_of_lt_of_le (by have := r.2; wr_omega) (expandSubBase_ge inBL ms ms)⟩ :=
        Fin.ext (by dsimp only [r]; wr_omega)
      rw [hu_eq, expandedTD_bag_lower hIn hExp hmX_le r]
      exact (hIn.2.2.2.2.2.2 r).1
    · have hex := expandSubBase_exists_block inBL ms ms u.1 (by wr_omega) u.2
      let r : Fin ms := ⟨hex.choose, hex.choose_spec.1⟩
      have hj0 : u.1 - expandSubBase inBL ms r.1 < 2 ^ (inBL.getD r.1 0 + 1) - 1 :=
        expandSubBase_sub_lt hex.choose_spec.2.1 hex.choose_spec.2.2
      have hj : u.1 - expandSubBase inBL ms r.1 < 2 ^ ((D_s.bag r).card + 1) - 1 := by
        rwa [(hIn.2.2.2.2.2.2 r).2.1] at hj0
      have hu_add : expandSubBase inBL ms r.1 + (u.1 - expandSubBase inBL ms r.1) = u.1 :=
        Nat.add_sub_of_le hex.choose_spec.2.1
      have hu_eq : u = ⟨expandSubBase inBL ms r.1 + (u.1 - expandSubBase inBL ms r.1), by rw [hu_add]; exact u.2⟩ :=
        Fin.ext hu_add.symm
      rw [hu_eq, expandedTD_bag_subset_node hIn hExp hmX_le r hj _]
      have hsub : (maskSubList ((D_s.bag r).sort (· ≤ ·))
            (subsetNodeMask (D_s.bag r).card (u.1 - expandSubBase inBL ms r.1))).toFinset ⊆
          D_s.bag r := by
        intro v hv
        exact (Finset.mem_sort (· ≤ ·)).mp (mem_maskSubList_subset (List.mem_toFinset.mp hv))
      exact le_trans (Finset.card_le_card hsub) (hIn.2.2.2.2.2.2 r).1

/-- Node-count bound of Lemma 5.23: `mX ≤ (2 ^ (ℓ + 2) + 1) * ms`. -/
theorem expandedTD_size_le {ms ℓ capIn : ℕ} {D_s : RootedTD (Fin ms)}
    {inPar inLeft inRight inBL inBag : List ℕ}
    (hIn : FlatInputTDMatches D_s (ℓ + 1) capIn inPar inLeft inRight inBL inBag) :
    expandSubBase inBL ms ms ≤ (2 ^ (ℓ + 2) + 1) * ms := by
  have hbl : ∀ r < ms, inBL.getD r 0 ≤ ℓ + 1 := fun r hr => by
    rw [(hIn.2.2.2.2.2.2 ⟨r, hr⟩).2.1]; exact (hIn.2.2.2.2.2.2 ⟨r, hr⟩).1
  have h1 := expandSubBase_le inBL ms (ℓ + 1) hbl ms le_rfl
  have hpos : 1 ≤ 2 ^ (ℓ + 2) := Nat.one_le_two_pow
  have hmul : (2 ^ (ℓ + 2) + 1) * ms = 2 * ms + ms * (2 ^ (ℓ + 2) - 1) := by
    zify [hpos]; ring
  have hadd : ℓ + 1 + 1 = ℓ + 2 := rfl
  rw [hadd] at h1
  wr_omega

/-- Height bound of Lemma 5.23:
`DX.tree.height DX.tree.root ≤ 2 * D_s.tree.height D_s.tree.root + ℓ + 2`. -/
theorem expandedTD_height_le {ms ℓ capIn capX : ℕ} {D_s : RootedTD (Fin ms)}
    {inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase : List ℕ}
    (hIn : FlatInputTDMatches D_s (ℓ + 1) capIn inPar inLeft inRight inBL inBag)
    (hExp : ExpandAllInv ms (ℓ + 1) capIn capX inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase ms)
    (hmX_le : expandSubBase inBL ms ms ≤ capX) :
    (expandedTD hIn hExp hmX_le).tree.height (expandedTD hIn hExp hmX_le).tree.root ≤
      2 * D_s.tree.height D_s.tree.root + ℓ + 2 := by
  let T := (expandedTD hIn hExp hmX_le).tree
  suffices hdep : ∀ u : Fin (expandSubBase inBL ms ms),
      T.depth u ≤ 2 * D_s.tree.height D_s.tree.root + ℓ + 1 by
    change ((expandedTD hIn hExp hmX_le).tree.subtree (expandedTD hIn hExp hmX_le).tree.root).sup
      (fun u => (expandedTD hIn hExp hmX_le).tree.depth u -
        (expandedTD hIn hExp hmX_le).tree.depth (expandedTD hIn hExp hmX_le).tree.root + 1) ≤ _
    apply Finset.sup_le
    intro u _
    have hrt : (expandedTD hIn hExp hmX_le).tree.depth (expandedTD hIn hExp hmX_le).tree.root = 0 :=
      (expandedTD hIn hExp hmX_le).tree.depth_root
    have hdu : (expandedTD hIn hExp hmX_le).tree.depth u ≤ 2 * D_s.tree.height D_s.tree.root + ℓ + 1 := hdep u
    rw [hrt]; wr_omega
  intro u
  rw [expandedTD_depth_eq]
  have hDs_dep : ∀ r : Fin ms, D_s.tree.depth r + 1 ≤ D_s.tree.height D_s.tree.root := fun r => by
    have h1 := Finset.le_sup (f := fun w => D_s.tree.depth w - D_s.tree.depth D_s.tree.root + 1)
      ((D_s.tree.mem_subtree_iff).mpr (D_s.tree.root_ancestor r))
    rw [D_s.tree.depth_root] at h1
    simpa [RootedTree.height] using h1
  unfold expandedDepth
  split_ifs with h1 h2
  · have := hDs_dep ⟨u.1, h1⟩; wr_omega
  · have := hDs_dep ⟨u.1 - ms, by wr_omega⟩; wr_omega
  · wr_set hex := expandSubBase_exists_block inBL ms ms u.1 (by wr_omega) u.2
    let r : Fin ms := ⟨hex.choose, hex.choose_spec.1⟩
    wr_set j := u.1 - expandSubBase inBL ms r.1
    have hbl_r : inBL.getD r.1 0 ≤ ℓ + 1 := by
      rw [(hIn.2.2.2.2.2.2 r).2.1]; exact (hIn.2.2.2.2.2.2 r).1
    have hj_lt : j + 1 < 2 ^ (inBL.getD r.1 0 + 1) := by
      have hbr := hex.choose_spec.2.2
      have hbl1 := hex.choose_spec.2.1
      change u.1 < expandSubBase inBL ms r.1 + (2 ^ (inBL.getD r.1 0 + 1) - 1) at hbr
      have hpow : 1 ≤ 2 ^ (inBL.getD r.1 0 + 1) := Nat.one_le_two_pow
      wr_omega
    have hlog_le : Nat.log 2 (j + 1) ≤ inBL.getD r.1 0 :=
      Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by wr_omega)).mpr hj_lt)
    have hr_dep := hDs_dep r
    have hfin_r : (⟨hex.choose, hex.choose_spec.1⟩ : Fin ms) = r := rfl
    change 2 * D_s.tree.depth r + 1 + Nat.log 2 (j + 1) ≤ _
    wr_omega

/-- Valid rooted tree decomposition theorem: `expandedTD` is a valid `RootedTD` of `(H, X)` whenever
`D_s` is a valid `RootedTD` of `(H, X)`. -/
theorem expandedTD_isRootedTD {ms B capIn capX : ℕ} {H : SimpleGraph ℕ} {X : Finset ℕ}
    {D_s : RootedTD (Fin ms)}
    {inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase : List ℕ}
    (hD : D_s.IsRootedTD H X)
    (hIn : FlatInputTDMatches D_s B capIn inPar inLeft inRight inBL inBag)
    (hExp : ExpandAllInv ms B capIn capX inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase ms)
    (hmX_le : expandSubBase inBL ms ms ≤ capX) :
    (expandedTD hIn hExp hmX_le).IsRootedTD H X := by
  let DX := expandedTD hIn hExp hmX_le
  let mX := expandSubBase inBL ms ms
  have h2ms_le : 2 * ms ≤ mX := expandSubBase_ge inBL ms ms
  have hup_lt : ∀ r : Fin ms, r.1 < mX := fun r => lt_of_lt_of_le (by have := r.2; wr_omega) h2ms_le
  have hlo_lt : ∀ r : Fin ms, ms + r.1 < mX := fun r => lt_of_lt_of_le (by have := r.2; wr_omega) h2ms_le
  have hbag_up := expandedTD_bag_upper hIn hExp hmX_le
  have hbag_lo := expandedTD_bag_lower hIn hExp hmX_le
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Every bag is a subset of `X`
    intro u
    by_cases h1 : u.1 < ms
    · have hu : u = ⟨u.1, hup_lt ⟨u.1, h1⟩⟩ := Fin.ext rfl
      rw [hu, hbag_up ⟨u.1, h1⟩]; exact hD.1 ⟨u.1, h1⟩
    · by_cases h2 : u.1 < 2 * ms
      · let r : Fin ms := ⟨u.1 - ms, by wr_omega⟩
        have hu : u = ⟨ms + r.1, hlo_lt r⟩ := Fin.ext (by dsimp only [r]; wr_omega)
        rw [hu, hbag_lo r]; exact hD.1 r
      · have hex := expandSubBase_exists_block inBL ms ms u.1 (by wr_omega) u.2
        let r : Fin ms := ⟨hex.choose, hex.choose_spec.1⟩
        have hj0 : u.1 - expandSubBase inBL ms r.1 < 2 ^ (inBL.getD r.1 0 + 1) - 1 :=
          expandSubBase_sub_lt hex.choose_spec.2.1 hex.choose_spec.2.2
        have hj : u.1 - expandSubBase inBL ms r.1 < 2 ^ ((D_s.bag r).card + 1) - 1 := by
          rwa [(hIn.2.2.2.2.2.2 r).2.1] at hj0
        have hu_add : expandSubBase inBL ms r.1 + (u.1 - expandSubBase inBL ms r.1) = u.1 :=
          Nat.add_sub_of_le hex.choose_spec.2.1
        have hu : u = ⟨expandSubBase inBL ms r.1 + (u.1 - expandSubBase inBL ms r.1), by rw [hu_add]; exact u.2⟩ :=
          Fin.ext hu_add.symm
        rw [hu, expandedTD_bag_subset_node hIn hExp hmX_le r hj _]
        intro v hv
        exact hD.1 r ((Finset.mem_sort (· ≤ ·)).mp (mem_maskSubList_subset (List.mem_toFinset.mp hv)))
  · -- (2) Every vertex of `X` appears in some bag (upper copy of its `D_s` bag)
    intro v hv
    obtain ⟨r, hr⟩ := hD.2.1 v hv
    exact ⟨⟨r.1, hup_lt r⟩, by rw [hbag_up r]; exact hr⟩
  · -- (3) Every edge of `H` on `X` is covered by some upper-copy bag
    intro u hu v hv huv
    obtain ⟨r, hur, hvr⟩ := hD.2.2.1 u hu v hv huv
    exact ⟨⟨r.1, hup_lt r⟩, by rw [hbag_up r]; exact hur,
      by rw [hbag_up r]; exact hvr⟩
  · -- (4) Running intersection: for every `v ∈ X`, `{u | v ∈ DX.bag u}` is connected in `DX.tree.toSimpleGraph`
    intro v hv
    have hpar_edge : ∀ {a b : Fin mX}, DX.tree.parent a = some b → DX.tree.toSimpleGraph.Adj a b :=
      fun h => Or.inl h
    have hup_lo_adj : ∀ r : Fin ms, DX.tree.toSimpleGraph.Adj ⟨ms + r.1, hlo_lt r⟩ ⟨r.1, hup_lt r⟩ := fun r => by
      apply hpar_edge
      unfold DX expandedTD expandedRootedTree expandedParent
      dsimp only
      have hinv := hExp.2.2.2.2.2.2 r.1 r.2
      rw [hinv.2.2.2.2.2.2.1]; exact dif_pos (hup_lt r)
    have hchild_adj : ∀ {c p : Fin ms}, D_s.tree.parent c = some p →
        DX.tree.toSimpleGraph.Adj ⟨c.1, hup_lt c⟩ ⟨ms + p.1, hlo_lt p⟩ := fun {c p} hpc => by
      apply hpar_edge
      unfold DX expandedTD expandedRootedTree expandedParent
      dsimp only
      have hinv := hExp.2.2.2.2.2.2 c.1 c.2
      have hpar_in : inPar.getD c.1 capIn = p.1 := by
        have h0 := (hIn.2.2.2.2.2.2 c).2.2.2.1; rw [hpc] at h0; exact h0
      rw [hinv.2.1, hpar_in, if_pos (lt_of_lt_of_le p.2 hIn.1)]
      exact dif_pos (hlo_lt p)
    let Sv : Set (Fin mX) := {u | v ∈ DX.bag u}
    have hreach_up : ∀ r₁ r₂ : Fin ms, ∀ (hr1 : v ∈ D_s.bag r₁) (hr2 : v ∈ D_s.bag r₂),
        (DX.tree.toSimpleGraph.induce Sv).Reachable
          ⟨⟨r₁.1, hup_lt r₁⟩, by show v ∈ DX.bag _; rw [hbag_up r₁]; exact hr1⟩
          ⟨⟨r₂.1, hup_lt r₂⟩, by show v ∈ DX.bag _; rw [hbag_up r₂]; exact hr2⟩ := by
      intro r₁ r₂ hr1 hr2
      have hconn_Ds := hD.2.2.2 v hv
      obtain ⟨w⟩ := hconn_Ds.preconnected ⟨r₁, hr1⟩ ⟨r₂, hr2⟩
      suffices ∀ (a b : {t | v ∈ D_s.bag t}),
          (D_s.tree.toSimpleGraph.induce {t | v ∈ D_s.bag t}).Walk a b →
          (DX.tree.toSimpleGraph.induce Sv).Reachable
            ⟨⟨a.1.1, hup_lt a.1⟩, by show v ∈ DX.bag _; rw [hbag_up a.1]; exact a.2⟩
            ⟨⟨b.1.1, hup_lt b.1⟩, by show v ∈ DX.bag _; rw [hbag_up b.1]; exact b.2⟩ from
        this ⟨r₁, hr1⟩ ⟨r₂, hr2⟩ w
      intro a b w'
      induction w' with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hab _ ih =>
        have hstep : (DX.tree.toSimpleGraph.induce Sv).Reachable
            ⟨⟨a.1.1, hup_lt a.1⟩, by show v ∈ DX.bag _; rw [hbag_up a.1]; exact a.2⟩
            ⟨⟨b.1.1, hup_lt b.1⟩, by show v ∈ DX.bag _; rw [hbag_up b.1]; exact b.2⟩ := by
          let aUp : Sv := ⟨⟨a.1.1, hup_lt a.1⟩, by show v ∈ DX.bag _; rw [hbag_up a.1]; exact a.2⟩
          let bUp : Sv := ⟨⟨b.1.1, hup_lt b.1⟩, by show v ∈ DX.bag _; rw [hbag_up b.1]; exact b.2⟩
          rcases hab with hpa | hpb
          · let bLo : Sv := ⟨⟨ms + b.1.1, hlo_lt b.1⟩, by show v ∈ DX.bag _; rw [hbag_lo b.1]; exact b.2⟩
            have h1 : (DX.tree.toSimpleGraph.induce Sv).Adj aUp bLo := hchild_adj hpa
            have h2 : (DX.tree.toSimpleGraph.induce Sv).Adj bLo bUp := hup_lo_adj b.1
            exact h1.reachable.trans h2.reachable
          · let aLo : Sv := ⟨⟨ms + a.1.1, hlo_lt a.1⟩, by show v ∈ DX.bag _; rw [hbag_lo a.1]; exact a.2⟩
            have h1 : (DX.tree.toSimpleGraph.induce Sv).Adj aUp aLo := (hup_lo_adj a.1).symm
            have h2 : (DX.tree.toSimpleGraph.induce Sv).Adj aLo bUp := (hchild_adj hpb).symm
            exact h1.reachable.trans h2.reachable
        exact hstep.trans ih
    have hreach_to_up : ∀ u : Sv, ∃ (r : Fin ms) (hr : v ∈ D_s.bag r),
        (DX.tree.toSimpleGraph.induce Sv).Reachable u
          ⟨⟨r.1, hup_lt r⟩, by show v ∈ DX.bag _; rw [hbag_up r]; exact hr⟩ := by
      rintro ⟨u, hu⟩
      by_cases h1 : u.1 < ms
      · let r : Fin ms := ⟨u.1, h1⟩
        have hr : v ∈ D_s.bag r := by
          have hu_eq : u = ⟨r.1, hup_lt r⟩ := Fin.ext rfl
          change v ∈ DX.bag u at hu
          rw [hu_eq, hbag_up r] at hu; exact hu
        exact ⟨r, hr, by
          have : (⟨u, hu⟩ : Sv) = ⟨⟨r.1, hup_lt r⟩, by show v ∈ DX.bag _; rw [hbag_up r]; exact hr⟩ :=
            Subtype.ext (Fin.ext rfl)
          rw [this]⟩
      · by_cases h2 : u.1 < 2 * ms
        · let r : Fin ms := ⟨u.1 - ms, by wr_omega⟩
          have hu_eq : u = ⟨ms + r.1, hlo_lt r⟩ := Fin.ext (by dsimp only [r]; wr_omega)
          have hr : v ∈ D_s.bag r := by
            change v ∈ DX.bag u at hu; rw [hu_eq, hbag_lo r] at hu; exact hu
          refine ⟨r, hr, ?_⟩
          have hadj : (DX.tree.toSimpleGraph.induce Sv).Adj ⟨u, hu⟩
              ⟨⟨r.1, hup_lt r⟩, by show v ∈ DX.bag _; rw [hbag_up r]; exact hr⟩ := by
            change DX.tree.toSimpleGraph.Adj u ⟨r.1, hup_lt r⟩
            rw [hu_eq]; exact hup_lo_adj r
          exact hadj.reachable
        · have hex := expandSubBase_exists_block inBL ms ms u.1 (by wr_omega) u.2
          let r : Fin ms := ⟨hex.choose, hex.choose_spec.1⟩
          let base := expandSubBase inBL ms r.1
          let bl := (D_s.bag r).card
          have hbl_eq : inBL.getD r.1 0 = bl := (hIn.2.2.2.2.2.2 r).2.1
          have hwalk_sub : ∀ j (hj : j < 2 ^ (bl + 1) - 1),
              let hu' : base + j < mX := expandSubBase_slot_lt inBL r.2 (by rwa [hbl_eq])
              ∀ (hvj : v ∈ DX.bag ⟨base + j, hu'⟩),
                ∃ (hr : v ∈ D_s.bag r),
                  (DX.tree.toSimpleGraph.induce Sv).Reachable ⟨⟨base + j, hu'⟩, hvj⟩
                    ⟨⟨r.1, hup_lt r⟩, by show v ∈ DX.bag _; rw [hbag_up r]; exact hr⟩ := by
            intro j
            induction j using Nat.strongRecOn with
            | ind j ih =>
              intro hj hu' hvj
              have hbag_j := expandedTD_bag_subset_node hIn hExp hmX_le r hj hu'
              have hinv_r := hExp.2.2.2.2.2.2 r.1 r.2
              have hsub_j := hinv_r.2.2.2.2.2.2.2.2.2.2.2 j (by rwa [hbl_eq])
              by_cases hj0 : j = 0
              · have hr : v ∈ D_s.bag r := by
                  rw [hbag_j] at hvj
                  exact (Finset.mem_sort (· ≤ ·)).mp (mem_maskSubList_subset (List.mem_toFinset.mp hvj))
                refine ⟨hr, SimpleGraph.Adj.reachable ?_⟩
                change DX.tree.toSimpleGraph.Adj ⟨base + j, hu'⟩ ⟨r.1, hup_lt r⟩
                apply hpar_edge
                unfold DX expandedTD expandedRootedTree expandedParent; dsimp only
                rw [hsub_j.1, if_pos hj0]; exact dif_pos (hup_lt r)
              · wr_set jp := (j - 1) / 2
                have hjp_lt : jp < j := by wr_omega
                have hjp_sz : jp < 2 ^ (bl + 1) - 1 := by wr_omega
                have hup' : base + jp < mX := expandSubBase_slot_lt inBL r.2 (by rwa [hbl_eq])
                have hv_jp : v ∈ DX.bag ⟨base + jp, hup'⟩ := by
                  rw [expandedTD_bag_subset_node hIn hExp hmX_le r hjp_sz hup', List.mem_toFinset]
                  rw [hbag_j, List.mem_toFinset] at hvj
                  exact mem_maskSubList_of_bit_imp
                    (fun k _ hb => subsetNodeMask_bit_mono bl j (by wr_omega) hj k hb) hvj
                obtain ⟨hr, hrec⟩ := ih jp hjp_lt hjp_sz hv_jp
                refine ⟨hr, (SimpleGraph.Adj.reachable ?_).trans hrec⟩
                change DX.tree.toSimpleGraph.Adj ⟨base + j, hu'⟩ ⟨base + jp, hup'⟩
                apply hpar_edge
                unfold DX expandedTD expandedRootedTree expandedParent; dsimp only
                rw [hsub_j.1, if_neg hj0]; exact dif_pos hup'
          have hj0 : u.1 - base < 2 ^ (inBL.getD r.1 0 + 1) - 1 :=
            expandSubBase_sub_lt hex.choose_spec.2.1 hex.choose_spec.2.2
          have hj : u.1 - base < 2 ^ (bl + 1) - 1 := by rwa [hbl_eq] at hj0
          wr_set j := u.1 - base
          have hu' : base + j < mX := expandSubBase_slot_lt inBL r.2 (by rwa [hbl_eq])
          have hu_add : base + j = u.1 := Nat.add_sub_of_le hex.choose_spec.2.1
          have hu_eq : u = ⟨base + j, hu'⟩ := Fin.ext hu_add.symm
          have hvj : v ∈ DX.bag ⟨base + j, hu'⟩ := by rw [← hu_eq]; exact hu
          obtain ⟨hr, hrec⟩ := hwalk_sub j hj hvj
          refine ⟨r, hr, ?_⟩
          have hsub_eq : (⟨u, hu⟩ : Sv) = ⟨⟨base + j, hu'⟩, hvj⟩ := Subtype.ext hu_eq
          rwa [hsub_eq]
    obtain ⟨r₀, hr₀⟩ := hD.2.1 v hv
    haveI : Nonempty Sv := ⟨⟨⟨r₀.1, hup_lt r₀⟩, by show v ∈ DX.bag _; rw [hbag_up r₀]; exact hr₀⟩⟩
    exact SimpleGraph.Connected.mk fun u₁ u₂ => by
      obtain ⟨r₁, hr₁, h1⟩ := hreach_to_up u₁
      obtain ⟨r₂, hr₂, h2⟩ := hreach_to_up u₂
      exact (h1.trans (hreach_up r₁ r₂ hr₁ hr₂)).trans h2.symm

/-- **Exact Lemma 5.5 + `refFindSubsetLeaf` Leaf Theorem:**
For every `r : Fin ms` and every subset `Sub ⊆ D_s.bag r`, the exact node index
`leaf := subBase.getD r.1 0 + subsetMaskLeafGo (subsetBitmaskOf ((D_s.bag r).sort (· ≤ ·)) (Sub.sort (· ≤ ·))) (D_s.bag r).card`
computed by `refFindSubsetLeaf` satisfies:
1. `leaf < mX`,
2. `leaf` is a **leaf** of `expandedTD` (`children = ∅`), and
3. `expandedTD.bag ⟨leaf, _⟩ = Sub`! -/
theorem expandedTD_leaf_of_subset {ms B capIn capX : ℕ} {D_s : RootedTD (Fin ms)}
    {inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase : List ℕ}
    (hIn : FlatInputTDMatches D_s B capIn inPar inLeft inRight inBL inBag)
    (hExp : ExpandAllInv ms B capIn capX inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase ms)
    (hmX_le : expandSubBase inBL ms ms ≤ capX)
    (r : Fin ms) {Sub : Finset ℕ} (hSub : Sub ⊆ D_s.bag r) :
    let src := (D_s.bag r).sort (· ≤ ·)
    let mask := subsetBitmaskOf src (Sub.sort (· ≤ ·))
    let j := subsetMaskLeafGo mask (D_s.bag r).card
    let leaf := subBase.getD r.1 0 + j
    ∃ hleaf : leaf < expandSubBase inBL ms ms,
      (expandedTD hIn hExp hmX_le).tree.children ⟨leaf, hleaf⟩ = ∅ ∧
      (expandedTD hIn hExp hmX_le).bag ⟨leaf, hleaf⟩ = Sub := by
  intro src mask j leaf
  wr_set bl := (D_s.bag r).card
  wr_set base := expandSubBase inBL ms r.1
  have hinv_r := hExp.2.2.2.2.2.2 r.1 r.2
  have hbl_eq : inBL.getD r.1 0 = bl := (hIn.2.2.2.2.2.2 r).2.1
  have hbase_eq : subBase.getD r.1 0 = base := hinv_r.1
  have hj_bd := subsetMaskLeafGo_bounds mask bl
  have hleaf_eq : leaf = base + j := by dsimp only [leaf]; rw [hbase_eq]
  have hleaf_lt : leaf < expandSubBase inBL ms ms := by
    rw [hleaf_eq]
    exact expandSubBase_slot_lt inBL r.2 (by rw [hbl_eq]; exact hj_bd.2)
  refine ⟨hleaf_lt, ?_, ?_⟩
  · -- Leaf: no child has parent `base + j`, since `2 * j + 1 ≥ 2 ^ (bl + 1) - 1`!
    ext c
    simp only [RootedTree.mem_children_iff, Finset.notMem_empty, iff_false]
    intro hc
    have hpar_c : xPar.getD c.1 capX = base + j := by
      unfold expandedTD expandedRootedTree expandedParent at hc
      dsimp only at hc
      split_ifs at hc with hlt
      exact (congrArg Fin.val (Option.some.inj hc)).trans hleaf_eq
    have h2ms_le_base : 2 * ms ≤ base := expandSubBase_ge inBL ms r.1
    by_cases hc1 : c.1 < ms
    · have hinv := hExp.2.2.2.2.2.2 c.1 hc1
      have hpar_in := (hIn.2.2.2.2.2.2 ⟨c.1, hc1⟩).2.2.2.1
      rw [hinv.2.1] at hpar_c
      cases hp : D_s.tree.parent ⟨c.1, hc1⟩ with
      | none => rw [hp] at hpar_in; rw [hpar_in] at hpar_c; simp at hpar_c; wr_omega
      | some p =>
        rw [hp] at hpar_in; rw [hpar_in] at hpar_c
        have hp_cap : p.1 < capIn := lt_of_lt_of_le p.2 hIn.1
        rw [if_pos hp_cap] at hpar_c; have := p.2; wr_omega
    · by_cases hc2 : c.1 < 2 * ms
      · have hinv := hExp.2.2.2.2.2.2 (c.1 - ms) (by wr_omega)
        have hms : ms + (c.1 - ms) = c.1 := by wr_omega
        have := hinv.2.2.2.2.2.2.1; rw [hms, hpar_c] at this; wr_omega
      · have hex_c := expandSubBase_exists_block inBL ms ms c.1 (by wr_omega) c.2
        wr_set rc := hex_c.choose
        have hrc : rc < ms := hex_c.choose_spec.1
        have hsz_c : c.1 - expandSubBase inBL ms rc < 2 ^ (inBL.getD rc 0 + 1) - 1 :=
          expandSubBase_sub_lt hex_c.choose_spec.2.1 hex_c.choose_spec.2.2
        wr_set jc := c.1 - expandSubBase inBL ms rc
        have hinv_c := hExp.2.2.2.2.2.2 rc hrc
        have hsub_c := hinv_c.2.2.2.2.2.2.2.2.2.2.2 jc hsz_c
        have hc_eq : expandSubBase inBL ms rc + jc = c.1 := Nat.add_sub_of_le hex_c.choose_spec.2.1
        have hpar_sub : xPar.getD c.1 capX = if jc = 0 then rc else expandSubBase inBL ms rc + (jc - 1) / 2 := by
          rw [← hc_eq]; exact hsub_c.1
        rw [hpar_c] at hpar_sub
        by_cases hjc0 : jc = 0
        · rw [ite_eq_left_iff.mpr (fun h => absurd hjc0 h)] at hpar_sub; wr_omega
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hjc0)] at hpar_sub
          have hrc_eq : rc = r.1 := expandSubBase_block_unique inBL ms
            (by rw [hpar_sub]; wr_omega : expandSubBase inBL ms rc ≤ base + j)
            (show base + j < expandSubBase inBL ms (rc + 1) by
              rw [hpar_sub]; change expandSubBase inBL ms rc + (jc - 1) / 2 < expandSubBase inBL ms rc + (2 ^ (inBL.getD rc 0 + 1) - 1); wr_omega)
            (by wr_omega) (show base + j < expandSubBase inBL ms (r.1 + 1) by
              change base + j < base + (2 ^ (inBL.getD r.1 0 + 1) - 1); rw [hbl_eq]; exact Nat.add_lt_add_left hj_bd.2 _)
          rw [hrc_eq] at hpar_sub hsz_c
          have hj_eq : j = (jc - 1) / 2 := by dsimp only [base] at hpar_sub; wr_omega
          have hj_ge : 2 ^ bl - 1 ≤ j := hj_bd.1
          rw [hbl_eq] at hsz_c
          have hpow : 2 ^ (bl + 1) = 2 * 2 ^ bl := by rw [Nat.pow_succ]; ring
          have hjc_lt : jc < 2 * 2 ^ bl - 1 := by rw [← hpow]; exact hsz_c
          have h1 : 1 ≤ 2 ^ bl := Nat.one_le_two_pow
          wr_omega
  · -- Exact bag `Sub`
    have hfin_eq : (⟨leaf, hleaf_lt⟩ : Fin (expandSubBase inBL ms ms)) =
        ⟨base + j, by rw [← hleaf_eq]; exact hleaf_lt⟩ := Fin.ext hleaf_eq
    rw [hfin_eq, expandedTD_bag_subset_node hIn hExp hmX_le r hj_bd.2 _]
    have hmask_lt : mask < 2 ^ bl := by
      have := subsetBitmaskOf_lt src (Sub.sort (· ≤ ·))
      rwa [Finset.length_sort] at this
    have hnm : subsetNodeMask bl j = mask := by
      have h1 := subsetNodeMask_leafGo bl mask hmask_lt bl le_rfl
      rw [h1]
      apply Nat.eq_of_testBit_eq
      intro k
      simp only [Nat.testBit_xor, Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
      by_cases hkb : k < bl
      · simp [hkb]
      · have hmf : mask.testBit k = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hmask_lt (Nat.pow_le_pow_right (by decide) (by wr_omega)))
        simp [hkb, hmf]
    rw [hnm, maskSubList_subsetBitmaskOf_eq hSub]
    ext v; simp

end ExpandAllMath

end MinorDecomp.Dyn
