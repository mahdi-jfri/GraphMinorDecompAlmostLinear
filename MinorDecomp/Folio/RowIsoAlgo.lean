module

public import MinorDecomp.Folio.RowIsoHelpers
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM row isomorphism checker (Item 1 of Lemma 14.1)

This file implements and verifies:
1. `isRowIsoPermProg`: tests `isRowIsoPerm a R₁ R₂ perm` given unpacked adjacency matrices and
   `labelOfName` arrays in `O(rN² + a)` steps.
2. `rowIsoCheckProg`: enumerates `perm ∈ allLists rN rN` via `gfOdomNext` and returns `1` iff
   `rowIsoCheck a R₁ R₂ = true`, leaving a witnessing isomorphism permutation in `perm[0..rN-1]`.
3. `rowIsoMod`: deterministic `Module String` bundling these procedures.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 4: `isRowIsoPermProg` — testing `isRowIsoPerm a R₁ R₂ perm` in `O(rN² + a)` -/

/-- Word-RAM procedure testing `isRowIsoPerm a R₁ R₂ perm` given unpacked `flatAdjMat` and
`labelOfName` arrays, returning `1` iff `isRowIsoPerm a R₁ R₂ perm = true` and `0` otherwise. -/
wram_def isRowIsoPermProg (a, rN, mat1, mat2, lbl1, lbl2, perm) {
  u := 0
  while u < rN {
    pu := mem[perm + u]
    if pu < rN {
      v := u + 1
      while v < rN {
        pv := mem[perm + v]
        if pu == pv {
          return 0
        } else {
          skip
        }
        v := v + 1
      }
      u := u + 1
    } else {
      return 0
    }
  }
  u := 0
  while u < rN {
    pu := mem[perm + u]
    v := 0
    while v < rN {
      pv := mem[perm + v]
      e1 := mem[mat1 + u * rN + v]
      e2 := mem[mat2 + pu * rN + pv]
      if e1 == e2 {
        skip
      } else {
        return 0
      }
      v := v + 1
    }
    u := u + 1
  }
  i := 0
  while i < a {
    u := mem[lbl1 + i]
    v := mem[lbl2 + i]
    if u < rN {
      pu := mem[perm + u]
      if v == pu {
        skip
      } else {
        return 0
      }
    } else {
      if v == rN {
        skip
      } else {
        return 0
      }
    }
    i := i + 1
  }
  return 1
}

def isRowIsoPermSpec (w : ℕ) : Spec (ℕ × ConcreteRow × ConcreteRow × List ℕ) where
  pre := fun (a, R₁, R₂, perm) args => ⨆ (mat1 : ℕ) (mat2 : ℕ) (lbl1 : ℕ) (lbl2 : ℕ) (permPtr : ℕ),
    let rN := R₁.graph.n
    ⌜args = [a, rN, mat1, mat2, lbl1, lbl2, permPtr] ∧
      R₁.IsValid a ∧ R₂.IsValid a ∧ R₁.graph.n = R₂.graph.n ∧
      perm.length = rN ∧
      mat1 + rN * rN < 2 ^ w ∧ mat2 + rN * rN < 2 ^ w ∧
      lbl1 + a < 2 ^ w ∧ lbl2 + a < 2 ^ w ∧
      permPtr + rN < 2 ^ w ∧ rN + 2 < 2 ^ w ∧ a + 2 < 2 ^ w⌝ *
    Assn.list mat1 (flatAdjMat R₁.graph) *
    Assn.list mat2 (flatAdjMat R₂.graph) *
    Assn.list lbl1 (labelOfName a R₁) *
    Assn.list lbl2 (labelOfName a R₂) *
    Assn.list permPtr perm
  post := fun (a, R₁, R₂, perm) args res => ⨆ (mat1 : ℕ) (mat2 : ℕ) (lbl1 : ℕ) (lbl2 : ℕ) (permPtr : ℕ),
    let rN := R₁.graph.n
    ⌜args = [a, rN, mat1, mat2, lbl1, lbl2, permPtr] ∧
      res = (if isRowIsoPerm a R₁ R₂ perm then 1 else 0)⌝ *
    Assn.list mat1 (flatAdjMat R₁.graph) *
    Assn.list mat2 (flatAdjMat R₂.graph) *
    Assn.list lbl1 (labelOfName a R₁) *
    Assn.list lbl2 (labelOfName a R₂) *
    Assn.list permPtr perm

def isRowIsoPermCost (a rN : ℕ) : ℕ :=
  160 * (rN * rN) + 80 * rN + 60 * a + 150

set_option maxHeartbeats 800000 in
theorem isRowIsoPerm_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some isRowIsoPermProg) :
    Meets w prog f ((isRowIsoPermSpec w).withCost fun x _ => isRowIsoPermCost x.1 x.2.1.graph.n) := by
  sep_enter ⟨a, R₁, R₂, perm⟩ with hR₁ hR₂ hn hplen hmat1W hmat2W hlbl1W hlbl2W hpermW hrNW haW
  wr_set rN := R₁.graph.n
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hmat1_len : (flatAdjMat R₁.graph).length = rN * rN := flatAdjMat_length _
  have hmat2_len : (flatAdjMat R₂.graph).length = rN * rN := by rw [flatAdjMat_length, ← hn]
  have hlbl1_len : (labelOfName a R₁).length = a := labelOfName_length a R₁
  have hlbl2_len : (labelOfName a R₂).length = a := labelOfName_length a R₂
  have hiff := isRowIsoPerm_iff_mat_lbl hR₁ hR₂ hn (perm := perm)
  have hfalse_ret : ∀ (h : isRowIsoPerm a R₁ R₂ perm = false),
      (0 : ℕ) = if isRowIsoPerm a R₁ R₂ perm then 1 else 0 := fun h => by simp [h]
  -- Loop 1: check `isPermOf rN perm = true`
  sep_step -- u := 0
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ) =>
      let u := st.1; let pu_ := st.2.1; let v_ := st.2.2.1; let pv_ := st.2.2.2
      ⟨[a, rN, mat1, mat2, lbl1, lbl2, permPtr, u, pu_, v_, pv_, 0, 0, 0],
       u ≤ rN ∧ (∀ x < u, perm.getD x rN < rN) ∧
         (∀ x < u, ∀ y < rN, x < y → perm.getD x rN ≠ perm.getD y rN),
       (rN - u) * (40 * rN + 35) + (rN * (80 * rN + 40) + 55 * a + 110),
       [Assn.list mat1 (flatAdjMat R₁.graph), Assn.list mat2 (flatAdjMat R₂.graph),
        Assn.list lbl1 (labelOfName a R₁), Assn.list lbl2 (labelOfName a R₂),
        Assn.list permPtr perm]⟩)
    (fun st => rN - st.1)
    from (0, 0, 0, 0)
    with ⟨u, pu_, v_, pv_⟩
  · have hu_lt : u < rN := by wr_omega
    sep_step -- pu := mem[perm + u]
    sep_step -- if pu < rN
    · sep_step -- v := u + 1
      sep_while
        (fun (st2 : ℕ × ℕ) =>
          let v := st2.1; let pv2 := st2.2
          ⟨[a, rN, mat1, mat2, lbl1, lbl2, permPtr, u, perm[u]'(by wr_omega), v, pv2, 0, 0, 0],
           u + 1 ≤ v ∧ v ≤ rN ∧
             (∀ y, u < y → y < v → perm.getD u rN ≠ perm.getD y rN),
           35 * (rN - v) + (rN - (u + 1)) * (40 * rN + 35) + (rN * (80 * rN + 40) + 55 * a + 130),
           [Assn.list mat1 (flatAdjMat R₁.graph), Assn.list mat2 (flatAdjMat R₂.graph),
            Assn.list lbl1 (labelOfName a R₁), Assn.list lbl2 (labelOfName a R₂),
            Assn.list permPtr perm]⟩)
        (fun st2 => rN - st2.1)
        from (u + 1, pv_)
        with ⟨v, pv2⟩
      · have hv_lt : v < rN := by wr_omega
        sep_step -- pv := mem[perm + v]
        sep_step -- if pu == pv
        · have hnot : isRowIsoPerm a R₁ R₂ perm = false := Bool.eq_false_iff.mpr fun ht => by
            have hp := (hiff.mp ht).1
            have hinj := (isPermOf_eq_true_iff.mp hp).2.2 u hu_lt v hv_lt
            rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at hinj
            have := hinj (by wr_omega); wr_omega
          sep_step -- return 0
          · have : (0 : ℤ) ≤ ((rN : ℤ) - (u + 1)) * (40 * rN + 35) := mul_nonneg (by wr_omega) (by wr_omega)
            have : (0 : ℤ) ≤ (rN : ℤ) * (80 * rN + 40) := mul_nonneg (by wr_omega) (by wr_omega)
            wr_omega
          · exact hfalse_ret hnot
        · sep_step -- skip
          sep_step -- v := v + 1
          · intro y huy hyv
            by_cases hy : y = v
            · subst hy
              rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
            · exact ‹∀ y, u < y → y < v → perm.getD u rN ≠ perm.getD y rN› y huy (by wr_omega)
      · have hveq : v = rN := by wr_omega
        subst hveq
        sep_step -- u := u + 1
        · intro x hx
          by_cases hxu : x = u
          · rw [hxu, List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
          · exact ‹∀ x < u, perm.getD x rN < rN› x (by wr_omega)
        · intro x hx y hy hxy
          by_cases hxu : x = u
          · rw [hxu] at hxy ⊢
            exact ‹∀ y, u < y → y < rN → perm.getD u rN ≠ perm.getD y rN› y hxy hy
          · exact ‹∀ x < u, ∀ y < rN, x < y → perm.getD x rN ≠ perm.getD y rN› x (by wr_omega) y hy hxy
    · have hnot : isRowIsoPerm a R₁ R₂ perm = false := Bool.eq_false_iff.mpr fun ht => by
        have hlt := (isPermOf_eq_true_iff.mp (hiff.mp ht).1).2.1 u hu_lt
        rw [List.getD_eq_getElem _ _ (by wr_omega)] at hlt; wr_omega
      sep_step -- return 0
      · have : (0 : ℤ) ≤ ((rN : ℤ) - u) * (40 * rN + 35) := mul_nonneg (by wr_omega) (by wr_omega)
        have : (0 : ℤ) ≤ (rN : ℤ) * (80 * rN + 40) := mul_nonneg (by wr_omega) (by wr_omega)
        wr_omega
      · exact hfalse_ret hnot
  · have hperm_ok : isPermOf rN perm = true := by
      apply isPermOf_eq_true_iff.mpr
      refine ⟨hplen, fun x hx => ‹∀ x < u, perm.getD x rN < rN› x (by wr_omega), fun x hx y hy heq => ?_⟩
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact ‹∀ x < u, ∀ y < rN, x < y → perm.getD x rN ≠ perm.getD y rN› x (by wr_omega) y hy hlt heq
      · exact ‹∀ x < u, ∀ y < rN, x < y → perm.getD x rN ≠ perm.getD y rN› y (by wr_omega) x hx hgt heq.symm
    have hperm_lt := (isPermOf_eq_true_iff.mp hperm_ok).2.1
    -- Loop 2: check adjacency matrix match
    sep_step -- u := 0
    sep_while
      (fun (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
        let u := st.1; let pu_ := st.2.1; let v_ := st.2.2.1; let pv_ := st.2.2.2.1
        let e1_ := st.2.2.2.2.1; let e2_ := st.2.2.2.2.2
        ⟨[a, rN, mat1, mat2, lbl1, lbl2, permPtr, u, pu_, v_, pv_, e1_, e2_, 0],
         u ≤ rN ∧
           (∀ x < u, ∀ y < rN,
             (flatAdjMat R₁.graph).getD (x * rN + y) 0 =
               (flatAdjMat R₂.graph).getD (perm.getD x rN * rN + perm.getD y rN) 0),
         (rN - u) * (75 * rN + 35) + (55 * a + 80),
         [Assn.list mat1 (flatAdjMat R₁.graph), Assn.list mat2 (flatAdjMat R₂.graph),
          Assn.list lbl1 (labelOfName a R₁), Assn.list lbl2 (labelOfName a R₂),
          Assn.list permPtr perm]⟩)
      (fun st => rN - st.1)
      from (0, pu_, v_, pv_, 0, 0)
      with ⟨u, pu_, v_, pv_, e1_, e2_⟩
    · have hu_lt : u < rN := by wr_omega
      have hpu_lt : perm[u]'(by wr_omega) < rN := by
        have h' := hperm_lt u hu_lt
        rwa [List.getD_eq_getElem _ _ (by wr_omega)] at h'
      sep_step -- pu := mem[perm + u]
      sep_step -- v := 0
      sep_while
        (fun (st2 : ℕ × ℕ × ℕ × ℕ) =>
          let v := st2.1; let pv2 := st2.2.1; let e1_2 := st2.2.2.1; let e2_2 := st2.2.2.2
          ⟨[a, rN, mat1, mat2, lbl1, lbl2, permPtr, u, perm[u]'(by wr_omega), v, pv2, e1_2, e2_2, 0],
           v ≤ rN ∧
             (∀ y < v,
               (flatAdjMat R₁.graph).getD (u * rN + y) 0 =
                 (flatAdjMat R₂.graph).getD (perm.getD u rN * rN + perm.getD y rN) 0),
           70 * (rN - v) + (rN - (u + 1)) * (75 * rN + 35) + (55 * a + 100),
           [Assn.list mat1 (flatAdjMat R₁.graph), Assn.list mat2 (flatAdjMat R₂.graph),
            Assn.list lbl1 (labelOfName a R₁), Assn.list lbl2 (labelOfName a R₂),
            Assn.list permPtr perm]⟩)
        (fun st2 => rN - st2.1)
        from (0, pv_, e1_, e2_)
        with ⟨v, pv2, e1_2, e2_2⟩
      · have hv_lt : v < rN := by wr_omega
        have hpv_lt : perm[v]'(by wr_omega) < rN := by
          have h' := hperm_lt v hv_lt
          rwa [List.getD_eq_getElem _ _ (by wr_omega)] at h'
        have hidx1 : u * rN + v < rN * rN := by wr_nlinarith
        have hidx2 : perm[u]'(by wr_omega) * rN + perm[v]'(by wr_omega) < rN * rN := by wr_nlinarith
        sep_step -- pv := mem[perm + v]
        sep_step -- e1 := mem[mat1 + u*rN + v]
        sep_step -- e2 := mem[mat2 + pu*rN + pv]
        have he1_eq : e1 = (flatAdjMat R₁.graph)[u * rN + v]'(by rw [hmat1_len]; exact hidx1) := he1
        have he2_eq : e2 = (flatAdjMat R₂.graph)[perm[u]'(by wr_omega) * rN + perm[v]'(by wr_omega)]'(by rw [hmat2_len]; exact hidx2) := he2
        sep_step -- if e1 == e2
        · sep_run -- skip; v := v + 1
          · intro y hy
            by_cases hyv : y = v
            · rw [hyv]
              have hpu_gd : perm.getD u rN = perm[u]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
              have hpv_gd : perm.getD v rN = perm[v]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
              rw [hpu_gd, hpv_gd, List.getD_eq_getElem _ _ (by rw [hmat1_len]; exact hidx1),
                List.getD_eq_getElem _ _ (by rw [hmat2_len]; exact hidx2)]
              wr_omega
            · exact ‹∀ y < v, (flatAdjMat R₁.graph).getD (u * rN + y) 0 =
                (flatAdjMat R₂.graph).getD (perm.getD u rN * rN + perm.getD y rN) 0› y (by wr_omega)
        · have hnot : isRowIsoPerm a R₁ R₂ perm = false := Bool.eq_false_iff.mpr fun ht => by
            have hadj := (hiff.mp ht).2.1 u hu_lt v hv_lt
            have hpu_gd : perm.getD u rN = perm[u]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
            have hpv_gd : perm.getD v rN = perm[v]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
            rw [hpu_gd, hpv_gd, List.getD_eq_getElem _ _ (by rw [hmat1_len]; exact hidx1),
              List.getD_eq_getElem _ _ (by rw [hmat2_len]; exact hidx2), ← he1_eq, ← he2_eq] at hadj
            wr_omega
          sep_step -- return 0
          · have : (0 : ℤ) ≤ ((rN : ℤ) - (u + 1)) * (75 * rN + 35) := mul_nonneg (by wr_omega) (by wr_omega)
            wr_omega
          · exact hfalse_ret hnot
      · have hveq : v = rN := by wr_omega
        subst hveq
        sep_step -- u := u + 1
        · intro x hx y hy
          by_cases hxu : x = u
          · rw [hxu]
            exact ‹∀ y < rN, (flatAdjMat R₁.graph).getD (u * rN + y) 0 =
              (flatAdjMat R₂.graph).getD (perm.getD u rN * rN + perm.getD y rN) 0› y hy
          · exact ‹∀ x < u, ∀ y < rN, (flatAdjMat R₁.graph).getD (x * rN + y) 0 =
              (flatAdjMat R₂.graph).getD (perm.getD x rN * rN + perm.getD y rN) 0› x (by wr_omega) y hy
    · have hadj_ok : ∀ x < rN, ∀ y < rN,
          (flatAdjMat R₁.graph).getD (x * rN + y) 0 =
            (flatAdjMat R₂.graph).getD (perm.getD x rN * rN + perm.getD y rN) 0 :=
        fun x hx y hy => ‹∀ x < u, ∀ y < rN, (flatAdjMat R₁.graph).getD (x * rN + y) 0 =
          (flatAdjMat R₂.graph).getD (perm.getD x rN * rN + perm.getD y rN) 0› x (by wr_omega) y hy
      -- Loop 3: check `labelOfName` match
      sep_step -- i := 0
      sep_while
        (fun (st : ℕ × ℕ × ℕ × ℕ) =>
          let i := st.1; let u3 := st.2.1; let pu3 := st.2.2.1; let v3 := st.2.2.2
          ⟨[a, rN, mat1, mat2, lbl1, lbl2, permPtr, u3, pu3, v3, pv_, e1_, e2_, i],
           i ≤ a ∧
             (∀ k (hk : k < a), k < i →
               let ku := (labelOfName a R₁)[k]'(by simp [labelOfName, hk])
               let kv := (labelOfName a R₂)[k]'(by simp [labelOfName, hk])
               (ku < rN ∧ kv = perm.getD ku rN) ∨ (ku = rN ∧ kv = rN)),
           50 * (a - i) + 40,
           [Assn.list mat1 (flatAdjMat R₁.graph), Assn.list mat2 (flatAdjMat R₂.graph),
            Assn.list lbl1 (labelOfName a R₁), Assn.list lbl2 (labelOfName a R₂),
            Assn.list permPtr perm]⟩)
        (fun st => a - st.1)
        from (0, u, pu_, v_)
        with ⟨i, u3, pu3, v3⟩
      · have hi_lt : i < a := by wr_omega
        have hL3 : ∀ k (hk : k < a), k < i →
            let ku := (labelOfName a R₁)[k]'(by simp [labelOfName, hk])
            let kv := (labelOfName a R₂)[k]'(by simp [labelOfName, hk])
            (ku < rN ∧ kv = perm.getD ku rN) ∨ (ku = rN ∧ kv = rN) := by assumption
        have hu_le : (labelOfName a R₁)[i]'(by wr_omega) ≤ rN := labelOfName_getElem_le hi_lt
        sep_step -- u := mem[lbl1 + i]
        sep_step -- v := mem[lbl2 + i]
        have hu3_eq : u_1 = (labelOfName a R₁)[i]'(by simp [labelOfName, hi_lt]) := hu_1
        have hv3_eq : v = (labelOfName a R₂)[i]'(by simp [labelOfName, hi_lt]) := hv
        sep_step -- if u < rN
        · sep_step -- reassociate seq
          sep_step -- pu := mem[perm + u]
          sep_step -- if v == pu
          · sep_run -- skip; i := i + 1
            · intro k hka hk
              by_cases hki : k = i
              · subst hki; left; refine ⟨by wr_omega, ?_⟩
                rw [← hv3_eq, ← hu3_eq, List.getD_eq_getElem _ _ (by wr_omega)]
                wr_omega
              · exact hL3 k hka (by wr_omega)
          · have hnot : isRowIsoPerm a R₁ R₂ perm = false := Bool.eq_false_iff.mpr fun ht => by
              have hl := (hiff.mp ht).2.2 i hi_lt
              rcases hl with ⟨_, hveq⟩ | ⟨hueq, _⟩
              · rw [← hv3_eq, ← hu3_eq, List.getD_eq_getElem _ _ (by wr_omega)] at hveq
                wr_omega
              · wr_omega
            sep_step -- return 0
            · exact hfalse_ret hnot
        · sep_step -- if v == rN
          · sep_run -- skip; i := i + 1
            · intro k hka hk
              by_cases hki : k = i
              · subst hki; right; wr_omega
              · exact hL3 k hka (by wr_omega)
          · have hnot : isRowIsoPerm a R₁ R₂ perm = false := Bool.eq_false_iff.mpr fun ht => by
              have hl := (hiff.mp ht).2.2 i hi_lt
              rcases hl with ⟨hult, _⟩ | ⟨_, hveq⟩ <;> wr_omega
            sep_step -- return 0
            · exact hfalse_ret hnot
      · have hL3 : ∀ k (hk : k < a), k < i →
            let ku := (labelOfName a R₁)[k]'(by simp [labelOfName, hk])
            let kv := (labelOfName a R₂)[k]'(by simp [labelOfName, hk])
            (ku < rN ∧ kv = perm.getD ku rN) ∨ (ku = rN ∧ kv = rN) := by assumption
        have htrue : isRowIsoPerm a R₁ R₂ perm = true :=
          hiff.mpr ⟨hperm_ok, hadj_ok, fun k hk => hL3 k hk (by wr_omega)⟩
        sep_step -- return 1
      · have : (0 : ℤ) ≤ ((rN : ℤ) - u) * (75 * rN + 35) := mul_nonneg (by wr_omega) (by wr_omega)
        wr_omega
    · have : (0 : ℤ) ≤ ((rN : ℤ) - u) * (40 * rN + 35) := mul_nonneg (by wr_omega) (by wr_omega)
      have h2 : (rN : ℤ) * (80 * rN + 40) = ((rN : ℤ) - (0 : ℕ)) * (75 * rN + 35) + 5 * (rN * rN) + 5 * rN := by push_cast; ring
      have h3 : (0 : ℤ) ≤ (rN : ℤ) * rN := mul_nonneg (by wr_omega) (by wr_omega)
      wr_linarith
  · unfold isRowIsoPermCost
    have hcast : ((rN : ℤ) * (40 * rN + 35) + (rN * (80 * rN + 40) + 55 * a + 110)) =
        120 * ((rN : ℤ) * rN) + 75 * rN + 55 * a + 110 := by ring
    push_cast
    wr_linarith

/-! ## Section 5: `rowIsoCheckProg` and `rowIsoMod` -/

private lemma mem_allLists_spec {base len : ℕ} {l : List ℕ} (h : l ∈ allLists base len) :
    l.length = len ∧ ∀ x ∈ l, x < base := by
  induction len generalizing l with
  | zero =>
    simp only [allLists, List.mem_singleton] at h
    subst h; simp
  | succ len ih =>
    simp only [allLists, List.mem_flatMap, List.mem_range, List.mem_map] at h
    obtain ⟨a, ha, t, ht, rfl⟩ := h
    obtain ⟨htlen, htlt⟩ := ih ht
    refine ⟨by simp [htlen], fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ha
    · exact htlt x hx'

/-- Scratch size needed by `rowIsoCheckProg a R₁ R₂`: `2 * rN² + 2 * a`. -/
def rowIsoScratch (a rN : ℕ) : ℕ :=
  rN * rN + rN * rN + a + a

/-- Word-RAM procedure testing `rowIsoCheck a R₁ R₂`, returning `1` (and leaving a witnessing
isomorphism permutation `perm` in `permOut[0..rN-1]`) iff `rowIsoCheck a R₁ R₂ = true`, else `0`. -/
wram_def rowIsoCheckProg (fillP adjP lblP isoP odomP : ℕ) (a, r1Ptr, r2Ptr, scratch, permOut) {
  n1 := mem[r1Ptr]
  n2 := mem[r2Ptr]
  if n1 == n2 {
    if n1 == 0 {
      return 1
    } else {
      m1 := mem[r1Ptr + 1]
      m2 := mem[r2Ptr + 1]
      nn := n1 * n1
      mat1 := scratch
      mat2 := mat1 + nn
      lbl1 := mat2 + nn
      lbl2 := lbl1 + a
      x := adjP(r1Ptr, mat1)
      x := adjP(r2Ptr, mat2)
      x := lblP(a, r1Ptr + 2 + m1 + m1, lbl1)
      x := lblP(a, r2Ptr + 2 + m2 + m2, lbl2)
      x := fillP(permOut, n1, 0)
      more := 1
      while more == 1 {
        ok := isoP(a, n1, mat1, mat2, lbl1, lbl2, permOut)
        if ok == 1 {
          return 1
        } else {
          more := odomP(n1, n1, permOut)
          skip
        }
      }
      return 0
    }
  } else {
    return 0
  }
}

def rowIsoCheckSpec (w : ℕ) : Spec (ℕ × ConcreteRow × ConcreteRow) where
  pre := fun (a, R₁, R₂) args => ⨆ (r1Ptr : ℕ) (r2Ptr : ℕ) (scratch : ℕ) (permOut : ℕ),
    let rN := R₁.graph.n
    ⌜args = [a, r1Ptr, r2Ptr, scratch, permOut] ∧
      R₁.IsValid a ∧ R₂.IsValid a ∧
      r1Ptr + R₁.encode.length < 2 ^ w ∧
      r2Ptr + R₂.encode.length < 2 ^ w ∧
      scratch + rowIsoScratch a rN < 2 ^ w ∧
      permOut + rN < 2 ^ w ∧
      rN + 2 < 2 ^ w ∧ a + 2 < 2 ^ w ∧
      R₁.graph.m + 2 < 2 ^ w ∧ R₂.graph.m + 2 < 2 ^ w⌝ *
    Assn.list r1Ptr R₁.encode *
    Assn.list r2Ptr R₂.encode *
    Assn.block scratch (rowIsoScratch a rN) *
    Assn.block permOut rN
  post := fun (a, R₁, R₂) args res => ⨆ (r1Ptr : ℕ) (r2Ptr : ℕ) (scratch : ℕ) (permOut : ℕ) (perm : List ℕ),
    let rN := R₁.graph.n
    ⌜args = [a, r1Ptr, r2Ptr, scratch, permOut] ∧
      perm.length = rN ∧
      res = (if rowIsoCheck a R₁ R₂ then 1 else 0) ∧
      (res = 1 → isRowIsoPerm a R₁ R₂ perm = true)⌝ *
    Assn.list r1Ptr R₁.encode *
    Assn.list r2Ptr R₂.encode *
    Assn.block scratch (rowIsoScratch a rN) *
    Assn.list permOut perm

def rowIsoCheckCost (a : ℕ) (R₁ R₂ : ConcreteRow) : ℕ :=
  let rN := R₁.graph.n
  fillAdjMatCost R₁.graph + fillAdjMatCost R₂.graph +
  fillLabelOfNameCost a R₁ + fillLabelOfNameCost a R₂ +
  20 * rN + rN ^ rN * (isRowIsoPermCost a rN + gfOdomNextCost rN + 50) + 200

private lemma rowIsoScratch_split (a rN scratch : ℕ) :
    Assn.block scratch (rowIsoScratch a rN) =
      Assn.block scratch (rN * rN) *
      Assn.block (scratch + rN * rN) (rN * rN) *
      Assn.block (scratch + rN * rN + rN * rN) a *
      Assn.block (scratch + rN * rN + rN * rN + a) a := by
  unfold rowIsoScratch
  rw [Assn.block_add, Assn.block_add, Assn.block_add]
  simp only [Nat.add_assoc]

set_option maxHeartbeats 1200000 in
theorem rowIsoCheck_meets {w : ℕ} {prog : Program} {f fillP adjP lblP isoP odomP : ℕ}
    (hp : prog.procs[f]? = some (rowIsoCheckProg fillP adjP lblP isoP odomP))
    (hfill : Meets w prog fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hadj : Meets w prog adjP ((fillAdjMatSpec w).withCost fun G _ => fillAdjMatCost G))
    (hlbl : Meets w prog lblP ((fillLabelOfNameSpec w).withCost fun x _ => fillLabelOfNameCost x.1 x.2))
    (hiso : Meets w prog isoP ((isRowIsoPermSpec w).withCost fun x _ => isRowIsoPermCost x.1 x.2.1.graph.n))
    (hodom : Meets w prog odomP ((gfOdomNextSpec w).withCost fun x _ => gfOdomNextCost x.1)) :
    Meets w prog f ((rowIsoCheckSpec w).withCost fun x _ => rowIsoCheckCost x.1 x.2.1 x.2.2) := by
  sep_enter ⟨a, R₁, R₂⟩ with hR₁ hR₂ hr1W hr2W hscrW hpermW hrNW haW hm1W hm2W
  wr_set rN := R₁.graph.n
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hr1_enc : R₁.encode = R₁.graph.encode ++ encLists R₁.labels := rfl
  have hr2_enc : R₂.encode = R₂.graph.encode ++ encLists R₂.labels := rfl
  have hfl : ∀ es : List (ℕ × ℕ), (es.flatMap fun e => [e.1, e.2]).length = 2 * es.length := fun es => by
    induction es with | nil => rfl | cons e t ih => simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons, ih]; wr_omega
  have hg1_len : R₁.graph.encode.length = 2 + 2 * R₁.graph.m := by
    change (R₁.graph.n :: R₁.graph.m :: R₁.graph.edges.flatMap fun e => [e.1, e.2]).length = 2 + 2 * R₁.graph.edges.length
    simp only [List.length_cons, hfl]; wr_omega
  have hg2_len : R₂.graph.encode.length = 2 + 2 * R₂.graph.m := by
    change (R₂.graph.n :: R₂.graph.m :: R₂.graph.edges.flatMap fun e => [e.1, e.2]).length = 2 + 2 * R₂.graph.edges.length
    simp only [List.length_cons, hfl]; wr_omega
  have hr1_rejoin : Assn.list r1Ptr R₁.graph.encode *
      Assn.list (r1Ptr + R₁.graph.encode.length) (encLists R₁.labels) =
      Assn.list r1Ptr R₁.encode := by
    rw [← Assn.list_append, ← hr1_enc]
  have hr2_rejoin : Assn.list r2Ptr R₂.graph.encode *
      Assn.list (r2Ptr + R₂.graph.encode.length) (encLists R₂.labels) =
      Assn.list r2Ptr R₂.encode := by
    rw [← Assn.list_append, ← hr2_enc]
  sep_apply (congrArg (Assn.list r1Ptr) hr1_enc)
  sep_apply (Assn.list_append (a := r1Ptr) (l₁ := R₁.graph.encode) (l₂ := encLists R₁.labels))
  sep_apply (congrArg (Assn.list r2Ptr) hr2_enc)
  sep_apply (Assn.list_append (a := r2Ptr) (l₁ := R₂.graph.encode) (l₂ := encLists R₂.labels))
  have h10 : R₁.graph.encode[0]'(by simp [Graph.encode]) = R₁.graph.n := rfl
  have h20 : R₂.graph.encode[0]'(by simp [Graph.encode]) = R₂.graph.n := rfl
  sep_step -- n1 := mem[r1Ptr]
  sep_step -- n2 := mem[r2Ptr]
  sep_step -- if n1 == n2
  · have hn : R₁.graph.n = R₂.graph.n := by wr_omega
    sep_step -- if n1 == 0
    · have hrN0 : rN = 0 := by wr_omega
      have htrue : rowIsoCheck a R₁ R₂ = true := by
        unfold rowIsoCheck
        simp only [List.any_eq_true]
        refine ⟨[], ?_, ?_⟩
        · simp [allLists, show R₁.graph.n = 0 from hrN0]
        · unfold isRowIsoPerm isPermOf
          simp [show R₁.graph.n = 0 from hrN0, show R₂.graph.n = 0 from hn ▸ hrN0]
      have hiso0 : isRowIsoPerm a R₁ R₂ [] = true := by
        unfold isRowIsoPerm isPermOf
        simp [show R₁.graph.n = 0 from hrN0, show R₂.graph.n = 0 from hn ▸ hrN0]
      refine se_unpack_block (pre := [Assn.list r1Ptr R₁.graph.encode, Assn.list (r1Ptr + R₁.graph.encode.length) (encLists R₁.labels),
        Assn.list r2Ptr R₂.graph.encode, Assn.list (r2Ptr + R₂.graph.encode.length) (encLists R₂.labels),
        Assn.block scratch (rowIsoScratch a rN)]) (post := []) fun p0 hp0 => ?_
      have hp0_nil : p0 = [] := List.eq_nil_of_length_eq_zero (by wr_omega)
      subst hp0_nil
      sep_apply hr1_rejoin
      sep_apply hr2_rejoin
      sep_step -- return 1
      · have : 200 ≤ rowIsoCheckCost a R₁ R₂ := by unfold rowIsoCheckCost; dsimp only; wr_omega
        wr_omega
    · have hrN_pos : 1 ≤ rN := by wr_omega
      have hn_eq : R₂.graph.n = rN := hn.symm
      sep_apply (rowIsoScratch_split a rN scratch)
      refine se_unpack_block (pre := [Assn.list r1Ptr R₁.graph.encode, Assn.list (r1Ptr + R₁.graph.encode.length) (encLists R₁.labels),
        Assn.list r2Ptr R₂.graph.encode, Assn.list (r2Ptr + R₂.graph.encode.length) (encLists R₂.labels),
        Assn.block scratch (rN * rN), Assn.block (scratch + rN * rN) (rN * rN),
        Assn.block (scratch + rN * rN + rN * rN) a, Assn.block (scratch + rN * rN + rN * rN + a) a])
        (post := []) fun p0 hp0 => ?_
      sep_step -- m1
      sep_step -- m2
      have hn1_eq : n1 = rN := by rw [hn1]; rfl
      have hm1_eq : m1 = R₁.graph.m := by rw [hm1]; rfl
      have hm2_eq : m2 = R₂.graph.m := by rw [hm2]; rfl
      have hG1V : R₁.graph.IsValid := hR₁.1.1
      have hG2V : R₂.graph.IsValid := hR₂.1.1
      have hr1_len : R₁.encode.length = R₁.graph.encode.length + (encLists R₁.labels).length := by
        rw [hr1_enc, List.length_append]
      have hr2_len : R₂.encode.length = R₂.graph.encode.length + (encLists R₂.labels).length := by
        rw [hr2_enc, List.length_append]
      have hnn_eq : n1 * n1 = rN * rN := by rw [hn1_eq]
      have hn2sq : R₂.graph.n * R₂.graph.n = rN * rN := by dsimp only [rN]; rw [hn]
      have hscrW' : scratch + (rN * rN + rN * rN + a + a) < 2 ^ w := hscrW
      sep_step -- nn
      sep_step -- mat1
      sep_step -- mat2
      sep_step -- lbl1
      sep_step -- lbl2
      have hmat2_eq : mat2 = scratch + rN * rN := by wr_omega
      have hlbl1_eq : lbl1 = scratch + rN * rN + rN * rN := by wr_omega
      have hlbl2_eq : lbl1 + a = scratch + rN * rN + rN * rN + a := by wr_omega
      have hr1_off : r1Ptr + 2 + m1 + m1 = r1Ptr + R₁.graph.encode.length := by wr_omega
      have hr2_off : r2Ptr + 2 + m2 + m2 = r2Ptr + R₂.graph.encode.length := by wr_omega
      sep_step from R₁.graph -- adjP(r1Ptr, mat1)
      sep_apply (show Assn.block (scratch + rN * rN) (rN * rN) = Assn.block mat2 (R₂.graph.n * R₂.graph.n) by
        rw [hmat2_eq]; dsimp only [rN]; rw [hn])
      sep_step from R₂.graph -- adjP(r2Ptr, mat2)
      sep_apply (show Assn.list mat2 (flatAdjMat R₂.graph) = Assn.list (scratch + rN * rN) (flatAdjMat R₂.graph) by
        rw [hmat2_eq])
      sep_apply (show Assn.list (r1Ptr + R₁.graph.encode.length) (encLists R₁.labels) =
          Assn.list (r1Ptr + 2 + m1 + m1) (encLists R₁.labels) by rw [hr1_off])
      sep_apply (show Assn.block (scratch + rN * rN + rN * rN) a = Assn.block lbl1 a by rw [hlbl1_eq])
      sep_step from (a, R₁) -- lblP(a, ..., lbl1)
      sep_apply (show Assn.list (r1Ptr + 2 + m1 + m1) (encLists R₁.labels) =
          Assn.list (r1Ptr + R₁.graph.encode.length) (encLists R₁.labels) by rw [hr1_off])
      sep_apply (show Assn.list lbl1 (labelOfName a R₁) =
          Assn.list (scratch + rN * rN + rN * rN) (labelOfName a R₁) by rw [hlbl1_eq])
      sep_apply (show Assn.list (r2Ptr + R₂.graph.encode.length) (encLists R₂.labels) =
          Assn.list (r2Ptr + 2 + m2 + m2) (encLists R₂.labels) by rw [hr2_off])
      sep_apply (show Assn.block (scratch + rN * rN + rN * rN + a) a = Assn.block (lbl1 + a) a by rw [hlbl2_eq])
      sep_step from (a, R₂) -- lblP(a, ..., lbl2)
      sep_apply (show Assn.list (r2Ptr + 2 + m2 + m2) (encLists R₂.labels) =
          Assn.list (r2Ptr + R₂.graph.encode.length) (encLists R₂.labels) by rw [hr2_off])
      sep_apply (show Assn.list (lbl1 + a) (labelOfName a R₂) =
          Assn.list (scratch + rN * rN + rN * rN + a) (labelOfName a R₂) by rw [hlbl2_eq])
      sep_step from (p0, 0) -- fillP(permOut, n1, 0)
      have hall_len : (allLists rN rN).length = rN ^ rN := allLists_length rN rN
      have hall_pos : 0 < (allLists rN rN).length := by rw [hall_len]; exact Nat.pow_pos hrN_pos
      have hhead : (allLists rN rN).getD 0 [] = List.replicate rN 0 := by
        cases h : allLists rN rN with
        | nil => simp [h] at hall_pos
        | cons x xs =>
          have hh := allLists_head (len := rN) hrN_pos
          rw [h] at hh
          simpa using Option.some_injective _ hh
      sep_apply (show Assn.list permOut (List.replicate p0.length 0) =
          Assn.list permOut ((allLists rN rN).getD 0 []) by rw [hp0, hhead])
      sep_step -- more := 1
      sep_while
        (fun (st : ℕ × ℕ × ℕ) =>
          let more := st.1; let idx := st.2.1; let ok_ := st.2.2
          ⟨[a, r1Ptr, r2Ptr, scratch, permOut, rN, rN, R₁.graph.m, R₂.graph.m, rN * rN,
            scratch, scratch + rN * rN, scratch + rN * rN + rN * rN,
            scratch + rN * rN + rN * rN + a, 0, more, ok_],
           (more = 0 ∨ more = 1) ∧ idx < rN ^ rN ∧
             (more = 1 →
               ∀ j, j < idx → isRowIsoPerm a R₁ R₂ ((allLists rN rN).getD j []) = false) ∧
             (more = 0 → idx = rN ^ rN - 1 ∧
               ∀ j, j < rN ^ rN → isRowIsoPerm a R₁ R₂ ((allLists rN rN).getD j []) = false),
           (if more = 1 then (rN ^ rN - idx) * (isRowIsoPermCost a rN + gfOdomNextCost rN + 40) else 0) + 25,
           [Assn.list r1Ptr R₁.graph.encode, Assn.list (r1Ptr + R₁.graph.encode.length) (encLists R₁.labels),
            Assn.list r2Ptr R₂.graph.encode, Assn.list (r2Ptr + R₂.graph.encode.length) (encLists R₂.labels),
            Assn.list scratch (flatAdjMat R₁.graph),
            Assn.list (scratch + rN * rN) (flatAdjMat R₂.graph),
            Assn.list (scratch + rN * rN + rN * rN) (labelOfName a R₁),
            Assn.list (scratch + rN * rN + rN * rN + a) (labelOfName a R₂),
            Assn.list permOut ((allLists rN rN).getD idx [])]⟩)
        (fun st => if st.1 = 1 then rN ^ rN - st.2.1 else 0)
        from (1, 0, 0)
        with ⟨more, idx, ok_⟩
      · have hmore1 : more = 1 := by wr_omega
        have hidx_lt : idx < rN ^ rN := ‹idx < rN ^ rN›
        have hprev_false : ∀ j, j < idx → isRowIsoPerm a R₁ R₂ ((allLists rN rN).getD j []) = false :=
          ‹more = 1 → _› hmore1
        have hidx_len : idx < (allLists rN rN).length := by rw [hall_len]; exact hidx_lt
        wr_set curP := (allLists rN rN)[idx]'hidx_len
        have hcur_gd : (allLists rN rN).getD idx [] = curP := List.getD_eq_getElem _ _ hidx_len
        have hcur_mem : curP ∈ allLists rN rN := List.getElem_mem _
        have hcur_len : curP.length = rN := (mem_allLists_spec hcur_mem).1
        have hcur_lt : ∀ x ∈ curP, x < rN := (mem_allLists_spec hcur_mem).2
        sep_apply (congrArg (Assn.list permOut) hcur_gd)
        sep_step from (a, R₁, R₂, curP) -- ok := isoP(...)
        sep_step -- if ok == 1
        · have hiso_t : isRowIsoPerm a R₁ R₂ curP = true := by
            cases h : isRowIsoPerm a R₁ R₂ curP <;> simp_all
          have hchk_t : rowIsoCheck a R₁ R₂ = true := by
            unfold rowIsoCheck
            simp only [List.any_eq_true]
            exact ⟨curP, hcur_mem, hiso_t⟩
          sep_apply (show Assn.list scratch (flatAdjMat R₁.graph) *
              Assn.list (scratch + rN * rN) (flatAdjMat R₂.graph) *
              Assn.list (scratch + rN * rN + rN * rN) (labelOfName a R₁) *
              Assn.list (scratch + rN * rN + rN * rN + a) (labelOfName a R₂) ≤
              Assn.block scratch (rowIsoScratch a rN) by
            rw [rowIsoScratch_split]
            exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
              (Assn.list_le_block (flatAdjMat_length _))
              (Assn.list_le_block (by rw [flatAdjMat_length, ← hn])))
              (Assn.list_le_block (labelOfName_length a R₁)))
              (Assn.list_le_block (labelOfName_length a R₂)))
          sep_apply hr1_rejoin
          sep_apply hr2_rejoin
          sep_step -- return 1
          · simp only [hmore1, ↓reduceIte]
            have hge1 : 1 ≤ rN ^ rN - idx := by wr_omega
            have hmul : isRowIsoPermCost a R₁.graph.n + gfOdomNextCost R₁.graph.n + 40 ≤
                (rN ^ rN - idx) * (isRowIsoPermCost a rN + gfOdomNextCost rN + 40) := by
              have := Nat.mul_le_mul_right (isRowIsoPermCost a rN + gfOdomNextCost rN + 40) hge1
              simpa [rN] using this
            have hmulZ : (isRowIsoPermCost a R₁.graph.n : ℤ) + gfOdomNextCost R₁.graph.n + 40 ≤
                ↑((rN ^ rN - idx) * (isRowIsoPermCost a rN + gfOdomNextCost rN + 40)) := by
              exact_mod_cast hmul
            wr_omega
        · have hiso_f : isRowIsoPerm a R₁ R₂ curP = false := by
            cases h : isRowIsoPerm a R₁ R₂ curP <;> simp_all
          sep_step from (rN, rN, curP) -- more := odomP(n1, n1, permOut)
          have hod := odomNext_allLists hrN_pos idx hidx_len
          rcases ‹(more_1 = 1 ∧ ∃ nxt, odomNext rN rN curP = some nxt) ∨
              (more_1 = 0 ∧ odomNext rN rN curP = none)› with ⟨hmore_eq, nxt, hnxt⟩ | ⟨hmore_eq, hnone⟩
          · have hidx1 : idx + 1 < rN ^ rN := by
              rw [hod] at hnxt
              by_contra hge
              have : (allLists rN rN)[idx + 1]? = none := List.getElem?_eq_none (by rw [hall_len]; wr_omega)
              rw [this] at hnxt; simp at hnxt
            have hnxt_eq : (odomNext rN rN curP).getD curP = (allLists rN rN).getD (idx + 1) [] := by
              rw [hod, List.getElem?_eq_getElem (by rw [hall_len]; exact hidx1),
                List.getD_eq_getElem _ _ (by rw [hall_len]; exact hidx1)]; rfl
            sep_apply (congrArg (Assn.list permOut) hnxt_eq)
            sep_step -- skip
            · simp only [hmore1, hmore_eq, ↓reduceIte]
              have hsub : (rN ^ rN - idx) * (isRowIsoPermCost a rN + gfOdomNextCost rN + 40) =
                  (rN ^ rN - (idx + 1)) * (isRowIsoPermCost a rN + gfOdomNextCost rN + 40) +
                  (isRowIsoPermCost a R₁.graph.n + gfOdomNextCost rN + 40) := by
                have hs : rN ^ rN - idx = (rN ^ rN - (idx + 1)) + 1 := by wr_omega
                rw [hs, Nat.add_mul, Nat.one_mul]
              have hsubZ : (↑((rN ^ rN - idx) * (isRowIsoPermCost a rN + gfOdomNextCost rN + 40)) : ℤ) =
                  ↑((rN ^ rN - (idx + 1)) * (isRowIsoPermCost a rN + gfOdomNextCost rN + 40)) +
                  (↑(isRowIsoPermCost a R₁.graph.n) + ↑(gfOdomNextCost rN) + 40) := by
                rw [hsub, Nat.cast_add, Nat.cast_add, Nat.cast_add]; rfl
              wr_omega
            · simp only [hmore1, hmore_eq, ↓reduceIte]; wr_omega
            · intro _ j hj
              by_cases hje : j = idx
              · rw [hje, hcur_gd]; exact hiso_f
              · exact hprev_false j (by wr_omega)
          · have hidx_end : idx = rN ^ rN - 1 := by
              rw [hod] at hnone
              have := List.getElem?_eq_none_iff.mp hnone; wr_omega
            have hgd : (odomNext rN rN curP).getD curP = (allLists rN rN).getD idx [] := by
              rw [hnone, hcur_gd]; rfl
            sep_apply (congrArg (Assn.list permOut) hgd)
            sep_step -- skip
            · simp only [hmore1, hmore_eq, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]
              have hge1 : 1 ≤ rN ^ rN - idx := by wr_omega
              have hmul : isRowIsoPermCost a R₁.graph.n + gfOdomNextCost rN + 40 ≤
                  (rN ^ rN - idx) * (isRowIsoPermCost a rN + gfOdomNextCost rN + 40) := by
                have := Nat.mul_le_mul_right (isRowIsoPermCost a rN + gfOdomNextCost rN + 40) hge1
                simpa [rN] using this
              have hmulZ : (↑(isRowIsoPermCost a R₁.graph.n) : ℤ) + ↑(gfOdomNextCost rN) + 40 ≤
                  ↑((rN ^ rN - idx) * (isRowIsoPermCost a rN + gfOdomNextCost rN + 40)) := by
                exact_mod_cast hmul
              wr_omega
            · simp only [hmore1, hmore_eq, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]; wr_omega
            · intro _
              refine ⟨hidx_end, fun j hj => ?_⟩
              by_cases hje : j = idx
              · rw [hje, hcur_gd]; exact hiso_f
              · exact hprev_false j (by wr_omega)
      · have hmore0 : more = 0 := by wr_omega
        obtain ⟨hidx_end, hall_f⟩ := ‹more = 0 → _› hmore0
        have hchk_f : rowIsoCheck a R₁ R₂ = false := by
          unfold rowIsoCheck
          rw [Bool.eq_false_iff]; intro ht
          obtain ⟨p, hp_mem, hp_t⟩ := List.any_eq_true.mp ht
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp_mem
          have hfj := hall_f j (by rw [← hall_len]; exact hj)
          rw [List.getD_eq_getElem _ _ hj] at hfj
          rw [hfj] at hp_t; exact Bool.noConfusion hp_t
        have hidx_len : idx < (allLists rN rN).length := by rw [hall_len]; exact ‹idx < rN ^ rN›
        wr_set lastP := (allLists rN rN)[idx]'hidx_len
        have hlast_gd : (allLists rN rN).getD idx [] = lastP := List.getD_eq_getElem _ _ hidx_len
        have hlast_len : lastP.length = rN := (mem_allLists_spec (List.getElem_mem _)).1
        sep_apply (congrArg (Assn.list permOut) hlast_gd)
        sep_apply (show Assn.list scratch (flatAdjMat R₁.graph) *
            Assn.list (scratch + rN * rN) (flatAdjMat R₂.graph) *
            Assn.list (scratch + rN * rN + rN * rN) (labelOfName a R₁) *
            Assn.list (scratch + rN * rN + rN * rN + a) (labelOfName a R₂) ≤
            Assn.block scratch (rowIsoScratch a rN) by
          rw [rowIsoScratch_split]
          exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
            (Assn.list_le_block (flatAdjMat_length _))
            (Assn.list_le_block (by rw [flatAdjMat_length, ← hn])))
            (Assn.list_le_block (labelOfName_length a R₁)))
            (Assn.list_le_block (labelOfName_length a R₂)))
        sep_apply hr1_rejoin
        sep_apply hr2_rejoin
        sep_step -- return 0
      · unfold rowIsoCheckCost; dsimp only
        rw [hp0]; simp only [Nat.sub_zero, ↓reduceIte]
        have hmul : R₁.graph.n ^ R₁.graph.n * (isRowIsoPermCost a R₁.graph.n + gfOdomNextCost R₁.graph.n + 40) ≤
            R₁.graph.n ^ R₁.graph.n * (isRowIsoPermCost a R₁.graph.n + gfOdomNextCost R₁.graph.n + 50) :=
          Nat.mul_le_mul_left _ (by wr_omega)
        dsimp only [rN] at *
        wr_omega
  · have hne : R₁.graph.n ≠ R₂.graph.n := by wr_omega
    have hchk_f : rowIsoCheck a R₁ R₂ = false := by
      unfold rowIsoCheck isRowIsoPerm
      simp [hne]
    refine se_unpack_block (pre := [Assn.list r1Ptr R₁.graph.encode, Assn.list (r1Ptr + R₁.graph.encode.length) (encLists R₁.labels),
      Assn.list r2Ptr R₂.graph.encode, Assn.list (r2Ptr + R₂.graph.encode.length) (encLists R₂.labels),
      Assn.block scratch (rowIsoScratch a rN)]) (post := []) fun p0 hp0 => ?_
    sep_apply hr1_rejoin
    sep_apply hr2_rejoin
    sep_step -- return 0
    · have : 200 ≤ rowIsoCheckCost a R₁ R₂ := by unfold rowIsoCheckCost; dsimp only; wr_omega
      wr_omega

/-- Deterministic linkable module bundling `fillAdjMat`, `fillLabelOfName`, `isRowIsoPerm`, and
`rowIsoCheck` (depends externally on `"fill"` and `"gfOdomNext"`). -/
def rowIsoMod : Module String := ⟨[
  ("rm_fillAdjMat", fun idx => fillAdjMatProg (idx "fill")),
  ("rm_fillLabelOfName", fun idx => fillLabelOfNameProg (idx "fill")),
  ("rm_isRowIsoPerm", fun _ => isRowIsoPermProg),
  ("rm_rowIsoCheck", fun idx => rowIsoCheckProg (idx "fill") (idx "rm_fillAdjMat")
    (idx "rm_fillLabelOfName") (idx "rm_isRowIsoPerm") (idx "gfOdomNext"))
]⟩

theorem rowIsoMod_noRand : rowIsoMod.NoRand := by
  unfold rowIsoMod; wram_no_rand

end MinorDecomp
