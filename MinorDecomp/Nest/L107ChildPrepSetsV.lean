module

public import MinorDecomp.Nest.L107ChildPrepScan
public import MinorDecomp.Nest.Lemma108Contract
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# W2 Opening-Set Loop Builders (`L107ChildPrepSets`)

Verified deterministic Word-RAM loop helpers for `l107ChildBuildOpeningSets`:

1. `l107BuildHoleV`: builds `vList = l107ChildSetList nV A` and its exact inverse table
   `vInv = l107ChildInvTable nV vList`.
2. `l107BuildCtrV`: builds `V_ctr = setList nV A`.
3. `l107BuildHoleE`: builds `eList = l107ChildSetList G.m A` and its exact inverse table
   `eInv = l107ChildInvTable G.m eList`.
4. `l107BuildCtrE`: builds `E_ctr = setList G.m A` and its `0/1` mask `eCtrMask`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep
open scoped Classical

/-! ## 0. Small mask-prefix and `sideWords` helpers -/

@[expose] public noncomputable def l107MaskPref (N k : ℕ) (A : Set ℕ) : List ℕ :=
  List.ofFn fun i : Fin N => if i.1 < k ∧ i.1 ∈ A then 1 else 0

public lemma l107MaskPref_zero (N : ℕ) (A : Set ℕ) :
    l107MaskPref N 0 A = List.replicate N 0 := by
  apply List.ext_getElem (by simp [l107MaskPref])
  intro i _ _; simp [l107MaskPref]

public lemma l107MaskPref_length (N k : ℕ) (A : Set ℕ) : (l107MaskPref N k A).length = N := by
  simp [l107MaskPref]

public lemma l107MaskPref_succ {N k : ℕ} (hk : k < N) (A : Set ℕ) :
    (l107MaskPref N k A).set k (if k ∈ A then 1 else 0) = l107MaskPref N (k + 1) A := by
  apply List.ext_getElem (by simp [l107MaskPref])
  intro i h1 _
  have hi : i < N := by simpa [l107MaskPref] using h1
  by_cases hik : i = k
  · subst hik
    rw [List.getElem_set_self]
    simp only [l107MaskPref, List.getElem_ofFn]
    by_cases hA : i ∈ A <;> simp [hA]
  · rw [List.getElem_set_ne (Ne.symm hik)]
    simp only [l107MaskPref, List.getElem_ofFn]
    have hiff : (i < k ∧ i ∈ A) ↔ (i < k + 1 ∧ i ∈ A) :=
      ⟨fun ⟨h1, h2⟩ => ⟨by wr_omega, h2⟩, fun ⟨h1, h2⟩ => ⟨by wr_omega, h2⟩⟩
    by_cases h : i < k ∧ i ∈ A
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]

public lemma l107MaskPref_full_valid (N : ℕ) (A : Set ℕ) :
    L107RimMaskValid N A (l107MaskPref N N A) := by
  refine ⟨by simp [l107MaskPref], ?_, ?_⟩
  · intro i hi
    rw [l107MaskPref, List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]
    split_ifs <;> simp
  · intro i hi
    rw [l107MaskPref, List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]
    by_cases hA : i ∈ A <;> simp [hi, hA]

public lemma l107p_sideWords_getD_eq {k N : ℕ} {side : ℕ → Option (Fin k)} {o : Fin k}
    {v : ℕ} (hv : v < N) :
    (sideWords N side).getD v 0 = o.1 + 1 ↔ side v = some o := by
  rw [sideWords, List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_ofFn]
  cases h : side v with
  | none => simp
  | some o' =>
    simp only [Nat.add_right_cancel_iff, Option.some.injEq]
    exact ⟨fun heq => Fin.ext heq, congrArg Fin.val⟩

public lemma l107p_outCellV_bit {G : Graph} {n : ℕ} (B : BandSphere G n) (m : ℕ)
    {v : ℕ} (hv : v < G.n) :
    (B.l107OutCellVPref m B.cells.length).getD v 0 = 0 ∨
      (B.l107OutCellVPref m B.cells.length).getD v 0 = 1 := by
  rw [BandSphere.l107OutCellVPref, List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_ofFn]
  split_ifs <;> simp

public lemma l107p_list_extend_zero (p : ℕ) (xs : List ℕ) (rem : ℕ) (hrem : 0 < rem) :
    Assn.list p xs * Assn.free (p + xs.length) rem =
      Assn.list p (xs ++ [0]) * Assn.free (p + xs.length + 1) (rem - 1) := by
  have h1 : rem = 1 + (rem - 1) := by wr_omega
  conv_lhs => rw [h1, Assn.free_add']
  rw [show Assn.free (p + xs.length) 1 = Assn.list (p + xs.length) [0] from rfl,
    ← mul_assoc, ← Assn.list_append]

public lemma l107p_set_snoc_zero (xs : List ℕ) (v : ℕ) :
    (xs ++ [0]).set xs.length v = xs ++ [v] := by
  rw [List.set_append, ite_eq_right (by wr_omega), Nat.sub_self]; rfl

public lemma l107p_outCellE_bit {G : Graph} {n : ℕ} (B : BandSphere G n) (m : ℕ)
    {e : ℕ} (he : e < G.m) :
    (B.l107OutCellEPref m B.cells.length).getD e 0 = 0 ∨
      (B.l107OutCellEPref m B.cells.length).getD e 0 = 1 := by
  rw [BandSphere.l107OutCellEPref, List.getD_eq_getElem _ _ (by simp [he]), List.getElem_ofFn]
  split_ifs <;> simp

/-! ## 1. Constant-time predicate checks -/

@[expose] public section

/-- Check membership in `holeV` (or `holeE`) from `(r, c, z1, z2, sv, o1)`. -/
wram_def l107CheckHole (r, c, z1, z2, sv, o1) {
  keep := 0
  if r == 0 {
    if c == 1 {
      keep := 1
    }
  } else {
    if z1 == 0 {
      if z2 == 0 {
        if sv == o1 {
          keep := 1
        }
      }
    }
  }
  return keep
}

def l107CheckHoleCost : ℕ := 30

def l107CheckHoleSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (r, c, z1, z2, sv, o1) args =>
    ⌜args = [r, c, z1, z2, sv, o1] ∧ 1 < 2 ^ w ∧
      (r = 0 ∨ r = 1) ∧ (c = 0 ∨ c = 1) ∧ (z1 = 0 ∨ z1 = 1) ∧ (z2 = 0 ∨ z2 = 1) ∧
      sv < 2 ^ w ∧ o1 < 2 ^ w⌝
  post := fun (r, c, z1, z2, sv, o1) args ret =>
    ⌜args = [r, c, z1, z2, sv, o1] ∧
      ret = if (r = 0 ∧ c = 1) ∨ (r = 1 ∧ z1 = 0 ∧ z2 = 0 ∧ sv = o1) then 1 else 0⌝

/-- Check membership in `ctrV` (or `ctrE`) from `(r, z1, z2, sv, ov, rn, o1)`. -/
wram_def l107CheckCtr (r, z1, z2, sv, ov, rn, o1) {
  keep := 0
  if r == 1 {
    if z1 == 0 {
      if z2 == 0 {
        if sv == o1 {
          if ov == 0 {
            keep := 1
          }
          if rn == 1 {
            keep := 1
          }
        }
      }
    }
  }
  return keep
}

def l107CheckCtrCost : ℕ := 40

def l107CheckCtrSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (r, z1, z2, sv, ov, rn, o1) args =>
    ⌜args = [r, z1, z2, sv, ov, rn, o1] ∧ 1 < 2 ^ w ∧
      (r = 0 ∨ r = 1) ∧ (z1 = 0 ∨ z1 = 1) ∧ (z2 = 0 ∨ z2 = 1) ∧
      (ov = 0 ∨ ov = 1) ∧ (rn = 0 ∨ rn = 1) ∧ sv < 2 ^ w ∧ o1 < 2 ^ w⌝
  post := fun (r, z1, z2, sv, ov, rn, o1) args ret =>
    ⌜args = [r, z1, z2, sv, ov, rn, o1] ∧
      ret = if r = 1 ∧ z1 = 0 ∧ z2 = 0 ∧ sv = o1 ∧ (ov = 0 ∨ rn = 1) then 1 else 0⌝

end

public theorem l107CheckHole_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l107CheckHole) :
    Meets w p f ((l107CheckHoleSpec w).withCost fun _ _ => l107CheckHoleCost) := by
  sep_enter ⟨r, c, z1, z2, sv, o1⟩ with hw1 hr hc hz1 hz2 hsv ho1
  dsimp only [l107CheckHoleCost, l107CheckHoleSpec, Spec.withCost] at *
  sep_step; sep_step
  · sep_step
    · rw [ite_eq_left (Or.inl ⟨hcond, hcond_1⟩)]; sep_run
    · rw [ite_eq_right (by rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> wr_omega)]; sep_run
  · have hr1 : r = 1 := by wr_omega
    sep_step
    · sep_step
      · sep_step
        · rw [ite_eq_left (Or.inr ⟨hr1, hcond_1, hcond_2, hcond_3⟩)]; sep_run
        · rw [ite_eq_right (by rintro (⟨h0, _⟩ | ⟨_, _, _, hs⟩) <;> wr_omega)]; sep_run
      · rw [ite_eq_right (by rintro (⟨h0, _⟩ | ⟨_, _, hz, _⟩) <;> wr_omega)]; sep_run
    · rw [ite_eq_right (by rintro (⟨h0, _⟩ | ⟨_, hz, _⟩) <;> wr_omega)]; sep_run

public theorem l107CheckCtr_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l107CheckCtr) :
    Meets w p f ((l107CheckCtrSpec w).withCost fun _ _ => l107CheckCtrCost) := by
  sep_enter ⟨r, z1, z2, sv, ov, rn, o1⟩ with hw1 hr hz1 hz2 hov hrn hsv ho1
  dsimp only [l107CheckCtrCost, l107CheckCtrSpec, Spec.withCost] at *
  sep_step; sep_step
  · sep_step
    · sep_step
      · sep_step
        · sep_step; sep_step
          · rw [ite_eq_left ⟨hcond, hcond_1, hcond_2, hcond_3, Or.inl hcond_4⟩]
            sep_step; sep_step; sep_step
            · sep_step
            · sep_step; sep_step
          · sep_step; sep_step
            · rw [ite_eq_left ⟨hcond, hcond_1, hcond_2, hcond_3, Or.inr hcond_5⟩]; sep_run
            · rw [ite_eq_right (by intro h; rcases h.2.2.2.2 with h1 | h2 <;> wr_omega)]; sep_run
        · rw [ite_eq_right (by intro h; exact hcond_3 h.2.2.2.1)]; sep_run
      · rw [ite_eq_right (by intro h; exact hcond_2 h.2.2.1)]; sep_run
    · rw [ite_eq_right (by intro h; exact hcond_1 h.2.1)]; sep_run
  · rw [ite_eq_right (by intro h; exact hcond h.1)]; sep_run

/-! ## 2. `l107BuildHoleV` -/

@[expose] public section

/-- Build `vList = l107ChildSetList nV A` and its exact inverse table `vInv` for a hole-vertex set.
-/
wram_def l107BuildHoleV (checkHoleP fixupP : ℕ) (nV, o1, regVP, coreVP, z2P, sideP, vListP, vInvP) {
  len := 0
  for v in 0 .. nV {
    r := mem[regVP + v]
    c := mem[coreVP + v]
    z := mem[z2P + v]
    sv := mem[sideP + v]
    keep := checkHoleP(r, c, z, z, sv, o1)
    if keep == 1 {
      mem[vListP + len] := v
      len := len + 1
      mem[vInvP + v] := len
    }
  }
  tmp := fixupP(vInvP, nV, len)
  return len
}

def l107BuildHoleVCost (nV : ℕ) : ℕ := 160 * nV + 100

structure L107HoleVInput where
  nV : ℕ
  o1 : ℕ
  regV : List ℕ
  coreV : List ℕ
  z2 : List ℕ
  side : List ℕ
  A : Set ℕ

def l107BuildHoleVSpec (w : ℕ) : Spec L107HoleVInput where
  pre := fun s args => ⨆ (pReg : ℕ) (pCore : ℕ) (pZ2 : ℕ) (pSide : ℕ) (pList : ℕ) (pInv : ℕ),
    ⌜args = [s.nV, s.o1, pReg, pCore, pZ2, pSide, pList, pInv] ∧ 4 < 2 ^ w ∧
      s.o1 < 2 ^ w ∧
      s.regV.length = s.nV ∧ (∀ v < s.nV, s.regV.getD v 0 = 0 ∨ s.regV.getD v 0 = 1) ∧
      s.coreV.length = s.nV ∧ (∀ v < s.nV, s.coreV.getD v 0 = 0 ∨ s.coreV.getD v 0 = 1) ∧
      s.z2.length = s.nV ∧ (∀ v < s.nV, s.z2.getD v 0 = 0 ∨ s.z2.getD v 0 = 1) ∧
      s.side.length = s.nV ∧
      (∀ v < s.nV, v ∈ s.A ↔
        (s.regV.getD v 0 = 0 ∧ s.coreV.getD v 0 = 1) ∨
        (s.regV.getD v 0 = 1 ∧ s.z2.getD v 0 = 0 ∧ s.side.getD v 0 = s.o1)) ∧
      pReg + s.nV < 2 ^ w ∧ pCore + s.nV < 2 ^ w ∧ pZ2 + s.nV < 2 ^ w ∧
      pSide + s.nV < 2 ^ w ∧ pList + s.nV < 2 ^ w ∧ pInv + s.nV < 2 ^ w⌝ *
    Assn.list pReg s.regV * Assn.list pCore s.coreV * Assn.list pZ2 s.z2 *
    Assn.list pSide s.side * Assn.free pList s.nV * Assn.free pInv s.nV
  post := fun s args ret =>
    let xs := l107ChildSetList s.nV s.A
    ⨆ (pReg : ℕ) (pCore : ℕ) (pZ2 : ℕ) (pSide : ℕ) (pList : ℕ) (pInv : ℕ),
      ⌜args = [s.nV, s.o1, pReg, pCore, pZ2, pSide, pList, pInv] ∧ ret = xs.length⌝ *
      Assn.list pReg s.regV * Assn.list pCore s.coreV * Assn.list pZ2 s.z2 *
      Assn.list pSide s.side *
      Assn.list pList xs * Assn.free (pList + xs.length) (s.nV - xs.length) *
      Assn.list pInv (l107ChildInvTable s.nV xs)

end

public theorem l107BuildHoleV_meets {w : ℕ} {p : Program} {f checkHoleP fixupP : ℕ}
    (hp : p.procs[f]? = some (l107BuildHoleV checkHoleP fixupP))
    (hChk : Meets w p checkHoleP ((l107CheckHoleSpec w).withCost fun _ _ => l107CheckHoleCost))
    (hFix : Meets w p fixupP ((l107FixupInvSpec w).withCost fun s _ => l107FixupInvCost s.1.length)) :
    Meets w p f ((l107BuildHoleVSpec w).withCost fun s _ => l107BuildHoleVCost s.nV) := by
  sep_enter s with hw4 ho1 hregL hregB hcoreL hcoreB hz2L hz2B hsideL hAiff
    hpReg hpCore hpZ2 hpSide hpList hpInv
  rcases s with ⟨nV, o1, regV, coreV, z2, side, A⟩
  dsimp only [l107BuildHoleVCost] at *
  sep_step
  have hinitL : Assn.free pList nV =
      Assn.list pList (l107FilterPref 0 A) * Assn.free (pList + (l107FilterPref 0 A).length) (nV - (l107FilterPref 0 A).length) := by
    simp [l107FilterPref_zero]
  have hinitI : Assn.free pInv nV = Assn.list pInv (l107InvPlusPref nV 0 A) := by
    rw [l107InvPlusPref_zero]; rfl
  sep_apply hinitL; sep_apply hinitI
  sep_for (fun v (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[nV, o1, pReg, pCore, pZ2, pSide, pList, pInv, (l107FilterPref v A).length, v,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2, 0],
     v ≤ nV,
     90 * (nV - v) + 55 * nV + 60,
     [Assn.list pReg regV, Assn.list pCore coreV, Assn.list pZ2 z2, Assn.list pSide side,
      Assn.list pList (l107FilterPref v A),
      Assn.free (pList + (l107FilterPref v A).length) (nV - (l107FilterPref v A).length),
      Assn.list pInv (l107InvPlusPref nV v A)]⟩) with st
  · have hv : v < nV := by wr_omega
    have hflen := l107FilterPref_length_le v A
    have hinvL := l107InvPlusPref_length nV v A
    have hrb := hregB v hv; have hcb := hcoreB v hv; have hzb := hz2B v hv; have hvA_iff := hAiff v hv
    rw [List.getD_eq_getElem regV 0 (by wr_omega)] at hrb hvA_iff
    rw [List.getD_eq_getElem coreV 0 (by wr_omega)] at hcb hvA_iff
    rw [List.getD_eq_getElem z2 0 (by wr_omega)] at hzb hvA_iff
    rw [List.getD_eq_getElem side 0 (by wr_omega)] at hvA_iff
    sep_step; sep_step; sep_step; sep_step
    sep_step from ((regV[v]'(by wr_omega), coreV[v]'(by wr_omega), z2[v]'(by wr_omega), z2[v]'(by wr_omega),
      side[v]'(by wr_omega), o1) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    (try subst keep)
    dsimp only [l107CheckHoleCost]
    sep_step
    · have hvA : v ∈ A := hvA_iff.mpr (by
        split_ifs at hcond with h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2, _, h4⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2, h4⟩)
      have hrem : 0 < nV - (l107FilterPref v A).length := by wr_omega
      sep_apply (l107p_list_extend_zero pList (l107FilterPref v A) (nV - (l107FilterPref v A).length) hrem)
      sep_step; sep_step; (try subst len)
      rw [l107p_set_snoc_zero, ← l107FilterPref_succ_pos hvA]
      have hlen_next : (l107FilterPref (v + 1) A).length = (l107FilterPref v A).length + 1 := by
        rw [l107FilterPref_succ_pos hvA]; simp
      rw [show pList + (l107FilterPref v A).length + 1 = pList + (l107FilterPref (v + 1) A).length by wr_omega,
        show nV - (l107FilterPref v A).length - 1 = nV - (l107FilterPref (v + 1) A).length by wr_omega]
      sep_step
      exact l107InvPlusPref_succ_pos hv hvA
    · have hvNotA : v ∉ A := by
        intro h; split_ifs at hcond with hc
        · exact hcond rfl
        · rcases hvA_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
          · exact hc (Or.inl ⟨h1, h2⟩)
          · exact hc (Or.inr ⟨h1, h2, h2, h3⟩)
      rw [← l107FilterPref_succ_neg hvNotA, l107InvPlusPref_succ_neg hvNotA]
      sep_step
  · have hflen := l107FilterPref_length_le nV A
    have hinvL := l107InvPlusPref_length nV nV A
    rw [l107FilterPref_full] at hflen ⊢
    sep_step from ((l107InvPlusPref nV nV A, (l107ChildSetList nV A).length) : List ℕ × ℕ)
    rw [l107InvTable_fixup nV A]
    dsimp only [l107FixupInvCost]
    sep_step

/-! ## 3. `l107BuildCtrV` -/

@[expose] public section

/-- Build `V_ctr = setList nV A` for the center-vertex set of opening `o`. -/
wram_def l107BuildCtrV (checkCtrP : ℕ) (nV, o1, regVP, z2P, sideP, outCellVP, rimNP, vCtrP) {
  len := 0
  for v in 0 .. nV {
    r := mem[regVP + v]
    z := mem[z2P + v]
    sv := mem[sideP + v]
    ov := mem[outCellVP + v]
    rn := mem[rimNP + v]
    keep := checkCtrP(r, z, z, sv, ov, rn, o1)
    if keep == 1 {
      mem[vCtrP + len] := v
      len := len + 1
    }
  }
  return len
}

def l107BuildCtrVCost (nV : ℕ) : ℕ := 115 * nV + 60

structure L107CtrVInput where
  nV : ℕ
  o1 : ℕ
  regV : List ℕ
  z2 : List ℕ
  side : List ℕ
  outCellV : List ℕ
  rimN : List ℕ
  A : Set ℕ

def l107BuildCtrVSpec (w : ℕ) : Spec L107CtrVInput where
  pre := fun s args => ⨆ (pReg : ℕ) (pZ2 : ℕ) (pSide : ℕ) (pOutV : ℕ) (pRimN : ℕ) (pCtr : ℕ),
    ⌜args = [s.nV, s.o1, pReg, pZ2, pSide, pOutV, pRimN, pCtr] ∧ 4 < 2 ^ w ∧
      s.o1 < 2 ^ w ∧
      s.regV.length = s.nV ∧ (∀ v < s.nV, s.regV.getD v 0 = 0 ∨ s.regV.getD v 0 = 1) ∧
      s.z2.length = s.nV ∧ (∀ v < s.nV, s.z2.getD v 0 = 0 ∨ s.z2.getD v 0 = 1) ∧
      s.side.length = s.nV ∧
      s.outCellV.length = s.nV ∧ (∀ v < s.nV, s.outCellV.getD v 0 = 0 ∨ s.outCellV.getD v 0 = 1) ∧
      s.rimN.length = s.nV ∧ (∀ v < s.nV, s.rimN.getD v 0 = 0 ∨ s.rimN.getD v 0 = 1) ∧
      (∀ v < s.nV, v ∈ s.A ↔
        s.regV.getD v 0 = 1 ∧ s.z2.getD v 0 = 0 ∧ s.side.getD v 0 = s.o1 ∧
        (s.outCellV.getD v 0 = 0 ∨ s.rimN.getD v 0 = 1)) ∧
      pReg + s.nV < 2 ^ w ∧ pZ2 + s.nV < 2 ^ w ∧ pSide + s.nV < 2 ^ w ∧
      pOutV + s.nV < 2 ^ w ∧ pRimN + s.nV < 2 ^ w ∧ pCtr + s.nV < 2 ^ w⌝ *
    Assn.list pReg s.regV * Assn.list pZ2 s.z2 * Assn.list pSide s.side *
    Assn.list pOutV s.outCellV * Assn.list pRimN s.rimN * Assn.free pCtr s.nV
  post := fun s args ret =>
    let xs := setList s.nV s.A
    ⨆ (pReg : ℕ) (pZ2 : ℕ) (pSide : ℕ) (pOutV : ℕ) (pRimN : ℕ) (pCtr : ℕ),
      ⌜args = [s.nV, s.o1, pReg, pZ2, pSide, pOutV, pRimN, pCtr] ∧ ret = xs.length⌝ *
      Assn.list pReg s.regV * Assn.list pZ2 s.z2 * Assn.list pSide s.side *
      Assn.list pOutV s.outCellV * Assn.list pRimN s.rimN *
      Assn.list pCtr xs * Assn.free (pCtr + xs.length) (s.nV - xs.length)

end

public theorem l107BuildCtrV_meets {w : ℕ} {p : Program} {f checkCtrP : ℕ}
    (hp : p.procs[f]? = some (l107BuildCtrV checkCtrP))
    (hChk : Meets w p checkCtrP ((l107CheckCtrSpec w).withCost fun _ _ => l107CheckCtrCost)) :
    Meets w p f ((l107BuildCtrVSpec w).withCost fun s _ => l107BuildCtrVCost s.nV) := by
  sep_enter s with hw4 ho1 hregL hregB hz2L hz2B hsideL houtL houtB hrimL hrimB hAiff
    hpReg hpZ2 hpSide hpOutV hpRimN hpCtr
  rcases s with ⟨nV, o1, regV, z2, side, outCellV, rimN, A⟩
  dsimp only [l107BuildCtrVCost] at *
  sep_step
  have hinitC : Assn.free pCtr nV =
      Assn.list pCtr (l107FilterPref 0 A) * Assn.free (pCtr + (l107FilterPref 0 A).length) (nV - (l107FilterPref 0 A).length) := by
    simp [l107FilterPref_zero]
  sep_apply hinitC
  sep_for (fun v (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[nV, o1, pReg, pZ2, pSide, pOutV, pRimN, pCtr, (l107FilterPref v A).length, v,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2],
     v ≤ nV,
     100 * (nV - v) + 25,
     [Assn.list pReg regV, Assn.list pZ2 z2, Assn.list pSide side,
      Assn.list pOutV outCellV, Assn.list pRimN rimN,
      Assn.list pCtr (l107FilterPref v A),
      Assn.free (pCtr + (l107FilterPref v A).length) (nV - (l107FilterPref v A).length)]⟩) with st
  · have hv : v < nV := by wr_omega
    have hflen := l107FilterPref_length_le v A
    have hrb := hregB v hv; have hzb := hz2B v hv; have hob := houtB v hv
    have hrnb := hrimB v hv; have hvA_iff := hAiff v hv
    rw [List.getD_eq_getElem regV 0 (by wr_omega)] at hrb hvA_iff
    rw [List.getD_eq_getElem z2 0 (by wr_omega)] at hzb hvA_iff
    rw [List.getD_eq_getElem side 0 (by wr_omega)] at hvA_iff
    rw [List.getD_eq_getElem outCellV 0 (by wr_omega)] at hob hvA_iff
    rw [List.getD_eq_getElem rimN 0 (by wr_omega)] at hrnb hvA_iff
    sep_step; sep_step; sep_step; sep_step; sep_step
    sep_step from ((regV[v]'(by wr_omega), z2[v]'(by wr_omega), z2[v]'(by wr_omega),
      side[v]'(by wr_omega), outCellV[v]'(by wr_omega), rimN[v]'(by wr_omega), o1) :
      ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    (try subst keep)
    dsimp only [l107CheckCtrCost]
    sep_step
    · have hvA : v ∈ A := hvA_iff.mpr (by
        split_ifs at hcond with h
        exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩)
      have hrem : 0 < nV - (l107FilterPref v A).length := by wr_omega
      sep_apply (l107p_list_extend_zero pCtr (l107FilterPref v A) (nV - (l107FilterPref v A).length) hrem)
      sep_step
      rw [l107p_set_snoc_zero, ← l107FilterPref_succ_pos hvA]
      have hlen_next : (l107FilterPref (v + 1) A).length = (l107FilterPref v A).length + 1 := by
        rw [l107FilterPref_succ_pos hvA]; simp
      rw [show pCtr + (l107FilterPref v A).length + 1 = pCtr + (l107FilterPref (v + 1) A).length by wr_omega,
        show nV - (l107FilterPref v A).length - 1 = nV - (l107FilterPref (v + 1) A).length by wr_omega]
      sep_step
    · have hvNotA : v ∉ A := by
        intro h; split_ifs at hcond with hc
        · exact hcond rfl
        · have ⟨h1, h2, h3, h4⟩ := hvA_iff.mp h
          exact hc ⟨h1, h2, h2, h3, h4⟩
      rw [← l107FilterPref_succ_neg hvNotA]
      sep_step
  · rw [l107FilterPref_full, l107ChildSetList_eq_setList]
    sep_step


end MinorDecomp
