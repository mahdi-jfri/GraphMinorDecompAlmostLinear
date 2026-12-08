module

public import MinorDecomp.Dyn.WramLeanShallowMath

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Rake-and-Compress Marking & Compaction Invariants (`[BH98, Lemma 2.2]`)

Proves the exact combinatorial properties of `rcRakeStep`, `rcCompressStep`, and `rcCompactStep`
(`WramShallowTD.lean`, `WramShallowBuild.lean`) on a flat active binary cluster tree `RcActiveTree`:
* Every node in `actSet` receives a well-defined role in `{0, 1, 2, 3, 4}` (and `0` outside `actSet`);
* Role-2 parents injectively match role-1 leaf children (one per parent with a leaf child);
* Role-3 parents injectively match role-4 unique children (maximal matching on untouched `deg1` edges);
* By `rc_six_mul_elim_ge`, `6 * (elimCount) ≥ alive + 1`;
* `rcCompactStep` keeps exactly `{x ∈ actSet | role[x] ∈ {0, 2, 3}}` (with `Nodup`), resets `role`
  to all-`0` and `partner` to all-`m`, and satisfies `alive' + elimCount = alive`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical

section ActiveTree

/-- Flat binary-tree representation on a subset `actSet ⊆ Finset.range m` stored in arrays
`(cPar, cLeft, cRight)` of length `m` with sentinel `m`. -/
structure RcActiveTree (m : ℕ) (actSet : Finset ℕ) (cPar cLeft cRight : List ℕ) : Prop where
  lenP : cPar.length = m
  lenL : cLeft.length = m
  lenR : cRight.length = m
  sub_m : ∀ x ∈ actSet, x < m
  nonempty : actSet.Nonempty
  bounds : ∀ x < m, cPar.getD x m ≤ m ∧ cLeft.getD x m ≤ m ∧ cRight.getD x m ≤ m
  distinct_ch : ∀ x ∈ actSet, cLeft.getD x m < m → cLeft.getD x m ≠ cRight.getD x m
  par_mem : ∀ x ∈ actSet, cPar.getD x m < m → cPar.getD x m ∈ actSet
  left_mem : ∀ x ∈ actSet, cLeft.getD x m < m → cLeft.getD x m ∈ actSet
  right_mem : ∀ x ∈ actSet, cRight.getD x m < m → cRight.getD x m ∈ actSet
  par_iff_ch : ∀ u ∈ actSet, ∀ v ∈ actSet,
    cPar.getD v m = u ↔ cLeft.getD u m = v ∨ cRight.getD u m = v
  root_unique : ∃ r ∈ actSet,
    (∀ x ∈ actSet, cPar.getD x m = m ↔ x = r) ∧
    ∀ x ∈ actSet, ∃ d : ℕ, (fun o : Option ℕ =>
      o.bind fun y => if cPar.getD y m < m then some (cPar.getD y m) else none)^[d] (some x) = some r

namespace RcActiveTree

variable {m : ℕ} {actSet : Finset ℕ} {cPar cLeft cRight : List ℕ}

/-- Build a `RootedTree {x : ℕ // x ∈ actSet}` from `RcActiveTree`. -/
noncomputable def toRootedTree (hT : RcActiveTree m actSet cPar cLeft cRight) :
    RootedTree {x : ℕ // x ∈ actSet} where
  root := ⟨hT.root_unique.choose, hT.root_unique.choose_spec.1⟩
  parent := fun u =>
    if h : cPar.getD u.1 m < m then some ⟨cPar.getD u.1 m, hT.par_mem u.1 u.2 h⟩ else none
  parent_root := by
    have hr := hT.root_unique.choose_spec
    have hpm : cPar.getD hT.root_unique.choose m = m := (hr.2.1 _ hr.1).mpr rfl
    simp only [hpm, lt_self_iff_false, ↓reduceDIte]
  reaches_root := by
    intro u
    have hr := hT.root_unique.choose_spec
    obtain ⟨d, hd⟩ := hr.2.2 u.1 u.2
    refine ⟨d, ?_⟩
    wr_set fSub : Option {x : ℕ // x ∈ actSet} → Option {x : ℕ // x ∈ actSet} :=
      parentStep (fun v : {x : ℕ // x ∈ actSet} =>
        if h : cPar.getD v.1 m < m then some ⟨cPar.getD v.1 m, hT.par_mem v.1 v.2 h⟩ else none)
    wr_set fNat : Option ℕ → Option ℕ :=
      fun o => o.bind fun y => if cPar.getD y m < m then some (cPar.getD y m) else none
    have hmap : ∀ k (o : Option {x : ℕ // x ∈ actSet}),
        (fSub^[k] o).map Subtype.val = fNat^[k] (o.map Subtype.val) := by
      intro k
      induction k with
      | zero => intro o; rfl
      | succ k ih =>
        intro o
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
        cases o with
        | none => rfl
        | some v =>
          simp only [fSub, fNat, parentStep, Option.map_some, Option.bind_some]
          split_ifs <;> rfl
    have h1 := hmap d (some u)
    simp only [Option.map_some] at h1
    rw [hd] at h1
    cases hres : fSub^[d] (some u) with
    | none => rw [hres] at h1; cases h1
    | some w =>
      rw [hres, Option.map_some] at h1
      exact congrArg some (Subtype.ext (Option.some.inj h1))

lemma toRootedTree_mem_children_iff (hT : RcActiveTree m actSet cPar cLeft cRight)
    (u v : {x : ℕ // x ∈ actSet}) :
    v ∈ hT.toRootedTree.children u ↔ cLeft.getD u.1 m = v.1 ∨ cRight.getD u.1 m = v.1 := by
  rw [RootedTree.mem_children_iff]
  dsimp only [toRootedTree]
  constructor
  · intro h
    by_cases hlt : cPar.getD v.1 m < m
    · rw [dif_pos hlt] at h
      have heq : cPar.getD v.1 m = u.1 := congrArg Subtype.val (Option.some.inj h)
      exact (hT.par_iff_ch u.1 u.2 v.1 v.2).mp heq
    · rw [dif_neg hlt] at h; cases h
  · intro hch
    have hpar : cPar.getD v.1 m = u.1 := (hT.par_iff_ch u.1 u.2 v.1 v.2).mpr hch
    have hlt : cPar.getD v.1 m < m := by rw [hpar]; exact hT.sub_m u.1 u.2
    simp only [hlt, ↓reduceDIte]
    exact congrArg some (Subtype.ext hpar)

lemma toRootedTree_isBinary (hT : RcActiveTree m actSet cPar cLeft cRight) :
    hT.toRootedTree.IsBinary := by
  intro u
  wr_set S : Finset {x : ℕ // x ∈ actSet} :=
    (if hl : cLeft.getD u.1 m < m then {⟨cLeft.getD u.1 m, hT.left_mem u.1 u.2 hl⟩} else ∅) ∪
    (if hr : cRight.getD u.1 m < m then {⟨cRight.getD u.1 m, hT.right_mem u.1 u.2 hr⟩} else ∅)
  have hsub : hT.toRootedTree.children u ⊆ S := by
    intro v hv
    rcases (hT.toRootedTree_mem_children_iff u v).mp hv with hl | hr
    · apply Finset.mem_union_left
      have hlt : cLeft.getD u.1 m < m := by rw [hl]; exact hT.sub_m v.1 v.2
      simp only [hlt, ↓reduceDIte, Finset.mem_singleton]
      exact Subtype.ext hl.symm
    · apply Finset.mem_union_right
      have hlt : cRight.getD u.1 m < m := by rw [hr]; exact hT.sub_m v.1 v.2
      simp only [hlt, ↓reduceDIte, Finset.mem_singleton]
      exact Subtype.ext hr.symm
  calc (hT.toRootedTree.children u).card ≤ S.card := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 1 + 1 := by
      apply Nat.add_le_add
      · split_ifs <;> simp
      · split_ifs <;> simp
    _ = 2 := rfl

lemma toRootedTree_leaf_iff (hT : RcActiveTree m actSet cPar cLeft cRight)
    (u : {x : ℕ // x ∈ actSet}) :
    (hT.toRootedTree.children u).card = 0 ↔ cLeft.getD u.1 m = m ∧ cRight.getD u.1 m = m := by
  have hb := hT.bounds u.1 (hT.sub_m u.1 u.2)
  constructor
  · intro hc
    have hempty : hT.toRootedTree.children u = ∅ := Finset.card_eq_zero.mp hc
    constructor
    · by_contra hne
      have hlt : cLeft.getD u.1 m < m := by wr_omega
      have hmem : (⟨cLeft.getD u.1 m, hT.left_mem u.1 u.2 hlt⟩ : {x // x ∈ actSet}) ∈
          hT.toRootedTree.children u := (hT.toRootedTree_mem_children_iff _ _).mpr (Or.inl rfl)
      rw [hempty] at hmem; exact Finset.notMem_empty _ hmem
    · by_contra hne
      have hlt : cRight.getD u.1 m < m := by wr_omega
      have hmem : (⟨cRight.getD u.1 m, hT.right_mem u.1 u.2 hlt⟩ : {x // x ∈ actSet}) ∈
          hT.toRootedTree.children u := (hT.toRootedTree_mem_children_iff _ _).mpr (Or.inr rfl)
      rw [hempty] at hmem; exact Finset.notMem_empty _ hmem
  · rintro ⟨hl, hr⟩
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    rcases (hT.toRootedTree_mem_children_iff u v).mp hv with h1 | h2
    · have := hT.sub_m v.1 v.2; wr_omega
    · have := hT.sub_m v.1 v.2; wr_omega

lemma toRootedTree_uniqueChild_iff (hT : RcActiveTree m actSet cPar cLeft cRight)
    (u v : {x : ℕ // x ∈ actSet}) :
    hT.toRootedTree.children u = {v} ↔
      rcUniqueChildVal (cLeft.getD u.1 m) (cRight.getD u.1 m) m = v.1 := by
  have hb := hT.bounds u.1 (hT.sub_m u.1 u.2)
  have hv_lt : v.1 < m := hT.sub_m v.1 v.2
  unfold rcUniqueChildVal
  constructor
  · intro hch
    have hv_mem : v ∈ hT.toRootedTree.children u := by rw [hch]; exact Finset.mem_singleton_self v
    rcases (hT.toRootedTree_mem_children_iff u v).mp hv_mem with hl | hr
    · have hlt : cLeft.getD u.1 m < m := by wr_omega
      have hr_m : cRight.getD u.1 m = m := by
        by_contra hne
        have hr_lt : cRight.getD u.1 m < m := by wr_omega
        have hw : (⟨cRight.getD u.1 m, hT.right_mem u.1 u.2 hr_lt⟩ : {x // x ∈ actSet}) ∈
            hT.toRootedTree.children u := (hT.toRootedTree_mem_children_iff _ _).mpr (Or.inr rfl)
        rw [hch, Finset.mem_singleton] at hw
        have heq : cRight.getD u.1 m = v.1 := congrArg Subtype.val hw
        exact hT.distinct_ch u.1 u.2 hlt (by wr_omega)
      rw [if_pos ⟨hlt, hr_m⟩, hl]
    · have hlt : cRight.getD u.1 m < m := by wr_omega
      have hl_m : cLeft.getD u.1 m = m := by
        by_contra hne
        have hl_lt : cLeft.getD u.1 m < m := by wr_omega
        have hw : (⟨cLeft.getD u.1 m, hT.left_mem u.1 u.2 hl_lt⟩ : {x // x ∈ actSet}) ∈
            hT.toRootedTree.children u := (hT.toRootedTree_mem_children_iff _ _).mpr (Or.inl rfl)
        rw [hch, Finset.mem_singleton] at hw
        have heq : cLeft.getD u.1 m = v.1 := congrArg Subtype.val hw
        exact hT.distinct_ch u.1 u.2 hl_lt (by wr_omega)
      rw [if_neg (by wr_omega), if_pos ⟨hl_m, hlt⟩, hr]
  · intro huc
    split_ifs at huc with h1 h2
    · ext w
      rw [hT.toRootedTree_mem_children_iff, Finset.mem_singleton]
      constructor
      · rintro (hl | hr)
        · exact Subtype.ext (by wr_omega)
        · have := hT.sub_m w.1 w.2; wr_omega
      · intro hw; left; rw [hw]; exact huc
    · ext w
      rw [hT.toRootedTree_mem_children_iff, Finset.mem_singleton]
      constructor
      · rintro (hl | hr)
        · have := hT.sub_m w.1 w.2; wr_omega
        · exact Subtype.ext (by wr_omega)
      · intro hw; right; rw [hw]; exact huc
    · wr_omega

lemma par_ne_self (hT : RcActiveTree m actSet cPar cLeft cRight) {u : ℕ} (hu : u ∈ actSet) :
    cPar.getD u m ≠ u := by
  intro heq
  have hlt : cPar.getD u m < m := by rw [heq]; exact hT.sub_m u hu
  obtain ⟨r, hr_a, hr_par, hr_reach⟩ := hT.root_unique
  obtain ⟨d, hd⟩ := hr_reach u hu
  wr_set f : Option ℕ → Option ℕ := fun o => o.bind fun y => if cPar.getD y m < m then some (cPar.getD y m) else none
  have hfix : ∀ k, f^[k] (some u) = some u := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      dsimp only [f]; rw [Option.bind_some, if_pos hlt, heq]
  have hur : u = r := Option.some.inj ((hfix d).symm.trans hd)
  subst hur
  have hrm : cPar.getD u m = m := (hr_par u hr_a).mpr rfl
  wr_omega

lemma not_leaf_of_par (hT : RcActiveTree m actSet cPar cLeft cRight) {u p : ℕ}
    (hu : u ∈ actSet) (hp : cPar.getD u m = p) (hlt : p < m) :
    ¬ (cLeft.getD p m = m ∧ cRight.getD p m = m) := by
  have hp_mem : p ∈ actSet := hp ▸ hT.par_mem u hu (by wr_omega)
  rintro ⟨hl, hr⟩
  have hch := (hT.par_iff_ch p hp_mem u hu).mp hp
  have hu_lt := hT.sub_m u hu
  wr_omega

end RcActiveTree

end ActiveTree

section MarkingSpec

private lemma getD_set_eq {l : List ℕ} {i d v : ℕ} (hi : i < l.length) :
    (l.set i v).getD i d = v := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_set_self]

private lemma getD_set_ne {l : List ℕ} {i j d v : ℕ} (hne : i ≠ j) :
    (l.set i v).getD j d = l.getD j d := by
  by_cases hj : j < l.length
  · rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getD_eq_getElem _ _ hj, List.getElem_set_ne hne]
  · rw [List.getD_eq_default _ _ (by simp; wr_omega), List.getD_eq_default _ _ (by wr_omega)]

/-- Invariant of `rcRakeStep` after processing `active[0..i)`. -/
def RcRakeMarkInv (m : ℕ) (actSet : Finset ℕ) (cPar cLeft cRight active : List ℕ)
    (i : ℕ) (role partner : List ℕ) : Prop :=
  role.length = m ∧ partner.length = m ∧
  (∀ x, x ∉ actSet → role.getD x 0 = 0 ∧ partner.getD x m = m) ∧
  (∀ x < m, role.getD x 0 = 0 ∨ role.getD x 0 = 1 ∨ role.getD x 0 = 2) ∧
  (∀ u ∈ actSet, role.getD u 0 = 1 →
    cLeft.getD u m = m ∧ cRight.getD u m = m ∧ cPar.getD u m < m ∧
    role.getD (cPar.getD u m) 0 = 2 ∧ partner.getD (cPar.getD u m) m = u) ∧
  (∀ p ∈ actSet, role.getD p 0 = 2 →
    let u := partner.getD p m
    u ∈ actSet ∧ u ≠ p ∧ cPar.getD u m = p ∧
    cLeft.getD u m = m ∧ cRight.getD u m = m ∧ role.getD u 0 = 1) ∧
  (∀ p ∈ actSet, role.getD p 0 ≠ 2 → partner.getD p m = m) ∧
  (∀ j < i,
    let u := active.getD j m
    cLeft.getD u m = m ∧ cRight.getD u m = m ∧ cPar.getD u m < m →
    role.getD (cPar.getD u m) 0 = 2)

lemma rcRakeStep_inv {m alive : ℕ} {actSet : Finset ℕ} {cPar cLeft cRight active : List ℕ}
    (hT : RcActiveTree m actSet cPar cLeft cRight)
    (hact_eq : ∀ j < alive, active.getD j m ∈ actSet) :
    ∀ i ≤ alive,
      RcRakeMarkInv m actSet cPar cLeft cRight active i
        (rcRakeStep m cPar cLeft cRight active i).1
        (rcRakeStep m cPar cLeft cRight active i).2 := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨by simp [rcRakeStep], by simp [rcRakeStep], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x _; simp only [rcRakeStep, List.getD_eq_getElem?_getD]
      constructor <;> (by_cases hx : x < m <;> simp [hx])
    · intro x hx; left; simp [rcRakeStep, hx]
    · intro u hu h1; simp [rcRakeStep, hT.sub_m u hu] at h1
    · intro p hp h2; simp [rcRakeStep, hT.sub_m p hp] at h2
    · intro p hp _; simp [rcRakeStep, hT.sub_m p hp]
    · intro j hj; wr_omega
  | succ i ih =>
    intro hi
    obtain ⟨hrl, hpl, hout, h012, h1ok, h2ok, hne2, hcov⟩ := ih (by wr_omega)
    wr_set res := rcRakeStep m cPar cLeft cRight active i
    wr_set role := res.1
    wr_set partner := res.2
    wr_set u := active.getD i m
    have hu_mem : u ∈ actSet := hact_eq i (by wr_omega)
    have hu_lt : u < m := hT.sub_m u hu_mem
    have hstep_eq : rcRakeStep m cPar cLeft cRight active (i + 1) =
        if cLeft.getD u m = m ∧ cRight.getD u m = m ∧ cPar.getD u m < m then
          if role.getD (cPar.getD u m) 0 = 0 then
            ((role.set (cPar.getD u m) 2).set u 1, partner.set (cPar.getD u m) u)
          else (role, partner)
        else (role, partner) := rfl
    rw [hstep_eq]
    by_cases hleaf : cLeft.getD u m = m ∧ cRight.getD u m = m ∧ cPar.getD u m < m
    · rw [if_pos hleaf]
      by_cases hrp0 : role.getD (cPar.getD u m) 0 = 0
      · rw [if_pos hrp0]
        rcases hleaf with ⟨hlu, hru, hpu_lt⟩
        wr_set pu := cPar.getD u m
        have hpu_mem : pu ∈ actSet := hT.par_mem u hu_mem hpu_lt
        have hpu_ne_u : pu ≠ u := hT.par_ne_self hu_mem
        have hrole_u0 : role.getD u 0 = 0 := by
          rcases h012 u hu_lt with h | h | h
          · exact h
          · have h2 := (h1ok u hu_mem h).2.2.2.1; change role.getD pu 0 = 2 at h2; wr_omega
          · exfalso; exact hT.not_leaf_of_par (h2ok u hu_mem h).1 (h2ok u hu_mem h).2.2.1 hu_lt ⟨hlu, hru⟩
        refine ⟨by simp [hrl], by simp [hpl], ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx
          have hxu : u ≠ x := fun h => hx (h ▸ hu_mem)
          have hxp : pu ≠ x := fun h => hx (h ▸ hpu_mem)
          rw [getD_set_ne hxu, getD_set_ne hxp, getD_set_ne hxp]
          exact hout x hx
        · intro x hx
          by_cases hxu : u = x
          · subst hxu; right; left; exact getD_set_eq (by simp [hrl, hu_lt])
          · rw [getD_set_ne hxu]
            by_cases hxp : pu = x
            · subst hxp; right; right; exact getD_set_eq (by wr_omega)
            · rw [getD_set_ne hxp]; exact h012 x hx
        · intro w hw hw1
          by_cases hwu : u = w
          · subst hwu
            refine ⟨hlu, hru, hpu_lt, ?_, ?_⟩
            · rw [getD_set_ne hpu_ne_u.symm, getD_set_eq (by wr_omega)]
            · exact getD_set_eq (by wr_omega)
          · rw [getD_set_ne hwu] at hw1
            have hwp : pu ≠ w := by
              intro heq; subst heq; rw [getD_set_eq (by wr_omega)] at hw1; wr_omega
            rw [getD_set_ne hwp] at hw1
            obtain ⟨h1, h2, h3, h4, h5⟩ := h1ok w hw hw1
            have hpw_ne_u : cPar.getD w m ≠ u := fun h => by
              rw [h] at h4; wr_omega
            have hpw_ne_pu : cPar.getD w m ≠ pu := fun h => by
              rw [h] at h4; wr_omega
            refine ⟨h1, h2, h3, ?_, ?_⟩
            · rw [getD_set_ne hpw_ne_u.symm, getD_set_ne hpw_ne_pu.symm]; exact h4
            · rw [getD_set_ne hpw_ne_pu.symm]; exact h5
        · intro p hp hp2
          by_cases hpu : u = p
          · subst hpu; rw [getD_set_eq (by simp [hrl, hu_lt])] at hp2; wr_omega
          · rw [getD_set_ne hpu] at hp2
            by_cases hpp : pu = p
            · subst hpp
              rw [getD_set_eq (by wr_omega)]
              refine ⟨hu_mem, hpu_ne_u.symm, rfl, hlu, hru, getD_set_eq (by simp [hrl, hu_lt])⟩
            · rw [getD_set_ne hpp] at hp2 ⊢
              obtain ⟨hm1, hne1, hp1, hl1, hr1, hrw1⟩ := h2ok p hp hp2
              have hne_u : partner.getD p m ≠ u := fun h => by rw [h] at hrw1; wr_omega
              have hne_pu : partner.getD p m ≠ pu := fun h => by rw [h] at hrw1; wr_omega
              refine ⟨hm1, hne1, hp1, hl1, hr1, ?_⟩
              rw [getD_set_ne hne_u.symm, getD_set_ne hne_pu.symm]; exact hrw1
        · intro p hp hpne
          by_cases hpp : pu = p
          · subst hpp
            have h2 : ((role.set pu 2).set u 1).getD pu 0 = 2 := by
              rw [getD_set_ne hpu_ne_u.symm, getD_set_eq (by wr_omega)]
            exact absurd h2 hpne
          · rw [getD_set_ne hpp]
            apply hne2 p hp
            intro h2
            by_cases hpu : u = p
            · subst hpu; wr_omega
            · apply hpne; rw [getD_set_ne hpu, getD_set_ne hpp]; exact h2
        · intro j hj; dsimp only; intro hlf
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
          · have h2 := hcov j hlt hlf
            have hne_u : cPar.getD (active.getD j m) m ≠ u := fun h => by rw [h] at h2; wr_omega
            have hne_pu : cPar.getD (active.getD j m) m ≠ pu := fun h => by rw [h] at h2; wr_omega
            rw [getD_set_ne hne_u.symm, getD_set_ne hne_pu.symm]; exact h2
          · rw [getD_set_ne hpu_ne_u.symm, getD_set_eq (by wr_omega)]
      · rw [if_neg hrp0]
        refine ⟨hrl, hpl, hout, h012, h1ok, h2ok, hne2, ?_⟩
        intro j hj; dsimp only; intro hlf
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
        · exact hcov j hlt hlf
        · rcases h012 (cPar.getD u m) hlf.2.2 with h0 | h1 | h2
          · exact absurd h0 hrp0
          · exfalso
            exact hT.not_leaf_of_par hu_mem rfl hlf.2.2
              ⟨(h1ok _ (hT.par_mem u hu_mem hlf.2.2) h1).1, (h1ok _ (hT.par_mem u hu_mem hlf.2.2) h1).2.1⟩
          · exact h2
    · rw [if_neg hleaf]
      refine ⟨hrl, hpl, hout, h012, h1ok, h2ok, hne2, ?_⟩
      intro j hj; dsimp only; intro hlf
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
      · exact hcov j hlt hlf
      · exact absurd hlf hleaf

/-- Invariant of `rcCompressStep` after processing `active[0..i)`. -/
def RcCompMarkInv (m : ℕ) (actSet : Finset ℕ) (cPar cLeft cRight active role1 partner1 : List ℕ)
    (i : ℕ) (role partner : List ℕ) : Prop :=
  role.length = m ∧ partner.length = m ∧
  (∀ x, x ∉ actSet → role.getD x 0 = 0 ∧ partner.getD x m = m) ∧
  (∀ x < m, role.getD x 0 ≤ 4) ∧
  (∀ x < m, role1.getD x 0 ≠ 0 → role.getD x 0 = role1.getD x 0 ∧ partner.getD x m = partner1.getD x m) ∧
  (∀ x < m, role.getD x 0 = 1 → role1.getD x 0 = 1) ∧
  (∀ x < m, role.getD x 0 = 2 → role1.getD x 0 = 2 ∧ partner.getD x m = partner1.getD x m) ∧
  (∀ u ∈ actSet, role.getD u 0 = 3 →
    let v := partner.getD u m
    v ∈ actSet ∧ v ≠ u ∧ rcUniqueChildVal (cLeft.getD u m) (cRight.getD u m) m = v ∧
    cPar.getD v m = u ∧ role1.getD u 0 = 0 ∧ role1.getD v 0 = 0 ∧ role.getD v 0 = 4) ∧
  (∀ v ∈ actSet, role.getD v 0 = 4 →
    cPar.getD v m < m ∧ cPar.getD v m ∈ actSet ∧
    role.getD (cPar.getD v m) 0 = 3 ∧ partner.getD (cPar.getD v m) m = v) ∧
  (∀ j < i,
    let u := active.getD j m
    let v := rcUniqueChildVal (cLeft.getD u m) (cRight.getD u m) m
    v < m → role1.getD u 0 = 0 → role1.getD v 0 = 0 →
    role.getD u 0 = 3 ∨ role.getD u 0 = 4 ∨ role.getD v 0 = 3 ∨ role.getD v 0 = 4)

lemma rcUniqueChildVal_mem {m : ℕ} {actSet : Finset ℕ} {cPar cLeft cRight : List ℕ}
    (hT : RcActiveTree m actSet cPar cLeft cRight) {u : ℕ} (hu : u ∈ actSet)
    (hlt : rcUniqueChildVal (cLeft.getD u m) (cRight.getD u m) m < m) :
    let v := rcUniqueChildVal (cLeft.getD u m) (cRight.getD u m) m
    v ∈ actSet ∧ cPar.getD v m = u ∧ v ≠ u := by
  intro v
  have hch : cLeft.getD u m = v ∨ cRight.getD u m = v := by
    dsimp only [v, rcUniqueChildVal] at hlt ⊢
    split_ifs at hlt ⊢ with h1 h2
    · exact Or.inl rfl
    · exact Or.inr rfl
    · wr_omega
  have hv_mem : v ∈ actSet := by
    rcases hch with h | h
    · exact h ▸ hT.left_mem u hu (by wr_omega)
    · exact h ▸ hT.right_mem u hu (by wr_omega)
  have hpar : cPar.getD v m = u := (hT.par_iff_ch u hu v hv_mem).mpr hch
  exact ⟨hv_mem, hpar, fun heq => hT.par_ne_self hv_mem (by rw [hpar, heq])⟩

lemma rcCompressStep_inv {m alive : ℕ} {actSet : Finset ℕ}
    {cPar cLeft cRight active role1 partner1 : List ℕ}
    (hT : RcActiveTree m actSet cPar cLeft cRight)
    (hact_eq : ∀ j < alive, active.getD j m ∈ actSet)
    (hrk : RcRakeMarkInv m actSet cPar cLeft cRight active alive role1 partner1) :
    ∀ i ≤ alive,
      RcCompMarkInv m actSet cPar cLeft cRight active role1 partner1 i
        (rcCompressStep m cLeft cRight active role1 partner1 i).1
        (rcCompressStep m cLeft cRight active role1 partner1 i).2 := by
  intro i
  induction i with
  | zero =>
    intro _
    rcases hrk with ⟨hrl, hpl, hout, h012, _, _, _, _⟩
    dsimp only [rcCompressStep]
    refine ⟨hrl, hpl, hout, fun x hx => by rcases h012 x hx with h | h | h <;> wr_omega,
      fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ h => h, fun _ _ h => ⟨h, rfl⟩,
      fun u hu h3 => by rcases h012 u (hT.sub_m u hu) with h | h | h <;> wr_omega,
      fun v hv h4 => by rcases h012 v (hT.sub_m v hv) with h | h | h <;> wr_omega,
      fun j hj => by wr_omega⟩
  | succ i ih =>
    intro hi
    obtain ⟨hrl, hpl, hout, hle4, hpres, h1eq, h2eq, h3ok, h4ok, hmax⟩ := ih (by wr_omega)
    wr_set res := rcCompressStep m cLeft cRight active role1 partner1 i
    wr_set role := res.1
    wr_set partner := res.2
    wr_set u := active.getD i m
    have hu_mem : u ∈ actSet := hact_eq i (by wr_omega)
    have hu_lt : u < m := hT.sub_m u hu_mem
    wr_set v := rcUniqueChildVal (cLeft.getD u m) (cRight.getD u m) m
    have hstep_eq : rcCompressStep m cLeft cRight active role1 partner1 (i + 1) =
        if role.getD u 0 = 0 then
          if v < m then
            if role.getD v 0 = 0 then ((role.set u 3).set v 4, partner.set u v)
            else (role, partner)
          else (role, partner)
        else (role, partner) := rfl
    rw [hstep_eq]
    by_cases hru0 : role.getD u 0 = 0
    · rw [if_pos hru0]
      by_cases hv_lt : v < m
      · rw [if_pos hv_lt]
        by_cases hrv0 : role.getD v 0 = 0
        · rw [if_pos hrv0]
          obtain ⟨hv_mem, hpar_v, hvu_ne⟩ := rcUniqueChildVal_mem hT hu_mem hv_lt
          have hr1u : role1.getD u 0 = 0 := by
            by_contra hne; have := (hpres u hu_lt hne).1; wr_omega
          have hr1v : role1.getD v 0 = 0 := by
            by_contra hne; have := (hpres v hv_lt hne).1; wr_omega
          refine ⟨by simp [hrl], by simp [hpl], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro x hx
            have hxu : u ≠ x := fun h => hx (h ▸ hu_mem)
            have hxv : v ≠ x := fun h => hx (h ▸ hv_mem)
            rw [getD_set_ne hxv, getD_set_ne hxu, getD_set_ne hxu]
            exact hout x hx
          · intro x hx
            by_cases hxv : v = x
            · subst hxv; rw [getD_set_eq (by simp [hrl, hv_lt])]
            · rw [getD_set_ne hxv]
              by_cases hxu : u = x
              · subst hxu; rw [getD_set_eq (by wr_omega)]; wr_omega
              · rw [getD_set_ne hxu]; exact hle4 x hx
          · intro x hx hr1ne
            have hxu : u ≠ x := fun h => hr1ne (h ▸ hr1u)
            have hxv : v ≠ x := fun h => hr1ne (h ▸ hr1v)
            rw [getD_set_ne hxv, getD_set_ne hxu, getD_set_ne hxu]
            exact hpres x hx hr1ne
          · intro x hx h1
            have hxv : v ≠ x := fun h => by subst h; rw [getD_set_eq (by simp [hrl, hv_lt])] at h1; wr_omega
            rw [getD_set_ne hxv] at h1
            have hxu : u ≠ x := fun h => by subst h; rw [getD_set_eq (by wr_omega)] at h1; wr_omega
            rw [getD_set_ne hxu] at h1
            exact h1eq x hx h1
          · intro x hx h2
            have hxv : v ≠ x := fun h => by subst h; rw [getD_set_eq (by simp [hrl, hv_lt])] at h2; wr_omega
            rw [getD_set_ne hxv] at h2
            have hxu : u ≠ x := fun h => by subst h; rw [getD_set_eq (by wr_omega)] at h2; wr_omega
            rw [getD_set_ne hxu] at h2
            rw [getD_set_ne hxu]; exact h2eq x hx h2
          · intro w hw hw3
            have hwv : v ≠ w := fun h => by subst h; rw [getD_set_eq (by simp [hrl, hv_lt])] at hw3; wr_omega
            rw [getD_set_ne hwv] at hw3
            by_cases hwu : u = w
            · subst hwu
              rw [getD_set_eq (by wr_omega)]
              exact ⟨hv_mem, hvu_ne, rfl, hpar_v, hr1u, hr1v, getD_set_eq (by simp [hrl, hv_lt])⟩
            · rw [getD_set_ne hwu] at hw3 ⊢
              obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h3ok w hw hw3
              have hne_u : partner.getD w m ≠ u := fun h => by rw [h] at h7; wr_omega
              have hne_v : partner.getD w m ≠ v := fun h => by rw [h] at h7; wr_omega
              refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
              rw [getD_set_ne hne_v.symm, getD_set_ne hne_u.symm]; exact h7
          · intro w hw hw4
            by_cases hwv : v = w
            · subst hwv
              refine ⟨by rw [hpar_v]; exact hu_lt, hpar_v ▸ hu_mem, ?_, ?_⟩
              · rw [hpar_v, getD_set_ne hvu_ne, getD_set_eq (by wr_omega)]
              · rw [hpar_v, getD_set_eq (by wr_omega)]
            · rw [getD_set_ne hwv] at hw4
              have hwu : u ≠ w := fun h => by subst h; rw [getD_set_eq (by wr_omega)] at hw4; wr_omega
              rw [getD_set_ne hwu] at hw4
              obtain ⟨h1, h2, h3, h4⟩ := h4ok w hw hw4
              have hpw_ne_u : cPar.getD w m ≠ u := fun h => by rw [h] at h3; wr_omega
              have hpw_ne_v : cPar.getD w m ≠ v := fun h => by rw [h] at h3; wr_omega
              refine ⟨h1, h2, ?_, ?_⟩
              · rw [getD_set_ne hpw_ne_v.symm, getD_set_ne hpw_ne_u.symm]; exact h3
              · rw [getD_set_ne hpw_ne_u.symm]; exact h4
          · intro j hj; dsimp only; intro hvc hr1a hr1b
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
            · rcases hmax j hlt hvc hr1a hr1b with h | h | h | h
              · have hne1 : active.getD j m ≠ u := fun he => by rw [he] at h; wr_omega
                have hne2 : active.getD j m ≠ v := fun he => by rw [he] at h; wr_omega
                left; rw [getD_set_ne hne2.symm, getD_set_ne hne1.symm]; exact h
              · have hne1 : active.getD j m ≠ u := fun he => by rw [he] at h; wr_omega
                have hne2 : active.getD j m ≠ v := fun he => by rw [he] at h; wr_omega
                right; left; rw [getD_set_ne hne2.symm, getD_set_ne hne1.symm]; exact h
              · have hne1 : rcUniqueChildVal (cLeft.getD (active.getD j m) m) (cRight.getD (active.getD j m) m) m ≠ u :=
                  fun he => by rw [he] at h; wr_omega
                have hne2 : rcUniqueChildVal (cLeft.getD (active.getD j m) m) (cRight.getD (active.getD j m) m) m ≠ v :=
                  fun he => by rw [he] at h; wr_omega
                right; right; left; rw [getD_set_ne hne2.symm, getD_set_ne hne1.symm]; exact h
              · have hne1 : rcUniqueChildVal (cLeft.getD (active.getD j m) m) (cRight.getD (active.getD j m) m) m ≠ u :=
                  fun he => by rw [he] at h; wr_omega
                have hne2 : rcUniqueChildVal (cLeft.getD (active.getD j m) m) (cRight.getD (active.getD j m) m) m ≠ v :=
                  fun he => by rw [he] at h; wr_omega
                right; right; right; rw [getD_set_ne hne2.symm, getD_set_ne hne1.symm]; exact h
            · left; rw [getD_set_ne hvu_ne, getD_set_eq (by wr_omega)]
        · rw [if_neg hrv0]
          refine ⟨hrl, hpl, hout, hle4, hpres, h1eq, h2eq, h3ok, h4ok, ?_⟩
          intro j hj; dsimp only; intro hvc hr1a hr1b
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
          · exact hmax j hlt hvc hr1a hr1b
          · change role1.getD v 0 = 0 at hr1b
            have hle := hle4 v hv_lt
            have hne1 : role.getD v 0 ≠ 1 := fun h => by have := h1eq v hv_lt h; wr_omega
            have hne2 : role.getD v 0 ≠ 2 := fun h => by have := (h2eq v hv_lt h).1; wr_omega
            have h34 : role.getD v 0 = 3 ∨ role.getD v 0 = 4 := by wr_omega
            right; right; exact h34
      · rw [if_neg hv_lt]
        refine ⟨hrl, hpl, hout, hle4, hpres, h1eq, h2eq, h3ok, h4ok, ?_⟩
        intro j hj; dsimp only; intro hvc hr1a hr1b
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
        · exact hmax j hlt hvc hr1a hr1b
        · exact absurd hvc hv_lt
    · rw [if_neg hru0]
      refine ⟨hrl, hpl, hout, hle4, hpres, h1eq, h2eq, h3ok, h4ok, ?_⟩
      intro j hj; dsimp only; intro hvc hr1a hr1b
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
      · exact hmax j hlt hvc hr1a hr1b
      · change role1.getD u 0 = 0 at hr1a
        have hle := hle4 u hu_lt
        have hne1 : role.getD u 0 ≠ 1 := fun h => by have := h1eq u hu_lt h; wr_omega
        have hne2 : role.getD u 0 ≠ 2 := fun h => by have := (h2eq u hu_lt h).1; wr_omega
        have h34 : role.getD u 0 = 3 ∨ role.getD u 0 = 4 := by wr_omega
        rcases h34 with h3 | h4
        · exact Or.inl h3
        · exact Or.inr (Or.inl h4)

/-- Compaction properties on a `Nodup` active list `active.take alive`:
returns the surviving elements (`role ∈ {0, 2, 3}`), preserves `Nodup`, and resets `role`/`partner`
to `List.replicate m 0` / `List.replicate m m` when every non-active index already holds `(0, m)`. -/
lemma rcCompactStep_spec {m alive : ℕ} {active role0 partner0 : List ℕ}
    (hal : alive ≤ active.length)
    (hnd : (active.take alive).Nodup)
    (hact_lt : ∀ j < alive, active.getD j m < m)
    (hrl : role0.length = m) (hpl : partner0.length = m)
    (hout : ∀ x < m, (∀ j < alive, active.getD j m ≠ x) → role0.getD x 0 = 0 ∧ partner0.getD x m = m) :
    ∀ i ≤ alive,
      let st := rcCompactStep m active role0 partner0 i
      st.1.Nodup ∧
      (∀ x, x ∈ st.1 ↔ ∃ j < i, active.getD j m = x ∧
        (role0.getD x 0 = 0 ∨ role0.getD x 0 = 2 ∨ role0.getD x 0 = 3)) ∧
      (∀ x < m, st.2.1.getD x 0 = if (∃ j < i, active.getD j m = x) then 0 else role0.getD x 0) ∧
      (∀ x < m, st.2.2.getD x m = if (∃ j < i, active.getD j m = x) then m else partner0.getD x m) := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨List.nodup_nil, by simp [rcCompactStep], fun x _ => by simp [rcCompactStep],
      fun x _ => by simp [rcCompactStep]⟩
  | succ i ih =>
    intro hi
    obtain ⟨hnd_i, hmem_i, hr_i, hp_i⟩ := ih (by wr_omega)
    wr_set st := rcCompactStep m active role0 partner0 i
    wr_set u := active.getD i m
    have hu_lt : u < m := hact_lt i (by wr_omega)
    have hu_not_prev : ∀ j < i, active.getD j m ≠ u := by
      intro j hj heq
      have h1 : active.getD j m = (active.take alive)[j]'(by rw [List.length_take, Nat.min_eq_left hal]; wr_omega) := by
        rw [List.getD_eq_getElem _ _ (by wr_omega), List.getElem_take]
      have h2 : u = (active.take alive)[i]'(by rw [List.length_take, Nat.min_eq_left hal]; wr_omega) := by
        show active.getD i m = _
        rw [List.getD_eq_getElem _ _ (by wr_omega), List.getElem_take]
      rw [h1, h2] at heq
      have := (List.Nodup.getElem_inj_iff hnd).mp heq
      wr_omega
    have hru_eq : st.2.1.getD u 0 = role0.getD u 0 := by
      rw [hr_i u hu_lt, if_neg (by rintro ⟨j, hj, hju⟩; exact hu_not_prev j hj hju)]
    have hst_lens := rcCompactStep_lengths m active role0 partner0 hrl hpl i
    dsimp only [rcCompactStep]
    change (let acc' := if st.2.1.getD u 0 = 0 ∨ st.2.1.getD u 0 = 2 ∨ st.2.1.getD u 0 = 3 then st.1 ++ [u] else st.1; _)
    rw [hru_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · split_ifs
      · rw [List.nodup_append]
        refine ⟨hnd_i, List.nodup_singleton _, fun x hx y hy heq => ?_⟩
        rw [List.mem_singleton.mp hy] at heq; subst heq
        obtain ⟨j, hj, hju, _⟩ := (hmem_i u).mp hx
        exact hu_not_prev j hj hju
      · exact hnd_i
    · intro x
      split_ifs with hr
      · rw [List.mem_append, List.mem_singleton, hmem_i]
        constructor
        · rintro (⟨j, hj, hju, hrj⟩ | rfl)
          · exact ⟨j, by wr_omega, hju, hrj⟩
          · exact ⟨i, by wr_omega, rfl, hr⟩
        · rintro ⟨j, hj, hjx, hrj⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
          · exact Or.inl ⟨j, hlt, hjx, hrj⟩
          · exact Or.inr hjx.symm
      · rw [hmem_i]
        constructor
        · rintro ⟨j, hj, hjx, hrj⟩; exact ⟨j, by wr_omega, hjx, hrj⟩
        · rintro ⟨j, hj, hjx, hrj⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
          · exact ⟨j, hlt, hjx, hrj⟩
          · rw [← hjx] at hrj; exact absurd hrj hr
    · intro x hx
      by_cases hux : u = x
      · subst hux
        rw [getD_set_eq (by rw [hst_lens.2.1]; exact hu_lt)]
        have hex : ∃ j < i + 1, active.getD j m = u := ⟨i, Nat.lt_succ_self i, rfl⟩
        rw [if_pos hex]
      · rw [getD_set_ne hux, hr_i x hx]
        have hiff : (∃ j < i, active.getD j m = x) ↔ (∃ j < i + 1, active.getD j m = x) := by
          constructor
          · rintro ⟨j, hj, h⟩; exact ⟨j, by wr_omega, h⟩
          · rintro ⟨j, hj, h⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
            · exact ⟨j, hlt, h⟩
            · exact absurd h hux
        by_cases h : ∃ j < i, active.getD j m = x
        · rw [if_pos h, if_pos (hiff.mp h)]
        · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
    · intro x hx
      by_cases hux : u = x
      · subst hux
        rw [getD_set_eq (by rw [hst_lens.2.2]; exact hu_lt)]
        have hex : ∃ j < i + 1, active.getD j m = u := ⟨i, Nat.lt_succ_self i, rfl⟩
        rw [if_pos hex]
      · rw [getD_set_ne hux, hp_i x hx]
        have hiff : (∃ j < i, active.getD j m = x) ↔ (∃ j < i + 1, active.getD j m = x) := by
          constructor
          · rintro ⟨j, hj, h⟩; exact ⟨j, by wr_omega, h⟩
          · rintro ⟨j, hj, h⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
            · exact ⟨j, hlt, h⟩
            · exact absurd h hux
        by_cases h : ∃ j < i, active.getD j m = x
        · rw [if_pos h, if_pos (hiff.mp h)]
        · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

/-- Full elimination count bound for one round: `6 * (alive - alive') ≥ alive + 1` and
`role`/`partner` reset to `List.replicate m 0` / `List.replicate m m`! -/
theorem rcMark_shrink_and_reset {m alive : ℕ} {actSet : Finset ℕ}
    {cPar cLeft cRight active : List ℕ}
    (hT : RcActiveTree m actSet cPar cLeft cRight)
    (hal_ge : 2 ≤ alive) (hal_le : alive ≤ active.length)
    (hnd : (active.take alive).Nodup)
    (hact_set : actSet = (active.take alive).toFinset) :
    let r12 := rcRakeStep m cPar cLeft cRight active alive
    let r22 := rcCompressStep m cLeft cRight active r12.1 r12.2 alive
    let comp := rcCompactStep m active r22.1 r22.2 alive
    let R := (actSet.filter fun p => r22.1.getD p 0 = 2).card
    let C := (actSet.filter fun u => r22.1.getD u 0 = 3).card
    comp.1.length + (R + C) = alive ∧
    6 * (R + C) ≥ alive + 1 ∧
    1 ≤ comp.1.length ∧
    comp.2.1 = List.replicate m 0 ∧
    comp.2.2 = List.replicate m m := by
  intro r12 r22 comp R C
  have hact_mem : ∀ j < alive, active.getD j m ∈ actSet := fun j hj => by
    rw [hact_set, List.mem_toFinset]
    have hj_len : j < (active.take alive).length := by rw [List.length_take, Nat.min_eq_left hal_le]; wr_omega
    have hgt : active[j]'(by wr_omega) = (active.take alive)[j]'hj_len := (List.getElem_take).symm
    rw [List.getD_eq_getElem _ _ (by wr_omega), hgt]
    exact List.getElem_mem hj_len
  have hmem_iff : ∀ x, x ∈ actSet ↔ ∃ j < alive, active.getD j m = x := fun x => by
    rw [hact_set, List.mem_toFinset]
    constructor
    · intro hx
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hx
      rw [List.length_take, Nat.min_eq_left hal_le] at hj
      refine ⟨j, hj, ?_⟩
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      simpa [List.getElem_take] using hget
    · rintro ⟨j, hj, rfl⟩
      have hj_len : j < (active.take alive).length := by rw [List.length_take, Nat.min_eq_left hal_le]; wr_omega
      have hgt : active[j]'(by wr_omega) = (active.take alive)[j]'hj_len := (List.getElem_take).symm
      rw [List.getD_eq_getElem _ _ (by wr_omega), hgt]
      exact List.getElem_mem hj_len
  have hcard_act : actSet.card = alive := by
    rw [hact_set, List.toFinset_card_of_nodup hnd, List.length_take, Nat.min_eq_left hal_le]
  have hrk := rcRakeStep_inv hT hact_mem alive le_rfl
  have hcp := rcCompressStep_inv hT hact_mem hrk alive le_rfl
  rcases hrk with ⟨hr1l, hp1l, hout1, h012_1, h1ok1, h2ok1, hne2_1, hcov1⟩
  rcases hcp with ⟨hr2l, hp2l, hout2, hle4, hpres, h1eq, h2eq, h3ok, h4ok, hmax⟩
  have hcomp := rcCompactStep_spec hal_le hnd (fun j hj => hT.sub_m _ (hact_mem j hj))
    hr2l hp2l (fun x _ hnot => hout2 x (fun hx => by obtain ⟨j, hj, hju⟩ := (hmem_iff x).mp hx; exact hnot j hj hju))
    alive le_rfl
  rcases hcomp with ⟨hnd_c, hmem_c, hr_c, hp_c⟩
  -- Surviving set = `{x ∈ actSet | role2[x] ∈ {0, 2, 3}}`, eliminated = `{role2 = 1} ∪ {role2 = 4}`.
  wr_set S1 := actSet.filter fun x => r22.1.getD x 0 = 1
  wr_set S2 := actSet.filter fun x => r22.1.getD x 0 = 2
  wr_set S3 := actSet.filter fun x => r22.1.getD x 0 = 3
  wr_set S4 := actSet.filter fun x => r22.1.getD x 0 = 4
  wr_set Skeep := actSet.filter fun x => r22.1.getD x 0 = 0 ∨ r22.1.getD x 0 = 2 ∨ r22.1.getD x 0 = 3
  have hcomp_set : comp.1.toFinset = Skeep := by
    ext x
    rw [List.mem_toFinset, hmem_c, Finset.mem_filter, hmem_iff]
    constructor
    · rintro ⟨j, hj, rfl, hr⟩; exact ⟨⟨j, hj, rfl⟩, hr⟩
    · rintro ⟨⟨j, hj, rfl⟩, hr⟩; exact ⟨j, hj, rfl, hr⟩
  have hcomp_len : comp.1.length = Skeep.card := by
    rw [← hcomp_set, List.toFinset_card_of_nodup hnd_c]
  have hS1_eq_S2 : S1.card = S2.card := by
    apply Finset.card_bij (fun u _ => cPar.getD u m)
    · intro u hu
      obtain ⟨hu_a, hu1⟩ := Finset.mem_filter.mp hu
      have h1 := h1eq u (hT.sub_m u hu_a) hu1
      obtain ⟨_, _, hpu_lt, hp2, _⟩ := h1ok1 u hu_a h1
      have hpu_a := hT.par_mem u hu_a hpu_lt
      exact Finset.mem_filter.mpr ⟨hpu_a, by rw [(hpres _ hpu_lt (by wr_omega)).1, hp2]⟩
    · intro u1 hu1 u2 hu2 heq
      obtain ⟨h1a, h1r⟩ := Finset.mem_filter.mp hu1
      obtain ⟨h2a, h2r⟩ := Finset.mem_filter.mp hu2
      have hp1 := (h1ok1 u1 h1a (h1eq u1 (hT.sub_m u1 h1a) h1r)).2.2.2.2
      have hp2 := (h1ok1 u2 h2a (h1eq u2 (hT.sub_m u2 h2a) h2r)).2.2.2.2
      rw [← hp1, ← hp2, heq]
    · intro p hp
      obtain ⟨hp_a, hp2⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp2_1, hpart_eq⟩ := h2eq p (hT.sub_m p hp_a) hp2
      obtain ⟨hu_a, _, hpar_u, _, _, hu1_1⟩ := h2ok1 p hp_a hp2_1
      refine ⟨r12.2.getD p m, Finset.mem_filter.mpr ⟨hu_a, ?_⟩, hpar_u⟩
      rw [(hpres _ (hT.sub_m _ hu_a) (by wr_omega)).1, hu1_1]
  have hS4_eq_S3 : S4.card = S3.card := by
    apply Finset.card_bij (fun v _ => cPar.getD v m)
    · intro v hv
      obtain ⟨hv_a, hv4⟩ := Finset.mem_filter.mp hv
      obtain ⟨_, hpa, hp3, _⟩ := h4ok v hv_a hv4
      exact Finset.mem_filter.mpr ⟨hpa, hp3⟩
    · intro v1 hv1 v2 hv2 heq
      obtain ⟨h1a, h1r⟩ := Finset.mem_filter.mp hv1
      obtain ⟨h2a, h2r⟩ := Finset.mem_filter.mp hv2
      have hp1 := (h4ok v1 h1a h1r).2.2.2
      have hp2 := (h4ok v2 h2a h2r).2.2.2
      rw [← hp1, ← hp2, heq]
    · intro u hu
      obtain ⟨hu_a, hu3⟩ := Finset.mem_filter.mp hu
      obtain ⟨hv_a, _, _, hpar_v, _, _, hv4⟩ := h3ok u hu_a hu3
      exact ⟨r22.2.getD u m, Finset.mem_filter.mpr ⟨hv_a, hv4⟩, hpar_v⟩
  have hpart_sum : Skeep.card + S1.card + S4.card = actSet.card := by
    have hd1 : Disjoint Skeep S1 := Finset.disjoint_left.mpr fun x h1 h2 => by
      have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; wr_omega
    have hd2 : Disjoint (Skeep ∪ S1) S4 := Finset.disjoint_left.mpr fun x h1 h2 => by
      have b := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h | h
      · have a := (Finset.mem_filter.mp h).2; wr_omega
      · have a := (Finset.mem_filter.mp h).2; wr_omega
    have hun : (Skeep ∪ S1) ∪ S4 = actSet := by
      ext x
      simp only [Skeep, S1, S4, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((h | h) | h) <;> exact h.1
      · intro hx
        have hle : r22.1.getD x 0 ≤ 4 := hle4 x (hT.sub_m x hx)
        match hv : r22.1.getD x 0 with
        | 0 => simp [hx]
        | 1 => simp [hx]
        | 2 => simp [hx]
        | 3 => simp [hx]
        | 4 => simp [hx]
        | n + 5 => wr_omega
    rw [← hun, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  -- Apply `rc_six_mul_elim_ge` to `hT.toRootedTree`!
  let T := hT.toRootedTree
  let rakeParents : Finset {x : ℕ // x ∈ actSet} := Finset.univ.filter fun p => r22.1.getD p.1 0 = 2
  let compPairs : Finset ({x : ℕ // x ∈ actSet} × {x : ℕ // x ∈ actSet}) :=
    (Finset.univ.filter fun u : {x : ℕ // x ∈ actSet} => r22.1.getD u.1 0 = 3).attach.image fun u =>
      (u.1, ⟨r22.2.getD u.1.1 m, by
        have hu3 : r22.1.getD u.1.1 0 = 3 := (Finset.mem_filter.mp u.2).2
        exact (h3ok u.1.1 u.1.2 hu3).1⟩)
  have hrP_card : rakeParents.card = R := by
    apply Finset.card_bij (fun p _ => p.1)
    · intro p hp; exact Finset.mem_filter.mpr ⟨p.2, (Finset.mem_filter.mp hp).2⟩
    · intro a _ b _ h; exact Subtype.ext h
    · intro p hp
      obtain ⟨hpa, hp2⟩ := Finset.mem_filter.mp hp
      exact ⟨⟨p, hpa⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2⟩, rfl⟩
  have hcP_card : compPairs.card = C := by
    have hinj : Function.Injective (fun u : {x // x ∈ Finset.univ.filter fun u : {x : ℕ // x ∈ actSet} => r22.1.getD u.1 0 = 3} =>
        (u.1, (⟨r22.2.getD u.1.1 m, by
          have hu3 : r22.1.getD u.1.1 0 = 3 := (Finset.mem_filter.mp u.2).2
          exact (h3ok u.1.1 u.1.2 hu3).1⟩ : {x : ℕ // x ∈ actSet}))) := by
      intro a b h; exact Subtype.ext (congrArg Prod.fst h)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
    apply Finset.card_bij (fun u _ => u.1)
    · intro u hu; exact Finset.mem_filter.mpr ⟨u.2, (Finset.mem_filter.mp hu).2⟩
    · intro a _ b _ h; exact Subtype.ext h
    · intro u hu
      obtain ⟨hua, hu3⟩ := Finset.mem_filter.mp hu
      exact ⟨⟨u, hua⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu3⟩, rfl⟩
  have hcard_fin : Fintype.card {x : ℕ // x ∈ actSet} = alive := by
    rw [Fintype.card_coe, hcard_act]
  have hsix := rc_six_mul_elim_ge T hT.toRootedTree_isBinary (by wr_omega) rakeParents
    (fun p => by
      simp only [rakeParents, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hp2
        obtain ⟨hp2_1, _⟩ := h2eq p.1 (hT.sub_m p.1 p.2) hp2
        obtain ⟨hu_a, _, hpar_u, hlu, hru, _⟩ := h2ok1 p.1 p.2 hp2_1
        refine ⟨⟨r12.2.getD p.1 m, hu_a⟩,
          (hT.toRootedTree_mem_children_iff p _).mpr ((hT.par_iff_ch p.1 p.2 _ hu_a).mp hpar_u),
          (hT.toRootedTree_leaf_iff _).mpr ⟨hlu, hru⟩⟩
      · rintro ⟨c, hc_ch, hc_lf⟩
        obtain ⟨hlc, hrc⟩ := (hT.toRootedTree_leaf_iff c).mp hc_lf
        have hpar_c : cPar.getD c.1 m = p.1 :=
          (hT.par_iff_ch p.1 p.2 c.1 c.2).mpr ((hT.toRootedTree_mem_children_iff p c).mp hc_ch)
        obtain ⟨j, hj, hjc⟩ := (hmem_iff c.1).mp c.2
        have hp2_1 : r12.1.getD p.1 0 = 2 := by
          have := hcov1 j hj (by rw [hjc, hpar_c]; exact ⟨hlc, hrc, hT.sub_m p.1 p.2⟩)
          rwa [hjc, hpar_c] at this
        have hp2_ne : r12.1.getD p.1 0 ≠ 0 := by rw [hp2_1]; decide
        rw [(hpres p.1 (hT.sub_m p.1 p.2) hp2_ne).1, hp2_1])
    compPairs
    (fun e he => by
      obtain ⟨⟨u, hu⟩, _, rfl⟩ := Finset.mem_image.mp he
      have hu3 : r22.1.getD u.1 0 = 3 := (Finset.mem_filter.mp hu).2
      obtain ⟨hv_a, _, huc, _, hr1u, hr1v, hv4⟩ := h3ok u.1 u.2 hu3
      have hv4' : r22.1.getD (r22.2.getD u.1 m) 0 = 4 := hv4
      refine ⟨(hT.toRootedTree_uniqueChild_iff u ⟨r22.2.getD u.1 m, hv_a⟩).mpr huc, ?_, ?_⟩
      · simp only [rakeParents, Finset.mem_filter, Finset.mem_univ, true_and]; rw [hu3]; decide
      · simp only [rakeParents, Finset.mem_filter, Finset.mem_univ, true_and]; rw [hv4']; decide)
    (fun u v huv hu_nr hv_nr => by
      have huc : rcUniqueChildVal (cLeft.getD u.1 m) (cRight.getD u.1 m) m = v.1 :=
        (hT.toRootedTree_uniqueChild_iff u v).mp huv
      have hr1u : r12.1.getD u.1 0 = 0 := by
        rcases h012_1 u.1 (hT.sub_m u.1 u.2) with h | h | h
        · exact h
        · exfalso
          have hlf := (h1ok1 u.1 u.2 h).1
          have hrf := (h1ok1 u.1 u.2 h).2.1
          have := (hT.toRootedTree_leaf_iff u).mpr ⟨hlf, hrf⟩
          rw [huv] at this; simp at this
        · exfalso
          apply hu_nr; simp only [rakeParents, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [(hpres u.1 (hT.sub_m u.1 u.2) (by wr_omega)).1, h]
      have hr1v : r12.1.getD v.1 0 = 0 := by
        rcases h012_1 v.1 (hT.sub_m v.1 v.2) with h | h | h
        · exact h
        · exfalso
          have hpar_v : cPar.getD v.1 m = u.1 :=
            (hT.par_iff_ch u.1 u.2 v.1 v.2).mpr
              ((hT.toRootedTree_mem_children_iff u v).mp (by rw [huv]; exact Finset.mem_singleton_self v))
          have hp2_1 : r12.1.getD u.1 0 = 2 := by
            have := (h1ok1 v.1 v.2 h).2.2.2.1; rwa [hpar_v] at this
          rw [hp2_1] at hr1u; cases hr1u
        · exfalso
          apply hv_nr; simp only [rakeParents, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [(hpres v.1 (hT.sub_m v.1 v.2) (by wr_omega)).1, h]
      obtain ⟨j, hj, hju⟩ := (hmem_iff u.1).mp u.2
      have hdisj := hmax j hj (by rw [hju, huc]; exact hT.sub_m v.1 v.2) (by rwa [hju]) (by rwa [hju, huc])
      rw [hju, huc] at hdisj
      rcases hdisj with hu3 | hu4 | hv3 | hv4
      · refine ⟨(u, ⟨r22.2.getD u.1 m, (h3ok u.1 u.2 hu3).1⟩), ?_, Or.inl rfl⟩
        exact Finset.mem_image.mpr ⟨⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu3⟩⟩, Finset.mem_attach _ _, rfl⟩
      · obtain ⟨_, hpa, hp3, hpp⟩ := h4ok u.1 u.2 hu4
        refine ⟨(⟨cPar.getD u.1 m, hpa⟩, ⟨r22.2.getD (cPar.getD u.1 m) m, (h3ok _ hpa hp3).1⟩), ?_, Or.inr (Or.inl (Subtype.ext hpp))⟩
        exact Finset.mem_image.mpr ⟨⟨⟨cPar.getD u.1 m, hpa⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp3⟩⟩, Finset.mem_attach _ _, rfl⟩
      · refine ⟨(v, ⟨r22.2.getD v.1 m, (h3ok v.1 v.2 hv3).1⟩), ?_, Or.inr (Or.inr (Or.inl rfl))⟩
        exact Finset.mem_image.mpr ⟨⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv3⟩⟩, Finset.mem_attach _ _, rfl⟩
      · obtain ⟨_, hpa, hp3, hpp⟩ := h4ok v.1 v.2 hv4
        refine ⟨(⟨cPar.getD v.1 m, hpa⟩, ⟨r22.2.getD (cPar.getD v.1 m) m, (h3ok _ hpa hp3).1⟩), ?_, Or.inr (Or.inr (Or.inr (Subtype.ext hpp)))⟩
        exact Finset.mem_image.mpr ⟨⟨⟨cPar.getD v.1 m, hpa⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp3⟩⟩, Finset.mem_attach _ _, rfl⟩)
  rw [hrP_card, hcP_card, hcard_fin] at hsix
  -- Root always survives!
  obtain ⟨r, hr_a, hr_par, _⟩ := hT.root_unique
  have hr_m : cPar.getD r m = m := (hr_par r hr_a).mpr rfl
  have hr_ne1 : r22.1.getD r 0 ≠ 1 := fun h => by
    have := (h1ok1 r hr_a (h1eq r (hT.sub_m r hr_a) h)).2.2.1; wr_omega
  have hr_ne4 : r22.1.getD r 0 ≠ 4 := fun h => by
    have := (h4ok r hr_a h).1; wr_omega
  have hr_keep : r ∈ Skeep := Finset.mem_filter.mpr ⟨hr_a, by
    have hle : r22.1.getD r 0 ≤ 4 := hle4 r (hT.sub_m r hr_a); wr_omega⟩
  have hkeep_pos : 1 ≤ Skeep.card := Finset.card_pos.mpr ⟨r, hr_keep⟩
  -- Reset arrays equal `List.replicate m 0` and `List.replicate m m`!
  have hcomp_lens := rcCompactStep_lengths m active r22.1 r22.2 hr2l hp2l alive
  have hreset_r : comp.2.1 = List.replicate m 0 := by
    apply List.ext_getElem (by rw [hcomp_lens.2.1, List.length_replicate])
    intro x hx _
    have hxm : x < m := by rw [← hcomp_lens.2.1]; exact hx
    rw [List.getElem_replicate, ← List.getD_eq_getElem _ 0 hx, hr_c x hxm]
    split_ifs with h
    · rfl
    · exact (hout2 x (fun hxm => h ((hmem_iff x).mp hxm))).1
  have hreset_p : comp.2.2 = List.replicate m m := by
    apply List.ext_getElem (by rw [hcomp_lens.2.2, List.length_replicate])
    intro x hx _
    have hxm : x < m := by rw [← hcomp_lens.2.2]; exact hx
    rw [List.getElem_replicate, ← List.getD_eq_getElem _ m hx, hp_c x hxm]
    split_ifs with h
    · rfl
    · exact (hout2 x (fun hxm => h ((hmem_iff x).mp hxm))).2
  have hR_eq : R = S2.card := rfl
  have hC_eq : C = S3.card := rfl
  exact ⟨by wr_omega, hsix, by wr_omega, hreset_r, hreset_p⟩

end MarkingSpec

end MinorDecomp.Dyn
