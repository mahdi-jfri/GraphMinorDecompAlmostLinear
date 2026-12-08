module

public import MinorDecomp.Dyn.WramZetaEval
public import MinorDecomp.Dyn.WramClAutWrap

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Per-Node `zetaDP` Transition Loops (`zetaStepApp`, `zetaStepLeaf`, `zetaStepOne`, `zetaStepTwo`)

Implements and verifies the four per-node transition loops for the bottom-up `zetaDP` dynamic
program of `[Dyn2023, Lemma 4.23, App. A.3]`, connecting the mathematical DP `zetaDP`
(`ClosureQuery.lean`) to its `BKCharIso`-closed flat-array representation (`ZetaTableRep`,
`WramClosureDP.lean`):

* **Section 1 (`ZetaDPTableMath`):**
  - `zetaDPIso`: `BKCharIso`-closure of `zetaDP` at every node; agrees identically with `zetaDP`
    at the root (`zetaDPIso_root_eq_zetaDP`) and satisfies exact appendix / leaf / 1-child /
    2-child recurrences (`zetaDPIso_appendix`, `zetaDPIso_leaf`, `zetaDPIso_one_child`,
    `zetaDPIso_two_children`).
  - `zetaTableRep_length_le`: any `ZetaTableRep` table over adhesion `|adh| ≤ ℓ + 1` has at most
    `zetaMaxEntries tw W ℓ` entries.
  - Pure batch-insert fold specifications (`zetaStepAppFn`, `zetaStepLeafFn`, `zetaStepOneFn`,
    `zetaStepTwoInnerFn`, `zetaStepTwoFn`) proved equal to `zetaDPIso`.
* **Section 2 (`ZetaStepProcs`):**
  - `zetaStepApp`: loops over `pClRow` calling `zetaEvalAppOne` + `zetaInsertBatch`.
  - `zetaStepLeaf`: calls `zetaEvalLeaf` + `zetaInsertBatch`.
  - `zetaStepOne`: loops over child table `pTabY` calling `zetaEvalOneCand` + `zetaInsertBatch`.
  - `zetaStepTwoInner` & `zetaStepTwo`: nested loop over `pTabY × pTabZ` calling
    `zetaEvalTwoCand` + `zetaInsertBatch`.
  - Composed deterministic module `zetaStepMod` (`zetaStepMod_noRand`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical

/-! ## Section 1: `zetaDPIso`, Capacity Bound, and Pure Step Models -/

section ZetaDPTableMath

/-- `bkAutomaton.trans` is invariant under `BKCharIso` on its child input state(s). -/
lemma bkAutomaton_trans_iso_in {w W : ℕ} {B X Y Z : Finset ℕ} {J : Finset (Sym2 ℕ)}
    {q₁ q₁' q : BKState w W} {oq₂ oq₂' : Option (BKState w W)}
    (h1 : BKCharIso q₁ q₁')
    (h2 : match oq₂, oq₂' with
      | none, none => True
      | some a, some b => BKCharIso a b
      | _, _ => False) :
    (bkAutomaton w W).trans B X Y Z J q₁ oq₂ q ↔
      (bkAutomaton w W).trans B X Y Z J q₁' oq₂' q := by
  cases oq₂ <;> cases oq₂'
  · dsimp only [bkAutomaton]
    constructor
    · rintro ⟨hX, hY, qB, hqB, hcov, hle, hq⟩
      exact ⟨hX, hY, qB, hqB, hcov, (bkCharIso_bkCharLe_iff h1 (bkCharIso_refl _)).mp hle, hq⟩
    · rintro ⟨hX, hY, qB, hqB, hcov, hle, hq⟩
      exact ⟨hX, hY, qB, hqB, hcov, (bkCharIso_bkCharLe_iff h1 (bkCharIso_refl _)).mpr hle, hq⟩
  · exact False.elim h2
  · exact False.elim h2
  · dsimp only [bkAutomaton] at h2 ⊢
    constructor
    · rintro ⟨hX, hY, hZ, qyB, qzB, qB, hqyB, hqzB, hqB, hcov, hle1, hle2, hjoin, hq⟩
      exact ⟨hX, hY, hZ, qyB, qzB, qB, hqyB, hqzB, hqB, hcov,
        (bkCharIso_bkCharLe_iff h1 (bkCharIso_refl _)).mp hle1,
        (bkCharIso_bkCharLe_iff h2 (bkCharIso_refl _)).mp hle2, hjoin, hq⟩
    · rintro ⟨hX, hY, hZ, qyB, qzB, qB, hqyB, hqzB, hqB, hcov, hle1, hle2, hjoin, hq⟩
      exact ⟨hX, hY, hZ, qyB, qzB, qB, hqyB, hqzB, hqB, hcov,
        (bkCharIso_bkCharLe_iff h1 (bkCharIso_refl _)).mpr hle1,
        (bkCharIso_bkCharLe_iff h2 (bkCharIso_refl _)).mpr hle2, hjoin, hq⟩

/-- `BKCharIso`-closure of `zetaDP` at every node `x`. -/
noncomputable def zetaDPIso {V : Type*} [Fintype V] [DecidableEq V]
    (c k ℓ : ℕ) (AT : AnnotatedTD V) (hbin : AT.tree.IsBinary)
    (Tpref : Finset V) (repMap : V → ClosureState)
    (x : V) (q : BKState (2 * k + 1) (c + ℓ)) (W : Finset (Sym2 ℕ)) : DPVal :=
  (Finset.univ.filter fun q' => BKCharIso q q').inf fun q' =>
    zetaDP c k ℓ AT hbin Tpref repMap x q' W

lemma zetaDPIso_iso_inv {V : Type*} [Fintype V] [DecidableEq V]
    (c k ℓ : ℕ) (AT : AnnotatedTD V) (hbin : AT.tree.IsBinary)
    (Tpref : Finset V) (repMap : V → ClosureState) (x : V)
    (q₁ q₂ : BKState (2 * k + 1) (c + ℓ)) (W : Finset (Sym2 ℕ)) (h : BKCharIso q₁ q₂) :
    zetaDPIso c k ℓ AT hbin Tpref repMap x q₁ W =
      zetaDPIso c k ℓ AT hbin Tpref repMap x q₂ W := by
  unfold zetaDPIso
  congr 1; ext q'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h1 => bkCharIso_trans (bkCharIso_symm h) h1, fun h2 => bkCharIso_trans h h2⟩

/-- At the root accepting state `emptyBKState`, `zetaDPIso` equals `zetaDP` identically. -/
theorem zetaDPIso_root_eq_zetaDP {V : Type*} [Fintype V] [DecidableEq V]
    (c k ℓ : ℕ) (AT : AnnotatedTD V) (hbin : AT.tree.IsBinary)
    (Tpref : Finset V) (repMap : V → ClosureState) (x : V) (W : Finset (Sym2 ℕ)) :
    zetaDPIso c k ℓ AT hbin Tpref repMap x (emptyBKState (2 * k + 1) (c + ℓ)) W =
      zetaDP c k ℓ AT hbin Tpref repMap x (emptyBKState (2 * k + 1) (c + ℓ)) W := by
  unfold zetaDPIso
  have hsing : (Finset.univ.filter fun q' => BKCharIso (emptyBKState (2 * k + 1) (c + ℓ)) q') =
      {emptyBKState (2 * k + 1) (c + ℓ)} := by
    ext q'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => bkCharIso_empty_iff.mp (bkCharIso_symm h), fun h => h ▸ bkCharIso_refl _⟩
  rw [hsing, Finset.inf_singleton]

lemma zetaDPIso_le_zetaDP {V : Type*} [Fintype V] [DecidableEq V]
    (c k ℓ : ℕ) (AT : AnnotatedTD V) (hbin : AT.tree.IsBinary)
    (Tpref : Finset V) (repMap : V → ClosureState) (x : V)
    (q : BKState (2 * k + 1) (c + ℓ)) (W : Finset (Sym2 ℕ)) :
    zetaDPIso c k ℓ AT hbin Tpref repMap x q W ≤
      zetaDP c k ℓ AT hbin Tpref repMap x q W :=
  Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, bkCharIso_refl q⟩)

lemma dpAdd_mono_left {a₁ a₂ b : DPVal} (h : a₁ ≤ a₂) : dpAdd a₁ b ≤ dpAdd a₂ b := by
  cases a₁ using WithTop.recTopCoe with
  | top =>
    cases a₂ using WithTop.recTopCoe with
    | top => exact le_rfl
    | coe p₂ => exact absurd (top_le_iff.mp h) WithTop.coe_ne_top
  | coe p₁ =>
    cases a₂ using WithTop.recTopCoe with
    | top => exact le_top
    | coe p₂ =>
      cases b using WithTop.recTopCoe with
      | top => exact le_top
      | coe q =>
        change dpVal ((ofLex p₁).1 + (ofLex q).1) ((ofLex p₁).2 + (ofLex q).2) ≤
          dpVal ((ofLex p₂).1 + (ofLex q).1) ((ofLex p₂).2 + (ofLex q).2)
        have hp : (ofLex p₁).1 < (ofLex p₂).1 ∨ ((ofLex p₁).1 = (ofLex p₂).1 ∧ (ofLex p₁).2 ≤ (ofLex p₂).2) :=
          dpVal_le_dpVal_iff.mp h
        rw [dpVal_le_dpVal_iff]; wr_omega

lemma dpAdd_mono_right {a b₁ b₂ : DPVal} (h : b₁ ≤ b₂) : dpAdd a b₁ ≤ dpAdd a b₂ := by
  cases b₁ using WithTop.recTopCoe with
  | top =>
    cases b₂ using WithTop.recTopCoe with
    | top => exact le_rfl
    | coe q₂ => exact absurd (top_le_iff.mp h) WithTop.coe_ne_top
  | coe q₁ =>
    cases b₂ using WithTop.recTopCoe with
    | top => cases a using WithTop.recTopCoe <;> exact le_top
    | coe q₂ =>
      cases a using WithTop.recTopCoe with
      | top => exact le_top
      | coe p =>
        change dpVal ((ofLex p).1 + (ofLex q₁).1) ((ofLex p).2 + (ofLex q₁).2) ≤
          dpVal ((ofLex p).1 + (ofLex q₂).1) ((ofLex p).2 + (ofLex q₂).2)
        have hq : (ofLex q₁).1 < (ofLex q₂).1 ∨ ((ofLex q₁).1 = (ofLex q₂).1 ∧ (ofLex q₁).2 ≤ (ofLex q₂).2) :=
          dpVal_le_dpVal_iff.mp h
        rw [dpVal_le_dpVal_iff]; wr_omega

lemma dpVal_eq_inf_witness {α : Type*} [DecidableEq α] {S : Finset α} {f : α → DPVal}
    {v : DPVal} (h : S.inf f = v) (hne : v ≠ ⊤) :
    ∃ a ∈ S, f a = v := by
  have hS : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.inf_empty] at h
    exact hne h.symm
  obtain ⟨a, ha, hmin⟩ := Finset.exists_mem_eq_inf S hS f
  exact ⟨a, ha, hmin.symm.trans h⟩

private lemma bkDet_init_iff {w W : ℕ} {BG : BoundariedGraph} {q : BKState w W} :
    q ∈ (bkAutomatonDet w W).init BG ↔ (bkAutomaton w W).init BG q := by
  simp only [bkAutomatonDet, NondetTDAutomaton.determinize, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma bkDet_trans1_iff {w W : ℕ} {B X Y : Finset ℕ} {J : Finset (Sym2 ℕ)}
    {qy q : BKState w W} :
    q ∈ (bkAutomatonDet w W).trans B X Y ∅ J {qy} none ↔
      (bkAutomaton w W).trans B X Y ∅ J qy none q := by
  simp only [bkAutomatonDet, NondetTDAutomaton.determinize, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_singleton, exists_eq_left]

private lemma bkDet_trans2_iff {w W : ℕ} {B X Y Z : Finset ℕ} {J : Finset (Sym2 ℕ)}
    {qy qz q : BKState w W} :
    q ∈ (bkAutomatonDet w W).trans B X Y Z J {qy} (some {qz}) ↔
      (bkAutomaton w W).trans B X Y Z J qy (some qz) q := by
  simp only [bkAutomatonDet, NondetTDAutomaton.determinize, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_singleton, exists_eq_left]
  rw [bkAutomaton_isSymmetric w W B X Z Y J qz qy q, or_self]

lemma zetaDPIso_appendix {V : Type*} [Fintype V] [DecidableEq V]
    (c k ℓ : ℕ) (AT : AnnotatedTD V) (hbin : AT.tree.IsBinary)
    (Tpref : Finset V) (repMap : V → ClosureState) {x : V} (hx : x ∈ AT.tree.appendices Tpref)
    (q : BKState (2 * k + 1) (c + ℓ)) (W : Finset (Sym2 ℕ)) :
    zetaDPIso c k ℓ AT hbin Tpref repMap x q W =
      ((repMap x).filter fun p =>
        ∃ hsub : AT.adhesion x ⊆ p.2.verts,
          p.2.edges ∩ pairFinset (AT.adhesion x) = W ∧
          ∃ q' ∈ (bkAutomatonDet (2 * k + 1) (c + ℓ)).init (appendixLeafBG AT x p.2 hsub),
            BKCharIso q q').inf fun p =>
        let s := (p.2.verts \ AT.adhesion x).card
        dpVal s (p.1 + AT.tree.depth x * s) := by
  apply le_antisymm
  · refine Finset.le_inf fun p hp => ?_
    obtain ⟨hpR, hsub, hW, q', hq', hiso⟩ := Finset.mem_filter.mp hp
    have hq'_init : (bkAutomaton (2 * k + 1) (c + ℓ)).init (appendixLeafBG AT x p.2 hsub) q' :=
      bkDet_init_iff.mp hq'
    calc zetaDPIso c k ℓ AT hbin Tpref repMap x q W
        ≤ zetaDP c k ℓ AT hbin Tpref repMap x q' W :=
          Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiso⟩)
      _ ≤ _ := by
          rw [zetaDP_appendix c k ℓ AT hbin Tpref repMap hx]
          exact Finset.inf_le (Finset.mem_filter.mpr ⟨hpR, hsub, hW, hq'_init⟩)
  · refine Finset.le_inf fun q' hq' => ?_
    have hiso : BKCharIso q q' := (Finset.mem_filter.mp hq').2
    rw [zetaDP_appendix c k ℓ AT hbin Tpref repMap hx]
    refine Finset.le_inf fun p hp => ?_
    obtain ⟨hpR, hsub, hW, hinit⟩ := Finset.mem_filter.mp hp
    exact Finset.inf_le (Finset.mem_filter.mpr ⟨hpR, hsub, hW, q', bkDet_init_iff.mpr hinit, hiso⟩)

lemma zetaDPIso_leaf {V : Type*} [Fintype V] [DecidableEq V]
    (c k ℓ : ℕ) (AT : AnnotatedTD V) (hbin : AT.tree.IsBinary)
    (Tpref : Finset V) (repMap : V → ClosureState) {x : V}
    (hx : x ∉ AT.tree.appendices Tpref) (h0 : AT.tree.children x = ∅)
    (q : BKState (2 * k + 1) (c + ℓ)) (W : Finset (Sym2 ℕ)) :
    zetaDPIso c k ℓ AT hbin Tpref repMap x q W =
      if W = ∅ ∧ ∃ q' ∈ (bkAutomatonDet (2 * k + 1) (c + ℓ)).init (prefixLeafBG AT x),
        BKCharIso q q' then dpVal 0 0 else ⊤ := by
  by_cases hcond : W = ∅ ∧ ∃ q' ∈ (bkAutomatonDet (2 * k + 1) (c + ℓ)).init (prefixLeafBG AT x), BKCharIso q q'
  · rw [ite_eq_left_iff.mpr fun hc => absurd hcond hc]
    obtain ⟨hW, q', hq', hiso⟩ := hcond
    have hinit : (bkAutomaton (2 * k + 1) (c + ℓ)).init (prefixLeafBG AT x) q' := bkDet_init_iff.mp hq'
    apply le_antisymm
    · calc zetaDPIso c k ℓ AT hbin Tpref repMap x q W
          ≤ zetaDP c k ℓ AT hbin Tpref repMap x q' W :=
            Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiso⟩)
        _ = dpVal 0 0 := by rw [zetaDP_leaf c k ℓ AT hbin Tpref repMap hx h0]; simp [hW, hinit]
    · refine Finset.le_inf fun q'' _ => ?_
      rw [zetaDP_leaf c k ℓ AT hbin Tpref repMap hx h0]
      by_cases h2 : W = ∅ ∧ (bkAutomaton (2 * k + 1) (c + ℓ)).init (prefixLeafBG AT x) q''
      · rw [ite_eq_left_iff.mpr fun hc => absurd h2 hc]
      · rw [ite_eq_right_iff.mpr fun hc => absurd hc h2]; exact le_top
  · rw [ite_eq_right_iff.mpr fun hc => absurd hc hcond]
    apply le_antisymm le_top
    refine Finset.le_inf fun q'' hq'' => ?_
    have hiso : BKCharIso q q'' := (Finset.mem_filter.mp hq'').2
    rw [zetaDP_leaf c k ℓ AT hbin Tpref repMap hx h0]
    have hnot : ¬ (W = ∅ ∧ (bkAutomaton (2 * k + 1) (c + ℓ)).init (prefixLeafBG AT x) q'') := by
      rintro ⟨hW, hinit⟩
      exact hcond ⟨hW, q'', bkDet_init_iff.mpr hinit, hiso⟩
    simp only [hnot, ↓reduceIte, le_rfl]

lemma zetaDPIso_one_child {V : Type*} [Fintype V] [DecidableEq V]
    (c k ℓ : ℕ) (AT : AnnotatedTD V) (hbin : AT.tree.IsBinary)
    (Tpref : Finset V) (repMap : V → ClosureState) {x y : V}
    (hx : x ∉ AT.tree.appendices Tpref) (h1 : AT.tree.children x = {y})
    (q : BKState (2 * k + 1) (c + ℓ)) (W : Finset (Sym2 ℕ)) :
    zetaDPIso c k ℓ AT hbin Tpref repMap x q W =
      ((Finset.univ.product (pairFinset (AT.adhesion y)).powerset).filter fun p =>
        p.2 ∩ pairFinset (AT.adhesion x) = W ∧
        ∃ q' ∈ (bkAutomatonDet (2 * k + 1) (c + ℓ)).trans (AT.bag x) (AT.adhesion x) (AT.adhesion y) ∅
          (AT.edges x ∪ (p.2 \ pairFinset (AT.adhesion x))) {p.1} none,
          BKCharIso q q').inf fun p =>
        zetaDPIso c k ℓ AT hbin Tpref repMap y p.1 p.2 := by
  apply le_antisymm
  · refine Finset.le_inf fun p hp => ?_
    simp only [Finset.mem_filter] at hp
    rcases hp with ⟨hpU, hW, q', hq', hiso⟩
    have htr := bkDet_trans1_iff.mp hq'
    refine Finset.le_inf fun qy' hqy' => ?_
    have hiso_y : BKCharIso p.1 qy' := (Finset.mem_filter.mp hqy').2
    have htr' := (bkAutomaton_trans_iso_in (oq₂ := none) (oq₂' := none) hiso_y trivial).mp htr
    have hmem : (qy', p.2) ∈ (Finset.univ.product (pairFinset (AT.adhesion y)).powerset).filter fun p' =>
        p'.2 ∩ pairFinset (AT.adhesion x) = W ∧
        (bkAutomaton (2 * k + 1) (c + ℓ)).trans (AT.bag x) (AT.adhesion x) (AT.adhesion y) ∅
          (AT.edges x ∪ (p'.2 \ pairFinset (AT.adhesion x))) p'.1 none q' :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, (Finset.mem_product.mp hpU).2⟩, hW, htr'⟩
    calc zetaDPIso c k ℓ AT hbin Tpref repMap x q W
        ≤ zetaDP c k ℓ AT hbin Tpref repMap x q' W :=
          Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiso⟩)
      _ ≤ zetaDP c k ℓ AT hbin Tpref repMap y qy' p.2 := by
          rw [zetaDP_one_child c k ℓ AT hbin Tpref repMap hx h1]
          exact Finset.inf_le hmem
  · refine Finset.le_inf fun q' hq' => ?_
    have hiso : BKCharIso q q' := (Finset.mem_filter.mp hq').2
    rw [zetaDP_one_child c k ℓ AT hbin Tpref repMap hx h1]
    refine Finset.le_inf fun p hp => ?_
    simp only [Finset.mem_filter] at hp
    rcases hp with ⟨hpU, hW, htr⟩
    have hmem : p ∈ (Finset.univ.product (pairFinset (AT.adhesion y)).powerset).filter fun p' =>
        p'.2 ∩ pairFinset (AT.adhesion x) = W ∧
        ∃ q'' ∈ (bkAutomatonDet (2 * k + 1) (c + ℓ)).trans (AT.bag x) (AT.adhesion x)
          (AT.adhesion y) ∅ (AT.edges x ∪ (p'.2 \ pairFinset (AT.adhesion x))) {p'.1} none,
          BKCharIso q q'' := by
      simp only [Finset.mem_filter]
      exact ⟨hpU, hW, q', bkDet_trans1_iff.mpr htr, hiso⟩
    exact le_trans (Finset.inf_le hmem) (zetaDPIso_le_zetaDP c k ℓ AT hbin Tpref repMap y p.1 p.2)

lemma zetaDPIso_two_children {V : Type*} [Fintype V] [DecidableEq V]
    (c k ℓ : ℕ) (AT : AnnotatedTD V) (hbin : AT.tree.IsBinary)
    (Tpref : Finset V) (repMap : V → ClosureState) {x y z : V}
    (hx : x ∉ AT.tree.appendices Tpref) (hne : y ≠ z) (h2 : AT.tree.children x = {y, z})
    (q : BKState (2 * k + 1) (c + ℓ)) (W : Finset (Sym2 ℕ)) :
    zetaDPIso c k ℓ AT hbin Tpref repMap x q W =
      (((Finset.univ.product (pairFinset (AT.adhesion y)).powerset).product
        (Finset.univ.product (pairFinset (AT.adhesion z)).powerset)).filter fun p =>
        (p.1.2 ∪ p.2.2) ∩ pairFinset (AT.adhesion x) = W ∧
        ∃ q' ∈ (bkAutomatonDet (2 * k + 1) (c + ℓ)).trans (AT.bag x) (AT.adhesion x)
          (AT.adhesion y) (AT.adhesion z)
          (AT.edges x ∪ ((p.1.2 ∪ p.2.2) \ pairFinset (AT.adhesion x)))
          {p.1.1} (some {p.2.1}),
          BKCharIso q q').inf fun p =>
        dpAdd (zetaDPIso c k ℓ AT hbin Tpref repMap y p.1.1 p.1.2)
          (zetaDPIso c k ℓ AT hbin Tpref repMap z p.2.1 p.2.2) := by
  apply le_antisymm
  · refine Finset.le_inf fun p hp => ?_
    simp only [Finset.mem_filter] at hp
    rcases hp with ⟨hpU, hW, q', hq', hiso⟩
    have htr := bkDet_trans2_iff.mp hq'
    cases hy : zetaDPIso c k ℓ AT hbin Tpref repMap y p.1.1 p.1.2 using WithTop.recTopCoe with
    | top => exact le_top
    | coe vy =>
      cases hz : zetaDPIso c k ℓ AT hbin Tpref repMap z p.2.1 p.2.2 using WithTop.recTopCoe with
      | top => exact le_top
      | coe vz =>
        obtain ⟨qy', hqy', hvy⟩ := dpVal_eq_inf_witness hy WithTop.coe_ne_top
        obtain ⟨qz', hqz', hvz⟩ := dpVal_eq_inf_witness hz WithTop.coe_ne_top
        have htr' := (bkAutomaton_trans_iso_in (oq₂ := some p.2.1) (oq₂' := some qz')
          (Finset.mem_filter.mp hqy').2 (Finset.mem_filter.mp hqz').2).mp htr
        have hmem_p : ((qy', p.1.2), (qz', p.2.2)) ∈
            ((Finset.univ.product (pairFinset (AT.adhesion y)).powerset).product
              (Finset.univ.product (pairFinset (AT.adhesion z)).powerset)).filter fun p' =>
              (p'.1.2 ∪ p'.2.2) ∩ pairFinset (AT.adhesion x) = W ∧
              (bkAutomaton (2 * k + 1) (c + ℓ)).trans (AT.bag x) (AT.adhesion x)
                (AT.adhesion y) (AT.adhesion z)
                (AT.edges x ∪ ((p'.1.2 ∪ p'.2.2) \ pairFinset (AT.adhesion x)))
                p'.1.1 (some p'.2.1) q' :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, (Finset.mem_product.mp (Finset.mem_product.mp hpU).1).2⟩,
             Finset.mem_product.mpr ⟨Finset.mem_univ _, (Finset.mem_product.mp (Finset.mem_product.mp hpU).2).2⟩⟩,
            hW, htr'⟩
        calc zetaDPIso c k ℓ AT hbin Tpref repMap x q W
            ≤ zetaDP c k ℓ AT hbin Tpref repMap x q' W :=
              Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiso⟩)
          _ ≤ dpAdd (zetaDP c k ℓ AT hbin Tpref repMap y qy' p.1.2)
                (zetaDP c k ℓ AT hbin Tpref repMap z qz' p.2.2) := by
              rw [zetaDP_two_children c k ℓ AT hbin Tpref repMap hx hne h2]
              exact Finset.inf_le hmem_p
          _ = dpAdd (vy : DPVal) (vz : DPVal) := by rw [hvy, hvz]
  · refine Finset.le_inf fun q' hq' => ?_
    have hiso : BKCharIso q q' := (Finset.mem_filter.mp hq').2
    rw [zetaDP_two_children c k ℓ AT hbin Tpref repMap hx hne h2]
    refine Finset.le_inf fun p hp => ?_
    simp only [Finset.mem_filter] at hp
    rcases hp with ⟨hpU, hW, htr⟩
    have hmem : p ∈ ((Finset.univ.product (pairFinset (AT.adhesion y)).powerset).product
        (Finset.univ.product (pairFinset (AT.adhesion z)).powerset)).filter fun p' =>
        (p'.1.2 ∪ p'.2.2) ∩ pairFinset (AT.adhesion x) = W ∧
        ∃ q'' ∈ (bkAutomatonDet (2 * k + 1) (c + ℓ)).trans (AT.bag x) (AT.adhesion x)
          (AT.adhesion y) (AT.adhesion z)
          (AT.edges x ∪ ((p'.1.2 ∪ p'.2.2) \ pairFinset (AT.adhesion x)))
          {p'.1.1} (some {p'.2.1}),
          BKCharIso q q'' := by
      simp only [Finset.mem_filter]
      exact ⟨hpU, hW, q', bkDet_trans2_iff.mpr htr, hiso⟩
    exact le_trans (Finset.inf_le hmem)
      (le_trans (dpAdd_mono_left (zetaDPIso_le_zetaDP c k ℓ AT hbin Tpref repMap y p.1.1 p.1.2))
        (dpAdd_mono_right (zetaDPIso_le_zetaDP c k ℓ AT hbin Tpref repMap z p.2.1 p.2.2)))

/-- `pairFinset A` has cardinality at most `A.card * A.card`. -/
lemma pairFinset_card_le (A : Finset ℕ) : (pairFinset A).card ≤ A.card * A.card := by
  unfold pairFinset
  calc (((A ×ˢ A).image fun p => s(p.1, p.2)).filter fun e => ¬ e.IsDiag).card
      ≤ ((A ×ˢ A).image fun p => s(p.1, p.2)).card := Finset.card_filter_le _ _
    _ ≤ (A ×ˢ A).card := Finset.card_image_le
    _ = A.card * A.card := Finset.card_product A A

/-- Any pairwise `¬ ZetaKeyEq` list of entries with boundary edges in `pairFinset adh`
(`adh.card ≤ ell + 1`) has length at most `zetaMaxEntries tw W ell`. -/
theorem zetaEntries_pairwise_length_le {tw W ell : ℕ} {adh : Finset ℕ}
    {es : List (ZetaEntry tw W)} (hadh : adh.card ≤ ell + 1)
    (hpw : es.Pairwise (fun a b => ¬ ZetaKeyEq a b))
    (hsub : ∀ e ∈ es, e.2.2.1 ⊆ pairFinset adh) :
    es.length ≤ zetaMaxEntries tw W ell := by
  have hpart : ∀ l : List (ZetaEntry tw W), (∀ e ∈ l, e.2.2.1 ⊆ pairFinset adh) →
      l.length = ∑ W_e ∈ (pairFinset adh).powerset, (l.filter fun e => decide (e.2.2.1 = W_e)).length := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro hlt
      have ha_mem : a.2.2.1 ∈ (pairFinset adh).powerset :=
        Finset.mem_powerset.mpr (hlt a List.mem_cons_self)
      rw [List.length_cons, ih fun e he => hlt e (List.mem_cons_of_mem a he)]
      have hstep : ∀ W_e ∈ (pairFinset adh).powerset,
          ((a :: t).filter fun e => decide (e.2.2.1 = W_e)).length =
          (if a.2.2.1 = W_e then 1 else 0) + (t.filter fun e => decide (e.2.2.1 = W_e)).length := by
        intro W_e _
        simp only [List.filter_cons]
        by_cases heq : a.2.2.1 = W_e <;> simp [heq, Nat.add_comm]
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
      have h1 : ∑ W_e ∈ (pairFinset adh).powerset, (if a.2.2.1 = W_e then 1 else 0) = 1 := by
        simp [ha_mem]
      wr_omega
  rw [hpart es hsub]
  have hfiber : ∀ W_e ∈ (pairFinset adh).powerset,
      (es.filter fun e => decide (e.2.2.1 = W_e)).length ≤ bkMaxStates tw W := by
    intro W_e _
    wr_set lW := es.filter fun e => decide (e.2.2.1 = W_e)
    have hpwW : lW.Pairwise (fun a b => ¬ ZetaKeyEq a b) := hpw.filter _
    have hmap_pw : (lW.map fun e => e.2.2.2).Pairwise (fun q₁ q₂ => ¬ BKCharIso q₁ q₂) := by
      rw [List.pairwise_map]
      have hmemW : ∀ e ∈ lW, e.2.2.1 = W_e := fun e he =>
        of_decide_eq_true (List.mem_filter.mp he).2
      refine List.Pairwise.imp_of_mem (fun {a b} ha hb hne hiso => hne ?_) hpwW
      exact ⟨(hmemW a ha).trans (hmemW b hb).symm, hiso⟩
    have hlen_eq : (lW.map fun e => e.2.2.2).length = lW.length := List.length_map _
    rw [← hlen_eq]
    exact pairwise_not_iso_length_le hmap_pw
  have hpow : (pairFinset adh).powerset.card ≤ 2 ^ ((ell + 1) * (ell + 1)) := by
    rw [Finset.card_powerset]
    exact Nat.pow_le_pow_right (by wr_omega)
      (le_trans (pairFinset_card_le adh) (Nat.mul_le_mul hadh hadh))
  calc ∑ W_e ∈ (pairFinset adh).powerset, (es.filter fun e => decide (e.2.2.1 = W_e)).length
      ≤ ∑ _W_e ∈ (pairFinset adh).powerset, bkMaxStates tw W := Finset.sum_le_sum hfiber
    _ = (pairFinset adh).powerset.card * bkMaxStates tw W := by simp
    _ ≤ 2 ^ ((ell + 1) * (ell + 1)) * bkMaxStates tw W := Nat.mul_le_mul_right _ hpow

theorem zetaTableRep_length_le {tw W ell : ℕ} {adh : Finset ℕ} {es : List (ZetaEntry tw W)}
    {zetaFn : BKState tw W → Finset (Sym2 ℕ) → DPVal}
    (hadh : adh.card ≤ ell + 1) (hrep : ZetaTableRep tw W adh es zetaFn) :
    es.length ≤ zetaMaxEntries tw W ell :=
  zetaEntries_pairwise_length_le hadh hrep.1 (fun e he => (hrep.2.1 e he).1)

lemma zetaTableRep_empty (tw W : ℕ) (adh : Finset ℕ) :
    ZetaTableRep tw W adh [] (fun _ _ => ⊤) := by
  refine ⟨List.Pairwise.nil, (fun _ h => by cases h), fun _ _ _ _ h => ?_⟩
  exact absurd h (by change ¬ (⊤ : DPVal) = dpVal _ _; simp [dpVal])

lemma zetaFnUpdateBatch_eq_set {tw W : ℕ} {s d : ℕ} {W_e : Finset (Sym2 ℕ)}
    {zetaFn : BKState tw W → Finset (Sym2 ℕ) → DPVal}
    {qs : List (BKState tw W)} {S : Finset (BKState tw W)}
    (hrep : BKStateSetRep qs S) (q : BKState tw W) (W' : Finset (Sym2 ℕ)) :
    zetaFnUpdateBatch s d W_e zetaFn qs q W' =
      if W' = W_e ∧ ∃ q' ∈ S, BKCharIso q q' then
        min (zetaFn q W') (dpVal s d)
      else zetaFn q W' := by
  rw [zetaFnUpdateBatch_eq]
  have hiff : (∃ q' ∈ qs, BKCharIso q q') ↔ (∃ q' ∈ S, BKCharIso q q') := by
    constructor
    · rintro ⟨q1, hq1, hi1⟩
      obtain ⟨q2, hq2, hi2⟩ := hrep.1 q1 hq1
      exact ⟨q2, hq2, bkCharIso_trans hi1 hi2⟩
    · rintro ⟨q2, hq2, hi2⟩
      obtain ⟨q1, hq1, hi1⟩ := hrep.2.1 q2 hq2
      exact ⟨q1, hq1, bkCharIso_trans hi2 (bkCharIso_symm hi1)⟩
  by_cases h : W' = W_e ∧ ∃ q' ∈ qs, BKCharIso q q'
  · have h' : W' = W_e ∧ ∃ q' ∈ S, BKCharIso q q' := ⟨h.1, hiff.mp h.2⟩
    rw [ite_eq_left_iff.mpr fun hc => absurd h hc, ite_eq_left_iff.mpr fun hc => absurd h' hc]
  · have h' : ¬ (W' = W_e ∧ ∃ q' ∈ S, BKCharIso q q') := fun hc => h ⟨hc.1, hiff.mpr hc.2⟩
    rw [ite_eq_right_iff.mpr fun hc => absurd hc h, ite_eq_right_iff.mpr fun hc => absurd hc h']

lemma zetaInsertBatchModel_length_le_cap {tw W ell : ℕ} {adh : Finset ℕ} {s d : ℕ}
    {W_e : Finset (Sym2 ℕ)} {es : List (ZetaEntry tw W)}
    {zetaFn : BKState tw W → Finset (Sym2 ℕ) → DPVal}
    (hadh : adh.card ≤ ell + 1)
    (hinv : ∀ q₁ q₂ W', BKCharIso q₁ q₂ → zetaFn q₁ W' = zetaFn q₂ W')
    (hrep : ZetaTableRep tw W adh es zetaFn)
    (hW : W_e ⊆ pairFinset adh) (qs : List (BKState tw W)) (i : ℕ) :
    (zetaInsertBatchModel s d W_e es (qs.take i)).length ≤ zetaMaxEntries tw W ell :=
  zetaTableRep_length_le hadh (zetaInsertBatchModel_rep hinv hrep hW (qs.take i))

private lemma list_take_succ_toFinset {α : Type*} [DecidableEq α] (l : List α) {i : ℕ} (hi : i < l.length) :
    (l.take (i + 1)).toFinset = insert (l[i]'hi) (l.take i).toFinset := by
  ext x
  rw [List.mem_toFinset, Finset.mem_insert, List.mem_toFinset, List.take_succ_eq_append_getElem hi,
    List.mem_append, List.mem_singleton, or_comm]

/-- Pure `zetaDPIso` target function over the first `i` representatives of an appendix state list `qs`. -/
noncomputable def zetaStepAppFn (tw W : ℕ) (depU : ℕ) (X : Finset ℕ)
    (qs : List (ℕ × FinGraph)) (i : ℕ) : BKState tw W → Finset (Sym2 ℕ) → DPVal :=
  fun q W_e =>
    ((qs.take i).toFinset.filter fun p =>
      ∃ hsub : X ⊆ p.2.verts,
        p.2.edges ∩ pairFinset X = W_e ∧
        ∃ q' ∈ (bkAutomatonDet tw W).init (mkLeafBG p.2.verts X p.2.edges hsub),
          BKCharIso q q').inf fun p =>
      let s := p.2.verts.card - X.card
      dpVal s (p.1 + depU * s)

lemma zetaStepAppFn_iso_inv (tw W depU : ℕ) (X : Finset ℕ) (qs : List (ℕ × FinGraph)) (i : ℕ) :
    ∀ q₁ q₂ W', BKCharIso q₁ q₂ →
      zetaStepAppFn tw W depU X qs i q₁ W' = zetaStepAppFn tw W depU X qs i q₂ W' := by
  intro q₁ q₂ W' hiso
  unfold zetaStepAppFn
  refine Finset.inf_congr ?_ fun _ _ => rfl
  ext p
  simp only [Finset.mem_filter, List.mem_toFinset]
  exact ⟨fun ⟨h1, hsub, h2, q', hq', hi⟩ => ⟨h1, hsub, h2, q', hq', bkCharIso_trans (bkCharIso_symm hiso) hi⟩,
         fun ⟨h1, hsub, h2, q', hq', hi⟩ => ⟨h1, hsub, h2, q', hq', bkCharIso_trans hiso hi⟩⟩

lemma zetaStepAppFn_zero (tw W depU : ℕ) (X : Finset ℕ) (qs : List (ℕ × FinGraph)) :
    zetaStepAppFn tw W depU X qs 0 = fun _ _ => ⊤ := by
  funext q W'; simp [zetaStepAppFn]

lemma zetaStepAppFn_succ {tw W depU : ℕ} {X : Finset ℕ} {qs : List (ℕ × FinGraph)} {i : ℕ}
    (hi : i < qs.length) (hsub : X ⊆ (qs[i]'hi).2.verts) {qsOut : List (BKState tw W)}
    (hrep : BKStateSetRep qsOut ((bkAutomatonDet tw W).init
      (mkLeafBG (qs[i]'hi).2.verts X (qs[i]'hi).2.edges hsub))) :
    let p := qs[i]'hi
    let s := p.2.verts.card - X.card
    zetaFnUpdateBatch s (p.1 + depU * s) (p.2.edges ∩ pairFinset X)
      (zetaStepAppFn tw W depU X qs i) qsOut =
    zetaStepAppFn tw W depU X qs (i + 1) := by
  intro p s
  funext q W'
  rw [zetaFnUpdateBatch_eq_set hrep]
  unfold zetaStepAppFn
  rw [list_take_succ_toFinset qs hi, Finset.filter_insert]
  by_cases hc : p.2.edges ∩ pairFinset X = W' ∧
      ∃ q' ∈ (bkAutomatonDet tw W).init (mkLeafBG p.2.verts X p.2.edges hsub), BKCharIso q q'
  · have hc' : W' = p.2.edges ∩ pairFinset X ∧
        ∃ q' ∈ (bkAutomatonDet tw W).init (mkLeafBG p.2.verts X p.2.edges hsub), BKCharIso q q' :=
      ⟨hc.1.symm, hc.2⟩
    have hce : ∃ hs : X ⊆ p.2.verts, p.2.edges ∩ pairFinset X = W' ∧
        ∃ q' ∈ (bkAutomatonDet tw W).init (mkLeafBG p.2.verts X p.2.edges hs), BKCharIso q q' :=
      ⟨hsub, hc⟩
    rw [ite_eq_left_iff.mpr fun h => absurd hc' h, ite_eq_left_iff.mpr fun h => absurd hce h,
      Finset.inf_insert, min_comm]
  · have hc' : ¬ (W' = p.2.edges ∩ pairFinset X ∧
        ∃ q' ∈ (bkAutomatonDet tw W).init (mkLeafBG p.2.verts X p.2.edges hsub), BKCharIso q q') :=
      fun h => hc ⟨h.1.symm, h.2⟩
    have hce : ¬ (∃ hs : X ⊆ p.2.verts, p.2.edges ∩ pairFinset X = W' ∧
        ∃ q' ∈ (bkAutomatonDet tw W).init (mkLeafBG p.2.verts X p.2.edges hs), BKCharIso q q') :=
      fun ⟨_, h⟩ => hc h
    rw [ite_eq_right_iff.mpr fun h => absurd h hc', ite_eq_right_iff.mpr fun h => absurd h hce]

/-- Equivalence between `zetaStepAppFn` (full list) and `zetaDPIso` at an appendix node `u`. -/
theorem zetaStepAppFn_eq_zetaDPIso {V : Type*} [Fintype V] [DecidableEq V]
    {c k ℓ : ℕ} {AT : AnnotatedTD V} {hbin : AT.tree.IsBinary}
    {Tpref : Finset V} {repMap : V → ClosureState} {u : V}
    (hu : u ∈ AT.tree.appendices Tpref) {qs : List (ℕ × FinGraph)}
    (hrep : ClStateRep c ℓ (AT.adhesion u) qs (repMap u)) :
    zetaStepAppFn (2 * k + 1) (c + ℓ) (AT.tree.depth u) (AT.adhesion u) qs qs.length =
      zetaDPIso c k ℓ AT hbin Tpref repMap u := by
  funext q W'
  rw [zetaDPIso_appendix c k ℓ AT hbin Tpref repMap hu]
  unfold zetaStepAppFn
  rw [List.take_length]
  have hmem_iff : ∀ p, p ∈ qs.toFinset ↔ p ∈ repMap u := fun p => by
    rw [List.mem_toFinset]; exact hrep.2.1 p
  have hfil : (qs.toFinset.filter fun p =>
      ∃ hsub : AT.adhesion u ⊆ p.2.verts,
        p.2.edges ∩ pairFinset (AT.adhesion u) = W' ∧
        ∃ q' ∈ (bkAutomatonDet (2 * k + 1) (c + ℓ)).init (mkLeafBG p.2.verts (AT.adhesion u) p.2.edges hsub),
          BKCharIso q q') =
      ((repMap u).filter fun p =>
        ∃ hsub : AT.adhesion u ⊆ p.2.verts,
          p.2.edges ∩ pairFinset (AT.adhesion u) = W' ∧
          ∃ q' ∈ (bkAutomatonDet (2 * k + 1) (c + ℓ)).init (appendixLeafBG AT u p.2 hsub),
            BKCharIso q q') := by
    ext p
    simp only [Finset.mem_filter, hmem_iff]
    constructor
    · rintro ⟨hpR, hsub, hW, q', hq', hiso⟩
      refine ⟨hpR, hsub, hW, q', ?_, hiso⟩
      rwa [← mkLeafBG_eq_appendixLeafBG AT u p.2 hsub]
    · rintro ⟨hpR, hsub, hW, q', hq', hiso⟩
      refine ⟨hpR, hsub, hW, q', ?_, hiso⟩
      rwa [mkLeafBG_eq_appendixLeafBG AT u p.2 hsub]
  rw [hfil]
  refine Finset.inf_congr rfl fun p hp => ?_
  have hsub := (hrep.2.2 p ((hrep.2.1 p).mpr (Finset.mem_filter.mp hp).1)).2.1
  rw [Finset.card_sdiff_of_subset hsub]

/-- Pure `zetaDPIso` target function for a prefix leaf node. -/
noncomputable def zetaStepLeafFn (tw W : ℕ) (HB : FinGraph) (X : Finset ℕ) (hX : X ⊆ HB.verts) :
    BKState tw W → Finset (Sym2 ℕ) → DPVal :=
  fun q W_e =>
    if W_e = ∅ ∧ ∃ q' ∈ (bkAutomatonDet tw W).init (mkLeafBG HB.verts X HB.edges hX),
      BKCharIso q q' then dpVal 0 0 else ⊤

lemma zetaStepLeafFn_eq_batch {tw W : ℕ} {HB : FinGraph} {X : Finset ℕ} (hX : X ⊆ HB.verts)
    {qsOut : List (BKState tw W)}
    (hrep : BKStateSetRep qsOut ((bkAutomatonDet tw W).init (mkLeafBG HB.verts X HB.edges hX))) :
    zetaFnUpdateBatch 0 0 ∅ (fun _ _ => ⊤) qsOut = zetaStepLeafFn tw W HB X hX := by
  funext q W'
  rw [zetaFnUpdateBatch_eq_set hrep]
  unfold zetaStepLeafFn
  by_cases h : W' = ∅ ∧ ∃ q' ∈ (bkAutomatonDet tw W).init (mkLeafBG HB.verts X HB.edges hX), BKCharIso q q'
  · rw [ite_eq_left_iff.mpr fun hc => absurd h hc, ite_eq_left_iff.mpr fun hc => absurd h hc, min_top_left]
  · rw [ite_eq_right_iff.mpr fun hc => absurd hc h, ite_eq_right_iff.mpr fun hc => absurd hc h]

theorem zetaStepLeafFn_eq_zetaDPIso {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {c k ℓ : ℕ} {AT : AnnotatedTD V} (hAT : AT.IsAnnotatedTD G VG) {hbin : AT.tree.IsBinary}
    {Tpref : Finset V} {repMap : V → ClosureState} {u : V}
    (hu : u ∉ AT.tree.appendices Tpref) (h0 : AT.tree.children u = ∅) :
    zetaStepLeafFn (2 * k + 1) (c + ℓ) ⟨AT.bag u, AT.edges u⟩ (AT.adhesion u)
        (AT.toRootedTD.adhesion_subset_bag u) =
      zetaDPIso c k ℓ AT hbin Tpref repMap u := by
  funext q W'
  rw [zetaDPIso_leaf c k ℓ AT hbin Tpref repMap hu h0]
  unfold zetaStepLeafFn
  rw [mkLeafBG_eq_prefixLeafBG hAT u]

/-- Pure `zetaDPIso` target function over the first `iy` entries of child table `esY` at a 1-child node. -/
noncomputable def zetaStepOneFn (tw W : ℕ) (HB : FinGraph) (X Y : Finset ℕ)
    (esY : List (ZetaEntry tw W)) (iy : ℕ) : BKState tw W → Finset (Sym2 ℕ) → DPVal :=
  fun q W_e =>
    ((esY.take iy).toFinset.filter fun ey =>
      ey.2.2.1 ∩ pairFinset X = W_e ∧
      ∃ q' ∈ (bkAutomatonDet tw W).trans HB.verts X Y ∅
        (HB.edges ∪ (ey.2.2.1 \ pairFinset X)) {ey.2.2.2} none,
        BKCharIso q q').inf fun ey => dpVal ey.1 ey.2.1

lemma zetaStepOneFn_iso_inv (tw W : ℕ) (HB : FinGraph) (X Y : Finset ℕ)
    (esY : List (ZetaEntry tw W)) (iy : ℕ) :
    ∀ q₁ q₂ W', BKCharIso q₁ q₂ →
      zetaStepOneFn tw W HB X Y esY iy q₁ W' = zetaStepOneFn tw W HB X Y esY iy q₂ W' := by
  intro q₁ q₂ W' hiso
  unfold zetaStepOneFn
  refine Finset.inf_congr ?_ fun _ _ => rfl
  ext ey
  simp only [Finset.mem_filter, List.mem_toFinset]
  exact ⟨fun ⟨h1, h2, q', hq', hi⟩ => ⟨h1, h2, q', hq', bkCharIso_trans (bkCharIso_symm hiso) hi⟩,
         fun ⟨h1, h2, q', hq', hi⟩ => ⟨h1, h2, q', hq', bkCharIso_trans hiso hi⟩⟩

lemma zetaStepOneFn_zero (tw W : ℕ) (HB : FinGraph) (X Y : Finset ℕ) (esY : List (ZetaEntry tw W)) :
    zetaStepOneFn tw W HB X Y esY 0 = fun _ _ => ⊤ := by
  funext q W'; simp [zetaStepOneFn]

lemma zetaStepOneFn_succ {tw W : ℕ} {HB : FinGraph} {X Y : Finset ℕ}
    {esY : List (ZetaEntry tw W)} {iy : ℕ} (hi : iy < esY.length)
    {qsOut : List (BKState tw W)}
    (hrep : BKStateSetRep qsOut ((bkAutomatonDet tw W).trans HB.verts X Y ∅
      (HB.edges ∪ ((esY[iy]'hi).2.2.1 \ pairFinset X)) {(esY[iy]'hi).2.2.2} none)) :
    let ey := esY[iy]'hi
    zetaFnUpdateBatch ey.1 ey.2.1 (ey.2.2.1 ∩ pairFinset X)
      (zetaStepOneFn tw W HB X Y esY iy) qsOut =
    zetaStepOneFn tw W HB X Y esY (iy + 1) := by
  intro ey
  funext q W'
  rw [zetaFnUpdateBatch_eq_set hrep]
  unfold zetaStepOneFn
  rw [list_take_succ_toFinset esY hi, Finset.filter_insert]
  dsimp only [ey]
  split_ifs with h1 h2 h2
  · rw [Finset.inf_insert, min_comm]
  · exact absurd ⟨h1.1.symm, h1.2⟩ h2
  · exact absurd ⟨h2.1.symm, h2.2⟩ h1
  · rfl

theorem zetaStepOneFn_eq_zetaDPIso {V : Type*} [Fintype V] [DecidableEq V]
    {c k ℓ : ℕ} {AT : AnnotatedTD V} {hbin : AT.tree.IsBinary}
    {Tpref : Finset V} {repMap : V → ClosureState} {u y : V}
    (hu : u ∉ AT.tree.appendices Tpref) (h1 : AT.tree.children u = {y})
    {esY : List (ZetaEntry (2 * k + 1) (c + ℓ))}
    (hrepY : ZetaTableRep (2 * k + 1) (c + ℓ) (AT.adhesion y) esY
      (zetaDPIso c k ℓ AT hbin Tpref repMap y)) :
    zetaStepOneFn (2 * k + 1) (c + ℓ) ⟨AT.bag u, AT.edges u⟩ (AT.adhesion u) (AT.adhesion y)
      esY esY.length =
      zetaDPIso c k ℓ AT hbin Tpref repMap u := by
  funext q W'
  rw [zetaDPIso_one_child c k ℓ AT hbin Tpref repMap hu h1]
  unfold zetaStepOneFn
  rw [List.take_length]
  apply le_antisymm
  · refine Finset.le_inf fun p hp => ?_
    simp only [Finset.mem_filter] at hp
    rcases hp with ⟨_, hW, q', hq', hiso⟩
    cases hz : zetaDPIso c k ℓ AT hbin Tpref repMap y p.1 p.2 using WithTop.recTopCoe with
    | top => exact le_top
    | coe v =>
      obtain ⟨ey, hey, hWy, hQy, hs, hd⟩ := hrepY.2.2 p.1 p.2 (ofLex v).1 (ofLex v).2 hz
      have htr := bkDet_trans1_iff.mp hq'
      have htr' := (bkAutomaton_trans_iso_in (oq₂ := none) (oq₂' := none) (bkCharIso_symm hQy) trivial).mp htr
      have hq'_ey : q' ∈ (bkAutomatonDet (2 * k + 1) (c + ℓ)).trans (AT.bag u) (AT.adhesion u) (AT.adhesion y) ∅
          (AT.edges u ∪ (ey.2.2.1 \ pairFinset (AT.adhesion u))) {ey.2.2.2} none := by
        rw [hWy]; exact bkDet_trans1_iff.mpr htr'
      refine (Finset.inf_le (b := ey) ?_).trans (le_of_eq (by rw [hs, hd]; rfl))
      simp only [Finset.mem_filter, List.mem_toFinset]
      exact ⟨hey, hWy ▸ hW, q', hq'_ey, hiso⟩
  · refine Finset.le_inf fun ey hey => ?_
    simp only [Finset.mem_filter, List.mem_toFinset] at hey
    rcases hey with ⟨heyM, hW, q', hq', hiso⟩
    obtain ⟨hWy_sub, hval_ey⟩ := hrepY.2.1 ey heyM
    refine (Finset.inf_le (b := (ey.2.2.2, ey.2.2.1)) ?_).trans (le_of_eq hval_ey)
    simp only [Finset.mem_filter]
    exact ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_powerset.mpr hWy_sub⟩, hW, q', hq', hiso⟩

/-- Pure `zetaDPIso` target function for one inner sweep (`iz < esZ.length`) at a fixed `ey` in a 2-child node. -/
noncomputable def zetaStepTwoInnerFn (tw W : ℕ) (HB : FinGraph) (X Y Z : Finset ℕ)
    (ey : ZetaEntry tw W) (esZ : List (ZetaEntry tw W))
    (baseFn : BKState tw W → Finset (Sym2 ℕ) → DPVal) (iz : ℕ) :
    BKState tw W → Finset (Sym2 ℕ) → DPVal :=
  fun q W_e =>
    min (baseFn q W_e)
      (((esZ.take iz).toFinset.filter fun ez =>
        (ey.2.2.1 ∪ ez.2.2.1) ∩ pairFinset X = W_e ∧
        ∃ q' ∈ (bkAutomatonDet tw W).trans HB.verts X Y Z
          (HB.edges ∪ ((ey.2.2.1 ∪ ez.2.2.1) \ pairFinset X)) {ey.2.2.2} (some {ez.2.2.2}),
          BKCharIso q q').inf fun ez => dpVal (ey.1 + ez.1) (ey.2.1 + ez.2.1))

lemma zetaStepTwoInnerFn_iso_inv {tw W : ℕ} {HB : FinGraph} {X Y Z : Finset ℕ}
    {ey : ZetaEntry tw W} {esZ : List (ZetaEntry tw W)}
    {baseFn : BKState tw W → Finset (Sym2 ℕ) → DPVal}
    (hinv : ∀ q₁ q₂ W', BKCharIso q₁ q₂ → baseFn q₁ W' = baseFn q₂ W') (iz : ℕ) :
    ∀ q₁ q₂ W', BKCharIso q₁ q₂ →
      zetaStepTwoInnerFn tw W HB X Y Z ey esZ baseFn iz q₁ W' =
      zetaStepTwoInnerFn tw W HB X Y Z ey esZ baseFn iz q₂ W' := by
  intro q₁ q₂ W' hiso
  unfold zetaStepTwoInnerFn
  rw [hinv q₁ q₂ W' hiso]
  refine congrArg (min _) (Finset.inf_congr ?_ fun _ _ => rfl)
  ext ez
  simp only [Finset.mem_filter, List.mem_toFinset]
  exact ⟨fun ⟨h1, h2, q', hq', hi⟩ => ⟨h1, h2, q', hq', bkCharIso_trans (bkCharIso_symm hiso) hi⟩,
         fun ⟨h1, h2, q', hq', hi⟩ => ⟨h1, h2, q', hq', bkCharIso_trans hiso hi⟩⟩

lemma zetaStepTwoInnerFn_zero {tw W : ℕ} {HB : FinGraph} {X Y Z : Finset ℕ}
    {ey : ZetaEntry tw W} {esZ : List (ZetaEntry tw W)}
    (baseFn : BKState tw W → Finset (Sym2 ℕ) → DPVal) :
    zetaStepTwoInnerFn tw W HB X Y Z ey esZ baseFn 0 = baseFn := by
  funext q W'; simp [zetaStepTwoInnerFn]

lemma zetaStepTwoInnerFn_succ {tw W : ℕ} {HB : FinGraph} {X Y Z : Finset ℕ}
    {ey : ZetaEntry tw W} {esZ : List (ZetaEntry tw W)}
    {baseFn : BKState tw W → Finset (Sym2 ℕ) → DPVal} {iz : ℕ} (hi : iz < esZ.length)
    {qsOut : List (BKState tw W)}
    (hrep : BKStateSetRep qsOut ((bkAutomatonDet tw W).trans HB.verts X Y Z
      (HB.edges ∪ ((ey.2.2.1 ∪ (esZ[iz]'hi).2.2.1) \ pairFinset X))
      {ey.2.2.2} (some {(esZ[iz]'hi).2.2.2}))) :
    let ez := esZ[iz]'hi
    zetaFnUpdateBatch (ey.1 + ez.1) (ey.2.1 + ez.2.1) ((ey.2.2.1 ∪ ez.2.2.1) ∩ pairFinset X)
      (zetaStepTwoInnerFn tw W HB X Y Z ey esZ baseFn iz) qsOut =
    zetaStepTwoInnerFn tw W HB X Y Z ey esZ baseFn (iz + 1) := by
  intro ez
  funext q W'
  rw [zetaFnUpdateBatch_eq_set hrep]
  unfold zetaStepTwoInnerFn
  rw [list_take_succ_toFinset esZ hi, Finset.filter_insert]
  dsimp only [ez]
  split_ifs with h1 h2 h2
  · rw [Finset.inf_insert, min_assoc, min_comm (Finset.inf _ _) (dpVal _ _)]
  · exact absurd ⟨h1.1.symm, h1.2⟩ h2
  · exact absurd ⟨h2.1.symm, h2.2⟩ h1
  · rfl

/-- Pure `zetaDPIso` target function over the first `iy` entries of `esY` paired with all `esZ`. -/
noncomputable def zetaStepTwoFn (tw W : ℕ) (HB : FinGraph) (X Y Z : Finset ℕ)
    (esY esZ : List (ZetaEntry tw W)) (iy : ℕ) : BKState tw W → Finset (Sym2 ℕ) → DPVal :=
  fun q W_e =>
    (((esY.take iy).toFinset.product esZ.toFinset).filter fun p =>
      (p.1.2.2.1 ∪ p.2.2.2.1) ∩ pairFinset X = W_e ∧
      ∃ q' ∈ (bkAutomatonDet tw W).trans HB.verts X Y Z
        (HB.edges ∪ ((p.1.2.2.1 ∪ p.2.2.2.1) \ pairFinset X)) {p.1.2.2.2} (some {p.2.2.2.2}),
        BKCharIso q q').inf fun p => dpVal (p.1.1 + p.2.1) (p.1.2.1 + p.2.2.1)

lemma zetaStepTwoFn_iso_inv (tw W : ℕ) (HB : FinGraph) (X Y Z : Finset ℕ)
    (esY esZ : List (ZetaEntry tw W)) (iy : ℕ) :
    ∀ q₁ q₂ W', BKCharIso q₁ q₂ →
      zetaStepTwoFn tw W HB X Y Z esY esZ iy q₁ W' =
      zetaStepTwoFn tw W HB X Y Z esY esZ iy q₂ W' := by
  intro q₁ q₂ W' hiso
  unfold zetaStepTwoFn
  refine Finset.inf_congr ?_ fun _ _ => rfl
  ext p
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨h1, h2, q', hq', hi⟩ => ⟨h1, h2, q', hq', bkCharIso_trans (bkCharIso_symm hiso) hi⟩,
         fun ⟨h1, h2, q', hq', hi⟩ => ⟨h1, h2, q', hq', bkCharIso_trans hiso hi⟩⟩

lemma zetaStepTwoFn_zero (tw W : ℕ) (HB : FinGraph) (X Y Z : Finset ℕ)
    (esY esZ : List (ZetaEntry tw W)) :
    zetaStepTwoFn tw W HB X Y Z esY esZ 0 = fun _ _ => ⊤ := by
  funext q W'; simp [zetaStepTwoFn]

lemma zetaStepTwoFn_succ {tw W : ℕ} {HB : FinGraph} {X Y Z : Finset ℕ}
    {esY esZ : List (ZetaEntry tw W)} {iy : ℕ} (hi : iy < esY.length) :
    zetaStepTwoInnerFn tw W HB X Y Z (esY[iy]'hi) esZ
      (zetaStepTwoFn tw W HB X Y Z esY esZ iy) esZ.length =
    zetaStepTwoFn tw W HB X Y Z esY esZ (iy + 1) := by
  funext q W'
  unfold zetaStepTwoInnerFn zetaStepTwoFn
  rw [List.take_length]
  have htake := list_take_succ_toFinset esY hi
  apply le_antisymm
  · refine Finset.le_inf fun p hp => ?_
    simp only [Finset.mem_filter] at hp
    rcases hp with ⟨hpP, hW, q', hq', hiso⟩
    rw [htake] at hpP
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpP
    rcases Finset.mem_insert.mp hp1 with hp1eq | hprev
    · rw [hp1eq]
      refine le_trans (min_le_right _ _) (Finset.inf_le (b := p.2) ?_)
      simp only [Finset.mem_filter]
      exact ⟨hp2, hp1eq ▸ hW, q', hp1eq ▸ hq', hiso⟩
    · refine le_trans (min_le_left _ _) (Finset.inf_le (b := p) ?_)
      simp only [Finset.mem_filter]
      exact ⟨Finset.mem_product.mpr ⟨hprev, hp2⟩, hW, q', hq', hiso⟩
  · refine le_min ?_ ?_
    · refine Finset.le_inf fun p hp => ?_
      simp only [Finset.mem_filter] at hp
      rcases hp with ⟨hpP, hW, q', hq', hiso⟩
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpP
      refine Finset.inf_le (b := p) ?_
      simp only [Finset.mem_filter]
      exact ⟨Finset.mem_product.mpr ⟨htake ▸ Finset.mem_insert_of_mem hp1, hp2⟩, hW, q', hq', hiso⟩
    · refine Finset.le_inf fun ez hez => ?_
      simp only [Finset.mem_filter] at hez
      rcases hez with ⟨hezM, hW, q', hq', hiso⟩
      refine Finset.inf_le (b := (esY[iy]'hi, ez)) ?_
      simp only [Finset.mem_filter]
      exact ⟨Finset.mem_product.mpr ⟨htake ▸ Finset.mem_insert_self _ _, hezM⟩, hW, q', hq', hiso⟩

theorem zetaStepTwoFn_eq_zetaDPIso {V : Type*} [Fintype V] [DecidableEq V]
    {c k ℓ : ℕ} {AT : AnnotatedTD V} {hbin : AT.tree.IsBinary}
    {Tpref : Finset V} {repMap : V → ClosureState} {u y z : V}
    (hu : u ∉ AT.tree.appendices Tpref) (hne : y ≠ z) (h2 : AT.tree.children u = {y, z})
    {esY esZ : List (ZetaEntry (2 * k + 1) (c + ℓ))}
    (hrepY : ZetaTableRep (2 * k + 1) (c + ℓ) (AT.adhesion y) esY
      (zetaDPIso c k ℓ AT hbin Tpref repMap y))
    (hrepZ : ZetaTableRep (2 * k + 1) (c + ℓ) (AT.adhesion z) esZ
      (zetaDPIso c k ℓ AT hbin Tpref repMap z)) :
    zetaStepTwoFn (2 * k + 1) (c + ℓ) ⟨AT.bag u, AT.edges u⟩ (AT.adhesion u)
      (AT.adhesion y) (AT.adhesion z) esY esZ esY.length =
      zetaDPIso c k ℓ AT hbin Tpref repMap u := by
  funext q W'
  rw [zetaDPIso_two_children c k ℓ AT hbin Tpref repMap hu hne h2]
  unfold zetaStepTwoFn
  rw [List.take_length]
  apply le_antisymm
  · refine Finset.le_inf fun p hp => ?_
    simp only [Finset.mem_filter] at hp
    rcases hp with ⟨_, hW, q', hq', hiso⟩
    cases hy : zetaDPIso c k ℓ AT hbin Tpref repMap y p.1.1 p.1.2 using WithTop.recTopCoe with
    | top => exact le_top
    | coe vy =>
      cases hz : zetaDPIso c k ℓ AT hbin Tpref repMap z p.2.1 p.2.2 using WithTop.recTopCoe with
      | top => exact le_top
      | coe vz =>
        obtain ⟨ey, hey, hWy, hQy, hsy, hdy⟩ := hrepY.2.2 p.1.1 p.1.2 (ofLex vy).1 (ofLex vy).2 hy
        obtain ⟨ez, hez, hWz, hQz, hsz, hdz⟩ := hrepZ.2.2 p.2.1 p.2.2 (ofLex vz).1 (ofLex vz).2 hz
        have htr := bkDet_trans2_iff.mp hq'
        have htr' := (bkAutomaton_trans_iso_in (oq₂ := some p.2.1) (oq₂' := some ez.2.2.2)
          (bkCharIso_symm hQy) (bkCharIso_symm hQz)).mp htr
        have hq'_e : q' ∈ (bkAutomatonDet (2 * k + 1) (c + ℓ)).trans (AT.bag u) (AT.adhesion u)
            (AT.adhesion y) (AT.adhesion z)
            (AT.edges u ∪ ((ey.2.2.1 ∪ ez.2.2.1) \ pairFinset (AT.adhesion u)))
            {ey.2.2.2} (some {ez.2.2.2}) := by
          rw [hWy, hWz]; exact bkDet_trans2_iff.mpr htr'
        refine (Finset.inf_le (b := (ey, ez)) ?_).trans (le_of_eq (by rw [hsy, hdy, hsz, hdz]; rfl))
        simp only [Finset.mem_filter]
        exact ⟨Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hey, List.mem_toFinset.mpr hez⟩,
          hWy ▸ hWz ▸ hW, q', hq'_e, hiso⟩
  · refine Finset.le_inf fun p hp => ?_
    simp only [Finset.mem_filter] at hp
    rcases hp with ⟨hpP, hW, q', hq', hiso⟩
    obtain ⟨heyM, hezM⟩ := Finset.mem_product.mp hpP
    obtain ⟨hWy_sub, hval_ey⟩ := hrepY.2.1 p.1 (List.mem_toFinset.mp heyM)
    obtain ⟨hWz_sub, hval_ez⟩ := hrepZ.2.1 p.2 (List.mem_toFinset.mp hezM)
    refine (Finset.inf_le (b := ((p.1.2.2.2, p.1.2.2.1), (p.2.2.2.2, p.2.2.2.1))) ?_).trans
      (le_of_eq (by rw [hval_ey, hval_ez]; exact dpAdd_dpVal _ _ _ _))
    simp only [Finset.mem_filter]
    exact ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_powerset.mpr hWy_sub⟩,
       Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_powerset.mpr hWz_sub⟩⟩,
      hW, q', hq', hiso⟩

/-- Upper bound for `zetaInsertBatch` cost with `cap = capTab` and `|qs| ≤ bkMaxStates`. -/
def zetaInsBatCostCap (tw W ell capTab : ℕ) : ℕ :=
  (ell + 1) * (ell + 1) +
  bkMaxStates tw W * ((capTab + 1) *
    (zetaIsoCost tw W + (ell + 1) * (ell + 1) + bkStateWords tw W + 1)) + 1

lemma zetaInsBatCostCap_pos (tw W ell capTab : ℕ) : 1 ≤ zetaInsBatCostCap tw W ell capTab := by
  unfold zetaInsBatCostCap; wr_omega

end ZetaDPTableMath

end MinorDecomp.Dyn
