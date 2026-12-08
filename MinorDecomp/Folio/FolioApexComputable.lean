/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Folio.PartrecEntries
public import MinorDecomp.Folio.FolioApexFormulaDefs
public import MinorDecomp.Folio.FolioApexGridQuery
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.PartrecCode
import MinorDecomp.Wram.FastNames
import MinorDecomp.Wram.FastArithHook

/-!
# Computable Formula Encoders and Verified Runtime Parameter Emitter for the apex-or-folio step of
Lemma 14.1

This file proves that the MSO₂ query formulas and treewidth parameters of **the apex-or-folio step
of Lemma 14.1** are computable functions of `(p, |X|, d)` and packages them as a single
parameter-free Word-RAM module `folioApexParamEmitMod` built on top of the universal
`Nat.Partrec.Code` evaluator `folioApexCodeEvalMod`:

1. **`computable_folioApexFormula_encode`**:
   `Computable (fun x : ℕ × ℕ × ℕ => (FolioApexMso.folioApexFormula x.1 x.2.1 x.2.2).encode)`.
2. **`computable_apexGridBagFormula_encode`**:
   `Computable (fun p : ℕ => (FolioApexMso.apexGridBagFormula p).encode)`.
3. **`folioApexParamEmitMod : Module String`**:
   extends `folioApexCodeEvalMod` with five constant-bytecode loaders for `folioApexWidth`,
   `(folioApexFormula p a d).encode` (length and word indexers), and
   `(apexGridBagFormula p).encode` (length and word indexers), enabling both capped-evaluation
   threshold testing (`folioApexFitsEntry`) and doubling-cap runtime emission (`folioApexMainEntry`,
   `folioApexBoundEntry`) with zero baked-in parameters.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep FolioApexMso

@[expose] public section

namespace FolioApexComputable

/-! ## Section 1: Reusable `Primrec` combinators on `List`, `Bool`, `Option`, and `Sum` -/

private lemma primrec_bool_not : Primrec Bool.not :=
  (Primrec.cond Primrec.id (Primrec.const false) (Primrec.const true)).of_eq fun b => by cases b <;> rfl

private lemma primrec_bool_and : Primrec₂ Bool.and :=
  (Primrec.cond Primrec.fst Primrec.snd (Primrec.const false)).to₂.of_eq fun a b => by
    cases a <;> cases b <;> rfl

private lemma primrec_bool_or : Primrec₂ Bool.or :=
  (Primrec.cond Primrec.fst (Primrec.const true) Primrec.snd).to₂.of_eq fun a b => by
    cases a <;> cases b <;> rfl

private lemma primrec_beq {α : Type*} [Primcodable α] [DecidableEq α] :
    Primrec₂ (fun a b : α => (a == b : Bool)) := by
  have h : PrimrecPred (fun p : α × α => p.1 = p.2) := Primrec.eq
  exact (PrimrecPred.decide h).to₂.of_eq fun a b => by by_cases hab : a = b <;> simp [hab]

private lemma primrec_nat_lt_bool : Primrec₂ (fun a b : ℕ => decide (a < b)) :=
  (PrimrecPred.decide Primrec.nat_lt).to₂

private lemma primrec_nat_le_bool : Primrec₂ (fun a b : ℕ => decide (a ≤ b)) :=
  (PrimrecPred.decide Primrec.nat_le).to₂

private lemma primrec_nat_mod : Primrec₂ (fun a b : ℕ => a % b) :=
  Primrec.nat_mod

private lemma primrec_list_filter₂ {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).filter (p a)) := by
  have hstep : Primrec₂ (fun a (x : β × List β) => if p a x.1 then x.1 :: x.2 else x.2) :=
    (Primrec.cond (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂.of_eq fun a x => by cases p a x.1 <;> rfl
  refine (Primrec.list_foldr hf (Primrec.const []) hstep).of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons b tl ih =>
    simp only [List.foldr_cons, List.filter_cons, ih]

private lemma primrec_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).all (p a)) := by
  have hstep : Primrec₂ (fun a (x : β × Bool) => (p a x.1) && x.2) :=
    (primrec_bool_and.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂
  refine (Primrec.list_foldr hf (Primrec.const true) hstep).of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons b tl ih => simp [List.all_cons, ih]

private lemma primrec_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).any (p a)) := by
  have hstep : Primrec₂ (fun a (x : β × Bool) => (p a x.1) || x.2) :=
    (primrec_bool_or.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂
  refine (Primrec.list_foldr hf (Primrec.const false) hstep).of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons b tl ih => simp [List.any_cons, ih]

private lemma primrec_list_contains {α : Type*} [Primcodable α] [DecidableEq α] :
    Primrec₂ (fun (l : List α) (x : α) => l.contains x) := by
  refine (primrec_list_any Primrec.fst
    (primrec_beq.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂).to₂.of_eq fun l x => ?_
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.any_cons, List.contains_cons, ih]
    by_cases h : a = x
    · subst h; simp
    · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]

private lemma primrec_list_findIdx {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).findIdx (p a)) := by
  have hstep : Primrec₂ (fun a (x : β × ℕ) => if p a x.1 then 0 else x.2 + 1) :=
    (Primrec.cond (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.const 0) (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))).to₂.of_eq fun a x => by
        cases p a x.1 <;> rfl
  refine (Primrec.list_foldr hf (Primrec.const 0) hstep).of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons b tl ih =>
    simp only [List.foldr_cons, List.findIdx_cons, ih]

private lemma primrec_list_take {α : Type*} [Primcodable α] :
    Primrec₂ (fun (n : ℕ) (l : List α) => l.take n) := by
  have hstep : Primrec₂ (fun (p : ℕ × List α) (x : ℕ × List α) =>
      match p.2[x.1]? with | none => x.2 | some v => x.2 ++ [v]) := by
    have hget : Primrec (fun q : (ℕ × List α) × (ℕ × List α) => q.1.2[q.2.1]?) :=
      Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
    refine (Primrec.option_casesOn hget
      (Primrec.snd.comp Primrec.snd)
      (Primrec.list_concat.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂).to₂.of_eq
      fun p x => by cases p.2[x.1]? <;> rfl
  refine (Primrec.nat_rec' Primrec.fst (Primrec.const []) hstep).to₂.of_eq fun n l => ?_
  induction n with
  | zero => simp
  | succ k ih =>
    simp only [ih]
    cases h : l[k]? with
    | none =>
      have hge : l.length ≤ k := List.getElem?_eq_none_iff.mp h
      simp [List.take_of_length_le hge, List.take_of_length_le (by wr_omega : l.length ≤ k + 1)]
    | some v =>
      have hlt : k < l.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by wr_omega)] at h; cases h
      rw [List.take_succ_eq_append_getElem hlt]
      have hv : l[k]'hlt = v := Option.some.inj (List.getElem?_eq_getElem hlt ▸ h)
      rw [hv]

private lemma primrec_list_replicate {α : Type*} [Primcodable α] :
    Primrec₂ (fun (n : ℕ) (v : α) => List.replicate n v) := by
  have hstep : Primrec₂ (fun (p : ℕ × α) (x : ℕ × List α) => p.2 :: x.2) :=
    (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)).to₂
  refine (Primrec.nat_rec' Primrec.fst (Primrec.const []) hstep).to₂.of_eq fun n v => ?_
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

private lemma primrec_list_subsets {α : Type} [Primcodable α] :
    Primrec (allValidSnapPatterns.subsets : List α → List (List α)) := by
  have hstep : Primrec₂ (fun (_ : List α) (x : α × List (List α)) =>
      x.2 ++ x.2.map (x.1 :: ·)) := by
    have hmap : Primrec (fun x : α × List (List α) => x.2.map (x.1 :: ·)) :=
      Primrec.list_map Primrec.snd (Primrec.list_cons.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
    exact (Primrec.list_append.comp (Primrec.snd.comp Primrec.snd) (hmap.comp Primrec.snd)).to₂
  refine (Primrec.list_foldr Primrec.id (Primrec.const [[]]) hstep).of_eq fun l => ?_
  induction l with
  | nil => rfl
  | cons a tl ih =>
    dsimp only [id_eq] at ih ⊢
    simp [allValidSnapPatterns.subsets, ih]

private lemma primrec_list_subsetsAtMost {α : Type} [Primcodable α] :
    Primrec₂ (fun (k : ℕ) (l : List α) => allValidSnapPatterns.subsetsAtMost k l) := by
  -- Compute the table `j ↦ subsetsAtMost j l` for `j = 0 .. k` by `foldr` over `l`.
  let stepBucket (k : ℕ) (a : α) (prev : List (List (List α))) : List (List (List α)) :=
    (List.range (k + 1)).map fun j =>
      match j with
      | 0 => [[]]
      | j' + 1 => prev.getD (j' + 1) [] ++ (prev.getD j' []).map (a :: ·)
  have hstepBucket : Primrec₂ (fun (p : ℕ × List α) (x : α × List (List (List α))) =>
      stepBucket p.1 x.1 x.2) := by
    have hinner : Primrec₂ (fun (q : (ℕ × List α) × (α × List (List (List α)))) (j : ℕ) =>
        match j with
        | 0 => ([[]] : List (List α))
        | j' + 1 => q.2.2.getD (j' + 1) [] ++ (q.2.2.getD j' []).map (q.2.1 :: ·)) := by
      have hpred : PrimrecPred (fun r : ((ℕ × List α) × (α × List (List (List α)))) × ℕ => r.2 = 0) :=
        Primrec.eq.comp Primrec.snd (Primrec.const 0)
      have hsucc : Primrec (fun r : ((ℕ × List α) × (α × List (List (List α)))) × ℕ =>
          r.1.2.2.getD r.2 [] ++ (r.1.2.2.getD (r.2 - 1) []).map (r.1.2.1 :: ·)) := by
        have h1 : Primrec (fun r : ((ℕ × List α) × (α × List (List (List α)))) × ℕ =>
            r.1.2.2.getD r.2 []) :=
          (Primrec.list_getD []).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
        have h2 : Primrec (fun r : ((ℕ × List α) × (α × List (List (List α)))) × ℕ =>
            (r.1.2.2.getD (r.2 - 1) []).map (r.1.2.1 :: ·)) :=
          Primrec.list_map
            ((Primrec.list_getD []).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
              (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))
            (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
              Primrec.snd).to₂
        exact Primrec.list_append.comp h1 h2
      exact (Primrec.ite hpred (Primrec.const [[]]) hsucc).to₂.of_eq fun q j => by
        cases j with
        | zero => simp
        | succ j' => simp
    exact (Primrec.list_map
      (Primrec.list_range.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.fst)))
      hinner).to₂
  have hbase : Primrec (fun p : ℕ × List α => List.replicate (p.1 + 1) ([[]] : List (List α))) :=
    primrec_list_replicate.comp (Primrec.succ.comp Primrec.fst) (Primrec.const [[]])
  have htable : Primrec (fun p : ℕ × List α =>
      p.2.foldr (fun a prev => stepBucket p.1 a prev) (List.replicate (p.1 + 1) [[]])) :=
    Primrec.list_foldr Primrec.snd hbase hstepBucket
  have hget : Primrec (fun p : ℕ × List α =>
      (p.2.foldr (fun a prev => stepBucket p.1 a prev) (List.replicate (p.1 + 1) [[]])).getD p.1 []) :=
    (Primrec.list_getD []).comp htable Primrec.fst
  refine hget.to₂.of_eq fun k l => ?_
  have hinv : ∀ (l : List α) (j : ℕ), j ≤ k →
      (l.foldr (fun a prev => stepBucket k a prev) (List.replicate (k + 1) [[]])).getD j [] =
      allValidSnapPatterns.subsetsAtMost j l := by
    intro l
    induction l with
    | nil =>
      intro j hj
      simp only [List.foldr_nil, List.getD_eq_getElem _ _ (by simp; wr_omega : j < (List.replicate (k + 1) ([[]] : List (List α))).length),
        List.getElem_replicate]
      cases j <;> rfl
    | cons a tl ih =>
      intro j hj
      rw [List.foldr_cons]
      have hgetS : (stepBucket k a (tl.foldr (fun a prev => stepBucket k a prev)
          (List.replicate (k + 1) [[]]))).getD j [] =
          match j with
          | 0 => [[]]
          | j' + 1 =>
            (tl.foldr (fun a prev => stepBucket k a prev) (List.replicate (k + 1) [[]])).getD (j' + 1) [] ++
            ((tl.foldr (fun a prev => stepBucket k a prev) (List.replicate (k + 1) [[]])).getD j' []).map (a :: ·) := by
        dsimp only [stepBucket]
        rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_map, List.getElem_range]
        cases j <;> rfl
      rw [hgetS]
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [allValidSnapPatterns.subsetsAtMost, ih (j' + 1) (by wr_omega), ih j' (by wr_omega)]
  exact hinv l k le_rfl

private lemma primrec_list_subsetsAtMost_hasAmbient {α : Type} [Primcodable α] :
    Primrec₂ (fun (k : ℕ) (l : List α) => FolioApexSnapPattern.hasAmbientBool.subsetsAtMost k l) := by
  refine primrec_list_subsetsAtMost.of_eq fun k l => ?_
  induction k generalizing l with
  | zero => cases l <;> rfl
  | succ k ih =>
    induction l with
    | nil => rfl
    | cons a tl ihL =>
      simp only [allValidSnapPatterns.subsetsAtMost, FolioApexSnapPattern.hasAmbientBool.subsetsAtMost, ihL, ih]

private lemma primrec_list_listsOfLen {α : Type} [Primcodable α] :
    Primrec₂ (fun (pool : List α) (k : ℕ) => allValidSnapPatterns.listsOfLen pool k) := by
  have hstep : Primrec₂ (fun (p : List α × ℕ) (x : ℕ × List (List α)) =>
      x.2.flatMap fun tl => p.1.map (· :: tl)) := by
    have hinner : Primrec₂ (fun (q : (List α × ℕ) × (ℕ × List (List α))) (tl : List α) =>
        q.1.1.map (· :: tl)) :=
      (Primrec.list_map (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂).to₂
    exact (Primrec.list_flatMap (Primrec.snd.comp Primrec.snd) hinner).to₂
  refine (Primrec.nat_rec' Primrec.snd (Primrec.const [[]]) hstep).to₂.of_eq fun pool k => ?_
  induction k with
  | zero => rfl
  | succ m ih => simp [allValidSnapPatterns.listsOfLen, ih]

/-! ## Section 2: `Primrec` for elementary wall tables and `allValidSnapPatterns` -/

private lemma primrec_isElemWallCorner :
    Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => isElemWallCorner p.1.1 p.1.2 p.2.1 p.2.2) := by
  have h1 : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1) := Primrec.fst.comp Primrec.fst
  have h2 : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.2) := Primrec.snd.comp Primrec.fst
  have h3 : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.1) := Primrec.fst.comp Primrec.snd
  have h4 : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2) := Primrec.snd.comp Primrec.snd
  have hbeq := fun {f g : ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ} (hf : Primrec f) (hg : Primrec g) =>
    primrec_beq.comp hf hg
  have hsub := fun {f g : ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ} (hf : Primrec f) (hg : Primrec g) =>
    Primrec.nat_sub.comp hf hg
  have hmul := fun {f g : ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ} (hf : Primrec f) (hg : Primrec g) =>
    Primrec.nat_mul.comp hf hg
  have hmod := fun {f g : ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ} (hf : Primrec f) (hg : Primrec g) =>
    primrec_nat_mod.comp hf hg
  have htop := primrec_bool_and.comp (hbeq h3 (Primrec.const 0))
    (hbeq h4 (hsub (hmul (Primrec.const 2) h2) (Primrec.const 1)))
  have hbotEven := primrec_bool_and.comp (hbeq (hmod h1 (Primrec.const 2)) (Primrec.const 0))
    (hbeq h4 (hsub (hmul (Primrec.const 2) h2) (Primrec.const 1)))
  have hbotOdd := primrec_bool_and.comp (primrec_bool_not.comp (hbeq (hmod h1 (Primrec.const 2)) (Primrec.const 0)))
    (hbeq h4 (Primrec.const 0))
  have hbot := primrec_bool_and.comp (hbeq h3 (hsub h1 (Primrec.const 1)))
    (primrec_bool_or.comp hbotEven hbotOdd)
  refine (primrec_bool_or.comp htop hbot).of_eq fun p => ?_
  rcases p with ⟨⟨h, r⟩, ⟨i, j⟩⟩
  unfold isElemWallCorner
  by_cases hev : h % 2 = 0
  · simp [hev]
  · have hbeq0 : (h % 2 == 0) = false := beq_false_of_ne hev
    simp [hev, hbeq0]

private lemma primrec_folioApexWallCoords : Primrec folioApexWallCoords := by
  have hinner : Primrec₂ (fun (h : ℕ) (i : ℕ) =>
      (List.range (2 * h)).filterMap fun j =>
        if isElemWallCorner h h i j = false then some (i, j) else none) := by
    have hf : Primrec (fun p : ℕ × ℕ => List.range (2 * p.1)) :=
      Primrec.list_range.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)
    have hg : Primrec₂ (fun (p : ℕ × ℕ) (j : ℕ) =>
        if isElemWallCorner p.1 p.1 p.2 j = false then some (p.2, j) else none) := by
      have hc : Primrec (fun q : (ℕ × ℕ) × ℕ => isElemWallCorner q.1.1 q.1.1 q.1.2 q.2) :=
        primrec_isElemWallCorner.comp
          (Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.fst))
            (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
      refine (Primrec.cond hc (Primrec.const none)
        (Primrec.option_some.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂.of_eq fun p j => ?_
      cases isElemWallCorner p.1 p.1 p.2 j <;> rfl
    exact (Primrec.listFilterMap hf hg).to₂
  exact Primrec.list_flatMap Primrec.list_range hinner

private lemma primrec_folioApexWallCoordIdx :
    Primrec (fun p : ℕ × ℕ × ℕ => folioApexWallCoordIdx p.1 p.2.1 p.2.2) := by
  refine primrec_list_findIdx (primrec_folioApexWallCoords.comp Primrec.fst) ?_
  exact (primrec_bool_and.comp
    (primrec_beq.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
    (primrec_beq.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).to₂

private lemma primrec_isElemWallEdgeBool :
    Primrec (fun q : ℕ × (ℕ × ℕ) × (ℕ × ℕ) => isElemWallEdgeBool q.1 q.1 q.2.1.1 q.2.1.2 q.2.2.1 q.2.2.2) := by
  let hh : (ℕ × (ℕ × ℕ) × (ℕ × ℕ)) → ℕ := fun q => q.1
  let i1 : (ℕ × (ℕ × ℕ) × (ℕ × ℕ)) → ℕ := fun q => q.2.1.1
  let j1 : (ℕ × (ℕ × ℕ) × (ℕ × ℕ)) → ℕ := fun q => q.2.1.2
  let i2 : (ℕ × (ℕ × ℕ) × (ℕ × ℕ)) → ℕ := fun q => q.2.2.1
  let j2 : (ℕ × (ℕ × ℕ) × (ℕ × ℕ)) → ℕ := fun q => q.2.2.2
  have ph : Primrec hh := Primrec.fst
  have pi1 : Primrec i1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have pj1 : Primrec j1 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have pi2 : Primrec i2 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have pj2 : Primrec j2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have h2h : Primrec (fun q => 2 * hh q) := Primrec.nat_mul.comp (Primrec.const 2) ph
  have band := fun {f g : (ℕ × (ℕ × ℕ) × (ℕ × ℕ)) → Bool} (hf : Primrec f) (hg : Primrec g) =>
    primrec_bool_and.comp hf hg
  have bor := fun {f g : (ℕ × (ℕ × ℕ) × (ℕ × ℕ)) → Bool} (hf : Primrec f) (hg : Primrec g) =>
    primrec_bool_or.comp hf hg
  have hlt := fun {f g : (ℕ × (ℕ × ℕ) × (ℕ × ℕ)) → ℕ} (hf : Primrec f) (hg : Primrec g) =>
    primrec_nat_lt_bool.comp hf hg
  have heq := fun {f g : (ℕ × (ℕ × ℕ) × (ℕ × ℕ)) → ℕ} (hf : Primrec f) (hg : Primrec g) =>
    primrec_beq.comp hf hg
  have hmod2 := fun {f : (ℕ × (ℕ × ℕ) × (ℕ × ℕ)) → ℕ} (hf : Primrec f) =>
    primrec_nat_mod.comp hf (Primrec.const 2)
  have hc1 : Primrec (fun q => !isElemWallCorner (hh q) (hh q) (i1 q) (j1 q)) :=
    primrec_bool_not.comp (primrec_isElemWallCorner.comp (Primrec.pair (Primrec.pair ph ph) (Primrec.pair pi1 pj1)))
  have hc2 : Primrec (fun q => !isElemWallCorner (hh q) (hh q) (i2 q) (j2 q)) :=
    primrec_bool_not.comp (primrec_isElemWallCorner.comp (Primrec.pair (Primrec.pair ph ph) (Primrec.pair pi2 pj2)))
  have hhoriz := band (heq pi1 pi2)
    (bor (heq (Primrec.succ.comp pj1) pj2) (heq (Primrec.succ.comp pj2) pj1))
  have hvert := band (heq pj1 pj2)
    (bor (band (heq (Primrec.succ.comp pi1) pi2) (heq (hmod2 pi1) (hmod2 pj1)))
         (band (heq (Primrec.succ.comp pi2) pi1) (heq (hmod2 pi2) (hmod2 pj1))))
  have hall := band (hlt pi1 ph) (band (hlt pj1 h2h) (band (hlt pi2 ph) (band (hlt pj2 h2h)
    (band hc1 (band hc2 (bor hhoriz hvert))))))
  refine hall.of_eq fun q => ?_
  rcases q with ⟨h, ⟨a, b⟩, ⟨c, d⟩⟩
  unfold isElemWallEdgeBool
  apply Bool.eq_iff_iff.mpr
  simp [hh, i1, j1, i2, j2, beq_iff_eq, Bool.not_eq_true]

private lemma primrec_folioApexWallEdges : Primrec folioApexWallEdges := by
  have hlen : Primrec (fun h => (folioApexWallCoords h).length) := Primrec.list_length.comp primrec_folioApexWallCoords
  have hinner : Primrec₂ (fun (h : ℕ) (idx1 : ℕ) =>
      let coords := folioApexWallCoords h
      let p1 := coords.getD idx1 (0, 0)
      (List.range (coords.length - (idx1 + 1))).filterMap fun d =>
        let idx2 := idx1 + 1 + d
        let p2 := coords.getD idx2 (0, 0)
        if isElemWallEdgeBool h h p1.1 p1.2 p2.1 p2.2 then some (idx1, idx2) else none) := by
    have hrange : Primrec (fun p : ℕ × ℕ => List.range ((folioApexWallCoords p.1).length - (p.2 + 1))) :=
      Primrec.list_range.comp (Primrec.nat_sub.comp (hlen.comp Primrec.fst) (Primrec.succ.comp Primrec.snd))
    have hfm : Primrec₂ (fun (p : ℕ × ℕ) (d : ℕ) =>
        let coords := folioApexWallCoords p.1
        let p1 := coords.getD p.2 (0, 0)
        let idx2 := p.2 + 1 + d
        let p2 := coords.getD idx2 (0, 0)
        if isElemWallEdgeBool p.1 p.1 p1.1 p1.2 p2.1 p2.2 then some (p.2, idx2) else none) := by
      have hp1 : Primrec (fun q : (ℕ × ℕ) × ℕ => (folioApexWallCoords q.1.1).getD q.1.2 (0, 0)) :=
        (Primrec.list_getD (0, 0)).comp (primrec_folioApexWallCoords.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.fst)
      have hidx2 : Primrec (fun q : (ℕ × ℕ) × ℕ => q.1.2 + 1 + q.2) :=
        Primrec.nat_add.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
      have hp2 : Primrec (fun q : (ℕ × ℕ) × ℕ => (folioApexWallCoords q.1.1).getD (q.1.2 + 1 + q.2) (0, 0)) :=
        (Primrec.list_getD (0, 0)).comp (primrec_folioApexWallCoords.comp (Primrec.fst.comp Primrec.fst)) hidx2
      have hcond : Primrec (fun q : (ℕ × ℕ) × ℕ =>
          let p1 := (folioApexWallCoords q.1.1).getD q.1.2 (0, 0)
          let p2 := (folioApexWallCoords q.1.1).getD (q.1.2 + 1 + q.2) (0, 0)
          isElemWallEdgeBool q.1.1 q.1.1 p1.1 p1.2 p2.1 p2.2) :=
        primrec_isElemWallEdgeBool.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.pair hp1 hp2))
      refine (Primrec.cond hcond
        (Primrec.option_some.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) hidx2))
        (Primrec.const none)).to₂.of_eq fun p d => ?_
      dsimp only
      cases isElemWallEdgeBool p.1 p.1 _ _ _ _ <;> rfl
    exact (Primrec.listFilterMap hrange hfm).to₂
  exact Primrec.list_flatMap (Primrec.list_range.comp hlen) hinner

private lemma primrec_elemWallRow :
    Primrec (fun p : ℕ × ℕ => elemWallRow p.1 p.1 p.2) := by
  have hfilt : Primrec (fun p : ℕ × ℕ => (List.range (2 * p.1)).filter fun j => !isElemWallCorner p.1 p.1 p.2 j) :=
    primrec_list_filter₂
      (Primrec.list_range.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst))
      (primrec_bool_not.comp (primrec_isElemWallCorner.comp
        (Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.fst))
          (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)))).to₂
  refine Primrec.list_map hfilt ?_
  exact (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.fst)))
    Primrec.snd).to₂

private lemma primrec_elemWallCol :
    Primrec (fun p : ℕ × ℕ => elemWallCol p.1 p.1 p.2) := by
  have hbody : Primrec₂ (fun (p : ℕ × ℕ) (i : ℕ) =>
      if i % 2 = 0 then
        if i = 0 then [gridVertex (2 * p.1) 0 (2 * p.2)]
        else if i + 1 = p.1 then [gridVertex (2 * p.1) i (2 * p.2 + 1)]
        else [gridVertex (2 * p.1) i (2 * p.2 + 1), gridVertex (2 * p.1) i (2 * p.2)]
      else
        if i + 1 = p.1 then [gridVertex (2 * p.1) i (2 * p.2)]
        else [gridVertex (2 * p.1) i (2 * p.2), gridVertex (2 * p.1) i (2 * p.2 + 1)]) := by
    have gv : ∀ (fi fj : ((ℕ × ℕ) × ℕ) → ℕ), Primrec fi → Primrec fj →
        Primrec (fun q : (ℕ × ℕ) × ℕ => gridVertex (2 * q.1.1) (fi q) (fj q)) := fun fi fj hfi hfj =>
      Primrec.nat_add.comp
        (Primrec.nat_mul.comp hfi (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.fst))) hfj
    have h2c : Primrec (fun q : (ℕ × ℕ) × ℕ => 2 * q.1.2) :=
      Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.fst)
    have h2c1 : Primrec (fun q : (ℕ × ℕ) × ℕ => 2 * q.1.2 + 1) := Primrec.succ.comp h2c
    have hsing : ∀ (f : ((ℕ × ℕ) × ℕ) → ℕ), Primrec f → Primrec (fun q => [f q]) := fun f hf =>
      Primrec.list_cons.comp hf (Primrec.const [])
    have hpairL : ∀ (f g : ((ℕ × ℕ) × ℕ) → ℕ), Primrec f → Primrec g → Primrec (fun q => [f q, g q]) :=
      fun f g hf hg => Primrec.list_cons.comp hf (hsing g hg)
    have pEven : PrimrecPred (fun q : (ℕ × ℕ) × ℕ => q.2 % 2 = 0) :=
      Primrec.eq.comp (primrec_nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)
    have pZero : PrimrecPred (fun q : (ℕ × ℕ) × ℕ => q.2 = 0) :=
      Primrec.eq.comp Primrec.snd (Primrec.const 0)
    have pLast : PrimrecPred (fun q : (ℕ × ℕ) × ℕ => q.2 + 1 = q.1.1) :=
      Primrec.eq.comp (Primrec.succ.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)
    exact (Primrec.ite pEven
      (Primrec.ite pZero
        (hsing _ (gv _ _ (Primrec.const 0) h2c))
        (Primrec.ite pLast
          (hsing _ (gv _ _ Primrec.snd h2c1))
          (hpairL _ _ (gv _ _ Primrec.snd h2c1) (gv _ _ Primrec.snd h2c))))
      (Primrec.ite pLast
        (hsing _ (gv _ _ Primrec.snd h2c))
        (hpairL _ _ (gv _ _ Primrec.snd h2c) (gv _ _ Primrec.snd h2c1)))).to₂
  exact Primrec.list_flatMap (Primrec.list_range.comp Primrec.fst) hbody

private lemma primrec_folioApexWallPerimEdgeIdxs : Primrec folioApexWallPerimEdgeIdxs := by
  let bdyList (h : ℕ) : List ℕ :=
    elemWallRow h h 0 ++ elemWallRow h h (h - 1) ++ elemWallCol h h 0 ++ elemWallCol h h (h - 1)
  have hbdy : Primrec bdyList :=
    Primrec.list_append.comp
      (Primrec.list_append.comp
        (Primrec.list_append.comp
          (primrec_elemWallRow.comp (Primrec.pair Primrec.id (Primrec.const 0)))
          (primrec_elemWallRow.comp (Primrec.pair Primrec.id (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)))))
        (primrec_elemWallCol.comp (Primrec.pair Primrec.id (Primrec.const 0))))
      (primrec_elemWallCol.comp (Primrec.pair Primrec.id (Primrec.nat_sub.comp Primrec.id (Primrec.const 1))))
  have hbdy_iff : ∀ h v, (bdyList h).contains v = decide (v ∈ elemWallOuterBoundary h h) := fun h v => by
    apply Bool.eq_iff_iff.mpr
    simp [bdyList, elemWallOuterBoundary, List.mem_append, or_assoc]
  have hfilt : Primrec (fun h =>
      (List.range (folioApexWallEdges h).length).filter fun k =>
        let e := (folioApexWallEdges h).getD k (0, 0)
        let p1 := (folioApexWallCoords h).getD e.1 (0, 0)
        let p2 := (folioApexWallCoords h).getD e.2 (0, 0)
        (bdyList h).contains (gridVertex (2 * h) p1.1 p1.2) &&
        (bdyList h).contains (gridVertex (2 * h) p2.1 p2.2)) := by
    have hrange : Primrec (fun h => List.range (folioApexWallEdges h).length) :=
      Primrec.list_range.comp (Primrec.list_length.comp primrec_folioApexWallEdges)
    have he : Primrec (fun q : ℕ × ℕ => (folioApexWallEdges q.1).getD q.2 (0, 0)) :=
      (Primrec.list_getD (0, 0)).comp (primrec_folioApexWallEdges.comp Primrec.fst) Primrec.snd
    have hp1 : Primrec (fun q : ℕ × ℕ => (folioApexWallCoords q.1).getD ((folioApexWallEdges q.1).getD q.2 (0, 0)).1 (0, 0)) :=
      (Primrec.list_getD (0, 0)).comp (primrec_folioApexWallCoords.comp Primrec.fst) (Primrec.fst.comp he)
    have hp2 : Primrec (fun q : ℕ × ℕ => (folioApexWallCoords q.1).getD ((folioApexWallEdges q.1).getD q.2 (0, 0)).2 (0, 0)) :=
      (Primrec.list_getD (0, 0)).comp (primrec_folioApexWallCoords.comp Primrec.fst) (Primrec.snd.comp he)
    have gv1 : Primrec (fun q : ℕ × ℕ =>
        gridVertex (2 * q.1) ((folioApexWallCoords q.1).getD ((folioApexWallEdges q.1).getD q.2 (0, 0)).1 (0, 0)).1
          ((folioApexWallCoords q.1).getD ((folioApexWallEdges q.1).getD q.2 (0, 0)).1 (0, 0)).2) :=
      Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp hp1)
        (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)) (Primrec.snd.comp hp1)
    have gv2 : Primrec (fun q : ℕ × ℕ =>
        gridVertex (2 * q.1) ((folioApexWallCoords q.1).getD ((folioApexWallEdges q.1).getD q.2 (0, 0)).2 (0, 0)).1
          ((folioApexWallCoords q.1).getD ((folioApexWallEdges q.1).getD q.2 (0, 0)).2 (0, 0)).2) :=
      Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp hp2)
        (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)) (Primrec.snd.comp hp2)
    exact primrec_list_filter₂ hrange
      (primrec_bool_and.comp
        (primrec_list_contains.comp (hbdy.comp Primrec.fst) gv1)
        (primrec_list_contains.comp (hbdy.comp Primrec.fst) gv2)).to₂
  refine hfilt.of_eq fun h => ?_
  unfold folioApexWallPerimEdgeIdxs
  dsimp only
  congr 1; funext k
  rw [hbdy_iff, hbdy_iff]

private lemma primrec_folioApexWallCornerIdx (k : Fin 4) : Primrec (fun h => folioApexWallCornerIdx h k) := by
  fin_cases k
  · exact primrec_folioApexWallCoordIdx.comp (Primrec.pair Primrec.id (Primrec.pair (Primrec.const 0) (Primrec.const 0)))
  · exact primrec_folioApexWallCoordIdx.comp (Primrec.pair Primrec.id (Primrec.pair (Primrec.const 0)
      (Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 2))))
  · have hev : PrimrecPred (fun h : ℕ => h % 2 = 0) :=
      Primrec.eq.comp (primrec_nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)
    exact primrec_folioApexWallCoordIdx.comp (Primrec.pair Primrec.id (Primrec.pair
      (Primrec.nat_sub.comp Primrec.id (Primrec.const 1))
      (Primrec.ite hev
        (Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 2))
        (Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 1)))))
  · have hev : PrimrecPred (fun h : ℕ => h % 2 = 0) :=
      Primrec.eq.comp (primrec_nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)
    exact primrec_folioApexWallCoordIdx.comp (Primrec.pair Primrec.id (Primrec.pair
      (Primrec.nat_sub.comp Primrec.id (Primrec.const 1))
      (Primrec.ite hev (Primrec.const 0) (Primrec.const 1))))

private lemma primrec_folioApexWallInnerIdx : Primrec folioApexWallInnerIdx :=
  primrec_folioApexWallCoordIdx.comp (Primrec.pair Primrec.id (Primrec.pair (Primrec.const 1) (Primrec.const 2)))

/-! ### `Primcodable FolioApexSnapPattern` and `Primrec` for `allValidSnapPatterns` -/

def folioApexSnapPatternEquiv :
    FolioApexSnapPattern ≃ (ℕ × List (ℕ × ℕ) × List (List ℕ) × ℕ × List (Sum ℕ ℕ)) where
  toFun p := (p.tCard, p.edges, p.outMask, p.s, p.f)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv := fun ⟨_, _, _, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _, _, _⟩ => rfl

local instance : Primcodable FolioApexSnapPattern :=
  Primcodable.ofEquiv _ folioApexSnapPatternEquiv

private lemma primrec_pat_mk :
    Primrec (fun t : ℕ × List (ℕ × ℕ) × List (List ℕ) × ℕ × List (Sum ℕ ℕ) =>
      (⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩ : FolioApexSnapPattern)) :=
  Primrec.of_equiv_symm (e := folioApexSnapPatternEquiv)

private lemma primrec_pat_tCard : Primrec FolioApexSnapPattern.tCard :=
  Primrec.fst.comp (Primrec.of_equiv (e := folioApexSnapPatternEquiv))

private lemma primrec_pat_edges : Primrec FolioApexSnapPattern.edges :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := folioApexSnapPatternEquiv)))

private lemma primrec_pat_outMask : Primrec FolioApexSnapPattern.outMask :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := folioApexSnapPatternEquiv))))

private lemma primrec_pat_s : Primrec FolioApexSnapPattern.s :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := folioApexSnapPatternEquiv)))))

private lemma primrec_pat_f : Primrec FolioApexSnapPattern.f :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := folioApexSnapPatternEquiv)))))

private lemma primrec_pat_newDeg : Primrec₂ FolioApexSnapPattern.newDeg := by
  have hfilt : Primrec (fun p : FolioApexSnapPattern × ℕ =>
      p.1.f.filter fun x => decide (x = Sum.inl p.2)) :=
    primrec_list_filter₂ (primrec_pat_f.comp Primrec.fst)
      (primrec_beq.comp Primrec.snd (Primrec.sumInl.comp (Primrec.snd.comp Primrec.fst))).to₂
  refine (Primrec.list_length.comp hfilt).to₂.of_eq fun pat u => ?_
  simp [FolioApexSnapPattern.newDeg]

private lemma primrec_pat_allEdges : Primrec FolioApexSnapPattern.allEdges := by
  have hno : Primrec (fun pat : FolioApexSnapPattern =>
      (List.range pat.s).filterMap fun c =>
        match pat.f.getD c (Sum.inl 0) with
        | Sum.inl u => some (u, pat.tCard + c)
        | Sum.inr _ => none) := by
    refine Primrec.listFilterMap (Primrec.list_range.comp primrec_pat_s) ?_
    refine (Primrec.sumCasesOn
      ((Primrec.list_getD (Sum.inl 0)).comp (primrec_pat_f.comp Primrec.fst) Primrec.snd)
      (Primrec.option_some.comp (Primrec.pair Primrec.snd
        (Primrec.nat_add.comp (primrec_pat_tCard.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.fst)))).to₂
      (Primrec.const none).to₂).to₂.of_eq fun pat c => by
        cases pat.f.getD c (Sum.inl 0) <;> rfl
  have hnn : Primrec (fun pat : FolioApexSnapPattern =>
      (List.range pat.s).filterMap fun c =>
        match pat.f.getD c (Sum.inl 0) with
        | Sum.inr c' => if c < c' then some (pat.tCard + c, pat.tCard + c') else none
        | Sum.inl _ => none) := by
    refine Primrec.listFilterMap (Primrec.list_range.comp primrec_pat_s) ?_
    refine (Primrec.sumCasesOn
      ((Primrec.list_getD (Sum.inl 0)).comp (primrec_pat_f.comp Primrec.fst) Primrec.snd)
      (Primrec.const none).to₂
      (Primrec.ite (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (Primrec.option_some.comp (Primrec.pair
          (Primrec.nat_add.comp (primrec_pat_tCard.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.snd.comp Primrec.fst))
          (Primrec.nat_add.comp (primrec_pat_tCard.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)))
        (Primrec.const none)).to₂).to₂.of_eq fun pat c => by
          cases pat.f.getD c (Sum.inl 0) <;> rfl
  exact Primrec.list_append.comp (Primrec.list_append.comp primrec_pat_edges hno) hnn

private lemma primrec_allPairs :
    Primrec (fun n : ℕ => (List.range n).flatMap fun u =>
      (List.range (n - (u + 1))).map fun d => (u, u + 1 + d)) := by
  refine Primrec.list_flatMap Primrec.list_range ?_
  exact (Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_sub.comp Primrec.fst (Primrec.succ.comp Primrec.snd)))
    (Primrec.pair (Primrec.snd.comp Primrec.fst)
      (Primrec.nat_add.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)).to₂).to₂

private lemma primrec_hasAmbientBool : Primrec₂ FolioApexSnapPattern.hasAmbientBool := by
  have hcheckN : Primrec (fun q : (ℕ × FolioApexSnapPattern) × ℕ =>
      let M := q.1.1; let pat := q.1.2; let nH := q.2
      let base := pat.edges
      let extraPool := ((List.range nH).flatMap fun u =>
        (List.range (nH - (u + 1))).map fun d => (u, u + 1 + d)).filter fun e => !base.contains e
      if M < base.length then false
      else
        (FolioApexSnapPattern.hasAmbientBool.subsetsAtMost (M - base.length) extraPool).any fun extra =>
          let E := base ++ extra
          let deg (v : ℕ) : ℕ := (E.filter fun e => e.1 == v || e.2 == v).length
          let iso := ((List.range nH).filter fun v => deg v == 0).length
          decide (E.length + iso ≤ M) &&
            (List.range pat.tCard).all fun u => decide (pat.newDeg u ≤ deg u)) := by
    have hM : Primrec (fun q : (ℕ × FolioApexSnapPattern) × ℕ => q.1.1) := Primrec.fst.comp Primrec.fst
    have hpat : Primrec (fun q : (ℕ × FolioApexSnapPattern) × ℕ => q.1.2) := Primrec.snd.comp Primrec.fst
    have hnH : Primrec (fun q : (ℕ × FolioApexSnapPattern) × ℕ => q.2) := Primrec.snd
    have hbase : Primrec (fun q : (ℕ × FolioApexSnapPattern) × ℕ => q.1.2.edges) := primrec_pat_edges.comp hpat
    have hextraPool : Primrec (fun q : (ℕ × FolioApexSnapPattern) × ℕ =>
        ((List.range q.2).flatMap fun u =>
          (List.range (q.2 - (u + 1))).map fun d => (u, u + 1 + d)).filter fun e => !q.1.2.edges.contains e) :=
      primrec_list_filter₂ (primrec_allPairs.comp hnH)
        (primrec_bool_not.comp (primrec_list_contains.comp (hbase.comp Primrec.fst) Primrec.snd)).to₂
    have hsubs : Primrec (fun q : (ℕ × FolioApexSnapPattern) × ℕ =>
        FolioApexSnapPattern.hasAmbientBool.subsetsAtMost (q.1.1 - q.1.2.edges.length)
          (((List.range q.2).flatMap fun u =>
            (List.range (q.2 - (u + 1))).map fun d => (u, u + 1 + d)).filter fun e => !q.1.2.edges.contains e)) :=
      primrec_list_subsetsAtMost_hasAmbient.comp
        (Primrec.nat_sub.comp hM (Primrec.list_length.comp hbase)) hextraPool
    have hdeg : Primrec₂ (fun (E : List (ℕ × ℕ)) (v : ℕ) =>
        (E.filter fun e => e.1 == v || e.2 == v).length) := by
      have hf := primrec_list_filter₂ (f := fun p : List (ℕ × ℕ) × ℕ => p.1) Primrec.fst
        (primrec_bool_or.comp
          (primrec_beq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
          (primrec_beq.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))).to₂
      exact (Primrec.list_length.comp hf).to₂
    have hE : Primrec (fun r : ((ℕ × FolioApexSnapPattern) × ℕ) × List (ℕ × ℕ) => r.1.1.2.edges ++ r.2) :=
      Primrec.list_append.comp (hbase.comp Primrec.fst) Primrec.snd
    have hiso : Primrec (fun r : ((ℕ × FolioApexSnapPattern) × ℕ) × List (ℕ × ℕ) =>
        ((List.range r.1.2).filter fun v =>
          ((r.1.1.2.edges ++ r.2).filter fun e => e.1 == v || e.2 == v).length == 0).length) :=
      Primrec.list_length.comp (primrec_list_filter₂
        (Primrec.list_range.comp (hnH.comp Primrec.fst))
        (primrec_beq.comp (hdeg.comp (hE.comp Primrec.fst) Primrec.snd) (Primrec.const 0)).to₂)
    have hallDeg : Primrec (fun r : ((ℕ × FolioApexSnapPattern) × ℕ) × List (ℕ × ℕ) =>
        (List.range r.1.1.2.tCard).all fun u =>
          decide (r.1.1.2.newDeg u ≤ ((r.1.1.2.edges ++ r.2).filter fun e => e.1 == u || e.2 == u).length)) :=
      primrec_list_all
        (Primrec.list_range.comp (primrec_pat_tCard.comp (hpat.comp Primrec.fst)))
        (primrec_nat_le_bool.comp
          (primrec_pat_newDeg.comp (hpat.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
          (hdeg.comp (hE.comp Primrec.fst) Primrec.snd)).to₂
    have hany : Primrec (fun q : (ℕ × FolioApexSnapPattern) × ℕ =>
        (FolioApexSnapPattern.hasAmbientBool.subsetsAtMost (q.1.1 - q.1.2.edges.length)
          (((List.range q.2).flatMap fun u =>
            (List.range (q.2 - (u + 1))).map fun d => (u, u + 1 + d)).filter fun e => !q.1.2.edges.contains e)).any
          fun extra =>
            let E := q.1.2.edges ++ extra
            let deg (v : ℕ) : ℕ := (E.filter fun e => e.1 == v || e.2 == v).length
            let iso := ((List.range q.2).filter fun v => deg v == 0).length
            decide (E.length + iso ≤ q.1.1) &&
              (List.range q.1.2.tCard).all fun u => decide (q.1.2.newDeg u ≤ deg u)) :=
      primrec_list_any hsubs
        (primrec_bool_and.comp
          (primrec_nat_le_bool.comp (Primrec.nat_add.comp (Primrec.list_length.comp hE) hiso)
            (hM.comp Primrec.fst))
          hallDeg).to₂
    exact Primrec.ite (Primrec.nat_lt.comp hM (Primrec.list_length.comp hbase)) (Primrec.const false) hany
  refine (primrec_list_any
    (Primrec.list_range.comp (Primrec.nat_sub.comp
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst))
      (primrec_pat_tCard.comp Primrec.snd)))
    (hcheckN.comp (Primrec.pair Primrec.fst
      (Primrec.nat_add.comp (primrec_pat_tCard.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd))).to₂).to₂

private lemma primrec_filterValidPats :
    Primrec (fun q : (ℕ × ℕ × ℕ) × (List (ℕ × ℕ) × List (List ℕ) × List (List (Sum ℕ ℕ))) =>
      let M := q.1.1; let tCard := q.1.2.1; let s := q.1.2.2
      let edges := q.2.1; let outMask := q.2.2.1; let fs := q.2.2.2
      fs.filterMap fun f =>
        let pat : FolioApexSnapPattern := ⟨tCard, edges, outMask, s, f⟩
        if pat.hasAmbientBool M then some pat else none) := by
  have hmk : Primrec (fun z : ((ℕ × ℕ × ℕ) × (List (ℕ × ℕ) × List (List ℕ) × List (List (Sum ℕ ℕ)))) × List (Sum ℕ ℕ) =>
      (⟨z.1.1.2.1, z.1.2.1, z.1.2.2.1, z.1.1.2.2, z.2⟩ : FolioApexSnapPattern)) :=
    primrec_pat_mk.comp (Primrec.pair
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
            Primrec.snd))))
  have hM : Primrec (fun z : ((ℕ × ℕ × ℕ) × (List (ℕ × ℕ) × List (List ℕ) × List (List (Sum ℕ ℕ)))) × List (Sum ℕ ℕ) =>
      z.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  refine Primrec.listFilterMap (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) ?_
  refine (Primrec.cond (primrec_hasAmbientBool.comp hM hmk)
    (Primrec.option_some.comp hmk) (Primrec.const none)).to₂.of_eq fun q f => ?_
  dsimp only
  cases (FolioApexSnapPattern.mk q.1.2.1 q.2.1 q.2.2.1 q.1.2.2 f).hasAmbientBool q.1.1 <;> rfl

private def folioApexValidFLists (tCard s : ℕ) : List (List (Sum ℕ ℕ)) :=
  let fPool : List (Sum ℕ ℕ) := (List.range tCard).map Sum.inl ++ (List.range s).map Sum.inr
  (allValidSnapPatterns.listsOfLen fPool s).filter fun f =>
    (List.range s).all fun c =>
      match f.getD c (Sum.inl 0) with
      | Sum.inl u => decide (u < tCard)
      | Sum.inr c' => decide (c' < s ∧ c' ≠ c ∧ f.getD c' (Sum.inl 0) = Sum.inr c)

private lemma primrec_folioApexValidFLists :
    Primrec (fun q : ℕ × ℕ => folioApexValidFLists q.1 q.2) := by
  have hfPool : Primrec (fun q : ℕ × ℕ =>
      (List.range q.1).map Sum.inl ++ (List.range q.2).map Sum.inr) :=
    Primrec.list_append.comp
      (Primrec.list_map (Primrec.list_range.comp Primrec.fst) (Primrec.sumInl.comp Primrec.snd).to₂)
      (Primrec.list_map (Primrec.list_range.comp Primrec.snd) (Primrec.sumInr.comp Primrec.snd).to₂)
  have hcand : Primrec (fun q : ℕ × ℕ =>
      allValidSnapPatterns.listsOfLen ((List.range q.1).map Sum.inl ++ (List.range q.2).map Sum.inr) q.2) :=
    primrec_list_listsOfLen.comp hfPool Primrec.snd
  have hpredC : Primrec₂ (fun (r : (ℕ × ℕ) × List (Sum ℕ ℕ)) (c : ℕ) =>
      match r.2.getD c (Sum.inl 0) with
      | Sum.inl u => decide (u < r.1.1)
      | Sum.inr c' => decide (c' < r.1.2 ∧ c' ≠ c ∧ r.2.getD c' (Sum.inl 0) = Sum.inr c)) := by
    have hinl : Primrec₂ (fun (w : ((ℕ × ℕ) × List (Sum ℕ ℕ)) × ℕ) (u : ℕ) => decide (u < w.1.1.1)) :=
      (primrec_nat_lt_bool.comp Primrec.snd (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).to₂
    have hc1 : Primrec (fun p : (((ℕ × ℕ) × List (Sum ℕ ℕ)) × ℕ) × ℕ => decide (p.2 < p.1.1.1.2)) :=
      primrec_nat_lt_bool.comp Primrec.snd (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
    have hc2 : Primrec (fun p : (((ℕ × ℕ) × List (Sum ℕ ℕ)) × ℕ) × ℕ => !(p.2 == p.1.2)) :=
      primrec_bool_not.comp (primrec_beq.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
    have hc3 : Primrec (fun p : (((ℕ × ℕ) × List (Sum ℕ ℕ)) × ℕ) × ℕ =>
        decide (p.1.1.2.getD p.2 (Sum.inl 0) = Sum.inr p.1.2)) :=
      PrimrecPred.decide (Primrec.eq.comp
        ((Primrec.list_getD (Sum.inl 0)).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
        (Primrec.sumInr.comp (Primrec.snd.comp Primrec.fst)))
    have hinr : Primrec₂ (fun (w : ((ℕ × ℕ) × List (Sum ℕ ℕ)) × ℕ) (c' : ℕ) =>
        decide (c' < w.1.1.2) && !(c' == w.2) && decide (w.1.2.getD c' (Sum.inl 0) = Sum.inr w.2)) :=
      (primrec_bool_and.comp (primrec_bool_and.comp hc1 hc2) hc3).to₂
    refine (Primrec.sumCasesOn
      ((Primrec.list_getD (Sum.inl 0)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      hinl hinr).to₂.of_eq fun r c => ?_
    cases r.2.getD c (Sum.inl 0) with
    | inl u => rfl
    | inr c' =>
      apply Bool.eq_iff_iff.mpr
      simp [and_assoc]
  exact primrec_list_filter₂ hcand
    (primrec_list_all (Primrec.list_range.comp (Primrec.snd.comp Primrec.fst)) hpredC).to₂

private def folioApexSnapPatsFor (M aPlusM tCard s : ℕ) : List FolioApexSnapPattern :=
  let allApexMasks := allValidSnapPatterns.subsets (List.range aPlusM)
  let pairPool := (List.range tCard).flatMap fun u =>
    (List.range (tCard - (u + 1))).map fun d => (u, u + 1 + d)
  let edgeLists := allValidSnapPatterns.subsetsAtMost (M - tCard) pairPool
  let maskLists := allValidSnapPatterns.listsOfLen allApexMasks tCard
  let validFLists := folioApexValidFLists tCard s
  edgeLists.flatMap fun edges =>
    maskLists.flatMap fun outMask =>
      validFLists.filterMap fun f =>
        let pat : FolioApexSnapPattern := ⟨tCard, edges, outMask, s, f⟩
        if pat.hasAmbientBool M then some pat else none

private lemma primrec_folioApexSnapPatsFor :
    Primrec (fun q : (ℕ × ℕ) × (ℕ × ℕ) => folioApexSnapPatsFor q.1.1 q.1.2 q.2.1 q.2.2) := by
  have hM : Primrec (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1) := Primrec.fst.comp Primrec.fst
  have hAp : Primrec (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.2) := Primrec.snd.comp Primrec.fst
  have hT : Primrec (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.2.1) := Primrec.fst.comp Primrec.snd
  have hS : Primrec (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.2.2) := Primrec.snd.comp Primrec.snd
  have hEdges := primrec_list_subsetsAtMost.comp (Primrec.nat_sub.comp hM hT) (primrec_allPairs.comp hT)
  have hMasks := primrec_list_listsOfLen.comp (primrec_list_subsets.comp (Primrec.list_range.comp hAp)) hT
  have hF := primrec_folioApexValidFLists.comp (Primrec.pair hT hS)
  have hLoopMask : Primrec₂ (fun (u : ((ℕ × ℕ) × (ℕ × ℕ)) × List (ℕ × ℕ)) (outMask : List (List ℕ)) =>
      (folioApexValidFLists u.1.2.1 u.1.2.2).filterMap fun f =>
        let pat : FolioApexSnapPattern := ⟨u.1.2.1, u.2, outMask, u.1.2.2, f⟩
        if pat.hasAmbientBool u.1.1.1 then some pat else none) :=
    (primrec_filterValidPats.comp (Primrec.pair
      (Primrec.pair (hM.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.pair (hT.comp (Primrec.fst.comp Primrec.fst)) (hS.comp (Primrec.fst.comp Primrec.fst))))
      (Primrec.pair (Primrec.snd.comp Primrec.fst)
        (Primrec.pair Primrec.snd (hF.comp (Primrec.fst.comp Primrec.fst)))))).to₂
  have hLoopEdge : Primrec₂ (fun (q : (ℕ × ℕ) × (ℕ × ℕ)) (edges : List (ℕ × ℕ)) =>
      (allValidSnapPatterns.listsOfLen (allValidSnapPatterns.subsets (List.range q.1.2)) q.2.1).flatMap fun outMask =>
        (folioApexValidFLists q.2.1 q.2.2).filterMap fun f =>
          let pat : FolioApexSnapPattern := ⟨q.2.1, edges, outMask, q.2.2, f⟩
          if pat.hasAmbientBool q.1.1 then some pat else none) :=
    (Primrec.list_flatMap (hMasks.comp Primrec.fst) hLoopMask).to₂
  exact Primrec.list_flatMap hEdges hLoopEdge

private lemma primrec_allValidSnapPatterns :
    Primrec (fun p : ℕ × ℕ × ℕ => allValidSnapPatterns p.1 p.2.1 p.2.2) := by
  have hM : Primrec (fun p : ℕ × ℕ × ℕ => p.1) := Primrec.fst
  have hAp : Primrec (fun p : ℕ × ℕ × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
  have hEta : Primrec (fun p : ℕ × ℕ × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
  have hinnerS : Primrec₂ (fun (q : (ℕ × ℕ × ℕ) × ℕ) (s : ℕ) =>
      folioApexSnapPatsFor q.1.1 q.1.2.1 q.2 s) :=
    (primrec_folioApexSnapPatsFor.comp (Primrec.pair
      (Primrec.pair (hM.comp (Primrec.fst.comp Primrec.fst)) (hAp.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂
  have houterT : Primrec₂ (fun (p : ℕ × ℕ × ℕ) (tCard : ℕ) =>
      (List.range (p.2.2 + 1)).flatMap fun s => folioApexSnapPatsFor p.1 p.2.1 tCard s) :=
    (Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp (hEta.comp Primrec.fst))) hinnerS).to₂
  exact (Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp hM)) houterT).of_eq fun _ => rfl

/-! ## Section 3: Direct `List ℕ` encoders for `Dyn.MSO2Formula` combinators and `folioApexFormula` -/

private def encNeg (a : List ℕ) : List ℕ := 7 :: a
private def encAnd (a b : List ℕ) : List ℕ := 8 :: (a ++ b)
private def encExV (x : ℕ) (a : List ℕ) : List ℕ := 9 :: x :: a
private def encExE (e : ℕ) (a : List ℕ) : List ℕ := 10 :: e :: a
private def encExVS (X : ℕ) (a : List ℕ) : List ℕ := 11 :: X :: a
private def encExES (Y : ℕ) (a : List ℕ) : List ℕ := 12 :: Y :: a
private def encOr (a b : List ℕ) : List ℕ := encNeg (encAnd (encNeg a) (encNeg b))
private def encImp (a b : List ℕ) : List ℕ := encNeg (encAnd a (encNeg b))
private def encIff (a b : List ℕ) : List ℕ := encAnd (encImp a b) (encImp b a)
private def encAllV (v : ℕ) (a : List ℕ) : List ℕ := encNeg (encExV v (encNeg a))

private def encConj : List (List ℕ) → List ℕ
  | [] => [7, 0]
  | a :: tl => encAnd a (encConj tl)

private def encDisj : List (List ℕ) → List ℕ
  | [] => [0]
  | a :: tl => encOr a (encDisj tl)

private def encExVRange (base : ℕ) : ℕ → List ℕ → List ℕ
  | 0, a => a
  | k + 1, a => encExV base (encExVRange (base + 1) k a)

private def encExVSRange (base : ℕ) : ℕ → List ℕ → List ℕ
  | 0, a => a
  | k + 1, a => encExVS base (encExVSRange (base + 1) k a)

private def encExESRange (base : ℕ) : ℕ → List ℕ → List ℕ
  | 0, a => a
  | k + 1, a => encExES base (encExESRange (base + 1) k a)

private lemma encConj_eq {c : ℕ} (fs : List (Dyn.MSO2Formula c)) :
    encConj (fs.map Dyn.MSO2Formula.encode) = (conj fs).encode := by
  induction fs with
  | nil => rfl
  | cons φ tl ih => simp [encConj, encAnd, conj, Dyn.MSO2Formula.encode, ih]

private lemma encDisj_eq {c : ℕ} (fs : List (Dyn.MSO2Formula c)) :
    encDisj (fs.map Dyn.MSO2Formula.encode) = (disj fs).encode := by
  induction fs with
  | nil => rfl
  | cons φ tl ih => simp [encDisj, encOr, encNeg, encAnd, disj, orForm, Dyn.MSO2Formula.encode, ih]

private lemma encExVRange_eq {c : ℕ} (base k : ℕ) (φ : Dyn.MSO2Formula c) :
    encExVRange base k φ.encode = (exVRange base k φ).encode := by
  induction k generalizing base with
  | zero => rfl
  | succ k ih => simp [encExVRange, encExV, exVRange, Dyn.MSO2Formula.encode, ih]

private lemma encExVSRange_eq {c : ℕ} (base k : ℕ) (φ : Dyn.MSO2Formula c) :
    encExVSRange base k φ.encode = (exVSRange base k φ).encode := by
  induction k generalizing base with
  | zero => rfl
  | succ k ih => simp [encExVSRange, encExVS, exVSRange, Dyn.MSO2Formula.encode, ih]

private lemma encExESRange_eq {c : ℕ} (base k : ℕ) (φ : Dyn.MSO2Formula c) :
    encExESRange base k φ.encode = (exESRange base k φ).encode := by
  induction k generalizing base with
  | zero => rfl
  | succ k ih => simp [encExESRange, encExES, exESRange, Dyn.MSO2Formula.encode, ih]

private lemma primrec_encNeg : Primrec encNeg :=
  Primrec.list_cons.comp (Primrec.const 7) Primrec.id

private lemma primrec_encAnd : Primrec₂ encAnd :=
  (Primrec.list_cons.comp (Primrec.const 8) (Primrec.list_append.comp Primrec.fst Primrec.snd)).to₂

private lemma primrec_encExV : Primrec₂ encExV :=
  (Primrec.list_cons.comp (Primrec.const 9) (Primrec.list_cons.comp Primrec.fst Primrec.snd)).to₂

private lemma primrec_encExE : Primrec₂ encExE :=
  (Primrec.list_cons.comp (Primrec.const 10) (Primrec.list_cons.comp Primrec.fst Primrec.snd)).to₂

private lemma primrec_encExVS : Primrec₂ encExVS :=
  (Primrec.list_cons.comp (Primrec.const 11) (Primrec.list_cons.comp Primrec.fst Primrec.snd)).to₂

private lemma primrec_encOr : Primrec₂ encOr :=
  (primrec_encNeg.comp (primrec_encAnd.comp (primrec_encNeg.comp Primrec.fst) (primrec_encNeg.comp Primrec.snd))).to₂

private lemma primrec_encImp : Primrec₂ encImp :=
  (primrec_encNeg.comp (primrec_encAnd.comp Primrec.fst (primrec_encNeg.comp Primrec.snd))).to₂

private lemma primrec_encIff : Primrec₂ encIff :=
  (primrec_encAnd.comp (primrec_encImp.comp Primrec.fst Primrec.snd) (primrec_encImp.comp Primrec.snd Primrec.fst)).to₂

private lemma primrec_encAllV : Primrec₂ encAllV :=
  (primrec_encNeg.comp (primrec_encExV.comp Primrec.fst (primrec_encNeg.comp Primrec.snd))).to₂

private lemma primrec_encConj : Primrec encConj := by
  refine (Primrec.list_foldr Primrec.id (Primrec.const [7, 0])
    (primrec_encAnd.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun ls => ?_
  induction ls with
  | nil => rfl
  | cons a tl ih =>
    dsimp only [id_eq] at ih ⊢
    simp [encConj, ih]

private lemma primrec_encDisj : Primrec encDisj := by
  refine (Primrec.list_foldr Primrec.id (Primrec.const [0])
    (primrec_encOr.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun ls => ?_
  induction ls with
  | nil => rfl
  | cons a tl ih =>
    dsimp only [id_eq] at ih ⊢
    simp [encDisj, ih]

private lemma primrec_encExRange (tag : ℕ) (f : ℕ → ℕ → List ℕ → List ℕ)
    (hf0 : ∀ b a, f b 0 a = a)
    (hfs : ∀ b k a, f b (k + 1) a = tag :: b :: f (b + 1) k a) :
    Primrec (fun p : ℕ × ℕ × List ℕ => f p.1 p.2.1 p.2.2) := by
  -- Note `f base k a = ((List.range k).map fun i => base + i).foldr (fun v acc => tag :: v :: acc) a`!
  have hvars : Primrec (fun p : ℕ × ℕ × List ℕ => (List.range p.2.1).map fun i => p.1 + i) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  have hstep : Primrec₂ (fun (_ : ℕ × ℕ × List ℕ) (x : ℕ × List ℕ) => tag :: x.1 :: x.2) :=
    (Primrec.list_cons.comp (Primrec.const tag)
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))).to₂
  refine (Primrec.list_foldr hvars (Primrec.snd.comp Primrec.snd) hstep).of_eq fun p => ?_
  rcases p with ⟨base, k, a⟩
  induction k generalizing base with
  | zero => simp [hf0]
  | succ k ih =>
    dsimp only at ih ⊢
    rw [hfs, ← ih (base + 1), List.range_succ_eq_map, List.map_cons, List.foldr_cons, Nat.add_zero]
    congr 3
    rw [List.map_map]
    exact congrFun (congrArg List.map (funext fun i => by show base + (i + 1) = base + 1 + i; wr_omega)) _

private lemma primrec_encExVRange :
    Primrec (fun p : ℕ × ℕ × List ℕ => encExVRange p.1 p.2.1 p.2.2) :=
  primrec_encExRange 9 encExVRange (fun _ _ => rfl) (fun _ _ _ => rfl)

private lemma primrec_encExVSRange :
    Primrec (fun p : ℕ × ℕ × List ℕ => encExVSRange p.1 p.2.1 p.2.2) :=
  primrec_encExRange 11 encExVSRange (fun _ _ => rfl) (fun _ _ _ => rfl)

private lemma primrec_encExESRange :
    Primrec (fun p : ℕ × ℕ × List ℕ => encExESRange p.1 p.2.1 p.2.2) :=
  primrec_encExRange 12 encExESRange (fun _ _ => rfl) (fun _ _ _ => rfl)

private lemma primrec_encList3 {α : Type*} [Primcodable α] {f g h : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec (fun x => [f x, g x, h x]) :=
  Primrec.list_cons.comp hf (Primrec.list_cons.comp hg (Primrec.list_cons.comp hh (Primrec.const [])))

-- Encodings of the atomic/basic `FolioApexMso` combinators
private def encAdj (x y : ℕ) : List ℕ :=
  encAnd (encNeg [1, x, y]) (encExE 0 (encAnd [3, x, 0] [3, y, 0]))

private def encVNonemptyAt (vt X : ℕ) : List ℕ := encExV vt [4, vt, X]
private def encVSubsetAt (vt X Y : ℕ) : List ℕ := encAllV vt (encImp [4, vt, X] [4, vt, Y])
private def encVDisjointAt (vt X Y : ℕ) : List ℕ := encNeg (encExV vt (encAnd [4, vt, X] [4, vt, Y]))
private def encVAdjSetAt (vt u S : ℕ) : List ℕ := encExV vt (encAnd [4, vt, S] (encAdj u vt))
private def encVJoin (X Y : ℕ) : List ℕ := encExV 1 (encExV 2 (encAnd [4, 1, X] (encAnd [4, 2, Y] (encAdj 1 2))))
private def encVAvoidsColor (c X : ℕ) : List ℕ := encNeg (encExV 1 (encAnd [4, 1, X] [6, c, 1]))

private def encVAvoidsColors (k v : ℕ) : List ℕ :=
  encConj ((List.range k).map fun c => encNeg [6, c, v])

private def encVSAvoidsColors (vt k X : ℕ) : List ℕ :=
  encAllV vt (encImp [4, vt, X] (encVAvoidsColors k vt))

private def encVConnectedAt (vt1 vt2 vst X : ℕ) : List ℕ :=
  encAnd (encVNonemptyAt vt1 X)
    (encNeg (encExVS vst
      (encAnd (encVSubsetAt vt1 vst X)
        (encAnd (encVNonemptyAt vt1 vst)
          (encAnd (encExV vt1 (encAnd [4, vt1, X] (encNeg [4, vt1, vst])))
            (encNeg (encExV vt1 (encExV vt2
              (encAnd [4, vt1, vst]
                (encAnd [4, vt2, X]
                  (encAnd (encNeg [4, vt2, vst]) (encAdj vt1 vt2))))))))))))

private def encVConnected (X S : ℕ) : List ℕ :=
  encAnd (encExV 1 [4, 1, X])
    (encNeg (encExVS S
      (encAnd (encNeg (encExV 1 (encAnd [4, 1, S] (encNeg [4, 1, X]))))
        (encAnd (encExV 1 [4, 1, S])
          (encAnd (encExV 1 (encAnd [4, 1, X] (encNeg [4, 1, S])))
            (encNeg (encExV 1 (encExV 2
              (encAnd [4, 1, S]
                (encAnd [4, 2, X]
                  (encAnd (encNeg [4, 2, S]) (encAdj 1 2))))))))))))

private def encEJoinsIn (E u v : ℕ) : List ℕ :=
  encAnd (encNeg [1, u, v]) (encExE 0 (encAnd [5, 0, E] (encAnd [3, u, 0] [3, v, 0])))

private def encEConnectedAt (vt1 vt2 vst P E : ℕ) : List ℕ :=
  encAnd
    (encNeg (encExE 0 (encAnd [5, 0, E] (encExV vt1 (encAnd [3, vt1, 0] (encNeg [4, vt1, P]))))))
    (encAnd (encVNonemptyAt vt1 P)
      (encNeg (encExVS vst
        (encAnd (encVSubsetAt vt1 vst P)
          (encAnd (encVNonemptyAt vt1 vst)
            (encAnd (encExV vt1 (encAnd [4, vt1, P] (encNeg [4, vt1, vst])))
              (encNeg (encExV vt1 (encExV vt2
                (encAnd [4, vt1, vst]
                  (encAnd [4, vt2, P]
                    (encAnd (encNeg [4, vt2, vst]) (encEJoinsIn E vt1 vt2)))))))))))))

private def encVDeg1InE (E v : ℕ) : List ℕ :=
  encExE 0 (encAnd [5, 0, E] (encAnd [3, v, 0]
    (encNeg (encExE 1 (encAnd [5, 1, E] (encAnd [3, v, 1] (encNeg [2, 0, 1])))))))

private def encVDeg2InE (E v : ℕ) : List ℕ :=
  encExE 0 (encExE 1
    (encAnd [5, 0, E] (encAnd [5, 1, E]
      (encAnd [3, v, 0] (encAnd [3, v, 1] (encAnd (encNeg [2, 0, 1])
        (encNeg (encExE 2 (encAnd [5, 2, E] (encAnd [3, v, 2]
          (encAnd (encNeg [2, 2, 0]) (encNeg [2, 2, 1]))))))))))))

private def encSimplePathForm (vt1 vt2 vst P E u v : ℕ) : List ℕ :=
  encAnd (encNeg [1, u, v])
    (encAnd [4, u, P]
      (encAnd [4, v, P]
        (encAnd (encEConnectedAt vt1 vt2 vst P E)
          (encAnd (encVDeg1InE E u)
            (encAnd (encVDeg1InE E v)
              (encAllV vt1 (encImp (encAnd [4, vt1, P] (encAnd (encNeg [1, vt1, u]) (encNeg [1, vt1, v])))
                (encVDeg2InE E vt1))))))))

private def encTorsoAdjForm (vt1 vt2 vst1 vst2 vsComp vsZ u v : ℕ) : List ℕ :=
  encAnd (encNeg [1, u, v])
    (encAnd [4, u, vsZ]
      (encAnd [4, v, vsZ]
        (encOr (encAdj u v)
          (encExVS vst1
            (encAnd (encVSubsetAt vt1 vst1 vsComp)
              (encAnd (encVDisjointAt vt1 vst1 vsZ)
                (encAnd (encVConnectedAt vt1 vt2 vst2 vst1)
                  (encAnd (encVAdjSetAt vt1 u vst1) (encVAdjSetAt vt1 v vst1)))))))))

private def encTorsoConnForm (vt1 vt2 vt3 vt4 vst0 vst1 vst2 vsComp vsZ X : ℕ) : List ℕ :=
  encAnd (encVNonemptyAt vt1 X)
    (encNeg (encExVS vst0
      (encAnd (encVSubsetAt vt1 vst0 X)
        (encAnd (encVNonemptyAt vt1 vst0)
          (encAnd (encExV vt1 (encAnd [4, vt1, X] (encNeg [4, vt1, vst0])))
            (encNeg (encExV vt1 (encExV vt2
              (encAnd [4, vt1, vst0]
                (encAnd [4, vt2, X]
                  (encAnd (encNeg [4, vt2, vst0])
                    (encTorsoAdjForm vt3 vt4 vst1 vst2 vsComp vsZ vt1 vt2))))))))))))

private def encTorsoJoinForm (vt1 vt2 vt3 vt4 vst1 vst2 vsComp vsZ X Y : ℕ) : List ℕ :=
  encExV vt1 (encExV vt2
    (encAnd [4, vt1, X]
      (encAnd [4, vt2, Y]
        (encTorsoAdjForm vt3 vt4 vst1 vst2 vsComp vsZ vt1 vt2))))

private def encNoCrossForm (vt1 vt2 vst0 vst1 vst2 vsComp c0 c1 c2 c3 : ℕ) : List ℕ :=
  encNeg (encExVS vst0 (encExVS vst1
    (encAnd (encVSubsetAt vt1 vst0 vsComp)
      (encAnd (encVSubsetAt vt1 vst1 vsComp)
        (encAnd (encVDisjointAt vt1 vst0 vst1)
          (encAnd (encVConnectedAt vt1 vt2 vst2 vst0)
            (encAnd (encVConnectedAt vt1 vt2 vst2 vst1)
              (encAnd [4, c0, vst0]
                (encAnd [4, c2, vst0]
                  (encAnd [4, c1, vst1] [4, c3, vst1]))))))))))

private def encWrapExVS : List ℕ → List ℕ → List ℕ
  | [], a => a
  | v :: vs, a => encExVS v (encWrapExVS vs a)

private lemma encWrapExVS_eq {c : ℕ} (L : List ℕ) (φ : Dyn.MSO2Formula c) :
    encWrapExVS L φ.encode = (linkKToCorners.wrapEx L φ).encode := by
  induction L with
  | nil => rfl
  | cons v vs ih => simp [encWrapExVS, encExVS, linkKToCorners.wrapEx, Dyn.MSO2Formula.encode, ih]

private def encLinkKToCorners (vt1 vt2 vst0 vst1 vst2 vst3 vst4 vsComp : ℕ)
    (corners zs : List ℕ) : List ℕ :=
  let ks : List ℕ := [vst0, vst1, vst2, vst3].take zs.length
  let permDisj : List (List ℕ) :=
    match zs.length with
    | 1 => corners.map fun c => [c]
    | 2 => corners.flatMap fun c1 =>
             (corners.filter (· ≠ c1)).map fun c2 => [c1, c2]
    | 3 => corners.flatMap fun c1 =>
             (corners.filter (· ≠ c1)).flatMap fun c2 =>
               (corners.filter fun c3 => c3 ≠ c1 && c3 ≠ c2).map fun c3 => [c1, c2, c3]
    | 4 => corners.flatMap fun c1 =>
             (corners.filter (· ≠ c1)).flatMap fun c2 =>
               (corners.filter fun c3 => c3 ≠ c1 && c3 ≠ c2).flatMap fun c3 =>
                 (corners.filter fun c4 => c4 ≠ c1 && c4 ≠ c2 && c4 ≠ c3).map fun c4 => [c1, c2, c3, c4]
    | _ => [[]]
  encWrapExVS ks
    (encAnd
      (encConj (ks.map fun K => encAnd (encVSubsetAt vt1 K vsComp) (encVConnectedAt vt1 vt2 vst4 K)))
      (encAnd
        (encConj ((List.range ks.length).flatMap fun i =>
          (List.range (ks.length - (i + 1))).map fun d =>
            encVDisjointAt vt1 (ks.getD i 0) (ks.getD (i + 1 + d) 0)))
        (encAnd
          (encConj ((List.range ks.length).map fun i => [4, zs.getD i 0, ks.getD i 0]))
          (encDisj (permDisj.map fun cs =>
            encConj ((List.range ks.length).map fun i => [4, cs.getD i 0, ks.getD i 0]))))))

private def encLinkedBag4Form (vt0 vt1 vt2 vt3 vt4 vt5 vst0 vst1 vst2 vst3 vst4 vsComp vsZ c0 c1 c2 c3 : ℕ) :
    List ℕ :=
  let corners := [c0, c1, c2, c3]
  let threeNbr : List ℕ :=
    encNeg (encExVS vst0
      (encAnd (encVSubsetAt vt4 vst0 vsComp)
        (encAnd (encVDisjointAt vt4 vst0 vsZ)
          (encAnd (encVConnectedAt vt4 vt5 vst1 vst0)
            (encExV vt0 (encExV vt1 (encExV vt2 (encExV vt3
              (encAnd [4, vt0, vsZ] (encAnd [4, vt1, vsZ] (encAnd [4, vt2, vsZ] (encAnd [4, vt3, vsZ]
                (encAnd (encNeg [1, vt0, vt1]) (encAnd (encNeg [1, vt0, vt2]) (encAnd (encNeg [1, vt0, vt3])
                  (encAnd (encNeg [1, vt1, vt2]) (encAnd (encNeg [1, vt1, vt3]) (encAnd (encNeg [1, vt2, vt3])
                    (encAnd (encVAdjSetAt vt4 vt0 vst0) (encAnd (encVAdjSetAt vt4 vt1 vst0)
                      (encAnd (encVAdjSetAt vt4 vt2 vst0) (encVAdjSetAt vt4 vt3 vst0))))))))))))))))))))))
  let link1 : List ℕ :=
    encAllV vt0 (encImp [4, vt0, vsZ]
      (encLinkKToCorners vt4 vt5 vst0 vst1 vst2 vst3 vst4 vsComp corners [vt0]))
  let link2 : List ℕ :=
    encAllV vt0 (encAllV vt1 (encImp
      (encAnd [4, vt0, vsZ] (encAnd [4, vt1, vsZ] (encNeg [1, vt0, vt1])))
      (encLinkKToCorners vt4 vt5 vst0 vst1 vst2 vst3 vst4 vsComp corners [vt0, vt1])))
  let link3 : List ℕ :=
    encAllV vt0 (encAllV vt1 (encAllV vt2 (encImp
      (encAnd [4, vt0, vsZ] (encAnd [4, vt1, vsZ] (encAnd [4, vt2, vsZ]
        (encAnd (encNeg [1, vt0, vt1]) (encAnd (encNeg [1, vt0, vt2]) (encNeg [1, vt1, vt2]))))))
      (encLinkKToCorners vt4 vt5 vst0 vst1 vst2 vst3 vst4 vsComp corners [vt0, vt1, vt2]))))
  let link4 : List ℕ :=
    encAllV vt0 (encAllV vt1 (encAllV vt2 (encAllV vt3 (encImp
      (encAnd [4, vt0, vsZ] (encAnd [4, vt1, vsZ] (encAnd [4, vt2, vsZ] (encAnd [4, vt3, vsZ]
        (encAnd (encNeg [1, vt0, vt1]) (encAnd (encNeg [1, vt0, vt2]) (encAnd (encNeg [1, vt0, vt3])
          (encAnd (encNeg [1, vt1, vt2]) (encAnd (encNeg [1, vt1, vt3]) (encNeg [1, vt2, vt3]))))))))))
      (encLinkKToCorners vt4 vt5 vst0 vst1 vst2 vst3 vst4 vsComp corners [vt0, vt1, vt2, vt3])))))
  encAnd (encVSubsetAt vt4 vsZ vsComp)
    (encAnd [4, c0, vsZ]
      (encAnd [4, c1, vsZ]
        (encAnd [4, c2, vsZ]
          (encAnd [4, c3, vsZ]
            (encAnd threeNbr (encAnd link1 (encAnd link2 (encAnd link3 link4))))))))

private def encWsCellVs (vsPartBase q bi bj i j : ℕ) : ℕ :=
  let N := 8 * (q + 2)
  let r0 := q + 2 + bi * (2 * q + 4)
  let c0 := q + 2 + bj * (2 * q + 4)
  vsPartBase + (r0 + i + 2) * N + (c0 + j + 2)

private def encWsDiskCellVsList (vsPartBase q bi bj ℓ : ℕ) : List ℕ :=
  let lo := q - 1 - ℓ
  let hi := q + ℓ
  (List.range (hi + 1 - lo)).flatMap fun di =>
    (List.range (hi + 1 - lo)).map fun dj =>
      encWsCellVs vsPartBase q bi bj (lo + di) (lo + dj)

private def encWsFrameLRCells (vsPartBase q bi bj ℓ : ℕ) : List (ℕ × ℕ × ℕ) :=
  if ℓ < q then
    let lo := q - 1 - ℓ
    let hi := q + ℓ
    let innerCount := hi - lo - 1
    let rightCells : List (ℕ × ℕ × ℕ) :=
      (List.range innerCount).map fun d =>
        let i := lo + 1 + d
        (i, hi, encWsCellVs vsPartBase q bi bj i hi)
    let leftCells : List (ℕ × ℕ × ℕ) :=
      (List.range innerCount).map fun d =>
        let i := hi - 1 - d
        (i, lo, encWsCellVs vsPartBase q bi bj i lo)
    rightCells ++ leftCells
  else []

private def encVInDiskForm (vsPartBase q bi bj ℓ v : ℕ) : List ℕ :=
  encDisj ((encWsDiskCellVsList vsPartBase q bi bj ℓ).map fun C => [4, v, C])

private def encVInDiskExtForm (vt1 vt2 vst0 vst1 vsComp vsZ vsPartBase q bi bj ℓ v : ℕ) : List ℕ :=
  encOr (encVInDiskForm vsPartBase q bi bj ℓ v)
    (encAnd [4, v, vsComp]
      (encAnd (encNeg [4, v, vsZ])
        (encExVS vst0
          (encAnd (encVSubsetAt vt1 vst0 vsComp)
            (encAnd (encVDisjointAt vt1 vst0 vsZ)
              (encAnd [4, v, vst0]
                (encAnd (encVConnectedAt vt1 vt2 vst1 vst0)
                  (encAnd
                    (encNeg (encExV vt1 (encExV vt2
                      (encAnd [4, vt1, vst0]
                        (encAnd [4, vt2, vsComp]
                          (encAnd (encNeg [4, vt2, vsZ])
                            (encAnd (encNeg [4, vt2, vst0]) (encAdj vt1 vt2))))))))
                    (encAnd
                      (encExV vt1 (encAnd [4, vt1, vsZ] (encVAdjSetAt vt2 vt1 vst0)))
                      (encAllV vt1 (encImp (encAnd [4, vt1, vsZ] (encVAdjSetAt vt2 vt1 vst0))
                        (encVInDiskForm vsPartBase q bi bj ℓ vt1))))))))))))

private def encVAdjApexForm (a vt vApBase idx v : ℕ) : List ℕ :=
  if idx < a then
    encExV vt (encAnd [6, idx, vt] (encAdj v vt))
  else
    encAdj v (vApBase + (idx - a))

private def encSnapDistinct (vSnapBase nVerts : ℕ) : List ℕ :=
  encConj ((List.range nVerts).flatMap fun i =>
    (List.range (nVerts - (i + 1))).map fun d =>
      encNeg [1, vSnapBase + i, vSnapBase + (i + 1 + d)])

private def encSnapOld (a q bi bj vApBase vSnapBase vScr vsComp vsZ vsPartBase vsScr ℓ : ℕ)
    (pat : FolioApexSnapPattern) : List ℕ :=
  encConj ((List.range pat.tCard).map fun u =>
    encAnd
      (encVInDiskExtForm vScr (vScr + 1) vsScr (vsScr + 1) vsComp vsZ vsPartBase q bi bj (ℓ - 1) (vSnapBase + u))
      (encConj ((pat.outMask.getD u []).map fun idx =>
        encVAdjApexForm a vScr vApBase idx (vSnapBase + u))))

private def encSnapNewLR (vSnapBase tCard s : ℕ) (lrCells : List (ℕ × ℕ × ℕ)) : List ℕ :=
  encConj ((List.range s).map fun c =>
    encDisj (lrCells.map fun entry => [4, vSnapBase + tCard + c, entry.2.2]))

private def encSnapNewOrd (vSnapBase tCard s : ℕ) (lrCells : List (ℕ × ℕ × ℕ)) : List ℕ :=
  encConj ((List.range s).flatMap fun c1 =>
    (List.range (s - (c1 + 1))).map fun d =>
      let c2 := c1 + 1 + d
      encConj ((List.range lrCells.length).flatMap fun k1 =>
        (List.range (k1 + 1)).map fun k2 =>
          encNeg (encAnd [4, vSnapBase + tCard + c1, (lrCells.getD k1 (0, 0, 0)).2.2]
                         [4, vSnapBase + tCard + c2, (lrCells.getD k2 (0, 0, 0)).2.2])))

private def encSnapPaths (q bi bj vSnapBase vScr vsComp vsZ vsD vsPartBase vsSnapPBase vsScr esSnapBase ℓ nVerts : ℕ)
    (edges : List (ℕ × ℕ)) : List ℕ :=
  encConj ((List.range edges.length).map fun k =>
    let e := edges.getD k (0, 0)
    let pk := vsSnapPBase + k
    let ek := esSnapBase + k
    let vu := vSnapBase + e.1
    let vv := vSnapBase + e.2
    encAnd (encSimplePathForm vScr (vScr + 1) vsScr pk ek vu vv)
      (encAnd
        (encAllV vScr (encImp [4, vScr, pk]
          (encVInDiskExtForm (vScr + 1) (vScr + 2) vsScr (vsScr + 1) vsComp vsZ vsPartBase q bi bj ℓ vScr)))
        (encAnd
          (encConj ((List.range nVerts).filterMap fun w =>
            if w ≠ e.1 ∧ w ≠ e.2 then some (encNeg [4, vSnapBase + w, pk]) else none))
          (encAllV vScr (encImp
            (encAnd [4, vScr, pk] (encAnd (encNeg [1, vScr, vu]) (encAnd (encNeg [1, vScr, vv]) [4, vScr, vsD])))
            (encVInDiskForm vsPartBase q bi bj (ℓ - 1) vScr))))))

private def encSnapPathDisj (vSnapBase vScr vsSnapPBase : ℕ) (edges : List (ℕ × ℕ)) : List ℕ :=
  encConj ((List.range edges.length).flatMap fun k1 =>
    let e1 := edges.getD k1 (0, 0)
    (List.range (edges.length - (k1 + 1))).map fun d =>
      let k2 := k1 + 1 + d
      let e2 := edges.getD k2 (0, 0)
      encNeg (encExV vScr
        (encAnd [4, vScr, vsSnapPBase + k1]
          (encAnd [4, vScr, vsSnapPBase + k2]
            (encAnd (encNeg [1, vScr, vSnapBase + e1.1])
              (encAnd (encNeg [1, vScr, vSnapBase + e1.2])
                (encAnd (encNeg [1, vScr, vSnapBase + e2.1])
                  (encNeg [1, vScr, vSnapBase + e2.2]))))))))

private def encSnapRealizableForm (a q bi bj
    vApBase vSnapBase vScr vsComp vsZ vsD vsPartBase vsSnapPBase vsScr esSnapBase ℓ : ℕ)
    (pat : FolioApexSnapPattern) : List ℕ :=
  let nVerts := pat.tCard + pat.s
  let edges := pat.allEdges
  let nEdges := edges.length
  let lrCells := encWsFrameLRCells vsPartBase q bi bj ℓ
  encExVRange vSnapBase nVerts
    (encExVSRange vsSnapPBase nEdges
      (encExESRange esSnapBase nEdges
        (encAnd (encSnapDistinct vSnapBase nVerts)
          (encAnd (encSnapOld a q bi bj vApBase vSnapBase vScr vsComp vsZ vsPartBase vsScr ℓ pat)
            (encAnd (encSnapNewLR vSnapBase pat.tCard pat.s lrCells)
              (encAnd (encSnapNewOrd vSnapBase pat.tCard pat.s lrCells)
                (encAnd (encSnapPaths q bi bj vSnapBase vScr vsComp vsZ vsD vsPartBase vsSnapPBase vsScr esSnapBase ℓ nVerts edges)
                  (encSnapPathDisj vSnapBase vScr vsSnapPBase edges))))))))

private def encBlockStampBody (a mA q lam η μ M_snap bi bj
    vApBase vSnapBase vScr vsComp vsZ vsD vsB vsPartBase vsSnapPBase vsScr esSnapBase : ℕ) :
    List ℕ :=
  let N := 8 * (q + 2)
  let r0 := q + 2 + bi * (2 * q + 4)
  let c0 := q + 2 + bj * (2 * q + 4)
  let bFree :=
    encConj ((List.range (2 * q + 4)).flatMap fun i =>
      (List.range (2 * q + 4)).map fun j =>
        encVDisjointAt vScr (vsPartBase + (r0 + i) * N + (c0 + j)) vsB)
  let pats := allValidSnapPatterns M_snap (a + mA) η
  let maxS := q / lam + 1 - μ
  let stampDisj :=
    encDisj ((List.range maxS).map fun idx =>
      let s := idx + 1
      let t0 := lam * s - 1
      let upCell := encWsCellVs vsPartBase q bi bj (q - 1 - t0) (q - 1 - t0)
      encAnd [4, 0, upCell]
        (encConj ((List.range (μ - 1)).map fun j =>
          let ℓ1 := lam * (s + j) - 1
          let ℓ2 := lam * (s + j + 1) - 1
          encConj (pats.map fun pat =>
            encIff
              (encSnapRealizableForm a q bi bj vApBase vSnapBase vScr vsComp vsZ vsD
                vsPartBase vsSnapPBase vsScr esSnapBase ℓ1 pat)
              (encSnapRealizableForm a q bi bj vApBase vSnapBase vScr vsComp vsZ vsD
                vsPartBase vsSnapPBase vsScr esSnapBase ℓ2 pat)))))
  encAnd bFree stampDisj

private def encIrrWallDistinct (vWallBase nv : ℕ) : List ℕ :=
  encConj ((List.range nv).flatMap fun i =>
    (List.range (nv - (i + 1))).map fun d' =>
      encNeg [1, vWallBase + i, vWallBase + (i + 1 + d')])

private def encIrrWallClean (a vWallBase nv : ℕ) : List ℕ :=
  encConj ((List.range nv).map fun i =>
    encAnd (encVAvoidsColors (a + 1) (vWallBase + i)) (encNeg [4, vWallBase + i, 0]))

private def encIrrWallPaths (a vWallBase vScr vsScr nv : ℕ) (wallEdges : List (ℕ × ℕ)) : List ℕ :=
  encConj ((List.range wallEdges.length).map fun k =>
    let e := wallEdges.getD k (0, 0)
    let pk := 8 + k
    let ek := 0 + k
    let vu := vWallBase + e.1
    let vv := vWallBase + e.2
    encAnd (encSimplePathForm vScr (vScr + 1) vsScr pk ek vu vv)
      (encAnd (encVSAvoidsColors vScr (a + 1) pk)
        (encAnd (encVDisjointAt vScr pk 0)
          (encConj ((List.range nv).filterMap fun w =>
            if w ≠ e.1 ∧ w ≠ e.2 then some (encNeg [4, vWallBase + w, pk]) else none)))))

private def encIrrWallPathsDisj (vWallBase vScr : ℕ) (wallEdges : List (ℕ × ℕ)) : List ℕ :=
  encConj ((List.range wallEdges.length).flatMap fun k1 =>
    let e1 := wallEdges.getD k1 (0, 0)
    (List.range (wallEdges.length - (k1 + 1))).map fun d' =>
      let k2 := k1 + 1 + d'
      let e2 := wallEdges.getD k2 (0, 0)
      encNeg (encExV vScr
        (encAnd [4, vScr, 8 + k1]
          (encAnd [4, vScr, 8 + k2]
            (encAnd (encNeg [1, vScr, vWallBase + e1.1])
              (encAnd (encNeg [1, vScr, vWallBase + e1.2])
                (encAnd (encNeg [1, vScr, vWallBase + e2.1])
                  (encNeg [1, vScr, vWallBase + e2.2]))))))))

private def encIrrPerDef (vScr : ℕ) (perimIdxs : List ℕ) : List ℕ :=
  encAllV vScr (encIff [4, vScr, 1]
    (encDisj (perimIdxs.map fun k => [4, vScr, 8 + k])))

private def encIrrCompIntDef (a vScr vsScr vInner : ℕ) : List ℕ :=
  encAnd (encVSAvoidsColors vScr (a + 1) 2)
    (encAnd (encVDisjointAt vScr 2 0)
      (encAnd (encVDisjointAt vScr 2 1)
        (encAnd [4, vInner, 2]
          (encAnd (encVConnectedAt vScr (vScr + 1) vsScr 2)
            (encNeg (encExV vScr (encExV (vScr + 1)
              (encAnd [4, vScr, 2]
                (encAnd (encVAvoidsColors (a + 1) (vScr + 1))
                  (encAnd (encNeg [4, vScr + 1, 0])
                    (encAnd (encNeg [4, vScr + 1, 1])
                      (encAnd (encNeg [4, vScr + 1, 2]) (encAdj vScr (vScr + 1))))))))))))))

private def encIrrCompDef (a vScr vsScr c0 c1 c2 c3 : ℕ) : List ℕ :=
  encAnd (encAllV vScr (encIff [4, vScr, 3] (encOr [4, vScr, 1] [4, vScr, 2])))
    (encAnd
      (encNeg (encExV vScr (encExV (vScr + 1)
        (encAnd [4, vScr, 3] (encAnd [6, a, vScr + 1] (encAdj vScr (vScr + 1)))))))
      (encNoCrossForm vScr (vScr + 1) vsScr (vsScr + 1) (vsScr + 2) 3 c0 c1 c2 c3))

private def encIrrMarksDef (vScr vsScr : ℕ) : List ℕ :=
  encAnd
    (encAllV vScr (encIff [4, vScr, 5]
      (encAnd [4, vScr, 4]
        (encOr [4, vScr, 1]
          (encExVS vsScr
            (encAnd (encVSubsetAt (vScr + 1) vsScr 3)
              (encAnd (encVDisjointAt (vScr + 1) vsScr 4)
                (encAnd (encVConnectedAt (vScr + 1) (vScr + 2) (vsScr + 1) vsScr)
                  (encAnd (encExV (vScr + 1) (encAnd [4, vScr + 1, vsScr] [4, vScr + 1, 1]))
                    (encVAdjSetAt (vScr + 1) vScr vsScr))))))))))
    (encTorsoConnForm vScr (vScr + 1) (vScr + 2) (vScr + 3) vsScr (vsScr + 1) (vsScr + 2) 3 4 5)

private def encIrrDDef (vScr vsScr : ℕ) : List ℕ :=
  encAnd (encVSubsetAt vScr 6 4)
    (encAnd (encVDisjointAt vScr 6 5)
      (encAnd (encTorsoConnForm vScr (vScr + 1) (vScr + 2) (vScr + 3) vsScr (vsScr + 1) (vsScr + 2) 3 4 6)
        (encAllV vScr (encAllV (vScr + 1)
          (encImp (encAnd [4, vScr, 6] (encTorsoAdjForm (vScr + 2) (vScr + 3) vsScr (vsScr + 1) 3 4 vScr (vScr + 1)))
            (encOr [4, vScr + 1, 6] [4, vScr + 1, 5]))))))

private def encIrrBDef (vScr vsScr : ℕ) : List ℕ :=
  encAnd
    (encAllV vScr (encIff [4, vScr, 7]
      (encAnd [4, vScr, 6]
        (encExV (vScr + 1) (encAnd [4, vScr + 1, 5]
          (encTorsoAdjForm (vScr + 2) (vScr + 3) vsScr (vsScr + 1) 3 4 vScr (vScr + 1)))))))
    (encAnd (encVNonemptyAt vScr 7)
      (encExVS (vsScr + 3)
        (encAnd (encAllV vScr (encIff [4, vScr, vsScr + 3] (encAnd [4, vScr, 4] (encNeg [4, vScr, 6]))))
          (encTorsoConnForm vScr (vScr + 1) (vScr + 2) (vScr + 3) vsScr (vsScr + 1) (vsScr + 2) 3 4 (vsScr + 3)))))

private def encIrrPartCells (N vScr vsPartBase vsScr : ℕ) : List ℕ :=
  encAnd
    (encConj ((List.range (N * N)).map fun idx =>
      encAnd (encVSubsetAt vScr (vsPartBase + idx) 6)
        (encTorsoConnForm vScr (vScr + 1) (vScr + 2) (vScr + 3) vsScr (vsScr + 1) (vsScr + 2) 3 4 (vsPartBase + idx))))
    (encAnd
      (encConj ((List.range (N * N)).flatMap fun i =>
        (List.range (N * N - (i + 1))).map fun d' =>
          encVDisjointAt vScr (vsPartBase + i) (vsPartBase + (i + 1 + d'))))
      (encAnd
        (encAllV vScr (encImp [4, vScr, 6]
          (encDisj ((List.range (N * N)).map fun idx => [4, vScr, vsPartBase + idx]))))
        (encAnd
          (encConj ((List.range N).flatMap fun r =>
            (List.range (N - 1)).map fun c =>
              encTorsoJoinForm vScr (vScr + 1) (vScr + 2) (vScr + 3) vsScr (vsScr + 1) 3 4
                (vsPartBase + r * N + c) (vsPartBase + r * N + (c + 1))))
          (encConj ((List.range (N - 1)).flatMap fun r =>
            (List.range N).map fun c =>
              encTorsoJoinForm vScr (vScr + 1) (vScr + 2) (vScr + 3) vsScr (vsScr + 1) 3 4
                (vsPartBase + r * N + c) (vsPartBase + (r + 1) * N + c))))))

private def encIrrApexPrefix (a vScr mA : ℕ) (inner : List ℕ) : List ℕ :=
  let apDistinct :=
    encConj ((List.range mA).flatMap fun i =>
      (List.range (mA - (i + 1))).map fun d' =>
        encNeg [1, 1 + i, 1 + (i + 1 + d')])
  let apClean :=
    encConj ((List.range mA).map fun i => encVAvoidsColors (a + 1) (1 + i))
  let vsADef :=
    encAllV vScr (encIff [4, vScr, 0]
      (encDisj ((List.range mA).map fun i => [1, vScr, 1 + i])))
  encExVRange 1 mA (encExVS 0 (encAnd apDistinct (encAnd apClean (encAnd vsADef inner))))

private def encIrrelevantSiteFormulaOf (a kApex q lam η μ M_snap : ℕ) : List ℕ :=
  let N := 8 * (q + 2)
  let h := 3 * N + 16
  let wallCoords := folioApexWallCoords h
  let wallEdges := folioApexWallEdges h
  let perimIdxs := folioApexWallPerimEdgeIdxs h
  let nv := wallCoords.length
  let ne := wallEdges.length
  let maxSnapEdges := M_snap + η
  let vWallBase := 1 + kApex
  let vSnapBase := vWallBase + nv
  let vScr := vSnapBase + M_snap + η
  let vsPartBase := 8 + ne
  let vsSnapPBase := vsPartBase + N * N
  let vsScr := vsSnapPBase + maxSnapEdges
  let c0 := vWallBase + folioApexWallCornerIdx h ⟨0, by decide⟩
  let c1 := vWallBase + folioApexWallCornerIdx h ⟨1, by decide⟩
  let c2 := vWallBase + folioApexWallCornerIdx h ⟨2, by decide⟩
  let c3 := vWallBase + folioApexWallCornerIdx h ⟨3, by decide⟩
  let vInner := vWallBase + folioApexWallInnerIdx h
  let perApexCount (mA : ℕ) : List ℕ :=
    let blockDisj :=
      encDisj ((List.range 3).flatMap fun bi =>
        (List.range 3).map fun bj =>
          encBlockStampBody a mA q lam η μ M_snap bi bj 1 vSnapBase vScr
            3 4 6 7 vsPartBase vsSnapPBase vsScr ne)
    encIrrApexPrefix a vScr mA
      (encExVRange vWallBase nv
        (encExVS 1 (encExVS 2 (encExVS 3 (encExVS 4 (encExVS 5 (encExVS 6 (encExVS 7
          (encExVSRange 8 ne (encExESRange 0 ne (encExVSRange vsPartBase (N * N)
            (encAnd (encIrrWallDistinct vWallBase nv)
              (encAnd (encIrrWallClean a vWallBase nv)
                (encAnd (encIrrWallPaths a vWallBase vScr vsScr nv wallEdges)
                  (encAnd (encIrrWallPathsDisj vWallBase vScr wallEdges)
                    (encAnd (encIrrPerDef vScr perimIdxs)
                      (encAnd (encIrrCompIntDef a vScr vsScr vInner)
                        (encAnd (encIrrCompDef a vScr vsScr c0 c1 c2 c3)
                          (encAnd (encLinkedBag4Form vScr (vScr + 1) (vScr + 2) (vScr + 3) (vScr + 4) (vScr + 5)
                              vsScr (vsScr + 1) (vsScr + 2) (vsScr + 3) (vsScr + 4) 3 4 c0 c1 c2 c3)
                            (encAnd (encIrrMarksDef vScr vsScr)
                              (encAnd (encIrrDDef vScr vsScr)
                                (encAnd (encIrrBDef vScr vsScr)
                                  (encAnd (encIrrPartCells N vScr vsPartBase vsScr) blockDisj)))))))))))))))))))))))
  encAnd (encVAvoidsColors (a + 1) 0)
    (encDisj ((List.range (kApex + 1)).map perApexCount))

private def encApexGridDynFormula (p a : ℕ) : List ℕ :=
  encAnd [6, a, 0]
    (encExVSRange 0 (p * p + 1)
      (encAnd (encConj ((List.range (p * p + 1)).map fun b => encVConnected b (p * p + 1)))
        (encAnd (encConj ((List.range (p * p + 1)).flatMap fun b =>
            (List.range a).map fun c => encVAvoidsColor c b))
          (encAnd (encConj ((List.range (p * p + 1)).flatMap fun b1 =>
              (List.range (p * p + 1 - (b1 + 1))).map fun d => encNeg (encExV 1 (encAnd [4, 1, b1] [4, 1, b1 + 1 + d]))))
            (encAnd (encConj ((List.range p).flatMap fun r =>
                (List.range (p - 1)).map fun c => encVJoin (r * p + c) (r * p + c + 1)))
              (encAnd (encConj ((List.range (p - 1)).flatMap fun r =>
                  (List.range p).map fun c => encVJoin (r * p + c) ((r + 1) * p + c)))
                (encConj ((List.range (p * p)).map fun u => encVJoin u (p * p)))))))))

private lemma map_finRange_eq_range {α : Type*} (k : ℕ) (f : ℕ → α) :
    (List.finRange k).map (fun c : Fin k => f c.1) = (List.range k).map f := by
  apply List.ext_getElem (by simp)
  intro i hi1 hi2; simp

private lemma encAdj_eq {c : ℕ} (x y : ℕ) :
    (adj x y : Dyn.MSO2Formula c).encode = encAdj x y := rfl

private lemma encVSubsetAt_eq {c : ℕ} (vt X Y : ℕ) :
    (vSubsetAt vt X Y : Dyn.MSO2Formula c).encode = encVSubsetAt vt X Y := rfl

private lemma encVDisjointAt_eq {c : ℕ} (vt X Y : ℕ) :
    (vDisjointAt vt X Y : Dyn.MSO2Formula c).encode = encVDisjointAt vt X Y := rfl

private lemma encVNonemptyAt_eq {c : ℕ} (vt X : ℕ) :
    (vNonemptyAt vt X : Dyn.MSO2Formula c).encode = encVNonemptyAt vt X := rfl

private lemma encVConnectedAt_eq {c : ℕ} (vt1 vt2 vst X : ℕ) :
    (vConnectedAt vt1 vt2 vst X : Dyn.MSO2Formula c).encode = encVConnectedAt vt1 vt2 vst X := rfl

private lemma encVAdjSetAt_eq {c : ℕ} (vt v X : ℕ) :
    (vAdjSetAt vt v X : Dyn.MSO2Formula c).encode = encVAdjSetAt vt v X := rfl

private lemma encSimplePathForm_eq {c : ℕ} (vt1 vt2 vst vsP esP vu vv : ℕ) :
    (simplePathForm vt1 vt2 vst vsP esP vu vv : Dyn.MSO2Formula c).encode =
    encSimplePathForm vt1 vt2 vst vsP esP vu vv := rfl

private lemma encTorsoAdjForm_eq {c : ℕ} (vt1 vt2 vst1 vst2 vsC vsZ vx vy : ℕ) :
    (torsoAdjForm vt1 vt2 vst1 vst2 vsC vsZ vx vy : Dyn.MSO2Formula c).encode =
    encTorsoAdjForm vt1 vt2 vst1 vst2 vsC vsZ vx vy := rfl

private lemma encTorsoConnForm_eq {c : ℕ} (vt1 vt2 vt3 vt4 vst1 vst2 vst3 vsC vsZ vsS : ℕ) :
    (torsoConnForm vt1 vt2 vt3 vt4 vst1 vst2 vst3 vsC vsZ vsS : Dyn.MSO2Formula c).encode =
    encTorsoConnForm vt1 vt2 vt3 vt4 vst1 vst2 vst3 vsC vsZ vsS := rfl

private lemma encTorsoJoinForm_eq {c : ℕ} (vt1 vt2 vt3 vt4 vst1 vst2 vsC vsZ vsA vsB : ℕ) :
    (torsoJoinForm vt1 vt2 vt3 vt4 vst1 vst2 vsC vsZ vsA vsB : Dyn.MSO2Formula c).encode =
    encTorsoJoinForm vt1 vt2 vt3 vt4 vst1 vst2 vsC vsZ vsA vsB := rfl

private lemma encNoCrossForm_eq {c : ℕ} (vt1 vt2 vst0 vst1 vst2 vsComp c0 c1 c2 c3 : ℕ) :
    (noCrossForm vt1 vt2 vst0 vst1 vst2 vsComp c0 c1 c2 c3 : Dyn.MSO2Formula c).encode =
    encNoCrossForm vt1 vt2 vst0 vst1 vst2 vsComp c0 c1 c2 c3 := rfl

private lemma encVAvoidsColors_eq {c k : ℕ} (hk : k ≤ c) (v : ℕ) :
    (vAvoidsColors k hk v : Dyn.MSO2Formula c).encode = encVAvoidsColors k v := by
  unfold encVAvoidsColors vAvoidsColors
  rw [← encConj_eq, List.map_map]
  exact congrArg encConj (map_finRange_eq_range k (fun idx => encNeg [6, idx, v]))

private lemma encVSAvoidsColors_eq {c vt k : ℕ} (hk : k ≤ c) (X : ℕ) :
    (vsAvoidsColors vt k hk X : Dyn.MSO2Formula c).encode = encVSAvoidsColors vt k X := by
  simp only [encVSAvoidsColors, vsAvoidsColors, encAllV, allV, encImp, impForm,
    encNeg, encAnd, encExV, Dyn.MSO2Formula.encode, encVAvoidsColors_eq hk]

private lemma encLinkKToCorners_eq {c : ℕ} (vt1 vt2 vst0 vst1 vst2 vst3 vst4 vsComp : ℕ)
    (corners zs : List ℕ) :
    (linkKToCorners vt1 vt2 vst0 vst1 vst2 vst3 vst4 vsComp corners zs : Dyn.MSO2Formula c).encode =
    encLinkKToCorners vt1 vt2 vst0 vst1 vst2 vst3 vst4 vsComp corners zs := by
  unfold encLinkKToCorners linkKToCorners
  dsimp only
  rw [← encWrapExVS_eq]
  congr 1
  simp only [Dyn.MSO2Formula.encode, encAnd, ← encConj_eq, ← encDisj_eq,
    List.map_map, List.map_flatMap, Function.comp_def,
    encVSubsetAt_eq, encVConnectedAt_eq, encVDisjointAt_eq]
  rfl

private lemma encLinkedBag4Form_eq {c : ℕ}
    (vt0 vt1 vt2 vt3 vt4 vt5 vst0 vst1 vst2 vst3 vst4 vsComp vsZ c0 c1 c2 c3 : ℕ) :
    (linkedBag4Form vt0 vt1 vt2 vt3 vt4 vt5 vst0 vst1 vst2 vst3 vst4 vsComp vsZ c0 c1 c2 c3 : Dyn.MSO2Formula c).encode =
    encLinkedBag4Form vt0 vt1 vt2 vt3 vt4 vt5 vst0 vst1 vst2 vst3 vst4 vsComp vsZ c0 c1 c2 c3 := by
  unfold encLinkedBag4Form linkedBag4Form
  dsimp only
  simp only [Dyn.MSO2Formula.encode, encAnd, encNeg, encExVS, encExV, encAllV, encImp,
    allV, impForm, encVSubsetAt_eq, encVDisjointAt_eq, encVConnectedAt_eq, encVAdjSetAt_eq,
    encLinkKToCorners_eq]

private lemma encVInDiskForm_eq {c : ℕ} (vsPartBase q : ℕ) (bi bj : Fin 3) (ℓ v : ℕ) :
    (vInDiskForm vsPartBase q bi bj ℓ v : Dyn.MSO2Formula c).encode =
    encVInDiskForm vsPartBase q bi.1 bj.1 ℓ v := by
  unfold encVInDiskForm vInDiskForm encWsDiskCellVsList wsDiskCellVsList encWsCellVs wsCellVs
  rw [← encDisj_eq, List.map_map]
  rfl

private lemma encVInDiskExtForm_eq {c : ℕ}
    (vt1 vt2 vst0 vst1 vsComp vsZ vsPartBase q : ℕ) (bi bj : Fin 3) (ℓ v : ℕ) :
    (vInDiskExtForm vt1 vt2 vst0 vst1 vsComp vsZ vsPartBase q bi bj ℓ v : Dyn.MSO2Formula c).encode =
    encVInDiskExtForm vt1 vt2 vst0 vst1 vsComp vsZ vsPartBase q bi.1 bj.1 ℓ v := by
  unfold encVInDiskExtForm vInDiskExtForm
  simp only [encOr, orForm, encAnd, encNeg, encExVS, encExV, encAllV, allV, encImp, impForm,
    encVSubsetAt_eq, encVDisjointAt_eq, encVConnectedAt_eq, encVAdjSetAt_eq, encAdj_eq,
    Dyn.MSO2Formula.encode, encVInDiskForm_eq]

private lemma encVAdjApexForm_eq (a vt vApBase idx v : ℕ) :
    (vAdjApexForm a vt vApBase idx v).encode = encVAdjApexForm a vt vApBase idx v := by
  unfold encVAdjApexForm vAdjApexForm
  split_ifs <;> rfl

private lemma encSnapRealizableForm_eq (a q : ℕ) (bi bj : Fin 3)
    (vApBase vSnapBase vScr vsComp vsZ vsD vsPartBase vsSnapPBase vsScr esSnapBase ℓ : ℕ)
    (pat : FolioApexSnapPattern) :
    (snapRealizableForm a q bi bj vApBase vSnapBase vScr vsComp vsZ vsD vsPartBase vsSnapPBase vsScr esSnapBase ℓ pat).encode =
    encSnapRealizableForm a q bi.1 bj.1 vApBase vSnapBase vScr vsComp vsZ vsD vsPartBase vsSnapPBase vsScr esSnapBase ℓ pat := by
  unfold encSnapRealizableForm encSnapDistinct encSnapOld encSnapNewLR encSnapNewOrd
    encSnapPaths encSnapPathDisj snapRealizableForm
  dsimp only
  have hlr : encWsFrameLRCells vsPartBase q bi.1 bj.1 ℓ = wsFrameLRCells vsPartBase q bi bj ℓ := by
    unfold encWsFrameLRCells wsFrameLRCells encWsCellVs wsCellVs; rfl
  rw [hlr, ← encExVRange_eq, ← encExVSRange_eq, ← encExESRange_eq]
  congr 1
  simp only [Dyn.MSO2Formula.encode, encAnd, encNeg, encExV, encAllV, allV, encImp, impForm,
    ← encConj_eq, ← encDisj_eq, List.map_map, List.map_flatMap, List.map_filterMap,
    Function.comp_def, encSimplePathForm_eq, encVInDiskExtForm_eq, encVInDiskForm_eq,
    encVAdjApexForm_eq]
  simp only [Option.map_ite, Option.map_some, Option.map_none, Dyn.MSO2Formula.encode,
    Bool.and_eq_true, decide_eq_true_eq]

private lemma encBlockStampBody_eq (a mA q lam η μ M_snap : ℕ) (bi bj : Fin 3)
    (vApBase vSnapBase vScr vsComp vsZ vsD vsB vsPartBase vsSnapPBase vsScr esSnapBase : ℕ) :
    (blockStampBody a mA q lam η μ M_snap bi bj vApBase vSnapBase vScr
      vsComp vsZ vsD vsB vsPartBase vsSnapPBase vsScr esSnapBase).encode =
    encBlockStampBody a mA q lam η μ M_snap bi.1 bj.1 vApBase vSnapBase vScr
      vsComp vsZ vsD vsB vsPartBase vsSnapPBase vsScr esSnapBase := by
  unfold encBlockStampBody blockStampBody
  dsimp only
  simp only [Dyn.MSO2Formula.encode, encAnd, encIff, iffForm, encImp, impForm, encNeg,
    encVDisjointAt_eq, ← encConj_eq, ← encDisj_eq,
    List.map_map, List.map_flatMap, Function.comp_def, encWsCellVs, wsCellVs,
    encSnapRealizableForm_eq]

private lemma encIrrelevantSiteFormulaOf_eq (a kApex q lam η μ M_snap : ℕ) :
    (irrelevantSiteFormulaOf a kApex q lam η μ M_snap).encode =
    encIrrelevantSiteFormulaOf a kApex q lam η μ M_snap := by
  unfold encIrrelevantSiteFormulaOf encIrrApexPrefix encIrrWallDistinct encIrrWallClean
    encIrrWallPaths encIrrWallPathsDisj encIrrPerDef encIrrCompIntDef encIrrCompDef
    encIrrMarksDef encIrrDDef encIrrBDef encIrrPartCells irrelevantSiteFormulaOf
  dsimp only
  simp only [Dyn.MSO2Formula.encode, encAnd, encVAvoidsColors_eq le_rfl, ← encDisj_eq,
    List.map_map, Function.comp_def]
  congr 4; funext mA
  rw [← encExVRange_eq]
  congr 1
  simp only [Dyn.MSO2Formula.encode, encExVS, encAnd, encNeg, encAllV, allV, encIff, iffForm,
    encImp, impForm, encOr, orForm, encExV, ← encConj_eq, ← encDisj_eq,
    ← encExVRange_eq, ← encExVSRange_eq, ← encExESRange_eq,
    List.map_map, List.map_flatMap, List.map_filterMap, Function.comp_def,
    encVAvoidsColors_eq le_rfl, encVSAvoidsColors_eq le_rfl,
    encSimplePathForm_eq, encVDisjointAt_eq, encVSubsetAt_eq, encVConnectedAt_eq,
    encVNonemptyAt_eq, encVAdjSetAt_eq, encAdj_eq, encLinkedBag4Form_eq,
    encTorsoAdjForm_eq, encTorsoConnForm_eq, encTorsoJoinForm_eq, encNoCrossForm_eq,
    Option.map_ite, Option.map_none, Bool.and_eq_true, decide_eq_true_eq]
  have hfr3 : List.finRange 3 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := rfl
  have hr3 : List.range 3 = [0, 1, 2] := rfl
  have hbd :
      ((List.finRange 3).flatMap fun bi => (List.finRange 3).map fun bj =>
        (blockStampBody a mA q lam η μ M_snap bi bj 1
          (1 + kApex + (folioApexWallCoords (3 * (8 * (q + 2)) + 16)).length)
          (1 + kApex + (folioApexWallCoords (3 * (8 * (q + 2)) + 16)).length + M_snap + η)
          3 4 6 7 (8 + (folioApexWallEdges (3 * (8 * (q + 2)) + 16)).length)
          (8 + (folioApexWallEdges (3 * (8 * (q + 2)) + 16)).length + 8 * (q + 2) * (8 * (q + 2)))
          (8 + (folioApexWallEdges (3 * (8 * (q + 2)) + 16)).length + 8 * (q + 2) * (8 * (q + 2)) + (M_snap + η))
          (folioApexWallEdges (3 * (8 * (q + 2)) + 16)).length).encode) =
      ((List.range 3).flatMap fun bi => (List.range 3).map fun bj =>
        encBlockStampBody a mA q lam η μ M_snap bi bj 1
          (1 + kApex + (folioApexWallCoords (3 * (8 * (q + 2)) + 16)).length)
          (1 + kApex + (folioApexWallCoords (3 * (8 * (q + 2)) + 16)).length + M_snap + η)
          3 4 6 7 (8 + (folioApexWallEdges (3 * (8 * (q + 2)) + 16)).length)
          (8 + (folioApexWallEdges (3 * (8 * (q + 2)) + 16)).length + 8 * (q + 2) * (8 * (q + 2)))
          (8 + (folioApexWallEdges (3 * (8 * (q + 2)) + 16)).length + 8 * (q + 2) * (8 * (q + 2)) + (M_snap + η))
          (folioApexWallEdges (3 * (8 * (q + 2)) + 16)).length) := by
    rw [hfr3, hr3]
    simp only [encBlockStampBody_eq, List.flatMap_cons, List.flatMap_nil,
      List.map_cons, List.map_nil, List.append_nil]
  rw [hbd]

private lemma encApexGridDynFormula_eq (p a : ℕ) :
    (apexGridDynFormula p a).encode = encApexGridDynFormula p a := by
  unfold encApexGridDynFormula apexGridDynFormula
  unfold apexBranchConnClauses apexBranchAvoidClauses apexBranchDisjClauses
    apexHorizJoinClauses apexVertJoinClauses apexSpokeJoinClauses
  simp only [Dyn.MSO2Formula.encode, encAnd, ← encExVSRange_eq]
  congr 2
  simp only [← encConj_eq, List.map_map, List.map_flatMap, Function.comp_def]
  have hvc : ∀ b, (vConnected b (p * p + 1) : Dyn.MSO2Formula (a + 1)).encode = encVConnected b (p * p + 1) :=
    fun _ => rfl
  have hvd : ∀ b1 b2, (vDisjoint b1 b2 : Dyn.MSO2Formula (a + 1)).encode =
      encNeg (encExV 1 (8 :: ([4, 1, b1] ++ [4, 1, b2]))) := fun _ _ => rfl
  have hvj : ∀ b1 b2, (vJoin b1 b2 : Dyn.MSO2Formula (a + 1)).encode = encVJoin b1 b2 :=
    fun _ _ => rfl
  have hav : ∀ b,
      List.map (fun c : Fin a => (vAvoidsColor (numColors := a + 1) ⟨c.1, Nat.lt_succ_of_lt c.2⟩ b).encode)
        (List.finRange a) =
      List.map (fun c => encVAvoidsColor c b) (List.range a) := fun b =>
    map_finRange_eq_range a (fun c => encVAvoidsColor c b)
  simp only [hvc, hvd, hvj, hav]

/-! ### `Primrec` proofs for `encApexGridDynFormula` and `encIrrelevantSiteFormulaOf` -/

-- Helper macro/lemmas for clean `Primrec` composition of fixed-arity combinators
private lemma primrec_encAdj {α : Type*} [Primcodable α] {fx fy : α → ℕ}
    (hx : Primrec fx) (hy : Primrec fy) : Primrec (fun z => encAdj (fx z) (fy z)) :=
  primrec_encAnd.comp
    (primrec_encNeg.comp (primrec_encList3 (Primrec.const 1) hx hy))
    (primrec_encExE.comp (Primrec.const 0)
      (primrec_encAnd.comp (primrec_encList3 (Primrec.const 3) hx (Primrec.const 0))
        (primrec_encList3 (Primrec.const 3) hy (Primrec.const 0))))

private lemma primrec_encVNonemptyAt {α : Type*} [Primcodable α] {fvt fX : α → ℕ}
    (h1 : Primrec fvt) (h2 : Primrec fX) : Primrec (fun z => encVNonemptyAt (fvt z) (fX z)) :=
  primrec_encExV.comp h1 (primrec_encList3 (Primrec.const 4) h1 h2)

private lemma primrec_encVSubsetAt {α : Type*} [Primcodable α] {fvt fX fY : α → ℕ}
    (h1 : Primrec fvt) (h2 : Primrec fX) (h3 : Primrec fY) :
    Primrec (fun z => encVSubsetAt (fvt z) (fX z) (fY z)) :=
  primrec_encAllV.comp h1 (primrec_encImp.comp
    (primrec_encList3 (Primrec.const 4) h1 h2)
    (primrec_encList3 (Primrec.const 4) h1 h3))

private lemma primrec_encVDisjointAt {α : Type*} [Primcodable α] {fvt fX fY : α → ℕ}
    (h1 : Primrec fvt) (h2 : Primrec fX) (h3 : Primrec fY) :
    Primrec (fun z => encVDisjointAt (fvt z) (fX z) (fY z)) :=
  primrec_encNeg.comp (primrec_encExV.comp h1 (primrec_encAnd.comp
    (primrec_encList3 (Primrec.const 4) h1 h2)
    (primrec_encList3 (Primrec.const 4) h1 h3)))

private lemma primrec_encVAdjSetAt {α : Type*} [Primcodable α] {fvt fu fS : α → ℕ}
    (h1 : Primrec fvt) (h2 : Primrec fu) (h3 : Primrec fS) :
    Primrec (fun z => encVAdjSetAt (fvt z) (fu z) (fS z)) :=
  primrec_encExV.comp h1 (primrec_encAnd.comp
    (primrec_encList3 (Primrec.const 4) h1 h3)
    (primrec_encAdj h2 h1))

private lemma primrec_encVJoin {α : Type*} [Primcodable α] {fX fY : α → ℕ}
    (h1 : Primrec fX) (h2 : Primrec fY) : Primrec (fun z => encVJoin (fX z) (fY z)) :=
  primrec_encExV.comp (Primrec.const 1) (primrec_encExV.comp (Primrec.const 2)
    (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) (Primrec.const 1) h1)
      (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) (Primrec.const 2) h2)
        (primrec_encAdj (Primrec.const 1) (Primrec.const 2)))))

private lemma primrec_encVAvoidsColors {α : Type*} [Primcodable α] {fk fv : α → ℕ}
    (h1 : Primrec fk) (h2 : Primrec fv) : Primrec (fun z => encVAvoidsColors (fk z) (fv z)) :=
  primrec_encConj.comp (Primrec.list_map (Primrec.list_range.comp h1)
    (primrec_encNeg.comp (primrec_encList3 (Primrec.const 6) Primrec.snd (h2.comp Primrec.fst))).to₂)

private lemma primrec_encVSAvoidsColors {α : Type*} [Primcodable α] {fvt fk fX : α → ℕ}
    (h1 : Primrec fvt) (h2 : Primrec fk) (h3 : Primrec fX) :
    Primrec (fun z => encVSAvoidsColors (fvt z) (fk z) (fX z)) :=
  primrec_encAllV.comp h1 (primrec_encImp.comp
    (primrec_encList3 (Primrec.const 4) h1 h3) (primrec_encVAvoidsColors h2 h1))

private lemma primrec_encVConnectedAt {α : Type*} [Primcodable α] {f1 f2 fvst fX : α → ℕ}
    (h1 : Primrec f1) (h2 : Primrec f2) (h3 : Primrec fvst) (h4 : Primrec fX) :
    Primrec (fun z => encVConnectedAt (f1 z) (f2 z) (fvst z) (fX z)) :=
  primrec_encAnd.comp (primrec_encVNonemptyAt h1 h4)
    (primrec_encNeg.comp (primrec_encExVS.comp h3
      (primrec_encAnd.comp (primrec_encVSubsetAt h1 h3 h4)
        (primrec_encAnd.comp (primrec_encVNonemptyAt h1 h3)
          (primrec_encAnd.comp
            (primrec_encExV.comp h1 (primrec_encAnd.comp
              (primrec_encList3 (Primrec.const 4) h1 h4)
              (primrec_encNeg.comp (primrec_encList3 (Primrec.const 4) h1 h3))))
            (primrec_encNeg.comp (primrec_encExV.comp h1 (primrec_encExV.comp h2
              (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) h1 h3)
                (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) h2 h4)
                  (primrec_encAnd.comp (primrec_encNeg.comp (primrec_encList3 (Primrec.const 4) h2 h3))
                    (primrec_encAdj h1 h2))))))))))))

private lemma primrec_encVConnected {α : Type*} [Primcodable α] {fX fS : α → ℕ}
    (h1 : Primrec fX) (h2 : Primrec fS) : Primrec (fun z => encVConnected (fX z) (fS z)) :=
  primrec_encAnd.comp (primrec_encExV.comp (Primrec.const 1) (primrec_encList3 (Primrec.const 4) (Primrec.const 1) h1))
    (primrec_encNeg.comp (primrec_encExVS.comp h2
      (primrec_encAnd.comp
        (primrec_encNeg.comp (primrec_encExV.comp (Primrec.const 1)
          (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) (Primrec.const 1) h2)
            (primrec_encNeg.comp (primrec_encList3 (Primrec.const 4) (Primrec.const 1) h1)))))
        (primrec_encAnd.comp
          (primrec_encExV.comp (Primrec.const 1) (primrec_encList3 (Primrec.const 4) (Primrec.const 1) h2))
          (primrec_encAnd.comp
            (primrec_encExV.comp (Primrec.const 1)
              (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) (Primrec.const 1) h1)
                (primrec_encNeg.comp (primrec_encList3 (Primrec.const 4) (Primrec.const 1) h2))))
            (primrec_encNeg.comp (primrec_encExV.comp (Primrec.const 1) (primrec_encExV.comp (Primrec.const 2)
              (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) (Primrec.const 1) h2)
                (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) (Primrec.const 2) h1)
                  (primrec_encAnd.comp (primrec_encNeg.comp (primrec_encList3 (Primrec.const 4) (Primrec.const 2) h2))
                    (primrec_encAdj (Primrec.const 1) (Primrec.const 2)))))))))))))

private lemma primrec_encEJoinsIn {α : Type*} [Primcodable α] {fE fu fv : α → ℕ}
    (h1 : Primrec fE) (h2 : Primrec fu) (h3 : Primrec fv) :
    Primrec (fun z => encEJoinsIn (fE z) (fu z) (fv z)) :=
  primrec_encAnd.comp (primrec_encNeg.comp (primrec_encList3 (Primrec.const 1) h2 h3))
    (primrec_encExE.comp (Primrec.const 0)
      (primrec_encAnd.comp (primrec_encList3 (Primrec.const 5) (Primrec.const 0) h1)
        (primrec_encAnd.comp (primrec_encList3 (Primrec.const 3) h2 (Primrec.const 0))
          (primrec_encList3 (Primrec.const 3) h3 (Primrec.const 0)))))

private lemma primrec_encEConnectedAt {α : Type*} [Primcodable α] {f1 f2 fvst fP fE : α → ℕ}
    (h1 : Primrec f1) (h2 : Primrec f2) (h3 : Primrec fvst) (h4 : Primrec fP) (h5 : Primrec fE) :
    Primrec (fun z => encEConnectedAt (f1 z) (f2 z) (fvst z) (fP z) (fE z)) :=
  primrec_encAnd.comp
    (primrec_encNeg.comp (primrec_encExE.comp (Primrec.const 0)
      (primrec_encAnd.comp (primrec_encList3 (Primrec.const 5) (Primrec.const 0) h5)
        (primrec_encExV.comp h1 (primrec_encAnd.comp (primrec_encList3 (Primrec.const 3) h1 (Primrec.const 0))
          (primrec_encNeg.comp (primrec_encList3 (Primrec.const 4) h1 h4)))))))
    (primrec_encAnd.comp (primrec_encVNonemptyAt h1 h4)
      (primrec_encNeg.comp (primrec_encExVS.comp h3
        (primrec_encAnd.comp (primrec_encVSubsetAt h1 h3 h4)
          (primrec_encAnd.comp (primrec_encVNonemptyAt h1 h3)
            (primrec_encAnd.comp
              (primrec_encExV.comp h1 (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) h1 h4)
                (primrec_encNeg.comp (primrec_encList3 (Primrec.const 4) h1 h3))))
              (primrec_encNeg.comp (primrec_encExV.comp h1 (primrec_encExV.comp h2
                (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) h1 h3)
                  (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) h2 h4)
                    (primrec_encAnd.comp (primrec_encNeg.comp (primrec_encList3 (Primrec.const 4) h2 h3))
                      (primrec_encEJoinsIn h5 h1 h2)))))))))))))

private lemma primrec_encVDeg1InE {α : Type*} [Primcodable α] {fE fv : α → ℕ}
    (h1 : Primrec fE) (h2 : Primrec fv) : Primrec (fun z => encVDeg1InE (fE z) (fv z)) :=
  primrec_encExE.comp (Primrec.const 0)
    (primrec_encAnd.comp (primrec_encList3 (Primrec.const 5) (Primrec.const 0) h1)
      (primrec_encAnd.comp (primrec_encList3 (Primrec.const 3) h2 (Primrec.const 0))
        (primrec_encNeg.comp (primrec_encExE.comp (Primrec.const 1)
          (primrec_encAnd.comp (primrec_encList3 (Primrec.const 5) (Primrec.const 1) h1)
            (primrec_encAnd.comp (primrec_encList3 (Primrec.const 3) h2 (Primrec.const 1))
              (primrec_encNeg.comp (Primrec.const [2, 0, 1]))))))))

private lemma primrec_encVDeg2InE {α : Type*} [Primcodable α] {fE fv : α → ℕ}
    (h1 : Primrec fE) (h2 : Primrec fv) : Primrec (fun z => encVDeg2InE (fE z) (fv z)) :=
  primrec_encExE.comp (Primrec.const 0) (primrec_encExE.comp (Primrec.const 1)
    (primrec_encAnd.comp (primrec_encList3 (Primrec.const 5) (Primrec.const 0) h1)
      (primrec_encAnd.comp (primrec_encList3 (Primrec.const 5) (Primrec.const 1) h1)
        (primrec_encAnd.comp (primrec_encList3 (Primrec.const 3) h2 (Primrec.const 0))
          (primrec_encAnd.comp (primrec_encList3 (Primrec.const 3) h2 (Primrec.const 1))
            (primrec_encAnd.comp (primrec_encNeg.comp (Primrec.const [2, 0, 1]))
              (primrec_encNeg.comp (primrec_encExE.comp (Primrec.const 2)
                (primrec_encAnd.comp (primrec_encList3 (Primrec.const 5) (Primrec.const 2) h1)
                  (primrec_encAnd.comp (primrec_encList3 (Primrec.const 3) h2 (Primrec.const 2))
                    (Primrec.const (encAnd (encNeg [2, 2, 0]) (encNeg [2, 2, 1])))))))))))))

private lemma primrec_encSimplePathForm {α : Type*} [Primcodable α] {f1 f2 fvst fP fE fu fv : α → ℕ}
    (h1 : Primrec f1) (h2 : Primrec f2) (h3 : Primrec fvst)
    (h4 : Primrec fP) (h5 : Primrec fE) (h6 : Primrec fu) (h7 : Primrec fv) :
    Primrec (fun z => encSimplePathForm (f1 z) (f2 z) (fvst z) (fP z) (fE z) (fu z) (fv z)) :=
  primrec_encAnd.comp (primrec_encNeg.comp (primrec_encList3 (Primrec.const 1) h6 h7))
    (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) h6 h4)
      (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) h7 h4)
        (primrec_encAnd.comp (primrec_encEConnectedAt h1 h2 h3 h4 h5)
          (primrec_encAnd.comp (primrec_encVDeg1InE h5 h6)
            (primrec_encAnd.comp (primrec_encVDeg1InE h5 h7)
              (primrec_encAllV.comp h1 (primrec_encImp.comp
                (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) h1 h4)
                  (primrec_encAnd.comp (primrec_encNeg.comp (primrec_encList3 (Primrec.const 1) h1 h6))
                    (primrec_encNeg.comp (primrec_encList3 (Primrec.const 1) h1 h7))))
                (primrec_encVDeg2InE h5 h1))))))))

private lemma primrec_encTorsoAdjForm {α : Type*} [Primcodable α]
    {f1 f2 fs1 fs2 fC fZ fu fv : α → ℕ}
    (h1 : Primrec f1) (h2 : Primrec f2) (hs1 : Primrec fs1) (hs2 : Primrec fs2)
    (hC : Primrec fC) (hZ : Primrec fZ) (hu : Primrec fu) (hv : Primrec fv) :
    Primrec (fun z => encTorsoAdjForm (f1 z) (f2 z) (fs1 z) (fs2 z) (fC z) (fZ z) (fu z) (fv z)) :=
  primrec_encAnd.comp (primrec_encNeg.comp (primrec_encList3 (Primrec.const 1) hu hv))
    (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) hu hZ)
      (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) hv hZ)
        (primrec_encOr.comp (primrec_encAdj hu hv)
          (primrec_encExVS.comp hs1
            (primrec_encAnd.comp (primrec_encVSubsetAt h1 hs1 hC)
              (primrec_encAnd.comp (primrec_encVDisjointAt h1 hs1 hZ)
                (primrec_encAnd.comp (primrec_encVConnectedAt h1 h2 hs2 hs1)
                  (primrec_encAnd.comp (primrec_encVAdjSetAt h1 hu hs1)
                    (primrec_encVAdjSetAt h1 hv hs1)))))))))

private lemma primrec_encTorsoConnForm {α : Type*} [Primcodable α]
    {f1 f2 f3 f4 fs0 fs1 fs2 fC fZ fX : α → ℕ}
    (h1 : Primrec f1) (h2 : Primrec f2) (h3 : Primrec f3) (h4 : Primrec f4)
    (hs0 : Primrec fs0) (hs1 : Primrec fs1) (hs2 : Primrec fs2)
    (hC : Primrec fC) (hZ : Primrec fZ) (hX : Primrec fX) :
    Primrec (fun z => encTorsoConnForm (f1 z) (f2 z) (f3 z) (f4 z) (fs0 z) (fs1 z) (fs2 z) (fC z) (fZ z) (fX z)) :=
  primrec_encAnd.comp (primrec_encVNonemptyAt h1 hX)
    (primrec_encNeg.comp (primrec_encExVS.comp hs0
      (primrec_encAnd.comp (primrec_encVSubsetAt h1 hs0 hX)
        (primrec_encAnd.comp (primrec_encVNonemptyAt h1 hs0)
          (primrec_encAnd.comp
            (primrec_encExV.comp h1 (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) h1 hX)
              (primrec_encNeg.comp (primrec_encList3 (Primrec.const 4) h1 hs0))))
            (primrec_encNeg.comp (primrec_encExV.comp h1 (primrec_encExV.comp h2
              (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) h1 hs0)
                (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) h2 hX)
                  (primrec_encAnd.comp (primrec_encNeg.comp (primrec_encList3 (Primrec.const 4) h2 hs0))
                    (primrec_encTorsoAdjForm h3 h4 hs1 hs2 hC hZ h1 h2))))))))))))

private lemma primrec_encTorsoJoinForm {α : Type*} [Primcodable α]
    {f1 f2 f3 f4 fs1 fs2 fC fZ fX fY : α → ℕ}
    (h1 : Primrec f1) (h2 : Primrec f2) (h3 : Primrec f3) (h4 : Primrec f4)
    (hs1 : Primrec fs1) (hs2 : Primrec fs2)
    (hC : Primrec fC) (hZ : Primrec fZ) (hX : Primrec fX) (hY : Primrec fY) :
    Primrec (fun z => encTorsoJoinForm (f1 z) (f2 z) (f3 z) (f4 z) (fs1 z) (fs2 z) (fC z) (fZ z) (fX z) (fY z)) :=
  primrec_encExV.comp h1 (primrec_encExV.comp h2
    (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) h1 hX)
      (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) h2 hY)
        (primrec_encTorsoAdjForm h3 h4 hs1 hs2 hC hZ h1 h2))))

private lemma primrec_encNoCrossForm {α : Type*} [Primcodable α]
    {f1 f2 fs0 fs1 fs2 fC fc0 fc1 fc2 fc3 : α → ℕ}
    (h1 : Primrec f1) (h2 : Primrec f2) (hs0 : Primrec fs0) (hs1 : Primrec fs1) (hs2 : Primrec fs2)
    (hC : Primrec fC) (hc0 : Primrec fc0) (hc1 : Primrec fc1) (hc2 : Primrec fc2) (hc3 : Primrec fc3) :
    Primrec (fun z => encNoCrossForm (f1 z) (f2 z) (fs0 z) (fs1 z) (fs2 z) (fC z) (fc0 z) (fc1 z) (fc2 z) (fc3 z)) :=
  primrec_encNeg.comp (primrec_encExVS.comp hs0 (primrec_encExVS.comp hs1
    (primrec_encAnd.comp (primrec_encVSubsetAt h1 hs0 hC)
      (primrec_encAnd.comp (primrec_encVSubsetAt h1 hs1 hC)
        (primrec_encAnd.comp (primrec_encVDisjointAt h1 hs0 hs1)
          (primrec_encAnd.comp (primrec_encVConnectedAt h1 h2 hs2 hs0)
            (primrec_encAnd.comp (primrec_encVConnectedAt h1 h2 hs2 hs1)
              (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) hc0 hs0)
                (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) hc2 hs0)
                  (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) hc1 hs1)
                    (primrec_encList3 (Primrec.const 4) hc3 hs1)))))))))))

private lemma primrec_encWrapExVS : Primrec₂ encWrapExVS := by
  refine (Primrec.list_foldr Primrec.fst Primrec.snd
    (primrec_encExVS.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).to₂.of_eq fun L a => ?_
  induction L with
  | nil => rfl
  | cons v vs ih => simp [encWrapExVS, ih]

private lemma primrec_encLinkKToCorners {α : Type*} [Primcodable α]
    {f1 f2 fs0 fs1 fs2 fs3 fs4 fC : α → ℕ} {fcorners fzs : α → List ℕ}
    (h1 : Primrec f1) (h2 : Primrec f2)
    (hs0 : Primrec fs0) (hs1 : Primrec fs1) (hs2 : Primrec fs2) (hs3 : Primrec fs3) (hs4 : Primrec fs4)
    (hC : Primrec fC) (hcs : Primrec fcorners) (hzs : Primrec fzs) :
    Primrec (fun z => encLinkKToCorners (f1 z) (f2 z) (fs0 z) (fs1 z) (fs2 z) (fs3 z) (fs4 z)
      (fC z) (fcorners z) (fzs z)) := by
  have hks : Primrec (fun z => ([fs0 z, fs1 z, fs2 z, fs3 z]).take (fzs z).length) :=
    primrec_list_take.comp (Primrec.list_length.comp hzs)
      (Primrec.list_cons.comp hs0 (Primrec.list_cons.comp hs1
        (Primrec.list_cons.comp hs2 (Primrec.list_cons.comp hs3 (Primrec.const [])))))
  have hne : Primrec₂ (fun (a b : ℕ) => decide (a ≠ b)) :=
    (primrec_bool_not.comp primrec_beq).to₂.of_eq fun a b => by by_cases hab : a = b <;> simp [hab]
  have hp1 : Primrec (fun z => (fcorners z).map fun c => [c]) :=
    Primrec.list_map hcs (Primrec.list_cons.comp Primrec.snd (Primrec.const [])).to₂
  have hp2 : Primrec (fun z => (fcorners z).flatMap fun c1 =>
      ((fcorners z).filter (· ≠ c1)).map fun c2 => [c1, c2]) := by
    refine Primrec.list_flatMap hcs ?_
    exact (Primrec.list_map
      (primrec_list_filter₂ (hcs.comp Primrec.fst) (hne.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂)
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.list_cons.comp Primrec.snd (Primrec.const []))).to₂).to₂
  have hp3 : Primrec (fun z => (fcorners z).flatMap fun c1 =>
      ((fcorners z).filter (· ≠ c1)).flatMap fun c2 =>
        ((fcorners z).filter fun c3 => c3 ≠ c1 && c3 ≠ c2).map fun c3 => [c1, c2, c3]) := by
    have h3m : Primrec₂ (fun (q : α × ℕ) (c2 : ℕ) =>
        ((fcorners q.1).filter fun c3 => c3 ≠ q.2 && c3 ≠ c2).map fun c3 => [q.2, c2, c3]) :=
      (Primrec.list_map
        (primrec_list_filter₂ (hcs.comp (Primrec.fst.comp Primrec.fst))
          (primrec_bool_and.comp
            (hne.comp Primrec.snd (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
            (hne.comp Primrec.snd (Primrec.snd.comp Primrec.fst))).to₂)
        (Primrec.list_cons.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst)
            (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))).to₂).to₂
    exact Primrec.list_flatMap hcs (Primrec.list_flatMap
      (primrec_list_filter₂ (hcs.comp Primrec.fst) (hne.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂) h3m).to₂
  have hp4 : Primrec (fun z => (fcorners z).flatMap fun c1 =>
      ((fcorners z).filter (· ≠ c1)).flatMap fun c2 =>
        ((fcorners z).filter fun c3 => c3 ≠ c1 && c3 ≠ c2).flatMap fun c3 =>
          ((fcorners z).filter fun c4 => c4 ≠ c1 && c4 ≠ c2 && c4 ≠ c3).map fun c4 => [c1, c2, c3, c4]) := by
    have h4m : Primrec₂ (fun (q : (α × ℕ) × ℕ) (c3 : ℕ) =>
        ((fcorners q.1.1).filter fun c4 => c4 ≠ q.1.2 && c4 ≠ q.2 && c4 ≠ c3).map fun c4 =>
          [q.1.2, q.2, c3, c4]) :=
      (Primrec.list_map
        (primrec_list_filter₂ (hcs.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
          (primrec_bool_and.comp
            (primrec_bool_and.comp
              (hne.comp Primrec.snd (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
              (hne.comp Primrec.snd (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
            (hne.comp Primrec.snd (Primrec.snd.comp Primrec.fst))).to₂)
        (Primrec.list_cons.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.list_cons.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst)
              (Primrec.list_cons.comp Primrec.snd (Primrec.const []))))).to₂).to₂
    have h4f : Primrec₂ (fun (q : α × ℕ) (c2 : ℕ) =>
        ((fcorners q.1).filter fun c3 => c3 ≠ q.2 && c3 ≠ c2).flatMap fun c3 =>
          ((fcorners q.1).filter fun c4 => c4 ≠ q.2 && c4 ≠ c2 && c4 ≠ c3).map fun c4 => [q.2, c2, c3, c4]) :=
      (Primrec.list_flatMap
        (primrec_list_filter₂ (hcs.comp (Primrec.fst.comp Primrec.fst))
          (primrec_bool_and.comp
            (hne.comp Primrec.snd (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
            (hne.comp Primrec.snd (Primrec.snd.comp Primrec.fst))).to₂) h4m).to₂
    exact Primrec.list_flatMap hcs (Primrec.list_flatMap
      (primrec_list_filter₂ (hcs.comp Primrec.fst) (hne.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂) h4f).to₂
  have hlen : Primrec (fun z => (fzs z).length) := Primrec.list_length.comp hzs
  have hperm : Primrec (fun z => match (fzs z).length with
      | 1 => (fcorners z).map fun c => [c]
      | 2 => (fcorners z).flatMap fun c1 => ((fcorners z).filter (· ≠ c1)).map fun c2 => [c1, c2]
      | 3 => (fcorners z).flatMap fun c1 => ((fcorners z).filter (· ≠ c1)).flatMap fun c2 =>
               ((fcorners z).filter fun c3 => c3 ≠ c1 && c3 ≠ c2).map fun c3 => [c1, c2, c3]
      | 4 => (fcorners z).flatMap fun c1 => ((fcorners z).filter (· ≠ c1)).flatMap fun c2 =>
               ((fcorners z).filter fun c3 => c3 ≠ c1 && c3 ≠ c2).flatMap fun c3 =>
                 ((fcorners z).filter fun c4 => c4 ≠ c1 && c4 ≠ c2 && c4 ≠ c3).map fun c4 => [c1, c2, c3, c4]
      | _ => [[]]) := by
    refine (Primrec.ite (Primrec.eq.comp hlen (Primrec.const 1)) hp1
      (Primrec.ite (Primrec.eq.comp hlen (Primrec.const 2)) hp2
        (Primrec.ite (Primrec.eq.comp hlen (Primrec.const 3)) hp3
          (Primrec.ite (Primrec.eq.comp hlen (Primrec.const 4)) hp4 (Primrec.const [[]]))))).of_eq fun z => ?_
    match (fzs z).length with
    | 0 | 1 | 2 | 3 | 4 | _ + 5 => rfl
  have hc1 := primrec_encConj.comp (Primrec.list_map hks
    (primrec_encAnd.comp
      (primrec_encVSubsetAt (h1.comp Primrec.fst) Primrec.snd (hC.comp Primrec.fst))
      (primrec_encVConnectedAt (h1.comp Primrec.fst) (h2.comp Primrec.fst) (hs4.comp Primrec.fst) Primrec.snd)).to₂)
  have hksLen := Primrec.list_length.comp hks
  have hc2 := primrec_encConj.comp (Primrec.list_flatMap (Primrec.list_range.comp hksLen)
    (Primrec.list_map
      (Primrec.list_range.comp (Primrec.nat_sub.comp (hksLen.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)))
      (primrec_encVDisjointAt (h1.comp (Primrec.fst.comp Primrec.fst))
        ((Primrec.list_getD 0).comp (hks.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst))
        ((Primrec.list_getD 0).comp (hks.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.nat_add.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd))).to₂).to₂)
  have hc3 := primrec_encConj.comp (Primrec.list_map (Primrec.list_range.comp hksLen)
    (primrec_encList3 (Primrec.const 4)
      ((Primrec.list_getD 0).comp (hzs.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD 0).comp (hks.comp Primrec.fst) Primrec.snd)).to₂)
  have hc4 := primrec_encDisj.comp (Primrec.list_map hperm
    (primrec_encConj.comp (Primrec.list_map (Primrec.list_range.comp (hksLen.comp Primrec.fst))
      (primrec_encList3 (Primrec.const 4)
        ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        ((Primrec.list_getD 0).comp (hks.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)).to₂)).to₂)
  exact primrec_encWrapExVS.comp hks (primrec_encAnd.comp hc1 (primrec_encAnd.comp hc2 (primrec_encAnd.comp hc3 hc4)))

private lemma primrec_encLinkedBag4Form {α : Type*} [Primcodable α]
    {f0 f1 f2 f3 f4 f5 fs0 fs1 fs2 fs3 fs4 fC fZ fc0 fc1 fc2 fc3 : α → ℕ}
    (h0 : Primrec f0) (h1 : Primrec f1) (h2 : Primrec f2) (h3 : Primrec f3) (h4 : Primrec f4) (h5 : Primrec f5)
    (hs0 : Primrec fs0) (hs1 : Primrec fs1) (hs2 : Primrec fs2) (hs3 : Primrec fs3) (hs4 : Primrec fs4)
    (hC : Primrec fC) (hZ : Primrec fZ) (hc0 : Primrec fc0) (hc1 : Primrec fc1) (hc2 : Primrec fc2) (hc3 : Primrec fc3) :
    Primrec (fun z => encLinkedBag4Form (f0 z) (f1 z) (f2 z) (f3 z) (f4 z) (f5 z)
      (fs0 z) (fs1 z) (fs2 z) (fs3 z) (fs4 z) (fC z) (fZ z) (fc0 z) (fc1 z) (fc2 z) (fc3 z)) := by
  have hcorners : Primrec (fun z => [fc0 z, fc1 z, fc2 z, fc3 z]) :=
    Primrec.list_cons.comp hc0 (Primrec.list_cons.comp hc1
      (Primrec.list_cons.comp hc2 (Primrec.list_cons.comp hc3 (Primrec.const []))))
  have hno3 := primrec_encNeg.comp (primrec_encExVS.comp hs0
    (primrec_encAnd.comp (primrec_encVSubsetAt h4 hs0 hC)
      (primrec_encAnd.comp (primrec_encVDisjointAt h4 hs0 hZ)
        (primrec_encAnd.comp (primrec_encVConnectedAt h4 h5 hs1 hs0)
          (primrec_encExV.comp h0 (primrec_encExV.comp h1 (primrec_encExV.comp h2 (primrec_encExV.comp h3
            (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) h0 hZ)
              (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) h1 hZ)
                (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) h2 hZ)
                  (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) h3 hZ)
                    (primrec_encAnd.comp (primrec_encNeg.comp (primrec_encList3 (Primrec.const 1) h0 h1))
                      (primrec_encAnd.comp (primrec_encNeg.comp (primrec_encList3 (Primrec.const 1) h0 h2))
                        (primrec_encAnd.comp (primrec_encNeg.comp (primrec_encList3 (Primrec.const 1) h0 h3))
                          (primrec_encAnd.comp (primrec_encNeg.comp (primrec_encList3 (Primrec.const 1) h1 h2))
                            (primrec_encAnd.comp (primrec_encNeg.comp (primrec_encList3 (Primrec.const 1) h1 h3))
                              (primrec_encAnd.comp (primrec_encNeg.comp (primrec_encList3 (Primrec.const 1) h2 h3))
                                (primrec_encAnd.comp (primrec_encVAdjSetAt h4 h0 hs0)
                                  (primrec_encAnd.comp (primrec_encVAdjSetAt h4 h1 hs0)
                                    (primrec_encAnd.comp (primrec_encVAdjSetAt h4 h2 hs0)
                                      (primrec_encVAdjSetAt h4 h3 hs0))))))))))))))))))))))
  have hl1 := primrec_encAllV.comp h0 (primrec_encImp.comp (primrec_encList3 (Primrec.const 4) h0 hZ)
    (primrec_encLinkKToCorners h4 h5 hs0 hs1 hs2 hs3 hs4 hC hcorners
      (Primrec.list_cons.comp h0 (Primrec.const []))))
  have hl2 := primrec_encAllV.comp h0 (primrec_encAllV.comp h1 (primrec_encImp.comp
    (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) h0 hZ)
      (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) h1 hZ)
        (primrec_encNeg.comp (primrec_encList3 (Primrec.const 1) h0 h1))))
    (primrec_encLinkKToCorners h4 h5 hs0 hs1 hs2 hs3 hs4 hC hcorners
      (Primrec.list_cons.comp h0 (Primrec.list_cons.comp h1 (Primrec.const []))))))
  have hl3 := primrec_encAllV.comp h0 (primrec_encAllV.comp h1 (primrec_encAllV.comp h2 (primrec_encImp.comp
    (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) h0 hZ)
      (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) h1 hZ)
        (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) h2 hZ)
          (primrec_encAnd.comp (primrec_encNeg.comp (primrec_encList3 (Primrec.const 1) h0 h1))
            (primrec_encAnd.comp (primrec_encNeg.comp (primrec_encList3 (Primrec.const 1) h0 h2))
              (primrec_encNeg.comp (primrec_encList3 (Primrec.const 1) h1 h2)))))))
    (primrec_encLinkKToCorners h4 h5 hs0 hs1 hs2 hs3 hs4 hC hcorners
      (Primrec.list_cons.comp h0 (Primrec.list_cons.comp h1 (Primrec.list_cons.comp h2 (Primrec.const []))))))))
  have hl4 := primrec_encAllV.comp h0 (primrec_encAllV.comp h1 (primrec_encAllV.comp h2 (primrec_encAllV.comp h3
    (primrec_encImp.comp
      (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) h0 hZ)
        (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) h1 hZ)
          (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) h2 hZ)
            (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) h3 hZ)
              (primrec_encAnd.comp (primrec_encNeg.comp (primrec_encList3 (Primrec.const 1) h0 h1))
                (primrec_encAnd.comp (primrec_encNeg.comp (primrec_encList3 (Primrec.const 1) h0 h2))
                  (primrec_encAnd.comp (primrec_encNeg.comp (primrec_encList3 (Primrec.const 1) h0 h3))
                    (primrec_encAnd.comp (primrec_encNeg.comp (primrec_encList3 (Primrec.const 1) h1 h2))
                      (primrec_encAnd.comp (primrec_encNeg.comp (primrec_encList3 (Primrec.const 1) h1 h3))
                        (primrec_encNeg.comp (primrec_encList3 (Primrec.const 1) h2 h3)))))))))))
      (primrec_encLinkKToCorners h4 h5 hs0 hs1 hs2 hs3 hs4 hC hcorners
        (Primrec.list_cons.comp h0 (Primrec.list_cons.comp h1 (Primrec.list_cons.comp h2
          (Primrec.list_cons.comp h3 (Primrec.const []))))))))))
  exact primrec_encAnd.comp (primrec_encVSubsetAt h4 hZ hC)
    (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) hc0 hZ)
      (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) hc1 hZ)
        (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) hc2 hZ)
          (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) hc3 hZ)
            (primrec_encAnd.comp hno3 (primrec_encAnd.comp hl1 (primrec_encAnd.comp hl2 (primrec_encAnd.comp hl3 hl4))))))))

private lemma primrec_encWsCellVs {α : Type*} [Primcodable α] {fpb fq fbi fbj fi fj : α → ℕ}
    (hpb : Primrec fpb) (hq : Primrec fq) (hbi : Primrec fbi) (hbj : Primrec fbj)
    (hi : Primrec fi) (hj : Primrec fj) :
    Primrec (fun z => encWsCellVs (fpb z) (fq z) (fbi z) (fbj z) (fi z) (fj z)) := by
  have hN := Primrec.nat_mul.comp (Primrec.const 8) (Primrec.nat_add.comp hq (Primrec.const 2))
  have h2q4 := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hq) (Primrec.const 4)
  have hr0 := Primrec.nat_add.comp (Primrec.nat_add.comp hq (Primrec.const 2)) (Primrec.nat_mul.comp hbi h2q4)
  have hc0 := Primrec.nat_add.comp (Primrec.nat_add.comp hq (Primrec.const 2)) (Primrec.nat_mul.comp hbj h2q4)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp hpb (Primrec.nat_mul.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp hr0 hi) (Primrec.const 2)) hN))
    (Primrec.nat_add.comp (Primrec.nat_add.comp hc0 hj) (Primrec.const 2))

private lemma primrec_encWsDiskCellVsList {α : Type*} [Primcodable α] {fpb fq fbi fbj fℓ : α → ℕ}
    (hpb : Primrec fpb) (hq : Primrec fq) (hbi : Primrec fbi) (hbj : Primrec fbj) (hℓ : Primrec fℓ) :
    Primrec (fun z => encWsDiskCellVsList (fpb z) (fq z) (fbi z) (fbj z) (fℓ z)) := by
  have hlo := Primrec.nat_sub.comp (Primrec.nat_sub.comp hq (Primrec.const 1)) hℓ
  have hhi := Primrec.nat_add.comp hq hℓ
  have hspan := Primrec.nat_sub.comp (Primrec.succ.comp hhi) hlo
  refine Primrec.list_flatMap (Primrec.list_range.comp hspan) ?_
  exact (Primrec.list_map (Primrec.list_range.comp (hspan.comp Primrec.fst))
    (primrec_encWsCellVs (hpb.comp (Primrec.fst.comp Primrec.fst)) (hq.comp (Primrec.fst.comp Primrec.fst))
      (hbi.comp (Primrec.fst.comp Primrec.fst)) (hbj.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.nat_add.comp (hlo.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst))
      (Primrec.nat_add.comp (hlo.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)).to₂).to₂

private lemma primrec_encWsFrameLRCells {α : Type*} [Primcodable α] {fpb fq fbi fbj fℓ : α → ℕ}
    (hpb : Primrec fpb) (hq : Primrec fq) (hbi : Primrec fbi) (hbj : Primrec fbj) (hℓ : Primrec fℓ) :
    Primrec (fun z => encWsFrameLRCells (fpb z) (fq z) (fbi z) (fbj z) (fℓ z)) := by
  have hlo := Primrec.nat_sub.comp (Primrec.nat_sub.comp hq (Primrec.const 1)) hℓ
  have hhi := Primrec.nat_add.comp hq hℓ
  have hcnt := Primrec.nat_sub.comp (Primrec.nat_sub.comp hhi hlo) (Primrec.const 1)
  have hR := Primrec.list_map (Primrec.list_range.comp hcnt)
    (Primrec.pair
      (Primrec.nat_add.comp (Primrec.succ.comp (hlo.comp Primrec.fst)) Primrec.snd)
      (Primrec.pair (hhi.comp Primrec.fst)
        (primrec_encWsCellVs (hpb.comp Primrec.fst) (hq.comp Primrec.fst)
          (hbi.comp Primrec.fst) (hbj.comp Primrec.fst)
          (Primrec.nat_add.comp (Primrec.succ.comp (hlo.comp Primrec.fst)) Primrec.snd)
          (hhi.comp Primrec.fst)))).to₂
  have hL := Primrec.list_map (Primrec.list_range.comp hcnt)
    (Primrec.pair
      (Primrec.nat_sub.comp (Primrec.nat_sub.comp (hhi.comp Primrec.fst) (Primrec.const 1)) Primrec.snd)
      (Primrec.pair (hlo.comp Primrec.fst)
        (primrec_encWsCellVs (hpb.comp Primrec.fst) (hq.comp Primrec.fst)
          (hbi.comp Primrec.fst) (hbj.comp Primrec.fst)
          (Primrec.nat_sub.comp (Primrec.nat_sub.comp (hhi.comp Primrec.fst) (Primrec.const 1)) Primrec.snd)
          (hlo.comp Primrec.fst)))).to₂
  exact Primrec.ite (Primrec.nat_lt.comp hℓ hq) (Primrec.list_append.comp hR hL) (Primrec.const [])

private lemma primrec_encVInDiskForm {α : Type*} [Primcodable α] {fpb fq fbi fbj fℓ fv : α → ℕ}
    (hpb : Primrec fpb) (hq : Primrec fq) (hbi : Primrec fbi) (hbj : Primrec fbj)
    (hℓ : Primrec fℓ) (hv : Primrec fv) :
    Primrec (fun z => encVInDiskForm (fpb z) (fq z) (fbi z) (fbj z) (fℓ z) (fv z)) :=
  primrec_encDisj.comp (Primrec.list_map (primrec_encWsDiskCellVsList hpb hq hbi hbj hℓ)
    (primrec_encList3 (Primrec.const 4) (hv.comp Primrec.fst) Primrec.snd).to₂)

private lemma primrec_encVInDiskExtForm {α : Type*} [Primcodable α]
    {f1 f2 fs0 fs1 fC fZ fpb fq fbi fbj fℓ fv : α → ℕ}
    (h1 : Primrec f1) (h2 : Primrec f2) (hs0 : Primrec fs0) (hs1 : Primrec fs1)
    (hC : Primrec fC) (hZ : Primrec fZ) (hpb : Primrec fpb) (hq : Primrec fq)
    (hbi : Primrec fbi) (hbj : Primrec fbj) (hℓ : Primrec fℓ) (hv : Primrec fv) :
    Primrec (fun z => encVInDiskExtForm (f1 z) (f2 z) (fs0 z) (fs1 z) (fC z) (fZ z)
      (fpb z) (fq z) (fbi z) (fbj z) (fℓ z) (fv z)) :=
  primrec_encOr.comp (primrec_encVInDiskForm hpb hq hbi hbj hℓ hv)
    (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) hv hC)
      (primrec_encAnd.comp (primrec_encNeg.comp (primrec_encList3 (Primrec.const 4) hv hZ))
        (primrec_encExVS.comp hs0
          (primrec_encAnd.comp (primrec_encVSubsetAt h1 hs0 hC)
            (primrec_encAnd.comp (primrec_encVDisjointAt h1 hs0 hZ)
              (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) hv hs0)
                (primrec_encAnd.comp (primrec_encVConnectedAt h1 h2 hs1 hs0)
                  (primrec_encAnd.comp
                    (primrec_encNeg.comp (primrec_encExV.comp h1 (primrec_encExV.comp h2
                      (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) h1 hs0)
                        (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) h2 hC)
                          (primrec_encAnd.comp (primrec_encNeg.comp (primrec_encList3 (Primrec.const 4) h2 hZ))
                            (primrec_encAnd.comp (primrec_encNeg.comp (primrec_encList3 (Primrec.const 4) h2 hs0))
                              (primrec_encAdj h1 h2))))))))
                    (primrec_encAnd.comp
                      (primrec_encExV.comp h1 (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) h1 hZ)
                        (primrec_encVAdjSetAt h2 h1 hs0)))
                      (primrec_encAllV.comp h1 (primrec_encImp.comp
                        (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) h1 hZ)
                          (primrec_encVAdjSetAt h2 h1 hs0))
                        (primrec_encVInDiskForm hpb hq hbi hbj hℓ h1))))))))))))

private lemma primrec_encVAdjApexForm {α : Type*} [Primcodable α] {fa fvt fAp fidx fv : α → ℕ}
    (ha : Primrec fa) (hvt : Primrec fvt) (hAp : Primrec fAp) (hidx : Primrec fidx) (hv : Primrec fv) :
    Primrec (fun z => encVAdjApexForm (fa z) (fvt z) (fAp z) (fidx z) (fv z)) :=
  Primrec.ite (Primrec.nat_lt.comp hidx ha)
    (primrec_encExV.comp hvt (primrec_encAnd.comp (primrec_encList3 (Primrec.const 6) hidx hvt)
      (primrec_encAdj hv hvt)))
    (primrec_encAdj hv (Primrec.nat_add.comp hAp (Primrec.nat_sub.comp hidx ha)))

private lemma primrec_encSnapDistinct {α : Type*} [Primcodable α] {fvB fnV : α → ℕ}
    (hvB : Primrec fvB) (hnV : Primrec fnV) :
    Primrec (fun z => encSnapDistinct (fvB z) (fnV z)) :=
  primrec_encConj.comp (Primrec.list_flatMap (Primrec.list_range.comp hnV)
    (Primrec.list_map
      (Primrec.list_range.comp (Primrec.nat_sub.comp (hnV.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)))
      (primrec_encNeg.comp (primrec_encList3 (Primrec.const 1)
        (Primrec.nat_add.comp (hvB.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst))
        (Primrec.nat_add.comp (hvB.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.nat_add.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)))).to₂).to₂)

private lemma primrec_encSnapOld {α : Type*} [Primcodable α]
    {fa fq fbi fbj fvAp fvSn fvScr fC fZ fpb fvsScr fℓ : α → ℕ} {fpat : α → FolioApexSnapPattern}
    (ha : Primrec fa) (hq : Primrec fq) (hbi : Primrec fbi) (hbj : Primrec fbj)
    (hvAp : Primrec fvAp) (hvSn : Primrec fvSn) (hvScr : Primrec fvScr)
    (hC : Primrec fC) (hZ : Primrec fZ) (hpb : Primrec fpb)
    (hvsScr : Primrec fvsScr) (hℓ : Primrec fℓ) (hpat : Primrec fpat) :
    Primrec (fun z => encSnapOld (fa z) (fq z) (fbi z) (fbj z) (fvAp z) (fvSn z) (fvScr z)
      (fC z) (fZ z) (fpb z) (fvsScr z) (fℓ z) (fpat z)) :=
  primrec_encConj.comp (Primrec.list_map (Primrec.list_range.comp (primrec_pat_tCard.comp hpat))
    (primrec_encAnd.comp
      (primrec_encVInDiskExtForm (hvScr.comp Primrec.fst) (Primrec.succ.comp (hvScr.comp Primrec.fst))
        (hvsScr.comp Primrec.fst) (Primrec.succ.comp (hvsScr.comp Primrec.fst))
        (hC.comp Primrec.fst) (hZ.comp Primrec.fst) (hpb.comp Primrec.fst) (hq.comp Primrec.fst)
        (hbi.comp Primrec.fst) (hbj.comp Primrec.fst)
        (Primrec.nat_sub.comp (hℓ.comp Primrec.fst) (Primrec.const 1))
        (Primrec.nat_add.comp (hvSn.comp Primrec.fst) Primrec.snd))
      (primrec_encConj.comp (Primrec.list_map
        ((Primrec.list_getD []).comp ((primrec_pat_outMask.comp hpat).comp Primrec.fst) Primrec.snd)
        (primrec_encVAdjApexForm (ha.comp (Primrec.fst.comp Primrec.fst)) (hvScr.comp (Primrec.fst.comp Primrec.fst))
          (hvAp.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
          (Primrec.nat_add.comp (hvSn.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst))).to₂))).to₂)

private lemma primrec_encSnapNewLR {α : Type*} [Primcodable α]
    {fvSn ft fs : α → ℕ} {flr : α → List (ℕ × ℕ × ℕ)}
    (hvSn : Primrec fvSn) (ht : Primrec ft) (hs : Primrec fs) (hlr : Primrec flr) :
    Primrec (fun z => encSnapNewLR (fvSn z) (ft z) (fs z) (flr z)) :=
  primrec_encConj.comp (Primrec.list_map (Primrec.list_range.comp hs)
    (primrec_encDisj.comp (Primrec.list_map (hlr.comp Primrec.fst)
      (primrec_encList3 (Primrec.const 4)
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp (hvSn.comp (Primrec.fst.comp Primrec.fst)) (ht.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to₂)).to₂)

private lemma primrec_encSnapNewOrd {α : Type*} [Primcodable α]
    {fvSn ft fs : α → ℕ} {flr : α → List (ℕ × ℕ × ℕ)}
    (hvSn : Primrec fvSn) (ht : Primrec ft) (hs : Primrec fs) (hlr : Primrec flr) :
    Primrec (fun z => encSnapNewOrd (fvSn z) (ft z) (fs z) (flr z)) := by
  have hlrLen := Primrec.list_length.comp hlr
  exact primrec_encConj.comp (Primrec.list_flatMap (Primrec.list_range.comp hs)
    (Primrec.list_map
      (Primrec.list_range.comp (Primrec.nat_sub.comp (hs.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)))
      (primrec_encConj.comp (Primrec.list_flatMap (Primrec.list_range.comp (hlrLen.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd))
          (primrec_encNeg.comp (primrec_encAnd.comp
            (primrec_encList3 (Primrec.const 4)
              (Primrec.nat_add.comp
                (Primrec.nat_add.comp (hvSn.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
                  (ht.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))
                (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
              (Primrec.snd.comp (Primrec.snd.comp ((Primrec.list_getD (0, 0, 0)).comp
                (hlr.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
                (Primrec.snd.comp Primrec.fst)))))
            (primrec_encList3 (Primrec.const 4)
              (Primrec.nat_add.comp
                (Primrec.nat_add.comp (hvSn.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
                  (ht.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))
                (Primrec.nat_add.comp (Primrec.succ.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
                  (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
              (Primrec.snd.comp (Primrec.snd.comp ((Primrec.list_getD (0, 0, 0)).comp
                (hlr.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
                Primrec.snd)))))).to₂).to₂)).to₂).to₂)

private lemma primrec_encSnapPaths {α : Type*} [Primcodable α]
    {fq fbi fbj fvSn fvScr fC fZ fD fpb fvsSnP fvsScr fesSn fℓ fnV : α → ℕ}
    {fedges : α → List (ℕ × ℕ)}
    (hq : Primrec fq) (hbi : Primrec fbi) (hbj : Primrec fbj)
    (hvSn : Primrec fvSn) (hvScr : Primrec fvScr)
    (hC : Primrec fC) (hZ : Primrec fZ) (hD : Primrec fD) (hpb : Primrec fpb)
    (hvsSnP : Primrec fvsSnP) (hvsScr : Primrec fvsScr) (hesSn : Primrec fesSn)
    (hℓ : Primrec fℓ) (hnV : Primrec fnV) (hedges : Primrec fedges) :
    Primrec (fun z => encSnapPaths (fq z) (fbi z) (fbj z) (fvSn z) (fvScr z)
      (fC z) (fZ z) (fD z) (fpb z) (fvsSnP z) (fvsScr z) (fesSn z) (fℓ z) (fnV z) (fedges z)) :=
  primrec_encConj.comp (Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp hedges))
    (let ge := (Primrec.list_getD (0, 0)).comp (hedges.comp Primrec.fst) Primrec.snd
     let pk := Primrec.nat_add.comp (hvsSnP.comp Primrec.fst) Primrec.snd
     let ek := Primrec.nat_add.comp (hesSn.comp Primrec.fst) Primrec.snd
     let vu := Primrec.nat_add.comp (hvSn.comp Primrec.fst) (Primrec.fst.comp ge)
     let vv := Primrec.nat_add.comp (hvSn.comp Primrec.fst) (Primrec.snd.comp ge)
     let vt0 := hvScr.comp Primrec.fst
     let vt1 := Primrec.succ.comp vt0
     let vt2 := Primrec.nat_add.comp vt0 (Primrec.const 2)
     let vst0 := hvsScr.comp Primrec.fst
     let vst1 := Primrec.succ.comp vst0
     primrec_encAnd.comp (primrec_encSimplePathForm vt0 vt1 vst0 pk ek vu vv)
       (primrec_encAnd.comp
         (primrec_encAllV.comp vt0 (primrec_encImp.comp (primrec_encList3 (Primrec.const 4) vt0 pk)
           (primrec_encVInDiskExtForm vt1 vt2 vst0 vst1 (hC.comp Primrec.fst) (hZ.comp Primrec.fst)
             (hpb.comp Primrec.fst) (hq.comp Primrec.fst) (hbi.comp Primrec.fst) (hbj.comp Primrec.fst)
             (hℓ.comp Primrec.fst) vt0)))
         (primrec_encAnd.comp
           (primrec_encConj.comp (Primrec.listFilterMap (Primrec.list_range.comp (hnV.comp Primrec.fst))
             (Primrec.ite
               (PrimrecPred.and
                 (PrimrecPred.not (Primrec.eq.comp Primrec.snd (Primrec.fst.comp (ge.comp Primrec.fst))))
                 (PrimrecPred.not (Primrec.eq.comp Primrec.snd (Primrec.snd.comp (ge.comp Primrec.fst)))))
               (Primrec.option_some.comp (primrec_encNeg.comp
                 (primrec_encList3 (Primrec.const 4)
                   (Primrec.nat_add.comp (hvSn.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
                   (pk.comp Primrec.fst))))
               (Primrec.const none)).to₂))
           (primrec_encAllV.comp vt0 (primrec_encImp.comp
             (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) vt0 pk)
               (primrec_encAnd.comp (primrec_encNeg.comp (primrec_encList3 (Primrec.const 1) vt0 vu))
                 (primrec_encAnd.comp (primrec_encNeg.comp (primrec_encList3 (Primrec.const 1) vt0 vv))
                   (primrec_encList3 (Primrec.const 4) vt0 (hD.comp Primrec.fst)))))
             (primrec_encVInDiskForm (hpb.comp Primrec.fst) (hq.comp Primrec.fst)
               (hbi.comp Primrec.fst) (hbj.comp Primrec.fst)
               (Primrec.nat_sub.comp (hℓ.comp Primrec.fst) (Primrec.const 1)) vt0)))))).to₂)

private lemma primrec_encSnapPathDisj {α : Type*} [Primcodable α]
    {fvSn fvScr fvsSnP : α → ℕ} {fedges : α → List (ℕ × ℕ)}
    (hvSn : Primrec fvSn) (hvScr : Primrec fvScr) (hvsSnP : Primrec fvsSnP) (hedges : Primrec fedges) :
    Primrec (fun z => encSnapPathDisj (fvSn z) (fvScr z) (fvsSnP z) (fedges z)) := by
  have hnE := Primrec.list_length.comp hedges
  exact primrec_encConj.comp (Primrec.list_flatMap (Primrec.list_range.comp hnE)
    (Primrec.list_map
      (Primrec.list_range.comp (Primrec.nat_sub.comp (hnE.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)))
      (let p0 := Primrec.fst.comp Primrec.fst
       let k1 := Primrec.snd.comp Primrec.fst
       let k2 := Primrec.nat_add.comp (Primrec.succ.comp k1) Primrec.snd
       let e1 := (Primrec.list_getD (0, 0)).comp (hedges.comp p0) k1
       let e2 := (Primrec.list_getD (0, 0)).comp (hedges.comp p0) k2
       let vt0 := hvScr.comp p0
       primrec_encNeg.comp (primrec_encExV.comp vt0
         (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) vt0 (Primrec.nat_add.comp (hvsSnP.comp p0) k1))
           (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) vt0 (Primrec.nat_add.comp (hvsSnP.comp p0) k2))
             (primrec_encAnd.comp (primrec_encNeg.comp (primrec_encList3 (Primrec.const 1) vt0 (Primrec.nat_add.comp (hvSn.comp p0) (Primrec.fst.comp e1))))
               (primrec_encAnd.comp (primrec_encNeg.comp (primrec_encList3 (Primrec.const 1) vt0 (Primrec.nat_add.comp (hvSn.comp p0) (Primrec.snd.comp e1))))
                 (primrec_encAnd.comp (primrec_encNeg.comp (primrec_encList3 (Primrec.const 1) vt0 (Primrec.nat_add.comp (hvSn.comp p0) (Primrec.fst.comp e2))))
                   (primrec_encNeg.comp (primrec_encList3 (Primrec.const 1) vt0 (Primrec.nat_add.comp (hvSn.comp p0) (Primrec.snd.comp e2))))))))))).to₂).to₂)

private lemma primrec_encSnapRealizableForm {α : Type*} [Primcodable α]
    {fa fq fbi fbj fvAp fvSn fvScr fC fZ fD fpb fvsSnP fvsScr fesSn fℓ : α → ℕ}
    {fpat : α → FolioApexSnapPattern}
    (ha : Primrec fa) (hq : Primrec fq) (hbi : Primrec fbi) (hbj : Primrec fbj)
    (hvAp : Primrec fvAp) (hvSn : Primrec fvSn) (hvScr : Primrec fvScr)
    (hC : Primrec fC) (hZ : Primrec fZ) (hD : Primrec fD) (hpb : Primrec fpb)
    (hvsSnP : Primrec fvsSnP) (hvsScr : Primrec fvsScr) (hesSn : Primrec fesSn)
    (hℓ : Primrec fℓ) (hpat : Primrec fpat) :
    Primrec (fun z => encSnapRealizableForm (fa z) (fq z) (fbi z) (fbj z)
      (fvAp z) (fvSn z) (fvScr z) (fC z) (fZ z) (fD z) (fpb z) (fvsSnP z) (fvsScr z) (fesSn z)
      (fℓ z) (fpat z)) := by
  have htCard := primrec_pat_tCard.comp hpat
  have hs := primrec_pat_s.comp hpat
  have hnV := Primrec.nat_add.comp htCard hs
  have hedges := primrec_pat_allEdges.comp hpat
  have hnE := Primrec.list_length.comp hedges
  have hlr := primrec_encWsFrameLRCells hpb hq hbi hbj hℓ
  exact primrec_encExVRange.comp (Primrec.pair hvSn (Primrec.pair hnV
    (primrec_encExVSRange.comp (Primrec.pair hvsSnP (Primrec.pair hnE
      (primrec_encExESRange.comp (Primrec.pair hesSn (Primrec.pair hnE
        (primrec_encAnd.comp (primrec_encSnapDistinct hvSn hnV)
          (primrec_encAnd.comp (primrec_encSnapOld ha hq hbi hbj hvAp hvSn hvScr hC hZ hpb hvsScr hℓ hpat)
            (primrec_encAnd.comp (primrec_encSnapNewLR hvSn htCard hs hlr)
              (primrec_encAnd.comp (primrec_encSnapNewOrd hvSn htCard hs hlr)
                (primrec_encAnd.comp (primrec_encSnapPaths hq hbi hbj hvSn hvScr hC hZ hD hpb hvsSnP hvsScr hesSn hℓ hnV hedges)
                  (primrec_encSnapPathDisj hvSn hvScr hvsSnP hedges))))))))))))))

private lemma primrec_encBlockStampBody {α : Type*} [Primcodable α]
    {fa fmA fq flam fη fμ fM fbi fbj fvAp fvSn fvScr fC fZ fD fB fpb fvsSnP fvsScr fesSn : α → ℕ}
    (ha : Primrec fa) (hmA : Primrec fmA) (hq : Primrec fq) (hlam : Primrec flam)
    (hη : Primrec fη) (hμ : Primrec fμ) (hM : Primrec fM) (hbi : Primrec fbi) (hbj : Primrec fbj)
    (hvAp : Primrec fvAp) (hvSn : Primrec fvSn) (hvScr : Primrec fvScr)
    (hC : Primrec fC) (hZ : Primrec fZ) (hD : Primrec fD) (hB : Primrec fB)
    (hpb : Primrec fpb) (hvsSnP : Primrec fvsSnP) (hvsScr : Primrec fvsScr) (hesSn : Primrec fesSn) :
    Primrec (fun z => encBlockStampBody (fa z) (fmA z) (fq z) (flam z) (fη z) (fμ z) (fM z)
      (fbi z) (fbj z) (fvAp z) (fvSn z) (fvScr z) (fC z) (fZ z) (fD z) (fB z)
      (fpb z) (fvsSnP z) (fvsScr z) (fesSn z)) := by
  have hN := Primrec.nat_mul.comp (Primrec.const 8) (Primrec.nat_add.comp hq (Primrec.const 2))
  have h2q4 := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hq) (Primrec.const 4)
  have hr0 := Primrec.nat_add.comp (Primrec.nat_add.comp hq (Primrec.const 2)) (Primrec.nat_mul.comp hbi h2q4)
  have hc0 := Primrec.nat_add.comp (Primrec.nat_add.comp hq (Primrec.const 2)) (Primrec.nat_mul.comp hbj h2q4)
  have hbFree := primrec_encConj.comp (Primrec.list_flatMap (Primrec.list_range.comp h2q4)
    (Primrec.list_map (Primrec.list_range.comp (h2q4.comp Primrec.fst))
      (primrec_encVDisjointAt (hvScr.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp (hpb.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.nat_mul.comp
              (Primrec.nat_add.comp (hr0.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst))
              (hN.comp (Primrec.fst.comp Primrec.fst))))
          (Primrec.nat_add.comp (hc0.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
        (hB.comp (Primrec.fst.comp Primrec.fst))).to₂).to₂)
  have hpats := primrec_allValidSnapPatterns.comp
    (Primrec.pair hM (Primrec.pair (Primrec.nat_add.comp ha hmA) hη))
  have hmaxS := Primrec.nat_sub.comp (Primrec.succ.comp (Primrec.nat_div.comp hq hlam)) hμ
  have hstamp := primrec_encDisj.comp (Primrec.list_map (Primrec.list_range.comp hmaxS)
    (let p0 := Primrec.fst
     let s := Primrec.succ.comp Primrec.snd
     let t0 := Primrec.nat_sub.comp (Primrec.nat_mul.comp (hlam.comp p0) s) (Primrec.const 1)
     let up := primrec_encWsCellVs (hpb.comp p0) (hq.comp p0) (hbi.comp p0) (hbj.comp p0)
       (Primrec.nat_sub.comp (Primrec.nat_sub.comp (hq.comp p0) (Primrec.const 1)) t0)
       (Primrec.nat_sub.comp (Primrec.nat_sub.comp (hq.comp p0) (Primrec.const 1)) t0)
     primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) (Primrec.const 0) up)
       (primrec_encConj.comp (Primrec.list_map
         (Primrec.list_range.comp (Primrec.nat_sub.comp (hμ.comp p0) (Primrec.const 1)))
         (let p1 := Primrec.fst.comp Primrec.fst
          let s1 := Primrec.succ.comp (Primrec.snd.comp Primrec.fst)
          let j1 := Primrec.snd
          let l1 := Primrec.nat_sub.comp (Primrec.nat_mul.comp (hlam.comp p1) (Primrec.nat_add.comp s1 j1)) (Primrec.const 1)
          let l2 := Primrec.nat_sub.comp (Primrec.nat_mul.comp (hlam.comp p1) (Primrec.succ.comp (Primrec.nat_add.comp s1 j1))) (Primrec.const 1)
          primrec_encConj.comp (Primrec.list_map (hpats.comp p1)
            (let p2 := p1.comp Primrec.fst
             primrec_encIff.comp
               (primrec_encSnapRealizableForm (ha.comp p2) (hq.comp p2) (hbi.comp p2) (hbj.comp p2)
                 (hvAp.comp p2) (hvSn.comp p2) (hvScr.comp p2) (hC.comp p2) (hZ.comp p2) (hD.comp p2)
                 (hpb.comp p2) (hvsSnP.comp p2) (hvsScr.comp p2) (hesSn.comp p2) (l1.comp Primrec.fst) Primrec.snd)
               (primrec_encSnapRealizableForm (ha.comp p2) (hq.comp p2) (hbi.comp p2) (hbj.comp p2)
                 (hvAp.comp p2) (hvSn.comp p2) (hvScr.comp p2) (hC.comp p2) (hZ.comp p2) (hD.comp p2)
                 (hpb.comp p2) (hvsSnP.comp p2) (hvsScr.comp p2) (hesSn.comp p2) (l2.comp Primrec.fst) Primrec.snd)).to₂)).to₂))).to₂)
  exact primrec_encAnd.comp hbFree hstamp

private lemma primrec_encIrrWallDistinct {α : Type*} [Primcodable α] {fvW fnv : α → ℕ}
    (hvW : Primrec fvW) (hnv : Primrec fnv) :
    Primrec (fun z => encIrrWallDistinct (fvW z) (fnv z)) :=
  primrec_encConj.comp (Primrec.list_flatMap (Primrec.list_range.comp hnv)
    (Primrec.list_map
      (Primrec.list_range.comp (Primrec.nat_sub.comp (hnv.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)))
      (primrec_encNeg.comp (primrec_encList3 (Primrec.const 1)
        (Primrec.nat_add.comp (hvW.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst))
        (Primrec.nat_add.comp (hvW.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.nat_add.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)))).to₂).to₂)

private lemma primrec_encIrrWallClean {α : Type*} [Primcodable α] {fa fvW fnv : α → ℕ}
    (ha : Primrec fa) (hvW : Primrec fvW) (hnv : Primrec fnv) :
    Primrec (fun z => encIrrWallClean (fa z) (fvW z) (fnv z)) :=
  primrec_encConj.comp (Primrec.list_map (Primrec.list_range.comp hnv)
    (primrec_encAnd.comp
      (primrec_encVAvoidsColors (Primrec.succ.comp (ha.comp Primrec.fst))
        (Primrec.nat_add.comp (hvW.comp Primrec.fst) Primrec.snd))
      (primrec_encNeg.comp (primrec_encList3 (Primrec.const 4)
        (Primrec.nat_add.comp (hvW.comp Primrec.fst) Primrec.snd) (Primrec.const 0)))).to₂)

private lemma primrec_encIrrWallPaths {α : Type*} [Primcodable α]
    {fa fvW fvScr fvsScr fnv : α → ℕ} {fwE : α → List (ℕ × ℕ)}
    (ha : Primrec fa) (hvW : Primrec fvW) (hvScr : Primrec fvScr) (hvsScr : Primrec fvsScr)
    (hnv : Primrec fnv) (hwE : Primrec fwE) :
    Primrec (fun z => encIrrWallPaths (fa z) (fvW z) (fvScr z) (fvsScr z) (fnv z) (fwE z)) :=
  primrec_encConj.comp (Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp hwE))
    (let ge := (Primrec.list_getD (0, 0)).comp (hwE.comp Primrec.fst) Primrec.snd
     let pk := Primrec.nat_add.comp (Primrec.const 8) Primrec.snd
     let ek := Primrec.nat_add.comp (Primrec.const 0) Primrec.snd
     let vu := Primrec.nat_add.comp (hvW.comp Primrec.fst) (Primrec.fst.comp ge)
     let vv := Primrec.nat_add.comp (hvW.comp Primrec.fst) (Primrec.snd.comp ge)
     primrec_encAnd.comp (primrec_encSimplePathForm (hvScr.comp Primrec.fst)
       (Primrec.succ.comp (hvScr.comp Primrec.fst)) (hvsScr.comp Primrec.fst) pk ek vu vv)
       (primrec_encAnd.comp (primrec_encVSAvoidsColors (hvScr.comp Primrec.fst)
         (Primrec.succ.comp (ha.comp Primrec.fst)) pk)
         (primrec_encAnd.comp (primrec_encVDisjointAt (hvScr.comp Primrec.fst) pk (Primrec.const 0))
           (primrec_encConj.comp (Primrec.listFilterMap (Primrec.list_range.comp (hnv.comp Primrec.fst))
             (Primrec.ite
               (PrimrecPred.and
                 (PrimrecPred.not (Primrec.eq.comp Primrec.snd (Primrec.fst.comp (ge.comp Primrec.fst))))
                 (PrimrecPred.not (Primrec.eq.comp Primrec.snd (Primrec.snd.comp (ge.comp Primrec.fst)))))
               (Primrec.option_some.comp (primrec_encNeg.comp (primrec_encList3 (Primrec.const 4)
                 (Primrec.nat_add.comp (hvW.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd) (pk.comp Primrec.fst))))
               (Primrec.const none)).to₂))))).to₂)

private lemma primrec_encIrrWallPathsDisj {α : Type*} [Primcodable α]
    {fvW fvScr : α → ℕ} {fwE : α → List (ℕ × ℕ)}
    (hvW : Primrec fvW) (hvScr : Primrec fvScr) (hwE : Primrec fwE) :
    Primrec (fun z => encIrrWallPathsDisj (fvW z) (fvScr z) (fwE z)) := by
  have hne := Primrec.list_length.comp hwE
  exact primrec_encConj.comp (Primrec.list_flatMap (Primrec.list_range.comp hne)
    (Primrec.list_map
      (Primrec.list_range.comp (Primrec.nat_sub.comp (hne.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)))
      (let p0 := Primrec.fst.comp Primrec.fst
       let k1 := Primrec.snd.comp Primrec.fst
       let k2 := Primrec.nat_add.comp (Primrec.succ.comp k1) Primrec.snd
       let e1 := (Primrec.list_getD (0, 0)).comp (hwE.comp p0) k1
       let e2 := (Primrec.list_getD (0, 0)).comp (hwE.comp p0) k2
       let vt0 := hvScr.comp p0
       primrec_encNeg.comp (primrec_encExV.comp vt0
         (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) vt0 (Primrec.nat_add.comp (Primrec.const 8) k1))
           (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) vt0 (Primrec.nat_add.comp (Primrec.const 8) k2))
             (primrec_encAnd.comp (primrec_encNeg.comp (primrec_encList3 (Primrec.const 1) vt0 (Primrec.nat_add.comp (hvW.comp p0) (Primrec.fst.comp e1))))
               (primrec_encAnd.comp (primrec_encNeg.comp (primrec_encList3 (Primrec.const 1) vt0 (Primrec.nat_add.comp (hvW.comp p0) (Primrec.snd.comp e1))))
                 (primrec_encAnd.comp (primrec_encNeg.comp (primrec_encList3 (Primrec.const 1) vt0 (Primrec.nat_add.comp (hvW.comp p0) (Primrec.fst.comp e2))))
                   (primrec_encNeg.comp (primrec_encList3 (Primrec.const 1) vt0 (Primrec.nat_add.comp (hvW.comp p0) (Primrec.snd.comp e2))))))))))).to₂).to₂)

private lemma primrec_encIrrPerDef {α : Type*} [Primcodable α] {fvScr : α → ℕ} {fper : α → List ℕ}
    (hvScr : Primrec fvScr) (hper : Primrec fper) :
    Primrec (fun z => encIrrPerDef (fvScr z) (fper z)) :=
  primrec_encAllV.comp hvScr (primrec_encIff.comp
    (primrec_encList3 (Primrec.const 4) hvScr (Primrec.const 1))
    (primrec_encDisj.comp (Primrec.list_map hper
      (primrec_encList3 (Primrec.const 4) (hvScr.comp Primrec.fst) (Primrec.nat_add.comp (Primrec.const 8) Primrec.snd)).to₂)))

private lemma primrec_encIrrCompIntDef {α : Type*} [Primcodable α] {fa fvScr fvsScr fvIn : α → ℕ}
    (ha : Primrec fa) (hvScr : Primrec fvScr) (hvsScr : Primrec fvsScr) (hvIn : Primrec fvIn) :
    Primrec (fun z => encIrrCompIntDef (fa z) (fvScr z) (fvsScr z) (fvIn z)) := by
  have ha1 := Primrec.succ.comp ha
  have hvt1 := Primrec.succ.comp hvScr
  exact primrec_encAnd.comp (primrec_encVSAvoidsColors hvScr ha1 (Primrec.const 2))
    (primrec_encAnd.comp (primrec_encVDisjointAt hvScr (Primrec.const 2) (Primrec.const 0))
      (primrec_encAnd.comp (primrec_encVDisjointAt hvScr (Primrec.const 2) (Primrec.const 1))
        (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) hvIn (Primrec.const 2))
          (primrec_encAnd.comp (primrec_encVConnectedAt hvScr hvt1 hvsScr (Primrec.const 2))
            (primrec_encNeg.comp (primrec_encExV.comp hvScr (primrec_encExV.comp hvt1
              (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) hvScr (Primrec.const 2))
                (primrec_encAnd.comp (primrec_encVAvoidsColors ha1 hvt1)
                  (primrec_encAnd.comp (primrec_encNeg.comp (primrec_encList3 (Primrec.const 4) hvt1 (Primrec.const 0)))
                    (primrec_encAnd.comp (primrec_encNeg.comp (primrec_encList3 (Primrec.const 4) hvt1 (Primrec.const 1)))
                      (primrec_encAnd.comp (primrec_encNeg.comp (primrec_encList3 (Primrec.const 4) hvt1 (Primrec.const 2)))
                        (primrec_encAdj hvScr hvt1)))))))))))))

private lemma primrec_encIrrCompDef {α : Type*} [Primcodable α]
    {fa fvScr fvsScr fc0 fc1 fc2 fc3 : α → ℕ}
    (ha : Primrec fa) (hvScr : Primrec fvScr) (hvsScr : Primrec fvsScr)
    (hc0 : Primrec fc0) (hc1 : Primrec fc1) (hc2 : Primrec fc2) (hc3 : Primrec fc3) :
    Primrec (fun z => encIrrCompDef (fa z) (fvScr z) (fvsScr z) (fc0 z) (fc1 z) (fc2 z) (fc3 z)) :=
  primrec_encAnd.comp
    (primrec_encAllV.comp hvScr (primrec_encIff.comp (primrec_encList3 (Primrec.const 4) hvScr (Primrec.const 3))
      (primrec_encOr.comp (primrec_encList3 (Primrec.const 4) hvScr (Primrec.const 1))
        (primrec_encList3 (Primrec.const 4) hvScr (Primrec.const 2)))))
    (primrec_encAnd.comp
      (primrec_encNeg.comp (primrec_encExV.comp hvScr (primrec_encExV.comp (Primrec.succ.comp hvScr)
        (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) hvScr (Primrec.const 3))
          (primrec_encAnd.comp (primrec_encList3 (Primrec.const 6) ha (Primrec.succ.comp hvScr))
            (primrec_encAdj hvScr (Primrec.succ.comp hvScr)))))))
      (primrec_encNoCrossForm hvScr (Primrec.succ.comp hvScr) hvsScr (Primrec.succ.comp hvsScr)
        (Primrec.nat_add.comp hvsScr (Primrec.const 2)) (Primrec.const 3) hc0 hc1 hc2 hc3))

private lemma primrec_encIrrMarksDef {α : Type*} [Primcodable α] {fvScr fvsScr : α → ℕ}
    (hvScr : Primrec fvScr) (hvsScr : Primrec fvsScr) :
    Primrec (fun z => encIrrMarksDef (fvScr z) (fvsScr z)) := by
  have hvt1 := Primrec.succ.comp hvScr
  have hvt2 := Primrec.nat_add.comp hvScr (Primrec.const 2)
  have hvt3 := Primrec.nat_add.comp hvScr (Primrec.const 3)
  have hvst1 := Primrec.succ.comp hvsScr
  have hvst2 := Primrec.nat_add.comp hvsScr (Primrec.const 2)
  exact primrec_encAnd.comp
    (primrec_encAllV.comp hvScr (primrec_encIff.comp (primrec_encList3 (Primrec.const 4) hvScr (Primrec.const 5))
      (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) hvScr (Primrec.const 4))
        (primrec_encOr.comp (primrec_encList3 (Primrec.const 4) hvScr (Primrec.const 1))
          (primrec_encExVS.comp hvsScr
            (primrec_encAnd.comp (primrec_encVSubsetAt hvt1 hvsScr (Primrec.const 3))
              (primrec_encAnd.comp (primrec_encVDisjointAt hvt1 hvsScr (Primrec.const 4))
                (primrec_encAnd.comp (primrec_encVConnectedAt hvt1 hvt2 hvst1 hvsScr)
                  (primrec_encAnd.comp
                    (primrec_encExV.comp hvt1 (primrec_encAnd.comp
                      (primrec_encList3 (Primrec.const 4) hvt1 hvsScr)
                      (primrec_encList3 (Primrec.const 4) hvt1 (Primrec.const 1))))
                    (primrec_encVAdjSetAt hvt1 hvScr hvsScr))))))))))
    (primrec_encTorsoConnForm hvScr hvt1 hvt2 hvt3 hvsScr hvst1 hvst2 (Primrec.const 3) (Primrec.const 4) (Primrec.const 5))

private lemma primrec_encIrrDDef {α : Type*} [Primcodable α] {fvScr fvsScr : α → ℕ}
    (hvScr : Primrec fvScr) (hvsScr : Primrec fvsScr) :
    Primrec (fun z => encIrrDDef (fvScr z) (fvsScr z)) := by
  have hvt1 := Primrec.succ.comp hvScr
  have hvt2 := Primrec.nat_add.comp hvScr (Primrec.const 2)
  have hvt3 := Primrec.nat_add.comp hvScr (Primrec.const 3)
  have hvst1 := Primrec.succ.comp hvsScr
  have hvst2 := Primrec.nat_add.comp hvsScr (Primrec.const 2)
  exact primrec_encAnd.comp (primrec_encVSubsetAt hvScr (Primrec.const 6) (Primrec.const 4))
    (primrec_encAnd.comp (primrec_encVDisjointAt hvScr (Primrec.const 6) (Primrec.const 5))
      (primrec_encAnd.comp
        (primrec_encTorsoConnForm hvScr hvt1 hvt2 hvt3 hvsScr hvst1 hvst2 (Primrec.const 3) (Primrec.const 4) (Primrec.const 6))
        (primrec_encAllV.comp hvScr (primrec_encAllV.comp hvt1
          (primrec_encImp.comp
            (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) hvScr (Primrec.const 6))
              (primrec_encTorsoAdjForm hvt2 hvt3 hvsScr hvst1 (Primrec.const 3) (Primrec.const 4) hvScr hvt1))
            (primrec_encOr.comp (primrec_encList3 (Primrec.const 4) hvt1 (Primrec.const 6))
              (primrec_encList3 (Primrec.const 4) hvt1 (Primrec.const 5))))))))

private lemma primrec_encIrrBDef {α : Type*} [Primcodable α] {fvScr fvsScr : α → ℕ}
    (hvScr : Primrec fvScr) (hvsScr : Primrec fvsScr) :
    Primrec (fun z => encIrrBDef (fvScr z) (fvsScr z)) := by
  have hvt1 := Primrec.succ.comp hvScr
  have hvt2 := Primrec.nat_add.comp hvScr (Primrec.const 2)
  have hvt3 := Primrec.nat_add.comp hvScr (Primrec.const 3)
  have hvst1 := Primrec.succ.comp hvsScr
  have hvst2 := Primrec.nat_add.comp hvsScr (Primrec.const 2)
  have hvst3 := Primrec.nat_add.comp hvsScr (Primrec.const 3)
  exact primrec_encAnd.comp
    (primrec_encAllV.comp hvScr (primrec_encIff.comp (primrec_encList3 (Primrec.const 4) hvScr (Primrec.const 7))
      (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) hvScr (Primrec.const 6))
        (primrec_encExV.comp hvt1 (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) hvt1 (Primrec.const 5))
          (primrec_encTorsoAdjForm hvt2 hvt3 hvsScr hvst1 (Primrec.const 3) (Primrec.const 4) hvScr hvt1))))))
    (primrec_encAnd.comp (primrec_encVNonemptyAt hvScr (Primrec.const 7))
      (primrec_encExVS.comp hvst3
        (primrec_encAnd.comp
          (primrec_encAllV.comp hvScr (primrec_encIff.comp (primrec_encList3 (Primrec.const 4) hvScr hvst3)
            (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) hvScr (Primrec.const 4))
              (primrec_encNeg.comp (primrec_encList3 (Primrec.const 4) hvScr (Primrec.const 6))))))
          (primrec_encTorsoConnForm hvScr hvt1 hvt2 hvt3 hvsScr hvst1 hvst2 (Primrec.const 3) (Primrec.const 4) hvst3))))

private lemma primrec_encIrrPartCells {α : Type*} [Primcodable α] {fN fvScr fvsPB fvsScr : α → ℕ}
    (hN : Primrec fN) (hvScr : Primrec fvScr) (hvsPB : Primrec fvsPB) (hvsScr : Primrec fvsScr) :
    Primrec (fun z => encIrrPartCells (fN z) (fvScr z) (fvsPB z) (fvsScr z)) := by
  have hNN := Primrec.nat_mul.comp hN hN
  have hvt1 := Primrec.succ.comp hvScr
  have hvt2 := Primrec.nat_add.comp hvScr (Primrec.const 2)
  have hvt3 := Primrec.nat_add.comp hvScr (Primrec.const 3)
  have hvst1 := Primrec.succ.comp hvsScr
  have hvst2 := Primrec.nat_add.comp hvsScr (Primrec.const 2)
  exact primrec_encAnd.comp
    (primrec_encConj.comp (Primrec.list_map (Primrec.list_range.comp hNN)
      (primrec_encAnd.comp
        (primrec_encVSubsetAt (hvScr.comp Primrec.fst) (Primrec.nat_add.comp (hvsPB.comp Primrec.fst) Primrec.snd) (Primrec.const 6))
        (primrec_encTorsoConnForm (hvScr.comp Primrec.fst) (hvt1.comp Primrec.fst) (hvt2.comp Primrec.fst) (hvt3.comp Primrec.fst)
          (hvsScr.comp Primrec.fst) (hvst1.comp Primrec.fst) (hvst2.comp Primrec.fst)
          (Primrec.const 3) (Primrec.const 4) (Primrec.nat_add.comp (hvsPB.comp Primrec.fst) Primrec.snd))).to₂))
    (primrec_encAnd.comp
      (primrec_encConj.comp (Primrec.list_flatMap (Primrec.list_range.comp hNN)
        (Primrec.list_map
          (Primrec.list_range.comp (Primrec.nat_sub.comp (hNN.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)))
          (primrec_encVDisjointAt (hvScr.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.nat_add.comp (hvsPB.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst))
            (Primrec.nat_add.comp (hvsPB.comp (Primrec.fst.comp Primrec.fst))
              (Primrec.nat_add.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd))).to₂).to₂))
      (primrec_encAnd.comp
        (primrec_encAllV.comp hvScr (primrec_encImp.comp (primrec_encList3 (Primrec.const 4) hvScr (Primrec.const 6))
          (primrec_encDisj.comp (Primrec.list_map (Primrec.list_range.comp hNN)
            (primrec_encList3 (Primrec.const 4) (hvScr.comp Primrec.fst)
              (Primrec.nat_add.comp (hvsPB.comp Primrec.fst) Primrec.snd)).to₂))))
        (primrec_encAnd.comp
          (primrec_encConj.comp (Primrec.list_flatMap (Primrec.list_range.comp hN)
            (Primrec.list_map (Primrec.list_range.comp (Primrec.nat_sub.comp (hN.comp Primrec.fst) (Primrec.const 1)))
              (let p0 := Primrec.fst.comp Primrec.fst
               let r := Primrec.snd.comp Primrec.fst
               let c := Primrec.snd
               primrec_encTorsoJoinForm (hvScr.comp p0) (hvt1.comp p0) (hvt2.comp p0) (hvt3.comp p0)
                 (hvsScr.comp p0) (hvst1.comp p0) (Primrec.const 3) (Primrec.const 4)
                 (Primrec.nat_add.comp (Primrec.nat_add.comp (hvsPB.comp p0) (Primrec.nat_mul.comp r (hN.comp p0))) c)
                 (Primrec.nat_add.comp (Primrec.nat_add.comp (hvsPB.comp p0) (Primrec.nat_mul.comp r (hN.comp p0))) (Primrec.succ.comp c))).to₂).to₂))
          (primrec_encConj.comp (Primrec.list_flatMap (Primrec.list_range.comp (Primrec.nat_sub.comp hN (Primrec.const 1)))
            (Primrec.list_map (Primrec.list_range.comp (hN.comp Primrec.fst))
              (let p0 := Primrec.fst.comp Primrec.fst
               let r := Primrec.snd.comp Primrec.fst
               let c := Primrec.snd
               primrec_encTorsoJoinForm (hvScr.comp p0) (hvt1.comp p0) (hvt2.comp p0) (hvt3.comp p0)
                 (hvsScr.comp p0) (hvst1.comp p0) (Primrec.const 3) (Primrec.const 4)
                 (Primrec.nat_add.comp (Primrec.nat_add.comp (hvsPB.comp p0) (Primrec.nat_mul.comp r (hN.comp p0))) c)
                 (Primrec.nat_add.comp (Primrec.nat_add.comp (hvsPB.comp p0) (Primrec.nat_mul.comp (Primrec.succ.comp r) (hN.comp p0))) c)).to₂).to₂)))))

private lemma primrec_encIrrApexPrefix {α : Type*} [Primcodable α]
    {fa fvScr fmA : α → ℕ} {finner : α → List ℕ}
    (ha : Primrec fa) (hvScr : Primrec fvScr) (hmA : Primrec fmA) (hinner : Primrec finner) :
    Primrec (fun z => encIrrApexPrefix (fa z) (fvScr z) (fmA z) (finner z)) := by
  have hapDist := primrec_encConj.comp (Primrec.list_flatMap (Primrec.list_range.comp hmA)
    (Primrec.list_map
      (Primrec.list_range.comp (Primrec.nat_sub.comp (hmA.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)))
      (primrec_encNeg.comp (primrec_encList3 (Primrec.const 1)
        (Primrec.nat_add.comp (Primrec.const 1) (Primrec.snd.comp Primrec.fst))
        (Primrec.nat_add.comp (Primrec.const 1)
          (Primrec.nat_add.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)))).to₂).to₂)
  have hapClean := primrec_encConj.comp (Primrec.list_map (Primrec.list_range.comp hmA)
    (primrec_encVAvoidsColors (Primrec.succ.comp (ha.comp Primrec.fst))
      (Primrec.nat_add.comp (Primrec.const 1) Primrec.snd)).to₂)
  have hvsADef := primrec_encAllV.comp hvScr (primrec_encIff.comp
    (primrec_encList3 (Primrec.const 4) hvScr (Primrec.const 0))
    (primrec_encDisj.comp (Primrec.list_map (Primrec.list_range.comp hmA)
      (primrec_encList3 (Primrec.const 1) (hvScr.comp Primrec.fst)
        (Primrec.nat_add.comp (Primrec.const 1) Primrec.snd)).to₂)))
  exact primrec_encExVRange.comp (Primrec.pair (Primrec.const 1) (Primrec.pair hmA
    (primrec_encExVS.comp (Primrec.const 0)
      (primrec_encAnd.comp hapDist (primrec_encAnd.comp hapClean (primrec_encAnd.comp hvsADef hinner))))))

private lemma primrec_encIrrelevantSiteFormulaOf :
    Primrec (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      encIrrelevantSiteFormulaOf x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2) := by
  have ha : Primrec (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => x.1) := Primrec.fst
  have hkA : Primrec (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => x.2.1) := Primrec.fst.comp Primrec.snd
  have hq : Primrec (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hlam : Primrec (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hη : Primrec (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hμ : Primrec (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have hM : Primrec (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have hN := Primrec.nat_mul.comp (Primrec.const 8) (Primrec.nat_add.comp hq (Primrec.const 2))
  have hh := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) hN) (Primrec.const 16)
  have hwC := primrec_folioApexWallCoords.comp hh
  have hwE := primrec_folioApexWallEdges.comp hh
  have hper := primrec_folioApexWallPerimEdgeIdxs.comp hh
  have hnv := Primrec.list_length.comp hwC
  have hne := Primrec.list_length.comp hwE
  have hvWallB := Primrec.nat_add.comp (Primrec.const 1) hkA
  have hvSnB := Primrec.nat_add.comp hvWallB hnv
  have hvScr := Primrec.nat_add.comp (Primrec.nat_add.comp hvSnB hM) hη
  have hvsPartB := Primrec.nat_add.comp (Primrec.const 8) hne
  have hNN := Primrec.nat_mul.comp hN hN
  have hvsSnPB := Primrec.nat_add.comp hvsPartB hNN
  have hvsScr := Primrec.nat_add.comp hvsSnPB (Primrec.nat_add.comp hM hη)
  have hc0 := Primrec.nat_add.comp hvWallB ((primrec_folioApexWallCornerIdx ⟨0, by decide⟩).comp hh)
  have hc1 := Primrec.nat_add.comp hvWallB ((primrec_folioApexWallCornerIdx ⟨1, by decide⟩).comp hh)
  have hc2 := Primrec.nat_add.comp hvWallB ((primrec_folioApexWallCornerIdx ⟨2, by decide⟩).comp hh)
  have hc3 := Primrec.nat_add.comp hvWallB ((primrec_folioApexWallCornerIdx ⟨3, by decide⟩).comp hh)
  have hvIn := Primrec.nat_add.comp hvWallB (primrec_folioApexWallInnerIdx.comp hh)
  have hWD := primrec_encIrrWallDistinct hvWallB hnv
  have hWC := primrec_encIrrWallClean ha hvWallB hnv
  have hWP := primrec_encIrrWallPaths ha hvWallB hvScr hvsScr hnv hwE
  have hWPD := primrec_encIrrWallPathsDisj hvWallB hvScr hwE
  have hPerDef := primrec_encIrrPerDef hvScr hper
  have hCompInt := primrec_encIrrCompIntDef ha hvScr hvsScr hvIn
  have hCompDef := primrec_encIrrCompDef ha hvScr hvsScr hc0 hc1 hc2 hc3
  have hLinkedZ := primrec_encLinkedBag4Form hvScr (Primrec.succ.comp hvScr)
    (Primrec.nat_add.comp hvScr (Primrec.const 2)) (Primrec.nat_add.comp hvScr (Primrec.const 3))
    (Primrec.nat_add.comp hvScr (Primrec.const 4)) (Primrec.nat_add.comp hvScr (Primrec.const 5))
    hvsScr (Primrec.succ.comp hvsScr) (Primrec.nat_add.comp hvsScr (Primrec.const 2))
    (Primrec.nat_add.comp hvsScr (Primrec.const 3)) (Primrec.nat_add.comp hvsScr (Primrec.const 4))
    (Primrec.const 3) (Primrec.const 4) hc0 hc1 hc2 hc3
  have hMarks := primrec_encIrrMarksDef hvScr hvsScr
  have hDDef := primrec_encIrrDDef hvScr hvsScr
  have hBDef := primrec_encIrrBDef hvScr hvsScr
  have hPartCells := primrec_encIrrPartCells hN hvScr hvsPartB hvsScr
  have hp0 : Primrec (fun q : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => q.1) := Primrec.fst
  have hmA : Primrec (fun q : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => q.2) := Primrec.snd
  have hBlockDisj := primrec_encDisj.comp (Primrec.list_flatMap (Primrec.const (List.range 3))
    (Primrec.list_map (Primrec.const (List.range 3))
      (let q0 := Primrec.fst.comp Primrec.fst
       let x0 := hp0.comp q0
       primrec_encBlockStampBody (ha.comp x0) (hmA.comp q0) (hq.comp x0) (hlam.comp x0)
         (hη.comp x0) (hμ.comp x0) (hM.comp x0) (Primrec.snd.comp Primrec.fst) Primrec.snd
         (Primrec.const 1) (hvSnB.comp x0) (hvScr.comp x0) (Primrec.const 3) (Primrec.const 4)
         (Primrec.const 6) (Primrec.const 7) (hvsPartB.comp x0) (hvsSnPB.comp x0)
         (hvsScr.comp x0) (hne.comp x0)).to₂).to₂)
  have hCore := primrec_encAnd.comp (hWD.comp hp0)
    (primrec_encAnd.comp (hWC.comp hp0)
      (primrec_encAnd.comp (hWP.comp hp0)
        (primrec_encAnd.comp (hWPD.comp hp0)
          (primrec_encAnd.comp (hPerDef.comp hp0)
            (primrec_encAnd.comp (hCompInt.comp hp0)
              (primrec_encAnd.comp (hCompDef.comp hp0)
                (primrec_encAnd.comp (hLinkedZ.comp hp0)
                  (primrec_encAnd.comp (hMarks.comp hp0)
                    (primrec_encAnd.comp (hDDef.comp hp0)
                      (primrec_encAnd.comp (hBDef.comp hp0)
                        (primrec_encAnd.comp (hPartCells.comp hp0) hBlockDisj)))))))))))
  have hPerApex := (primrec_encIrrApexPrefix (ha.comp hp0) (hvScr.comp hp0) hmA
    (primrec_encExVRange.comp (Primrec.pair (hvWallB.comp hp0) (Primrec.pair (hnv.comp hp0)
      (primrec_encExVS.comp (Primrec.const 1) (primrec_encExVS.comp (Primrec.const 2)
        (primrec_encExVS.comp (Primrec.const 3) (primrec_encExVS.comp (Primrec.const 4)
          (primrec_encExVS.comp (Primrec.const 5) (primrec_encExVS.comp (Primrec.const 6)
            (primrec_encExVS.comp (Primrec.const 7)
              (primrec_encExVSRange.comp (Primrec.pair (Primrec.const 8) (Primrec.pair (hne.comp hp0)
                (primrec_encExESRange.comp (Primrec.pair (Primrec.const 0) (Primrec.pair (hne.comp hp0)
                  (primrec_encExVSRange.comp (Primrec.pair (hvsPartB.comp hp0)
                    (Primrec.pair (hNN.comp hp0) hCore)))))))))))))))))))).to₂
  exact primrec_encAnd.comp (primrec_encVAvoidsColors (Primrec.succ.comp ha) (Primrec.const 0))
    (primrec_encDisj.comp (Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp hkA)) hPerApex))

private lemma primrec_encApexGridDynFormula :
    Primrec (fun x : ℕ × ℕ => encApexGridDynFormula x.1 x.2) := by
  have hp : Primrec (fun x : ℕ × ℕ => x.1) := Primrec.fst
  have ha : Primrec (fun x : ℕ × ℕ => x.2) := Primrec.snd
  have hpp := Primrec.nat_mul.comp hp hp
  have hN := Primrec.succ.comp hpp
  have hc1 := primrec_encConj.comp (Primrec.list_map (Primrec.list_range.comp hN)
    (primrec_encVConnected Primrec.snd (hN.comp Primrec.fst)).to₂)
  have hc2 := primrec_encConj.comp (Primrec.list_flatMap (Primrec.list_range.comp hN)
    (Primrec.list_map (Primrec.list_range.comp (ha.comp Primrec.fst))
      (primrec_encNeg.comp (primrec_encExV.comp (Primrec.const 1)
        (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) (Primrec.const 1) (Primrec.snd.comp Primrec.fst))
          (primrec_encList3 (Primrec.const 6) Primrec.snd (Primrec.const 1))))).to₂).to₂)
  have hc3 := primrec_encConj.comp (Primrec.list_flatMap (Primrec.list_range.comp hN)
    (Primrec.list_map (Primrec.list_range.comp (Primrec.nat_sub.comp (hN.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)))
      (primrec_encNeg.comp (primrec_encExV.comp (Primrec.const 1)
        (primrec_encAnd.comp (primrec_encList3 (Primrec.const 4) (Primrec.const 1) (Primrec.snd.comp Primrec.fst))
          (primrec_encList3 (Primrec.const 4) (Primrec.const 1)
            (Primrec.nat_add.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd))))).to₂).to₂)
  have hc4 := primrec_encConj.comp (Primrec.list_flatMap (Primrec.list_range.comp hp)
    (Primrec.list_map (Primrec.list_range.comp (Primrec.nat_sub.comp (hp.comp Primrec.fst) (Primrec.const 1)))
      (let p0 := hp.comp (Primrec.fst.comp Primrec.fst)
       let rp := Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) p0
       primrec_encVJoin (Primrec.nat_add.comp rp Primrec.snd) (Primrec.succ.comp (Primrec.nat_add.comp rp Primrec.snd))).to₂).to₂)
  have hc5 := primrec_encConj.comp (Primrec.list_flatMap (Primrec.list_range.comp (Primrec.nat_sub.comp hp (Primrec.const 1)))
    (Primrec.list_map (Primrec.list_range.comp (hp.comp Primrec.fst))
      (let p0 := hp.comp (Primrec.fst.comp Primrec.fst)
       let r := Primrec.snd.comp Primrec.fst
       primrec_encVJoin (Primrec.nat_add.comp (Primrec.nat_mul.comp r p0) Primrec.snd)
         (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.succ.comp r) p0) Primrec.snd)).to₂).to₂)
  have hc6 := primrec_encConj.comp (Primrec.list_map (Primrec.list_range.comp hpp)
    (primrec_encVJoin Primrec.snd (hpp.comp Primrec.fst)).to₂)
  exact primrec_encAnd.comp (primrec_encList3 (Primrec.const 6) ha (Primrec.const 0))
    (primrec_encExVSRange.comp (Primrec.pair (Primrec.const 0) (Primrec.pair hN
      (primrec_encAnd.comp hc1 (primrec_encAnd.comp hc2 (primrec_encAnd.comp hc3
        (primrec_encAnd.comp hc4 (primrec_encAnd.comp hc5 hc6))))))))

private lemma encOr_eq {c : ℕ} (φ ψ : Dyn.MSO2Formula c) :
    (orForm φ ψ).encode = encOr φ.encode ψ.encode := rfl

private lemma computable_folioApexParams :
    Computable (fun x : ℕ × ℕ × ℕ =>
      (x.2.1, ((x.1 * x.1 + 1).choose 2, (folioApexQ x.1 x.2.1 x.2.2,
        (FlpszInstance.flpszLambda GraphMinor.GM22.hBound (folioApexDeltaStar x.2.1 x.2.2) (folioApexT x.1 x.2.1),
          (FlpszInstance.flpszEta GraphMinor.GM22.hBound (folioApexDeltaStar x.2.1 x.2.2) (folioApexT x.1 x.2.1),
            (FlpszInstance.flpszMu (folioApexDeltaStar x.2.1 x.2.2) (folioApexT x.1 x.2.1),
              3 * (folioApexDeltaStar x.2.1 x.2.2 + folioApexT x.1 x.2.1)))))))) := by
  have h1 : Computable (fun x : ℕ × ℕ × ℕ => x.1) := Computable.fst
  have h2 : Computable (fun x : ℕ × ℕ × ℕ => x.2.1) := Computable.fst.comp Computable.snd
  have h3 : Computable (fun x : ℕ × ℕ × ℕ => x.2.2) := Computable.snd.comp Computable.snd
  have hadd {f g : ℕ × ℕ × ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
      Computable (fun x => f x + g x) := Primrec.nat_add.to_comp.comp hf hg
  have hsub {f g : ℕ × ℕ × ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
      Computable (fun x => f x - g x) := Primrec.nat_sub.to_comp.comp hf hg
  have hmul {f g : ℕ × ℕ × ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
      Computable (fun x => f x * g x) := Primrec.nat_mul.to_comp.comp hf hg
  have hpow {f g : ℕ × ℕ × ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
      Computable (fun x => f x ^ g x) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
  have hmax {f g : ℕ × ℕ × ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
      Computable (fun x => max (f x) (g x)) := by
    have heq : (fun x => max (f x) (g x)) = fun x => f x + (g x - f x) := by funext x; wr_omega
    rw [heq]; exact hadd hf (hsub hg hf)
  have hdiv2 : Computable (fun n : ℕ => n / 2) :=
    Primrec.nat_div.to_comp.comp Computable.id (Computable.const 2)
  have hchoose2 : Computable (fun n : ℕ => n.choose 2) := by
    have heq : (fun n : ℕ => n.choose 2) = fun n => n * (n - 1) / 2 := by
      funext n; exact Nat.choose_two_right n
    rw [heq]
    exact hdiv2.comp (Primrec.nat_mul.to_comp.comp Computable.id
      (Primrec.nat_sub.to_comp.comp Computable.id (Computable.const 1)))
  have hD0 : Computable (fun x : ℕ × ℕ × ℕ => folioApexD0 x.2.1 x.2.2) :=
    hmul (Computable.const 8) (hpow (hadd (hadd h2 h3) (Computable.const 1)) (Computable.const 2))
  have hDelta : Computable (fun x : ℕ × ℕ × ℕ => folioApexDeltaStar x.2.1 x.2.2) := hadd hD0 h2
  have hT : Computable (fun x : ℕ × ℕ × ℕ => folioApexT x.1 x.2.1) :=
    hmax (Computable.const 1) (hadd h2 (hchoose2.comp (hadd (hmul h1 h1) (Computable.const 1))))
  have hR : Computable (fun x : ℕ × ℕ × ℕ =>
      FlpszInstance.flpszR GraphMinor.GM22.hBound (folioApexDeltaStar x.2.1 x.2.2) (folioApexT x.1 x.2.1)) :=
    hadd (GraphMinor.GM22.hBound_computable.comp (hmul (Computable.const 2) (hadd hDelta hT))) (Computable.const 1)
  have hEta : Computable (fun x : ℕ × ℕ × ℕ =>
      FlpszInstance.flpszEta GraphMinor.GM22.hBound (folioApexDeltaStar x.2.1 x.2.2) (folioApexT x.1 x.2.1)) :=
    hmul (Computable.const 48) (hadd hR (Computable.const 2))
  have hLam : Computable (fun x : ℕ × ℕ × ℕ =>
      FlpszInstance.flpszLambda GraphMinor.GM22.hBound (folioApexDeltaStar x.2.1 x.2.2) (folioApexT x.1 x.2.1)) :=
    hmax (hmul (Computable.const 50) (hadd hR (Computable.const 5))) (hadd (hmul (Computable.const 2) hEta) (Computable.const 3))
  have hMu : Computable (fun x : ℕ × ℕ × ℕ =>
      FlpszInstance.flpszMu (folioApexDeltaStar x.2.1 x.2.2) (folioApexT x.1 x.2.1)) :=
    hadd (hmul (hpow (Computable.const 2) (hmul (Computable.const 13) (hpow hDelta (Computable.const 2)))) hT)
      (Computable.const 1)
  have hQ : Computable (fun x : ℕ × ℕ × ℕ => folioApexQ x.1 x.2.1 x.2.2) :=
    hmul hLam (hadd
      (hmul (hmul (hpow (hadd hT hDelta) (hmul (Computable.const 33) (hadd (hpow hT (Computable.const 2)) (hmul hT hDelta))))
        (hpow hEta (hmul (Computable.const 33) hEta))) (hmul (Computable.const 2) hMu)) hMu)
  have hkApex : Computable (fun x : ℕ × ℕ × ℕ => (x.1 * x.1 + 1).choose 2) :=
    hchoose2.comp (hadd (hmul h1 h1) (Computable.const 1))
  have hMsnap : Computable (fun x : ℕ × ℕ × ℕ => 3 * (folioApexDeltaStar x.2.1 x.2.2 + folioApexT x.1 x.2.1)) :=
    hmul (Computable.const 3) (hadd hDelta hT)
  exact Computable.pair h2 (Computable.pair hkApex (Computable.pair hQ
    (Computable.pair hLam (Computable.pair hEta (Computable.pair hMu hMsnap)))))

/-- **Computability of the apex-or-folio step's dynamic MSO₂ query encoding:**
`(p, a, d) ↦ (folioApexFormula p a d).encode` is computable. -/
public theorem computable_folioApexFormula_encode :
    Computable (fun x : ℕ × ℕ × ℕ => (folioApexFormula x.1 x.2.1 x.2.2).encode) := by
  have h1 : Computable (fun x : ℕ × ℕ × ℕ => x.1) := Computable.fst
  have h2 : Computable (fun x : ℕ × ℕ × ℕ => x.2.1) := Computable.fst.comp Computable.snd
  have hApexEnc := primrec_encApexGridDynFormula.to_comp.comp (Computable.pair h1 h2)
  have hIrrEnc := primrec_encIrrelevantSiteFormulaOf.to_comp.comp computable_folioApexParams
  have hOr := primrec_encOr.to_comp.comp hApexEnc hIrrEnc
  refine hOr.of_eq fun ⟨p, a, d⟩ => ?_
  dsimp only
  rw [folioApexFormula, encOr_eq, encApexGridDynFormula_eq]
  congr 1
  unfold irrelevantSiteFormula
  exact (encIrrelevantSiteFormulaOf_eq a ((p * p + 1).choose 2) (folioApexQ p a d)
    (FlpszInstance.flpszLambda GraphMinor.GM22.hBound (folioApexDeltaStar a d) (folioApexT p a))
    (FlpszInstance.flpszEta GraphMinor.GM22.hBound (folioApexDeltaStar a d) (folioApexT p a))
    (FlpszInstance.flpszMu (folioApexDeltaStar a d) (folioApexT p a))
    (3 * (folioApexDeltaStar a d + folioApexT p a))).symm

/-! ## Section 4: Direct `List ℕ` encoder and `Computable` proof for `apexGridBagFormula` -/

private def bNeg (a : List ℕ) : List ℕ := 8 :: a
private def bAnd (a b : List ℕ) : List ℕ := 9 :: (a ++ b)
private def bExV (a : List ℕ) : List ℕ := 10 :: a
private def bExE (a : List ℕ) : List ℕ := 11 :: a
private def bExVS (a : List ℕ) : List ℕ := 12 :: a
private def bOr (a b : List ℕ) : List ℕ := bNeg (bAnd (bNeg a) (bNeg b))
private def bImp (a b : List ℕ) : List ℕ := bOr (bNeg a) b
private def bAllV (a : List ℕ) : List ℕ := bNeg (bExV (bNeg a))
private def bAllVS (a : List ℕ) : List ℕ := bNeg (bExVS (bNeg a))

private def bConj : List (List ℕ) → List ℕ
  | [] => [8, 7]
  | a :: tl => bAnd a (bConj tl)

private lemma bConj_eq {lv le nv ne nV nE : ℕ} (fs : List (Mso.Formula lv le nv ne nV nE)) :
    bConj (fs.map Mso.Formula.encodeBody) = (Mso.Formula.conj fs).encodeBody := by
  induction fs with
  | nil => rfl
  | cons φ tl ih => simp [bConj, bAnd, Mso.Formula.conj, Mso.Formula.encodeBody, ih]

private def bVSubset (X Y : ℕ) : List ℕ := bAllV (bImp [5, 0, X] [5, 0, Y])
private def bVDisjoint (X Y : ℕ) : List ℕ := bAllV (bNeg (bAnd [5, 0, X] [5, 0, Y]))
private def bAdj (x y : ℕ) : List ℕ := bAnd (bNeg [0, x, y]) (bExE (bAnd [2, x, 0] [2, y, 0]))

private def bVConnected (X : ℕ) : List ℕ :=
  bAnd (bExV [5, 0, X])
    (bAllVS (bImp
      (bAnd (bVSubset 0 (X + 1))
        (bAnd (bExV [5, 0, 0]) (bExV (bAnd [5, 0, X + 1] (bNeg [5, 0, 0])))))
      (bExV (bExV (bAnd [5, 1, 0]
        (bAnd (bAnd [5, 0, X + 1] (bNeg [5, 0, 0])) (bAdj 1 0)))))))

private def encApexGridBagFormula (p : ℕ) : List ℕ :=
  let N := p * p + 1
  let c1 := bConj ((List.range N).map fun i =>
    bAnd (bVConnected i) (bAllV (bImp [5, 0, i] (bNeg [3, 1, 0]))))
  let c2 := bConj ((List.range N).flatMap fun i =>
    (List.range N).filterMap fun j =>
      if i < j then some (bVDisjoint i j) else none)
  let c3 := bConj ((apexGrid p).edges.filterMap fun e =>
    if e.1 < N ∧ e.2 < N then
      some (bExV (bExV (bAnd [5, 1, e.1] (bAnd [5, 0, e.2] (bAdj 1 0)))))
    else none)
  [2, 1, 0, 0, N, 0] ++ bAnd c1 (bAnd c2 c3)

private lemma encApexGridBagFormula_eq (p : ℕ) :
    encApexGridBagFormula p = (apexGridBagFormula p).encode := by
  unfold encApexGridBagFormula apexGridBagFormula Mso.Formula.encode
  dsimp only
  congr 1
  simp only [Mso.Formula.encodeBody, bAnd, ← bConj_eq, List.map_map, List.map_flatMap, List.map_filterMap,
    Function.comp_def]
  have hfin : (List.finRange (p * p + 1)).map Fin.val = List.range (p * p + 1) := by
    apply List.ext_getElem (by simp); intro i _ _; simp
  have hvc : ∀ i : Fin (p * p + 1), (Mso.Formula.vConnected (lv := 2) (le := 1) (nv := 0) (ne := 0) (nE := 0) i).encodeBody =
      bVConnected i.1 := fun i => by
    simp only [Mso.Formula.vConnected, Mso.Formula.vNonempty, Mso.Formula.vSubset,
      Mso.Formula.allVS, Mso.Formula.allV, Mso.Formula.imp, Mso.Formula.or, Mso.Formula.adj,
      Mso.Formula.encodeBody, bVConnected, bVSubset, bAllVS, bAllV, bImp, bOr, bAdj,
      bAnd, bNeg, bExV, bExE, bExVS, Fin.val_zero, Fin.val_one, Fin.val_succ]
  have hc1 : List.map (fun i => 9 :: (bVConnected i ++ bAllV (bImp [5, 0, i] (bNeg [3, 1, 0]))))
        (List.range (p * p + 1)) =
      List.map (fun i : Fin (p * p + 1) =>
        9 :: ((Mso.Formula.vConnected (lv := 2) (le := 1) (nv := 0) (ne := 0) (nE := 0) i).encodeBody ++
          ((Mso.Formula.vMem (lv := 2) (le := 1) (nv := 1) (ne := 0) (nV := p * p + 1) (nE := 0) 0 i).imp
            (Mso.Formula.vLab ⟨1, by decide⟩ 0).neg).allV.encodeBody))
        (List.finRange (p * p + 1)) := by
    rw [← map_finRange_eq_range]
    congr 1
  have hc2 :
      (List.flatMap (fun i => List.filterMap (fun j => if i < j then some (bVDisjoint i j) else none)
          (List.range (p * p + 1))) (List.range (p * p + 1))) =
      (List.flatMap (fun a : Fin (p * p + 1) =>
        List.filterMap (fun x : Fin (p * p + 1) =>
          Option.map (Mso.Formula.encodeBody (lv := 2) (le := 1) (nv := 0) (ne := 0) (nV := p * p + 1) (nE := 0))
            (if a.1 < x.1 then some (Mso.Formula.vDisjoint a x) else none))
          (List.finRange (p * p + 1))) (List.finRange (p * p + 1))) := by
    rw [← hfin, List.flatMap_map]
    congr 1; funext a
    rw [List.filterMap_map]
    congr 1; funext x
    simp only [Function.comp_apply]
    split_ifs <;> rfl
  have hc3 :
      (List.filterMap (fun e => if e.1 < p * p + 1 ∧ e.2 < p * p + 1 then
          some (bExV (bExV (9 :: ([5, 1, e.1] ++ 9 :: ([5, 0, e.2] ++ bAdj 1 0))))) else none)
          (apexGrid p).edges) =
      (List.filterMap (fun x =>
        Option.map (Mso.Formula.encodeBody (lv := 2) (le := 1) (nv := 0) (ne := 0) (nV := p * p + 1) (nE := 0))
          (if h : x.1 < p * p + 1 ∧ x.2 < p * p + 1 then
            some ((Mso.Formula.vMem 1 ⟨x.1, h.1⟩).and
              ((Mso.Formula.vMem 0 ⟨x.2, h.2⟩).and (Mso.Formula.adj 1 0))).exV.exV
          else none)) (apexGrid p).edges) := by
    congr 1; funext x; split_ifs <;> rfl
  rw [hc1, hc2, hc3]

private lemma primrec_grid_edges : Primrec (fun p : ℕ => (grid p p).edges) := by
  have hhoriz : Primrec (fun p : ℕ =>
      (List.range p).flatMap fun r => (List.range (p - 1)).map fun c => (r * p + c, r * p + c + 1)) := by
    refine Primrec.list_flatMap Primrec.list_range ?_
    exact (Primrec.list_map
      (Primrec.list_range.comp (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)))
      (let rp := Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.fst)
       Primrec.pair (Primrec.nat_add.comp rp Primrec.snd) (Primrec.succ.comp (Primrec.nat_add.comp rp Primrec.snd))).to₂).to₂
  have hvert : Primrec (fun p : ℕ =>
      (List.range (p - 1)).flatMap fun r => (List.range p).map fun c => (r * p + c, (r + 1) * p + c)) := by
    refine Primrec.list_flatMap (Primrec.list_range.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1))) ?_
    exact (Primrec.list_map (Primrec.list_range.comp Primrec.fst)
      (let p0 := Primrec.fst.comp Primrec.fst
       let r := Primrec.snd.comp Primrec.fst
       Primrec.pair (Primrec.nat_add.comp (Primrec.nat_mul.comp r p0) Primrec.snd)
         (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.succ.comp r) p0) Primrec.snd)).to₂).to₂
  exact Primrec.list_append.comp hhoriz hvert

private lemma primrec_apexGrid_edges : Primrec (fun p : ℕ => (apexGrid p).edges) :=
  Primrec.list_append.comp primrec_grid_edges
    (Primrec.list_map (Primrec.list_range.comp (Primrec.nat_mul.comp Primrec.id Primrec.id))
      (Primrec.pair Primrec.snd (Primrec.nat_mul.comp Primrec.fst Primrec.fst)).to₂)

private lemma primrec_bConj : Primrec bConj := by
  refine (Primrec.list_foldr Primrec.id (Primrec.const [8, 7])
    (Primrec.list_cons.comp (Primrec.const 9)
      (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))).to₂).of_eq fun ls => ?_
  induction ls with
  | nil => rfl
  | cons a tl ih =>
    dsimp only [id_eq] at ih ⊢
    simp [bConj, bAnd, ih]

/-- **Computability of the apex-or-folio step's static `BagQuery` formula encoding:**
`p ↦ (apexGridBagFormula p).encode` is computable. -/
public theorem computable_apexGridBagFormula_encode :
    Computable (fun p : ℕ => (apexGridBagFormula p).encode) := by
  have hbNeg : ∀ {α : Type} [Primcodable α] {f : α → List ℕ}, Primrec f → Primrec (fun x => bNeg (f x)) :=
    fun hf => Primrec.list_cons.comp (Primrec.const 8) hf
  have hbAnd : ∀ {α : Type} [Primcodable α] {f g : α → List ℕ}, Primrec f → Primrec g →
      Primrec (fun x => bAnd (f x) (g x)) :=
    fun hf hg => Primrec.list_cons.comp (Primrec.const 9) (Primrec.list_append.comp hf hg)
  have hbExV : ∀ {α : Type} [Primcodable α] {f : α → List ℕ}, Primrec f → Primrec (fun x => bExV (f x)) :=
    fun hf => Primrec.list_cons.comp (Primrec.const 10) hf
  have hbExVS : ∀ {α : Type} [Primcodable α] {f : α → List ℕ}, Primrec f → Primrec (fun x => bExVS (f x)) :=
    fun hf => Primrec.list_cons.comp (Primrec.const 12) hf
  have hbImp : ∀ {α : Type} [Primcodable α] {f g : α → List ℕ}, Primrec f → Primrec g →
      Primrec (fun x => bImp (f x) (g x)) :=
    fun hf hg => hbNeg (hbAnd (hbNeg (hbNeg hf)) (hbNeg hg))
  have hbAllV : ∀ {α : Type} [Primcodable α] {f : α → List ℕ}, Primrec f → Primrec (fun x => bAllV (f x)) :=
    fun hf => hbNeg (hbExV (hbNeg hf))
  have hbAllVS : ∀ {α : Type} [Primcodable α] {f : α → List ℕ}, Primrec f → Primrec (fun x => bAllVS (f x)) :=
    fun hf => hbNeg (hbExVS (hbNeg hf))
  have hbVC : Primrec bVConnected := by
    have hX1 := Primrec.succ.comp Primrec.id
    exact hbAnd (hbExV (primrec_encList3 (Primrec.const 5) (Primrec.const 0) Primrec.id))
      (hbAllVS (hbImp
        (hbAnd (hbAllV (hbImp (Primrec.const [5, 0, 0]) (primrec_encList3 (Primrec.const 5) (Primrec.const 0) hX1)))
          (hbAnd (Primrec.const (bExV [5, 0, 0]))
            (hbExV (hbAnd (primrec_encList3 (Primrec.const 5) (Primrec.const 0) hX1) (Primrec.const (bNeg [5, 0, 0]))))))
        (hbExV (hbExV (hbAnd (Primrec.const [5, 1, 0])
          (hbAnd (hbAnd (primrec_encList3 (Primrec.const 5) (Primrec.const 0) hX1) (Primrec.const (bNeg [5, 0, 0])))
            (Primrec.const (bAdj 1 0))))))))
  have hN : Primrec (fun p : ℕ => p * p + 1) := Primrec.succ.comp (Primrec.nat_mul.comp Primrec.id Primrec.id)
  have hc1 := primrec_bConj.comp (Primrec.list_map (Primrec.list_range.comp hN)
    (hbAnd (hbVC.comp Primrec.snd)
      (hbAllV (hbImp (primrec_encList3 (Primrec.const 5) (Primrec.const 0) Primrec.snd)
        (Primrec.const (bNeg [3, 1, 0]))))).to₂)
  have hc2 := primrec_bConj.comp (Primrec.list_flatMap (Primrec.list_range.comp hN)
    (Primrec.listFilterMap (Primrec.list_range.comp (hN.comp Primrec.fst))
      (Primrec.ite (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (Primrec.option_some.comp (hbAllV (hbNeg (hbAnd
          (primrec_encList3 (Primrec.const 5) (Primrec.const 0) (Primrec.snd.comp Primrec.fst))
          (primrec_encList3 (Primrec.const 5) (Primrec.const 0) Primrec.snd)))))
        (Primrec.const none)).to₂).to₂)
  have hc3 := primrec_bConj.comp (Primrec.listFilterMap primrec_apexGrid_edges
    (Primrec.ite
      (PrimrecPred.and (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) (hN.comp Primrec.fst))
        (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.snd) (hN.comp Primrec.fst)))
      (Primrec.option_some.comp (hbExV (hbExV (hbAnd
        (primrec_encList3 (Primrec.const 5) (Primrec.const 1) (Primrec.fst.comp Primrec.snd))
        (hbAnd (primrec_encList3 (Primrec.const 5) (Primrec.const 0) (Primrec.snd.comp Primrec.snd))
          (Primrec.const (bAdj 1 0)))))))
      (Primrec.const none)).to₂)
  have hhdr : Primrec (fun p : ℕ => [2, 1, 0, 0, p * p + 1, 0]) :=
    Primrec.list_cons.comp (Primrec.const 2) (Primrec.list_cons.comp (Primrec.const 1)
      (Primrec.list_cons.comp (Primrec.const 0) (Primrec.list_cons.comp (Primrec.const 0)
        (Primrec.list_cons.comp hN (Primrec.const [0])))))
  have hall : Primrec encApexGridBagFormula :=
    Primrec.list_append.comp hhdr (hbAnd hc1 (hbAnd hc2 hc3))
  exact hall.to_comp.of_eq fun p => encApexGridBagFormula_eq p

/-! ## Section 5: Compiled `Nat.Partrec.Code`s and verified module `folioApexParamEmitMod` -/

/-- Decode a single `ℕ` into `(p, a, d)` via nested `Nat.unpair`:
`p = x.unpair.1`, `a = x.unpair.2.unpair.1`, `d = x.unpair.2.unpair.2`. -/
def decodeTriple (x : ℕ) : ℕ × ℕ × ℕ :=
  (x.unpair.1, x.unpair.2.unpair.1, x.unpair.2.unpair.2)

/-- Encode `(p, a, d)` into a single `ℕ` matching `decodeTriple`. -/
def encodeTriple (p a d : ℕ) : ℕ :=
  Nat.pair p (Nat.pair a d)

@[simp] lemma decodeTriple_encodeTriple (p a d : ℕ) :
    decodeTriple (encodeTriple p a d) = (p, a, d) := by
  simp [decodeTriple, encodeTriple]

lemma primrec_decodeTriple : Primrec decodeTriple :=
  Primrec.pair (Primrec.fst.comp Primrec.unpair)
    (Primrec.pair (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))

lemma primrec_encodeTriple : Primrec (fun t : ℕ × ℕ × ℕ => encodeTriple t.1 t.2.1 t.2.2) :=
  (Primrec₂.unpaired'.1 (Nat.Primrec.pair Nat.Primrec.left Nat.Primrec.right)).comp Primrec.fst
    ((Primrec₂.unpaired'.1 (Nat.Primrec.pair Nat.Primrec.left Nat.Primrec.right)).comp
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

/-- `folioApexWidth` as a `ℕ → ℕ` function on `encodeTriple p a d`. -/
def folioApexWidthFn (x : ℕ) : ℕ :=
  let t := decodeTriple x
  folioApexWidth t.1 t.2.1 t.2.2

/-- `(folioApexFormula p a d).encode` as a `ℕ → List ℕ` function on `encodeTriple p a d`. -/
def folioApexDynCodeFn (x : ℕ) : List ℕ :=
  let t := decodeTriple x
  (folioApexFormula t.1 t.2.1 t.2.2).encode

/-- `(apexGridBagFormula p).encode` as a `ℕ → List ℕ` function on `p`. -/
def folioApexBagCodeFn (p : ℕ) : List ℕ :=
  (apexGridBagFormula p).encode

theorem computable_folioApexWidthFn : Computable folioApexWidthFn :=
  computable_folioApexWidth.comp primrec_decodeTriple.to_comp

theorem computable_folioApexDynCodeFn : Computable folioApexDynCodeFn :=
  computable_folioApexFormula_encode.comp primrec_decodeTriple.to_comp

theorem computable_folioApexBagCodeFn : Computable folioApexBagCodeFn :=
  computable_apexGridBagFormula_encode

theorem exists_total_code {f : ℕ → ℕ} (hf : Computable f) :
    ∃ c : Nat.Partrec.Code, ∀ x, c.eval x = Part.some (f x) := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hf.partrec)
  exact ⟨c, fun x => congrFun hc x⟩

/-- Compiled `Nat.Partrec.Code` for `folioApexWidthFn`. -/
noncomputable def folioApexWidthCode : Nat.Partrec.Code :=
  Classical.choose (exists_total_code computable_folioApexWidthFn)

theorem folioApexWidthCode_eval (x : ℕ) : folioApexWidthCode.eval x = Part.some (folioApexWidthFn x) :=
  Classical.choose_spec (exists_total_code computable_folioApexWidthFn) x

/-- Compiled `Nat.Partrec.Code` for `(folioApexDynCodeFn x).length`. -/
noncomputable def folioApexDynLenCode : Nat.Partrec.Code :=
  Classical.choose (exists_total_code (Primrec.list_length.to_comp.comp computable_folioApexDynCodeFn))

theorem folioApexDynLenCode_eval (x : ℕ) : folioApexDynLenCode.eval x = Part.some (folioApexDynCodeFn x).length :=
  Classical.choose_spec (exists_total_code (Primrec.list_length.to_comp.comp computable_folioApexDynCodeFn)) x

theorem computable_folioApexDynWordFn :
    Computable (fun z : ℕ => (folioApexDynCodeFn z.unpair.1).getD z.unpair.2 0) :=
  (Primrec.list_getD 0).to_comp.comp
    (computable_folioApexDynCodeFn.comp (Primrec.fst.comp Primrec.unpair).to_comp)
    (Primrec.snd.comp Primrec.unpair).to_comp

/-- Compiled `Nat.Partrec.Code` for `(folioApexDynCodeFn x).getD i 0` on `Nat.pair x i`. -/
noncomputable def folioApexDynWordCode : Nat.Partrec.Code :=
  Classical.choose (exists_total_code computable_folioApexDynWordFn)

theorem folioApexDynWordCode_eval (z : ℕ) :
    folioApexDynWordCode.eval z = Part.some ((folioApexDynCodeFn z.unpair.1).getD z.unpair.2 0) :=
  Classical.choose_spec (exists_total_code computable_folioApexDynWordFn) z

/-- Compiled `Nat.Partrec.Code` for `(folioApexBagCodeFn p).length`. -/
noncomputable def folioApexBagLenCode : Nat.Partrec.Code :=
  Classical.choose (exists_total_code (Primrec.list_length.to_comp.comp computable_folioApexBagCodeFn))

theorem folioApexBagLenCode_eval (p : ℕ) : folioApexBagLenCode.eval p = Part.some (folioApexBagCodeFn p).length :=
  Classical.choose_spec (exists_total_code (Primrec.list_length.to_comp.comp computable_folioApexBagCodeFn)) p

theorem computable_folioApexBagWordFn :
    Computable (fun z : ℕ => (folioApexBagCodeFn z.unpair.1).getD z.unpair.2 0) :=
  (Primrec.list_getD 0).to_comp.comp
    (computable_folioApexBagCodeFn.comp (Primrec.fst.comp Primrec.unpair).to_comp)
    (Primrec.snd.comp Primrec.unpair).to_comp

/-- Compiled `Nat.Partrec.Code` for `(folioApexBagCodeFn p).getD i 0` on `Nat.pair p i`. -/
noncomputable def folioApexBagWordCode : Nat.Partrec.Code :=
  Classical.choose (exists_total_code computable_folioApexBagWordFn)

theorem folioApexBagWordCode_eval (z : ℕ) :
    folioApexBagWordCode.eval z = Part.some ((folioApexBagCodeFn z.unpair.1).getD z.unpair.2 0) :=
  Classical.choose_spec (exists_total_code computable_folioApexBagWordFn) z

/-- Minimum cap required to evaluate `folioApexWidthCode` at `(p, a, d)`. -/
noncomputable def folioApexWidthMinCap (p a d : ℕ) : ℕ :=
  codeCap folioApexWidthCode
    (fun n => ⟨folioApexWidthFn n, by rw [folioApexWidthCode_eval]; exact Part.mem_some _⟩)
    (encodeTriple p a d)

/-- Minimum cap required to emit `(folioApexFormula p a d).encode`. -/
noncomputable def folioApexDynListMinCap (p a d : ℕ) : ℕ :=
  prListCap folioApexDynLenCode folioApexDynWordCode folioApexDynLenCode_eval folioApexDynWordCode_eval (encodeTriple p a d)

/-- Minimum cap required to emit `(apexGridBagFormula p).encode`. -/
noncomputable def folioApexBagListMinCap (p : ℕ) : ℕ :=
  prListCap folioApexBagLenCode folioApexBagWordCode folioApexBagLenCode_eval folioApexBagWordCode_eval p

theorem computable_folioApexWidthMinCap :
    Computable (fun t : ℕ × ℕ × ℕ => folioApexWidthMinCap t.1 t.2.1 t.2.2) :=
  (computable_codeCap folioApexWidthCode
    (fun n => ⟨folioApexWidthFn n, by rw [folioApexWidthCode_eval]; exact Part.mem_some _⟩)).comp
    primrec_encodeTriple.to_comp

theorem computable_folioApexDynListMinCap :
    Computable (fun t : ℕ × ℕ × ℕ => folioApexDynListMinCap t.1 t.2.1 t.2.2) :=
  (computable_prListCap folioApexDynLenCode folioApexDynWordCode computable_folioApexDynCodeFn
    folioApexDynLenCode_eval folioApexDynWordCode_eval).comp primrec_encodeTriple.to_comp

theorem computable_folioApexBagListMinCap : Computable folioApexBagListMinCap :=
  computable_prListCap folioApexBagLenCode folioApexBagWordCode computable_folioApexBagCodeFn
    folioApexBagLenCode_eval folioApexBagWordCode_eval

/-- Self-contained deterministic `Module String` bundling the universal `Nat.Partrec.Code`
evaluator (`partrecCoreMod`) with `wramPair` and the five constant-bytecode loaders for the
apex-or-folio step's parameters and MSO₂ query formulas. -/
noncomputable def folioApexParamEmitMod : Module String :=
  ⟨partrecCoreMod.procs ++
    [ ("folioApexWramPair",        fun _ => wramPair)
    , ("folioApexLoadWidthCode",   fun _ => partrecEmitConstProc (compileCode folioApexWidthCode))
    , ("folioApexLoadDynLenCode",  fun _ => partrecEmitConstProc (compileCode folioApexDynLenCode))
    , ("folioApexLoadDynWordCode", fun _ => partrecEmitConstProc (compileCode folioApexDynWordCode))
    , ("folioApexLoadBagLenCode",  fun _ => partrecEmitConstProc (compileCode folioApexBagLenCode))
    , ("folioApexLoadBagWordCode", fun _ => partrecEmitConstProc (compileCode folioApexBagWordCode)) ]⟩

public theorem folioApexParamEmitMod_noRand : folioApexParamEmitMod.NoRand := by
  intro q hq idx
  rcases List.mem_append.mp hq with hq | hq
  · exact partrecCoreMod_noRand q hq idx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · unfold wramPair; wram_no_rand
    · exact partrecEmitConstProc_noRand _
    · exact partrecEmitConstProc_noRand _
    · exact partrecEmitConstProc_noRand _
    · exact partrecEmitConstProc_noRand _
    · exact partrecEmitConstProc_noRand _

public theorem folioApexParamEmitMod_names_eq :
    folioApexParamEmitMod.names =
      partrecCoreMod.names ++
        ["folioApexWramPair", "folioApexLoadWidthCode", "folioApexLoadDynLenCode",
         "folioApexLoadDynWordCode", "folioApexLoadBagLenCode", "folioApexLoadBagWordCode"] := by
  simp [folioApexParamEmitMod, Module.names]

public theorem folioApexParamEmitMod_names_nodup : folioApexParamEmitMod.names.Nodup := by
  rw [folioApexParamEmitMod_names_eq]
  simp only [partrecCoreMod, Module.names, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  fast_names_nodup

/-- Full verified specifications for all procedures of `folioApexParamEmitMod`. -/
public theorem folioApexParamEmitMod_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    (hP : folioApexParamEmitMod.Placed prog idx) :
    Meets w prog (idx "folioApexWramPair") (wramPairSpec w) ∧
    Meets w prog (idx "folioApexLoadWidthCode")
      ((partrecEmitConstSpec w (compileCode folioApexWidthCode)).withCost fun _ _ => 6 * (compileCode folioApexWidthCode).length + 10) ∧
    Meets w prog (idx "folioApexLoadDynLenCode")
      ((partrecEmitConstSpec w (compileCode folioApexDynLenCode)).withCost fun _ _ => 6 * (compileCode folioApexDynLenCode).length + 10) ∧
    Meets w prog (idx "folioApexLoadDynWordCode")
      ((partrecEmitConstSpec w (compileCode folioApexDynWordCode)).withCost fun _ _ => 6 * (compileCode folioApexDynWordCode).length + 10) ∧
    Meets w prog (idx "folioApexLoadBagLenCode")
      ((partrecEmitConstSpec w (compileCode folioApexBagLenCode)).withCost fun _ _ => 6 * (compileCode folioApexBagLenCode).length + 10) ∧
    Meets w prog (idx "folioApexLoadBagWordCode")
      ((partrecEmitConstSpec w (compileCode folioApexBagWordCode)).withCost fun _ _ => 6 * (compileCode folioApexBagWordCode).length + 10) ∧
    Meets w prog (idx "prRunDoubling")
      ((prRunDoublingSpec w folioApexWidthCode folioApexWidthCode_eval).withCost fun x _ =>
        prDoublingCost (codeCap folioApexWidthCode (fun n => ⟨folioApexWidthFn n, by rw [folioApexWidthCode_eval]; exact Part.mem_some _⟩) x.1)) ∧
    Meets w prog (idx "prRunDoubling")
      ((prRunDoublingSpec w folioApexDynLenCode folioApexDynLenCode_eval).withCost fun x _ =>
        prDoublingCost (codeCap folioApexDynLenCode (fun n => ⟨(folioApexDynCodeFn n).length, by rw [folioApexDynLenCode_eval]; exact Part.mem_some _⟩) x.1)) ∧
    Meets w prog (idx "prRunDoubling")
      ((prRunDoublingSpec w folioApexDynWordCode folioApexDynWordCode_eval).withCost fun x _ =>
        prDoublingCost (codeCap folioApexDynWordCode (fun z => ⟨(folioApexDynCodeFn z.unpair.1).getD z.unpair.2 0, by rw [folioApexDynWordCode_eval]; exact Part.mem_some _⟩) x.1)) ∧
    Meets w prog (idx "prRunDoubling")
      ((prRunDoublingSpec w folioApexBagLenCode folioApexBagLenCode_eval).withCost fun x _ =>
        prDoublingCost (codeCap folioApexBagLenCode (fun n => ⟨(folioApexBagCodeFn n).length, by rw [folioApexBagLenCode_eval]; exact Part.mem_some _⟩) x.1)) ∧
    Meets w prog (idx "prRunDoubling")
      ((prRunDoublingSpec w folioApexBagWordCode folioApexBagWordCode_eval).withCost fun x _ =>
        prDoublingCost (codeCap folioApexBagWordCode (fun z => ⟨(folioApexBagCodeFn z.unpair.1).getD z.unpair.2 0, by rw [folioApexBagWordCode_eval]; exact Part.mem_some _⟩) x.1)) := by
  have hCorePlaced : partrecCoreMod.Placed prog idx := fun n b hm =>
    hP n b (List.mem_append_left _ hm)
  have hCore := partrecCoreMod_meets (w := w) hCorePlaced
  have hPair := wramPair_meets (w := w) (hP "folioApexWramPair" (fun _ => wramPair) (List.mem_append_right _ (by simp)))
  have hLoad : ∀ name L, (name, fun (_ : String → ℕ) => partrecEmitConstProc L) ∈
      ([ ("folioApexWramPair",        fun _ => wramPair)
       , ("folioApexLoadWidthCode",   fun _ => partrecEmitConstProc (compileCode folioApexWidthCode))
       , ("folioApexLoadDynLenCode",  fun _ => partrecEmitConstProc (compileCode folioApexDynLenCode))
       , ("folioApexLoadDynWordCode", fun _ => partrecEmitConstProc (compileCode folioApexDynWordCode))
       , ("folioApexLoadBagLenCode",  fun _ => partrecEmitConstProc (compileCode folioApexBagLenCode))
       , ("folioApexLoadBagWordCode", fun _ => partrecEmitConstProc (compileCode folioApexBagWordCode)) ] :
        List (String × ((String → ℕ) → Stmt))) →
      Meets w prog (idx name) ((partrecEmitConstSpec w L).withCost fun _ _ => 6 * L.length + 10) := fun name L hmem =>
    partrecEmitConstProc_meets (hp := hP name _ (List.mem_append_right _ hmem))
  have hDbl := hCore.2.2.2.2.2.2
  exact ⟨hPair,
    hLoad _ _ (by simp), hLoad _ _ (by simp), hLoad _ _ (by simp),
    hLoad _ _ (by simp), hLoad _ _ (by simp),
    hDbl folioApexWidthCode folioApexWidthCode_eval,
    hDbl folioApexDynLenCode folioApexDynLenCode_eval,
    hDbl folioApexDynWordCode folioApexDynWordCode_eval,
    hDbl folioApexBagLenCode folioApexBagLenCode_eval,
    hDbl folioApexBagWordCode folioApexBagWordCode_eval⟩

end FolioApexComputable

end

end MinorDecomp
