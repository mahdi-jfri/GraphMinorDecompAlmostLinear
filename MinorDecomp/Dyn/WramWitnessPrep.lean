module

public import MinorDecomp.Dyn.WramWitnessRow

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic

/-!
# Verified Witness Automaton Local Prep & Pure Fold Bridges (`witPrepLocal`)

Provides the flat context/scratch layout (`witCtxList`, `witEvalScrWords`), the pure witness-row
fold correspondences (`applyWitUpdates_born_eq`, `applyWitUpdates_child1_eq`,
`applyWitUpdates_child2_eq`), and the verified deterministic Word-RAM local-colouring preparation
procedures `witFillConst` and `witPrepLocal`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Mso

/-! ## Section 1: Context, Scratch Layout, and Pure Witness-Row Correspondences -/

section WitEvalMath

/-- Flat Word-RAM context for `witEval`:
`[ℓ, n, numColors, Q, qInit, P, 3^(ℓ+1), 2^numColors] ++ vcol[0..n) ++ encodeWitDelta A`. -/
def witCtxList (ℓ n numColors : ℕ) (vcol : ℕ → Fin (2 ^ numColors))
    (A : Mso.DTA (Fin (treeAlphabetSize ℓ (2 ^ numColors) 1) × (Fin 1 → Bool))) : List ℕ :=
  [ℓ, n, numColors, A.numStates, A.init.1, localColCount ℓ, 3 ^ (ℓ + 1), 2 ^ numColors] ++
  ((List.range n).map fun v => (vcol v).1) ++
  encodeWitDelta A

/-- Scratch word count required by `witEval` (`8 * B + B^2 + 4` with `B = ℓ + 1`). -/
def witEvalScrWords (ℓ : ℕ) : ℕ :=
  8 * (ℓ + 1) + (ℓ + 1) * (ℓ + 1) + 4

lemma witEvalScrWords_pos (ℓ : ℕ) : 1 ≤ witEvalScrWords ℓ := by
  unfold witEvalScrWords; wr_omega

/-- Family wrapper adapting `hornerWitnessAutomatonOf ℓ₀ numColors vcol A` to `tdAutEvalSpec`. -/
noncomputable def witAutFamily (ℓ₀ numColors : ℕ) (vcol : ℕ → Fin (2 ^ numColors))
    (A : Mso.DTA (Fin (treeAlphabetSize ℓ₀ (2 ^ numColors) 1) × (Fin 1 → Bool))) :
    ∀ _ell : ℕ, DetTDAutomaton _ell (WitnessStateOf ℓ₀ A.numStates) :=
  fun _ =>
    let H := hornerWitnessAutomatonOf ℓ₀ numColors vcol A
    { accept := H.accept, init := H.init, trans := H.trans }

/-- State representation family for `tdAutEvalSpec`. -/
def witStateRepFamily (ℓ₀ n Q : ℕ) :
    ∀ _ell : ℕ, Finset ℕ → WitnessStateOf ℓ₀ Q → List ℕ → Prop :=
  fun _ => witStateRep ℓ₀ n Q

/-- Context predicate for `tdAutEvalSpec`. -/
def witCtxOk (ℓ₀ n numColors : ℕ) (vcol : ℕ → Fin (2 ^ numColors))
    (A : Mso.DTA (Fin (treeAlphabetSize ℓ₀ (2 ^ numColors) 1) × (Fin 1 → Bool))) :
    ∀ _ell : ℕ, List ℕ → Prop :=
  fun ell ctx => ell = ℓ₀ ∧ ctx = witCtxList ℓ₀ n numColors vcol A

/-- Extra precondition for `witEval` inside `tdAutEvalSpec` (pure scalar bounds, no pointer bounds). -/
def witExtraPre (ℓ₀ n numColors : ℕ)
    (A : Mso.DTA (Fin (treeAlphabetSize ℓ₀ (2 ^ numColors) 1) × (Fin 1 → Bool)))
    (ws : ℕ) (d : TDAutEvalIn (WitnessStateOf ℓ₀ A.numStates)) : Prop :=
  d.S = localColCount ℓ₀ * (1 + A.numStates) ∧
  d.scrWords = witEvalScrWords ℓ₀ ∧
  (∀ v ∈ d.HB.verts, v < n) ∧
  n + d.S + treeAlphabetSize ℓ₀ (2 ^ numColors) 1 * 2 * A.numStates * A.numStates +
    witEvalScrWords ℓ₀ + 64 < 2 ^ ws

lemma optMin_lt {n : ℕ} {x y : Option ℕ}
    (hx : ∀ a, x = some a → a < n) (hy : ∀ b, y = some b → b < n) :
    ∀ a, optMin x y = some a → a < n := by
  intro a ha
  cases x with
  | none => rw [optMin_none_left] at ha; exact hy a ha
  | some b1 =>
    cases y with
    | none => simp [optMin] at ha; subst ha; exact hx b1 rfl
    | some b2 =>
      simp [optMin] at ha; subst ha
      have h1 := hx b1 rfl; have h2 := hy b2 rfl; wr_omega

lemma witnessInitOf_wit_lt {ℓ numColors n : ℕ} {vcol : ℕ → Fin (2 ^ numColors)}
    (A : Mso.DTA (Fin (treeAlphabetSize ℓ (2 ^ numColors) 1) × (Fin 1 → Bool)))
    {BG : BoundariedGraph} (hV : ∀ v ∈ BG.verts, v < n) :
    ∀ π t a, (witnessInitOf ℓ numColors vcol A BG).wit π t = some a → a < n := by
  intro π t a ha
  unfold witnessInitOf at ha
  refine optMinList_lt _ ?_ a ha
  intro x hx
  rw [List.mem_map] at hx
  rcases hx with ⟨v, hv, rfl⟩
  intro b hb
  split_ifs at hb
  have hvb : v = b := Option.some.inj hb
  subst hvb
  exact hV v (Finset.mem_sdiff.mp ((Finset.mem_sort _).mp hv)).1

lemma optMin_none_right (x : Option ℕ) : optMin x none = x := by
  cases x <;> rfl

lemma optMinList_append (xs ys : List (Option ℕ)) :
    optMinList (xs ++ ys) = optMin (optMinList xs) (optMinList ys) := by
  induction xs with
  | nil => simp [optMinList, optMin]
  | cons x xs ih => simp [optMinList, ih, optMin_assoc]

lemma witnessTransOrderedOf_wit_lt {ℓ numColors n : ℕ} {vcol : ℕ → Fin (2 ^ numColors)}
    (A : Mso.DTA (Fin (treeAlphabetSize ℓ (2 ^ numColors) 1) × (Fin 1 → Bool)))
    {B_bag X Y₁ Y₂ : Finset ℕ} {J : Finset (Sym2 ℕ)}
    {q₁ : WitnessStateOf ℓ A.numStates} {q₂opt : Option (WitnessStateOf ℓ A.numStates)}
    (hB : ∀ v ∈ B_bag, v < n)
    (hq₁ : ∀ π t a, q₁.wit π t = some a → a < n)
    (hq₂ : ∀ q₂, q₂opt = some q₂ → ∀ π t a, q₂.wit π t = some a → a < n) :
    ∀ π t a, (witnessTransOrderedOf ℓ numColors vcol A B_bag X Y₁ Y₂ J q₁ q₂opt).wit π t = some a → a < n := by
  intro π t a ha
  unfold witnessTransOrderedOf at ha
  have hborn_lt : ∀ (qR : Fin A.numStates), ∀ b, optMinList (((B_bag \ X).sort (· ≤ ·)).map fun v =>
      if A.delta (codeBag (k := ℓ) (lv := 2 ^ numColors) (le := 1)
          (bagStateLocal ℓ B_bag X (extendLocalCol ℓ B_bag X π)), fun _ => false)
          (runChainMark A v (localAttachCodes ℓ numColors vcol B_bag X J (extendLocalCol ℓ B_bag X π)))
          qR = t
      then some v else none) = some b → b < n := by
    intro qR
    refine optMinList_lt _ fun x hx => ?_
    rw [List.mem_map] at hx
    rcases hx with ⟨v, hv, rfl⟩
    intro c hc
    split_ifs at hc
    have hvc : v = c := Option.some.inj hc
    subst hvc
    exact hB v (Finset.mem_sdiff.mp ((Finset.mem_sort _).mp hv)).1
  cases q₂opt with
  | none =>
    dsimp only at ha
    rw [optMinList_append, optMinList_append] at ha
    refine optMin_lt (optMin_lt (hborn_lt _) ?_) (by simp [optMinList]) a ha
    refine optMinList_lt _ fun x hx => ?_
    rw [List.mem_map] at hx
    rcases hx with ⟨s₁, _, rfl⟩
    intro c hc; split_ifs at hc
    exact hq₁ _ _ _ hc
  | some q₂ =>
    dsimp only at ha
    rw [optMinList_append, optMinList_append] at ha
    refine optMin_lt (optMin_lt (hborn_lt _) ?_) ?_ a ha
    · refine optMinList_lt _ fun x hx => ?_
      rw [List.mem_map] at hx
      rcases hx with ⟨s₁, _, rfl⟩
      intro c hc; split_ifs at hc
      exact hq₁ _ _ _ hc
    · refine optMinList_lt _ fun x hx => ?_
      rw [List.mem_map] at hx
      rcases hx with ⟨s₂, _, rfl⟩
      intro c hc; split_ifs at hc
      exact hq₂ q₂ rfl _ _ _ hc

/-- Pure correspondence: `bornUpdList` matches the born-vertex `optMinList` for any `qR0 : Fin Q`. -/
lemma applyWitUpdates_born_eq {ℓ numColors n : ℕ} {vcol : ℕ → Fin (2 ^ numColors)}
    (A : Mso.DTA (Fin (treeAlphabetSize ℓ (2 ^ numColors) 1) × (Fin 1 → Bool)))
    (B_bag X : Finset ℕ) (J : Finset (Sym2 ℕ)) (colMap : ℕ → Fin (ℓ + 1))
    (qR0 : Fin A.numStates) (hB : ∀ v ∈ B_bag, v < n) :
    let born := (B_bag \ X).sort (· ≤ ·)
    let items := localAttachCodes ℓ numColors vcol B_bag X J colMap
    let codes := items.map fun p => p.2.1
    let bagCode := codeBag (k := ℓ) (lv := 2 ^ numColors) (le := 1) (bagStateLocal ℓ B_bag X colMap)
    let row := applyWitUpdates (List.replicate A.numStates n)
      (bornUpdList born codes (encodeWitDelta A) A.numStates A.init.1 bagCode.1 qR0.1 born.length)
    ∀ s : Fin A.numStates,
      row[s.1]'(by rw [applyWitUpdates_length, List.length_replicate]; exact s.2) =
        encodeOptWit n (optMinList (born.map fun v =>
          if A.delta (bagCode, fun _ => false) (runChainMark A v items) qR0 = s
          then some v else none)) := by
  intro born items codes bagCode row s
  have hs_len : s.1 < (List.replicate A.numStates n).length := by simp [s.2]
  rw [applyWitUpdates_getElem _ _ hs_len, List.getElem_replicate]
  let upds : List (ℕ × Option ℕ) := (List.range born.length).map fun j =>
    let v := born.getD j 0
    ((A.delta (bagCode, fun _ => false) (runChainMark A v items) qR0).1, some v)
  have hflat : upds.filterMap (fun u => u.2.map fun c => (u.1, c)) =
      bornUpdList born codes (encodeWitDelta A) A.numStates A.init.1 bagCode.1 qR0.1 born.length := by
    unfold upds bornUpdList
    rw [List.filterMap_map]
    have hfm : ∀ (l : List ℕ) (f : ℕ → ℕ × ℕ), (l.filterMap fun x => some (f x)) = l.map f := by
      intro l f; induction l with | nil => rfl | cons _ _ ih => simp [ih]
    have hmap_eq : (List.range born.length).filterMap
        ((fun u : ℕ × Option ℕ => u.2.map fun c => (u.1, c)) ∘
          fun j => ((A.delta (bagCode, fun _ => false) (runChainMark A (born.getD j 0) items) qR0).1, some (born.getD j 0))) =
        (List.range born.length).map fun j =>
          ((A.delta (bagCode, fun _ => false) (runChainMark A (born.getD j 0) items) qR0).1, born.getD j 0) :=
      hfm (List.range born.length) _
    rw [hmap_eq]
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    have hj_lt : j < born.length := by rw [List.length_map, List.length_range] at hj2; exact hj2
    simp only [List.getElem_map, List.getElem_range]
    congr 1
    have huniq := localAttachCodes_unique_born ℓ numColors vcol B_bag X J colMap hj_lt
    have hchain := witChainModel_eq_runChainMark A items (born[j]'hj_lt) j huniq 0 (Nat.zero_le _)
    rw [List.drop_zero] at hchain
    have hgetv : born.getD j 0 = born[j]'hj_lt := List.getD_eq_getElem born 0 hj_lt
    rw [hgetv, hchain]
    have hidx : dtaDeltaIdx A.numStates bagCode.1 0 (runChainMark A (born[j]'hj_lt) items).1 qR0.1 <
        (encodeWitDelta A).length := by
      rw [encodeWitDelta_length]; exact dtaDeltaIdx_lt bagCode.2 (by wr_omega) (runChainMark A _ items).2 qR0.2
    rw [List.getD_eq_getElem _ 0 hidx]
    exact (encodeWitDelta_getElem A bagCode false (runChainMark A (born[j]'hj_lt) items) qR0).symm
  have hupds_lt : ∀ u ∈ upds, ∀ a, u.2 = some a → a < n := by
    intro u hu a ha
    rw [List.mem_map] at hu
    rcases hu with ⟨j, hj, rfl⟩
    have hj_lt : j < born.length := List.mem_range.mp hj
    have ha_eq : born.getD j 0 = a := Option.some.inj ha
    rw [← ha_eq, List.getD_eq_getElem born 0 hj_lt]
    exact hB _ (Finset.mem_sdiff.mp ((Finset.mem_sort _).mp (List.getElem_mem hj_lt))).1
  have hfold := foldl_min_eq_encodeOptWit_optMinList n s.1 none (fun _ h => by cases h) upds hupds_lt
  dsimp only at hfold
  rw [hflat, optMin_none_left] at hfold
  change List.foldl (fun acc u => if u.1 = s.1 then min acc u.2 else acc) n
      (bornUpdList born codes (encodeWitDelta A) A.numStates A.init.1 bagCode.1 qR0.1 born.length) = _ at hfold
  rw [hfold]
  congr 2
  unfold upds
  rw [List.map_map]
  apply List.ext_getElem (by simp)
  intro j hj1 hj2
  have hj_lt : j < born.length := by simpa using hj2
  simp only [List.getElem_map, List.getElem_range, Function.comp_apply, List.getD_eq_getElem born 0 hj_lt]
  have hiff : (A.delta (bagCode, fun _ => false) (runChainMark A (born[j]'hj_lt) items) qR0).1 = s.1 ↔
      A.delta (bagCode, fun _ => false) (runChainMark A (born[j]'hj_lt) items) qR0 = s :=
    ⟨Fin.ext, congrArg Fin.val⟩
  by_cases h : A.delta (bagCode, fun _ => false) (runChainMark A (born[j]'hj_lt) items) qR0 = s
  · simp [h, hiff.mpr h]
  · simp [h, show (A.delta (bagCode, fun _ => false) (runChainMark A (born[j]'hj_lt) items) qR0).1 ≠ s.1 from
      fun he => h (Fin.ext he)]

/-- Pure correspondence for `witUpdateChild1` (`arity = 1` or `2`). -/
lemma applyWitUpdates_child1_eq {ℓ numColors n : ℕ} {vcol : ℕ → Fin (2 ^ numColors)}
    (A : Mso.DTA (Fin (treeAlphabetSize ℓ (2 ^ numColors) 1) × (Fin 1 → Bool)))
    (arity : ℕ) (_har : arity = 1 ∨ arity = 2)
    (B_bag X : Finset ℕ) (J : Finset (Sym2 ℕ)) (colMap : ℕ → Fin (ℓ + 1))
    (qB2 : Fin A.numStates) (witC1Fn : Fin A.numStates → Option ℕ)
    (hc1_lt : ∀ s a, witC1Fn s = some a → a < n)
    (initFn : Fin A.numStates → Option ℕ) (hinit_lt : ∀ s a, initFn s = some a → a < n) :
    let items := localAttachCodes ℓ numColors vcol B_bag X J colMap
    let bagCode := codeBag (k := ℓ) (lv := 2 ^ numColors) (le := 1) (bagStateLocal ℓ B_bag X colMap)
    let qL0 := runChain A (items.map fun p => (p.2, fun _ => false))
    let witC1 := (List.finRange A.numStates).map fun s => encodeOptWit n (witC1Fn s)
    let initRow := (List.finRange A.numStates).map fun s => encodeOptWit n (initFn s)
    let row := applyWitUpdates initRow
      (child1UpdList arity witC1 (encodeWitDelta A) A.numStates (3 ^ (ℓ + 1)) bagCode.1 qL0.1 qB2.1 n A.numStates)
    ∀ s : Fin A.numStates,
      row[s.1]'(by rw [applyWitUpdates_length, List.length_map, List.length_finRange]; exact s.2) =
        encodeOptWit n (optMin (initFn s) (optMinList ((List.finRange A.numStates).map fun s₁ =>
          let qR1 := if arity = 1 then s₁
            else A.delta (codeGlue ℓ (2 ^ numColors) 1, fun _ => false) s₁ qB2
          if A.delta (bagCode, fun _ => false) qL0 qR1 = s then witC1Fn s₁ else none))) := by
  intro items bagCode qL0 witC1 initRow row s
  have hs_len : s.1 < initRow.length := by simp [initRow, s.2]
  rw [applyWitUpdates_getElem _ _ hs_len]
  have hinit_s : initRow[s.1]'hs_len = encodeOptWit n (initFn s) := by simp [initRow]
  rw [hinit_s]
  let tgtOf : Fin A.numStates → Fin A.numStates := fun s₁ =>
    let qR1 := if arity = 1 then s₁
      else A.delta (codeGlue ℓ (2 ^ numColors) 1, fun _ => false) s₁ qB2
    A.delta (bagCode, fun _ => false) qL0 qR1
  let upds : List (ℕ × Option ℕ) := (List.finRange A.numStates).map fun s₁ => ((tgtOf s₁).1, witC1Fn s₁)
  have hflat : upds.filterMap (fun u => u.2.map fun c => (u.1, c)) =
      child1UpdList arity witC1 (encodeWitDelta A) A.numStates (3 ^ (ℓ + 1)) bagCode.1 qL0.1 qB2.1 n A.numStates := by
    unfold upds child1UpdList
    rw [List.filterMap_map]
    have hfm_eq : ∀ (k : ℕ) (hk : k ≤ A.numStates),
        ((List.finRange A.numStates).take k).filterMap (fun s₁ => (witC1Fn s₁).map fun c => ((tgtOf s₁).1, c)) =
        (List.range k).filterMap (fun s1 =>
          let cand := witC1.getD s1 n
          if cand < n then
            let qR1 := if arity = 1 then s1 else (encodeWitDelta A).getD (dtaDeltaIdx A.numStates (3 ^ (ℓ + 1)) 0 s1 qB2.1) 0
            let tgt := (encodeWitDelta A).getD (dtaDeltaIdx A.numStates bagCode.1 0 qL0.1 qR1) 0
            some (tgt, cand)
          else none) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk_lt : k < A.numStates := by wr_omega
        have htk : (List.finRange A.numStates).take (k + 1) =
            (List.finRange A.numStates).take k ++ [⟨k, hk_lt⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp [hk_lt])]; simp
        rw [htk, List.filterMap_append, List.range_succ, List.filterMap_append, ih (by wr_omega)]
        congr 1
        simp only [List.filterMap_cons, List.filterMap_nil]
        have hget : witC1.getD k n = encodeOptWit n (witC1Fn ⟨k, hk_lt⟩) := by
          rw [List.getD_eq_getElem witC1 n (by simp [witC1, hk_lt])]; simp [witC1]
        rw [hget]
        cases hw : witC1Fn ⟨k, hk_lt⟩ with
        | none => simp [encodeOptWit]
        | some c =>
          have hc : c < n := hc1_lt ⟨k, hk_lt⟩ c hw
          simp only [Option.map_some, encodeOptWit, hc, ↓reduceIte, List.cons.injEq, and_true, Prod.mk.injEq]
          dsimp only [tgtOf]
          by_cases h1 : arity = 1
          · simp only [h1, ↓reduceIte]
            have hidx : dtaDeltaIdx A.numStates bagCode.1 0 qL0.1 k < (encodeWitDelta A).length := by
              rw [encodeWitDelta_length]; exact dtaDeltaIdx_lt bagCode.2 (by wr_omega) qL0.2 hk_lt
            rw [List.getD_eq_getElem _ 0 hidx]
            exact (encodeWitDelta_getElem A bagCode false qL0 ⟨k, hk_lt⟩).symm
          · simp only [h1, ↓reduceIte]
            wr_set cm := codeGlue ℓ (2 ^ numColors) 1
            have hcm_val : cm.1 = 3 ^ (ℓ + 1) := rfl
            have hidx1 : dtaDeltaIdx A.numStates (3 ^ (ℓ + 1)) 0 k qB2.1 < (encodeWitDelta A).length := by
              rw [encodeWitDelta_length, ← hcm_val]; exact dtaDeltaIdx_lt cm.2 (by wr_omega) hk_lt qB2.2
            rw [List.getD_eq_getElem _ 0 hidx1]
            have hqR1 : (encodeWitDelta A)[dtaDeltaIdx A.numStates (3 ^ (ℓ + 1)) 0 k qB2.1]'hidx1 =
                (A.delta (cm, fun _ => false) ⟨k, hk_lt⟩ qB2).1 := by
              simpa [hcm_val] using encodeWitDelta_getElem A cm false ⟨k, hk_lt⟩ qB2
            wr_set qR1' := A.delta (cm, fun _ => false) ⟨k, hk_lt⟩ qB2
            have hidx2 : dtaDeltaIdx A.numStates bagCode.1 0 qL0.1 qR1'.1 < (encodeWitDelta A).length := by
              rw [encodeWitDelta_length]; exact dtaDeltaIdx_lt bagCode.2 (by wr_omega) qL0.2 qR1'.2
            rw [hqR1, List.getD_eq_getElem _ 0 hidx2]
            exact (encodeWitDelta_getElem A bagCode false qL0 qR1').symm
    have hfull := hfm_eq A.numStates le_rfl
    rwa [List.take_of_length_le (by simp)] at hfull
  have hupds_lt : ∀ u ∈ upds, ∀ a, u.2 = some a → a < n := by
    intro u hu a ha
    rw [List.mem_map] at hu; rcases hu with ⟨s₁, _, rfl⟩
    exact hc1_lt s₁ a ha
  have hfold := foldl_min_eq_encodeOptWit_optMinList n s.1 (initFn s) (hinit_lt s) upds hupds_lt
  dsimp only at hfold
  rw [hflat] at hfold
  rw [hfold]
  congr 3
  unfold upds
  rw [List.map_map]
  apply List.map_congr_left
  intro s₁ _
  dsimp only [Function.comp_apply, tgtOf]
  by_cases h : A.delta (bagCode, fun _ => false) qL0
      (if arity = 1 then s₁ else A.delta (codeGlue ℓ (2 ^ numColors) 1, fun _ => false) s₁ qB2) = s
  · simp [h]
  · have hne : (A.delta (bagCode, fun _ => false) qL0
        (if arity = 1 then s₁ else A.delta (codeGlue ℓ (2 ^ numColors) 1, fun _ => false) s₁ qB2)).1 ≠ s.1 :=
      fun he => h (Fin.ext he)
    simp [h, hne]

/-- Pure correspondence for `witUpdateChild2` (`arity = 2`). -/
lemma applyWitUpdates_child2_eq {ℓ numColors n : ℕ} {vcol : ℕ → Fin (2 ^ numColors)}
    (A : Mso.DTA (Fin (treeAlphabetSize ℓ (2 ^ numColors) 1) × (Fin 1 → Bool)))
    (B_bag X : Finset ℕ) (J : Finset (Sym2 ℕ)) (colMap : ℕ → Fin (ℓ + 1))
    (qB1 : Fin A.numStates) (witC2Fn : Fin A.numStates → Option ℕ)
    (hc2_lt : ∀ s a, witC2Fn s = some a → a < n)
    (initFn : Fin A.numStates → Option ℕ) (hinit_lt : ∀ s a, initFn s = some a → a < n) :
    let items := localAttachCodes ℓ numColors vcol B_bag X J colMap
    let bagCode := codeBag (k := ℓ) (lv := 2 ^ numColors) (le := 1) (bagStateLocal ℓ B_bag X colMap)
    let qL0 := runChain A (items.map fun p => (p.2, fun _ => false))
    let witC2 := (List.finRange A.numStates).map fun s => encodeOptWit n (witC2Fn s)
    let initRow := (List.finRange A.numStates).map fun s => encodeOptWit n (initFn s)
    let row := applyWitUpdates initRow
      (child2UpdList witC2 (encodeWitDelta A) A.numStates (3 ^ (ℓ + 1)) bagCode.1 qL0.1 qB1.1 n A.numStates)
    ∀ s : Fin A.numStates,
      row[s.1]'(by rw [applyWitUpdates_length, List.length_map, List.length_finRange]; exact s.2) =
        encodeOptWit n (optMin (initFn s) (optMinList ((List.finRange A.numStates).map fun s₂ =>
          let qR2 := A.delta (codeGlue ℓ (2 ^ numColors) 1, fun _ => false) qB1 s₂
          if A.delta (bagCode, fun _ => false) qL0 qR2 = s then witC2Fn s₂ else none))) := by
  intro items bagCode qL0 witC2 initRow row s
  have hs_len : s.1 < initRow.length := by simp [initRow, s.2]
  rw [applyWitUpdates_getElem _ _ hs_len]
  have hinit_s : initRow[s.1]'hs_len = encodeOptWit n (initFn s) := by simp [initRow]
  rw [hinit_s]
  let tgtOf : Fin A.numStates → Fin A.numStates := fun s₂ =>
    A.delta (bagCode, fun _ => false) qL0
      (A.delta (codeGlue ℓ (2 ^ numColors) 1, fun _ => false) qB1 s₂)
  let upds : List (ℕ × Option ℕ) := (List.finRange A.numStates).map fun s₂ => ((tgtOf s₂).1, witC2Fn s₂)
  have hflat : upds.filterMap (fun u => u.2.map fun c => (u.1, c)) =
      child2UpdList witC2 (encodeWitDelta A) A.numStates (3 ^ (ℓ + 1)) bagCode.1 qL0.1 qB1.1 n A.numStates := by
    unfold upds child2UpdList
    rw [List.filterMap_map]
    have hfm_eq : ∀ (k : ℕ) (hk : k ≤ A.numStates),
        ((List.finRange A.numStates).take k).filterMap (fun s₂ => (witC2Fn s₂).map fun c => ((tgtOf s₂).1, c)) =
        (List.range k).filterMap (fun s2 =>
          let cand := witC2.getD s2 n
          if cand < n then
            let qR2 := (encodeWitDelta A).getD (dtaDeltaIdx A.numStates (3 ^ (ℓ + 1)) 0 qB1.1 s2) 0
            let tgt := (encodeWitDelta A).getD (dtaDeltaIdx A.numStates bagCode.1 0 qL0.1 qR2) 0
            some (tgt, cand)
          else none) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk_lt : k < A.numStates := by wr_omega
        have htk : (List.finRange A.numStates).take (k + 1) =
            (List.finRange A.numStates).take k ++ [⟨k, hk_lt⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp [hk_lt])]; simp
        rw [htk, List.filterMap_append, List.range_succ, List.filterMap_append, ih (by wr_omega)]
        congr 1
        simp only [List.filterMap_cons, List.filterMap_nil]
        have hget : witC2.getD k n = encodeOptWit n (witC2Fn ⟨k, hk_lt⟩) := by
          rw [List.getD_eq_getElem witC2 n (by simp [witC2, hk_lt])]; simp [witC2]
        rw [hget]
        cases hw : witC2Fn ⟨k, hk_lt⟩ with
        | none => simp [encodeOptWit]
        | some c =>
          have hc : c < n := hc2_lt ⟨k, hk_lt⟩ c hw
          simp only [Option.map_some, encodeOptWit, hc, ↓reduceIte, List.cons.injEq, and_true, Prod.mk.injEq]
          dsimp only [tgtOf]
          wr_set cm := codeGlue ℓ (2 ^ numColors) 1
          have hcm_val : cm.1 = 3 ^ (ℓ + 1) := rfl
          have hidx1 : dtaDeltaIdx A.numStates (3 ^ (ℓ + 1)) 0 qB1.1 k < (encodeWitDelta A).length := by
            rw [encodeWitDelta_length, ← hcm_val]; exact dtaDeltaIdx_lt cm.2 (by wr_omega) qB1.2 hk_lt
          rw [List.getD_eq_getElem _ 0 hidx1]
          have hqR2 : (encodeWitDelta A)[dtaDeltaIdx A.numStates (3 ^ (ℓ + 1)) 0 qB1.1 k]'hidx1 =
              (A.delta (cm, fun _ => false) qB1 ⟨k, hk_lt⟩).1 := by
            simpa [hcm_val] using encodeWitDelta_getElem A cm false qB1 ⟨k, hk_lt⟩
          wr_set qR2' := A.delta (cm, fun _ => false) qB1 ⟨k, hk_lt⟩
          have hidx2 : dtaDeltaIdx A.numStates bagCode.1 0 qL0.1 qR2'.1 < (encodeWitDelta A).length := by
            rw [encodeWitDelta_length]; exact dtaDeltaIdx_lt bagCode.2 (by wr_omega) qL0.2 qR2'.2
          rw [hqR2, List.getD_eq_getElem _ 0 hidx2]
          exact (encodeWitDelta_getElem A bagCode false qL0 qR2').symm
    have hfull := hfm_eq A.numStates le_rfl
    rwa [List.take_of_length_le (by simp)] at hfull
  have hupds_lt : ∀ u ∈ upds, ∀ a, u.2 = some a → a < n := by
    intro u hu a ha
    rw [List.mem_map] at hu; rcases hu with ⟨s₂, _, rfl⟩
    exact hc2_lt s₂ a ha
  have hfold := foldl_min_eq_encodeOptWit_optMinList n s.1 (initFn s) (hinit_lt s) upds hupds_lt
  dsimp only at hfold
  rw [hflat] at hfold
  rw [hfold]
  congr 3
  unfold upds
  rw [List.map_map]
  apply List.map_congr_left
  intro s₂ _
  dsimp only [Function.comp_apply, tgtOf]
  by_cases h : A.delta (bagCode, fun _ => false) qL0
      (A.delta (codeGlue ℓ (2 ^ numColors) 1, fun _ => false) qB1 s₂) = s
  · simp [h]
  · have hne : (A.delta (bagCode, fun _ => false) qL0
        (A.delta (codeGlue ℓ (2 ^ numColors) 1, fun _ => false) qB1 s₂)).1 ≠ s.1 :=
      fun he => h (Fin.ext he)
    simp [h, hne]

/-- Flat row slice of `encodeWitState`: the `idx`-th witness row equals the `Q`-list for
`π = hornerDecodeLocalCol ℓ idx`. -/
lemma encodeWitState_witRow {ℓ n Q : ℕ} (q : WitnessStateOf ℓ Q) {idx : ℕ} (hidx : idx < localColCount ℓ) :
    let wFlat := (hornerLocalCols ℓ).flatMap fun π => (List.finRange Q).map fun s => encodeOptWit n (q.wit π s)
    flatRow wFlat Q idx = (List.finRange Q).map fun s => encodeOptWit n (q.wit (hornerDecodeLocalCol ℓ idx) s) := by
  intro wFlat
  have hflat_len : ∀ (L : List (LocalCol ℓ)),
      (L.flatMap fun π => (List.finRange Q).map fun s => encodeOptWit n (q.wit π s)).length = L.length * Q := by
    intro L; induction L with | nil => simp | cons _ _ ih => simp [List.flatMap_cons, ih]; ring
  have hsplit : hornerLocalCols ℓ =
      (hornerLocalCols ℓ).take idx ++ hornerDecodeLocalCol ℓ idx :: (hornerLocalCols ℓ).drop (idx + 1) := by
    have h1 := (List.take_append_drop idx (hornerLocalCols ℓ)).symm
    have hi : idx < (hornerLocalCols ℓ).length := by simp [hornerLocalCols, hidx]
    rw [List.drop_eq_getElem_cons hi] at h1
    simpa [hornerLocalCols] using h1
  have htk_len : ((hornerLocalCols ℓ).take idx).length = idx := by
    rw [List.length_take]; simp [hornerLocalCols]; wr_omega
  unfold flatRow
  change ((wFlat.drop (idx * Q)).take Q) = _
  have hw_eq : wFlat =
      (((hornerLocalCols ℓ).take idx).flatMap fun π => (List.finRange Q).map fun s => encodeOptWit n (q.wit π s)) ++
      (((List.finRange Q).map fun s => encodeOptWit n (q.wit (hornerDecodeLocalCol ℓ idx) s)) ++
      (((hornerLocalCols ℓ).drop (idx + 1)).flatMap fun π => (List.finRange Q).map fun s => encodeOptWit n (q.wit π s))) := by
    conv_lhs => unfold wFlat; rw [hsplit, List.flatMap_append, List.flatMap_cons]
  rw [hw_eq, List.drop_append]
  have hlen1 : (((hornerLocalCols ℓ).take idx).flatMap fun π =>
      (List.finRange Q).map fun s => encodeOptWit n (q.wit π s)).length = idx * Q := by
    rw [hflat_len, htk_len]
  rw [List.drop_eq_nil_of_le (le_of_eq hlen1), List.nil_append, hlen1, Nat.sub_self, List.drop_zero,
    List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]

lemma encodeWitState_split_assn (pState ℓ n Q : ℕ) (q : WitnessStateOf ℓ Q) :
    Assn.list pState (encodeWitState ℓ n Q q) =
      Assn.list pState ((hornerLocalCols ℓ).map fun π => (q.base π).1) *
      Assn.list (pState + localColCount ℓ)
        ((hornerLocalCols ℓ).flatMap fun π => (List.finRange Q).map fun s => encodeOptWit n (q.wit π s)) := by
  unfold encodeWitState
  rw [Assn.list_append]
  have hlen : ((hornerLocalCols ℓ).map fun π => (q.base π).1).length = localColCount ℓ := by
    simp [hornerLocalCols]
  rw [hlen]

lemma witCtxList_split_assn (pCtx ℓ n numColors : ℕ) (vcol : ℕ → Fin (2 ^ numColors))
    (A : Mso.DTA (Fin (treeAlphabetSize ℓ (2 ^ numColors) 1) × (Fin 1 → Bool))) :
    Assn.list pCtx (witCtxList ℓ n numColors vcol A) =
      Assn.list pCtx [ℓ, n, numColors, A.numStates, A.init.1, localColCount ℓ, 3 ^ (ℓ + 1), 2 ^ numColors] *
      Assn.list (pCtx + 8) ((List.range n).map fun v => (vcol v).1) *
      Assn.list (pCtx + 8 + n) (encodeWitDelta A) := by
  unfold witCtxList
  rw [Assn.list_append, Assn.list_append]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_range]
  have h8 : 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 8 := rfl
  have hadd : pCtx + (8 + n) = pCtx + 8 + n := by wr_omega
  rw [h8, hadd]

lemma witScr_split_assn (pScr ℓ : ℕ) :
    let B := ℓ + 1
    Assn.block pScr (witEvalScrWords ℓ) =
      Assn.block pScr B *
      Assn.block (pScr + B) B *
      Assn.block (pScr + 2 * B) B *
      Assn.block (pScr + 3 * B) B *
      Assn.block (pScr + 4 * B) B *
      Assn.block (pScr + 5 * B) B *
      Assn.block (pScr + 6 * B) B *
      Assn.block (pScr + 7 * B) (B + B * B) *
      Assn.block (pScr + 8 * B + B * B) 4 := by
  intro B
  have h1 : witEvalScrWords ℓ =
      B + (B + (B + (B + (B + (B + (B + ((B + B * B) + 4))))))) := by
    unfold witEvalScrWords; dsimp only [B]; wr_omega
  rw [h1]
  repeat rw [Assn.block_add]
  have e2 : pScr + B + B = pScr + 2 * B := by wr_omega
  have e3 : pScr + 2 * B + B = pScr + 3 * B := by wr_omega
  have e4 : pScr + 3 * B + B = pScr + 4 * B := by wr_omega
  have e5 : pScr + 4 * B + B = pScr + 5 * B := by wr_omega
  have e6 : pScr + 5 * B + B = pScr + 6 * B := by wr_omega
  have e7 : pScr + 6 * B + B = pScr + 7 * B := by wr_omega
  have e8 : pScr + 7 * B + (B + B * B) = pScr + 8 * B + B * B := by wr_omega
  rw [e2, e3, e4, e5, e6, e7, e8]
  ac_rfl

lemma block_one_pts_we (p : ℕ) : Assn.block p 1 = ⨆ v : ℕ, (p ↦ v) := by
  simp only [Assn.block]; apply le_antisymm
  · rw [iSup_le_iff]; intro l
    by_cases hl : l.length = 1
    · match l, hl with | [v], _ => simp; exact le_iSup (fun v' => (p ↦ v')) v
    · simp [hl, Assn.pure_false_mul]
  · rw [iSup_le_iff]; intro v
    exact le_trans (by simp) (le_iSup (fun l : List ℕ => ⌜l.length = 1⌝ * Assn.list p l) [v])

/-- Helper: upper bound on `(sortedEdgePairs J_eff).length ≤ B * B` for any canonical `HB`. -/
lemma sortedEdgePairs_sub_len_le {B : ℕ} {HB : FinGraph} {J_eff : Finset (Sym2 ℕ)}
    (hcan : HB.IsCanonical) (hBcard : HB.verts.card ≤ B) (hsub : J_eff ⊆ HB.edges) :
    (sortedEdgePairs J_eff).length ≤ B * B := by
  have hlen : (sortedEdgePairs J_eff).length ≤ J_eff.card := by
    unfold sortedEdgePairs; rw [Finset.length_sort]; exact Finset.card_image_le
  have hcardJ : J_eff.card ≤ HB.verts.card * HB.verts.card := by
    calc J_eff.card ≤ HB.edges.card := Finset.card_le_card hsub
      _ ≤ (HB.verts.product HB.verts).card := by
        have hf : ∀ (u v : ℕ), u ≠ v → u ∈ HB.verts → v ∈ HB.verts →
            ((HB.verts.sort (· ≤ ·)).filter (· ∈ s(u, v))) = if u < v then [u, v] else [v, u] := by
          intro u v huv huB hvB
          have hperm' : ((HB.verts.sort (· ≤ ·)).filter (· ∈ s(u, v))).Perm (if u < v then [u, v] else [v, u]) := by
            refine (List.perm_ext_iff_of_nodup ((Finset.sort_nodup _ _).filter _)
              (by split_ifs <;> simp [huv, huv.symm])).mpr fun w => ?_
            split_ifs <;> simp only [List.mem_filter, Finset.mem_sort, decide_eq_true_eq, Sym2.mem_iff,
              List.mem_cons, List.not_mem_nil, or_false]
            · exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
            · exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h.symm⟩⟩
          exact hperm'.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
            ((Finset.pairwise_sort _ _).filter _)
            (by split_ifs with hlt <;> simp <;> wr_omega)
        refine Finset.card_le_card_of_injOn (fun e =>
          let l := (HB.verts.sort (· ≤ ·)).filter (· ∈ e)
          (l.getD 0 0, l.getD 1 0)) ?_ ?_
        · intro e he
          obtain ⟨hnd, hsub_e⟩ := hcan e he
          induction e using Sym2.ind with
          | _ u v =>
            have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hnd
            have huB := hsub_e u (Sym2.mem_mk_left u v)
            have hvB := hsub_e v (Sym2.mem_mk_right u v)
            dsimp only; rw [hf u v huv huB hvB]; split_ifs <;> simp [huB, hvB]
        · intro e₁ he₁ e₂ he₂ heq
          obtain ⟨hnd₁, hsub₁⟩ := hcan e₁ he₁
          obtain ⟨hnd₂, hsub₂⟩ := hcan e₂ he₂
          induction e₁ using Sym2.ind with
          | _ u₁ v₁ =>
            induction e₂ using Sym2.ind with
            | _ u₂ v₂ =>
              have huv₁ : u₁ ≠ v₁ := by simpa [Sym2.mk_isDiag_iff] using hnd₁
              have huv₂ : u₂ ≠ v₂ := by simpa [Sym2.mk_isDiag_iff] using hnd₂
              dsimp only at heq
              rw [hf u₁ v₁ huv₁ (hsub₁ _ (Sym2.mem_mk_left _ _)) (hsub₁ _ (Sym2.mem_mk_right _ _)),
                hf u₂ v₂ huv₂ (hsub₂ _ (Sym2.mem_mk_left _ _)) (hsub₂ _ (Sym2.mem_mk_right _ _))] at heq
              split_ifs at heq <;> simp at heq <;> rcases heq with ⟨rfl, rfl⟩
              · rfl
              · exact Sym2.eq_swap
              · exact Sym2.eq_swap
              · rfl
      _ = HB.verts.card * HB.verts.card := Finset.card_product _ _
  exact le_trans (by wr_omega) (Nat.mul_le_mul hBcard hBcard)

end WitEvalMath

/-! ## Section 2: Constant Array Initializer (`witFillConst`, `O(len + 1)`) -/

section WramWitFillConst

/-- Fills `pDst[0..len)` with `val` in `O(len + 1)`. -/
wram_def witFillConst (pDst, len, val) {
  i := 0
  while i < len {
    mem[pDst + i] := val
    i := i + 1
  }
  return 0
}

def witFillConstSpec (ws : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (len, val) args =>
    ⨆ pDst : ℕ,
      ⌜args = [pDst, len, val] ∧ len + 16 < 2 ^ ws ∧ val < 2 ^ ws⌝ *
      Assn.block pDst len
  post := fun (len, val) args o =>
    ⨆ pDst : ℕ,
      ⌜args = [pDst, len, val] ∧ o = 0⌝ *
      Assn.list pDst (List.replicate len val)

set_option maxHeartbeats 600000 in
theorem witFillConst_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some witFillConst) :
    Meets ws prog f ((witFillConstSpec ws).withCost fun (len, _) _ => 45 * len + 25) := by
  sep_enter ⟨len, val⟩ with hlen_ws hval_ws
  sep_apply (show Assn.block pDst len = ⨆ init : List ℕ, ⌜init.length = len⌝ * Assn.list pDst init from rfl)
  sep_words
  have hpD_end : 0 < len → pDst + len ≤ 2 ^ ws := fun hpos => by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_apply (Assn.list_le_block (a := pDst) h)
  have h1 : 1 < 2 ^ ws := by wr_omega
  sep_step -- i := 0
  sep_apply (show Assn.block pDst len = Assn.list pDst (List.replicate 0 val) * Assn.block (pDst + 0) (len - 0) by simp)
  sep_while (fun k : ℕ =>
    (⟨[pDst, len, val, k],
      k ≤ len,
      45 * (len - k) + 12,
      [Assn.list pDst (List.replicate k val), Assn.block (pDst + k) (len - k)]⟩ : SInv))
    (fun k => len - k)
    from 0 with k
  · have hk_lt : k < len := by wr_omega
    have hpD_k : pDst + k < 2 ^ ws := by have := hpD_end (by wr_omega); wr_omega
    have hsplit : Assn.block (pDst + k) (len - k) =
        Assn.block (pDst + k) 1 * Assn.block (pDst + (k + 1)) (len - (k + 1)) := by
      conv_rhs => rw [show pDst + (k + 1) = pDst + k + 1 by wr_omega, ← Assn.block_add]
      congr 1; wr_omega
    sep_apply hsplit; sep_apply (block_one_pts_we (pDst + k))
    sep_step -- mem[pDst + i] := val
    sep_apply (show Assn.list pDst (List.replicate k val) * ((pDst + k) ↦ val) =
        Assn.list pDst (List.replicate (k + 1) val) by
      rw [List.replicate_succ', Assn.list_append, List.length_replicate, Assn.list_cons, Assn.list_nil, mul_one])
    sep_step -- i := i + 1
  · have hk_eq : k = len := by wr_omega
    subst k
    sep_apply (show Assn.block (pDst + len) (len - len) = 1 by rw [Nat.sub_self]; exact Assn.block_zero _)
    sep_step -- return 0

end WramWitFillConst

/-! ## Section 3: Local Colouring Preparation (`witPrepLocal`, `O(B^2 + 1)`) -/

section WramWitPrepLocal

/-- Prepares local colouring `pColBag`, `pIsX`, `pBornVerts`, `pCodes`, and writes
`[nBorn, nItems, qL0, bagCode]` into `pMeta` for local colouring index `idx < P`. -/
wram_def witPrepLocal (decodePiP extendColP bagCodeP fillBornP fillEdgesP runChainP : ℕ)
    (arity, pBagX, lenB, pEdgesX, pAdhX, kX, pCtx, idx, pScr) {
  ell := mem[pCtx]
  n := mem[pCtx + 1]
  Q := mem[pCtx + 3]
  qInit := mem[pCtx + 4]
  pow3 := mem[pCtx + 6]
  lv := mem[pCtx + 7]
  B := ell + 1
  pVcol := pCtx + 8
  pDelta := pCtx + 8 + n
  pPi := pScr
  pUsed := pScr + B
  pAvail := pScr + 2 * B
  pColBag := pScr + 3 * B
  pIsX := pScr + 4 * B
  pSt := pScr + 5 * B
  pBornVerts := pScr + 6 * B
  pCodes := pScr + 7 * B
  pMeta := pScr + 8 * B + B * B
  _r := decodePiP(pPi, idx, B)
  _r := extendColP(pBagX, lenB, pAdhX, kX, pPi, B, pUsed, pAvail, pColBag, pIsX)
  bagCode := bagCodeP(pColBag, pIsX, lenB, B, pSt)
  nBorn := fillBornP(pBagX, lenB, pColBag, pIsX, pow3, lv, pVcol, pBornVerts, pCodes)
  nItems := fillEdgesP(arity, lenB, pEdgesX, pColBag, pIsX, B, pow3, lv, pCodes, nBorn)
  qL0 := runChainP(pCodes, nItems, pDelta, Q, qInit, nItems)
  mem[pMeta] := nBorn
  mem[pMeta + 1] := nItems
  mem[pMeta + 2] := qL0
  mem[pMeta + 3] := bagCode
  return 0
}

structure WitPrepLocalIn (ℓ numColors : ℕ) where
  n : ℕ
  vcol : ℕ → Fin (2 ^ numColors)
  A : Mso.DTA (Fin (treeAlphabetSize ℓ (2 ^ numColors) 1) × (Fin 1 → Bool))
  arity : ℕ
  HB : FinGraph
  X : Finset ℕ
  idx : ℕ

def witPrepLocalSpec (ws : ℕ) (ℓ numColors : ℕ) : Spec (WitPrepLocalIn ℓ numColors) where
  pre := fun d args =>
    ⨆ (pBagX : ℕ) (pEdgesX : ℕ) (pAdhX : ℕ) (pCtx : ℕ) (pScr : ℕ),
      let B := ℓ + 1
      let σ := treeAlphabetSize ℓ (2 ^ numColors) 1
      ⌜args = [d.arity, pBagX, d.HB.verts.card, pEdgesX, pAdhX, d.X.card, pCtx, d.idx, pScr] ∧
        d.HB.IsCanonical ∧ d.HB.verts.card ≤ B ∧ d.X ⊆ d.HB.verts ∧
        (∀ v ∈ d.HB.verts, v < d.n) ∧ d.idx < localColCount ℓ ∧
        d.n + localColCount ℓ + σ * 2 * d.A.numStates * d.A.numStates + witEvalScrWords ℓ + 64 < 2 ^ ws⌝ *
      Assn.list pBagX (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdgesX (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pCtx (witCtxList ℓ d.n numColors d.vcol d.A) *
      Assn.block pScr (witEvalScrWords ℓ)
  post := fun d args o =>
    ⨆ (pBagX : ℕ) (pEdgesX : ℕ) (pAdhX : ℕ) (pCtx : ℕ) (pScr : ℕ),
      let B := ℓ + 1
      let π := hornerDecodeLocalCol ℓ d.idx
      let colMap := extendLocalCol ℓ d.HB.verts d.X π
      let J_eff := if d.arity = 0 then graphEdgesFinset (leafBG d.HB d.X) else d.HB.edges
      let born := (d.HB.verts \ d.X).sort (· ≤ ·)
      let items := localAttachCodes ℓ numColors d.vcol d.HB.verts d.X J_eff colMap
      let codes := items.map fun p => p.2.1
      let bagCode := (codeBag (k := ℓ) (lv := 2 ^ numColors) (le := 1) (bagStateLocal ℓ d.HB.verts d.X colMap)).1
      let qL0 := (runChain d.A (items.map fun p => (p.2, fun _ => false))).1
      ⌜args = [d.arity, pBagX, d.HB.verts.card, pEdgesX, pAdhX, d.X.card, pCtx, d.idx, pScr] ∧
        o = 0⌝ *
      Assn.list pBagX (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdgesX (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pCtx (witCtxList ℓ d.n numColors d.vcol d.A) *
      Assn.block pScr (3 * B) *
      Assn.list (pScr + 3 * B) ((d.HB.verts.sort (· ≤ ·)).map fun v => (colMap v).1) *
      Assn.block (pScr + 3 * B + d.HB.verts.card) (B - d.HB.verts.card) *
      Assn.list (pScr + 4 * B) ((d.HB.verts.sort (· ≤ ·)).map fun v => if v ∈ d.X then 1 else 0) *
      Assn.block (pScr + 4 * B + d.HB.verts.card) (B - d.HB.verts.card) *
      Assn.block (pScr + 5 * B) B *
      Assn.list (pScr + 6 * B) born *
      Assn.block (pScr + 6 * B + born.length) (B - born.length) *
      Assn.list (pScr + 7 * B) codes *
      Assn.block (pScr + 7 * B + codes.length) ((B + B * B) - codes.length) *
      Assn.list (pScr + 8 * B + B * B) [born.length, codes.length, qL0, bagCode]

lemma prep_ws_bounds {ℓ numColors n Q ws : ℕ}
    (hQ : 0 < Q)
    (hws : n + localColCount ℓ + treeAlphabetSize ℓ (2 ^ numColors) 1 * 2 * Q * Q +
        witEvalScrWords ℓ + 64 < 2 ^ ws) :
    let B := ℓ + 1
    let σ := treeAlphabetSize ℓ (2 ^ numColors) 1
    localColCount ℓ + 16 < 2 ^ ws ∧
    B + 16 < 2 ^ ws ∧
    3 ^ B + 16 < 2 ^ ws ∧
    B + B * B + 16 < 2 ^ ws ∧
    σ + 16 < 2 ^ ws ∧
    (B + B * B) + σ * 2 * Q * Q + 32 < 2 ^ ws ∧
    B ^ B + B + 16 < 2 ^ ws := by
  intro B σ
  have hB_pos : 0 < B := Nat.succ_pos ℓ
  have hB_le_lc : B ≤ localColCount ℓ := by
    unfold localColCount
    calc B = B ^ 1 := (Nat.pow_one B).symm
      _ ≤ B ^ B := Nat.pow_le_pow_right hB_pos (by wr_omega)
  have hpow3_le_σ : 3 ^ B ≤ σ := by
    unfold σ treeAlphabetSize; dsimp only [B]; wr_omega
  have hσ_le : σ ≤ σ * 2 * Q * Q := by
    have h1 : 1 ≤ 2 * Q * Q := by
      have : 1 ≤ Q * Q := Nat.mul_pos hQ hQ; wr_nlinarith
    calc σ = σ * 1 := (Nat.mul_one σ).symm
      _ ≤ σ * (2 * Q * Q) := Nat.mul_le_mul_left σ h1
      _ = σ * 2 * Q * Q := by ring
  have hscr_ge : B + B * B ≤ witEvalScrWords ℓ := by
    unfold witEvalScrWords; dsimp only [B]; wr_omega
  have hB_le_scr : B ≤ witEvalScrWords ℓ := by wr_omega
  have hlc_def : localColCount ℓ = B ^ B := rfl
  have hσ_def : σ = treeAlphabetSize ℓ (2 ^ numColors) 1 := rfl
  have hws' : n + localColCount ℓ + σ * 2 * Q * Q + witEvalScrWords ℓ + 64 < 2 ^ ws := hws
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, ?_⟩
  rw [← hlc_def]; wr_omega

set_option maxHeartbeats 1600000 in
theorem witPrepLocal_meets {ws ℓ numColors : ℕ} {prog : Program}
    {f decodePiP extendColP bagCodeP fillBornP fillEdgesP runChainP : ℕ}
    (hp_proc : prog.procs[f]? = some (witPrepLocal decodePiP extendColP bagCodeP fillBornP fillEdgesP runChainP))
    (hdec : Meets ws prog decodePiP ((witDecodePiSpec ws).withCost fun (ℓ', _) _ => 60 * (ℓ' + 1) + 25))
    (hext : Meets ws prog extendColP ((witExtendColSpec ws).withCost fun d _ => 120 * (d.ℓ + 1) * (d.ℓ + 1) + 400 * (d.ℓ + 1) + 200))
    (hbag : Meets ws prog bagCodeP ((witBagCodeSpec ws).withCost fun d _ => 220 * (d.ℓ + 1) + 120))
    (hborn : Meets ws prog fillBornP ((witFillBornSpec ws).withCost fun d _ => 110 * (d.ℓ + 1) + 50))
    (hedg : Meets ws prog fillEdgesP ((witFillEdgesSpec ws).withCost fun d _ => 180 * (d.ℓ + 1) * (d.ℓ + 1) + 80 * (d.ℓ + 1) + 80))
    (hrc : Meets ws prog runChainP ((witRunChainSpec ws).withCost fun d _ => 80 * d.codes.length + 30)) :
    Meets ws prog f ((witPrepLocalSpec ws ℓ numColors).withCost fun _ _ =>
      420 * (ℓ + 1) * (ℓ + 1) + 1000 * (ℓ + 1) + 700) := by
  sep_enter d with hcan hBcard hXB hB_lt hidx hws
  sep_apply (show Assn.block pScr (witEvalScrWords ℓ) =
      ⨆ lScr : List ℕ, ⌜lScr.length = witEvalScrWords ℓ⌝ * Assn.list pScr lScr from rfl)
  sep_words
  let B := ℓ + 1
  let σ := treeAlphabetSize ℓ (2 ^ numColors) 1
  let Q := d.A.numStates
  have hQ_pos : 0 < Q := Fin.pos d.A.init
  have hB_pos : 0 < B := Nat.succ_pos ℓ
  obtain ⟨hlc_ws, hB_ws, hpow3_ws, hcap_ws, hsig_ws, hrc_ws, _⟩ := prep_ws_bounds hQ_pos hws
  have hpScr_end : pScr + witEvalScrWords ℓ ≤ 2 ^ ws := by
    have := hwords_5 (List.ne_nil_of_length_pos (by rw [h]; exact witEvalScrWords_pos ℓ)); wr_omega
  have hctx_len : (witCtxList ℓ d.n numColors d.vcol d.A).length = 8 + d.n + σ * 2 * Q * Q := by
    simp [witCtxList, encodeWitDelta_length, σ, Q]; wr_omega
  have hpCtx_end : pCtx + (8 + d.n + σ * 2 * Q * Q) ≤ 2 ^ ws := by
    have := hwords_4 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_apply (Assn.list_le_block (a := pScr) h)
  sep_apply (witCtxList_split_assn pCtx ℓ d.n numColors d.vcol d.A)
  sep_apply (witScr_split_assn pScr ℓ)
  have hsplit_cb : Assn.block (pScr + 3 * B) B =
      Assn.block (pScr + 3 * B) d.HB.verts.card * Assn.block (pScr + 3 * B + d.HB.verts.card) (B - d.HB.verts.card) := by
    rw [← Assn.block_add]; congr 1; wr_omega
  have hsplit_ix : Assn.block (pScr + 4 * B) B =
      Assn.block (pScr + 4 * B) d.HB.verts.card * Assn.block (pScr + 4 * B + d.HB.verts.card) (B - d.HB.verts.card) := by
    rw [← Assn.block_add]; congr 1; wr_omega
  have hsplit_meta : Assn.block (pScr + 8 * B + B * B) 4 =
      Assn.block (pScr + 8 * B + B * B) 1 * Assn.block (pScr + 8 * B + B * B + 1) 1 *
      Assn.block (pScr + 8 * B + B * B + 2) 1 * Assn.block (pScr + 8 * B + B * B + 3) 1 := by
    have h4 : (4 : ℕ) = 1 + (1 + (1 + 1)) := rfl
    rw [h4, Assn.block_add, Assn.block_add, Assn.block_add]
    have e2 : pScr + 8 * B + B * B + 1 + 1 = pScr + 8 * B + B * B + 2 := by wr_omega
    have e3 : pScr + 8 * B + B * B + 2 + 1 = pScr + 8 * B + B * B + 3 := by wr_omega
    rw [e2, e3]; ac_rfl
  sep_apply hsplit_cb; sep_apply hsplit_ix; sep_apply hsplit_meta
  sep_apply (block_one_pts_we (pScr + 8 * B + B * B))
  sep_apply (block_one_pts_we (pScr + 8 * B + B * B + 1))
  sep_apply (block_one_pts_we (pScr + 8 * B + B * B + 2))
  sep_apply (block_one_pts_we (pScr + 8 * B + B * B + 3))
  have hscr_def : witEvalScrWords ℓ = 8 * B + B * B + 4 := rfl
  have hBB_ws : B * B < 2 ^ ws := by wr_omega
  have h2B_ws : 2 * B < 2 ^ ws := by wr_omega
  have h3B_ws : 3 * B < 2 ^ ws := by wr_omega
  have h4B_ws : 4 * B < 2 ^ ws := by wr_omega
  have h5B_ws : 5 * B < 2 ^ ws := by wr_omega
  have h6B_ws : 6 * B < 2 ^ ws := by wr_omega
  have h7B_ws : 7 * B < 2 ^ ws := by wr_omega
  have h8B_ws : 8 * B < 2 ^ ws := by wr_omega
  have h8Bp_ws : pScr + 8 * B < 2 ^ ws := by wr_omega
  have hmeta_ws : pScr + 8 * B + B * B + 3 < 2 ^ ws := by wr_omega
  have hσ_pos : 0 < σ := by unfold σ treeAlphabetSize; positivity
  have hσ2Q : 0 < σ * 2 * Q * Q := by positivity
  have hpCtx_8 : pCtx + 8 < 2 ^ ws := by wr_omega
  have hpCtx_8n : pCtx + 8 + d.n < 2 ^ ws := by wr_omega
  sep_step -- ell
  sep_step -- n
  sep_step -- Q
  sep_step -- qInit
  sep_step -- pow3
  sep_step -- lv
  try subst ell; try subst n; try subst Q_1; try subst qInit; try subst pow3; try subst lv
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at *
  sep_step -- B
  sep_step -- pVcol
  sep_step -- pDelta
  sep_step -- pPi
  sep_step -- pUsed
  sep_step -- pAvail
  sep_step -- pColBag
  sep_step -- pIsX
  sep_step -- pSt
  sep_step -- pBornVerts
  sep_step -- pCodes
  sep_step -- pMeta
  sep_step from (ℓ, d.idx)
  let π := hornerDecodeLocalCol ℓ d.idx
  let colMap := extendLocalCol ℓ d.HB.verts d.X π
  sep_step from (⟨ℓ, d.HB.verts, d.X, π⟩ : WitExtendColIn)
  sep_step from (⟨ℓ, d.HB.verts, d.X, colMap⟩ : WitBagCodeIn)
  sep_step from (⟨ℓ, numColors, d.n, d.vcol, d.HB.verts, d.X, colMap, B + B * B⟩ : WitFillBornIn)
  wr_set born := (d.HB.verts \ d.X).sort (· ≤ ·)
  wr_set bornCodes := born.map fun v => (codeVert (k := ℓ) (lv := 2 ^ numColors) (le := 1) (colMap v) (d.vcol v)).1
  have hborn_len_le : bornCodes.length ≤ B := by
    simp only [bornCodes, List.length_map, born, Finset.length_sort]
    exact le_trans (Finset.card_le_card Finset.sdiff_subset) hBcard
  have hbc_len : bornCodes.length = born.length := List.length_map _
  have hbc_cap : bornCodes.length + (ℓ + 1) * (ℓ + 1) ≤ B + B * B := by
    dsimp only [B] at hborn_len_le ⊢; wr_omega
  sep_apply (show Assn.block (pScr + 7 * B + born.length) ((B + B * B) - born.length) =
      Assn.block (pScr + 7 * B + bornCodes.length) ((B + B * B) - bornCodes.length) by rw [hbc_len])
  sep_step from (⟨ℓ, numColors, d.arity, d.HB, d.X, colMap, bornCodes, B + B * B⟩ : WitFillEdgesIn)
  let J_eff := if d.arity = 0 then graphEdgesFinset (leafBG d.HB d.X) else d.HB.edges
  let items := localAttachCodes ℓ numColors d.vcol d.HB.verts d.X J_eff colMap
  let codes := items.map fun p => p.2.1
  have hcodes_eq : bornCodes ++ ((sortedEdgePairs J_eff).map fun p =>
      (codeEdge (k := ℓ) (lv := 2 ^ numColors) (le := 1) (colMap p.1) (colMap p.2) ⟨0, by wr_omega⟩).1) = codes := by
    simp [codes, items, localAttachCodes, bornCodes, born, List.map_append, List.map_map, Function.comp_def]
  have hcodes_lt_σ : ∀ c ∈ codes, c < σ := by
    intro c hc; rw [List.mem_map] at hc; rcases hc with ⟨p, _, rfl⟩; exact p.2.2
  have hcodes_len_le : codes.length ≤ B + B * B := by
    have hsub : J_eff ⊆ d.HB.edges := by
      dsimp only [J_eff]; split_ifs
      · intro e he
        simp only [graphEdgesFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_product] at he
        rcases he with ⟨⟨⟨u, v⟩, ⟨_, _⟩, rfl⟩, hadj⟩
        exact hadj.1.2.2.2
      · exact Finset.Subset.rfl
    have h1 := sortedEdgePairs_sub_len_le hcan hBcard hsub
    have hlen_c : codes.length = bornCodes.length + (sortedEdgePairs J_eff).length := by
      rw [← hcodes_eq, List.length_append]
      congr 1
      exact List.length_map _
    dsimp only [B] at hborn_len_le ⊢
    wr_omega
  have hcodes_assn : Assn.list (pScr + 7 * B) (bornCodes ++ ((sortedEdgePairs J_eff).map fun p =>
      (codeEdge (k := ℓ) (lv := 2 ^ numColors) (le := 1) (colMap p.1) (colMap p.2) ⟨0, by wr_omega⟩).1)) =
      Assn.list (pScr + 7 * B) codes := congrArg _ hcodes_eq
  have hcodes_rc_ws : codes.length + σ * 2 * Q * Q + 32 < 2 ^ ws := by
    dsimp only [B, σ, Q] at hcodes_len_le hrc_ws ⊢; wr_omega
  have hdel_len : (encodeWitDelta d.A).length = σ * 2 * Q * Q := encodeWitDelta_length d.A
  have hinit_lt : d.A.init.1 < Q := d.A.init.2
  have hdel_lt_Q : ∀ v ∈ encodeWitDelta d.A, v < Q := encodeWitDelta_lt d.A
  have hnItems_eq : nItems = codes.length := by rw [hnItems]; exact congrArg List.length hcodes_eq
  sep_apply hcodes_assn
  sep_step from (⟨σ, Q, d.A.init.1, codes.length, codes, encodeWitDelta d.A⟩ : WitRunChainIn)
  have hqL0_eq : witChainModel codes (encodeWitDelta d.A) Q d.A.init.1 codes.length 0 =
      (runChain d.A (items.map fun p => (p.2, fun _ => false))).1 := by
    have h := witChainModel_eq_runChain d.A items 0 (Nat.zero_le _)
    rw [List.drop_zero] at h
    simpa [codes, Q] using h
  have hbag_eq : packTernary (bagStateLocal ℓ d.HB.verts d.X colMap) =
      (codeBag (k := ℓ) (lv := 2 ^ numColors) (le := 1) (bagStateLocal ℓ d.HB.verts d.X colMap)).1 := rfl
  have hpMeta_eq : pMeta = pScr + 8 * B + B * B := by wr_omega
  try subst pMeta
  sep_step -- mem[pMeta] := nBorn
  sep_step -- mem[pMeta + 1] := nItems
  sep_step -- mem[pMeta + 2] := qL0
  sep_step -- mem[pMeta + 3] := bagCode
  have hpi_blk : Assn.list pScr (localColDigits ℓ π) ≤ Assn.block pScr B :=
    Assn.list_le_block (localColDigits_length ℓ π)
  sep_apply hpi_blk
  have h3B_merge : Assn.block pScr B * Assn.block (pScr + B) B * Assn.block (pScr + 2 * B) B =
      Assn.block pScr (3 * B) := by
    have h1 := Assn.block_add pScr B B
    have h2 := Assn.block_add pScr (2 * B) B
    have heq1 : B + B = 2 * B := by wr_omega
    have heq2 : 2 * B + B = 3 * B := by wr_omega
    rw [heq1] at h1; rw [heq2] at h2
    rw [h2, h1]
  sep_apply h3B_merge
  have hmeta_list :
      ((pScr + 8 * B + B * B) ↦ born.length) *
      ((pScr + 8 * B + B * B + 1) ↦ codes.length) *
      ((pScr + 8 * B + B * B + 2) ↦ (runChain d.A (items.map fun p => (p.2, fun _ => false))).1) *
      ((pScr + 8 * B + B * B + 3) ↦ (codeBag (k := ℓ) (lv := 2 ^ numColors) (le := 1)
        (bagStateLocal ℓ d.HB.verts d.X colMap)).1) =
      Assn.list (pScr + 8 * B + B * B) [born.length, codes.length,
        (runChain d.A (items.map fun p => (p.2, fun _ => false))).1,
        (codeBag (k := ℓ) (lv := 2 ^ numColors) (le := 1) (bagStateLocal ℓ d.HB.verts d.X colMap)).1] := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one]
    have e2 : pScr + 8 * B + B * B + 1 + 1 = pScr + 8 * B + B * B + 2 := by wr_omega
    have e3 : pScr + 8 * B + B * B + 2 + 1 = pScr + 8 * B + B * B + 3 := by wr_omega
    rw [e2, e3]; ac_rfl
  try subst nBorn; try subst nItems; try subst qL0; try subst bagCode
  rw [hqL0_eq, hbag_eq, hcodes_eq]
  have h80_codes : 80 * codes.length ≤ 80 * (ℓ + 1) + 80 * (ℓ + 1) * (ℓ + 1) := by
    have : codes.length ≤ (ℓ + 1) + (ℓ + 1) * (ℓ + 1) := hcodes_len_le
    wr_nlinarith
  try subst pCodes
  sep_apply hmeta_list
  sep_apply (witCtxList_split_assn pCtx ℓ d.n numColors d.vcol d.A).symm
  sep_step -- return 0
  have h80_Z : (80 * codes.length : ℤ) ≤ 80 * ((ℓ : ℤ) + 1) + 80 * ((ℓ : ℤ) + 1) * ((ℓ : ℤ) + 1) := by
    exact_mod_cast h80_codes
  push_cast
  wr_linarith

end WramWitPrepLocal

end MinorDecomp.Dyn
