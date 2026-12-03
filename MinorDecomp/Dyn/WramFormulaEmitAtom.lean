module

public import MinorDecomp.Dyn.WramTFEmitMacros
public import MinorDecomp.Dyn.WitnessAutomaton

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic

/-!
# MSO₂-to-`TaggedTF` Translation, Variable Stack Lookup, and Atomic Emitters

Provides the pure stack-based compiler `msoToTaggedTF` / `queryToTaggedTF` translating any
`MSO2Formula numColors` into `TaggedTF` with exact semantic equality:
`(queryToTaggedTF ℓ numColors φ).toDTA ℓ (2 ^ numColors) = witnessDTA ℓ numColors φ`,
together with verified deterministic Word-RAM procedures:
* `dtaStkLookup`: searches a flat `(sort, name)` variable stack in `O(depth + 1)` time;
* `emitMSO2Atom`: emits exact `(msoToTaggedTF ℓ numColors stk φ).encode` bytecode for all 7 atomic
  `MSO2Formula` constructors (`bot`, `vEq`, `eEq`, `inc`, `vMem`, `eMem`, `col`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Mso

/-! ## Section 1: Variable Stack and Exact `TaggedTF` Translation of `MSO2Formula` -/

section MsoToTaggedTF

/-- Lookup the innermost binding `(sort, name)` in `stk` (head = top of stack = tree index `0`). -/
def stkLookup : (stk : List (ℕ × ℕ)) → ℕ → ℕ → Option (Fin stk.length)
  | [], _, _ => none
  | (s, nm) :: rest, sort, name =>
    if s = sort ∧ nm = name then some ⟨0, Nat.succ_pos _⟩
    else (stkLookup rest sort name).map Fin.succ

/-- Flat memory layout of `stk` (bottom at index `0`, top at index `depth - 1`, 2 words per entry). -/
def encodeStk (stk : List (ℕ × ℕ)) : List ℕ :=
  stk.reverse.flatMap fun p => [p.1, p.2]

lemma encodeStk_length (stk : List (ℕ × ℕ)) : (encodeStk stk).length = 2 * stk.length := by
  unfold encodeStk
  have h : ∀ l : List (ℕ × ℕ), (l.flatMap fun p => [p.1, p.2]).length = 2 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons a as ih => simp [List.flatMap_cons, ih]; wr_omega
  rw [h, List.length_reverse]

lemma encodeStk_cons (s nm : ℕ) (stk : List (ℕ × ℕ)) :
    encodeStk ((s, nm) :: stk) = encodeStk stk ++ [s, nm] := by
  simp [encodeStk, List.flatMap_append]

private lemma flatMap_pair_getElem (l : List (ℕ × ℕ)) {j : ℕ} (hj : j < l.length) :
    (l.flatMap fun p => [p.1, p.2])[2 * j]'(by
      have : (l.flatMap fun p => [p.1, p.2]).length = 2 * l.length := by
        induction l with
        | nil => rfl
        | cons _ _ ih => simp [List.flatMap_cons, ih]; wr_omega
      wr_omega) = (l[j]'hj).1 ∧
    (l.flatMap fun p => [p.1, p.2])[2 * j + 1]'(by
      have : (l.flatMap fun p => [p.1, p.2]).length = 2 * l.length := by
        induction l with
        | nil => rfl
        | cons _ _ ih => simp [List.flatMap_cons, ih]; wr_omega
      wr_omega) = (l[j]'hj).2 := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a as ih =>
    cases j with
    | zero => simp [List.flatMap_cons]
    | succ j' =>
      have hj' : j' < as.length := by simp at hj; wr_omega
      have hsub := ih hj'
      have h2 : 2 * (j' + 1) = (2 * j') + 1 + 1 := by wr_omega
      have h2' : 2 * (j' + 1) + 1 = (2 * j' + 1) + 1 + 1 := by wr_omega
      constructor
      · simp only [List.flatMap_cons, List.cons_append, List.nil_append, h2, List.getElem_cons_succ]
        exact hsub.1
      · simp only [List.flatMap_cons, List.cons_append, List.nil_append, h2', List.getElem_cons_succ]
        exact hsub.2

lemma encodeStk_getElem (stk : List (ℕ × ℕ)) {i : ℕ} (hi : i < stk.length) :
    (encodeStk stk)[2 * (stk.length - 1 - i)]'(by rw [encodeStk_length]; wr_omega) = (stk[i]'hi).1 ∧
    (encodeStk stk)[2 * (stk.length - 1 - i) + 1]'(by rw [encodeStk_length]; wr_omega) = (stk[i]'hi).2 := by
  unfold encodeStk
  have hj : stk.length - 1 - i < stk.reverse.length := by rw [List.length_reverse]; wr_omega
  obtain ⟨h1, h2⟩ := flatMap_pair_getElem stk.reverse hj
  have hrev : stk.reverse[stk.length - 1 - i]'hj = stk[i]'hi := by
    rw [List.getElem_reverse]
    congr 1; wr_omega
  exact ⟨h1.trans (congrArg Prod.fst hrev), h2.trans (congrArg Prod.snd hrev)⟩

/-- Agreement between the flat runtime variable stack `stk` and `(ctx, μ)`. -/
def StkAgree {nv ne nV nE : ℕ} (stk : List (ℕ × ℕ))
    (ctx : VarCtx nv ne nV nE) (μ : VarMap nv ne nV nE stk.length) : Prop :=
  (∀ x, stkLookup stk 0 x = (VarCtx.findNat ctx.vName x).map μ.v) ∧
  (∀ e, stkLookup stk 1 e = (VarCtx.findNat ctx.eName e).map μ.e) ∧
  (∀ X, stkLookup stk 2 X = (VarCtx.findOptNat ctx.vsName X).map μ.V) ∧
  (∀ Y, stkLookup stk 3 Y = (VarCtx.findOptNat ctx.esName Y).map μ.E)

lemma stkAgree_init :
    StkAgree [(0, 0), (4, 0)]
      ({ vName := fun _ => 0, eName := Fin.elim0, vsName := fun _ => none, esName := Fin.elim0 } :
        VarCtx 1 0 1 0)
      (VarMap.init 1 0).pushV := by
  refine ⟨fun x => ?_, fun e => ?_, fun X => ?_, fun Y => ?_⟩
  · by_cases hx : x = 0
    · subst hx; decide
    · have h0x : 0 ≠ x := Ne.symm hx
      simp [stkLookup, VarCtx.findNat, h0x]
  · simp [stkLookup, VarCtx.findNat]
  · simp [stkLookup, VarCtx.findOptNat]
  · simp [stkLookup, VarCtx.findOptNat]

lemma stkAgree_pushV {nv ne nV nE : ℕ} {stk : List (ℕ × ℕ)}
    {ctx : VarCtx nv ne nV nE} {μ : VarMap nv ne nV nE stk.length}
    (h : StkAgree stk ctx μ) (x : ℕ) :
    StkAgree ((0, x) :: stk) (ctx.pushV x) μ.pushV := by
  refine ⟨fun y => ?_, fun e => ?_, fun X => ?_, fun Y => ?_⟩
  · simp only [stkLookup, VarCtx.pushV, VarCtx.findNat_cons, true_and, VarMap.pushV]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, h.1 y, Option.map_map]
  · simp [stkLookup, VarCtx.pushV, VarMap.pushV, h.2.1 e, Option.map_map]
  · simp [stkLookup, VarCtx.pushV, VarMap.pushV, h.2.2.1 X, Option.map_map]
  · simp [stkLookup, VarCtx.pushV, VarMap.pushV, h.2.2.2 Y, Option.map_map]

lemma stkAgree_pushE {nv ne nV nE : ℕ} {stk : List (ℕ × ℕ)}
    {ctx : VarCtx nv ne nV nE} {μ : VarMap nv ne nV nE stk.length}
    (h : StkAgree stk ctx μ) (e : ℕ) :
    StkAgree ((1, e) :: stk) (ctx.pushE e) μ.pushE := by
  refine ⟨fun y => ?_, fun e' => ?_, fun X => ?_, fun Y => ?_⟩
  · simp [stkLookup, VarCtx.pushE, VarMap.pushE, h.1 y, Option.map_map]
  · simp only [stkLookup, VarCtx.pushE, VarCtx.findNat_cons, true_and, VarMap.pushE]
    by_cases hee : e = e'
    · subst hee; simp
    · simp [hee, h.2.1 e', Option.map_map]
  · simp [stkLookup, VarCtx.pushE, VarMap.pushE, h.2.2.1 X, Option.map_map]
  · simp [stkLookup, VarCtx.pushE, VarMap.pushE, h.2.2.2 Y, Option.map_map]

lemma stkAgree_pushVS {nv ne nV nE : ℕ} {stk : List (ℕ × ℕ)}
    {ctx : VarCtx nv ne nV nE} {μ : VarMap nv ne nV nE stk.length}
    (h : StkAgree stk ctx μ) (X : ℕ) :
    StkAgree ((2, X) :: stk) (ctx.pushVS X) μ.pushVS := by
  refine ⟨fun y => ?_, fun e => ?_, fun X' => ?_, fun Y => ?_⟩
  · simp [stkLookup, VarCtx.pushVS, VarMap.pushVS, h.1 y, Option.map_map]
  · simp [stkLookup, VarCtx.pushVS, VarMap.pushVS, h.2.1 e, Option.map_map]
  · simp only [stkLookup, VarCtx.pushVS, VarCtx.findOptNat_cons, true_and, VarMap.pushVS]
    by_cases hXX : X = X'
    · subst hXX; simp
    · have hne : (some X : Option ℕ) ≠ some X' := fun he => hXX (Option.some.inj he)
      simp [hXX, hne, h.2.2.1 X', Option.map_map]
  · simp [stkLookup, VarCtx.pushVS, VarMap.pushVS, h.2.2.2 Y, Option.map_map]

lemma stkAgree_pushES {nv ne nV nE : ℕ} {stk : List (ℕ × ℕ)}
    {ctx : VarCtx nv ne nV nE} {μ : VarMap nv ne nV nE stk.length}
    (h : StkAgree stk ctx μ) (Y : ℕ) :
    StkAgree ((3, Y) :: stk) (ctx.pushES Y) μ.pushES := by
  refine ⟨fun y => ?_, fun e => ?_, fun X => ?_, fun Y' => ?_⟩
  · simp [stkLookup, VarCtx.pushES, VarMap.pushES, h.1 y, Option.map_map]
  · simp [stkLookup, VarCtx.pushES, VarMap.pushES, h.2.1 e, Option.map_map]
  · simp [stkLookup, VarCtx.pushES, VarMap.pushES, h.2.2.1 X, Option.map_map]
  · simp only [stkLookup, VarCtx.pushES, VarCtx.findOptNat_cons, true_and, VarMap.pushES]
    by_cases hYY : Y = Y'
    · subst hYY; simp
    · have hne : (some Y : Option ℕ) ≠ some Y' := fun he => hYY (Option.some.inj he)
      simp [hYY, hne, h.2.2.2 Y', Option.map_map]

/-- Stack-based compiler from `MSO2Formula numColors` directly to `TaggedTF stk.length`. -/
def msoToTaggedTF (ℓ numColors : ℕ) :
    (stk : List (ℕ × ℕ)) → MSO2Formula numColors → TaggedTF stk.length
  | _, .bot => .bot
  | stk, .vEq x y =>
    match stkLookup stk 0 x, stkLookup stk 0 y with
    | some ix, some iy => .sub ix iy
    | _, _ => .bot
  | stk, .eEq e₁ e₂ =>
    match stkLookup stk 1 e₁, stkLookup stk 1 e₂ with
    | some i₁, some i₂ => .sub i₁ i₂
    | _, _ => .bot
  | stk, .inc x e =>
    match stkLookup stk 0 x, stkLookup stk 1 e with
    | some ix, some ie => TaggedTF.inc ℓ ix ie
    | _, _ => .bot
  | stk, .vMem x X =>
    match stkLookup stk 0 x, stkLookup stk 2 X with
    | some ix, some iX => .sub ix iX
    | _, _ => .bot
  | stk, .eMem e Y =>
    match stkLookup stk 1 e, stkLookup stk 3 Y with
    | some ie, some iY => .sub ie iY
    | _, _ => .bot
  | stk, .col c x =>
    match stkLookup stk 0 x with
    | some ix => TaggedTF.col numColors c ix
    | none => .bot
  | stk, .neg φ => .neg (msoToTaggedTF ℓ numColors stk φ)
  | stk, .and φ₁ φ₂ => .and (msoToTaggedTF ℓ numColors stk φ₁) (msoToTaggedTF ℓ numColors stk φ₂)
  | stk, .existsV x φ =>
    .ex (.and (.isSingleton 0)
      (.and (.labPred 3 0 0) (msoToTaggedTF ℓ numColors ((0, x) :: stk) φ)))
  | stk, .existsE e φ =>
    .ex (.and (.isSingleton 0)
      (.and (.labPred 4 0 0) (msoToTaggedTF ℓ numColors ((1, e) :: stk) φ)))
  | stk, .existsVS X φ =>
    .ex (.and (.labPred 3 0 0) (msoToTaggedTF ℓ numColors ((2, X) :: stk) φ))
  | stk, .existsES Y φ =>
    .ex (.and (.labPred 4 0 0) (msoToTaggedTF ℓ numColors ((3, Y) :: stk) φ))

private lemma translateFormula_formulaBigOr {lv le nv ne nV nE m : ℕ} (k : ℕ)
    (μ : VarMap nv ne nV nE m) (fs : List (Mso.Formula lv le nv ne nV nE)) :
    translateFormula k μ (formulaBigOr fs) =
      TreeFormula.bigOr (fs.map fun f => translateFormula k μ f) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [formulaBigOr, Mso.Formula.or, translateFormula, TreeFormula.bigOr, TreeFormula.or,
      List.map_cons, ih]

theorem toTreeFormula_msoToTaggedTF {ℓ numColors : ℕ} (φ : MSO2Formula numColors) :
    ∀ {nv ne nV nE : ℕ} {stk : List (ℕ × ℕ)} {ctx : VarCtx nv ne nV nE}
      {μ : VarMap nv ne nV nE stk.length},
      StkAgree stk ctx μ →
      (msoToTaggedTF ℓ numColors stk φ).toTreeFormula ℓ (2 ^ numColors) =
        translateFormula ℓ μ (φ.toMsoFormula ctx) := by
  induction φ with
  | bot => intros; rfl
  | vEq x y =>
    intro _ _ _ _ stk ctx μ h
    simp only [msoToTaggedTF, MSO2Formula.toMsoFormula, h.1 x, h.1 y]
    cases VarCtx.findNat ctx.vName x <;> cases VarCtx.findNat ctx.vName y <;>
      simp [TaggedTF.toTreeFormula, translateFormula]
  | eEq e₁ e₂ =>
    intro _ _ _ _ stk ctx μ h
    simp only [msoToTaggedTF, MSO2Formula.toMsoFormula, h.2.1 e₁, h.2.1 e₂]
    cases VarCtx.findNat ctx.eName e₁ <;> cases VarCtx.findNat ctx.eName e₂ <;>
      simp [TaggedTF.toTreeFormula, translateFormula]
  | inc x e =>
    intro _ _ _ _ stk ctx μ h
    simp only [msoToTaggedTF, MSO2Formula.toMsoFormula, h.1 x, h.2.1 e]
    cases VarCtx.findNat ctx.vName x <;> cases VarCtx.findNat ctx.eName e <;>
      simp [TaggedTF.toTreeFormula, translateFormula, TaggedTF.toTreeFormula_inc]
  | vMem x X =>
    intro _ _ _ _ stk ctx μ h
    simp only [msoToTaggedTF, MSO2Formula.toMsoFormula, h.1 x, h.2.2.1 X]
    cases VarCtx.findNat ctx.vName x <;> cases VarCtx.findOptNat ctx.vsName X <;>
      simp [TaggedTF.toTreeFormula, translateFormula]
  | eMem e Y =>
    intro _ _ _ _ stk ctx μ h
    simp only [msoToTaggedTF, MSO2Formula.toMsoFormula, h.2.1 e, h.2.2.2 Y]
    cases VarCtx.findNat ctx.eName e <;> cases VarCtx.findOptNat ctx.esName Y <;>
      simp [TaggedTF.toTreeFormula, translateFormula]
  | col c x =>
    intro _ _ _ _ stk ctx μ h
    simp only [msoToTaggedTF, MSO2Formula.toMsoFormula, h.1 x]
    cases VarCtx.findNat ctx.vName x with
    | none => rfl
    | some ix =>
      simp only [Option.map_some, translateFormula_formulaBigOr, TaggedTF.col,
        TaggedTF.toTreeFormula_bigOr]
      congr 1
      have hmap : ∀ ls : List (Fin (2 ^ numColors)),
          (ls.filterMap fun lbl =>
            if lbl.1.testBit c.1 then some (TaggedTF.labPred 6 lbl.1 (μ.v ix)) else none).map
            (fun f => f.toTreeFormula ℓ (2 ^ numColors)) =
          (ls.filterMap fun lbl =>
            if lbl.1.testBit c.1 then some (Mso.Formula.vLab lbl ix) else none).map
            (fun f => translateFormula ℓ μ f) := by
        intro ls
        induction ls with
        | nil => rfl
        | cons a as iha =>
          simp only [List.filterMap_cons]
          split_ifs with hb
          · simp only [List.map_cons, TaggedTF.toTreeFormula, translateFormula,
              predOfTag_eq_isVertWithLab, iha]
          · exact iha
      exact hmap (List.finRange (2 ^ numColors))
  | neg φ ih =>
    intro _ _ _ _ stk ctx μ h
    simp [msoToTaggedTF, MSO2Formula.toMsoFormula, TaggedTF.toTreeFormula, translateFormula, ih h]
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro _ _ _ _ stk ctx μ h
    simp [msoToTaggedTF, MSO2Formula.toMsoFormula, TaggedTF.toTreeFormula, translateFormula,
      ih₁ h, ih₂ h]
  | existsV x φ ih =>
    intro _ _ _ _ stk ctx μ h
    simp only [msoToTaggedTF, MSO2Formula.toMsoFormula, TaggedTF.toTreeFormula, translateFormula,
      predOfTag_eq_isVertCode, ih (stkAgree_pushV h x)]
  | existsE e φ ih =>
    intro _ _ _ _ stk ctx μ h
    simp only [msoToTaggedTF, MSO2Formula.toMsoFormula, TaggedTF.toTreeFormula, translateFormula,
      predOfTag_eq_isEdgeCode, ih (stkAgree_pushE h e)]
  | existsVS X φ ih =>
    intro _ _ _ _ stk ctx μ h
    simp only [msoToTaggedTF, MSO2Formula.toMsoFormula, TaggedTF.toTreeFormula, translateFormula,
      predOfTag_eq_isVertCode, ih (stkAgree_pushVS h X)]
  | existsES Y φ ih =>
    intro _ _ _ _ stk ctx μ h
    simp only [msoToTaggedTF, MSO2Formula.toMsoFormula, TaggedTF.toTreeFormula, translateFormula,
      predOfTag_eq_isEdgeCode, ih (stkAgree_pushES h Y)]

theorem valid_msoToTaggedTF {ℓ numColors : ℕ} (φ : MSO2Formula numColors) :
    ∀ stk : List (ℕ × ℕ), (msoToTaggedTF ℓ numColors stk φ).Valid ℓ (2 ^ numColors) := by
  have hlv : 0 < 2 ^ numColors := Nat.two_pow_pos numColors
  induction φ with
  | bot => intro _; exact hlv
  | vEq x y =>
    intro stk; dsimp only [msoToTaggedTF]
    cases stkLookup stk 0 x <;> cases stkLookup stk 0 y <;> exact hlv
  | eEq e₁ e₂ =>
    intro stk; dsimp only [msoToTaggedTF]
    cases stkLookup stk 1 e₁ <;> cases stkLookup stk 1 e₂ <;> exact hlv
  | inc x e =>
    intro stk; dsimp only [msoToTaggedTF]
    cases stkLookup stk 0 x <;> cases stkLookup stk 1 e
    · exact hlv
    · exact hlv
    · exact hlv
    · exact TaggedTF.valid_inc hlv _ _
  | vMem x X =>
    intro stk; dsimp only [msoToTaggedTF]
    cases stkLookup stk 0 x <;> cases stkLookup stk 2 X <;> exact hlv
  | eMem e Y =>
    intro stk; dsimp only [msoToTaggedTF]
    cases stkLookup stk 1 e <;> cases stkLookup stk 3 Y <;> exact hlv
  | col c x =>
    intro stk; dsimp only [msoToTaggedTF]
    cases stkLookup stk 0 x
    · exact hlv
    · exact TaggedTF.valid_col c _
  | neg φ ih => intro stk; exact ih stk
  | and φ₁ φ₂ ih₁ ih₂ => intro stk; exact ⟨ih₁ stk, ih₂ stk⟩
  | existsV x φ ih => intro stk; exact ⟨hlv, ⟨hlv, by wr_omega, by wr_omega⟩, ih _⟩
  | existsE e φ ih => intro stk; exact ⟨hlv, ⟨hlv, by wr_omega, by wr_omega⟩, ih _⟩
  | existsVS X φ ih => intro stk; exact ⟨⟨hlv, by wr_omega, by wr_omega⟩, ih _⟩
  | existsES Y φ ih => intro stk; exact ⟨⟨hlv, by wr_omega, by wr_omega⟩, ih _⟩

/-- Exact `TaggedTF 1` corresponding to `translateQuery ℓ φ.toMsoQuery`. -/
def queryToTaggedTF (ℓ numColors : ℕ) (φ : MSO2Formula numColors) : TaggedTF 1 :=
  .and (.and (.labPred 3 0 0) TaggedTF.top)
    (.and TaggedTF.top
      (.ex (.and (.isSingleton 0)
        (.and (.labPred 3 0 0)
          (.and
            (.and (.sub 0 1)
              (.neg (.ex (.and (.isSingleton 0)
                (.and (.labPred 3 0 0)
                  (.neg (TaggedTF.imp (.sub 0 2) (.sub 0 1))))))))
            (msoToTaggedTF ℓ numColors [(0, 0), (4, 0)] φ))))))

theorem toTreeFormula_queryToTaggedTF (ℓ numColors : ℕ) (φ : MSO2Formula numColors) :
    (queryToTaggedTF ℓ numColors φ).toTreeFormula ℓ (2 ^ numColors) =
      translateQuery ℓ φ.toMsoQuery := by
  have hbody := toTreeFormula_msoToTaggedTF (ℓ := ℓ) φ stkAgree_init
  simp only [queryToTaggedTF, translateQuery, MSO2Formula.toMsoQuery, Mso.Formula.allV,
    Mso.Formula.imp, Mso.Formula.or, List.finRange_succ, List.finRange_zero, List.map_cons,
    List.map_nil, TreeFormula.bigAnd, TaggedTF.toTreeFormula, TaggedTF.toTreeFormula_top,
    TaggedTF.toTreeFormula_imp, TreeFormula.imp, TreeFormula.or, translateFormula,
    predOfTag_eq_isVertCode, VarMap.init, VarMap.pushV, Fin.cons_zero, Fin.cons_succ,
    Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  rw [hbody]
  rfl

theorem toDTA_queryToTaggedTF (ℓ numColors : ℕ) (φ : MSO2Formula numColors) :
    (queryToTaggedTF ℓ numColors φ).toDTA ℓ (2 ^ numColors) = witnessDTA ℓ numColors φ := by
  unfold TaggedTF.toDTA witnessDTA Mso.queryDTA
  rw [toTreeFormula_queryToTaggedTF]

theorem valid_queryToTaggedTF (ℓ numColors : ℕ) (φ : MSO2Formula numColors) :
    (queryToTaggedTF ℓ numColors φ).Valid ℓ (2 ^ numColors) := by
  have hlv : 0 < 2 ^ numColors := Nat.two_pow_pos numColors
  exact ⟨⟨⟨hlv, by wr_omega, by wr_omega⟩, hlv⟩, hlv, hlv, ⟨hlv, by wr_omega, by wr_omega⟩,
    ⟨hlv, hlv, ⟨hlv, by wr_omega, by wr_omega⟩, hlv, hlv⟩, valid_msoToTaggedTF φ _⟩

/-- Structural AST size of an `MSO2Formula` (recursion measure for `emitMSO2Rec`). -/
def msoSize {numColors : ℕ} : MSO2Formula numColors → ℕ
  | .neg φ => 1 + msoSize φ
  | .and φ₁ φ₂ => 1 + msoSize φ₁ + msoSize φ₂
  | .existsV _ φ | .existsE _ φ | .existsVS _ φ | .existsES _ φ => 1 + msoSize φ
  | _ => 1

/-- Maximum extra stack depth pushed by an `MSO2Formula`. -/
def msoMaxPush {numColors : ℕ} : MSO2Formula numColors → ℕ
  | .neg φ => msoMaxPush φ
  | .and φ₁ φ₂ => max (msoMaxPush φ₁) (msoMaxPush φ₂)
  | .existsV _ φ | .existsE _ φ | .existsVS _ φ | .existsES _ φ => 1 + msoMaxPush φ
  | _ => 0

/-- Atom predicate on `MSO2Formula` (tags `0..6`). -/
def msoIsAtom {numColors : ℕ} : MSO2Formula numColors → Prop
  | .bot | .vEq _ _ | .eEq _ _ | .inc _ _ | .vMem _ _ | .eMem _ _ | .col _ _ => True
  | _ => False

instance {numColors : ℕ} (φ : MSO2Formula numColors) : Decidable (msoIsAtom φ) := by
  cases φ <;> unfold msoIsAtom <;> infer_instance

/-- Upper bound on time spent by `emitMSO2Rec` / `emitMSO2Atom` for formula `φ` at stack depth `d`. -/
def msoEmitCost (ℓ numColors : ℕ) (d : ℕ) : MSO2Formula numColors → ℕ
  | .bot => 120
  | .vEq _ _ | .eEq _ _ | .vMem _ _ | .eMem _ _ => 160 * d + 350
  | .inc _ _ => 160 * d + 4400 * (ℓ + 1) + 450
  | .col _ _ => 80 * d + 40 * numColors + 200 * 2 ^ numColors + 450
  | .neg φ => msoEmitCost ℓ numColors d φ + 250
  | .and φ₁ φ₂ => msoEmitCost ℓ numColors d φ₁ + msoEmitCost ℓ numColors d φ₂ + 300
  | .existsV _ φ | .existsE _ φ | .existsVS _ φ | .existsES _ φ =>
    msoEmitCost ℓ numColors (d + 1) φ + 450

end MsoToTaggedTF

/-! ## Section 2: Verified Stack Lookup (`dtaStkLookup`, `O(depth + 1)`) -/

section WramStkLookup

/-- Scans the flat `(sort, name)` stack `pStk[0..2*depth)` from top (`depth - 1`) down to bottom
(`0`), returning the tree-index `i < depth` of the innermost matching entry, or `depth` on miss. -/
wram_def dtaStkLookup (pStk, depth, sort, name) {
  i := 0
  while i < depth {
    idx := 2 * (depth - 1 - i)
    s := mem[pStk + idx]
    nm := mem[pStk + idx + 1]
    if s == sort {
      if nm == name {
        return i
      }
    }
    i := i + 1
  }
  return depth
}

def dtaStkLookupSpec (ws : ℕ) : Spec (List (ℕ × ℕ) × ℕ × ℕ) where
  pre := fun (stk, sort, name) args =>
    ⨆ pStk : ℕ,
      ⌜args = [pStk, stk.length, sort, name] ∧
        pStk + 2 * stk.length + 16 < 2 ^ ws ∧ sort < 2 ^ ws ∧ name < 2 ^ ws⌝ *
      Assn.list pStk (encodeStk stk)
  post := fun (stk, sort, name) args o =>
    ⨆ pStk : ℕ,
      ⌜args = [pStk, stk.length, sort, name] ∧
        o = match stkLookup stk sort name with | some i => i.1 | none => stk.length⌝ *
      Assn.list pStk (encodeStk stk)

private def stkLookupVal (stk : List (ℕ × ℕ)) (sort name : ℕ) : ℕ :=
  match stkLookup stk sort name with | some i => i.1 | none => stk.length

private lemma stkLookupVal_nil (sort name : ℕ) : stkLookupVal [] sort name = 0 := rfl

private lemma stkLookupVal_cons_hit {a : ℕ × ℕ} {as : List (ℕ × ℕ)} {sort name : ℕ}
    (h : a.1 = sort ∧ a.2 = name) : stkLookupVal (a :: as) sort name = 0 := by
  simp [stkLookupVal, stkLookup, h]

private lemma stkLookup_drop_spec (stk : List (ℕ × ℕ)) (sort name : ℕ) :
    ∀ k (hk : k ≤ stk.length),
      (∀ j (hj : j < k), ¬ ((stk[j]'(by wr_omega)).1 = sort ∧ (stk[j]'(by wr_omega)).2 = name)) →
      stkLookupVal stk sort name = k + stkLookupVal (stk.drop k) sort name := by
  induction stk with
  | nil =>
    intro k hk _
    have : k = 0 := by simp at hk; wr_omega
    subst this; rfl
  | cons a as ih =>
    intro k hk hno
    cases k with
    | zero => rw [List.drop_zero, Nat.zero_add]
    | succ k' =>
      have ha_ne : ¬ (a.1 = sort ∧ a.2 = name) := hno 0 (by wr_omega)
      have hsub := ih k' (by simp at hk; wr_omega) (fun j hj => hno (j + 1) (by wr_omega))
      have hstep : stkLookupVal (a :: as) sort name = 1 + stkLookupVal as sort name := by
        unfold stkLookupVal
        simp only [stkLookup, ha_ne, ↓reduceIte]
        cases stkLookup as sort name <;> simp [Nat.add_comm]
      rw [hstep, hsub, List.drop_succ_cons]
      wr_omega

private def StkNotFoundBefore (stk : List (ℕ × ℕ)) (sort name k : ℕ) : Prop :=
  ∃ (_ : k ≤ stk.length), ∀ j (hj : j < k), ¬ ((stk[j]'(by wr_omega)).1 = sort ∧ (stk[j]'(by wr_omega)).2 = name)

set_option maxHeartbeats 600000 in
theorem dtaStkLookup_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some dtaStkLookup) :
    Meets ws prog f ((dtaStkLookupSpec ws).withCost fun (stk, _, _) _ => 80 * stk.length + 30) := by
  sep_enter ⟨stk, sort, name⟩ with hws hsort hname
  sep_words
  have hlen : (encodeStk stk).length = 2 * stk.length := encodeStk_length stk
  have h1 : 1 < 2 ^ ws := by wr_omega
  have h2 : 2 < 2 ^ ws := by wr_omega
  sep_step -- i := 0
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ =>
    let k := st.1
    (⟨[pStk, stk.length, sort, name, k, st.2.1, st.2.2.1, st.2.2.2],
      StkNotFoundBefore stk sort name k,
      80 * (stk.length - k) + 16,
      [Assn.list pStk (encodeStk stk)]⟩ : SInv))
    (fun st => stk.length - st.1)
    from (0, 0, 0, 0) with st
  · rcases st with ⟨k, _, _, _⟩
    dsimp only at hinv hcond ⊢
    obtain ⟨hk_le, hno⟩ := hinv
    have hk_lt : k < stk.length := by wr_omega
    obtain ⟨hs_eq, hnm_eq⟩ := encodeStk_getElem stk hk_lt
    have hidx_lt : 2 * (stk.length - 1 - k) < (encodeStk stk).length := by rw [hlen]; wr_omega
    have hidx1_lt : 2 * (stk.length - 1 - k) + 1 < (encodeStk stk).length := by rw [hlen]; wr_omega
    sep_step -- idx
    sep_step -- s
    sep_step -- nm
    have hs_val : s = (stk[k]'hk_lt).1 := by rw [hs]; simp only [hidx]; exact hs_eq
    have hnm_val : nm = (stk[k]'hk_lt).2 := by rw [hnm]; simp only [hidx]; exact hnm_eq
    sep_step -- if s == sort
    · sep_step -- if nm == name
      · have hmatch : (stk[k]'hk_lt).1 = sort ∧ (stk[k]'hk_lt).2 = name :=
          ⟨hs_val.symm.trans hcond_1, hnm_val.symm.trans hcond_2⟩
        have hres : (match stkLookup stk sort name with | some i => i.1 | none => stk.length) = k := by
          change stkLookupVal stk sort name = k
          rw [stkLookup_drop_spec stk sort name k (by wr_omega) hno,
            List.drop_eq_getElem_cons hk_lt, stkLookupVal_cons_hit hmatch, Nat.add_zero]
        sep_step -- return i
      · have hne : ¬ ((stk[k]'hk_lt).1 = sort ∧ (stk[k]'hk_lt).2 = name) := by
          intro ⟨h1, h2⟩; wr_omega
        have hno' : StkNotFoundBefore stk sort name (k + 1) := by
          refine ⟨by wr_omega, fun j hj => ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjk | rfl
          · exact hno j hjk
          · exact hne
        sep_step -- skip
        sep_step -- i := i + 1
    · have hne : ¬ ((stk[k]'hk_lt).1 = sort ∧ (stk[k]'hk_lt).2 = name) := by
        intro ⟨h1, h2⟩; wr_omega
      have hno' : StkNotFoundBefore stk sort name (k + 1) := by
        refine ⟨by wr_omega, fun j hj => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjk | rfl
        · exact hno j hjk
        · exact hne
      sep_step -- skip
      sep_step -- i := i + 1
  · rcases st with ⟨k, _, _, _⟩
    dsimp only at hinv hcond ⊢
    obtain ⟨hk_le, hno⟩ := hinv
    have hk_eq : k = stk.length := by wr_omega
    subst hk_eq
    have hres : (match stkLookup stk sort name with | some i => i.1 | none => stk.length) = stk.length := by
      change stkLookupVal stk sort name = stk.length
      rw [stkLookup_drop_spec stk sort name stk.length le_rfl hno,
        List.drop_of_length_le le_rfl, stkLookupVal_nil, Nat.add_zero]
    sep_step -- return depth

end WramStkLookup

/-! ## Section 3: Verified Atomic `MSO2Formula` Emitter (`emitMSO2Atom`, tags `0..6`) -/

section WramEmitMSO2Atom

/-- Emits `(msoToTaggedTF ℓ numColors stk φ).encode` for any atomic `MSO2Formula` (tags `0..6`),
having already consumed `tag` from `pF`. -/
wram_def emitMSO2Atom (e1 e3 incP colP lkP : ℕ)
    (tag, pF, pFCur, pBuf, pos, pStk, depth, B, pow2C) {
  if tag == 0 {
    pos := e1(pBuf, pos, 0)
    return pos
  }
  fpos := mem[pFCur]
  a := mem[pF + fpos]
  b := mem[pF + fpos + 1]
  mem[pFCur] := fpos + 2
  if tag == 3 {
    ix := lkP(pStk, depth, 0, a)
    ie := lkP(pStk, depth, 1, b)
    if ix < depth {
      if ie < depth {
        pos := incP(pBuf, pos, B, ix, ie)
        return pos
      }
    }
    pos := e1(pBuf, pos, 0)
    return pos
  }
  if tag == 6 {
    ix := lkP(pStk, depth, 0, b)
    if ix < depth {
      pos := colP(pBuf, pos, pow2C, a, ix)
      return pos
    }
    pos := e1(pBuf, pos, 0)
    return pos
  }
  s1 := 0
  if tag == 2 {
    s1 := 1
  }
  if tag == 5 {
    s1 := 1
  }
  s2 := 0
  if tag == 2 {
    s2 := 1
  }
  if tag == 4 {
    s2 := 2
  }
  if tag == 5 {
    s2 := 3
  }
  i1 := lkP(pStk, depth, s1, a)
  i2 := lkP(pStk, depth, s2, b)
  if i1 < depth {
    if i2 < depth {
      pos := e3(pBuf, pos, 1, i1, i2)
      return pos
    }
  }
  pos := e1(pBuf, pos, 0)
  return pos
}

structure MSOEmitIn where
  ℓ : ℕ
  numColors : ℕ
  φ : MSO2Formula numColors
  preF : List ℕ
  sufF : List ℕ
  preBuf : List ℕ
  stk : List (ℕ × ℕ)
  extraStk : ℕ
  rBuf : ℕ

def emitMSO2AtomSpec (ws : ℕ) : Spec MSOEmitIn where
  pre := fun d args =>
    ⨆ (pF : ℕ) (pFCur : ℕ) (pBuf : ℕ) (pStk : ℕ),
      let code := (msoToTaggedTF d.ℓ d.numColors d.stk d.φ).encode
      let fullF := d.preF ++ d.φ.encode ++ d.sufF
      ⌜args = [d.φ.encode.headD 0, pF, pFCur, pBuf, d.preBuf.length,
          pStk, d.stk.length, d.ℓ + 1, 2 ^ d.numColors] ∧
        msoIsAtom d.φ ∧
        pBuf + d.preBuf.length + code.length + d.rBuf +
          3 ^ (d.ℓ + 1) + 2 ^ d.numColors + d.numColors + d.stk.length + 64 < 2 ^ ws ∧
        pStk + 2 * (d.stk.length + d.extraStk) + 16 < 2 ^ ws ∧
        fullF.length + 16 < 2 ^ ws⌝ *
      Assn.list pF fullF *
      (pFCur ↦ d.preF.length + 1) *
      Assn.list pBuf d.preBuf *
      Assn.block (pBuf + d.preBuf.length) (code.length + d.rBuf) *
      Assn.list pStk (encodeStk d.stk) *
      Assn.block (pStk + 2 * d.stk.length) (2 * d.extraStk)
  post := fun d args pos1 =>
    ⨆ (pF : ℕ) (pFCur : ℕ) (pBuf : ℕ) (pStk : ℕ),
      let code := (msoToTaggedTF d.ℓ d.numColors d.stk d.φ).encode
      let fullF := d.preF ++ d.φ.encode ++ d.sufF
      ⌜args = [d.φ.encode.headD 0, pF, pFCur, pBuf, d.preBuf.length,
          pStk, d.stk.length, d.ℓ + 1, 2 ^ d.numColors] ∧
        pos1 = d.preBuf.length + code.length⌝ *
      Assn.list pF fullF *
      (pFCur ↦ d.preF.length + d.φ.encode.length) *
      Assn.list pBuf (d.preBuf ++ code) *
      Assn.block (pBuf + (d.preBuf ++ code).length) d.rBuf *
      Assn.list pStk (encodeStk d.stk) *
      Assn.block (pStk + 2 * d.stk.length) (2 * d.extraStk)

private def cEmitInc (x : Σ n : ℕ, List ℕ × ℕ × Fin n × Fin n × ℕ) : ℕ :=
  4400 * (x.2.2.1 + 1) + 120

private def cEmitCol (x : Σ numColors n : ℕ, List ℕ × Fin numColors × Fin n × ℕ) : ℕ :=
  40 * x.1 + 200 * 2 ^ x.1 + 150

private lemma getElem_pre_mid_suf_atom {pre mid suf : List ℕ} {i : ℕ} (hi : i < mid.length) :
    (pre ++ mid ++ suf)[pre.length + i]'(by simp; wr_omega) = mid[i]'hi := by
  simp only [List.append_assoc, List.getElem_append_right (Nat.le_add_right pre.length i),
    Nat.add_sub_cancel_left, List.getElem_append_left hi]

set_option maxHeartbeats 1200000 in
theorem emitMSO2Atom_meets {ws : ℕ} {prog : Program} {f e1 e3 incP colP lkP : ℕ}
    (hp_proc : prog.procs[f]? = some (emitMSO2Atom e1 e3 incP colP lkP))
    (he1 : Meets ws prog e1 ((emit1Spec ws).withCost fun _ _ => 25))
    (he3 : Meets ws prog e3 ((emit3Spec ws).withCost fun _ _ => 45))
    (hinc : Meets ws prog incP ((emitIncSpec ws).withCost fun ⟨_, _, ℓ, _, _, _⟩ _ => 4400 * (ℓ + 1) + 120))
    (hcol : Meets ws prog colP ((emitColSpec ws).withCost fun ⟨numColors, _, _, _, _, _⟩ _ =>
      40 * numColors + 200 * 2 ^ numColors + 150))
    (hlk : Meets ws prog lkP ((dtaStkLookupSpec ws).withCost fun (stk, _, _) _ => 80 * stk.length + 30)) :
    Meets ws prog f ((emitMSO2AtomSpec ws).withCost fun d _ =>
      msoEmitCost d.ℓ d.numColors d.stk.length d.φ) := by
  change Meets ws prog incP ((emitIncSpec ws).withCost fun x _ => cEmitInc x) at hinc
  change Meets ws prog colP ((emitColSpec ws).withCost fun x _ => cEmitCol x) at hcol
  sep_enter d with hat hws hstk_ws hflen
  sep_words
  rcases d with ⟨ℓ, numColors, φ, preF, sufF, preBuf, stk, extraStk, rBuf⟩
  dsimp only at hat hws hstk_ws hflen hwords hwords_1 ⊢
  have h64 : 64 < 2 ^ ws := by
    have := Nat.zero_le (3 ^ (ℓ + 1)); have := Nat.zero_le (2 ^ numColors); wr_linarith
  have hws_buf : pBuf + preBuf.length + (msoToTaggedTF ℓ numColors stk φ).encode.length + rBuf + stk.length + 64 < 2 ^ ws := by
    have := Nat.zero_le (3 ^ (ℓ + 1)); have := Nat.zero_le (2 ^ numColors); wr_linarith
  have hws_inc : pBuf + preBuf.length + (msoToTaggedTF ℓ numColors stk φ).encode.length + rBuf + 3 ^ (ℓ + 1) + 64 < 2 ^ ws := by
    have := Nat.zero_le (2 ^ numColors); wr_linarith
  have hws_col : pBuf + preBuf.length + (msoToTaggedTF ℓ numColors stk φ).encode.length + rBuf + 2 ^ numColors + numColors + 64 < 2 ^ ws := by
    have := Nat.zero_le (3 ^ (ℓ + 1)); wr_linarith
  have h1 : 1 < 2 ^ ws := by wr_omega
  have h2 : 2 < 2 ^ ws := by wr_omega
  have h3 : 3 < 2 ^ ws := by wr_omega
  have h4 : 4 < 2 ^ ws := by wr_omega
  have h5 : 5 < 2 ^ ws := by wr_omega
  have h6 : 6 < 2 ^ ws := by wr_omega
  have hpreF_len : preF.length + 3 < 2 ^ ws := by simp only [List.length_append] at hflen; wr_omega
  cases φ with
  | bot =>
    simp only [MSO2Formula.encode, msoToTaggedTF, TaggedTF.encode, msoEmitCost, List.headD_cons] at hws hws_buf hflen hwords hwords_1 ⊢
    rw [show ([0] : List ℕ).length = 1 from rfl] at hws hws_buf ⊢
    repeat sep_step
  | inc x e =>
    simp only [MSO2Formula.encode, msoToTaggedTF, msoEmitCost, List.headD_cons] at hws hws_buf hws_inc hflen hwords hwords_1 ⊢
    have hfull_ne : preF ++ [3, x, e] ++ sufF ≠ [] := by simp
    have hpF_end : pF + (preF ++ [3, x, e] ++ sufF).length ≤ 2 ^ ws := hwords hfull_ne
    have hget1 : (preF ++ [3, x, e] ++ sufF)[preF.length + 1]'(by simp) = x :=
      getElem_pre_mid_suf_atom (mid := [3, x, e]) (i := 1) (by simp)
    have hget2 : (preF ++ [3, x, e] ++ sufF)[preF.length + 2]'(by simp) = e :=
      getElem_pre_mid_suf_atom (mid := [3, x, e]) (i := 2) (by simp)
    have hx_ws : x < 2 ^ ws := hwords_1 x (by simp)
    have he_ws : e < 2 ^ ws := hwords_1 e (by simp)
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    have ha_eq : a = x := by rw [ha]; simp only [hfpos]; exact hget1
    have hb_eq : b = e := by rw [hb]; simp only [hfpos, Nat.add_assoc]; exact hget2
    subst ha_eq; subst hb_eq
    rw [show preF.length + ([3, a, b] : List ℕ).length = fpos + 2 by simp [hfpos]]
    sep_step -- if tag == 3
    sep_step; sep_step; sep_step; sep_step -- ix := lkP(...), ie := lkP(...)
    cases hxL : stkLookup stk 0 a with
    | none =>
      cases heL : stkLookup stk 1 b <;>
        (simp only [hxL, heL, TaggedTF.encode] at hix hie hws hws_buf ⊢;
         rw [show ([0] : List ℕ).length = 1 from rfl] at hws hws_buf ⊢;
         repeat sep_step)
    | some ixV =>
      cases heL : stkLookup stk 1 b with
      | none =>
        simp only [hxL, heL, TaggedTF.encode] at hix hie hws hws_buf ⊢
        rw [show ([0] : List ℕ).length = 1 from rfl] at hws hws_buf ⊢
        have hix_lt : ixV.1 < stk.length := ixV.2
        repeat sep_step
      | some ieV =>
        simp only [hxL, heL] at hix hie hws hws_buf hws_inc ⊢
        subst hix; subst hie
        have hix_lt : ixV.1 < stk.length := ixV.2
        have hie_lt : ieV.1 < stk.length := ieV.2
        have hcInc : cEmitInc ⟨stk.length, preBuf, ℓ, ixV, ieV, rBuf⟩ = 4400 * (ℓ + 1) + 120 := rfl
        sep_step; sep_step; sep_step; sep_step
        sep_step from ⟨stk.length, preBuf, ℓ, ixV, ieV, rBuf⟩
        sep_step
  | col c x =>
    simp only [MSO2Formula.encode, msoToTaggedTF, msoEmitCost, List.headD_cons] at hws hws_buf hws_col hflen hwords hwords_1 ⊢
    have hfull_ne : preF ++ [6, c.1, x] ++ sufF ≠ [] := by simp
    have hpF_end : pF + (preF ++ [6, c.1, x] ++ sufF).length ≤ 2 ^ ws := hwords hfull_ne
    have hget1 : (preF ++ [6, c.1, x] ++ sufF)[preF.length + 1]'(by simp) = c.1 :=
      getElem_pre_mid_suf_atom (mid := [6, c.1, x]) (i := 1) (by simp)
    have hget2 : (preF ++ [6, c.1, x] ++ sufF)[preF.length + 2]'(by simp) = x :=
      getElem_pre_mid_suf_atom (mid := [6, c.1, x]) (i := 2) (by simp)
    have hx_ws : x < 2 ^ ws := hwords_1 x (by simp)
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    have ha_eq : a = c.1 := by rw [ha]; simp only [hfpos]; exact hget1
    have hb_eq : b = x := by rw [hb]; simp only [hfpos, Nat.add_assoc]; exact hget2
    subst hb_eq
    rw [show preF.length + ([6, c.1, b] : List ℕ).length = fpos + 2 by simp [hfpos]]
    sep_step; sep_step; sep_step; sep_step; sep_step -- skip tag == 3, enter tag == 6, ix := lkP(...)
    cases hxL : stkLookup stk 0 b with
    | none =>
      simp only [hxL, TaggedTF.encode] at hix hws hws_buf ⊢
      rw [show ([0] : List ℕ).length = 1 from rfl] at hws hws_buf ⊢
      repeat sep_step
    | some ixV =>
      simp only [hxL] at hix hws hws_buf hws_col ⊢
      subst hix
      have hix_lt : ixV.1 < stk.length := ixV.2
      have hcCol : cEmitCol ⟨numColors, stk.length, preBuf, c, ixV, rBuf⟩ =
          40 * numColors + 200 * 2 ^ numColors + 150 := rfl
      sep_step; sep_step; sep_step -- seq_assoc, if ix < depth, seq_assoc
      sep_step from ⟨numColors, stk.length, preBuf, c, ixV, rBuf⟩
      sep_step
  | vEq x y =>
    simp only [MSO2Formula.encode, msoToTaggedTF, msoEmitCost, List.headD_cons] at hws hws_buf hflen hwords hwords_1 ⊢
    have hfull_ne : preF ++ [1, x, y] ++ sufF ≠ [] := by simp
    have hpF_end : pF + (preF ++ [1, x, y] ++ sufF).length ≤ 2 ^ ws := hwords hfull_ne
    have hget1 : (preF ++ [1, x, y] ++ sufF)[preF.length + 1]'(by simp) = x :=
      getElem_pre_mid_suf_atom (mid := [1, x, y]) (i := 1) (by simp)
    have hget2 : (preF ++ [1, x, y] ++ sufF)[preF.length + 2]'(by simp) = y :=
      getElem_pre_mid_suf_atom (mid := [1, x, y]) (i := 2) (by simp)
    have hx_ws : x < 2 ^ ws := hwords_1 x (by simp)
    have hy_ws : y < 2 ^ ws := hwords_1 y (by simp)
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    have ha_eq : a = x := by rw [ha]; simp only [hfpos]; exact hget1
    have hb_eq : b = y := by rw [hb]; simp only [hfpos, Nat.add_assoc]; exact hget2
    subst ha_eq; subst hb_eq
    rw [show preF.length + ([1, a, b] : List ℕ).length = fpos + 2 by simp [hfpos]]
    iterate 16 sep_step
    sep_step from (stk, 0, a)
    sep_step from (stk, 0, b)
    cases h1L : stkLookup stk 0 a with
    | none =>
      cases h2L : stkLookup stk 0 b <;>
        (simp only [h1L, h2L, TaggedTF.encode] at hi1 hi2 hws hws_buf ⊢;
         rw [show ([0] : List ℕ).length = 1 from rfl] at hws hws_buf ⊢;
         repeat sep_step)
    | some ixV =>
      cases h2L : stkLookup stk 0 b with
      | none =>
        simp only [h1L, h2L, TaggedTF.encode] at hi1 hi2 hws hws_buf ⊢
        rw [show ([0] : List ℕ).length = 1 from rfl] at hws hws_buf ⊢
        have hix_lt : ixV.1 < stk.length := ixV.2
        repeat sep_step
      | some iyV =>
        simp only [h1L, h2L, TaggedTF.encode] at hi1 hi2 hws hws_buf ⊢
        subst hi1; subst hi2
        rw [show ([1, ixV.1, iyV.1] : List ℕ).length = 3 from rfl] at hws hws_buf ⊢
        have hix_lt : ixV.1 < stk.length := ixV.2
        have hiy_lt : iyV.1 < stk.length := iyV.2
        repeat sep_step
  | eEq e₁ e₂ =>
    simp only [MSO2Formula.encode, msoToTaggedTF, msoEmitCost, List.headD_cons] at hws hws_buf hflen hwords hwords_1 ⊢
    have hfull_ne : preF ++ [2, e₁, e₂] ++ sufF ≠ [] := by simp
    have hpF_end : pF + (preF ++ [2, e₁, e₂] ++ sufF).length ≤ 2 ^ ws := hwords hfull_ne
    have hget1 : (preF ++ [2, e₁, e₂] ++ sufF)[preF.length + 1]'(by simp) = e₁ :=
      getElem_pre_mid_suf_atom (mid := [2, e₁, e₂]) (i := 1) (by simp)
    have hget2 : (preF ++ [2, e₁, e₂] ++ sufF)[preF.length + 2]'(by simp) = e₂ :=
      getElem_pre_mid_suf_atom (mid := [2, e₁, e₂]) (i := 2) (by simp)
    have he1_ws : e₁ < 2 ^ ws := hwords_1 e₁ (by simp)
    have he2_ws : e₂ < 2 ^ ws := hwords_1 e₂ (by simp)
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    have ha_eq : a = e₁ := by rw [ha]; simp only [hfpos]; exact hget1
    have hb_eq : b = e₂ := by rw [hb]; simp only [hfpos, Nat.add_assoc]; exact hget2
    subst ha_eq; subst hb_eq
    rw [show preF.length + ([2, a, b] : List ℕ).length = fpos + 2 by simp [hfpos]]
    iterate 16 sep_step
    sep_step from (stk, 1, a)
    sep_step from (stk, 1, b)
    cases h1L : stkLookup stk 1 a with
    | none =>
      cases h2L : stkLookup stk 1 b <;>
        (simp only [h1L, h2L, TaggedTF.encode] at hi1 hi2 hws hws_buf ⊢;
         rw [show ([0] : List ℕ).length = 1 from rfl] at hws hws_buf ⊢;
         repeat sep_step)
    | some i1V =>
      cases h2L : stkLookup stk 1 b with
      | none =>
        simp only [h1L, h2L, TaggedTF.encode] at hi1 hi2 hws hws_buf ⊢
        rw [show ([0] : List ℕ).length = 1 from rfl] at hws hws_buf ⊢
        have hi1_lt : i1V.1 < stk.length := i1V.2
        repeat sep_step
      | some i2V =>
        simp only [h1L, h2L, TaggedTF.encode] at hi1 hi2 hws hws_buf ⊢
        subst hi1; subst hi2
        rw [show ([1, i1V.1, i2V.1] : List ℕ).length = 3 from rfl] at hws hws_buf ⊢
        have hi1_lt : i1V.1 < stk.length := i1V.2
        have hi2_lt : i2V.1 < stk.length := i2V.2
        repeat sep_step
  | vMem x X =>
    simp only [MSO2Formula.encode, msoToTaggedTF, msoEmitCost, List.headD_cons] at hws hws_buf hflen hwords hwords_1 ⊢
    have hfull_ne : preF ++ [4, x, X] ++ sufF ≠ [] := by simp
    have hpF_end : pF + (preF ++ [4, x, X] ++ sufF).length ≤ 2 ^ ws := hwords hfull_ne
    have hget1 : (preF ++ [4, x, X] ++ sufF)[preF.length + 1]'(by simp) = x :=
      getElem_pre_mid_suf_atom (mid := [4, x, X]) (i := 1) (by simp)
    have hget2 : (preF ++ [4, x, X] ++ sufF)[preF.length + 2]'(by simp) = X :=
      getElem_pre_mid_suf_atom (mid := [4, x, X]) (i := 2) (by simp)
    have hx_ws : x < 2 ^ ws := hwords_1 x (by simp)
    have hX_ws : X < 2 ^ ws := hwords_1 X (by simp)
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    have ha_eq : a = x := by rw [ha]; simp only [hfpos]; exact hget1
    have hb_eq : b = X := by rw [hb]; simp only [hfpos, Nat.add_assoc]; exact hget2
    subst ha_eq; subst hb_eq
    rw [show preF.length + ([4, a, b] : List ℕ).length = fpos + 2 by simp [hfpos]]
    iterate 16 sep_step
    sep_step from (stk, 0, a)
    sep_step from (stk, 2, b)
    cases h1L : stkLookup stk 0 a with
    | none =>
      cases h2L : stkLookup stk 2 b <;>
        (simp only [h1L, h2L, TaggedTF.encode] at hi1 hi2 hws hws_buf ⊢;
         rw [show ([0] : List ℕ).length = 1 from rfl] at hws hws_buf ⊢;
         repeat sep_step)
    | some ixV =>
      cases h2L : stkLookup stk 2 b with
      | none =>
        simp only [h1L, h2L, TaggedTF.encode] at hi1 hi2 hws hws_buf ⊢
        rw [show ([0] : List ℕ).length = 1 from rfl] at hws hws_buf ⊢
        have hix_lt : ixV.1 < stk.length := ixV.2
        repeat sep_step
      | some iXV =>
        simp only [h1L, h2L, TaggedTF.encode] at hi1 hi2 hws hws_buf ⊢
        subst hi1; subst hi2
        rw [show ([1, ixV.1, iXV.1] : List ℕ).length = 3 from rfl] at hws hws_buf ⊢
        have hix_lt : ixV.1 < stk.length := ixV.2
        have hiX_lt : iXV.1 < stk.length := iXV.2
        repeat sep_step
  | eMem e Y =>
    simp only [MSO2Formula.encode, msoToTaggedTF, msoEmitCost, List.headD_cons] at hws hws_buf hflen hwords hwords_1 ⊢
    have hfull_ne : preF ++ [5, e, Y] ++ sufF ≠ [] := by simp
    have hpF_end : pF + (preF ++ [5, e, Y] ++ sufF).length ≤ 2 ^ ws := hwords hfull_ne
    have hget1 : (preF ++ [5, e, Y] ++ sufF)[preF.length + 1]'(by simp) = e :=
      getElem_pre_mid_suf_atom (mid := [5, e, Y]) (i := 1) (by simp)
    have hget2 : (preF ++ [5, e, Y] ++ sufF)[preF.length + 2]'(by simp) = Y :=
      getElem_pre_mid_suf_atom (mid := [5, e, Y]) (i := 2) (by simp)
    have he_ws : e < 2 ^ ws := hwords_1 e (by simp)
    have hY_ws : Y < 2 ^ ws := hwords_1 Y (by simp)
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    have ha_eq : a = e := by rw [ha]; simp only [hfpos]; exact hget1
    have hb_eq : b = Y := by rw [hb]; simp only [hfpos, Nat.add_assoc]; exact hget2
    subst ha_eq; subst hb_eq
    rw [show preF.length + ([5, a, b] : List ℕ).length = fpos + 2 by simp [hfpos]]
    iterate 16 sep_step
    sep_step from (stk, 1, a)
    sep_step from (stk, 3, b)
    cases h1L : stkLookup stk 1 a with
    | none =>
      cases h2L : stkLookup stk 3 b <;>
        (simp only [h1L, h2L, TaggedTF.encode] at hi1 hi2 hws hws_buf ⊢;
         rw [show ([0] : List ℕ).length = 1 from rfl] at hws hws_buf ⊢;
         repeat sep_step)
    | some ieV =>
      cases h2L : stkLookup stk 3 b with
      | none =>
        simp only [h1L, h2L, TaggedTF.encode] at hi1 hi2 hws hws_buf ⊢
        rw [show ([0] : List ℕ).length = 1 from rfl] at hws hws_buf ⊢
        have hie_lt : ieV.1 < stk.length := ieV.2
        repeat sep_step
      | some iYV =>
        simp only [h1L, h2L, TaggedTF.encode] at hi1 hi2 hws hws_buf ⊢
        subst hi1; subst hi2
        rw [show ([1, ieV.1, iYV.1] : List ℕ).length = 3 from rfl] at hws hws_buf ⊢
        have hie_lt : ieV.1 < stk.length := ieV.2
        have hiY_lt : iYV.1 < stk.length := iYV.2
        repeat sep_step
  | neg _ | and _ _ | existsV _ _ | existsE _ _ | existsVS _ _ | existsES _ _ =>
    exact False.elim hat

end WramEmitMSO2Atom

end MinorDecomp.Dyn
