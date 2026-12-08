module

public import MinorDecomp.Dyn.WramWitnessAut

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Computable Horner-Ordered Witness Automaton (`[KPS, Claim B.2]`)

Defines the witness automaton whose local colourings are listed by the computable Horner
base-`(ℓ + 1)` enumeration `hornerLocalCols ℓ`, which matches `witEncodeLocalCol`
(`WramWitnessAut.lean`).

Proves:
* `hornerEncodeLocalCol` / `hornerDecodeLocalCol` form an exact bijection between `LocalCol ℓ`
  and `0 .. (ℓ + 1)^(ℓ + 1) - 1`;
* `hornerWitnessAutomaton ℓ numColors vcol φ` is symmetric (`hornerWitnessAutomaton_isSymmetric`);
* `horner_claim_B_2`: exact `[KPS, Claim B.2]` root witness theorem for `hornerWitnessAutomaton`,
  derived directly from `subTree_validTreeEncoding` (`WitnessAutomaton.lean`);
* `witStateRep`: exact flat Word-RAM array encoding of `WitnessStateOf ℓ Q` of length
  `(ℓ + 1)^(ℓ + 1) * (1 + Q)`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open MinorDecomp.Mso

/-! ## Section 1: Computable Horner Base-`B` Bijection on `LocalCol ℓ` -/

section HornerLocalCol

/-- Number of local colourings `LocalCol ℓ`: `(ℓ + 1)^(ℓ + 1)`. -/
def localColCount (ℓ : ℕ) : ℕ := (ℓ + 1) ^ (ℓ + 1)

/-- Decode a base-`(ℓ + 1)` integer `idx < (ℓ + 1)^(ℓ + 1)` into a `LocalCol ℓ`. -/
def hornerDecodeLocalCol (ℓ idx : ℕ) : LocalCol ℓ :=
  fun i => ⟨(idx / (ℓ + 1) ^ (ℓ - i.1)) % (ℓ + 1), Nat.mod_lt _ (Nat.succ_pos ℓ)⟩

/-- List of digits of `π : LocalCol ℓ` in index order `0, 1, ..., ℓ`. -/
def localColDigits (ℓ : ℕ) (π : LocalCol ℓ) : List ℕ :=
  (List.finRange (ℓ + 1)).map fun i => (π i).1

lemma localColDigits_length (ℓ : ℕ) (π : LocalCol ℓ) :
    (localColDigits ℓ π).length = ℓ + 1 := by
  simp [localColDigits]

lemma localColDigits_getD (ℓ : ℕ) (π : LocalCol ℓ) (i : Fin (ℓ + 1)) :
    (localColDigits ℓ π).getD i.1 0 = (π i).1 := by
  rw [List.getD_eq_getElem _ _ (by rw [localColDigits_length]; exact i.2)]
  simp [localColDigits]

/-- Horner base-`(ℓ + 1)` index of `π : LocalCol ℓ` in `0 .. (ℓ + 1)^(ℓ + 1) - 1`. -/
def hornerEncodeLocalCol (ℓ : ℕ) (π : LocalCol ℓ) : ℕ :=
  hornerBaseB (ℓ + 1) (localColDigits ℓ π) (ℓ + 1)

lemma hornerEncodeLocalCol_lt (ℓ : ℕ) (π : LocalCol ℓ) :
    hornerEncodeLocalCol ℓ π < localColCount ℓ := by
  unfold hornerEncodeLocalCol localColCount
  refine hornerBaseB_lt_pow (ℓ + 1) (localColDigits ℓ π) ?_ (ℓ + 1) (by simp [localColDigits_length])
  intro i hi
  rw [localColDigits_length] at hi
  rw [localColDigits_getD ℓ π ⟨i, hi⟩]
  exact (π ⟨i, hi⟩).2

private lemma hornerBaseB_div_pow (B : ℕ) (hB : 0 < B) (pi : List ℕ)
    (hpi : ∀ j < pi.length, pi.getD j 0 < B) :
    ∀ k ≤ pi.length, ∀ i < k,
      (hornerBaseB B pi k / B ^ (k - 1 - i)) % B = pi.getD i 0 := by
  intro k hk
  induction k with
  | zero => intro i hi; wr_omega
  | succ k ih =>
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hik | rfl
    · have hexp : k + 1 - 1 - i = (k - 1 - i) + 1 := by wr_omega
      rw [hexp, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      dsimp only [hornerBaseB]
      have hdk : pi.getD k 0 < B := hpi k (by wr_omega)
      rw [Nat.mul_comm _ B, Nat.mul_add_div hB, Nat.div_eq_of_lt hdk, Nat.add_zero]
      exact ih (by wr_omega) i hik
    · have hexp : i + 1 - 1 - i = 0 := by wr_omega
      rw [hexp, Nat.pow_zero, Nat.div_one]
      dsimp only [hornerBaseB]
      have hdk : pi.getD i 0 < B := hpi i (by wr_omega)
      rw [Nat.mul_comm _ B, Nat.mul_add_mod, Nat.mod_eq_of_lt hdk]

theorem hornerDecode_hornerEncode (ℓ : ℕ) (π : LocalCol ℓ) :
    hornerDecodeLocalCol ℓ (hornerEncodeLocalCol ℓ π) = π := by
  funext i
  apply Fin.ext
  dsimp only [hornerDecodeLocalCol, hornerEncodeLocalCol]
  have h := hornerBaseB_div_pow (ℓ + 1) (Nat.succ_pos ℓ) (localColDigits ℓ π)
    (fun j hj => by
      rw [localColDigits_length] at hj
      rw [localColDigits_getD ℓ π ⟨j, hj⟩]
      exact (π ⟨j, hj⟩).2)
    (ℓ + 1) (by rw [localColDigits_length]) i.1 i.2
  have heq : ℓ + 1 - 1 - i.1 = ℓ - i.1 := by wr_omega
  rw [heq] at h
  rw [h, localColDigits_getD]

/-- Computable list of all `LocalCol ℓ` in Horner base-`(ℓ + 1)` order. -/
def hornerLocalCols (ℓ : ℕ) : List (LocalCol ℓ) :=
  (List.range (localColCount ℓ)).map (hornerDecodeLocalCol ℓ)

lemma mem_hornerLocalCols (ℓ : ℕ) (π : LocalCol ℓ) : π ∈ hornerLocalCols ℓ := by
  unfold hornerLocalCols
  exact List.mem_map.mpr ⟨hornerEncodeLocalCol ℓ π,
    List.mem_range.mpr (hornerEncodeLocalCol_lt ℓ π), hornerDecode_hornerEncode ℓ π⟩

end HornerLocalCol

/-! ## Section 2: Computable Horner-Ordered Witness Automaton & `[KPS, Claim B.2]` -/

section HornerWitnessAutomaton

/-- Canonical `List ℕ` serialization of `(Y, q)` in computable Horner order `0 .. (ℓ + 1)^(ℓ + 1) - 1`. -/
def hornerChildKey {ℓ numStates : ℕ} (Y : Finset ℕ) (q : WitnessStateOf ℓ numStates) : List ℕ :=
  let cols := hornerLocalCols ℓ
  let qs := List.finRange numStates
  [Y.card] ++ Y.sort (· ≤ ·) ++
  cols.map (fun π => (q.base π).1) ++
  cols.flatMap (fun π => qs.flatMap fun s => optNatKey (q.wit π s))

lemma hornerChildKey_injective {ℓ numStates : ℕ} :
    Function.Injective (fun p : Finset ℕ × WitnessStateOf ℓ numStates =>
      hornerChildKey p.1 p.2) := by
  rintro ⟨Y₁, q₁⟩ ⟨Y₂, q₂⟩ heq
  unfold hornerChildKey at heq
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq] at heq
  obtain ⟨hcard, hrest⟩ := heq
  have hYlen : (Y₁.sort (· ≤ ·)).length = (Y₂.sort (· ≤ ·)).length := by
    simp [Finset.length_sort, hcard]
  obtain ⟨hYsort, hrest2⟩ := List.append_inj hrest hYlen
  have hY : Y₁ = Y₂ := by
    ext v; rw [← Finset.mem_sort (· ≤ ·), hYsort, Finset.mem_sort (· ≤ ·)]
  have hblen : ((hornerLocalCols ℓ).map fun π => (q₁.base π).1).length =
      ((hornerLocalCols ℓ).map fun π => (q₂.base π).1).length := by simp
  obtain ⟨hbase_map, hwit_flat⟩ := List.append_inj hrest2 hblen
  have hbase : q₁.base = q₂.base := by
    funext π
    obtain ⟨i, hi, hπ⟩ := List.getElem_of_mem (mem_hornerLocalCols ℓ π)
    have h1 := congrArg (fun l => l[i]?) hbase_map
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
      Option.some.injEq, hπ] at h1
    exact Fin.ext h1
  have hwit : q₁.wit = q₂.wit := by
    have hflat_inj : ∀ {α : Type} (L : List α) (f g : α → List ℕ) (k : ℕ),
        (∀ x ∈ L, (f x).length = k) → (∀ x ∈ L, (g x).length = k) →
        L.flatMap f = L.flatMap g → ∀ x ∈ L, f x = g x := by
      intro α L f g k hf hg he x hx
      induction L with
      | nil => cases hx
      | cons a as ih =>
        simp only [List.flatMap_cons] at he
        have ha_len : (f a).length = (g a).length := by
          rw [hf a List.mem_cons_self, hg a List.mem_cons_self]
        obtain ⟨hfa, hrest⟩ := List.append_inj he ha_len
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact hfa
        · exact ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
            (fun y hy => hg y (List.mem_cons_of_mem _ hy)) hrest hmem
    have hinner : ∀ (q : WitnessStateOf ℓ numStates) (π : LocalCol ℓ),
        ((List.finRange numStates).flatMap fun s => optNatKey (q.wit π s)).length = 2 * numStates := by
      intro q π
      have h2 : ∀ (qs : List (Fin numStates)),
          (qs.flatMap fun s => optNatKey (q.wit π s)).length = 2 * qs.length := by
        intro qs; induction qs with
        | nil => rfl
        | cons s ss ihs =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons, ihs]
          have : (optNatKey (q.wit π s)).length = 2 := by cases q.wit π s <;> rfl
          wr_omega
      rw [h2, List.length_finRange]
    have hper_pi := hflat_inj (hornerLocalCols ℓ)
      (fun π => (List.finRange numStates).flatMap fun s => optNatKey (q₁.wit π s))
      (fun π => (List.finRange numStates).flatMap fun s => optNatKey (q₂.wit π s))
      (2 * numStates) (fun π _ => hinner q₁ π) (fun π _ => hinner q₂ π) hwit_flat
    funext π s
    have hper_s := hflat_inj (List.finRange numStates)
      (fun t => optNatKey (q₁.wit π t)) (fun t => optNatKey (q₂.wit π t)) 2
      (fun t _ => by cases q₁.wit π t <;> rfl) (fun t _ => by cases q₂.wit π t <;> rfl)
      (hper_pi π (mem_hornerLocalCols ℓ π)) s (List.mem_finRange s)
    exact optNatKey_injective hper_s
  exact Prod.ext hY (WitnessStateOf.ext hbase hwit)

/-- Strict asymmetric child tie-breaking order in computable Horner order. -/
def hornerChildLt {ℓ numStates : ℕ}
    (p₁ p₂ : Finset ℕ × WitnessStateOf ℓ numStates) : Bool :=
  listNatLt (hornerChildKey p₁.1 p₁.2) (hornerChildKey p₂.1 p₂.2)

lemma hornerChildLt_asymm {ℓ numStates : ℕ}
    {p₁ p₂ : Finset ℕ × WitnessStateOf ℓ numStates}
    (h : hornerChildLt p₁ p₂ = true) : hornerChildLt p₂ p₁ = false :=
  listNatLt_asymm h

lemma hornerChildLt_eq_of_not_both {ℓ numStates : ℕ}
    {p₁ p₂ : Finset ℕ × WitnessStateOf ℓ numStates}
    (h1 : hornerChildLt p₁ p₂ = false) (h2 : hornerChildLt p₂ p₁ = false) : p₁ = p₂ :=
  hornerChildKey_injective (listNatLt_eq_of_not_both h1 h2)

/-- Computable Horner-ordered witness automaton over an abstract DTA `A`. -/
noncomputable def hornerWitnessAutomatonOf (ℓ numColors : ℕ) (vcol : ℕ → Fin (2 ^ numColors))
    (A : Mso.DTA (Fin (treeAlphabetSize ℓ (2 ^ numColors) 1) × (Fin 1 → Bool))) :
    DetTDAutomaton ℓ (WitnessStateOf ℓ A.numStates) where
  accept q := (extractWitnessOf A q).isSome = true
  init := witnessInitOf ℓ numColors vcol A
  trans B X Y Z J q₁ q₂opt :=
    match q₂opt with
    | none => witnessTransOrderedOf ℓ numColors vcol A B X Y ∅ J q₁ none
    | some q₂ =>
      if hornerChildLt (Z, q₂) (Y, q₁) then
        witnessTransOrderedOf ℓ numColors vcol A B X Z Y J q₂ (some q₁)
      else
        witnessTransOrderedOf ℓ numColors vcol A B X Y Z J q₁ (some q₂)

theorem hornerWitnessAutomatonOf_isSymmetric (ℓ numColors : ℕ) (vcol : ℕ → Fin (2 ^ numColors))
    (A : Mso.DTA (Fin (treeAlphabetSize ℓ (2 ^ numColors) 1) × (Fin 1 → Bool))) :
    (hornerWitnessAutomatonOf ℓ numColors vcol A).IsSymmetric := by
  intro B X Y Z J q₁ q₂
  dsimp only [hornerWitnessAutomatonOf]
  by_cases h1 : hornerChildLt (Z, q₂) (Y, q₁) = true
  · have h2 : hornerChildLt (Y, q₁) (Z, q₂) = false := hornerChildLt_asymm h1
    simp [h1, h2]
  · have h1' : hornerChildLt (Z, q₂) (Y, q₁) = false := Bool.eq_false_iff.mpr h1
    by_cases h2 : hornerChildLt (Y, q₁) (Z, q₂) = true
    · simp [h1', h2]
    · have h2' : hornerChildLt (Y, q₁) (Z, q₂) = false := Bool.eq_false_iff.mpr h2
      rcases Prod.mk.inj (hornerChildLt_eq_of_not_both h1' h2') with ⟨rfl, rfl⟩
      simp [h1']

/-- Horner-ordered witness automaton for `(ℓ, numColors, vcol, φ)`. -/
noncomputable def hornerWitnessAutomaton (ℓ numColors : ℕ) (vcol : ℕ → Fin (2 ^ numColors))
    (φ : MSO2Formula numColors) : DetTDAutomaton ℓ (WitnessState ℓ numColors φ) :=
  hornerWitnessAutomatonOf ℓ numColors vcol (witnessDTA ℓ numColors φ)

theorem hornerWitnessAutomaton_isSymmetric (ℓ numColors : ℕ) (vcol : ℕ → Fin (2 ^ numColors))
    (φ : MSO2Formula numColors) :
    (hornerWitnessAutomaton ℓ numColors vcol φ).IsSymmetric :=
  hornerWitnessAutomatonOf_isSymmetric ℓ numColors vcol (witnessDTA ℓ numColors φ)

/-- Exact run specification for `hornerWitnessAutomatonOf` at every node `x` and local colouring `π`. -/
theorem hornerWitnessAutomatonOf_run_spec {V : Type*} [Fintype V] [DecidableEq V]
    {ℓ numColors : ℕ} {vcol : ℕ → Fin (2 ^ numColors)}
    (A : Mso.DTA (Fin (treeAlphabetSize ℓ (2 ^ numColors) 1) × (Fin 1 → Bool)))
    {BG : BoundariedGraph} {BT : BoundariedTD V}
    (hBT : BT.IsBoundariedTD BG) (hbin : BT.tree.IsBinary)
    {ρ : V → WitnessStateOf ℓ A.numStates}
    (hrun : (hornerWitnessAutomatonOf ℓ numColors vcol A).IsRun BT hBT ρ) :
    let lt : V → V → Bool := fun y z => hornerChildLt (BT.bAdhesion y, ρ y) (BT.bAdhesion z, ρ z)
    let st := subTree BT ℓ numColors vcol lt
    let vp := subVertPos BT lt
    ∀ (x : V) (π : LocalCol ℓ),
      (ρ x).base π = A.run ((st x π).tag (fun _ _ => false)) ∧
      (∀ (q : Fin A.numStates) (a : ℕ),
        (ρ x).wit π q = some a ↔
          a ∈ BT.bComponent x ∧
          A.run ((st x π).tag (fun _ p => decide (p = vp x a))) = q ∧
          ∀ b ∈ BT.bComponent x,
            A.run ((st x π).tag (fun _ p => decide (p = vp x b))) = q → a ≤ b) := by
  intro lt st vp
  have hasymm : ∀ a b, lt a b = true → lt b a = false := fun a b h => hornerChildLt_asymm h
  have hsym := hornerWitnessAutomatonOf_isSymmetric ℓ numColors vcol A
  suffices hmain : ∀ (h : ℕ) (x : V) (π : LocalCol ℓ), BT.tree.height x ≤ h →
      (ρ x).base π = A.run ((st x π).tag (fun _ _ => false)) ∧
      (∀ (q : Fin A.numStates) (a : ℕ),
        (ρ x).wit π q = some a ↔
          a ∈ BT.bComponent x ∧
          A.run ((st x π).tag (fun _ p => decide (p = vp x a))) = q ∧
          ∀ b ∈ BT.bComponent x,
            A.run ((st x π).tag (fun _ p => decide (p = vp x b))) = q → a ≤ b) by
    intro x π; exact hmain (BT.tree.height x) x π le_rfl
  intro h
  induction h with
  | zero =>
    intro x _ hx
    have := BT.tree.one_le_height x; wr_omega
  | succ h ih =>
    intro x π hx
    have hch_lt : ∀ y ∈ BT.tree.children x, BT.tree.height y < BT.tree.height x := fun y hy => by
      have hle := Finset.le_sup (f := BT.tree.height) hy
      rw [BT.tree.height_eq_succ_sup_children ⟨y, hy⟩]; wr_omega
    have hspec := orderedChildren_spec hbin hasymm x
    have hpart := bComponent_partition hBT x
    have hst_unfold : st x π = encodeSubTD BT ℓ numColors vcol lt (h + 1) x π :=
      encodeSubTD_congr hbin ℓ numColors vcol hasymm le_rfl hx
    have hvp_unfold : ∀ a, vp x a = subVertPosAux BT lt (h + 1) x a := fun a =>
      subVertPosAux_congr hbin hasymm le_rfl hx
    let colMap := extendLocalCol ℓ (BT.bag x) (BT.bAdhesion x) π
    let bagCode := codeBag (k := ℓ) (lv := 2 ^ numColors) (le := 1)
      (bagStateLocal ℓ (BT.bag x) (BT.bAdhesion x) colMap)
    let items := localAttachCodes ℓ numColors vcol (BT.bag x) (BT.bAdhesion x) (BT.edges x) colMap
    let f0 : Fin 1 → Bool := fun _ => false
    have hborn_run : ∀ a ∈ BT.bag x \ BT.bAdhesion x,
        A.run ((chainOfCodes (items.map Prod.snd)).tag
          (fun _ p => decide (p = List.replicate (natIdxOf a ((BT.bag x \ BT.bAdhesion x).sort (· ≤ ·))) false))) =
        runChainMark A a items := by
      intro a ha
      wr_set born := (BT.bag x \ BT.bAdhesion x).sort (· ≤ ·) with hborn_def
      have ha_born : a ∈ born := (Finset.mem_sort _).mpr ha
      have hk_born : natIdxOf a born < born.length := natIdxOf_lt ha_born
      have hlen_items : items.length = born.length + (sortedEdgePairs (BT.edges x)).length := by
        simp [items, localAttachCodes, hborn_def]
      refine runChainMark_eq_run A a items (natIdxOf a born) (by wr_omega) fun i hi => ?_
      have hi' : i < (born.map (fun v => (some v, codeVert (colMap v) (vcol v))) ++
          (sortedEdgePairs (BT.edges x)).map
            (fun p : ℕ × ℕ => (none, codeEdge (colMap p.1) (colMap p.2) (⟨0, by wr_omega⟩ : Fin 1)))).length := hi
      change ((born.map (fun v => (some v, codeVert (colMap v) (vcol v))) ++
          (sortedEdgePairs (BT.edges x)).map
            (fun p : ℕ × ℕ => (none, codeEdge (colMap p.1) (colMap p.2) (⟨0, by wr_omega⟩ : Fin 1))))[i]'hi').1 = some a ↔ _
      by_cases hib : i < born.length
      · have hleft : i < (born.map fun v => (some v, codeVert (le := 1) (colMap v) (vcol v))).length := by
          simp [hib]
        rw [List.getElem_append_left hleft, List.getElem_map]
        simp only [Option.some.injEq]
        have hnd : born.Nodup := Finset.sort_nodup (r := (· ≤ ·)) _
        constructor
        · intro heq
          have := getElem_natIdxOf ha_born
          rw [← this] at heq
          exact (List.Nodup.getElem_inj_iff hnd).mp heq
        · rintro rfl; exact getElem_natIdxOf ha_born
      · have hright : (born.map fun v => (some v, codeVert (le := 1) (colMap v) (vcol v))).length ≤ i := by
          simp; wr_omega
        rw [List.getElem_append_right hright, List.getElem_map]
        simp only [reduceCtorEq, false_iff]
        wr_omega
    rcases BT.tree.binary_children_cases hbin x with hemp | ⟨y, hy⟩ | ⟨y, z, hne, hyz⟩
    · have hρx : ρ x = witnessInitOf ℓ numColors vcol A (BT.inducedBG hBT x) := hrun.1 x hemp
      have hverts : (BT.inducedBG hBT x).verts = BT.bag x := leaf_inducedBG_verts_eq hBT hemp
      have hedges : graphEdgesFinset (BT.inducedBG hBT x) = BT.edges x := leaf_inducedBG_edges_eq hBT hemp
      have hbnd : (BT.inducedBG hBT x).bnd = BT.bAdhesion x := rfl
      have hst_eq : st x π = .node bagCode (chainOfCodes (items.map Prod.snd)) .empty := by
        rw [hst_unfold]; simp only [encodeSubTD, hspec.2.2.1 hemp]; rfl
      have hbase : (ρ x).base π = A.run ((st x π).tag (fun _ _ => false)) := by
        rw [hρx, hst_eq]
        simp only [witnessInitOf, Mso.BTree.tag, Mso.DTA.run]
        rw [hverts, hedges, hbnd]
        have hshiftL : Mso.BTree.shiftL (fun (_ : Fin 1) (_ : Pos) => false) = fun _ _ => false := rfl
        rw [hshiftL, runChain_false, List.map_map]; rfl
      refine ⟨hbase, fun q a => ?_⟩
      have hcomp : BT.bComponent x = BT.bag x \ BT.bAdhesion x := hpart.1 hemp
      have hrun_born : ∀ b ∈ BT.bag x \ BT.bAdhesion x,
          A.run ((st x π).tag (fun _ p => decide (p = vp x b))) =
          A.delta (bagCode, f0) (runChainMark A b items) A.init := by
        intro b hb
        rw [hst_eq]
        have hvpb : vp x b = false :: List.replicate (natIdxOf b ((BT.bag x \ BT.bAdhesion x).sort (· ≤ ·))) false := by
          rw [hvp_unfold]; simp [subVertPosAux, hb]
        rw [hvpb]
        simp only [Mso.BTree.tag, Mso.DTA.run]
        have hf0 : (fun _ : Fin 1 => decide (([] : Pos) = false ::
            List.replicate (natIdxOf b ((BT.bag x \ BT.bAdhesion x).sort (· ≤ ·))) false)) = f0 := by
          funext _; simp [f0]
        have hshift : (Mso.BTree.shiftL fun (_ : Fin 1) p =>
            decide (p = false :: List.replicate (natIdxOf b ((BT.bag x \ BT.bAdhesion x).sort (· ≤ ·))) false)) =
            (fun _ p => decide (p = List.replicate (natIdxOf b ((BT.bag x \ BT.bAdhesion x).sort (· ≤ ·))) false)) := by
          funext _ p; simp [Mso.BTree.shiftL]
        rw [hf0, hshift, hborn_run b hb]
      rw [hρx]
      simp only [witnessInitOf]
      rw [hverts, hedges, hbnd]
      simp only [optMinList_eq_some_iff, List.mem_map, Finset.mem_sort, hcomp]
      constructor
      · rintro ⟨⟨a', ha', hite⟩, hmin⟩
        by_cases hq : A.delta (bagCode, f0) (runChainMark A a' items) A.init = q
        · rw [if_pos hq] at hite
          have hEq : a' = a := Option.some.inj hite
          subst hEq
          refine ⟨ha', (hrun_born a' ha').trans hq, fun b hb hbq => ?_⟩
          rw [hrun_born b hb] at hbq
          exact hmin b ⟨b, hb, by rw [if_pos hbq]⟩
        · rw [if_neg hq] at hite; cases hite
      · rintro ⟨ha, hqa, hmin⟩
        rw [hrun_born a ha] at hqa
        refine ⟨⟨a, ha, by rw [if_pos hqa]⟩, fun b ⟨b', hb', hite⟩ => ?_⟩
        by_cases hqb : A.delta (bagCode, f0) (runChainMark A b' items) A.init = q
        · rw [if_pos hqb] at hite
          have hEq : b' = b := Option.some.inj hite
          subst hEq
          exact hmin b' hb' ((hrun_born b' hb').trans hqb)
        · rw [if_neg hqb] at hite; cases hite
    · have hy_ch : y ∈ BT.tree.children x := by rw [hy]; simp
      have hy_lt : BT.tree.height y ≤ h := by have := hch_lt y hy_ch; wr_omega
      have hρx : ρ x = witnessTransOrderedOf ℓ numColors vcol A (BT.bag x) (BT.bAdhesion x)
          (BT.bAdhesion y) ∅ (BT.edges x) (ρ y) none := hrun.2.1 x y hy
      let πy := restrictLocalCol ℓ (BT.bAdhesion y) colMap
      have hst_eq : st x π = .node bagCode (chainOfCodes (items.map Prod.snd)) (st y πy) := by
        rw [hst_unfold]
        simp only [encodeSubTD, hspec.2.2.2.1 y hy]
        congr 1
        exact encodeSubTD_congr hbin ℓ numColors vcol hasymm hy_lt le_rfl
      have hihy := ih y πy hy_lt
      have hbase : (ρ x).base π = A.run ((st x π).tag (fun _ _ => false)) := by
        rw [hρx, hst_eq]
        simp only [witnessTransOrderedOf, Mso.BTree.tag, Mso.DTA.run]
        have hshiftL : Mso.BTree.shiftL (fun (_ : Fin 1) (_ : Pos) => false) = fun _ _ => false := rfl
        have hshiftR : Mso.BTree.shiftR (fun (_ : Fin 1) (_ : Pos) => false) = fun _ _ => false := rfl
        rw [hshiftL, hshiftR, runChain_false, List.map_map, ← hihy.1]; rfl
      refine ⟨hbase, fun q a => ?_⟩
      obtain ⟨hcomp_eq, hdisj_by⟩ := hpart.2.1 y hy
      have hrun_born : ∀ b ∈ BT.bag x \ BT.bAdhesion x,
          A.run ((st x π).tag (fun _ p => decide (p = vp x b))) =
          A.delta (bagCode, f0) (runChainMark A b items) ((ρ y).base πy) := by
        intro b hb
        rw [hst_eq]
        have hvpb : vp x b = false :: List.replicate (natIdxOf b ((BT.bag x \ BT.bAdhesion x).sort (· ≤ ·))) false := by
          rw [hvp_unfold]; simp [subVertPosAux, hb]
        rw [hvpb]
        simp only [Mso.BTree.tag, Mso.DTA.run]
        have hf0 : (fun _ : Fin 1 => decide (([] : Pos) = false ::
            List.replicate (natIdxOf b ((BT.bag x \ BT.bAdhesion x).sort (· ≤ ·))) false)) = f0 := by
          funext _; simp [f0]
        have hshiftL : (Mso.BTree.shiftL fun (_ : Fin 1) p =>
            decide (p = false :: List.replicate (natIdxOf b ((BT.bag x \ BT.bAdhesion x).sort (· ≤ ·))) false)) =
            (fun _ p => decide (p = List.replicate (natIdxOf b ((BT.bag x \ BT.bAdhesion x).sort (· ≤ ·))) false)) := by
          funext _ p; simp [Mso.BTree.shiftL]
        have hshiftR : (Mso.BTree.shiftR fun (_ : Fin 1) p =>
            decide (p = false :: List.replicate (natIdxOf b ((BT.bag x \ BT.bAdhesion x).sort (· ≤ ·))) false)) =
            (fun _ _ => false) := by
          funext _ p; simp [Mso.BTree.shiftR]
        rw [hf0, hshiftL, hshiftR, hborn_run b hb, ← hihy.1]
      have hrun_y : ∀ b ∈ BT.bComponent y,
          A.run ((st x π).tag (fun _ p => decide (p = vp x b))) =
          A.delta (bagCode, f0) (runChain A (items.map fun p => (p.2, f0)))
            (A.run ((st y πy).tag (fun _ p => decide (p = vp y b)))) := by
        intro b hb
        have hb_not : b ∉ BT.bag x \ BT.bAdhesion x := Finset.disjoint_right.mp hdisj_by hb
        rw [hst_eq]
        have hvpb : vp x b = true :: vp y b := by
          rw [hvp_unfold]; simp only [subVertPosAux, hb_not, ↓reduceIte, hspec.2.2.2.1 y hy]
          congr 1; exact subVertPosAux_congr hbin hasymm hy_lt le_rfl
        rw [hvpb]
        simp only [Mso.BTree.tag, Mso.DTA.run]
        have hf0 : (fun _ : Fin 1 => decide (([] : Pos) = true :: vp y b)) = f0 := by
          funext _; simp [f0]
        have hshiftL : (Mso.BTree.shiftL fun (_ : Fin 1) p => decide (p = true :: vp y b)) =
            (fun _ _ => false) := by
          funext _ p; simp [Mso.BTree.shiftL]
        have hshiftR : (Mso.BTree.shiftR fun (_ : Fin 1) p => decide (p = true :: vp y b)) =
            (fun _ p => decide (p = vp y b)) := by
          funext _ p; simp [Mso.BTree.shiftR]
        rw [hf0, hshiftL, hshiftR, runChain_false, List.map_map]; rfl
      rw [hρx]
      simp only [witnessTransOrderedOf, List.append_nil, optMinList_eq_some_iff, List.mem_append,
        List.mem_map, Finset.mem_sort, List.mem_finRange, true_and]
      have hcand_iff : ∀ u : ℕ,
          ((∃ b ∈ BT.bag x \ BT.bAdhesion x,
              (if A.delta (bagCode, f0) (runChainMark A b items) ((ρ y).base πy) = q then some b else none) = some u) ∨
           (∃ s₁ : Fin A.numStates,
              (if A.delta (bagCode, f0) (runChain A (items.map fun p => (p.2, f0))) s₁ = q
                then (ρ y).wit πy s₁ else none) = some u)) →
          u ∈ BT.bComponent x ∧ A.run ((st x π).tag (fun _ p => decide (p = vp x u))) = q := by
        intro u hu
        rcases hu with ⟨b, hb, hite⟩ | ⟨s₁, hite⟩
        · by_cases hq : A.delta (bagCode, f0) (runChainMark A b items) ((ρ y).base πy) = q
          · rw [if_pos hq] at hite
            have hEq : b = u := Option.some.inj hite; subst hEq
            exact ⟨hcomp_eq ▸ Finset.mem_union_left _ hb, (hrun_born b hb).trans hq⟩
          · rw [if_neg hq] at hite; cases hite
        · by_cases hq : A.delta (bagCode, f0) (runChain A (items.map fun p => (p.2, f0))) s₁ = q
          · rw [if_pos hq] at hite
            obtain ⟨hu_y, hrun_u, _⟩ := (hihy.2 s₁ u).mp hite
            exact ⟨hcomp_eq ▸ Finset.mem_union_right _ hu_y, by rw [hrun_y u hu_y, hrun_u]; exact hq⟩
          · rw [if_neg hq] at hite; cases hite
      have hcand_le : ∀ (u : ℕ) (b : ℕ), b ∈ BT.bComponent x →
          A.run ((st x π).tag (fun _ p => decide (p = vp x b))) = q →
          (∀ v, ((∃ b' ∈ BT.bag x \ BT.bAdhesion x,
              (if A.delta (bagCode, f0) (runChainMark A b' items) ((ρ y).base πy) = q then some b' else none) = some v) ∨
           (∃ s₁ : Fin A.numStates,
              (if A.delta (bagCode, f0) (runChain A (items.map fun p => (p.2, f0))) s₁ = q
                then (ρ y).wit πy s₁ else none) = some v)) → u ≤ v) → u ≤ b := by
        intro u b hb hbq hmin
        rw [hcomp_eq, Finset.mem_union] at hb
        rcases hb with hb | hb
        · rw [hrun_born b hb] at hbq
          exact hmin b (Or.inl ⟨b, hb, by rw [if_pos hbq]⟩)
        · rw [hrun_y b hb] at hbq
          wr_set s₁ := A.run ((st y πy).tag (fun _ p => decide (p = vp y b)))
          cases hwy : (ρ y).wit πy s₁ with
          | none =>
            exfalso
            let S := (BT.bComponent y).filter fun m =>
              A.run ((st y πy).tag (fun _ p => decide (p = vp y m))) = s₁
            have hSne : S.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hb, rfl⟩⟩
            let m := S.min' hSne
            have hmS : m ∈ S := Finset.min'_mem S hSne
            have hm_min : ∀ c ∈ BT.bComponent y,
                A.run ((st y πy).tag (fun _ p => decide (p = vp y c))) = s₁ → m ≤ c := fun c hc hcs =>
              Finset.min'_le S c (Finset.mem_filter.mpr ⟨hc, hcs⟩)
            have hsome := (hihy.2 s₁ m).mpr ⟨(Finset.mem_filter.mp hmS).1, (Finset.mem_filter.mp hmS).2, hm_min⟩
            rw [hwy] at hsome; cases hsome
          | some c =>
            have hc_spec := (hihy.2 s₁ c).mp hwy
            have hub : u ≤ c := hmin c (Or.inr ⟨s₁, by rw [if_pos hbq, hwy]⟩)
            have hcb : c ≤ b := hc_spec.2.2 b hb rfl
            wr_omega
      constructor
      · rintro ⟨hmem, hmin⟩
        obtain ⟨ha_comp, ha_run⟩ := hcand_iff a hmem
        exact ⟨ha_comp, ha_run, fun b hb hbq => hcand_le a b hb hbq hmin⟩
      · rintro ⟨ha, ha_run, ha_min⟩
        refine ⟨?_, fun b hb => ha_min b (hcand_iff b hb).1 (hcand_iff b hb).2⟩
        rw [hcomp_eq, Finset.mem_union] at ha
        rcases ha with ha | ha
        · left; rw [hrun_born a ha] at ha_run; exact ⟨a, ha, by rw [if_pos ha_run]⟩
        · right
          rw [hrun_y a ha] at ha_run
          wr_set s₁ := A.run ((st y πy).tag (fun _ p => decide (p = vp y a)))
          have hw_a : (ρ y).wit πy s₁ = some a := (hihy.2 s₁ a).mpr
            ⟨ha, rfl, fun c hc hcs => ha_min c (hcomp_eq ▸ Finset.mem_union_right _ hc)
              (by rw [hrun_y c hc, hcs]; exact ha_run)⟩
          exact ⟨s₁, by rw [if_pos ha_run, hw_a]⟩
    · have hord : ∃ c₁ c₂ : V, c₁ ≠ c₂ ∧ BT.tree.children x = {c₁, c₂} ∧
          orderedChildren BT.tree lt x = [c₁, c₂] ∧ lt c₂ c₁ = false := by
        rcases hspec.2.2.2.2 y z hne hyz with ⟨heq, hlt⟩ | ⟨heq, hlt⟩
        · exact ⟨y, z, hne, hyz, heq, hlt⟩
        · exact ⟨z, y, Ne.symm hne, by rw [hyz, Finset.pair_comm], heq, hlt⟩
      obtain ⟨c₁, c₂, hne12, hch12, hord12, hlt21⟩ := hord
      have hc1_ch : c₁ ∈ BT.tree.children x := by rw [hch12]; simp
      have hc2_ch : c₂ ∈ BT.tree.children x := by rw [hch12]; simp
      have hc1_lt : BT.tree.height c₁ ≤ h := by have := hch_lt c₁ hc1_ch; wr_omega
      have hc2_lt : BT.tree.height c₂ ≤ h := by have := hch_lt c₂ hc2_ch; wr_omega
      have hρx : ρ x = witnessTransOrderedOf ℓ numColors vcol A (BT.bag x) (BT.bAdhesion x)
          (BT.bAdhesion c₁) (BT.bAdhesion c₂) (BT.edges x) (ρ c₁) (some (ρ c₂)) := by
        have hrun2 : ρ x = (hornerWitnessAutomatonOf ℓ numColors vcol A).trans (BT.bag x) (BT.bAdhesion x)
            (BT.bAdhesion c₁) (BT.bAdhesion c₂) (BT.edges x) (ρ c₁) (some (ρ c₂)) := by
          rcases hrun.2.2 x c₁ c₂ hne12 hch12 with h1 | h2
          · exact h1
          · rw [hsym] at h2; exact h2
        rw [hrun2]
        dsimp only [hornerWitnessAutomatonOf]
        change (if lt c₂ c₁ then _ else _) = _
        rw [hlt21]; rfl
      let π₁ := restrictLocalCol ℓ (BT.bAdhesion c₁) colMap
      let π₂ := restrictLocalCol ℓ (BT.bAdhesion c₂) colMap
      have hst_eq : st x π = .node bagCode (chainOfCodes (items.map Prod.snd))
          (.node (codeGlue ℓ (2 ^ numColors) 1) (st c₁ π₁) (st c₂ π₂)) := by
        rw [hst_unfold]
        simp only [encodeSubTD, hord12]
        congr 1; congr 1
        · exact encodeSubTD_congr hbin ℓ numColors vcol hasymm hc1_lt le_rfl
        · exact encodeSubTD_congr hbin ℓ numColors vcol hasymm hc2_lt le_rfl
      have hih1 := ih c₁ π₁ hc1_lt
      have hih2 := ih c₂ π₂ hc2_lt
      have hbase : (ρ x).base π = A.run ((st x π).tag (fun _ _ => false)) := by
        rw [hρx, hst_eq]
        simp only [witnessTransOrderedOf, Mso.BTree.tag, Mso.DTA.run]
        have hshiftL : Mso.BTree.shiftL (fun (_ : Fin 1) (_ : Pos) => false) = fun _ _ => false := rfl
        have hshiftR : Mso.BTree.shiftR (fun (_ : Fin 1) (_ : Pos) => false) = fun _ _ => false := rfl
        rw [hshiftL, hshiftR, hshiftL, hshiftR, runChain_false, List.map_map, ← hih1.1, ← hih2.1]; rfl
      refine ⟨hbase, fun q a => ?_⟩
      obtain ⟨hcomp_eq, hdisj_b1, hdisj_b2, hdisj_12⟩ := hpart.2.2 c₁ c₂ hne12 hch12
      let qL0 := runChain A (items.map fun p => (p.2, f0))
      let qR0 := A.delta (codeGlue ℓ (2 ^ numColors) 1, f0) ((ρ c₁).base π₁) ((ρ c₂).base π₂)
      have hrun_born : ∀ b ∈ BT.bag x \ BT.bAdhesion x,
          A.run ((st x π).tag (fun _ p => decide (p = vp x b))) =
          A.delta (bagCode, f0) (runChainMark A b items) qR0 := by
        intro b hb
        rw [hst_eq]
        have hvpb : vp x b = false :: List.replicate (natIdxOf b ((BT.bag x \ BT.bAdhesion x).sort (· ≤ ·))) false := by
          rw [hvp_unfold]; simp [subVertPosAux, hb]
        rw [hvpb]
        simp only [Mso.BTree.tag, Mso.DTA.run]
        have hf0 : (fun _ : Fin 1 => decide (([] : Pos) = false ::
            List.replicate (natIdxOf b ((BT.bag x \ BT.bAdhesion x).sort (· ≤ ·))) false)) = f0 := by
          funext _; simp [f0]
        have hf0R : (fun i : Fin 1 => (Mso.BTree.shiftR fun (_ : Fin 1) p =>
            decide (p = false :: List.replicate (natIdxOf b ((BT.bag x \ BT.bAdhesion x).sort (· ≤ ·))) false)) i []) = f0 := by
          funext _; simp [Mso.BTree.shiftR, f0]
        have hshiftL : (Mso.BTree.shiftL fun (_ : Fin 1) p =>
            decide (p = false :: List.replicate (natIdxOf b ((BT.bag x \ BT.bAdhesion x).sort (· ≤ ·))) false)) =
            (fun _ p => decide (p = List.replicate (natIdxOf b ((BT.bag x \ BT.bAdhesion x).sort (· ≤ ·))) false)) := by
          funext _ p; simp [Mso.BTree.shiftL]
        have hshiftRL : (Mso.BTree.shiftL (Mso.BTree.shiftR fun (_ : Fin 1) p =>
            decide (p = false :: List.replicate (natIdxOf b ((BT.bag x \ BT.bAdhesion x).sort (· ≤ ·))) false))) =
            (fun _ _ => false) := by
          funext _ p; simp [Mso.BTree.shiftL, Mso.BTree.shiftR]
        have hshiftRR : (Mso.BTree.shiftR (Mso.BTree.shiftR fun (_ : Fin 1) p =>
            decide (p = false :: List.replicate (natIdxOf b ((BT.bag x \ BT.bAdhesion x).sort (· ≤ ·))) false))) =
            (fun _ _ => false) := by
          funext _ p; simp [Mso.BTree.shiftR]
        rw [hf0, hf0R, hshiftL, hshiftRL, hshiftRR, hborn_run b hb, ← hih1.1, ← hih2.1]
      have hrun_1 : ∀ b ∈ BT.bComponent c₁,
          A.run ((st x π).tag (fun _ p => decide (p = vp x b))) =
          A.delta (bagCode, f0) qL0
            (A.delta (codeGlue ℓ (2 ^ numColors) 1, f0)
              (A.run ((st c₁ π₁).tag (fun _ p => decide (p = vp c₁ b)))) ((ρ c₂).base π₂)) := by
        intro b hb
        have hb_not : b ∉ BT.bag x \ BT.bAdhesion x := Finset.disjoint_right.mp hdisj_b1 hb
        rw [hst_eq]
        have hvpb : vp x b = true :: false :: vp c₁ b := by
          rw [hvp_unfold]; simp only [subVertPosAux, hb_not, ↓reduceIte, hord12, hb]
          congr 2; exact subVertPosAux_congr hbin hasymm hc1_lt le_rfl
        rw [hvpb]
        simp only [Mso.BTree.tag, Mso.DTA.run]
        have hf0 : (fun _ : Fin 1 => decide (([] : Pos) = true :: false :: vp c₁ b)) = f0 := by
          funext _; simp [f0]
        have hf0R : (fun i : Fin 1 => (Mso.BTree.shiftR fun (_ : Fin 1) p =>
            decide (p = true :: false :: vp c₁ b)) i []) = f0 := by
          funext _; simp [Mso.BTree.shiftR, f0]
        have hshiftL : (Mso.BTree.shiftL fun (_ : Fin 1) p => decide (p = true :: false :: vp c₁ b)) =
            (fun _ _ => false) := by
          funext _ p; simp [Mso.BTree.shiftL]
        have hshiftRL : (Mso.BTree.shiftL (Mso.BTree.shiftR fun (_ : Fin 1) p =>
            decide (p = true :: false :: vp c₁ b))) = (fun _ p => decide (p = vp c₁ b)) := by
          funext _ p; simp [Mso.BTree.shiftL, Mso.BTree.shiftR]
        have hshiftRR : (Mso.BTree.shiftR (Mso.BTree.shiftR fun (_ : Fin 1) p =>
            decide (p = true :: false :: vp c₁ b))) = (fun _ _ => false) := by
          funext _ p; simp [Mso.BTree.shiftR]
        rw [hf0, hf0R, hshiftL, hshiftRL, hshiftRR, runChain_false, List.map_map, ← hih2.1]; rfl
      have hrun_2 : ∀ b ∈ BT.bComponent c₂,
          A.run ((st x π).tag (fun _ p => decide (p = vp x b))) =
          A.delta (bagCode, f0) qL0
            (A.delta (codeGlue ℓ (2 ^ numColors) 1, f0)
              ((ρ c₁).base π₁) (A.run ((st c₂ π₂).tag (fun _ p => decide (p = vp c₂ b))))) := by
        intro b hb
        have hb_not : b ∉ BT.bag x \ BT.bAdhesion x := Finset.disjoint_right.mp hdisj_b2 hb
        have hb_not1 : b ∉ BT.bComponent c₁ := Finset.disjoint_right.mp hdisj_12 hb
        rw [hst_eq]
        have hvpb : vp x b = true :: true :: vp c₂ b := by
          rw [hvp_unfold]; simp only [subVertPosAux, hb_not, ↓reduceIte, hord12, hb_not1]
          congr 2; exact subVertPosAux_congr hbin hasymm hc2_lt le_rfl
        rw [hvpb]
        simp only [Mso.BTree.tag, Mso.DTA.run]
        have hf0 : (fun _ : Fin 1 => decide (([] : Pos) = true :: true :: vp c₂ b)) = f0 := by
          funext _; simp [f0]
        have hf0R : (fun i : Fin 1 => (Mso.BTree.shiftR fun (_ : Fin 1) p =>
            decide (p = true :: true :: vp c₂ b)) i []) = f0 := by
          funext _; simp [Mso.BTree.shiftR, f0]
        have hshiftL : (Mso.BTree.shiftL fun (_ : Fin 1) p => decide (p = true :: true :: vp c₂ b)) =
            (fun _ _ => false) := by
          funext _ p; simp [Mso.BTree.shiftL]
        have hshiftRL : (Mso.BTree.shiftL (Mso.BTree.shiftR fun (_ : Fin 1) p =>
            decide (p = true :: true :: vp c₂ b))) = (fun _ _ => false) := by
          funext _ p; simp [Mso.BTree.shiftL, Mso.BTree.shiftR]
        have hshiftRR : (Mso.BTree.shiftR (Mso.BTree.shiftR fun (_ : Fin 1) p =>
            decide (p = true :: true :: vp c₂ b))) = (fun _ p => decide (p = vp c₂ b)) := by
          funext _ p; simp [Mso.BTree.shiftR]
        rw [hf0, hf0R, hshiftL, hshiftRL, hshiftRR, runChain_false, List.map_map, ← hih1.1]; rfl
      rw [hρx]
      simp only [witnessTransOrderedOf, optMinList_eq_some_iff, List.mem_append, List.mem_map,
        Finset.mem_sort, List.mem_finRange, true_and]
      have hcand_iff : ∀ u : ℕ,
          (((∃ b ∈ BT.bag x \ BT.bAdhesion x,
              (if A.delta (bagCode, f0) (runChainMark A b items) qR0 = q then some b else none) = some u) ∨
            (∃ s₁ : Fin A.numStates,
              (if A.delta (bagCode, f0) qL0
                (A.delta (codeGlue ℓ (2 ^ numColors) 1, f0) s₁ ((ρ c₂).base π₂)) = q
                then (ρ c₁).wit π₁ s₁ else none) = some u)) ∨
           (∃ s₂ : Fin A.numStates,
              (if A.delta (bagCode, f0) qL0
                (A.delta (codeGlue ℓ (2 ^ numColors) 1, f0) ((ρ c₁).base π₁) s₂) = q
                then (ρ c₂).wit π₂ s₂ else none) = some u)) →
          u ∈ BT.bComponent x ∧ A.run ((st x π).tag (fun _ p => decide (p = vp x u))) = q := by
        intro u hu
        rcases hu with (⟨b, hb, hite⟩ | ⟨s₁, hite⟩) | ⟨s₂, hite⟩
        · by_cases hq : A.delta (bagCode, f0) (runChainMark A b items) qR0 = q
          · rw [if_pos hq] at hite
            have hEq : b = u := Option.some.inj hite; subst hEq
            exact ⟨hcomp_eq ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hb), (hrun_born b hb).trans hq⟩
          · rw [if_neg hq] at hite; cases hite
        · by_cases hq : A.delta (bagCode, f0) qL0
              (A.delta (codeGlue ℓ (2 ^ numColors) 1, f0) s₁ ((ρ c₂).base π₂)) = q
          · rw [if_pos hq] at hite
            obtain ⟨hu1, hrun_u, _⟩ := (hih1.2 s₁ u).mp hite
            exact ⟨hcomp_eq ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hu1),
              by rw [hrun_1 u hu1, hrun_u]; exact hq⟩
          · rw [if_neg hq] at hite; cases hite
        · by_cases hq : A.delta (bagCode, f0) qL0
              (A.delta (codeGlue ℓ (2 ^ numColors) 1, f0) ((ρ c₁).base π₁) s₂) = q
          · rw [if_pos hq] at hite
            obtain ⟨hu2, hrun_u, _⟩ := (hih2.2 s₂ u).mp hite
            exact ⟨hcomp_eq ▸ Finset.mem_union_right _ hu2,
              by rw [hrun_2 u hu2, hrun_u]; exact hq⟩
          · rw [if_neg hq] at hite; cases hite
      have hmin_of_comp : ∀ (c : V) (πc : LocalCol ℓ)
          (hihc : ∀ (s : Fin A.numStates) (u : ℕ), (ρ c).wit πc s = some u ↔
            u ∈ BT.bComponent c ∧ A.run ((st c πc).tag (fun _ p => decide (p = vp c u))) = s ∧
            ∀ d ∈ BT.bComponent c, A.run ((st c πc).tag (fun _ p => decide (p = vp c d))) = s → u ≤ d)
          (b : ℕ) (hb : b ∈ BT.bComponent c),
          ∃ u, (ρ c).wit πc (A.run ((st c πc).tag (fun _ p => decide (p = vp c b)))) = some u ∧ u ≤ b := by
        intro c πc hihc b hb
        wr_set sc := A.run ((st c πc).tag (fun _ p => decide (p = vp c b)))
        let S := (BT.bComponent c).filter fun m =>
          A.run ((st c πc).tag (fun _ p => decide (p = vp c m))) = sc
        have hSne : S.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hb, rfl⟩⟩
        let m := S.min' hSne
        have hmS : m ∈ S := Finset.min'_mem S hSne
        have hwm := (hihc sc m).mpr ⟨(Finset.mem_filter.mp hmS).1, (Finset.mem_filter.mp hmS).2,
          fun d hd hds => Finset.min'_le S d (Finset.mem_filter.mpr ⟨hd, hds⟩)⟩
        exact ⟨m, hwm, Finset.min'_le S b (Finset.mem_filter.mpr ⟨hb, rfl⟩)⟩
      constructor
      · rintro ⟨hmem, hmin⟩
        obtain ⟨ha_comp, ha_run⟩ := hcand_iff a hmem
        refine ⟨ha_comp, ha_run, fun b hb hbq => ?_⟩
        rw [hcomp_eq, Finset.mem_union, Finset.mem_union] at hb
        rcases hb with (hb | hb) | hb
        · rw [hrun_born b hb] at hbq
          exact hmin b (Or.inl (Or.inl ⟨b, hb, by rw [if_pos hbq]⟩))
        · rw [hrun_1 b hb] at hbq
          obtain ⟨u, hwu, hub⟩ := hmin_of_comp c₁ π₁ hih1.2 b hb
          have hau := hmin u (Or.inl (Or.inr ⟨A.run ((st c₁ π₁).tag (fun _ p => decide (p = vp c₁ b))),
            by rw [if_pos hbq, hwu]⟩))
          wr_omega
        · rw [hrun_2 b hb] at hbq
          obtain ⟨u, hwu, hub⟩ := hmin_of_comp c₂ π₂ hih2.2 b hb
          have hau := hmin u (Or.inr ⟨A.run ((st c₂ π₂).tag (fun _ p => decide (p = vp c₂ b))),
            by rw [if_pos hbq, hwu]⟩)
          wr_omega
      · rintro ⟨ha, ha_run, ha_min⟩
        refine ⟨?_, fun b hb => ha_min b (hcand_iff b hb).1 (hcand_iff b hb).2⟩
        rw [hcomp_eq, Finset.mem_union, Finset.mem_union] at ha
        rcases ha with (ha | ha) | ha
        · left; left; rw [hrun_born a ha] at ha_run; exact ⟨a, ha, by rw [if_pos ha_run]⟩
        · left; right
          rw [hrun_1 a ha] at ha_run
          wr_set s₁ := A.run ((st c₁ π₁).tag (fun _ p => decide (p = vp c₁ a)))
          have hw_a : (ρ c₁).wit π₁ s₁ = some a := (hih1.2 s₁ a).mpr
            ⟨ha, rfl, fun d hd hds => ha_min d (hcomp_eq ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hd))
              (by rw [hrun_1 d hd, hds]; exact ha_run)⟩
          exact ⟨s₁, by rw [if_pos ha_run, hw_a]⟩
        · right
          rw [hrun_2 a ha] at ha_run
          wr_set s₂ := A.run ((st c₂ π₂).tag (fun _ p => decide (p = vp c₂ a)))
          have hw_a : (ρ c₂).wit π₂ s₂ = some a := (hih2.2 s₂ a).mpr
            ⟨ha, rfl, fun d hd hds => ha_min d (hcomp_eq ▸ Finset.mem_union_right _ hd)
              (by rw [hrun_2 d hd, hds]; exact ha_run)⟩
          exact ⟨s₂, by rw [if_pos ha_run, hw_a]⟩

/-- **Claim B.2 (`[KPS, Appendix B, Claim B.2]`):** Exact root witness theorem for the computable
Horner-ordered witness automaton `hornerWitnessAutomaton`. -/
theorem horner_claim_B_2 {V : Type*} [Fintype V] [DecidableEq V]
    {ℓ numColors : ℕ} (G : ColoredGraph numColors) {φ : MSO2Formula numColors}
    (hφ : φ.IsOneFreeVertex)
    {BG : BoundariedGraph} (hBG_V : BG.verts = Finset.range G.n)
    (hBG_G : BG.G = G.adj) (hBG_bnd : BG.bnd = ∅)
    {BT : BoundariedTD V} (hBT : BT.IsBoundariedTD BG)
    (hbin : BT.tree.IsBinary) (hW : BT.toRootedTD.WidthAtMost ℓ)
    {ρ : V → WitnessState ℓ numColors φ}
    (hrun : (hornerWitnessAutomaton ℓ numColors G.colorMask φ).IsRun BT hBT ρ) :
    (∀ a : ℕ, extractWitness (ρ BT.tree.root) = some a ↔
      a < G.n ∧ φ.HoldsOne G a ∧ ∀ b < a, ¬ φ.HoldsOne G b) ∧
    (extractWitness (ρ BT.tree.root) = none ↔ ∀ a < G.n, ¬ φ.HoldsOne G a) := by
  let A := witnessDTA ℓ numColors φ
  let lt : V → V → Bool := fun y z => hornerChildLt (BT.bAdhesion y, ρ y) (BT.bAdhesion z, ρ z)
  have hasymm : ∀ a b, lt a b = true → lt b a = false := fun a b h => hornerChildLt_asymm h
  let π0 : LocalCol ℓ := fun _ => ⟨0, by wr_omega⟩
  obtain ⟨E, hE_tree, hE_pos⟩ := subTree_validTreeEncoding G hBG_V hBG_G hBG_bnd hBT hbin hW hasymm
  have hrun_root := hornerWitnessAutomatonOf_run_spec A hBT hbin hrun BT.tree.root π0
  have hcomp_root : BT.bComponent BT.tree.root = Finset.range G.n := by
    have hadh0 : BT.bAdhesion BT.tree.root = ∅ := by
      unfold BoundariedTD.bAdhesion; rw [BT.tree.parent_root, hBT.2.2, hBG_bnd]
    ext v
    simp only [BoundariedTD.bComponent, hadh0, Finset.sdiff_empty, BT.mem_bags_iff, Finset.mem_range]
    constructor
    · rintro ⟨w, _, hvw⟩; exact Finset.mem_range.mp (hBG_V ▸ hBT.1.1.1 w hvw)
    · intro hv
      obtain ⟨w, hvw⟩ := hBT.1.1.2.1 v (hBG_V ▸ Finset.mem_range.mpr hv)
      exact ⟨w, (BT.tree.mem_subtree_iff).mpr (BT.tree.root_ancestor w), hvw⟩
  have hacc_iff : ∀ (a : ℕ) (ha : a < G.n),
      A.accept (A.run ((subTree BT ℓ numColors G.colorMask lt BT.tree.root π0).tag
        (fun _ p => decide (p = subVertPos BT lt BT.tree.root a)))) = true ↔
      φ.HoldsOne G a := by
    intro a ha
    let Asg : Mso.Assignment 1 0 := { vSets := fun _ => {a}, eSets := Fin.elim0 }
    have htag_eq : (subTree BT ℓ numColors G.colorMask lt BT.tree.root π0).tag
        (fun _ p => decide (p = subVertPos BT lt BT.tree.root a)) =
        E.tree.tag (E.encodeAssign Asg) := by
      rw [← hE_tree]
      apply Mso.BTree.tag_congr
      intro i p _
      have hi0 : i = ⟨0, by wr_omega⟩ := Fin.ext (by wr_omega)
      subst hi0
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Mso.ValidTreeEncoding.encodeAssign, show (0 : ℕ) < 1 by wr_omega,
        ↓reduceDIte, Mso.ValidTreeEncoding.encodeVSet_eq_true, Asg, Finset.mem_singleton]
      constructor
      · intro hp; refine ⟨⟨a, ha⟩, ?_, rfl⟩; rw [hE_pos ⟨a, ha⟩, hp]
      · rintro ⟨v, rfl, rfl⟩; exact hE_pos v
    change A.accepts _ = true ↔ _
    rw [htag_eq]
    have h1 := TreeFormula.toDTA_accepts_iff (translateQuery ℓ φ.toMsoQuery) E.tree (E.encodeAssign Asg)
    change A.accepts (E.tree.tag (E.encodeAssign Asg)) = true ↔ _ at h1
    rw [h1]
    constructor
    · intro hsat
      have hdec := satisfies_decodeAssign_of_translateQuery E hsat
      obtain ⟨b, hb, hb_eq, hholds⟩ := (φ.toMsoQuery_satisfies_iff G hφ _).mp hdec
      have hba : b = a := by
        have hmem : b ∈ (E.decodeAssign (E.encodeAssign Asg)).vSets 0 := by rw [hb_eq]; simp
        rw [Mso.ValidTreeEncoding.decodeAssign] at hmem
        have hmem' := (E.mem_decodeVSet_iff _ ⟨b, hb⟩).mp hmem
        change E.encodeAssign Asg ⟨0, by wr_omega⟩ (E.vertPos ⟨b, hb⟩) = true at hmem'
        simp only [Mso.ValidTreeEncoding.encodeAssign, show (0 : ℕ) < 1 by wr_omega, ↓reduceDIte,
          Mso.ValidTreeEncoding.encodeVSet_eq_true, Asg, Finset.mem_singleton] at hmem'
        rcases hmem' with ⟨v, hvpos, hvin⟩
        exact (congrArg Fin.val (E.vertPos_inj hvpos)).symm.trans hvin
      exact hba ▸ hholds
    · intro hholds
      exact translateQuery_sat_of_satisfies E ((φ.toMsoQuery_satisfies_iff G hφ Asg).mpr ⟨a, ha, rfl, hholds⟩)
  have hsome_iff : ∀ a : ℕ, extractWitness (ρ BT.tree.root) = some a ↔
      a < G.n ∧ φ.HoldsOne G a ∧ ∀ b < a, ¬ φ.HoldsOne G b := by
    intro a
    unfold extractWitness extractWitnessOf
    simp only [optMinList_eq_some_iff, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨⟨s, hite⟩, hmin⟩
      by_cases hs : A.accept s = true
      · rw [if_pos hs] at hite
        obtain ⟨ha_comp, ha_run, _⟩ := (hrun_root.2 s a).mp hite
        have ha_lt : a < G.n := Finset.mem_range.mp (hcomp_root ▸ ha_comp)
        have ha_holds : φ.HoldsOne G a := (hacc_iff a ha_lt).mp (by rw [ha_run]; exact hs)
        refine ⟨ha_lt, ha_holds, fun b hba hb_holds => ?_⟩
        have hb_lt : b < G.n := lt_trans hba ha_lt
        have hb_acc := (hacc_iff b hb_lt).mpr hb_holds
        wr_set sb := A.run ((subTree BT ℓ numColors G.colorMask lt BT.tree.root π0).tag
          (fun _ p => decide (p = subVertPos BT lt BT.tree.root b)))
        let S := (BT.bComponent BT.tree.root).filter fun m =>
          A.run ((subTree BT ℓ numColors G.colorMask lt BT.tree.root π0).tag
            (fun _ p => decide (p = subVertPos BT lt BT.tree.root m))) = sb
        have hSne : S.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hcomp_root ▸ Finset.mem_range.mpr hb_lt, rfl⟩⟩
        let m := S.min' hSne
        have hmS : m ∈ S := Finset.min'_mem S hSne
        have hwm := (hrun_root.2 sb m).mpr ⟨(Finset.mem_filter.mp hmS).1, (Finset.mem_filter.mp hmS).2,
          fun c hc hcs => Finset.min'_le S c (Finset.mem_filter.mpr ⟨hc, hcs⟩)⟩
        have ham : a ≤ m := hmin m ⟨sb, by rw [if_pos hb_acc, hwm]⟩
        have hmb : m ≤ b := Finset.min'_le S b (Finset.mem_filter.mpr ⟨hcomp_root ▸ Finset.mem_range.mpr hb_lt, rfl⟩)
        wr_omega
      · rw [if_neg hs] at hite; cases hite
    · rintro ⟨ha_lt, ha_holds, hmin⟩
      wr_set sa := A.run ((subTree BT ℓ numColors G.colorMask lt BT.tree.root π0).tag
        (fun _ p => decide (p = subVertPos BT lt BT.tree.root a)))
      have hsa_acc : A.accept sa = true := (hacc_iff a ha_lt).mpr ha_holds
      have hwa : (ρ BT.tree.root).wit π0 sa = some a := (hrun_root.2 sa a).mpr
        ⟨hcomp_root ▸ Finset.mem_range.mpr ha_lt, rfl, fun c hc hcs => by
          by_contra hlt; push_neg at hlt
          have hc_lt : c < G.n := Finset.mem_range.mp (hcomp_root ▸ hc)
          exact hmin c hlt ((hacc_iff c hc_lt).mp (by rw [hcs]; exact hsa_acc))⟩
      refine ⟨⟨sa, by rw [if_pos hsa_acc, hwa]⟩, fun b ⟨sb, hite⟩ => ?_⟩
      by_cases hsb : A.accept sb = true
      · rw [if_pos hsb] at hite
        obtain ⟨hb_comp, hb_run, _⟩ := (hrun_root.2 sb b).mp hite
        have hb_lt : b < G.n := Finset.mem_range.mp (hcomp_root ▸ hb_comp)
        by_contra hlt; push_neg at hlt
        exact hmin b hlt ((hacc_iff b hb_lt).mp (by rw [hb_run]; exact hsb))
      · rw [if_neg hsb] at hite; cases hite
  refine ⟨hsome_iff, ?_⟩
  constructor
  · intro hnone a ha hholds
    classical
    let S := (Finset.range G.n).filter fun b => φ.HoldsOne G b
    have hSne : S.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, hholds⟩⟩
    let m := S.min' hSne
    have hmS := Finset.min'_mem S hSne
    have hm_some := (hsome_iff m).mpr ⟨Finset.mem_range.mp (Finset.mem_filter.mp hmS).1,
      (Finset.mem_filter.mp hmS).2, fun b hbm hbh => by
        have hle := Finset.min'_le S b (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans hbm (Finset.mem_range.mp (Finset.mem_filter.mp hmS).1)), hbh⟩)
        wr_omega⟩
    rw [hnone] at hm_some; cases hm_some
  · intro hno
    cases hex : extractWitness (ρ BT.tree.root) with
    | none => rfl
    | some a =>
      obtain ⟨ha, hholds, _⟩ := (hsome_iff a).mp hex
      exact absurd hholds (hno a ha)

/-! ## Section 3: Flat Word-RAM Encoding of `WitnessStateOf ℓ Q` -/

/-- Exact flat `List ℕ` representation of `WitnessStateOf ℓ Q` in Horner order:
* `s[0 .. P)` stores `base[idx] = (q.base (hornerDecodeLocalCol ℓ idx)).1`;
* `s[P + idx * Q + t]` stores `encodeOptWit n (q.wit (hornerDecodeLocalCol ℓ idx) t)`. -/
def encodeWitState (ℓ n Q : ℕ) (q : WitnessStateOf ℓ Q) : List ℕ :=
  let cols := hornerLocalCols ℓ
  let qs := List.finRange Q
  cols.map (fun π => (q.base π).1) ++
  cols.flatMap (fun π => qs.map fun s => encodeOptWit n (q.wit π s))

lemma encodeWitState_length (ℓ n Q : ℕ) (q : WitnessStateOf ℓ Q) :
    (encodeWitState ℓ n Q q).length = localColCount ℓ * (1 + Q) := by
  unfold encodeWitState hornerLocalCols
  have hflat : ∀ (l : List (LocalCol ℓ)),
      (l.flatMap fun π => (List.finRange Q).map fun s => encodeOptWit n (q.wit π s)).length =
      l.length * Q := by
    intro l; induction l with
    | nil => simp
    | cons _ _ ih => simp [List.flatMap_cons, ih]; ring
  rw [List.length_append, List.length_map, List.length_map, List.length_range, hflat,
    List.length_map, List.length_range]
  ring

/-- `witStateRep ℓ n Q _X q s` asserts that `s` is `encodeWitState ℓ n Q q` and all witness vertices
stored in `q` are `< n`. -/
def witStateRep (ℓ n Q : ℕ) (_X : Finset ℕ) (q : WitnessStateOf ℓ Q) (s : List ℕ) : Prop :=
  s = encodeWitState ℓ n Q q ∧ ∀ π t a, q.wit π t = some a → a < n

end HornerWitnessAutomaton

end MinorDecomp.Dyn
