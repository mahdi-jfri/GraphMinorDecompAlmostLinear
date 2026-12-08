module

public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Infix
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Tauto
import MinorDecomp.Wram.FastArithHook

/-!
# Typical sequences and colored-word dealternation (`[BP22, §7.1]` / `[BK96]`)

This file provides the shared sequence/word combinatorics used by the Dealternation Lemma
(`[BP22, Section 7.1]`, LMCS 18(1:26), 2022) and shared as a foundation for the Bodlaender–Kloks
typical-sequence automaton (`[BK96]`, `[Dyn2023, Lemma A.3]`):

* Signed step words over `{+, -}` (`Sign`), with `wsum`, `pmax`, and `pmin`.
* Alternating 2-colored runs (`ColorRun`, `Alternating`, `coalesce`), block-swap (`claim_7_2_pmax`,
  `[BP22, Claim 7.2]`), and the word dealternation theorem (`lemma_7_1_runs`, `lemma_7_1_perm`,
  `[BP22, Lemma 7.1]`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

/-! ## Signed words over `{+, -}` and prefix extrema -/

/-- The binary step alphabet `Σ = {+, -}` (`[BP22, §7.1]`). -/
inductive Sign : Type
  | plus : Sign
  | minus : Sign
  deriving DecidableEq, Repr

/-- Signed weight of a letter: `+ ↦ 1`, `- ↦ -1`. -/
def Sign.val : Sign → ℤ
  | .plus => 1
  | .minus => -1

/-- Sum of a word `w ∈ {+, -}*` (`[BP22, §7.1]`: `#(+)` minus `#(-)`). -/
def wsum : List Sign → ℤ
  | [] => 0
  | s :: t => s.val + wsum t

/-- Maximum prefix sum of `w ∈ {+, -}*` (`[BP22, §7.1]`). -/
def pmax : List Sign → ℤ
  | [] => 0
  | s :: t => max 0 (s.val + pmax t)

/-- Minimum prefix sum of `w ∈ {+, -}*` (`[BP22, §7.1]`). -/
def pmin : List Sign → ℤ
  | [] => 0
  | s :: t => min 0 (s.val + pmin t)

@[simp] lemma wsum_nil : wsum [] = 0 := rfl
@[simp] lemma wsum_cons (s : Sign) (t : List Sign) : wsum (s :: t) = s.val + wsum t := rfl

lemma wsum_append (u v : List Sign) : wsum (u ++ v) = wsum u + wsum v := by
  induction u with
  | nil => simp
  | cons s t ih =>
    simp only [List.cons_append, wsum_cons, ih]
    omega

lemma wsum_replicate_minus (q : ℕ) : wsum (List.replicate q Sign.minus) = -(q : ℤ) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [List.replicate_succ, wsum_cons, ih]
    simp [Sign.val]

lemma wsum_plus_minus (q : ℕ) : wsum (Sign.plus :: List.replicate q Sign.minus) = 1 - (q : ℤ) := by
  rw [wsum_cons, wsum_replicate_minus]
  simp [Sign.val]
  omega

@[simp] lemma pmax_nil : pmax [] = 0 := rfl
@[simp] lemma pmin_nil : pmin [] = 0 := rfl

lemma pmax_nonneg (w : List Sign) : 0 ≤ pmax w := by
  cases w with
  | nil => exact le_rfl
  | cons s t => exact le_max_left _ _

lemma pmin_nonpos (w : List Sign) : pmin w ≤ 0 := by
  cases w with
  | nil => exact le_rfl
  | cons s t => exact min_le_left _ _

lemma wsum_le_pmax (w : List Sign) : wsum w ≤ pmax w := by
  induction w with
  | nil => exact le_rfl
  | cons s t ih =>
    simp only [wsum_cons, pmax]
    exact le_trans (Int.add_le_add_left ih s.val) (le_max_right _ _)

lemma pmin_le_wsum (w : List Sign) : pmin w ≤ wsum w := by
  induction w with
  | nil => exact le_rfl
  | cons s t ih =>
    simp only [wsum_cons, pmin]
    exact le_trans (min_le_right _ _) (Int.add_le_add_left ih s.val)

lemma pmax_append (u v : List Sign) : pmax (u ++ v) = max (pmax u) (wsum u + pmax v) := by
  induction u with
  | nil =>
    have h0 := pmax_nonneg v
    simp only [List.nil_append, pmax_nil, wsum_nil]
    omega
  | cons s t ih =>
    simp only [List.cons_append, pmax, wsum_cons, ih]
    omega

lemma pmin_append (u v : List Sign) : pmin (u ++ v) = min (pmin u) (wsum u + pmin v) := by
  induction u with
  | nil =>
    have h0 := pmin_nonpos v
    simp only [List.nil_append, pmin_nil, wsum_nil]
    omega
  | cons s t ih =>
    simp only [List.cons_append, pmin, wsum_cons, ih]
    omega

lemma wsum_prefix_le_pmax (u v : List Sign) : wsum u ≤ pmax (u ++ v) := by
  rw [pmax_append]
  exact le_trans (wsum_le_pmax u) (le_max_left _ _)

lemma pmin_le_wsum_prefix (u v : List Sign) : pmin (u ++ v) ≤ wsum u := by
  rw [pmin_append]
  exact le_trans (min_le_left _ _) (pmin_le_wsum u)

lemma pmax_replicate_minus (q : ℕ) : pmax (List.replicate q Sign.minus) = 0 := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [List.replicate_succ, pmax, ih]
    simp [Sign.val]

lemma pmax_plus_minus (q : ℕ) : pmax (Sign.plus :: List.replicate q Sign.minus) = 1 := by
  rw [pmax, pmax_replicate_minus]
  simp [Sign.val]

lemma pmin_replicate_minus (q : ℕ) : pmin (List.replicate q Sign.minus) = -(q : ℤ) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [List.replicate_succ, pmin, ih]
    simp [Sign.val]

lemma pmin_plus_minus (q : ℕ) :
    pmin (Sign.plus :: List.replicate q Sign.minus) = min 0 (1 - (q : ℤ)) := by
  rw [pmin, pmin_replicate_minus]
  simp [Sign.val]
  omega

/-! ## Alternating 2-colored runs and block-shuffles (`[BP22, §7.1]`) -/

/-- A monochromatic run of indexed `{+, -}` subwords. -/
structure ColorRun (ι : Type*) where
  color : Bool
  items : List (ι × List Sign)

namespace ColorRun

variable {ι : Type*}

/-- Flattened `{+, -}` word of a run. -/
def word (r : ColorRun ι) : List Sign :=
  r.items.flatMap Prod.snd

/-- Sequence of item indices in a run. -/
def ids (r : ColorRun ι) : List ι :=
  r.items.map Prod.fst

end ColorRun

section Runs

variable {ι : Type*}

/-- Flattened `{+, -}` word of a list of runs. -/
def runsWord (rs : List (ColorRun ι)) : List Sign :=
  rs.flatMap ColorRun.word

/-- All items of color `c`, in their order across `rs`. -/
def runsColorItems (c : Bool) (rs : List (ColorRun ι)) : List (ι × List Sign) :=
  (rs.filter fun r => r.color == c).flatMap ColorRun.items

/-- Flattened `{+, -}` word restricted to color `c`. -/
def runsColorWord (c : Bool) (rs : List (ColorRun ι)) : List Sign :=
  (runsColorItems c rs).flatMap Prod.snd

/-- All item indices in order across `rs`. -/
def runsIds (rs : List (ColorRun ι)) : List ι :=
  rs.flatMap ColorRun.ids

/-- Number of runs of color `c`. -/
def countColor (c : Bool) (rs : List (ColorRun ι)) : ℕ :=
  (rs.filter fun r => r.color == c).length

/-- Adjacent runs have distinct colors. -/
def Alternating (rs : List (ColorRun ι)) : Prop :=
  rs.IsChain (fun r₁ r₂ => r₁.color ≠ r₂.color)

/-- Every run of `rs₀` remains a contiguous sub-run of some same-color run in `rs`. -/
def RunsContig (rs₀ rs : List (ColorRun ι)) : Prop :=
  ∀ r₀ ∈ rs₀, ∃ r ∈ rs, r.color = r₀.color ∧ r₀.items <:+: r.items

lemma runsContig_refl (rs : List (ColorRun ι)) : RunsContig rs rs :=
  fun r hr => ⟨r, hr, rfl, List.infix_rfl⟩

lemma runsContig_trans {rs₁ rs₂ rs₃ : List (ColorRun ι)}
    (h12 : RunsContig rs₁ rs₂) (h23 : RunsContig rs₂ rs₃) : RunsContig rs₁ rs₃ := by
  intro r₁ hr₁
  obtain ⟨r₂, hr₂, hc12, hinf12⟩ := h12 r₁ hr₁
  obtain ⟨r₃, hr₃, hc23, hinf23⟩ := h23 r₂ hr₂
  exact ⟨r₃, hr₃, hc23.trans hc12, hinf12.trans hinf23⟩

@[simp] lemma runsWord_nil : runsWord ([] : List (ColorRun ι)) = [] := rfl
@[simp] lemma runsWord_cons (r : ColorRun ι) (rs : List (ColorRun ι)) :
    runsWord (r :: rs) = r.word ++ runsWord rs := rfl
lemma runsWord_append (rs₁ rs₂ : List (ColorRun ι)) :
    runsWord (rs₁ ++ rs₂) = runsWord rs₁ ++ runsWord rs₂ :=
  List.flatMap_append

lemma runsColorItems_append (c : Bool) (rs₁ rs₂ : List (ColorRun ι)) :
    runsColorItems c (rs₁ ++ rs₂) = runsColorItems c rs₁ ++ runsColorItems c rs₂ := by
  simp [runsColorItems, List.filter_append, List.flatMap_append]

lemma runsColorWord_append (c : Bool) (rs₁ rs₂ : List (ColorRun ι)) :
    runsColorWord c (rs₁ ++ rs₂) = runsColorWord c rs₁ ++ runsColorWord c rs₂ := by
  simp [runsColorWord, runsColorItems_append, List.flatMap_append]

lemma runsIds_append (rs₁ rs₂ : List (ColorRun ι)) :
    runsIds (rs₁ ++ rs₂) = runsIds rs₁ ++ runsIds rs₂ :=
  List.flatMap_append

/-- Merge consecutive same-color runs. -/
def coalesce : List (ColorRun ι) → List (ColorRun ι)
  | [] => []
  | [r] => [r]
  | r₁ :: r₂ :: rest =>
    if r₁.color = r₂.color then
      coalesce ({ color := r₁.color, items := r₁.items ++ r₂.items } :: rest)
    else
      r₁ :: coalesce (r₂ :: rest)
termination_by rs => rs.length

@[simp] lemma coalesce_nil : coalesce ([] : List (ColorRun ι)) = [] := by
  rw [coalesce]

@[simp] lemma coalesce_singleton (r : ColorRun ι) : coalesce [r] = [r] := by
  rw [coalesce]

lemma coalesce_runsWord (rs : List (ColorRun ι)) :
    runsWord (coalesce rs) = runsWord rs := by
  match rs with
  | [] => simp
  | [_] => simp
  | r₁ :: r₂ :: rest =>
    rw [coalesce]
    split_ifs with h
    · rw [coalesce_runsWord]
      simp [runsWord, ColorRun.word, List.flatMap_append, List.append_assoc]
    · have ih := coalesce_runsWord (r₂ :: rest)
      simp only [runsWord_cons, ih]
termination_by rs.length

lemma coalesce_runsColorItems (c : Bool) (rs : List (ColorRun ι)) :
    runsColorItems c (coalesce rs) = runsColorItems c rs := by
  match rs with
  | [] => simp
  | [_] => simp
  | r₁ :: r₂ :: rest =>
    rw [coalesce]
    split_ifs with h
    · rw [coalesce_runsColorItems]
      by_cases hc : r₁.color == c
      · have hc2 : r₂.color == c := by rw [← h]; exact hc
        simp [runsColorItems, hc, hc2, List.append_assoc]
      · have hc2 : ¬ (r₂.color == c) := by rw [← h]; exact hc
        simp [runsColorItems, hc, hc2]
    · have ih := coalesce_runsColorItems c (r₂ :: rest)
      by_cases hc : r₁.color == c
      · simp only [runsColorItems, List.filter_cons, hc, ↓reduceIte, List.flatMap_cons] at ih ⊢
        rw [ih]
      · simp only [runsColorItems, List.filter_cons, hc, Bool.false_eq_true, ↓reduceIte] at ih ⊢
        exact ih
termination_by rs.length

lemma coalesce_runsIds (rs : List (ColorRun ι)) :
    runsIds (coalesce rs) = runsIds rs := by
  match rs with
  | [] => simp
  | [_] => simp
  | r₁ :: r₂ :: rest =>
    rw [coalesce]
    split_ifs with h
    · rw [coalesce_runsIds]
      simp [runsIds, ColorRun.ids, List.map_append, List.append_assoc]
    · have ih := coalesce_runsIds (r₂ :: rest)
      simp only [runsIds, List.flatMap_cons] at ih ⊢
      rw [ih]
termination_by rs.length

private lemma coalesce_head_color (r : ColorRun ι) (rest : List (ColorRun ι)) :
    ∃ r' rest', coalesce (r :: rest) = r' :: rest' ∧ r'.color = r.color := by
  match rest with
  | [] => exact ⟨r, [], coalesce_singleton r, rfl⟩
  | r₂ :: rest' =>
    rw [coalesce]
    split_ifs with h
    · exact coalesce_head_color { color := r.color, items := r.items ++ r₂.items } rest'
    · exact ⟨r, coalesce (r₂ :: rest'), rfl, rfl⟩
termination_by rest.length

lemma coalesce_alternating (rs : List (ColorRun ι)) : Alternating (coalesce rs) := by
  match rs with
  | [] => simp [Alternating]
  | [_] => simp [Alternating]
  | r₁ :: r₂ :: rest =>
    rw [coalesce]
    split_ifs with h
    · exact coalesce_alternating ({ color := r₁.color, items := r₁.items ++ r₂.items } :: rest)
    · have ih := coalesce_alternating (r₂ :: rest)
      obtain ⟨r', rest', heq, hcol⟩ := coalesce_head_color r₂ rest
      rw [heq] at ih ⊢
      exact List.IsChain.cons_cons (hcol.symm ▸ h) ih
termination_by rs.length

lemma coalesce_runsContig (rs : List (ColorRun ι)) : RunsContig rs (coalesce rs) := by
  match rs with
  | [] => simp [runsContig_refl]
  | [r] => simp [runsContig_refl]
  | r₁ :: r₂ :: rest =>
    rw [coalesce]
    split_ifs with h
    · have ih := coalesce_runsContig ({ color := r₁.color, items := r₁.items ++ r₂.items } :: rest)
      intro r hr
      simp only [List.mem_cons] at hr
      rcases hr with hr1 | hr2 | hr'
      · obtain ⟨r', hr'mem, hc, hinf⟩ := ih _ List.mem_cons_self
        rw [hr1]
        exact ⟨r', hr'mem, hc, (List.infix_append_left (l₁ := r₁.items) (l₂ := r₂.items)).trans hinf⟩
      · obtain ⟨r', hr'mem, hc, hinf⟩ := ih _ List.mem_cons_self
        rw [hr2]
        exact ⟨r', hr'mem, hc.trans h,
          (List.infix_append_right (l₁ := r₁.items) (l₂ := r₂.items)).trans hinf⟩
      · exact ih r (List.mem_cons_of_mem _ hr')
    · have ih := coalesce_runsContig (r₂ :: rest)
      intro r hr
      rcases List.mem_cons.mp hr with hr1 | hr'
      · rw [hr1]
        exact ⟨r₁, List.mem_cons_self, rfl, List.infix_rfl⟩
      · obtain ⟨r', hr'mem, hc, hinf⟩ := ih r hr'
        exact ⟨r', List.mem_cons_of_mem _ hr'mem, hc, hinf⟩
termination_by rs.length

lemma coalesce_nonempty {rs : List (ColorRun ι)} (hne : ∀ r ∈ rs, r.items ≠ []) :
    ∀ r ∈ coalesce rs, r.items ≠ [] := by
  match rs with
  | [] => simp
  | [r] => simpa using hne
  | r₁ :: r₂ :: rest =>
    rw [coalesce]
    split_ifs with h
    · apply coalesce_nonempty
      intro r hr
      rcases List.mem_cons.mp hr with hr1 | hr'
      · rw [hr1]; simp [hne r₁ List.mem_cons_self]
      · exact hne r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr'))
    · intro r hr
      rcases List.mem_cons.mp hr with hr1 | hr'
      · rw [hr1]; exact hne r₁ List.mem_cons_self
      · exact coalesce_nonempty (fun x hx => hne x (List.mem_cons_of_mem _ hx)) r hr'
termination_by rs.length

lemma coalesce_length_le (rs : List (ColorRun ι)) : (coalesce rs).length ≤ rs.length := by
  match rs with
  | [] => simp
  | [_] => simp
  | r₁ :: r₂ :: rest =>
    rw [coalesce]
    split_ifs with h
    · have ih := coalesce_length_le ({ color := r₁.color, items := r₁.items ++ r₂.items } :: rest)
      simp only [List.length_cons] at ih ⊢
      omega
    · have ih := coalesce_length_le (r₂ :: rest)
      simp only [List.length_cons] at ih ⊢
      omega
termination_by rs.length

lemma coalesce_length_lt_of_adj_eq {rs : List (ColorRun ι)}
    (h : ∃ a b r₁ r₂, rs = a ++ [r₁, r₂] ++ b ∧ r₁.color = r₂.color) :
    (coalesce rs).length < rs.length := by
  match rs with
  | [] => rcases h with ⟨a, _, _, _, heq, _⟩; simp at heq
  | [_] =>
    rcases h with ⟨a, b, r₁, r₂, heq, _⟩
    have := congrArg List.length heq
    simp at this
    omega
  | r₁ :: r₂ :: rest =>
    rw [coalesce]
    split_ifs with hcol
    · have hle := coalesce_length_le ({ color := r₁.color, items := r₁.items ++ r₂.items } :: rest)
      simp only [List.length_cons] at hle ⊢
      omega
    · rcases h with ⟨a, b, x₁, x₂, heq, hxeq⟩
      cases a with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, rfl, _⟩
        exact absurd hxeq hcol
      | cons hd tl =>
        simp only [List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨_, htl⟩
        have ih := coalesce_length_lt_of_adj_eq (rs := r₂ :: rest) ⟨tl, b, x₁, x₂, htl, hxeq⟩
        simp only [List.length_cons] at ih ⊢
        omega
termination_by rs.length

/-! ## Claim 7.2: Swapping two adjacent runs -/

/-- **Claim 7.2** (`[BP22, §7.1]`, `cl:swap`): swapping two adjacent runs `r₁, r₂` with
`wsum r₁.word ≥ 0` and `wsum r₂.word ≤ 0` does not increase `pmax`. -/
lemma claim_7_2_pmax (pre suf : List (ColorRun ι)) (r₁ r₂ : ColorRun ι)
    (h1 : 0 ≤ wsum r₁.word) (h2 : wsum r₂.word ≤ 0) :
    pmax (runsWord (pre ++ [r₂, r₁] ++ suf)) ≤ pmax (runsWord (pre ++ [r₁, r₂] ++ suf)) := by
  simp only [runsWord_append, runsWord_cons, runsWord_nil, List.append_nil,
    pmax_append, wsum_append]
  have hp1 : 0 ≤ pmax r₁.word := pmax_nonneg _
  have hp2 : 0 ≤ pmax r₂.word := pmax_nonneg _
  omega

/-- Swapping two adjacent runs of different colors preserves the per-color item sequences. -/
lemma swap_runsColorItems (c : Bool) (pre suf : List (ColorRun ι)) (r₁ r₂ : ColorRun ι)
    (hne : r₁.color ≠ r₂.color) :
    runsColorItems c (pre ++ [r₂, r₁] ++ suf) = runsColorItems c (pre ++ [r₁, r₂] ++ suf) := by
  simp only [runsColorItems_append]
  congr 1; congr 1
  cases hc : c <;> cases h1 : r₁.color <;> cases h2 : r₂.color <;> simp_all [runsColorItems]

/-- Swapping two adjacent runs preserves `runsIds` up to `List.Perm`. -/
lemma swap_runsIds_perm (pre suf : List (ColorRun ι)) (r₁ r₂ : ColorRun ι) :
    (runsIds (pre ++ [r₂, r₁] ++ suf)).Perm (runsIds (pre ++ [r₁, r₂] ++ suf)) := by
  simp only [runsIds_append]
  refine List.Perm.append_right _ (List.Perm.append_left _ ?_)
  simp only [runsIds, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact List.perm_append_comm

/-- Swapping two adjacent runs preserves `RunsContig`. -/
lemma swap_runsContig (pre suf : List (ColorRun ι)) (r₁ r₂ : ColorRun ι) :
    RunsContig (pre ++ [r₁, r₂] ++ suf) (pre ++ [r₂, r₁] ++ suf) := by
  intro r hr
  refine ⟨r, ?_, rfl, List.infix_rfl⟩
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  tauto

/-! ## Helper lemmas on alternating lists and block-sum bounds -/

private lemma isChain_drop_prefix {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h : (l₁ ++ l₂).IsChain R) : l₂.IsChain R := by
  induction l₁ with
  | nil => exact h
  | cons x tl ih =>
    simp only [List.cons_append] at h
    cases htl : tl ++ l₂ with
    | nil =>
      have : l₂ = [] := (List.append_eq_nil_iff.mp htl).2
      rw [this]; simp
    | cons y rest =>
      rw [htl] at h
      cases h with
      | cons_cons _ hrest => exact ih (htl ▸ hrest)

private lemma isChain_adj_of_append {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α} {a b : α}
    (h : (l₁ ++ [a, b] ++ l₂).IsChain R) : R a b := by
  have h1 : ([a, b] ++ l₂).IsChain R :=
    isChain_drop_prefix (by simpa [List.append_assoc] using h : (l₁ ++ ([a, b] ++ l₂)).IsChain R)
  cases h1 with
  | cons_cons hab _ => exact hab

private lemma alternating_split_ne {pre suf : List (ColorRun ι)} {r₁ r₂ : ColorRun ι}
    (halt : Alternating (pre ++ [r₁, r₂] ++ suf)) : r₁.color ≠ r₂.color :=
  isChain_adj_of_append (R := fun x y : ColorRun ι => x.color ≠ y.color) halt

private lemma swap_has_adj_eq_of_length_ge_three {pre suf : List (ColorRun ι)} {r₁ r₂ : ColorRun ι}
    (halt : Alternating (pre ++ [r₁, r₂] ++ suf))
    (hlen : 3 ≤ (pre ++ [r₁, r₂] ++ suf).length) :
    ∃ a b x₁ x₂, pre ++ [r₂, r₁] ++ suf = a ++ [x₁, x₂] ++ b ∧ x₁.color = x₂.color := by
  have h12 : r₁.color ≠ r₂.color := alternating_split_ne halt
  cases hpre : pre.reverse with
  | nil =>
    have hpre_nil : pre = [] := List.reverse_eq_nil_iff.mp hpre
    subst hpre_nil
    cases suf with
    | nil => simp at hlen
    | cons s suf' =>
      have h2s : r₂.color ≠ s.color :=
        isChain_adj_of_append (R := fun x y : ColorRun ι => x.color ≠ y.color)
          (l₁ := [r₁]) (l₂ := suf') halt
      have h1s : r₁.color = s.color := by
        cases hc1 : r₁.color <;> cases hc2 : r₂.color <;> cases hcs : s.color <;> simp_all
      exact ⟨[r₂], suf', r₁, s, by simp, h1s⟩
  | cons p pre_tl =>
    have hpre_eq : pre = pre_tl.reverse ++ [p] := by
      simpa [List.reverse_cons] using congrArg List.reverse hpre
    subst hpre_eq
    have halt_p : p.color ≠ r₁.color :=
      isChain_adj_of_append (R := fun x y : ColorRun ι => x.color ≠ y.color)
        (l₁ := pre_tl.reverse) (l₂ := r₂ :: suf)
        (by simpa [Alternating, List.append_assoc] using halt)
    have hp2 : p.color = r₂.color := by
      cases hcp : p.color <;> cases hc1 : r₁.color <;> cases hc2 : r₂.color <;> simp_all
    exact ⟨pre_tl.reverse, [r₁] ++ suf, p, r₂, by simp [List.append_assoc], hp2⟩

lemma two_mul_countColor_le_of_alternating (c : Bool) (rs : List (ColorRun ι))
    (halt : Alternating rs) :
    2 * countColor c rs ≤ rs.length + 1 := by
  match rs with
  | [] => simp [countColor]
  | [r] =>
    simp only [countColor, List.filter_cons, List.filter_nil, List.length_cons, List.length_nil]
    cases (r.color == c) <;> simp
  | r₁ :: r₂ :: rest =>
    have h12 : r₁.color ≠ r₂.color := by cases halt with | cons_cons h _ => exact h
    have hrest : Alternating rest := by
      cases halt with
      | cons_cons _ h2 =>
        cases h2 with
        | singleton => simp [Alternating]
        | cons_cons _ h3 => exact h3
    have ih := two_mul_countColor_le_of_alternating c rest hrest
    have hpair : (if (r₁.color == c) = true then 1 else 0) +
        (if (r₂.color == c) = true then 1 else 0) = 1 := by
      cases hc : c <;> cases h1 : r₁.color <;> cases h2 : r₂.color <;> simp_all
    simp only [countColor, List.filter_cons, List.length_cons] at ih ⊢
    split_ifs at hpair ⊢ <;> simp_all <;> omega
termination_by rs.length

private lemma wsum_runsWord_eq_sum_color (rs : List (ColorRun ι)) :
    wsum (runsWord rs) = wsum (runsColorWord true rs) + wsum (runsColorWord false rs) := by
  induction rs with
  | nil => simp [runsWord, runsColorWord, runsColorItems]
  | cons r rest ih =>
    simp only [runsWord_cons, wsum_append, ih]
    cases hc : r.color
    · simp [runsColorWord, runsColorItems, hc, ColorRun.word, wsum_append]
      omega
    · simp [runsColorWord, runsColorItems, hc, ColorRun.word, wsum_append]
      omega

private lemma neg_count_le_of_all_neg (c : Bool) (rs : List (ColorRun ι))
    (hneg : ∀ r ∈ rs, wsum r.word < 0) :
    wsum (runsColorWord c rs) ≤ -(countColor c rs : ℤ) := by
  induction rs with
  | nil => simp [runsColorWord, runsColorItems, countColor]
  | cons r rest ih =>
    have hr := hneg r List.mem_cons_self
    have hrest := ih (fun x hx => hneg x (List.mem_cons_of_mem _ hx))
    by_cases hc : r.color == c
    · have h1 : runsColorWord c (r :: rest) = r.word ++ runsColorWord c rest := by
        simp [runsColorWord, runsColorItems, ColorRun.word, hc]
      have h2 : countColor c (r :: rest) = countColor c rest + 1 := by
        simp [countColor, hc]
      rw [h1, h2, wsum_append]
      omega
    · have h1 : runsColorWord c (r :: rest) = runsColorWord c rest := by
        simp [runsColorWord, runsColorItems, hc]
      have h2 : countColor c (r :: rest) = countColor c rest := by
        simp [countColor, hc]
      rw [h1, h2]
      exact hrest

private lemma pos_count_le_of_all_pos (rs : List (ColorRun ι))
    (hpos : ∀ r ∈ rs, 0 < wsum r.word) :
    (rs.length : ℤ) ≤ wsum (runsWord rs) := by
  induction rs with
  | nil => simp
  | cons r rest ih =>
    have hr := hpos r List.mem_cons_self
    have hrest := ih (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
    simp only [runsWord_cons, wsum_append, List.length_cons]
    omega

private lemma length_eq_countColor_add (rs : List (ColorRun ι)) :
    rs.length = countColor true rs + countColor false rs := by
  induction rs with
  | nil => simp [countColor]
  | cons r tl ih =>
    cases hc : r.color <;> simp [countColor, hc] at ih ⊢ <;> omega

/-- Split a list of runs with no swappable adjacent pair `(≥ 0, ≤ 0)` into a negative prefix
and either empty or a `≥ 0` head followed by a strictly positive suffix. -/
private lemma split_no_swap (rs : List (ColorRun ι))
    (hno : ∀ pre r₁ r₂ suf, rs = pre ++ [r₁, r₂] ++ suf → ¬ (0 ≤ wsum r₁.word ∧ wsum r₂.word ≤ 0)) :
    (∀ r ∈ rs, wsum r.word < 0) ∨
    ∃ neg mid pos, rs = neg ++ [mid] ++ pos ∧
      (∀ r ∈ neg, wsum r.word < 0) ∧ 0 ≤ wsum mid.word ∧ (∀ r ∈ pos, 0 < wsum r.word) := by
  induction rs with
  | nil => left; intro r hr; cases hr
  | cons r rest ih =>
    by_cases hr : 0 ≤ wsum r.word
    · right
      refine ⟨[], r, rest, rfl, (fun _ h => by cases h), hr, ?_⟩
      have hprop : ∀ (a : ColorRun ι) (tl : List (ColorRun ι)),
          0 ≤ wsum a.word →
          (∀ pre r₁ r₂ suf, a :: tl = pre ++ [r₁, r₂] ++ suf →
            ¬ (0 ≤ wsum r₁.word ∧ wsum r₂.word ≤ 0)) →
          ∀ x ∈ tl, 0 < wsum x.word := by
        intro a tl
        induction tl generalizing a with
        | nil => intro _ _ _ h; cases h
        | cons b tl' ih2 =>
          intro ha hno' x hx
          have hb : 0 < wsum b.word := by
            by_contra hle
            exact hno' [] a b tl' rfl ⟨ha, by omega⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hb
          · exact ih2 b (by omega)
              (fun pre r₁ r₂ suf heq => hno' (a :: pre) r₁ r₂ suf (by simp [heq])) x hx'
      exact hprop r rest hr hno
    · have hno_rest : ∀ pre r₁ r₂ suf, rest = pre ++ [r₁, r₂] ++ suf →
          ¬ (0 ≤ wsum r₁.word ∧ wsum r₂.word ≤ 0) :=
        fun pre r₁ r₂ suf heq => hno (r :: pre) r₁ r₂ suf (by simp [heq])
      rcases ih hno_rest with hall | ⟨neg, mid, pos, heq, hneg, hmid, hpos⟩
      · left
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · exact hall x hx'
      · right
        refine ⟨r :: neg, mid, pos, by simp [heq], ?_, hmid, hpos⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · exact hneg x hx'

/-- Existence of a reduced alternating list of runs after exhaustive Claim 7.2 swaps. -/
private lemma exists_dealternated_runs (rs : List (ColorRun ι)) (halt : Alternating rs)
    (hne : ∀ r ∈ rs, r.items ≠ []) :
    ∃ rs' : List (ColorRun ι),
      Alternating rs' ∧
      (∀ r ∈ rs', r.items ≠ []) ∧
      RunsContig rs rs' ∧
      (∀ c : Bool, runsColorItems c rs' = runsColorItems c rs) ∧
      (runsIds rs').Perm (runsIds rs) ∧
      pmax (runsWord rs') ≤ pmax (runsWord rs) ∧
      (rs'.length ≤ 2 ∨
        ∀ pre r₁ r₂ suf, rs' = pre ++ [r₁, r₂] ++ suf →
          ¬ (0 ≤ wsum r₁.word ∧ wsum r₂.word ≤ 0)) := by
  by_cases hlen : rs.length ≤ 2
  · exact ⟨rs, halt, hne, runsContig_refl rs, fun _ => rfl, List.Perm.refl _, le_rfl, Or.inl hlen⟩
  · by_cases hswap : ∃ pre r₁ r₂ suf, rs = pre ++ [r₁, r₂] ++ suf ∧
        0 ≤ wsum r₁.word ∧ wsum r₂.word ≤ 0
    · obtain ⟨pre, r₁, r₂, suf, heq, h1, h2⟩ := hswap
      have halt_eq : Alternating (pre ++ [r₁, r₂] ++ suf) := heq ▸ halt
      have h12 : r₁.color ≠ r₂.color := alternating_split_ne halt_eq
      have hge3 : 3 ≤ (pre ++ [r₁, r₂] ++ suf).length := by rw [← heq]; omega
      let rs_sw := pre ++ [r₂, r₁] ++ suf
      let rs_next := coalesce rs_sw
      have hne_sw : ∀ r ∈ rs_sw, r.items ≠ [] := by
        intro r hr
        apply hne r
        rw [heq]
        simp only [rs_sw, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        tauto
      have hlt : rs_next.length < rs.length := by
        have hlt' := coalesce_length_lt_of_adj_eq (swap_has_adj_eq_of_length_ge_three halt_eq hge3)
        have hlen_sw : rs_sw.length = rs.length := by
          rw [heq]; simp only [rs_sw, List.length_append, List.length_cons, List.length_nil]
        exact lt_of_lt_of_eq hlt' hlen_sw
      obtain ⟨rs', halt', hne', hcont', hcol', hperm', hpmax', hstop'⟩ :=
        exists_dealternated_runs rs_next (coalesce_alternating rs_sw) (coalesce_nonempty hne_sw)
      refine ⟨rs', halt', hne', ?_, ?_, ?_, ?_, hstop'⟩
      · exact runsContig_trans
          (heq ▸ runsContig_trans (swap_runsContig pre suf r₁ r₂) (coalesce_runsContig rs_sw))
          hcont'
      · intro c
        rw [hcol' c, coalesce_runsColorItems c rs_sw, swap_runsColorItems c pre suf r₁ r₂ h12,
          ← heq]
      · exact hperm'.trans (by
          rw [coalesce_runsIds rs_sw, heq]
          exact swap_runsIds_perm pre suf r₁ r₂)
      · exact le_trans hpmax' (by
          rw [coalesce_runsWord rs_sw, heq]
          exact claim_7_2_pmax pre suf r₁ r₂ h1 h2)
    · refine ⟨rs, halt, hne, runsContig_refl rs, fun _ => rfl, List.Perm.refl _, le_rfl,
        Or.inr fun pre r₁ r₂ suf heq ⟨h1, h2⟩ => hswap ⟨pre, r₁, r₂, suf, heq, h1, h2⟩⟩
termination_by rs.length
decreasing_by exact hlt

private lemma countColor_le_of_stop {rs' : List (ColorRun ι)} (halt' : Alternating rs')
    {a b : ℕ} (hpmax_a : pmax (runsWord rs') ≤ (a : ℤ))
    (hb : ∀ c : Bool, -(b : ℤ) ≤ pmin (runsColorWord c rs'))
    (hstop : rs'.length ≤ 2 ∨
      ∀ pre r₁ r₂ suf, rs' = pre ++ [r₁, r₂] ++ suf → ¬ (0 ≤ wsum r₁.word ∧ wsum r₂.word ≤ 0)) :
    ∀ c : Bool, countColor c rs' ≤ a / 2 + 2 * b + 1 := by
  intro c
  have h2 := two_mul_countColor_le_of_alternating c rs' halt'
  rcases hstop with hle2 | hno
  · omega
  · have hlen_bound : rs'.length ≤ a + 4 * b + 1 := by
      rcases split_no_swap rs' hno with hall_neg | ⟨neg, mid, pos, heq, hneg, hmid, hpos⟩
      · have hcount : ∀ c' : Bool, countColor c' rs' ≤ b := by
          intro c'
          have h1 := neg_count_le_of_all_neg c' rs' hall_neg
          have h2' : -(b : ℤ) ≤ wsum (runsColorWord c' rs') :=
            le_trans (hb c') (pmin_le_wsum _)
          omega
        have hsum_cnt := length_eq_countColor_add rs'
        have ht := hcount true
        have hf := hcount false
        omega
      · have hneg_sum_c : ∀ c' : Bool, -(b : ℤ) ≤ wsum (runsColorWord c' neg) := by
          intro c'
          have hpref : runsColorWord c' rs' =
              runsColorWord c' neg ++ runsColorWord c' ([mid] ++ pos) := by
            rw [heq, List.append_assoc, runsColorWord_append]
          have h3 := hb c'
          rw [hpref] at h3
          exact le_trans h3 (pmin_le_wsum_prefix _ _)
        have hcount_neg : ∀ c' : Bool, countColor c' neg ≤ b := by
          intro c'
          have h1 := neg_count_le_of_all_neg c' neg hneg
          have h2' := hneg_sum_c c'
          omega
        have hneg_len : neg.length ≤ 2 * b := by
          have hsum_cnt := length_eq_countColor_add neg
          have ht := hcount_neg true
          have hf := hcount_neg false
          omega
        have hneg_sum : -(2 * (b : ℤ)) ≤ wsum (runsWord neg) := by
          rw [wsum_runsWord_eq_sum_color neg]
          have ht := hneg_sum_c true
          have hf := hneg_sum_c false
          omega
        have hpos_len : (pos.length : ℤ) ≤ wsum (runsWord pos) := pos_count_le_of_all_pos pos hpos
        have htot_sum : wsum (runsWord rs') ≤ (a : ℤ) := le_trans (wsum_le_pmax _) hpmax_a
        have hsplit_sum : wsum (runsWord rs') =
            wsum (runsWord neg) + wsum mid.word + wsum (runsWord pos) := by
          rw [heq, runsWord_append, runsWord_append, wsum_append, wsum_append]
          simp [runsWord]
        have hlen_eq : rs'.length = neg.length + 1 + pos.length := by
          rw [heq]; simp only [List.length_append, List.length_cons, List.length_nil]
        omega
    omega

/-! ## Lemma 7.1 (`[BP22, §7.1]`, `lem:reorder-two`) -/

/-- **Lemma 7.1 (runs version)** (`[BP22, §7.1]`, `lem:reorder-two`):
given an alternating list of nonempty 2-colored `{+, -}` runs with `pmax ≤ a` and monochromatic
`pmin ≥ -b`, there is a block-shuffled alternating list `rs'` with `pmax ≤ pmax(rs) ≤ a`
and at most `a / 2 + 2 * b + 1` runs of each color. -/
theorem lemma_7_1_runs (rs : List (ColorRun ι)) (halt : Alternating rs)
    (hne : ∀ r ∈ rs, r.items ≠ [])
    {a b : ℕ} (ha : pmax (runsWord rs) ≤ (a : ℤ))
    (hb : ∀ c : Bool, -(b : ℤ) ≤ pmin (runsColorWord c rs)) :
    ∃ rs' : List (ColorRun ι),
      Alternating rs' ∧
      (∀ r ∈ rs', r.items ≠ []) ∧
      RunsContig rs rs' ∧
      (∀ c : Bool, runsColorItems c rs' = runsColorItems c rs) ∧
      (runsIds rs').Perm (runsIds rs) ∧
      pmax (runsWord rs') ≤ pmax (runsWord rs) ∧
      ∀ c : Bool, countColor c rs' ≤ a / 2 + 2 * b + 1 := by
  obtain ⟨rs', halt', hne', hcont, hcol, hperm, hpmax, hstop⟩ :=
    exists_dealternated_runs rs halt hne
  have hb' : ∀ c : Bool, -(b : ℤ) ≤ pmin (runsColorWord c rs') := fun c => by
    simp only [runsColorWord, hcol c]; exact hb c
  exact ⟨rs', halt', hne', hcont, hcol, hperm, hpmax,
    countColor_le_of_stop halt' (le_trans hpmax ha) hb' hstop⟩

/-- Group a list of colored indexed subwords into maximal alternating runs. -/
def toRuns (xs : List (ι × Bool × List Sign)) : List (ColorRun ι) :=
  coalesce (xs.map fun x => { color := x.2.1, items := [(x.1, x.2.2)] })

lemma toRuns_alternating (xs : List (ι × Bool × List Sign)) : Alternating (toRuns xs) :=
  coalesce_alternating _

lemma toRuns_runsWord (xs : List (ι × Bool × List Sign)) :
    runsWord (toRuns xs) = xs.flatMap fun x => x.2.2 := by
  rw [toRuns, coalesce_runsWord]
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    simp only [List.map_cons, runsWord_cons, ColorRun.word, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, ih]

lemma toRuns_runsColorItems (c : Bool) (xs : List (ι × Bool × List Sign)) :
    runsColorItems c (toRuns xs) =
      (xs.filter fun x => x.2.1 == c).map fun x => (x.1, x.2.2) := by
  rw [toRuns, coalesce_runsColorItems]
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    by_cases hc : x.2.1 == c
    · simp only [List.map_cons, runsColorItems, List.filter_cons, hc, ↓reduceIte,
        List.flatMap_cons, List.singleton_append] at ih ⊢
      exact congrArg _ ih
    · simp only [List.map_cons, runsColorItems, List.filter_cons, hc,
        Bool.false_eq_true, ↓reduceIte] at ih ⊢
      exact ih

lemma toRuns_runsIds (xs : List (ι × Bool × List Sign)) :
    runsIds (toRuns xs) = xs.map Prod.fst := by
  rw [toRuns, coalesce_runsIds]
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    simp only [List.map_cons, runsIds, ColorRun.ids, List.flatMap_cons, List.map_nil,
      List.singleton_append] at ih ⊢
    exact congrArg _ ih

private lemma coalesce_merge_adj (l₁ l₂ : List (ColorRun ι)) (r₁ r₂ : ColorRun ι)
    (h12 : r₁.color = r₂.color) :
    coalesce (l₁ ++ [r₁, r₂] ++ l₂) =
      coalesce (l₁ ++ [{ color := r₁.color, items := r₁.items ++ r₂.items }] ++ l₂) := by
  match l₁ with
  | [] =>
    simp only [List.nil_append, List.cons_append]
    rw [coalesce]
    simp only [h12, ↓reduceIte]
  | [x] =>
    simp only [List.cons_append, List.nil_append]
    rw [coalesce]
    conv_rhs => rw [coalesce]
    by_cases hx : x.color = r₁.color
    · simp only [hx, ↓reduceIte]
      rw [coalesce]
      simp only [h12, ↓reduceIte, List.append_assoc]
    · simp only [hx, ↓reduceIte]
      congr 1
      rw [coalesce]
      simp only [h12, ↓reduceIte]
  | x :: y :: tl =>
    simp only [List.cons_append]
    rw [coalesce, coalesce]
    split_ifs with hxy
    · exact coalesce_merge_adj
        ({ color := x.color, items := x.items ++ y.items } :: tl) l₂ r₁ r₂ h12
    · congr 1
      exact coalesce_merge_adj (y :: tl) l₂ r₁ r₂ h12
termination_by l₁.length

/-- Two consecutive same-color items in `xs` appear consecutively in some run of `toRuns xs`. -/
lemma toRuns_adj_same_color {xs : List (ι × Bool × List Sign)}
    {a b : ι × Bool × List Sign} (hab : [a, b] <:+: xs) (hcol : a.2.1 = b.2.1) :
    ∃ r ∈ toRuns xs, r.color = a.2.1 ∧ [(a.1, a.2.2), (b.1, b.2.2)] <:+: r.items := by
  rcases hab with ⟨pre, suf, rfl⟩
  let f : ι × Bool × List Sign → ColorRun ι := fun x => { color := x.2.1, items := [(x.1, x.2.2)] }
  have hmap : (pre ++ [a, b] ++ suf).map f = pre.map f ++ [f a, f b] ++ suf.map f := by simp
  rw [toRuns, hmap, coalesce_merge_adj (pre.map f) (suf.map f) (f a) (f b) hcol]
  have hmem : ({ color := a.2.1, items := [(a.1, a.2.2), (b.1, b.2.2)] } : ColorRun ι) ∈
      pre.map f ++ [{ color := (f a).color, items := (f a).items ++ (f b).items }] ++ suf.map f := by
    simp [f]
  exact coalesce_runsContig _ _ hmem

/-- **Lemma 7.1 (permutation version on `Fin m`)** (`[BP22, §7.1]`):
produces an explicit permutation `π : Equiv.Perm (Fin m)` and its alternating monochromatic run
decomposition `rs'`, preserving same-color order, contiguity of consecutive same-color indices,
`pmax`, and bounding the number of runs of each color by `a / 2 + 2 * b + 1`. -/
theorem lemma_7_1_perm {m : ℕ} (color : Fin m → Bool) (word : Fin m → List Sign)
    {a b : ℕ}
    (ha : pmax ((List.finRange m).flatMap word) ≤ (a : ℤ))
    (hb : ∀ c : Bool,
      -(b : ℤ) ≤ pmin (((List.finRange m).filter fun i => color i == c).flatMap word)) :
    ∃ (π : Equiv.Perm (Fin m)) (rs' : List (ColorRun (Fin m))),
      Alternating rs' ∧
      (∀ r ∈ rs', r.items ≠ []) ∧
      (∀ r ∈ rs', ∀ x ∈ r.items, color x.1 = r.color ∧ x.2 = word x.1) ∧
      runsIds rs' = (List.finRange m).map π ∧
      (∀ c : Bool, countColor c rs' ≤ a / 2 + 2 * b + 1) ∧
      (∀ i j : Fin m, color (π i) = color (π j) → i < j → π i < π j) ∧
      (∀ (i : Fin m) (hi : i.1 + 1 < m), color i = color ⟨i.1 + 1, hi⟩ →
        (π.symm ⟨i.1 + 1, hi⟩).1 = (π.symm i).1 + 1) ∧
      pmax ((List.finRange m).flatMap fun i => word (π i)) ≤
        pmax ((List.finRange m).flatMap word) := by
  let xs : List (Fin m × Bool × List Sign) :=
    (List.finRange m).map fun i => (i, color i, word i)
  let rs : List (ColorRun (Fin m)) := toRuns xs
  have hne_rs : ∀ r ∈ rs, r.items ≠ [] := by
    apply coalesce_nonempty
    intro r hr
    rcases List.mem_map.mp hr with ⟨x, _, rfl⟩
    simp
  have hword_rs : runsWord rs = (List.finRange m).flatMap word := by
    rw [toRuns_runsWord]
    simp [xs, List.flatMap_map]
  have hcolItems_rs : ∀ c : Bool,
      runsColorItems c rs =
        ((List.finRange m).filter fun i => color i == c).map fun i => (i, word i) := by
    intro c
    rw [toRuns_runsColorItems]
    simp [xs, List.filter_map, List.map_map, Function.comp_def]
  have hcolWord_rs : ∀ c : Bool,
      runsColorWord c rs = ((List.finRange m).filter fun i => color i == c).flatMap word := by
    intro c
    rw [runsColorWord, hcolItems_rs c, List.flatMap_map]
  have hids_rs : runsIds rs = List.finRange m := by
    rw [toRuns_runsIds]
    simp [xs, Function.comp_def]
  obtain ⟨rs', halt', hne', hcont, hcol, hperm, hpmax, hcount_bound⟩ :=
    lemma_7_1_runs rs (toRuns_alternating xs) hne_rs (hword_rs ▸ ha)
      (fun c => by rw [hcolWord_rs c]; exact hb c)
  have hitems_spec : ∀ r ∈ rs', ∀ x ∈ r.items, color x.1 = r.color ∧ x.2 = word x.1 := by
    intro r hr x hx
    have hx_mem : x ∈ runsColorItems r.color rs' := by
      simp only [runsColorItems, List.mem_flatMap, List.mem_filter]
      exact ⟨r, ⟨hr, beq_self_eq_true _⟩, hx⟩
    rw [hcol r.color, hcolItems_rs r.color] at hx_mem
    rcases List.mem_map.mp hx_mem with ⟨i, hi, hix⟩
    have hci : color i = r.color := by
      have := (List.mem_filter.mp hi).2
      simpa using this
    subst hix
    exact ⟨hci, rfl⟩
  rw [hids_rs] at hperm
  have hlen_ids : (runsIds rs').length = m := by
    rw [hperm.length_eq, List.length_finRange]
  have hnodup_ids : (runsIds rs').Nodup := hperm.nodup_iff.mpr (List.nodup_finRange m)
  let f : Fin m → Fin m := fun i => (runsIds rs')[i.1]'(by omega)
  have hf_inj : Function.Injective f := by
    intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup_ids).mp hij)
  let π : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hπ_apply : ∀ i : Fin m, π i = (runsIds rs')[i.1]'(by omega) := fun _ => rfl
  have hids_eq : runsIds rs' = (List.finRange m).map π := by
    apply List.ext_getElem (by rw [hlen_ids, List.length_map, List.length_finRange])
    intro k hk1 hk2
    simp [hπ_apply]
  have hword_rs' : runsWord rs' = (List.finRange m).flatMap fun i => word (π i) := by
    have hflat : ∀ (l : List (ColorRun (Fin m))),
        (∀ r ∈ l, ∀ x ∈ r.items, x.2 = word x.1) →
        runsWord l = (runsIds l).flatMap word := by
      intro l hl
      induction l with
      | nil => rfl
      | cons r tl ih =>
        have hr_w : r.word = r.ids.flatMap word := by
          have hr := hl r List.mem_cons_self
          unfold ColorRun.word ColorRun.ids
          rw [List.flatMap_map]
          clear ih hl
          generalize r.items = its at hr ⊢
          induction its with
          | nil => rfl
          | cons x xtl ihx =>
            have h1 := hr x List.mem_cons_self
            have h2 := ihx fun y hy => hr y (List.mem_cons_of_mem _ hy)
            simp only [List.flatMap_cons, h1, h2]
        have htl := ih fun r' hr' => hl r' (List.mem_cons_of_mem _ hr')
        simp only [runsWord_cons, runsIds, List.flatMap_cons, List.flatMap_append, hr_w]
        exact congrArg _ htl
    rw [hflat rs' (fun r hr x hx => (hitems_spec r hr x hx).2), hids_eq, List.flatMap_map]
  have hfilter_eq : ∀ c : Bool,
      ((List.finRange m).map π).filter (fun i => color i == c) =
        (List.finRange m).filter (fun i => color i == c) := by
    intro c
    have h1 : (runsIds rs').filter (fun i => color i == c) =
        (runsColorItems c rs').map Prod.fst := by
      have haux : ∀ (l : List (ColorRun (Fin m))),
          (∀ r ∈ l, ∀ x ∈ r.items, color x.1 = r.color) →
          (runsIds l).filter (fun i => color i == c) = (runsColorItems c l).map Prod.fst := by
        intro l hl
        induction l with
        | nil => rfl
        | cons r tl ih =>
          have hr := hl r List.mem_cons_self
          have htl := ih fun r' hr' => hl r' (List.mem_cons_of_mem _ hr')
          simp only [runsIds, runsColorItems, List.flatMap_cons, List.filter_append,
            List.filter_cons]
          by_cases hrc : r.color == c
          · simp only [hrc, ↓reduceIte, List.flatMap_cons, List.map_append]
            congr 1
            · unfold ColorRun.ids
              rw [List.filter_eq_self.mpr]
              intro i hi
              rcases List.mem_map.mp hi with ⟨x, hx, rfl⟩
              rw [hr x hx]; exact hrc
          · simp only [hrc, Bool.false_eq_true, ↓reduceIte]
            have hempty : r.ids.filter (fun i => color i == c) = [] := by
              rw [List.filter_eq_nil_iff]
              intro i hi
              rcases List.mem_map.mp hi with ⟨x, hx, rfl⟩
              rw [hr x hx]; exact hrc
            rw [hempty, List.nil_append]
            exact htl
      exact haux rs' fun r hr x hx => (hitems_spec r hr x hx).1
    rw [← hids_eq, h1, hcol c, hcolItems_rs c, List.map_map]
    simp [Function.comp_def]
  have hmono : ∀ i j : Fin m, color (π i) = color (π j) → i < j → π i < π j := by
    intro i j hcij hij
    let c := color (π i)
    have hpair : (((List.finRange m).map π).filter (fun x => color x == c)).Pairwise (· < ·) := by
      rw [hfilter_eq c]
      exact (List.pairwise_lt_finRange m).filter _
    have hmap_filter : ((List.finRange m).map π).filter (fun x => color x == c) =
        ((List.finRange m).filter (fun k => color (π k) == c)).map π := by
      rw [List.filter_map]; rfl
    rw [hmap_filter, List.pairwise_map] at hpair
    have hlt_filt : ∀ (l : List (Fin m)) (p : Fin m → Bool),
        l.Pairwise (· < ·) →
        (l.filter p).Pairwise (fun x y => π x < π y) →
        ∀ x y, x ∈ l.filter p → y ∈ l.filter p → x < y → π x < π y := by
      intro l p hlt hp
      induction l with
      | nil => intro _ _ hx; cases hx
      | cons hd tl ih =>
        have ⟨hhd, htl⟩ := List.pairwise_cons.mp hlt
        intro x y hx hy hxy
        by_cases hphd : p hd
        · simp only [List.filter_cons, hphd, ↓reduceIte, List.mem_cons, List.pairwise_cons] at hp hx hy
          rcases hx with rfl | hx'
          · rcases hy with rfl | hy'
            · exact absurd hxy (lt_irrefl _)
            · exact hp.1 y hy'
          · rcases hy with rfl | hy'
            · exact absurd (hhd x (List.mem_filter.mp hx').1) (not_lt.mpr (le_of_lt hxy))
            · exact ih htl hp.2 x y hx' hy' hxy
        · simp only [List.filter_cons, hphd, Bool.false_eq_true, ↓reduceIte] at hp hx hy
          exact ih htl hp x y hx hy hxy
    exact hlt_filt (List.finRange m) (fun k => color (π k) == c)
      (List.pairwise_lt_finRange m) hpair i j
      (List.mem_filter.mpr ⟨List.mem_finRange i, by simp [c]⟩)
      (List.mem_filter.mpr ⟨List.mem_finRange j, by simp [c, hcij]⟩) hij
  have hadj : ∀ (i : Fin m) (hi : i.1 + 1 < m), color i = color ⟨i.1 + 1, hi⟩ →
      (π.symm ⟨i.1 + 1, hi⟩).1 = (π.symm i).1 + 1 := by
    intro i hi hcol_adj
    let j : Fin m := ⟨i.1 + 1, hi⟩
    have hij_in_fin : [i, j] <:+: List.finRange m := by
      refine ⟨(List.finRange m).take i.1, (List.finRange m).drop (i.1 + 2), ?_⟩
      apply List.ext_getElem
      · simp; omega
      · intro k hk1 hk2
        simp only [List.getElem_finRange]
        by_cases h1 : k < i.1
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
          simp
        · by_cases h2 : k = i.1
          · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
            simp [h2]
          · by_cases h3 : k = i.1 + 1
            · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
              simp [j, h3]
            · rw [List.getElem_append_right (by simp; omega)]
              simp; omega
    have hab_xs : [(i, color i, word i), (j, color j, word j)] <:+: xs := by
      rcases hij_in_fin with ⟨pre, suf, heq⟩
      let g : Fin m → Fin m × Bool × List Sign := fun k => (k, color k, word k)
      refine ⟨pre.map g, suf.map g, ?_⟩
      simp only [xs, ← heq, List.map_append, List.map_cons, List.map_nil, g]
    obtain ⟨r₀, hr₀, _, hinf₀⟩ := toRuns_adj_same_color hab_xs hcol_adj
    obtain ⟨r', hr', _, hinf'⟩ := hcont r₀ hr₀
    have hinf_ids : [i, j] <:+: runsIds rs' := by
      have h1 : [i, j] <:+: r'.ids := by
        rcases hinf₀.trans hinf' with ⟨p, s, heq⟩
        refine ⟨p.map Prod.fst, s.map Prod.fst, ?_⟩
        unfold ColorRun.ids
        rw [← heq]
        simp
      rcases List.append_of_mem hr' with ⟨p, s, hrs'⟩
      rcases h1 with ⟨p', s', hr'eq⟩
      refine ⟨runsIds p ++ p', s' ++ runsIds s, ?_⟩
      rw [hrs', runsIds_append]
      simp only [runsIds, List.flatMap_cons, ← hr'eq]
      simp [List.append_assoc]
    rw [hids_eq] at hinf_ids
    rcases hinf_ids with ⟨p, s, heq⟩
    have hplen : p.length + 1 < m := by
      have := congrArg List.length heq
      simp at this
      omega
    have hpi : π ⟨p.length, by omega⟩ = i := by
      have hget := congrArg (fun l => l[p.length]?) heq
      have hL : (p ++ [i, j] ++ s)[p.length]? = some i := by
        rw [List.getElem?_append_left (by simp), List.getElem?_append_right (by omega)]
        simp
      have hR : ((List.finRange m).map π)[p.length]? = some (π ⟨p.length, by omega⟩) := by
        simp [(by omega : p.length < m)]
      rw [hL, hR] at hget
      exact (Option.some.inj hget).symm
    have hpj : π ⟨p.length + 1, hplen⟩ = j := by
      have hget := congrArg (fun l => l[p.length + 1]?) heq
      have hL : (p ++ [i, j] ++ s)[p.length + 1]? = some j := by
        rw [List.getElem?_append_left (by simp), List.getElem?_append_right (by omega)]
        have : p.length + 1 - p.length = 1 := by omega
        simp [this]
      have hR : ((List.finRange m).map π)[p.length + 1]? = some (π ⟨p.length + 1, hplen⟩) := by
        simp [hplen]
      rw [hL, hR] at hget
      exact (Option.some.inj hget).symm
    have hsi : π.symm i = ⟨p.length, by omega⟩ := (π.symm_apply_eq).mpr hpi.symm
    have hsj : π.symm j = ⟨p.length + 1, hplen⟩ := (π.symm_apply_eq).mpr hpj.symm
    change (π.symm j).1 = (π.symm i).1 + 1
    rw [hsi, hsj]
  refine ⟨π, rs', halt', hne', hitems_spec, hids_eq, hcount_bound, hmono, hadj, ?_⟩
  rw [← hword_rs', ← hword_rs]
  exact hpmax

end Runs

/-! ## Bodlaender–Kloks Typical Sequences (`[BK96, §3]`)

This section formalizes the typical-sequence calculus of Bodlaender & Kloks (*J. Algorithms* 21(2),
1996, Section 3, pp. 363–371) for `List ℕ`:

* Typical reduction steps (`TypicalStep`, `TypicalReduces`, `IsTypical`, `[BK96, §3, Def. 3.1]`).
* Extensions (`IsExtension`, `a ∈ E(s)`), pointwise dominance (`SeqLe`, `a ≼ b`), and extension
  dominance (`ExtLe`, `s ≼_E t`) (`[BK96, Lemmas 3.6–3.9]`).
* Canonical typical-sequence function `typicalSeq` (`τ`), uniqueness / confluence
  (`typicalSeq_unique`, `[BK96, Lemma 3.2]`), length bound `≤ 2k + 1` (`typicalSeq_length_le`,
  `[BK96, Lemma 3.3]`), and computable enumeration `allTypicalSeqs k` with cardinality bound
  `3 * (allTypicalSeqs k).card ≤ 8 * 2 ^ (2 * k)` (`allTypicalSeqs_card_bound`,
  `[BK96, Lemma 3.5]`).
* Interleaving / join addition (`IsSeqSum`, `c ∈ s ⊕ t`), monotonicity under `ExtLe`
  (`isSeqSum_mono`, `[BK96, Lemma 3.12]`), typicality (`isSeqSum_typicalSeq`,
  `[BK96, Lemmas 3.13–3.14]`), splitting (`extLe_append_split`), and computable bounded sum
  enumeration (`typicalSums`).
-/

section TypicalSeqBK96

/-! ### List minimum and maximum for `List ℕ` -/

/-- Minimum element of a `List ℕ` (returns `0` on `[]`). -/
def seqMin : List ℕ → ℕ
  | [] => 0
  | [x] => x
  | x :: y :: rest => min x (seqMin (y :: rest))

/-- Maximum element of a `List ℕ` (returns `0` on `[]`). -/
def seqMax : List ℕ → ℕ
  | [] => 0
  | [x] => x
  | x :: y :: rest => max x (seqMax (y :: rest))

lemma seqMin_le_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) : seqMin l ≤ x := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hx
      rw [hx]; exact le_rfl
    | cons b tl =>
      rw [seqMin]
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (ih hx')

lemma seqMin_mem {l : List ℕ} (hne : l ≠ []) : seqMin l ∈ l := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil => simp [seqMin]
    | cons b tl =>
      rw [seqMin]
      rcases min_cases a (seqMin (b :: tl)) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; exact List.mem_cons_self
      · rw [h]; exact List.mem_cons_of_mem _ (ih (List.cons_ne_nil _ _))

lemma le_seqMax_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ seqMax l := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hx
      rw [hx]; exact le_rfl
    | cons b tl =>
      rw [seqMax]
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_max_left _ _
      · exact le_trans (ih hx') (le_max_right _ _)

lemma seqMax_mem {l : List ℕ} (hne : l ≠ []) : seqMax l ∈ l := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil => simp [seqMax]
    | cons b tl =>
      rw [seqMax]
      rcases max_cases a (seqMax (b :: tl)) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; exact List.mem_cons_self
      · rw [h]; exact List.mem_cons_of_mem _ (ih (List.cons_ne_nil _ _))

lemma seqMin_le_seqMax (l : List ℕ) : seqMin l ≤ seqMax l := by
  cases l with
  | nil => simp [seqMin, seqMax]
  | cons a rest => exact le_seqMax_of_mem (seqMin_mem (List.cons_ne_nil a rest))

lemma le_seqMin_iff {l : List ℕ} (hne : l ≠ []) {b : ℕ} :
    b ≤ seqMin l ↔ ∀ x ∈ l, b ≤ x :=
  ⟨fun h x hx => le_trans h (seqMin_le_of_mem hx), fun h => h _ (seqMin_mem hne)⟩

lemma seqMax_le_iff {l : List ℕ} (hne : l ≠ []) {b : ℕ} :
    seqMax l ≤ b ↔ ∀ x ∈ l, x ≤ b :=
  ⟨fun h x hx => le_trans (le_seqMax_of_mem hx) h, fun h => h _ (seqMax_mem hne)⟩

lemma seqMin_eq_of_mem_iff {a b : List ℕ} (ha : a ≠ []) (hb : b ≠ [])
    (h : ∀ x, x ∈ a ↔ x ∈ b) : seqMin a = seqMin b :=
  le_antisymm ((le_seqMin_iff hb).mpr fun x hx => seqMin_le_of_mem ((h x).mpr hx))
    ((le_seqMin_iff ha).mpr fun x hx => seqMin_le_of_mem ((h x).mp hx))

lemma seqMax_eq_of_mem_iff {a b : List ℕ} (ha : a ≠ []) (hb : b ≠ [])
    (h : ∀ x, x ∈ a ↔ x ∈ b) : seqMax a = seqMax b :=
  le_antisymm ((seqMax_le_iff ha).mpr fun x hx => le_seqMax_of_mem ((h x).mp hx))
    ((seqMax_le_iff hb).mpr fun x hx => le_seqMax_of_mem ((h x).mpr hx))

/-- Order-reversing reflection `x ↦ M - x` on lists bounded above by `M`. -/
def flipSeq (M : ℕ) (l : List ℕ) : List ℕ := l.map (M - ·)

lemma flipSeq_flipSeq {M : ℕ} {l : List ℕ} (hM : ∀ x ∈ l, x ≤ M) :
    flipSeq M (flipSeq M l) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx := hM x List.mem_cons_self
    have hxs := ih fun y hy => hM y (List.mem_cons_of_mem _ hy)
    simp only [flipSeq, List.map_cons] at hxs ⊢
    congr 1; omega

/-! ### Extensions, dominance `≼`, `≼_E`, and addition `⊕` (`[BK96, §3, Lemmas 3.6–3.14]`) -/

/-- `IsExtension s a` (`a ∈ E(s)` in `[BK96, §3]`): `a` is obtained from `s` by repeating each
entry one or more times. -/
inductive IsExtension : List ℕ → List ℕ → Prop
  | nil : IsExtension [] []
  | cons {x : ℕ} {k : ℕ} (hk : 0 < k) {xs a : List ℕ} (h : IsExtension xs a) :
      IsExtension (x :: xs) (List.replicate k x ++ a)

lemma isExtension_refl (s : List ℕ) : IsExtension s s := by
  induction s with
  | nil => exact .nil
  | cons x xs ih =>
    simpa using IsExtension.cons (x := x) (k := 1) (by omega) ih

lemma isExtension_nil_left {a : List ℕ} (h : IsExtension [] a) : a = [] := by
  cases h; rfl

lemma isExtension_nil_right {s : List ℕ} (h : IsExtension s []) : s = [] := by
  generalize heq : ([] : List ℕ) = a at h
  cases h with
  | nil => rfl
  | cons hk _ =>
    have hlen := congrArg List.length heq
    simp at hlen; omega

lemma isExtension_ne_nil_iff {s a : List ℕ} (h : IsExtension s a) : s ≠ [] ↔ a ≠ [] := by
  constructor
  · intro hs ha; subst ha; exact hs (isExtension_nil_right h)
  · intro ha hs; subst hs; exact ha (isExtension_nil_left h)

lemma isExtension_singleton {x : ℕ} {k : ℕ} (hk : 0 < k) :
    IsExtension [x] (List.replicate k x) := by
  simpa using IsExtension.cons (x := x) hk IsExtension.nil

lemma isExtension_append {s₁ s₂ a₁ a₂ : List ℕ}
    (h₁ : IsExtension s₁ a₁) (h₂ : IsExtension s₂ a₂) :
    IsExtension (s₁ ++ s₂) (a₁ ++ a₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons hk _ ih =>
    simp only [List.cons_append, List.append_assoc]
    exact IsExtension.cons hk ih

lemma isExtension_mem_iff {s a : List ℕ} (h : IsExtension s a) (v : ℕ) : v ∈ a ↔ v ∈ s := by
  induction h with
  | nil => simp
  | cons hk _ ih =>
    simp only [List.mem_append, List.mem_replicate, List.mem_cons, ih]
    constructor
    · rintro (⟨_, rfl⟩ | hv)
      · left; rfl
      · right; exact hv
    · rintro (rfl | hv)
      · left; exact ⟨by omega, rfl⟩
      · right; exact hv

lemma isExtension_seqMin {s a : List ℕ} (h : IsExtension s a) : seqMin a = seqMin s := by
  by_cases hs : s = []
  · subst hs; rw [isExtension_nil_left h]
  · exact seqMin_eq_of_mem_iff ((isExtension_ne_nil_iff h).mp hs) hs (isExtension_mem_iff h)

lemma isExtension_seqMax {s a : List ℕ} (h : IsExtension s a) : seqMax a = seqMax s := by
  by_cases hs : s = []
  · subst hs; rw [isExtension_nil_left h]
  · exact seqMax_eq_of_mem_iff ((isExtension_ne_nil_iff h).mp hs) hs (isExtension_mem_iff h)

lemma isExtension_reverse {s a : List ℕ} (h : IsExtension s a) :
    IsExtension s.reverse a.reverse := by
  induction h with
  | nil => exact .nil
  | cons hk _ ih =>
    simp only [List.reverse_cons, List.reverse_append, List.reverse_replicate]
    exact isExtension_append ih (isExtension_singleton hk)

lemma isExtension_flipSeq (M : ℕ) {s a : List ℕ} (h : IsExtension s a) :
    IsExtension (flipSeq M s) (flipSeq M a) := by
  induction h with
  | nil => exact .nil
  | cons hk _ ih =>
    simp only [flipSeq, List.map_cons, List.map_append, List.map_replicate]
    exact IsExtension.cons hk ih

lemma isExtension_replicate_left {k : ℕ} (hk : 0 < k) {x : ℕ} {a : List ℕ}
    (h : IsExtension (List.replicate k x) a) :
    ∃ m, 0 < m ∧ a = List.replicate m x := by
  induction k generalizing a with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      cases h with
      | cons hk' h' =>
        rw [isExtension_nil_left h', List.append_nil]
        exact ⟨_, hk', rfl⟩
    | succ n' =>
      rw [List.replicate_succ] at h
      cases h with
      | cons hk' h' =>
        obtain ⟨m, hm, rfl⟩ := ih (by omega) h'
        exact ⟨_ + m, by omega, by rw [List.replicate_add]⟩

lemma isExtension_trans {s a b : List ℕ} (h₁ : IsExtension s a) (h₂ : IsExtension a b) :
    IsExtension s b := by
  induction h₁ generalizing b with
  | nil =>
    rw [isExtension_nil_left h₂]; exact .nil
  | cons hk h' ih =>
    -- Split `h₂ : IsExtension (replicate k x ++ a') b` along the prefix `replicate k x`.
    rename_i x k xs a'
    have hsplit : ∀ (u v c : List ℕ), IsExtension (u ++ v) c →
        ∃ c₁ c₂, c = c₁ ++ c₂ ∧ IsExtension u c₁ ∧ IsExtension v c₂ := by
      intro u
      induction u with
      | nil => intro v c hc; exact ⟨[], c, rfl, .nil, hc⟩
      | cons hd tl ihu =>
        intro v c hc
        cases hc with
        | cons hm hrest =>
          obtain ⟨c₁, c₂, rfl, h1, h2⟩ := ihu v _ hrest
          exact ⟨List.replicate _ hd ++ c₁, c₂, by simp [List.append_assoc],
            IsExtension.cons hm h1, h2⟩
    obtain ⟨b₁, b₂, rfl, hb₁, hb₂⟩ := hsplit _ _ _ h₂
    obtain ⟨m, hm, rfl⟩ := isExtension_replicate_left hk hb₁
    exact IsExtension.cons hm (ih hb₂)

lemma isExtension_split_append {u v c : List ℕ} (hc : IsExtension (u ++ v) c) :
    ∃ c₁ c₂, c = c₁ ++ c₂ ∧ IsExtension u c₁ ∧ IsExtension v c₂ := by
  induction u generalizing c with
  | nil => exact ⟨[], c, rfl, .nil, hc⟩
  | cons hd tl ih =>
    cases hc with
    | cons hk hrest =>
      obtain ⟨c₁, c₂, rfl, h1, h2⟩ := ih hrest
      exact ⟨List.replicate _ hd ++ c₁, c₂, by simp [List.append_assoc],
        IsExtension.cons hk h1, h2⟩

/-- Pointwise dominance `a ≼ b` (`[BK96, §3]`): equal length and entrywise `≤`. -/
structure SeqLe (a b : List ℕ) : Prop where
  length_eq : a.length = b.length
  le_getElem : ∀ (i : ℕ) (hi : i < a.length), a[i] ≤ b[i]'(length_eq ▸ hi)

lemma seqLe_refl (a : List ℕ) : SeqLe a a := ⟨rfl, fun _ _ => le_rfl⟩

lemma seqLe_trans {a b c : List ℕ} (h1 : SeqLe a b) (h2 : SeqLe b c) : SeqLe a c :=
  ⟨h1.1.trans h2.1, fun i hi => le_trans (h1.2 i hi) (h2.2 i (h1.1 ▸ hi))⟩

lemma seqLe_append {a₁ a₂ b₁ b₂ : List ℕ} (h1 : SeqLe a₁ b₁) (h2 : SeqLe a₂ b₂) :
    SeqLe (a₁ ++ a₂) (b₁ ++ b₂) := by
  have hl1 := h1.1
  have hl2 := h2.1
  refine ⟨by simp [hl1, hl2], fun i hi => ?_⟩
  by_cases h : i < a₁.length
  · rw [List.getElem_append_left h, List.getElem_append_left (by omega)]
    exact h1.2 i h
  · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    have hlt : i - a₁.length < a₂.length := by simp at hi; omega
    have hEq : i - b₁.length = i - a₁.length := by omega
    simpa [hEq] using h2.2 (i - a₁.length) hlt

lemma seqLe_reverse {a b : List ℕ} (h : SeqLe a b) : SeqLe a.reverse b.reverse := by
  have hl := h.1
  refine ⟨by simp [hl], fun i hi => ?_⟩
  simp only [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  have h1 : a.length - 1 - i < a.length := by omega
  have h2 : b.length - 1 - i = a.length - 1 - i := by omega
  simpa [h2] using h.2 (a.length - 1 - i) h1

lemma seqLe_flipSeq {M : ℕ} {a b : List ℕ} (h : SeqLe a b) (hM : ∀ x ∈ b, x ≤ M) :
    SeqLe (flipSeq M b) (flipSeq M a) := by
  have hl := h.1
  refine ⟨by simp [flipSeq, hl], fun i hi => ?_⟩
  simp only [flipSeq, List.length_map] at hi
  simp only [flipSeq, List.getElem_map]
  have hle := h.2 i (by omega)
  have hbi : b[i] ≤ M := hM _ (List.getElem_mem _)
  omega

lemma seqLe_seqMin {a b : List ℕ} (h : SeqLe a b) : seqMin a ≤ seqMin b := by
  have hl := h.1
  by_cases ha : a = []
  · subst ha
    have hb : b = [] := List.eq_nil_of_length_eq_zero hl.symm
    subst hb; exact le_rfl
  · have hb : b ≠ [] := fun hb => ha (List.eq_nil_of_length_eq_zero (by simp [hl, hb]))
    obtain ⟨i, hi, hbi⟩ := List.mem_iff_getElem.mp (seqMin_mem hb)
    have hia : i < a.length := by omega
    rw [← hbi]
    exact le_trans (seqMin_le_of_mem (List.getElem_mem hia)) (h.2 i hia)

lemma seqLe_seqMax {a b : List ℕ} (h : SeqLe a b) : seqMax a ≤ seqMax b := by
  have hl := h.1
  by_cases ha : a = []
  · subst ha
    have hb : b = [] := List.eq_nil_of_length_eq_zero hl.symm
    subst hb; exact le_rfl
  · obtain ⟨i, hi, hai⟩ := List.mem_iff_getElem.mp (seqMax_mem ha)
    rw [← hai]
    exact le_trans (h.2 i hi) (le_seqMax_of_mem (List.getElem_mem (by omega)))

/-- Synchronized extension of a list `l` by a list of positive multiplicities `ms`. -/
def expandBy : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | _, [] => []
  | x :: xs, m :: ms => List.replicate m x ++ expandBy xs ms

lemma expandBy_isExtension {l ms : List ℕ} (hlen : l.length = ms.length)
    (hpos : ∀ m ∈ ms, 0 < m) : IsExtension l (expandBy l ms) := by
  induction l generalizing ms with
  | nil => cases ms <;> simp_all [expandBy]; exact .nil
  | cons x xs ih =>
    cases ms with
    | nil => simp at hlen
    | cons m ms' =>
      simp only [expandBy]
      exact IsExtension.cons (hpos m List.mem_cons_self)
        (ih (by simpa using hlen) (fun y hy => hpos y (List.mem_cons_of_mem _ hy)))

lemma expandBy_length {l ms : List ℕ} (hlen : l.length = ms.length) :
    (expandBy l ms).length = ms.sum := by
  induction l generalizing ms with
  | nil => cases ms <;> simp_all [expandBy]
  | cons x xs ih =>
    cases ms with
    | nil => simp at hlen
    | cons m ms' =>
      simp only [expandBy, List.length_append, List.length_replicate, List.sum_cons]
      rw [ih (by simpa using hlen)]

lemma expandBy_seqLe {a b ms : List ℕ} (hab : SeqLe a b) (hlen : a.length = ms.length) :
    SeqLe (expandBy a ms) (expandBy b ms) := by
  induction a generalizing b ms with
  | nil =>
    have hb : b = [] := List.eq_nil_of_length_eq_zero hab.1.symm
    subst hb; simp [expandBy]; exact seqLe_refl []
  | cons x xs ih =>
    cases b with
    | nil => have := hab.1; simp at this
    | cons y ys =>
      cases ms with
      | nil => simp at hlen
      | cons m ms' =>
        simp only [expandBy]
        have hxy : x ≤ y := hab.2 0 (by simp)
        have hrest : SeqLe xs ys :=
          ⟨by have := hab.1; simp at this; exact this,
           fun i hi => hab.2 (i + 1) (by simp; omega)⟩
        refine seqLe_append ?_ (ih hrest (by simpa using hlen))
        exact ⟨by simp, fun i hi => by simp only [List.getElem_replicate]; exact hxy⟩

lemma expandBy_zipWith {a b ms : List ℕ} (hab : a.length = b.length)
    (hlen : a.length = ms.length) :
    expandBy (List.zipWith (· + ·) a b) ms =
      List.zipWith (· + ·) (expandBy a ms) (expandBy b ms) := by
  induction a generalizing b ms with
  | nil => cases b <;> cases ms <;> simp_all [expandBy]
  | cons x xs ih =>
    cases b with
    | nil => simp at hab
    | cons y ys =>
      cases ms with
      | nil => simp at hlen
      | cons m ms' =>
        simp only [List.zipWith_cons_cons, expandBy]
        have hrep : List.replicate m (x + y) =
            List.zipWith (· + ·) (List.replicate m x) (List.replicate m y) := by
          induction m with
          | zero => rfl
          | succ k ihk => simp [List.replicate_succ, ihk]
        rw [List.zipWith_append (by simp), ← hrep, ih (by simpa using hab) (by simpa using hlen)]

/-- **Common-refinement lemma for extensions:** any two extensions `b₁, b₂` of the same list `t`
have positive multiplicity lists `ms₁, ms₂` producing the exact same common extension
`expandBy b₁ ms₁ = expandBy b₂ ms₂`. -/
lemma isExtension_common_refinement {t b₁ b₂ : List ℕ}
    (h₁ : IsExtension t b₁) (h₂ : IsExtension t b₂) :
    ∃ ms₁ ms₂ : List ℕ,
      b₁.length = ms₁.length ∧ (∀ m ∈ ms₁, 0 < m) ∧
      b₂.length = ms₂.length ∧ (∀ m ∈ ms₂, 0 < m) ∧
      expandBy b₁ ms₁ = expandBy b₂ ms₂ := by
  induction t generalizing b₁ b₂ with
  | nil =>
    rw [isExtension_nil_left h₁, isExtension_nil_left h₂]
    exact ⟨[], [], rfl, by simp, rfl, by simp, rfl⟩
  | cons x xs ih =>
    cases h₁ with
    | cons hk₁ h₁' =>
      cases h₂ with
      | cons hk₂ h₂' =>
        rename_i k₁ a₁ k₂ a₂
        obtain ⟨ms₁, ms₂, hl₁, hp₁, hl₂, hp₂, heq⟩ := ih h₁' h₂'
        -- Expand `replicate k₁ x` by `k₂` each, and `replicate k₂ x` by `k₁` each!
        let p₁ := List.replicate k₁ k₂
        let p₂ := List.replicate k₂ k₁
        have hp_eq : expandBy (List.replicate k₁ x) p₁ = expandBy (List.replicate k₂ x) p₂ := by
          have hrep : ∀ n c, expandBy (List.replicate n x) (List.replicate n c) =
              List.replicate (n * c) x := by
            intro n c
            induction n with
            | zero => simp [expandBy]
            | succ n' ihn =>
              simp only [List.replicate_succ, expandBy, ihn]
              rw [← List.replicate_add]
              congr 1; rw [Nat.succ_mul, Nat.add_comm]
          rw [hrep k₁ k₂, hrep k₂ k₁, Nat.mul_comm]
        have hexp_app : ∀ u₁ u₂ v₁ v₂, u₁.length = v₁.length →
            expandBy (u₁ ++ u₂) (v₁ ++ v₂) = expandBy u₁ v₁ ++ expandBy u₂ v₂ := by
          intro u₁
          induction u₁ with
          | nil =>
            intro u₂ v₁ v₂ hl
            have : v₁ = [] := List.eq_nil_of_length_eq_zero hl.symm
            subst this; rfl
          | cons hd tl ihu =>
            intro u₂ v₁ v₂ hl
            cases v₁ with
            | nil => simp at hl
            | cons vh vt =>
              simp only [List.cons_append, expandBy, List.append_assoc]
              rw [ihu u₂ vt v₂ (by simpa using hl)]
        refine ⟨p₁ ++ ms₁, p₂ ++ ms₂,
          by simp [p₁, hl₁],
          fun m hm => by
            rcases List.mem_append.mp hm with hm | hm
            · rw [(List.mem_replicate.mp hm).2]; exact hk₂
            · exact hp₁ m hm,
          by simp [p₂, hl₂],
          fun m hm => by
            rcases List.mem_append.mp hm with hm | hm
            · rw [(List.mem_replicate.mp hm).2]; exact hk₁
            · exact hp₂ m hm,
          ?_⟩
        rw [hexp_app _ _ _ _ (by simp [p₁]), hexp_app _ _ _ _ (by simp [p₂]), hp_eq, heq]

/-- Extension dominance `s ≼_E t` (`[BK96, §3, Def. 3.4 / Lemma 3.6]`): there exist equal-length
extensions `a ∈ E(s)` and `b ∈ E(t)` with `a ≼ b`. -/
def ExtLe (s t : List ℕ) : Prop :=
  ∃ a b, IsExtension s a ∧ IsExtension t b ∧ SeqLe a b

lemma extLe_refl (s : List ℕ) : ExtLe s s :=
  ⟨s, s, isExtension_refl s, isExtension_refl s, seqLe_refl s⟩

lemma extLe_of_isExtension_left {s a : List ℕ} (h : IsExtension s a) : ExtLe s a :=
  ⟨a, a, h, isExtension_refl a, seqLe_refl a⟩

lemma extLe_of_isExtension_right {s a : List ℕ} (h : IsExtension s a) : ExtLe a s :=
  ⟨a, a, isExtension_refl a, h, seqLe_refl a⟩

/-- Transitivity of `≼_E` (`[BK96, Lemma 3.6]`). -/
lemma extLe_trans {s t u : List ℕ} (h₁ : ExtLe s t) (h₂ : ExtLe t u) : ExtLe s u := by
  obtain ⟨a, b₁, ha, hb₁, hab₁⟩ := h₁
  obtain ⟨b₂, c, hb₂, hc, hbc⟩ := h₂
  obtain ⟨ms₁, ms₂, hl₁, hp₁, hl₂, hp₂, heq⟩ := isExtension_common_refinement hb₁ hb₂
  refine ⟨expandBy a ms₁, expandBy c ms₂,
    isExtension_trans ha (expandBy_isExtension (hab₁.1.trans hl₁) hp₁),
    isExtension_trans hc (expandBy_isExtension (hbc.1.symm.trans hl₂) hp₂),
    seqLe_trans (expandBy_seqLe hab₁ (hab₁.1.trans hl₁))
      (heq ▸ expandBy_seqLe hbc hl₂)⟩

lemma extLe_append {s₁ s₂ t₁ t₂ : List ℕ} (h₁ : ExtLe s₁ t₁) (h₂ : ExtLe s₂ t₂) :
    ExtLe (s₁ ++ s₂) (t₁ ++ t₂) := by
  obtain ⟨a₁, b₁, ha₁, hb₁, hab₁⟩ := h₁
  obtain ⟨a₂, b₂, ha₂, hb₂, hab₂⟩ := h₂
  exact ⟨a₁ ++ a₂, b₁ ++ b₂, isExtension_append ha₁ ha₂, isExtension_append hb₁ hb₂,
    seqLe_append hab₁ hab₂⟩

lemma extLe_reverse {s t : List ℕ} (h : ExtLe s t) : ExtLe s.reverse t.reverse := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  exact ⟨a.reverse, b.reverse, isExtension_reverse ha, isExtension_reverse hb, seqLe_reverse hab⟩

lemma extLe_flipSeq {M : ℕ} {s t : List ℕ} (h : ExtLe s t) (hM : ∀ x ∈ t, x ≤ M) :
    ExtLe (flipSeq M t) (flipSeq M s) := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  refine ⟨flipSeq M b, flipSeq M a, isExtension_flipSeq M hb, isExtension_flipSeq M ha,
    seqLe_flipSeq hab (fun x hx => hM x ((isExtension_mem_iff hb x).mp hx))⟩

lemma extLe_seqMin {s t : List ℕ} (h : ExtLe s t) : seqMin s ≤ seqMin t := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  rw [← isExtension_seqMin ha, ← isExtension_seqMin hb]
  exact seqLe_seqMin hab

lemma extLe_seqMax {s t : List ℕ} (h : ExtLe s t) : seqMax s ≤ seqMax t := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  rw [← isExtension_seqMax ha, ← isExtension_seqMax hb]
  exact seqLe_seqMax hab

/-- **Splitting lemma for `ExtLe`:** if `s ≼_E t₁ ++ t₂`, then there exists an extension `a ∈ E(s)`
splitting as `a = a₁ ++ a₂` with `a₁ ≼_E t₁` and `a₂ ≼_E t₂`. -/
lemma extLe_append_split {s t₁ t₂ : List ℕ} (h : ExtLe s (t₁ ++ t₂)) :
    ∃ a₁ a₂, IsExtension s (a₁ ++ a₂) ∧ ExtLe a₁ t₁ ∧ ExtLe a₂ t₂ := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  obtain ⟨b₁, b₂, rfl, hb₁, hb₂⟩ := isExtension_split_append hb
  let a₁ := a.take b₁.length
  let a₂ := a.drop b₁.length
  have ha_eq : a = a₁ ++ a₂ := (List.take_append_drop b₁.length a).symm
  have hlen_a : a.length = b₁.length + b₂.length := by simpa using hab.1
  have hlen1 : a₁.length = b₁.length := by simp [a₁]; omega
  have hlen2 : a₂.length = b₂.length := by simp [a₂]; omega
  refine ⟨a₁, a₂, ha_eq ▸ ha,
    ⟨a₁, b₁, isExtension_refl a₁, hb₁, hlen1, fun i hi => by
      have hi' : i < a.length := by omega
      have h1 : a₁[i] = a[i] := List.getElem_take
      have h2 : (b₁ ++ b₂)[i]'(by simp; omega) = b₁[i]'(by omega) := List.getElem_append_left (by omega)
      rw [h1, ← h2]; exact hab.2 i hi'⟩,
    ⟨a₂, b₂, isExtension_refl a₂, hb₂, hlen2, fun i hi => by
      have hi' : b₁.length + i < a.length := by omega
      have h1 : a₂[i] = a[b₁.length + i] := List.getElem_drop
      have h2 : (b₁ ++ b₂)[b₁.length + i]'(by simp; omega) = b₂[i]'(by omega) := by
        rw [List.getElem_append_right (by omega)]; simp
      rw [h1, ← h2]; exact hab.2 (b₁.length + i) hi'⟩⟩

/-- Interleaving / join addition `c ∈ s ⊕ t` (`[BK96, §3, Def. 3.10]`): `c` is the pointwise sum
of two equal-length extensions of `s` and `t`. -/
def IsSeqSum (s t c : List ℕ) : Prop :=
  ∃ a b, IsExtension s a ∧ IsExtension t b ∧ a.length = b.length ∧
    c = List.zipWith (· + ·) a b

/-- **Monotonicity of `⊕` (`[BK96, Lemma 3.12]`):** if `s₁ ≼_E s₂`, `t₁ ≼_E t₂`, and
`c₂ ∈ s₂ ⊕ t₂`, then there exists `c₁ ∈ s₁ ⊕ t₁` with `c₁ ≼_E c₂` (and in fact equal-length
witnessing extensions `a₁ ∈ E(s₁)`, `b₁ ∈ E(t₁)`, `c₂* ∈ E(c₂)` with `a₁ + b₁ ≼ c₂*`). -/
lemma isSeqSum_mono_witness {s₁ s₂ t₁ t₂ c₂ : List ℕ}
    (hs : ExtLe s₁ s₂) (ht : ExtLe t₁ t₂) (hc : IsSeqSum s₂ t₂ c₂) :
    ∃ a₁ b₁ c₂', IsExtension s₁ a₁ ∧ IsExtension t₁ b₁ ∧ IsExtension c₂ c₂' ∧
      a₁.length = b₁.length ∧ SeqLe (List.zipWith (· + ·) a₁ b₁) c₂' := by
  obtain ⟨a₁, a₂, ha₁, ha₂, ha_le⟩ := hs
  obtain ⟨b₁, b₂, hb₁, hb₂, hb_le⟩ := ht
  obtain ⟨a₂', b₂', ha₂', hb₂', hab', rfl⟩ := hc
  -- Step 1: align `a₂` and `a₂'` (both extensions of `s₂`).
  obtain ⟨ms₁, ms₂, hml₁, hmp₁, hml₂, hmp₂, hma⟩ := isExtension_common_refinement ha₂ ha₂'
  let a₁_1 := expandBy a₁ ms₁
  let a₂_1 := expandBy a₂' ms₂
  let b₂_1 := expandBy b₂' ms₂
  have hlen_a1_a2 : a₁_1.length = a₂_1.length := by
    rw [expandBy_length (ha_le.1.trans hml₁), ← expandBy_length hml₁, hma]
  have hlen_a2_b2 : a₂_1.length = b₂_1.length := by
    rw [expandBy_length hml₂, expandBy_length (hab'.symm.trans hml₂)]
  have ha1_ext : IsExtension s₁ a₁_1 :=
    isExtension_trans ha₁ (expandBy_isExtension (ha_le.1.trans hml₁) hmp₁)
  have ha1_le : SeqLe a₁_1 a₂_1 := by
    dsimp only [a₁_1, a₂_1]; rw [← hma]; exact expandBy_seqLe ha_le (ha_le.1.trans hml₁)
  have hb2_1_ext : IsExtension t₂ b₂_1 :=
    isExtension_trans hb₂' (expandBy_isExtension (hab'.symm.trans hml₂) hmp₂)
  have hc_1_ext : IsExtension (List.zipWith (· + ·) a₂' b₂') (List.zipWith (· + ·) a₂_1 b₂_1) := by
    rw [← expandBy_zipWith hab' hml₂]
    exact expandBy_isExtension (by simp [List.length_zipWith]; omega) hmp₂
  -- Step 2: align `b₂` and `b₂_1` (both extensions of `t₂`).
  obtain ⟨ns₁, ns₂, hnl₁, hnp₁, hnl₂, hnp₂, hnb⟩ := isExtension_common_refinement hb₂ hb2_1_ext
  let a₁_f := expandBy a₁_1 ns₂
  let a₂_f := expandBy a₂_1 ns₂
  let b₁_f := expandBy b₁ ns₁
  let b₂_f := expandBy b₂_1 ns₂
  have hlen_ab1 : a₁_f.length = b₁_f.length := by
    have h1 : a₁_f.length = ns₂.sum := expandBy_length (hlen_a1_a2.trans (hlen_a2_b2.trans hnl₂))
    have h2 : b₂_f.length = ns₂.sum := expandBy_length hnl₂
    have h3 : (expandBy b₂ ns₁).length = b₂_f.length := congrArg List.length hnb
    have h4 : b₁_f.length = (expandBy b₂ ns₁).length := by
      rw [expandBy_length (hb_le.1.trans hnl₁), expandBy_length hnl₁]
    omega
  have hlen_ab2 : a₂_f.length = b₂_f.length := by
    rw [expandBy_length (hlen_a2_b2.trans hnl₂), expandBy_length hnl₂]
  have ha_f_le : SeqLe a₁_f a₂_f :=
    expandBy_seqLe ha1_le (hlen_a1_a2.trans (hlen_a2_b2.trans hnl₂))
  have hb_f_le : SeqLe b₁_f b₂_f := by
    dsimp only [b₁_f, b₂_f]; rw [← hnb]; exact expandBy_seqLe hb_le (hb_le.1.trans hnl₁)
  refine ⟨a₁_f, b₁_f, List.zipWith (· + ·) a₂_f b₂_f,
    isExtension_trans ha1_ext (expandBy_isExtension (hlen_a1_a2.trans (hlen_a2_b2.trans hnl₂)) hnp₂),
    isExtension_trans hb₁ (expandBy_isExtension (hb_le.1.trans hnl₁) hnp₁),
    isExtension_trans hc_1_ext (by
      rw [← expandBy_zipWith hlen_a2_b2 (hlen_a2_b2.trans hnl₂)]
      exact expandBy_isExtension (by simp [List.length_zipWith]; omega) hnp₂),
    hlen_ab1, ?_⟩
  have hlen_af := ha_f_le.1
  have hlen_bf := hb_f_le.1
  refine ⟨by simp only [List.length_zipWith]; omega, fun i hi => ?_⟩
  simp only [List.length_zipWith, hlen_ab1, min_self] at hi
  simp only [List.getElem_zipWith]
  exact Nat.add_le_add (ha_f_le.2 i (by omega)) (hb_f_le.2 i (by omega))

/-- **Monotonicity of `⊕` (`[BK96, Lemma 3.12]`):** if `s₁ ≼_E s₂`, `t₁ ≼_E t₂`, and
`c₂ ∈ s₂ ⊕ t₂`, then `∃ c₁ ∈ s₁ ⊕ t₁, c₁ ≼_E c₂`. -/
lemma isSeqSum_mono {s₁ s₂ t₁ t₂ c₂ : List ℕ}
    (hs : ExtLe s₁ s₂) (ht : ExtLe t₁ t₂) (hc : IsSeqSum s₂ t₂ c₂) :
    ∃ c₁, IsSeqSum s₁ t₁ c₁ ∧ ExtLe c₁ c₂ := by
  obtain ⟨a₁, b₁, c₂', ha₁, hb₁, hc₂', hlen, hle⟩ := isSeqSum_mono_witness hs ht hc
  exact ⟨List.zipWith (· + ·) a₁ b₁, ⟨a₁, b₁, ha₁, hb₁, hlen, rfl⟩,
    ⟨List.zipWith (· + ·) a₁ b₁, c₂', isExtension_refl _, hc₂', hle⟩⟩

/-! ### Typical reduction steps and irreducibility (`[BK96, §3, Def. 3.1]`) -/

/-- One typical-sequence reduction step (`[BK96, §3, Def. 3.1]`):
* `dup`: remove one of two adjacent equal elements (`[x, x] → [x]`),
* `mid`: remove a nonempty strict interior `mid` whose elements all lie between its endpoints `x, y`
  (`[x] ++ mid ++ [y] → [x, y]`). -/
inductive TypicalStep : List ℕ → List ℕ → Prop
  | dup (pre suf : List ℕ) (x : ℕ) :
      TypicalStep (pre ++ [x, x] ++ suf) (pre ++ [x] ++ suf)
  | mid (pre mid suf : List ℕ) (x y : ℕ) (hne : mid ≠ [])
      (hbetween : ∀ z ∈ mid, min x y ≤ z ∧ z ≤ max x y) :
      TypicalStep (pre ++ [x] ++ mid ++ [y] ++ suf) (pre ++ [x, y] ++ suf)

/-- Reflexive-transitive closure of `TypicalStep`. -/
inductive TypicalReduces : List ℕ → List ℕ → Prop
  | refl (a : List ℕ) : TypicalReduces a a
  | step {a b c : List ℕ} (h : TypicalStep a b) (hr : TypicalReduces b c) : TypicalReduces a c

lemma typicalReduces_trans {a b c : List ℕ}
    (h₁ : TypicalReduces a b) (h₂ : TypicalReduces b c) : TypicalReduces a c := by
  induction h₁ with
  | refl => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

lemma typicalStep_append_left (p : List ℕ) {a b : List ℕ} (h : TypicalStep a b) :
    TypicalStep (p ++ a) (p ++ b) := by
  cases h with
  | dup pre suf x =>
    simpa [List.append_assoc] using TypicalStep.dup (p ++ pre) suf x
  | mid pre mid suf x y hne hb =>
    simpa [List.append_assoc] using TypicalStep.mid (p ++ pre) mid suf x y hne hb

lemma typicalStep_append_right (q : List ℕ) {a b : List ℕ} (h : TypicalStep a b) :
    TypicalStep (a ++ q) (b ++ q) := by
  cases h with
  | dup pre suf x =>
    simpa [List.append_assoc] using TypicalStep.dup pre (suf ++ q) x
  | mid pre mid suf x y hne hb =>
    simpa [List.append_assoc] using TypicalStep.mid pre mid (suf ++ q) x y hne hb

lemma typicalReduces_append_left (p : List ℕ) {a b : List ℕ} (h : TypicalReduces a b) :
    TypicalReduces (p ++ a) (p ++ b) := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (typicalStep_append_left p hs) ih

lemma typicalReduces_append_right (q : List ℕ) {a b : List ℕ} (h : TypicalReduces a b) :
    TypicalReduces (a ++ q) (b ++ q) := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (typicalStep_append_right q hs) ih

lemma typicalStep_reverse {a b : List ℕ} (h : TypicalStep a b) :
    TypicalStep a.reverse b.reverse := by
  cases h with
  | dup pre suf x =>
    simpa [List.append_assoc] using TypicalStep.dup suf.reverse pre.reverse x
  | mid pre mid suf x y hne hb =>
    have h1 : (pre ++ [x] ++ mid ++ [y] ++ suf).reverse =
        suf.reverse ++ [y] ++ mid.reverse ++ [x] ++ pre.reverse := by
      simp [List.append_assoc]
    have h2 : (pre ++ [x, y] ++ suf).reverse = suf.reverse ++ [y, x] ++ pre.reverse := by
      simp [List.append_assoc]
    rw [h1, h2]
    exact TypicalStep.mid suf.reverse mid.reverse pre.reverse y x
      (by simpa using hne) (fun z hz => by
        have := hb z (List.mem_reverse.mp hz)
        omega)

lemma typicalReduces_reverse {a b : List ℕ} (h : TypicalReduces a b) :
    TypicalReduces a.reverse b.reverse := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (typicalStep_reverse hs) ih

lemma typicalStep_flipSeq {M : ℕ} {a b : List ℕ} (h : TypicalStep a b)
    (hM : ∀ x ∈ a, x ≤ M) : TypicalStep (flipSeq M a) (flipSeq M b) := by
  cases h with
  | dup pre suf x =>
    simpa [flipSeq, List.append_assoc] using
      TypicalStep.dup (flipSeq M pre) (flipSeq M suf) (M - x)
  | mid pre mid suf x y hne hb =>
    have hx : x ≤ M := hM x (by simp)
    have hy : y ≤ M := hM y (by simp)
    have h1 : flipSeq M (pre ++ [x] ++ mid ++ [y] ++ suf) =
        flipSeq M pre ++ [M - x] ++ flipSeq M mid ++ [M - y] ++ flipSeq M suf := by
      simp [flipSeq, List.append_assoc]
    have h2 : flipSeq M (pre ++ [x, y] ++ suf) =
        flipSeq M pre ++ [M - x, M - y] ++ flipSeq M suf := by
      simp [flipSeq, List.append_assoc]
    rw [h1, h2]
    refine TypicalStep.mid _ _ _ (M - x) (M - y) (by simp [flipSeq, hne]) ?_
    intro w hw
    rcases List.mem_map.mp hw with ⟨z, hz, rfl⟩
    have hzm := hb z hz
    omega

/-- A sequence is **typical** if no `TypicalStep` applies to it (`[BK96, §3]`). -/
def IsTypical (s : List ℕ) : Prop := ∀ t, ¬ TypicalStep s t

lemma isTypical_reverse {s : List ℕ} (h : IsTypical s) : IsTypical s.reverse := by
  intro t ht
  have := typicalStep_reverse ht
  rw [List.reverse_reverse] at this
  exact h t.reverse this

lemma isTypical_flipSeq {M : ℕ} {s : List ℕ} (h : IsTypical s) (hM : ∀ x ∈ s, x ≤ M) :
    IsTypical (flipSeq M s) := by
  intro t ht
  have h1 := typicalStep_flipSeq (M := M) ht (fun w hw => by
    rcases List.mem_map.mp hw with ⟨z, _, rfl⟩; omega)
  rw [flipSeq_flipSeq hM] at h1
  exact h _ h1

lemma isTypical_of_append_right {s q : List ℕ} (h : IsTypical (s ++ q)) : IsTypical s :=
  fun t ht => h (t ++ q) (typicalStep_append_right q ht)

lemma typicalStep_extLe_both {a b : List ℕ} (h : TypicalStep a b) :
    ExtLe a b ∧ ExtLe b a := by
  cases h with
  | dup pre suf x =>
    have hext : IsExtension (pre ++ [x] ++ suf) (pre ++ [x, x] ++ suf) := by
      refine isExtension_append (isExtension_append (isExtension_refl pre) ?_) (isExtension_refl suf)
      simpa using isExtension_singleton (x := x) (k := 2) (by omega)
    exact ⟨extLe_of_isExtension_right hext, extLe_of_isExtension_left hext⟩
  | mid pre mid suf x y hne hb =>
    have hlen : 0 < mid.length := List.length_pos_of_ne_nil hne
    constructor
    · -- `pre ++ [x] ++ mid ++ [y] ++ suf ≼_E pre ++ [x, y] ++ suf`
      by_cases hxy : x ≤ y
      · -- Extend `[x, y]` to `[x] ++ replicate (mid.length + 1) y`.
        have hext : IsExtension [x, y] ([x] ++ List.replicate (mid.length + 1) y) :=
          IsExtension.cons (k := 1) (by omega) (isExtension_singleton (by omega))
        have hle : SeqLe ([x] ++ mid ++ [y]) ([x] ++ List.replicate (mid.length + 1) y) := by
          refine ⟨by simp, fun i hi => ?_⟩
          cases i with
          | zero => simp
          | succ j =>
            have hL : ([x] ++ mid ++ [y])[j + 1]'hi = (mid ++ [y])[j]'(by simp at hi ⊢; omega) := by
              simp [List.append_assoc]
            have hR : ([x] ++ List.replicate (mid.length + 1) y)[j + 1]'(by simp at hi ⊢; omega) = y := by
              simp
            rw [hL, hR]
            by_cases hj : j < mid.length
            · rw [List.getElem_append_left hj]
              have := (hb mid[j] (List.getElem_mem hj)).2
              omega
            · rw [List.getElem_append_right (by omega)]
              have hj' : j - mid.length = 0 := by simp at hi; omega
              simp [hj']
        simpa only [List.append_assoc] using extLe_append (extLe_append (extLe_refl pre)
          ⟨[x] ++ mid ++ [y], [x] ++ List.replicate (mid.length + 1) y,
            isExtension_refl _, hext, hle⟩) (extLe_refl suf)
      · -- `y < x`: extend `[x, y]` to `replicate (mid.length + 1) x ++ [y]`.
        have hext : IsExtension [x, y] (List.replicate (mid.length + 1) x ++ [y]) :=
          IsExtension.cons (by omega) (isExtension_refl [y])
        have hle : SeqLe ([x] ++ mid ++ [y]) (List.replicate (mid.length + 1) x ++ [y]) := by
          refine ⟨by simp, fun i hi => ?_⟩
          by_cases h1 : i = 0
          · subst h1; simp [List.getElem_append_left]
          · by_cases h2 : i < mid.length + 1
            · have hL : ([x] ++ mid ++ [y])[i]'hi = mid[i - 1]'(by omega) := by
                rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
                rfl
              have hR : (List.replicate (mid.length + 1) x ++ [y])[i]'(by simp at hi ⊢; omega) = x := by
                rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
              rw [hL, hR]
              have := (hb mid[i - 1] (List.getElem_mem (by omega))).2
              omega
            · have hi_eq : i = mid.length + 1 := by simp at hi; omega
              subst hi_eq
              rw [List.getElem_append_right (by simp), List.getElem_append_right (by simp)]
              simp
        simpa only [List.append_assoc] using extLe_append (extLe_append (extLe_refl pre)
          ⟨[x] ++ mid ++ [y], List.replicate (mid.length + 1) x ++ [y],
            isExtension_refl _, hext, hle⟩) (extLe_refl suf)
    · -- `pre ++ [x, y] ++ suf ≼_E pre ++ [x] ++ mid ++ [y] ++ suf`
      by_cases hxy : x ≤ y
      · -- Extend `[x, y]` to `replicate (mid.length + 1) x ++ [y]`.
        have hext : IsExtension [x, y] (List.replicate (mid.length + 1) x ++ [y]) :=
          IsExtension.cons (by omega) (isExtension_refl [y])
        have hle : SeqLe (List.replicate (mid.length + 1) x ++ [y]) ([x] ++ mid ++ [y]) := by
          refine ⟨by simp, fun i hi => ?_⟩
          by_cases h1 : i = 0
          · subst h1; simp [List.getElem_append_left]
          · by_cases h2 : i < mid.length + 1
            · have hL : (List.replicate (mid.length + 1) x ++ [y])[i]'hi = x := by
                rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
              have hR : ([x] ++ mid ++ [y])[i]'(by simp at hi ⊢; omega) = mid[i - 1]'(by omega) := by
                rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
                rfl
              rw [hL, hR]
              have := (hb mid[i - 1] (List.getElem_mem (by omega))).1
              omega
            · have hi_eq : i = mid.length + 1 := by simp at hi; omega
              subst hi_eq
              rw [List.getElem_append_right (by simp), List.getElem_append_right (by simp)]
              simp
        simpa only [List.append_assoc] using extLe_append (extLe_append (extLe_refl pre)
          ⟨List.replicate (mid.length + 1) x ++ [y], [x] ++ mid ++ [y],
            hext, isExtension_refl _, hle⟩) (extLe_refl suf)
      · -- `y < x`: extend `[x, y]` to `[x] ++ replicate (mid.length + 1) y`.
        have hext : IsExtension [x, y] ([x] ++ List.replicate (mid.length + 1) y) :=
          IsExtension.cons (k := 1) (by omega) (isExtension_singleton (by omega))
        have hle : SeqLe ([x] ++ List.replicate (mid.length + 1) y) ([x] ++ mid ++ [y]) := by
          refine ⟨by simp, fun i hi => ?_⟩
          cases i with
          | zero => simp
          | succ j =>
            have hL : ([x] ++ List.replicate (mid.length + 1) y)[j + 1]'hi = y := by simp
            have hR : ([x] ++ mid ++ [y])[j + 1]'(by simp at hi ⊢; omega) =
                (mid ++ [y])[j]'(by simp at hi ⊢; omega) := by
              simp [List.append_assoc]
            rw [hL, hR]
            by_cases hj : j < mid.length
            · rw [List.getElem_append_left hj]
              have := (hb mid[j] (List.getElem_mem hj)).1
              omega
            · rw [List.getElem_append_right (by omega)]
              have hj' : j - mid.length = 0 := by simp at hi; omega
              simp [hj']
        simpa only [List.append_assoc] using extLe_append (extLe_append (extLe_refl pre)
          ⟨[x] ++ List.replicate (mid.length + 1) y, [x] ++ mid ++ [y],
            hext, isExtension_refl _, hle⟩) (extLe_refl suf)

lemma typicalReduces_extLe_both {a b : List ℕ} (h : TypicalReduces a b) :
    ExtLe a b ∧ ExtLe b a := by
  induction h with
  | refl => exact ⟨extLe_refl _, extLe_refl _⟩
  | step hs _ ih =>
    have ⟨h1, h2⟩ := typicalStep_extLe_both hs
    exact ⟨extLe_trans h1 ih.1, extLe_trans ih.2 h2⟩

/-! ### Splitting at first/last occurrence and structural normal form -/

/-- Split a list at the first occurrence of `v`. -/
def splitAtFirst (v : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | x :: xs =>
    if x = v then ([], xs)
    else
      let p := splitAtFirst v xs
      (x :: p.1, p.2)

lemma splitAtFirst_spec {v : ℕ} {l : List ℕ} (hv : v ∈ l) :
    l = (splitAtFirst v l).1 ++ [v] ++ (splitAtFirst v l).2 ∧
    ∀ x ∈ (splitAtFirst v l).1, x ≠ v := by
  induction l with
  | nil => cases hv
  | cons a rest ih =>
    simp only [splitAtFirst]
    by_cases ha : a = v
    · subst ha; simp
    · simp only [ha, ↓reduceIte]
      have hv' : v ∈ rest := by
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact absurd rfl ha
        · exact hv'
      obtain ⟨heq, hnot⟩ := ih hv'
      refine ⟨by simpa [List.cons_append] using congrArg (a :: ·) heq, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ha
      · exact hnot x hx'

lemma splitAtFirst_fst_length_lt {v : ℕ} {l : List ℕ} (hv : v ∈ l) :
    (splitAtFirst v l).1.length < l.length := by
  have heq := (splitAtFirst_spec hv).1
  have := congrArg List.length heq
  simp at this; omega

/-- Split a list at the last occurrence of `v`. -/
def splitAtLast (v : ℕ) (l : List ℕ) : List ℕ × List ℕ :=
  let p := splitAtFirst v l.reverse
  (p.2.reverse, p.1.reverse)

lemma splitAtLast_spec {v : ℕ} {l : List ℕ} (hv : v ∈ l) :
    l = (splitAtLast v l).1 ++ [v] ++ (splitAtLast v l).2 ∧
    ∀ x ∈ (splitAtLast v l).2, x ≠ v := by
  have hv' : v ∈ l.reverse := List.mem_reverse.mpr hv
  obtain ⟨heq, hnot⟩ := splitAtFirst_spec hv'
  have hrev := congrArg List.reverse heq
  simp only [List.reverse_reverse, List.reverse_append, List.reverse_singleton,
    List.append_assoc] at hrev
  refine ⟨by simpa [splitAtLast, List.append_assoc] using hrev, fun x hx => ?_⟩
  exact hnot x (List.mem_reverse.mp hx)

/-- **Four-form structural classification of nonempty typical sequences** with `seqMin s < seqMax s`. -/
private lemma isTypical_four_forms {s : List ℕ} (htyp : IsTypical s) (hne : s ≠ [])
    (hlt : seqMin s < seqMax s) :
    let m := seqMin s
    let M := seqMax s
    (∃ L R, (∀ x ∈ L, m < x ∧ x < M) ∧ (∀ x ∈ R, m < x ∧ x < M) ∧
      (s = L ++ [m, M] ++ R ∨ s = L ++ [M, m] ++ R ∨
       s = L ++ [m, M, m] ++ R ∨ s = L ++ [M, m, M] ++ R)) := by
  intro m M
  have hm_mem : m ∈ s := seqMin_mem hne
  have hM_mem : M ∈ s := seqMax_mem hne
  have hall : ∀ x ∈ s, m ≤ x ∧ x ≤ M := fun x hx => ⟨seqMin_le_of_mem hx, le_seqMax_of_mem hx⟩
  -- Helper: no element strictly between `m` and `M` can survive in `s`.
  have hno_mid : ∀ pre mid suf, s = pre ++ [m] ++ mid ++ [M] ++ suf → mid = [] := by
    intro pre mid suf heq
    by_contra hmid
    exact htyp _ (heq ▸ TypicalStep.mid pre mid suf m M hmid fun z hz => by
      have := hall z (by rw [heq]; simp [hz]); omega)
  have hno_mid' : ∀ pre mid suf, s = pre ++ [M] ++ mid ++ [m] ++ suf → mid = [] := by
    intro pre mid suf heq
    by_contra hmid
    exact htyp _ (heq ▸ TypicalStep.mid pre mid suf M m hmid fun z hz => by
      have := hall z (by rw [heq]; simp [hz]); omega)
  have hno_dup : ∀ pre suf x, s ≠ pre ++ [x, x] ++ suf := by
    intro pre suf x heq
    exact htyp _ (heq ▸ TypicalStep.dup pre suf x)
  -- Split at the first occurrence of `m` and first occurrence of `M`.
  obtain ⟨hs_m, hLm_not⟩ := splitAtFirst_spec hm_mem
  obtain ⟨hs_M, hLM_not⟩ := splitAtFirst_spec hM_mem
  set Lm := (splitAtFirst m s).1
  set Rm := (splitAtFirst m s).2
  set LM := (splitAtFirst M s).1
  set RM := (splitAtFirst M s).2
  by_cases hM_in_Rm : M ∈ Rm
  · by_cases hM_in_Lm : M ∈ Lm
    · -- `M` appears in `Lm` (before first `m`), AND `M` appears in `Rm` (after first `m`).
      obtain ⟨hLm_eq, hL1_not⟩ := splitAtFirst_spec hM_in_Lm
      obtain ⟨hRm_eq, hR2_not⟩ := splitAtLast_spec hM_in_Rm
      set L := (splitAtFirst M Lm).1
      set U := (splitAtFirst M Lm).2
      set V := (splitAtLast M Rm).1
      set R := (splitAtLast M Rm).2
      have hs1 : s = L ++ [M] ++ U ++ [m] ++ (V ++ [M] ++ R) := by
        rw [hs_m, hLm_eq, hRm_eq]
      have hU : U = [] := hno_mid' L U (V ++ [M] ++ R) (by simpa [List.append_assoc] using hs1)
      have hs2 : s = (L ++ [M]) ++ [m] ++ V ++ [M] ++ R := by
        simpa [hU, List.append_assoc] using hs1
      have hV : V = [] := hno_mid (L ++ [M]) V R hs2
      have hs3 : s = L ++ [M, m, M] ++ R := by simpa [hV, List.append_assoc] using hs2
      have hm_not_R : m ∉ R := by
        intro hmR
        obtain ⟨hR_eq, _⟩ := splitAtFirst_spec hmR
        have hs5 : s = L ++ [M] ++ ([m, M] ++ (splitAtFirst m R).1) ++ [m] ++
            (splitAtFirst m R).2 := by
          conv_lhs => rw [hs3, hR_eq]
          simp [List.append_assoc]
        have := hno_mid' L ([m, M] ++ (splitAtFirst m R).1) (splitAtFirst m R).2 hs5
        simp at this
      refine ⟨L, R, fun x hx => ?_, fun x hx => ?_, Or.inr (Or.inr (Or.inr hs3))⟩
      · have hxLm : x ∈ Lm := by rw [hLm_eq]; simp [L, hx]
        have hxs : x ∈ s := by rw [hs3]; simp [hx]
        have := hall x hxs
        have hxm := hLm_not x hxLm
        have hxM := hL1_not x hx
        omega
      · have hxs : x ∈ s := by rw [hs3]; simp [hx]
        have := hall x hxs
        have hxM := hR2_not x hx
        have hxm : x ≠ m := fun h => hm_not_R (h ▸ hx)
        omega
    · -- `M ∉ Lm`, `M ∈ Rm`: first `m` is before first `M`!
      obtain ⟨hRm_eq, hR1_notM⟩ := splitAtLast_spec hM_in_Rm
      set U := (splitAtLast M Rm).1
      set R1 := (splitAtLast M Rm).2
      have hs1 : s = Lm ++ [m] ++ U ++ [M] ++ R1 := by
        rw [hs_m, hRm_eq]; simp [List.append_assoc]
      have hU : U = [] := hno_mid Lm U R1 hs1
      have hs2 : s = Lm ++ [m, M] ++ R1 := by simpa [hU, List.append_assoc] using hs1
      by_cases hm_in_R1 : m ∈ R1
      · obtain ⟨hR1_eq, hR2_notm⟩ := splitAtLast_spec hm_in_R1
        set V := (splitAtLast m R1).1
        set R := (splitAtLast m R1).2
        have hs3 : s = (Lm ++ [m]) ++ [M] ++ V ++ [m] ++ R := by
          conv_lhs => rw [hs2, hR1_eq]
          simp [List.append_assoc]
        have hV : V = [] := hno_mid' (Lm ++ [m]) V R hs3
        have hs4 : s = Lm ++ [m, M, m] ++ R := by simpa [hV, List.append_assoc] using hs3
        refine ⟨Lm, R, fun x hx => ?_, fun x hx => ?_, Or.inr (Or.inr (Or.inl hs4))⟩
        · have hxs : x ∈ s := by rw [hs4]; simp [hx]
          have := hall x hxs
          have hxm := hLm_not x hx
          have hxM : x ≠ M := fun h => hM_in_Lm (h ▸ hx)
          omega
        · have hxR1 : x ∈ R1 := by rw [hR1_eq]; simp [R, hx]
          have hxs : x ∈ s := by rw [hs4]; simp [hx]
          have := hall x hxs
          have hxM := hR1_notM x hxR1
          have hxm := hR2_notm x hx
          omega
      · refine ⟨Lm, R1, fun x hx => ?_, fun x hx => ?_, Or.inl hs2⟩
        · have hxs : x ∈ s := by rw [hs2]; simp [hx]
          have := hall x hxs
          have hxm := hLm_not x hx
          have hxM : x ≠ M := fun h => hM_in_Lm (h ▸ hx)
          omega
        · have hxs : x ∈ s := by rw [hs2]; simp [hx]
          have := hall x hxs
          have hxM := hR1_notM x hx
          have hxm : x ≠ m := fun h => hm_in_R1 (h ▸ hx)
          omega
  · -- `M ∉ Rm`: so `M ∈ Lm` (since `M ∈ s` and `M ≠ m`).
    have hM_in_Lm : M ∈ Lm := by
      have hmem : M ∈ Lm ++ [m] ++ Rm := hs_m ▸ hM_mem
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with (h | h) | h
      · exact h
      · omega
      · exact absurd h hM_in_Rm
    obtain ⟨hLm_eq, hL_notM⟩ := splitAtFirst_spec hM_in_Lm
    set L := (splitAtFirst M Lm).1
    set U := (splitAtFirst M Lm).2
    have hs1 : s = L ++ [M] ++ U ++ [m] ++ Rm := by
      rw [hs_m, hLm_eq]
    have hU : U = [] := hno_mid' L U Rm hs1
    have hs2 : s = L ++ [M, m] ++ Rm := by simpa [hU, List.append_assoc] using hs1
    have hm_not_Rm : m ∉ Rm := by
      intro hmRm
      obtain ⟨hRm_eq, _⟩ := splitAtLast_spec hmRm
      set V := (splitAtLast m Rm).1
      set R := (splitAtLast m Rm).2
      have hs3 : s = L ++ [M] ++ ([m] ++ V) ++ [m] ++ R := by
        conv_lhs => rw [hs2, hRm_eq]
        simp [List.append_assoc]
      have := hno_mid' L ([m] ++ V) R hs3
      simp at this
    refine ⟨L, Rm, fun x hx => ?_, fun x hx => ?_, Or.inr (Or.inl hs2)⟩
    · have hxLm : x ∈ Lm := by rw [hLm_eq]; simp [L, hx]
      have hxs : x ∈ s := by rw [hs2]; simp [hx]
      have := hall x hxs
      have hxm := hLm_not x hxLm
      have hxM := hL_notM x hx
      omega
    · have hxs : x ∈ s := by rw [hs2]; simp [hx]
      have := hall x hxs
      have hxM : x ≠ M := fun h => hM_in_Rm (h ▸ hx)
      have hxm : x ≠ m := fun h => hm_not_Rm (h ▸ hx)
      omega

/-- Helper for `extLe_antisymm_of_isTypical`: if `s = L_s ++ [m, M] ++ R_s` (or `[m, M, m]`) and
`t = L_t ++ [m, M] ++ R_t` (or `[m, M, m]`) with `L_s, L_t` strictly in `(m, M)` and `s ≼_E t`,
then `L_s ++ [m] ≼_E L_t ++ [m]`. -/
private lemma extLe_left_prefix_of_first_m {m M : ℕ} {Ls Rs Lt Rt : List ℕ}
    (hlt : m < M)
    (hLs : ∀ x ∈ Ls, m < x ∧ x < M) (hLt : ∀ x ∈ Lt, m < x ∧ x < M)
    (h : ExtLe (Ls ++ [m, M] ++ Rs) (Lt ++ [m, M] ++ Rt)) :
    ExtLe (Ls ++ [m]) (Lt ++ [m]) := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  obtain ⟨aL, aRest, rfl, haL, haRest⟩ := isExtension_split_append
    (by simpa [List.append_assoc] using ha : IsExtension (Ls ++ ([m] ++ ([M] ++ Rs))) a)
  obtain ⟨am, aMR, rfl, ham, haMR⟩ := isExtension_split_append haRest
  obtain ⟨aM, aR, rfl, haM, haR⟩ := isExtension_split_append haMR
  obtain ⟨bL, bRest, rfl, hbL, hbRest⟩ := isExtension_split_append
    (by simpa [List.append_assoc] using hb : IsExtension (Lt ++ ([m] ++ ([M] ++ Rt))) b)
  obtain ⟨bm, bMR, rfl, hbm, hbMR⟩ := isExtension_split_append hbRest
  obtain ⟨bM, bR, rfl, hbM, hbR⟩ := isExtension_split_append hbMR
  obtain ⟨km, hkm, rfl⟩ := isExtension_replicate_left (k := 1) (by omega) ham
  obtain ⟨kM, hkM, rfl⟩ := isExtension_replicate_left (k := 1) (by omega) haM
  obtain ⟨lm, hlm, rfl⟩ := isExtension_replicate_left (k := 1) (by omega) hbm
  obtain ⟨lM, hlM, rfl⟩ := isExtension_replicate_left (k := 1) (by omega) hbM
  -- Look at index `p := bL.length` (the FIRST `m` in `b`).
  have hlen_ab : (aL ++ (List.replicate km m ++ (List.replicate kM M ++ aR))).length =
      (bL ++ (List.replicate lm m ++ (List.replicate lM M ++ bR))).length := hab.1
  let p := bL.length
  have hp_lt_b : p < (bL ++ (List.replicate lm m ++ (List.replicate lM M ++ bR))).length := by
    simp [p]; omega
  have hp_lt_a : p < (aL ++ (List.replicate km m ++ (List.replicate kM M ++ aR))).length := by
    omega
  have hbp : (bL ++ (List.replicate lm m ++ (List.replicate lM M ++ bR)))[p]'hp_lt_b = m := by
    rw [List.getElem_append_right (by omega)]
    simp only [p, Nat.sub_self]
    rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
  have hap_le : (aL ++ (List.replicate km m ++ (List.replicate kM M ++ aR)))[p]'hp_lt_a ≤ m := by
    have := hab.2 p hp_lt_a
    simpa [hbp] using this
  -- Every entry of `aL` is `> m`, so `p ≥ aL.length`.
  have hp_ge_aL : aL.length ≤ p := by
    by_contra hlt'
    push_neg at hlt'
    have hmem : (aL ++ (List.replicate km m ++ (List.replicate kM M ++ aR)))[p]'hp_lt_a ∈ aL := by
      rw [List.getElem_append_left hlt']
      exact List.getElem_mem hlt'
    have := (hLs _ ((isExtension_mem_iff haL _).mp hmem)).1
    omega
  have hp_lt_aLm : p < aL.length + km := by
    by_contra hge
    push_neg at hge
    let q := aL.length + km
    have hq_lt_a : q < (aL ++ (List.replicate km m ++ (List.replicate kM M ++ aR))).length := by
      simp [q]; omega
    have hq_lt_b : q < (bL ++ (List.replicate lm m ++ (List.replicate lM M ++ bR))).length := by
      omega
    have haq : (aL ++ (List.replicate km m ++ (List.replicate kM M ++ aR)))[q]'hq_lt_a = M := by
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp [q]),
        List.getElem_append_left (by simp [q]; omega), List.getElem_replicate]
    have hbq_ge : M ≤ (bL ++ (List.replicate lm m ++ (List.replicate lM M ++ bR)))[q]'hq_lt_b := by
      have := hab.2 q hq_lt_a
      simpa [haq] using this
    by_cases hqp : q < p
    · have hmem : (bL ++ (List.replicate lm m ++ (List.replicate lM M ++ bR)))[q]'hq_lt_b ∈ bL := by
        rw [List.getElem_append_left hqp]
        exact List.getElem_mem hqp
      have := (hLt _ ((isExtension_mem_iff hbL _).mp hmem)).2
      omega
    · have hq_eq : q = p := by omega
      have hbq_m : (bL ++ (List.replicate lm m ++ (List.replicate lM M ++ bR)))[q]'hq_lt_b = m := by
        simpa [hq_eq] using hbp
      omega
  -- Now take prefixes of length `p + 1`!
  let aPref := aL ++ List.replicate (p + 1 - aL.length) m
  let bPref := bL ++ [m]
  have haPref_ext : IsExtension (Ls ++ [m]) aPref :=
    isExtension_append haL (isExtension_singleton (by omega))
  have hbPref_ext : IsExtension (Lt ++ [m]) bPref :=
    isExtension_append hbL (isExtension_refl [m])
  refine ⟨aPref, bPref, haPref_ext, hbPref_ext, by simp [aPref, bPref, p]; omega, fun i hi => ?_⟩
  have hi_p : i ≤ p := by simp [aPref] at hi; omega
  have hi_a : i < (aL ++ (List.replicate km m ++ (List.replicate kM M ++ aR))).length := by omega
  have hi_b : i < (bL ++ (List.replicate lm m ++ (List.replicate lM M ++ bR))).length := by omega
  have ha_eq : aPref[i] =
      (aL ++ (List.replicate km m ++ (List.replicate kM M ++ aR)))[i]'hi_a := by
    by_cases h1 : i < aL.length
    · rw [List.getElem_append_left h1, List.getElem_append_left h1]
    · rw [List.getElem_append_right (by omega), List.getElem_replicate,
        List.getElem_append_right (by omega), List.getElem_append_left (by simp; omega),
        List.getElem_replicate]
  have hb_eq : bPref[i]'(by simp [aPref, bPref, p] at hi ⊢; omega) =
      (bL ++ (List.replicate lm m ++ (List.replicate lM M ++ bR)))[i]'hi_b := by
    by_cases h1 : i < p
    · rw [List.getElem_append_left h1, List.getElem_append_left h1]
    · have hip : i = p := by omega
      subst hip
      rw [hbp, List.getElem_append_right (by omega)]
      simp [p]
  rw [ha_eq, hb_eq]
  exact hab.2 i hi_a

/-- Helper: in `s ≼_E t`, if `t` has its first `m` before its first `M` (where `m = min`, `M = max`),
then `s` cannot have its first `M` before its first `m`. -/
private lemma not_extLe_M_before_m_of_m_before_M {m M : ℕ} {Ls Rs Lt Rt : List ℕ}
    (hlt : m < M)
    (hLs : ∀ x ∈ Ls, m < x ∧ x < M) (hLt : ∀ x ∈ Lt, m < x ∧ x < M)
    (h : ExtLe (Ls ++ [M] ++ Rs) (Lt ++ [m] ++ Rt)) : False := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  obtain ⟨aL, aRest, rfl, haL, haRest⟩ := isExtension_split_append
    (by simpa [List.append_assoc] using ha : IsExtension (Ls ++ ([M] ++ Rs)) a)
  obtain ⟨aM, aR, rfl, haM, _⟩ := isExtension_split_append haRest
  obtain ⟨bL, bRest, rfl, hbL, hbRest⟩ := isExtension_split_append
    (by simpa [List.append_assoc] using hb : IsExtension (Lt ++ ([m] ++ Rt)) b)
  obtain ⟨bm, bR, rfl, hbm, _⟩ := isExtension_split_append hbRest
  obtain ⟨kM, hkM, rfl⟩ := isExtension_replicate_left (k := 1) (by omega) haM
  obtain ⟨lm, hlm, rfl⟩ := isExtension_replicate_left (k := 1) (by omega) hbm
  have hlen_ab : (aL ++ (List.replicate kM M ++ aR)).length =
      (bL ++ (List.replicate lm m ++ bR)).length := hab.1
  by_cases hcmp : aL.length ≤ bL.length
  · let q := aL.length
    have hq_a : q < (aL ++ (List.replicate kM M ++ aR)).length := by simp [q]; omega
    have hq_b : q < (bL ++ (List.replicate lm m ++ bR)).length := by omega
    have haq : (aL ++ (List.replicate kM M ++ aR))[q]'hq_a = M := by
      rw [List.getElem_append_right (by omega), List.getElem_append_left (by simp [q]; omega),
        List.getElem_replicate]
    have hbq_ge : M ≤ (bL ++ (List.replicate lm m ++ bR))[q]'hq_b := by
      have := hab.2 q hq_a; simpa [haq] using this
    by_cases hlt' : q < bL.length
    · have hmem : (bL ++ (List.replicate lm m ++ bR))[q]'hq_b ∈ bL := by
        rw [List.getElem_append_left hlt']; exact List.getElem_mem hlt'
      have := (hLt _ ((isExtension_mem_iff hbL _).mp hmem)).2
      omega
    · have hq_eq : q = bL.length := by omega
      have hbq : (bL ++ (List.replicate lm m ++ bR))[q]'hq_b = m := by
        rw [List.getElem_append_right (by omega), List.getElem_append_left (by simp [hq_eq]; omega),
          List.getElem_replicate]
      omega
  · push_neg at hcmp
    let p := bL.length
    have hp_a : p < (aL ++ (List.replicate kM M ++ aR)).length := by simp [p]; omega
    have hp_b : p < (bL ++ (List.replicate lm m ++ bR)).length := by omega
    have hbp : (bL ++ (List.replicate lm m ++ bR))[p]'hp_b = m := by
      rw [List.getElem_append_right (by omega), List.getElem_append_left (by simp [p]; omega),
        List.getElem_replicate]
    have hap_le : (aL ++ (List.replicate kM M ++ aR))[p]'hp_a ≤ m := by
      have := hab.2 p hp_a; simpa [hbp] using this
    have hmem : (aL ++ (List.replicate kM M ++ aR))[p]'hp_a ∈ aL := by
      rw [List.getElem_append_left hcmp]; exact List.getElem_mem hcmp
    have := (hLs _ ((isExtension_mem_iff haL _).mp hmem)).1
    omega

/-- **Antisymmetry of `≼_E` on typical sequences (`[BK96, Lemma 3.7]`):**
if `s` and `t` are both typical and mutually dominate each other (`s ≼_E t` and `t ≼_E s`),
then `s = t`. -/
theorem extLe_antisymm_of_isTypical {s t : List ℕ}
    (hs : IsTypical s) (ht : IsTypical t) (hst : ExtLe s t) (hts : ExtLe t s) : s = t := by
  suffices h : ∀ d : ℕ, ∀ s t : List ℕ, seqMax s - seqMin s ≤ d →
      IsTypical s → IsTypical t → ExtLe s t → ExtLe t s → s = t from
    h (seqMax s - seqMin s) s t le_rfl hs ht hst hts
  intro d
  induction d with
  | zero =>
    intro s t hspan hs ht hst hts
    by_cases hs0 : s = []
    · subst hs0
      obtain ⟨a, b, ha, hb, hab⟩ := hst
      rw [isExtension_nil_left ha] at hab
      have hb0 : b = [] := List.eq_nil_of_length_eq_zero hab.1.symm
      exact (isExtension_nil_right (hb0 ▸ hb)).symm
    · have ht0 : t ≠ [] := by
        intro ht0; subst ht0
        obtain ⟨a, b, ha, hb, hab⟩ := hts
        rw [isExtension_nil_left ha] at hab
        have hb0 : b = [] := List.eq_nil_of_length_eq_zero hab.1.symm
        exact hs0 (isExtension_nil_right (hb0 ▸ hb))
      have hmin : seqMin s = seqMin t := le_antisymm (extLe_seqMin hst) (extLe_seqMin hts)
      have hmax : seqMax s = seqMax t := le_antisymm (extLe_seqMax hst) (extLe_seqMax hts)
      have hmM : seqMin s = seqMax s := by have := seqMin_le_seqMax s; omega
      have hconst : ∀ u : List ℕ, u ≠ [] → IsTypical u → seqMin u = seqMax u → u = [seqMin u] := by
        intro u hu htu heq
        cases u with
        | nil => exact absurd rfl hu
        | cons x rest =>
          cases rest with
          | nil => simp [seqMin]
          | cons y tl =>
            exfalso
            have hx : x = seqMin (x :: y :: tl) := le_antisymm
              (by rw [heq]; exact le_seqMax_of_mem List.mem_cons_self)
              (seqMin_le_of_mem List.mem_cons_self)
            have hy : y = seqMin (x :: y :: tl) := le_antisymm
              (by rw [heq]; exact le_seqMax_of_mem (List.mem_cons_of_mem _ List.mem_cons_self))
              (seqMin_le_of_mem (List.mem_cons_of_mem _ List.mem_cons_self))
            have hxy : x = y := hx.trans hy.symm
            subst hxy
            exact htu _ (TypicalStep.dup [] tl x)
      rw [hconst s hs0 hs hmM, hconst t ht0 ht (by omega), hmin]
  | succ d ih =>
    intro s t hspan hs ht hst hts
    by_cases hle : seqMax s - seqMin s ≤ d
    · exact ih s t hle hs ht hst hts
    · have hs0 : s ≠ [] := by intro h; subst h; simp [seqMin, seqMax] at hle
      have ht0 : t ≠ [] := by
        intro h; subst h
        obtain ⟨a, b, ha, hb, hab⟩ := hts
        rw [isExtension_nil_left ha] at hab
        exact hs0 (isExtension_nil_right (List.eq_nil_of_length_eq_zero hab.1.symm ▸ hb))
      have hmin : seqMin s = seqMin t := le_antisymm (extLe_seqMin hst) (extLe_seqMin hts)
      have hmax : seqMax s = seqMax t := le_antisymm (extLe_seqMax hst) (extLe_seqMax hts)
      set m := seqMin s with hm_def
      set M := seqMax s with hM_def
      have hlt : m < M := by omega
      have hspan_eq : M - m = d + 1 := by omega
      obtain ⟨Ls, Rs, hLs, hRs, hforms_s⟩ := isTypical_four_forms hs hs0 hlt
      obtain ⟨Lt, Rt, hLt, hRt, hforms_t⟩ := isTypical_four_forms ht ht0 (by omega : seqMin t < seqMax t)
      rw [← hm_def, ← hM_def] at hLs hRs hforms_s
      rw [← hmin, ← hmax] at hLt hRt hforms_t
      -- Helper: solve Form 1 (`[m, M]`) or Form 3 (`[m, M, m]`) once both are in that form.
      have hsolve_left : ∀ {L₁ R₁ L₂ R₂ : List ℕ},
          (∀ x ∈ L₁, m < x ∧ x < M) → (∀ x ∈ L₂, m < x ∧ x < M) →
          IsTypical (L₁ ++ [m, M] ++ R₁) → IsTypical (L₂ ++ [m, M] ++ R₂) →
          ExtLe (L₁ ++ [m, M] ++ R₁) (L₂ ++ [m, M] ++ R₂) →
          ExtLe (L₂ ++ [m, M] ++ R₂) (L₁ ++ [m, M] ++ R₁) → L₁ = L₂ := by
        intro L₁ R₁ L₂ R₂ hL1 hL2 ht1 ht2 h12 h21
        have hp12 := extLe_left_prefix_of_first_m hlt hL1 hL2 h12
        have hp21 := extLe_left_prefix_of_first_m hlt hL2 hL1 h21
        have htyp1 : IsTypical (L₁ ++ [m]) :=
          isTypical_of_append_right (by simpa [List.append_assoc] using ht1)
        have htyp2 : IsTypical (L₂ ++ [m]) :=
          isTypical_of_append_right (by simpa [List.append_assoc] using ht2)
        have hsp : seqMax (L₁ ++ [m]) - seqMin (L₁ ++ [m]) ≤ d := by
          have hne1 : L₁ ++ [m] ≠ [] := by simp
          have hmax1 : seqMax (L₁ ++ [m]) ≤ M - 1 := (seqMax_le_iff hne1).mpr fun x hx => by
            rcases List.mem_append.mp hx with hx | hx
            · have := (hL1 x hx).2; omega
            · simp at hx; omega
          have hmin1 : m ≤ seqMin (L₁ ++ [m]) := (le_seqMin_iff hne1).mpr fun x hx => by
            rcases List.mem_append.mp hx with hx | hx
            · have := (hL1 x hx).1; omega
            · simp at hx; omega
          omega
        have heq := ih (L₁ ++ [m]) (L₂ ++ [m]) hsp htyp1 htyp2 hp12 hp21
        exact List.append_inj_left' heq rfl
      -- Helper: reduce Form 2 / 4 to Form 1 / 3 via `flipSeq M`.
      have hflip_reduce : ∀ (s' t' : List ℕ),
          (∀ x ∈ s', x ≤ M) → (∀ x ∈ t', x ≤ M) →
          flipSeq M s' = flipSeq M t' → s' = t' := by
        intro s' t' hs' ht' heq
        have := congrArg (flipSeq M) heq
        rwa [flipSeq_flipSeq hs', flipSeq_flipSeq ht'] at this
      -- Helper: eliminate mismatched first/last extrema via `not_extLe_M_before_m_of_m_before_M`.
      have hno_first_mM : ∀ {L₁ R₁ L₂ R₂ : List ℕ},
          (∀ x ∈ L₁, m < x ∧ x < M) → (∀ x ∈ L₂, m < x ∧ x < M) →
          ¬ ExtLe (L₁ ++ [M] ++ R₁) (L₂ ++ [m] ++ R₂) :=
        fun h1 h2 h => not_extLe_M_before_m_of_m_before_M hlt h1 h2 h
      have hno_last_mM : ∀ {L₁ R₁ L₂ R₂ : List ℕ},
          (∀ x ∈ R₁, m < x ∧ x < M) → (∀ x ∈ R₂, m < x ∧ x < M) →
          ¬ ExtLe (L₁ ++ [M] ++ R₁) (L₂ ++ [m] ++ R₂) := by
        intro L₁ R₁ L₂ R₂ h1 h2 h
        have hr := extLe_reverse h
        simp only [List.reverse_append, List.reverse_singleton, List.append_assoc] at hr
        exact not_extLe_M_before_m_of_m_before_M hlt
          (fun x hx => h1 x (List.mem_reverse.mp hx))
          (fun x hx => h2 x (List.mem_reverse.mp hx))
          (by simpa [List.append_assoc] using hr)
      -- Case split on the 4 forms of `s` and 4 forms of `t` (off-diagonal cases die immediately!).
      rcases hforms_s with hs_eq | hs_eq | hs_eq | hs_eq <;>
        rcases hforms_t with ht_eq | ht_eq | ht_eq | ht_eq
      · -- (1, 1): `L ++ [m, M] ++ R`
        rw [hs_eq] at hs hst hts ⊢
        rw [ht_eq] at ht hst hts ⊢
        have hL : Ls = Lt := hsolve_left hLs hLt hs ht hst hts
        -- For `Rs = Rt`: apply `flipSeq M` then `.reverse`!
        have hRs_le : ∀ x ∈ Ls ++ [m, M] ++ Rs, x ≤ M := fun x hx => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with (h | rfl | rfl) | h
          · exact le_of_lt (hLs x h).2
          · exact le_of_lt hlt
          · exact le_rfl
          · exact le_of_lt (hRs x h).2
        have hRt_le : ∀ x ∈ Lt ++ [m, M] ++ Rt, x ≤ M := fun x hx => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with (h | rfl | rfl) | h
          · exact le_of_lt (hLt x h).2
          · exact le_of_lt hlt
          · exact le_rfl
          · exact le_of_lt (hRt x h).2
        have hR : Rs = Rt := by
          have hrev1 := extLe_reverse (extLe_flipSeq hst hRt_le)
          have hrev2 := extLe_reverse (extLe_flipSeq hts hRs_le)
          have hf1 := isTypical_reverse (isTypical_flipSeq hs hRs_le)
          have hf2 := isTypical_reverse (isTypical_flipSeq ht hRt_le)
          -- `flipSeq M` sends `M ↦ 0` and `m ↦ M - m`; shift by adding `m` or just use direct `ih`!
          have hfr_s : (flipSeq M (Ls ++ [m, M] ++ Rs)).reverse =
              (flipSeq M Rs).reverse ++ [0, M - m] ++ (flipSeq M Ls).reverse := by
            simp [flipSeq, List.append_assoc]
          have hfr_t : (flipSeq M (Lt ++ [m, M] ++ Rt)).reverse =
              (flipSeq M Rt).reverse ++ [0, M - m] ++ (flipSeq M Lt).reverse := by
            simp [flipSeq, List.append_assoc]
          rw [hfr_s, hfr_t] at hrev1 hrev2
          have hR1 : ∀ x ∈ (flipSeq M Rt).reverse, 0 < x ∧ x < M - m := fun x hx => by
            rcases List.mem_map.mp (List.mem_reverse.mp hx) with ⟨y, hy, rfl⟩
            have := hRt y hy; omega
          have hR2 : ∀ x ∈ (flipSeq M Rs).reverse, 0 < x ∧ x < M - m := fun x hx => by
            rcases List.mem_map.mp (List.mem_reverse.mp hx) with ⟨y, hy, rfl⟩
            have := hRs y hy; omega
          have hp1 := extLe_left_prefix_of_first_m (m := 0) (M := M - m) (by omega) hR1 hR2 hrev1
          have hp2 := extLe_left_prefix_of_first_m (m := 0) (M := M - m) (by omega) hR2 hR1 hrev2
          rw [hfr_s] at hf1; rw [hfr_t] at hf2
          have htyp1 : IsTypical ((flipSeq M Rt).reverse ++ [0]) :=
            isTypical_of_append_right (by simpa [List.append_assoc] using hf2)
          have htyp2 : IsTypical ((flipSeq M Rs).reverse ++ [0]) :=
            isTypical_of_append_right (by simpa [List.append_assoc] using hf1)
          have hsp : seqMax ((flipSeq M Rt).reverse ++ [0]) -
              seqMin ((flipSeq M Rt).reverse ++ [0]) ≤ d := by
            have hne1 : (flipSeq M Rt).reverse ++ [0] ≠ [] := by simp
            have hmax1 : seqMax ((flipSeq M Rt).reverse ++ [0]) ≤ M - m - 1 :=
              (seqMax_le_iff hne1).mpr fun x hx => by
                rcases List.mem_append.mp hx with hx | hx
                · have := (hR1 x hx).2; omega
                · simp at hx; omega
            omega
          have heq := ih _ _ hsp htyp1 htyp2 hp1 hp2
          have hfr_eq := List.append_inj_left' heq rfl
          have hflip_eq : flipSeq M Rs = flipSeq M Rt :=
            List.reverse_injective hfr_eq.symm
          exact hflip_reduce Rs Rt (fun x hx => le_of_lt (hRs x hx).2)
            (fun x hx => le_of_lt (hRt x hx).2) hflip_eq
        rw [hL, hR]
      · -- (1, 2): `s` has `m` before `M`, `t` has `M` before `m`
        rw [hs_eq, ht_eq] at hts
        exact absurd (by simpa [List.append_assoc] using hts) (hno_first_mM hLt hLs)
      · -- (1, 3): `s` ends with `M` last, `t` ends with `m` last
        rw [hs_eq, ht_eq] at hst
        exact absurd (by simpa [List.append_assoc] using hst)
          (hno_last_mM (L₁ := Ls ++ [m]) (L₂ := Lt ++ [m, M]) hRs hRt)
      · -- (1, 4): `s` has `m` first, `t` has `M` first
        rw [hs_eq, ht_eq] at hts
        exact absurd (by simpa [List.append_assoc] using hts) (hno_first_mM hLt hLs)
      · -- (2, 1)
        rw [hs_eq, ht_eq] at hst
        exact absurd (by simpa [List.append_assoc] using hst) (hno_first_mM hLs hLt)
      · -- (2, 2): `L ++ [M, m] ++ R` -> reduce by `.reverse` to (1, 1)!
        have hRs_rev : ∀ x ∈ Rs.reverse, m < x ∧ x < M := fun x hx => hRs x (List.mem_reverse.mp hx)
        have hRt_rev : ∀ x ∈ Rt.reverse, m < x ∧ x < M := fun x hx => hRt x (List.mem_reverse.mp hx)
        have hr1 : ExtLe (Rs.reverse ++ [m, M] ++ Ls.reverse) (Rt.reverse ++ [m, M] ++ Lt.reverse) := by
          have := extLe_reverse hst; rw [hs_eq, ht_eq] at this
          simpa [List.append_assoc] using this
        have hr2 : ExtLe (Rt.reverse ++ [m, M] ++ Lt.reverse) (Rs.reverse ++ [m, M] ++ Ls.reverse) := by
          have := extLe_reverse hts; rw [hs_eq, ht_eq] at this
          simpa [List.append_assoc] using this
        have hts_r : IsTypical (Rs.reverse ++ [m, M] ++ Ls.reverse) := by
          have := isTypical_reverse hs; rw [hs_eq] at this; simpa [List.append_assoc] using this
        have htt_r : IsTypical (Rt.reverse ++ [m, M] ++ Lt.reverse) := by
          have := isTypical_reverse ht; rw [ht_eq] at this; simpa [List.append_assoc] using this
        have hR : Rs.reverse = Rt.reverse := hsolve_left hRs_rev hRt_rev hts_r htt_r hr1 hr2
        -- And for `Ls = Lt`: use `flipSeq M`!
        have hs_le : ∀ x ∈ s, x ≤ M := fun x hx => le_seqMax_of_mem hx
        have ht_le : ∀ x ∈ t, x ≤ M := fun x hx => by rw [hmax]; exact le_seqMax_of_mem hx
        have hfs : flipSeq M s = flipSeq M Ls ++ [0, M - m] ++ flipSeq M Rs := by
          rw [hs_eq]; simp [flipSeq, List.append_assoc]
        have hft : flipSeq M t = flipSeq M Lt ++ [0, M - m] ++ flipSeq M Rt := by
          rw [ht_eq]; simp [flipSeq, List.append_assoc]
        have hf1 := extLe_flipSeq hst ht_le
        have hf2 := extLe_flipSeq hts hs_le
        rw [hfs, hft] at hf1 hf2
        have hL1 : ∀ x ∈ flipSeq M Lt, 0 < x ∧ x < M - m := fun x hx => by
          rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; have := hLt y hy; omega
        have hL2 : ∀ x ∈ flipSeq M Ls, 0 < x ∧ x < M - m := fun x hx => by
          rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; have := hLs y hy; omega
        have hp1 := extLe_left_prefix_of_first_m (m := 0) (M := M - m) (by omega) hL1 hL2 hf1
        have hp2 := extLe_left_prefix_of_first_m (m := 0) (M := M - m) (by omega) hL2 hL1 hf2
        have htyp1 : IsTypical (flipSeq M Lt ++ [0]) := by
          have := isTypical_flipSeq ht ht_le; rw [hft] at this
          exact isTypical_of_append_right (by simpa [List.append_assoc] using this)
        have htyp2 : IsTypical (flipSeq M Ls ++ [0]) := by
          have := isTypical_flipSeq hs hs_le; rw [hfs] at this
          exact isTypical_of_append_right (by simpa [List.append_assoc] using this)
        have hsp : seqMax (flipSeq M Lt ++ [0]) - seqMin (flipSeq M Lt ++ [0]) ≤ d := by
          have hne1 : flipSeq M Lt ++ [0] ≠ [] := by simp
          have hmax1 : seqMax (flipSeq M Lt ++ [0]) ≤ M - m - 1 :=
            (seqMax_le_iff hne1).mpr fun x hx => by
              rcases List.mem_append.mp hx with hx | hx
              · have := (hL1 x hx).2; omega
              · simp at hx; omega
          omega
        have heq := ih _ _ hsp htyp1 htyp2 hp1 hp2
        have hL : Ls = Lt := hflip_reduce Ls Lt (fun x hx => le_of_lt (hLs x hx).2)
          (fun x hx => le_of_lt (hLt x hx).2) (List.append_inj_left' heq rfl).symm
        rw [hs_eq, ht_eq, hL, List.reverse_injective hR]
      · -- (2, 3)
        rw [hs_eq, ht_eq] at hst
        exact absurd (by simpa [List.append_assoc] using hst) (hno_first_mM hLs hLt)
      · -- (2, 4)
        rw [hs_eq, ht_eq] at hts
        exact absurd (by simpa [List.append_assoc] using hts)
          (hno_last_mM (L₁ := Lt ++ [M, m]) (L₂ := Ls ++ [M]) hRt hRs)
      · -- (3, 1)
        rw [hs_eq, ht_eq] at hts
        exact absurd (by simpa [List.append_assoc] using hts)
          (hno_last_mM (L₁ := Lt ++ [m]) (L₂ := Ls ++ [m, M]) hRt hRs)
      · -- (3, 2)
        rw [hs_eq, ht_eq] at hts
        exact absurd (by simpa [List.append_assoc] using hts) (hno_first_mM hLt hLs)
      · -- (3, 3): `L ++ [m, M, m] ++ R`
        rw [hs_eq] at hs hst hts ⊢
        rw [ht_eq] at ht hst hts ⊢
        have hL : Ls = Lt := hsolve_left hLs hLt
          (by simpa [List.append_assoc] using hs) (by simpa [List.append_assoc] using ht)
          (by simpa [List.append_assoc] using hst) (by simpa [List.append_assoc] using hts)
        have hR : Rs.reverse = Rt.reverse := hsolve_left
          (fun x hx => hRs x (List.mem_reverse.mp hx))
          (fun x hx => hRt x (List.mem_reverse.mp hx))
          (by simpa [List.append_assoc] using isTypical_reverse hs)
          (by simpa [List.append_assoc] using isTypical_reverse ht)
          (by simpa [List.append_assoc] using extLe_reverse hst)
          (by simpa [List.append_assoc] using extLe_reverse hts)
        rw [hL, List.reverse_injective hR]
      · -- (3, 4)
        rw [hs_eq, ht_eq] at hts
        exact absurd (by simpa [List.append_assoc] using hts) (hno_first_mM hLt hLs)
      · -- (4, 1)
        rw [hs_eq, ht_eq] at hst
        exact absurd (by simpa [List.append_assoc] using hst) (hno_first_mM hLs hLt)
      · -- (4, 2)
        rw [hs_eq, ht_eq] at hst
        exact absurd (by simpa [List.append_assoc] using hst)
          (hno_last_mM (L₁ := Ls ++ [M, m]) (L₂ := Lt ++ [M]) hRs hRt)
      · -- (4, 3)
        rw [hs_eq, ht_eq] at hst
        exact absurd (by simpa [List.append_assoc] using hst) (hno_first_mM hLs hLt)
      · -- (4, 4): `L ++ [M, m, M] ++ R` -> reduce by `flipSeq M` to (3, 3)!
        have hs_le : ∀ x ∈ s, x ≤ M := fun x hx => le_seqMax_of_mem hx
        have ht_le : ∀ x ∈ t, x ≤ M := fun x hx => by rw [hmax]; exact le_seqMax_of_mem hx
        have hfs : flipSeq M s = flipSeq M Ls ++ [0, M - m, 0] ++ flipSeq M Rs := by
          rw [hs_eq]; simp [flipSeq, List.append_assoc]
        have hft : flipSeq M t = flipSeq M Lt ++ [0, M - m, 0] ++ flipSeq M Rt := by
          rw [ht_eq]; simp [flipSeq, List.append_assoc]
        have hL1 : ∀ x ∈ flipSeq M Lt, 0 < x ∧ x < M - m := fun x hx => by
          rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; have := hLt y hy; omega
        have hL2 : ∀ x ∈ flipSeq M Ls, 0 < x ∧ x < M - m := fun x hx => by
          rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; have := hLs y hy; omega
        have hR1 : ∀ x ∈ (flipSeq M Rt).reverse, 0 < x ∧ x < M - m := fun x hx => by
          rcases List.mem_map.mp (List.mem_reverse.mp hx) with ⟨y, hy, rfl⟩
          have := hRt y hy; omega
        have hR2 : ∀ x ∈ (flipSeq M Rs).reverse, 0 < x ∧ x < M - m := fun x hx => by
          rcases List.mem_map.mp (List.mem_reverse.mp hx) with ⟨y, hy, rfl⟩
          have := hRs y hy; omega
        have hf1 := extLe_flipSeq hst ht_le
        have hf2 := extLe_flipSeq hts hs_le
        rw [hfs, hft] at hf1 hf2
        have hftyp1 := isTypical_flipSeq ht ht_le; rw [hft] at hftyp1
        have hftyp2 := isTypical_flipSeq hs hs_le; rw [hfs] at hftyp2
        have hpL1 := extLe_left_prefix_of_first_m (m := 0) (M := M - m) (by omega) hL1 hL2
          (by simpa [List.append_assoc] using hf1)
        have hpL2 := extLe_left_prefix_of_first_m (m := 0) (M := M - m) (by omega) hL2 hL1
          (by simpa [List.append_assoc] using hf2)
        have hspL : seqMax (flipSeq M Lt ++ [0]) - seqMin (flipSeq M Lt ++ [0]) ≤ d := by
          have hne1 : flipSeq M Lt ++ [0] ≠ [] := by simp
          have hmax1 : seqMax (flipSeq M Lt ++ [0]) ≤ M - m - 1 :=
            (seqMax_le_iff hne1).mpr fun x hx => by
              rcases List.mem_append.mp hx with hx | hx
              · have := (hL1 x hx).2; omega
              · simp at hx; omega
          omega
        have hL : Ls = Lt := hflip_reduce Ls Lt (fun x hx => le_of_lt (hLs x hx).2)
          (fun x hx => le_of_lt (hLt x hx).2)
          (List.append_inj_left' (ih _ _ hspL
            (isTypical_of_append_right (by simpa [List.append_assoc] using hftyp1))
            (isTypical_of_append_right (by simpa [List.append_assoc] using hftyp2))
            hpL1 hpL2) rfl).symm
        have hpR1 := extLe_left_prefix_of_first_m (m := 0) (M := M - m) (by omega) hR1 hR2
          (by simpa [List.append_assoc] using extLe_reverse hf1)
        have hpR2 := extLe_left_prefix_of_first_m (m := 0) (M := M - m) (by omega) hR2 hR1
          (by simpa [List.append_assoc] using extLe_reverse hf2)
        have hspR : seqMax ((flipSeq M Rt).reverse ++ [0]) -
            seqMin ((flipSeq M Rt).reverse ++ [0]) ≤ d := by
          have hne1 : (flipSeq M Rt).reverse ++ [0] ≠ [] := by simp
          have hmax1 : seqMax ((flipSeq M Rt).reverse ++ [0]) ≤ M - m - 1 :=
            (seqMax_le_iff hne1).mpr fun x hx => by
              rcases List.mem_append.mp hx with hx | hx
              · have := (hR1 x hx).2; omega
              · simp at hx; omega
          omega
        have hR : Rs = Rt := hflip_reduce Rs Rt (fun x hx => le_of_lt (hRs x hx).2)
          (fun x hx => le_of_lt (hRt x hx).2)
          (List.reverse_injective (List.append_inj_left' (ih _ _ hspR
            (isTypical_of_append_right (by simpa [List.append_assoc] using isTypical_reverse hftyp1))
            (isTypical_of_append_right (by simpa [List.append_assoc] using isTypical_reverse hftyp2))
            hpR1 hpR2) rfl).symm)
        rw [hs_eq, ht_eq, hL, hR]

/-! ### Canonical reduction `typicalSeq` (`τ`), uniqueness, length & counting bounds -/

mutual
/-- Left-typical reduction of `L ++ [m]` assuming `∀ x ∈ L, m ≤ x`. -/
def typicalLeftMin (L : List ℕ) (m : ℕ) : List ℕ :=
  match L with
  | [] => [m]
  | a :: rest =>
    let M := seqMax (a :: rest)
    if M ≤ m then [m]
    else
      let L' := (splitAtFirst M (a :: rest)).1
      have : L'.length < (a :: rest).length :=
        splitAtFirst_fst_length_lt (seqMax_mem (List.cons_ne_nil a rest))
      typicalLeftMax L' M ++ [m]
termination_by L.length

/-- Left-typical reduction of `L ++ [M]` assuming `∀ x ∈ L, x ≤ M`. -/
def typicalLeftMax (L : List ℕ) (M : ℕ) : List ℕ :=
  match L with
  | [] => [M]
  | a :: rest =>
    let m := seqMin (a :: rest)
    if M ≤ m then [M]
    else
      let L' := (splitAtFirst m (a :: rest)).1
      have : L'.length < (a :: rest).length :=
        splitAtFirst_fst_length_lt (seqMin_mem (List.cons_ne_nil a rest))
      typicalLeftMin L' m ++ [M]
termination_by L.length
end

/-- Right-typical reduction of `[m] ++ R` assuming `∀ x ∈ R, m ≤ x`. -/
def typicalRightMin (m : ℕ) (R : List ℕ) : List ℕ :=
  (typicalLeftMin R.reverse m).reverse

/-- Right-typical reduction of `[M] ++ R` assuming `∀ x ∈ R, x ≤ M`. -/
def typicalRightMax (M : ℕ) (R : List ℕ) : List ℕ :=
  (typicalLeftMax R.reverse M).reverse

/-- **Canonical typical sequence `τ(l)`** (`[BK96, §3]`). -/
def typicalSeq (l : List ℕ) : List ℕ :=
  match l with
  | [] => []
  | a :: rest =>
    let s := a :: rest
    let m := seqMin s
    let M := seqMax s
    if m = M then [m]
    else
      let Lm := (splitAtFirst m s).1
      let Rm := (splitAtLast m s).2
      let LM := (splitAtFirst M s).1
      let RM := (splitAtLast M s).2
      if Lm.length < LM.length then
        if RM.length < Rm.length then typicalLeftMin Lm m ++ typicalRightMax M RM
        else typicalLeftMin Lm m ++ [M] ++ typicalRightMin m Rm
      else
        if Rm.length < RM.length then typicalLeftMax LM M ++ typicalRightMin m Rm
        else typicalLeftMax LM M ++ [m] ++ typicalRightMax M RM

/-- Every `List ℕ` reduces to `typicalLeftMin` / `typicalLeftMax`, which is typical and has
bounded length and entries. -/
private lemma typicalLeft_spec (n : ℕ) :
    (∀ (L : List ℕ) (m : ℕ), L.length ≤ n → (∀ x ∈ L, m < x) →
      TypicalReduces (L ++ [m]) (typicalLeftMin L m) ∧
      IsTypical (typicalLeftMin L m) ∧
      (∀ x ∈ typicalLeftMin L m, x ∈ L ++ [m]) ∧
      (typicalLeftMin L m).getLast? = some m ∧
      (∀ B, (∀ x ∈ L, x ≤ B) → (typicalLeftMin L m).length ≤ B - m + 1)) ∧
    (∀ (L : List ℕ) (M : ℕ), L.length ≤ n → (∀ x ∈ L, x < M) →
      TypicalReduces (L ++ [M]) (typicalLeftMax L M) ∧
      IsTypical (typicalLeftMax L M) ∧
      (∀ x ∈ typicalLeftMax L M, x ∈ L ++ [M]) ∧
      (typicalLeftMax L M).getLast? = some M ∧
      (∀ b, (∀ x ∈ L, b ≤ x) → (typicalLeftMax L M).length ≤ M - b + 1)) := by
  have htyp_sing : ∀ v : ℕ, IsTypical [v] := fun v t ht => by
    generalize heq_u : [v] = u at ht
    cases ht with
    | dup pre suf x =>
      have := congrArg List.length heq_u
      simp at this; omega
    | mid pre mid suf x y hne _ =>
      have h1 := congrArg List.length heq_u
      have h2 := List.length_pos_of_ne_nil hne
      simp at h1; omega
  induction n with
  | zero =>
    constructor <;> (
      intro L v hlen _
      have hL : L = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst hL
      exact ⟨by simp [typicalLeftMin, typicalLeftMax]; exact .refl _,
        by simp [typicalLeftMin, typicalLeftMax]; exact htyp_sing v,
        by simp [typicalLeftMin, typicalLeftMax],
        by simp [typicalLeftMin, typicalLeftMax],
        fun _ _ => by simp [typicalLeftMin, typicalLeftMax]⟩)
  | succ n ih =>
    constructor
    · -- `typicalLeftMin`
      intro L m hlen hgt
      cases L with
      | nil =>
        exact ⟨by simp [typicalLeftMin]; exact .refl _,
          by simp [typicalLeftMin]; exact htyp_sing m,
          by simp [typicalLeftMin],
          by simp [typicalLeftMin],
          fun _ _ => by simp [typicalLeftMin]⟩
      | cons a rest =>
        rw [typicalLeftMin]
        set s := a :: rest
        set M := seqMax s
        have hM_mem : M ∈ s := seqMax_mem (List.cons_ne_nil a rest)
        have hM_gt : m < M := hgt M hM_mem
        have hMm : ¬ M ≤ m := by omega
        change TypicalReduces (s ++ [m]) (if M ≤ m then [m] else _) ∧
          IsTypical (if M ≤ m then [m] else _) ∧
          (∀ x ∈ (if M ≤ m then [m] else _), x ∈ s ++ [m]) ∧
          (if M ≤ m then [m] else _).getLast? = some m ∧
          ∀ B, (∀ x ∈ s, x ≤ B) → (if M ≤ m then [m] else _).length ≤ B - m + 1
        simp only [hMm, ↓reduceIte]
        obtain ⟨hs_eq, hL'_not⟩ := splitAtFirst_spec hM_mem
        set L' := (splitAtFirst M s).1
        set R' := (splitAtFirst M s).2
        have hL'_len : L'.length ≤ n := by
          have h1 := splitAtFirst_fst_length_lt hM_mem
          have h2 : s.length ≤ n + 1 := hlen
          change (splitAtFirst M s).1.length ≤ n
          omega
        have hL'_sub : ∀ x ∈ L', x ∈ s := fun x hx => by rw [hs_eq]; simp [L', hx]
        have hL'_lt : ∀ x ∈ L', x < M := fun x hx =>
          lt_of_le_of_ne (le_seqMax_of_mem (hL'_sub x hx)) (hL'_not x hx)
        obtain ⟨hred', htyp', hmem', hlast', hlen'⟩ := ih.2 L' M hL'_len hL'_lt
        have hred_all : TypicalReduces (s ++ [m]) (typicalLeftMax L' M ++ [m]) := by
          have hstep1 : TypicalReduces (s ++ [m]) (L' ++ [M] ++ [m]) := by
            rw [hs_eq]
            by_cases hR0 : R' = []
            · simp [hR0]; exact .refl _
            · refine .step ?_ (.refl _)
              simpa [List.append_assoc] using TypicalStep.mid L' R' [] M m hR0 fun z hz => by
                have hz_s : z ∈ s := by rw [hs_eq]; simp [R', hz]
                have := hgt z hz_s
                have := le_seqMax_of_mem hz_s
                omega
          exact typicalReduces_trans hstep1 (typicalReduces_append_right [m] hred')
        have hmem_all : ∀ x ∈ typicalLeftMax L' M ++ [m], x ∈ s ++ [m] := fun x hx => by
          rcases List.mem_append.mp hx with hx | hx
          · rcases List.mem_append.mp (hmem' x hx) with h1 | h1
            · exact List.mem_append_left _ (hL'_sub x h1)
            · simp only [List.mem_singleton] at h1; subst h1
              exact List.mem_append_left _ hM_mem
          · exact List.mem_append_right _ hx
        have htyp_all : IsTypical (typicalLeftMax L' M ++ [m]) := by
          obtain ⟨P, hP_eq⟩ : ∃ P, typicalLeftMax L' M = P ++ [M] := by
            have hne' : typicalLeftMax L' M ≠ [] := by
              intro h; rw [h] at hlast'; simp at hlast'
            refine ⟨(typicalLeftMax L' M).dropLast, ?_⟩
            have h1 := List.dropLast_append_getLast hne'
            have hg : (typicalLeftMax L' M).getLast hne' = M := by
              rw [List.getLast?_eq_some_getLast hne'] at hlast'
              exact Option.some.inj hlast'
            rw [hg] at h1; exact h1.symm
          have hP_lt : ∀ x ∈ P, x < M := fun x hx => by
            cases hL'eq : L' with
            | nil =>
              rw [hL'eq, typicalLeftMax] at hP_eq
              have hlen_p := congrArg List.length hP_eq; simp at hlen_p
              subst hlen_p; cases hx
            | cons b brest =>
              rw [hL'eq, typicalLeftMax] at hP_eq
              have hm'_mem := seqMin_mem (List.cons_ne_nil b brest)
              have hm'_lt : seqMin (b :: brest) < M := hL'_lt _ (hL'eq.symm ▸ hm'_mem)
              have hnot_le : ¬ M ≤ seqMin (b :: brest) := by omega
              simp only [hnot_le, ↓reduceIte] at hP_eq
              have hP_is : P = typicalLeftMin (splitAtFirst (seqMin (b :: brest)) (b :: brest)).1
                  (seqMin (b :: brest)) := List.append_inj_left' hP_eq.symm rfl
              have hsub_len : (splitAtFirst (seqMin (b :: brest)) (b :: brest)).1.length ≤ n := by
                have hlt1 := splitAtFirst_fst_length_lt hm'_mem
                rw [hL'eq] at hL'_len; omega
              have hsub_gt : ∀ y ∈ (splitAtFirst (seqMin (b :: brest)) (b :: brest)).1,
                  seqMin (b :: brest) < y := fun y hy => by
                have hspec := splitAtFirst_spec hm'_mem
                exact lt_of_le_of_ne (seqMin_le_of_mem (by rw [hspec.1]; simp [hy])) (Ne.symm (hspec.2 y hy))
              have hsub_mem := (ih.1 _ _ hsub_len hsub_gt).2.2.1 x (hP_is ▸ hx)
              have hx_in_L' : x ∈ L' := by
                rw [hL'eq, (splitAtFirst_spec hm'_mem).1]
                rcases List.mem_append.mp hsub_mem with h2 | h2
                · simp [h2]
                · simp only [List.mem_singleton] at h2; simp [h2]
              exact hL'_lt x hx_in_L'
          intro t ht
          rw [hP_eq] at ht
          generalize heq_u : P ++ [M] ++ [m] = u at ht
          cases ht with
          | dup pre suf x =>
            cases suf with
            | nil =>
              have h1 := congrArg List.reverse heq_u
              simp at h1; omega
            | cons u us =>
              have hdrop := congrArg List.dropLast heq_u
              rw [List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton,
                List.append_nil, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)] at hdrop
              exact htyp' _ (by rw [hP_eq, hdrop]; exact TypicalStep.dup pre (u :: us).dropLast x)
          | mid pre mid suf x y hne_m hb =>
            cases suf with
            | nil =>
              have heq : P ++ [M] ++ [m] = pre ++ [x] ++ mid ++ [y] := by simpa using heq_u
              have hy_eq : y = m := by
                have := congrArg List.reverse heq; simp at this; exact this.1.symm
              have hPM : P ++ [M] = pre ++ [x] ++ mid :=
                List.append_inj_left' (s₁ := P ++ [M]) (t₁ := [m]) (s₂ := pre ++ [x] ++ mid) (t₂ := [y])
                  heq (by simp [hy_eq])
              have hM_in_mid : M ∈ mid := by
                have := congrArg List.reverse hPM
                simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at this
                cases hmr : mid.reverse with
                | nil => exact absurd (List.reverse_eq_nil_iff.mp hmr) hne_m
                | cons hd tl =>
                  rw [hmr] at this
                  simp only [List.cons_append, List.cons.injEq] at this
                  exact List.mem_reverse.mp (hmr ▸ this.1 ▸ List.mem_cons_self)
              have hx_in_P : x ∈ P := by
                have hdrop := congrArg List.dropLast hPM
                rw [List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton,
                  List.append_nil, List.dropLast_append_of_ne_nil hne_m] at hdrop
                rw [hdrop]; simp
              have hx_lt_M : x < M := hP_lt x hx_in_P
              have hM_le : M ≤ max x m := by rw [← hy_eq]; exact (hb M hM_in_mid).2
              omega
            | cons u us =>
              have hdrop := congrArg List.dropLast heq_u
              rw [List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton,
                List.append_nil, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)] at hdrop
              exact htyp' _ (by
                rw [hP_eq, hdrop]
                exact TypicalStep.mid pre mid (u :: us).dropLast x y hne_m hb)
        refine ⟨hred_all, htyp_all, hmem_all, by simp, fun B hB => ?_⟩
        have hM_le_B : M ≤ B := (seqMax_le_iff (List.cons_ne_nil a rest)).mpr hB
        have hL'_ge : ∀ x ∈ L', m + 1 ≤ x := fun x hx => hgt x (hL'_sub x hx)
        have hlen_sub := hlen' (m + 1) hL'_ge
        change (typicalLeftMax L' M ++ [m]).length ≤ B - m + 1
        simp only [List.length_append, List.length_singleton]
        omega
    · -- `typicalLeftMax` (exact dual of `typicalLeftMin`)
      intro L M hlen hlt
      cases L with
      | nil =>
        exact ⟨by simp [typicalLeftMax]; exact .refl _,
          by simp [typicalLeftMax]; exact htyp_sing M,
          by simp [typicalLeftMax],
          by simp [typicalLeftMax],
          fun _ _ => by simp [typicalLeftMax]⟩
      | cons a rest =>
        rw [typicalLeftMax]
        set s := a :: rest
        set m := seqMin s
        have hm_mem : m ∈ s := seqMin_mem (List.cons_ne_nil a rest)
        have hm_lt : m < M := hlt m hm_mem
        have hMm : ¬ M ≤ m := by omega
        change TypicalReduces (s ++ [M]) (if M ≤ m then [M] else _) ∧
          IsTypical (if M ≤ m then [M] else _) ∧
          (∀ x ∈ (if M ≤ m then [M] else _), x ∈ s ++ [M]) ∧
          (if M ≤ m then [M] else _).getLast? = some M ∧
          ∀ b, (∀ x ∈ s, b ≤ x) → (if M ≤ m then [M] else _).length ≤ M - b + 1
        simp only [hMm, ↓reduceIte]
        obtain ⟨hs_eq, hL'_not⟩ := splitAtFirst_spec hm_mem
        set L' := (splitAtFirst m s).1
        set R' := (splitAtFirst m s).2
        have hL'_len : L'.length ≤ n := by
          have h1 := splitAtFirst_fst_length_lt hm_mem
          have h2 : s.length ≤ n + 1 := hlen
          change (splitAtFirst m s).1.length ≤ n
          omega
        have hL'_sub : ∀ x ∈ L', x ∈ s := fun x hx => by rw [hs_eq]; simp [L', hx]
        have hL'_gt : ∀ x ∈ L', m < x := fun x hx =>
          lt_of_le_of_ne (seqMin_le_of_mem (hL'_sub x hx)) (Ne.symm (hL'_not x hx))
        obtain ⟨hred', htyp', hmem', hlast', hlen'⟩ := ih.1 L' m hL'_len hL'_gt
        have hred_all : TypicalReduces (s ++ [M]) (typicalLeftMin L' m ++ [M]) := by
          have hstep1 : TypicalReduces (s ++ [M]) (L' ++ [m] ++ [M]) := by
            rw [hs_eq]
            by_cases hR0 : R' = []
            · simp [hR0]; exact .refl _
            · refine .step ?_ (.refl _)
              simpa [List.append_assoc] using TypicalStep.mid L' R' [] m M hR0 fun z hz => by
                have hz_s : z ∈ s := by rw [hs_eq]; simp [R', hz]
                have := hlt z hz_s
                have := seqMin_le_of_mem hz_s
                omega
          exact typicalReduces_trans hstep1 (typicalReduces_append_right [M] hred')
        have hmem_all : ∀ x ∈ typicalLeftMin L' m ++ [M], x ∈ s ++ [M] := fun x hx => by
          rcases List.mem_append.mp hx with hx | hx
          · rcases List.mem_append.mp (hmem' x hx) with h1 | h1
            · exact List.mem_append_left _ (hL'_sub x h1)
            · simp only [List.mem_singleton] at h1; subst h1
              exact List.mem_append_left _ hm_mem
          · exact List.mem_append_right _ hx
        have htyp_all : IsTypical (typicalLeftMin L' m ++ [M]) := by
          obtain ⟨P, hP_eq⟩ : ∃ P, typicalLeftMin L' m = P ++ [m] := by
            have hne' : typicalLeftMin L' m ≠ [] := by
              intro h; rw [h] at hlast'; simp at hlast'
            refine ⟨(typicalLeftMin L' m).dropLast, ?_⟩
            have h1 := List.dropLast_append_getLast hne'
            have hg : (typicalLeftMin L' m).getLast hne' = m := by
              rw [List.getLast?_eq_some_getLast hne'] at hlast'
              exact Option.some.inj hlast'
            rw [hg] at h1; exact h1.symm
          have hP_gt : ∀ x ∈ P, m < x := fun x hx => by
            cases hL'eq : L' with
            | nil =>
              rw [hL'eq, typicalLeftMin] at hP_eq
              have hlen_p := congrArg List.length hP_eq; simp at hlen_p
              subst hlen_p; cases hx
            | cons b brest =>
              rw [hL'eq, typicalLeftMin] at hP_eq
              have hM'_mem := seqMax_mem (List.cons_ne_nil b brest)
              have hM'_gt : m < seqMax (b :: brest) := hL'_gt _ (hL'eq.symm ▸ hM'_mem)
              have hnot_le : ¬ seqMax (b :: brest) ≤ m := by omega
              simp only [hnot_le, ↓reduceIte] at hP_eq
              have hP_is : P = typicalLeftMax (splitAtFirst (seqMax (b :: brest)) (b :: brest)).1
                  (seqMax (b :: brest)) := List.append_inj_left' hP_eq.symm rfl
              have hsub_len : (splitAtFirst (seqMax (b :: brest)) (b :: brest)).1.length ≤ n := by
                have hlt1 := splitAtFirst_fst_length_lt hM'_mem
                rw [hL'eq] at hL'_len; omega
              have hsub_lt : ∀ y ∈ (splitAtFirst (seqMax (b :: brest)) (b :: brest)).1,
                  y < seqMax (b :: brest) := fun y hy => by
                have hspec := splitAtFirst_spec hM'_mem
                exact lt_of_le_of_ne (le_seqMax_of_mem (by rw [hspec.1]; simp [hy])) (hspec.2 y hy)
              have hsub_mem := (ih.2 _ _ hsub_len hsub_lt).2.2.1 x (hP_is ▸ hx)
              have hx_in_L' : x ∈ L' := by
                rw [hL'eq, (splitAtFirst_spec hM'_mem).1]
                rcases List.mem_append.mp hsub_mem with h2 | h2
                · simp [h2]
                · simp only [List.mem_singleton] at h2; simp [h2]
              exact hL'_gt x hx_in_L'
          intro t ht
          rw [hP_eq] at ht
          generalize heq_u : P ++ [m] ++ [M] = u at ht
          cases ht with
          | dup pre suf x =>
            cases suf with
            | nil =>
              have h1 := congrArg List.reverse heq_u
              simp at h1; omega
            | cons u us =>
              have hdrop := congrArg List.dropLast heq_u
              rw [List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton,
                List.append_nil, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)] at hdrop
              exact htyp' _ (by rw [hP_eq, hdrop]; exact TypicalStep.dup pre (u :: us).dropLast x)
          | mid pre mid suf x y hne_m hb =>
            cases suf with
            | nil =>
              have heq : P ++ [m] ++ [M] = pre ++ [x] ++ mid ++ [y] := by simpa using heq_u
              have hy_eq : y = M := by
                have := congrArg List.reverse heq; simp at this; exact this.1.symm
              have hPm : P ++ [m] = pre ++ [x] ++ mid :=
                List.append_inj_left' (s₁ := P ++ [m]) (t₁ := [M]) (s₂ := pre ++ [x] ++ mid) (t₂ := [y])
                  heq (by simp [hy_eq])
              have hm_in_mid : m ∈ mid := by
                have := congrArg List.reverse hPm
                simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at this
                cases hmr : mid.reverse with
                | nil => exact absurd (List.reverse_eq_nil_iff.mp hmr) hne_m
                | cons hd tl =>
                  rw [hmr] at this
                  simp only [List.cons_append, List.cons.injEq] at this
                  exact List.mem_reverse.mp (hmr ▸ this.1 ▸ List.mem_cons_self)
              have hx_in_P : x ∈ P := by
                have hdrop := congrArg List.dropLast hPm
                rw [List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton,
                  List.append_nil, List.dropLast_append_of_ne_nil hne_m] at hdrop
                rw [hdrop]; simp
              have hx_gt_m : m < x := hP_gt x hx_in_P
              have hm_ge : min x M ≤ m := by rw [← hy_eq]; exact (hb m hm_in_mid).1
              omega
            | cons u us =>
              have hdrop := congrArg List.dropLast heq_u
              rw [List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton,
                List.append_nil, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)] at hdrop
              exact htyp' _ (by
                rw [hP_eq, hdrop]
                exact TypicalStep.mid pre mid (u :: us).dropLast x y hne_m hb)
        refine ⟨hred_all, htyp_all, hmem_all, by simp, fun b hb => ?_⟩
        have hb_le_m : b ≤ m := (le_seqMin_iff (List.cons_ne_nil a rest)).mpr hb
        have hL'_le : ∀ x ∈ L', x ≤ M - 1 := fun x hx => by have := hlt x (hL'_sub x hx); omega
        have hlen_sub := hlen' (M - 1) hL'_le
        change (typicalLeftMin L' m ++ [M]).length ≤ M - b + 1
        simp only [List.length_append, List.length_singleton]
        omega

/-- Joining a typical left-wing `P ++ [m]` and typical right-wing `[M] ++ Q` (or `[M] ++ [m] ++ Q`)
whose interiors lie strictly in `(m, M)` yields a typical sequence. -/
private lemma isTypical_join_mM {m M : ℕ} (hlt : m < M) {P Q : List ℕ}
    (hP : IsTypical (P ++ [m])) (hQ : IsTypical ([M] ++ Q))
    (hP_in : ∀ x ∈ P, m < x ∧ x < M) (hQ_in : ∀ x ∈ Q, m < x ∧ x < M) :
    IsTypical (P ++ [m, M] ++ Q) := by
  intro t ht
  generalize heq : P ++ [m, M] ++ Q = u at ht
  cases ht with
  | dup pre suf x =>
    by_cases h1 : pre.length + 2 ≤ P.length + 1
    · -- Entire `[x, x]` lies in `P ++ [m]`!
      have hlen : (P ++ [m]).length = P.length + 1 := by simp
      have ht1 := congrArg (List.take (P.length + 1)) heq
      have hL : (P ++ [m, M] ++ Q).take (P.length + 1) = P ++ [m] := by
        have hrew : P ++ [m, M] ++ Q = (P ++ [m]) ++ ([M] ++ Q) := by simp [List.append_assoc]
        rw [hrew, List.take_left' hlen]
      have hR' : (pre ++ [x, x] ++ suf).take (P.length + 1) =
          (pre ++ [x, x]) ++ suf.take (P.length + 1 - (pre ++ [x, x]).length) := by
        rw [List.take_append]
        have : (pre ++ [x, x]).take (P.length + 1) = pre ++ [x, x] :=
          List.take_of_length_le (by simp; omega)
        rw [this]
      rw [hL, hR'] at ht1
      exact hP _ (by rw [ht1]; exact TypicalStep.dup pre _ x)
    · by_cases h2 : pre.length = P.length
      · -- `x = m` and `x = M`, contradicting `m < M`!
        have hget1 := congrArg (fun l => l[P.length]?) heq
        have hget2 := congrArg (fun l => l[P.length + 1]?) heq
        simp only [List.append_assoc, List.getElem?_append_right (le_refl _),
          Nat.sub_self, List.getElem?_cons_zero] at hget1
        rw [← h2, List.getElem?_append_right (le_refl _), Nat.sub_self] at hget1
        simp only [List.cons_append, List.getElem?_cons_zero] at hget1
        have hx1 : m = x := Option.some.inj hget1
        have hL2 : (P ++ [m, M] ++ Q)[P.length + 1]? = some M := by
          rw [List.append_assoc, List.getElem?_append_right (by omega)]
          have : P.length + 1 - P.length = 1 := by omega
          rw [this]; rfl
        have hR2 : (pre ++ [x, x] ++ suf)[P.length + 1]? = some x := by
          rw [List.append_assoc, List.getElem?_append_right (by omega)]
          have : P.length + 1 - pre.length = 1 := by omega
          rw [this]; rfl
        rw [hL2, hR2] at hget2
        have hx2 : M = x := Option.some.inj hget2
        omega
      · -- `pre.length ≥ P.length + 1`, so `[x, x]` lies in `[M] ++ Q`!
        have hdrop := congrArg (List.drop (P.length + 1)) heq
        have hL : (P ++ [m, M] ++ Q).drop (P.length + 1) = [M] ++ Q := by
          have hrew : P ++ [m, M] ++ Q = (P ++ [m]) ++ ([M] ++ Q) := by simp [List.append_assoc]
          rw [hrew, List.drop_left' (by simp)]
        have hR : (pre ++ [x, x] ++ suf).drop (P.length + 1) =
            pre.drop (P.length + 1) ++ [x, x] ++ suf := by
          rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.append_assoc]
        rw [hL, hR] at hdrop
        exact hQ _ (by rw [hdrop]; exact TypicalStep.dup (pre.drop (P.length + 1)) suf x)
  | mid pre mid suf x y hne_m hb =>
    have hmid_pos : 0 < mid.length := List.length_pos_of_ne_nil hne_m
    -- Case 1: entire `[x] ++ mid ++ [y]` lies in `P ++ [m]` (`pre.length + 1 + mid.length ≤ P.length`).
    by_cases h1 : pre.length + 1 + mid.length ≤ P.length
    · have ht1 := congrArg (List.take (P.length + 1)) heq
      have hL : (P ++ [m, M] ++ Q).take (P.length + 1) = P ++ [m] := by
        have hrew : P ++ [m, M] ++ Q = (P ++ [m]) ++ ([M] ++ Q) := by simp [List.append_assoc]
        rw [hrew, List.take_left' (by simp)]
      have hR : (pre ++ [x] ++ mid ++ [y] ++ suf).take (P.length + 1) =
          (pre ++ [x] ++ mid ++ [y]) ++ suf.take (P.length + 1 - (pre ++ [x] ++ mid ++ [y]).length) := by
        rw [List.take_append, List.take_of_length_le (by simp; omega)]
      rw [hL, hR] at ht1
      exact hP _ (by rw [ht1]; exact TypicalStep.mid pre mid _ x y hne_m hb)
    -- Case 2: entire `[x] ++ mid ++ [y]` lies in `[M] ++ Q` (`P.length + 1 ≤ pre.length`).
    · by_cases h2 : P.length + 1 ≤ pre.length
      · have hdrop := congrArg (List.drop (P.length + 1)) heq
        have hL : (P ++ [m, M] ++ Q).drop (P.length + 1) = [M] ++ Q := by
          have hrew : P ++ [m, M] ++ Q = (P ++ [m]) ++ ([M] ++ Q) := by simp [List.append_assoc]
          rw [hrew, List.drop_left' (by simp)]
        have hR : (pre ++ [x] ++ mid ++ [y] ++ suf).drop (P.length + 1) =
            pre.drop (P.length + 1) ++ [x] ++ mid ++ [y] ++ suf := by
          have hrew : pre ++ [x] ++ mid ++ [y] ++ suf = pre ++ ([x] ++ mid ++ [y] ++ suf) := by
            simp [List.append_assoc]
          rw [hrew, List.drop_append_of_le_length h2]
          simp [List.append_assoc]
        rw [hL, hR] at hdrop
        exact hQ _ (by rw [hdrop]; exact TypicalStep.mid (pre.drop (P.length + 1)) mid suf x y hne_m hb)
      -- Case 3: straddles the boundary between `P.length` (`m`) and `P.length + 1` (`M`)!
      -- So `pre.length ≤ P.length` and `P.length + 1 ≤ pre.length + 1 + mid.length`.
      · have hpre_le : pre.length ≤ P.length := by omega
        have hy_pos : P.length + 1 ≤ pre.length + 1 + mid.length := by omega
        by_cases hx_at_m : pre.length = P.length
        · -- `x = m`, and `M` is at index `P.length + 1`!
          -- Since `mid.length ≥ 1`, `P.length + 1 = pre.length + 1` is the FIRST element of `mid`,
          -- so `M ∈ mid`, and `y` is at index `P.length + 1 + mid.length ≥ P.length + 2`, so `y ∈ Q`, hence `y < M`!
          have hx_m : x = m := by
            have hg := congrArg (fun l => l[P.length]?) heq
            have hL : (P ++ [m, M] ++ Q)[P.length]? = some m := by
              rw [List.append_assoc, List.getElem?_append_right (le_refl _)]; simp
            have hR : (pre ++ [x] ++ mid ++ [y] ++ suf)[P.length]? = some x := by
              rw [show pre ++ [x] ++ mid ++ [y] ++ suf = pre ++ ([x] ++ mid ++ [y] ++ suf) by simp [List.append_assoc],
                List.getElem?_append_right (by omega), hx_at_m, Nat.sub_self]; simp
            rw [hL, hR] at hg; exact (Option.some.inj hg).symm
          have hM_in_mid : M ∈ mid := by
            have hg := congrArg (fun l => l[P.length + 1]?) heq
            have hL : (P ++ [m, M] ++ Q)[P.length + 1]? = some M := by
              rw [List.append_assoc, List.getElem?_append_right (by omega)]
              have : P.length + 1 - P.length = 1 := by omega
              simp [this]
            have hR : (pre ++ [x] ++ mid ++ [y] ++ suf)[P.length + 1]? = some (mid[0]'hmid_pos) := by
              rw [show pre ++ [x] ++ mid ++ [y] ++ suf = (pre ++ [x]) ++ (mid ++ [y] ++ suf) by simp [List.append_assoc],
                List.getElem?_append_right (by simp; omega)]
              have hsub : P.length + 1 - (pre ++ [x]).length = 0 := by simp; omega
              rw [hsub, List.getElem?_append_left (by simp), List.getElem?_append_left hmid_pos,
                List.getElem?_eq_getElem hmid_pos]
            rw [hL, hR] at hg
            exact Option.some.inj hg ▸ List.getElem_mem hmid_pos
          have hy_in_Q : y ∈ Q := by
            let iy := pre.length + 1 + mid.length
            have hg := congrArg (fun l => l[iy]?) heq
            have hR : (pre ++ [x] ++ mid ++ [y] ++ suf)[iy]? = some y := by
              have hlen_pre : (pre ++ [x] ++ mid).length = iy := by simp [iy]; omega
              rw [show pre ++ [x] ++ mid ++ [y] ++ suf = (pre ++ [x] ++ mid) ++ ([y] ++ suf) by simp [List.append_assoc],
                List.getElem?_append_right (le_of_eq hlen_pre), hlen_pre, Nat.sub_self]; rfl
            have hL : (P ++ [m, M] ++ Q)[iy]? = Q[iy - (P.length + 2)]? := by
              rw [List.getElem?_append_right (by simp [iy]; omega)]; simp
            rw [hL, hR] at hg
            exact List.mem_of_getElem? hg
          have hy_lt_M := (hQ_in y hy_in_Q).2
          have hM_le := (hb M hM_in_mid).2
          omega
        · -- `pre.length < P.length`: `x ∈ P` (so `m < x < M`), and `m` (at index `P.length`) is strictly inside `mid`!
          -- And `y` is at index `≥ P.length + 1`, so `y = M` or `y ∈ Q`; in BOTH cases `y > m`!
          -- Contradicts `min x y ≤ m`!
          have hpre_lt : pre.length < P.length := by omega
          have hx_in_P : x ∈ P := by
            have hg := congrArg (fun l => l[pre.length]?) heq
            have hR : (pre ++ [x] ++ mid ++ [y] ++ suf)[pre.length]? = some x := by
              rw [show pre ++ [x] ++ mid ++ [y] ++ suf = pre ++ ([x] ++ mid ++ [y] ++ suf) by simp [List.append_assoc],
                List.getElem?_append_right (le_refl _)]; simp
            have hL : (P ++ [m, M] ++ Q)[pre.length]? = P[pre.length]? := by
              rw [List.append_assoc, List.getElem?_append_left hpre_lt]
            rw [hL, hR] at hg
            exact List.mem_of_getElem? hg
          have hm_in_mid : m ∈ mid := by
            have hg := congrArg (fun l => l[P.length]?) heq
            have hL : (P ++ [m, M] ++ Q)[P.length]? = some m := by
              rw [List.append_assoc, List.getElem?_append_right (le_refl _)]; simp
            have hidx_lt : P.length - (pre.length + 1) < mid.length := by omega
            have hR : (pre ++ [x] ++ mid ++ [y] ++ suf)[P.length]? =
                some (mid[P.length - (pre.length + 1)]'hidx_lt) := by
              rw [show pre ++ [x] ++ mid ++ [y] ++ suf = (pre ++ [x]) ++ (mid ++ [y] ++ suf) by simp [List.append_assoc],
                List.getElem?_append_right (by simp; omega),
                List.append_assoc, List.getElem?_append_left (by simp; omega)]
              simpa [List.length_append] using List.getElem?_eq_getElem hidx_lt
            rw [hL, hR] at hg
            exact Option.some.inj hg ▸ List.getElem_mem hidx_lt
          have hy_gt_m : m < y := by
            let iy := pre.length + 1 + mid.length
            have hg := congrArg (fun l => l[iy]?) heq
            have hR : (pre ++ [x] ++ mid ++ [y] ++ suf)[iy]? = some y := by
              have hlen_pre : (pre ++ [x] ++ mid).length = iy := by simp [iy]; omega
              rw [show pre ++ [x] ++ mid ++ [y] ++ suf = (pre ++ [x] ++ mid) ++ ([y] ++ suf) by simp [List.append_assoc],
                List.getElem?_append_right (le_of_eq hlen_pre), hlen_pre, Nat.sub_self]; rfl
            by_cases hiy : iy = P.length + 1
            · have hL : (P ++ [m, M] ++ Q)[iy]? = some M := by
                rw [hiy, List.append_assoc, List.getElem?_append_right (by omega)]
                have : P.length + 1 - P.length = 1 := by omega
                simp [this]
              rw [hL, hR] at hg
              have := Option.some.inj hg; omega
            · have hL : (P ++ [m, M] ++ Q)[iy]? = Q[iy - (P.length + 2)]? := by
                rw [List.getElem?_append_right (by simp [iy]; omega)]; simp
              rw [hL, hR] at hg
              exact (hQ_in y (List.mem_of_getElem? hg)).1
          have hx_gt_m := (hP_in x hx_in_P).1
          have hm_ge := (hb m hm_in_mid).1
          omega

/-- Joining a typical left-wing `P ++ [m]`, middle `[M]`, and typical right-wing `[m] ++ Q`
whose interiors lie strictly in `(m, M)` yields a typical sequence. -/
private lemma isTypical_join_mMm {m M : ℕ} (hlt : m < M) {P Q : List ℕ}
    (hP : IsTypical (P ++ [m])) (hQ : IsTypical ([m] ++ Q))
    (hP_in : ∀ x ∈ P, m < x ∧ x < M) (hQ_in : ∀ x ∈ Q, m < x ∧ x < M) :
    IsTypical (P ++ [m, M, m] ++ Q) := by
  -- Notice: `P ++ [m, M]` is typical (by `isTypical_join_mM` with `Q = []`), and `[M, m] ++ Q` is typical!
  have htyp_sing : ∀ v : ℕ, IsTypical [v] := fun v t ht => by
    generalize heq_u : [v] = u at ht
    cases ht with
    | dup pre suf x =>
      have := congrArg List.length heq_u; simp at this; omega
    | mid pre mid suf x y hne _ =>
      have h1 := congrArg List.length heq_u
      have h2 := List.length_pos_of_ne_nil hne; simp at h1; omega
  have hPM : IsTypical (P ++ [m, M]) := by
    simpa using isTypical_join_mM hlt hP (htyp_sing M) hP_in (by simp)
  have hMQ : IsTypical ([M, m] ++ Q) := by
    have h1 := isTypical_join_mM hlt (P := Q.reverse) (Q := [])
      (by simpa using isTypical_reverse hQ) (htyp_sing M)
      (fun x hx => hQ_in x (List.mem_reverse.mp hx)) (by simp)
    simpa [List.append_assoc] using isTypical_reverse h1
  intro t ht
  generalize heq : P ++ [m, M, m] ++ Q = u at ht
  cases ht with
  | dup pre suf x =>
    by_cases h1 : pre.length + 2 ≤ P.length + 2
    · have ht1 := congrArg (List.take (P.length + 2)) heq
      have hL : (P ++ [m, M, m] ++ Q).take (P.length + 2) = P ++ [m, M] := by
        have hrew : P ++ [m, M, m] ++ Q = (P ++ [m, M]) ++ ([m] ++ Q) := by simp [List.append_assoc]
        rw [hrew, List.take_left' (by simp)]
      have hR : (pre ++ [x, x] ++ suf).take (P.length + 2) =
          (pre ++ [x, x]) ++ suf.take (P.length + 2 - (pre ++ [x, x]).length) := by
        rw [List.take_append, List.take_of_length_le (by simp; omega)]
      rw [hL, hR] at ht1
      exact hPM _ (by rw [ht1]; exact TypicalStep.dup pre _ x)
    · have hdrop := congrArg (List.drop (P.length + 1)) heq
      have hL : (P ++ [m, M, m] ++ Q).drop (P.length + 1) = [M, m] ++ Q := by
        have hrew : P ++ [m, M, m] ++ Q = (P ++ [m]) ++ ([M, m] ++ Q) := by simp [List.append_assoc]
        rw [hrew, List.drop_left' (by simp)]
      have hR : (pre ++ [x, x] ++ suf).drop (P.length + 1) =
          pre.drop (P.length + 1) ++ [x, x] ++ suf := by
        rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.append_assoc]
      rw [hL, hR] at hdrop
      exact hMQ _ (by rw [hdrop]; exact TypicalStep.dup (pre.drop (P.length + 1)) suf x)
  | mid pre mid suf x y hne_m hb =>
    have hmid_pos : 0 < mid.length := List.length_pos_of_ne_nil hne_m
    by_cases h1 : pre.length + 1 + mid.length ≤ P.length + 1
    · -- Inside `P ++ [m, M]`.
      have ht1 := congrArg (List.take (P.length + 2)) heq
      have hL : (P ++ [m, M, m] ++ Q).take (P.length + 2) = P ++ [m, M] := by
        have hrew : P ++ [m, M, m] ++ Q = (P ++ [m, M]) ++ ([m] ++ Q) := by simp [List.append_assoc]
        rw [hrew, List.take_left' (by simp)]
      have hR : (pre ++ [x] ++ mid ++ [y] ++ suf).take (P.length + 2) =
          (pre ++ [x] ++ mid ++ [y]) ++ suf.take (P.length + 2 - (pre ++ [x] ++ mid ++ [y]).length) := by
        rw [List.take_append, List.take_of_length_le (by simp; omega)]
      rw [hL, hR] at ht1
      exact hPM _ (by rw [ht1]; exact TypicalStep.mid pre mid _ x y hne_m hb)
    · by_cases h2 : P.length + 1 ≤ pre.length
      · -- Inside `[M, m] ++ Q`.
        have hdrop := congrArg (List.drop (P.length + 1)) heq
        have hL : (P ++ [m, M, m] ++ Q).drop (P.length + 1) = [M, m] ++ Q := by
          have hrew : P ++ [m, M, m] ++ Q = (P ++ [m]) ++ ([M, m] ++ Q) := by simp [List.append_assoc]
          rw [hrew, List.drop_left' (by simp)]
        have hR : (pre ++ [x] ++ mid ++ [y] ++ suf).drop (P.length + 1) =
            pre.drop (P.length + 1) ++ [x] ++ mid ++ [y] ++ suf := by
          have hrew : pre ++ [x] ++ mid ++ [y] ++ suf = pre ++ ([x] ++ mid ++ [y] ++ suf) := by
            simp [List.append_assoc]
          rw [hrew, List.drop_append_of_le_length h2]
          simp [List.append_assoc]
        rw [hL, hR] at hdrop
        exact hMQ _ (by rw [hdrop]; exact TypicalStep.mid (pre.drop (P.length + 1)) mid suf x y hne_m hb)
      · -- `pre.length ≤ P.length` and `P.length + 2 ≤ pre.length + 1 + mid.length`:
        -- Index `P.length + 1` (value `M`) is STRICTLY inside `mid`!
        -- While `x` (index `≤ P.length`) is in `P ++ [m]` (so `x < M`), AND `y` (index `≥ P.length + 2`) is in `[m] ++ Q` (so `y < M`)!
        -- Contradicts `M ≤ max x y`!
        have hM_in_mid : M ∈ mid := by
          have hg := congrArg (fun l => l[P.length + 1]?) heq
          have hL : (P ++ [m, M, m] ++ Q)[P.length + 1]? = some M := by
            rw [List.append_assoc, List.getElem?_append_right (by omega)]
            have : P.length + 1 - P.length = 1 := by omega
            simp [this]
          have hidx_lt : P.length + 1 - (pre.length + 1) < mid.length := by omega
          have hR : (pre ++ [x] ++ mid ++ [y] ++ suf)[P.length + 1]? =
              some (mid[P.length + 1 - (pre.length + 1)]'hidx_lt) := by
            rw [show pre ++ [x] ++ mid ++ [y] ++ suf = (pre ++ [x]) ++ (mid ++ [y] ++ suf) by simp [List.append_assoc],
              List.getElem?_append_right (by simp; omega),
              List.append_assoc, List.getElem?_append_left (by simp; omega)]
            simpa [List.length_append] using List.getElem?_eq_getElem hidx_lt
          rw [hL, hR] at hg
          exact Option.some.inj hg ▸ List.getElem_mem hidx_lt
        have hx_lt_M : x < M := by
          have hg := congrArg (fun l => l[pre.length]?) heq
          have hR : (pre ++ [x] ++ mid ++ [y] ++ suf)[pre.length]? = some x := by
            rw [show pre ++ [x] ++ mid ++ [y] ++ suf = pre ++ ([x] ++ mid ++ [y] ++ suf) by simp [List.append_assoc],
              List.getElem?_append_right (le_refl _)]; simp
          by_cases hpx : pre.length < P.length
          · have hL : (P ++ [m, M, m] ++ Q)[pre.length]? = P[pre.length]? := by
              rw [List.append_assoc, List.getElem?_append_left hpx]
            rw [hL, hR] at hg
            exact (hP_in x (List.mem_of_getElem? hg)).2
          · have hpx_eq : pre.length = P.length := by omega
            have hL : (P ++ [m, M, m] ++ Q)[pre.length]? = some m := by
              rw [hpx_eq, List.append_assoc, List.getElem?_append_right (le_refl _)]; simp
            rw [hL, hR] at hg
            have := Option.some.inj hg; omega
        have hy_lt_M : y < M := by
          let iy := pre.length + 1 + mid.length
          have hg := congrArg (fun l => l[iy]?) heq
          have hR : (pre ++ [x] ++ mid ++ [y] ++ suf)[iy]? = some y := by
            have hlen_pre : (pre ++ [x] ++ mid).length = iy := by simp [iy]; omega
            rw [show pre ++ [x] ++ mid ++ [y] ++ suf = (pre ++ [x] ++ mid) ++ ([y] ++ suf) by simp [List.append_assoc],
              List.getElem?_append_right (le_of_eq hlen_pre), hlen_pre, Nat.sub_self]; rfl
          by_cases hiy : iy = P.length + 2
          · have hL : (P ++ [m, M, m] ++ Q)[iy]? = some m := by
              rw [hiy, List.append_assoc, List.getElem?_append_right (by omega)]
              have : P.length + 2 - P.length = 2 := by omega
              simp [this]
            rw [hL, hR] at hg
            have := Option.some.inj hg; omega
          · have hL : (P ++ [m, M, m] ++ Q)[iy]? = Q[iy - (P.length + 3)]? := by
              rw [List.getElem?_append_right (by simp [iy]; omega)]; simp
            rw [hL, hR] at hg
            exact (hQ_in y (List.mem_of_getElem? hg)).2
        have hM_le := (hb M hM_in_mid).2
        omega

/-- Core correctness of `typicalSeq` (`[BK96, §3, Lemmas 3.2–3.3]`): `a` reduces to `typicalSeq a`,
`typicalSeq a` is typical, its entries are a subset of `a`'s entries, and its length is at most
`2 * (seqMax a - seqMin a) + 1`. -/
theorem typicalSeq_spec (a : List ℕ) :
    TypicalReduces a (typicalSeq a) ∧
    IsTypical (typicalSeq a) ∧
    (∀ x ∈ typicalSeq a, x ∈ a) ∧
    (typicalSeq a).length ≤ 2 * (seqMax a - seqMin a) + 1 := by
  cases a with
  | nil =>
    refine ⟨.refl _, ?_, by simp [typicalSeq], by simp [typicalSeq]⟩
    intro t ht
    simp only [typicalSeq] at ht
    generalize heq_u : ([] : List ℕ) = u at ht
    cases ht with
    | dup pre suf x =>
      have := congrArg List.length heq_u; simp at this
    | mid pre mid suf x y hne _ =>
      have := congrArg List.length heq_u; simp at this
  | cons hd tl =>
    set s := hd :: tl
    set m := seqMin s
    set M := seqMax s
    have hs_ne : s ≠ [] := List.cons_ne_nil hd tl
    have hm_mem : m ∈ s := seqMin_mem hs_ne
    have hM_mem : M ∈ s := seqMax_mem hs_ne
    have hall : ∀ x ∈ s, m ≤ x ∧ x ≤ M := fun x hx => ⟨seqMin_le_of_mem hx, le_seqMax_of_mem hx⟩
    rw [typicalSeq]
    dsimp only
    change TypicalReduces s (if m = M then [m] else _) ∧
      IsTypical (if m = M then [m] else _) ∧
      (∀ x ∈ (if m = M then [m] else _), x ∈ s) ∧
      (if m = M then [m] else _).length ≤ 2 * (M - m) + 1
    by_cases hmM : m = M
    · simp only [hmM, ↓reduceIte]
      have hconst : ∀ u : List ℕ, u ≠ [] → (∀ x ∈ u, x = M) → TypicalReduces u [M] := by
        intro u hu hall'
        induction u with
        | nil => exact absurd rfl hu
        | cons x xs ihu =>
          have hx : x = M := hall' x List.mem_cons_self
          subst hx
          cases xs with
          | nil => exact .refl _
          | cons y ys =>
            exact typicalReduces_trans
              (typicalReduces_append_left [M] (ihu (List.cons_ne_nil y ys)
                (fun z hz => hall' z (List.mem_cons_of_mem _ hz))))
              (.step (TypicalStep.dup [] [] M) (.refl _))
      refine ⟨hconst s hs_ne (fun x hx => by have := hall x hx; omega), ?_,
        fun x hx => by simp at hx; subst hx; exact hM_mem, by simp⟩
      intro t ht
      generalize heq_u : [M] = u at ht
      cases ht with
      | dup pre suf x =>
        have := congrArg List.length heq_u; simp at this; omega
      | mid pre mid suf x y hne _ =>
        have h1 := congrArg List.length heq_u
        have h2 := List.length_pos_of_ne_nil hne; simp at h1; omega
    · simp only [hmM, ↓reduceIte]
      have hlt : m < M := lt_of_le_of_ne (seqMin_le_seqMax s) hmM
      obtain ⟨hs_fm, hLm_not⟩ := splitAtFirst_spec hm_mem
      obtain ⟨hs_lm, hRm_not⟩ := splitAtLast_spec hm_mem
      obtain ⟨hs_fM, hLM_not⟩ := splitAtFirst_spec hM_mem
      obtain ⟨hs_lM, hRM_not⟩ := splitAtLast_spec hM_mem
      set Lm := (splitAtFirst m s).1
      set Rm := (splitAtLast m s).2
      set LM := (splitAtFirst M s).1
      set RM := (splitAtLast M s).2
      -- Helper: splitting `s` at two indices `i < j` gives `s = pref ++ [s[i]] ++ mid ++ [s[j]] ++ suf`.
      have hLm_gt : ∀ x ∈ Lm, m < x := fun x hx =>
        lt_of_le_of_ne (hall x (by rw [hs_fm]; simp [Lm, hx])).1 (Ne.symm (hLm_not x hx))
      have hLM_lt : ∀ x ∈ LM, x < M := fun x hx =>
        lt_of_le_of_ne (hall x (by rw [hs_fM]; simp [LM, hx])).2 (hLM_not x hx)
      have hRm_gt : ∀ x ∈ Rm, m < x := fun x hx =>
        lt_of_le_of_ne (hall x (by rw [hs_lm]; simp [Rm, hx])).1 (Ne.symm (hRm_not x hx))
      have hRM_lt : ∀ x ∈ RM, x < M := fun x hx =>
        lt_of_le_of_ne (hall x (by rw [hs_lM]; simp [RM, hx])).2 (hRM_not x hx)
      -- Obtain specs for the 4 wings!
      obtain ⟨hred_Lm, htyp_Lm, hmem_Lm, hlast_Lm, hlen_Lm⟩ :=
        (typicalLeft_spec Lm.length).1 Lm m le_rfl hLm_gt
      obtain ⟨hred_LM, htyp_LM, hmem_LM, hlast_LM, hlen_LM⟩ :=
        (typicalLeft_spec LM.length).2 LM M le_rfl hLM_lt
      obtain ⟨hred_Rm_r, htyp_Rm_r, hmem_Rm_r, hlast_Rm_r, hlen_Rm_r⟩ :=
        (typicalLeft_spec Rm.reverse.length).1 Rm.reverse m le_rfl
          (fun x hx => hRm_gt x (List.mem_reverse.mp hx))
      obtain ⟨hred_RM_r, htyp_RM_r, hmem_RM_r, hlast_RM_r, hlen_RM_r⟩ :=
        (typicalLeft_spec RM.reverse.length).2 RM.reverse M le_rfl
          (fun x hx => hRM_lt x (List.mem_reverse.mp hx))
      -- Helper: drop last element of a left wing (leaving elements strictly in `(m, M)`!).
      have hdrop_last : ∀ (u : List ℕ) (v : ℕ), u.getLast? = some v → ∃ P, u = P ++ [v] := by
        intro u v hl
        have hne : u ≠ [] := by intro h; rw [h] at hl; simp at hl
        refine ⟨u.dropLast, ?_⟩
        have h1 := List.dropLast_append_getLast hne
        have hg : u.getLast hne = v := by rw [List.getLast?_eq_some_getLast hne] at hl; exact Option.some.inj hl
        rw [hg] at h1; exact h1.symm
      -- Helper: collapse any `[x] ++ mid ++ [y]` where `x, y ∈ {m, M}`!
      have hcollapse : ∀ pre mid suf x y, (x = m ∨ x = M) → (y = m ∨ y = M) → x ≠ y →
          (∀ z ∈ mid, m ≤ z ∧ z ≤ M) →
          TypicalReduces (pre ++ [x] ++ mid ++ [y] ++ suf) (pre ++ [x, y] ++ suf) := by
        intro pre mid suf x y hx hy hne hmid
        by_cases hm0 : mid = []
        · simp [hm0]; exact .refl _
        · exact .step (TypicalStep.mid pre mid suf x y hm0 fun z hz => by
            have := hmid z hz
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega) (.refl _)
      -- Helper: decompose `s` when `p₁ = first_a`, `p₂ = last_b` with `p₁ < p₂` (i.e. `L₁.length + R₂.length + 2 ≤ s.length`).
      have hsplit2 : ∀ {a b : ℕ} {L₁ R₁ L₂ R₂ : List ℕ},
          s = L₁ ++ [a] ++ R₁ → s = L₂ ++ [b] ++ R₂ →
          L₁.length + R₂.length + 2 ≤ s.length →
          ∃ mid, s = L₁ ++ [a] ++ mid ++ [b] ++ R₂ ∧ ∀ z ∈ mid, z ∈ s := by
        intro a b L₁ R₁ L₂ R₂ hs1 hs2 hlen
        have h1 : L₁.length + 1 ≤ L₂.length := by
          have hlen2 := congrArg List.length hs2; simp at hlen2; omega
        let mid := L₂.drop (L₁.length + 1)
        have hL2_take : L₂.take (L₁.length + 1) = L₁ ++ [a] := by
          have ht := congrArg (List.take (L₁.length + 1)) (hs1.symm.trans hs2)
          rw [List.take_left' (by simp), List.append_assoc,
            List.take_append_of_le_length h1] at ht
          exact ht.symm
        have hL2_eq : L₂ = L₁ ++ [a] ++ mid := by
          rw [← hL2_take]; exact (List.take_append_drop (L₁.length + 1) L₂).symm
        refine ⟨mid, by rw [hs2, hL2_eq], fun z hz => by
          rw [hs2, hL2_eq]; simp [hz]⟩
      -- Note `Lm.length ≠ LM.length` and `Rm.length ≠ RM.length` (since `m ≠ M`).
      have hL_ne : Lm.length ≠ LM.length := by
        intro heq
        have hg := congrArg (fun l => l[Lm.length]?) (hs_fm.symm.trans hs_fM)
        rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self,
          List.singleton_append, List.getElem?_cons_zero, List.append_assoc, heq,
          List.getElem?_append_right (le_refl _), Nat.sub_self,
          List.singleton_append, List.getElem?_cons_zero] at hg
        exact hmM (Option.some.inj hg)
      have hR_ne : Rm.length ≠ RM.length := by
        intro heq
        have h1 := congrArg List.length hs_lm
        have h2 := congrArg List.length hs_lM
        simp only [List.length_append, List.length_singleton] at h1 h2
        have hLeq : (splitAtLast m s).1.length = (splitAtLast M s).1.length := by omega
        have hg := congrArg (fun l => l[(splitAtLast m s).1.length]?) (hs_lm.symm.trans hs_lM)
        rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self,
          List.singleton_append, List.getElem?_cons_zero, List.append_assoc, hLeq,
          List.getElem?_append_right (le_refl _), Nat.sub_self,
          List.singleton_append, List.getElem?_cons_zero] at hg
        exact hmM (Option.some.inj hg)
      -- Split into the 4 cases!
      by_cases hLcmp : Lm.length < LM.length
      · -- First `m` is before first `M`, so `∀ x ∈ Lm, x < M`!
        have hLm_ltM : ∀ x ∈ Lm, x < M := fun x hx => by
          have hmem : x ∈ LM := by
            have ht := congrArg (List.take Lm.length) (hs_fm.symm.trans hs_fM)
            rw [List.append_assoc, List.take_left' rfl, List.append_assoc,
              List.take_append_of_le_length (le_of_lt hLcmp)] at ht
            rw [ht] at hx
            exact List.mem_of_mem_take hx
          exact hLM_lt x hmem
        simp only [hLcmp, ↓reduceIte]
        by_cases hRcmp : RM.length < Rm.length
        · -- Case 1: `m` first, `M` last -> `typicalLeftMin Lm m ++ typicalRightMax M RM`
          simp only [hRcmp, ↓reduceIte]
          have hRM_gtm : ∀ x ∈ RM, m < x := fun x hx => by
            have h1 := congrArg List.length hs_lm
            have h2 := congrArg List.length hs_lM
            simp only [List.length_append, List.length_singleton] at h1 h2
            have hmem : x ∈ Rm := by
              have hd := congrArg (List.drop (s.length - RM.length)) (hs_lm.symm.trans hs_lM)
              have hdrop_R : ((splitAtLast M s).1 ++ [M] ++ RM).drop (s.length - RM.length) = RM := by
                rw [List.drop_left' (by simp; omega)]
              have hdrop_L : ((splitAtLast m s).1 ++ [m] ++ Rm).drop (s.length - RM.length) =
                  Rm.drop (Rm.length - RM.length) := by
                rw [List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append]
                congr 1; simp; omega
              rw [hdrop_L, hdrop_R] at hd
              rw [← hd] at hx
              exact List.mem_of_mem_drop hx
            exact hRm_gt x hmem
          have hlen2 : Lm.length + RM.length + 2 ≤ s.length := by
            have h1 := congrArg List.length hs_fM
            have h2 := congrArg List.length hs_lM
            simp only [List.length_append, List.length_singleton] at h1 h2
            -- `first_M ≤ last_M`, so `LM.length + RM.length + 1 ≤ s.length`!
            have hfirst_le_last : LM.length + RM.length + 1 ≤ s.length := by
              have hM_in : M ∈ (splitAtLast M s).1 ++ [M] := by simp
              -- `LM` has no `M`, so `LM.length ≤ (splitAtLast M s).1.length`!
              by_contra hgt'
              push_neg at hgt'
              have hlt' : (splitAtLast M s).1.length < LM.length := by omega
              have hM_in_LM : M ∈ LM := by
                have hg := congrArg (fun l => l[(splitAtLast M s).1.length]?) (hs_lM.symm.trans hs_fM)
                rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self,
                  List.singleton_append, List.getElem?_cons_zero, List.append_assoc, List.getElem?_append_left hlt'] at hg
                exact List.mem_of_getElem? hg.symm
              exact hLM_not M hM_in_LM rfl
            change Lm.length + RM.length + 2 ≤ s.length
            omega
          obtain ⟨mid, hmid_eq, hmid_sub⟩ := hsplit2 hs_fm hs_lM hlen2
          have hred_all : TypicalReduces s (typicalLeftMin Lm m ++ typicalRightMax M RM) := by
            have h1 : TypicalReduces s ((Lm ++ [m]) ++ ([M] ++ RM)) := by
              rw [hmid_eq]
              simpa [List.append_assoc] using hcollapse Lm mid RM m M (Or.inl rfl) (Or.inr rfl) hmM
                (fun z hz => hall z (hmid_sub z hz))
            have h2 : TypicalReduces ([M] ++ RM) (typicalRightMax M RM) := by
              have := typicalReduces_reverse hred_RM_r
              simpa [typicalRightMax] using this
            exact typicalReduces_trans h1
              (typicalReduces_trans (typicalReduces_append_right _ hred_Lm)
                (typicalReduces_append_left _ h2))
          obtain ⟨P, hP_eq⟩ := hdrop_last _ _ hlast_Lm
          obtain ⟨Qr, hQr_eq⟩ := hdrop_last _ _ hlast_RM_r
          have hRM_eq : typicalRightMax M RM = [M] ++ Qr.reverse := by
            simp [typicalRightMax, hQr_eq]
          have hP_in : ∀ x ∈ P, m < x ∧ x < M := fun x hx => by
            have hx_in_Lm : x ∈ Lm := by
              cases hLm_e : Lm with
              | nil =>
                rw [hLm_e, typicalLeftMin] at hP_eq
                have hlen_p := congrArg List.length hP_eq; simp at hlen_p
                subst hlen_p; cases hx
              | cons b brest =>
                rw [hLm_e, typicalLeftMin] at hP_eq
                have hnot : ¬ seqMax (b :: brest) ≤ m := by
                  have := hLm_gt _ (by rw [hLm_e]; exact seqMax_mem (List.cons_ne_nil b brest)); omega
                simp only [hnot, ↓reduceIte] at hP_eq
                have hP_is := List.append_inj_left' hP_eq.symm rfl
                have hM' := seqMax_mem (List.cons_ne_nil b brest)
                have hsub := (typicalLeft_spec _).2 (splitAtFirst (seqMax (b :: brest)) (b :: brest)).1
                  (seqMax (b :: brest)) le_rfl (fun y hy => by
                    have hsp := splitAtFirst_spec hM'
                    exact lt_of_le_of_ne (le_seqMax_of_mem (by rw [hsp.1]; simp [hy])) (hsp.2 y hy))
                have hx1 := hsub.2.2.1 x (hP_is ▸ hx)
                rw [(splitAtFirst_spec hM').1]
                rcases List.mem_append.mp hx1 with h2 | h2
                · simp [h2]
                · simp only [List.mem_singleton] at h2; simp [h2]
            exact ⟨hLm_gt x hx_in_Lm, hLm_ltM x hx_in_Lm⟩
          have hQ_in : ∀ x ∈ Qr.reverse, m < x ∧ x < M := fun x hx => by
            have hx' : x ∈ Qr := List.mem_reverse.mp hx
            have hx_in_RM : x ∈ RM.reverse := by
              cases hRMe : RM.reverse with
              | nil =>
                rw [hRMe, typicalLeftMax] at hQr_eq
                have hlen_q := congrArg List.length hQr_eq; simp at hlen_q
                subst hlen_q; cases hx'
              | cons b brest =>
                rw [hRMe, typicalLeftMax] at hQr_eq
                have hnot : ¬ M ≤ seqMin (b :: brest) := by
                  have := hRM_lt _ (List.mem_reverse.mp (by rw [hRMe]; exact seqMin_mem (List.cons_ne_nil b brest))); omega
                simp only [hnot, ↓reduceIte] at hQr_eq
                have hQ_is := List.append_inj_left' hQr_eq.symm rfl
                have hm' := seqMin_mem (List.cons_ne_nil b brest)
                have hsub := (typicalLeft_spec _).1 (splitAtFirst (seqMin (b :: brest)) (b :: brest)).1
                  (seqMin (b :: brest)) le_rfl (fun y hy => by
                    have hsp := splitAtFirst_spec hm'
                    exact lt_of_le_of_ne (seqMin_le_of_mem (by rw [hsp.1]; simp [hy])) (Ne.symm (hsp.2 y hy)))
                have hx1 := hsub.2.2.1 x (hQ_is ▸ hx')
                rw [(splitAtFirst_spec hm').1]
                rcases List.mem_append.mp hx1 with h2 | h2
                · simp [h2]
                · simp only [List.mem_singleton] at h2; simp [h2]
            exact ⟨hRM_gtm x (List.mem_reverse.mp hx_in_RM), hRM_lt x (List.mem_reverse.mp hx_in_RM)⟩
          have htyp_all : IsTypical (typicalLeftMin Lm m ++ typicalRightMax M RM) := by
            rw [hP_eq, hRM_eq]
            simpa [List.append_assoc] using isTypical_join_mM hlt (hP_eq ▸ htyp_Lm)
              (hRM_eq ▸ isTypical_reverse htyp_RM_r) hP_in hQ_in
          have hmem_all : ∀ x ∈ typicalLeftMin Lm m ++ typicalRightMax M RM, x ∈ s := fun x hx => by
            rcases List.mem_append.mp hx with hx | hx
            · rcases List.mem_append.mp (hmem_Lm x hx) with h1 | h1
              · rw [hs_fm]; simp [Lm, h1]
              · simp only [List.mem_singleton] at h1; exact h1 ▸ hm_mem
            · rcases List.mem_append.mp (hmem_RM_r x (List.mem_reverse.mp hx)) with h1 | h1
              · rw [hs_lM]; simp [RM, List.mem_reverse.mp h1]
              · simp only [List.mem_singleton] at h1; exact h1 ▸ hM_mem
          have hlen_all : (typicalLeftMin Lm m ++ typicalRightMax M RM).length ≤ 2 * (M - m) + 1 := by
            have h1 := hlen_Lm (M - 1) (fun x hx => by have := hLm_ltM x hx; omega)
            have h2 := hlen_RM_r (m + 1) (fun x hx => by have := hRM_gtm x (List.mem_reverse.mp hx); omega)
            simp only [List.length_append, typicalRightMax, List.length_reverse]
            omega
          exact ⟨hred_all, htyp_all, hmem_all, hlen_all⟩
        · -- Case 3: `m` first, `m` last -> `typicalLeftMin Lm m ++ [M] ++ typicalRightMin m Rm`
          simp only [hRcmp, ↓reduceIte]
          have hRm_ltM : ∀ x ∈ Rm, x < M := fun x hx => by
            have h1 := congrArg List.length hs_lm
            have h2 := congrArg List.length hs_lM
            simp only [List.length_append, List.length_singleton] at h1 h2
            have hlt' : Rm.length < RM.length := lt_of_le_of_ne (not_lt.mp hRcmp) hR_ne
            have hmem : x ∈ RM := by
              have hd := congrArg (List.drop (s.length - Rm.length)) (hs_lM.symm.trans hs_lm)
              have hdrop_R : ((splitAtLast m s).1 ++ [m] ++ Rm).drop (s.length - Rm.length) = Rm := by
                rw [List.drop_left' (by simp; omega)]
              have hdrop_L : ((splitAtLast M s).1 ++ [M] ++ RM).drop (s.length - Rm.length) =
                  RM.drop (RM.length - Rm.length) := by
                rw [List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append]
                congr 1; simp; omega
              rw [hdrop_L, hdrop_R] at hd
              rw [← hd] at hx
              exact List.mem_of_mem_drop hx
            exact hRM_lt x hmem
          have hlen_mM : Lm.length + (splitAtLast M s).2.length + 2 ≤ s.length := by
            -- Actually split at `first_m` (`Lm`), `first_M` (`LM`), and `last_m` (`Rm`)!
            have h1 := congrArg List.length hs_fM
            have h2 := congrArg List.length hs_lM
            simp only [List.length_append, List.length_singleton] at h1 h2
            have hfirst_le_last : LM.length + RM.length + 1 ≤ s.length := by
              by_contra hgt'; push_neg at hgt'
              have hlt' : (splitAtLast M s).1.length < LM.length := by omega
              have hM_in_LM : M ∈ LM := by
                have hg := congrArg (fun l => l[(splitAtLast M s).1.length]?) (hs_lM.symm.trans hs_fM)
                rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self,
                  List.singleton_append, List.getElem?_cons_zero, List.append_assoc, List.getElem?_append_left hlt'] at hg
                exact List.mem_of_getElem? hg.symm
              exact hLM_not M hM_in_LM rfl
            change Lm.length + RM.length + 2 ≤ s.length
            omega
          have hRm_lt_RM : Rm.length < RM.length := lt_of_le_of_ne (not_lt.mp hRcmp) hR_ne
          obtain ⟨mid1, hmid1_eq, hmid1_sub⟩ := hsplit2 hs_fm hs_lM hlen_mM
          -- Since `Rm.length < RM.length`, `m` appears in `RM`, and `last_m` is inside `RM`!
          have hsplit_RM : ∃ mid2, RM = mid2 ++ [m] ++ Rm ∧ ∀ z ∈ mid2, z ∈ s := by
            have h1 := congrArg List.length hs_lm
            have h2 := congrArg List.length hs_lM
            simp only [List.length_append, List.length_singleton] at h1 h2
            have hd := congrArg (List.drop ((splitAtLast M s).1.length + 1)) (hs_lM.symm.trans hs_lm)
            rw [List.drop_left' (by simp), List.append_assoc,
              List.drop_append_of_le_length (by omega)] at hd
            refine ⟨(splitAtLast m s).1.drop ((splitAtLast M s).1.length + 1),
              by simpa [List.append_assoc] using hd, fun z hz => by
                rw [hs_lm]; simp [List.mem_of_mem_drop hz]⟩
          obtain ⟨mid2, hmid2_eq, hmid2_sub⟩ := hsplit_RM
          have hs3 : s = Lm ++ [m] ++ mid1 ++ [M] ++ mid2 ++ [m] ++ Rm := by
            rw [hmid1_eq, hmid2_eq]; simp [List.append_assoc]
          have hred_all : TypicalReduces s (typicalLeftMin Lm m ++ [M] ++ typicalRightMin m Rm) := by
            have h1 : TypicalReduces s (Lm ++ [m, M] ++ mid2 ++ [m] ++ Rm) := by
              rw [hs3]
              simpa [List.append_assoc] using hcollapse Lm mid1 (mid2 ++ [m] ++ Rm) m M
                (Or.inl rfl) (Or.inr rfl) hmM (fun z hz => hall z (hmid1_sub z hz))
            have h2 : TypicalReduces (Lm ++ [m, M] ++ mid2 ++ [m] ++ Rm)
                ((Lm ++ [m]) ++ ([M] ++ ([m] ++ Rm))) := by
              simpa [List.append_assoc] using hcollapse (Lm ++ [m]) mid2 Rm M m
                (Or.inr rfl) (Or.inl rfl) (Ne.symm hmM) (fun z hz => hall z (hmid2_sub z hz))
            have h3 : TypicalReduces ([m] ++ Rm) (typicalRightMin m Rm) := by
              simpa [typicalRightMin] using typicalReduces_reverse hred_Rm_r
            have h4 : TypicalReduces ((Lm ++ [m]) ++ ([M] ++ ([m] ++ Rm)))
                (typicalLeftMin Lm m ++ ([M] ++ typicalRightMin m Rm)) :=
              typicalReduces_trans (typicalReduces_append_right ([M] ++ ([m] ++ Rm)) hred_Lm)
                (typicalReduces_append_left (typicalLeftMin Lm m) (typicalReduces_append_left [M] h3))
            exact typicalReduces_trans (typicalReduces_trans h1 h2)
              (by simpa [List.append_assoc] using h4)
          obtain ⟨P, hP_eq⟩ := hdrop_last _ _ hlast_Lm
          obtain ⟨Qr, hQr_eq⟩ := hdrop_last _ _ hlast_Rm_r
          have hRm_eq : typicalRightMin m Rm = [m] ++ Qr.reverse := by
            simp [typicalRightMin, hQr_eq]
          have hP_in : ∀ x ∈ P, m < x ∧ x < M := fun x hx => by
            have hx_in_Lm : x ∈ Lm := by
              cases hLm_e : Lm with
              | nil =>
                rw [hLm_e, typicalLeftMin] at hP_eq
                have hlen_p := congrArg List.length hP_eq; simp at hlen_p
                subst hlen_p; cases hx
              | cons b brest =>
                rw [hLm_e, typicalLeftMin] at hP_eq
                have hnot : ¬ seqMax (b :: brest) ≤ m := by
                  have := hLm_gt _ (by rw [hLm_e]; exact seqMax_mem (List.cons_ne_nil b brest)); omega
                simp only [hnot, ↓reduceIte] at hP_eq
                have hP_is := List.append_inj_left' hP_eq.symm rfl
                have hM' := seqMax_mem (List.cons_ne_nil b brest)
                have hsub := (typicalLeft_spec _).2 (splitAtFirst (seqMax (b :: brest)) (b :: brest)).1
                  (seqMax (b :: brest)) le_rfl (fun y hy => by
                    have hsp := splitAtFirst_spec hM'
                    exact lt_of_le_of_ne (le_seqMax_of_mem (by rw [hsp.1]; simp [hy])) (hsp.2 y hy))
                have hx1 := hsub.2.2.1 x (hP_is ▸ hx)
                rw [(splitAtFirst_spec hM').1]
                rcases List.mem_append.mp hx1 with h2 | h2
                · simp [h2]
                · simp only [List.mem_singleton] at h2; simp [h2]
            exact ⟨hLm_gt x hx_in_Lm, hLm_ltM x hx_in_Lm⟩
          have hQ_in : ∀ x ∈ Qr.reverse, m < x ∧ x < M := fun x hx => by
            have hx' : x ∈ Qr := List.mem_reverse.mp hx
            have hx_in_Rm : x ∈ Rm.reverse := by
              cases hRme : Rm.reverse with
              | nil =>
                rw [hRme, typicalLeftMin] at hQr_eq
                have hlen_q := congrArg List.length hQr_eq; simp at hlen_q
                subst hlen_q; cases hx'
              | cons b brest =>
                rw [hRme, typicalLeftMin] at hQr_eq
                have hnot : ¬ seqMax (b :: brest) ≤ m := by
                  have := hRm_gt _ (List.mem_reverse.mp (by rw [hRme]; exact seqMax_mem (List.cons_ne_nil b brest))); omega
                simp only [hnot, ↓reduceIte] at hQr_eq
                have hQ_is := List.append_inj_left' hQr_eq.symm rfl
                have hM' := seqMax_mem (List.cons_ne_nil b brest)
                have hsub := (typicalLeft_spec _).2 (splitAtFirst (seqMax (b :: brest)) (b :: brest)).1
                  (seqMax (b :: brest)) le_rfl (fun y hy => by
                    have hsp := splitAtFirst_spec hM'
                    exact lt_of_le_of_ne (le_seqMax_of_mem (by rw [hsp.1]; simp [hy])) (hsp.2 y hy))
                have hx1 := hsub.2.2.1 x (hQ_is ▸ hx')
                rw [(splitAtFirst_spec hM').1]
                rcases List.mem_append.mp hx1 with h2 | h2
                · simp [h2]
                · simp only [List.mem_singleton] at h2; simp [h2]
            exact ⟨hRm_gt x (List.mem_reverse.mp hx_in_Rm), hRm_ltM x (List.mem_reverse.mp hx_in_Rm)⟩
          have htyp_all : IsTypical (typicalLeftMin Lm m ++ [M] ++ typicalRightMin m Rm) := by
            rw [hP_eq, hRm_eq]
            simpa [List.append_assoc] using isTypical_join_mMm hlt (hP_eq ▸ htyp_Lm)
              (hRm_eq ▸ isTypical_reverse htyp_Rm_r) hP_in hQ_in
          have hmem_all : ∀ x ∈ typicalLeftMin Lm m ++ [M] ++ typicalRightMin m Rm, x ∈ s := fun x hx => by
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with (hx | rfl) | hx
            · rcases List.mem_append.mp (hmem_Lm x hx) with h1 | h1
              · rw [hs_fm]; simp [Lm, h1]
              · simp only [List.mem_singleton] at h1; exact h1 ▸ hm_mem
            · exact hM_mem
            · rcases List.mem_append.mp (hmem_Rm_r x (List.mem_reverse.mp hx)) with h1 | h1
              · rw [hs_lm]; simp [Rm, List.mem_reverse.mp h1]
              · simp only [List.mem_singleton] at h1; exact h1 ▸ hm_mem
          have hlen_all : (typicalLeftMin Lm m ++ [M] ++ typicalRightMin m Rm).length ≤ 2 * (M - m) + 1 := by
            have h1 := hlen_Lm (M - 1) (fun x hx => by have := hLm_ltM x hx; omega)
            have h2 := hlen_Rm_r (M - 1) (fun x hx => by have := hRm_ltM x (List.mem_reverse.mp hx); omega)
            simp only [List.length_append, List.length_singleton, typicalRightMin, List.length_reverse]
            omega
          exact ⟨hred_all, htyp_all, hmem_all, hlen_all⟩
      · -- First `M` is before first `m`: `LM.length < Lm.length`, so `∀ x ∈ LM, m < x`!
        have hLM_lt_Lm : LM.length < Lm.length := lt_of_le_of_ne (not_lt.mp hLcmp) hL_ne.symm
        have hLM_gtm : ∀ x ∈ LM, m < x := fun x hx => by
          have hmem : x ∈ Lm := by
            have ht := congrArg (List.take LM.length) (hs_fM.symm.trans hs_fm)
            rw [List.append_assoc, List.take_left' rfl, List.append_assoc,
              List.take_append_of_le_length (le_of_lt hLM_lt_Lm)] at ht
            rw [ht] at hx
            exact List.mem_of_mem_take hx
          exact hLm_gt x hmem
        simp only [hLcmp, ↓reduceIte]
        by_cases hRcmp : Rm.length < RM.length
        · -- Case 2: `M` first, `m` last -> `typicalLeftMax LM M ++ typicalRightMin m Rm`
          simp only [hRcmp, ↓reduceIte]
          have hRm_ltM : ∀ x ∈ Rm, x < M := fun x hx => by
            have h1 := congrArg List.length hs_lm
            have h2 := congrArg List.length hs_lM
            simp only [List.length_append, List.length_singleton] at h1 h2
            have hmem : x ∈ RM := by
              have hd := congrArg (List.drop (s.length - Rm.length)) (hs_lM.symm.trans hs_lm)
              have hdrop_R : ((splitAtLast m s).1 ++ [m] ++ Rm).drop (s.length - Rm.length) = Rm := by
                rw [List.drop_left' (by simp; omega)]
              have hdrop_L : ((splitAtLast M s).1 ++ [M] ++ RM).drop (s.length - Rm.length) =
                  RM.drop (RM.length - Rm.length) := by
                rw [List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append]
                congr 1; simp; omega
              rw [hdrop_L, hdrop_R] at hd
              rw [← hd] at hx
              exact List.mem_of_mem_drop hx
            exact hRM_lt x hmem
          have hlen2 : LM.length + Rm.length + 2 ≤ s.length := by
            have h1 := congrArg List.length hs_fm
            have h2 := congrArg List.length hs_lm
            simp only [List.length_append, List.length_singleton] at h1 h2
            have hfirst_le_last : Lm.length + Rm.length + 1 ≤ s.length := by
              by_contra hgt'; push_neg at hgt'
              have hlt' : (splitAtLast m s).1.length < Lm.length := by omega
              have hm_in_Lm : m ∈ Lm := by
                have hg := congrArg (fun l => l[(splitAtLast m s).1.length]?) (hs_lm.symm.trans hs_fm)
                rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self,
                  List.singleton_append, List.getElem?_cons_zero, List.append_assoc, List.getElem?_append_left hlt'] at hg
                exact List.mem_of_getElem? hg.symm
              exact hLm_not m hm_in_Lm rfl
            omega
          obtain ⟨mid, hmid_eq, hmid_sub⟩ := hsplit2 hs_fM hs_lm hlen2
          have hred_all : TypicalReduces s (typicalLeftMax LM M ++ typicalRightMin m Rm) := by
            have h1 : TypicalReduces s ((LM ++ [M]) ++ ([m] ++ Rm)) := by
              rw [hmid_eq]
              simpa [List.append_assoc] using hcollapse LM mid Rm M m (Or.inr rfl) (Or.inl rfl)
                (Ne.symm hmM) (fun z hz => hall z (hmid_sub z hz))
            have h2 : TypicalReduces ([m] ++ Rm) (typicalRightMin m Rm) := by
              simpa [typicalRightMin] using typicalReduces_reverse hred_Rm_r
            exact typicalReduces_trans h1
              (typicalReduces_trans (typicalReduces_append_right _ hred_LM)
                (typicalReduces_append_left _ h2))
          obtain ⟨P, hP_eq⟩ := hdrop_last _ _ hlast_LM
          obtain ⟨Qr, hQr_eq⟩ := hdrop_last _ _ hlast_Rm_r
          have hRm_eq : typicalRightMin m Rm = [m] ++ Qr.reverse := by
            simp [typicalRightMin, hQr_eq]
          have hP_in : ∀ x ∈ P, m < x ∧ x < M := fun x hx => by
            have hx_in_LM : x ∈ LM := by
              cases hLMe : LM with
              | nil =>
                rw [hLMe, typicalLeftMax] at hP_eq
                have hlen_p := congrArg List.length hP_eq; simp at hlen_p
                subst hlen_p; cases hx
              | cons b brest =>
                rw [hLMe, typicalLeftMax] at hP_eq
                have hnot : ¬ M ≤ seqMin (b :: brest) := by
                  have := hLM_lt _ (by rw [hLMe]; exact seqMin_mem (List.cons_ne_nil b brest)); omega
                simp only [hnot, ↓reduceIte] at hP_eq
                have hP_is := List.append_inj_left' hP_eq.symm rfl
                have hm' := seqMin_mem (List.cons_ne_nil b brest)
                have hsub := (typicalLeft_spec _).1 (splitAtFirst (seqMin (b :: brest)) (b :: brest)).1
                  (seqMin (b :: brest)) le_rfl (fun y hy => by
                    have hsp := splitAtFirst_spec hm'
                    exact lt_of_le_of_ne (seqMin_le_of_mem (by rw [hsp.1]; simp [hy])) (Ne.symm (hsp.2 y hy)))
                have hx1 := hsub.2.2.1 x (hP_is ▸ hx)
                rw [(splitAtFirst_spec hm').1]
                rcases List.mem_append.mp hx1 with h2 | h2
                · simp [h2]
                · simp only [List.mem_singleton] at h2; simp [h2]
            exact ⟨hLM_gtm x hx_in_LM, hLM_lt x hx_in_LM⟩
          have hQ_in : ∀ x ∈ Qr.reverse, m < x ∧ x < M := fun x hx => by
            have hx' : x ∈ Qr := List.mem_reverse.mp hx
            have hx_in_Rm : x ∈ Rm.reverse := by
              cases hRme : Rm.reverse with
              | nil =>
                rw [hRme, typicalLeftMin] at hQr_eq
                have hlen_q := congrArg List.length hQr_eq; simp at hlen_q
                subst hlen_q; cases hx'
              | cons b brest =>
                rw [hRme, typicalLeftMin] at hQr_eq
                have hnot : ¬ seqMax (b :: brest) ≤ m := by
                  have := hRm_gt _ (List.mem_reverse.mp (by rw [hRme]; exact seqMax_mem (List.cons_ne_nil b brest))); omega
                simp only [hnot, ↓reduceIte] at hQr_eq
                have hQ_is := List.append_inj_left' hQr_eq.symm rfl
                have hM' := seqMax_mem (List.cons_ne_nil b brest)
                have hsub := (typicalLeft_spec _).2 (splitAtFirst (seqMax (b :: brest)) (b :: brest)).1
                  (seqMax (b :: brest)) le_rfl (fun y hy => by
                    have hsp := splitAtFirst_spec hM'
                    exact lt_of_le_of_ne (le_seqMax_of_mem (by rw [hsp.1]; simp [hy])) (hsp.2 y hy))
                have hx1 := hsub.2.2.1 x (hQ_is ▸ hx')
                rw [(splitAtFirst_spec hM').1]
                rcases List.mem_append.mp hx1 with h2 | h2
                · simp [h2]
                · simp only [List.mem_singleton] at h2; simp [h2]
            exact ⟨hRm_gt x (List.mem_reverse.mp hx_in_Rm), hRm_ltM x (List.mem_reverse.mp hx_in_Rm)⟩
          have htyp_all : IsTypical (typicalLeftMax LM M ++ typicalRightMin m Rm) := by
            rw [hP_eq, hRm_eq]
            have hP_rev : IsTypical ([M] ++ P.reverse) := by
              have := isTypical_reverse (hP_eq ▸ htyp_LM)
              simpa using this
            have hrev := isTypical_join_mM hlt (P := Qr) (Q := P.reverse)
              (hQr_eq ▸ htyp_Rm_r) hP_rev
              (fun x hx => hQ_in x (List.mem_reverse.mpr hx))
              (fun x hx => hP_in x (List.mem_reverse.mp hx))
            simpa [List.append_assoc] using isTypical_reverse hrev
          have hmem_all : ∀ x ∈ typicalLeftMax LM M ++ typicalRightMin m Rm, x ∈ s := fun x hx => by
            rcases List.mem_append.mp hx with hx | hx
            · rcases List.mem_append.mp (hmem_LM x hx) with h1 | h1
              · rw [hs_fM]; simp [LM, h1]
              · simp only [List.mem_singleton] at h1; exact h1 ▸ hM_mem
            · rcases List.mem_append.mp (hmem_Rm_r x (List.mem_reverse.mp hx)) with h1 | h1
              · rw [hs_lm]; simp [Rm, List.mem_reverse.mp h1]
              · simp only [List.mem_singleton] at h1; exact h1 ▸ hm_mem
          have hlen_all : (typicalLeftMax LM M ++ typicalRightMin m Rm).length ≤ 2 * (M - m) + 1 := by
            have h1 := hlen_LM (m + 1) (fun x hx => by have := hLM_gtm x hx; omega)
            have h2 := hlen_Rm_r (M - 1) (fun x hx => by have := hRm_ltM x (List.mem_reverse.mp hx); omega)
            simp only [List.length_append, typicalRightMin, List.length_reverse]
            omega
          exact ⟨hred_all, htyp_all, hmem_all, hlen_all⟩
        · -- Case 4: `M` first, `M` last -> `typicalLeftMax LM M ++ [m] ++ typicalRightMax M RM`
          simp only [hRcmp, ↓reduceIte]
          have hRM_lt_Rm : RM.length < Rm.length := lt_of_le_of_ne (not_lt.mp hRcmp) hR_ne.symm
          have hRM_gtm : ∀ x ∈ RM, m < x := fun x hx => by
            have h1 := congrArg List.length hs_lm
            have h2 := congrArg List.length hs_lM
            simp only [List.length_append, List.length_singleton] at h1 h2
            have hmem : x ∈ Rm := by
              have hd := congrArg (List.drop (s.length - RM.length)) (hs_lm.symm.trans hs_lM)
              have hdrop_R : ((splitAtLast M s).1 ++ [M] ++ RM).drop (s.length - RM.length) = RM := by
                rw [List.drop_left' (by simp; omega)]
              have hdrop_L : ((splitAtLast m s).1 ++ [m] ++ Rm).drop (s.length - RM.length) =
                  Rm.drop (Rm.length - RM.length) := by
                rw [List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append]
                congr 1; simp; omega
              rw [hdrop_L, hdrop_R] at hd
              rw [← hd] at hx
              exact List.mem_of_mem_drop hx
            exact hRm_gt x hmem
          have hlen_Mm : LM.length + Rm.length + 2 ≤ s.length := by
            have h1 := congrArg List.length hs_fm
            have h2 := congrArg List.length hs_lm
            simp only [List.length_append, List.length_singleton] at h1 h2
            have hfirst_le_last : Lm.length + Rm.length + 1 ≤ s.length := by
              by_contra hgt'; push_neg at hgt'
              have hlt' : (splitAtLast m s).1.length < Lm.length := by omega
              have hm_in_Lm : m ∈ Lm := by
                have hg := congrArg (fun l => l[(splitAtLast m s).1.length]?) (hs_lm.symm.trans hs_fm)
                rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self,
                  List.singleton_append, List.getElem?_cons_zero, List.append_assoc, List.getElem?_append_left hlt'] at hg
                exact List.mem_of_getElem? hg.symm
              exact hLm_not m hm_in_Lm rfl
            omega
          obtain ⟨mid1, hmid1_eq, hmid1_sub⟩ := hsplit2 hs_fM hs_lm hlen_Mm
          have hsplit_Rm : ∃ mid2, Rm = mid2 ++ [M] ++ RM ∧ ∀ z ∈ mid2, z ∈ s := by
            have h1 := congrArg List.length hs_lm
            have h2 := congrArg List.length hs_lM
            simp only [List.length_append, List.length_singleton] at h1 h2
            have hd := congrArg (List.drop ((splitAtLast m s).1.length + 1)) (hs_lm.symm.trans hs_lM)
            rw [List.drop_left' (by simp), List.append_assoc,
              List.drop_append_of_le_length (by omega)] at hd
            refine ⟨(splitAtLast M s).1.drop ((splitAtLast m s).1.length + 1),
              by simpa [List.append_assoc] using hd, fun z hz => by
                rw [hs_lM]; simp [List.mem_of_mem_drop hz]⟩
          obtain ⟨mid2, hmid2_eq, hmid2_sub⟩ := hsplit_Rm
          have hs3 : s = LM ++ [M] ++ mid1 ++ [m] ++ mid2 ++ [M] ++ RM := by
            rw [hmid1_eq, hmid2_eq]; simp [List.append_assoc]
          have hred_all : TypicalReduces s (typicalLeftMax LM M ++ [m] ++ typicalRightMax M RM) := by
            have h1 : TypicalReduces s (LM ++ [M, m] ++ mid2 ++ [M] ++ RM) := by
              rw [hs3]
              simpa [List.append_assoc] using hcollapse LM mid1 (mid2 ++ [M] ++ RM) M m
                (Or.inr rfl) (Or.inl rfl) (Ne.symm hmM) (fun z hz => hall z (hmid1_sub z hz))
            have h2 : TypicalReduces (LM ++ [M, m] ++ mid2 ++ [M] ++ RM)
                ((LM ++ [M]) ++ ([m] ++ ([M] ++ RM))) := by
              simpa [List.append_assoc] using hcollapse (LM ++ [M]) mid2 RM m M
                (Or.inl rfl) (Or.inr rfl) hmM (fun z hz => hall z (hmid2_sub z hz))
            have h3 : TypicalReduces ([M] ++ RM) (typicalRightMax M RM) := by
              simpa [typicalRightMax] using typicalReduces_reverse hred_RM_r
            have h4 : TypicalReduces ((LM ++ [M]) ++ ([m] ++ ([M] ++ RM)))
                (typicalLeftMax LM M ++ ([m] ++ typicalRightMax M RM)) :=
              typicalReduces_trans (typicalReduces_append_right ([m] ++ ([M] ++ RM)) hred_LM)
                (typicalReduces_append_left (typicalLeftMax LM M) (typicalReduces_append_left [m] h3))
            exact typicalReduces_trans (typicalReduces_trans h1 h2)
              (by simpa [List.append_assoc] using h4)
          obtain ⟨P, hP_eq⟩ := hdrop_last _ _ hlast_LM
          obtain ⟨Qr, hQr_eq⟩ := hdrop_last _ _ hlast_RM_r
          have hRM_eq : typicalRightMax M RM = [M] ++ Qr.reverse := by
            simp [typicalRightMax, hQr_eq]
          have hP_in : ∀ x ∈ P, m < x ∧ x < M := fun x hx => by
            have hx_in_LM : x ∈ LM := by
              cases hLMe : LM with
              | nil =>
                rw [hLMe, typicalLeftMax] at hP_eq
                have hlen_p := congrArg List.length hP_eq; simp at hlen_p
                subst hlen_p; cases hx
              | cons b brest =>
                rw [hLMe, typicalLeftMax] at hP_eq
                have hnot : ¬ M ≤ seqMin (b :: brest) := by
                  have := hLM_lt _ (by rw [hLMe]; exact seqMin_mem (List.cons_ne_nil b brest)); omega
                simp only [hnot, ↓reduceIte] at hP_eq
                have hP_is := List.append_inj_left' hP_eq.symm rfl
                have hm' := seqMin_mem (List.cons_ne_nil b brest)
                have hsub := (typicalLeft_spec _).1 (splitAtFirst (seqMin (b :: brest)) (b :: brest)).1
                  (seqMin (b :: brest)) le_rfl (fun y hy => by
                    have hsp := splitAtFirst_spec hm'
                    exact lt_of_le_of_ne (seqMin_le_of_mem (by rw [hsp.1]; simp [hy])) (Ne.symm (hsp.2 y hy)))
                have hx1 := hsub.2.2.1 x (hP_is ▸ hx)
                rw [(splitAtFirst_spec hm').1]
                rcases List.mem_append.mp hx1 with h2 | h2
                · simp [h2]
                · simp only [List.mem_singleton] at h2; simp [h2]
            exact ⟨hLM_gtm x hx_in_LM, hLM_lt x hx_in_LM⟩
          have hQ_in : ∀ x ∈ Qr.reverse, m < x ∧ x < M := fun x hx => by
            have hx' : x ∈ Qr := List.mem_reverse.mp hx
            have hx_in_RM : x ∈ RM.reverse := by
              cases hRMe : RM.reverse with
              | nil =>
                rw [hRMe, typicalLeftMax] at hQr_eq
                have hlen_q := congrArg List.length hQr_eq; simp at hlen_q
                subst hlen_q; cases hx'
              | cons b brest =>
                rw [hRMe, typicalLeftMax] at hQr_eq
                have hnot : ¬ M ≤ seqMin (b :: brest) := by
                  have := hRM_lt _ (List.mem_reverse.mp (by rw [hRMe]; exact seqMin_mem (List.cons_ne_nil b brest))); omega
                simp only [hnot, ↓reduceIte] at hQr_eq
                have hQ_is := List.append_inj_left' hQr_eq.symm rfl
                have hm' := seqMin_mem (List.cons_ne_nil b brest)
                have hsub := (typicalLeft_spec _).1 (splitAtFirst (seqMin (b :: brest)) (b :: brest)).1
                  (seqMin (b :: brest)) le_rfl (fun y hy => by
                    have hsp := splitAtFirst_spec hm'
                    exact lt_of_le_of_ne (seqMin_le_of_mem (by rw [hsp.1]; simp [hy])) (Ne.symm (hsp.2 y hy)))
                have hx1 := hsub.2.2.1 x (hQ_is ▸ hx')
                rw [(splitAtFirst_spec hm').1]
                rcases List.mem_append.mp hx1 with h2 | h2
                · simp [h2]
                · simp only [List.mem_singleton] at h2; simp [h2]
            exact ⟨hRM_gtm x (List.mem_reverse.mp hx_in_RM), hRM_lt x (List.mem_reverse.mp hx_in_RM)⟩
          have htyp_all : IsTypical (typicalLeftMax LM M ++ [m] ++ typicalRightMax M RM) := by
            rw [hP_eq, hRM_eq]
            -- Reduce via `flipSeq M` to `isTypical_join_mMm`!
            have hP_le : ∀ x ∈ P ++ [M], x ≤ M := fun x hx => by
              rcases List.mem_append.mp hx with hx | hx
              · exact le_of_lt (hP_in x hx).2
              · simp at hx; omega
            have hQ_le : ∀ x ∈ [M] ++ Qr.reverse, x ≤ M := fun x hx => by
              rcases List.mem_append.mp hx with hx | hx
              · simp at hx; omega
              · exact le_of_lt (hQ_in x hx).2
            have hfl := isTypical_join_mMm (m := 0) (M := M - m) (by omega)
              (P := flipSeq M P) (Q := flipSeq M Qr.reverse)
              (by simpa [flipSeq] using isTypical_flipSeq (hP_eq ▸ htyp_LM) hP_le)
              (by simpa [flipSeq] using isTypical_flipSeq (hRM_eq ▸ isTypical_reverse htyp_RM_r) hQ_le)
              (fun x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; have := hP_in y hy; omega)
              (fun x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; have := hQ_in y hy; omega)
            have hback := isTypical_flipSeq (M := M) hfl (fun x hx => by
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with (hx | rfl | rfl | rfl) | hx
              · rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; omega
              · omega
              · omega
              · omega
              · rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; omega)
            have heq_f : flipSeq M (flipSeq M P ++ [0, M - m, 0] ++ flipSeq M Qr.reverse) =
                P ++ [M] ++ [m] ++ ([M] ++ Qr.reverse) := by
              simp only [flipSeq, List.map_append, List.map_cons, List.map_nil, Nat.sub_zero]
              have h1 : flipSeq M (flipSeq M P) = P := flipSeq_flipSeq fun x hx => le_of_lt (hP_in x hx).2
              have h2 : flipSeq M (flipSeq M Qr.reverse) = Qr.reverse :=
                flipSeq_flipSeq fun x hx => le_of_lt (hQ_in x hx).2
              have h3 : M - (M - m) = m := by omega
              simp only [flipSeq] at h1 h2
              rw [h1, h2, h3]; simp [List.append_assoc]
            rwa [heq_f] at hback
          have hmem_all : ∀ x ∈ typicalLeftMax LM M ++ [m] ++ typicalRightMax M RM, x ∈ s := fun x hx => by
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with (hx | rfl) | hx
            · rcases List.mem_append.mp (hmem_LM x hx) with h1 | h1
              · rw [hs_fM]; simp [LM, h1]
              · simp only [List.mem_singleton] at h1; exact h1 ▸ hM_mem
            · exact hm_mem
            · rcases List.mem_append.mp (hmem_RM_r x (List.mem_reverse.mp hx)) with h1 | h1
              · rw [hs_lM]; simp [RM, List.mem_reverse.mp h1]
              · simp only [List.mem_singleton] at h1; exact h1 ▸ hM_mem
          have hlen_all : (typicalLeftMax LM M ++ [m] ++ typicalRightMax M RM).length ≤ 2 * (M - m) + 1 := by
            have h1 := hlen_LM (m + 1) (fun x hx => by have := hLM_gtm x hx; omega)
            have h2 := hlen_RM_r (m + 1) (fun x hx => by have := hRM_gtm x (List.mem_reverse.mp hx); omega)
            simp only [List.length_append, List.length_singleton, typicalRightMax, List.length_reverse]
            omega
          exact ⟨hred_all, htyp_all, hmem_all, hlen_all⟩

lemma typicalSeq_reduces (a : List ℕ) : TypicalReduces a (typicalSeq a) :=
  (typicalSeq_spec a).1

lemma isTypical_typicalSeq (a : List ℕ) : IsTypical (typicalSeq a) :=
  (typicalSeq_spec a).2.1

lemma typicalSeq_extLe_both (a : List ℕ) : ExtLe a (typicalSeq a) ∧ ExtLe (typicalSeq a) a :=
  typicalReduces_extLe_both (typicalSeq_reduces a)

/-- **Uniqueness / confluence of typical sequences (`[BK96, Lemma 3.2]`):**
every typical sequence reachable from `a` by typical reduction steps equals `typicalSeq a`. -/
theorem typicalSeq_unique {a s : List ℕ} (hred : TypicalReduces a s) (htyp : IsTypical s) :
    s = typicalSeq a := by
  have ⟨h1, h2⟩ := typicalReduces_extLe_both hred
  have ⟨h3, h4⟩ := typicalSeq_extLe_both a
  exact extLe_antisymm_of_isTypical htyp (isTypical_typicalSeq a)
    (extLe_trans h2 h3) (extLe_trans h4 h1)

lemma typicalSeq_eq_self_of_isTypical {s : List ℕ} (h : IsTypical s) : typicalSeq s = s :=
  (typicalSeq_unique (.refl s) h).symm

/-- **Extension invariance (`[BK96, §3]`):** `a ∈ E(s) → τ(a) = τ(s)`. -/
theorem typicalSeq_of_isExtension {s a : List ℕ} (h : IsExtension s a) :
    typicalSeq a = typicalSeq s := by
  have h1 := extLe_of_isExtension_left h
  have h2 := extLe_of_isExtension_right h
  have ⟨ha1, ha2⟩ := typicalSeq_extLe_both a
  have ⟨hs1, hs2⟩ := typicalSeq_extLe_both s
  exact extLe_antisymm_of_isTypical (isTypical_typicalSeq a) (isTypical_typicalSeq s)
    (extLe_trans ha2 (extLe_trans h2 hs1)) (extLe_trans hs2 (extLe_trans h1 ha1))

/-- **Dominance preservation (`[BK96, Lemma 3.9]`):** `s ≼_E t ↔ τ(s) ≼_E τ(t)`. -/
theorem extLe_iff_typicalSeq (s t : List ℕ) :
    ExtLe s t ↔ ExtLe (typicalSeq s) (typicalSeq t) := by
  have ⟨hs1, hs2⟩ := typicalSeq_extLe_both s
  have ⟨ht1, ht2⟩ := typicalSeq_extLe_both t
  exact ⟨fun h => extLe_trans hs2 (extLe_trans h ht1),
         fun h => extLe_trans hs1 (extLe_trans h ht2)⟩

/-- **Join-node typicality (`[BK96, Lemmas 3.13–3.14]`):**
if `c ∈ a ⊕ b`, then there exists `c' ∈ τ(a) ⊕ τ(b)` with `c' ≼_E c` (and `τ(c') ≼_E τ(c)`). -/
theorem isSeqSum_typicalSeq {a b c : List ℕ} (hc : IsSeqSum a b c) :
    ∃ c', IsSeqSum (typicalSeq a) (typicalSeq b) c' ∧ ExtLe c' c :=
  isSeqSum_mono (typicalSeq_extLe_both a).2 (typicalSeq_extLe_both b).2 hc

/-- **Length bound (`[BK96, Lemma 3.3]`):** if every entry of `a` lies in `{0, …, k}`,
then `(typicalSeq a).length ≤ 2 * k + 1`. -/
theorem typicalSeq_length_le {a : List ℕ} {k : ℕ} (hk : ∀ x ∈ a, x ≤ k) :
    (typicalSeq a).length ≤ 2 * k + 1 := by
  have h1 := (typicalSeq_spec a).2.2.2
  cases a with
  | nil => simp [typicalSeq]
  | cons hd tl =>
    have hmax : seqMax (hd :: tl) ≤ k := (seqMax_le_iff (List.cons_ne_nil hd tl)).mpr hk
    omega

/-! ### Computable enumeration and counting bound (`[BK96, Lemma 3.5]`) -/

mutual
/-- Computable finite set of all left-min typical sequences ending in `m` with prefix entries in
`(m, B]` (exact cardinality `2 ^ (B - m)` when `m ≤ B`). -/
def enumLeftMin (m B : ℕ) : Finset (List ℕ) :=
  if h : m < B then
    {[m]} ∪ (Finset.Icc (m + 1) B).biUnion fun M =>
      if hM : m + 1 ≤ M ∧ M ≤ B then
        (enumLeftMax (m + 1) M).image (· ++ [m])
      else ∅
  else {[m]}
termination_by B - m
decreasing_by omega

/-- Computable finite set of all left-max typical sequences ending in `M` with prefix entries in
`[b, M)` (exact cardinality `2 ^ (M - b)` when `b ≤ M`). -/
def enumLeftMax (b M : ℕ) : Finset (List ℕ) :=
  if h : b < M then
    {[M]} ∪ (Finset.Icc b (M - 1)).biUnion fun m =>
      if hm : b ≤ m ∧ m ≤ M - 1 then
        (enumLeftMin m (M - 1)).image (· ++ [M])
      else ∅
  else {[M]}
termination_by M - b
decreasing_by omega
end

/-- Exact cardinality bound `|enumLeftMin m B| ≤ 2 ^ (B - m)` and `|enumLeftMax b M| ≤ 2 ^ (M - b)`. -/
private lemma enumLeft_card_le (d : ℕ) :
    (∀ m B, B - m ≤ d → (enumLeftMin m B).card ≤ 2 ^ (B - m)) ∧
    (∀ b M, M - b ≤ d → (enumLeftMax b M).card ≤ 2 ^ (M - b)) := by
  induction d with
  | zero =>
    constructor
    · intro m B h
      rw [enumLeftMin]
      have hnot : ¬ m < B := by omega
      simp [hnot, Nat.one_le_two_pow]
    · intro b M h
      rw [enumLeftMax]
      have hnot : ¬ b < M := by omega
      simp [hnot, Nat.one_le_two_pow]
  | succ d ih =>
    constructor
    · intro m B h
      rw [enumLeftMin]
      by_cases hlt : m < B
      · simp only [hlt, ↓reduceDIte]
        have hle1 : ({[m]} ∪ (Finset.Icc (m + 1) B).biUnion fun M =>
            if hM : m + 1 ≤ M ∧ M ≤ B then (enumLeftMax (m + 1) M).image (· ++ [m]) else ∅).card ≤
            1 + ∑ M ∈ Finset.Icc (m + 1) B,
              (if hM : m + 1 ≤ M ∧ M ≤ B then (enumLeftMax (m + 1) M).image (· ++ [m]) else ∅).card := by
          refine le_trans (Finset.card_union_le _ _) ?_
          simpa using Nat.add_le_add_left (Finset.card_biUnion_le) 1
        have hsum : ∑ M ∈ Finset.Icc (m + 1) B,
            (if hM : m + 1 ≤ M ∧ M ≤ B then (enumLeftMax (m + 1) M).image (· ++ [m]) else ∅).card ≤
            ∑ i ∈ Finset.range (B - m), 2 ^ i := by
          have hbij : ∑ M ∈ Finset.Icc (m + 1) B, 2 ^ (M - (m + 1)) =
              ∑ i ∈ Finset.range (B - m), 2 ^ i := by
            refine Finset.sum_nbij (fun M => M - (m + 1)) ?_ ?_ ?_ ?_
            · intro M hM
              rw [Finset.mem_Icc] at hM
              rw [Finset.mem_range]; omega
            · intro M₁ hM₁ M₂ hM₂ heq
              simp only [Finset.mem_coe, Finset.mem_Icc] at hM₁ hM₂
              dsimp only at heq; omega
            · intro i hi
              simp only [Finset.mem_coe, Finset.mem_range] at hi
              exact ⟨m + 1 + i, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
            · intro _ _; rfl
          rw [← hbij]
          refine Finset.sum_le_sum fun M hM => ?_
          have hM' := Finset.mem_Icc.mp hM
          simp only [hM', and_self, ↓reduceDIte]
          exact le_trans Finset.card_image_le (ih.2 (m + 1) M (by omega))
        have hgeom : ∀ n : ℕ, 1 + ∑ i ∈ Finset.range n, 2 ^ i = 2 ^ n := by
          intro n; induction n with
          | zero => simp
          | succ n' ihn => rw [Finset.sum_range_succ, pow_succ]; omega
        have hgv := hgeom (B - m)
        omega
      · simp [hlt, Nat.one_le_two_pow]
    · intro b M h
      rw [enumLeftMax]
      by_cases hlt : b < M
      · simp only [hlt, ↓reduceDIte]
        have hle1 : ({[M]} ∪ (Finset.Icc b (M - 1)).biUnion fun m =>
            if hm : b ≤ m ∧ m ≤ M - 1 then (enumLeftMin m (M - 1)).image (· ++ [M]) else ∅).card ≤
            1 + ∑ m ∈ Finset.Icc b (M - 1),
              (if hm : b ≤ m ∧ m ≤ M - 1 then (enumLeftMin m (M - 1)).image (· ++ [M]) else ∅).card := by
          refine le_trans (Finset.card_union_le _ _) ?_
          simpa using Nat.add_le_add_left (Finset.card_biUnion_le) 1
        have hsum : ∑ m ∈ Finset.Icc b (M - 1),
            (if hm : b ≤ m ∧ m ≤ M - 1 then (enumLeftMin m (M - 1)).image (· ++ [M]) else ∅).card ≤
            ∑ i ∈ Finset.range (M - b), 2 ^ i := by
          have hbij : ∑ m ∈ Finset.Icc b (M - 1), 2 ^ (M - 1 - m) =
              ∑ i ∈ Finset.range (M - b), 2 ^ i := by
            refine Finset.sum_nbij (fun m => M - 1 - m) ?_ ?_ ?_ ?_
            · intro m hm
              rw [Finset.mem_Icc] at hm
              rw [Finset.mem_range]; omega
            · intro m₁ hm₁ m₂ hm₂ heq
              simp only [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂
              dsimp only at heq; omega
            · intro i hi
              simp only [Finset.mem_coe, Finset.mem_range] at hi
              exact ⟨M - 1 - i, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
            · intro _ _; rfl
          rw [← hbij]
          refine Finset.sum_le_sum fun m hm => ?_
          have hm' := Finset.mem_Icc.mp hm
          simp only [hm', and_self, ↓reduceDIte]
          exact le_trans Finset.card_image_le (ih.1 m (M - 1) (by omega))
        have hgeom : ∀ n : ℕ, 1 + ∑ i ∈ Finset.range n, 2 ^ i = 2 ^ n := by
          intro n; induction n with
          | zero => simp
          | succ n' ihn => rw [Finset.sum_range_succ, pow_succ]; omega
        have hgv := hgeom (M - b)
        omega
      · simp [hlt, Nat.one_le_two_pow]

/-- Completeness of `enumLeftMin` / `enumLeftMax` for `typicalLeftMin` / `typicalLeftMax`. -/
private lemma typicalLeft_mem_enum (n : ℕ) :
    (∀ (L : List ℕ) (m B : ℕ), L.length ≤ n → (∀ x ∈ L, m < x ∧ x ≤ B) →
      typicalLeftMin L m ∈ enumLeftMin m B) ∧
    (∀ (L : List ℕ) (b M : ℕ), L.length ≤ n → (∀ x ∈ L, b ≤ x ∧ x < M) →
      typicalLeftMax L M ∈ enumLeftMax b M) := by
  induction n with
  | zero =>
    constructor
    · intro L m B hlen _
      have hL : L = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst hL
      rw [typicalLeftMin, enumLeftMin]
      split_ifs <;> simp
    · intro L b M hlen _
      have hL : L = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst hL
      rw [typicalLeftMax, enumLeftMax]
      split_ifs <;> simp
  | succ n ih =>
    constructor
    · intro L m B hlen hL
      cases L with
      | nil =>
        rw [typicalLeftMin, enumLeftMin]; split_ifs <;> simp
      | cons a rest =>
        rw [typicalLeftMin, enumLeftMin]
        set s := a :: rest
        set M := seqMax s
        have hM_mem : M ∈ s := seqMax_mem (List.cons_ne_nil a rest)
        have hM_in := hL M hM_mem
        have hlt_mB : m < B := by omega
        have hnot_le : ¬ M ≤ m := by omega
        change (if M ≤ m then [m] else _) ∈ (if h : m < B then _ else {[m]})
        simp only [hnot_le, ↓reduceIte, hlt_mB, ↓reduceDIte]
        apply Finset.mem_union_right
        rw [Finset.mem_biUnion]
        refine ⟨M, Finset.mem_Icc.mpr ⟨by omega, hM_in.2⟩, ?_⟩
        have hcond : m + 1 ≤ M ∧ M ≤ B := ⟨by omega, hM_in.2⟩
        simp only [hcond, and_self, ↓reduceDIte, Finset.mem_image]
        refine ⟨typicalLeftMax (splitAtFirst M s).1 M, ?_, rfl⟩
        have hspec := splitAtFirst_spec hM_mem
        refine ih.2 _ (m + 1) M (by have h1 := splitAtFirst_fst_length_lt hM_mem; have h2 : s.length ≤ n + 1 := hlen; omega) ?_
        intro x hx
        have hxs : x ∈ s := by rw [hspec.1]; simp [hx]
        exact ⟨by have := (hL x hxs).1; omega, lt_of_le_of_ne (le_seqMax_of_mem hxs) (hspec.2 x hx)⟩
    · intro L b M hlen hL
      cases L with
      | nil =>
        rw [typicalLeftMax, enumLeftMax]; split_ifs <;> simp
      | cons a rest =>
        rw [typicalLeftMax, enumLeftMax]
        set s := a :: rest
        set m := seqMin s
        have hm_mem : m ∈ s := seqMin_mem (List.cons_ne_nil a rest)
        have hm_in := hL m hm_mem
        have hlt_bM : b < M := by omega
        have hnot_le : ¬ M ≤ m := by omega
        change (if M ≤ m then [M] else _) ∈ (if h : b < M then _ else {[M]})
        simp only [hnot_le, ↓reduceIte, hlt_bM, ↓reduceDIte]
        apply Finset.mem_union_right
        rw [Finset.mem_biUnion]
        refine ⟨m, Finset.mem_Icc.mpr ⟨hm_in.1, by omega⟩, ?_⟩
        have hcond : b ≤ m ∧ m ≤ M - 1 := ⟨hm_in.1, by omega⟩
        simp only [hcond, and_self, ↓reduceDIte, Finset.mem_image]
        refine ⟨typicalLeftMin (splitAtFirst m s).1 m, ?_, rfl⟩
        have hspec := splitAtFirst_spec hm_mem
        refine ih.1 _ m (M - 1) (by have h1 := splitAtFirst_fst_length_lt hm_mem; have h2 : s.length ≤ n + 1 := hlen; omega) ?_
        intro x hx
        have hxs : x ∈ s := by rw [hspec.1]; simp [hx]
        exact ⟨lt_of_le_of_ne (seqMin_le_of_mem hxs) (Ne.symm (hspec.2 x hx)), by have := (hL x hxs).2; omega⟩

/-- **Computable finite set of all nonempty typical sequences over `{0, …, k}`**
(`[BK96, Lemma 3.5]`). -/
def allTypicalSeqs (k : ℕ) : Finset (List ℕ) :=
  ((Finset.range (k + 1)).image fun m => [m]) ∪
  (Finset.range (k + 1)).biUnion fun m =>
    (Finset.Icc (m + 1) k).biUnion fun M =>
      let Lmin := enumLeftMin m (M - 1)
      let Lmax := enumLeftMax (m + 1) M
      let Rmin := Lmin.image List.reverse
      let Rmax := Lmax.image List.reverse
      ((Lmin ×ˢ Rmax).image fun p => p.1 ++ p.2) ∪
      ((Lmax ×ˢ Rmin).image fun p => p.1 ++ p.2) ∪
      ((Lmin ×ˢ Rmin).image fun p => p.1 ++ [M] ++ p.2) ∪
      ((Lmax ×ˢ Rmax).image fun p => p.1 ++ [m] ++ p.2)

/-- Every nonempty typical sequence with entries in `{0, …, k}` belongs to `allTypicalSeqs k`. -/
theorem mem_allTypicalSeqs_of_isTypical {s : List ℕ} {k : ℕ}
    (hne : s ≠ []) (htyp : IsTypical s) (hk : ∀ x ∈ s, x ≤ k) :
    s ∈ allTypicalSeqs k := by
  rw [← typicalSeq_eq_self_of_isTypical htyp]
  cases s with
  | nil => exact absurd rfl hne
  | cons a rest =>
    set l := a :: rest
    set m := seqMin l
    set M := seqMax l
    have hm_mem : m ∈ l := seqMin_mem (List.cons_ne_nil a rest)
    have hM_mem : M ∈ l := seqMax_mem (List.cons_ne_nil a rest)
    have hm_le : m ≤ k := hk m hm_mem
    have hM_le : M ≤ k := hk M hM_mem
    rw [typicalSeq, allTypicalSeqs]
    dsimp only
    change (if m = M then [m] else _) ∈ _
    by_cases hmM : m = M
    · simp only [hmM, ↓reduceIte]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨M, Finset.mem_range.mpr (by omega), rfl⟩)
    · simp only [hmM, ↓reduceIte]
      have hlt : m < M := lt_of_le_of_ne (seqMin_le_seqMax l) hmM
      apply Finset.mem_union_right
      rw [Finset.mem_biUnion]
      refine ⟨m, Finset.mem_range.mpr (by omega), Finset.mem_biUnion.mpr ⟨M, Finset.mem_Icc.mpr ⟨by omega, hM_le⟩, ?_⟩⟩
      obtain ⟨hl_fm, hLm_not⟩ := splitAtFirst_spec hm_mem
      obtain ⟨hl_lm, hRm_not⟩ := splitAtLast_spec hm_mem
      obtain ⟨hl_fM, hLM_not⟩ := splitAtFirst_spec hM_mem
      obtain ⟨hl_lM, hRM_not⟩ := splitAtLast_spec hM_mem
      set Lm := (splitAtFirst m l).1
      set Rm := (splitAtLast m l).2
      set LM := (splitAtFirst M l).1
      set RM := (splitAtLast M l).2
      have hL_ne : Lm.length ≠ LM.length := by
        intro heq
        have hg := congrArg (fun u => u[Lm.length]?) (hl_fm.symm.trans hl_fM)
        rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self,
          List.singleton_append, List.getElem?_cons_zero, List.append_assoc, heq,
          List.getElem?_append_right (le_refl _), Nat.sub_self,
          List.singleton_append, List.getElem?_cons_zero] at hg
        exact hmM (Option.some.inj hg)
      have hR_ne : Rm.length ≠ RM.length := by
        intro heq
        have h1 := congrArg List.length hl_lm
        have h2 := congrArg List.length hl_lM
        simp only [List.length_append, List.length_singleton] at h1 h2
        have hLeq : (splitAtLast m l).1.length = (splitAtLast M l).1.length := by omega
        have hg := congrArg (fun u => u[(splitAtLast m l).1.length]?) (hl_lm.symm.trans hl_lM)
        rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self,
          List.singleton_append, List.getElem?_cons_zero, List.append_assoc, hLeq,
          List.getElem?_append_right (le_refl _), Nat.sub_self,
          List.singleton_append, List.getElem?_cons_zero] at hg
        exact hmM (Option.some.inj hg)
      by_cases hLcmp : Lm.length < LM.length
      · have hLm_in : ∀ x ∈ Lm, m < x ∧ x ≤ M - 1 := fun x hx => by
          have hxl : x ∈ l := by rw [hl_fm]; simp [Lm, hx]
          have hxLM : x ∈ LM := by
            have ht := congrArg (List.take Lm.length) (hl_fm.symm.trans hl_fM)
            rw [List.append_assoc, List.take_left' rfl, List.append_assoc,
              List.take_append_of_le_length (le_of_lt hLcmp)] at ht
            rw [ht] at hx; exact List.mem_of_mem_take hx
          have h1 := seqMin_le_of_mem hxl
          have h2 := le_seqMax_of_mem hxl
          have h3 := hLm_not x hx
          have h4 := hLM_not x hxLM
          omega
        have hLm_mem : typicalLeftMin Lm m ∈ enumLeftMin m (M - 1) :=
          (typicalLeft_mem_enum Lm.length).1 Lm m (M - 1) le_rfl hLm_in
        simp only [hLcmp, ↓reduceIte]
        by_cases hRcmp : RM.length < Rm.length
        · simp only [hRcmp, ↓reduceIte]
          have hRM_in : ∀ x ∈ RM.reverse, m + 1 ≤ x ∧ x < M := fun x hx => by
            have hx' := List.mem_reverse.mp hx
            have hxl : x ∈ l := by rw [hl_lM]; simp [RM, hx']
            have hxRm : x ∈ Rm := by
              have h1 := congrArg List.length hl_lm
              have h2 := congrArg List.length hl_lM
              simp only [List.length_append, List.length_singleton] at h1 h2
              have hd := congrArg (List.drop (l.length - RM.length)) (hl_lm.symm.trans hl_lM)
              rw [List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append,
                List.drop_left' (by simp; omega)] at hd
              rw [← hd] at hx'; exact List.mem_of_mem_drop hx'
            have h1 := seqMin_le_of_mem hxl
            have h2 := le_seqMax_of_mem hxl
            have h3 := hRm_not x hxRm
            have h4 := hRM_not x hx'
            omega
          have hRM_mem : typicalRightMax M RM ∈ (enumLeftMax (m + 1) M).image List.reverse :=
            Finset.mem_image.mpr ⟨_, (typicalLeft_mem_enum RM.reverse.length).2 RM.reverse (m + 1) M le_rfl hRM_in, rfl⟩
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨(typicalLeftMin Lm m, typicalRightMax M RM),
              Finset.mem_product.mpr ⟨hLm_mem, hRM_mem⟩, rfl⟩)))
        · simp only [hRcmp, ↓reduceIte]
          have hRm_lt : Rm.length < RM.length := lt_of_le_of_ne (not_lt.mp hRcmp) hR_ne
          have hRm_in : ∀ x ∈ Rm.reverse, m < x ∧ x ≤ M - 1 := fun x hx => by
            have hx' := List.mem_reverse.mp hx
            have hxl : x ∈ l := by rw [hl_lm]; simp [Rm, hx']
            have hxRM : x ∈ RM := by
              have h1 := congrArg List.length hl_lm
              have h2 := congrArg List.length hl_lM
              simp only [List.length_append, List.length_singleton] at h1 h2
              have hd := congrArg (List.drop (l.length - Rm.length)) (hl_lM.symm.trans hl_lm)
              rw [List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append,
                List.drop_left' (by simp; omega)] at hd
              rw [← hd] at hx'; exact List.mem_of_mem_drop hx'
            have h1 := seqMin_le_of_mem hxl
            have h2 := le_seqMax_of_mem hxl
            have h3 := hRm_not x hx'
            have h4 := hRM_not x hxRM
            omega
          have hRm_mem : typicalRightMin m Rm ∈ (enumLeftMin m (M - 1)).image List.reverse :=
            Finset.mem_image.mpr ⟨_, (typicalLeft_mem_enum Rm.reverse.length).1 Rm.reverse m (M - 1) le_rfl hRm_in, rfl⟩
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(typicalLeftMin Lm m, typicalRightMin m Rm),
              Finset.mem_product.mpr ⟨hLm_mem, hRm_mem⟩, rfl⟩))
      · have hLM_lt : LM.length < Lm.length := lt_of_le_of_ne (not_lt.mp hLcmp) hL_ne.symm
        have hLM_in : ∀ x ∈ LM, m + 1 ≤ x ∧ x < M := fun x hx => by
          have hxl : x ∈ l := by rw [hl_fM]; simp [LM, hx]
          have hxLm : x ∈ Lm := by
            have ht := congrArg (List.take LM.length) (hl_fM.symm.trans hl_fm)
            rw [List.append_assoc, List.take_left' rfl, List.append_assoc,
              List.take_append_of_le_length (le_of_lt hLM_lt)] at ht
            rw [ht] at hx; exact List.mem_of_mem_take hx
          have h1 := seqMin_le_of_mem hxl
          have h2 := le_seqMax_of_mem hxl
          have h3 := hLm_not x hxLm
          have h4 := hLM_not x hx
          omega
        have hLM_mem : typicalLeftMax LM M ∈ enumLeftMax (m + 1) M :=
          (typicalLeft_mem_enum LM.length).2 LM (m + 1) M le_rfl hLM_in
        simp only [hLcmp, ↓reduceIte]
        by_cases hRcmp : Rm.length < RM.length
        · simp only [hRcmp, ↓reduceIte]
          have hRm_in : ∀ x ∈ Rm.reverse, m < x ∧ x ≤ M - 1 := fun x hx => by
            have hx' := List.mem_reverse.mp hx
            have hxl : x ∈ l := by rw [hl_lm]; simp [Rm, hx']
            have hxRM : x ∈ RM := by
              have h1 := congrArg List.length hl_lm
              have h2 := congrArg List.length hl_lM
              simp only [List.length_append, List.length_singleton] at h1 h2
              have hd := congrArg (List.drop (l.length - Rm.length)) (hl_lM.symm.trans hl_lm)
              rw [List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append,
                List.drop_left' (by simp; omega)] at hd
              rw [← hd] at hx'; exact List.mem_of_mem_drop hx'
            have h1 := seqMin_le_of_mem hxl
            have h2 := le_seqMax_of_mem hxl
            have h3 := hRm_not x hx'
            have h4 := hRM_not x hxRM
            omega
          have hRm_mem : typicalRightMin m Rm ∈ (enumLeftMin m (M - 1)).image List.reverse :=
            Finset.mem_image.mpr ⟨_, (typicalLeft_mem_enum Rm.reverse.length).1 Rm.reverse m (M - 1) le_rfl hRm_in, rfl⟩
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(typicalLeftMax LM M, typicalRightMin m Rm),
              Finset.mem_product.mpr ⟨hLM_mem, hRm_mem⟩, rfl⟩)))
        · simp only [hRcmp, ↓reduceIte]
          have hRM_lt : RM.length < Rm.length := lt_of_le_of_ne (not_lt.mp hRcmp) hR_ne.symm
          have hRM_in : ∀ x ∈ RM.reverse, m + 1 ≤ x ∧ x < M := fun x hx => by
            have hx' := List.mem_reverse.mp hx
            have hxl : x ∈ l := by rw [hl_lM]; simp [RM, hx']
            have hxRm : x ∈ Rm := by
              have h1 := congrArg List.length hl_lm
              have h2 := congrArg List.length hl_lM
              simp only [List.length_append, List.length_singleton] at h1 h2
              have hd := congrArg (List.drop (l.length - RM.length)) (hl_lm.symm.trans hl_lM)
              rw [List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append,
                List.drop_left' (by simp; omega)] at hd
              rw [← hd] at hx'; exact List.mem_of_mem_drop hx'
            have h1 := seqMin_le_of_mem hxl
            have h2 := le_seqMax_of_mem hxl
            have h3 := hRm_not x hxRm
            have h4 := hRM_not x hx'
            omega
          have hRM_mem : typicalRightMax M RM ∈ (enumLeftMax (m + 1) M).image List.reverse :=
            Finset.mem_image.mpr ⟨_, (typicalLeft_mem_enum RM.reverse.length).2 RM.reverse (m + 1) M le_rfl hRM_in, rfl⟩
          exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(typicalLeftMax LM M, typicalRightMax M RM),
              Finset.mem_product.mpr ⟨hLM_mem, hRM_mem⟩, rfl⟩)

/-- **Counting bound (`[BK96, Lemma 3.5]`):** the number of typical sequences over `{0, …, k}`
satisfies `3 * (allTypicalSeqs k).card ≤ 8 * 2 ^ (2 * k)` (i.e., `≤ (8 / 3) * 2 ^ (2 * k)`). -/
theorem allTypicalSeqs_card_bound (k : ℕ) :
    3 * (allTypicalSeqs k).card ≤ 8 * 2 ^ (2 * k) := by
  have h1 : (allTypicalSeqs k).card ≤ (k + 1) +
      ∑ m ∈ Finset.range (k + 1), ∑ M ∈ Finset.Icc (m + 1) k, 4 ^ (M - m) := by
    rw [allTypicalSeqs]
    refine le_trans (Finset.card_union_le _ _) ?_
    refine Nat.add_le_add (le_trans Finset.card_image_le (by simp)) ?_
    refine le_trans Finset.card_biUnion_le ?_
    refine Finset.sum_le_sum fun m _ => le_trans Finset.card_biUnion_le ?_
    refine Finset.sum_le_sum fun M hM => ?_
    have hmM : m + 1 ≤ M := (Finset.mem_Icc.mp hM).1
    have hLmin : (enumLeftMin m (M - 1)).card ≤ 2 ^ (M - 1 - m) :=
      (enumLeft_card_le (M - 1 - m)).1 m (M - 1) le_rfl
    have hLmax : (enumLeftMax (m + 1) M).card ≤ 2 ^ (M - (m + 1)) :=
      (enumLeft_card_le (M - (m + 1))).2 (m + 1) M le_rfl
    have hRmin : ((enumLeftMin m (M - 1)).image List.reverse).card ≤ 2 ^ (M - 1 - m) :=
      le_trans Finset.card_image_le hLmin
    have hRmax : ((enumLeftMax (m + 1) M).image List.reverse).card ≤ 2 ^ (M - (m + 1)) :=
      le_trans Finset.card_image_le hLmax
    have hpow : 2 ^ (M - 1 - m) * 2 ^ (M - 1 - m) = 4 ^ (M - 1 - m) := by
      rw [← Nat.mul_pow]
    have hpow4 : 4 * 4 ^ (M - 1 - m) = 4 ^ (M - m) := by
      have hsub : M - m = (M - 1 - m) + 1 := by omega
      rw [hsub, pow_succ, Nat.mul_comm]
    have hEq_sub : M - (m + 1) = M - 1 - m := by omega
    rw [hEq_sub] at hLmax hRmax
    dsimp only
    calc
      _ ≤ ((enumLeftMin m (M - 1) ×ˢ (enumLeftMax (m + 1) M).image List.reverse).image fun p => p.1 ++ p.2).card +
          ((enumLeftMax (m + 1) M ×ˢ (enumLeftMin m (M - 1)).image List.reverse).image fun p => p.1 ++ p.2).card +
          ((enumLeftMin m (M - 1) ×ˢ (enumLeftMin m (M - 1)).image List.reverse).image fun p => p.1 ++ [M] ++ p.2).card +
          ((enumLeftMax (m + 1) M ×ˢ (enumLeftMax (m + 1) M).image List.reverse).image fun p => p.1 ++ [m] ++ p.2).card := by
            have u1 := Finset.card_union_le
              (((enumLeftMin m (M - 1) ×ˢ (enumLeftMax (m + 1) M).image List.reverse).image fun p => p.1 ++ p.2) ∪
               ((enumLeftMax (m + 1) M ×ˢ (enumLeftMin m (M - 1)).image List.reverse).image fun p => p.1 ++ p.2) ∪
               ((enumLeftMin m (M - 1) ×ˢ (enumLeftMin m (M - 1)).image List.reverse).image fun p => p.1 ++ [M] ++ p.2))
              ((enumLeftMax (m + 1) M ×ˢ (enumLeftMax (m + 1) M).image List.reverse).image fun p => p.1 ++ [m] ++ p.2)
            have u2 := Finset.card_union_le
              (((enumLeftMin m (M - 1) ×ˢ (enumLeftMax (m + 1) M).image List.reverse).image fun p => p.1 ++ p.2) ∪
               ((enumLeftMax (m + 1) M ×ˢ (enumLeftMin m (M - 1)).image List.reverse).image fun p => p.1 ++ p.2))
              ((enumLeftMin m (M - 1) ×ˢ (enumLeftMin m (M - 1)).image List.reverse).image fun p => p.1 ++ [M] ++ p.2)
            have u3 := Finset.card_union_le
              ((enumLeftMin m (M - 1) ×ˢ (enumLeftMax (m + 1) M).image List.reverse).image fun p => p.1 ++ p.2)
              ((enumLeftMax (m + 1) M ×ˢ (enumLeftMin m (M - 1)).image List.reverse).image fun p => p.1 ++ p.2)
            omega
      _ ≤ 2 ^ (M - 1 - m) * 2 ^ (M - 1 - m) + 2 ^ (M - 1 - m) * 2 ^ (M - 1 - m) +
          2 ^ (M - 1 - m) * 2 ^ (M - 1 - m) + 2 ^ (M - 1 - m) * 2 ^ (M - 1 - m) := by
            have c1 : ((enumLeftMin m (M - 1) ×ˢ (enumLeftMax (m + 1) M).image List.reverse).image fun p => p.1 ++ p.2).card ≤
                2 ^ (M - 1 - m) * 2 ^ (M - 1 - m) :=
              le_trans Finset.card_image_le (by rw [Finset.card_product]; exact Nat.mul_le_mul hLmin hRmax)
            have c2 : ((enumLeftMax (m + 1) M ×ˢ (enumLeftMin m (M - 1)).image List.reverse).image fun p => p.1 ++ p.2).card ≤
                2 ^ (M - 1 - m) * 2 ^ (M - 1 - m) :=
              le_trans Finset.card_image_le (by rw [Finset.card_product]; exact Nat.mul_le_mul hLmax hRmin)
            have c3 : ((enumLeftMin m (M - 1) ×ˢ (enumLeftMin m (M - 1)).image List.reverse).image fun p => p.1 ++ [M] ++ p.2).card ≤
                2 ^ (M - 1 - m) * 2 ^ (M - 1 - m) :=
              le_trans Finset.card_image_le (by rw [Finset.card_product]; exact Nat.mul_le_mul hLmin hRmin)
            have c4 : ((enumLeftMax (m + 1) M ×ˢ (enumLeftMax (m + 1) M).image List.reverse).image fun p => p.1 ++ [m] ++ p.2).card ≤
                2 ^ (M - 1 - m) * 2 ^ (M - 1 - m) :=
              le_trans Finset.card_image_le (by rw [Finset.card_product]; exact Nat.mul_le_mul hLmax hRmax)
            omega
      _ = 4 ^ (M - m) := by omega
  -- Bound the double sum by induction on `k`: `9 * S(k) ≤ 16 * 4 ^ k ≤ 24 * 4 ^ k`!
  have hsum_bound : ∀ n : ℕ,
      3 * ((n + 1) + ∑ m ∈ Finset.range (n + 1), ∑ M ∈ Finset.Icc (m + 1) n, 4 ^ (M - m)) ≤
        8 * 4 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      -- Split off `M = n + 1` in each inner sum (and `m = n + 1` contributes `0`)!
      have hsplit : ∑ m ∈ Finset.range (n + 2), ∑ M ∈ Finset.Icc (m + 1) (n + 1), 4 ^ (M - m) =
          (∑ m ∈ Finset.range (n + 1), ∑ M ∈ Finset.Icc (m + 1) n, 4 ^ (M - m)) +
          ∑ m ∈ Finset.range (n + 1), 4 ^ (n + 1 - m) := by
        rw [Finset.sum_range_succ]
        have hlast : Finset.Icc (n + 2) (n + 1) = ∅ := Finset.Icc_eq_empty (by omega)
        simp only [hlast, Finset.sum_empty, add_zero]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm' : m ≤ n := by rw [Finset.mem_range] at hm; omega
        have hIcc : Finset.Icc (m + 1) (n + 1) = insert (n + 1) (Finset.Icc (m + 1) n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), add_comm]
      have hgeom4 : ∀ t : ℕ, 3 * (∑ m ∈ Finset.range t, 4 ^ (t - m)) + 4 = 4 * 4 ^ t := by
        intro t
        induction t with
        | zero => simp
        | succ t iht =>
          rw [Finset.sum_range_succ]
          have hshift : ∀ r : ℕ, r ≤ t →
              ∑ m ∈ Finset.range r, 4 ^ (t + 1 - m) = 4 * ∑ m ∈ Finset.range r, 4 ^ (t - m) := by
            intro r hr
            induction r with
            | zero => simp
            | succ r' ihr =>
              rw [Finset.sum_range_succ, Finset.sum_range_succ, ihr (by omega),
                show t + 1 - r' = (t - r') + 1 by omega, pow_succ]
              omega
          rw [hshift t le_rfl]
          have hp4t : 4 ^ (t + 1) = 4 * 4 ^ t := by rw [pow_succ, Nat.mul_comm]
          simp only [show t + 1 - t = 1 by omega, pow_one]
          omega
      rw [hsplit]
      have hg := hgeom4 (n + 1)
      have hp4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [pow_succ, Nat.mul_comm]
      have hp4_pos : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by omega)
      omega
  have h24 : 2 ^ (2 * k) = 4 ^ k := by rw [pow_mul]; rfl
  rw [h24]
  exact le_trans (Nat.mul_le_mul_left 3 h1) (hsum_bound k)

/-! ### Computable bounded sum enumeration (`typicalSums`, `[BK96, §3]`) -/

/-- All non-simultaneously-stuttering interleaving sums of two lists `s, t`. -/
def rawSeqSums : List ℕ → List ℕ → List (List ℕ)
  | [], [] => [[]]
  | [], _ => []
  | _, [] => []
  | [x], [y] => [[x + y]]
  | [x], y :: y' :: ys => (rawSeqSums [x] (y' :: ys)).map ((x + y) :: ·)
  | x :: x' :: xs, [y] => (rawSeqSums (x' :: xs) [y]).map ((x + y) :: ·)
  | x :: x' :: xs, y :: y' :: ys =>
      ((rawSeqSums (x' :: xs) (y :: y' :: ys)).map ((x + y) :: ·)) ++
      ((rawSeqSums (x :: x' :: xs) (y' :: ys)).map ((x + y) :: ·)) ++
      ((rawSeqSums (x' :: xs) (y' :: ys)).map ((x + y) :: ·))
termination_by s t => s.length + t.length

lemma rawSeqSums_sound {s t c : List ℕ} (hc : c ∈ rawSeqSums s t) : IsSeqSum s t c := by
  match s, t with
  | [], [] =>
    simp only [rawSeqSums, List.mem_singleton] at hc
    subst hc; exact ⟨[], [], .nil, .nil, rfl, rfl⟩
  | [], _ :: _ => simp [rawSeqSums] at hc
  | _ :: _, [] => simp [rawSeqSums] at hc
  | [x], [y] =>
    simp only [rawSeqSums, List.mem_singleton] at hc
    subst hc
    exact ⟨[x], [y], isExtension_refl [x], isExtension_refl [y], rfl, rfl⟩
  | [x], y :: y' :: ys =>
    simp only [rawSeqSums, List.mem_map] at hc
    rcases hc with ⟨c', hc', rfl⟩
    obtain ⟨a, b, ha, hb, hlen, rfl⟩ := rawSeqSums_sound hc'
    obtain ⟨k, hk, rfl⟩ := isExtension_replicate_left (k := 1) (by omega) ha
    refine ⟨List.replicate (k + 1) x, y :: b,
      isExtension_singleton (by omega),
      IsExtension.cons (k := 1) (by omega) hb,
      by simp at hlen ⊢; omega, ?_⟩
    simp [List.replicate_succ]
  | x :: x' :: xs, [y] =>
    simp only [rawSeqSums, List.mem_map] at hc
    rcases hc with ⟨c', hc', rfl⟩
    obtain ⟨a, b, ha, hb, hlen, rfl⟩ := rawSeqSums_sound hc'
    obtain ⟨k, hk, rfl⟩ := isExtension_replicate_left (k := 1) (by omega) hb
    refine ⟨x :: a, List.replicate (k + 1) y,
      IsExtension.cons (k := 1) (by omega) ha,
      isExtension_singleton (by omega),
      by simp at hlen ⊢; omega, ?_⟩
    simp [List.replicate_succ]
  | x :: x' :: xs, y :: y' :: ys =>
    simp only [rawSeqSums, List.mem_append, List.mem_map] at hc
    rcases hc with (⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩) | ⟨c', hc', rfl⟩
    · obtain ⟨a, b, ha, hb, hlen, rfl⟩ := rawSeqSums_sound hc'
      cases hb with
      | cons hk hb' =>
        rename_i k b'
        refine ⟨x :: a, List.replicate (k + 1) y ++ b',
          IsExtension.cons (k := 1) (by omega) ha,
          IsExtension.cons (by omega) hb',
          by simp at hlen ⊢; omega, ?_⟩
        simp [List.replicate_succ]
    · obtain ⟨a, b, ha, hb, hlen, rfl⟩ := rawSeqSums_sound hc'
      cases ha with
      | cons hk ha' =>
        rename_i k a'
        refine ⟨List.replicate (k + 1) x ++ a', y :: b,
          IsExtension.cons (by omega) ha',
          IsExtension.cons (k := 1) (by omega) hb,
          by simp at hlen ⊢; omega, ?_⟩
        simp [List.replicate_succ]
    · obtain ⟨a, b, ha, hb, hlen, rfl⟩ := rawSeqSums_sound hc'
      refine ⟨x :: a, y :: b,
        IsExtension.cons (k := 1) (by omega) ha,
        IsExtension.cons (k := 1) (by omega) hb,
        by simp [hlen], rfl⟩
termination_by s.length + t.length

lemma rawSeqSums_complete {s t a b : List ℕ}
    (ha : IsExtension s a) (hb : IsExtension t b) (hlen : a.length = b.length) :
    ∃ c' ∈ rawSeqSums s t, IsExtension c' (List.zipWith (· + ·) a b) := by
  suffices h : ∀ n : ℕ, ∀ s t a b : List ℕ, a.length ≤ n →
      IsExtension s a → IsExtension t b → a.length = b.length →
      ∃ c' ∈ rawSeqSums s t, IsExtension c' (List.zipWith (· + ·) a b) from
    h a.length s t a b le_rfl ha hb hlen
  intro n
  induction n with
  | zero =>
    intro s t a b ha_len ha hb hlen
    have ha0 : a = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero ha_len)
    have hb0 : b = [] := List.eq_nil_of_length_eq_zero (by rw [← hlen, ha0]; rfl)
    subst ha0; subst hb0
    rw [isExtension_nil_right ha, isExtension_nil_right hb]
    exact ⟨[], by simp [rawSeqSums], .nil⟩
  | succ n ih =>
    intro s t a b ha_len ha hb hlen
    cases ha with
    | nil =>
      have hb0 : b = [] := List.eq_nil_of_length_eq_zero hlen.symm
      subst hb0; rw [isExtension_nil_right hb]
      exact ⟨[], by simp [rawSeqSums], .nil⟩
    | cons hk₁ ha' =>
      cases hb with
      | nil => simp at hlen; omega
      | cons hk₂ hb' =>
        rename_i x k₁ xs a' y k₂ ys b'
        have hlen' : k₁ + a'.length = k₂ + b'.length := by simpa using hlen
        have ha_len' : k₁ + a'.length ≤ n + 1 := by simpa using ha_len
        have hzip_rep : ∀ m, List.zipWith (· + ·) (List.replicate m x) (List.replicate m y) =
            List.replicate m (x + y) := by
          intro m; induction m with
          | zero => rfl
          | succ m' ihm => simp [List.replicate_succ, ihm]
        by_cases hcmp : k₁ = k₂
        · subst hcmp
          have hlen_ab : a'.length = b'.length := by omega
          cases xs with
          | nil =>
            have ha0 : a' = [] := isExtension_nil_left ha'
            subst ha0
            have hb0 : b' = [] := List.eq_nil_of_length_eq_zero hlen_ab.symm
            subst hb0
            have hys0 : ys = [] := isExtension_nil_right hb'
            subst hys0
            refine ⟨[x + y], by simp [rawSeqSums], ?_⟩
            simp only [List.append_nil, hzip_rep]
            exact isExtension_singleton hk₁
          | cons x' xs' =>
            cases ys with
            | nil =>
              have hb0 : b' = [] := isExtension_nil_left hb'
              have ha0 : a' = [] := List.eq_nil_of_length_eq_zero (by rw [hlen_ab, hb0]; rfl)
              exact absurd (isExtension_nil_right (ha0 ▸ ha')) (List.cons_ne_nil _ _)
            | cons y' ys' =>
              obtain ⟨c', hc', hext⟩ := ih _ _ a' b' (by omega) ha' hb' hlen_ab
              refine ⟨(x + y) :: c', ?_, ?_⟩
              · rw [rawSeqSums]
                exact List.mem_append_right _ (List.mem_map.mpr ⟨c', hc', rfl⟩)
              · rw [List.zipWith_append (by simp), hzip_rep]
                exact IsExtension.cons hk₁ hext
        · by_cases hlt : k₁ < k₂
          · -- `a'` aligns with `replicate (k₂ - k₁) y ++ b' ∈ E(y :: ys)`!
            have hlen_sub : a'.length = (List.replicate (k₂ - k₁) y ++ b').length := by simp; omega
            have hne_a' : a' ≠ [] := by intro h; rw [h] at hlen_sub; simp at hlen_sub; omega
            cases xs with
            | nil => exact absurd (isExtension_nil_left ha') hne_a'
            | cons x' xs' =>
              have hb_rem : IsExtension (y :: ys) (List.replicate (k₂ - k₁) y ++ b') :=
                IsExtension.cons (by omega) hb'
              obtain ⟨c', hc', hext⟩ := ih _ _ a' _ (by omega) ha' hb_rem hlen_sub
              have hrep_split : List.replicate k₂ y = List.replicate k₁ y ++ List.replicate (k₂ - k₁) y := by
                rw [← List.replicate_add]; congr 1; omega
              have hzip_eq : List.zipWith (· + ·) (List.replicate k₁ x ++ a') (List.replicate k₂ y ++ b') =
                  List.replicate k₁ (x + y) ++ List.zipWith (· + ·) a' (List.replicate (k₂ - k₁) y ++ b') := by
                rw [hrep_split, List.append_assoc, List.zipWith_append (by simp), hzip_rep]
              refine ⟨(x + y) :: c', ?_, hzip_eq ▸ IsExtension.cons hk₁ hext⟩
              cases ys with
              | nil => rw [rawSeqSums]; exact List.mem_map.mpr ⟨c', hc', rfl⟩
              | cons y' ys' =>
                rw [rawSeqSums]
                exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨c', hc', rfl⟩))
          · -- `k₂ < k₁`: `replicate (k₁ - k₂) x ++ a' ∈ E(x :: xs)` aligns with `b'`!
            have hgt : k₂ < k₁ := by omega
            have hlen_sub : (List.replicate (k₁ - k₂) x ++ a').length = b'.length := by simp; omega
            have hne_b' : b' ≠ [] := by intro h; rw [h] at hlen_sub; simp at hlen_sub; omega
            cases ys with
            | nil => exact absurd (isExtension_nil_left hb') hne_b'
            | cons y' ys' =>
              have ha_rem : IsExtension (x :: xs) (List.replicate (k₁ - k₂) x ++ a') :=
                IsExtension.cons (by omega) ha'
              obtain ⟨c', hc', hext⟩ := ih _ _ _ b' (by simp; omega) ha_rem hb' hlen_sub
              have hrep_split : List.replicate k₁ x = List.replicate k₂ x ++ List.replicate (k₁ - k₂) x := by
                rw [← List.replicate_add]; congr 1; omega
              have hzip_eq : List.zipWith (· + ·) (List.replicate k₁ x ++ a') (List.replicate k₂ y ++ b') =
                  List.replicate k₂ (x + y) ++ List.zipWith (· + ·) (List.replicate (k₁ - k₂) x ++ a') b' := by
                rw [hrep_split, List.append_assoc, List.zipWith_append (by simp), hzip_rep]
              refine ⟨(x + y) :: c', ?_, hzip_eq ▸ IsExtension.cons hk₂ hext⟩
              cases xs with
              | nil => rw [rawSeqSums]; exact List.mem_map.mpr ⟨c', hc', rfl⟩
              | cons x' xs' =>
                rw [rawSeqSums]
                exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨c', hc', rfl⟩))

/-- Computable finite set of all typical sequences `τ(c)` attainable as `c ∈ s ⊕ t` with all
entries bounded by `bound`. -/
def typicalSums (s t : List ℕ) (bound : ℕ) : Finset (List ℕ) :=
  ((rawSeqSums s t).filter fun c => c.all (· ≤ bound)).map typicalSeq |>.toFinset

theorem mem_typicalSums_iff {s t u : List ℕ} {bound : ℕ} :
    u ∈ typicalSums s t bound ↔
      ∃ c, IsSeqSum s t c ∧ (∀ x ∈ c, x ≤ bound) ∧ u = typicalSeq c := by
  simp only [typicalSums, List.mem_toFinset, List.mem_map, List.mem_filter, List.all_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨c, ⟨hc_raw, hc_bd⟩, rfl⟩
    exact ⟨c, rawSeqSums_sound hc_raw, hc_bd, rfl⟩
  · rintro ⟨c, ⟨a, b, ha, hb, hlen, rfl⟩, hc_bd, rfl⟩
    obtain ⟨c', hc'_raw, hext⟩ := rawSeqSums_complete ha hb hlen
    refine ⟨c', ⟨hc'_raw, fun x hx => hc_bd x ((isExtension_mem_iff hext x).mpr hx)⟩,
      (typicalSeq_of_isExtension hext).symm⟩

end TypicalSeqBK96

end MinorDecomp.Dyn
