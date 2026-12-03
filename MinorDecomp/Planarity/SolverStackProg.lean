module

public import MinorDecomp.Planarity.LowptProg
public import MinorDecomp.Planarity.SolverCorrect

/-!
# Linear-time conflict-pair stack operations on the word RAM

This file implements the conflict-pair stack primitives of Brandes' constraint solver
(`SolverMath.lean`, Algorithms 3–5) on the word RAM:

* `hasAboveProc`: `O(1)` check of `intervalHasAbove D l bound` via the interval's top endpoint `hi`.
* `hasAtLeastProc`: `O(1)` check of `l.any (retH ≥ h)` via the interval's top endpoint `hi`.
* `linkIntervalsProc`: `O(1)` implementation of `Solver.linkIntervals`.
* `trimIntervalProc`: trims a single sorted `ref`-chain interval `l` to `l.filter (retH < h)` in
  `O(l.length - l'.length + 1)` time.
* `trimStackProc`: implements `Solver.trimStack` in `O(Δpairs + Δedges + 1)` time.
* `collapseChildProc`: implements `Solver.collapseChild` in `O(Se.length + 1)` time.
* `mergeOntoStackProc`: implements `Solver.mergeOntoStack` in `O(Δpairs + 1)` time.
* `mergeSiblingProc`: implements `Solver.mergeSibling` in `O(Δpairs + 1)` time.

The stack is stored bottom-first in four parallel arrays `(sLLo, sLHi, sRLo, sRHi)` of length `G.m`,
using `G.m` as the sentinel for an empty interval. The signed reference forest `F : SignForest` is
stored in two arrays `(ref, flip)` of length `G.m`, with `G.m` encoding `none`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std
open MinorDecomp.Planarity.Solver

namespace MinorDecomp.Planarity

/-! ## 1. Pure list encodings and `StackRep` -/

/-- Array encoding of `F.ref` on `0, …, m - 1`, using `m` for `none`. -/
def refList (m : ℕ) (F : SignForest) : List ℕ :=
  (List.range m).map fun b => (F.ref b).getD m

/-- Array encoding of `F.flip` on `0, …, m - 1` (`0` = `false`, `1` = `true`). -/
def flipList (m : ℕ) (F : SignForest) : List ℕ :=
  (List.range m).map fun b => (F.flip b).toNat

/-- Array encoding of `side` (`0` = `false`, `1` = `true`) on `0, …, m - 1`. -/
def sideList (m : ℕ) (side : ℕ → Bool) : List ℕ :=
  (List.range m).map fun b => (side b).toNat

theorem length_refList (m : ℕ) (F : SignForest) : (refList m F).length = m := by
  simp [refList]

theorem length_flipList (m : ℕ) (F : SignForest) : (flipList m F).length = m := by
  simp [flipList]

theorem length_sideList (m : ℕ) (side : ℕ → Bool) : (sideList m side).length = m := by
  simp [sideList]

attribute [sep_len] length_refList length_flipList length_sideList

theorem refList_getElem {m b : ℕ} (F : SignForest) (hb : b < m) :
    (refList m F)[b]'(by rw [length_refList]; exact hb) = (F.ref b).getD m := by
  simp [refList]

theorem refList_set_link {m b r : ℕ} (F : SignForest) (fl : Bool) (hb : b < m) :
    (refList m F).set b r = refList m (F.link b r fl) := by
  apply List.ext_getElem (by simp [refList])
  intro i hi _
  rw [List.length_set, length_refList] at hi
  by_cases h : i = b
  · subst h; simp [refList, SignForest.link]
  · simp [refList, SignForest.link, List.getElem_set_ne (Ne.symm h), h]

theorem flipList_set_link {m b r : ℕ} (F : SignForest) (fl : Bool) (hb : b < m) :
    (flipList m F).set b fl.toNat = flipList m (F.link b r fl) := by
  apply List.ext_getElem (by simp [flipList])
  intro i hi _
  rw [List.length_set, length_flipList] at hi
  by_cases h : i = b
  · subst h; simp [flipList, SignForest.link]
  · simp [flipList, SignForest.link, List.getElem_set_ne (Ne.symm h), h]

/-- Bottom endpoint of an interval `l`, or sentinel `m` when `l = []`. -/
def intLo (m : ℕ) (l : List ℕ) : ℕ := l.head?.getD m

/-- Top endpoint of an interval `l`, or sentinel `m` when `l = []`. -/
def intHi (m : ℕ) (l : List ℕ) : ℕ := l.getLast?.getD m

theorem intLo_nil (m : ℕ) : intLo m [] = m := rfl
theorem intHi_nil (m : ℕ) : intHi m [] = m := rfl

theorem intLo_eq_m_iff {m : ℕ} {l : List ℕ} (hlt : ∀ x ∈ l, x < m) :
    intLo m l = m ↔ l = [] := by
  cases l with
  | nil => simp [intLo]
  | cons a as =>
    have ha : a < m := hlt a (List.mem_cons_self ..)
    simp [intLo]; wr_omega

theorem intHi_eq_m_iff {m : ℕ} {l : List ℕ} (hlt : ∀ x ∈ l, x < m) :
    intHi m l = m ↔ l = [] := by
  cases l with
  | nil => simp [intHi]
  | cons a as =>
    have hne : a :: as ≠ [] := List.cons_ne_nil a as
    have hlast_lt : (a :: as).getLast hne < m := hlt _ (List.getLast_mem hne)
    simp only [intHi, List.getLast?_eq_some_getLast hne, Option.getD_some]
    constructor
    · intro h; wr_omega
    · intro h; exact nomatch h

theorem intLo_lt_iff {m : ℕ} {l : List ℕ} (hlt : ∀ x ∈ l, x < m) :
    intLo m l < m ↔ l ≠ [] := by
  cases l with
  | nil => simp [intLo]
  | cons a as =>
    have ha : a < m := hlt a (List.mem_cons_self ..)
    simp [intLo, ha]

theorem intHi_lt_iff {m : ℕ} {l : List ℕ} (hlt : ∀ x ∈ l, x < m) :
    intHi m l < m ↔ l ≠ [] := by
  cases l with
  | nil => simp [intHi]
  | cons a as =>
    have hne : a :: as ≠ [] := List.cons_ne_nil a as
    have hlast_lt : (a :: as).getLast hne < m := hlt _ (List.getLast_mem hne)
    simp [intHi, List.getLast?_eq_some_getLast hne, hlast_lt]

theorem intLo_append {m : ℕ} {l₁ l₂ : List ℕ} (hlt₁ : ∀ x ∈ l₁, x < m) :
    intLo m (l₁ ++ l₂) = if intLo m l₁ < m then intLo m l₁ else intLo m l₂ := by
  cases l₁ with
  | nil => simp [intLo]
  | cons a as =>
    have ha : a < m := hlt₁ a (List.mem_cons_self ..)
    simp [intLo, ha]

theorem intHi_append {m : ℕ} {l₁ l₂ : List ℕ} (hlt₂ : ∀ x ∈ l₂, x < m) :
    intHi m (l₁ ++ l₂) = if intLo m l₂ < m then intHi m l₂ else intHi m l₁ := by
  cases l₂ with
  | nil => simp [intLo, intHi]
  | cons b bs =>
    have hb : b < m := hlt₂ b (List.mem_cons_self ..)
    have hne : b :: bs ≠ [] := List.cons_ne_nil b bs
    have hne2 : l₁ ++ b :: bs ≠ [] := List.append_ne_nil_of_right_ne_nil l₁ hne
    have hlast_eq : (l₁ ++ b :: bs).getLast hne2 = (b :: bs).getLast hne :=
      List.getLast_append_of_ne_nil hne2 hne
    simp only [intLo, intHi, List.head?_cons, Option.getD_some, hb, ↓reduceIte,
      List.getLast?_eq_some_getLast hne, List.getLast?_eq_some_getLast hne2, hlast_eq]

/-- Bottom-first array representation of a top-first conflict-pair stack `S` in four arrays of
length `m`. -/
def StackRep (m : ℕ) (S : List MPair) (lLo lHi rLo rHi : List ℕ) : Prop :=
  lLo.length = m ∧ lHi.length = m ∧ rLo.length = m ∧ rHi.length = m ∧
  S.length ≤ m ∧
  ∀ (i : ℕ) (hi : i < S.length),
    let P := S.reverse[i]'(by simpa using hi)
    lLo.getD i 0 = intLo m P.L ∧ lHi.getD i 0 = intHi m P.L ∧
    rLo.getD i 0 = intLo m P.R ∧ rHi.getD i 0 = intHi m P.R

theorem StackRep.top_eq {m : ℕ} {P : MPair} {rest : List MPair} {lLo lHi rLo rHi : List ℕ}
    (h : StackRep m (P :: rest) lLo lHi rLo rHi) :
    rest.length < m ∧
    lLo[rest.length]'(by have := h.1; have := h.2.2.2.2.1; simp at this; wr_omega) = intLo m P.L ∧
    lHi[rest.length]'(by have := h.2.1; have := h.2.2.2.2.1; simp at this; wr_omega) = intHi m P.L ∧
    rLo[rest.length]'(by have := h.2.2.1; have := h.2.2.2.2.1; simp at this; wr_omega) = intLo m P.R ∧
    rHi[rest.length]'(by have := h.2.2.2.1; have := h.2.2.2.2.1; simp at this; wr_omega) = intHi m P.R := by
  have hle := h.2.2.2.2.1
  simp only [List.length_cons] at hle
  have hlt : rest.length < (P :: rest).length := by simp
  have hspec := h.2.2.2.2.2 rest.length hlt
  have hrev : (P :: rest).reverse[rest.length]'(by simp) = P := by
    simp [List.reverse_cons, List.getElem_append_right]
  rw [hrev] at hspec
  refine ⟨by wr_omega, ?_, ?_, ?_, ?_⟩
  · rw [← List.getD_eq_getElem _ 0]; exact hspec.1
  · rw [← List.getD_eq_getElem _ 0]; exact hspec.2.1
  · rw [← List.getD_eq_getElem _ 0]; exact hspec.2.2.1
  · rw [← List.getD_eq_getElem _ 0]; exact hspec.2.2.2

theorem StackRep.pop {m : ℕ} {P : MPair} {rest : List MPair} {lLo lHi rLo rHi : List ℕ}
    (h : StackRep m (P :: rest) lLo lHi rLo rHi) :
    StackRep m rest lLo lHi rLo rHi := by
  have hle := h.2.2.2.2.1
  simp only [List.length_cons] at hle
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by wr_omega, fun i hi => ?_⟩
  have hspec := h.2.2.2.2.2 i (by simp; wr_omega)
  have hrev : (P :: rest).reverse[i]'(by simp; wr_omega) = rest.reverse[i]'(by simpa using hi) := by
    simp only [List.reverse_cons]
    rw [List.getElem_append_left (by simpa using hi)]
  simpa only [hrev] using hspec

theorem StackRep.push {m : ℕ} {P : MPair} {rest : List MPair} {lLo lHi rLo rHi : List ℕ}
    (h : StackRep m rest lLo lHi rLo rHi) (hlt : rest.length < m) :
    StackRep m (P :: rest)
      (lLo.set rest.length (intLo m P.L)) (lHi.set rest.length (intHi m P.L))
      (rLo.set rest.length (intLo m P.R)) (rHi.set rest.length (intHi m P.R)) := by
  refine ⟨by simp [h.1], by simp [h.2.1], by simp [h.2.2.1], by simp [h.2.2.2.1],
    by simp; wr_omega, fun i hi => ?_⟩
  simp only [List.length_cons] at hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlti | rfl
  · have hrev : (P :: rest).reverse[i]'(by simp; wr_omega) = rest.reverse[i]'(by simpa using hlti) := by
      simp only [List.reverse_cons]
      rw [List.getElem_append_left (by simpa using hlti)]
    have hspec := h.2.2.2.2.2 i hlti
    have hne : rest.length ≠ i := by wr_omega
    simp only [hrev]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ (by simp [h.1]; wr_omega), List.getElem_set_ne hne,
        ← List.getD_eq_getElem _ 0]; exact hspec.1
    · rw [List.getD_eq_getElem _ _ (by simp [h.2.1]; wr_omega), List.getElem_set_ne hne,
        ← List.getD_eq_getElem _ 0]; exact hspec.2.1
    · rw [List.getD_eq_getElem _ _ (by simp [h.2.2.1]; wr_omega), List.getElem_set_ne hne,
        ← List.getD_eq_getElem _ 0]; exact hspec.2.2.1
    · rw [List.getD_eq_getElem _ _ (by simp [h.2.2.2.1]; wr_omega), List.getElem_set_ne hne,
        ← List.getD_eq_getElem _ 0]; exact hspec.2.2.2
  · have hrev : (P :: rest).reverse[rest.length]'(by simp) = P := by
      simp [List.reverse_cons, List.getElem_append_right]
    simp only [hrev]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ (by simp [h.1]; wr_omega), List.getElem_set_self]
    · rw [List.getD_eq_getElem _ _ (by simp [h.2.1]; wr_omega), List.getElem_set_self]
    · rw [List.getD_eq_getElem _ _ (by simp [h.2.2.1]; wr_omega), List.getElem_set_self]
    · rw [List.getD_eq_getElem _ _ (by simp [h.2.2.2.1]; wr_omega), List.getElem_set_self]

theorem StackRep.bottom_of_append {m : ℕ} {Scur Sanc : List MPair} {lLo lHi rLo rHi : List ℕ}
    (h : StackRep m (Scur ++ Sanc) lLo lHi rLo rHi) (hne : Scur ≠ []) :
    Sanc.length < m ∧
    lLo[Sanc.length]'(by
        have h1 := h.1; have h2 := h.2.2.2.2.1; rw [List.length_append] at h2
        have h3 := List.length_pos_of_ne_nil hne; wr_omega) =
      intLo m (Scur.getLast hne).L ∧
    rLo[Sanc.length]'(by
        have h1 := h.2.2.1; have h2 := h.2.2.2.2.1; rw [List.length_append] at h2
        have h3 := List.length_pos_of_ne_nil hne; wr_omega) =
      intLo m (Scur.getLast hne).R := by
  have hpos : 0 < Scur.length := List.length_pos_of_ne_nil hne
  have hle := h.2.2.2.2.1
  rw [List.length_append] at hle
  have hlt : Sanc.length < (Scur ++ Sanc).length := by rw [List.length_append]; wr_omega
  have hspec := h.2.2.2.2.2 Sanc.length hlt
  have hrev : (Scur ++ Sanc).reverse[Sanc.length]'(by simpa using hlt) = Scur.getLast hne := by
    simp only [List.reverse_append]
    rw [List.getElem_append_right (by simp)]
    simp only [List.length_reverse, Nat.sub_self, List.getElem_reverse]
    simp [List.getLast_eq_getElem hne]
  rw [hrev] at hspec
  refine ⟨by wr_omega, ?_, ?_⟩
  · rw [← List.getD_eq_getElem _ 0]; exact hspec.1
  · rw [← List.getD_eq_getElem _ 0]; exact hspec.2.2.1

/-- Nonempty pairs with distinct edges `< m` have `S.length ≤ (stackEdges S).length ≤ m`. -/
theorem stack_length_le_of_nodup {m : ℕ} {S : List MPair}
    (hne : ∀ P ∈ S, P.L ≠ [] ∨ P.R ≠ [])
    (hnd : (stackEdges S).Nodup)
    (hlt : ∀ x ∈ stackEdges S, x < m) :
    S.length ≤ (stackEdges S).length ∧ (stackEdges S).length ≤ m := by
  constructor
  · induction S with
    | nil => simp
    | cons P rest ih =>
      simp only [List.length_cons, stackEdges, List.flatMap_cons, List.length_append]
      have hP : 1 ≤ P.edges.length := by
        rcases hne P (List.mem_cons_self ..) with hL | hR
        · have := List.length_pos_of_ne_nil hL; simp [MPair.edges]; wr_omega
        · have := List.length_pos_of_ne_nil hR; simp [MPair.edges]; wr_omega
      have hih := ih (fun Q hQ => hne Q (List.mem_cons_of_mem _ hQ))
        (List.nodup_append.mp hnd).2.1
        (fun x hx => hlt x (by simp [stackEdges] at hx ⊢; exact Or.inr hx))
      simp only [stackEdges] at hih
      wr_omega
  · have hcard : (stackEdges S).toFinset.card ≤ (Finset.range m).card :=
      Finset.card_le_card fun x hx => Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx))
    rwa [List.toFinset_card_of_nodup hnd, Finset.card_range] at hcard

/-- Lightweight validity predicate for the ancestor stack frame sitting below `base`. -/
def AncStackOk (m : ℕ) (Sanc : List MPair) : Prop :=
  (∀ P ∈ Sanc, P.L ≠ [] ∨ P.R ≠ []) ∧
  (stackEdges Sanc).Nodup ∧
  (∀ x ∈ stackEdges Sanc, x < m)

theorem retH_lt_n {G : Graph} (hG : G.IsSimple) (D : DfsForest G) {b : ℕ} (hb : b < G.m) :
    retH D b < G.n :=
  D.height_lt_n hG (D.edge_lt hG hb).2.1

/-! ## 2. `hasAboveProc`, `hasAtLeastProc`, and `linkIntervalsProc` -/

wram_def hasAboveProc (ht, edst, lo, hi, bound, m) {
  if lo < m {
    d := mem[edst + hi]
    hd := mem[ht + d]
    if bound < hd {
      return 1
    } else {
      return 0
    }
  } else {
    return 0
  }
}

/-- Specification of `hasAboveProc`: decides `intervalHasAbove D l bound` in `O(1)` time. -/
def hasAboveSpec (w : ℕ) :
    Spec (Sigma fun G : Graph => DfsForest G × List ℕ × ℕ) where
  pre := fun ⟨G, D, l, bound⟩ args =>
    ⨆ (ht : ℕ) (edst : ℕ),
      ⌜args = [ht, edst, intLo G.m l, intHi G.m l, bound, G.m] ∧ G.IsSimple ∧
        SortedByH D l ∧ (∀ x ∈ l, x < G.m) ∧ 1 < 2 ^ w⌝ *
      Assn.list ht (heightList D) * Assn.list edst (edgeDstList D)
  post := fun ⟨G, D, l, bound⟩ args res =>
    ⨆ (ht : ℕ) (edst : ℕ),
      ⌜args = [ht, edst, intLo G.m l, intHi G.m l, bound, G.m] ∧
        res = (intervalHasAbove D l bound).toNat⌝ *
      Assn.list ht (heightList D) * Assn.list edst (edgeDstList D)

theorem hasAboveProc_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some hasAboveProc) :
    Meets w p f ((hasAboveSpec w).withCost fun _ _ => 30) := by
  sep_enter ⟨G, D, l, bound⟩ with hG hsort hlt hw
  sep_step -- if lo < m
  · have hne : l ≠ [] := (intLo_lt_iff hlt).mp hcond
    have hhi_eq : intHi G.m l = l.getLast hne := by
      simp [intHi, List.getLast?_eq_some_getLast hne]
    have hhi_lt : intHi G.m l < G.m := (intHi_lt_iff hlt).mpr hne
    sep_step -- d := mem[edst + hi]
    have hd_val : d = D.edgeDst (intHi G.m l) := by simp [hd, edgeDstList]
    have hd_lt : d < G.n := by rw [hd_val]; exact (D.edge_lt hG hhi_lt).2.1
    sep_step -- hd := mem[ht + d]
    have hhd_val : hd_1 = retH D (l.getLast hne) := by
      rw [hhd_1]; simp [heightList, hd_val, hhi_eq, retH]
    sep_step -- if bound < hd
    · sep_run
      have hab : intervalHasAbove D l bound = true :=
        (intervalHasAbove_iff_getLast hsort bound).mpr (by
          rw [List.getLast?_eq_some_getLast hne]; wr_omega)
      simp [hab]
    · sep_run
      have hab : intervalHasAbove D l bound = false := by
        cases h : intervalHasAbove D l bound
        · rfl
        · exfalso
          have hgt := (intervalHasAbove_iff_getLast hsort bound).mp h
          rw [List.getLast?_eq_some_getLast hne] at hgt; wr_omega
      simp [hab]
  · have hnil : l = [] := by
      by_contra hne
      exact absurd ((intLo_lt_iff hlt).mpr hne) (by wr_omega)
    sep_run
    subst hnil; rfl

/-- Whether an interval `l` has any edge with return height at least `h`. -/
def intervalHasAtLeast {G : Graph} (D : DfsForest G) (l : List ℕ) (h : ℕ) : Bool :=
  l.any fun b => decide (h ≤ retH D b)

theorem intervalHasAtLeast_iff_getLast {G : Graph} {D : DfsForest G} {l : List ℕ}
    (hs : SortedByH D l) (h : ℕ) :
    intervalHasAtLeast D l h = true ↔
      match l.getLast? with | none => False | some hi => h ≤ retH D hi := by
  unfold intervalHasAtLeast
  rw [List.any_eq_true]
  cases hlast : l.getLast? with
  | none =>
    have hnil := List.getLast?_eq_none_iff.mp hlast; subst hnil; simp
  | some hi =>
    have hi_mem := List.mem_of_getLast? hlast
    constructor
    · rintro ⟨b, hb, hge⟩
      have hge' : h ≤ retH D b := of_decide_eq_true hge
      have hne : l ≠ [] := fun h0 => by simp [h0] at hlast
      have hlast_eq : l.getLast hne = hi := by
        rw [List.getLast?_eq_some_getLast hne] at hlast; injection hlast
      have hle : retH D b ≤ retH D hi := by
        rw [← hlast_eq]
        clear hlast hlast_eq hi_mem hge hge'
        induction l with
        | nil => exact absurd rfl hne
        | cons a as ih =>
          cases as with
          | nil => simp at hb; subst hb; exact le_rfl
          | cons c cs =>
            obtain ⟨ha, htail⟩ := List.pairwise_cons.mp hs
            rcases List.mem_cons.mp hb with rfl | hb'
            · exact ha _ (List.getLast_mem (List.cons_ne_nil c cs))
            · exact ih htail hb' (List.cons_ne_nil c cs)
      wr_omega
    · intro hge; exact ⟨hi, hi_mem, decide_eq_true hge⟩

wram_def hasAtLeastProc (ht, edst, lo, hi, h, m) {
  if lo < m {
    d := mem[edst + hi]
    hd := mem[ht + d]
    if hd + 1 > h {
      return 1
    } else {
      return 0
    }
  } else {
    return 0
  }
}

/-- Specification of `hasAtLeastProc`: decides `intervalHasAtLeast D l h` in `O(1)` time. -/
def hasAtLeastSpec (w : ℕ) :
    Spec (Sigma fun G : Graph => DfsForest G × List ℕ × ℕ) where
  pre := fun ⟨G, D, l, h⟩ args =>
    ⨆ (ht : ℕ) (edst : ℕ),
      ⌜args = [ht, edst, intLo G.m l, intHi G.m l, h, G.m] ∧ G.IsSimple ∧
        SortedByH D l ∧ (∀ x ∈ l, x < G.m) ∧ G.n + 1 < 2 ^ w⌝ *
      Assn.list ht (heightList D) * Assn.list edst (edgeDstList D)
  post := fun ⟨G, D, l, h⟩ args res =>
    ⨆ (ht : ℕ) (edst : ℕ),
      ⌜args = [ht, edst, intLo G.m l, intHi G.m l, h, G.m] ∧
        res = (intervalHasAtLeast D l h).toNat⌝ *
      Assn.list ht (heightList D) * Assn.list edst (edgeDstList D)

theorem hasAtLeastProc_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some hasAtLeastProc) :
    Meets w p f ((hasAtLeastSpec w).withCost fun _ _ => 35) := by
  sep_enter ⟨G, D, l, h⟩ with hG hsort hlt hfit
  sep_step -- if lo < m
  · have hne : l ≠ [] := (intLo_lt_iff hlt).mp hcond
    have hhi_eq : intHi G.m l = l.getLast hne := by
      simp [intHi, List.getLast?_eq_some_getLast hne]
    have hhi_lt : intHi G.m l < G.m := (intHi_lt_iff hlt).mpr hne
    sep_step -- d := mem[edst + hi]
    have hd_val : d = D.edgeDst (intHi G.m l) := by simp [hd, edgeDstList]
    have hd_lt : d < G.n := by rw [hd_val]; exact (D.edge_lt hG hhi_lt).2.1
    sep_step -- hd := mem[ht + d]
    have hhd_val : hd_1 = retH D (l.getLast hne) := by
      rw [hhd_1]; simp [heightList, hd_val, hhi_eq, retH]
    have hhd_lt : hd_1 < G.n := by rw [hhd_val]; exact retH_lt_n hG D (hlt _ (List.getLast_mem hne))
    sep_step -- if hd + 1 > h
    · sep_run
      have hab : intervalHasAtLeast D l h = true :=
        (intervalHasAtLeast_iff_getLast hsort h).mpr (by
          rw [List.getLast?_eq_some_getLast hne]; wr_omega)
      simp [hab]
    · sep_run
      have hab : intervalHasAtLeast D l h = false := by
        cases hb : intervalHasAtLeast D l h
        · rfl
        · exfalso
          have hge := (intervalHasAtLeast_iff_getLast hsort h).mp hb
          rw [List.getLast?_eq_some_getLast hne] at hge; wr_omega
      simp [hab]
  · have hnil : l = [] := by
      by_contra hne
      exact absurd ((intLo_lt_iff hlt).mpr hne) (by wr_omega)
    sep_run
    subst hnil; rfl

wram_def linkIntervalsProc (ref, flip, qLo, qHi, pLo, pHi, buf, m) {
  if qLo == m {
    mem[buf + 0] := pLo
    mem[buf + 1] := pHi
  } else {
    if pLo == m {
      mem[buf + 0] := qLo
      mem[buf + 1] := qHi
    } else {
      mem[ref + pLo] := qHi
      mem[flip + pLo] := 0
      mem[buf + 0] := qLo
      mem[buf + 1] := pHi
    }
  }
  return 0
}

/-- Specification of `linkIntervalsProc`: implements `Solver.linkIntervals F l_lo l_hi` in `O(1)`
time, writing `(intLo m (l_lo ++ l_hi), intHi m (l_lo ++ l_hi))` to `buf[0..1]`. -/
def linkIntervalsSpec (w : ℕ) :
    Spec (ℕ × SignForest × List ℕ × List ℕ × List ℕ) where
  pre := fun (m, F, l_lo, l_hi, buf0) args =>
    ⨆ (ref : ℕ) (flip : ℕ) (buf : ℕ),
      ⌜args = [ref, flip, intLo m l_lo, intHi m l_lo, intLo m l_hi, intHi m l_hi, buf, m] ∧
        buf0.length = 2 ∧ (∀ x ∈ l_lo, x < m) ∧ (∀ x ∈ l_hi, x < m) ∧ 1 < 2 ^ w⌝ *
      Assn.list ref (refList m F) * Assn.list flip (flipList m F) * Assn.list buf buf0
  post := fun (m, F, l_lo, l_hi, _) args res =>
    ⨆ (ref : ℕ) (flip : ℕ) (buf : ℕ),
      ⌜args = [ref, flip, intLo m l_lo, intHi m l_lo, intLo m l_hi, intHi m l_hi, buf, m] ∧
        res = 0⌝ *
      Assn.list ref (refList m (linkIntervals F l_lo l_hi).1) *
      Assn.list flip (flipList m (linkIntervals F l_lo l_hi).1) *
      Assn.list buf [intLo m (l_lo ++ l_hi), intHi m (l_lo ++ l_hi)]

theorem linkIntervalsProc_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some linkIntervalsProc) :
    Meets w p f ((linkIntervalsSpec w).withCost fun _ _ => 45) := by
  sep_enter ⟨m, F, l_lo, l_hi, buf0⟩ with hbuf hlt1 hlt2 hw
  sep_step -- if qLo == m
  · have hnil1 : l_lo = [] := (intLo_eq_m_iff hlt1).mp hcond
    subst hnil1
    sep_run
    apply List.ext_getElem (by simp [hbuf])
    intro i hi _; simp at hi
    rcases (show i = 0 ∨ i = 1 by wr_omega) with rfl | rfl <;> simp
  · have hne1 : l_lo ≠ [] := fun h => hcond ((intLo_eq_m_iff hlt1).mpr h)
    have hqhi_lt : intHi m l_lo < m := (intHi_lt_iff hlt1).mpr hne1
    sep_step -- if pLo == m
    · have hnil2 : l_hi = [] := (intLo_eq_m_iff hlt2).mp hcond_1
      subst hnil2
      sep_run
      · simp [linkIntervals]
      · simp [linkIntervals]
      · apply List.ext_getElem (by simp [hbuf])
        intro i hi _; simp at hi
        rcases (show i = 0 ∨ i = 1 by wr_omega) with rfl | rfl <;> simp
    · have hne2 : l_hi ≠ [] := fun h => hcond_1 ((intLo_eq_m_iff hlt2).mpr h)
      have hplo_lt : intLo m l_hi < m := (intLo_lt_iff hlt2).mpr hne2
      obtain ⟨b, bs, hhi_eq⟩ := List.exists_cons_of_ne_nil hne2
      have hlast1 : l_lo.getLast? = some (intHi m l_lo) := by
        simp [intHi, List.getLast?_eq_some_getLast hne1]
      have hlink_eq : (linkIntervals F l_lo l_hi).1 = F.link (intLo m l_hi) (intHi m l_lo) false := by
        simp [linkIntervals, hlast1, hhi_eq, intLo]
      sep_run
      · rw [hlink_eq]; exact refList_set_link F false hplo_lt
      · rw [hlink_eq]; exact flipList_set_link F false hplo_lt
      · rw [intLo_append hlt1, intHi_append hlt2]
        have hqlo_lt : intLo m l_lo < m := (intLo_lt_iff hlt1).mpr hne1
        simp only [hqlo_lt, hplo_lt, ↓reduceIte]
        apply List.ext_getElem (by simp [hbuf])
        intro i hi _; simp at hi
        rcases (show i = 0 ∨ i = 1 by wr_omega) with rfl | rfl <;> simp

/-! ## 3. `trimIntervalProc` -/

theorem ref_intHi_dropLast {m : ℕ} {F : SignForest} :
    ∀ {l : List ℕ} (_hne : l ≠ []), IsChain F l → (∀ x ∈ l, x < m) →
      (F.ref (intHi m l)).getD m = intHi m l.dropLast
  | [], hne, _, _ => absurd rfl hne
  | [a], _, hc, _ => by simp [intHi, hc.1]
  | a :: b :: rest, _, hc, _ => by
    have hstep : ∀ (prev : ℕ) (xs : List ℕ) (hne' : xs ≠ []),
        IsChainTail F prev xs →
          (F.ref (xs.getLast hne')).getD m =
            (prev :: xs).dropLast.getLast (by cases xs <;> [exact absurd rfl hne'; simp]) := by
      intro prev xs
      induction xs generalizing prev with
      | nil => intro h; exact absurd rfl h
      | cons y ys ih =>
        intro _ htail
        cases ys with
        | nil => simp [htail.1]
        | cons z zs => simpa using ih y (List.cons_ne_nil z zs) htail.2.2
    have hne1 : b :: rest ≠ [] := List.cons_ne_nil b rest
    have hne2 : (a :: b :: rest).dropLast ≠ [] := by simp
    have h1 := hstep a (b :: rest) hne1 hc.2
    simp only [intHi, List.getLast?_eq_some_getLast (List.cons_ne_nil a (b :: rest)),
      List.getLast?_eq_some_getLast hne2, Option.getD_some, List.getLast_cons hne1]
    exact h1

theorem filter_dropLast_of_ge {G : Graph} {D : DfsForest G} {h : ℕ} {l : List ℕ}
    (hne : l ≠ []) (hge : h ≤ retH D (l.getLast hne)) :
    l.dropLast.filter (fun b => decide (retH D b < h)) =
      l.filter (fun b => decide (retH D b < h)) := by
  conv_rhs => rw [← List.dropLast_append_getLast hne]
  rw [List.filter_append]
  have hnil : [l.getLast hne].filter (fun b => decide (retH D b < h)) = [] := by
    simp only [List.filter_cons, List.filter_nil, decide_eq_false (show ¬ retH D (l.getLast hne) < h by wr_omega)]
    rfl
  rw [hnil, List.append_nil]

theorem filter_eq_self_of_last_lt {G : Graph} {D : DfsForest G} {h : ℕ} {l : List ℕ}
    (hs : SortedByH D l) (hne : l ≠ []) (hlt : retH D (l.getLast hne) < h) :
    l.filter (fun b => decide (retH D b < h)) = l := by
  rw [List.filter_eq_self]
  intro b hb
  have hle : retH D b ≤ retH D (l.getLast hne) := by
    clear hlt
    induction l with
    | nil => exact absurd rfl hne
    | cons a as ih =>
      cases as with
      | nil => simp at hb; subst hb; exact le_rfl
      | cons c cs =>
        obtain ⟨ha, htail⟩ := List.pairwise_cons.mp hs
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact ha _ (List.getLast_mem (List.cons_ne_nil c cs))
        · exact ih htail (List.cons_ne_nil c cs) hb'
  exact decide_eq_true (by wr_omega)

theorem sortedByH_dropLast {G : Graph} {D : DfsForest G} {l : List ℕ}
    (hs : SortedByH D l) : SortedByH D l.dropLast :=
  hs.sublist (List.dropLast_prefix l).sublist

wram_def trimIntervalProc (ht, edst, ref, hi, h, m) {
  go := 1
  while go {
    if hi < m {
      d := mem[edst + hi]
      hd := mem[ht + d]
      if hd + 1 > h {
        hi := mem[ref + hi]
        skip
      } else {
        go := 0
        skip
      }
    } else {
      go := 0
      skip
    }
  }
  return hi
}

/-- Specification of `trimIntervalProc`: given `hi = intHi G.m l` of a sorted `ref`-chain `l`,
returns `intHi G.m (l.filter (retH < h))` in `O(l.length - l'.length + 1)` time. -/
def trimIntervalSpec (w : ℕ) :
    Spec (Sigma fun G : Graph => DfsForest G × SignForest × List ℕ × ℕ) where
  pre := fun ⟨G, D, F, l, h⟩ args =>
    ⨆ (ht : ℕ) (edst : ℕ) (ref : ℕ),
      ⌜args = [ht, edst, ref, intHi G.m l, h, G.m] ∧ G.IsSimple ∧
        SortedByH D l ∧ IsChain F l ∧ (∀ x ∈ l, x < G.m) ∧ G.n + 1 < 2 ^ w⌝ *
      Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) * Assn.list ref (refList G.m F)
  post := fun ⟨G, D, F, l, h⟩ args res =>
    ⨆ (ht : ℕ) (edst : ℕ) (ref : ℕ),
      ⌜args = [ht, edst, ref, intHi G.m l, h, G.m] ∧
        res = intHi G.m (l.filter fun b => decide (retH D b < h))⌝ *
      Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) * Assn.list ref (refList G.m F)

/-- Loop state for `trimIntervalProc`. -/
structure TrimIntState where
  cur : List ℕ
  go : ℕ
  d : ℕ
  hd : ℕ

/-- Owned memory atom tagging the loop state of `trimIntervalProc`. -/
def trimIntMem {G : Graph} (ht edst ref : ℕ) (D : DfsForest G) (F : SignForest)
    (_st : TrimIntState) : Assn :=
  Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) * Assn.list ref (refList G.m F)

/-- Loop invariant for `trimIntervalProc`. -/
structure TrimIntInv {G : Graph} (D : DfsForest G) (F : SignForest) (h : ℕ) (l' : List ℕ)
    (st : TrimIntState) : Prop where
  sort : SortedByH D st.cur
  chain : IsChain F st.cur
  lt : ∀ x ∈ st.cur, x < G.m
  filt : st.cur.filter (fun b => decide (retH D b < h)) = l'
  go_bin : st.go = 0 ∨ st.go = 1
  done : st.go = 0 → st.cur = l'

theorem trimIntervalProc_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some trimIntervalProc) :
    Meets w p f ((trimIntervalSpec w).withCost fun x _ =>
      60 * (x.2.2.2.1.length - (x.2.2.2.1.filter fun b => decide (retH x.2.1 b < x.2.2.2.2)).length) + 60) := by
  sep_enter ⟨G, D, F, l, h⟩ with hG hsort hch hlt hfit
  wr_set l' := l.filter fun b => decide (retH D b < h)
  sep_step -- go := 1
  wr_set st0 : TrimIntState := ⟨l, 1, 0, 0⟩
  have hinv0 : TrimIntInv D F h l' st0 := ⟨hsort, hch, hlt, rfl, Or.inr rfl, fun h0 => by cases h0⟩
  have hfold0 :
      Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) * Assn.list ref (refList G.m F) =
      trimIntMem ht edst ref D F st0 := rfl
  sep_apply hfold0
  sep_while
    (fun (st : TrimIntState) =>
      ⟨[ht, edst, ref, intHi G.m st.cur, h, G.m, st.go, st.d, st.hd],
        TrimIntInv D F h l' st,
        60 * (st.cur.length - l'.length) + (if st.go = 1 then 40 else 4),
        [trimIntMem ht edst ref D F st]⟩)
    (fun st => if st.go = 1 then 2 * st.cur.length + 1 else 0)
    from st0 with st
  · have hgo1 : st.go = 1 := by rcases hinv.go_bin with h0 | h1; exact absurd h0 hcond; exact h1
    have hlen_ge : l'.length ≤ st.cur.length := by rw [← hinv.filt]; exact List.length_filter_le _ _
    have hunf : trimIntMem ht edst ref D F st =
        Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) * Assn.list ref (refList G.m F) := rfl
    sep_apply hunf
    sep_step -- if hi < m
    · have hne : st.cur ≠ [] := (intHi_lt_iff hinv.lt).mp hcond_1
      have hhi_eq : intHi G.m st.cur = st.cur.getLast hne := by
        simp [intHi, List.getLast?_eq_some_getLast hne]
      sep_step -- d := mem[edst + hi]
      have hd_val : d = D.edgeDst (intHi G.m st.cur) := by simp [hd, edgeDstList]
      have hd_lt : d < G.n := by rw [hd_val]; exact (D.edge_lt hG hcond_1).2.1
      sep_step -- hd := mem[ht + d]
      have hhd_val : hd_1 = retH D (st.cur.getLast hne) := by
        rw [hhd_1]; simp [heightList, hd_val, hhi_eq, retH]
      have hhd_lt : hd_1 < G.n := by rw [hhd_val]; exact retH_lt_n hG D (hinv.lt _ (List.getLast_mem hne))
      sep_step -- if hd + 1 > h
      · have hge : h ≤ retH D (st.cur.getLast hne) := by wr_omega
        have hfilt' : st.cur.dropLast.filter (fun b => decide (retH D b < h)) = l' :=
          (filter_dropLast_of_ge hne hge).trans hinv.filt
        have hlen_lt : l'.length < st.cur.length := by
          have h1 : l'.length ≤ st.cur.dropLast.length := by
            rw [← hfilt']; exact List.length_filter_le _ _
          have hpos : 0 < st.cur.length := List.length_pos_of_ne_nil hne
          rw [List.length_dropLast] at h1; wr_omega
        have href_step : (refList G.m F)[intHi G.m st.cur]'(by rw [length_refList]; exact hcond_1) =
            intHi G.m st.cur.dropLast := by
          rw [refList_getElem F hcond_1]
          exact ref_intHi_dropLast hne hinv.chain hinv.lt
        wr_set st' : TrimIntState := ⟨st.cur.dropLast, 1, d, hd_1⟩
        have hinv' : TrimIntInv D F h l' st' :=
          ⟨sortedByH_dropLast hinv.sort, isChain_of_prefix (List.dropLast_prefix st.cur) hinv.chain,
            fun x hx => hinv.lt x ((List.dropLast_prefix st.cur).subset hx),
            hfilt', Or.inr rfl, fun h0 => by cases h0⟩
        have hfold' :
            Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) * Assn.list ref (refList G.m F) =
            trimIntMem ht edst ref D F st' := rfl
        sep_step -- hi := mem[ref + hi]
        sep_apply hfold'
        sep_step -- skip
        · simp only [st', hgo1, ↓reduceIte, List.length_dropLast]
          have := List.length_pos_of_ne_nil hne; wr_omega
        · simp only [st', hgo1, ↓reduceIte, List.length_dropLast]
          have := List.length_pos_of_ne_nil hne; wr_omega
      · have hlt_h : retH D (st.cur.getLast hne) < h := by wr_omega
        have hcur_eq : st.cur = l' := (filter_eq_self_of_last_lt hinv.sort hne hlt_h).symm.trans hinv.filt
        wr_set st' : TrimIntState := ⟨st.cur, 0, d, hd_1⟩
        have hinv' : TrimIntInv D F h l' st' :=
          ⟨hinv.sort, hinv.chain, hinv.lt, hinv.filt, Or.inl rfl, fun _ => hcur_eq⟩
        have hfold' :
            Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) * Assn.list ref (refList G.m F) =
            trimIntMem ht edst ref D F st' := rfl
        sep_step -- go := 0
        sep_apply hfold'
        sep_step -- skip
        · simp [st', hgo1]; wr_omega
        · simp [st', hgo1]
    · have hcur_nil : st.cur = [] := by
        by_contra hne
        exact absurd ((intHi_lt_iff hinv.lt).mpr hne) (by wr_omega)
      have hcur_eq : st.cur = l' := by rw [← hinv.filt, hcur_nil]; rfl
      wr_set st' : TrimIntState := ⟨st.cur, 0, st.d, st.hd⟩
      have hinv' : TrimIntInv D F h l' st' :=
        ⟨hinv.sort, hinv.chain, hinv.lt, hinv.filt, Or.inl rfl, fun _ => hcur_eq⟩
      have hfold' :
          Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) * Assn.list ref (refList G.m F) =
          trimIntMem ht edst ref D F st' := rfl
      sep_step -- go := 0
      sep_apply hfold'
      sep_step -- skip
      · simp [st', hgo1]; wr_omega
      · simp [st', hgo1]
  · have hcur_eq : st.cur = l' := hinv.done hcond
    have hunf : trimIntMem ht edst ref D F st =
        Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) * Assn.list ref (refList G.m F) := rfl
    sep_apply hunf
    rw [hcur_eq]
    sep_run
  · simp [st0]; wr_omega

/-! ## 4. `trimStackProc` -/

theorem trimStack_lengths_le {G : Graph} (D : DfsForest G) (h : ℕ) :
    ∀ (F : SignForest) (S : List MPair),
      (trimStack D h F S).2.length ≤ S.length ∧
      (stackEdges (trimStack D h F S).2).length ≤ (stackEdges S).length
  | F, [] => ⟨le_rfl, le_rfl⟩
  | F, P :: rest => by
    unfold trimStack
    split_ifs with hnot
    · exact ⟨le_rfl, le_rfl⟩
    · simp only [trimPair]
      wr_set L' := P.L.filter fun b => decide (retH D b < h)
      wr_set R' := P.R.filter fun b => decide (retH D b < h)
      have hLle : L'.length ≤ P.L.length := List.length_filter_le _ _
      have hRle : R'.length ≤ P.R.length := List.length_filter_le _ _
      cases hL : L' with
      | nil =>
        cases hR : R' with
        | nil =>
          dsimp only
          wr_set F' := match P.L, P.R with | a :: _, b :: _ => F.link a b true | _, _ => F
          have ⟨h1, h2⟩ := trimStack_lengths_le D h F' rest
          change (trimStack D h F' rest).2.length ≤ (P :: rest).length ∧
            (stackEdges (trimStack D h F' rest).2).length ≤ (stackEdges (P :: rest)).length
          simp only [List.length_cons, stackEdges, List.flatMap_cons, List.length_append] at h2 ⊢
          exact ⟨by wr_omega, by wr_omega⟩
        | cons r rs =>
          dsimp only
          simp only [List.length_cons, stackEdges, List.flatMap_cons, MPair.edges, List.length_append,
            List.length_nil, Nat.zero_add]
          rw [hR] at hRle; simp only [List.length_cons] at hRle; wr_omega
      | cons l ls =>
        cases hR : R' with
        | nil =>
          dsimp only
          simp only [List.length_cons, stackEdges, List.flatMap_cons, MPair.edges, List.length_append,
            List.length_nil, Nat.add_zero]
          rw [hL] at hLle; simp only [List.length_cons] at hLle; wr_omega
        | cons r rs =>
          dsimp only
          simp only [List.length_cons, stackEdges, List.flatMap_cons, MPair.edges, List.length_append]
          rw [hL] at hLle; rw [hR] at hRle
          simp only [List.length_cons] at hLle hRle; wr_omega

private theorem head_eq_of_filter_ne_nil {G : Graph} {D : DfsForest G} {h : ℕ} {l : List ℕ}
    (hs : SortedByH D l) (hne : l.filter (fun b => decide (retH D b < h)) ≠ []) :
    (l.filter fun b => decide (retH D b < h)).head? = l.head? := by
  have hpre := filter_lt_prefix_of_sorted (h := h) hs
  cases h1 : l.filter (fun b => decide (retH D b < h)) with
  | nil => exact absurd h1 hne
  | cons a as =>
    rw [h1] at hpre
    cases l with
    | nil => exact nomatch hpre
    | cons b bs =>
      obtain ⟨rfl, _⟩ := List.cons_prefix_cons.mp hpre
      rfl

wram_def trimStackProc (halP tiP : ℕ)
    (ht, edst, ref, flip, sLLo, sLHi, sRLo, sRHi, base, sp, h, m) {
  go := 1
  while go {
    if base < sp {
      top := sp - 1
      qLLo := mem[sLLo + top]
      qLHi := mem[sLHi + top]
      qRLo := mem[sRLo + top]
      qRHi := mem[sRHi + top]
      hL := halP(ht, edst, qLLo, qLHi, h, m)
      hR := halP(ht, edst, qRLo, qRHi, h, m)
      if hL + hR == 0 {
        go := 0
        skip
      } else {
        nLHi := tiP(ht, edst, ref, qLHi, h, m)
        nRHi := tiP(ht, edst, ref, qRHi, h, m)
        if nLHi == m {
          if nRHi == m {
            if qLLo < m {
              if qRLo < m {
                mem[ref + qLLo] := qRLo
                mem[flip + qLLo] := 1
              }
            }
            sp := top
            skip
          } else {
            if qLLo < m {
              mem[ref + qLLo] := qRLo
              mem[flip + qLLo] := 1
            }
            mem[sLLo + top] := m
            mem[sLHi + top] := m
            mem[sRLo + top] := qRLo
            mem[sRHi + top] := nRHi
            go := 0
            skip
          }
        } else {
          if nRHi == m {
            if qRLo < m {
              mem[ref + qRLo] := qLLo
              mem[flip + qRLo] := 1
            }
            mem[sLLo + top] := qLLo
            mem[sLHi + top] := nLHi
            mem[sRLo + top] := m
            mem[sRHi + top] := m
            go := 0
            skip
          } else {
            mem[sLLo + top] := qLLo
            mem[sLHi + top] := nLHi
            mem[sRLo + top] := qRLo
            mem[sRHi + top] := nRHi
            go := 0
            skip
          }
        }
      }
    } else {
      go := 0
      skip
    }
  }
  return sp
}

/-- Specification of `trimStackProc`: executes `Solver.trimStack D h F Scur` on top of ancestor
stack `Sanc` (base `Sanc.length`) in `O(Δpairs + Δedges + 1)` time. -/
def trimStackSpec (w : ℕ) :
    Spec (Sigma fun G : Graph =>
      DfsForest G × SignForest × List MPair × List MPair × List ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun ⟨G, D, F, Scur, Sanc, lLo, lHi, rLo, rHi, h⟩ args =>
    ⨆ (ht : ℕ) (edst : ℕ) (ref : ℕ) (flip : ℕ) (sLLo : ℕ) (sLHi : ℕ) (sRLo : ℕ) (sRHi : ℕ),
      ⌜args = [ht, edst, ref, flip, sLLo, sLHi, sRLo, sRHi,
                Sanc.length, Sanc.length + Scur.length, h, G.m] ∧
        G.IsSimple ∧ StackRep G.m (Scur ++ Sanc) lLo lHi rLo rHi ∧
        (∀ P ∈ Scur, SortedByH D P.L ∧ SortedByH D P.R) ∧
        (∀ P ∈ Scur, IsChain F P.L ∧ IsChain F P.R) ∧
        (stackEdges Scur).Nodup ∧
        (∀ x ∈ stackEdges Scur, x < G.m) ∧
        G.n + 1 < 2 ^ w ∧ G.m + 1 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
      Assn.list ref (refList G.m F) * Assn.list flip (flipList G.m F) *
      Assn.list sLLo lLo * Assn.list sLHi lHi * Assn.list sRLo rLo * Assn.list sRHi rHi
  post := fun ⟨G, D, F, Scur, Sanc, _, _, _, _, h⟩ args res =>
    let resM := trimStack D h F Scur
    ⨆ (ht : ℕ) (edst : ℕ) (ref : ℕ) (flip : ℕ) (sLLo : ℕ) (sLHi : ℕ) (sRLo : ℕ) (sRHi : ℕ)
      (lLo' : List ℕ) (lHi' : List ℕ) (rLo' : List ℕ) (rHi' : List ℕ),
      ⌜args = [ht, edst, ref, flip, sLLo, sLHi, sRLo, sRHi,
                Sanc.length, Sanc.length + Scur.length, h, G.m] ∧
        res = Sanc.length + resM.2.length ∧
        StackRep G.m (resM.2 ++ Sanc) lLo' lHi' rLo' rHi'⌝ *
      Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
      Assn.list ref (refList G.m resM.1) * Assn.list flip (flipList G.m resM.1) *
      Assn.list sLLo lLo' * Assn.list sLHi lHi' * Assn.list sRLo rLo' * Assn.list sRHi rHi'

/-- Explicit linear cost of `trimStackProc`. -/
def trimStackCost {G : Graph} (D : DfsForest G) (F : SignForest) (Scur : List MPair) (h : ℕ) : ℕ :=
  let S' := (trimStack D h F Scur).2
  600 * (Scur.length - S'.length) + 80 * ((stackEdges Scur).length - (stackEdges S').length) + 600

/-- Loop state for `trimStackProc`. -/
structure TrimStackState where
  Fc : SignForest
  Sc : List MPair
  a1 : List ℕ
  a2 : List ℕ
  a3 : List ℕ
  a4 : List ℕ
  go : ℕ
  top : ℕ
  q1 : ℕ
  q2 : ℕ
  q3 : ℕ
  q4 : ℕ
  h1 : ℕ
  h2 : ℕ
  n1 : ℕ
  n2 : ℕ

/-- Owned memory atom tagging `TrimStackState`. -/
def trimStackMem {G : Graph} (ht edst ref flip sLLo sLHi sRLo sRHi : ℕ)
    (D : DfsForest G) (st : TrimStackState) : Assn :=
  Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
  Assn.list ref (refList G.m st.Fc) * Assn.list flip (flipList G.m st.Fc) *
  Assn.list sLLo st.a1 * Assn.list sLHi st.a2 * Assn.list sRLo st.a3 * Assn.list sRHi st.a4

/-- Loop invariant for `trimStackProc`. -/
structure TrimStackInv {G : Graph} (D : DfsForest G) (h : ℕ) (Sanc : List MPair)
    (Fend : SignForest) (Send : List MPair) (st : TrimStackState) : Prop where
  rep : StackRep G.m (st.Sc ++ Sanc) st.a1 st.a2 st.a3 st.a4
  sort : ∀ P ∈ st.Sc, SortedByH D P.L ∧ SortedByH D P.R
  ch : ∀ P ∈ st.Sc, IsChain st.Fc P.L ∧ IsChain st.Fc P.R
  nd : (stackEdges st.Sc).Nodup
  lt : ∀ x ∈ stackEdges st.Sc, x < G.m
  eq : trimStack D h st.Fc st.Sc = (Fend, Send)
  go_bin : st.go = 0 ∨ st.go = 1
  done : st.go = 0 → st.Fc = Fend ∧ st.Sc = Send

set_option maxHeartbeats 800000 in
theorem trimStackProc_meets {w : ℕ} {p : Program} {f halP tiP : ℕ}
    (hp : p.procs[f]? = some (trimStackProc halP tiP))
    (hhal : Meets w p halP ((hasAtLeastSpec w).withCost fun _ _ => 35))
    (hti : Meets w p tiP ((trimIntervalSpec w).withCost fun x _ =>
      60 * (x.2.2.2.1.length - (x.2.2.2.1.filter fun b => decide (retH x.2.1 b < x.2.2.2.2)).length) + 60)) :
    Meets w p f ((trimStackSpec w).withCost fun x _ =>
      trimStackCost x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.2.2.2.2.2) := by
  sep_enter ⟨G, D, F0, Scur0, Sanc, lLo0, lHi0, rLo0, rHi0, h⟩
    with hG hrep0 hsort0 hch0 hnd0 hlt0 hnfit hmfit hw
  obtain ⟨Fend, Send, hEnd⟩ : ∃ Fend Send, trimStack D h F0 Scur0 = (Fend, Send) := ⟨_, _, rfl⟩
  sep_step -- go := 1
  wr_set st0 : TrimStackState := ⟨F0, Scur0, lLo0, lHi0, rLo0, rHi0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  have hinv0 : TrimStackInv D h Sanc Fend Send st0 :=
    ⟨hrep0, hsort0, hch0, hnd0, hlt0, hEnd, Or.inr rfl, fun h0 => by simp [st0] at h0⟩
  have hfold0 :
      Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
      Assn.list ref (refList G.m F0) * Assn.list flip (flipList G.m F0) *
      Assn.list sLLo lLo0 * Assn.list sLHi lHi0 * Assn.list sRLo rLo0 * Assn.list sRHi rHi0 =
      trimStackMem ht edst ref flip sLLo sLHi sRLo sRHi D st0 := rfl
  sep_apply hfold0
  sep_while
    (fun (st : TrimStackState) =>
      ⟨[ht, edst, ref, flip, sLLo, sLHi, sRLo, sRHi,
        Sanc.length, Sanc.length + st.Sc.length, h, G.m,
        st.go, st.top, st.q1, st.q2, st.q3, st.q4, st.h1, st.h2, st.n1, st.n2],
        TrimStackInv D h Sanc Fend Send st,
        600 * (st.Sc.length - Send.length) +
          80 * ((stackEdges st.Sc).length - (stackEdges Send).length) +
          (if st.go = 1 then 560 else 10),
        [trimStackMem ht edst ref flip sLLo sLHi sRLo sRHi D st]⟩)
    (fun st => if st.go = 1 then 2 * st.Sc.length + 1 else 0)
    from st0 with st
  · have hgo1 : st.go = 1 := by have := hinv.go_bin; wr_omega
    have ⟨hSlen_ge, hElen_ge⟩ := trimStack_lengths_le D h st.Fc st.Sc
    rw [hinv.eq] at hSlen_ge hElen_ge
    dsimp only at hSlen_ge hElen_ge
    have hunf : trimStackMem ht edst ref flip sLLo sLHi sRLo sRHi D st =
        Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
        Assn.list ref (refList G.m st.Fc) * Assn.list flip (flipList G.m st.Fc) *
        Assn.list sLLo st.a1 * Assn.list sLHi st.a2 * Assn.list sRLo st.a3 * Assn.list sRHi st.a4 := rfl
    sep_apply hunf
    sep_step -- if base < sp
    · cases hSc : st.Sc with
      | nil => simp [hSc] at hcond_1
      | cons P rest =>
        have hrep_c := hinv.rep; have hsort_c := hinv.sort; have hch_c := hinv.ch
        have hnd_c := hinv.nd; have hlt_c := hinv.lt; have heq_c := hinv.eq
        rw [hSc] at hrep_c hsort_c hch_c hnd_c hlt_c heq_c hSlen_ge hElen_ge
        have hrep_cons : StackRep G.m (P :: (rest ++ Sanc)) st.a1 st.a2 st.a3 st.a4 := by simpa using hrep_c
        obtain ⟨hr_lt, htop1, htop2, htop3, htop4⟩ := hrep_cons.top_eq
        obtain ⟨hsortPL, hsortPR⟩ := hsort_c P (List.mem_cons_self ..)
        obtain ⟨hchPL, hchPR⟩ := hch_c P (List.mem_cons_self ..)
        have hsortP : SortedByH D P.L ∧ SortedByH D P.R := ⟨hsortPL, hsortPR⟩
        have hchP : IsChain st.Fc P.L ∧ IsChain st.Fc P.R := ⟨hchPL, hchPR⟩
        have href_len : (refList G.m st.Fc).length = G.m := length_refList _ _
        have hflip_len : (flipList G.m st.Fc).length = G.m := length_flipList _ _
        have hnd_split : (P.L ++ P.R).Nodup ∧ (stackEdges rest).Nodup ∧
            ∀ x ∈ P.L ++ P.R, x ∉ stackEdges rest := by
          have h1 := List.nodup_append.mp (show (P.edges ++ stackEdges rest).Nodup from hnd_c)
          exact ⟨h1.1, h1.2.1, fun x hx hm => h1.2.2 x hx x hm rfl⟩
        have hltL : ∀ x ∈ P.L, x < G.m := fun x hx =>
          hlt_c x (mem_stackEdges.mpr ⟨P, List.mem_cons_self .., MPair.mem_edges.mpr (Or.inl hx)⟩)
        have hltR : ∀ x ∈ P.R, x < G.m := fun x hx =>
          hlt_c x (mem_stackEdges.mpr ⟨P, List.mem_cons_self .., MPair.mem_edges.mpr (Or.inr hx)⟩)
        have htop_a1 : st.a1.length = G.m := hrep_c.1
        have htop_a2 : st.a2.length = G.m := hrep_c.2.1
        have htop_a3 : st.a3.length = G.m := hrep_c.2.2.1
        have htop_a4 : st.a4.length = G.m := hrep_c.2.2.2.1
        have hlen_sc : st.Sc.length = rest.length + 1 := by simp [hSc]
        sep_step -- top := sp - 1
        have htop_eq : top = (rest ++ Sanc).length := by simp [htop, hlen_sc]; wr_omega
        have htop_rest : top = Sanc.length + rest.length := by
          rw [htop_eq, List.length_append]; wr_omega
        sep_step -- qLLo
        sep_step -- qLHi
        sep_step -- qRLo
        sep_step -- qRHi
        have hqLLo_eq : qLLo = intLo G.m P.L := by rw [hqLLo]; simpa [htop_eq] using htop1
        have hqLHi_eq : qLHi = intHi G.m P.L := by rw [hqLHi]; simpa [htop_eq] using htop2
        have hqRLo_eq : qRLo = intLo G.m P.R := by rw [hqRLo]; simpa [htop_eq] using htop3
        have hqRHi_eq : qRHi = intHi G.m P.R := by rw [hqRHi]; simpa [htop_eq] using htop4
        sep_step from ⟨G, D, P.L, h⟩ -- hL := halP(...)
        sep_step from ⟨G, D, P.R, h⟩ -- hR := halP(...)
        have hhL_le : hL ≤ 1 := by rw [hhL]; cases intervalHasAtLeast D P.L h <;> decide
        have hhR_le : hR ≤ 1 := by rw [hhR]; cases intervalHasAtLeast D P.R h <;> decide
        have hhal_eq : P.hasAtLeast D h = (intervalHasAtLeast D P.L h || intervalHasAtLeast D P.R h) := rfl
        sep_step -- if hL + hR == 0
        · have hfalse : P.hasAtLeast D h = false := by
            rw [hhal_eq]
            cases h1' : intervalHasAtLeast D P.L h <;> cases h2' : intervalHasAtLeast D P.R h <;>
              simp_all
          have hend_eq : st.Fc = Fend ∧ P :: rest = Send := by
            unfold trimStack at heq_c
            simp only [hfalse, Bool.not_false, ↓reduceIte, Prod.mk.injEq] at heq_c
            exact heq_c
          sep_step -- go := 0
          wr_set st' : TrimStackState :=
            ⟨st.Fc, P :: rest, st.a1, st.a2, st.a3, st.a4, 0, top, qLLo, qLHi, qRLo, qRHi, hL, hR, st.n1, st.n2⟩
          have hinv' : TrimStackInv D h Sanc Fend Send st' :=
            ⟨hrep_c, hsort_c, hch_c, hnd_c, hlt_c, heq_c, Or.inl rfl, fun _ => hend_eq⟩
          have hfold' :
              Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
              Assn.list ref (refList G.m st.Fc) * Assn.list flip (flipList G.m st.Fc) *
              Assn.list sLLo st.a1 * Assn.list sLHi st.a2 * Assn.list sRLo st.a3 * Assn.list sRHi st.a4 =
              trimStackMem ht edst ref flip sLLo sLHi sRLo sRHi D st' := rfl
          sep_apply hfold'
          sep_step -- skip
          · simp [st', hSc, hgo1]; wr_omega
          · simp [st', hgo1]
        · have htrue : P.hasAtLeast D h = true := by
            rw [hhal_eq]
            cases h1' : intervalHasAtLeast D P.L h <;> cases h2' : intervalHasAtLeast D P.R h <;>
              simp_all
          wr_set L' := P.L.filter fun b => decide (retH D b < h)
          wr_set R' := P.R.filter fun b => decide (retH D b < h)
          have hltL' : ∀ x ∈ L', x < G.m := fun x hx => hltL x (List.mem_filter.mp hx).1
          have hltR' : ∀ x ∈ R', x < G.m := fun x hx => hltR x (List.mem_filter.mp hx).1
          have hL'_le : L'.length ≤ P.L.length := List.length_filter_le _ _
          have hR'_le : R'.length ≤ P.R.length := List.length_filter_le _ _
          have hts_step : trimStack D h st.Fc (P :: rest) =
              match trimPair D h st.Fc P with
              | (F', none) => trimStack D h F' rest
              | (F', some P') => (F', P' :: rest) := by
            rw [trimStack]
            simp [htrue]; rfl
          rw [hts_step] at heq_c
          sep_step from ⟨G, D, st.Fc, P.L, h⟩ -- nLHi := tiP(...)
          sep_step from ⟨G, D, st.Fc, P.R, h⟩ -- nRHi := tiP(...)
          sep_step -- if nLHi == m
          · have hL'_nil : L' = [] := (intHi_eq_m_iff hltL').mp (by rw [← hnLHi]; exact hcond_3)
            sep_step -- if nRHi == m
            · have hR'_nil : R' = [] := (intHi_eq_m_iff hltR').mp (by rw [← hnRHi]; exact hcond_4)
              have htp : trimPair D h st.Fc P =
                  (match P.L, P.R with | a :: _, b :: _ => st.Fc.link a b true | _, _ => st.Fc, none) := by
                unfold trimPair
                dsimp only
                rw [show (P.L.filter fun b => decide (retH D b < h)) = [] from hL'_nil,
                  show (P.R.filter fun b => decide (retH D b < h)) = [] from hR'_nil]
                rfl
              rw [htp] at heq_c
              dsimp only at heq_c
              wr_set F' := match P.L, P.R with | a :: _, b :: _ => st.Fc.link a b true | _, _ => st.Fc
              have hrest_ch : ∀ Q ∈ rest, IsChain F' Q.L ∧ IsChain F' Q.R := by
                intro Q hQ
                cases hPL : P.L with
                | nil => simpa [F', hPL] using hch_c Q (List.mem_cons_of_mem _ hQ)
                | cons a as =>
                  cases hPR : P.R with
                  | nil => simpa [F', hPL, hPR] using hch_c Q (List.mem_cons_of_mem _ hQ)
                  | cons b bs =>
                    have ha_not : a ∉ stackEdges rest :=
                      hnd_split.2.2 a (List.mem_append_left _ (hPL ▸ List.mem_cons_self ..))
                    have haL : a ∉ Q.L := fun hm => ha_not (mem_stackEdges.mpr ⟨Q, hQ, MPair.mem_edges.mpr (Or.inl hm)⟩)
                    have haR : a ∉ Q.R := fun hm => ha_not (mem_stackEdges.mpr ⟨Q, hQ, MPair.mem_edges.mpr (Or.inr hm)⟩)
                    have hQch := hch_c Q (List.mem_cons_of_mem _ hQ)
                    simpa [F', hPL, hPR] using ⟨isChain_mono_link haL hQch.1, isChain_mono_link haR hQch.2⟩
              have ⟨hSlen_r, hElen_r⟩ := trimStack_lengths_le D h F' rest
              rw [heq_c] at hSlen_r hElen_r
              dsimp only at hSlen_r hElen_r
              have hE_cons : (stackEdges (P :: rest)).length =
                  P.L.length + P.R.length + (stackEdges rest).length := by
                simp [stackEdges, MPair.edges]; wr_omega
              have hinv_pop : ∀ st' : TrimStackState,
                  st'.Fc = F' → st'.Sc = rest →
                  st'.a1 = st.a1 → st'.a2 = st.a2 → st'.a3 = st.a3 → st'.a4 = st.a4 →
                  st'.go = 1 → TrimStackInv D h Sanc Fend Send st' := by
                intro st' h1 h2 h3 h4 h5 h6 h7
                exact ⟨by rw [h2, h3, h4, h5, h6]; exact hrep_cons.pop,
                  by rw [h2]; exact fun Q hQ => hsort_c Q (List.mem_cons_of_mem _ hQ),
                  by rw [h1, h2]; exact hrest_ch,
                  by rw [h2]; exact hnd_split.2.1,
                  by rw [h2]; exact fun x hx => hlt_c x (by simp [stackEdges] at hx ⊢; exact Or.inr hx),
                  by rw [h1, h2]; exact heq_c,
                  Or.inr h7, fun h0 => by wr_omega⟩
              have hL0 : (P.L.filter fun b => decide (retH D b < h)).length = 0 := by
                rw [show (P.L.filter fun b => decide (retH D b < h)) = [] from hL'_nil]; rfl
              have hR0 : (P.R.filter fun b => decide (retH D b < h)).length = 0 := by
                rw [show (P.R.filter fun b => decide (retH D b < h)) = [] from hR'_nil]; rfl
              have hpop_cred :
                  0 ≤ (600 * (↑(P :: rest).length - ↑Send.length) +
                        80 * (↑(stackEdges (P :: rest)).length - ↑(stackEdges Send).length) + (560 : ℤ)) -
                      (60 * (↑P.L.length : ℤ) + 60) - (60 * (↑P.R.length : ℤ) + 60) -
                      (600 * (↑rest.length - ↑Send.length) +
                        80 * (↑(stackEdges rest).length - ↑(stackEdges Send).length) + 560) - 440 := by
                simp only [List.length_cons, hE_cons]; wr_omega
              sep_step -- if qLLo < m
              · have hPL_ne : P.L ≠ [] := (intLo_lt_iff hltL).mp (hqLLo_eq ▸ hcond_5)
                obtain ⟨a, as, hPL_eq⟩ := List.exists_cons_of_ne_nil hPL_ne
                sep_step -- if qRLo < m
                · have hPR_ne : P.R ≠ [] := (intLo_lt_iff hltR).mp (hqRLo_eq ▸ hcond_6)
                  obtain ⟨b, bs, hPR_eq⟩ := List.exists_cons_of_ne_nil hPR_ne
                  have hF'_eq : F' = st.Fc.link a b true := by simp [F', hPL_eq, hPR_eq]
                  have ha_eq : qLLo = a := by rw [hqLLo_eq, hPL_eq]; rfl
                  have hb_eq : qRLo = b := by rw [hqRLo_eq, hPR_eq]; rfl
                  sep_step -- reassoc
                  sep_step -- mem[ref + qLLo] := qRLo
                  sep_step -- mem[flip + qLLo] := 1
                  sep_step -- sp := top
                  wr_set st' : TrimStackState :=
                    ⟨F', rest, st.a1, st.a2, st.a3, st.a4, 1, top, qLLo, qLHi, qRLo, qRHi, hL, hR, nLHi, nRHi⟩
                  have hinv' : TrimStackInv D h Sanc Fend Send st' :=
                    hinv_pop st' rfl rfl rfl rfl rfl rfl rfl
                  have hfold' :
                      Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
                      Assn.list ref ((refList G.m st.Fc).set qLLo qRLo) *
                      Assn.list flip ((flipList G.m st.Fc).set qLLo 1) *
                      Assn.list sLLo st.a1 * Assn.list sLHi st.a2 * Assn.list sRLo st.a3 * Assn.list sRHi st.a4 =
                      trimStackMem ht edst ref flip sLLo sLHi sRLo sRHi D st' := by
                    dsimp only [trimStackMem, st']
                    rw [hF'_eq, ha_eq, hb_eq, refList_set_link st.Fc true (by rw [← ha_eq]; exact hcond_5),
                      show (1 : ℕ) = true.toNat from rfl,
                      flipList_set_link st.Fc true (by rw [← ha_eq]; exact hcond_5)]
                  sep_apply hfold'
                  sep_step -- skip
                  · simp only [st', hgo1, ↓reduceIte, List.length_cons, hL0, hR0, Nat.sub_zero] at hpop_cred ⊢; wr_omega
                  · simp [st', hSc, hgo1]
                · have hPR_nil : P.R = [] := by
                    by_contra hne; exact absurd ((intLo_lt_iff hltR).mpr hne) (by wr_omega)
                  have hF'_eq : F' = st.Fc := by simp [F', hPL_eq, hPR_nil]
                  sep_step -- nop
                  sep_step -- sp := top
                  wr_set st' : TrimStackState :=
                    ⟨F', rest, st.a1, st.a2, st.a3, st.a4, 1, top, qLLo, qLHi, qRLo, qRHi, hL, hR, nLHi, nRHi⟩
                  have hinv' : TrimStackInv D h Sanc Fend Send st' :=
                    hinv_pop st' rfl rfl rfl rfl rfl rfl rfl
                  have hfold' :
                      Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
                      Assn.list ref (refList G.m st.Fc) * Assn.list flip (flipList G.m st.Fc) *
                      Assn.list sLLo st.a1 * Assn.list sLHi st.a2 * Assn.list sRLo st.a3 * Assn.list sRHi st.a4 =
                      trimStackMem ht edst ref flip sLLo sLHi sRLo sRHi D st' := by
                    dsimp only [trimStackMem, st']; rw [hF'_eq]
                  sep_apply hfold'
                  sep_step -- skip
                  · simp only [st', hgo1, ↓reduceIte, List.length_cons, hL0, hR0, Nat.sub_zero] at hpop_cred ⊢; wr_omega
                  · simp [st', hSc, hgo1]
              · have hPL_nil : P.L = [] := by
                  by_contra hne; exact absurd ((intLo_lt_iff hltL).mpr hne) (by wr_omega)
                have hF'_eq : F' = st.Fc := by simp [F', hPL_nil]
                sep_step -- nop
                sep_step -- sp := top
                wr_set st' : TrimStackState :=
                  ⟨F', rest, st.a1, st.a2, st.a3, st.a4, 1, top, qLLo, qLHi, qRLo, qRHi, hL, hR, nLHi, nRHi⟩
                have hinv' : TrimStackInv D h Sanc Fend Send st' :=
                  hinv_pop st' rfl rfl rfl rfl rfl rfl rfl
                have hfold' :
                    Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
                    Assn.list ref (refList G.m st.Fc) * Assn.list flip (flipList G.m st.Fc) *
                    Assn.list sLLo st.a1 * Assn.list sLHi st.a2 * Assn.list sRLo st.a3 * Assn.list sRHi st.a4 =
                    trimStackMem ht edst ref flip sLLo sLHi sRLo sRHi D st' := by
                  dsimp only [trimStackMem, st']; rw [hF'_eq]
                sep_apply hfold'
                sep_step -- skip
                · simp only [st', hgo1, ↓reduceIte, List.length_cons, hL0, hR0, Nat.sub_zero] at hpop_cred ⊢; wr_omega
                · simp [st', hSc, hgo1]
            · have hR'_ne : R' ≠ [] := fun h0 => hcond_4 (hnRHi.trans ((intHi_eq_m_iff hltR').mpr h0))
              obtain ⟨r, rs, hR'_eq⟩ := List.exists_cons_of_ne_nil hR'_ne
              have hR'_lo : intLo G.m R' = qRLo := by
                rw [hqRLo_eq]; unfold intLo; rw [head_eq_of_filter_ne_nil hsortP.2 hR'_ne]
              have hr_eq : r = qRLo := by
                have h1 : intLo G.m R' = r := by simp [intLo, hR'_eq]
                wr_omega
              have htp : trimPair D h st.Fc P =
                  (match P.L with | a :: _ => st.Fc.link a r true | [] => st.Fc, some ⟨[], R'⟩) := by
                unfold trimPair
                simp only [show (P.L.filter fun b => decide (retH D b < h)) = [] from hL'_nil,
                  show (P.R.filter fun b => decide (retH D b < h)) = r :: rs from hR'_eq]
                congr 1; simp [R', hR'_eq]
              rw [htp] at heq_c
              simp only [Prod.mk.injEq] at heq_c
              obtain ⟨hFend_eq, hSend_eq⟩ := heq_c
              have hSend_len : Send.length = rest.length + 1 := by rw [← hSend_eq]; rfl
              have hE_diff : (stackEdges (P :: rest)).length =
                  (stackEdges ((⟨[], R'⟩ : MPair) :: rest)).length + P.L.length +
                  (P.R.length - (P.R.filter fun b => decide (retH D b < h)).length) := by
                have hleR : (P.R.filter fun b => decide (retH D b < h)).length ≤ P.R.length :=
                  List.length_filter_le _ _
                simp only [stackEdges, List.flatMap_cons, MPair.edges, List.length_append, List.nil_append, R']
                wr_omega
              have hrep_new : StackRep G.m (⟨[], R'⟩ :: rest ++ Sanc)
                  (st.a1.set top G.m) (st.a2.set top G.m) (st.a3.set top qRLo) (st.a4.set top nRHi) := by
                have hpush := hrep_cons.pop.push (P := ⟨[], R'⟩) hr_lt
                rw [hnRHi]; simpa [htop_eq, intLo_nil, intHi_nil, hR'_lo] using hpush
              have hsort_new : ∀ Q ∈ (⟨[], R'⟩ : MPair) :: rest, SortedByH D Q.L ∧ SortedByH D Q.R := by
                intro Q hQ
                rcases List.mem_cons.mp hQ with rfl | hQ'
                · exact ⟨List.Pairwise.nil, hsortP.2.filter _⟩
                · exact hsort_c Q (List.mem_cons_of_mem _ hQ')
              have hnd_new : (stackEdges ((⟨[], R'⟩ : MPair) :: rest)).Nodup := by
                have hR'_nd : R'.Nodup := ((List.nodup_append.mp hnd_split.1).2.1).filter _
                simpa [stackEdges, MPair.edges] using List.nodup_append.mpr
                  ⟨hR'_nd, hnd_split.2.1, fun x hx y hy heq =>
                    hnd_split.2.2 x (List.mem_append_right _ (List.mem_filter.mp hx).1) (heq ▸ hy)⟩
              have hlt_new : ∀ x ∈ stackEdges ((⟨[], R'⟩ : MPair) :: rest), x < G.m := by
                intro x hx
                simp only [stackEdges, List.flatMap_cons, MPair.edges, List.nil_append, List.mem_append] at hx
                rcases hx with h1 | h2
                · exact hltR' x h1
                · exact hlt_c x (by simp [stackEdges] at h2 ⊢; exact Or.inr h2)
              have heq_new : trimStack D h Fend ((⟨[], R'⟩ : MPair) :: rest) = (Fend, Send) := by
                unfold trimStack
                have hnf : (⟨[], R'⟩ : MPair).hasAtLeast D h = false := by simp [MPair.hasAtLeast, R']
                simp [hnf, hSend_eq]
              have hL0 : (P.L.filter fun b => decide (retH D b < h)).length = 0 := by
                rw [show (P.L.filter fun b => decide (retH D b < h)) = [] from hL'_nil]; rfl
              have hbr2_cred :
                  0 ≤ (600 * (↑rest.length + 1 - ↑Send.length) +
                        80 * (↑(stackEdges (P :: rest)).length - ↑(stackEdges Send).length) + (560 : ℤ)) -
                      (60 * (↑P.L.length : ℤ) + 60) -
                      (60 * (↑(P.R.length - (P.R.filter fun b => decide (retH D b < h)).length) : ℤ) + 60) -
                      (600 * (↑(((⟨[], R'⟩ : MPair) :: rest).length) - ↑Send.length) +
                        80 * (↑(stackEdges ((⟨[], R'⟩ : MPair) :: rest)).length - ↑(stackEdges Send).length) + 10) - 420 := by
                rw [hE_diff]; simp only [List.length_cons]; wr_omega
              sep_step -- if qLLo < m
              · have hPL_ne : P.L ≠ [] := (intLo_lt_iff hltL).mp (hqLLo_eq ▸ hcond_5)
                obtain ⟨a, as, hPL_eq⟩ := List.exists_cons_of_ne_nil hPL_ne
                have ha_eq : qLLo = a := by rw [hqLLo_eq, hPL_eq]; rfl
                have hFend_eq' : st.Fc.link a r true = Fend := by simpa [hPL_eq] using hFend_eq
                have hch_new : ∀ Q ∈ (⟨[], R'⟩ : MPair) :: rest, IsChain Fend Q.L ∧ IsChain Fend Q.R := by
                  have ha_not_R : a ∉ P.R := fun hm =>
                    (List.nodup_append.mp hnd_split.1).2.2 a (hPL_eq ▸ List.mem_cons_self ..) a hm rfl
                  have ha_not_rest : a ∉ stackEdges rest :=
                    hnd_split.2.2 a (List.mem_append_left _ (hPL_eq ▸ List.mem_cons_self ..))
                  intro Q hQ; rw [← hFend_eq']
                  rcases List.mem_cons.mp hQ with rfl | hQ'
                  · refine ⟨trivial, isChain_mono_link (fun hm => ha_not_R (List.mem_filter.mp hm).1)
                      (isChain_of_prefix (filter_lt_prefix_of_sorted hsortP.2) hchP.2)⟩
                  · have hQch := hch_c Q (List.mem_cons_of_mem _ hQ')
                    exact ⟨isChain_mono_link (fun hm => ha_not_rest (mem_stackEdges.mpr ⟨Q, hQ', MPair.mem_edges.mpr (Or.inl hm)⟩)) hQch.1,
                      isChain_mono_link (fun hm => ha_not_rest (mem_stackEdges.mpr ⟨Q, hQ', MPair.mem_edges.mpr (Or.inr hm)⟩)) hQch.2⟩
                sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
                wr_set st' : TrimStackState :=
                  ⟨Fend, ⟨[], R'⟩ :: rest, st.a1.set top G.m, st.a2.set top G.m, st.a3.set top qRLo, st.a4.set top nRHi,
                    0, top, qLLo, qLHi, qRLo, qRHi, hL, hR, nLHi, nRHi⟩
                have hinv' : TrimStackInv D h Sanc Fend Send st' :=
                  ⟨hrep_new, hsort_new, hch_new, hnd_new, hlt_new, heq_new, Or.inl rfl, fun _ => ⟨rfl, hSend_eq⟩⟩
                have hfold' :
                    Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
                    Assn.list ref ((refList G.m st.Fc).set qLLo qRLo) *
                    Assn.list flip ((flipList G.m st.Fc).set qLLo 1) *
                    Assn.list sLLo (st.a1.set top G.m) * Assn.list sLHi (st.a2.set top G.m) *
                    Assn.list sRLo (st.a3.set top qRLo) * Assn.list sRHi (st.a4.set top nRHi) =
                    trimStackMem ht edst ref flip sLLo sLHi sRLo sRHi D st' := by
                  dsimp only [trimStackMem, st']
                  rw [← hFend_eq', ha_eq, ← hr_eq, refList_set_link st.Fc true (by rw [← ha_eq]; exact hcond_5),
                    show (1 : ℕ) = true.toNat from rfl,
                    flipList_set_link st.Fc true (by rw [← ha_eq]; exact hcond_5)]
                sep_apply hfold'
                sep_step -- skip
                · simp only [st', hgo1, ↓reduceIte, List.length_cons, hL0, Nat.sub_zero] at hbr2_cred ⊢; wr_omega
                · simp [st', hgo1]
              · have hPL_nil : P.L = [] := by
                  by_contra hne; exact absurd ((intLo_lt_iff hltL).mpr hne) (by wr_omega)
                have hFend_eq' : st.Fc = Fend := by simpa [hPL_nil] using hFend_eq
                have hch_new : ∀ Q ∈ (⟨[], R'⟩ : MPair) :: rest, IsChain Fend Q.L ∧ IsChain Fend Q.R := by
                  intro Q hQ; rw [← hFend_eq']
                  rcases List.mem_cons.mp hQ with rfl | hQ'
                  · exact ⟨trivial, isChain_of_prefix (filter_lt_prefix_of_sorted hsortP.2) hchP.2⟩
                  · exact hch_c Q (List.mem_cons_of_mem _ hQ')
                sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
                wr_set st' : TrimStackState :=
                  ⟨Fend, ⟨[], R'⟩ :: rest, st.a1.set top G.m, st.a2.set top G.m, st.a3.set top qRLo, st.a4.set top nRHi,
                    0, top, qLLo, qLHi, qRLo, qRHi, hL, hR, nLHi, nRHi⟩
                have hinv' : TrimStackInv D h Sanc Fend Send st' :=
                  ⟨hrep_new, hsort_new, hch_new, hnd_new, hlt_new, heq_new, Or.inl rfl, fun _ => ⟨rfl, hSend_eq⟩⟩
                have hfold' :
                    Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
                    Assn.list ref (refList G.m st.Fc) * Assn.list flip (flipList G.m st.Fc) *
                    Assn.list sLLo (st.a1.set top G.m) * Assn.list sLHi (st.a2.set top G.m) *
                    Assn.list sRLo (st.a3.set top qRLo) * Assn.list sRHi (st.a4.set top nRHi) =
                    trimStackMem ht edst ref flip sLLo sLHi sRLo sRHi D st' := by
                  dsimp only [trimStackMem, st']; rw [hFend_eq']
                sep_apply hfold'
                sep_step -- skip
                · simp only [st', hgo1, ↓reduceIte, List.length_cons, hL0, Nat.sub_zero] at hbr2_cred ⊢; wr_omega
                · simp [st', hgo1]
          · have hL'_ne : L' ≠ [] := fun h0 => hcond_3 (hnLHi.trans ((intHi_eq_m_iff hltL').mpr h0))
            obtain ⟨l, ls, hL'_eq⟩ := List.exists_cons_of_ne_nil hL'_ne
            have hL'_lo : intLo G.m L' = qLLo := by
              rw [hqLLo_eq]; unfold intLo; rw [head_eq_of_filter_ne_nil hsortP.1 hL'_ne]
            have hl_eq : l = qLLo := by
              have h1 : intLo G.m L' = l := by simp [intLo, hL'_eq]
              wr_omega
            sep_step -- if nRHi == m
            · have hR'_nil : R' = [] := (intHi_eq_m_iff hltR').mp (by rw [← hnRHi]; exact hcond_4)
              have htp : trimPair D h st.Fc P =
                  (match P.R with | b :: _ => st.Fc.link b l true | [] => st.Fc, some ⟨L', []⟩) := by
                unfold trimPair
                simp only [show (P.L.filter fun b => decide (retH D b < h)) = l :: ls from hL'_eq,
                  show (P.R.filter fun b => decide (retH D b < h)) = [] from hR'_nil]
                congr 1; simp [L', hL'_eq]
              rw [htp] at heq_c
              simp only [Prod.mk.injEq] at heq_c
              obtain ⟨hFend_eq, hSend_eq⟩ := heq_c
              have hSend_len : Send.length = rest.length + 1 := by rw [← hSend_eq]; rfl
              have hE_diff : (stackEdges (P :: rest)).length =
                  (stackEdges ((⟨L', []⟩ : MPair) :: rest)).length +
                  (P.L.length - (P.L.filter fun b => decide (retH D b < h)).length) + P.R.length := by
                have hleL : (P.L.filter fun b => decide (retH D b < h)).length ≤ P.L.length :=
                  List.length_filter_le _ _
                simp only [stackEdges, List.flatMap_cons, MPair.edges, List.length_append, List.append_nil, L']
                wr_omega
              have hrep_new : StackRep G.m (⟨L', []⟩ :: rest ++ Sanc)
                  (st.a1.set top qLLo) (st.a2.set top nLHi) (st.a3.set top G.m) (st.a4.set top G.m) := by
                have hpush := hrep_cons.pop.push (P := ⟨L', []⟩) hr_lt
                rw [hnLHi]; simpa [htop_eq, intLo_nil, intHi_nil, hL'_lo] using hpush
              have hsort_new : ∀ Q ∈ (⟨L', []⟩ : MPair) :: rest, SortedByH D Q.L ∧ SortedByH D Q.R := by
                intro Q hQ
                rcases List.mem_cons.mp hQ with rfl | hQ'
                · exact ⟨hsortP.1.filter _, List.Pairwise.nil⟩
                · exact hsort_c Q (List.mem_cons_of_mem _ hQ')
              have hnd_new : (stackEdges ((⟨L', []⟩ : MPair) :: rest)).Nodup := by
                have hL'_nd : L'.Nodup := ((List.nodup_append.mp hnd_split.1).1).filter _
                simpa [stackEdges, MPair.edges] using List.nodup_append.mpr
                  ⟨hL'_nd, hnd_split.2.1, fun x hx y hy heq =>
                    hnd_split.2.2 x (List.mem_append_left _ (List.mem_filter.mp hx).1) (heq ▸ hy)⟩
              have hlt_new : ∀ x ∈ stackEdges ((⟨L', []⟩ : MPair) :: rest), x < G.m := by
                intro x hx
                simp only [stackEdges, List.flatMap_cons, MPair.edges, List.append_nil, List.mem_append] at hx
                rcases hx with h1 | h2
                · exact hltL' x h1
                · exact hlt_c x (by simp [stackEdges] at h2 ⊢; exact Or.inr h2)
              have heq_new : trimStack D h Fend ((⟨L', []⟩ : MPair) :: rest) = (Fend, Send) := by
                unfold trimStack
                have hnf : (⟨L', []⟩ : MPair).hasAtLeast D h = false := by simp [MPair.hasAtLeast, L']
                simp [hnf, hSend_eq]
              have hR0 : (P.R.filter fun b => decide (retH D b < h)).length = 0 := by
                rw [show (P.R.filter fun b => decide (retH D b < h)) = [] from hR'_nil]; rfl
              have hbr3_cred :
                  0 ≤ (600 * (↑rest.length + 1 - ↑Send.length) +
                        80 * (↑(stackEdges (P :: rest)).length - ↑(stackEdges Send).length) + (560 : ℤ)) -
                      (60 * (↑(P.L.length - (P.L.filter fun b => decide (retH D b < h)).length) : ℤ) + 60) -
                      (60 * (↑P.R.length : ℤ) + 60) -
                      (600 * (↑(((⟨L', []⟩ : MPair) :: rest).length) - ↑Send.length) +
                        80 * (↑(stackEdges ((⟨L', []⟩ : MPair) :: rest)).length - ↑(stackEdges Send).length) + 10) - 420 := by
                rw [hE_diff]; simp only [List.length_cons]; wr_omega
              sep_step -- if qRLo < m
              · have hPR_ne : P.R ≠ [] := (intLo_lt_iff hltR).mp (hqRLo_eq ▸ hcond_5)
                obtain ⟨b, bs, hPR_eq⟩ := List.exists_cons_of_ne_nil hPR_ne
                have hb_eq : qRLo = b := by rw [hqRLo_eq, hPR_eq]; rfl
                have hFend_eq' : st.Fc.link b l true = Fend := by simpa [hPR_eq] using hFend_eq
                have hch_new : ∀ Q ∈ (⟨L', []⟩ : MPair) :: rest, IsChain Fend Q.L ∧ IsChain Fend Q.R := by
                  have hb_not_L : b ∉ P.L := fun hm =>
                    (List.nodup_append.mp hnd_split.1).2.2 b hm b (hPR_eq ▸ List.mem_cons_self ..) rfl
                  have hb_not_rest : b ∉ stackEdges rest :=
                    hnd_split.2.2 b (List.mem_append_right _ (hPR_eq ▸ List.mem_cons_self ..))
                  intro Q hQ; rw [← hFend_eq']
                  rcases List.mem_cons.mp hQ with rfl | hQ'
                  · exact ⟨isChain_mono_link (fun hm => hb_not_L (List.mem_filter.mp hm).1)
                      (isChain_of_prefix (filter_lt_prefix_of_sorted hsortP.1) hchP.1), trivial⟩
                  · have hQch := hch_c Q (List.mem_cons_of_mem _ hQ')
                    exact ⟨isChain_mono_link (fun hm => hb_not_rest (mem_stackEdges.mpr ⟨Q, hQ', MPair.mem_edges.mpr (Or.inl hm)⟩)) hQch.1,
                      isChain_mono_link (fun hm => hb_not_rest (mem_stackEdges.mpr ⟨Q, hQ', MPair.mem_edges.mpr (Or.inr hm)⟩)) hQch.2⟩
                sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
                wr_set st' : TrimStackState :=
                  ⟨Fend, ⟨L', []⟩ :: rest, st.a1.set top qLLo, st.a2.set top nLHi, st.a3.set top G.m, st.a4.set top G.m,
                    0, top, qLLo, qLHi, qRLo, qRHi, hL, hR, nLHi, nRHi⟩
                have hinv' : TrimStackInv D h Sanc Fend Send st' :=
                  ⟨hrep_new, hsort_new, hch_new, hnd_new, hlt_new, heq_new, Or.inl rfl, fun _ => ⟨rfl, hSend_eq⟩⟩
                have hfold' :
                    Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
                    Assn.list ref ((refList G.m st.Fc).set qRLo qLLo) *
                    Assn.list flip ((flipList G.m st.Fc).set qRLo 1) *
                    Assn.list sLLo (st.a1.set top qLLo) * Assn.list sLHi (st.a2.set top nLHi) *
                    Assn.list sRLo (st.a3.set top G.m) * Assn.list sRHi (st.a4.set top G.m) =
                    trimStackMem ht edst ref flip sLLo sLHi sRLo sRHi D st' := by
                  dsimp only [trimStackMem, st']
                  rw [← hFend_eq', hb_eq, ← hl_eq, refList_set_link st.Fc true (by rw [← hb_eq]; exact hcond_5),
                    show (1 : ℕ) = true.toNat from rfl,
                    flipList_set_link st.Fc true (by rw [← hb_eq]; exact hcond_5)]
                sep_apply hfold'
                sep_step -- skip
                · simp only [st', hgo1, ↓reduceIte, List.length_cons, hR0, Nat.sub_zero] at hbr3_cred ⊢; wr_omega
                · simp [st', hgo1]
              · have hPR_nil : P.R = [] := by
                  by_contra hne; exact absurd ((intLo_lt_iff hltR).mpr hne) (by wr_omega)
                have hFend_eq' : st.Fc = Fend := by simpa [hPR_nil] using hFend_eq
                have hch_new : ∀ Q ∈ (⟨L', []⟩ : MPair) :: rest, IsChain Fend Q.L ∧ IsChain Fend Q.R := by
                  intro Q hQ; rw [← hFend_eq']
                  rcases List.mem_cons.mp hQ with rfl | hQ'
                  · exact ⟨isChain_of_prefix (filter_lt_prefix_of_sorted hsortP.1) hchP.1, trivial⟩
                  · exact hch_c Q (List.mem_cons_of_mem _ hQ')
                sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
                wr_set st' : TrimStackState :=
                  ⟨Fend, ⟨L', []⟩ :: rest, st.a1.set top qLLo, st.a2.set top nLHi, st.a3.set top G.m, st.a4.set top G.m,
                    0, top, qLLo, qLHi, qRLo, qRHi, hL, hR, nLHi, nRHi⟩
                have hinv' : TrimStackInv D h Sanc Fend Send st' :=
                  ⟨hrep_new, hsort_new, hch_new, hnd_new, hlt_new, heq_new, Or.inl rfl, fun _ => ⟨rfl, hSend_eq⟩⟩
                have hfold' :
                    Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
                    Assn.list ref (refList G.m st.Fc) * Assn.list flip (flipList G.m st.Fc) *
                    Assn.list sLLo (st.a1.set top qLLo) * Assn.list sLHi (st.a2.set top nLHi) *
                    Assn.list sRLo (st.a3.set top G.m) * Assn.list sRHi (st.a4.set top G.m) =
                    trimStackMem ht edst ref flip sLLo sLHi sRLo sRHi D st' := by
                  dsimp only [trimStackMem, st']; rw [hFend_eq']
                sep_apply hfold'
                sep_step -- skip
                · simp only [st', hgo1, ↓reduceIte, List.length_cons, hR0, Nat.sub_zero] at hbr3_cred ⊢; wr_omega
                · simp [st', hgo1]
            · have hR'_ne : R' ≠ [] := fun h0 => hcond_4 (hnRHi.trans ((intHi_eq_m_iff hltR').mpr h0))
              obtain ⟨r, rs, hR'_eq⟩ := List.exists_cons_of_ne_nil hR'_ne
              have hR'_lo : intLo G.m R' = qRLo := by
                rw [hqRLo_eq]; unfold intLo; rw [head_eq_of_filter_ne_nil hsortP.2 hR'_ne]
              have htp : trimPair D h st.Fc P = (st.Fc, some ⟨L', R'⟩) := by
                unfold trimPair
                simp only [show (P.L.filter fun b => decide (retH D b < h)) = l :: ls from hL'_eq,
                  show (P.R.filter fun b => decide (retH D b < h)) = r :: rs from hR'_eq]
                congr 1; simp [L', R', hL'_eq, hR'_eq]
              rw [htp] at heq_c
              simp only [Prod.mk.injEq] at heq_c
              obtain ⟨hFend_eq, hSend_eq⟩ := heq_c
              have hSend_len : Send.length = rest.length + 1 := by rw [← hSend_eq]; rfl
              have hE_diff : (stackEdges (P :: rest)).length =
                  (stackEdges ((⟨L', R'⟩ : MPair) :: rest)).length +
                  (P.L.length - (P.L.filter fun b => decide (retH D b < h)).length) +
                  (P.R.length - (P.R.filter fun b => decide (retH D b < h)).length) := by
                have hleL : (P.L.filter fun b => decide (retH D b < h)).length ≤ P.L.length :=
                  List.length_filter_le _ _
                have hleR : (P.R.filter fun b => decide (retH D b < h)).length ≤ P.R.length :=
                  List.length_filter_le _ _
                simp only [stackEdges, List.flatMap_cons, MPair.edges, List.length_append, L', R']
                wr_omega
              have hrep_new : StackRep G.m (⟨L', R'⟩ :: rest ++ Sanc)
                  (st.a1.set top qLLo) (st.a2.set top nLHi) (st.a3.set top qRLo) (st.a4.set top nRHi) := by
                have hpush := hrep_cons.pop.push (P := ⟨L', R'⟩) hr_lt
                rw [hnLHi, hnRHi]; simpa [htop_eq, hL'_lo, hR'_lo] using hpush
              have hsort_new : ∀ Q ∈ (⟨L', R'⟩ : MPair) :: rest, SortedByH D Q.L ∧ SortedByH D Q.R := by
                intro Q hQ
                rcases List.mem_cons.mp hQ with rfl | hQ'
                · exact ⟨hsortP.1.filter _, hsortP.2.filter _⟩
                · exact hsort_c Q (List.mem_cons_of_mem _ hQ')
              have hch_new : ∀ Q ∈ (⟨L', R'⟩ : MPair) :: rest, IsChain Fend Q.L ∧ IsChain Fend Q.R := by
                intro Q hQ; rw [← hFend_eq]
                rcases List.mem_cons.mp hQ with rfl | hQ'
                · exact ⟨isChain_of_prefix (filter_lt_prefix_of_sorted hsortP.1) hchP.1,
                    isChain_of_prefix (filter_lt_prefix_of_sorted hsortP.2) hchP.2⟩
                · exact hch_c Q (List.mem_cons_of_mem _ hQ')
              have hnd_new : (stackEdges ((⟨L', R'⟩ : MPair) :: rest)).Nodup := by
                have hLR_nd : (L' ++ R').Nodup := List.nodup_append.mpr
                  ⟨((List.nodup_append.mp hnd_split.1).1).filter _,
                    ((List.nodup_append.mp hnd_split.1).2.1).filter _,
                    fun x hx y hy => (List.nodup_append.mp hnd_split.1).2.2 x (List.mem_filter.mp hx).1
                      y (List.mem_filter.mp hy).1⟩
                simpa [stackEdges, MPair.edges] using List.nodup_append.mpr
                  ⟨hLR_nd, hnd_split.2.1, fun x hx y hy heq => by
                    rcases List.mem_append.mp hx with h1 | h2
                    · exact hnd_split.2.2 x (List.mem_append_left _ (List.mem_filter.mp h1).1) (heq ▸ hy)
                    · exact hnd_split.2.2 x (List.mem_append_right _ (List.mem_filter.mp h2).1) (heq ▸ hy)⟩
              have hlt_new : ∀ x ∈ stackEdges ((⟨L', R'⟩ : MPair) :: rest), x < G.m := by
                intro x hx
                simp only [stackEdges, List.flatMap_cons, MPair.edges, List.mem_append] at hx
                rcases hx with (h1 | h2) | h3
                · exact hltL' x h1
                · exact hltR' x h2
                · exact hlt_c x (by simp [stackEdges] at h3 ⊢; exact Or.inr h3)
              have heq_new : trimStack D h Fend ((⟨L', R'⟩ : MPair) :: rest) = (Fend, Send) := by
                unfold trimStack
                have hnf : (⟨L', R'⟩ : MPair).hasAtLeast D h = false := by simp [MPair.hasAtLeast, L', R']
                simp [hnf, hSend_eq]
              have hbr4_cred :
                  0 ≤ (600 * (↑rest.length + 1 - ↑Send.length) +
                        80 * (↑(stackEdges (P :: rest)).length - ↑(stackEdges Send).length) + (560 : ℤ)) -
                      (60 * (↑(P.L.length - (P.L.filter fun b => decide (retH D b < h)).length) : ℤ) + 60) -
                      (60 * (↑(P.R.length - (P.R.filter fun b => decide (retH D b < h)).length) : ℤ) + 60) -
                      (600 * (↑(((⟨L', R'⟩ : MPair) :: rest).length) - ↑Send.length) +
                        80 * (↑(stackEdges ((⟨L', R'⟩ : MPair) :: rest)).length - ↑(stackEdges Send).length) + 10) - 420 := by
                rw [hE_diff]
                simp only [List.length_cons]
                wr_omega
              sep_step; sep_step; sep_step; sep_step; sep_step
              wr_set st' : TrimStackState :=
                ⟨Fend, ⟨L', R'⟩ :: rest, st.a1.set top qLLo, st.a2.set top nLHi, st.a3.set top qRLo, st.a4.set top nRHi,
                  0, top, qLLo, qLHi, qRLo, qRHi, hL, hR, nLHi, nRHi⟩
              have hinv' : TrimStackInv D h Sanc Fend Send st' :=
                ⟨hrep_new, hsort_new, hch_new, hnd_new, hlt_new, heq_new, Or.inl rfl, fun _ => ⟨rfl, hSend_eq⟩⟩
              have hfold' :
                  Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
                  Assn.list ref (refList G.m st.Fc) * Assn.list flip (flipList G.m st.Fc) *
                  Assn.list sLLo (st.a1.set top qLLo) * Assn.list sLHi (st.a2.set top nLHi) *
                  Assn.list sRLo (st.a3.set top qRLo) * Assn.list sRHi (st.a4.set top nRHi) =
                  trimStackMem ht edst ref flip sLLo sLHi sRLo sRHi D st' := by
                dsimp only [trimStackMem, st']; rw [hFend_eq]
              sep_apply hfold'
              sep_step -- skip
              · simp only [st', hgo1, ↓reduceIte, Nat.zero_ne_one]; wr_omega
              · simp [st', hgo1]
    · have hSc_nil : st.Sc = [] := by
        cases h0 : st.Sc with
        | nil => rfl
        | cons _ _ => rw [h0] at hcond_1; simp only [List.length_cons] at hcond_1; wr_omega
      have hend_eq : st.Fc = Fend ∧ ([] : List MPair) = Send := by
        have heq_c := hinv.eq; rw [hSc_nil] at heq_c; simp [trimStack] at heq_c; exact ⟨heq_c.1, heq_c.2.symm⟩
      sep_step -- go := 0
      wr_set st' : TrimStackState :=
        ⟨st.Fc, [], st.a1, st.a2, st.a3, st.a4, 0, st.top, st.q1, st.q2, st.q3, st.q4, st.h1, st.h2, st.n1, st.n2⟩
      have hinv' : TrimStackInv D h Sanc Fend Send st' :=
        ⟨(by dsimp only [st']; rw [← hSc_nil]; exact hinv.rep),
         fun P hP => by simp [st'] at hP,
         fun P hP => by simp [st'] at hP,
         by simp [st', stackEdges],
         fun x hx => by simp [st', stackEdges] at hx,
         (by dsimp only [st']; rw [← hSc_nil]; exact hinv.eq),
         Or.inl rfl, fun _ => hend_eq⟩
      have hfold' :
          Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
          Assn.list ref (refList G.m st.Fc) * Assn.list flip (flipList G.m st.Fc) *
          Assn.list sLLo st.a1 * Assn.list sLHi st.a2 * Assn.list sRLo st.a3 * Assn.list sRHi st.a4 =
          trimStackMem ht edst ref flip sLLo sLHi sRLo sRHi D st' := rfl
      sep_apply hfold'
      sep_step -- skip
      · simp [st', hSc_nil, hgo1]; wr_omega
      · simp [st', hSc_nil]
      · simp [st', hgo1]
  · obtain ⟨hF_eq, hS_eq⟩ := hinv.done hcond
    have hrep_end := hinv.rep
    have hunf : trimStackMem ht edst ref flip sLLo sLHi sRLo sRHi D st =
        Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
        Assn.list ref (refList G.m st.Fc) * Assn.list flip (flipList G.m st.Fc) *
        Assn.list sLLo st.a1 * Assn.list sLHi st.a2 * Assn.list sRLo st.a3 * Assn.list sRHi st.a4 := rfl
    sep_apply hunf
    rw [hF_eq, hS_eq] at *
    sep_run
    simp only [hEnd]; exact hrep_end
  · simp only [trimStackCost, st0, hEnd]; push_cast; wr_omega

/-! ## 5. `collapseStepProc` and `collapseChildProc` -/

wram_def collapseStepProc (haP liP : ℕ)
    (ht, edst, ref, flip, qLLo, qLHi, qRLo, qRHi, rLo, rHi, buf, lowpt1, lowptRep, m) {
  if qLLo < m {
    if qRLo < m {
      return 0
    } else {
      ab := haP(ht, edst, qLLo, qLHi, lowpt1, m)
      if ab == 1 {
        tmp := liP(ref, flip, qLLo, qLHi, rLo, rHi, buf, m)
        return 1
      } else {
        if lowptRep < m {
          mem[ref + qLLo] := lowptRep
          mem[flip + qLLo] := 0
          mem[buf + 0] := rLo
          mem[buf + 1] := rHi
          return 1
        } else {
          mem[buf + 0] := rLo
          mem[buf + 1] := rHi
          return 1
        }
      }
    }
  } else {
    ab := haP(ht, edst, qRLo, qRHi, lowpt1, m)
    if ab == 1 {
      tmp := liP(ref, flip, qRLo, qRHi, rLo, rHi, buf, m)
      return 1
    } else {
      if lowptRep < m {
        mem[ref + qRLo] := lowptRep
        mem[flip + qRLo] := 0
        mem[buf + 0] := rLo
        mem[buf + 1] := rHi
        return 1
      } else {
        mem[buf + 0] := rLo
        mem[buf + 1] := rHi
        return 1
      }
    }
  }
}

/-- One step of `Solver.collapseChild` on a single pair `Q`. -/
def collapseOne {G : Graph} (D : DfsForest G) (lowpt1 : ℕ) (lowptRep : Option ℕ)
    (F : SignForest) (Q : MPair) (rAcc : List ℕ) : Option (SignForest × List ℕ) :=
  if !Q.L.isEmpty && !Q.R.isEmpty then none
  else
    let es := Q.L ++ Q.R
    if intervalHasAbove D es lowpt1 then some (linkIntervals F es rAcc)
    else
      let F' := match es with
        | b :: _ => lowptRep.elim F (fun r => F.link b r false)
        | [] => F
      some (F', rAcc)

theorem collapseChild_cons_eq {G : Graph} (D : DfsForest G) (lowpt1 : ℕ) (lowptRep : Option ℕ)
    (F : SignForest) (Q : MPair) (rest : List MPair) (rAcc : List ℕ) :
    collapseChild D lowpt1 lowptRep F (Q :: rest) rAcc =
      match collapseOne D lowpt1 lowptRep F Q rAcc with
      | none => none
      | some (F', rAcc') => collapseChild D lowpt1 lowptRep F' rest rAcc' := by
  simp only [collapseChild, collapseOne]
  split_ifs <;> rfl

/-- Specification of `collapseStepProc`: executes `collapseOne` in `O(1)` time. -/
def collapseStepSpec (w : ℕ) :
    Spec (Sigma fun G : Graph =>
      DfsForest G × SignForest × MPair × List ℕ × List ℕ × ℕ × Option ℕ) where
  pre := fun ⟨G, D, F, Q, rAcc, buf0, lowpt1, lowptRep⟩ args =>
    ⨆ (ht : ℕ) (edst : ℕ) (ref : ℕ) (flip : ℕ) (buf : ℕ),
      ⌜args = [ht, edst, ref, flip, intLo G.m Q.L, intHi G.m Q.L, intLo G.m Q.R, intHi G.m Q.R,
                intLo G.m rAcc, intHi G.m rAcc, buf, lowpt1, lowptRep.getD G.m, G.m] ∧
        G.IsSimple ∧ buf0.length = 2 ∧
        (Q.L ≠ [] ∨ Q.R ≠ []) ∧ SortedByH D Q.L ∧ SortedByH D Q.R ∧
        (∀ x ∈ Q.L, x < G.m) ∧ (∀ x ∈ Q.R, x < G.m) ∧ (∀ x ∈ rAcc, x < G.m) ∧
        (∀ r, lowptRep = some r → r < G.m) ∧ 1 < 2 ^ w⌝ *
      Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
      Assn.list ref (refList G.m F) * Assn.list flip (flipList G.m F) * Assn.list buf buf0
  post := fun ⟨G, D, F, Q, rAcc, _, lowpt1, lowptRep⟩ args res =>
    ⨆ (ht : ℕ) (edst : ℕ) (ref : ℕ) (flip : ℕ) (buf : ℕ),
      ⌜args = [ht, edst, ref, flip, intLo G.m Q.L, intHi G.m Q.L, intLo G.m Q.R, intHi G.m Q.R,
                intLo G.m rAcc, intHi G.m rAcc, buf, lowpt1, lowptRep.getD G.m, G.m]⌝ *
      Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
      match collapseOne D lowpt1 lowptRep F Q rAcc with
      | none =>
        ⨆ (rf : List ℕ) (fl : List ℕ) (bf : List ℕ),
          ⌜res = 0 ∧ rf.length = G.m ∧ fl.length = G.m ∧ bf.length = 2⌝ *
          Assn.list ref rf * Assn.list flip fl * Assn.list buf bf
      | some (F', rAcc') =>
        ⌜res = 1⌝ *
        Assn.list ref (refList G.m F') * Assn.list flip (flipList G.m F') *
        Assn.list buf [intLo G.m rAcc', intHi G.m rAcc']

theorem collapseStepProc_meets {w : ℕ} {p : Program} {f haP liP : ℕ}
    (hp : p.procs[f]? = some (collapseStepProc haP liP))
    (hha : Meets w p haP ((hasAboveSpec w).withCost fun _ _ => 30))
    (hli : Meets w p liP ((linkIntervalsSpec w).withCost fun _ _ => 45)) :
    Meets w p f ((collapseStepSpec w).withCost fun _ _ => 140) := by
  sep_enter ⟨G, D, F, Q, rAcc, buf0, lowpt1, lowptRep⟩
    with hG hbuf0 hneQ hsortL hsortR hltL hltR hltRacc hrep_lt hw
  sep_step -- if qLLo < m
  · have hQL_ne : Q.L ≠ [] := (intLo_lt_iff hltL).mp hcond
    sep_step -- if qRLo < m
    · have hQR_ne : Q.R ≠ [] := (intLo_lt_iff hltR).mp hcond_1
      have hnone : collapseOne D lowpt1 lowptRep F Q rAcc = none := by
        simp [collapseOne, hQL_ne, hQR_ne]
      sep_run
      rw [hnone]; sep_entail
    · have hQR_nil : Q.R = [] := by
        by_contra hne; exact absurd ((intLo_lt_iff hltR).mpr hne) (by wr_omega)
      have hes : Q.L ++ Q.R = Q.L := by simp [hQR_nil]
      sep_step from ⟨G, D, Q.L, lowpt1⟩ -- ab := haP(...)
      sep_step -- if ab == 1
      · have hab : intervalHasAbove D Q.L lowpt1 = true := by
          cases h : intervalHasAbove D Q.L lowpt1 <;> simp_all
        have hcol : collapseOne D lowpt1 lowptRep F Q rAcc = some ((linkIntervals F Q.L rAcc).1, Q.L ++ rAcc) := by
          rw [← linkIntervals_snd F Q.L rAcc]; simp [collapseOne, hQR_nil, hab]
        sep_step from (G.m, F, Q.L, rAcc, buf0) -- liP(...)
        sep_run
        rw [hcol]; sep_entail
      · have hab : intervalHasAbove D Q.L lowpt1 = false := by
          cases h : intervalHasAbove D Q.L lowpt1 <;> simp_all
        obtain ⟨b, bs, hQL_eq⟩ := List.exists_cons_of_ne_nil hQL_ne
        have hb_eq : intLo G.m Q.L = b := by simp [intLo, hQL_eq]
        sep_step -- if lowptRep < m
        · cases hrep : lowptRep with
          | none => simp [hrep] at hcond_3
          | some r =>
            have hcol : collapseOne D lowpt1 (some r) F Q rAcc = some (F.link b r false, rAcc) := by
              unfold collapseOne; dsimp only; rw [hQR_nil, List.append_nil, hab, hQL_eq]; rfl
            sep_run
            rw [hcol]; sep_entail
            · rw [hb_eq]; simpa using refList_set_link F false (by rw [← hb_eq]; exact hcond)
            · rw [hb_eq]; simpa using flipList_set_link F false (by rw [← hb_eq]; exact hcond)
            · apply List.ext_getElem (by simp [hbuf0])
              intro i hi _; simp at hi
              rcases (show i = 0 ∨ i = 1 by wr_omega) with rfl | rfl <;> simp
        · have hrep_none : lowptRep = none := by
            cases hrep : lowptRep with
            | none => rfl
            | some r => have := hrep_lt r hrep; simp [hrep] at hcond_3; wr_omega
          have hcol : collapseOne D lowpt1 lowptRep F Q rAcc = some (F, rAcc) := by
            unfold collapseOne; dsimp only; rw [hQR_nil, List.append_nil, hab, hQL_eq, hrep_none]; rfl
          sep_run
          rw [hcol]; sep_entail
          apply List.ext_getElem (by simp [hbuf0])
          intro i hi _; simp at hi
          rcases (show i = 0 ∨ i = 1 by wr_omega) with rfl | rfl <;> simp
  · have hQL_nil : Q.L = [] := by
      by_contra hne; exact absurd ((intLo_lt_iff hltL).mpr hne) (by wr_omega)
    have hQR_ne : Q.R ≠ [] := by rcases hneQ with hL | hR; exact absurd hQL_nil hL; exact hR
    have hqRLo_lt : intLo G.m Q.R < G.m := (intLo_lt_iff hltR).mpr hQR_ne
    sep_step from ⟨G, D, Q.R, lowpt1⟩ -- ab := haP(...)
    sep_step -- if ab == 1
    · have hab : intervalHasAbove D Q.R lowpt1 = true := by
        cases h : intervalHasAbove D Q.R lowpt1 <;> simp_all
      have hcol : collapseOne D lowpt1 lowptRep F Q rAcc = some ((linkIntervals F Q.R rAcc).1, Q.R ++ rAcc) := by
        rw [← linkIntervals_snd F Q.R rAcc]; simp [collapseOne, hQL_nil, hab]
      sep_step from (G.m, F, Q.R, rAcc, buf0) -- liP(...)
      sep_run
      rw [hcol]; sep_entail
    · have hab : intervalHasAbove D Q.R lowpt1 = false := by
        cases h : intervalHasAbove D Q.R lowpt1 <;> simp_all
      obtain ⟨b, bs, hQR_eq⟩ := List.exists_cons_of_ne_nil hQR_ne
      have hb_eq : intLo G.m Q.R = b := by simp [intLo, hQR_eq]
      sep_step -- if lowptRep < m
      · cases hrep : lowptRep with
        | none => simp [hrep] at hcond_2
        | some r =>
          have hcol : collapseOne D lowpt1 (some r) F Q rAcc = some (F.link b r false, rAcc) := by
            unfold collapseOne; dsimp only; rw [hQL_nil, List.nil_append, hab, hQR_eq]; rfl
          sep_run
          rw [hcol]; sep_entail
          · rw [hb_eq]; simpa using refList_set_link F false (by rw [← hb_eq]; exact hqRLo_lt)
          · rw [hb_eq]; simpa using flipList_set_link F false (by rw [← hb_eq]; exact hqRLo_lt)
          · apply List.ext_getElem (by simp [hbuf0])
            intro i hi _; simp at hi
            rcases (show i = 0 ∨ i = 1 by wr_omega) with rfl | rfl <;> simp
      · have hrep_none : lowptRep = none := by
          cases hrep : lowptRep with
          | none => rfl
          | some r => have := hrep_lt r hrep; simp [hrep] at hcond_2; wr_omega
        have hcol : collapseOne D lowpt1 lowptRep F Q rAcc = some (F, rAcc) := by
          unfold collapseOne; dsimp only; rw [hQL_nil, List.nil_append, hab, hQR_eq, hrep_none]; rfl
        sep_run
        rw [hcol]; sep_entail
        apply List.ext_getElem (by simp [hbuf0])
        intro i hi _; simp at hi
        rcases (show i = 0 ∨ i = 1 by wr_omega) with rfl | rfl <;> simp

wram_def collapseChildProc (csP : ℕ)
    (ht, edst, ref, flip, sLLo, sLHi, sRLo, sRHi, buf, mid, sp, lowpt1, lowptRep, m) {
  rLo := m
  rHi := m
  ok := 1
  go := 1
  while go {
    if mid < sp {
      sp := sp - 1
      qLLo := mem[sLLo + sp]
      qLHi := mem[sLHi + sp]
      qRLo := mem[sRLo + sp]
      qRHi := mem[sRHi + sp]
      ok := csP(ht, edst, ref, flip, qLLo, qLHi, qRLo, qRHi, rLo, rHi, buf, lowpt1, lowptRep, m)
      if ok == 0 {
        go := 0
        skip
      } else {
        rLo := mem[buf + 0]
        rHi := mem[buf + 1]
        skip
      }
    } else {
      go := 0
      skip
    }
  }
  mem[buf + 0] := rLo
  mem[buf + 1] := rHi
  return ok
}

/-- Specification of `collapseChildProc`: executes `Solver.collapseChild D lowpt1 lowptRep F Se []`
popping `Se` from `mid .. mid + Se.length - 1` above `Sbelow`, writing `(rLo, rHi)` to `buf[0..1]`
and returning `1` on `some` or `0` on `none`. -/
def collapseChildSpec (w : ℕ) :
    Spec (Sigma fun G : Graph =>
      DfsForest G × SignForest × List MPair × List MPair × List ℕ × List ℕ × List ℕ × List ℕ ×
      List ℕ × ℕ × Option ℕ) where
  pre := fun ⟨G, D, F, Se, Sbelow, lLo, lHi, rLo, rHi, buf0, lowpt1, lowptRep⟩ args =>
    ⨆ (ht : ℕ) (edst : ℕ) (ref : ℕ) (flip : ℕ) (sLLo : ℕ) (sLHi : ℕ) (sRLo : ℕ) (sRHi : ℕ) (buf : ℕ),
      ⌜args = [ht, edst, ref, flip, sLLo, sLHi, sRLo, sRHi, buf,
                Sbelow.length, Sbelow.length + Se.length, lowpt1, lowptRep.getD G.m, G.m] ∧
        G.IsSimple ∧ buf0.length = 2 ∧
        StackRep G.m (Se ++ Sbelow) lLo lHi rLo rHi ∧
        (∀ P ∈ Se, P.L ≠ [] ∨ P.R ≠ []) ∧
        (∀ P ∈ Se, SortedByH D P.L ∧ SortedByH D P.R) ∧
        (∀ x ∈ stackEdges Se, x < G.m) ∧
        (∀ r, lowptRep = some r → r < G.m) ∧
        G.m + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
      Assn.list ref (refList G.m F) * Assn.list flip (flipList G.m F) *
      Assn.list sLLo lLo * Assn.list sLHi lHi * Assn.list sRLo rLo * Assn.list sRHi rHi *
      Assn.list buf buf0
  post := fun ⟨G, D, F, Se, Sbelow, lLo, lHi, rLo, rHi, _, lowpt1, lowptRep⟩ args res =>
    ⨆ (ht : ℕ) (edst : ℕ) (ref : ℕ) (flip : ℕ) (sLLo : ℕ) (sLHi : ℕ) (sRLo : ℕ) (sRHi : ℕ) (buf : ℕ),
      ⌜args = [ht, edst, ref, flip, sLLo, sLHi, sRLo, sRHi, buf,
                Sbelow.length, Sbelow.length + Se.length, lowpt1, lowptRep.getD G.m, G.m]⌝ *
      Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
      Assn.list sLLo lLo * Assn.list sLHi lHi * Assn.list sRLo rLo * Assn.list sRHi rHi *
      match collapseChild D lowpt1 lowptRep F Se [] with
      | none =>
        ⨆ (rf : List ℕ) (fl : List ℕ) (bf : List ℕ),
          ⌜res = 0 ∧ rf.length = G.m ∧ fl.length = G.m ∧ bf.length = 2⌝ *
          Assn.list ref rf * Assn.list flip fl * Assn.list buf bf
      | some (F₁, rAcc) =>
        ⌜res = 1⌝ *
        Assn.list ref (refList G.m F₁) * Assn.list flip (flipList G.m F₁) *
        Assn.list buf [intLo G.m rAcc, intHi G.m rAcc]

/-- Loop state for `collapseChildProc`. -/
structure CollapseState where
  Fc : SignForest
  Sc : List MPair
  rAcc : List ℕ
  rf : List ℕ
  fl : List ℕ
  bf : List ℕ
  ok : ℕ
  go : ℕ
  q1 : ℕ
  q2 : ℕ
  q3 : ℕ
  q4 : ℕ

/-- Owned memory atom tagging `CollapseState`. -/
def collapseMem {G : Graph} (ht edst ref flip sLLo sLHi sRLo sRHi buf : ℕ)
    (D : DfsForest G) (lLo lHi rLo rHi : List ℕ) (st : CollapseState) : Assn :=
  Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
  Assn.list ref st.rf * Assn.list flip st.fl *
  Assn.list sLLo lLo * Assn.list sLHi lHi * Assn.list sRLo rLo * Assn.list sRHi rHi *
  Assn.list buf st.bf

/-- Loop invariant for `collapseChildProc`. -/
structure CollapseInv {G : Graph} (D : DfsForest G) (lowpt1 : ℕ) (lowptRep : Option ℕ)
    (Sbelow : List MPair) (lLo lHi rLo rHi : List ℕ)
    (resEnd : Option (SignForest × List ℕ)) (st : CollapseState) : Prop where
  rf_len : st.rf.length = G.m
  fl_len : st.fl.length = G.m
  bf_len : st.bf.length = 2
  rep : StackRep G.m (st.Sc ++ Sbelow) lLo lHi rLo rHi
  ne : ∀ P ∈ st.Sc, P.L ≠ [] ∨ P.R ≠ []
  sort : ∀ P ∈ st.Sc, SortedByH D P.L ∧ SortedByH D P.R
  lt : ∀ x ∈ stackEdges st.Sc, x < G.m
  rAcc_lt : ∀ x ∈ st.rAcc, x < G.m
  ok_bin : st.ok = 0 ∨ st.ok = 1
  go_bin : st.go = 0 ∨ st.go = 1
  go_ok : st.go = 1 → st.ok = 1
  ok1 : st.ok = 1 → st.rf = refList G.m st.Fc ∧ st.fl = flipList G.m st.Fc ∧
    collapseChild D lowpt1 lowptRep st.Fc st.Sc st.rAcc = resEnd
  ok0 : st.ok = 0 → resEnd = none
  done : st.go = 0 → st.ok = 0 ∨ (st.ok = 1 ∧ st.Sc = [])

theorem collapseChildProc_meets {w : ℕ} {p : Program} {f csP : ℕ}
    (hp : p.procs[f]? = some (collapseChildProc csP))
    (hcs : Meets w p csP ((collapseStepSpec w).withCost fun _ _ => 140)) :
    Meets w p f ((collapseChildSpec w).withCost fun x _ => 240 * x.2.2.2.1.length + 120) := by
  sep_enter ⟨G, D, F0, Se0, Sbelow, lLo, lHi, rLo, rHi, buf0, lowpt1, lowptRep⟩
    with hG hbuf0 hrep0 hne0 hsort0 hlt0 hrep_lt hmfit hw
  obtain ⟨resEnd, hResEnd⟩ : ∃ r, collapseChild D lowpt1 lowptRep F0 Se0 [] = r := ⟨_, rfl⟩
  sep_step -- rLo := m
  sep_step -- rHi := m
  sep_step -- ok := 1
  sep_step -- go := 1
  wr_set st0 : CollapseState := ⟨F0, Se0, [], refList G.m F0, flipList G.m F0, buf0, 1, 1, 0, 0, 0, 0⟩
  have hinv0 : CollapseInv D lowpt1 lowptRep Sbelow lLo lHi rLo rHi resEnd st0 :=
    ⟨length_refList _ _, length_flipList _ _, hbuf0, hrep0, hne0, hsort0, hlt0,
     (fun _ hx => nomatch hx), Or.inr rfl, Or.inr rfl, fun _ => rfl,
     fun _ => ⟨rfl, rfl, hResEnd⟩, (fun h0 => by simp [st0] at h0), (fun h0 => by simp [st0] at h0)⟩
  have hfold0 :
      Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
      Assn.list ref (refList G.m F0) * Assn.list flip (flipList G.m F0) *
      Assn.list sLLo lLo * Assn.list sLHi lHi * Assn.list sRLo rLo * Assn.list sRHi rHi *
      Assn.list buf buf0 =
      collapseMem ht edst ref flip sLLo sLHi sRLo sRHi buf D lLo lHi rLo rHi st0 := rfl
  sep_apply hfold0
  sep_while
    (fun (st : CollapseState) =>
      ⟨[ht, edst, ref, flip, sLLo, sLHi, sRLo, sRHi, buf,
        Sbelow.length, Sbelow.length + st.Sc.length, lowpt1, lowptRep.getD G.m, G.m,
        intLo G.m st.rAcc, intHi G.m st.rAcc, st.ok, st.go, st.q1, st.q2, st.q3, st.q4],
        CollapseInv D lowpt1 lowptRep Sbelow lLo lHi rLo rHi resEnd st,
        240 * st.Sc.length + (if st.go = 1 then 60 else 25),
        [collapseMem ht edst ref flip sLLo sLHi sRLo sRHi buf D lLo lHi rLo rHi st]⟩)
    (fun st => if st.go = 1 then 2 * st.Sc.length + 1 else 0)
    from st0 with st
  · have hgo1 : st.go = 1 := by have := hinv.go_bin; wr_omega
    have hok1 : st.ok = 1 := hinv.go_ok hgo1
    obtain ⟨hrf_eq, hfl_eq, hres_eq⟩ := hinv.ok1 hok1
    have hunf : collapseMem ht edst ref flip sLLo sLHi sRLo sRHi buf D lLo lHi rLo rHi st =
        Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
        Assn.list ref st.rf * Assn.list flip st.fl *
        Assn.list sLLo lLo * Assn.list sLHi lHi * Assn.list sRLo rLo * Assn.list sRHi rHi *
        Assn.list buf st.bf := rfl
    sep_apply hunf
    sep_step -- if mid < sp
    · cases hSc : st.Sc with
      | nil => simp [hSc] at hcond_1
      | cons Q rest =>
        have hrep_c := hinv.rep; have hne_c := hinv.ne; have hsort_c := hinv.sort
        have hlt_c := hinv.lt; have hrAcc_c := hinv.rAcc_lt; have hbf_c := hinv.bf_len
        rw [hSc] at hrep_c hne_c hsort_c hlt_c hres_eq
        have hrep_cons : StackRep G.m (Q :: (rest ++ Sbelow)) lLo lHi rLo rHi := by simpa using hrep_c
        obtain ⟨hr_lt, htop1, htop2, htop3, htop4⟩ := hrep_cons.top_eq
        have hneQ := hne_c Q (List.mem_cons_self ..)
        obtain ⟨hsortQL, hsortQR⟩ := hsort_c Q (List.mem_cons_self ..)
        have hltL : ∀ x ∈ Q.L, x < G.m := fun x hx =>
          hlt_c x (mem_stackEdges.mpr ⟨Q, List.mem_cons_self .., MPair.mem_edges.mpr (Or.inl hx)⟩)
        have hltR : ∀ x ∈ Q.R, x < G.m := fun x hx =>
          hlt_c x (mem_stackEdges.mpr ⟨Q, List.mem_cons_self .., MPair.mem_edges.mpr (Or.inr hx)⟩)
        have hl1 : lLo.length = G.m := hrep0.1
        have hl2 : lHi.length = G.m := hrep0.2.1
        have hl3 : rLo.length = G.m := hrep0.2.2.1
        have hl4 : rHi.length = G.m := hrep0.2.2.2.1
        have hlen_sc : st.Sc.length = rest.length + 1 := by simp [hSc]
        sep_step -- sp := sp - 1
        have hsp_eq : sp = (rest ++ Sbelow).length := by simp [hsp, hlen_sc]; wr_omega
        have hsp_rest : sp = Sbelow.length + rest.length := by
          rw [hsp_eq, List.length_append]; wr_omega
        have hq1_eq : lLo[sp]'(by wr_omega) = intLo G.m Q.L := by simpa [hsp_eq] using htop1
        have hq2_eq : lHi[sp]'(by wr_omega) = intHi G.m Q.L := by simpa [hsp_eq] using htop2
        have hq3_eq : rLo[sp]'(by wr_omega) = intLo G.m Q.R := by simpa [hsp_eq] using htop3
        have hq4_eq : rHi[sp]'(by wr_omega) = intHi G.m Q.R := by simpa [hsp_eq] using htop4
        sep_step -- qLLo
        sep_step -- qLHi
        sep_step -- qRLo
        sep_step -- qRHi
        sep_apply (congrArg (Assn.list ref) hrf_eq)
        sep_apply (congrArg (Assn.list flip) hfl_eq)
        sep_step from ⟨G, D, st.Fc, Q, st.rAcc, st.bf, lowpt1, lowptRep⟩ -- ok := csP(...)
        rw [collapseChild_cons_eq] at hres_eq
        cases hstep : collapseOne D lowpt1 lowptRep st.Fc Q st.rAcc with
        | none =>
          rw [hstep] at hres_eq
          simp only [hstep]
          sep_step -- if ok == 0
          sep_step -- go := 0
          wr_set st' : CollapseState :=
            ⟨st.Fc, rest, st.rAcc, rf, fl, bf, 0, 0, lLo[sp]'(by wr_omega), lHi[sp]'(by wr_omega),
              rLo[sp]'(by wr_omega), rHi[sp]'(by wr_omega)⟩
          have hinv' : CollapseInv D lowpt1 lowptRep Sbelow lLo lHi rLo rHi resEnd st' :=
            ⟨by assumption, by assumption, by assumption, hrep_cons.pop,
             fun P hP => hne_c P (List.mem_cons_of_mem _ hP),
             fun P hP => hsort_c P (List.mem_cons_of_mem _ hP),
             fun x hx => hlt_c x (by simp [stackEdges] at hx ⊢; exact Or.inr hx),
             hrAcc_c, Or.inl rfl, Or.inl rfl, (fun h0 => by simp [st'] at h0),
             (fun h0 => by simp [st'] at h0), fun _ => hres_eq.symm, fun _ => Or.inl rfl⟩
          have hfold' :
              Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
              Assn.list ref rf * Assn.list flip fl *
              Assn.list sLLo lLo * Assn.list sLHi lHi * Assn.list sRLo rLo * Assn.list sRHi rHi *
              Assn.list buf bf =
              collapseMem ht edst ref flip sLLo sLHi sRLo sRHi buf D lLo lHi rLo rHi st' := rfl
          sep_apply hfold'
          sep_step -- skip
          · simp [st', hSc, hgo1]; wr_omega
          · simp [st', hSc, hgo1]
        | some p1 =>
          rcases p1 with ⟨F', rAcc'⟩
          rw [hstep] at hres_eq
          simp only [hstep]
          have hrAcc'_lt : ∀ x ∈ rAcc', x < G.m := by
            unfold collapseOne at hstep
            dsimp only at hstep
            by_cases h1 : (!Q.L.isEmpty && !Q.R.isEmpty) = true
            · simp only [h1, ↓reduceIte] at hstep; cases hstep
            · simp only [h1, ↓reduceIte] at hstep
              by_cases h2 : intervalHasAbove D (Q.L ++ Q.R) lowpt1 = true
              · simp only [h2, ↓reduceIte] at hstep
                injection hstep with hp
                have hr : rAcc' = Q.L ++ Q.R ++ st.rAcc := by
                  have := congrArg Prod.snd hp; simpa [linkIntervals_snd] using this.symm
                rw [hr]; intro x hx
                rcases List.mem_append.mp hx with hq | hr0
                · rcases List.mem_append.mp hq with hqL | hqR
                  · exact hltL x hqL
                  · exact hltR x hqR
                · exact hrAcc_c x hr0
              · simp only [h2, ↓reduceIte] at hstep
                injection hstep with hp
                have hr : rAcc' = st.rAcc := (congrArg Prod.snd hp).symm
                rw [hr]; exact hrAcc_c
          sep_step -- if ok == 0 (else branch)
          sep_step -- rLo := mem[buf + 0]
          sep_step -- rHi := mem[buf + 1]
          wr_set st' : CollapseState :=
            ⟨F', rest, rAcc', refList G.m F', flipList G.m F', [intLo G.m rAcc', intHi G.m rAcc'],
              1, 1, lLo[sp]'(by wr_omega), lHi[sp]'(by wr_omega), rLo[sp]'(by wr_omega), rHi[sp]'(by wr_omega)⟩
          have hrLo1' : rLo_1 = intLo G.m st'.rAcc := by assumption
          have hrHi1' : rHi_1 = intHi G.m st'.rAcc := by assumption
          have hinv' : CollapseInv D lowpt1 lowptRep Sbelow lLo lHi rLo rHi resEnd st' :=
            ⟨length_refList _ _, length_flipList _ _, rfl, hrep_cons.pop,
             fun P hP => hne_c P (List.mem_cons_of_mem _ hP),
             fun P hP => hsort_c P (List.mem_cons_of_mem _ hP),
             fun x hx => hlt_c x (by simp [stackEdges] at hx ⊢; exact Or.inr hx),
             hrAcc'_lt, Or.inr rfl, Or.inr rfl, fun _ => rfl,
             fun _ => ⟨rfl, rfl, hres_eq⟩, (fun h0 => by simp [st'] at h0), (fun h0 => by simp [st'] at h0)⟩
          have hfold' :
              Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
              Assn.list ref (refList G.m F') * Assn.list flip (flipList G.m F') *
              Assn.list sLLo lLo * Assn.list sLHi lHi * Assn.list sRLo rLo * Assn.list sRHi rHi *
              Assn.list buf [intLo G.m rAcc', intHi G.m rAcc'] =
              collapseMem ht edst ref flip sLLo sLHi sRLo sRHi buf D lLo lHi rLo rHi st' := rfl
          sep_apply hfold'
          sep_step -- skip
          · simp [st', hSc, hgo1]; wr_omega
          · simp [st', hSc, hgo1]
    · have hSc_nil : st.Sc = [] := by
        cases h0 : st.Sc with
        | nil => rfl
        | cons _ _ => rw [h0] at hcond_1; simp only [List.length_cons] at hcond_1; wr_omega
      sep_step -- go := 0
      wr_set st' : CollapseState :=
        ⟨st.Fc, [], st.rAcc, st.rf, st.fl, st.bf, st.ok, 0, st.q1, st.q2, st.q3, st.q4⟩
      have hinv' : CollapseInv D lowpt1 lowptRep Sbelow lLo lHi rLo rHi resEnd st' :=
        ⟨hinv.rf_len, hinv.fl_len, hinv.bf_len,
         (by dsimp only [st']; rw [← hSc_nil]; exact hinv.rep),
         fun P hP => by simp [st'] at hP,
         fun P hP => by simp [st'] at hP,
         fun x hx => by simp [st', stackEdges] at hx,
         hinv.rAcc_lt, hinv.ok_bin, Or.inl rfl, (fun h0 => by simp [st'] at h0),
         (fun h1 => by dsimp only [st']; rw [← hSc_nil]; exact hinv.ok1 h1),
         hinv.ok0, fun _ => Or.inr ⟨hok1, rfl⟩⟩
      have hfold' :
          Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
          Assn.list ref st.rf * Assn.list flip st.fl *
          Assn.list sLLo lLo * Assn.list sLHi lHi * Assn.list sRLo rLo * Assn.list sRHi rHi *
          Assn.list buf st.bf =
          collapseMem ht edst ref flip sLLo sLHi sRLo sRHi buf D lLo lHi rLo rHi st' := rfl
      sep_apply hfold'
      sep_step -- skip
      · simp [st', hSc_nil, hgo1]
      · simp [st', hSc_nil]
      · simp [st', hgo1]
  · have hbf_len := hinv.bf_len
    have hunf : collapseMem ht edst ref flip sLLo sLHi sRLo sRHi buf D lLo lHi rLo rHi st =
        Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
        Assn.list ref st.rf * Assn.list flip st.fl *
        Assn.list sLLo lLo * Assn.list sLHi lHi * Assn.list sRLo rLo * Assn.list sRHi rHi *
        Assn.list buf st.bf := rfl
    sep_apply hunf
    sep_run
    rcases hinv.done hcond with hok0 | ⟨hok1, hSc_nil⟩
    · have hnone : resEnd = none := hinv.ok0 hok0
      rw [hResEnd, hnone]; sep_entail
      · exact hinv.rf_len
      · exact hinv.fl_len
    · obtain ⟨hrf_eq, hfl_eq, hsome⟩ := hinv.ok1 hok1
      rw [hSc_nil] at hsome
      simp only [collapseChild] at hsome
      rw [hResEnd, ← hsome, hrf_eq, hfl_eq]; sep_entail
      apply List.ext_getElem (by simp [hbf_len])
      intro i hi _; simp at hi
      rcases (show i = 0 ∨ i = 1 by wr_omega) with rfl | rfl <;> simp
  · simp [st0, intLo_nil, intHi_nil]; push_cast; wr_omega

/-! ## 6. `mergeOntoStackProc` and `mergeSiblingProc` -/

/-- Pure helper: `mergeOntoStack` pops at most `Sprev.length` pairs, and on `some (_, Snew)`,
`Snew.length ≤ Sprev.length + 1`. -/
theorem mergeOntoStack_length_le {G : Graph} (D : DfsForest G) (lowptE : ℕ) :
    ∀ (F : SignForest) (Sprev : List MPair) (P : MPair) (F' : SignForest) (Snew : List MPair),
      mergeOntoStack D lowptE F Sprev P = some (F', Snew) →
      Snew.length ≤ Sprev.length + 1
  | F, [], P, F', Snew, h => by
    unfold mergeOntoStack at h
    split_ifs at h <;> (injection h with hp; injection hp with _ hS; subst hS; simp)
  | F, Q :: rest, P, F', Snew, h => by
    unfold mergeOntoStack at h
    by_cases h1 : (!Q.hasAbove D lowptE) = true
    · simp only [h1, ↓reduceIte] at h
      split_ifs at h <;> (injection h with hp; injection hp with _ hS; subst hS; simp)
    · simp only [h1, ↓reduceIte] at h
      wr_set Q' := if intervalHasAbove D Q.R lowptE then Q.swap else Q
      by_cases h2 : intervalHasAbove D Q'.R lowptE = true
      · simp only [h2, ↓reduceIte] at h; cases h
      · simp only [h2, ↓reduceIte] at h
        have ih := mergeOntoStack_length_le D lowptE _ rest _ F' Snew h
        simp; wr_omega

/-- Pure helper: number of pops performed by `mergeOntoStack`. -/
def mergeOntoCost {G : Graph} (D : DfsForest G) (lowptE : ℕ) (F : SignForest)
    (Sprev : List MPair) (P : MPair) : ℕ :=
  match mergeOntoStack D lowptE F Sprev P with
  | none => 300 * Sprev.length + 270
  | some (_, Snew) => 300 * (Sprev.length + 1 - Snew.length) + 270

wram_def mergeOntoStackProc (haP liP : ℕ)
    (ht, edst, ref, flip, sLLo, sLHi, sRLo, sRHi, buf, base, sp, rLo, rHi, lowptE, m) {
  pLLo := m
  pLHi := m
  pRLo := rLo
  pRHi := rHi
  ok := 1
  go := 1
  while go {
    if base < sp {
      top := sp - 1
      qLLo := mem[sLLo + top]
      qLHi := mem[sLHi + top]
      qRLo := mem[sRLo + top]
      qRHi := mem[sRHi + top]
      lAb := haP(ht, edst, qLLo, qLHi, lowptE, m)
      rAb := haP(ht, edst, qRLo, qRHi, lowptE, m)
      if lAb + rAb == 0 {
        go := 0
        skip
      } else {
        if lAb + rAb == 2 {
          ok := 0
          go := 0
          skip
        } else {
          sp := top
          if rAb == 1 {
            tmp := liP(ref, flip, qRLo, qRHi, pLLo, pLHi, buf, m)
            pLLo := mem[buf + 0]
            pLHi := mem[buf + 1]
            tmp := liP(ref, flip, qLLo, qLHi, pRLo, pRHi, buf, m)
            pRLo := mem[buf + 0]
            pRHi := mem[buf + 1]
            skip
          } else {
            tmp := liP(ref, flip, qLLo, qLHi, pLLo, pLHi, buf, m)
            pLLo := mem[buf + 0]
            pLHi := mem[buf + 1]
            tmp := liP(ref, flip, qRLo, qRHi, pRLo, pRHi, buf, m)
            pRLo := mem[buf + 0]
            pRHi := mem[buf + 1]
            skip
          }
        }
      }
    } else {
      go := 0
      skip
    }
  }
  if ok == 0 {
    return m + 1
  } else {
    if pLLo < m {
      mem[sLLo + sp] := pLLo
      mem[sLHi + sp] := pLHi
      mem[sRLo + sp] := pRLo
      mem[sRHi + sp] := pRHi
      sp := sp + 1
    } else {
      if pRLo < m {
        mem[sLLo + sp] := pLLo
        mem[sLHi + sp] := pLHi
        mem[sRLo + sp] := pRLo
        mem[sRHi + sp] := pRHi
        sp := sp + 1
      }
    }
    return sp
  }
}

/-- Specification of `mergeOntoStackProc`: executes `Solver.mergeOntoStack D lowptE F Sprev ⟨[], rAcc⟩`
above ancestor stack `Sanc` (`base = Sanc.length`), returning `Sanc.length + Snew.length` on `some`
or `G.m + 1` on `none`. -/
def mergeOntoStackSpec (w : ℕ) :
    Spec (Sigma fun G : Graph =>
      DfsForest G × SignForest × List MPair × List MPair × List ℕ ×
      List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun ⟨G, D, F, Sprev, Sanc, rAcc, lLo, lHi, rLo, rHi, buf0, lowptE⟩ args =>
    ⨆ (ht : ℕ) (edst : ℕ) (ref : ℕ) (flip : ℕ) (sLLo : ℕ) (sLHi : ℕ) (sRLo : ℕ) (sRHi : ℕ) (buf : ℕ),
      ⌜args = [ht, edst, ref, flip, sLLo, sLHi, sRLo, sRHi, buf,
                Sanc.length, Sanc.length + Sprev.length, intLo G.m rAcc, intHi G.m rAcc, lowptE, G.m] ∧
        G.IsSimple ∧ buf0.length = 2 ∧
        StackRep G.m (Sprev ++ Sanc) lLo lHi rLo rHi ∧
        AncStackOk G.m Sanc ∧
        (∀ P ∈ Sprev, P.L ≠ [] ∨ P.R ≠ []) ∧
        (∀ P ∈ Sprev, SortedByH D P.L ∧ SortedByH D P.R) ∧
        (stackEdges Sprev).Nodup ∧ (∀ x ∈ stackEdges Sprev, x < G.m) ∧
        rAcc.Nodup ∧ (∀ x ∈ rAcc, x < G.m) ∧
        (∀ x ∈ stackEdges Sprev, x ∉ stackEdges Sanc) ∧
        (∀ x ∈ rAcc, x ∉ stackEdges Sprev) ∧
        (∀ x ∈ rAcc, x ∉ stackEdges Sanc) ∧
        G.m + 1 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
      Assn.list ref (refList G.m F) * Assn.list flip (flipList G.m F) *
      Assn.list sLLo lLo * Assn.list sLHi lHi * Assn.list sRLo rLo * Assn.list sRHi rHi *
      Assn.list buf buf0
  post := fun ⟨G, D, F, Sprev, Sanc, rAcc, _, _, _, _, _, lowptE⟩ args res =>
    ⨆ (ht : ℕ) (edst : ℕ) (ref : ℕ) (flip : ℕ) (sLLo : ℕ) (sLHi : ℕ) (sRLo : ℕ) (sRHi : ℕ) (buf : ℕ)
      (bf : List ℕ),
      ⌜args = [ht, edst, ref, flip, sLLo, sLHi, sRLo, sRHi, buf,
                Sanc.length, Sanc.length + Sprev.length, intLo G.m rAcc, intHi G.m rAcc, lowptE, G.m] ∧
        bf.length = 2⌝ *
      Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) * Assn.list buf bf *
      match mergeOntoStack D lowptE F Sprev ⟨[], rAcc⟩ with
      | none =>
        ⨆ (rf : List ℕ) (fl : List ℕ) (a1 : List ℕ) (a2 : List ℕ) (a3 : List ℕ) (a4 : List ℕ),
          ⌜res = G.m + 1 ∧ rf.length = G.m ∧ fl.length = G.m ∧
            a1.length = G.m ∧ a2.length = G.m ∧ a3.length = G.m ∧ a4.length = G.m⌝ *
          Assn.list ref rf * Assn.list flip fl *
          Assn.list sLLo a1 * Assn.list sLHi a2 * Assn.list sRLo a3 * Assn.list sRHi a4
      | some (F', Snew) =>
        ⨆ (a1 : List ℕ) (a2 : List ℕ) (a3 : List ℕ) (a4 : List ℕ),
          ⌜res = Sanc.length + Snew.length ∧ StackRep G.m (Snew ++ Sanc) a1 a2 a3 a4⌝ *
          Assn.list ref (refList G.m F') * Assn.list flip (flipList G.m F') *
          Assn.list sLLo a1 * Assn.list sLHi a2 * Assn.list sRLo a3 * Assn.list sRHi a4

/-- Loop state for `mergeOntoStackProc`. -/
structure MergeOntoState where
  Fc : SignForest
  Sc : List MPair
  P : MPair
  rf : List ℕ
  fl : List ℕ
  bf : List ℕ
  ok : ℕ
  go : ℕ
  top : ℕ
  q1 : ℕ
  q2 : ℕ
  q3 : ℕ
  q4 : ℕ
  la : ℕ
  ra : ℕ
  tmp : ℕ

/-- Owned memory atom tagging `MergeOntoState`. -/
def mergeOntoMem {G : Graph} (ht edst ref flip sLLo sLHi sRLo sRHi buf : ℕ)
    (D : DfsForest G) (lLo lHi rLo rHi : List ℕ) (st : MergeOntoState) : Assn :=
  Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
  Assn.list ref st.rf * Assn.list flip st.fl *
  Assn.list sLLo lLo * Assn.list sLHi lHi * Assn.list sRLo rLo * Assn.list sRHi rHi *
  Assn.list buf st.bf

/-- Loop invariant for `mergeOntoStackProc`. -/
structure MergeOntoInv {G : Graph} (D : DfsForest G) (lowptE : ℕ) (Sanc : List MPair)
    (lLo lHi rLo rHi : List ℕ)
    (resEnd : Option (SignForest × List MPair)) (st : MergeOntoState) : Prop where
  rf_len : st.rf.length = G.m
  fl_len : st.fl.length = G.m
  bf_len : st.bf.length = 2
  rep : StackRep G.m (st.Sc ++ Sanc) lLo lHi rLo rHi
  ne : ∀ Q ∈ st.Sc, Q.L ≠ [] ∨ Q.R ≠ []
  sort : ∀ Q ∈ st.Sc, SortedByH D Q.L ∧ SortedByH D Q.R
  nd : (stackEdges st.Sc).Nodup
  lt : ∀ x ∈ stackEdges st.Sc, x < G.m
  P_nd : st.P.edges.Nodup
  P_lt : ∀ x ∈ st.P.edges, x < G.m
  disj_sa : ∀ x ∈ stackEdges st.Sc, x ∉ stackEdges Sanc
  disj_ps : ∀ x ∈ st.P.edges, x ∉ stackEdges st.Sc
  disj_pa : ∀ x ∈ st.P.edges, x ∉ stackEdges Sanc
  ok_bin : st.ok = 0 ∨ st.ok = 1
  go_bin : st.go = 0 ∨ st.go = 1
  go_ok : st.go = 1 → st.ok = 1
  ok1 : st.ok = 1 → st.rf = refList G.m st.Fc ∧ st.fl = flipList G.m st.Fc ∧
    mergeOntoStack D lowptE st.Fc st.Sc st.P = resEnd
  ok0 : st.ok = 0 → resEnd = none
  done : st.go = 0 → st.ok = 0 ∨
    (st.ok = 1 ∧ (st.Sc = [] ∨ ∃ Q rest, st.Sc = Q :: rest ∧ Q.hasAbove D lowptE = false))

/-- Remaining pop-credit potential for `mergeOntoStackProc` (non-dependent helper). -/
private def mergeOntoRem (resEnd : Option (SignForest × List MPair)) (len : ℕ) : ℕ :=
  match resEnd with
  | none => 300 * len
  | some (_, Snew) => 300 * (len + 1 - Snew.length)

set_option maxHeartbeats 800000 in
theorem mergeOntoStackProc_meets {w : ℕ} {p : Program} {f haP liP : ℕ}
    (hp : p.procs[f]? = some (mergeOntoStackProc haP liP))
    (hha : Meets w p haP ((hasAboveSpec w).withCost fun _ _ => 30))
    (hli : Meets w p liP ((linkIntervalsSpec w).withCost fun _ _ => 45)) :
    Meets w p f ((mergeOntoStackSpec w).withCost fun x _ =>
      mergeOntoCost x.2.1 x.2.2.2.2.2.2.2.2.2.2.2 x.2.2.1 x.2.2.2.1 ⟨[], x.2.2.2.2.2.1⟩) := by
  sep_enter ⟨G, D, F0, Sprev0, Sanc, rAcc0, lLo0, lHi0, rLo0, rHi0, buf0, lowptE⟩
    with hG hbuf0 hrep0 hanc hne0 hsort0 hnd0 hlt0 hrnd0 hrlt0 hdisj_sa hdisj_rp hdisj_ra hmfit hw
  obtain ⟨resEnd, hResEnd⟩ : ∃ r, mergeOntoStack D lowptE F0 Sprev0 ⟨[], rAcc0⟩ = r := ⟨_, rfl⟩
  sep_step -- pLLo := m
  sep_step -- pLHi := m
  sep_step -- pRLo := rLo
  sep_step -- pRHi := rHi
  sep_step -- ok := 1
  sep_step -- go := 1
  wr_set st0 : MergeOntoState :=
    ⟨F0, Sprev0, ⟨[], rAcc0⟩, refList G.m F0, flipList G.m F0, buf0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩
  have hinv0 : MergeOntoInv D lowptE Sanc lLo0 lHi0 rLo0 rHi0 resEnd st0 :=
    ⟨length_refList _ _, length_flipList _ _, hbuf0, hrep0, hne0, hsort0, hnd0, hlt0,
     by simpa [st0, MPair.edges] using hrnd0,
     by simpa [st0, MPair.edges] using hrlt0,
     hdisj_sa,
     by simpa [st0, MPair.edges] using hdisj_rp,
     by simpa [st0, MPair.edges] using hdisj_ra,
     Or.inr rfl, Or.inr rfl, fun _ => rfl,
     fun _ => ⟨rfl, rfl, hResEnd⟩, (fun h0 => by simp [st0] at h0), (fun h0 => by simp [st0] at h0)⟩
  have hfold0 :
      Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
      Assn.list ref (refList G.m F0) * Assn.list flip (flipList G.m F0) *
      Assn.list sLLo lLo0 * Assn.list sLHi lHi0 * Assn.list sRLo rLo0 * Assn.list sRHi rHi0 *
      Assn.list buf buf0 =
      mergeOntoMem ht edst ref flip sLLo sLHi sRLo sRHi buf D lLo0 lHi0 rLo0 rHi0 st0 := rfl
  sep_apply hfold0
  sep_while
    (fun (st : MergeOntoState) =>
      ⟨[ht, edst, ref, flip, sLLo, sLHi, sRLo, sRHi, buf,
        Sanc.length, Sanc.length + st.Sc.length, intLo G.m rAcc0, intHi G.m rAcc0, lowptE, G.m,
        intLo G.m st.P.L, intHi G.m st.P.L, intLo G.m st.P.R, intHi G.m st.P.R, st.ok, st.go,
        st.top, st.q1, st.q2, st.q3, st.q4, st.la, st.ra, st.tmp],
        MergeOntoInv D lowptE Sanc lLo0 lHi0 rLo0 rHi0 resEnd st,
        ↑(mergeOntoRem resEnd st.Sc.length) +
          (if st.go = 1 then 210 else 60),
        [mergeOntoMem ht edst ref flip sLLo sLHi sRLo sRHi buf D lLo0 lHi0 rLo0 rHi0 st]⟩)
    (fun st => if st.go = 1 then 2 * st.Sc.length + 1 else 0)
    from st0 with st
  · have hgo1 : st.go = 1 := by have := hinv.go_bin; wr_omega
    have hok1 : st.ok = 1 := hinv.go_ok hgo1
    obtain ⟨hrf_eq, hfl_eq, hres_eq⟩ := hinv.ok1 hok1
    have hunf : mergeOntoMem ht edst ref flip sLLo sLHi sRLo sRHi buf D lLo0 lHi0 rLo0 rHi0 st =
        Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
        Assn.list ref st.rf * Assn.list flip st.fl *
        Assn.list sLLo lLo0 * Assn.list sLHi lHi0 * Assn.list sRLo rLo0 * Assn.list sRHi rHi0 *
        Assn.list buf st.bf := rfl
    sep_apply hunf
    sep_step -- if base < sp
    · cases hSc : st.Sc with
      | nil => simp [hSc] at hcond_1
      | cons Q rest =>
        have hrep_c := hinv.rep; have hne_c := hinv.ne; have hsort_c := hinv.sort
        have hnd_c := hinv.nd; have hlt_c := hinv.lt; have hPnd_c := hinv.P_nd
        have hPlt_c := hinv.P_lt; have hsa_c := hinv.disj_sa; have hps_c := hinv.disj_ps
        have hpa_c := hinv.disj_pa; have hbf_c := hinv.bf_len
        rw [hSc] at hrep_c hne_c hsort_c hnd_c hlt_c hsa_c hps_c hres_eq
        have hrep_cons : StackRep G.m (Q :: (rest ++ Sanc)) lLo0 lHi0 rLo0 rHi0 := by simpa using hrep_c
        obtain ⟨hr_lt, htop1, htop2, htop3, htop4⟩ := hrep_cons.top_eq
        obtain ⟨hsortQL, hsortQR⟩ := hsort_c Q (List.mem_cons_self ..)
        have hnd_split : Q.edges.Nodup ∧ (stackEdges rest).Nodup ∧
            ∀ x ∈ Q.edges, x ∉ stackEdges rest := by
          have h1 := List.nodup_append.mp (show (Q.edges ++ stackEdges rest).Nodup from hnd_c)
          exact ⟨h1.1, h1.2.1, fun x hx hm => h1.2.2 x hx x hm rfl⟩
        have hltQL : ∀ x ∈ Q.L, x < G.m := fun x hx =>
          hlt_c x (mem_stackEdges.mpr ⟨Q, List.mem_cons_self .., MPair.mem_edges.mpr (Or.inl hx)⟩)
        have hltQR : ∀ x ∈ Q.R, x < G.m := fun x hx =>
          hlt_c x (mem_stackEdges.mpr ⟨Q, List.mem_cons_self .., MPair.mem_edges.mpr (Or.inr hx)⟩)
        have hltPL : ∀ x ∈ st.P.L, x < G.m := fun x hx => hPlt_c x (MPair.mem_edges.mpr (Or.inl hx))
        have hltPR : ∀ x ∈ st.P.R, x < G.m := fun x hx => hPlt_c x (MPair.mem_edges.mpr (Or.inr hx))
        have hl1 : lLo0.length = G.m := hrep0.1
        have hl2 : lHi0.length = G.m := hrep0.2.1
        have hl3 : rLo0.length = G.m := hrep0.2.2.1
        have hl4 : rHi0.length = G.m := hrep0.2.2.2.1
        have hlen_sc : st.Sc.length = rest.length + 1 := by simp [hSc]
        sep_step -- top := sp - 1
        have htop_eq : top = (rest ++ Sanc).length := by simp [htop, hlen_sc]; wr_omega
        have htop_rest : top = Sanc.length + rest.length := by
          rw [htop_eq, List.length_append]; wr_omega
        have hq1_eq : lLo0[top]'(by wr_omega) = intLo G.m Q.L := by simpa [htop_eq] using htop1
        have hq2_eq : lHi0[top]'(by wr_omega) = intHi G.m Q.L := by simpa [htop_eq] using htop2
        have hq3_eq : rLo0[top]'(by wr_omega) = intLo G.m Q.R := by simpa [htop_eq] using htop3
        have hq4_eq : rHi0[top]'(by wr_omega) = intHi G.m Q.R := by simpa [htop_eq] using htop4
        sep_step -- qLLo
        sep_step -- qLHi
        sep_step -- qRLo
        sep_step -- qRHi
        sep_step from ⟨G, D, Q.L, lowptE⟩ -- lAb := haP(...)
        sep_step from ⟨G, D, Q.R, lowptE⟩ -- rAb := haP(...)
        have hlAb_le : lAb ≤ 1 := by rw [hlAb]; cases intervalHasAbove D Q.L lowptE <;> decide
        have hrAb_le : rAb ≤ 1 := by rw [hrAb]; cases intervalHasAbove D Q.R lowptE <;> decide
        sep_step -- if lAb + rAb == 0
        · have hnoAb : Q.hasAbove D lowptE = false := by
            unfold MPair.hasAbove
            cases h1 : intervalHasAbove D Q.L lowptE <;> cases h2 : intervalHasAbove D Q.R lowptE <;>
              simp_all
          sep_step -- go := 0
          wr_set st' : MergeOntoState :=
            ⟨st.Fc, Q :: rest, st.P, st.rf, st.fl, st.bf, 1, 0, top,
              lLo0[top]'(by wr_omega), lHi0[top]'(by wr_omega), rLo0[top]'(by wr_omega), rHi0[top]'(by wr_omega),
              lAb, rAb, st.tmp⟩
          have hinv' : MergeOntoInv D lowptE Sanc lLo0 lHi0 rLo0 rHi0 resEnd st' :=
            ⟨hinv.rf_len, hinv.fl_len, hbf_c, hrep_c, hne_c, hsort_c, hnd_c, hlt_c,
             hPnd_c, hPlt_c, hsa_c, hps_c, hpa_c, Or.inr rfl, Or.inl rfl,
             (fun h0 => by simp [st'] at h0), fun _ => ⟨hrf_eq, hfl_eq, hres_eq⟩, (fun h0 => by simp [st'] at h0),
             fun _ => Or.inr ⟨rfl, Or.inr ⟨Q, rest, rfl, hnoAb⟩⟩⟩
          have hfold' :
              Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
              Assn.list ref st.rf * Assn.list flip st.fl *
              Assn.list sLLo lLo0 * Assn.list sLHi lHi0 * Assn.list sRLo rLo0 * Assn.list sRHi rHi0 *
              Assn.list buf st.bf =
              mergeOntoMem ht edst ref flip sLLo sLHi sRLo sRHi buf D lLo0 lHi0 rLo0 rHi0 st' := rfl
          sep_apply hfold'
          sep_step -- skip
          · simp only [st', hSc, hgo1, ↓reduceIte, Nat.zero_ne_one, mergeOntoRem]
            cases resEnd <;> (simp only [List.length_cons]; wr_omega)
          · simp [st', hgo1]
        · sep_step -- if lAb + rAb == 2
          · have hL_ab : intervalHasAbove D Q.L lowptE = true := by
              cases h1 : intervalHasAbove D Q.L lowptE <;> cases h2 : intervalHasAbove D Q.R lowptE <;>
                (try rfl) <;> simp [h1, h2] at hlAb hrAb hcond_3 <;> wr_omega
            have hR_ab : intervalHasAbove D Q.R lowptE = true := by
              cases h1 : intervalHasAbove D Q.L lowptE <;> cases h2 : intervalHasAbove D Q.R lowptE <;>
                (try rfl) <;> simp [h1, h2] at hlAb hrAb hcond_3 <;> wr_omega
            have hnone : resEnd = none := by
              rw [← hres_eq]; unfold mergeOntoStack
              simp [MPair.hasAbove, MPair.swap, hL_ab, hR_ab]
            sep_step -- ok := 0
            sep_step -- go := 0
            wr_set st' : MergeOntoState :=
              ⟨st.Fc, Q :: rest, st.P, st.rf, st.fl, st.bf, 0, 0, top,
                lLo0[top]'(by wr_omega), lHi0[top]'(by wr_omega), rLo0[top]'(by wr_omega), rHi0[top]'(by wr_omega),
                lAb, rAb, st.tmp⟩
            have hinv' : MergeOntoInv D lowptE Sanc lLo0 lHi0 rLo0 rHi0 resEnd st' :=
              ⟨hinv.rf_len, hinv.fl_len, hbf_c, hrep_c, hne_c, hsort_c, hnd_c, hlt_c,
               hPnd_c, hPlt_c, hsa_c, hps_c, hpa_c, Or.inl rfl, Or.inl rfl,
               (fun h0 => by simp [st'] at h0), (fun h0 => by simp [st'] at h0), fun _ => hnone, fun _ => Or.inl rfl⟩
            have hfold' :
                Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
                Assn.list ref st.rf * Assn.list flip st.fl *
                Assn.list sLLo lLo0 * Assn.list sLHi lHi0 * Assn.list sRLo rLo0 * Assn.list sRHi rHi0 *
                Assn.list buf st.bf =
                mergeOntoMem ht edst ref flip sLLo sLHi sRLo sRHi buf D lLo0 lHi0 rLo0 rHi0 st' := rfl
            sep_apply hfold'
            sep_step -- skip
            · simp only [st', hSc, hgo1, ↓reduceIte, Nat.zero_ne_one, mergeOntoRem]
              cases resEnd <;> (simp only [List.length_cons]; wr_omega)
            · simp [st', hgo1]
          · have hQ_ab : Q.hasAbove D lowptE = true := by
              unfold MPair.hasAbove
              cases h1 : intervalHasAbove D Q.L lowptE <;> cases h2 : intervalHasAbove D Q.R lowptE
              · rw [h1] at hlAb; rw [h2] at hrAb; simp at hlAb hrAb; wr_omega
              · simp
              · simp
              · simp
            sep_step -- sp := top
            sep_apply (congrArg (Assn.list ref) hrf_eq)
            sep_apply (congrArg (Assn.list flip) hfl_eq)
            sep_step -- if rAb == 1
            · have hR_ab : intervalHasAbove D Q.R lowptE = true := by
                cases h2 : intervalHasAbove D Q.R lowptE
                · rw [h2] at hrAb; simp at hrAb; wr_omega
                · rfl
              have hL_ab : intervalHasAbove D Q.L lowptE = false := by
                cases h1 : intervalHasAbove D Q.L lowptE
                · rfl
                · rw [h1] at hlAb; rw [hR_ab] at hrAb; simp at hlAb hrAb; wr_omega
              wr_set F1 := (linkIntervals st.Fc Q.R st.P.L).1
              wr_set F2 := (linkIntervals F1 Q.L st.P.R).1
              wr_set P' : MPair := ⟨Q.R ++ st.P.L, Q.L ++ st.P.R⟩
              have hres' : mergeOntoStack D lowptE F2 rest P' = resEnd := by
                rw [← hres_eq]; rw [mergeOntoStack]
                simp [MPair.hasAbove, MPair.swap, hR_ab, hL_ab, F1, F2, P', linkIntervals_snd]
              have hP'_perm : P'.edges.Perm (Q.edges ++ st.P.edges) := by
                simp only [P', MPair.edges]
                have ha : ((Q.R ++ st.P.L) ++ (Q.L ++ st.P.R)).Perm ((st.P.L ++ Q.R) ++ (Q.L ++ st.P.R)) :=
                  (List.perm_append_comm (l₁ := Q.R) (l₂ := st.P.L)).append_right _
                have hb : ((st.P.L ++ Q.R) ++ (Q.L ++ st.P.R)).Perm (st.P.L ++ (Q.R ++ Q.L) ++ st.P.R) := by
                  simp [List.append_assoc]
                have hc : (st.P.L ++ (Q.R ++ Q.L) ++ st.P.R).Perm (st.P.L ++ (Q.L ++ Q.R) ++ st.P.R) :=
                  ((List.perm_append_comm (l₁ := Q.R) (l₂ := Q.L)).append_left st.P.L).append_right st.P.R
                have hd : (st.P.L ++ (Q.L ++ Q.R) ++ st.P.R).Perm ((Q.L ++ Q.R) ++ (st.P.L ++ st.P.R)) := by
                  simpa [List.append_assoc] using
                    (List.perm_append_comm (l₁ := st.P.L) (l₂ := Q.L ++ Q.R)).append_right st.P.R
                exact ha.trans (hb.trans (hc.trans hd))
              have hP'_nd : P'.edges.Nodup :=
                hP'_perm.nodup_iff.mpr (List.nodup_append.mpr ⟨hnd_split.1, hPnd_c,
                  fun x hx y hy heq => hps_c y hy (mem_stackEdges.mpr ⟨Q, List.mem_cons_self .., heq ▸ hx⟩)⟩)
              have hP'_lt : ∀ x ∈ P'.edges, x < G.m := fun x hx => by
                rcases List.mem_append.mp (hP'_perm.subset hx) with hq | hp
                · exact hlt_c x (mem_stackEdges.mpr ⟨Q, List.mem_cons_self .., hq⟩)
                · exact hPlt_c x hp
              have hP'_disj_rest : ∀ x ∈ P'.edges, x ∉ stackEdges rest := fun x hx => by
                rcases List.mem_append.mp (hP'_perm.subset hx) with hq | hp
                · exact hnd_split.2.2 x hq
                · intro hm; exact hps_c x hp (by simp [stackEdges] at hm ⊢; exact Or.inr hm)
              have hP'_disj_anc : ∀ x ∈ P'.edges, x ∉ stackEdges Sanc := fun x hx => by
                rcases List.mem_append.mp (hP'_perm.subset hx) with hq | hp
                · exact hsa_c x (mem_stackEdges.mpr ⟨Q, List.mem_cons_self .., hq⟩)
                · exact hpa_c x hp
              sep_step from (G.m, st.Fc, Q.R, st.P.L, st.bf)
              sep_step; sep_step
              sep_step from (G.m, F1, Q.L, st.P.R, [intLo G.m (Q.R ++ st.P.L), intHi G.m (Q.R ++ st.P.L)])
              sep_step; sep_step
              wr_set st' : MergeOntoState :=
                ⟨F2, rest, P', refList G.m F2, flipList G.m F2,
                  [intLo G.m (Q.L ++ st.P.R), intHi G.m (Q.L ++ st.P.R)], 1, 1,
                  top, lLo0[top]'(by wr_omega), lHi0[top]'(by wr_omega), rLo0[top]'(by wr_omega), rHi0[top]'(by wr_omega),
                  lAb, rAb, 0⟩
              have hpLLo' : pLLo = intLo G.m st'.P.L := by assumption
              have hpLHi' : pLHi = intHi G.m st'.P.L := by assumption
              have hpRLo' : pRLo = intLo G.m st'.P.R := by assumption
              have hpRHi' : pRHi = intHi G.m st'.P.R := by assumption
              have hinv' : MergeOntoInv D lowptE Sanc lLo0 lHi0 rLo0 rHi0 resEnd st' :=
                ⟨length_refList _ _, length_flipList _ _, rfl, hrep_cons.pop,
                 fun Q' hQ' => hne_c Q' (List.mem_cons_of_mem _ hQ'),
                 fun Q' hQ' => hsort_c Q' (List.mem_cons_of_mem _ hQ'),
                 hnd_split.2.1,
                 fun x hx => hlt_c x (by simp [stackEdges] at hx ⊢; exact Or.inr hx),
                 hP'_nd, hP'_lt,
                 fun x hx => hsa_c x (by simp [stackEdges] at hx ⊢; exact Or.inr hx),
                 hP'_disj_rest, hP'_disj_anc, Or.inr rfl, Or.inr rfl, fun _ => rfl,
                 fun _ => ⟨rfl, rfl, hres'⟩, (fun h0 => by simp [st'] at h0), (fun h0 => by simp [st'] at h0)⟩
              have hfold' :
                  Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
                  Assn.list ref (refList G.m F2) * Assn.list flip (flipList G.m F2) *
                  Assn.list sLLo lLo0 * Assn.list sLHi lHi0 * Assn.list sRLo rLo0 * Assn.list sRHi rHi0 *
                  Assn.list buf [intLo G.m (Q.L ++ st.P.R), intHi G.m (Q.L ++ st.P.R)] =
                  mergeOntoMem ht edst ref flip sLLo sLHi sRLo sRHi buf D lLo0 lHi0 rLo0 rHi0 st' := rfl
              sep_apply hfold'
              sep_step -- skip
              · have hstep_cred : mergeOntoRem resEnd rest.length + 300 ≤ mergeOntoRem resEnd (rest.length + 1) := by
                  cases hre : resEnd with
                  | none => simp [mergeOntoRem]; wr_omega
                  | some p_end =>
                    have hle := mergeOntoStack_length_le D lowptE F2 rest P' p_end.1 p_end.2 (hres'.trans hre)
                    simp [mergeOntoRem]; wr_omega
                simp only [st', hSc, hgo1, ↓reduceIte, List.length_cons]; wr_omega
              · simp [st', hSc, hgo1]
            · have hR_ab : intervalHasAbove D Q.R lowptE = false := by
                cases h2 : intervalHasAbove D Q.R lowptE <;> simp_all
              wr_set F1 := (linkIntervals st.Fc Q.L st.P.L).1
              wr_set F2 := (linkIntervals F1 Q.R st.P.R).1
              wr_set P' : MPair := ⟨Q.L ++ st.P.L, Q.R ++ st.P.R⟩
              have hres' : mergeOntoStack D lowptE F2 rest P' = resEnd := by
                rw [← hres_eq]; rw [mergeOntoStack]
                simp [hQ_ab, hR_ab, F1, F2, P', linkIntervals_snd]
              have hP'_perm : P'.edges.Perm (Q.edges ++ st.P.edges) := by
                simp only [P', MPair.edges]
                have ha : ((Q.L ++ st.P.L) ++ (Q.R ++ st.P.R)).Perm (Q.L ++ (st.P.L ++ Q.R) ++ st.P.R) := by
                  simp [List.append_assoc]
                have hb : (Q.L ++ (st.P.L ++ Q.R) ++ st.P.R).Perm (Q.L ++ (Q.R ++ st.P.L) ++ st.P.R) :=
                  ((List.perm_append_comm (l₁ := st.P.L) (l₂ := Q.R)).append_left Q.L).append_right st.P.R
                have hc : (Q.L ++ (Q.R ++ st.P.L) ++ st.P.R).Perm ((Q.L ++ Q.R) ++ (st.P.L ++ st.P.R)) := by
                  simp [List.append_assoc]
                exact ha.trans (hb.trans hc)
              have hP'_nd : P'.edges.Nodup :=
                hP'_perm.nodup_iff.mpr (List.nodup_append.mpr ⟨hnd_split.1, hPnd_c,
                  fun x hx y hy heq => hps_c y hy (mem_stackEdges.mpr ⟨Q, List.mem_cons_self .., heq ▸ hx⟩)⟩)
              have hP'_lt : ∀ x ∈ P'.edges, x < G.m := fun x hx => by
                rcases List.mem_append.mp (hP'_perm.subset hx) with hq | hp
                · exact hlt_c x (mem_stackEdges.mpr ⟨Q, List.mem_cons_self .., hq⟩)
                · exact hPlt_c x hp
              have hP'_disj_rest : ∀ x ∈ P'.edges, x ∉ stackEdges rest := fun x hx => by
                rcases List.mem_append.mp (hP'_perm.subset hx) with hq | hp
                · exact hnd_split.2.2 x hq
                · intro hm; exact hps_c x hp (by simp [stackEdges] at hm ⊢; exact Or.inr hm)
              have hP'_disj_anc : ∀ x ∈ P'.edges, x ∉ stackEdges Sanc := fun x hx => by
                rcases List.mem_append.mp (hP'_perm.subset hx) with hq | hp
                · exact hsa_c x (mem_stackEdges.mpr ⟨Q, List.mem_cons_self .., hq⟩)
                · exact hpa_c x hp
              sep_step from (G.m, st.Fc, Q.L, st.P.L, st.bf)
              sep_step; sep_step
              sep_step from (G.m, F1, Q.R, st.P.R, [intLo G.m (Q.L ++ st.P.L), intHi G.m (Q.L ++ st.P.L)])
              sep_step; sep_step
              wr_set st' : MergeOntoState :=
                ⟨F2, rest, P', refList G.m F2, flipList G.m F2,
                  [intLo G.m (Q.R ++ st.P.R), intHi G.m (Q.R ++ st.P.R)], 1, 1,
                  top, lLo0[top]'(by wr_omega), lHi0[top]'(by wr_omega), rLo0[top]'(by wr_omega), rHi0[top]'(by wr_omega),
                  lAb, rAb, 0⟩
              have hpLLo' : pLLo = intLo G.m st'.P.L := by assumption
              have hpLHi' : pLHi = intHi G.m st'.P.L := by assumption
              have hpRLo' : pRLo = intLo G.m st'.P.R := by assumption
              have hpRHi' : pRHi = intHi G.m st'.P.R := by assumption
              have hinv' : MergeOntoInv D lowptE Sanc lLo0 lHi0 rLo0 rHi0 resEnd st' :=
                ⟨length_refList _ _, length_flipList _ _, rfl, hrep_cons.pop,
                 fun Q' hQ' => hne_c Q' (List.mem_cons_of_mem _ hQ'),
                 fun Q' hQ' => hsort_c Q' (List.mem_cons_of_mem _ hQ'),
                 hnd_split.2.1,
                 fun x hx => hlt_c x (by simp [stackEdges] at hx ⊢; exact Or.inr hx),
                 hP'_nd, hP'_lt,
                 fun x hx => hsa_c x (by simp [stackEdges] at hx ⊢; exact Or.inr hx),
                 hP'_disj_rest, hP'_disj_anc, Or.inr rfl, Or.inr rfl, fun _ => rfl,
                 fun _ => ⟨rfl, rfl, hres'⟩, (fun h0 => by simp [st'] at h0), (fun h0 => by simp [st'] at h0)⟩
              have hfold' :
                  Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
                  Assn.list ref (refList G.m F2) * Assn.list flip (flipList G.m F2) *
                  Assn.list sLLo lLo0 * Assn.list sLHi lHi0 * Assn.list sRLo rLo0 * Assn.list sRHi rHi0 *
                  Assn.list buf [intLo G.m (Q.R ++ st.P.R), intHi G.m (Q.R ++ st.P.R)] =
                  mergeOntoMem ht edst ref flip sLLo sLHi sRLo sRHi buf D lLo0 lHi0 rLo0 rHi0 st' := rfl
              sep_apply hfold'
              sep_step -- skip
              · have hstep_cred : mergeOntoRem resEnd rest.length + 300 ≤ mergeOntoRem resEnd (rest.length + 1) := by
                  cases hre : resEnd with
                  | none => simp [mergeOntoRem]; wr_omega
                  | some p_end =>
                    have hle := mergeOntoStack_length_le D lowptE F2 rest P' p_end.1 p_end.2 (hres'.trans hre)
                    simp [mergeOntoRem]; wr_omega
                simp only [st', hSc, hgo1, ↓reduceIte, List.length_cons]; wr_omega
              · simp [st', hSc, hgo1]
    · have hSc_nil : st.Sc = [] := by
        cases h0 : st.Sc with
        | nil => rfl
        | cons _ _ => rw [h0] at hcond_1; simp only [List.length_cons] at hcond_1; wr_omega
      sep_step -- go := 0
      wr_set st' : MergeOntoState :=
        ⟨st.Fc, [], st.P, st.rf, st.fl, st.bf, 1, 0, st.top, st.q1, st.q2, st.q3, st.q4, st.la, st.ra, st.tmp⟩
      have hinv' : MergeOntoInv D lowptE Sanc lLo0 lHi0 rLo0 rHi0 resEnd st' :=
        ⟨hinv.rf_len, hinv.fl_len, hinv.bf_len,
         (by dsimp only [st']; rw [← hSc_nil]; exact hinv.rep),
         fun Q hQ => by simp [st'] at hQ,
         fun Q hQ => by simp [st'] at hQ,
         by simp [st', stackEdges],
         fun x hx => by simp [st', stackEdges] at hx,
         hinv.P_nd, hinv.P_lt,
         fun x hx => by simp [st', stackEdges] at hx,
         fun x _ hx => by simp [st', stackEdges] at hx,
         hinv.disj_pa, Or.inr rfl, Or.inl rfl, (fun h0 => by simp [st'] at h0),
         (fun _ => by dsimp only [st']; rw [← hSc_nil]; exact ⟨hrf_eq, hfl_eq, hres_eq⟩),
         (fun h0 => by simp [st'] at h0), fun _ => Or.inr ⟨rfl, Or.inl rfl⟩⟩
      have hfold' :
          Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
          Assn.list ref st.rf * Assn.list flip st.fl *
          Assn.list sLLo lLo0 * Assn.list sLHi lHi0 * Assn.list sRLo rLo0 * Assn.list sRHi rHi0 *
          Assn.list buf st.bf =
          mergeOntoMem ht edst ref flip sLLo sLHi sRLo sRHi buf D lLo0 lHi0 rLo0 rHi0 st' := rfl
      sep_apply hfold'
      sep_step -- skip
      · simp only [st', hSc_nil, hgo1, ↓reduceIte, Nat.zero_ne_one]; wr_omega
      · simp [st', hSc_nil]
      · simp [st', hgo1]
  · have hunf : mergeOntoMem ht edst ref flip sLLo sLHi sRLo sRHi buf D lLo0 lHi0 rLo0 rHi0 st =
        Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
        Assn.list ref st.rf * Assn.list flip st.fl *
        Assn.list sLLo lLo0 * Assn.list sLHi lHi0 * Assn.list sRLo rLo0 * Assn.list sRHi rHi0 *
        Assn.list buf st.bf := rfl
    sep_apply hunf
    sep_step -- if ok == 0
    · have hnone : resEnd = none := hinv.ok0 hcond_1
      sep_run
      simp only [hResEnd, hnone]; sep_entail
      · exact hinv.rf_len
      · exact hinv.fl_len
      · exact hrep0.1
      · exact hrep0.2.1
      · exact hrep0.2.2.1
      · exact hrep0.2.2.2.1
      · exact hinv.bf_len
    · have hok1 : st.ok = 1 := by have := hinv.ok_bin; wr_omega
      obtain ⟨hrf_eq, hfl_eq, hres_eq⟩ := hinv.ok1 hok1
      have hterm : st.Sc = [] ∨ ∃ Q rest, st.Sc = Q :: rest ∧ Q.hasAbove D lowptE = false := by
        rcases hinv.done hcond with h0 | ⟨_, h⟩; exact absurd h0 (by wr_omega); exact h
      have hltPL : ∀ x ∈ st.P.L, x < G.m := fun x hx => hinv.P_lt x (MPair.mem_edges.mpr (Or.inl hx))
      have hltPR : ∀ x ∈ st.P.R, x < G.m := fun x hx => hinv.P_lt x (MPair.mem_edges.mpr (Or.inr hx))
      have hres_form : resEnd = some (st.Fc, if st.P.L.isEmpty && st.P.R.isEmpty then st.Sc else st.P :: st.Sc) := by
        rw [← hres_eq]
        rcases hterm with hnil | ⟨Q, rest, hcons, hnoAb⟩
        · rw [hnil]; unfold mergeOntoStack; split_ifs <;> rfl
        · rw [hcons]; rw [mergeOntoStack]; simp only [hnoAb, Bool.not_false, ↓reduceIte]; split_ifs <;> rfl
      have hpush_lt : st.P.L ≠ [] ∨ st.P.R ≠ [] → Sanc.length + st.Sc.length < G.m := fun hneP => by
        have hS_ne : ∀ Q ∈ st.P :: (st.Sc ++ Sanc), Q.L ≠ [] ∨ Q.R ≠ [] := fun Q hQ => by
          rcases List.mem_cons.mp hQ with rfl | hQ'
          · exact hneP
          · rcases List.mem_append.mp hQ' with h1 | h2
            · exact hinv.ne Q h1
            · exact hanc.1 Q h2
        have hS_nd : (stackEdges (st.P :: (st.Sc ++ Sanc))).Nodup := by
          have hSA_nd : (stackEdges (st.Sc ++ Sanc)).Nodup := by
            simp only [stackEdges, List.flatMap_append]
            exact List.nodup_append.mpr ⟨hinv.nd, hanc.2.1, fun x hx y hy heq => hinv.disj_sa x hx (heq ▸ hy)⟩
          simp only [stackEdges, List.flatMap_cons]
          exact List.nodup_append.mpr ⟨hinv.P_nd, hSA_nd, fun x hx y hy heq => by
            simp only [stackEdges, List.flatMap_append, List.mem_append] at hy
            rcases hy with h1 | h2
            · exact hinv.disj_ps x hx (heq ▸ h1)
            · exact hinv.disj_pa x hx (heq ▸ h2)⟩
        have hS_lt : ∀ x ∈ stackEdges (st.P :: (st.Sc ++ Sanc)), x < G.m := fun x hx => by
          simp only [stackEdges, List.flatMap_cons, List.flatMap_append, List.mem_append] at hx
          rcases hx with h1 | h2 | h3
          · exact hinv.P_lt x h1
          · exact hinv.lt x h2
          · exact hanc.2.2 x h3
        have hle := stack_length_le_of_nodup hS_ne hS_nd hS_lt
        have hlen_eq : (st.P :: (st.Sc ++ Sanc)).length = Sanc.length + st.Sc.length + 1 := by simp; wr_omega
        wr_omega
      have hl1 : lLo0.length = G.m := hrep0.1
      have hl2 : lHi0.length = G.m := hrep0.2.1
      have hl3 : rLo0.length = G.m := hrep0.2.2.1
      have hl4 : rHi0.length = G.m := hrep0.2.2.2.1
      sep_step -- if pLLo < m
      · have hPL_ne : st.P.L ≠ [] := (intLo_lt_iff hltPL).mp hcond_2
        have hsp_lt : Sanc.length + st.Sc.length < G.m := hpush_lt (Or.inl hPL_ne)
        have hres' : resEnd = some (st.Fc, st.P :: st.Sc) := by
          rw [hres_form]; simp [List.isEmpty_iff, hPL_ne]
        sep_run
        simp only [hResEnd, hres', hrf_eq, hfl_eq]; sep_entail
        · have hp := hinv.rep.push (P := st.P) (by simp; wr_omega)
          simpa [Nat.add_comm] using hp
        · exact hinv.bf_len
      · have hPL_nil : st.P.L = [] := by
          by_contra hne; exact absurd ((intLo_lt_iff hltPL).mpr hne) (by wr_omega)
        sep_step -- if pRLo < m
        · have hPR_ne : st.P.R ≠ [] := (intLo_lt_iff hltPR).mp hcond_3
          have hsp_lt : Sanc.length + st.Sc.length < G.m := hpush_lt (Or.inr hPR_ne)
          have hres' : resEnd = some (st.Fc, st.P :: st.Sc) := by
            rw [hres_form]; simp [List.isEmpty_iff, hPR_ne]
          sep_run
          simp only [hResEnd, hres', hrf_eq, hfl_eq]; sep_entail
          · have hp := hinv.rep.push (P := st.P) (by simp; wr_omega)
            simpa [Nat.add_comm] using hp
          · exact hinv.bf_len
        · have hPR_nil : st.P.R = [] := by
            by_contra hne; exact absurd ((intLo_lt_iff hltPR).mpr hne) (by wr_omega)
          have hres' : resEnd = some (st.Fc, st.Sc) := by
            rw [hres_form]; simp [hPL_nil, hPR_nil]
          sep_run
          simp only [hResEnd, hres', hrf_eq, hfl_eq]; sep_entail
          · exact hinv.rep
          · exact hinv.bf_len
  · simp only [st0, mergeOntoCost, hResEnd, mergeOntoRem]
    cases resEnd <;> (push_cast; wr_omega)

/-! ### `getLowptRepProc` and `mergeSiblingProc` -/

wram_def getLowptRepProc (sLLo, sRLo, base, mid, m) {
  if base < mid {
    a := mem[sLLo + base]
    if a < m {
      return a
    } else {
      return mem[sRLo + base]
    }
  } else {
    return m
  }
}

/-- Specification of `getLowptRepProc`: computes `(Sprev.getLast?.bind fun Q => Q.edges.head?).getD m`
in `O(1)` time. -/
def getLowptRepSpec (w : ℕ) :
    Spec (ℕ × List MPair × List MPair × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (m, Sprev, Sanc, lLo, lHi, rLo, rHi) args =>
    ⨆ (sLLo : ℕ) (sRLo : ℕ),
      ⌜args = [sLLo, sRLo, Sanc.length, Sanc.length + Sprev.length, m] ∧
        StackRep m (Sprev ++ Sanc) lLo lHi rLo rHi ∧
        (∀ P ∈ Sprev, P.L ≠ [] ∨ P.R ≠ []) ∧
        (∀ x ∈ stackEdges Sprev, x < m) ∧ 1 < 2 ^ w⌝ *
      Assn.list sLLo lLo * Assn.list sRLo rLo
  post := fun (m, Sprev, Sanc, lLo, _, rLo, _) args res =>
    ⨆ (sLLo : ℕ) (sRLo : ℕ),
      ⌜args = [sLLo, sRLo, Sanc.length, Sanc.length + Sprev.length, m] ∧
        res = (Sprev.getLast?.bind fun Q => Q.edges.head?).getD m⌝ *
      Assn.list sLLo lLo * Assn.list sRLo rLo

theorem getLowptRepProc_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some getLowptRepProc) :
    Meets w p f ((getLowptRepSpec w).withCost fun _ _ => 35) := by
  sep_enter ⟨m, Sprev, Sanc, lLo, lHi, rLo, rHi⟩ with hrep hneP hltP hw
  have hl1 : lLo.length = m := hrep.1
  have hl3 : rLo.length = m := hrep.2.2.1
  sep_step -- if base < mid
  · have hSprev_ne : Sprev ≠ [] := by
      cases Sprev with
      | nil => simp at hcond
      | cons _ _ => exact List.cons_ne_nil _ _
    obtain ⟨hbase_lt, hbotL, hbotR⟩ := hrep.bottom_of_append hSprev_ne
    wr_set Q := Sprev.getLast hSprev_ne
    have hQL_lt : ∀ x ∈ Q.L, x < m := fun x hx =>
      hltP x (mem_stackEdges.mpr ⟨Q, List.getLast_mem hSprev_ne, MPair.mem_edges.mpr (Or.inl hx)⟩)
    sep_step -- a := mem[sLLo + base]
    sep_step -- if a < m
    · sep_run
      have hQL_ne : Q.L ≠ [] := (intLo_lt_iff hQL_lt).mp (by rw [← hbotL, ← ha]; exact hcond_1)
      obtain ⟨x, xs, hQL_eq⟩ := List.exists_cons_of_ne_nil hQL_ne
      simp only [List.getLast?_eq_some_getLast hSprev_ne, Option.bind_some, MPair.edges]
      rw [ha, hbotL]; simp [Q, hQL_eq, intLo]
    · sep_run
      have hQL_nil : Q.L = [] := by
        by_contra hne; exact absurd ((intLo_lt_iff hQL_lt).mpr hne) (by rw [← hbotL, ← ha]; wr_omega)
      have hQR_ne : Q.R ≠ [] := by
        rcases hneP Q (List.getLast_mem hSprev_ne) with h1 | h2
        · exact absurd hQL_nil h1
        · exact h2
      obtain ⟨y, ys, hQR_eq⟩ := List.exists_cons_of_ne_nil hQR_ne
      simp only [List.getLast?_eq_some_getLast hSprev_ne, Option.bind_some, MPair.edges]
      change rLo[Sanc.length]'(by wr_omega) = _
      rw [hbotR]; simp [Q, hQL_nil, hQR_eq, intLo]
  · have hSprev_nil : Sprev = [] := by
      cases Sprev with
      | nil => rfl
      | cons _ _ => simp only [List.length_cons] at hcond; wr_omega
    sep_run

wram_def mergeSiblingProc (repP ccP moP : ℕ)
    (ht, edst, ref, flip, sLLo, sLHi, sRLo, sRHi, buf, base, mid, sp, lowpt1, lowptE, m) {
  rep := repP(sLLo, sRLo, base, mid, m)
  ok := ccP(ht, edst, ref, flip, sLLo, sLHi, sRLo, sRHi, buf, mid, sp, lowpt1, rep, m)
  if ok == 0 {
    return m + 1
  } else {
    rLo := mem[buf + 0]
    rHi := mem[buf + 1]
    res := moP(ht, edst, ref, flip, sLLo, sLHi, sRLo, sRHi, buf, base, mid, rLo, rHi, lowptE, m)
    return res
  }
}

/-- Explicit cost of `mergeSiblingProc`: linear in the net number of popped pairs. -/
def mergeSiblingCost {G : Graph} (D : DfsForest G) (lowpt1 lowptE : ℕ) (F : SignForest)
    (Sprev Se : List MPair) : ℕ :=
  match mergeSibling D lowpt1 lowptE F Sprev Se with
  | none => 300 * (Sprev.length + Se.length) + 590
  | some (_, Snew) => 300 * (Sprev.length + Se.length + 1 - Snew.length) + 590

/-- Specification of `mergeSiblingProc`: executes `Solver.mergeSibling D lowpt1 lowptE F Sprev Se`
where `Se` sits at `mid .. sp - 1` above `Sprev` at `base .. mid - 1` above `Sanc` at `0 .. base - 1`. -/
def mergeSiblingSpec (w : ℕ) :
    Spec (Sigma fun G : Graph =>
      DfsForest G × SignForest × List MPair × List MPair × List MPair ×
      List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun ⟨G, D, F, Sprev, Se, Sanc, lLo, lHi, rLo, rHi, buf0, lowpt1, lowptE⟩ args =>
    ⨆ (ht : ℕ) (edst : ℕ) (ref : ℕ) (flip : ℕ) (sLLo : ℕ) (sLHi : ℕ) (sRLo : ℕ) (sRHi : ℕ) (buf : ℕ),
      ⌜args = [ht, edst, ref, flip, sLLo, sLHi, sRLo, sRHi, buf,
                Sanc.length, Sanc.length + Sprev.length,
                Sanc.length + Sprev.length + Se.length, lowpt1, lowptE, G.m] ∧
        G.IsSimple ∧ buf0.length = 2 ∧
        StackRep G.m (Se ++ Sprev ++ Sanc) lLo lHi rLo rHi ∧
        AncStackOk G.m Sanc ∧
        (∀ P ∈ Sprev, P.L ≠ [] ∨ P.R ≠ []) ∧
        (∀ P ∈ Sprev, SortedByH D P.L ∧ SortedByH D P.R) ∧
        (stackEdges Sprev).Nodup ∧ (∀ x ∈ stackEdges Sprev, x < G.m) ∧
        (∀ P ∈ Se, P.L ≠ [] ∨ P.R ≠ []) ∧
        (∀ P ∈ Se, SortedByH D P.L ∧ SortedByH D P.R) ∧
        (stackEdges Se).Nodup ∧ (∀ x ∈ stackEdges Se, x < G.m) ∧
        (∀ x ∈ stackEdges Sprev, x ∉ stackEdges Sanc) ∧
        (∀ x ∈ stackEdges Se, x ∉ stackEdges Sprev) ∧
        (∀ x ∈ stackEdges Se, x ∉ stackEdges Sanc) ∧
        G.m + 1 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
      Assn.list ref (refList G.m F) * Assn.list flip (flipList G.m F) *
      Assn.list sLLo lLo * Assn.list sLHi lHi * Assn.list sRLo rLo * Assn.list sRHi rHi *
      Assn.list buf buf0
  post := fun ⟨G, D, F, Sprev, Se, Sanc, _, _, _, _, _, lowpt1, lowptE⟩ args res =>
    ⨆ (ht : ℕ) (edst : ℕ) (ref : ℕ) (flip : ℕ) (sLLo : ℕ) (sLHi : ℕ) (sRLo : ℕ) (sRHi : ℕ) (buf : ℕ)
      (bf : List ℕ),
      ⌜args = [ht, edst, ref, flip, sLLo, sLHi, sRLo, sRHi, buf,
                Sanc.length, Sanc.length + Sprev.length,
                Sanc.length + Sprev.length + Se.length, lowpt1, lowptE, G.m] ∧
        bf.length = 2⌝ *
      Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) * Assn.list buf bf *
      match mergeSibling D lowpt1 lowptE F Sprev Se with
      | none =>
        ⨆ (rf : List ℕ) (fl : List ℕ) (a1 : List ℕ) (a2 : List ℕ) (a3 : List ℕ) (a4 : List ℕ),
          ⌜res = G.m + 1 ∧ rf.length = G.m ∧ fl.length = G.m ∧
            a1.length = G.m ∧ a2.length = G.m ∧ a3.length = G.m ∧ a4.length = G.m⌝ *
          Assn.list ref rf * Assn.list flip fl *
          Assn.list sLLo a1 * Assn.list sLHi a2 * Assn.list sRLo a3 * Assn.list sRHi a4
      | some (F', Snew) =>
        ⨆ (a1 : List ℕ) (a2 : List ℕ) (a3 : List ℕ) (a4 : List ℕ),
          ⌜res = Sanc.length + Snew.length ∧ StackRep G.m (Snew ++ Sanc) a1 a2 a3 a4⌝ *
          Assn.list ref (refList G.m F') * Assn.list flip (flipList G.m F') *
          Assn.list sLLo a1 * Assn.list sLHi a2 * Assn.list sRLo a3 * Assn.list sRHi a4

/-- Pure helper: `rAcc` produced by `collapseChild` is `Nodup` and a subset of `stackEdges Se`. -/
private theorem collapseChild_rAcc_props {G : Graph} {D : DfsForest G} {lowpt1 : ℕ}
    {lowptRep : Option ℕ} :
    ∀ {F : SignForest} {Se : List MPair} {rAcc F' rAcc' : _},
      (stackEdges Se).Nodup → rAcc.Nodup → (∀ x ∈ stackEdges Se, x ∉ rAcc) →
      collapseChild D lowpt1 lowptRep F Se rAcc = some (F', rAcc') →
      rAcc'.Nodup ∧ (∀ x ∈ rAcc', x ∈ stackEdges Se ∨ x ∈ rAcc)
  | _, [], _, _, _, _, hrnd, _, h => by
    simp only [collapseChild, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact ⟨hrnd, fun _ hx => Or.inr hx⟩
  | F, Q :: rest, rAcc, F', rAcc', hnd, hrnd, hdisj, h => by
    have hnd_s : Q.edges.Nodup ∧ (stackEdges rest).Nodup ∧ ∀ x ∈ Q.edges, x ∉ stackEdges rest := by
      have h1 := List.nodup_append.mp (show (Q.edges ++ stackEdges rest).Nodup from hnd)
      exact ⟨h1.1, h1.2.1, fun x hx hm => h1.2.2 x hx x hm rfl⟩
    have hdisj_r : ∀ x ∈ stackEdges rest, x ∉ rAcc := fun x hx =>
      hdisj x (by simp [stackEdges] at hx ⊢; exact Or.inr hx)
    simp only [collapseChild] at h
    by_cases h1 : (!Q.L.isEmpty && !Q.R.isEmpty) = true
    · simp only [h1, ↓reduceIte] at h; cases h
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : intervalHasAbove D (Q.L ++ Q.R) lowpt1 = true
      · simp only [h2, ↓reduceIte, linkIntervals_snd] at h
        have hnd' : (Q.edges ++ rAcc).Nodup := List.nodup_append.mpr
          ⟨hnd_s.1, hrnd, fun x hx y hy heq =>
            hdisj x (mem_stackEdges.mpr ⟨Q, List.mem_cons_self .., hx⟩) (heq ▸ hy)⟩
        have hdisj' : ∀ x ∈ stackEdges rest, x ∉ Q.edges ++ rAcc := fun x hx hm => by
          rcases List.mem_append.mp hm with hq | hr
          · exact hnd_s.2.2 x hq hx
          · exact hdisj_r x hx hr
        obtain ⟨hnd_end, hsub_end⟩ := collapseChild_rAcc_props hnd_s.2.1 hnd' hdisj' h
        refine ⟨hnd_end, fun x hx => ?_⟩
        rcases hsub_end x hx with hr | hqr
        · exact Or.inl (by simp [stackEdges] at hr ⊢; exact Or.inr hr)
        · rcases List.mem_append.mp hqr with hq | hr0
          · exact Or.inl (mem_stackEdges.mpr ⟨Q, List.mem_cons_self .., hq⟩)
          · exact Or.inr hr0
      · simp only [h2, ↓reduceIte] at h
        obtain ⟨hnd_end, hsub_end⟩ := collapseChild_rAcc_props hnd_s.2.1 hrnd hdisj_r h
        refine ⟨hnd_end, fun x hx => ?_⟩
        rcases hsub_end x hx with hr | hr0
        · exact Or.inl (by simp [stackEdges] at hr ⊢; exact Or.inr hr)
        · exact Or.inr hr0

theorem StackRep.drop_prefix {m : ℕ} {S₁ S₂ : List MPair} {lLo lHi rLo rHi : List ℕ}
    (h : StackRep m (S₁ ++ S₂) lLo lHi rLo rHi) :
    StackRep m S₂ lLo lHi rLo rHi := by
  induction S₁ with
  | nil => exact h
  | cons P rest ih => exact ih h.pop

theorem mergeSiblingProc_meets {w : ℕ} {p : Program} {f repP ccP moP : ℕ}
    (hp : p.procs[f]? = some (mergeSiblingProc repP ccP moP))
    (hrepP : Meets w p repP ((getLowptRepSpec w).withCost fun _ _ => 35))
    (hcc : Meets w p ccP ((collapseChildSpec w).withCost fun x _ => 240 * x.2.2.2.1.length + 120))
    (hmo : Meets w p moP ((mergeOntoStackSpec w).withCost fun x _ =>
      mergeOntoCost x.2.1 x.2.2.2.2.2.2.2.2.2.2.2 x.2.2.1 x.2.2.2.1 ⟨[], x.2.2.2.2.2.1⟩)) :
    Meets w p f ((mergeSiblingSpec w).withCost fun x _ =>
      mergeSiblingCost x.2.1 x.2.2.2.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.2.2.2
        x.2.2.1 x.2.2.2.1 x.2.2.2.2.1) := by
  sep_enter ⟨G, D, F0, Sprev, Se, Sanc, lLo, lHi, rLo, rHi, buf0, lowpt1, lowptE⟩
    with hG hbuf0 hrep0 hanc hneP hsortP hndP hltP hneE hsortE hndE hltE hdisj_pa hdisj_ep hdisj_ea hmfit hw
  wr_set lowptRep : Option ℕ := Sprev.getLast?.bind fun Q => Q.edges.head?
  have hrep_lt : ∀ r, lowptRep = some r → r < G.m := by
    intro r hr
    simp only [lowptRep, Option.bind_eq_some_iff] at hr
    obtain ⟨Q, hQ, hrQ⟩ := hr
    exact hltP r (mem_stackEdges.mpr ⟨Q, List.mem_of_getLast? hQ, List.mem_of_head? hrQ⟩)
  have hrep_eq_all : StackRep G.m (Se ++ (Sprev ++ Sanc)) lLo lHi rLo rHi := by
    simpa [List.append_assoc] using hrep0
  have hrep_below : StackRep G.m (Sprev ++ Sanc) lLo lHi rLo rHi := hrep_eq_all.drop_prefix
  have hlen_mid : (Sprev ++ Sanc).length = Sanc.length + Sprev.length := by simp; wr_omega
  have hlen_all : (Sprev ++ Sanc).length + Se.length = Sanc.length + Sprev.length + Se.length := by wr_omega
  sep_step from (G.m, Sprev, Sanc, lLo, lHi, rLo, rHi) -- rep := repP(...)
  sep_step from ⟨G, D, F0, Se, Sprev ++ Sanc, lLo, lHi, rLo, rHi, buf0, lowpt1, lowptRep⟩ -- ok := ccP(...)
  cases hcc_res : collapseChild D lowpt1 lowptRep F0 Se [] with
  | none =>
    have hcc_raw : collapseChild D lowpt1 (Sprev.getLast?.bind fun Q => Q.edges.head?) F0 Se [] = none := hcc_res
    simp only [hcc_res]
    sep_run
    simp only [mergeSibling, hcc_raw]; sep_entail
    · simp only [mergeSiblingCost, mergeSibling, hcc_raw]; push_cast; wr_omega
    · exact hrep0.1
    · exact hrep0.2.1
    · exact hrep0.2.2.1
    · exact hrep0.2.2.2.1
  | some p1 =>
    rcases p1 with ⟨F1, rAcc⟩
    have hcc_raw : collapseChild D lowpt1 (Sprev.getLast?.bind fun Q => Q.edges.head?) F0 Se [] = some (F1, rAcc) := hcc_res
    simp only [hcc_res]
    obtain ⟨hrnd, hrsub⟩ := collapseChild_rAcc_props hndE List.nodup_nil (fun _ _ => by simp) hcc_res
    have hrsub' : ∀ x ∈ rAcc, x ∈ stackEdges Se := fun x hx => (hrsub x hx).resolve_right (by simp)
    have hrlt : ∀ x ∈ rAcc, x < G.m := fun x hx => hltE x (hrsub' x hx)
    have hrdisj_p : ∀ x ∈ rAcc, x ∉ stackEdges Sprev := fun x hx => hdisj_ep x (hrsub' x hx)
    have hrdisj_a : ∀ x ∈ rAcc, x ∉ stackEdges Sanc := fun x hx => hdisj_ea x (hrsub' x hx)
    sep_step -- if ok == 0 (takes else since ok = 1)
    sep_step -- rLo := mem[buf + 0]
    sep_step -- rHi := mem[buf + 1]
    sep_step from ⟨G, D, F1, Sprev, Sanc, rAcc, lLo, lHi, rLo, rHi,
        [intLo G.m rAcc, intHi G.m rAcc], lowptE⟩ -- res := moP(...)
    sep_run
    simp only [mergeSibling, hcc_raw]
    cases hmo_res : mergeOntoStack D lowptE F1 Sprev ⟨[], rAcc⟩ with
    | none =>
      simp only [hmo_res]; sep_entail
      simp only [mergeSiblingCost, mergeSibling, hcc_raw, hmo_res, mergeOntoCost]
      push_cast; wr_omega
    | some p2 =>
      simp only [hmo_res]; sep_entail
      have hle := mergeOntoStack_length_le D lowptE F1 Sprev ⟨[], rAcc⟩ p2.1 p2.2 hmo_res
      simp only [mergeSiblingCost, mergeSibling, hcc_raw, hmo_res, mergeOntoCost]
      push_cast; wr_omega

/-- Module of conflict-pair stack primitives. -/
def solverStackMod : Module String :=
  ⟨[("hasAbove", fun _ => hasAboveProc),
    ("hasAtLeast", fun _ => hasAtLeastProc),
    ("linkIntervals", fun _ => linkIntervalsProc),
    ("trimInterval", fun _ => trimIntervalProc),
    ("trimStack", fun idx => trimStackProc (idx "hasAtLeast") (idx "trimInterval")),
    ("collapseStep", fun idx => collapseStepProc (idx "hasAbove") (idx "linkIntervals")),
    ("collapseChild", fun idx => collapseChildProc (idx "collapseStep")),
    ("mergeOntoStack", fun idx => mergeOntoStackProc (idx "hasAbove") (idx "linkIntervals")),
    ("getLowptRep", fun _ => getLowptRepProc),
    ("mergeSibling", fun idx => mergeSiblingProc (idx "getLowptRep") (idx "collapseChild") (idx "mergeOntoStack"))]⟩

end MinorDecomp.Planarity
