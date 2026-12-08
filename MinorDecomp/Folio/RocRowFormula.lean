module

public import MinorDecomp.Folio.GenericFolioSpec
public import MinorDecomp.Folio.Contract
public import MinorDecomp.Folio.ApexGridDefs
public import MinorDecomp.Mso.Contract
public import MinorDecomp.Wram.PartrecEval
public import WordRAM.Std.Array
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Canonical deduplicated rows, MSO₂ row formulas, and runtime query-table emission

This file provides the pure mathematical and computable query-table infrastructure for the
rows-or-clique step's per-bag MSO₂ row queries (Section 14 of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026)):

1. **Concrete canonical rows (`RowSpec.rocToConcreteRow`, `dedupCanonSpecs`):**
   Converts each `spec : RowSpec a d'` (`MinorDecomp/Folio/GenericFolioSpec.lean`) into a valid
   `ConcreteRow` on `a` name positions of detail `≤ d'`, defines a primitive-recursive name-fixing
   isomorphism test `rawRowIso`, and deduplicates `allCanonicalRowSpecs a d'` into
   `dedupCanonSpecs a d'` (proved complete for `folio G S.toFinset d'` and pairwise non-isomorphic
   in `RowClass S.toFinset`).
2. **MSO₂ model query formula (`rowModelFormula`):**
   Constructs `rowModelFormula a d' spec : Mso.Formula (a + 1) 1 0 0 spec.rN spec.rEdges.length`
   characterizing models of `spec.rocToConcreteRow` in the labelled induced subgraph
   `labelledInduced J U S` (where vertex `v'` has label `i + 1` iff `origV[v'] = S[i]`, else `0`).
   Proves `rowModelFormula_satisfies_iff` and `rowWitness_of_mso_bfs` (lifting a BFS spanning tree
   per branch and first joining edge per edge set back through `origV`/`origE` to a `RowWitness`
   in `J`).
3. **Flat runtime query table & `PartrecEval` emitter (`rocQueryTable`, `partrecEmitList2_of_computable`):**
   Proves `partrecEmitList2_of_computable` (a general Word-RAM list emitter for any computable
   `F : ℕ × ℕ → List ℕ`) and instantiates it for `rocQueryTable (a, d')`, which stores for each
   canonical representative `(rN, rE, φ.encode.length, φ.encode, cr.encode.length, cr.encode)`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Concrete canonical rows and primitive-recursive deduplication -/

/-- Convert a `RowSpec a d'` into a `ConcreteRow` on `a` name positions. -/
def RowSpec.rocToConcreteRow {a d' : ℕ} (spec : RowSpec a d') : ConcreteRow where
  graph := ⟨spec.rN, spec.rEdges⟩
  labels := spec.constituents.map fun c => c.filter fun i => decide (i < a)

theorem RowSpec.rocToConcreteRow_isValid {a d' : ℕ} (spec : RowSpec a d') :
    spec.rocToConcreteRow.IsValid a := by
  refine ⟨⟨fun e he => ?_, fun e he => ?_, ?_⟩, ?_, ?_, ?_⟩
  · have h := spec.rEdges_lt e he; exact ⟨lt_trans h.1 h.2, h.2⟩
  · have h := spec.rEdges_lt e he; wr_omega
  · refine spec.rEdges_nd.map_on fun e₁ h₁ e₂ h₂ hEq => ?_
    have hlt₁ := spec.rEdges_lt e₁ h₁
    have hlt₂ := spec.rEdges_lt e₂ h₂
    rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · wr_omega
  · simp [rocToConcreteRow, spec.constituents_len]
  · intro u hu
    have hu' : u < spec.constituents.length := by rw [spec.constituents_len]; exact hu
    have hget : spec.rocToConcreteRow.labels.getD u [] =
        (spec.constituents.getD u []).filter fun i => decide (i < a) := by
      simp only [rocToConcreteRow]
      rw [List.getD_eq_getElem _ _ (by simp [hu']), List.getElem_map,
        List.getD_eq_getElem _ _ hu']
    rw [hget]
    have hmem : spec.constituents.getD u [] ∈ spec.constituents := by
      rw [List.getD_eq_getElem _ _ hu']; exact List.getElem_mem hu'
    refine ⟨(spec.constituents_nd _ hmem).filter _, fun i hi => ?_⟩
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  · intro u hu v hv huv
    have hu' : u < spec.constituents.length := by rw [spec.constituents_len]; exact hu
    have hv' : v < spec.constituents.length := by rw [spec.constituents_len]; exact hv
    have hgetu : spec.rocToConcreteRow.labels.getD u [] =
        (spec.constituents.getD u []).filter fun i => decide (i < a) := by
      simp only [rocToConcreteRow]
      rw [List.getD_eq_getElem _ _ (by simp [hu']), List.getElem_map,
        List.getD_eq_getElem _ _ hu']
    have hgetv : spec.rocToConcreteRow.labels.getD v [] =
        (spec.constituents.getD v []).filter fun i => decide (i < a) := by
      simp only [rocToConcreteRow]
      rw [List.getD_eq_getElem _ _ (by simp [hv']), List.getElem_map,
        List.getD_eq_getElem _ _ hv']
    rw [hgetu, hgetv, Finset.disjoint_left]
    intro i hiu hiv
    rw [List.mem_toFinset, List.mem_filter] at hiu hiv
    exact spec.constituents_disj ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Fin.val h)) hiu.1 hiv.1

/-- The `Row` obtained via `spec.rocToConcreteRow.toRow` is identical to `spec.toRow`. -/
theorem RowSpec.rocToConcreteRow_toRow_eq {a d' : ℕ} (spec : RowSpec a d')
    {S : List ℕ} (hSlen : S.length = a) (hSnd : S.Nodup) :
    let hV : spec.rocToConcreteRow.IsValid S.length := hSlen.symm ▸ spec.rocToConcreteRow_isValid
    let names : Fin a → ℕ := fun i => S.getD i.1 0
    let hbij : ∀ i, names i ∈ S.toFinset := fun i => by
      have hi : i.1 < S.length := by wr_omega
      dsimp only [names]; rw [List.mem_toFinset, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    let hinj : Function.Injective names := fun i j hEq => by
      have h1 := injOn_getD_of_nodup hSnd (Finset.mem_range.mpr (by wr_omega : i.1 < S.length))
        (Finset.mem_range.mpr (by wr_omega : j.1 < S.length)) hEq
      exact Fin.ext h1
    spec.rocToConcreteRow.toRow S hSnd hV = spec.toRow names hbij hinj := by
  intro hV names hbij hinj
  unfold ConcreteRow.toRow RowSpec.toRow
  dsimp only [RowSpec.rocToConcreteRow]
  congr 1
  · ext u v
    change (⟨spec.rN, spec.rEdges⟩ : Graph).adj.Adj u.1 v.1 ↔ (min u.1 v.1, max u.1 v.1) ∈ spec.rEdges
    constructor
    · rintro ⟨hne, e, he, hj⟩
      have hlt := spec.rEdges_lt e he
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : min u.1 v.1 = e.1 ∧ max u.1 v.1 = e.2 := by rw [← h1, ← h2]; wr_omega
        rw [this.1, this.2]; exact he
      · have : min u.1 v.1 = e.1 ∧ max u.1 v.1 = e.2 := by rw [← h1, ← h2]; wr_omega
        rw [this.1, this.2]; exact he
    · intro hmem
      have hlt := spec.rEdges_lt _ hmem
      have hne : u.1 ≠ v.1 := by wr_omega
      refine ⟨hne, (min u.1 v.1, max u.1 v.1), hmem, ?_⟩
      by_cases huv : u.1 ≤ v.1
      · exact Or.inl ⟨min_eq_left huv, max_eq_right huv⟩
      · exact Or.inr ⟨min_eq_right (by wr_omega), max_eq_left (by wr_omega)⟩
  · funext u
    ext x
    have hu' : u.1 < spec.constituents.length := by rw [spec.constituents_len]; exact u.2
    have hget : (spec.constituents.map fun c => c.filter fun i => decide (i < a)).getD u.1 [] =
        (spec.constituents.getD u.1 []).filter fun i => decide (i < a) := by
      rw [List.getD_eq_getElem _ _ (by simp [hu']), List.getElem_map, List.getD_eq_getElem _ _ hu']
    rw [hget]
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq,
      List.mem_filterMap]
    constructor
    · rintro ⟨i, ⟨hi, hia⟩, rfl⟩
      exact ⟨i, hi, by simp [hia, names]⟩
    · rintro ⟨i, hi, hopt⟩
      by_cases hia : i < a
      · simp only [hia, ↓reduceDIte, Option.some.injEq] at hopt
        exact ⟨i, ⟨hi, hia⟩, hopt⟩
      · simp [hia] at hopt

theorem RowSpec.rocToConcreteRow_detail_le {a d' : ℕ} (spec : RowSpec a d') :
    spec.rocToConcreteRow.detail ≤ d' := by
  let S : List ℕ := List.range a
  have hSlen : S.length = a := List.length_range
  have hSnd : S.Nodup := List.nodup_range
  have hV : spec.rocToConcreteRow.IsValid S.length := hSlen.symm ▸ spec.rocToConcreteRow_isValid
  rw [← ConcreteRow.toRow_detail S hSnd spec.rocToConcreteRow hV,
    spec.rocToConcreteRow_toRow_eq hSlen hSnd]
  exact spec.toRow_detail_le _ _ _

/-- Raw representation of a canonical row: `(rN, labels, rEdges)` where `labels` has length `rN`
and each entry is a list of name indices `< a`, and `rEdges` is a list of pairs `(u, v)` with
`u < v < rN`. This plain `Nat`/`List`/`Prod` type is automatically `Primcodable`. -/
abbrev RawRow := ℕ × List (List ℕ) × List (ℕ × ℕ)

/-- Extract the `RawRow` from a `RowSpec a d'`. -/
def RowSpec.toRaw {a d' : ℕ} (spec : RowSpec a d') : RawRow :=
  (spec.rN, spec.rocToConcreteRow.labels, spec.rEdges)

/-- Decidable check whether a list `l : List ℕ` of length `n` is a permutation of `0..n-1`. -/
def isPermList (n : ℕ) (π : List ℕ) : Bool :=
  (List.range n).all fun y => π.any fun x => x == y

lemma isPermList_iff {n : ℕ} {π : List ℕ} (hlen : π.length = n) (hlt : ∀ x ∈ π, x < n) :
    isPermList n π = true ↔ π.Nodup := by
  unfold isPermList
  simp only [List.all_eq_true, List.mem_range, List.any_eq_true, beq_iff_eq]
  constructor
  · intro hsurj
    have hfin : π.toFinset = Finset.range n := by
      ext y; simp only [List.mem_toFinset, Finset.mem_range]
      constructor
      · exact hlt y
      · intro hy; obtain ⟨x, hx, rfl⟩ := hsurj y hy; exact hx
    have hcard : π.toFinset.card = π.length := by rw [hfin, Finset.card_range, hlen]
    have hlen_dedup : π.dedup.length = π.length := by
      rw [← List.toFinset_card_of_nodup (List.nodup_dedup π), List.toFinset_dedup, hcard]
    exact (List.Sublist.eq_of_length (List.dedup_sublist π) hlen_dedup) ▸ List.nodup_dedup π
  · intro hnd y hy
    have hsub : π.toFinset ⊆ Finset.range n := fun x hx => Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx))
    have hcard : π.toFinset.card = (Finset.range n).card := by
      rw [List.toFinset_card_of_nodup hnd, Finset.card_range, hlen]
    have hfin : π.toFinset = Finset.range n := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    have hym : y ∈ π := List.mem_toFinset.mp (hfin.symm ▸ Finset.mem_range.mpr hy)
    exact ⟨y, hym, rfl⟩

/-- Decidable set-equality of two `List ℕ`s. -/
def listSetEqBool (l₁ l₂ : List ℕ) : Bool :=
  l₁.all (fun x => l₂.any (· == x)) && l₂.all (fun x => l₁.any (· == x))

lemma listSetEqBool_iff (l₁ l₂ : List ℕ) :
    listSetEqBool l₁ l₂ = true ↔ l₁.toFinset = l₂.toFinset := by
  unfold listSetEqBool
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq, Finset.ext_iff,
    List.mem_toFinset]
  constructor
  · rintro ⟨h1, h2⟩ x
    exact ⟨fun hx => let ⟨y, hy, he⟩ := h1 x hx; he ▸ hy,
           fun hx => let ⟨y, hy, he⟩ := h2 x hx; he ▸ hy⟩
  · intro h
    exact ⟨fun x hx => ⟨x, (h x).mp hx, rfl⟩, fun x hx => ⟨x, (h x).mpr hx, rfl⟩⟩

/-- Check whether a pair `(u, v)` (unordered) is in `es`. -/
def hasEdgeBool (es : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  let a := min u v
  let b := max u v
  es.any fun e => e.1 == a && e.2 == b

lemma hasEdgeBool_iff (es : List (ℕ × ℕ)) (u v : ℕ) :
    hasEdgeBool es u v = true ↔ (min u v, max u v) ∈ es := by
  unfold hasEdgeBool
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨e1, e2⟩, he, rfl, rfl⟩; exact he
  · intro h; exact ⟨(min u v, max u v), h, rfl, rfl⟩

/-- Check whether `π : List ℕ` (length `n`) is a name-fixing row isomorphism from `r₁` to `r₂`. -/
def isRawRowIsoBy (r₁ r₂ : RawRow) (π : List ℕ) : Bool :=
  let n := r₁.1
  isPermList n π &&
  (List.range n).all (fun u =>
    listSetEqBool (r₁.2.1.getD u []) (r₂.2.1.getD (π.getD u 0) [])) &&
  (List.range n).all (fun u =>
    (List.range n).all (fun v =>
      hasEdgeBool r₁.2.2 u v == hasEdgeBool r₂.2.2 (π.getD u 0) (π.getD v 0)))

/-- Decidable name-fixing row isomorphism test on `RawRow`s. -/
def rawRowIso (r₁ r₂ : RawRow) : Bool :=
  (r₁.1 == r₂.1) && (allLists r₁.1 r₁.1).any (isRawRowIsoBy r₁ r₂)

theorem rawRowIso_iff {a d' : ℕ} (s₁ s₂ : RowSpec a d')
    {S : List ℕ} (hSlen : S.length = a) (hSnd : S.Nodup) :
    let hV₁ : s₁.rocToConcreteRow.IsValid S.length := hSlen.symm ▸ s₁.rocToConcreteRow_isValid
    let hV₂ : s₂.rocToConcreteRow.IsValid S.length := hSlen.symm ▸ s₂.rocToConcreteRow_isValid
    rawRowIso s₁.toRaw s₂.toRaw = true ↔
      Nonempty (RowIso (s₁.rocToConcreteRow.toRow S hSnd hV₁) (s₂.rocToConcreteRow.toRow S hSnd hV₂)) := by
  intro hV₁ hV₂
  have hmem_all : ∀ {n : ℕ} {l : List ℕ}, l ∈ allLists n n ↔ l.length = n ∧ ∀ x ∈ l, x < n := by
    intro n l
    have hgo : ∀ m l, l ∈ allLists n m ↔ l.length = m ∧ ∀ x ∈ l, x < n := by
      intro m; induction m with
      | zero =>
        intro l; simp only [allLists, List.mem_singleton]
        exact ⟨fun h => by subst h; simp, fun ⟨hl, _⟩ => List.eq_nil_of_length_eq_zero hl⟩
      | succ m ih =>
        intro l; simp only [allLists, List.mem_flatMap, List.mem_range, List.mem_map]
        constructor
        · rintro ⟨x, hx, t, ht, rfl⟩
          obtain ⟨hl, hlt⟩ := (ih t).mp ht
          exact ⟨by simp [hl], fun y hy => by rcases List.mem_cons.mp hy with rfl | hy; exacts [hx, hlt y hy]⟩
        · rintro ⟨hl, hlt⟩
          cases l with
          | nil => simp at hl
          | cons x t =>
            exact ⟨x, hlt x List.mem_cons_self, t,
              (ih t).mpr ⟨by simpa using hl, fun y hy => hlt y (List.mem_cons_of_mem _ hy)⟩, rfl⟩
    exact hgo n l
  have hadj_iff : ∀ (s : RowSpec a d') (hV : s.rocToConcreteRow.IsValid S.length)
      (u v : Fin (s.rocToConcreteRow.toRow S hSnd hV).n),
      (s.rocToConcreteRow.toRow S hSnd hV).graph.Adj u v ↔ hasEdgeBool s.rEdges u.1 v.1 = true := by
    intro s hV u v
    rw [hasEdgeBool_iff]
    change (⟨s.rN, s.rEdges⟩ : Graph).adj.Adj u.1 v.1 ↔ (min u.1 v.1, max u.1 v.1) ∈ s.rEdges
    constructor
    · rintro ⟨_, e, he, hj⟩
      have hlt := s.rEdges_lt e he
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : min u.1 v.1 = e.1 ∧ max u.1 v.1 = e.2 := by rw [← h1, ← h2]; wr_omega
        rw [this.1, this.2]; exact he
      · have : min u.1 v.1 = e.1 ∧ max u.1 v.1 = e.2 := by rw [← h1, ← h2]; wr_omega
        rw [this.1, this.2]; exact he
    · intro hmem
      have hlt := s.rEdges_lt _ hmem
      refine ⟨by wr_omega, (min u.1 v.1, max u.1 v.1), hmem, ?_⟩
      by_cases huv : u.1 ≤ v.1
      · exact Or.inl ⟨min_eq_left huv, max_eq_right huv⟩
      · exact Or.inr ⟨min_eq_right (by wr_omega), max_eq_left (by wr_omega)⟩
  have hlab_iff : ∀ (u : Fin s₁.rN) (v : Fin s₂.rN),
      listSetEqBool (s₁.rocToConcreteRow.labels.getD u.1 []) (s₂.rocToConcreteRow.labels.getD v.1 []) = true ↔
        (s₁.rocToConcreteRow.toRow S hSnd hV₁).label u = (s₂.rocToConcreteRow.toRow S hSnd hV₂).label v := by
    intro u v
    rw [listSetEqBool_iff]
    simp only [ConcreteRow.toRow]
    constructor
    · intro hEq
      ext x; simp only [List.mem_toFinset, List.mem_map]
      have hiff : ∀ i, i ∈ s₁.rocToConcreteRow.labels.getD u.1 [] ↔ i ∈ s₂.rocToConcreteRow.labels.getD v.1 [] :=
        fun i => by have := Finset.ext_iff.mp hEq i; simpa using this
      exact ⟨fun ⟨i, hi, hx⟩ => ⟨i, (hiff i).mp hi, hx⟩, fun ⟨i, hi, hx⟩ => ⟨i, (hiff i).mpr hi, hx⟩⟩
    · intro hEq
      ext i; simp only [List.mem_toFinset]
      constructor
      · intro hi
        have hi_lt : i < S.length := (hV₁.2.2.1 u.1 u.2).2 i hi
        have hx : S.getD i 0 ∈ ((s₁.rocToConcreteRow.labels.getD u.1 []).map fun j => S.getD j 0).toFinset := by
          rw [List.mem_toFinset]; exact List.mem_map_of_mem hi
        rw [hEq, List.mem_toFinset, List.mem_map] at hx
        rcases hx with ⟨j, hj, hji⟩
        have hj_lt : j < S.length := (hV₂.2.2.1 v.1 v.2).2 j hj
        have hji' : j = i := injOn_getD_of_nodup hSnd (Finset.mem_range.mpr hj_lt)
          (Finset.mem_range.mpr hi_lt) hji
        exact hji' ▸ hj
      · intro hi
        have hi_lt : i < S.length := (hV₂.2.2.1 v.1 v.2).2 i hi
        have hx : S.getD i 0 ∈ ((s₂.rocToConcreteRow.labels.getD v.1 []).map fun j => S.getD j 0).toFinset := by
          rw [List.mem_toFinset]; exact List.mem_map_of_mem hi
        rw [← hEq, List.mem_toFinset, List.mem_map] at hx
        rcases hx with ⟨j, hj, hji⟩
        have hj_lt : j < S.length := (hV₁.2.2.1 u.1 u.2).2 j hj
        have hji' : j = i := injOn_getD_of_nodup hSnd (Finset.mem_range.mpr hj_lt)
          (Finset.mem_range.mpr hi_lt) hji
        exact hji' ▸ hj
  unfold rawRowIso
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, RowSpec.toRaw]
  constructor
  · rintro ⟨hnEq, π, hπmem, hiso⟩
    obtain ⟨hπlen, hπlt⟩ := hmem_all.mp hπmem
    unfold isRawRowIsoBy at hiso
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hiso
    obtain ⟨⟨hperm, hlab⟩, hedge⟩ := hiso
    have hnd : π.Nodup := (isPermList_iff hπlen hπlt).mp hperm
    let f : Fin s₁.rN → Fin s₂.rN := fun u =>
      ⟨π.getD u.1 0, by
        have hlt : u.1 < π.length := by wr_omega
        rw [List.getD_eq_getElem _ _ hlt]; have := hπlt _ (List.getElem_mem hlt); wr_omega⟩
    have hf_inj : Function.Injective f := fun u v hEq => by
      have hu : u.1 < π.length := by wr_omega
      have hv : v.1 < π.length := by wr_omega
      have hval : π[u.1]'hu = π[v.1]'hv := by
        have h1 := congrArg Fin.val hEq
        dsimp only [f] at h1
        rwa [List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ hv] at h1
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hval)
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hnEq]⟩
    let eqv : Fin s₁.rN ≃ Fin s₂.rN := Equiv.ofBijective f hf_bij
    refine ⟨{
      toGraphIso :=
        { toEquiv := eqv
          map_rel_iff' := fun {u v} => by
            change (s₂.rocToConcreteRow.toRow S hSnd hV₂).graph.Adj (f u) (f v) ↔
              (s₁.rocToConcreteRow.toRow S hSnd hV₁).graph.Adj u v
            rw [hadj_iff s₂ hV₂ (f u) (f v), hadj_iff s₁ hV₁ u v]
            have h1 := hedge u.1 u.2 v.1 v.2
            dsimp only [f]
            rw [h1] }
      map_label := fun u => ((hlab_iff u (f u)).mp (hlab u.1 u.2)).symm }⟩
  · rintro ⟨e⟩
    have hnEq : s₁.rN = s₂.rN := by
      have hcard := Fintype.card_congr e.toGraphIso.toEquiv
      simpa [ConcreteRow.toRow, RowSpec.rocToConcreteRow] using hcard
    let π : List ℕ := (List.range s₁.rN).map fun u =>
      if hu : u < s₁.rN then (e.toGraphIso ⟨u, hu⟩).1 else 0
    have hπlen : π.length = s₁.rN := by simp [π]
    have hπlt : ∀ x ∈ π, x < s₁.rN := by
      intro x hx; simp only [π, List.mem_map, List.mem_range] at hx
      rcases hx with ⟨u, hu, rfl⟩
      simp only [hu, ↓reduceDIte]
      have hlt2 : (e.toGraphIso ⟨u, hu⟩).1 < s₂.rN := (e.toGraphIso ⟨u, hu⟩).2
      wr_omega
    have hπget : ∀ u (hu : u < s₁.rN), π.getD u 0 = (e.toGraphIso ⟨u, hu⟩).1 := fun u hu => by
      rw [List.getD_eq_getElem _ _ (by simp [π, hu])]
      simp [π, hu]
    have hπnd : π.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i j hEq
      have hi : i.1 < s₁.rN := by simpa [hπlen] using i.2
      have hj : j.1 < s₁.rN := by simpa [hπlen] using j.2
      have h1 : (e.toGraphIso ⟨i.1, hi⟩).1 = (e.toGraphIso ⟨j.1, hj⟩).1 := by
        simpa [π, hi, hj] using hEq
      have h2 := congrArg Fin.val (e.toGraphIso.injective (Fin.ext h1))
      exact Fin.ext h2
    refine ⟨hnEq, π, hmem_all.mpr ⟨hπlen, hπlt⟩, ?_⟩
    unfold isRawRowIsoBy
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq]
    refine ⟨⟨(isPermList_iff hπlen hπlt).mpr hπnd, fun u hu => ?_⟩, fun u hu v hv => ?_⟩
    · have hEq := e.map_label ⟨u, hu⟩
      have h1 := (hlab_iff ⟨u, hu⟩ (e.toGraphIso ⟨u, hu⟩)).mpr hEq.symm
      rw [hπget u hu]; exact h1
    · have h1 := e.toGraphIso.map_rel_iff' (a := ⟨u, hu⟩) (b := ⟨v, hv⟩)
      rw [hadj_iff s₂ hV₂, hadj_iff s₁ hV₁] at h1
      dsimp only at h1
      rw [hπget u hu, hπget v hv]
      exact Bool.eq_iff_iff.mpr h1.symm

/-- Deduplicate `allCanonicalRowSpecs a d'` keeping the first representative of each `RowClass`. -/
def dedupCanonSpecs (a d' : ℕ) : List (RowSpec a d') :=
  (allCanonicalRowSpecs a d').foldl
    (fun acc s => if acc.any (fun t => rawRowIso t.toRaw s.toRaw) then acc else acc ++ [s]) []

private lemma dedupCanonSpecs_foldl_inv {a d' : ℕ} (L acc : List (RowSpec a d'))
    (hacc_nd : ∀ i (hi : i < acc.length) j (hj : j < acc.length), i ≠ j →
      rawRowIso (acc[i]'hi).toRaw (acc[j]'hj).toRaw = false) :
    let res := L.foldl (fun a s => if a.any (fun t => rawRowIso t.toRaw s.toRaw) then a else a ++ [s]) acc
    (∀ i (hi : i < res.length) j (hj : j < res.length), i ≠ j →
      rawRowIso (res[i]'hi).toRaw (res[j]'hj).toRaw = false) ∧
    (∀ s ∈ acc, s ∈ res) ∧
    (∀ s ∈ L, ∃ t ∈ res, rawRowIso t.toRaw s.toRaw = true) := by
  induction L generalizing acc with
  | nil =>
    exact ⟨hacc_nd, fun _ h => h, fun _ h => absurd h List.not_mem_nil⟩
  | cons s rest ih =>
    simp only [List.foldl_cons]
    by_cases hany : acc.any (fun t => rawRowIso t.toRaw s.toRaw) = true
    · simp only [hany, ↓reduceIte]
      obtain ⟨hnd, hsub, hcov⟩ := ih acc hacc_nd
      refine ⟨hnd, hsub, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨t, ht, hiso⟩ := List.any_eq_true.mp hany
        exact ⟨t, hsub t ht, hiso⟩
      · exact hcov x hx
    · have hfalse : acc.any (fun t => rawRowIso t.toRaw s.toRaw) = false :=
        Bool.eq_false_iff.mpr hany
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      have hacc'_nd : ∀ i (hi : i < (acc ++ [s]).length) j (hj : j < (acc ++ [s]).length), i ≠ j →
          rawRowIso ((acc ++ [s])[i]'hi).toRaw ((acc ++ [s])[j]'hj).toRaw = false := by
        have hnone : ∀ t ∈ acc, rawRowIso t.toRaw s.toRaw = false := fun t ht => by
          by_contra hc
          have htr : rawRowIso t.toRaw s.toRaw = true := Bool.eq_true_of_not_eq_false hc
          exact hany (List.any_eq_true.mpr ⟨t, ht, htr⟩)
        have hsymm : ∀ t₁ t₂ : RowSpec a d', rawRowIso t₁.toRaw t₂.toRaw = true →
            rawRowIso t₂.toRaw t₁.toRaw = true := fun t₁ t₂ h => by
          have h1 := (rawRowIso_iff t₁ t₂ (List.length_range (n := a)) List.nodup_range).mp h
          exact (rawRowIso_iff t₂ t₁ (List.length_range (n := a)) List.nodup_range).mpr
            ⟨h1.some.symm⟩
        intro i hi j hj hij
        simp only [List.length_append, List.length_singleton] at hi hj
        by_cases hi' : i < acc.length <;> by_cases hj' : j < acc.length
        · rw [List.getElem_append_left hi', List.getElem_append_left hj']
          exact hacc_nd i hi' j hj' hij
        · have hje : j = acc.length := by wr_omega
          subst hje
          rw [List.getElem_append_left hi', List.getElem_append_right (le_refl _)]
          simp only [Nat.sub_self, List.getElem_singleton]
          exact hnone _ (List.getElem_mem hi')
        · have hie : i = acc.length := by wr_omega
          subst hie
          rw [List.getElem_append_right (le_refl _), List.getElem_append_left hj']
          simp only [Nat.sub_self, List.getElem_singleton]
          by_contra hc
          have htr := hsymm _ _ (Bool.eq_true_of_not_eq_false hc)
          exact Bool.noConfusion (htr.symm.trans (hnone _ (List.getElem_mem hj')))
        · wr_omega
      obtain ⟨hnd, hsub, hcov⟩ := ih (acc ++ [s]) hacc'_nd
      refine ⟨hnd, fun x hx => hsub x (List.mem_append_left _ hx), fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with hxs | hx
      · subst hxs
        refine ⟨x, hsub x (List.mem_append_right _ (List.mem_singleton_self x)), ?_⟩
        exact (rawRowIso_iff x x (List.length_range (n := a)) List.nodup_range).mpr ⟨RowIso.refl _⟩
      · exact hcov x hx

theorem dedupCanonSpecs_nodup_class {a d' : ℕ} {S : List ℕ} (hSlen : S.length = a) (hSnd : S.Nodup) :
    ∀ i (hi : i < (dedupCanonSpecs a d').length) j (hj : j < (dedupCanonSpecs a d').length), i ≠ j →
      let si := (dedupCanonSpecs a d')[i]'hi
      let sj := (dedupCanonSpecs a d')[j]'hj
      (⟦si.rocToConcreteRow.toRow S hSnd (hSlen.symm ▸ si.rocToConcreteRow_isValid)⟧ : RowClass S.toFinset) ≠
        ⟦sj.rocToConcreteRow.toRow S hSnd (hSlen.symm ▸ sj.rocToConcreteRow_isValid)⟧ := by
  intro i hi j hj hij si sj hEq
  have hnd := (dedupCanonSpecs_foldl_inv (allCanonicalRowSpecs a d') [] (fun _ h => by simp at h)).1
  have hf := hnd i hi j hj hij
  have hiso : Nonempty (RowIso _ _) := Quotient.exact hEq
  have ht := (rawRowIso_iff ((dedupCanonSpecs a d')[i]'hi) ((dedupCanonSpecs a d')[j]'hj) hSlen hSnd).mpr hiso
  exact Bool.noConfusion (ht.symm.trans hf)

theorem dedupCanonSpecs_complete {a d' : ℕ} {S : List ℕ} (hSlen : S.length = a) (hSnd : S.Nodup)
    (c : RowClass S.toFinset) (hdet : c.detail ≤ d') :
    ∃ s ∈ dedupCanonSpecs a d',
      (⟦s.rocToConcreteRow.toRow S hSnd (hSlen.symm ▸ s.rocToConcreteRow_isValid)⟧ : RowClass S.toFinset) = c := by
  refine Quotient.inductionOn c (fun R hRdet => ?_) hdet
  have hcard : S.toFinset.card = a := by rw [List.toFinset_card_of_nodup hSnd, hSlen]
  let names : Fin S.toFinset.card → ℕ := fun i => S.getD i.1 0
  have hbij : ∀ i, names i ∈ S.toFinset := fun i => by
    have hi : i.1 < S.length := by wr_omega
    dsimp only [names]; rw [List.mem_toFinset, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have hinj : Function.Injective names := fun i j hEq => by
    exact Fin.ext (injOn_getD_of_nodup hSnd (Finset.mem_range.mpr (by wr_omega))
      (Finset.mem_range.mpr (by wr_omega)) hEq)
  obtain ⟨s₀, hs₀mem, ⟨hiso₀⟩⟩ := exists_iso_mem_allCanonicalRowSpecs names hbij hinj R hRdet
  -- Cast `s₀` from `RowSpec S.toFinset.card d'` to `RowSpec a d'` via `hcard`
  subst hcard
  obtain ⟨s, hsmem, hisoRaw⟩ :=
    (dedupCanonSpecs_foldl_inv (allCanonicalRowSpecs S.toFinset.card d') [] (fun _ h => by simp at h)).2.2
      s₀ hs₀mem
  obtain ⟨hiso₁⟩ := (rawRowIso_iff s s₀ hSlen hSnd).mp hisoRaw
  have heq₀ := s₀.rocToConcreteRow_toRow_eq hSlen hSnd
  have hiso₀' : RowIso (s₀.rocToConcreteRow.toRow S hSnd (hSlen.symm ▸ s₀.rocToConcreteRow_isValid)) R :=
    heq₀.symm ▸ hiso₀.symm
  refine ⟨s, hsmem, Quotient.sound ⟨hiso₁.trans hiso₀'⟩⟩

/-! ## Section 2: MSO₂ formula characterizing a canonical row model -/

/-- Right-nested conjunction of a list of MSO₂ query formulas. -/
def msoAndList {lv le nV nE : ℕ} : List (Mso.Formula lv le 0 0 nV nE) → Mso.Formula lv le 0 0 nV nE
  | [] => .top
  | φ :: rest => .and φ (msoAndList rest)

theorem sat_msoAndList {lv le nV nE : ℕ} {L : Mso.LabelledGraph} {ρ : Mso.Env 0 0 nV nE}
    (fs : List (Mso.Formula lv le 0 0 nV nE)) :
    (msoAndList fs).Sat L ρ ↔ ∀ φ ∈ fs, φ.Sat L ρ := by
  induction fs with
  | nil => simp [msoAndList]
  | cons φ rest ih =>
    simp only [msoAndList, Mso.Formula.Sat, ih, List.mem_cons, forall_eq_or_imp]

/-- Branch `u` is nonempty: `∃ x, x ∈ B_u`. -/
def brNonemptyForm {lv le nV nE : ℕ} (u : Fin nV) : Mso.Formula lv le 0 0 nV nE :=
  .exV (.vMem 0 u)

/-- Branch `u` induces a connected subgraph: for every proper nonempty subset `C ⊂ B_u`,
there is an edge between `C` and `B_u \ C`. -/
def brConnForm {lv le nV nE : ℕ} (u : Fin nV) : Mso.Formula lv le 0 0 nV nE :=
  .allVS (.imp
    (.and (.and (.vSubset 0 u.succ) (.exV (.vMem 0 0)))
          (.exV (.and (.vMem 0 u.succ) (.neg (.vMem 0 0)))))
    (.exV (.exV (.and (.vMem 1 0)
      (.and (.and (.vMem 0 u.succ) (.neg (.vMem 0 0))) (.adj 1 0))))))

/-- Vertex-label constraint for branch `u` and name `i < a` (label `i + 1`):
every vertex with label `i + 1` lies in `B_u` (if `pos = true`) or outside `B_u` (if `pos = false`). -/
def brLabelForm {a nV nE : ℕ} (u : Fin nV) (i : Fin a) (pos : Bool) :
    Mso.Formula (a + 1) 1 0 0 nV nE :=
  let c : Fin (a + 1) := ⟨i.1 + 1, by wr_omega⟩
  if pos then .allV (.imp (.vLab c 0) (.vMem 0 u))
  else .allV (.imp (.vLab c 0) (.neg (.vMem 0 u)))

/-- Joining-edge constraint for edge set `j` between branches `u` and `v`:
`E_j` is nonempty and every `e ∈ E_j` is incident to a vertex in `B_u` and a vertex in `B_v`. -/
def joinEdgeForm {lv le nV nE : ℕ} (j : Fin nE) (u v : Fin nV) : Mso.Formula lv le 0 0 nV nE :=
  .and (.exE (.eMem 0 j))
    (.allE (.imp (.eMem 0 j)
      (.and (.exV (.and (.vMem 0 u) (.inc 0 0)))
            (.exV (.and (.vMem 0 v) (.inc 0 0))))))

/-- List of all conjuncts of `rowModelFormula a d' spec`. -/
def rowModelConjuncts (a d' : ℕ) (spec : RowSpec a d') :
    List (Mso.Formula (a + 1) 1 0 0 spec.rN spec.rEdges.length) :=
  let nV := spec.rN
  let nE := spec.rEdges.length
  -- 1. Nonempty & connected for each branch `u < rN`
  let c1 := (List.finRange nV).flatMap fun u => [brNonemptyForm u, brConnForm u]
  -- 2. Pairwise disjointness for `u < v < rN`
  let c2 := (List.finRange nV).flatMap fun u =>
    ((List.finRange nV).filter fun v => decide (u.1 < v.1)).map fun v => Mso.Formula.vDisjoint u v
  -- 3. Name-label membership for every `(u, i)`
  let c3 := (List.finRange nV).flatMap fun u =>
    (List.finRange a).map fun i =>
      brLabelForm u i (decide (i.1 ∈ spec.rocToConcreteRow.labels.getD u.1 []))
  -- 4. Joining edges for every `j < rE`
  let c4 := (List.finRange nE).map fun j =>
    let e := spec.rEdges[j.1]'j.2
    let hlt := spec.rEdges_lt e (List.getElem_mem j.2)
    joinEdgeForm j ⟨e.1, lt_trans hlt.1 hlt.2⟩ ⟨e.2, hlt.2⟩
  c1 ++ c2 ++ c3 ++ c4

/-- MSO₂ query formula characterizing models of `spec.rocToConcreteRow` on the labelled induced
subgraph `labelledInduced J U S`. -/
def rowModelFormula (a d' : ℕ) (spec : RowSpec a d') :
    Mso.Formula (a + 1) 1 0 0 spec.rN spec.rEdges.length :=
  msoAndList (rowModelConjuncts a d' spec)

/-- The labelled induced subgraph `L = (J[U], vLabel, eLabel)` where `vLabel[v'] = i + 1` if
`origV[v'] = S[i]` (`i < S.length`) and `0` otherwise, and `eLabel` is all `0`. -/
def labelledInduced (J : Graph) (U : Finset ℕ) (S : List ℕ) : Mso.LabelledGraph where
  graph := inducedSubgraph J U
  vLabel := (inducedOrigV J U).map fun v => if v ∈ S then S.idxOf v + 1 else 0
  eLabel := List.replicate (inducedSubgraph J U).m 0

theorem labelledInduced_isValid {J : Graph} (hJ : J.IsValid) (U : Finset ℕ) (S : List ℕ) :
    (labelledInduced J U S).IsValid (S.length + 1) 1 := by
  refine ⟨inducedSubgraph_isValid hJ U, by simp [labelledInduced, inducedSubgraph_n],
    by simp [labelledInduced], ?_, ?_⟩
  · intro c hc
    simp only [labelledInduced, List.mem_map] at hc
    rcases hc with ⟨v, _, rfl⟩
    split_ifs with hv
    · have := List.idxOf_lt_length_of_mem hv; wr_omega
    · wr_omega
  · intro c hc; simp only [labelledInduced, List.mem_replicate] at hc; wr_omega

theorem labelledInduced_vLab_iff {J : Graph} {U : Finset ℕ} {S : List ℕ}
    (hSnd : S.Nodup) (hU : U ⊆ Finset.range J.n) (hSU : S.toFinset ⊆ U)
    {v : ℕ} (hv : v < (inducedSubgraph J U).n) {i : ℕ} (hi : i < S.length) :
    (labelledInduced J U S).vLabel[v]'(by rw [labelledInduced, List.length_map, ← inducedSubgraph_n]; exact hv) = i + 1 ↔
      v = inducedNewId U (S.getD i 0) := by
  have hv' : v < (inducedOrigV J U).length := by rw [← inducedSubgraph_n]; exact hv
  have hget : (labelledInduced J U S).vLabel[v]'(by rw [labelledInduced, List.length_map]; exact hv') =
      if (inducedOrigV J U).getD v 0 ∈ S then S.idxOf ((inducedOrigV J U).getD v 0) + 1 else 0 := by
    simp only [labelledInduced, List.getElem_map]
    rw [List.getD_eq_getElem _ _ hv']
  rw [hget]
  constructor
  · intro h
    by_cases hmem : (inducedOrigV J U).getD v 0 ∈ S
    · simp only [hmem, ↓reduceIte] at h
      have hidx : S.idxOf ((inducedOrigV J U).getD v 0) = i := by wr_omega
      have horig : (inducedOrigV J U).getD v 0 = S.getD i 0 := by
        rw [← hidx, getD_idxOf_of_mem hmem]
      rw [← horig, inducedNewId_origV_getD hv]
    · simp only [hmem, ↓reduceIte] at h; wr_omega
  · intro h
    subst h
    have hSi_mem : S.getD i 0 ∈ S := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    have hSiU : S.getD i 0 ∈ U := hSU (List.mem_toFinset.mpr hSi_mem)
    have hSiG : S.getD i 0 < J.n := Finset.mem_range.mp (hU hSiU)
    rw [inducedOrigV_getD_newId hSiG hSiU]
    simp only [hSi_mem, ↓reduceIte, idxOf_getD_of_nodup hSnd hi]

/-- Semantics of `brNonemptyForm u ∧ brConnForm u`: equivalent to `L.graph.IsConnectedSet (B_u)`. -/
theorem sat_brNonempty_and_conn {lv le nV nE : ℕ} {L : Mso.LabelledGraph}
    {A : Mso.Assignment nV nE} (hA : A.Valid L.graph) (u : Fin nV) :
    ((brNonemptyForm (lv := lv) (le := le) u).Sat L A.toEnv ∧
     (brConnForm (lv := lv) (le := le) u).Sat L A.toEnv) ↔
      L.graph.IsConnectedSet (A.vSets u : Set ℕ) := by
  have hne_iff : (brNonemptyForm (lv := lv) (le := le) u).Sat L A.toEnv ↔ (A.vSets u).Nonempty := by
    simp only [brNonemptyForm, Mso.Formula.Sat, Mso.Env.consV, Mso.Assignment.toEnv, Fin.cons_zero]
    exact ⟨fun ⟨x, _, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, Finset.mem_range.mp (hA.1 u hx), hx⟩⟩
  rw [hne_iff]
  constructor
  · rintro ⟨⟨a, ha⟩, hconn⟩
    have : Nonempty (A.vSets u : Set ℕ) := ⟨⟨a, ha⟩⟩
    refine ⟨fun x y => ?_⟩
    classical
    -- Show every `z ∈ A.vSets u` is reachable from `x` in `L.graph.adj.induce (A.vSets u)`.
    suffices hreach : ∀ z (hz : z ∈ A.vSets u),
        (L.graph.adj.induce (A.vSets u : Set ℕ)).Reachable x ⟨z, hz⟩ by
      exact hreach y.1 y.2
    let C : Finset ℕ := (A.vSets u).filter fun z =>
      ∃ hz : z ∈ A.vSets u, (L.graph.adj.induce (A.vSets u : Set ℕ)).Reachable x ⟨z, hz⟩
    have hCsub : C ⊆ A.vSets u := Finset.filter_subset _ _
    have hxC : x.1 ∈ C := Finset.mem_filter.mpr ⟨x.2, x.2, .refl x⟩
    intro z hz
    by_contra hnr
    have hz_notC : z ∉ C := fun h => hnr (Finset.mem_filter.mp h).2.choose_spec
    -- Apply `hconn` to `C`!
    simp only [brConnForm, Mso.Formula.sat_allVS, Mso.Formula.sat_imp, Mso.Formula.Sat,
      Mso.Env.consVS, Mso.Assignment.toEnv] at hconn
    have hCrange : C ⊆ Finset.range L.graph.n := hCsub.trans (hA.1 u)
    have hpre1 : (Mso.Formula.vSubset (lv := lv) (le := le) (0 : Fin (nV + 1)) u.succ).Sat L
        (A.toEnv.consVS C) := by
      rw [Mso.Formula.sat_vSubset (by simpa [Mso.Env.consVS] using hCrange)]
      simpa [Mso.Env.consVS, Mso.Assignment.toEnv] using hCsub
    have hpre2 : (Mso.Formula.exV (lv := lv) (le := le) (.vMem 0 0)).Sat L (A.toEnv.consVS C) :=
      ⟨x.1, Finset.mem_range.mp (hCrange hxC), by simpa [Mso.Formula.Sat, Mso.Env.consVS, Mso.Env.consV] using hxC⟩
    have hpre3 : (Mso.Formula.exV (lv := lv) (le := le)
        (.and (.vMem 0 u.succ) (.neg (.vMem 0 0)))).Sat L (A.toEnv.consVS C) :=
      ⟨z, Finset.mem_range.mp (hA.1 u hz),
        by simpa [Mso.Formula.Sat, Mso.Env.consVS, Mso.Env.consV, Mso.Assignment.toEnv] using ⟨hz, hz_notC⟩⟩
    obtain ⟨v1, _, v2, hv2lt, hv1C, ⟨hv2B, hv2notC⟩, hadj⟩ := hconn C hCrange ⟨⟨hpre1, hpre2⟩, hpre3⟩
    have hadj' : L.graph.adj.Adj v1 v2 := by
      have h1 := (Mso.Formula.sat_adj (x := (1 : Fin 2)) (y := (0 : Fin 2))).mp hadj
      simpa [Mso.Env.consV] using h1
    simp only [Mso.Env.consV, Fin.cons_zero, Fin.cons_succ] at hv1C hv2B hv2notC
    have hv1_reach := (Finset.mem_filter.mp hv1C).2
    have hstep : (L.graph.adj.induce (A.vSets u : Set ℕ)).Adj ⟨v1, hv1_reach.1⟩ ⟨v2, hv2B⟩ := hadj'
    exact hv2notC (Finset.mem_filter.mpr ⟨hv2B, hv2B, hv1_reach.2.trans hstep.reachable⟩)
  · intro hconn
    obtain ⟨⟨a, ha⟩⟩ := hconn.nonempty
    refine ⟨⟨a, ha⟩, ?_⟩
    simp only [brConnForm, Mso.Formula.sat_allVS, Mso.Formula.sat_imp, Mso.Formula.Sat]
    intro C hCrange ⟨⟨hsubF, ⟨x, _, hxC⟩⟩, ⟨y, _, hyB, hyNotC⟩⟩
    have hCsub : C ⊆ A.vSets u := by
      have h1 := (Mso.Formula.sat_vSubset (by simpa [Mso.Env.consVS] using hCrange)).mp hsubF
      simpa [Mso.Env.consVS, Mso.Assignment.toEnv] using h1
    simp only [Mso.Env.consV, Mso.Env.consVS, Mso.Assignment.toEnv, Fin.cons_zero, Fin.cons_succ]
      at hxC hyB hyNotC
    obtain ⟨w⟩ := hconn.preconnected ⟨x, hCsub hxC⟩ ⟨y, hyB⟩
    -- Walk along `w` from `x ∈ C` to `y ∉ C` to find the crossing edge
    suffices ∀ {p q : (A.vSets u : Set ℕ)} (walk : (L.graph.adj.induce (A.vSets u : Set ℕ)).Walk p q),
        p.1 ∈ C → q.1 ∉ C →
        ∃ v1 ∈ C, ∃ v2 ∈ A.vSets u, v2 ∉ C ∧ L.graph.adj.Adj v1 v2 by
      obtain ⟨v1, hv1C, v2, hv2B, hv2notC, hadj⟩ := this w hxC hyNotC
      refine ⟨v1, Finset.mem_range.mp (hCrange hv1C), v2, Finset.mem_range.mp (hA.1 u hv2B), ?_,
        ⟨?_, ?_⟩, ?_⟩
      · simpa [Mso.Env.consV, Mso.Env.consVS] using hv1C
      · simpa [Mso.Env.consV, Mso.Env.consVS, Mso.Assignment.toEnv] using hv2B
      · simpa [Mso.Env.consV, Mso.Env.consVS] using hv2notC
      · exact (Mso.Formula.sat_adj (x := (1 : Fin 2)) (y := (0 : Fin 2))).mpr
          (by simpa [Mso.Env.consV] using hadj)
    intro p q walk
    induction walk with
    | nil => intro hp hnp; exact absurd hp hnp
    | @cons p1 p2 q hadj rest ih =>
      intro hp1 hnq
      by_cases hp2 : p2.1 ∈ C
      · exact ih hp2 hnq
      · exact ⟨p1.1, hp1, p2.1, p2.2, hp2, hadj⟩

/-- **Exact semantics of `rowModelFormula`:** an assignment `A` satisfies `rowModelFormula a d' spec`
on `L = labelledInduced J U S` if and only if `A.vSets` forms a valid `RowModel` of
`spec.rocToConcreteRow.toRow` in `L.graph` (and each `A.eSets j` is a nonempty set of joining edges
for `spec.rEdges[j]`). -/
theorem rowModelFormula_satisfies_iff {J : Graph} (_hJ : J.IsValid)
    {U : Finset ℕ} (hU : U ⊆ Finset.range J.n)
    {S : List ℕ} (hSnd : S.Nodup) (hSU : S.toFinset ⊆ U)
    {a d' : ℕ} (hSlen : S.length = a) (spec : RowSpec a d')
    (A : Mso.Assignment spec.rN spec.rEdges.length) :
    let L := labelledInduced J U S
    let hV : spec.rocToConcreteRow.IsValid S.length := hSlen.symm ▸ spec.rocToConcreteRow_isValid
    let R := spec.rocToConcreteRow.toRow S hSnd hV
    let R' := R.map (inducedNewId U) (inducedNewId_injOn hU hSU)
    (rowModelFormula a d' spec).Satisfies L A ↔
      A.Valid L.graph ∧
      (∀ u : Fin spec.rN, L.graph.IsConnectedSet (A.vSets u : Set ℕ)) ∧
      (∀ u v : Fin spec.rN, u ≠ v → Disjoint (A.vSets u) (A.vSets v)) ∧
      (∀ u : Fin spec.rN, A.vSets u ∩ S.toFinset.image (inducedNewId U) = R'.label u) ∧
      (∀ j : Fin spec.rEdges.length,
        (A.eSets j).Nonempty ∧
        ∀ eid ∈ A.eSets j, ∃ he : eid < L.graph.m,
          let e := spec.rEdges[j.1]'j.2
          let hlt := spec.rEdges_lt e (List.getElem_mem j.2)
          ∃ x ∈ A.vSets ⟨e.1, lt_trans hlt.1 hlt.2⟩,
          ∃ y ∈ A.vSets ⟨e.2, hlt.2⟩,
            Joins (L.graph.edge ⟨eid, he⟩) x y) := by
  intro L hV R R'
  have hSlen_eq : S.length = a := hSlen
  unfold Mso.Formula.Satisfies rowModelFormula
  rw [sat_msoAndList]
  refine and_congr_right fun hA => ?_
  unfold rowModelConjuncts
  simp only [List.mem_append, or_imp, forall_and, List.mem_flatMap,
    List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  -- Simplify the 4 conjunct blocks cleanly!
  have hb1 : (∀ φ : Mso.Formula (a + 1) 1 0 0 spec.rN spec.rEdges.length,
      (∃ u : Fin spec.rN, φ = brNonemptyForm u ∨ φ = brConnForm u) → φ.Sat L A.toEnv) ↔
      (∀ u : Fin spec.rN, L.graph.IsConnectedSet (A.vSets u : Set ℕ)) := by
    constructor
    · intro h u
      exact (sat_brNonempty_and_conn hA u).mp ⟨h _ ⟨u, Or.inl rfl⟩, h _ ⟨u, Or.inr rfl⟩⟩
    · rintro h φ ⟨u, rfl | rfl⟩
      · exact ((sat_brNonempty_and_conn hA u).mpr (h u)).1
      · exact ((sat_brNonempty_and_conn hA u).mpr (h u)).2
  have hb2 : (∀ φ : Mso.Formula (a + 1) 1 0 0 spec.rN spec.rEdges.length,
      (∃ u : Fin spec.rN, ∃ v : Fin spec.rN, u.1 < v.1 ∧ Mso.Formula.vDisjoint u v = φ) →
      φ.Sat L A.toEnv) ↔
      (∀ u v : Fin spec.rN, u ≠ v → Disjoint (A.vSets u) (A.vSets v)) := by
    constructor
    · intro h u v huv
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with hlt | hgt
      · exact (Mso.Formula.sat_vDisjoint (hA.1 u)).mp (h _ ⟨u, v, hlt, rfl⟩)
      · exact ((Mso.Formula.sat_vDisjoint (hA.1 v)).mp (h _ ⟨v, u, hgt, rfl⟩)).symm
    · rintro h φ ⟨u, v, hlt, rfl⟩
      exact (Mso.Formula.sat_vDisjoint (hA.1 u)).mpr (h u v (fun hEq => by subst hEq; wr_omega))
  have hb3 : (∀ φ : Mso.Formula (a + 1) 1 0 0 spec.rN spec.rEdges.length,
      (∃ u : Fin spec.rN, ∃ i : Fin a,
      brLabelForm u i (decide (i.1 ∈ spec.rocToConcreteRow.labels.getD u.1 [])) = φ) → φ.Sat L A.toEnv) ↔
      (∀ u : Fin spec.rN, A.vSets u ∩ S.toFinset.image (inducedNewId U) = R'.label u) := by
    have hlab_one : ∀ (u : Fin spec.rN) (i : Fin a),
        (brLabelForm u i (decide (i.1 ∈ spec.rocToConcreteRow.labels.getD u.1 []))).Sat L A.toEnv ↔
          (inducedNewId U (S.getD i.1 0) ∈ A.vSets u ↔ i.1 ∈ spec.rocToConcreteRow.labels.getD u.1 []) := by
      intro u i
      have hiS : i.1 < S.length := by wr_omega
      have hSi_mem : S.getD i.1 0 ∈ S := by rw [List.getD_eq_getElem _ _ hiS]; exact List.getElem_mem hiS
      have hSiU : S.getD i.1 0 ∈ U := hSU (List.mem_toFinset.mpr hSi_mem)
      have hSiG : S.getD i.1 0 < J.n := Finset.mem_range.mp (hU hSiU)
      have hnew_lt : inducedNewId U (S.getD i.1 0) < L.graph.n := inducedNewId_lt hSiG hSiU
      unfold brLabelForm
      split_ifs with hmem
      · have hmem' : i.1 ∈ spec.rocToConcreteRow.labels.getD u.1 [] := of_decide_eq_true hmem
        simp only [Mso.Formula.sat_allV, Mso.Formula.sat_imp, Mso.Formula.Sat, Mso.Env.consV,
          Mso.Assignment.toEnv, Fin.cons_zero, hmem', iff_true]
        constructor
        · intro hall
          refine hall (inducedNewId U (S.getD i.1 0)) hnew_lt
            ⟨by dsimp only [L, labelledInduced]; rw [List.length_map, ← inducedSubgraph_n]; exact hnew_lt, ?_⟩
          exact (labelledInduced_vLab_iff hSnd hU hSU hnew_lt hiS).mpr rfl
        · intro hvin v hv ⟨_, hlab⟩
          have hvEq := (labelledInduced_vLab_iff hSnd hU hSU hv hiS).mp hlab
          exact hvEq ▸ hvin
      · have hnotmem : i.1 ∉ spec.rocToConcreteRow.labels.getD u.1 [] := fun h => hmem (decide_eq_true h)
        simp only [Mso.Formula.sat_allV, Mso.Formula.sat_imp, Mso.Formula.Sat, Mso.Env.consV,
          Mso.Assignment.toEnv, Fin.cons_zero, hnotmem, iff_false]
        constructor
        · intro hall
          refine hall (inducedNewId U (S.getD i.1 0)) hnew_lt
            ⟨by dsimp only [L, labelledInduced]; rw [List.length_map, ← inducedSubgraph_n]; exact hnew_lt, ?_⟩
          exact (labelledInduced_vLab_iff hSnd hU hSU hnew_lt hiS).mpr rfl
        · intro hnot v hv ⟨_, hlab⟩
          have hvEq := (labelledInduced_vLab_iff hSnd hU hSU hv hiS).mp hlab
          exact hvEq ▸ hnot
    constructor
    · intro h u
      ext z
      simp only [Finset.mem_inter, Finset.mem_image, R', R, Row.map, ConcreteRow.toRow,
        List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨hzB, x, hxS, rfl⟩
        have hidx : S.idxOf x < a := by rw [← hSlen_eq]; exact List.idxOf_lt_length_of_mem hxS
        have hget : S.getD (S.idxOf x) 0 = x := getD_idxOf_of_mem hxS
        have hmem_l := ((hlab_one u ⟨S.idxOf x, hidx⟩).mp (h _ ⟨u, ⟨S.idxOf x, hidx⟩, rfl⟩)).mp (hget.symm ▸ hzB)
        exact ⟨x, ⟨S.idxOf x, hmem_l, hget⟩, rfl⟩
      · rintro ⟨x, ⟨i, hi_mem, rfl⟩, rfl⟩
        have hi_lt : i < a := (spec.rocToConcreteRow_isValid.2.2.1 u.1 u.2).2 i hi_mem
        have hiS : i < S.length := by wr_omega
        have hzB := ((hlab_one u ⟨i, hi_lt⟩).mp (h _ ⟨u, ⟨i, hi_lt⟩, rfl⟩)).mpr hi_mem
        exact ⟨hzB, S.getD i 0, by rw [List.getD_eq_getElem _ _ hiS]; exact List.getElem_mem hiS, rfl⟩
    · rintro h φ ⟨u, i, rfl⟩
      rw [hlab_one u i]
      have hiS : i.1 < S.length := by wr_omega
      have hSi_mem : S.getD i.1 0 ∈ S := by rw [List.getD_eq_getElem _ _ hiS]; exact List.getElem_mem hiS
      have h1 := Finset.ext_iff.mp (h u) (inducedNewId U (S.getD i.1 0))
      simp only [Finset.mem_inter, Finset.mem_image, R', R, Row.map, ConcreteRow.toRow,
        List.mem_toFinset, List.mem_map] at h1
      have hSimg : ∃ a ∈ S, inducedNewId U a = inducedNewId U (S.getD i.1 0) := ⟨S.getD i.1 0, hSi_mem, rfl⟩
      rw [and_iff_left hSimg] at h1
      rw [h1]
      constructor
      · rintro ⟨x, ⟨j, hj_mem, rfl⟩, hEq⟩
        have hj_lt : j < S.length := by have := (spec.rocToConcreteRow_isValid.2.2.1 u.1 u.2).2 j hj_mem; wr_omega
        have hSj_mem : S.getD j 0 ∈ S := by rw [List.getD_eq_getElem _ _ hj_lt]; exact List.getElem_mem hj_lt
        have hEq_s : S.getD j 0 = S.getD i.1 0 :=
          inducedNewId_injOn hU hSU (List.mem_toFinset.mpr hSj_mem) (List.mem_toFinset.mpr hSi_mem) hEq
        have hji : j = i.1 := injOn_getD_of_nodup hSnd (Finset.mem_range.mpr hj_lt)
          (Finset.mem_range.mpr hiS) hEq_s
        exact hji ▸ hj_mem
      · intro hi_mem
        exact ⟨S.getD i.1 0, ⟨i.1, hi_mem, rfl⟩, rfl⟩
  -- Handle `c4` given pairwise disjointness `hb2`:
  have hb4_of_disj :
      (∀ u v : Fin spec.rN, u ≠ v → Disjoint (A.vSets u) (A.vSets v)) →
      ((∀ φ : Mso.Formula (a + 1) 1 0 0 spec.rN spec.rEdges.length,
        (∃ j : Fin spec.rEdges.length,
        joinEdgeForm j ⟨(spec.rEdges[j.1]'j.2).1, lt_trans (spec.rEdges_lt _ (List.getElem_mem j.2)).1
            (spec.rEdges_lt _ (List.getElem_mem j.2)).2⟩
          ⟨(spec.rEdges[j.1]'j.2).2, (spec.rEdges_lt _ (List.getElem_mem j.2)).2⟩ = φ) →
        φ.Sat L A.toEnv) ↔
      (∀ j : Fin spec.rEdges.length,
        (A.eSets j).Nonempty ∧
        ∀ eid ∈ A.eSets j, ∃ he : eid < L.graph.m,
          let e := spec.rEdges[j.1]'j.2
          let hlt := spec.rEdges_lt e (List.getElem_mem j.2)
          ∃ x ∈ A.vSets ⟨e.1, lt_trans hlt.1 hlt.2⟩,
          ∃ y ∈ A.vSets ⟨e.2, hlt.2⟩,
            Joins (L.graph.edge ⟨eid, he⟩) x y)) := by
    intro hdisj
    constructor
    · intro h j
      have hj := h _ ⟨j, rfl⟩
      simp only [joinEdgeForm, Mso.Formula.Sat, Mso.Formula.sat_allE, Mso.Formula.sat_imp,
        Mso.Env.consE, Mso.Env.consV, Mso.Assignment.toEnv, Fin.cons_zero] at hj
      obtain ⟨⟨e0, _, he0⟩, hall⟩ := hj
      refine ⟨⟨e0, he0⟩, fun eid heid => ?_⟩
      have heid_lt : eid < L.graph.m := Finset.mem_range.mp (hA.2 j heid)
      obtain ⟨⟨x, _, hxB, _, hxInc⟩, ⟨y, _, hyB, _, hyInc⟩⟩ := hall eid heid_lt heid
      have hlt := spec.rEdges_lt (spec.rEdges[j.1]'j.2) (List.getElem_mem j.2)
      have hne_xy : x ≠ y := fun hEq =>
        Finset.disjoint_left.mp (hdisj ⟨(spec.rEdges[j.1]'j.2).1, lt_trans hlt.1 hlt.2⟩
          ⟨(spec.rEdges[j.1]'j.2).2, hlt.2⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; wr_omega))
          hxB (hEq ▸ hyB)
      refine ⟨heid_lt, x, hxB, y, hyB, ?_⟩
      rcases hxInc with hx1 | hx2 <;> rcases hyInc with hy1 | hy2
      · exact absurd (hx1.symm.trans hy1) hne_xy
      · exact Or.inl ⟨hx1, hy2⟩
      · exact Or.inr ⟨hy1, hx2⟩
      · exact absurd (hx2.symm.trans hy2) hne_xy
    · rintro h φ ⟨j, rfl⟩
      obtain ⟨⟨e0, he0⟩, hall⟩ := h j
      simp only [joinEdgeForm, Mso.Formula.Sat, Mso.Formula.sat_allE, Mso.Formula.sat_imp,
        Mso.Env.consE, Mso.Env.consV, Mso.Assignment.toEnv, Fin.cons_zero]
      refine ⟨⟨e0, Finset.mem_range.mp (hA.2 j he0), he0⟩, fun eid _ heid => ?_⟩
      obtain ⟨he, x, hxB, y, hyB, hj⟩ := hall eid heid
      have hlt := spec.rEdges_lt (spec.rEdges[j.1]'j.2) (List.getElem_mem j.2)
      refine ⟨⟨x, Finset.mem_range.mp (hA.1 ⟨(spec.rEdges[j.1]'j.2).1, lt_trans hlt.1 hlt.2⟩ hxB), hxB,
        he, ?_⟩,
        ⟨y, Finset.mem_range.mp (hA.1 ⟨(spec.rEdges[j.1]'j.2).2, hlt.2⟩ hyB), hyB, he, ?_⟩⟩
      · rcases hj with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inl h1
        · exact Or.inr h2
      · rcases hj with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Or.inr h2
        · exact Or.inl h1
  constructor
  · rintro ⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩
    have h1 := hb1.mp hc1
    have h2 := hb2.mp hc2
    have h3 := hb3.mp hc3
    have h4 := (hb4_of_disj h2).mp hc4
    exact ⟨h1, h2, h3, fun j => (h4 j).1, fun j => (h4 j).2⟩
  · rintro ⟨h1, h2, h3, h4a, h4b⟩
    exact ⟨⟨⟨hb1.mpr h1, hb2.mpr h2⟩, hb3.mpr h3⟩,
      (hb4_of_disj h2).mpr fun j => ⟨h4a j, h4b j⟩⟩

/-- Existence of an MSO₂ satisfying assignment for `rowModelFormula a d' spec` on
`labelledInduced J U S` is equivalent to `HasModelOn J U` of `spec.rocToConcreteRow.toRow`. -/
theorem exists_sat_rowModelFormula_iff {J : Graph} (hJ : J.IsValid)
    {U : Finset ℕ} (hU : U ⊆ Finset.range J.n)
    {S : List ℕ} (hSnd : S.Nodup) (hSU : S.toFinset ⊆ U)
    {a d' : ℕ} (hSlen : S.length = a) (spec : RowSpec a d') :
    let hV : spec.rocToConcreteRow.IsValid S.length := hSlen.symm ▸ spec.rocToConcreteRow_isValid
    (∃ A : Mso.Assignment spec.rN spec.rEdges.length,
      (rowModelFormula a d' spec).Satisfies (labelledInduced J U S) A) ↔
      (spec.rocToConcreteRow.toRow S hSnd hV).HasModelOn J U := by
  intro hV
  let R := spec.rocToConcreteRow.toRow S hSnd hV
  let R' := R.map (inducedNewId U) (inducedNewId_injOn hU hSU)
  have hfol : R'.HasModel (inducedSubgraph J U) ↔ R.HasModelOn J U := by
    have h1 := folioVia_inducedSubgraph_eq_folioOn hJ hU hSU d'
    have hdet : R.detail ≤ d' := by
      rw [ConcreteRow.toRow_detail]; exact spec.rocToConcreteRow_detail_le
    have h3 : (⟦R⟧ : RowClass S.toFinset) ∈ folioVia (inducedSubgraph J U) S.toFinset
        (inducedNewId U) (inducedNewId_injOn hU hSU) d' ↔
        (⟦R⟧ : RowClass S.toFinset) ∈ folioOn J U S.toFinset d' := by rw [h1]
    change (R.detail ≤ d' ∧ R'.HasModel (inducedSubgraph J U)) ↔ (R.detail ≤ d' ∧ R.HasModelOn J U) at h3
    simpa [hdet] using h3
  rw [← hfol]
  constructor
  · rintro ⟨A, hsat⟩
    obtain ⟨hA, hconn, hdisj, hlab, hjoin⟩ :=
      (rowModelFormula_satisfies_iff hJ hU hSnd hSU hSlen spec A).mp hsat
    refine ⟨{
      branch := A.vSets
      branch_subset := fun u v hv => Finset.mem_range.mp (hA.1 u hv)
      branch_connected := hconn
      branch_disjoint := hdisj
      branch_inter_names := hlab
      has_join := fun u v huv => by
        obtain ⟨hne, e, he, hj⟩ := huv
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
        obtain ⟨⟨eid, heid⟩, hall⟩ := hjoin ⟨idx, hidx⟩
        obtain ⟨helt, x, hx, y, hy, hjo⟩ := hall eid heid
        have hlt := spec.rEdges_lt (spec.rEdges[idx]'hidx) (List.getElem_mem hidx)
        rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hu1 : (⟨(spec.rEdges[idx]'hidx).1, lt_trans hlt.1 hlt.2⟩ : Fin spec.rN) = u := Fin.ext h1
          have hv2 : (⟨(spec.rEdges[idx]'hidx).2, hlt.2⟩ : Fin spec.rN) = v := Fin.ext h2
          exact ⟨⟨eid, helt⟩, x, hu1 ▸ hx, y, hv2 ▸ hy, hjo⟩
        · have hu2 : (⟨(spec.rEdges[idx]'hidx).2, hlt.2⟩ : Fin spec.rN) = u := Fin.ext h2
          have hv1 : (⟨(spec.rEdges[idx]'hidx).1, lt_trans hlt.1 hlt.2⟩ : Fin spec.rN) = v := Fin.ext h1
          exact ⟨⟨eid, helt⟩, y, hu2 ▸ hy, x, hv1 ▸ hx, Or.symm hjo⟩ }⟩
  · rintro ⟨M⟩
    have hex_e : ∀ j : Fin spec.rEdges.length, ∃ eid : Fin (inducedSubgraph J U).m,
        let e := spec.rEdges[j.1]'j.2
        let hlt := spec.rEdges_lt e (List.getElem_mem j.2)
        ∃ x ∈ M.branch ⟨e.1, lt_trans hlt.1 hlt.2⟩,
        ∃ y ∈ M.branch ⟨e.2, hlt.2⟩,
          Joins ((inducedSubgraph J U).edge eid) x y := by
      intro j
      have hmem := List.getElem_mem j.2
      have hlt := spec.rEdges_lt _ hmem
      have hadj : R'.graph.Adj ⟨(spec.rEdges[j.1]'j.2).1, lt_trans hlt.1 hlt.2⟩
          ⟨(spec.rEdges[j.1]'j.2).2, hlt.2⟩ := by
        have hne : (spec.rEdges[j.1]'j.2).1 ≠ (spec.rEdges[j.1]'j.2).2 := by wr_omega
        exact ⟨hne, spec.rEdges[j.1]'j.2, hmem, Or.inl ⟨rfl, rfl⟩⟩
      exact M.has_join _ _ hadj
    choose fE hfE using hex_e
    let A : Mso.Assignment spec.rN spec.rEdges.length :=
      { vSets := M.branch
        eSets := fun j => {(fE j).1} }
    refine ⟨A, (rowModelFormula_satisfies_iff hJ hU hSnd hSU hSlen spec A).mpr ?_⟩
    refine ⟨⟨fun u v hv => Finset.mem_range.mpr (M.branch_subset u v hv),
      fun j e he => Finset.mem_range.mpr (by rw [Finset.mem_singleton.mp he]; exact (fE j).2)⟩,
      M.branch_connected, M.branch_disjoint, M.branch_inter_names, fun j => ?_⟩
    refine ⟨Finset.singleton_nonempty _, fun eid heid => ?_⟩
    rw [Finset.mem_singleton] at heid; subst heid
    obtain ⟨x, hx, y, hy, hjo⟩ := hfE j
    exact ⟨(fE j).2, x, hx, y, hy, hjo⟩

/-- Lifting BFS branch trees and joining edge IDs from `inducedSubgraph J U` back to `J` via
`origV` and `origE` produces a valid `RowWitness` of `spec.rocToConcreteRow` on `(J, S)`. -/
theorem rowWitness_of_mso_bfs {J : Graph} (hJ : J.IsValid)
    {U : Finset ℕ} (hU : U ⊆ Finset.range J.n)
    {S : List ℕ} (hSnd : S.Nodup) (hSU : S.toFinset ⊆ U)
    {a d' : ℕ} (hSlen : S.length = a) (spec : RowSpec a d')
    {A : Mso.Assignment spec.rN spec.rEdges.length}
    (hsat : (rowModelFormula a d' spec).Satisfies (labelledInduced J U S) A)
    {Qs Ts : List (List ℕ)} {jIds : List ℕ}
    (hQlen : Qs.length = spec.rN) (hTlen : Ts.length = spec.rN)
    (hjlen : jIds.length = spec.rEdges.length)
    (hQT : ∀ u : Fin spec.rN,
      (Qs.getD u.1 []).Nodup ∧ (Qs.getD u.1 []).toFinset = A.vSets u ∧
      IsBranchTree (inducedSubgraph J U) (A.vSets u) (Ts.getD u.1 []))
    (hjMem : ∀ j : Fin spec.rEdges.length, jIds.getD j.1 0 ∈ A.eSets j) :
    let origV := inducedOrigV J U
    let origE := Wram.subOrigE J (fun e => decide (e.1 ∈ U ∧ e.2 ∈ U))
    let W : RowWitness :=
      { branches := Qs.map (List.map fun v => origV.getD v 0)
        branchTrees := Ts.map (List.map fun e => origE.getD e 0)
        joinEdges := jIds.map fun e => origE.getD e 0 }
    W.IsValid J S spec.rocToConcreteRow := by
  intro origV origE W
  obtain ⟨hA, _, hdisj, hlab, hjoin⟩ :=
    (rowModelFormula_satisfies_iff hJ hU hSnd hSU hSlen spec A).mp hsat
  have hQP : ∀ e : ℕ × ℕ, decide (e.1 ∈ U ∧ e.2 ∈ U) = true →
      decide (e.1 ∈ U) = true ∧ decide (e.2 ∈ U) = true := fun _ h => by
    simp only [decide_eq_true_eq] at h ⊢; exact h
  have horigV_inj : ∀ x y, x < (inducedSubgraph J U).n → y < (inducedSubgraph J U).n →
      origV.getD x 0 = origV.getD y 0 → x = y := fun x y hx hy hEq => by
    have h1 := inducedNewId_origV_getD (G := J) (U := U) hx
    have h2 := inducedNewId_origV_getD (G := J) (U := U) hy
    rw [← h1, ← h2, hEq]
  have horigE_inj : ∀ e1 e2, e1 < (inducedSubgraph J U).m → e2 < (inducedSubgraph J U).m →
      origE.getD e1 0 = origE.getD e2 0 → e1 = e2 := fun e1 e2 h1 h2 hEq => by
    have hlen : origE.length = (inducedSubgraph J U).m := (Wram.subGraph_m J _ _).symm
    have hnd : origE.Nodup := Wram.subOrigE_nodup J _
    rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at hEq
    exact (List.Nodup.getElem_inj_iff hnd).mp hEq
  have hWbr_get : ∀ u (hu : u < spec.rN),
      W.branches.getD u [] = (Qs.getD u []).map fun v => origV.getD v 0 := fun u hu => by
    simp only [W]
    rw [List.getD_eq_getElem _ _ (by simp [hQlen, hu]), List.getElem_map,
      List.getD_eq_getElem _ _ (by wr_omega)]
  have hWtr_get : ∀ u (hu : u < spec.rN),
      W.branchTrees.getD u [] = (Ts.getD u []).map fun e => origE.getD e 0 := fun u hu => by
    simp only [W]
    rw [List.getD_eq_getElem _ _ (by simp [hTlen, hu]), List.getElem_map,
      List.getD_eq_getElem _ _ (by wr_omega)]
  have hB_img : ∀ (u : Fin spec.rN),
      (W.branches.getD u.1 []).toFinset = (A.vSets u).image (fun v => origV.getD v 0) := fun u => by
    rw [hWbr_get u.1 u.2]
    ext x
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, ← (hQT u).2.1]
  refine ⟨by simp [W, hQlen, RowSpec.rocToConcreteRow], by simp [W, hTlen, RowSpec.rocToConcreteRow],
    by simp [W, hjlen, RowSpec.rocToConcreteRow, Graph.m], ?_, ?_, ?_⟩
  · intro u hu
    let uF : Fin spec.rN := ⟨u, hu⟩
    obtain ⟨hQnd, hQfin, hBT⟩ := hQT uF
    have hBsub : ∀ v ∈ A.vSets uF, v < (inducedSubgraph J U).n := fun v hv =>
      Finset.mem_range.mp (hA.1 uF hv)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hWbr_get u hu]
      exact hQnd.map_on fun x hx y hy hEq =>
        horigV_inj x y (hBsub x (hQfin ▸ List.mem_toFinset.mpr hx))
          (hBsub y (hQfin ▸ List.mem_toFinset.mpr hy)) hEq
    · intro v hv
      rw [hB_img uF, Finset.mem_image] at hv
      rcases hv with ⟨i, hi, rfl⟩
      exact (inducedOrigV_getD_mem (hBsub i hi)).1
    · rw [hB_img uF]
      ext x
      simp only [Finset.mem_inter, Finset.mem_image, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨⟨i, hi, rfl⟩, hxS⟩
        have hxU : origV.getD i 0 ∈ U := hSU (List.mem_toFinset.mpr hxS)
        have hnew_mem : i ∈ A.vSets uF ∩ S.toFinset.image (inducedNewId U) :=
          Finset.mem_inter.mpr ⟨hi, Finset.mem_image.mpr
            ⟨origV.getD i 0, List.mem_toFinset.mpr hxS, inducedNewId_origV_getD (hBsub i hi)⟩⟩
        rw [hlab uF] at hnew_mem
        simp only [Row.map, ConcreteRow.toRow, Finset.mem_image, List.mem_toFinset, List.mem_map] at hnew_mem
        rcases hnew_mem with ⟨y, ⟨idx, hidx, rfl⟩, hEq⟩
        have hidx_lt : idx < S.length := by
          have := (spec.rocToConcreteRow_isValid.2.2.1 u hu).2 idx hidx; wr_omega
        have hyS : S.getD idx 0 ∈ S := by rw [List.getD_eq_getElem _ _ hidx_lt]; exact List.getElem_mem hidx_lt
        have hyEq : S.getD idx 0 = origV.getD i 0 :=
          inducedNewId_injOn hU hSU (List.mem_toFinset.mpr hyS) (List.mem_toFinset.mpr hxS)
            (hEq.trans (inducedNewId_origV_getD (hBsub i hi)).symm)
        exact ⟨idx, hidx, hyEq⟩
      · rintro ⟨idx, hidx, rfl⟩
        have hidx_lt : idx < S.length := by
          have := (spec.rocToConcreteRow_isValid.2.2.1 u hu).2 idx hidx; wr_omega
        have hxS : S.getD idx 0 ∈ S := by rw [List.getD_eq_getElem _ _ hidx_lt]; exact List.getElem_mem hidx_lt
        have hxU : S.getD idx 0 ∈ U := hSU (List.mem_toFinset.mpr hxS)
        have hxG : S.getD idx 0 < J.n := Finset.mem_range.mp (hU hxU)
        have hnew_mem : inducedNewId U (S.getD idx 0) ∈ A.vSets uF ∩ S.toFinset.image (inducedNewId U) := by
          rw [hlab uF]
          simp only [Row.map, ConcreteRow.toRow, Finset.mem_image, List.mem_toFinset, List.mem_map]
          exact ⟨S.getD idx 0, ⟨idx, hidx, rfl⟩, rfl⟩
        exact ⟨⟨inducedNewId U (S.getD idx 0), (Finset.mem_inter.mp hnew_mem).1,
          inducedOrigV_getD_newId hxG hxU⟩, hxS⟩
    · rw [hWtr_get u hu]
      exact hBT.2.2.1.map_on fun e1 h1 e2 h2 hEq =>
        horigE_inj e1 e2 (hBT.2.2.2.2.1 e1 h1).1 (hBT.2.2.2.2.1 e2 h2).1 hEq
    · intro eid heid
      rw [hWtr_get u hu, List.mem_map] at heid
      rcases heid with ⟨e', he', rfl⟩
      obtain ⟨he'_lt, ha, hb, _⟩ := hBT.2.2.2.2.1 e' he'
      obtain ⟨hback_lt, hback_eq⟩ := Wram.subGraph_edge_back hJ hQP he'_lt
      change (origV.getD ((inducedSubgraph J U).edges.getD e' (0, 0)).1 0,
              origV.getD ((inducedSubgraph J U).edges.getD e' (0, 0)).2 0) =
        J.edges.getD (origE.getD e' 0) (0, 0) at hback_eq
      have hedge_get : (inducedSubgraph J U).edges.getD e' (0, 0) =
          (inducedSubgraph J U).edge ⟨e', he'_lt⟩ := List.getD_eq_getElem _ _ he'_lt
      rw [hB_img uF]
      refine ⟨hback_lt, ?_, ?_⟩
      · rw [← hback_eq, hedge_get]; exact Finset.mem_image_of_mem _ ha
      · rw [← hback_eq, hedge_get]; exact Finset.mem_image_of_mem _ hb
    · -- Graph isomorphism between `(branchTreeGraph J T').induce B'` and `(branchTreeGraph G' T).induce B`
      rw [hB_img uF, hWtr_get u hu]
      let φ : ↥(A.vSets uF : Set ℕ) → ↥(((A.vSets uF).image (fun v => origV.getD v 0)) : Set ℕ) :=
        fun x => ⟨origV.getD x.1 0, Finset.mem_image_of_mem _ x.2⟩
      have hφ_bij : Function.Bijective φ := by
        refine ⟨fun x y hEq => Subtype.ext (horigV_inj x.1 y.1 (hBsub x.1 x.2) (hBsub y.1 y.2)
          (congrArg Subtype.val hEq)), fun y => ?_⟩
        obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp y.2
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
      let eqv := Equiv.ofBijective φ hφ_bij
      have hiso : ((branchTreeGraph (inducedSubgraph J U) (Ts.getD u [])).induce (A.vSets uF : Set ℕ)) ≃g
          ((branchTreeGraph J ((Ts.getD u []).map fun e => origE.getD e 0)).induce
            (((A.vSets uF).image (fun v => origV.getD v 0)) : Set ℕ)) :=
        { toEquiv := eqv
          map_rel_iff' := fun {x y} => by
            change (branchTreeGraph J ((Ts.getD u []).map fun e => origE.getD e 0)).Adj
                (origV.getD x.1 0) (origV.getD y.1 0) ↔
              (branchTreeGraph (inducedSubgraph J U) (Ts.getD u [])).Adj x.1 y.1
            constructor
            · rintro ⟨hne, eid, heid, _, hj⟩
              rw [List.mem_map] at heid
              rcases heid with ⟨e', he', rfl⟩
              obtain ⟨he'_lt, ha, hb, _⟩ := hBT.2.2.2.2.1 e' he'
              obtain ⟨_, hback_eq⟩ := Wram.subGraph_edge_back hJ hQP he'_lt
              change (origV.getD ((inducedSubgraph J U).edges.getD e' (0, 0)).1 0,
                      origV.getD ((inducedSubgraph J U).edges.getD e' (0, 0)).2 0) =
                J.edges.getD (origE.getD e' 0) (0, 0) at hback_eq
              have hge : (inducedSubgraph J U).edges.getD e' (0, 0) =
                  (inducedSubgraph J U).edge ⟨e', he'_lt⟩ := List.getD_eq_getElem _ _ he'_lt
              have hne' : x.1 ≠ y.1 := fun h => hne (by rw [h])
              refine ⟨hne', e', he', he'_lt, ?_⟩
              rw [← hback_eq] at hj
              have ha_lt : ((inducedSubgraph J U).edges.getD e' (0, 0)).1 < (inducedSubgraph J U).n :=
                hBsub _ (hge ▸ ha)
              have hb_lt : ((inducedSubgraph J U).edges.getD e' (0, 0)).2 < (inducedSubgraph J U).n :=
                hBsub _ (hge ▸ hb)
              rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨horigV_inj _ _ ha_lt (hBsub x.1 x.2) h1,
                  horigV_inj _ _ hb_lt (hBsub y.1 y.2) h2⟩
              · exact Or.inr ⟨horigV_inj _ _ ha_lt (hBsub y.1 y.2) h1,
                  horigV_inj _ _ hb_lt (hBsub x.1 x.2) h2⟩
            · rintro ⟨hne, e', he', he'_lt, hj⟩
              obtain ⟨hback_lt, hback_eq⟩ := Wram.subGraph_edge_back hJ hQP he'_lt
              change (origV.getD ((inducedSubgraph J U).edges.getD e' (0, 0)).1 0,
                      origV.getD ((inducedSubgraph J U).edges.getD e' (0, 0)).2 0) =
                J.edges.getD (origE.getD e' 0) (0, 0) at hback_eq
              refine ⟨fun h => hne (horigV_inj x.1 y.1 (hBsub x.1 x.2) (hBsub y.1 y.2) h),
                origE.getD e' 0, List.mem_map_of_mem he', hback_lt, ?_⟩
              rw [← hback_eq]
              rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
              · exact Or.inr ⟨by rw [h1], by rw [h2]⟩ }
      have htree_src : ((branchTreeGraph (inducedSubgraph J U) (Ts.getD u [])).induce (A.vSets uF : Set ℕ)).IsTree := by
        classical
        have hconn : ((branchTreeGraph (inducedSubgraph J U) (Ts.getD u [])).induce (A.vSets uF : Set ℕ)).Connected := by
          exact hBT.2.2.2.2.2.mono (fun _ _ h => by
            obtain ⟨hne, eid, heid, helt, hj⟩ := h
            exact ⟨hne, eid, heid, helt, (List.getD_eq_getElem _ (0, 0) helt).symm ▸ hj⟩)
        have hcard_e : (((branchTreeGraph (inducedSubgraph J U) (Ts.getD u [])).induce
            (A.vSets uF : Set ℕ)).edgeFinset).card ≤ (Ts.getD u []).length := by
          let fEdge : ℕ → Sym2 ↥(A.vSets uF : Set ℕ) := fun e =>
            if h : e ∈ Ts.getD u [] then
              s(⟨((inducedSubgraph J U).edge ⟨e, (hBT.2.2.2.2.1 e h).1⟩).1, (hBT.2.2.2.2.1 e h).2.1⟩,
                ⟨((inducedSubgraph J U).edge ⟨e, (hBT.2.2.2.2.1 e h).1⟩).2, (hBT.2.2.2.2.1 e h).2.2.1⟩)
            else
              let x0 := Classical.choice hconn.nonempty
              s(x0, x0)
          have hsub : ((branchTreeGraph (inducedSubgraph J U) (Ts.getD u [])).induce
              (A.vSets uF : Set ℕ)).edgeFinset ⊆ (Ts.getD u []).toFinset.image fEdge := by
            intro s hs
            induction s using Sym2.ind with
            | _ a b =>
              have hadj : (branchTreeGraph (inducedSubgraph J U) (Ts.getD u [])).Adj a.1 b.1 :=
                SimpleGraph.mem_edgeFinset.mp hs
              obtain ⟨_, eid, heid, helt, hj⟩ := hadj
              rw [List.getD_eq_getElem _ (0, 0) helt] at hj
              refine Finset.mem_image.mpr ⟨eid, List.mem_toFinset.mpr heid, ?_⟩
              simp only [fEdge, heid, ↓reduceDIte]
              rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [Sym2.eq_iff]; left; exact ⟨Subtype.ext h1, Subtype.ext h2⟩
              · rw [Sym2.eq_iff]; right; exact ⟨Subtype.ext h1, Subtype.ext h2⟩
          calc _ ≤ ((Ts.getD u []).toFinset.image fEdge).card := Finset.card_le_card hsub
            _ ≤ (Ts.getD u []).toFinset.card := Finset.card_image_le
            _ = (Ts.getD u []).length := List.toFinset_card_of_nodup hBT.2.2.1
        rw [SimpleGraph.isTree_iff_connected_and_card]
        refine ⟨hconn, ?_⟩
        have hcard_e' : Nat.card ↥((branchTreeGraph (inducedSubgraph J U) (Ts.getD u [])).induce
            (A.vSets uF : Set ℕ)).edgeSet =
            ((branchTreeGraph (inducedSubgraph J U) (Ts.getD u [])).induce
              (A.vSets uF : Set ℕ)).edgeFinset.card := by
          rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; rfl
        have hBcard' : Nat.card ↥(A.vSets uF : Set ℕ) = (A.vSets uF).card := by
          rw [Nat.card_eq_fintype_card]; simp
        have hge := hconn.card_vert_le_card_edgeSet_add_one
        have hlenT : (Ts.getD u []).length + 1 = (A.vSets uF).card := hBT.2.2.2.1
        wr_omega
      exact hiso.isTree_iff.mp htree_src
  · intro u hu v hv huv
    rw [hB_img ⟨u, hu⟩, hB_img ⟨v, hv⟩, Finset.disjoint_left]
    intro x hxu hxv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxu
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hxv
    have hab : b = a := horigV_inj b a (Finset.mem_range.mp (hA.1 ⟨v, hv⟩ hb))
      (Finset.mem_range.mp (hA.1 ⟨u, hu⟩ ha)) hba
    exact Finset.disjoint_left.mp (hdisj ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Fin.val h))) ha (hab ▸ hb)
  · intro j
    have hj_lt : j.1 < spec.rEdges.length := j.2
    have hj_get : W.joinEdges.getD j.1 0 = origE.getD (jIds.getD j.1 0) 0 := by
      simp only [W]
      have h1 : j.1 < (jIds.map fun e => origE.getD e 0).length := by simp [hjlen, hj_lt]
      rw [List.getD_eq_getElem _ _ h1, List.getElem_map]
      congr 1
      exact (List.getD_eq_getElem jIds 0 (by wr_omega)).symm
    obtain ⟨helt, x, hx, y, hy, hjo⟩ := (hjoin j).2 (jIds.getD j.1 0) (hjMem j)
    obtain ⟨hback_lt, hback_eq⟩ := Wram.subGraph_edge_back hJ hQP helt
    have hje_lt : W.joinEdges.getD j.1 0 < J.m := by rw [hj_get]; exact hback_lt
    have hlt := spec.rEdges_lt (spec.rEdges[j.1]'j.2) (List.getElem_mem j.2)
    refine ⟨hje_lt, origV.getD x 0, ?_, origV.getD y 0, ?_, ?_⟩
    · change origV.getD x 0 ∈ (W.branches.getD (spec.rEdges[j.1]'j.2).1 []).toFinset
      rw [hB_img ⟨(spec.rEdges[j.1]'j.2).1, lt_trans hlt.1 hlt.2⟩]
      exact Finset.mem_image_of_mem _ hx
    · change origV.getD y 0 ∈ (W.branches.getD (spec.rEdges[j.1]'j.2).2 []).toFinset
      rw [hB_img ⟨(spec.rEdges[j.1]'j.2).2, hlt.2⟩]
      exact Finset.mem_image_of_mem _ hy
    · have hje : J.edge ⟨W.joinEdges.getD j.1 0, hje_lt⟩ =
          J.edges.getD (W.joinEdges.getD j.1 0) (0, 0) :=
        (List.getD_eq_getElem J.edges (0, 0) hje_lt).symm
      change (origV.getD ((inducedSubgraph J U).edges.getD (jIds.getD j.1 0) (0, 0)).1 0,
              origV.getD ((inducedSubgraph J U).edges.getD (jIds.getD j.1 0) (0, 0)).2 0) =
        J.edges.getD (origE.getD (jIds.getD j.1 0) 0) (0, 0) at hback_eq
      rw [hje, hj_get, ← hback_eq]
      have helt' : jIds.getD j.1 0 < (inducedSubgraph J U).m := helt
      have hge : (inducedSubgraph J U).edges.getD (jIds.getD j.1 0) (0, 0) =
          (labelledInduced J U S).graph.edge ⟨jIds.getD j.1 0, helt⟩ :=
        List.getD_eq_getElem (inducedSubgraph J U).edges (0, 0) helt'
      rw [hge]
      rcases hjo with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
      · exact Or.inr ⟨by rw [h1], by rw [h2]⟩

/-! ## Section 3: Flat query table (`rocQueryTable`) and `PartrecEval` list emitter -/

/-- Flat entry in `rocQueryTable (a, d')` for a single canonical `RowSpec a d'`:
`[rN, rE, phi.encode.length] ++ phi.encode ++ [cr.encode.length] ++ cr.encode`. -/
def rocQueryEntry (a d' : ℕ) (spec : RowSpec a d') : List ℕ :=
  let φ := rowModelFormula a d' spec
  let cr := spec.rocToConcreteRow
  [spec.rN, spec.rEdges.length, φ.encode.length] ++ φ.encode ++ [cr.encode.length] ++ cr.encode

/-- Complete flat query table for `(a, d')`:
`[(dedupCanonSpecs a d').length] ++ (dedupCanonSpecs a d').flatMap (rocQueryEntry a d')`. -/
def rocQueryTable (a d' : ℕ) : List ℕ :=
  (dedupCanonSpecs a d').length :: (dedupCanonSpecs a d').flatMap (rocQueryEntry a d')

/-! ### Primitive-recursive raw construction matching `rocQueryTable` -/

/-- Raw encoding of `msoAndList` body from a list of formula body encodings. -/
def rawAndListBody (bodies : List (List ℕ)) : List ℕ :=
  bodies.foldr (fun b acc => 9 :: (b ++ acc)) [8, 7]

/-- Raw encoding of `brNonemptyForm u` body. -/
def rawBrNonemptyBody (u : ℕ) : List ℕ := [10, 5, 0, u]

/-- Raw encoding of `brConnForm u` body. -/
def rawBrConnBody (u : ℕ) : List ℕ :=
  [8, 12, 8, 8, 9, 8, 8, 9, 9, 8, 10, 8, 8, 9, 8, 8, 5, 0, 0, 8, 5, 0, u + 1,
   10, 5, 0, 0, 10, 9, 5, 0, u + 1, 8, 5, 0, 0,
   8, 10, 10, 9, 5, 1, 0, 9, 9, 5, 0, u + 1, 8, 5, 0, 0,
   9, 8, 0, 1, 0, 11, 9, 2, 1, 0, 2, 0, 0]

/-- Raw encoding of `vDisjoint u v` body. -/
def rawVDisjointBody (u v : ℕ) : List ℕ := [8, 10, 8, 8, 9, 5, 0, u, 5, 0, v]

/-- Raw encoding of `brLabelForm u i pos` body. -/
def rawBrLabelBody (u i : ℕ) (pos : Bool) : List ℕ :=
  if pos then [8, 10, 8, 8, 9, 8, 8, 3, i + 1, 0, 8, 5, 0, u]
  else [8, 10, 8, 8, 9, 8, 8, 3, i + 1, 0, 8, 8, 5, 0, u]

/-- Raw encoding of `joinEdgeForm j u v` body. -/
def rawJoinEdgeBody (j u v : ℕ) : List ℕ :=
  [9, 11, 6, 0, j, 8, 11, 8, 8, 9, 8, 8, 6, 0, j,
   8, 9, 10, 9, 5, 0, u, 2, 0, 0, 10, 9, 5, 0, v, 2, 0, 0]

/-- Raw encoding of `(rowModelFormula a d' spec).encode` directly from `r : RawRow`. -/
def rawRowFormulaEncode (a : ℕ) (r : RawRow) : List ℕ :=
  let nV := r.1
  let labels := r.2.1
  let rEdges := r.2.2
  let nE := rEdges.length
  let c1 := (List.range nV).flatMap fun u => [rawBrNonemptyBody u, rawBrConnBody u]
  let c2 := (List.range nV).flatMap fun u =>
    ((List.range nV).filter fun v => decide (u < v)).map fun v => rawVDisjointBody u v
  let c3 := (List.range nV).flatMap fun u =>
    (List.range a).map fun i => rawBrLabelBody u i ((labels.getD u []).any (· == i))
  let c4 := (List.range nE).map fun j =>
    let e := rEdges.getD j (0, 0)
    rawJoinEdgeBody j e.1 e.2
  [a + 1, 1, 0, 0, nV, nE] ++ rawAndListBody (c1 ++ c2 ++ c3 ++ c4)

/-- Raw encoding of `ConcreteRow.encode` directly from `r : RawRow`. -/
def rawConcreteRowEncode (r : RawRow) : List ℕ :=
  [r.1, r.2.2.length] ++ r.2.2.flatMap (fun e => [e.1, e.2]) ++
    r.2.1.length :: r.2.1.flatMap (fun l => l.length :: l)

/-- Raw list of all canonical `RawRow`s matching `(allCanonicalRowSpecs a d').map RowSpec.toRaw`. -/
def allRawRows (a d' : ℕ) : List RawRow :=
  (List.range (a + d' + 1)).flatMap fun rN =>
    (allLists (rN + 1) a).flatMap fun assign =>
      let labels := (List.range rN).map fun u => (List.range a).filter fun i => assign.getD i rN == u
      if ((List.range rN).filter fun u => (labels.getD u []).isEmpty).length ≤ d' then
        (allSublists (allPairs rN)).map fun es => (rN, labels, es)
      else []

/-- Deduplicated raw rows matching `(dedupCanonSpecs a d').map RowSpec.toRaw`. -/
def dedupRawRows (a d' : ℕ) : List RawRow :=
  (allRawRows a d').foldl
    (fun acc r => if acc.any (fun t => rawRowIso t r) then acc else acc ++ [r]) []

/-- Raw flat query table matching `rocQueryTable a d'`. -/
def rawQueryTable (a d' : ℕ) : List ℕ :=
  (dedupRawRows a d').length :: (dedupRawRows a d').flatMap fun r =>
    let φe := rawRowFormulaEncode a r
    let cre := rawConcreteRowEncode r
    [r.1, r.2.2.length, φe.length] ++ φe ++ [cre.length] ++ cre

private lemma rawAndListBody_eq {lv le nV nE : ℕ} (fs : List (Mso.Formula lv le 0 0 nV nE)) :
    (msoAndList fs).encodeBody = rawAndListBody (fs.map Mso.Formula.encodeBody) := by
  induction fs with
  | nil => rfl
  | cons φ rest ih =>
    simp only [msoAndList, Mso.Formula.encodeBody, List.map_cons, rawAndListBody, List.foldr_cons]
    rw [ih]; rfl

private lemma map_finRange_eq {α : Type*} (n : ℕ) (f : Fin n → α) (g : ℕ → α)
    (h : ∀ i (hi : i < n), f ⟨i, hi⟩ = g i) :
    (List.finRange n).map f = (List.range n).map g := by
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  have hi : i < n := by simpa using hi1
  simp [h i hi]

private lemma flatMap_finRange_eq {α : Type*} (n : ℕ) (f : Fin n → List α) (g : ℕ → List α)
    (h : ∀ i (hi : i < n), f ⟨i, hi⟩ = g i) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  simp only [List.flatMap, map_finRange_eq n f g h]

private lemma rawRowFormulaEncode_eq (a d' : ℕ) (spec : RowSpec a d') :
    rawRowFormulaEncode a spec.toRaw = (rowModelFormula a d' spec).encode := by
  unfold rowModelFormula Mso.Formula.encode rawRowFormulaEncode
  rw [rawAndListBody_eq]
  apply congrArg ([a + 1, 1, 0, 0, spec.rN, spec.rEdges.length] ++ ·)
  apply congrArg rawAndListBody
  unfold rowModelConjuncts
  simp only [List.map_append]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_) ?_
  · rw [List.map_flatMap]
    exact (flatMap_finRange_eq spec.rN _ _ fun u hu => by
      simp only [List.map_cons, List.map_nil, brNonemptyForm, brConnForm, rawBrNonemptyBody,
        rawBrConnBody, Mso.Formula.allVS, Mso.Formula.imp, Mso.Formula.vSubset, Mso.Formula.allV,
        Mso.Formula.adj, Mso.Formula.or, Mso.Formula.encodeBody,
        List.cons_append, List.nil_append, Fin.val_zero, Fin.val_one, Fin.val_succ]).symm
  · rw [List.map_flatMap]
    symm
    refine flatMap_finRange_eq spec.rN _ _ fun u hu => ?_
    rw [List.map_map]
    have hfilt : ((List.finRange spec.rN).filter fun v => decide (u < v.1)).map
          (fun v => (Mso.Formula.vDisjoint (lv := a + 1) (le := 1) (nv := 0) (ne := 0)
            (nE := spec.rEdges.length) ⟨u, hu⟩ v).encodeBody) =
        ((List.range spec.rN).filter fun v => decide (u < v)).map (rawVDisjointBody u) := by
      have hfm : ∀ {β : Type} (l : List (Fin spec.rN)) (p : ℕ → Bool) (f : ℕ → β),
          (l.filter (fun v => p v.1)).map (fun v => f v.1) = ((l.map Fin.val).filter p).map f := by
        intro β l p f; induction l with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.filter_cons, List.map_cons]
          cases p x.1 <;> simp [ih]
      have hval : (List.finRange spec.rN).map Fin.val = List.range spec.rN :=
        (map_finRange_eq spec.rN Fin.val id fun _ _ => rfl).trans (List.map_id _)
      have hbody : (fun v : Fin spec.rN =>
          (Mso.Formula.vDisjoint (lv := a + 1) (le := 1) (nv := 0) (ne := 0)
            (nE := spec.rEdges.length) ⟨u, hu⟩ v).encodeBody) = fun v => rawVDisjointBody u v.1 := rfl
      rw [hbody, hfm _ (fun v => decide (u < v)) (rawVDisjointBody u), hval]
    exact hfilt
  · rw [List.map_flatMap]
    symm
    refine flatMap_finRange_eq spec.rN _ _ fun u hu => ?_
    rw [List.map_map]
    refine map_finRange_eq a _ _ fun i hi => ?_
    have hdec : (decide (i ∈ spec.rocToConcreteRow.labels.getD u [])) =
        ((spec.toRaw.2.1.getD u []).any (· == i)) := by
      apply Bool.eq_iff_iff.mpr
      simp [RowSpec.toRaw, List.any_eq_true, beq_iff_eq]
    simp only [Function.comp_def, brLabelForm, hdec, rawBrLabelBody]
    cases (spec.toRaw.2.1.getD u []).any (· == i) <;> rfl
  · rw [List.map_map]
    symm
    refine map_finRange_eq spec.rEdges.length _ _ fun j hj => ?_
    simp only [Function.comp_def, joinEdgeForm, Mso.Formula.allE, Mso.Formula.imp, Mso.Formula.or,
      Mso.Formula.encodeBody, rawJoinEdgeBody, RowSpec.toRaw, List.getD_eq_getElem _ _ hj,
      List.cons_append, List.nil_append, Fin.val_zero]

private lemma rawConcreteRowEncode_eq {a d' : ℕ} (spec : RowSpec a d') :
    rawConcreteRowEncode spec.toRaw = spec.rocToConcreteRow.encode := by
  simp only [rawConcreteRowEncode, ConcreteRow.encode, Graph.encode, encPairs, encLists,
    RowSpec.toRaw, RowSpec.rocToConcreteRow]
  rfl

private lemma allRawRows_eq (a d' : ℕ) :
    allRawRows a d' = (allCanonicalRowSpecs a d').map RowSpec.toRaw := by
  unfold allRawRows allCanonicalRowSpecs
  rw [List.map_flatMap]
  have hgo : ∀ (l : List ℕ) (hl : ∀ x ∈ l, x ≤ a + d'),
      (l.flatMap fun rN => (allLists (rN + 1) a).flatMap fun assign =>
        let labels := (List.range rN).map fun u => (List.range a).filter fun i => assign.getD i rN == u
        if ((List.range rN).filter fun u => (labels.getD u []).isEmpty).length ≤ d' then
          (allSublists (allPairs rN)).map fun es => (rN, labels, es)
        else []) =
      (l.attach.flatMap fun ⟨rN, hrN⟩ =>
        ((allLists (rN + 1) a).flatMap fun assign =>
          if hdet : ((List.range rN).filter fun u =>
              ((List.range a).filter fun i => assign.getD i rN == u).isEmpty).length ≤ d' then
            (allSublists (allPairs rN)).attach.map fun ⟨es, hes⟩ =>
              mkRowSpec a d' rN (hl rN hrN) assign es hdet (mem_allSublists_iff.mp hes)
          else []).map RowSpec.toRaw) := by
    intro l hl; induction l with
    | nil => simp
    | cons rN rest ih =>
      have hrN : rN ≤ a + d' := hl rN List.mem_cons_self
      simp only [List.flatMap_cons, List.attach_cons, List.flatMap_map]
      congr 1
      · rw [List.map_flatMap]
        apply List.flatMap_congr; intro assign _
        wr_set labels := (List.range rN).map fun u => (List.range a).filter fun i => assign.getD i rN == u
        have hfilt : ((List.range rN).filter fun u => (labels.getD u []).isEmpty) =
            (List.range rN).filter fun u => ((List.range a).filter fun i => assign.getD i rN == u).isEmpty := by
          apply List.filter_congr; intro u hu
          have hu' : u < rN := List.mem_range.mp hu
          rw [List.getD_eq_getElem _ _ (by simp [labels, hu']), List.getElem_map, List.getElem_range]
        rw [hfilt]
        split_ifs with hdet
        · rw [List.map_map]
          have hsub : ∀ (ls : List (List (ℕ × ℕ))) (hls : ∀ es ∈ ls, es.Sublist (allPairs rN)),
              ls.map (fun es => (rN, labels, es)) =
                ls.attach.map (fun ⟨es, hes⟩ => (mkRowSpec a d' rN hrN assign es hdet (hls es hes)).toRaw) := by
            intro ls hls; induction ls with
            | nil => simp
            | cons es rs ihrs =>
              simp only [List.map_cons, List.attach_cons, List.map_map, Function.comp_def]
              congr 1
              · simp only [RowSpec.toRaw, RowSpec.rocToConcreteRow, mkRowSpec]
                congr 1; congr 1
                rw [List.map_map]
                apply List.map_congr_left; intro u _
                simp only [Function.comp_def]
                split_ifs with hem
                · rw [List.isEmpty_iff.mp hem]
                  simp [List.filter_nil,
                    show ¬ (a + ((List.range u).filter _).length < a) by wr_omega]
                · symm
                  rw [List.filter_eq_self]
                  intro i hi; exact decide_eq_true (List.mem_range.mp (List.mem_filter.mp hi).1)
              · exact ihrs fun x hx => hls x (List.mem_cons_of_mem _ hx)
          exact hsub (allSublists (allPairs rN)) (fun _ h => mem_allSublists_iff.mp h)
        · simp
      · exact ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
  exact hgo (List.range (a + d' + 1)) (fun x hx => by have := List.mem_range.mp hx; wr_omega)

private lemma dedupRawRows_eq (a d' : ℕ) :
    dedupRawRows a d' = (dedupCanonSpecs a d').map RowSpec.toRaw := by
  unfold dedupRawRows dedupCanonSpecs
  rw [allRawRows_eq]
  have hgo : ∀ (L acc : List (RowSpec a d')),
      (L.map RowSpec.toRaw).foldl
        (fun a r => if a.any (fun t => rawRowIso t r) then a else a ++ [r])
        (acc.map RowSpec.toRaw) =
      (L.foldl (fun a s => if a.any (fun t => rawRowIso t.toRaw s.toRaw) then a else a ++ [s]) acc).map
        RowSpec.toRaw := by
    intro L; induction L with
    | nil => intro _; simp
    | cons s rest ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons, List.any_map]
      by_cases h : acc.any (fun t => rawRowIso t.toRaw s.toRaw) = true
      · simp only [Function.comp_def, h, ↓reduceIte]; exact ih acc
      · simp only [Function.comp_def, h]
        rw [← List.map_singleton, ← List.map_append]; exact ih (acc ++ [s])
  simpa using hgo (allCanonicalRowSpecs a d') []

theorem rawQueryTable_eq (a d' : ℕ) : rawQueryTable a d' = rocQueryTable a d' := by
  unfold rawQueryTable rocQueryTable
  rw [dedupRawRows_eq, List.length_map, List.flatMap_map]
  congr 1
  apply List.flatMap_congr; intro spec _
  unfold rocQueryEntry
  rw [rawRowFormulaEncode_eq a d' spec, rawConcreteRowEncode_eq spec]
  rfl

/-! ### Primrec / Computable proof for `rawQueryTable` -/

private theorem primrec_beq {α : Type*} [Primcodable α] [DecidableEq α] [BEq α] [LawfulBEq α] :
    Primrec₂ (fun a b : α => (a == b : Bool)) :=
  (Primrec.ite Primrec.eq (Primrec.const true) (Primrec.const false)).of_eq fun ⟨a, b⟩ => by
    by_cases h : a = b <;> simp [h]

private theorem primrec_list_filter {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {g : α → β → Bool} (hf : Primrec f) (hg : Primrec fun p : α × β => g p.1 p.2) :
    Primrec fun a => (f a).filter (g a) := by
  have heq : (fun a => (f a).filter (g a)) =
      fun a => (f a).foldr (fun b acc => if g a b = true then b :: acc else acc) [] := by
    funext a; induction (f a) with
    | nil => rfl
    | cons x xs ih => simp [List.filter_cons, ih]
  rw [heq]
  have hstep : Primrec fun q : α × β × List β =>
      if g q.1 q.2.1 = true then q.2.1 :: q.2.2 else q.2.2 :=
    Primrec.ite
      (Primrec.eq.comp (hg.comp (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd))) (Primrec.const true))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr hf (Primrec.const []) hstep.to₂

private theorem primrec_allLists : Primrec₂ allLists := by
  have hstep : Primrec fun q : (ℕ × ℕ) × (ℕ × List (List ℕ)) =>
      (List.range q.1.1).flatMap fun a => q.2.2.map (a :: ·) := by
    refine Primrec.list_flatMap (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) ?_
    exact Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have h : Primrec fun p : ℕ × ℕ => Nat.rec (motive := fun _ => List (List ℕ))
      [[]] (fun _ ih => (List.range p.1).flatMap fun a => ih.map (a :: ·)) p.2 :=
    Primrec.nat_rec' Primrec.snd (Primrec.const [[]]) hstep.to₂
  have heq : (fun p : ℕ × ℕ => allLists p.1 p.2) =
      fun p => Nat.rec (motive := fun _ => List (List ℕ))
        [[]] (fun _ ih => (List.range p.1).flatMap fun a => ih.map (a :: ·)) p.2 := by
    funext ⟨b, n⟩; induction n with
    | zero => rfl
    | succ n ih => simp only [allLists, ih]
  rw [Primrec₂, heq]; exact h

private theorem primrec_map {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → β → σ} (hf : Primrec f) (hg : Primrec fun p : α × β => g p.1 p.2) :
    Primrec fun a => (f a).map (g a) :=
  Primrec.list_map hf hg.to₂

private theorem primrec_flatMap {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → β → List σ} (hf : Primrec f) (hg : Primrec fun p : α × β => g p.1 p.2) :
    Primrec fun a => (f a).flatMap (g a) :=
  Primrec.list_flatMap hf hg.to₂

private theorem primrec_allSublists {α : Type} [Primcodable α] : Primrec (@allSublists α) := by
  have hstep : Primrec fun q : List α × (α × List α × List (List α)) =>
      q.2.2.2 ++ q.2.2.2.map (q.2.1 :: ·) :=
    Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      (primrec_map (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd))
  exact (Primrec.list_rec Primrec.id (Primrec.const [[]]) hstep.to₂).of_eq fun l => by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      have ih' : List.rec (motive := fun _ => List (List α)) [[]]
          (fun b _ IH => IH ++ IH.map (b :: ·)) xs = allSublists xs := ih
      change List.rec (motive := fun _ => List (List α)) [[]]
          (fun b _ IH => IH ++ IH.map (b :: ·)) xs ++
        (List.rec (motive := fun _ => List (List α)) [[]]
          (fun b _ IH => IH ++ IH.map (b :: ·)) xs).map (x :: ·) =
        allSublists xs ++ (allSublists xs).map (x :: ·)
      rw [ih']

private theorem primrec_allPairs : Primrec allPairs := by
  have heq : allPairs = fun n => (List.range n).flatMap fun u =>
      ((List.range n).filter fun v => decide (u < v)).map fun v => (u, v) := by
    funext n
    unfold allPairs completeGraph
    apply List.flatMap_congr; intro u _
    induction List.range n with
    | nil => simp
    | cons v vs ih =>
      simp only [List.filterMap_cons, List.filter_cons]
      by_cases h : u < v
      · simp [h, ih]
      · simp [h, ih]
  rw [heq]
  have hlt_bool : Primrec₂ (fun a b : ℕ => decide (a < b)) :=
    (Primrec.ite Primrec.nat_lt (Primrec.const true) (Primrec.const false)).of_eq fun ⟨a, b⟩ => by
      by_cases h : a < b <;> simp [h]
  refine Primrec.list_flatMap Primrec.list_range ?_
  refine Primrec.list_map
    (primrec_list_filter (Primrec.list_range.comp Primrec.fst)
      (hlt_bool.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
    (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)

private theorem primrec_list_any {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {g : α → β → Bool} (hf : Primrec f) (hg : Primrec fun p : α × β => g p.1 p.2) :
    Primrec fun a => (f a).any (g a) := by
  have heq : (fun a => (f a).any (g a)) =
      fun a => (f a).foldl (fun acc b => acc || g a b) false := by
    funext a
    have hgo : ∀ (l : List β) (init : Bool),
        l.foldl (fun acc b => acc || g a b) init = (init || l.any (g a)) := by
      intro l; induction l with
      | nil => intro init; simp
      | cons x xs ih => intro init; simp [ih, Bool.or_assoc]
    simpa using (hgo (f a) false).symm
  rw [heq]
  have hstep : Primrec fun q : α × Bool × β => q.2.1 || g q.1 q.2.2 :=
    Primrec.or.comp (Primrec.fst.comp Primrec.snd)
      (hg.comp (Primrec.pair Primrec.fst (Primrec.snd.comp Primrec.snd)))
  exact Primrec.list_foldl hf (Primrec.const false) hstep.to₂

private theorem primrec_list_all {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {g : α → β → Bool} (hf : Primrec f) (hg : Primrec fun p : α × β => g p.1 p.2) :
    Primrec fun a => (f a).all (g a) := by
  have heq : (fun a => (f a).all (g a)) =
      fun a => (f a).foldl (fun acc b => acc && g a b) true := by
    funext a
    have hgo : ∀ (l : List β) (init : Bool),
        l.foldl (fun acc b => acc && g a b) init = (init && l.all (g a)) := by
      intro l; induction l with
      | nil => intro init; simp
      | cons x xs ih => intro init; simp [ih, Bool.and_assoc]
    simpa using (hgo (f a) true).symm
  rw [heq]
  have hstep : Primrec fun q : α × Bool × β => q.2.1 && g q.1 q.2.2 :=
    Primrec.and.comp (Primrec.fst.comp Primrec.snd)
      (hg.comp (Primrec.pair Primrec.fst (Primrec.snd.comp Primrec.snd)))
  exact Primrec.list_foldl hf (Primrec.const true) hstep.to₂

private theorem primrec_rawRowIso : Primrec₂ rawRowIso := by
  have hbeq : Primrec₂ (fun a b : ℕ => (a == b : Bool)) := primrec_beq
  have hbEq : Primrec₂ (fun a b : Bool => (a == b : Bool)) := primrec_beq
  have hgetN : Primrec₂ (fun (l : List ℕ) (i : ℕ) => l.getD i 0) := Primrec.list_getD 0
  have hgetLL : Primrec₂ (fun (l : List (List ℕ)) (i : ℕ) => l.getD i []) := Primrec.list_getD []
  have hperm : Primrec₂ isPermList := by
    unfold isPermList
    exact primrec_list_all (Primrec.list_range.comp Primrec.fst)
      (primrec_list_any (Primrec.snd.comp Primrec.fst)
        (hbeq.comp Primrec.snd (Primrec.snd.comp Primrec.fst)))
  have hsetEq : Primrec₂ listSetEqBool := by
    unfold listSetEqBool
    refine Primrec.and.comp ?_ ?_
    · exact primrec_list_all Primrec.fst
        (primrec_list_any (Primrec.snd.comp Primrec.fst)
          (hbeq.comp Primrec.snd (Primrec.snd.comp Primrec.fst)))
    · exact primrec_list_all Primrec.snd
        (primrec_list_any (Primrec.fst.comp Primrec.fst)
          (hbeq.comp Primrec.snd (Primrec.snd.comp Primrec.fst)))
  have hmin : Primrec₂ (min : ℕ → ℕ → ℕ) :=
    Primrec.ite Primrec.nat_le Primrec.fst Primrec.snd
  have hmax : Primrec₂ (max : ℕ → ℕ → ℕ) :=
    Primrec.ite Primrec.nat_le Primrec.snd Primrec.fst
  have hedge : Primrec fun p : List (ℕ × ℕ) × ℕ × ℕ => hasEdgeBool p.1 p.2.1 p.2.2 := by
    unfold hasEdgeBool
    have hlo : Primrec fun q : (List (ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ => min q.1.2.1 q.1.2.2 :=
      hmin.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    have hhi : Primrec fun q : (List (ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ => max q.1.2.1 q.1.2.2 :=
      hmax.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    exact primrec_list_any Primrec.fst
      (Primrec.and.comp (hbeq.comp (Primrec.fst.comp Primrec.snd) hlo)
        (hbeq.comp (Primrec.snd.comp Primrec.snd) hhi))
  have hisoBy : Primrec fun p : (RawRow × RawRow) × List ℕ => isRawRowIsoBy p.1.1 p.1.2 p.2 := by
    have pN : Primrec fun p : (RawRow × RawRow) × List ℕ => p.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have pL1 : Primrec fun p : (RawRow × RawRow) × List ℕ => p.1.1.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    have pL2 : Primrec fun p : (RawRow × RawRow) × List ℕ => p.1.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    have pE1 : Primrec fun p : (RawRow × RawRow) × List ℕ => p.1.1.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    have pE2 : Primrec fun p : (RawRow × RawRow) × List ℕ => p.1.2.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    have pPi : Primrec fun p : (RawRow × RawRow) × List ℕ => p.2 := Primrec.snd
    have hpart1 : Primrec fun p : (RawRow × RawRow) × List ℕ => isPermList p.1.1.1 p.2 :=
      hperm.comp pN pPi
    have hpart2 : Primrec fun p : (RawRow × RawRow) × List ℕ =>
        (List.range p.1.1.1).all fun u =>
          listSetEqBool (p.1.1.2.1.getD u []) (p.1.2.2.1.getD (p.2.getD u 0) []) :=
      primrec_list_all (Primrec.list_range.comp pN)
        (hsetEq.comp
          (hgetLL.comp (pL1.comp Primrec.fst) Primrec.snd)
          (hgetLL.comp (pL2.comp Primrec.fst) (hgetN.comp (pPi.comp Primrec.fst) Primrec.snd)))
    have hpart3_aux : Primrec fun t : ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List ℕ =>
        (List.range t.1).all fun u =>
          (List.range t.1).all fun v =>
            hasEdgeBool t.2.1 u v == hasEdgeBool t.2.2.1 (t.2.2.2.getD u 0) (t.2.2.2.getD v 0) := by
      have tN : Primrec fun t : ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List ℕ => t.1 := Primrec.fst
      have tE1 : Primrec fun t : ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List ℕ => t.2.1 :=
        Primrec.fst.comp Primrec.snd
      have tE2 : Primrec fun t : ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List ℕ => t.2.2.1 :=
        Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
      have tPi : Primrec fun t : ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List ℕ => t.2.2.2 :=
        Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
      have hinner_v : Primrec fun q : ((ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List ℕ) × ℕ) × ℕ =>
          hasEdgeBool q.1.1.2.1 q.1.2 q.2 ==
          hasEdgeBool q.1.1.2.2.1 (q.1.1.2.2.2.getD q.1.2 0) (q.1.1.2.2.2.getD q.2 0) := by
        have qT := Primrec.fst.comp (Primrec.fst : Primrec fun q : ((ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List ℕ) × ℕ) × ℕ => q.1)
        have qU := Primrec.snd.comp (Primrec.fst : Primrec fun q : ((ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List ℕ) × ℕ) × ℕ => q.1)
        have qV : Primrec fun q : ((ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List ℕ) × ℕ) × ℕ => q.2 := Primrec.snd
        exact hbEq.comp
          (hedge.comp (Primrec.pair (tE1.comp qT) (Primrec.pair qU qV)))
          (hedge.comp (Primrec.pair (tE2.comp qT)
            (Primrec.pair (hgetN.comp (tPi.comp qT) qU) (hgetN.comp (tPi.comp qT) qV))))
      exact primrec_list_all (Primrec.list_range.comp tN)
        (primrec_list_all (Primrec.list_range.comp (tN.comp Primrec.fst)) hinner_v)
    have hpart3 : Primrec fun p : (RawRow × RawRow) × List ℕ =>
        (List.range p.1.1.1).all fun u =>
          (List.range p.1.1.1).all fun v =>
            hasEdgeBool p.1.1.2.2 u v == hasEdgeBool p.1.2.2.2 (p.2.getD u 0) (p.2.getD v 0) :=
      hpart3_aux.comp (Primrec.pair pN (Primrec.pair pE1 (Primrec.pair pE2 pPi)))
    exact Primrec.of_eq (Primrec.and.comp (Primrec.and.comp hpart1 hpart2) hpart3) fun _ => rfl
  have hres : Primrec fun p : RawRow × RawRow =>
      (p.1.1 == p.2.1) && (allLists p.1.1 p.1.1).any (isRawRowIsoBy p.1 p.2) :=
    Primrec.and.comp
      (hbeq.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (primrec_list_any
        (primrec_allLists.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.fst))
        hisoBy)
  exact hres.of_eq fun _ => rfl

private theorem primrec_allRawRows : Primrec₂ allRawRows := by
  have hbeq : Primrec₂ (fun a b : ℕ => (a == b : Bool)) := primrec_beq
  have hgetLL : Primrec₂ (fun (l : List (List ℕ)) (i : ℕ) => l.getD i []) := Primrec.list_getD []
  have hlab_u : Primrec fun p : ((ℕ × ℕ) × ℕ × List ℕ) × ℕ =>
      (List.range p.1.1.1).filter fun i => p.1.2.2.getD i p.1.2.1 == p.2 := by
    have pA : Primrec fun p : ((ℕ × ℕ) × ℕ × List ℕ) × ℕ => p.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have pRN : Primrec fun p : ((ℕ × ℕ) × ℕ × List ℕ) × ℕ => p.1.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have pAsgn : Primrec fun p : ((ℕ × ℕ) × ℕ × List ℕ) × ℕ => p.1.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have pU : Primrec fun p : ((ℕ × ℕ) × ℕ × List ℕ) × ℕ => p.2 := Primrec.snd
    exact primrec_list_filter (Primrec.list_range.comp pA)
      (hbeq.comp
        (Primrec.option_getD.comp (Primrec.list_getElem?.comp (pAsgn.comp Primrec.fst) Primrec.snd)
          (pRN.comp Primrec.fst))
        (pU.comp Primrec.fst))
  have hlabels : Primrec fun p : (ℕ × ℕ) × ℕ × List ℕ =>
      (List.range p.2.1).map fun u => (List.range p.1.1).filter fun i => p.2.2.getD i p.2.1 == u :=
    primrec_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.snd)) hlab_u
  have hisEmpty : Primrec (@List.isEmpty ℕ) :=
    (Primrec.ite (Primrec.eq.comp Primrec.list_length (Primrec.const 0))
      (Primrec.const true) (Primrec.const false)).of_eq fun l => by cases l <;> simp
  have hemp_cnt : Primrec fun p : (ℕ × ℕ) × ℕ × List ℕ =>
      ((List.range p.2.1).filter fun u =>
        (((List.range p.2.1).map fun v => (List.range p.1.1).filter fun i => p.2.2.getD i p.2.1 == v).getD u []).isEmpty).length :=
    Primrec.list_length.comp (primrec_list_filter
      (Primrec.list_range.comp (Primrec.fst.comp Primrec.snd))
      (hisEmpty.comp (hgetLL.comp (hlabels.comp Primrec.fst) Primrec.snd)))
  have hre : Primrec fun p : ((ℕ × ℕ) × ℕ) × List ℕ => (p.1.1, p.1.2, p.2) :=
    Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have hinner : Primrec fun p : ((ℕ × ℕ) × ℕ) × List ℕ =>
      let labels := (List.range p.1.2).map fun u => (List.range p.1.1.1).filter fun i => p.2.getD i p.1.2 == u
      if ((List.range p.1.2).filter fun u => (labels.getD u []).isEmpty).length ≤ p.1.1.2 then
        (allSublists (allPairs p.1.2)).map fun es => (p.1.2, labels, es)
      else [] := by
    have hbranch : Primrec fun p : ((ℕ × ℕ) × ℕ) × List ℕ =>
        (allSublists (allPairs p.1.2)).map fun es =>
          (p.1.2, (List.range p.1.2).map fun u => (List.range p.1.1.1).filter fun i => p.2.getD i p.1.2 == u, es) :=
      primrec_map (primrec_allSublists.comp (primrec_allPairs.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.pair (hlabels.comp (hre.comp Primrec.fst)) Primrec.snd))
    exact (Primrec.ite (Primrec.nat_le.comp (hemp_cnt.comp hre) (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      hbranch (Primrec.const [])).of_eq fun _ => rfl
  have hmid : Primrec fun p : (ℕ × ℕ) × ℕ =>
      (allLists (p.2 + 1) p.1.1).flatMap fun assign =>
        let labels := (List.range p.2).map fun u => (List.range p.1.1).filter fun i => assign.getD i p.2 == u
        if ((List.range p.2).filter fun u => (labels.getD u []).isEmpty).length ≤ p.1.2 then
          (allSublists (allPairs p.2)).map fun es => (p.2, labels, es)
        else [] :=
    primrec_flatMap
      (primrec_allLists.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)) (Primrec.fst.comp Primrec.fst))
      hinner
  have hres : Primrec fun p : ℕ × ℕ =>
      (List.range (p.1 + p.2 + 1)).flatMap fun rN =>
        (allLists (rN + 1) p.1).flatMap fun assign =>
          let labels := (List.range rN).map fun u => (List.range p.1).filter fun i => assign.getD i rN == u
          if ((List.range rN).filter fun u => (labels.getD u []).isEmpty).length ≤ p.2 then
            (allSublists (allPairs rN)).map fun es => (rN, labels, es)
          else [] :=
    primrec_flatMap
      (Primrec.list_range.comp (Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd) (Primrec.const 1)))
      hmid
  exact hres.of_eq fun _ => rfl

private theorem primrec_dedupRawRows : Primrec₂ dedupRawRows := by
  unfold dedupRawRows
  have hstep : Primrec fun q : (ℕ × ℕ) × List RawRow × RawRow =>
      if q.2.1.any (fun t => rawRowIso t q.2.2) = true then q.2.1 else q.2.1 ++ [q.2.2] :=
    Primrec.ite
      (Primrec.eq.comp
        (primrec_list_any (Primrec.fst.comp Primrec.snd)
          (primrec_rawRowIso.comp Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
        (Primrec.const true))
      (Primrec.fst.comp Primrec.snd)
      (Primrec.list_concat.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_foldl primrec_allRawRows (Primrec.const []) hstep.to₂

private theorem primrec_rawRowFormulaEncode : Primrec₂ rawRowFormulaEncode := by
  have hcons {α : Type} [Primcodable α] (c : ℕ) {f : α → List ℕ} (hf : Primrec f) :
      Primrec fun a => c :: f a := Primrec.list_cons.comp (Primrec.const c) hf
  have hcons' {α : Type} [Primcodable α] {c : α → ℕ} {f : α → List ℕ} (hc : Primrec c) (hf : Primrec f) :
      Primrec fun a => c a :: f a := Primrec.list_cons.comp hc hf
  have hgetLL : Primrec₂ (fun (l : List (List ℕ)) (i : ℕ) => l.getD i []) := Primrec.list_getD []
  have hgetP : Primrec₂ (fun (l : List (ℕ × ℕ)) (i : ℕ) => l.getD i (0, 0)) := Primrec.list_getD (0, 0)
  have hrawAnd : Primrec rawAndListBody := by
    unfold rawAndListBody
    have hstep : Primrec fun q : List (List ℕ) × List ℕ × List ℕ => 9 :: (q.2.1 ++ q.2.2) :=
      Primrec.list_cons.comp (Primrec.const 9)
        (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
    exact Primrec.list_foldr Primrec.id (Primrec.const [8, 7]) hstep.to₂
  have hne : Primrec rawBrNonemptyBody := by
    unfold rawBrNonemptyBody
    exact hcons 10 (hcons 5 (hcons 0 (hcons' Primrec.id (Primrec.const []))))
  have hconn : Primrec rawBrConnBody := by
    unfold rawBrConnBody
    have htail : Primrec fun u : ℕ =>
        [u + 1, 10, 5, 0, 0, 10, 9, 5, 0, u + 1, 8, 5, 0, 0,
         8, 10, 10, 9, 5, 1, 0, 9, 9, 5, 0, u + 1, 8, 5, 0, 0,
         9, 8, 0, 1, 0, 11, 9, 2, 1, 0, 2, 0, 0] := by
      have hu1 : Primrec fun u : ℕ => u + 1 := Primrec.succ
      exact hcons' hu1 (hcons 10 (hcons 5 (hcons 0 (hcons 0 (hcons 10 (hcons 9 (hcons 5 (hcons 0
        (hcons' hu1 (hcons 8 (hcons 5 (hcons 0 (hcons 0 (hcons 8 (hcons 10 (hcons 10 (hcons 9
          (hcons 5 (hcons 1 (hcons 0 (hcons 9 (hcons 9 (hcons 5 (hcons 0
            (hcons' hu1 (Primrec.const [8, 5, 0, 0, 9, 8, 0, 1, 0, 11, 9, 2, 1, 0, 2, 0, 0]))))))))))))))))))))))))))
    exact Primrec.list_append.comp (Primrec.const [8, 12, 8, 8, 9, 8, 8, 9, 9, 8, 10, 8, 8, 9, 8, 8, 5, 0, 0, 8, 5, 0]) htail
  have hdisj : Primrec₂ rawVDisjointBody := by
    unfold rawVDisjointBody
    exact Primrec.list_append.comp (Primrec.const [8, 10, 8, 8, 9, 5, 0])
      (hcons' Primrec.fst (hcons 5 (hcons 0 (hcons' Primrec.snd (Primrec.const [])))))
  have hlab : Primrec fun p : (ℕ × ℕ) × Bool => rawBrLabelBody p.1.1 p.1.2 p.2 := by
    unfold rawBrLabelBody
    refine Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const true)) ?_ ?_
    · exact Primrec.list_append.comp (Primrec.const [8, 10, 8, 8, 9, 8, 8, 3])
        (hcons' (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
          (hcons 0 (hcons 8 (hcons 5 (hcons 0 (hcons' (Primrec.fst.comp Primrec.fst) (Primrec.const [])))))))
    · exact Primrec.list_append.comp (Primrec.const [8, 10, 8, 8, 9, 8, 8, 3])
        (hcons' (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
          (hcons 0 (hcons 8 (hcons 8 (hcons 5 (hcons 0 (hcons' (Primrec.fst.comp Primrec.fst) (Primrec.const []))))))))
  have hje : Primrec fun p : ℕ × ℕ × ℕ => rawJoinEdgeBody p.1 p.2.1 p.2.2 := by
    unfold rawJoinEdgeBody
    exact Primrec.list_append.comp (Primrec.const [9, 11, 6, 0])
      (hcons' Primrec.fst (Primrec.list_append.comp (Primrec.const [8, 11, 8, 8, 9, 8, 8, 6, 0])
        (hcons' Primrec.fst (Primrec.list_append.comp (Primrec.const [8, 9, 10, 9, 5, 0])
          (hcons' (Primrec.fst.comp Primrec.snd)
            (Primrec.list_append.comp (Primrec.const [2, 0, 0, 10, 9, 5, 0])
              (hcons' (Primrec.snd.comp Primrec.snd) (Primrec.const [2, 0, 0]))))))))
  have hbeq : Primrec₂ (fun a b : ℕ => (a == b : Bool)) := primrec_beq
  have hlt_bool : Primrec₂ (fun a b : ℕ => decide (a < b)) :=
    (Primrec.ite Primrec.nat_lt (Primrec.const true) (Primrec.const false)).of_eq fun ⟨a, b⟩ => by
      by_cases h : a < b <;> simp [h]
  have pA : Primrec fun p : ℕ × RawRow => p.1 := Primrec.fst
  have pRN : Primrec fun p : ℕ × RawRow => p.2.1 := Primrec.fst.comp Primrec.snd
  have pRL : Primrec fun p : ℕ × RawRow => p.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have pRE : Primrec fun p : ℕ × RawRow => p.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hc1 : Primrec fun p : ℕ × RawRow => (List.range p.2.1).flatMap fun u => [rawBrNonemptyBody u, rawBrConnBody u] :=
    primrec_flatMap (Primrec.list_range.comp pRN)
      (Primrec.list_cons.comp (hne.comp Primrec.snd) (Primrec.list_cons.comp (hconn.comp Primrec.snd) (Primrec.const [])))
  have hc2 : Primrec fun p : ℕ × RawRow =>
      (List.range p.2.1).flatMap fun u => ((List.range p.2.1).filter fun v => decide (u < v)).map fun v => rawVDisjointBody u v := by
    have hfilt : Primrec fun q : (ℕ × RawRow) × ℕ => (List.range q.1.2.1).filter fun v => decide (q.2 < v) :=
      primrec_list_filter (Primrec.list_range.comp (pRN.comp Primrec.fst))
        (hlt_bool.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
    exact primrec_flatMap (Primrec.list_range.comp pRN)
      (primrec_map hfilt (hdisj.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
  have hc3 : Primrec fun p : ℕ × RawRow =>
      (List.range p.2.1).flatMap fun u =>
        (List.range p.1).map fun i => rawBrLabelBody u i ((p.2.2.1.getD u []).any (· == i)) := by
    have hlabRow : Primrec fun t : ℕ × ℕ × List ℕ =>
        (List.range t.1).map fun i => rawBrLabelBody t.2.1 i (t.2.2.any (· == i)) := by
      have qU : Primrec fun q : (ℕ × ℕ × List ℕ) × ℕ => q.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
      have qL : Primrec fun q : (ℕ × ℕ × List ℕ) × ℕ => q.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
      have qI : Primrec fun q : (ℕ × ℕ × List ℕ) × ℕ => q.2 := Primrec.snd
      exact primrec_map (Primrec.list_range.comp Primrec.fst)
        (hlab.comp (Primrec.pair (Primrec.pair qU qI)
          (primrec_list_any qL (hbeq.comp Primrec.snd (qI.comp Primrec.fst)))))
    exact primrec_flatMap (Primrec.list_range.comp pRN)
      (hlabRow.comp (Primrec.pair (pA.comp Primrec.fst)
        (Primrec.pair Primrec.snd (hgetLL.comp (pRL.comp Primrec.fst) Primrec.snd))))
  have hc4 : Primrec fun p : ℕ × RawRow =>
      (List.range p.2.2.2.length).map fun j =>
        let e := p.2.2.2.getD j (0, 0); rawJoinEdgeBody j e.1 e.2 := by
    have he : Primrec fun q : (ℕ × RawRow) × ℕ => q.1.2.2.2.getD q.2 (0, 0) :=
      hgetP.comp (pRE.comp Primrec.fst) Primrec.snd
    exact primrec_map (Primrec.list_range.comp (Primrec.list_length.comp pRE))
      (hje.comp (Primrec.pair Primrec.snd (Primrec.pair (Primrec.fst.comp he) (Primrec.snd.comp he))))
  have hhdr : Primrec fun p : ℕ × RawRow => [p.1 + 1, 1, 0, 0, p.2.1, p.2.2.2.length] :=
    hcons' (Primrec.succ.comp pA)
      (hcons 1 (hcons 0 (hcons 0 (hcons' pRN (hcons' (Primrec.list_length.comp pRE) (Primrec.const []))))))
  have hres : Primrec fun p : ℕ × RawRow =>
      [p.1 + 1, 1, 0, 0, p.2.1, p.2.2.2.length] ++
      rawAndListBody (
        ((List.range p.2.1).flatMap fun u => [rawBrNonemptyBody u, rawBrConnBody u]) ++
        ((List.range p.2.1).flatMap fun u => ((List.range p.2.1).filter fun v => decide (u < v)).map fun v => rawVDisjointBody u v) ++
        ((List.range p.2.1).flatMap fun u => (List.range p.1).map fun i => rawBrLabelBody u i ((p.2.2.1.getD u []).any (· == i))) ++
        ((List.range p.2.2.2.length).map fun j => let e := p.2.2.2.getD j (0, 0); rawJoinEdgeBody j e.1 e.2)) :=
    Primrec.list_append.comp hhdr
      (hrawAnd.comp (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp hc1 hc2) hc3) hc4))
  exact hres.of_eq fun _ => rfl

private theorem primrec_rawConcreteRowEncode : Primrec rawConcreteRowEncode := by
  unfold rawConcreteRowEncode
  refine Primrec.list_append.comp (Primrec.list_append.comp ?_ ?_) ?_
  · exact Primrec.list_cons.comp Primrec.fst
      (Primrec.list_cons.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const []))
  · exact Primrec.list_flatMap (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const [])))
  · exact Primrec.list_cons.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.list_flatMap (Primrec.fst.comp Primrec.snd)
        (Primrec.list_cons.comp (Primrec.list_length.comp Primrec.snd) Primrec.snd))

theorem computable_rocQueryTable : Computable (fun p : ℕ × ℕ => rocQueryTable p.1 p.2) := by
  have heq : (fun p : ℕ × ℕ => rocQueryTable p.1 p.2) = fun p => rawQueryTable p.1 p.2 := by
    funext ⟨a, d'⟩; exact (rawQueryTable_eq a d').symm
  rw [heq]
  have hp : Primrec fun p : ℕ × ℕ => rawQueryTable p.1 p.2 := by
    unfold rawQueryTable
    refine Primrec.list_cons.comp (Primrec.list_length.comp primrec_dedupRawRows) ?_
    refine Primrec.list_flatMap primrec_dedupRawRows ?_
    have hφ : Primrec fun q : (ℕ × ℕ) × RawRow => rawRowFormulaEncode q.1.1 q.2 :=
      primrec_rawRowFormulaEncode.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
    have hcr : Primrec fun q : (ℕ × ℕ) × RawRow => rawConcreteRowEncode q.2 :=
      primrec_rawConcreteRowEncode.comp Primrec.snd
    exact Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.list_cons.comp (Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
          (Primrec.list_cons.comp (Primrec.list_length.comp hφ) (Primrec.const []))))
      hφ) (Primrec.list_cons.comp (Primrec.list_length.comp hcr) (Primrec.const []))) hcr
  exact hp.to_comp

/-! ### General Word-RAM list emitter (`partrecEmitList2_of_computable`) -/

/-- Specification of a runtime list emitter for `F : ℕ × ℕ → List ℕ`:
given `[a, b, hp]`, writes `(outPtr, (F (a, b)).length)` at `hp, hp + 1` and `F (a, b)` at
`outPtr` inside `[hp + 2, v)`, returning `v ≤ hp + T_F (a, b)`. -/
def partrecEmitList2Spec (w : ℕ) (F : ℕ × ℕ → List ℕ) (T_F : ℕ × ℕ → ℕ) :
    Spec (ℕ × ℕ × ℕ) where
  pre := fun (a, b, r) args => ⨆ hp : ℕ,
    ⌜args = [a, b, hp] ∧ hp + T_F (a, b) + r < 2 ^ w⌝ *
    Assn.free hp (T_F (a, b) + r) * $ (T_F (a, b) : ℤ)
  post := fun (a, b, r) args v => ⨆ (hp : ℕ) (outPtr : ℕ),
    ⌜args = [a, b, hp] ∧ hp + 2 ≤ outPtr ∧ outPtr + (F (a, b)).length ≤ v ∧
      v ≤ hp + T_F (a, b)⌝ *
    (hp ↦ outPtr) * (hp + 1 ↦ (F (a, b)).length) *
    Assn.block (hp + 2) (outPtr - (hp + 2)) *
    Assn.list outPtr (F (a, b)) *
    Assn.block (outPtr + (F (a, b)).length) (v - (outPtr + (F (a, b)).length)) *
    Assn.free v r

wram_def prEmitList2Body (evalLenP evalWordP : ℕ) (a, b, hp) {
  h1 := evalLenP(a, b, hp + 2)
  len := mem[hp + 2]
  outPtr := h1
  mem[hp] := outPtr
  mem[hp + 1] := len
  cur := outPtr + len
  for i in 0 .. len {
    tmp := cur
    cur := evalWordP(a, b, i, tmp)
    v := mem[tmp]
    mem[outPtr + i] := v
    skip
  }
  return cur
}

/-- Specification of a 3-argument runtime evaluator for `f : ℕ × ℕ × ℕ → ℕ`. -/
def partrecEval3Spec (w : ℕ) (f T_f : ℕ × ℕ × ℕ → ℕ) : Spec (ℕ × ℕ × ℕ × ℕ) where
  pre := fun (a, b, c, r) args => ⨆ hp : ℕ,
    ⌜args = [a, b, c, hp] ∧ hp + T_f (a, b, c) + r < 2 ^ w⌝ *
    Assn.free hp (T_f (a, b, c) + r) * $ (T_f (a, b, c) : ℤ)
  post := fun (a, b, c, r) args v => ⨆ hp : ℕ,
    ⌜args = [a, b, c, hp] ∧ hp + 1 ≤ v ∧ v ≤ hp + T_f (a, b, c)⌝ *
    (hp ↦ f (a, b, c)) * Assn.block (hp + 1) (v - (hp + 1)) * Assn.free v r

wram_def prEval3Body (eval2P : ℕ) (a, b, c, hp) {
  if b < c {
    bc := c * c + b
  } else {
    bc := b * b + b + c
  }
  vEnd := eval2P(a, bc, hp)
  return vEnd
}

private lemma str_pfx_inj (pfx : String) : Function.Injective (pfx ++ ·) := by
  intro s1 s2 h
  have h1 : (pfx ++ s1).toList = (pfx ++ s2).toList := congrArg String.toList h
  simp only [String.toList_append] at h1
  exact String.ext_iff.mpr (List.append_cancel_left h1)

set_option maxHeartbeats 800000 in
/-- **Universal 3-argument runtime evaluator (`partrecEval3_of_computable`).** -/
theorem partrecEval3_of_computable {f : ℕ × ℕ × ℕ → ℕ} (hf : Computable f) :
    ∃ (T_f : ℕ × ℕ × ℕ → ℕ) (mod : Module String) (entry : String),
      Computable T_f ∧
      mod.NoRand ∧ mod.names.Nodup ∧ entry ∈ mod.names ∧
      ∀ (w : ℕ) (prog : Program) (idx : String → ℕ), mod.Placed prog idx →
        Meets w prog (idx entry) (partrecEval3Spec w f T_f) := by
  have hf2 : Computable (fun p : ℕ × ℕ => f (p.1, Nat.unpair p.2)) :=
    hf.comp (Computable.pair Computable.fst (Primrec.unpair.to_comp.comp Computable.snd))
  obtain ⟨T2, mod2, ent2, hT2_comp, hnr2, hnd2, hmem2, hmeets2⟩ := partrecEval2_of_computable hf2
  let T_f : ℕ × ℕ × ℕ → ℕ := fun p => T2 (p.1, Nat.pair p.2.1 p.2.2) + Nat.pair p.2.1 p.2.2 + 100
  have hpair23 : Computable (fun p : ℕ × ℕ × ℕ => Nat.pair p.2.1 p.2.2) :=
    Primrec₂.natPair.to_comp.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)
  have hTf_comp : Computable T_f :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp (hT2_comp.comp (Computable.pair Computable.fst hpair23)) hpair23)
      (Computable.const 100)
  let mod2R : Module String := renameModule ("e2_" ++ ·) mod2
  let mod3 : Module String :=
    ⟨mod2R.procs ++ [("prEval3", fun idx => prEval3Body (idx ("e2_" ++ ent2)))]⟩
  have hnd2R : mod2R.names.Nodup := renameModule_names_nodup (str_pfx_inj "e2_") hnd2
  have hnotmem : "prEval3" ∉ mod2R.names := by
    intro hm; rw [renameModule_names] at hm
    obtain ⟨s, _, hs⟩ := List.mem_map.mp hm
    have := congrArg String.toList hs; simp [String.toList_append] at this
  refine ⟨T_f, mod3, "prEval3", hTf_comp, ?_, ?_, ?_, ?_⟩
  · intro q hq idx
    simp only [mod3, List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · exact renameModule_noRand ("e2_" ++ ·) hnr2 q hq idx
    · unfold prEval3Body; wram_no_rand
  · have hnames : mod3.names = mod2R.names ++ ["prEval3"] := by
      simp [mod3, Module.names, List.map_append]
    rw [hnames, List.nodup_append]
    exact ⟨hnd2R, List.nodup_singleton _, fun x hx y hy hxy => by
      simp only [List.mem_singleton] at hy; subst hy; subst hxy; exact hnotmem hx⟩
  · simp [mod3, Module.names]
  · intro w prog idx hpl
    have hpl2R : mod2R.Placed prog idx := fun n b hq => hpl n b (List.mem_append_left _ hq)
    have he2 := hmeets2 w prog (idx ∘ ("e2_" ++ ·)) (placed_of_renameModule hpl2R)
    have hproc := hpl "prEval3" (fun i => prEval3Body (i ("e2_" ++ ent2))) (by simp [mod3])
    sep_enter ⟨a, b, c, r⟩ with hhpW
    have hw1 : 1 < 2 ^ w := by dsimp only [T_f] at hhpW; wr_omega
    have hpair_lt : Nat.pair b c < 2 ^ w := by dsimp only [T_f] at hhpW; wr_omega
    let remExtra := Nat.pair b c + 100
    have hsp_split : Assn.free hp (T_f (a, b, c) + r) =
        Assn.free hp (T2 (a, Nat.pair b c) + (remExtra + r)) := by
      congr 1; dsimp only [T_f, remExtra]; wr_omega
    have hdrop : ∀ v : ℕ, Assn.free v (remExtra + r) ≤ Assn.free v r * Assn.gc := fun v => by
      rw [show remExtra + r = r + remExtra by wr_omega, Assn.free_add']
      exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _).le_gc
    sep_step with hbc
    · have hp_eq : Nat.pair b c = c * c + b := by simp [Nat.pair, hbc]
      have hcc_lt : c * c < 2 ^ w := by wr_omega
      sep_step; subst bc; rw [← hp_eq]
      sep_apply hsp_split
      sep_step from (a, Nat.pair b c, remExtra + r)
      · rw [Nat.unpair_pair]
        sep_apply (hdrop vEnd)
        sep_step
        all_goals (dsimp only [T_f, remExtra] at *; push_cast; wr_omega)
      · dsimp only [T_f, remExtra] at *; wr_omega
    · have hp_eq : Nat.pair b c = b * b + b + c := by simp [Nat.pair, hbc]
      have hbb_lt : b * b < 2 ^ w := by wr_omega
      have hbbb_lt : b * b + b < 2 ^ w := by wr_omega
      sep_step; subst bc; rw [← hp_eq]
      sep_apply hsp_split
      sep_step from (a, Nat.pair b c, remExtra + r)
      · rw [Nat.unpair_pair]
        sep_apply (hdrop vEnd)
        sep_step
        all_goals (dsimp only [T_f, remExtra] at *; push_cast; wr_omega)
      · dsimp only [T_f, remExtra] at *; wr_omega

set_option maxHeartbeats 1200000 in
/-- **Universal 2-argument runtime list emitter (`partrecEmitList2_of_computable`):**
For ANY `Computable F : ℕ × ℕ → List ℕ`, produces a computable budget `T_F : ℕ × ℕ → ℕ` and a
deterministic `Module String` with entry `entry` meeting `partrecEmitList2Spec w F T_F` at every
word size `w`. -/
theorem partrecEmitList2_of_computable {F : ℕ × ℕ → List ℕ} (hF : Computable F) :
    ∃ (T_F : ℕ × ℕ → ℕ) (mod : Module String) (entry : String),
      Computable T_F ∧
      mod.NoRand ∧ mod.names.Nodup ∧ entry ∈ mod.names ∧
      ∀ (w : ℕ) (prog : Program) (idx : String → ℕ), mod.Placed prog idx →
        Meets w prog (idx entry) (partrecEmitList2Spec w F T_F) := by
  have hLenC : Computable (fun p : ℕ × ℕ => (F p).length) := Primrec.list_length.to_comp.comp hF
  have hWordC : Computable (fun p : ℕ × ℕ × ℕ => (F (p.1, p.2.1)).getD p.2.2 0) :=
    (Primrec.list_getD 0).to_comp.comp
      (hF.comp (Computable.pair Computable.fst (Computable.fst.comp Computable.snd)))
      (Computable.snd.comp Computable.snd)
  obtain ⟨TL, modL, entL, hTL_comp, hnrL, hndL, hmemL, hmeetsL⟩ := partrecEval2_of_computable hLenC
  obtain ⟨TW, modW, entW, hTW_comp, hnrW, hndW, hmemW, hmeetsW⟩ := partrecEval3_of_computable hWordC
  let stepW : ℕ × ℕ → ℕ → ℕ := fun p i => TW (p.1, p.2, i) + 60
  let sumPrefix : ℕ × ℕ → ℕ → ℕ := fun p n => ((List.range n).map (stepW p)).sum
  let sumTW : ℕ × ℕ → ℕ := fun p => sumPrefix p (F p).length
  let T_F : ℕ × ℕ → ℕ := fun p => 2 + TL p + 12 * (F p).length + sumTW p + 200
  have hsumTW_comp : Computable sumTW := by
    have hstep : Computable (fun q : (ℕ × ℕ) × ℕ × ℕ => q.2.2 + stepW q.1 q.2.1) :=
      Primrec.nat_add.to_comp.comp
        (Computable.snd.comp Computable.snd)
        (Primrec.nat_add.to_comp.comp
          (hTW_comp.comp (Computable.pair (Computable.fst.comp Computable.fst)
            (Computable.pair (Computable.snd.comp Computable.fst) (Computable.fst.comp Computable.snd))))
          (Computable.const 60))
    have hrec : Partrec fun p : ℕ × ℕ =>
        Nat.rec (motive := fun _ => Part ℕ) (Part.some 0)
          (fun i ih => ih.bind fun acc => Part.some (acc + stepW p i)) (F p).length :=
      Partrec.nat_rec hLenC (Computable.const 0)
        (Computable₂.partrec₂ (f := fun (p : ℕ × ℕ) (q : ℕ × ℕ) => q.2 + stepW p q.1) hstep)
    refine Partrec.of_eq_tot hrec fun p => ?_
    have hgo : ∀ n, Part.some (sumPrefix p n) =
        Nat.rec (motive := fun _ => Part ℕ) (Part.some 0)
          (fun i ih => ih.bind fun acc => Part.some (acc + stepW p i)) n := by
      intro n; induction n with
      | zero => simp [sumPrefix]
      | succ n ih =>
        simp only [sumPrefix, List.range_succ, List.map_append, List.sum_append,
          List.map_singleton, List.sum_singleton]
        rw [← ih, Part.bind_some]
    rw [← hgo (F p).length]; exact Part.mem_some _
  have hTf_comp : Computable T_F :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp
          (Primrec.nat_add.to_comp.comp (Computable.const 2) hTL_comp)
          (Primrec.nat_mul.to_comp.comp (Computable.const 12) hLenC))
        hsumTW_comp)
      (Computable.const 200)
  let modLR : Module String := renameModule ("el_" ++ ·) modL
  let modWR : Module String := renameModule ("ew_" ++ ·) modW
  let modE : Module String :=
    ⟨modLR.procs ++ modWR.procs ++
      [("prEmitList2", fun idx => prEmitList2Body (idx ("el_" ++ entL)) (idx ("ew_" ++ entW)))]⟩
  have hndLR : modLR.names.Nodup := renameModule_names_nodup (str_pfx_inj "el_") hndL
  have hndWR : modWR.names.Nodup := renameModule_names_nodup (str_pfx_inj "ew_") hndW
  have hdisj_LR_WR : ∀ x ∈ modLR.names, ∀ y ∈ modWR.names, x ≠ y := by
    intro x hx y hy hEq; subst hEq
    rw [renameModule_names] at hx hy
    obtain ⟨sx, _, hsx⟩ := List.mem_map.mp hx
    obtain ⟨sy, _, hsy⟩ := List.mem_map.mp hy
    have := congrArg String.toList (hsx.trans hsy.symm)
    simp [String.toList_append] at this
  have hnotL : "prEmitList2" ∉ modLR.names := by
    intro hm; rw [renameModule_names] at hm
    obtain ⟨s, _, hs⟩ := List.mem_map.mp hm
    have := congrArg String.toList hs; simp [String.toList_append] at this
  have hnotW : "prEmitList2" ∉ modWR.names := by
    intro hm; rw [renameModule_names] at hm
    obtain ⟨s, _, hs⟩ := List.mem_map.mp hm
    have := congrArg String.toList hs; simp [String.toList_append] at this
  refine ⟨T_F, modE, "prEmitList2", hTf_comp, ?_, ?_, ?_, ?_⟩
  · intro q hq idx
    simp only [modE, List.mem_append, List.mem_singleton] at hq
    rcases hq with (hq | hq) | rfl
    · exact renameModule_noRand ("el_" ++ ·) hnrL q hq idx
    · exact renameModule_noRand ("ew_" ++ ·) hnrW q hq idx
    · unfold prEmitList2Body; wram_no_rand
  · have hnames : modE.names = (modLR.names ++ modWR.names) ++ ["prEmitList2"] := by
      simp [modE, Module.names, List.map_append]
    rw [hnames, List.nodup_append, List.nodup_append]
    refine ⟨⟨hndLR, hndWR, hdisj_LR_WR⟩, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
    simp only [List.mem_singleton] at hy; subst hy; subst hxy
    rcases List.mem_append.mp hx with hx | hx
    · exact hnotL hx
    · exact hnotW hx
  · simp [modE, Module.names]
  · intro w prog idx hpl
    have hplLR : modLR.Placed prog idx := fun n b hq => hpl n b (List.mem_append_left _ (List.mem_append_left _ hq))
    have hplWR : modWR.Placed prog idx := fun n b hq => hpl n b (List.mem_append_left _ (List.mem_append_right _ hq))
    have hL := hmeetsL w prog (idx ∘ ("el_" ++ ·)) (placed_of_renameModule hplLR)
    have hW := hmeetsW w prog (idx ∘ ("ew_" ++ ·)) (placed_of_renameModule hplWR)
    have hproc := hpl "prEmitList2" (fun i => prEmitList2Body (i ("el_" ++ entL)) (i ("ew_" ++ entW))) (by simp [modE])
    sep_enter ⟨a, b, r⟩ with hhpW
    wr_set L := F (a, b)
    have hLlen : L.length = (F (a, b)).length := rfl
    have hrem1_def : T_F (a, b) + r = 2 + (TL (a, b) + (L.length + sumTW (a, b) + 120 + (11 * L.length + 80 + r))) := by
      dsimp only [T_F, L]; wr_omega
    have hsplit0 : Assn.free hp (T_F (a, b) + r) =
        (hp ↦ 0) * (hp + 1 ↦ 0) *
          Assn.free (hp + 2) (TL (a, b) + (L.length + sumTW (a, b) + 120 + (11 * L.length + 80 + r))) := by
      rw [hrem1_def, show 2 + (TL (a, b) + (L.length + sumTW (a, b) + 120 + (11 * L.length + 80 + r))) =
        (TL (a, b) + (L.length + sumTW (a, b) + 120 + (11 * L.length + 80 + r))) + 1 + 1 by wr_omega,
        Assn.free_succ, Assn.free_succ]
      ac_rfl
    sep_apply hsplit0
    sep_step from (a, b, L.length + sumTW (a, b) + 120 + (11 * L.length + 80 + r)) -- h1 := evalLenP(a, b, hp + 2)
    · sep_step -- len := mem[hp + 2]
      subst len
      sep_step -- outPtr := h1
      sep_step -- mem[hp] := outPtr
      sep_step -- mem[hp + 1] := len
      sep_step -- cur := outPtr + len
      subst cur
      -- Repack `[hp + 2, h1)` into `Assn.block (hp + 2) (h1 - (hp + 2))`
      have hblk_pre : (hp + 2 ↦ L.length) * Assn.block (hp + 2 + 1) (h1 - (hp + 2 + 1)) ≤
          Assn.block (hp + 2) (h1 - (hp + 2)) := by
        have h1pt : (hp + 2 ↦ L.length) ≤ Assn.block (hp + 2) 1 := by
          simpa [Assn.list_cons, Assn.list_nil, mul_one] using
            Assn.list_le_block (a := hp + 2) (l := [L.length]) rfl
        calc _ ≤ Assn.block (hp + 2) 1 * Assn.block (hp + 2 + 1) (h1 - (hp + 2 + 1)) :=
              Assn.mul_le_mul_of_le h1pt le_rfl
          _ = Assn.block (hp + 2) (h1 - (hp + 2)) := by rw [← Assn.block_add]; congr 1; wr_omega
      sep_apply hblk_pre
      -- Drop the extra `11 * L.length + 80` free cells so remaining space is `L.length + sumTW + 120 + r`
      have hfree_split : Assn.free h1 (L.length + sumTW (a, b) + 120 + (11 * L.length + 80 + r)) ≤
          Assn.list h1 (L.take 0 ++ List.replicate (L.length - 0) 0) *
          Assn.block (h1 + L.length) (h1 + L.length - (h1 + L.length)) *
          Assn.free (h1 + L.length) (sumTW (a, b) - sumPrefix (a, b) 0 + 120 + r) * Assn.gc := by
        have h1eq : L.take 0 ++ List.replicate (L.length - 0) 0 = List.replicate L.length 0 := by simp
        have hsp0 : sumPrefix (a, b) 0 = 0 := by simp [sumPrefix]
        rw [h1eq, hsp0, Nat.sub_zero, Nat.sub_self, Assn.block_zero, mul_one,
          show L.length + sumTW (a, b) + 120 + (11 * L.length + 80 + r) =
            L.length + ((sumTW (a, b) + 120 + r) + (11 * L.length + 80)) by wr_omega,
          Assn.free_add', Assn.free_add', Assn.free, mul_assoc]
        exact Assn.mul_le_mul_of_le le_rfl
          (Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _).le_gc)
      sep_apply hfree_split
      have hsum_mono : ∀ i ≤ L.length, sumPrefix (a, b) i ≤ sumTW (a, b) := by
        intro i hi
        have hsplit := List.take_append_drop i (List.range L.length)
        have htk : (List.range L.length).take i = List.range i := by
          rw [List.take_range, Nat.min_eq_left hi]
        have h1 : sumTW (a, b) = sumPrefix (a, b) i + (((List.range L.length).drop i).map (stepW (a, b))).sum := by
          dsimp only [sumTW, sumPrefix]
          rw [← htk, ← List.sum_append, ← List.map_append, hsplit]
        wr_omega
      have hsum_succ : ∀ i, sumPrefix (a, b) (i + 1) = sumPrefix (a, b) i + TW (a, b, i) + 60 := by
        intro i
        simp only [sumPrefix, stepW, List.range_succ, List.map_append, List.sum_append,
          List.map_singleton, List.sum_singleton]
        wr_omega
      sep_for (fun i (st : ℕ × ℕ × ℕ) =>
        let curV := st.1
        ⟨[a, b, hp, h1, L.length, h1, curV, i, st.2.1, st.2.2],
         i ≤ L.length ∧ h1 + L.length ≤ curV ∧ curV ≤ h1 + L.length + sumPrefix (a, b) i,
         (sumTW (a, b) - sumPrefix (a, b) i) + 20,
         [hp ↦ h1, hp + 1 ↦ L.length, Assn.block (hp + 2) (h1 - (hp + 2)),
          Assn.list h1 (L.take i ++ List.replicate (L.length - i) 0),
          Assn.block (h1 + L.length) (curV - (h1 + L.length)),
          Assn.free curV (sumTW (a, b) - sumPrefix (a, b) i + 120 + r)]⟩)
        with ⟨curV, tmpV, valV⟩
      · have hcur_lo : h1 + L.length ≤ curV := by assumption
        have hcur_hi : curV ≤ h1 + L.length + sumPrefix (a, b) i := by assumption
        have hi_lt : i < L.length := by rw [hLlen]; exact hhi
        have hsp_le : sumPrefix (a, b) (i + 1) ≤ sumTW (a, b) := hsum_mono (i + 1) (by wr_omega)
        have hsp_step := hsum_succ i
        have hrem_eq : sumTW (a, b) - sumPrefix (a, b) i + 120 + r =
            TW (a, b, i) + (sumTW (a, b) - sumPrefix (a, b) (i + 1) + 60 + 120 + r) := by wr_omega
        sep_step -- tmp := cur
        sep_apply (congrArg (Assn.free curV) hrem_eq)
        sep_step from (a, b, i, sumTW (a, b) - sumPrefix (a, b) (i + 1) + 60 + 120 + r) -- cur := evalWordP(a, b, i, tmp)
        · sep_step -- v := mem[tmp]
          have hbuf_i : i < (L.take i ++ List.replicate (L.length - i) 0).length := by
            simp only [List.length_append, List.length_take, List.length_replicate]; wr_omega
          sep_step -- mem[outPtr + i] := v
          have hblk_grow : Assn.block (h1 + L.length) (curV - (h1 + L.length)) *
              (curV ↦ L.getD i 0) * Assn.block (curV + 1) (cur - (curV + 1)) ≤
              Assn.block (h1 + L.length) (cur - (h1 + L.length)) := by
            have h1pt : (curV ↦ L.getD i 0) ≤ Assn.block curV 1 := by
              simpa [Assn.list_cons, Assn.list_nil, mul_one] using
                Assn.list_le_block (a := curV) (l := [L.getD i 0]) rfl
            calc _ ≤ Assn.block (h1 + L.length) (curV - (h1 + L.length)) * Assn.block curV 1 *
                  Assn.block (curV + 1) (cur - (curV + 1)) :=
                Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl h1pt) le_rfl
              _ = Assn.block (h1 + L.length) (curV - (h1 + L.length)) *
                  Assn.block (h1 + L.length + (curV - (h1 + L.length))) 1 *
                  Assn.block (h1 + L.length + (curV - (h1 + L.length) + 1)) (cur - (curV + 1)) := by
                congr 1
                · congr 1; congr 1; wr_omega
                · congr 1; wr_omega
              _ = Assn.block (h1 + L.length) (cur - (h1 + L.length)) := by
                rw [← Assn.block_add, ← Assn.block_add]
                congr 1; wr_omega
          have hfree_drop : Assn.free cur (sumTW (a, b) - sumPrefix (a, b) (i + 1) + 60 + 120 + r) ≤
              Assn.free cur (sumTW (a, b) - sumPrefix (a, b) (i + 1) + 120 + r) * Assn.gc := by
            rw [show sumTW (a, b) - sumPrefix (a, b) (i + 1) + 60 + 120 + r =
              (sumTW (a, b) - sumPrefix (a, b) (i + 1) + 120 + r) + 60 by wr_omega, Assn.free_add']
            exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _).le_gc
          have hout_upd : (L.take i ++ List.replicate (L.length - i) 0).set i (L.getD i 0) =
              L.take (i + 1) ++ List.replicate (L.length - (i + 1)) 0 := by
            have htk_len : (L.take i).length = i := by rw [List.length_take]; wr_omega
            have hrep : List.replicate (L.length - i) 0 = 0 :: List.replicate (L.length - (i + 1)) 0 := by
              rw [show L.length - i = (L.length - (i + 1)) + 1 by wr_omega, List.replicate_succ]
            rw [hrep, List.set_append, htk_len, ite_eq_right_iff.mpr (fun h => absurd h (lt_irrefl i)),
              Nat.sub_self, List.set_cons_zero,
              List.take_add_one, List.getElem?_eq_getElem hi_lt, Option.toList_some,
              List.getD_eq_getElem _ _ hi_lt, List.append_assoc, List.singleton_append]
          sep_apply hblk_grow
          sep_apply hfree_drop
          sep_apply (congrArg (Assn.list h1) hout_upd)
          sep_step -- skip
      · -- After loop: `i = L.length`!
        have hcur_lo : h1 + L.length ≤ curV := by assumption
        have hcur_hi : curV ≤ h1 + L.length + sumPrefix (a, b) L.length := by assumption
        have hdone_list : L.take L.length ++ List.replicate (L.length - L.length) 0 = L := by
          simp
        sep_apply (congrArg (Assn.list h1) hdone_list)
        have hfree_fin : Assn.free curV (sumTW (a, b) - sumPrefix (a, b) L.length + 120 + r) ≤
            Assn.free curV r * Assn.gc := by
          rw [show sumTW (a, b) - sumPrefix (a, b) L.length + 120 + r = r + 120 by dsimp only [sumTW, L]; wr_omega,
            Assn.free_add']
          exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _).le_gc
        sep_apply hfree_fin
        sep_step -- return cur
        all_goals (dsimp only [T_F, sumTW, L] at *; wr_omega)

/-- Runtime deterministic Word-RAM module emitting `rocQueryTable a d'` for all `(a, d')`. -/
theorem rocEmitQueryTable_exists :
    ∃ (T_qt : ℕ × ℕ → ℕ) (mod : Module String) (entry : String),
      Computable T_qt ∧
      mod.NoRand ∧ mod.names.Nodup ∧ entry ∈ mod.names ∧
      ∀ (w : ℕ) (prog : Program) (idx : String → ℕ), mod.Placed prog idx →
        Meets w prog (idx entry) (partrecEmitList2Spec w (fun p => rocQueryTable p.1 p.2) T_qt) :=
  partrecEmitList2_of_computable computable_rocQueryTable

/-- List of encoded MSO₂ row-model formulas for all deduplicated canonical rows `(a, d')`. -/
def rawRowFormulas (a d' : ℕ) : List (List ℕ) :=
  (dedupRawRows a d').map (rawRowFormulaEncode a)

private theorem primrec_rawRowFormulas : Primrec₂ rawRowFormulas :=
  (primrec_map primrec_dedupRawRows
    (primrec_rawRowFormulaEncode.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).of_eq fun _ => rfl

/-- Summing any computable `g : α → ℕ → ℕ` over `List.range (n a)` is computable. -/
theorem computable_sum_range {α : Type} [Primcodable α] {n : α → ℕ} {g : α → ℕ → ℕ}
    (hn : Computable n) (hg : Computable fun p : α × ℕ => g p.1 p.2) :
    Computable fun a => ((List.range (n a)).map (g a)).sum := by
  have hstep : Computable (fun q : α × ℕ × ℕ => q.2.2 + g q.1 q.2.1) :=
    Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (hg.comp (Computable.pair Computable.fst (Computable.fst.comp Computable.snd)))
  have hrec : Partrec fun a : α =>
      Nat.rec (motive := fun _ => Part ℕ) (Part.some 0)
        (fun i ih => ih.bind fun acc => Part.some (acc + g a i)) (n a) :=
    Partrec.nat_rec hn (Computable.const 0)
      (Computable₂.partrec₂ (f := fun a (q : ℕ × ℕ) => q.2 + g a q.1) hstep)
  refine Partrec.of_eq_tot hrec fun a => ?_
  have hgo : ∀ m, Part.some (((List.range m).map (g a)).sum) =
      Nat.rec (motive := fun _ => Part ℕ) (Part.some 0)
        (fun i ih => ih.bind fun acc => Part.some (acc + g a i)) m := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      simp only [List.range_succ, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]
      rw [← ih, Part.bind_some]
  rw [← hgo]; exact Part.mem_some _

/-- Summing any computable function `f : ℕ × List ℕ → ℕ` over the encoded MSO₂ row formulas of
`dedupCanonSpecs a d'` is computable in `(b, a, d')`. -/
theorem computable_sum_rowFormulas {f : ℕ × List ℕ → ℕ} (hf : Computable f) :
    Computable (fun p : ℕ × ℕ × ℕ =>
      ((dedupCanonSpecs p.2.1 p.2.2).map fun spec =>
        f (p.1, (rowModelFormula p.2.1 p.2.2 spec).encode)).sum) := by
  have heq : (fun p : ℕ × ℕ × ℕ =>
      ((dedupCanonSpecs p.2.1 p.2.2).map fun spec =>
        f (p.1, (rowModelFormula p.2.1 p.2.2 spec).encode)).sum) =
      fun p => ((List.range (rawRowFormulas p.2.1 p.2.2).length).map fun i =>
        f (p.1, (rawRowFormulas p.2.1 p.2.2).getD i [])).sum := by
    funext ⟨b, a, d'⟩
    have hmap : (dedupCanonSpecs a d').map (fun spec => f (b, (rowModelFormula a d' spec).encode)) =
        (List.range (rawRowFormulas a d').length).map (fun i =>
          f (b, (rawRowFormulas a d').getD i [])) := by
      unfold rawRowFormulas
      rw [dedupRawRows_eq, List.map_map]
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      have hi : i < (dedupCanonSpecs a d').length := by simpa using hi1
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map]
      simp only [Function.comp_def, rawRowFormulaEncode_eq]
    rw [hmap]
  rw [heq]
  have hrf_comp : Primrec fun p : ℕ × ℕ × ℕ => rawRowFormulas p.2.1 p.2.2 :=
    primrec_rawRowFormulas.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have hlenC : Computable (fun p : ℕ × ℕ × ℕ => (rawRowFormulas p.2.1 p.2.2).length) :=
    (Primrec.list_length.comp hrf_comp).to_comp
  have hgC : Computable (fun q : (ℕ × ℕ × ℕ) × ℕ => f (q.1.1, (rawRowFormulas q.1.2.1 q.1.2.2).getD q.2 [])) := by
    have hget : Primrec (fun q : (ℕ × ℕ × ℕ) × ℕ => (rawRowFormulas q.1.2.1 q.1.2.2).getD q.2 []) :=
      (Primrec.list_getD ([] : List ℕ)).comp (hrf_comp.comp Primrec.fst) Primrec.snd
    exact hf.comp (Computable.pair (Computable.fst.comp Computable.fst) hget.to_comp)
  exact computable_sum_range hlenC hgC

end MinorDecomp

