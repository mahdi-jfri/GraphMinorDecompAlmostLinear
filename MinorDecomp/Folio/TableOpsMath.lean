module

public import MinorDecomp.Folio.Contract
public import MinorDecomp.Folio.GenericFolioTables
public import MinorDecomp.Folio.RowsOrCliqueDefs
public import MinorDecomp.Folio.Exchange
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Mathematics of the first table operation of Lemma 14.1 (Section 14)

This file formalizes the mathematical part of the graph-request enumeration in the proof of
Lemma 14.1 (Rooted minor subroutine, Section 14) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026):

> For the graph request, `[KPS, Lemma 6.13]` gives a computably bounded graph `J` preserving the
> folio, with `J[X] = G[X]`, the induced-root-graph condition included in that lemma. Enumerate
> simple graphs containing the labelled set `X` in increasing order of size and compare their
> detail-zero folios and induced graphs on `X` with those of `G`. For a candidate of bounded size,
> enumerate all assignments of its vertices to branch sets and an unused class to compute its folio.
> The existence bound ensures termination after parameter-only work. Equality of the detail-zero
> folios preserves all terminal partitions.

## Main components
1. **Canonical row bridge (`RowSpec.toConcreteRow`)**: converts `RowSpec a d` (from
   `GenericFolioSpec.lean`) into `ConcreteRow`, preserving validity, detail, and `RowIso`.
2. **Concrete row isomorphism checking (`isRowIsoPerm`, `rowIsoCheck`)**: exact decidable check
   for `RowEquiv` between two `ConcreteRow`s on `a` name positions, plus `RowWitness.pullback` to
   transport a `RowWitness` along an isomorphism permutation.
3. **Operation 1 (`assignIsRowModel`, `rowHasModelBool`, `matchesFolioAndAdj`)**: exact
   equivalence between `Row.HasModel H` and existence of a vertex-to-branch assignment
   `cls ∈ allLists (R.graph.n + 1) H.n`, simple-graph enumeration `graphOfBits n bits`, and a
   bounded simple graph with the same named adjacencies and detail-zero folio given
   `[KPS, Lemma 6.13]` (`exists_bounded_simple_folio0_and_adj_of_kps613`).
-/

@[expose] public section

namespace MinorDecomp

/-! ## Section 1: Bridge between `RowSpec a d` and `ConcreteRow` -/

/-- Convert a canonical `RowSpec a d` into a `ConcreteRow` on `a` name positions by keeping
constituents `< a` as branch labels (unnamed constituents `≥ a` map to `[]`). -/
def RowSpec.toConcreteRow {a d : ℕ} (spec : RowSpec a d) : ConcreteRow where
  graph := ⟨spec.rN, spec.rEdges⟩
  labels := spec.constituents.map fun c => c.filter (· < a)

theorem RowSpec.toConcreteRow_isValid {a d : ℕ} (spec : RowSpec a d) :
    spec.toConcreteRow.IsValid a := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro e he
    have hlt := spec.rEdges_lt e he
    exact ⟨Nat.lt_trans hlt.1 hlt.2, hlt.2⟩
  · intro e he
    have hlt := spec.rEdges_lt e he
    wr_omega
  · refine List.Nodup.map_on ?_ spec.rEdges_nd
    intro e1 he1 e2 he2 hsym
    have h1 := spec.rEdges_lt e1 he1
    have h2 := spec.rEdges_lt e2 he2
    rcases Sym2.eq_iff.mp hsym with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext ha hb
    · wr_omega
  · simp [RowSpec.toConcreteRow, spec.constituents_len]
  · intro u hu
    have hlt : u < spec.constituents.length := by rw [spec.constituents_len]; exact hu
    have hget : spec.toConcreteRow.labels.getD u [] = (spec.constituents[u]'hlt).filter (· < a) := by
      rw [List.getD_eq_getElem _ _ (by simp [RowSpec.toConcreteRow, hlt])]
      simp [RowSpec.toConcreteRow]
    rw [hget]
    refine ⟨(spec.constituents_nd _ (List.getElem_mem hlt)).filter _, fun i hi => ?_⟩
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  · intro u hu v hv huv
    have hlu : u < spec.constituents.length := by rw [spec.constituents_len]; exact hu
    have hlv : v < spec.constituents.length := by rw [spec.constituents_len]; exact hv
    have hgu : spec.toConcreteRow.labels.getD u [] = (spec.constituents[u]'hlu).filter (· < a) := by
      rw [List.getD_eq_getElem _ _ (by simp [RowSpec.toConcreteRow, hlu])]
      simp [RowSpec.toConcreteRow]
    have hgv : spec.toConcreteRow.labels.getD v [] = (spec.constituents[v]'hlv).filter (· < a) := by
      rw [List.getD_eq_getElem _ _ (by simp [RowSpec.toConcreteRow, hlv])]
      simp [RowSpec.toConcreteRow]
    rw [hgu, hgv, Finset.disjoint_left]
    intro i hiu hiv
    have h1 := (List.mem_filter.mp (List.mem_toFinset.mp hiu)).1
    have h2 := (List.mem_filter.mp (List.mem_toFinset.mp hiv)).1
    rw [← List.getD_eq_getElem _ [] hlu] at h1
    rw [← List.getD_eq_getElem _ [] hlv] at h2
    exact spec.constituents_disj ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Fin.val h)) h1 h2

/-- Name-fixing isomorphism between `spec.toConcreteRow.toRow X` and `spec.toRow (X.getD · 0)`. -/
def RowSpec.toConcreteRow_toRow_iso {a d : ℕ} (spec : RowSpec a d) {X : List ℕ}
    (hnd : X.Nodup) (hlen : X.length = a) :
    RowIso
      (spec.toConcreteRow.toRow X hnd (hlen.symm ▸ spec.toConcreteRow_isValid))
      (spec.toRow (X := X.toFinset) (fun i => X.getD i.1 0)
        (fun i => by
          rw [List.mem_toFinset, List.getD_eq_getElem X 0 (by wr_omega)]
          exact List.getElem_mem (by wr_omega))
        (fun i j hij => Fin.ext (injOn_getD_of_nodup hnd
          (Finset.mem_range.mpr (by wr_omega)) (Finset.mem_range.mpr (by wr_omega)) hij))) where
  toGraphIso :=
    { toEquiv := Equiv.refl (Fin spec.rN)
      map_rel_iff' := by
        intro u v
        change (min u.1 v.1, max u.1 v.1) ∈ spec.rEdges ↔
          (⟨spec.rN, spec.rEdges⟩ : Graph).adj.Adj u.1 v.1
        constructor
        · intro hmem
          have hlt := spec.rEdges_lt _ hmem
          have hne : u.1 ≠ v.1 := by wr_omega
          refine ⟨hne, (min u.1 v.1, max u.1 v.1), hmem, ?_⟩
          by_cases huv : u.1 ≤ v.1
          · exact Or.inl ⟨min_eq_left huv, max_eq_right huv⟩
          · exact Or.inr ⟨min_eq_right (by wr_omega), max_eq_left (by wr_omega)⟩
        · rintro ⟨hne, e, he, hj⟩
          have hlt := spec.rEdges_lt e he
          have heq : (min u.1 v.1, max u.1 v.1) = e := by
            rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Prod.ext (by rw [← h1, ← h2]; exact min_eq_left (by wr_omega))
                (by rw [← h1, ← h2]; exact max_eq_right (by wr_omega))
            · exact Prod.ext (by rw [← h1, ← h2]; exact min_eq_right (by wr_omega))
                (by rw [← h1, ← h2]; exact max_eq_left (by wr_omega))
          exact heq.symm ▸ he }
  map_label := by
    intro u
    ext x
    have hlt : u.1 < spec.constituents.length := by rw [spec.constituents_len]; exact u.2
    have hget : spec.toConcreteRow.labels.getD u.1 [] = (spec.constituents[u.1]'hlt).filter (· < a) := by
      rw [List.getD_eq_getElem _ _ (by simp [RowSpec.toConcreteRow, hlt])]
      simp [RowSpec.toConcreteRow]
    change x ∈ ((spec.constituents.getD u.1 []).filterMap fun i =>
        if h : i < a then some (X.getD i 0) else none).toFinset ↔
      x ∈ ((spec.toConcreteRow.labels.getD u.1 []).map fun i => X.getD i 0).toFinset
    rw [hget, List.getD_eq_getElem _ [] hlt]
    simp only [List.mem_toFinset, List.mem_filterMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨i, hi, hopt⟩
      split_ifs at hopt with hia
      exact ⟨i, ⟨hi, hia⟩, Option.some.inj hopt⟩
    · rintro ⟨i, ⟨hi, hia⟩, rfl⟩
      exact ⟨i, hi, by simp [hia]⟩

theorem RowSpec.toConcreteRow_detail_le {a d : ℕ} (spec : RowSpec a d) :
    spec.toConcreteRow.detail ≤ d := by
  let X := List.range a
  have hnd : X.Nodup := List.nodup_range
  have hlen : X.length = a := List.length_range
  have hiso := spec.toConcreteRow_toRow_iso hnd hlen
  have h1 := ConcreteRow.toRow_detail X hnd spec.toConcreteRow (hlen.symm ▸ spec.toConcreteRow_isValid)
  have h2 := hiso.detail_eq
  have h3 := spec.toRow_detail_le (X := X.toFinset) (fun i => X.getD i.1 0)
    (fun i => by rw [List.mem_toFinset, List.getD_eq_getElem X 0 (by wr_omega)]; exact List.getElem_mem (by wr_omega))
    (fun i j hij => Fin.ext (injOn_getD_of_nodup hnd
      (Finset.mem_range.mpr (by wr_omega)) (Finset.mem_range.mpr (by wr_omega)) hij))
  wr_omega

/-- Every abstract `Row X.toFinset` of detail `≤ d` is name-fixing isomorphic to
`spec.toConcreteRow.toRow X` for some `spec ∈ allCanonicalRowSpecs X.length d`. -/
theorem exists_iso_canonical_concreteRow {X : List ℕ} (hnd : X.Nodup) {d : ℕ}
    (R : Row X.toFinset) (hdet : R.detail ≤ d) :
    ∃ spec ∈ allCanonicalRowSpecs X.length d,
      Nonempty (RowIso R (spec.toConcreteRow.toRow X hnd spec.toConcreteRow_isValid)) := by
  have hcard : X.toFinset.card = X.length := List.toFinset_card_of_nodup hnd
  let names : Fin X.toFinset.card → ℕ := fun i => X.getD i.1 0
  have hbij : ∀ i, names i ∈ X.toFinset := fun i => by
    have hi : i.1 < X.length := by wr_omega
    dsimp only [names]
    rw [List.mem_toFinset, List.getD_eq_getElem X 0 hi]
    exact List.getElem_mem hi
  have hinj : Function.Injective names := fun i j hij =>
    Fin.ext (injOn_getD_of_nodup hnd (Finset.mem_range.mpr (by wr_omega))
      (Finset.mem_range.mpr (by wr_omega)) hij)
  obtain ⟨spec0, hspec0, ⟨iso0⟩⟩ := exists_iso_mem_allCanonicalRowSpecs names hbij hinj R hdet
  have hcast : ∀ (a : ℕ) (ha : X.toFinset.card = a) (sp : RowSpec X.toFinset.card d),
      sp ∈ allCanonicalRowSpecs X.toFinset.card d →
      Nonempty (RowIso R (sp.toRow names hbij hinj)) →
      ∃ spec ∈ allCanonicalRowSpecs a d,
        Nonempty (RowIso R (spec.toConcreteRow.toRow X hnd (ha.symm.trans hcard ▸ spec.toConcreteRow_isValid))) := by
    intro a ha sp hsp ⟨hiso⟩
    subst ha
    exact ⟨sp, hsp, ⟨hiso.trans (sp.toConcreteRow_toRow_iso hnd hcard.symm).symm⟩⟩
  simpa using hcast X.length hcard spec0 hspec0 ⟨iso0⟩

/-! ## Section 2: Adjacency boolean, concrete row isomorphism, and witness pullback -/

/-- Boolean adjacency test on a `Graph`: true iff `x ≠ y` and some edge of `H` joins `x` and `y`. -/
def folioAdjBool (H : Graph) (x y : ℕ) : Bool :=
  (x != y) && H.edges.any fun e => (e.1 == x && e.2 == y) || (e.1 == y && e.2 == x)

theorem adjBool_eq_true_iff {H : Graph} {x y : ℕ} :
    folioAdjBool H x y = true ↔ H.adj.Adj x y := by
  simp only [folioAdjBool, Bool.and_eq_true, bne_iff_ne, List.any_eq_true, Bool.or_eq_true,
    beq_iff_eq, Graph.adj, Joins]

/-- Check whether `perm` encodes a bijection on `{0, …, n - 1}`. -/
def isPermOf (n : ℕ) (perm : List ℕ) : Bool :=
  (perm.length == n) &&
  (List.range n).all fun u =>
    let pu := perm.getD u n
    (pu < n) && ((List.range n).all fun v => (u == v) || (pu != perm.getD v n))

theorem isPermOf_eq_true_iff {n : ℕ} {perm : List ℕ} :
    isPermOf n perm = true ↔
      perm.length = n ∧ (∀ u < n, perm.getD u n < n) ∧
      (∀ u < n, ∀ v < n, perm.getD u n = perm.getD v n → u = v) := by
  simp only [isPermOf, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne]
  constructor
  · rintro ⟨hlen, hall⟩
    refine ⟨hlen, fun u hu => (hall u hu).1, fun u hu v hv heq => ?_⟩
    rcases (hall u hu).2 v hv with huv | hne
    · exact huv
    · exact absurd heq hne
  · rintro ⟨hlen, hlt, hinj⟩
    refine ⟨hlen, fun u hu => ⟨hlt u hu, fun v hv => ?_⟩⟩
    by_cases huv : u = v
    · exact Or.inl huv
    · exact Or.inr fun heq => huv (hinj u hu v hv heq)

/-- Convert a verified `isPermOf n perm = true` into an `Equiv.Perm (Fin n)`. -/
noncomputable def permToEquiv {n : ℕ} {perm : List ℕ} (hp : isPermOf n perm = true) : Fin n ≃ Fin n :=
  let hp' := isPermOf_eq_true_iff.mp hp
  Equiv.ofBijective (fun u : Fin n => ⟨perm.getD u.1 n, hp'.2.1 u.1 u.2⟩)
    ((Finite.injective_iff_bijective).mp fun u v huv =>
      Fin.ext (hp'.2.2 u.1 u.2 v.1 v.2 (congrArg Fin.val huv)))

/-- Check whether `perm` is a name-fixing isomorphism from `R₁` to `R₂` on `a` name positions. -/
def isRowIsoPerm (a : ℕ) (R₁ R₂ : ConcreteRow) (perm : List ℕ) : Bool :=
  (R₁.graph.n == R₂.graph.n) &&
  isPermOf R₁.graph.n perm &&
  ((List.range R₁.graph.n).all fun u =>
    let pu := perm.getD u R₁.graph.n
    let l1 := R₁.labels.getD u []
    let l2 := R₂.labels.getD pu []
    ((List.range a).all fun i => (l1.contains i) == (l2.contains i)) &&
    ((List.range R₁.graph.n).all fun v =>
      let pv := perm.getD v R₁.graph.n
      folioAdjBool R₁.graph u v == folioAdjBool R₂.graph pu pv))

/-- Decidable isomorphism test between two `ConcreteRow`s on `a` name positions. -/
def rowIsoCheck (a : ℕ) (R₁ R₂ : ConcreteRow) : Bool :=
  (allLists R₁.graph.n R₁.graph.n).any (isRowIsoPerm a R₁ R₂)

theorem isRowIsoPerm_eq_true_iff {X : List ℕ} (hnd : X.Nodup) {R₁ R₂ : ConcreteRow}
    (hR₁ : R₁.IsValid X.length) (hR₂ : R₂.IsValid X.length) {perm : List ℕ} :
    isRowIsoPerm X.length R₁ R₂ perm = true ↔
      ∃ hn : R₁.graph.n = R₂.graph.n, ∃ hp : isPermOf R₁.graph.n perm = true,
        let e := (permToEquiv hp).trans (finCongr hn)
        (∀ u v : Fin R₁.graph.n, R₂.graph.adj.Adj (e u).1 (e v).1 ↔ R₁.graph.adj.Adj u.1 v.1) ∧
        (∀ u : Fin R₁.graph.n,
          (R₂.toRow X hnd hR₂).label (e u) = (R₁.toRow X hnd hR₁).label u) := by
  constructor
  · intro h
    simp only [isRowIsoPerm, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
    rcases h with ⟨⟨hn, hp⟩, hall⟩
    refine ⟨hn, hp, ?_, ?_⟩
    · intro u v
      have hadj := (hall u.1 u.2).2 v.1 v.2
      simp only [permToEquiv, Equiv.trans_apply, Equiv.ofBijective_apply, finCongr_apply,
        Fin.val_cast]
      rw [← adjBool_eq_true_iff, ← adjBool_eq_true_iff, hadj]
    · intro u
      have hlab := (hall u.1 u.2).1
      ext x
      simp only [ConcreteRow.toRow, List.mem_toFinset, List.mem_map, permToEquiv,
        Equiv.trans_apply, Equiv.ofBijective_apply, finCongr_apply, Fin.val_cast]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hia : i < X.length := (hR₂.2.2.1 _ (by have := (isPermOf_eq_true_iff.mp hp).2.1 u.1 u.2; wr_omega)).2 i hi
        have hbi := hlab i hia
        have h1 : (R₁.labels.getD u.1 []).contains i = true := by
          rw [hbi]; exact List.contains_iff_mem.mpr hi
        exact ⟨i, List.contains_iff_mem.mp h1, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        have hia : i < X.length := (hR₁.2.2.1 u.1 u.2).2 i hi
        have hbi := hlab i hia
        have h2 : (R₂.labels.getD (perm.getD u.1 R₁.graph.n) []).contains i = true := by
          rw [← hbi]; exact List.contains_iff_mem.mpr hi
        exact ⟨i, List.contains_iff_mem.mp h2, rfl⟩
  · rintro ⟨hn, hp, hadj, hlab⟩
    simp only [isRowIsoPerm, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨hn, hp⟩, fun u hu => ⟨fun i hi => ?_, fun v hv => ?_⟩⟩
    · have hl := hlab ⟨u, hu⟩
      have hpu_lt : perm.getD u R₁.graph.n < R₂.graph.n := by
        have := (isPermOf_eq_true_iff.mp hp).2.1 u hu; wr_omega
      have hiff : i ∈ R₁.labels.getD u [] ↔ i ∈ R₂.labels.getD (perm.getD u R₁.graph.n) [] := by
        have hmem := Finset.ext_iff.mp hl (X.getD i 0)
        simp only [ConcreteRow.toRow, List.mem_toFinset, List.mem_map, permToEquiv,
          Equiv.trans_apply, Equiv.ofBijective_apply, finCongr_apply, Fin.val_cast] at hmem
        constructor
        · intro h1
          obtain ⟨j, hj, hEq⟩ := hmem.mpr ⟨i, h1, rfl⟩
          have hja : j < X.length := (hR₂.2.2.1 _ hpu_lt).2 j hj
          have hij : j = i := injOn_getD_of_nodup hnd (Finset.mem_range.mpr hja)
            (Finset.mem_range.mpr hi) hEq
          exact hij ▸ hj
        · intro h2
          obtain ⟨j, hj, hEq⟩ := hmem.mp ⟨i, h2, rfl⟩
          have hja : j < X.length := (hR₁.2.2.1 u hu).2 j hj
          have hij : j = i := injOn_getD_of_nodup hnd (Finset.mem_range.mpr hja)
            (Finset.mem_range.mpr hi) hEq
          exact hij ▸ hj
      by_cases h1 : i ∈ R₁.labels.getD u []
      · rw [List.contains_iff_mem.mpr h1, List.contains_iff_mem.mpr (hiff.mp h1)]
      · have h2 : i ∉ R₂.labels.getD (perm.getD u R₁.graph.n) [] := fun h => h1 (hiff.mpr h)
        have hb1 : (R₁.labels.getD u []).contains i = false :=
          Bool.eq_false_iff.mpr fun hc => h1 (List.contains_iff_mem.mp hc)
        have hb2 : (R₂.labels.getD (perm.getD u R₁.graph.n) []).contains i = false :=
          Bool.eq_false_iff.mpr fun hc => h2 (List.contains_iff_mem.mp hc)
        rw [hb1, hb2]
    · have ha := hadj ⟨u, hu⟩ ⟨v, hv⟩
      simp only [permToEquiv, Equiv.trans_apply, Equiv.ofBijective_apply, finCongr_apply,
        Fin.val_cast] at ha
      by_cases h1 : folioAdjBool R₁.graph u v = true
      · rw [h1, eq_comm, adjBool_eq_true_iff]; exact ha.mpr (adjBool_eq_true_iff.mp h1)
      · have h1f : folioAdjBool R₁.graph u v = false := Bool.eq_false_iff.mpr h1
        rw [h1f]; symm; rw [Bool.eq_false_iff]
        intro h2; exact h1 (adjBool_eq_true_iff.mpr (ha.mp (adjBool_eq_true_iff.mp h2)))

theorem rowIsoCheck_eq_true_iff {X : List ℕ} (hnd : X.Nodup) {R₁ R₂ : ConcreteRow}
    (hR₁ : R₁.IsValid X.length) (hR₂ : R₂.IsValid X.length) :
    rowIsoCheck X.length R₁ R₂ = true ↔
      RowEquiv (R₁.toRow X hnd hR₁) (R₂.toRow X hnd hR₂) := by
  unfold rowIsoCheck
  rw [List.any_eq_true]
  constructor
  · rintro ⟨perm, _, hperm⟩
    obtain ⟨hn, hp, hadj, hlab⟩ := (isRowIsoPerm_eq_true_iff hnd hR₁ hR₂).mp hperm
    exact ⟨⟨{ toEquiv := (permToEquiv hp).trans (finCongr hn), map_rel_iff' := fun {a b} => hadj a b }, hlab⟩⟩
  · rintro ⟨iso⟩
    have hn : R₁.graph.n = R₂.graph.n := by
      have := Fintype.card_congr iso.toGraphIso.toEquiv
      simpa [ConcreteRow.toRow] using this
    let perm : List ℕ := (List.finRange R₁.graph.n).map fun u : Fin R₁.graph.n => (iso.toGraphIso u).1
    have hperm_len : perm.length = R₁.graph.n := by
      simp only [perm, List.length_map, List.length_finRange]
    have hperm_get : ∀ (u : ℕ) (hu : u < R₁.graph.n), perm.getD u R₁.graph.n = (iso.toGraphIso ⟨u, hu⟩).1 := by
      intro u hu
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      simp only [perm, List.getElem_map, List.getElem_finRange]
      rfl
    have hperm_mem : perm ∈ allLists R₁.graph.n R₁.graph.n := by
      have hmem : ∀ (bound len : ℕ) (l : List ℕ), l.length = len → (∀ x ∈ l, x < bound) →
          l ∈ allLists bound len := by
        intro bound len
        induction len with
        | zero => intro l hl _; cases l <;> simp_all [allLists]
        | succ len ih =>
          intro l hl hlt
          cases l with
          | nil => simp at hl
          | cons a t =>
            simp only [allLists, List.mem_flatMap, List.mem_range, List.mem_map]
            exact ⟨a, hlt a (List.mem_cons_self ..), t,
              ih t (by simpa using hl) (fun x hx => hlt x (List.mem_cons_of_mem _ hx)), rfl⟩
      refine hmem R₁.graph.n R₁.graph.n perm hperm_len fun x hx => ?_
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
      have hu2 : (iso.toGraphIso u).1 < R₂.graph.n := (iso.toGraphIso u).2
      wr_omega
    have hp : isPermOf R₁.graph.n perm = true := by
      rw [isPermOf_eq_true_iff]
      refine ⟨hperm_len, fun u hu => by
        rw [hperm_get u hu]
        have hu2 : (iso.toGraphIso ⟨u, hu⟩).1 < R₂.graph.n := (iso.toGraphIso ⟨u, hu⟩).2
        wr_omega,
        fun u hu v hv heq => ?_⟩
      rw [hperm_get u hu, hperm_get v hv] at heq
      exact congrArg Fin.val (iso.toGraphIso.injective (Fin.ext heq))
    refine ⟨perm, hperm_mem, (isRowIsoPerm_eq_true_iff hnd hR₁ hR₂).mpr ⟨hn, hp, ?_, ?_⟩⟩
    · intro u v
      have heq1 : ((permToEquiv hp).trans (finCongr hn) u) = iso.toGraphIso u := by
        apply Fin.ext
        simp only [permToEquiv, Equiv.trans_apply, Equiv.ofBijective_apply, finCongr_apply, Fin.val_cast]
        exact hperm_get u.1 u.2
      have heq2 : ((permToEquiv hp).trans (finCongr hn) v) = iso.toGraphIso v := by
        apply Fin.ext
        simp only [permToEquiv, Equiv.trans_apply, Equiv.ofBijective_apply, finCongr_apply, Fin.val_cast]
        exact hperm_get v.1 v.2
      rw [heq1, heq2]
      exact iso.toGraphIso.map_rel_iff
    · intro u
      have heq : ((permToEquiv hp).trans (finCongr hn) u) = iso.toGraphIso u := by
        apply Fin.ext
        simp only [permToEquiv, Equiv.trans_apply, Equiv.ofBijective_apply, finCongr_apply, Fin.val_cast]
        exact hperm_get u.1 u.2
      rw [heq]
      exact iso.map_label u

/-- Pull back a `RowWitness` of `R₂` along a permutation `perm` witnessing `R₁ ≃ R₂`:
reorders branches/trees via `perm`, and finds the matching joining edge in `R₂` for each edge of `R₁`. -/
def RowWitness.pullback (R₁ R₂ : ConcreteRow) (perm : List ℕ) (W₂ : RowWitness) : RowWitness where
  branches := (List.range R₁.graph.n).map fun u => W₂.branches.getD (perm.getD u 0) []
  branchTrees := (List.range R₁.graph.n).map fun u => W₂.branchTrees.getD (perm.getD u 0) []
  joinEdges := (List.range R₁.graph.m).map fun j =>
    let e := R₁.graph.edges.getD j (0, 0)
    let pu := perm.getD e.1 0
    let pv := perm.getD e.2 0
    let idx := (List.range R₂.graph.m).find? fun k =>
      let e2 := R₂.graph.edges.getD k (0, 0)
      (e2.1 == pu && e2.2 == pv) || (e2.1 == pv && e2.2 == pu)
    W₂.joinEdges.getD (idx.getD 0) 0

theorem RowWitness.pullback_isValid {G : Graph} {X : List ℕ} (hnd : X.Nodup)
    {R₁ R₂ : ConcreteRow} (hR₁ : R₁.IsValid X.length) (hR₂ : R₂.IsValid X.length)
    {perm : List ℕ} (hiso : isRowIsoPerm X.length R₁ R₂ perm = true)
    {W₂ : RowWitness} (hW₂ : W₂.IsValid G X R₂) :
    (W₂.pullback R₁ R₂ perm).IsValid G X R₁ := by
  obtain ⟨hn, hp, hadj, hlab⟩ := (isRowIsoPerm_eq_true_iff hnd hR₁ hR₂).mp hiso
  have hp' := isPermOf_eq_true_iff.mp hp
  have hperm0 : ∀ u < R₁.graph.n, perm.getD u 0 = perm.getD u R₁.graph.n := fun u hu => by
    rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
  have hbr_get : ∀ u < R₁.graph.n,
      (W₂.pullback R₁ R₂ perm).branches.getD u [] = W₂.branches.getD (perm.getD u R₁.graph.n) [] := fun u hu => by
    rw [RowWitness.pullback, List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_map,
      List.getElem_range, hperm0 u hu]
  have htr_get : ∀ u < R₁.graph.n,
      (W₂.pullback R₁ R₂ perm).branchTrees.getD u [] = W₂.branchTrees.getD (perm.getD u R₁.graph.n) [] := fun u hu => by
    rw [RowWitness.pullback, List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_map,
      List.getElem_range, hperm0 u hu]
  refine ⟨by simp [RowWitness.pullback], by simp [RowWitness.pullback], by simp [RowWitness.pullback],
    ?_, ?_, ?_⟩
  · intro u hu
    have hpu : perm.getD u R₁.graph.n < R₂.graph.n := by have := hp'.2.1 u hu; wr_omega
    have hw := hW₂.2.2.2.1 (perm.getD u R₁.graph.n) hpu
    dsimp only at hw ⊢
    rw [hbr_get u hu, htr_get u hu]
    refine ⟨hw.1, hw.2.1, ?_, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2⟩
    have hl := hlab ⟨u, hu⟩
    simp only [ConcreteRow.toRow, permToEquiv, Equiv.trans_apply, Equiv.ofBijective_apply,
      finCongr_apply, Fin.val_cast] at hl
    exact hw.2.2.1.trans hl
  · intro u hu v hv huv
    rw [hbr_get u hu, hbr_get v hv]
    have hpu : perm.getD u R₁.graph.n < R₂.graph.n := by have := hp'.2.1 u hu; wr_omega
    have hpv : perm.getD v R₁.graph.n < R₂.graph.n := by have := hp'.2.1 v hv; wr_omega
    exact hW₂.2.2.2.2.1 _ hpu _ hpv (fun h => huv (hp'.2.2 u hu v hv h))
  · intro j
    have he_mem : R₁.graph.edge j ∈ R₁.graph.edges := List.getElem_mem j.2
    have hlt := hR₁.1.1 _ he_mem
    have hne := hR₁.1.2.1 _ he_mem
    have hu_lt : (R₁.graph.edge j).1 < R₁.graph.n := hlt.1
    have hv_lt : (R₁.graph.edge j).2 < R₁.graph.n := hlt.2
    have hadj1 : R₁.graph.adj.Adj (R₁.graph.edge j).1 (R₁.graph.edge j).2 :=
      ⟨hne, R₁.graph.edge j, he_mem, Or.inl ⟨rfl, rfl⟩⟩
    have hadj2 := (hadj ⟨_, hu_lt⟩ ⟨_, hv_lt⟩).mpr hadj1
    simp only [permToEquiv, Equiv.trans_apply, Equiv.ofBijective_apply, finCongr_apply,
      Fin.val_cast] at hadj2
    obtain ⟨_, e2, he2, hj2⟩ := hadj2
    obtain ⟨k0, hk0, rfl⟩ := List.mem_iff_getElem.mp he2
    have hpred_k0 : ((R₂.graph.edges.getD k0 (0, 0)).1 == perm.getD (R₁.graph.edge j).1 0 &&
        (R₂.graph.edges.getD k0 (0, 0)).2 == perm.getD (R₁.graph.edge j).2 0 ||
        (R₂.graph.edges.getD k0 (0, 0)).1 == perm.getD (R₁.graph.edge j).2 0 &&
        (R₂.graph.edges.getD k0 (0, 0)).2 == perm.getD (R₁.graph.edge j).1 0) = true := by
      rw [List.getD_eq_getElem _ _ hk0, hperm0 _ hu_lt, hperm0 _ hv_lt]
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
      exact hj2
    have hfind : ∃ k, (List.range R₂.graph.m).find? (fun k =>
        let e2 := R₂.graph.edges.getD k (0, 0)
        (e2.1 == perm.getD (R₁.graph.edge j).1 0 && e2.2 == perm.getD (R₁.graph.edge j).2 0) ||
        (e2.1 == perm.getD (R₁.graph.edge j).2 0 && e2.2 == perm.getD (R₁.graph.edge j).1 0)) = some k := by
      cases hf : (List.range R₂.graph.m).find? _ with
      | some k => exact ⟨k, rfl⟩
      | none =>
        exact absurd hpred_k0 (List.find?_eq_none.mp hf k0 (List.mem_range.mpr hk0))
    obtain ⟨k, hk_find⟩ := hfind
    have hk_lt : k < R₂.graph.m := List.mem_range.mp (List.mem_of_find?_eq_some hk_find)
    have hk_sat := List.find?_some hk_find
    rw [List.getD_eq_getElem _ _ hk_lt, hperm0 _ hu_lt, hperm0 _ hv_lt] at hk_sat
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk_sat
    have hjeq : (W₂.pullback R₁ R₂ perm).joinEdges.getD j.1 0 = W₂.joinEdges.getD k 0 := by
      rw [RowWitness.pullback, List.getD_eq_getElem _ _ (by simp [j.2]), List.getElem_map,
        List.getElem_range]
      have hge : R₁.graph.edges.getD j.1 (0, 0) = R₁.graph.edge j := List.getD_eq_getElem _ _ j.2
      simp only [hge, hk_find, Option.getD_some]
    obtain ⟨hm, a, ha, b, hb, hjoin⟩ := hW₂.2.2.2.2.2 ⟨k, hk_lt⟩
    rw [hjeq, hbr_get _ hu_lt, hbr_get _ hv_lt]
    rcases hk_sat with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨hm, a, h1 ▸ ha, b, h2 ▸ hb, hjoin⟩
    · exact ⟨hm, b, h2 ▸ hb, a, h1 ▸ ha, Or.symm hjoin⟩

/-! ## Section 3: Operation 1 — Testing rows by assignment & bounded realizing graph -/

/-- One BFS/relaxation step for branch `u` inside `H` under assignment `cls`. -/
def reachStep (H : Graph) (cls : List ℕ) (u : ℕ) (vis : List Bool) : List Bool :=
  (List.range H.n).map fun y =>
    vis.getD y false ||
    ((cls.getD y (u + 1) == u) &&
      (List.range H.n).any fun x => vis.getD x false && folioAdjBool H x y)

/-- Iterate `reachStep` `steps` times. -/
def reachIter (H : Graph) (cls : List ℕ) (u : ℕ) : ℕ → List Bool → List Bool
  | 0, vis => vis
  | steps + 1, vis => reachIter H cls u steps (reachStep H cls u vis)

/-- Test whether `{v < H.n | cls.getD v (u + 1) = u}` is nonempty and connected in `H`. -/
def branchConnectedBool (H : Graph) (cls : List ℕ) (u : ℕ) : Bool :=
  match (List.range H.n).find? fun v => cls.getD v (u + 1) == u with
  | none => false
  | some v0 =>
    let init := (List.range H.n).map fun v => v == v0
    let final := reachIter H cls u H.n init
    (List.range H.n).all fun v => (cls.getD v (u + 1) != u) || final.getD v false

private lemma reachStep_getD_true {H : Graph} {cls : List ℕ} {u : ℕ} {vis : List Bool}
    {y : ℕ} (hy : y < H.n) :
    (reachStep H cls u vis).getD y false = true ↔
      vis.getD y false = true ∨
      (cls.getD y (u + 1) = u ∧ ∃ x < H.n, vis.getD x false = true ∧ H.adj.Adj x y) := by
  rw [reachStep, List.getD_eq_getElem _ _ (by simp [hy]), List.getElem_map, List.getElem_range]
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range,
    adjBool_eq_true_iff]

private lemma reachIter_mono {H : Graph} {cls : List ℕ} {u : ℕ} :
    ∀ (s : ℕ) (vis : List Bool) (y : ℕ), y < H.n →
      vis.getD y false = true → (reachIter H cls u s vis).getD y false = true
  | 0, _, _, _, hy => hy
  | s + 1, vis, y, hylt, hy =>
    reachIter_mono s (reachStep H cls u vis) y hylt ((reachStep_getD_true hylt).mpr (Or.inl hy))

private lemma reachIter_sound {H : Graph} {cls : List ℕ} {u : ℕ}
    (B : Finset ℕ) (hB : B = (Finset.range H.n).filter fun v => cls.getD v (u + 1) = u)
    {v0 : ℕ} (hv0 : v0 ∈ B) :
    ∀ (s : ℕ) (vis : List Bool),
      (∀ v < H.n, vis.getD v false = true →
        ∃ hv : v ∈ B, (H.adj.induce (B : Set ℕ)).Reachable ⟨v0, hv0⟩ ⟨v, hv⟩) →
      ∀ v < H.n, (reachIter H cls u s vis).getD v false = true →
        ∃ hv : v ∈ B, (H.adj.induce (B : Set ℕ)).Reachable ⟨v0, hv0⟩ ⟨v, hv⟩
  | 0, vis, hinv, v, hv, hvt => hinv v hv hvt
  | s + 1, vis, hinv, v, hv, hvt => by
    refine reachIter_sound B hB hv0 s (reachStep H cls u vis) (fun y hy hyt => ?_) v hv hvt
    rcases (reachStep_getD_true hy).mp hyt with h1 | ⟨hcls, x, hx, hxt, hadj⟩
    · exact hinv y hy h1
    · obtain ⟨hxB, hrx⟩ := hinv x hx hxt
      have hyB : y ∈ B := by rw [hB]; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy, hcls⟩
      exact ⟨hyB, hrx.trans (SimpleGraph.Adj.reachable hadj)⟩

private lemma reachIter_complete_walk {H : Graph} {cls : List ℕ} {u : ℕ}
    (B : Finset ℕ) (hB : B = (Finset.range H.n).filter fun v => cls.getD v (u + 1) = u) :
    ∀ {a b : (B : Set ℕ)} (p : (H.adj.induce (B : Set ℕ)).Walk a b) (s : ℕ) (vis : List Bool),
      p.length ≤ s → vis.getD a.1 false = true →
      (reachIter H cls u s vis).getD b.1 false = true := by
  intro a b p
  induction p with
  | @nil a =>
    intro s vis _ ha
    have ha_lt : a.1 < H.n := Finset.mem_range.mp (Finset.mem_filter.mp ((Finset.ext_iff.mp hB a.1).mp a.2)).1
    exact reachIter_mono s vis a.1 ha_lt ha
  | @cons x y z hadj rest ih =>
    intro s vis hlen hx
    cases s with
    | zero => simp at hlen
    | succ s =>
      have hx_lt : x.1 < H.n := Finset.mem_range.mp (Finset.mem_filter.mp ((Finset.ext_iff.mp hB x.1).mp x.2)).1
      have hy_mem := Finset.mem_filter.mp ((Finset.ext_iff.mp hB y.1).mp y.2)
      have hy_lt : y.1 < H.n := Finset.mem_range.mp hy_mem.1
      have hy_step : (reachStep H cls u vis).getD y.1 false = true :=
        (reachStep_getD_true hy_lt).mpr (Or.inr ⟨hy_mem.2, x.1, hx_lt, hx, hadj⟩)
      exact ih s (reachStep H cls u vis) (by simp at hlen; wr_omega) hy_step

theorem branchConnectedBool_eq_true_iff {H : Graph} {cls : List ℕ} {u : ℕ} :
    branchConnectedBool H cls u = true ↔
      H.IsConnectedSet ((Finset.range H.n).filter fun v => cls.getD v (u + 1) = u) := by
  wr_set B : Finset ℕ := (Finset.range H.n).filter fun v => cls.getD v (u + 1) = u
  unfold branchConnectedBool
  cases hf : (List.range H.n).find? fun v => cls.getD v (u + 1) == u with
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    intro hconn
    rcases hconn.nonempty with ⟨⟨v, hv⟩⟩
    have hv' := Finset.mem_filter.mp hv
    exact absurd (beq_iff_eq.mpr hv'.2)
      (List.find?_eq_none.mp hf v (List.mem_range.mpr (Finset.mem_range.mp hv'.1)))
  | some v0 =>
    have hv0_lt : v0 < H.n := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hv0_eq : cls.getD v0 (u + 1) = u := beq_iff_eq.mp (by simpa using List.find?_some hf)
    have hv0_B : v0 ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv0_lt, hv0_eq⟩
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne]
    constructor
    · intro hall
      refine { preconnected := fun a b => ?_, nonempty := ⟨⟨v0, hv0_B⟩⟩ }
      have hreach : ∀ x : (B : Set ℕ), (H.adj.induce (B : Set ℕ)).Reachable ⟨v0, hv0_B⟩ x := by
        intro x
        have hx' := Finset.mem_filter.mp x.2
        have hx_lt : x.1 < H.n := Finset.mem_range.mp hx'.1
        have hx_vis : (reachIter H cls u H.n ((List.range H.n).map fun v => v == v0)).getD x.1 false = true := by
          rcases hall x.1 hx_lt with hne | hvis
          · exact absurd hx'.2 hne
          · exact hvis
        obtain ⟨_, hr⟩ := reachIter_sound B rfl hv0_B H.n
          ((List.range H.n).map fun v => v == v0)
          (fun y hy hyt => by
            rw [List.getD_eq_getElem _ _ (by simp [hy]), List.getElem_map, List.getElem_range,
              beq_iff_eq] at hyt
            subst hyt; exact ⟨hv0_B, SimpleGraph.Reachable.refl _⟩)
          x.1 hx_lt hx_vis
        exact hr
      exact (hreach a).symm.trans (hreach b)
    · intro hconn v hv
      by_cases hcls : cls.getD v (u + 1) = u
      · right
        have hvB : v ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv, hcls⟩
        obtain ⟨w⟩ := hconn.preconnected ⟨v0, hv0_B⟩ ⟨v, hvB⟩
        let p := w.toPath
        have hp_len : p.1.length ≤ H.n := by
          have hnd : p.1.support.Nodup := p.2.support_nodup
          have hcard : p.1.support.toFinset.card ≤ B.card := by
            have hsub : p.1.support.toFinset ⊆ Finset.univ := Finset.subset_univ _
            have := Finset.card_le_card hsub
            simpa using this
          have hB_le : B.card ≤ H.n := by
            simpa using Finset.card_le_card (Finset.filter_subset _ (Finset.range H.n))
          have hsup := p.1.length_support
          rw [List.toFinset_card_of_nodup hnd] at hcard
          wr_omega
        have hv0_init : ((List.range H.n).map fun x => x == v0).getD v0 false = true := by
          rw [List.getD_eq_getElem _ _ (by simp [hv0_lt]), List.getElem_map, List.getElem_range]
          simp
        exact reachIter_complete_walk B rfl p.1 H.n _ hp_len hv0_init
      · exact Or.inl hcls

/-- Check whether `cls : List ℕ` (length `H.n`, entries in `{0, …, R.graph.n}`) defines a valid
`RowModel` of `R` (on names `0, …, a - 1`) in `H` (Lemma 14.1). -/
def assignIsRowModel (H : Graph) (a : ℕ) (R : ConcreteRow) (cls : List ℕ) : Bool :=
  (cls.length == H.n) &&
  ((List.range a).all fun i =>
    let ci := cls.getD i R.graph.n
    if ci < R.graph.n then (R.labels.getD ci []).contains i
    else (List.range R.graph.n).all fun u => !(R.labels.getD u []).contains i) &&
  ((List.range R.graph.n).all fun u => branchConnectedBool H cls u) &&
  (R.graph.edges.all fun e =>
    (List.range H.n).any fun x =>
      (cls.getD x R.graph.n == e.1) &&
      (List.range H.n).any fun y =>
        (cls.getD y R.graph.n == e.2) && folioAdjBool H x y)

/-- Decidable check whether `R` (on names `0, …, a - 1`) has a model in `H`. -/
def rowHasModelBool (H : Graph) (a : ℕ) (R : ConcreteRow) : Bool :=
  (allLists (R.graph.n + 1) H.n).any (assignIsRowModel H a R)

private lemma mem_allLists_iff_exact {bound len : ℕ} {l : List ℕ} :
    l ∈ allLists bound len ↔ l.length = len ∧ ∀ x ∈ l, x < bound := by
  induction len generalizing l with
  | zero =>
    simp only [allLists, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ len ih =>
    simp only [allLists, List.mem_flatMap, List.mem_range, List.mem_map, ih]
    constructor
    · rintro ⟨a, ha, t, ⟨htlen, htlt⟩, rfl⟩
      exact ⟨by simp [htlen], fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx; exacts [ha, htlt x hx]⟩
    · rintro ⟨hlen, hlt⟩
      cases l with
      | nil => simp at hlen
      | cons a t =>
        exact ⟨a, hlt a (List.mem_cons_self ..), t,
          ⟨by simpa using hlen, fun x hx => hlt x (List.mem_cons_of_mem _ hx)⟩, rfl⟩

/-- Exact equivalence between `Row.HasModel H` on names `{0, …, a - 1}` and `rowHasModelBool H a R`
(Section 14). -/
theorem rowHasModelBool_eq_true_iff {H : Graph} {a : ℕ} (ha : a ≤ H.n)
    {R : ConcreteRow} (hR : R.IsValid a) :
    rowHasModelBool H a R = true ↔
      (R.toRow (List.range a) List.nodup_range (by simpa using hR)).HasModel H := by
  unfold rowHasModelBool
  rw [List.any_eq_true]
  constructor
  · rintro ⟨cls, hcls_mem, hok⟩
    obtain ⟨hcls_len, hcls_lt⟩ := mem_allLists_iff_exact.mp hcls_mem
    simp only [assignIsRowModel, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
      List.any_eq_true, adjBool_eq_true_iff] at hok
    rcases hok with ⟨⟨⟨_, hnames⟩, hconn⟩, hjoins⟩
    have hget_eq : ∀ (v u : ℕ), v < H.n → cls.getD v (u + 1) = cls.getD v R.graph.n := fun v u hv => by
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
    let br : Fin R.graph.n → Finset ℕ := fun u =>
      (Finset.range H.n).filter fun v => cls.getD v R.graph.n = u.1
    refine ⟨RowModel.mkOfAdj br ?_ ?_ ?_ ?_ ?_⟩
    · intro u v hv; exact Finset.mem_range.mp (Finset.mem_filter.mp hv).1
    · intro u
      have hc := branchConnectedBool_eq_true_iff.mp (hconn u.1 u.2)
      have heq : ((Finset.range H.n).filter fun v => cls.getD v (u.1 + 1) = u.1) = br u := by
        ext v; simp only [br, Finset.mem_filter, Finset.mem_range]
        exact and_congr_right fun hv => by rw [hget_eq v u.1 hv]
      exact heq ▸ hc
    · intro u v huv
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      exact huv (Fin.ext (h1.symm.trans h2))
    · intro u
      ext i
      simp only [br, ConcreteRow.toRow, Finset.mem_inter, Finset.mem_filter, Finset.mem_range,
        List.mem_toFinset, List.mem_range, List.mem_map]
      constructor
      · rintro ⟨⟨hiH, hci⟩, hia⟩
        have hu2 : u.1 < R.graph.n := u.2
        have hn := hnames i hia
        rw [hci] at hn
        simp only [hu2, ↓reduceIte] at hn
        exact ⟨i, List.contains_iff_mem.mp hn, by rw [List.getD_eq_getElem _ _ (by simp [hia]), List.getElem_range]⟩
      · rintro ⟨j, hj, hjeq⟩
        have hu2 : u.1 < R.graph.n := u.2
        have hja : j < a := (hR.2.2.1 u.1 hu2).2 j hj
        have hji : j = i := by
          rw [List.getD_eq_getElem _ _ (by simp [hja]), List.getElem_range] at hjeq; exact hjeq
        subst hji
        refine ⟨⟨by wr_omega, ?_⟩, hja⟩
        have hn := hnames j hja
        split_ifs at hn with hlt
        · have hmem := List.contains_iff_mem.mp hn
          by_contra hne
          exact Finset.disjoint_left.mp (hR.2.2.2 _ hlt u.1 hu2 hne)
            (List.mem_toFinset.mpr hmem) (List.mem_toFinset.mpr hj)
        · rw [List.all_eq_true] at hn
          have hn' := hn u.1 (List.mem_range.mpr hu2)
          simp only [Bool.not_eq_true', Bool.eq_false_iff] at hn'
          exact absurd (List.contains_iff_mem.mpr hj) hn'
    · intro u v huv
      obtain ⟨_, e, he, hj⟩ := huv
      obtain ⟨x, hx, hcx, y, hy, hcy, hadjxy⟩ := hjoins e he
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, h1 ▸ hcx⟩,
          y, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy, h2 ▸ hcy⟩, hadjxy⟩
      · exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy, h2 ▸ hcy⟩,
          x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, h1 ▸ hcx⟩, hadjxy.symm⟩
  · rintro ⟨M⟩
    classical
    let cls : List ℕ := (List.range H.n).map fun v =>
      match (List.finRange R.graph.n).find? (fun u => decide (v ∈ M.branch u)) with
      | some u => u.1
      | none => R.graph.n
    have hcls_len : cls.length = H.n := by simp [cls]
    have hcls_mem : cls ∈ allLists (R.graph.n + 1) H.n := by
      rw [mem_allLists_iff_exact]
      refine ⟨hcls_len, fun x hx => ?_⟩
      simp only [cls, List.mem_map, List.mem_range] at hx
      rcases hx with ⟨v, _, rfl⟩
      cases hf : (List.finRange R.graph.n).find? (fun u => decide (v ∈ M.branch u)) with
      | none => simp
      | some u => have hu2 : u.1 < R.graph.n := u.2; dsimp only; wr_omega
    have hcls_iff : ∀ (v : ℕ) (hv : v < H.n) (dval : ℕ) (u : Fin R.graph.n),
        cls.getD v dval = u.1 ↔ v ∈ M.branch u := by
      intro v hv dval u
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      simp only [cls, List.getElem_map, List.getElem_range]
      cases hf : (List.finRange R.graph.n).find? (fun w => decide (v ∈ M.branch w)) with
      | none =>
        constructor
        · intro h; have hu2 : u.1 < R.graph.n := u.2; dsimp only at h; wr_omega
        · intro hvM; exact absurd (decide_eq_true hvM) (List.find?_eq_none.mp hf u (List.mem_finRange u))
      | some w =>
        have hvw : v ∈ M.branch w := of_decide_eq_true (by simpa using List.find?_some hf)
        constructor
        · intro hwu; have : w = u := Fin.ext hwu; exact this ▸ hvw
        · intro hvu
          by_contra hne
          exact Finset.disjoint_left.mp (M.branch_disjoint w u (fun h => hne (congrArg Fin.val h)))
            hvw hvu
    have hcls_ge_iff : ∀ (v : ℕ) (hv : v < H.n),
        ¬ (cls.getD v R.graph.n < R.graph.n) ↔ ∀ u : Fin R.graph.n, v ∉ M.branch u := by
      intro v hv
      constructor
      · intro hge u hvu
        have := (hcls_iff v hv R.graph.n u).mpr hvu; have := u.2; wr_omega
      · intro hnone hlt
        exact hnone ⟨cls.getD v R.graph.n, hlt⟩ ((hcls_iff v hv R.graph.n ⟨_, hlt⟩).mp rfl)
    refine ⟨cls, hcls_mem, ?_⟩
    simp only [assignIsRowModel, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
      List.any_eq_true, adjBool_eq_true_iff]
    refine ⟨⟨⟨hcls_len, fun i hi => ?_⟩, fun u hu => ?_⟩, fun e he => ?_⟩
    · have hiH : i < H.n := by wr_omega
      have hlab_iff : ∀ (u : Fin R.graph.n), i ∈ R.labels.getD u.1 [] ↔ i ∈ M.branch u := by
        intro u
        have h := Finset.ext_iff.mp (M.branch_inter_names u) i
        simp only [ConcreteRow.toRow, Finset.mem_inter, List.mem_toFinset, List.mem_range,
          List.mem_map] at h
        constructor
        · intro hmem
          have h1 : i ∈ M.branch u ∧ i < a := h.mpr ⟨i, hmem, by
            rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_range]⟩
          exact h1.1
        · intro hmem
          obtain ⟨j, hj, hjeq⟩ := h.mp ⟨hmem, hi⟩
          have hja : j < a := (hR.2.2.1 u.1 u.2).2 j hj
          rw [List.getD_eq_getElem _ _ (by simp [hja]), List.getElem_range] at hjeq
          exact hjeq ▸ hj
      split_ifs with hlt
      · rw [List.contains_iff_mem]
        exact (hlab_iff ⟨cls.getD i R.graph.n, hlt⟩).mpr ((hcls_iff i hiH R.graph.n ⟨_, hlt⟩).mp rfl)
      · rw [List.all_eq_true]
        intro u hu
        have hu' : u < R.graph.n := List.mem_range.mp hu
        simp only [Bool.not_eq_true', Bool.eq_false_iff]
        intro hmem
        exact (hcls_ge_iff i hiH).mp hlt ⟨u, hu'⟩ ((hlab_iff ⟨u, hu'⟩).mp (List.contains_iff_mem.mp hmem))
    · rw [branchConnectedBool_eq_true_iff]
      have heq : ((Finset.range H.n).filter fun v => cls.getD v (u + 1) = u) = M.branch ⟨u, hu⟩ := by
        ext v; simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hv, hcv⟩; exact (hcls_iff v hv (u + 1) ⟨u, hu⟩).mp hcv
        · intro hvM
          have hv := M.branch_subset ⟨u, hu⟩ v hvM
          exact ⟨hv, (hcls_iff v hv (u + 1) ⟨u, hu⟩).mpr hvM⟩
      rw [heq]; exact M.branch_connected ⟨u, hu⟩
    · have hlt := hR.1.1 e he
      have hne := hR.1.2.1 e he
      have hadjR : (R.toRow (List.range a) List.nodup_range (by simpa using hR)).graph.Adj
          ⟨e.1, hlt.1⟩ ⟨e.2, hlt.2⟩ := ⟨hne, e, he, Or.inl ⟨rfl, rfl⟩⟩
      obtain ⟨x, hx, y, hy, hxy⟩ := M.exists_adj_join hadjR
      have hxH := M.branch_subset ⟨e.1, hlt.1⟩ x hx
      have hyH := M.branch_subset ⟨e.2, hlt.2⟩ y hy
      exact ⟨x, hxH, (hcls_iff x hxH R.graph.n ⟨e.1, hlt.1⟩).mpr hx,
        y, hyH, (hcls_iff y hyH R.graph.n ⟨e.2, hlt.2⟩).mpr hy, hxy⟩

/-- Candidate simple graph on `n` vertices selected from `allPairs n` by a 0/1 list `bits`. -/
def graphOfBits (n : ℕ) (bits : List ℕ) : Graph where
  n := n
  edges := selectByBits (allPairs n) bits

private lemma selectByBits_sublist {α : Type*} : ∀ (l : List α) (bits : List ℕ),
    (selectByBits l bits).Sublist l
  | [], _ => List.Sublist.slnil
  | _ :: _, [] => List.nil_sublist _
  | a :: t, b :: bs => by
    unfold selectByBits
    split_ifs
    · exact (selectByBits_sublist t bs).cons_cons a
    · exact (selectByBits_sublist t bs).cons a

theorem graphOfBits_isSimple (n : ℕ) (bits : List ℕ) : (graphOfBits n bits).IsSimple := by
  have hsub := selectByBits_sublist (allPairs n) bits
  have hnd := (allPairs_nodup n).sublist hsub
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    have hlt := mem_completeGraph_edges_iff.mp (hsub.subset he)
    exact ⟨Nat.lt_trans hlt.1 hlt.2, hlt.2⟩
  · intro e he
    have hlt := mem_completeGraph_edges_iff.mp (hsub.subset he); wr_omega
  · refine List.Nodup.map_on ?_ hnd
    intro e1 he1 e2 he2 hsym
    have h1 := mem_completeGraph_edges_iff.mp (hsub.subset he1)
    have h2 := mem_completeGraph_edges_iff.mp (hsub.subset he2)
    rcases Sym2.eq_iff.mp hsym with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext ha hb
    · wr_omega

/-- If two graphs have the same vertex count and adjacency relation, they realize the same rows. -/
theorem hasModel_congr_adj {G₁ G₂ : Graph} {X : Finset ℕ} {R : Row X}
    (hn : G₁.n = G₂.n) (hadj : G₁.adj = G₂.adj) : R.HasModel G₁ ↔ R.HasModel G₂ := by
  have hdir : ∀ {A B : Graph}, A.n = B.n → A.adj = B.adj → R.HasModel A → R.HasModel B := by
    intro A B hABn hABa ⟨M⟩
    refine ⟨RowModel.mkOfAdj M.branch (fun u v hv => hABn ▸ M.branch_subset u v hv)
      (fun u => by simpa [Graph.IsConnectedSet, hABa] using M.branch_connected u)
      M.branch_disjoint M.branch_inter_names
      (fun u v huv => by
        obtain ⟨a, ha, b, hb, hab⟩ := M.exists_adj_join huv
        exact ⟨a, ha, b, hb, hABa ▸ hab⟩)⟩
  exact ⟨hdir hn hadj, hdir hn.symm hadj.symm⟩

/-- Every valid graph `H` has the exact same vertex count and adjacency relation as
`graphOfBits H.n bits` for some `bits ∈ allLists 2 (allPairs H.n).length`. -/
theorem exists_bits_adj_eq {H : Graph} (hH : H.IsValid) :
    ∃ bits ∈ allLists 2 (allPairs H.n).length,
      (graphOfBits H.n bits).adj = H.adj := by
  let bits : List ℕ := (allPairs H.n).map fun e => if folioAdjBool H e.1 e.2 then 1 else 0
  have hbits_mem : bits ∈ allLists 2 (allPairs H.n).length := by
    rw [mem_allLists_iff_exact]
    refine ⟨by simp [bits], fun x hx => ?_⟩
    simp only [bits, List.mem_map] at hx
    rcases hx with ⟨_, _, rfl⟩; split_ifs <;> wr_omega
  have hsel : ∀ (l : List (ℕ × ℕ)),
      selectByBits l (l.map fun e => if folioAdjBool H e.1 e.2 then 1 else 0) =
        l.filter fun e => folioAdjBool H e.1 e.2 := by
    intro l; induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.map_cons, selectByBits, List.filter_cons]
      cases h : folioAdjBool H a.1 a.2 <;> simp [ih]
  refine ⟨bits, hbits_mem, ?_⟩
  ext x y
  simp only [graphOfBits, Graph.adj, bits, hsel]
  constructor
  · rintro ⟨hne, e, he, hj⟩
    rw [List.mem_filter] at he
    have hadj := adjBool_eq_true_iff.mp he.2
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact hadj.symm
  · intro hadj
    have hlt := hH.adj_lt hadj
    have hne : x ≠ y := hadj.1
    have hmem : (min x y, max x y) ∈ (allPairs H.n).filter fun e => folioAdjBool H e.1 e.2 := by
      rw [List.mem_filter]
      refine ⟨mem_completeGraph_edges_iff.mpr ⟨by wr_omega, by wr_omega⟩, adjBool_eq_true_iff.mpr ?_⟩
      by_cases hxy : x ≤ y
      · rwa [min_eq_left hxy, max_eq_right hxy]
      · rw [min_eq_right (by wr_omega), max_eq_left (by wr_omega)]; exact SimpleGraph.adj_symm H.adj hadj
    refine ⟨hne, (min x y, max x y), hmem, ?_⟩
    by_cases hxy : x ≤ y
    · exact Or.inl ⟨min_eq_left hxy, max_eq_right hxy⟩
    · exact Or.inr ⟨min_eq_right (by wr_omega), max_eq_left (by wr_omega)⟩

/-- Check whether candidate graph `H` matches the target canonical row-model vector `vec` for
`allCanonicalRowSpecs a d` (used in Lemma 14.1's recursion at general detail `d`, via
`KPSLemma613Statement` from `RowsOrCliqueDefs.lean`). -/
def matchesFolio (a d : ℕ) (vec : List Bool) (H : Graph) : Bool :=
  (List.range (allCanonicalRowSpecs a d).length).all fun idx =>
    match (allCanonicalRowSpecs a d)[idx]? with
    | some spec => rowHasModelBool H a spec.toConcreteRow == vec.getD idx false
    | none => true

/-- Check whether candidate graph `H` matches the target named adjacency matrix `adjMat` on
`{0, …, a - 1}` and the target canonical row-model vector `vec` for `allCanonicalRowSpecs a d`. -/
def matchesFolioAndAdj (a d : ℕ) (vec : List Bool) (adjMat : ℕ → ℕ → Bool) (H : Graph) : Bool :=
  ((List.range a).all fun i => (List.range a).all fun j => folioAdjBool H i j == adjMat i j) &&
  matchesFolio a d vec H

/-- Bridge: `(R.toRow (List.range a) ...).HasModel H` agrees with `(R.toRow X ...).map idxOf` in `H`. -/
theorem concreteRow_hasModel_range_iff_map_idxOf {H : Graph} {X : List ℕ} (hnd : X.Nodup)
    {R : ConcreteRow} (hR : R.IsValid X.length) :
    (R.toRow (List.range X.length) List.nodup_range (by simpa using hR)).HasModel H ↔
      ((R.toRow X hnd hR).map (fun v => X.idxOf v) (injOn_idxOf_toFinset hnd)).HasModel H := by
  have himg : X.toFinset.image (fun v => X.idxOf v) = (List.range X.length).toFinset := by
    ext i
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_range]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact List.idxOf_lt_length_of_mem hv
    · intro hi
      exact ⟨X.getD i 0, by rw [List.getD_eq_getElem X 0 hi]; exact List.getElem_mem hi,
        idxOf_getD_of_nodup hnd hi⟩
  have hlbl : ∀ u : Fin R.graph.n,
      ((R.toRow X hnd hR).map (fun v => X.idxOf v) (injOn_idxOf_toFinset hnd)).label u =
      (R.toRow (List.range X.length) List.nodup_range (by simpa using hR)).label u := by
    intro u; ext i
    simp only [Row.map, ConcreteRow.toRow, Finset.mem_image, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      have hjl : j < X.length := (hR.2.2.1 u.1 u.2).2 j hj
      rw [idxOf_getD_of_nodup hnd hjl]
      exact ⟨j, hj, by rw [List.getD_eq_getElem _ _ (by simp [hjl]), List.getElem_range]⟩
    · rintro ⟨j, hj, hjeq⟩
      have hjl : j < X.length := (hR.2.2.1 u.1 u.2).2 j hj
      rw [List.getD_eq_getElem _ _ (by simp [hjl]), List.getElem_range] at hjeq
      subst hjeq
      exact ⟨X.getD j 0, ⟨j, hj, rfl⟩, idxOf_getD_of_nodup hnd hjl⟩
  constructor <;> rintro ⟨M⟩ <;> refine ⟨⟨M.branch, M.branch_subset, M.branch_connected,
    M.branch_disjoint, fun u => ?_, M.has_join⟩⟩
  · have hm := M.branch_inter_names u
    calc M.branch u ∩ Finset.image (fun v => X.idxOf v) X.toFinset
        = M.branch u ∩ (List.range X.length).toFinset := congrArg (M.branch u ∩ ·) himg
      _ = (R.toRow (List.range X.length) List.nodup_range (by simpa using hR)).label u := hm
      _ = ((R.toRow X hnd hR).map (fun v => X.idxOf v) (injOn_idxOf_toFinset hnd)).label u := (hlbl u).symm
  · have hm := M.branch_inter_names u
    calc M.branch u ∩ (List.range X.length).toFinset
        = M.branch u ∩ Finset.image (fun v => X.idxOf v) X.toFinset := congrArg (M.branch u ∩ ·) himg.symm
      _ = ((R.toRow X hnd hR).map (fun v => X.idxOf v) (injOn_idxOf_toFinset hnd)).label u := hm
      _ = (R.toRow (List.range X.length) List.nodup_range (by simpa using hR)).label u := hlbl u

/-- **Bounded simple replacement preserving both named adjacencies and detail-0 folio (hence
terminal partitions) from `KPSLemma613Statement` alone:**
starting from a detail-0 folio-preserver `H₀` of order `≤ f (|X|, 0)`, subdividing each spurious
named edge `i - j` (where `¬ G.adj X[i] X[j]`) preserves the detail-0 folio (since every branch of
a detail-0 row contains a named vertex, so a degree-2 unnamed vertex cannot form an unlabeled branch)
and adds at most `|X|^2` vertices; then adding every missing named edge of `G[X]` preserves the
detail-0 folio by Lemma 14.2 (`lemma_14_2_folio`). -/
theorem exists_bounded_simple_folio0_and_adj_of_kps613
    {f : ℕ × ℕ → ℕ}
    (hf : ∀ (G : Graph) (X : List ℕ) (hnd : X.Nodup) (d : ℕ),
      G.IsValid → (∀ v ∈ X, v < G.n) →
      ∃ H : Graph, H.IsValid ∧ X.length ≤ H.n ∧ H.n ≤ f (X.length, d) ∧
        folioVia H X.toFinset (fun v => X.idxOf v) (injOn_idxOf_toFinset hnd) d =
          folio G X.toFinset d)
    {G : Graph} {X : List ℕ} (hnd : X.Nodup) (hG : G.IsValid) (hX : ∀ v ∈ X, v < G.n) :
    ∃ H : Graph,
      H.IsSimple ∧ X.length ≤ H.n ∧ H.n ≤ f (X.length, 0) + X.length * X.length ∧
      (∀ i < X.length, ∀ j < X.length, H.adj.Adj i j ↔ G.adj.Adj (X.getD i 0) (X.getD j 0)) ∧
      folioVia H X.toFinset (fun v => X.idxOf v) (injOn_idxOf_toFinset hnd) 0 =
        folio G X.toFinset 0 := by
  let a := X.length
  obtain ⟨H₀, hH₀_v, hH₀_ge, hH₀_le, hH₀_fol⟩ := hf G X hnd 0 hG hX
  let spurious : List (ℕ × ℕ) :=
    (allPairs a).filter fun p => folioAdjBool H₀ p.1 p.2 && !folioAdjBool G (X.getD p.1 0) (X.getD p.2 0)
  have hsp_mem : ∀ k < spurious.length,
      (spurious.getD k (0, 0)).1 < (spurious.getD k (0, 0)).2 ∧
      (spurious.getD k (0, 0)).2 < a ∧
      H₀.adj.Adj (spurious.getD k (0, 0)).1 (spurious.getD k (0, 0)).2 ∧
      ¬ G.adj.Adj (X.getD (spurious.getD k (0, 0)).1 0) (X.getD (spurious.getD k (0, 0)).2 0) := by
    intro k hk
    have hm : spurious.getD k (0, 0) ∈ spurious := by
      rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
    rw [List.mem_filter] at hm
    have hp := mem_completeGraph_edges_iff.mp hm.1
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hm
    exact ⟨hp.1, hp.2, adjBool_eq_true_iff.mp hm.2.1,
      fun h => by rw [adjBool_eq_true_iff.mpr h] at hm; exact Bool.noConfusion hm.2.2⟩
  have hsp_len : spurious.length ≤ a * a := by
    have h1 : spurious.length ≤ (allPairs a).length := List.length_filter_le _ _
    have h2 : (allPairs a).length ≤ a * a := by
      unfold allPairs completeGraph
      calc ((List.range a).flatMap fun u =>
            (List.range a).filterMap fun v => if u < v then some (u, v) else none).length
          ≤ (List.range a).length * a := by
            rw [List.length_flatMap]
            calc ((List.range a).map fun u =>
                  ((List.range a).filterMap fun v => if u < v then some (u, v) else none).length).sum
                ≤ ((List.range a).map fun _ => a).sum := by
                  apply List.sum_le_sum; intro u _
                  exact le_trans (List.length_filterMap_le _ _) (by simp)
              _ = (List.range a).length * a := by simp [List.map_const', List.sum_replicate]
        _ = a * a := by simp
    wr_omega
  -- Step 1: subdivide every spurious named edge of `H₀`.
  let H₁ : Graph :=
    { n := H₀.n + spurious.length
      edges :=
        (H₀.edges.filter fun e => !(e.1 < a && e.2 < a && !folioAdjBool G (X.getD e.1 0) (X.getD e.2 0))) ++
        (List.range spurious.length).flatMap fun k =>
          [((spurious.getD k (0, 0)).1, H₀.n + k), (H₀.n + k, (spurious.getD k (0, 0)).2)] }
  have hH₁_v : H₁.IsValid := by
    intro e he
    change e.1 < H₀.n + spurious.length ∧ e.2 < H₀.n + spurious.length
    rcases List.mem_append.mp he with h1 | h2
    · have hlt := hH₀_v e (List.mem_filter.mp h1).1; exact ⟨by wr_omega, by wr_omega⟩
    · obtain ⟨k, hk, hmem⟩ := List.mem_flatMap.mp h2
      have hk' := List.mem_range.mp hk
      have hsp := hsp_mem k hk'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> exact ⟨by wr_omega, by wr_omega⟩
  have hH₁_adj_old : ∀ x < H₀.n, ∀ y < H₀.n,
      H₁.adj.Adj x y ↔
        H₀.adj.Adj x y ∧ ¬(x < a ∧ y < a ∧ ¬ G.adj.Adj (X.getD x 0) (X.getD y 0)) := by
    intro x hx y hy
    constructor
    · rintro ⟨hne, e, he, hj⟩
      rcases List.mem_append.mp he with h1 | h2
      · rw [List.mem_filter] at h1
        have hbad : ¬(e.1 < a ∧ e.2 < a ∧ ¬ G.adj.Adj (X.getD e.1 0) (X.getD e.2 0)) := by
          intro ⟨h1a, h2a, hng⟩
          have hf := h1.2
          simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false',
            decide_eq_false_iff_not, adjBool_eq_true_iff] at hf
          rcases hf with (h | h) | h <;> first | wr_omega | exact hng h
        refine ⟨⟨hne, e, h1.1, hj⟩, ?_⟩
        rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hbad
        · intro ⟨hxa, hya, hng⟩
          exact hbad ⟨hya, hxa, fun h => hng (SimpleGraph.adj_symm G.adj h)⟩
      · exfalso
        obtain ⟨k, _, hmem⟩ := List.mem_flatMap.mp h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> wr_omega
    · rintro ⟨⟨hne, e, he, hj⟩, hok⟩
      refine ⟨hne, e, List.mem_append_left _ (List.mem_filter.mpr ⟨he, ?_⟩), hj⟩
      by_contra hfl
      have hfl' : (e.1 < a && e.2 < a && !folioAdjBool G (X.getD e.1 0) (X.getD e.2 0)) = true := by
        cases hb : (decide (e.1 < a) && decide (e.2 < a) && !folioAdjBool G (X.getD e.1 0) (X.getD e.2 0)) <;>
          simp_all
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hfl'
      have hng : ¬ G.adj.Adj (X.getD e.1 0) (X.getD e.2 0) :=
        fun h => by rw [adjBool_eq_true_iff.mpr h] at hfl'; exact Bool.noConfusion hfl'.2
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hok ⟨hfl'.1.1, hfl'.1.2, hng⟩
      · exact hok ⟨hfl'.1.2, hfl'.1.1, fun h => hng (SimpleGraph.adj_symm G.adj h)⟩
  have hH₁_adj_new : ∀ x < H₀.n, ∀ k < spurious.length,
      H₁.adj.Adj x (H₀.n + k) ↔
        x = (spurious.getD k (0, 0)).1 ∨ x = (spurious.getD k (0, 0)).2 := by
    intro x hx k hk
    constructor
    · rintro ⟨_, e, he, hj⟩
      rcases List.mem_append.mp he with h1 | h2
      · have := hH₀_v e (List.mem_filter.mp h1).1
        rcases hj with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> wr_omega
      · obtain ⟨k', hk', hmem⟩ := List.mem_flatMap.mp h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> rcases hj with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · dsimp only at h1' h2'; have hk'k : k' = k := by wr_omega
          rw [hk'k] at h1'; exact Or.inl h1'.symm
        · dsimp only at h1' h2'; wr_omega
        · dsimp only at h1' h2'; wr_omega
        · dsimp only at h1' h2'; have hk'k : k' = k := by wr_omega
          rw [hk'k] at h2'; exact Or.inr h2'.symm
    · intro hEq
      have hne : x ≠ H₀.n + k := by wr_omega
      rcases hEq with rfl | rfl
      · refine ⟨hne, ((spurious.getD k (0, 0)).1, H₀.n + k), List.mem_append_right _ ?_, Or.inl ⟨rfl, rfl⟩⟩
        exact List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, by simp⟩
      · refine ⟨hne, (H₀.n + k, (spurious.getD k (0, 0)).2), List.mem_append_right _ ?_, Or.inr ⟨rfl, rfl⟩⟩
        exact List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, by simp⟩
  have hH₁_no_new_new : ∀ k₁ k₂, ¬ H₁.adj.Adj (H₀.n + k₁) (H₀.n + k₂) := by
    rintro k₁ k₂ ⟨_, e, he, hj⟩
    rcases List.mem_append.mp he with h1 | h2
    · have := hH₀_v e (List.mem_filter.mp h1).1
      rcases hj with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> wr_omega
    · obtain ⟨k, hk, hmem⟩ := List.mem_flatMap.mp h2
      have hsp := hsp_mem k (List.mem_range.mp hk)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> rcases hj with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> wr_omega
  -- Helper: any edge `x - y` of `H₀` missing from `H₁` is in `spurious`.
  have hex_spurious : ∀ x y, H₀.adj.Adj x y → ¬ H₁.adj.Adj x y →
      ∃ k < spurious.length,
        (x = (spurious.getD k (0, 0)).1 ∧ y = (spurious.getD k (0, 0)).2) ∨
        (x = (spurious.getD k (0, 0)).2 ∧ y = (spurious.getD k (0, 0)).1) := by
    intro x y hxy hno
    have hlt := hH₀_v.adj_lt hxy
    have hbad : x < a ∧ y < a ∧ ¬ G.adj.Adj (X.getD x 0) (X.getD y 0) := by
      by_contra hok; exact hno ((hH₁_adj_old x hlt.1 y hlt.2).mpr ⟨hxy, hok⟩)
    have hne : x ≠ y := hxy.1
    have hmem : (min x y, max x y) ∈ spurious := by
      rw [List.mem_filter]
      refine ⟨mem_completeGraph_edges_iff.mpr ⟨by wr_omega, by wr_omega⟩, ?_⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, adjBool_eq_true_iff]
      by_cases hle : x ≤ y
      · rw [min_eq_left hle, max_eq_right hle]
        exact ⟨hxy, fun h => hbad.2.2 (adjBool_eq_true_iff.mp h)⟩
      · rw [min_eq_right (by wr_omega), max_eq_left (by wr_omega)]
        exact ⟨SimpleGraph.adj_symm H₀.adj hxy,
          fun h => hbad.2.2 (SimpleGraph.adj_symm G.adj (adjBool_eq_true_iff.mp h))⟩
    obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmem
    refine ⟨k, hk, ?_⟩
    rw [List.getD_eq_getElem _ _ hk, hkeq]
    by_cases hle : x ≤ y
    · exact Or.inl ⟨(min_eq_left hle).symm, (max_eq_right hle).symm⟩
    · exact Or.inr ⟨(max_eq_left (by wr_omega)).symm, (min_eq_right (by wr_omega)).symm⟩
  -- `folioVia H₁ X ... 0 = folioVia H₀ X ... 0`.
  have hH₁_fol : folioVia H₁ X.toFinset (fun v => X.idxOf v) (injOn_idxOf_toFinset hnd) 0 =
      folioVia H₀ X.toFinset (fun v => X.idxOf v) (injOn_idxOf_toFinset hnd) 0 := by
    have himg : X.toFinset.image (fun v => X.idxOf v) = Finset.range a := by
      ext i; simp only [Finset.mem_image, List.mem_toFinset, Finset.mem_range]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact List.idxOf_lt_length_of_mem hv
      · intro hi; exact ⟨X.getD i 0, by rw [List.getD_eq_getElem X 0 hi]; exact List.getElem_mem hi,
          idxOf_getD_of_nodup hnd hi⟩
    rw [folioVia_eq_iff]
    intro R hdet0
    have hlbl_ne : ∀ u : Fin R.n, (R.label u).Nonempty := by
      intro u; by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hpos : 0 < R.detail :=
        Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hemp⟩⟩
      wr_omega
    let R' := R.map (fun v => X.idxOf v) (injOn_idxOf_toFinset hnd)
    constructor
    · -- `H₁ → H₀`: intersect every branch with `Finset.range H₀.n`.
      rintro ⟨M⟩
      let B₀ (u : Fin R'.n) : Finset ℕ := M.branch u ∩ Finset.range H₀.n
      have hB₀_ne : ∀ u : Fin R'.n, (B₀ u).Nonempty := by
        intro u
        obtain ⟨v, hv⟩ := hlbl_ne u
        have hvX : v ∈ X.toFinset := R.label_subset u hv
        have hilt : X.idxOf v < a := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hvX)
        have hmem_lbl : X.idxOf v ∈ R'.label u := Finset.mem_image.mpr ⟨v, hv, rfl⟩
        have hmem_br : X.idxOf v ∈ M.branch u :=
          (Finset.mem_inter.mp ((M.branch_inter_names u).symm ▸ hmem_lbl)).1
        exact ⟨X.idxOf v, Finset.mem_inter.mpr ⟨hmem_br, Finset.mem_range.mpr (by wr_omega)⟩⟩
      refine ⟨RowModel.mkOfAdj B₀ (fun u v hv => Finset.mem_range.mp (Finset.mem_inter.mp hv).2) ?_ ?_ ?_ ?_⟩
      · intro u
        have : Nonempty (B₀ u : Set ℕ) := (hB₀_ne u).to_subtype
        refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
        have hxM : x ∈ M.branch u := (Finset.mem_inter.mp hx).1
        have hyM : y ∈ M.branch u := (Finset.mem_inter.mp hy).1
        obtain ⟨w⟩ := (M.branch_connected u).preconnected ⟨x, hxM⟩ ⟨y, hyM⟩
        -- Strong induction on walk length removes all degree-2 subdividing vertices `H₀.n + k`.
        suffices hwalk : ∀ (len : ℕ) (p q : (M.branch u : Set ℕ))
            (wp : (H₁.adj.induce (M.branch u : Set ℕ)).Walk p q),
            wp.length ≤ len →
            ∀ (hp : p.1 < H₀.n) (hq : q.1 < H₀.n),
              (H₀.adj.induce (B₀ u : Set ℕ)).Reachable
                ⟨p.1, Finset.mem_inter.mpr ⟨p.2, Finset.mem_range.mpr hp⟩⟩
                ⟨q.1, Finset.mem_inter.mpr ⟨q.2, Finset.mem_range.mpr hq⟩⟩ by
          exact hwalk w.length ⟨x, hxM⟩ ⟨y, hyM⟩ w le_rfl
            (Finset.mem_range.mp (Finset.mem_inter.mp hx).2)
            (Finset.mem_range.mp (Finset.mem_inter.mp hy).2)
        intro len
        induction len with
        | zero =>
          intro p q wp hlen hp hq
          cases wp with
          | nil => exact SimpleGraph.Reachable.refl _
          | cons _ _ => simp at hlen
        | succ len ih =>
          intro p q wp hlen hp hq
          cases wp with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons p z q hpz w' =>
            by_cases hz : z.1 < H₀.n
            · have hstep : (H₀.adj.induce (B₀ u : Set ℕ)).Adj
                  ⟨p.1, Finset.mem_inter.mpr ⟨p.2, Finset.mem_range.mpr hp⟩⟩
                  ⟨z.1, Finset.mem_inter.mpr ⟨z.2, Finset.mem_range.mpr hz⟩⟩ :=
                ((hH₁_adj_old p.1 hp z.1 hz).mp hpz).1
              exact hstep.reachable.trans (ih z q w' (by simp at hlen; wr_omega) hz hq)
            · have hzlt : z.1 < H₀.n + spurious.length := (hH₁_v.adj_lt hpz).2
              let k := z.1 - H₀.n
              have hk : k < spurious.length := by wr_omega
              have hzk : z.1 = H₀.n + k := by wr_omega
              have hp_end := (hH₁_adj_new p.1 hp k hk).mp (hzk ▸ hpz)
              cases w' with
              | nil => wr_omega
              | @cons _ t _ hzt w'' =>
                have ht : t.1 < H₀.n := by
                  by_contra hge
                  exact hH₁_no_new_new k (t.1 - H₀.n)
                    (by rw [← hzk, show H₀.n + (t.1 - H₀.n) = t.1 by wr_omega]; exact hzt)
                have ht_end := (hH₁_adj_new t.1 ht k hk).mp (hzk ▸ SimpleGraph.adj_symm H₁.adj hzt)
                have hreach := ih t q w'' (by simp at hlen; wr_omega) ht hq
                by_cases hpt : p.1 = t.1
                · convert hreach using 1; exact Subtype.ext hpt
                · have hsp := hsp_mem k hk
                  have hadj_pt : (H₀.adj.induce (B₀ u : Set ℕ)).Adj
                      ⟨p.1, Finset.mem_inter.mpr ⟨p.2, Finset.mem_range.mpr hp⟩⟩
                      ⟨t.1, Finset.mem_inter.mpr ⟨t.2, Finset.mem_range.mpr ht⟩⟩ := by
                    rcases hp_end with h1 | h1 <;> rcases ht_end with h2 | h2
                    · exact absurd (h1.trans h2.symm) hpt
                    · change H₀.adj.Adj p.1 t.1; rw [h1, h2]; exact hsp.2.2.1
                    · change H₀.adj.Adj p.1 t.1; rw [h1, h2]; exact SimpleGraph.adj_symm H₀.adj hsp.2.2.1
                    · exact absurd (h1.trans h2.symm) hpt
                  exact SimpleGraph.Adj.reachable hadj_pt |>.trans hreach
      · intro u v huv
        exact (M.branch_disjoint u v huv).mono Finset.inter_subset_left Finset.inter_subset_left
      · intro u
        ext x
        simp only [B₀, Finset.mem_inter, Finset.mem_range]
        constructor
        · rintro ⟨⟨hxM, _⟩, hxImg⟩
          exact (M.branch_inter_names u) ▸ Finset.mem_inter.mpr ⟨hxM, hxImg⟩
        · intro hxLbl
          have hmem := (M.branch_inter_names u).symm ▸ hxLbl
          obtain ⟨hxM, hxImg⟩ := Finset.mem_inter.mp hmem
          have hxa : x < a := Finset.mem_range.mp (himg ▸ hxImg)
          exact ⟨⟨hxM, by wr_omega⟩, hxImg⟩
      · intro u v huv
        obtain ⟨x, hx, y, hy, hxy⟩ := M.exists_adj_join huv
        have hlt : x < H₀.n + spurious.length ∧ y < H₀.n + spurious.length := hH₁_v.adj_lt hxy
        by_cases hx0 : x < H₀.n
        · by_cases hy0 : y < H₀.n
          · exact ⟨x, Finset.mem_inter.mpr ⟨hx, Finset.mem_range.mpr hx0⟩,
              y, Finset.mem_inter.mpr ⟨hy, Finset.mem_range.mpr hy0⟩,
              ((hH₁_adj_old x hx0 y hy0).mp hxy).1⟩
          · let k := y - H₀.n
            have hk : k < spurious.length := by wr_omega
            have hyk : y = H₀.n + k := by wr_omega
            have hx_end := (hH₁_adj_new x hx0 k hk).mp (hyk ▸ hxy)
            obtain ⟨z₀, hz₀⟩ := hB₀_ne v
            have hz₀M : z₀ ∈ M.branch v := (Finset.mem_inter.mp hz₀).1
            have hz₀0 : z₀ < H₀.n := Finset.mem_range.mp (Finset.mem_inter.mp hz₀).2
            obtain ⟨w⟩ := (M.branch_connected v).preconnected ⟨y, hy⟩ ⟨z₀, hz₀M⟩
            cases w with
            | nil => wr_omega
            | @cons _ t _ hyt _ =>
              have ht0 : t.1 < H₀.n := by
                by_contra hge
                exact hH₁_no_new_new k (t.1 - H₀.n)
                  (by rw [← hyk, show H₀.n + (t.1 - H₀.n) = t.1 by wr_omega]; exact hyt)
              have ht_end := (hH₁_adj_new t.1 ht0 k hk).mp (hyk ▸ SimpleGraph.adj_symm H₁.adj hyt)
              have hxt : x ≠ t.1 := fun h =>
                Finset.disjoint_left.mp (M.branch_disjoint u v (R'.graph.ne_of_adj huv)) hx (h ▸ t.2)
              have hsp := hsp_mem k hk
              have hadj_xt : H₀.adj.Adj x t.1 := by
                rcases hx_end with h1 | h1 <;> rcases ht_end with h2 | h2
                · exact absurd (h1.trans h2.symm) hxt
                · rw [h1, h2]; exact hsp.2.2.1
                · rw [h1, h2]; exact SimpleGraph.adj_symm H₀.adj hsp.2.2.1
                · exact absurd (h1.trans h2.symm) hxt
              exact ⟨x, Finset.mem_inter.mpr ⟨hx, Finset.mem_range.mpr hx0⟩,
                t.1, Finset.mem_inter.mpr ⟨t.2, Finset.mem_range.mpr ht0⟩, hadj_xt⟩
        · have hy0 : y < H₀.n := by
            by_contra hge
            exact hH₁_no_new_new (x - H₀.n) (y - H₀.n)
              (by rw [show H₀.n + (x - H₀.n) = x by wr_omega, show H₀.n + (y - H₀.n) = y by wr_omega]; exact hxy)
          let k := x - H₀.n
          have hk : k < spurious.length := by wr_omega
          have hxk : x = H₀.n + k := by wr_omega
          have hy_end := (hH₁_adj_new y hy0 k hk).mp (hxk ▸ SimpleGraph.adj_symm H₁.adj hxy)
          obtain ⟨z₀, hz₀⟩ := hB₀_ne u
          have hz₀M : z₀ ∈ M.branch u := (Finset.mem_inter.mp hz₀).1
          have hz₀0 : z₀ < H₀.n := Finset.mem_range.mp (Finset.mem_inter.mp hz₀).2
          obtain ⟨w⟩ := (M.branch_connected u).preconnected ⟨x, hx⟩ ⟨z₀, hz₀M⟩
          cases w with
          | nil => wr_omega
          | @cons _ t _ hxt _ =>
            have ht0 : t.1 < H₀.n := by
              by_contra hge
              exact hH₁_no_new_new k (t.1 - H₀.n)
                (by rw [← hxk, show H₀.n + (t.1 - H₀.n) = t.1 by wr_omega]; exact hxt)
            have ht_end := (hH₁_adj_new t.1 ht0 k hk).mp (hxk ▸ SimpleGraph.adj_symm H₁.adj hxt)
            have hty : t.1 ≠ y := fun h =>
              Finset.disjoint_left.mp (M.branch_disjoint u v (R'.graph.ne_of_adj huv)) t.2 (h ▸ hy)
            have hsp := hsp_mem k hk
            have hadj_ty : H₀.adj.Adj t.1 y := by
              rcases ht_end with h1 | h1 <;> rcases hy_end with h2 | h2
              · exact absurd (h1.trans h2.symm) hty
              · rw [h1, h2]; exact hsp.2.2.1
              · rw [h1, h2]; exact SimpleGraph.adj_symm H₀.adj hsp.2.2.1
              · exact absurd (h1.trans h2.symm) hty
            exact ⟨t.1, Finset.mem_inter.mpr ⟨t.2, Finset.mem_range.mpr ht0⟩,
              y, Finset.mem_inter.mpr ⟨hy, Finset.mem_range.mpr hy0⟩, hadj_ty⟩
    · -- `H₀ → H₁`: absorb each subdividing vertex `H₀.n + k` into the branch of `spurious[k].1`.
      rintro ⟨M⟩
      let B₁ (u : Fin R'.n) : Finset ℕ :=
        M.branch u ∪
          ((Finset.range spurious.length).filter fun k => (spurious.getD k (0, 0)).1 ∈ M.branch u).image
            (H₀.n + ·)
      refine ⟨RowModel.mkOfAdj B₁ ?_ ?_ ?_ ?_ ?_⟩
      · intro u v hv
        rcases Finset.mem_union.mp hv with h1 | h2
        · have := M.branch_subset u v h1; exact Nat.lt_of_lt_of_le this (Nat.le_add_right _ _)
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h2
          have hk' := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
          change H₀.n + k < H₀.n + spurious.length; wr_omega
      · intro u
        obtain ⟨x₀, hx₀⟩ := (M.branch_connected u).nonempty
        have hx₀' : x₀ ∈ B₁ u := Finset.mem_union_left _ hx₀
        have : Nonempty (B₁ u : Set ℕ) := ⟨⟨x₀, hx₀'⟩⟩
        -- Every `v ∈ B₁ u` reaches some vertex in `M.branch u`, and any `H₀`-edge in `M.branch u`
        -- is bridged in `B₁ u` either directly or via `H₀.n + k`.
        have hreach_old : ∀ a b : (M.branch u : Set ℕ),
            (H₁.adj.induce (B₁ u : Set ℕ)).Reachable
              ⟨a.1, Finset.mem_union_left _ a.2⟩ ⟨b.1, Finset.mem_union_left _ b.2⟩ := by
          intro a b
          obtain ⟨w⟩ := (M.branch_connected u).preconnected a b
          induction w with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons p q r hpq _ ih =>
            refine SimpleGraph.Reachable.trans ?_ ih
            by_cases h1 : H₁.adj.Adj p.1 q.1
            · exact SimpleGraph.Adj.reachable h1
            · obtain ⟨k, hk, hpair⟩ := hex_spurious p.1 q.1 hpq h1
              have hp0 := M.branch_subset u p.1 p.2
              have hq0 := M.branch_subset u q.1 q.2
              have hk_mem : H₀.n + k ∈ B₁ u := by
                refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, ?_⟩, rfl⟩)
                rcases hpair with ⟨h1', _⟩ | ⟨_, h2'⟩
                · exact h1' ▸ p.2
                · exact h2' ▸ q.2
              have hpk : (H₁.adj.induce (B₁ u : Set ℕ)).Adj ⟨p.1, Finset.mem_union_left _ p.2⟩ ⟨H₀.n + k, hk_mem⟩ :=
                (hH₁_adj_new p.1 hp0 k hk).mpr (by rcases hpair with ⟨h1', _⟩ | ⟨h1', _⟩ <;> simp [h1'])
              have hkq : (H₁.adj.induce (B₁ u : Set ℕ)).Adj ⟨H₀.n + k, hk_mem⟩ ⟨q.1, Finset.mem_union_left _ q.2⟩ :=
                SimpleGraph.adj_symm H₁.adj ((hH₁_adj_new q.1 hq0 k hk).mpr
                  (by rcases hpair with ⟨_, h2'⟩ | ⟨_, h2'⟩ <;> simp [h2']))
              exact SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable hpk) (SimpleGraph.Adj.reachable hkq)
        have hto_old : ∀ v : (B₁ u : Set ℕ),
            ∃ a : (M.branch u : Set ℕ),
              (H₁.adj.induce (B₁ u : Set ℕ)).Reachable v ⟨a.1, Finset.mem_union_left _ a.2⟩ := by
          intro ⟨v, hv⟩
          rcases Finset.mem_union.mp hv with h1 | h2
          · exact ⟨⟨v, h1⟩, SimpleGraph.Reachable.refl _⟩
          · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h2
            have hk' := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
            have h1m := (Finset.mem_filter.mp hk).2
            have h1lt := M.branch_subset u _ h1m
            have hadj : (H₁.adj.induce (B₁ u : Set ℕ)).Adj ⟨H₀.n + k, hv⟩ ⟨(spurious.getD k (0, 0)).1, Finset.mem_union_left _ h1m⟩ :=
              SimpleGraph.adj_symm H₁.adj ((hH₁_adj_new _ h1lt k hk').mpr (Or.inl rfl))
            exact ⟨⟨_, h1m⟩, SimpleGraph.Adj.reachable hadj⟩
        refine ⟨fun v₁ v₂ => ?_⟩
        obtain ⟨a₁, h1⟩ := hto_old v₁
        obtain ⟨a₂, h2⟩ := hto_old v₂
        exact h1.trans ((hreach_old a₁ a₂).trans h2.symm)
      · intro u v huv
        rw [Finset.disjoint_left]
        intro x hxu hxv
        rcases Finset.mem_union.mp hxu with hu1 | hu2 <;> rcases Finset.mem_union.mp hxv with hv1 | hv2
        · exact Finset.disjoint_left.mp (M.branch_disjoint u v huv) hu1 hv1
        · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv2
          have := M.branch_subset u _ hu1; wr_omega
        · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu2
          have := M.branch_subset v _ hv1; wr_omega
        · obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hu2
          obtain ⟨k₂, hk₂, hkeq⟩ := Finset.mem_image.mp hv2
          have : k₁ = k₂ := by wr_omega
          subst this
          exact Finset.disjoint_left.mp (M.branch_disjoint u v huv)
            (Finset.mem_filter.mp hk₁).2 (Finset.mem_filter.mp hk₂).2
      · intro u
        ext x
        simp only [B₁, Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hx1 | hx2, hxImg⟩
          · exact (M.branch_inter_names u) ▸ Finset.mem_inter.mpr ⟨hx1, hxImg⟩
          · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx2
            have hxa : H₀.n + k < a := Finset.mem_range.mp (himg ▸ hxImg); wr_omega
        · intro hxLbl
          obtain ⟨hxM, hxImg⟩ := Finset.mem_inter.mp ((M.branch_inter_names u).symm ▸ hxLbl)
          exact ⟨Or.inl hxM, hxImg⟩
      · intro u v huv
        obtain ⟨x, hx, y, hy, hxy⟩ := M.exists_adj_join huv
        by_cases h1 : H₁.adj.Adj x y
        · exact ⟨x, Finset.mem_union_left _ hx, y, Finset.mem_union_left _ hy, h1⟩
        · obtain ⟨k, hk, hpair⟩ := hex_spurious x y hxy h1
          have hx0 := M.branch_subset u x hx
          have hy0 := M.branch_subset v y hy
          rcases hpair with ⟨hx1, hy2⟩ | ⟨hx2, hy1⟩
          · have hk_u : H₀.n + k ∈ B₁ u :=
              Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr hk, hx1 ▸ hx⟩, rfl⟩)
            have hky : H₁.adj.Adj (H₀.n + k) y :=
              SimpleGraph.adj_symm H₁.adj ((hH₁_adj_new y hy0 k hk).mpr (Or.inr hy2))
            exact ⟨H₀.n + k, hk_u, y, Finset.mem_union_left _ hy, hky⟩
          · have hk_v : H₀.n + k ∈ B₁ v :=
              Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr hk, hy1 ▸ hy⟩, rfl⟩)
            have hxk : H₁.adj.Adj x (H₀.n + k) :=
              (hH₁_adj_new x hx0 k hk).mpr (Or.inr hx2)
            exact ⟨x, Finset.mem_union_left _ hx, H₀.n + k, hk_v, hxk⟩
  -- Step 2: add every missing named edge of `G[X]` to `H₁`, preserving detail-0 folio by Lemma
  -- 14.2.
  let H₂ : Graph :=
    { n := H₁.n
      edges := H₁.edges ++ (allPairs a).filter fun p => folioAdjBool G (X.getD p.1 0) (X.getD p.2 0) }
  have hH₂_v : H₂.IsValid := by
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact hH₁_v e h1
    · have hp := mem_completeGraph_edges_iff.mp (List.mem_filter.mp h2).1
      exact ⟨by change e.1 < H₀.n + spurious.length; wr_omega,
        by change e.2 < H₀.n + spurious.length; wr_omega⟩
  have hH₂_adj : ∀ x y, H₂.adj.Adj x y ↔
      H₁.adj.Adj x y ∨ (x < a ∧ y < a ∧ G.adj.Adj (X.getD x 0) (X.getD y 0)) := by
    intro x y
    constructor
    · rintro ⟨hne, e, he, hj⟩
      rcases List.mem_append.mp he with h1 | h2
      · exact Or.inl ⟨hne, e, h1, hj⟩
      · rw [List.mem_filter] at h2
        have hp := mem_completeGraph_edges_iff.mp h2.1
        have hg := adjBool_eq_true_iff.mp h2.2
        rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨by wr_omega, hp.2, hg⟩
        · exact Or.inr ⟨hp.2, by wr_omega, SimpleGraph.adj_symm G.adj hg⟩
    · rintro (⟨hne, e, he, hj⟩ | ⟨hx, hy, hg⟩)
      · exact ⟨hne, e, List.mem_append_left _ he, hj⟩
      · have hne : x ≠ y := fun h => by subst h; exact hg.1 rfl
        have hmem : (min x y, max x y) ∈ (allPairs a).filter fun p => folioAdjBool G (X.getD p.1 0) (X.getD p.2 0) := by
          rw [List.mem_filter]
          refine ⟨mem_completeGraph_edges_iff.mpr ⟨by wr_omega, by wr_omega⟩, adjBool_eq_true_iff.mpr ?_⟩
          by_cases hle : x ≤ y
          · rw [min_eq_left hle, max_eq_right hle]; exact hg
          · rw [min_eq_right (by wr_omega), max_eq_left (by wr_omega)]; exact SimpleGraph.adj_symm G.adj hg
        refine ⟨hne, (min x y, max x y), List.mem_append_right _ hmem, ?_⟩
        by_cases hle : x ≤ y
        · exact Or.inl ⟨min_eq_left hle, max_eq_right hle⟩
        · exact Or.inr ⟨min_eq_right (by wr_omega), max_eq_left (by wr_omega)⟩
  have hH₂_named : ∀ i < a, ∀ j < a, H₂.adj.Adj i j ↔ G.adj.Adj (X.getD i 0) (X.getD j 0) := by
    intro i hi j hj
    rw [hH₂_adj]
    constructor
    · rintro (h1 | ⟨_, _, hg⟩)
      · have h1' := (hH₁_adj_old i (by wr_omega) j (by wr_omega)).mp h1
        by_contra hng; exact h1'.2 ⟨hi, hj, hng⟩
      · exact hg
    · intro hg; exact Or.inr ⟨hi, hj, hg⟩
  -- Use `lemma_14_2_folio` on context `C_graph = G[X]` indexed by `0 .. a - 1`:
  -- `A₁ := assemble_assembly` glues `G` (along `i ↦ X[i]`) to `C_graph` (which is isomorphic to `G`
  -- via `A₁.emb 0`); `A₂` realizes `H₂` directly as gluing `H₁` (along `i ↦ i`) to `C_graph`.
  let C_graph : Graph :=
    ⟨a, (allPairs a).filter fun p => folioAdjBool G (X.getD p.1 0) (X.getD p.2 0)⟩
  have hC_v : C_graph.IsValid := by
    intro e he
    have hp := mem_completeGraph_edges_iff.mp (List.mem_filter.mp he).1
    exact ⟨by change e.1 < a; wr_omega, hp.2⟩
  have hC_adj : ∀ x y, C_graph.adj.Adj x y ↔ x < a ∧ y < a ∧ G.adj.Adj (X.getD x 0) (X.getD y 0) := by
    intro x y
    constructor
    · rintro ⟨_, e, he, hj⟩
      rw [List.mem_filter] at he
      have hp := mem_completeGraph_edges_iff.mp he.1
      have hg := adjBool_eq_true_iff.mp he.2
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨by wr_omega, hp.2, hg⟩
      · exact ⟨hp.2, by wr_omega, SimpleGraph.adj_symm G.adj hg⟩
    · rintro ⟨hx, hy, hg⟩
      have hne : x ≠ y := fun h => by subst h; exact hg.1 rfl
      have hmem : (min x y, max x y) ∈ C_graph.edges := by
        rw [List.mem_filter]
        refine ⟨mem_completeGraph_edges_iff.mpr ⟨by wr_omega, by wr_omega⟩, adjBool_eq_true_iff.mpr ?_⟩
        by_cases hle : x ≤ y
        · rw [min_eq_left hle, max_eq_right hle]; exact hg
        · rw [min_eq_right (by wr_omega), max_eq_left (by wr_omega)]; exact SimpleGraph.adj_symm G.adj hg
      refine ⟨hne, (min x y, max x y), hmem, ?_⟩
      by_cases hle : x ≤ y
      · exact Or.inl ⟨min_eq_left hle, max_eq_right hle⟩
      · exact Or.inr ⟨min_eq_right (by wr_omega), max_eq_left (by wr_omega)⟩
  let ports : Fin 1 → Finset ℕ := fun _ => Finset.range a
  let P_G : ∀ i : Fin 1, Piece (ports i) := fun _ =>
    { graph := G
      portVert := fun i => X.getD i 0
      valid := hG
      portVert_lt := fun i hi => by
        have hilt := Finset.mem_range.mp hi
        exact hX _ (by rw [List.getD_eq_getElem X 0 hilt]; exact List.getElem_mem hilt)
      portVert_inj := injOn_getD_of_nodup hnd }
  let P_H1 : ∀ i : Fin 1, Piece (ports i) := fun _ =>
    { graph := H₁
      portVert := id
      valid := hH₁_v
      portVert_lt := fun i hi => by
        have hilt := Finset.mem_range.mp hi
        change i < H₀.n + spurious.length; wr_omega
      portVert_inj := Set.injOn_id _ }
  let G_asm := assemble C_graph ports P_G
  let A₁ : Assembly G_asm (Context.ofGraph C_graph hC_v) ports P_G :=
    assemble_assembly hC_v ports P_G (fun _ => Finset.Subset.refl _)
  let A₂ : Assembly H₂ (Context.ofGraph C_graph hC_v) ports P_H1 :=
    { ports_subset := fun _ => Finset.Subset.refl _
      ctx_lt := fun v hv => by
        have hlt : v < a := Finset.mem_range.mp hv
        change v < H₀.n + spurious.length; wr_omega
      emb := fun _ v => v
      emb_lt := fun _ _ hv => hv
      emb_inj := fun _ _ _ _ _ h => h
      emb_port := fun _ _ _ => rfl
      emb_mem_ctx := fun _ v _ => ⟨fun hv => ⟨v, hv, rfl⟩, fun ⟨p, hp, hpeq⟩ => hpeq ▸ hp⟩
      private_disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij
      vert_cover := fun v hv => Or.inr ⟨0, v, hv, rfl⟩
      adj_iff := fun x y => by
        rw [hH₂_adj]
        constructor
        · rintro (h1 | h2)
          · have hlt := hH₁_v.adj_lt h1
            exact Or.inr ⟨0, x, hlt.1, y, hlt.2, h1, rfl, rfl⟩
          · exact Or.inl ((hC_adj x y).mpr h2)
        · rintro (hc | ⟨_, u, _, v, _, h1, rfl, rfl⟩)
          · exact Or.inr ((hC_adj x y).mp hc)
          · exact Or.inl h1 }
  -- Both pieces `P_G 0` and `P_H1 0` have the same detail-0 folio on `Finset.range a`.
  have hpiece_fol : ∀ i : Fin 1, (P_G i).folio 0 = (P_H1 i).folio 0 := by
    intro i
    change folioVia G (Finset.range a) (fun j => X.getD j 0) (injOn_getD_of_nodup hnd) 0 =
      folioVia H₁ (Finset.range a) id (Set.injOn_id _) 0
    have hfol_eq := (hH₁_fol.trans hH₀_fol)
    rw [← folioVia_id G X.toFinset 0, folioVia_eq_iff] at hfol_eq
    rw [folioVia_eq_iff]
    intro R hdet
    -- Transport `R` from `Finset.range a` to `X.toFinset` via `j ↦ X.getD j 0`.
    let R_X : Row X.toFinset :=
      { n := R.n
        graph := R.graph
        label := fun u => (R.label u).image fun j => X.getD j 0
        label_subset := fun u v hv => by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
          have hja := Finset.mem_range.mp (R.label_subset u hj)
          rw [List.mem_toFinset, List.getD_eq_getElem X 0 hja]; exact List.getElem_mem hja
        label_disjoint := fun u v huv => by
          rw [Finset.disjoint_left]
          intro x hxu hxv
          obtain ⟨j1, hj1, rfl⟩ := Finset.mem_image.mp hxu
          obtain ⟨j2, hj2, heq⟩ := Finset.mem_image.mp hxv
          have h12 := injOn_getD_of_nodup hnd (R.label_subset v hj2) (R.label_subset u hj1) heq
          subst h12
          exact Finset.disjoint_left.mp (R.label_disjoint u v huv) hj1 hj2 }
    have hR_X_det : R_X.detail ≤ 0 := by
      have : R_X.detail = R.detail := by unfold Row.detail; congr 1; ext u; simp [R_X]
      wr_omega
    have hEq := (hfol_eq R_X hR_X_det).symm
    rw [Row.map_id_hasModel_iff] at hEq
    have himgX : (Finset.range a).image (fun j => X.getD j 0) = X.toFinset := by
      ext v; simp only [Finset.mem_image, Finset.mem_range, List.mem_toFinset]
      constructor
      · rintro ⟨j, hj, rfl⟩; rw [List.getD_eq_getElem X 0 hj]; exact List.getElem_mem hj
      · intro hv; exact ⟨X.idxOf v, List.idxOf_lt_length_of_mem hv, getD_idxOf_of_mem hv⟩
    have himgIdx : X.toFinset.image (fun v => X.idxOf v) = Finset.range a := by
      ext j; simp only [Finset.mem_image, List.mem_toFinset, Finset.mem_range]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact List.idxOf_lt_length_of_mem hv
      · intro hj; exact ⟨X.getD j 0, by rw [List.getD_eq_getElem X 0 hj]; exact List.getElem_mem hj,
          idxOf_getD_of_nodup hnd hj⟩
    have h1 : (R.map (fun j => X.getD j 0) (injOn_getD_of_nodup hnd)).HasModel G ↔ R_X.HasModel G := by
      constructor <;> rintro ⟨M⟩ <;> refine ⟨⟨M.branch, M.branch_subset, M.branch_connected,
        M.branch_disjoint, fun u => ?_, M.has_join⟩⟩
      · have hm := M.branch_inter_names u
        calc M.branch u ∩ X.toFinset
            = M.branch u ∩ Finset.image (fun j => X.getD j 0) (Finset.range a) :=
                congrArg (M.branch u ∩ ·) himgX.symm
          _ = R_X.label u := hm
      · have hm := M.branch_inter_names u
        calc M.branch u ∩ Finset.image (fun j => X.getD j 0) (Finset.range a)
            = M.branch u ∩ X.toFinset := congrArg (M.branch u ∩ ·) himgX
          _ = R_X.label u := hm
    have h2 : (R_X.map (fun v => X.idxOf v) (injOn_idxOf_toFinset hnd)).HasModel H₁ ↔
        (R.map id (Set.injOn_id _)).HasModel H₁ := by
      have hlbl : ∀ u : Fin R.n, (R_X.label u).image (fun v => X.idxOf v) = R.label u := by
        intro u; ext j; simp only [R_X, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
          rwa [idxOf_getD_of_nodup hnd (Finset.mem_range.mp (R.label_subset u hk))]
        · intro hj
          exact ⟨X.getD j 0, ⟨j, hj, rfl⟩,
            idxOf_getD_of_nodup hnd (Finset.mem_range.mp (R.label_subset u hj))⟩
      constructor <;> rintro ⟨M⟩ <;> refine ⟨⟨M.branch, M.branch_subset, M.branch_connected,
        M.branch_disjoint, fun u => ?_, M.has_join⟩⟩
      · have hm := M.branch_inter_names u
        calc M.branch u ∩ Finset.image id (Finset.range a)
            = M.branch u ∩ Finset.range a := congrArg (M.branch u ∩ ·) Finset.image_id
          _ = M.branch u ∩ Finset.image (fun v => X.idxOf v) X.toFinset :=
              congrArg (M.branch u ∩ ·) himgIdx.symm
          _ = Finset.image (fun v => X.idxOf v) (R_X.label u) := hm
          _ = R.label u := hlbl u
          _ = Finset.image id (R.label u) := Finset.image_id.symm
      · have hm := M.branch_inter_names u
        calc M.branch u ∩ Finset.image (fun v => X.idxOf v) X.toFinset
            = M.branch u ∩ Finset.range a := congrArg (M.branch u ∩ ·) himgIdx
          _ = M.branch u ∩ Finset.image id (Finset.range a) :=
              congrArg (M.branch u ∩ ·) Finset.image_id.symm
          _ = Finset.image id (R.label u) := hm
          _ = R.label u := Finset.image_id
          _ = Finset.image (fun v => X.idxOf v) (R_X.label u) := (hlbl u).symm
    exact h1.trans (hEq.trans h2)
  have hasm_fol : folio G_asm (Finset.range a) 0 = folio H₂ (Finset.range a) 0 :=
    lemma_14_2_folio A₁ A₂ (Finset.Subset.refl _) hpiece_fol
  -- `A₁.emb 0` is a graph isomorphism from `G` onto `G_asm` sending `X[i] ↦ i`.
  have hG_asm_bij : ∀ w < G_asm.n, ∃ v < G.n, A₁.emb 0 v = w := by
    intro w hw
    rcases A₁.vert_cover w hw with hctx | ⟨i, v, hv, rfl⟩
    · have hwlt := Finset.mem_range.mp hctx
      exact ⟨X.getD w 0, hX _ (by rw [List.getD_eq_getElem X 0 hwlt]; exact List.getElem_mem hwlt),
        A₁.emb_port 0 w hctx⟩
    · exact ⟨v, by simpa [Fin.eq_zero i] using hv, by simp [Fin.eq_zero i]⟩
  have hG_asm_adj : ∀ u < G.n, ∀ v < G.n, G_asm.adj.Adj (A₁.emb 0 u) (A₁.emb 0 v) ↔ G.adj.Adj u v := by
    intro u hu v hv
    rw [A₁.adj_iff]
    constructor
    · rintro (hc | ⟨i, u', hu', v', hv', hadj, hu_eq, hv_eq⟩)
      · obtain ⟨h1, h2, hg⟩ := (hC_adj _ _).mp hc
        have hu1 := A₁.emb_inj 0 hu
          (hX _ (by change X.getD (A₁.emb 0 u) 0 ∈ X; rw [List.getD_eq_getElem X 0 h1]; exact List.getElem_mem h1))
          (A₁.emb_port 0 (A₁.emb 0 u) (Finset.mem_range.mpr h1)).symm
        have hv1 := A₁.emb_inj 0 hv
          (hX _ (by change X.getD (A₁.emb 0 v) 0 ∈ X; rw [List.getD_eq_getElem X 0 h2]; exact List.getElem_mem h2))
          (A₁.emb_port 0 (A₁.emb 0 v) (Finset.mem_range.mpr h2)).symm
        change u = X.getD (A₁.emb 0 u) 0 at hu1
        change v = X.getD (A₁.emb 0 v) 0 at hv1
        rwa [hu1, hv1]
      · have hi0 : i = 0 := Fin.eq_zero i
        subst hi0
        have hu1 := A₁.emb_inj 0 hu' hu hu_eq
        have hv1 := A₁.emb_inj 0 hv' hv hv_eq
        rwa [← hu1, ← hv1]
    · intro hg; exact Or.inr ⟨0, u, hu, v, hv, hg, rfl, rfl⟩
  have hG_eq_asm : folioVia G_asm X.toFinset (fun v => X.idxOf v) (injOn_idxOf_toFinset hnd) 0 =
      folio G X.toFinset 0 := by
    rw [← folioVia_id G X.toFinset 0, folioVia_eq_iff]
    intro R _
    rw [Row.map_id_hasModel_iff]
    have himg : X.toFinset.image (fun v => X.idxOf v) = Finset.range a := by
      ext j; simp only [Finset.mem_image, List.mem_toFinset, Finset.mem_range]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact List.idxOf_lt_length_of_mem hv
      · intro hj; exact ⟨X.getD j 0, by rw [List.getD_eq_getElem X 0 hj]; exact List.getElem_mem hj,
          idxOf_getD_of_nodup hnd hj⟩
    constructor
    · rintro ⟨M⟩
      -- Pull branches back from `G_asm` to `G` along `(A₁.emb 0)⁻¹`.
      let B (u : Fin R.n) : Finset ℕ := (Finset.range G.n).filter fun v => A₁.emb 0 v ∈ M.branch u
      refine ⟨RowModel.mkOfAdj B (fun u v hv => Finset.mem_range.mp (Finset.mem_filter.mp hv).1) ?_ ?_ ?_ ?_⟩
      · intro u
        obtain ⟨w₀, hw₀⟩ := (M.branch_connected u).nonempty
        obtain ⟨v₀, hv₀, hvw₀⟩ := hG_asm_bij w₀ (M.branch_subset u w₀ hw₀)
        have : Nonempty (B u : Set ℕ) :=
          ⟨⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv₀, hvw₀.symm ▸ hw₀⟩⟩⟩
        refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
        have hx' := Finset.mem_filter.mp hx
        have hy' := Finset.mem_filter.mp hy
        obtain ⟨w⟩ := (M.branch_connected u).preconnected ⟨A₁.emb 0 x, hx'.2⟩ ⟨A₁.emb 0 y, hy'.2⟩
        -- Lift every step of `w` back through the bijection `A₁.emb 0`.
        suffices hlift : ∀ (p q : (M.branch u : Set ℕ))
            (wp : (G_asm.adj.induce (M.branch u : Set ℕ)).Walk p q)
            (xp : ℕ) (hxp : xp ∈ B u) (hpx : A₁.emb 0 xp = p.1)
            (xq : ℕ) (hxq : xq ∈ B u) (hqx : A₁.emb 0 xq = q.1),
            (G.adj.induce (B u : Set ℕ)).Reachable ⟨xp, hxp⟩ ⟨xq, hxq⟩ by
          exact hlift _ _ w x hx rfl y hy rfl
        intro p q wp
        induction wp with
        | nil =>
          intro xp hxp hpx xq hxq hqx
          have heq := A₁.emb_inj 0 (Finset.mem_range.mp (Finset.mem_filter.mp hxp).1)
            (Finset.mem_range.mp (Finset.mem_filter.mp hxq).1) (hpx.trans hqx.symm)
          subst heq; exact SimpleGraph.Reachable.refl _
        | @cons p z q hpz _ ih =>
          intro xp hxp hpx xq hxq hqx
          obtain ⟨xz, hxz_lt, hxz_eq⟩ := hG_asm_bij z.1 (M.branch_subset u z.1 z.2)
          have hxz_mem : xz ∈ B u := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxz_lt, hxz_eq.symm ▸ z.2⟩
          have hadj : (G.adj.induce (B u : Set ℕ)).Adj ⟨xp, hxp⟩ ⟨xz, hxz_mem⟩ :=
            (hG_asm_adj xp (Finset.mem_range.mp (Finset.mem_filter.mp hxp).1) xz hxz_lt).mp
              (by rw [hpx, hxz_eq]; exact hpz)
          exact SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable hadj)
            (ih xz hxz_mem hxz_eq xq hxq hqx)
      · intro u v huv
        rw [Finset.disjoint_left]
        intro x hxu hxv
        exact Finset.disjoint_left.mp (M.branch_disjoint u v huv)
          (Finset.mem_filter.mp hxu).2 (Finset.mem_filter.mp hxv).2
      · intro u
        ext v
        simp only [B, Finset.mem_inter, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨⟨_, hvM⟩, hvX⟩
          have hilt : X.idxOf v < a := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hvX)
          have hemb : A₁.emb 0 v = X.idxOf v := by
            have := A₁.emb_port 0 (X.idxOf v) (Finset.mem_range.mpr hilt)
            change A₁.emb 0 (X.getD (X.idxOf v) 0) = X.idxOf v at this
            rwa [getD_idxOf_of_mem (List.mem_toFinset.mp hvX)] at this
          have hmem : X.idxOf v ∈ (R.map (fun x => X.idxOf x) (injOn_idxOf_toFinset hnd)).label u := by
            rw [← M.branch_inter_names u]
            exact Finset.mem_inter.mpr ⟨hemb ▸ hvM, Finset.mem_image.mpr ⟨v, hvX, rfl⟩⟩
          obtain ⟨v', hv', heq⟩ := Finset.mem_image.mp hmem
          have hveq := injOn_idxOf_toFinset hnd (R.label_subset u hv') hvX heq
          exact hveq ▸ hv'
        · intro hvLbl
          have hvX : v ∈ X.toFinset := R.label_subset u hvLbl
          have hilt : X.idxOf v < a := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hvX)
          have hemb : A₁.emb 0 v = X.idxOf v := by
            have := A₁.emb_port 0 (X.idxOf v) (Finset.mem_range.mpr hilt)
            change A₁.emb 0 (X.getD (X.idxOf v) 0) = X.idxOf v at this
            rwa [getD_idxOf_of_mem (List.mem_toFinset.mp hvX)] at this
          have hmem_lbl : X.idxOf v ∈ (R.map (fun x => X.idxOf x) (injOn_idxOf_toFinset hnd)).label u :=
            Finset.mem_image.mpr ⟨v, hvLbl, rfl⟩
          have hmem : X.idxOf v ∈ M.branch u :=
            (Finset.mem_inter.mp ((M.branch_inter_names u).symm ▸ hmem_lbl)).1
          exact ⟨⟨hX v (List.mem_toFinset.mp hvX), hemb.symm ▸ hmem⟩, hvX⟩
      · intro u v huv
        obtain ⟨x, hx, y, hy, hxy⟩ := M.exists_adj_join huv
        obtain ⟨ax, hax, hax_eq⟩ := hG_asm_bij x (M.branch_subset u x hx)
        obtain ⟨ay, hay, hay_eq⟩ := hG_asm_bij y (M.branch_subset v y hy)
        exact ⟨ax, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hax, hax_eq.symm ▸ hx⟩,
          ay, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hay, hay_eq.symm ▸ hy⟩,
          (hG_asm_adj ax hax ay hay).mp (by rw [hax_eq, hay_eq]; exact hxy)⟩
    · rintro ⟨M⟩
      -- Push branches forward from `G` to `G_asm` along `A₁.emb 0`.
      let B (u : Fin R.n) : Finset ℕ := (M.branch u).image (A₁.emb 0)
      refine ⟨RowModel.mkOfAdj B ?_ ?_ ?_ ?_ ?_⟩
      · intro u w hw
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        exact A₁.emb_lt 0 v (M.branch_subset u v hv)
      · intro u
        obtain ⟨v₀, hv₀⟩ := (M.branch_connected u).nonempty
        have : Nonempty (B u : Set ℕ) := ⟨⟨A₁.emb 0 v₀, Finset.mem_image.mpr ⟨v₀, hv₀, rfl⟩⟩⟩
        refine ⟨fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ => ?_⟩
        obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hw₁
        obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_image.mp hw₂
        obtain ⟨w⟩ := (M.branch_connected u).preconnected ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩
        suffices hpush : ∀ (a b : (M.branch u : Set ℕ))
            (wp : (G.adj.induce (M.branch u : Set ℕ)).Walk a b),
            (G_asm.adj.induce (B u : Set ℕ)).Reachable
              ⟨A₁.emb 0 a.1, Finset.mem_image.mpr ⟨a.1, a.2, rfl⟩⟩
              ⟨A₁.emb 0 b.1, Finset.mem_image.mpr ⟨b.1, b.2, rfl⟩⟩ by
          exact hpush ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ w
        intro a b wp
        induction wp with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons p q r hpq _ ih =>
          have hadj : (G_asm.adj.induce (B u : Set ℕ)).Adj
              ⟨A₁.emb 0 p.1, Finset.mem_image.mpr ⟨p.1, p.2, rfl⟩⟩
              ⟨A₁.emb 0 q.1, Finset.mem_image.mpr ⟨q.1, q.2, rfl⟩⟩ :=
            (hG_asm_adj p.1 (M.branch_subset u p.1 p.2) q.1 (M.branch_subset u q.1 q.2)).mpr hpq
          exact SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable hadj) ih
      · intro u v huv
        rw [Finset.disjoint_left]
        intro w hwu hwv
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hwu
        obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hwv
        have hxy := A₁.emb_inj 0 (M.branch_subset v y hy) (M.branch_subset u x hx) heq
        exact Finset.disjoint_left.mp (M.branch_disjoint u v huv) hx (hxy ▸ hy)
      · intro u
        ext w
        simp only [B, Row.map, Finset.mem_inter, Finset.mem_image]
        constructor
        · rintro ⟨⟨v, hvM, rfl⟩, ⟨x, hxX, hx_eq⟩⟩
          have hilt : X.idxOf x < a := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hxX)
          have hemb_x : A₁.emb 0 x = X.idxOf x := by
            have := A₁.emb_port 0 (X.idxOf x) (Finset.mem_range.mpr hilt)
            change A₁.emb 0 (X.getD (X.idxOf x) 0) = X.idxOf x at this
            rwa [getD_idxOf_of_mem (List.mem_toFinset.mp hxX)] at this
          have hvx := A₁.emb_inj 0 (M.branch_subset u v hvM) (hX x (List.mem_toFinset.mp hxX))
            (hx_eq.symm.trans hemb_x.symm)
          subst hvx
          have hvLbl : v ∈ R.label u := (M.branch_inter_names u) ▸ Finset.mem_inter.mpr ⟨hvM, hxX⟩
          exact ⟨v, hvLbl, hemb_x.symm⟩
        · rintro ⟨v, hvLbl, rfl⟩
          have hvX := R.label_subset u hvLbl
          have hvM : v ∈ M.branch u := (Finset.mem_inter.mp ((M.branch_inter_names u).symm ▸ hvLbl)).1
          have hilt : X.idxOf v < a := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hvX)
          have hemb_v : A₁.emb 0 v = X.idxOf v := by
            have := A₁.emb_port 0 (X.idxOf v) (Finset.mem_range.mpr hilt)
            change A₁.emb 0 (X.getD (X.idxOf v) 0) = X.idxOf v at this
            rwa [getD_idxOf_of_mem (List.mem_toFinset.mp hvX)] at this
          exact ⟨⟨v, hvM, hemb_v⟩, ⟨v, hvX, rfl⟩⟩
      · intro u v huv
        obtain ⟨x, hx, y, hy, hxy⟩ := M.exists_adj_join huv
        exact ⟨A₁.emb 0 x, Finset.mem_image.mpr ⟨x, hx, rfl⟩,
          A₁.emb 0 y, Finset.mem_image.mpr ⟨y, hy, rfl⟩,
          (hG_asm_adj x (M.branch_subset u x hx) y (M.branch_subset v y hy)).mpr hxy⟩
  have hH₂_fol : folioVia H₂ X.toFinset (fun v => X.idxOf v) (injOn_idxOf_toFinset hnd) 0 =
      folio G X.toFinset 0 := by
    rw [← hG_eq_asm, folioVia_eq_iff]
    intro R hdet
    have himg : X.toFinset.image (fun v => X.idxOf v) = Finset.range a := by
      ext j; simp only [Finset.mem_image, List.mem_toFinset, Finset.mem_range]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact List.idxOf_lt_length_of_mem hv
      · intro hj; exact ⟨X.getD j 0, by rw [List.getD_eq_getElem X 0 hj]; exact List.getElem_mem hj,
          idxOf_getD_of_nodup hnd hj⟩
    let R_r : Row (Finset.range a) :=
      { n := R.n
        graph := R.graph
        label := fun u => (R.label u).image fun v => X.idxOf v
        label_subset := fun u j hj => by
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
          exact Finset.mem_range.mpr (List.idxOf_lt_length_of_mem (List.mem_toFinset.mp (R.label_subset u hv)))
        label_disjoint := fun u v huv => by
          rw [Finset.disjoint_left]
          intro j hju hjv
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hju
          obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hjv
          have hxy := injOn_idxOf_toFinset hnd (R.label_subset v hy) (R.label_subset u hx) heq
          subst hxy; exact Finset.disjoint_left.mp (R.label_disjoint u v huv) hx hy }
    have hR_r_det : R_r.detail ≤ 0 := by
      have : R_r.detail = R.detail := by unfold Row.detail; congr 1; ext u; simp [R_r]
      wr_omega
    have hiff := folio_eq_iff.mp hasm_fol R_r hR_r_det
    have hconv : ∀ (K : Graph),
        (R.map (fun v => X.idxOf v) (injOn_idxOf_toFinset hnd)).HasModel K ↔ R_r.HasModel K := by
      intro K
      constructor <;> rintro ⟨M⟩ <;> refine ⟨⟨M.branch, M.branch_subset, M.branch_connected,
        M.branch_disjoint, fun u => ?_, M.has_join⟩⟩
      · calc M.branch u ∩ Finset.range a
            = M.branch u ∩ Finset.image (fun v => X.idxOf v) X.toFinset := congrArg (M.branch u ∩ ·) himg.symm
          _ = R_r.label u := M.branch_inter_names u
      · calc M.branch u ∩ Finset.image (fun v => X.idxOf v) X.toFinset
            = M.branch u ∩ Finset.range a := congrArg (M.branch u ∩ ·) himg
          _ = R_r.label u := M.branch_inter_names u
    exact (hconv H₂).trans (hiff.symm.trans (hconv G_asm).symm)
  -- Finally, convert `H₂` into a simple graph of the exact same order and adjacency relation.
  obtain ⟨bits, _, hbits_adj⟩ := exists_bits_adj_eq hH₂_v
  let H := graphOfBits H₂.n bits
  have hH₀_le' : H₀.n ≤ f (a, 0) := hH₀_le
  refine ⟨H, graphOfBits_isSimple _ _, by change a ≤ H₀.n + spurious.length; wr_omega,
    by change H₀.n + spurious.length ≤ f (a, 0) + a * a; wr_omega, ?_, ?_⟩
  · intro i hi j hj
    change (graphOfBits H₂.n bits).adj.Adj i j ↔ G.adj.Adj (X.getD i 0) (X.getD j 0)
    rw [hbits_adj]; exact hH₂_named i hi j hj
  · rw [← hH₂_fol, folioVia_eq_iff]
    intro R _; exact hasModel_congr_adj rfl hbits_adj

end MinorDecomp
