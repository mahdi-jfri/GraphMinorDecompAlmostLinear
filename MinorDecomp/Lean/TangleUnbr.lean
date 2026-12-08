module

public import MinorDecomp.Lean.TangleLemmas
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Finset.Powerset
import MinorDecomp.Wram.FastArithHook

/-!
# From tangle-unbreakability to unbreakability (Korhonen, Section 13)

This file formalizes the mathematical lemmas of Section 13 of Korhonen,
*Linear-Time Algorithms for `k`-Edge-Connected Components, `k`-Lean Tree Decompositions, and More*,
arXiv:2411.02658v1:

* Chip definitions (`HGraph.IsSmallChip`, `HGraph.IsBigChip`, `HGraph.IsChip`) and parameter
  functions `chipS`, `chipU`, `chipH`.
* Internal-component partition (`HGraph.intComp`, `HGraph.intComp_isInternalComponent`,
  `HGraph.isInternalComponent_iff_exists_intComp`) and semi-internally connected grouping
  (`HGraph.semiIntComp`).
* **Lemma 13.1** (`HGraph.isTriWellLinked_of_unbreakable`, `lem:bigenoughunbreak`).
* **Lemma 13.2** (`HGraph.exists_small_unbreak_witness`, `lem:ktubnsmallwitness`).
* **Lemma 13.3** (`HGraph.isUnbreakable_of_no_chips`, `lem:tubrimprunbrklem`). The proof uses
  `|V(C)| ≥ s(d+1) > d`.
* **Lemma 13.4** (`HGraph.bigChip_props`, `lem:connchiptriwl`).
* **Lemma 13.6** (`HGraph.chip_props`, `lem:turbchipproperties`).
* **Lemma 13.9** (`HGraph.no_chips_contractSet_of_isMultViolator_with_copy`,
  `lem:tubr_to_ubr_chip_mult_ok`), under the hypothesis
  `∃ e' ∈ G.compl C, ∀ e ∈ C, G.inc e' = G.inc e` (which holds at every call site in
  Lemmas 13.10 and 13.11).
-/

@[expose] public section

namespace MinorDecomp

/-! ## Chip parameter functions (Korhonen, Section 13) -/

/-- `s(p) = p^(2p - 1)` for `p ≥ 1`, and `0` for `p = 0` (Korhonen, Section 13). -/
def chipS (p : ℕ) : ℕ :=
  if p = 0 then 0 else p ^ (2 * p - 1)

/-- `u(p) = p * s(p) = p^(2p)` for `p ≥ 1`, and `0` for `p = 0` (Korhonen, Section 13). -/
def chipU (p : ℕ) : ℕ :=
  if p = 0 then 0 else p ^ (2 * p)

/-- `h(p) = 2 * u(p)` (Korhonen, Section 13). -/
def chipH (p : ℕ) : ℕ :=
  2 * chipU p

lemma chipU_eq_mul_chipS (p : ℕ) : chipU p = p * chipS p := by
  by_cases hp : p = 0
  · subst hp; simp [chipU, chipS]
  · simp only [chipU, chipS, ite_eq_right hp]
    conv_lhs => rw [show 2 * p = (2 * p - 1) + 1 by omega]
    rw [pow_succ, mul_comm]

lemma chipS_pos {p : ℕ} (hp : 1 ≤ p) : 1 ≤ chipS p := by
  have hne : p ≠ 0 := by omega
  simp only [chipS, ite_eq_right hne]
  exact Nat.one_le_pow _ _ (by omega)

lemma chipU_pos {p : ℕ} (hp : 1 ≤ p) : 1 ≤ chipU p := by
  rw [chipU_eq_mul_chipS]
  exact Nat.mul_le_mul hp (chipS_pos hp)

lemma le_chipS {p : ℕ} (hp : 1 ≤ p) : p ≤ chipS p := by
  have hne : p ≠ 0 := by omega
  simp only [chipS, ite_eq_right hne]
  calc p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ (2 * p - 1) := Nat.pow_le_pow_right (by omega) (by omega)

lemma le_chipU {p : ℕ} (hp : 1 ≤ p) : p ≤ chipU p := by
  rw [chipU_eq_mul_chipS]
  calc p = p * 1 := (mul_one p).symm
    _ ≤ p * chipS p := Nat.mul_le_mul_left p (chipS_pos hp)

lemma chipS_le_chipU (p : ℕ) : chipS p ≤ chipU p := by
  by_cases hp : p = 0
  · subst hp; simp [chipS, chipU]
  · rw [chipU_eq_mul_chipS]
    exact Nat.le_mul_of_pos_left _ (by omega)

lemma chipU_mono {a b : ℕ} (hab : a ≤ b) : chipU a ≤ chipU b := by
  by_cases ha : a = 0
  · subst ha; simp [chipU]
  · have hb : b ≠ 0 := by omega
    simp only [chipU, ite_eq_right ha, ite_eq_right hb]
    calc a ^ (2 * a) ≤ b ^ (2 * a) := Nat.pow_le_pow_left hab _
      _ ≤ b ^ (2 * b) := Nat.pow_le_pow_right (by omega) (by omega)

lemma three_mul_chipU_lt_chipS {p : ℕ} (hp : 2 ≤ p) : 3 * chipU (p - 1) < chipS p := by
  have hp0 : p ≠ 0 := by omega
  have hp10 : p - 1 ≠ 0 := by omega
  simp only [chipU, chipS, ite_eq_right hp0, ite_eq_right hp10]
  by_cases hp2 : p = 2
  · subst hp2; decide
  · have hp3 : 3 ≤ p := by omega
    have hexp : 2 * (p - 1) = 2 * p - 2 := by omega
    rw [hexp]
    have h1 : (p - 1) ^ (2 * p - 2) < p ^ (2 * p - 2) :=
      Nat.pow_lt_pow_left (by omega) (by omega)
    have h2 : 3 * (p - 1) ^ (2 * p - 2) < p * p ^ (2 * p - 2) :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h1 (by omega))
        (Nat.mul_le_mul_right _ hp3)
    have h3 : p * p ^ (2 * p - 2) = p ^ (2 * p - 1) := by
      have : 2 * p - 1 = (2 * p - 2) + 1 := by omega
      rw [this, pow_succ, mul_comm]
    omega

lemma chipS_le_pow_add {p d : ℕ} (hp : 1 ≤ p) (hd : d < p) :
    chipS (d + 1) ≤ p ^ (p + d) := by
  have hd0 : d + 1 ≠ 0 := by omega
  simp only [chipS, ite_eq_right hd0]
  calc (d + 1) ^ (2 * (d + 1) - 1)
      ≤ p ^ (2 * (d + 1) - 1) := Nat.pow_le_pow_left (by omega) _
    _ ≤ p ^ (p + d) := Nat.pow_le_pow_right (by omega) (by omega)

lemma choose_le_pow (n k : ℕ) : Nat.choose n k ≤ n ^ k := by
  have h1 : Nat.factorial k * Nat.choose n k = Nat.descFactorial n k :=
    (Nat.descFactorial_eq_factorial_mul_choose n k).symm
  have h2 : Nat.descFactorial n k ≤ n ^ k := Nat.descFactorial_le_pow n k
  have h3 : 1 ≤ Nat.factorial k := Nat.factorial_pos k
  calc Nat.choose n k = 1 * Nat.choose n k := (one_mul _).symm
    _ ≤ Nat.factorial k * Nat.choose n k := Nat.mul_le_mul_right _ h3
    _ = Nat.descFactorial n k := h1
    _ ≤ n ^ k := h2

namespace HGraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-! ## Chip definitions (Korhonen, Section 13) -/

/-- An *`(s, h, k)`-smallchip* of `G` (Korhonen, Section 13): `C ⊆ E(G)` with `λ(C) < k`,
`s ≤ |V(C)| ≤ h`, `C` semi-internally connected, and `λ({e}) < k - 1` for all `e ∈ C`. -/
def IsSmallChip (G : HGraph V E) (s h k : ℕ) (C : Finset E) : Prop :=
  C ⊆ G.edges ∧ G.lam C < k ∧ s ≤ (G.edgeVerts C).card ∧ (G.edgeVerts C).card ≤ h ∧
  G.IsSemiInternallyConnected C ∧ ∀ e ∈ C, G.lam {e} < k - 1

/-- An *`(h, k)`-bigchip* of `G` (Korhonen, Section 13): `C ⊆ E(G)` with `λ(C) < k`,
`λ(C) < |V(C)| ≤ h`, `C` internally connected, and `∃ e ∈ C, λ({e}) ≥ k - 1`. -/
def IsBigChip (G : HGraph V E) (h k : ℕ) (C : Finset E) : Prop :=
  C ⊆ G.edges ∧ G.lam C < k ∧ G.lam C < (G.edgeVerts C).card ∧ (G.edgeVerts C).card ≤ h ∧
  G.IsInternallyConnected C ∧ ∃ e ∈ C, k - 1 ≤ G.lam {e}

/-- An *`(s, h, k)`-chip* of `G` is either an `(s, h, k)`-smallchip or an `(h, k)`-bigchip
(Korhonen, Section 13). -/
def IsChip (G : HGraph V E) (s h k : ℕ) (C : Finset E) : Prop :=
  G.IsSmallChip s h k C ∨ G.IsBigChip h k C

/-! ## Internal-component partition and semi-internally connected grouping -/

/-- Internal adjacency on `A ⊆ E(G)`: two distinct hyperedges in `A` sharing a vertex in
`V(A) \ bd(A)`. -/
def intAdj (G : HGraph V E) (A : Finset E) : SimpleGraph E where
  Adj e₁ e₂ := e₁ ≠ e₂ ∧ e₁ ∈ A ∧ e₂ ∈ A ∧
    ∃ v ∈ G.edgeVerts A \ G.bd A, v ∈ G.inc e₁ ∧ v ∈ G.inc e₂
  symm := ⟨fun _ _ ⟨hne, h1, h2, v, hv, hv1, hv2⟩ => ⟨hne.symm, h2, h1, v, hv, hv2, hv1⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

/-- The internal component of `A` containing `e` (defined via reachability in `intAdj G A`). -/
noncomputable def intComp (G : HGraph V E) (A : Finset E) (e : E) : Finset E := by
  classical
  exact A.filter (fun e' => (G.intAdj A).Reachable e e')

lemma mem_intComp_self {G : HGraph V E} {A : Finset E} {e : E} (he : e ∈ A) :
    e ∈ G.intComp A e := by
  classical
  exact Finset.mem_filter.mpr ⟨he, SimpleGraph.Reachable.refl e⟩

lemma intComp_subset (G : HGraph V E) (A : Finset E) (e : E) : G.intComp A e ⊆ A := by
  classical
  exact Finset.filter_subset _ _

lemma intComp_eq_of_mem {G : HGraph V E} {A : Finset E} {e₁ e₂ : E}
    (h : e₂ ∈ G.intComp A e₁) : G.intComp A e₂ = G.intComp A e₁ := by
  classical
  have hr : (G.intAdj A).Reachable e₁ e₂ := (Finset.mem_filter.mp h).2
  ext x
  simp only [intComp, Finset.mem_filter]
  exact and_congr_right fun _ => ⟨fun hx => hr.trans hx, fun hx => hr.symm.trans hx⟩

lemma intComp_bd_subset {G : HGraph V E} {A : Finset E} {e : E} :
    G.bd (G.intComp A e) ⊆ G.bd A := by
  classical
  intro v hv
  obtain ⟨⟨e₁, he₁, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂not, hv₂⟩⟩ := mem_bd.mp hv
  have he₁A : e₁ ∈ A := G.intComp_subset A e he₁
  by_contra hvnot
  have hvInt : v ∈ G.edgeVerts A \ G.bd A :=
    Finset.mem_sdiff.mpr ⟨mem_edgeVerts.mpr ⟨e₁, he₁A, hv₁⟩, hvnot⟩
  have he₂A : e₂ ∈ A := by
    by_contra he₂notA
    exact hvnot (mem_bd.mpr ⟨⟨e₁, he₁A, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂notA, hv₂⟩⟩)
  have hne : e₁ ≠ e₂ := fun h => he₂not (h ▸ he₁)
  have hreach : (G.intAdj A).Reachable e e₁ := (Finset.mem_filter.mp he₁).2
  have hstep : (G.intAdj A).Adj e₁ e₂ := ⟨hne, he₁A, he₂A, v, hvInt, hv₁, hv₂⟩
  exact he₂not (Finset.mem_filter.mpr ⟨he₂A, hreach.trans hstep.reachable⟩)

lemma intComp_isInternalComponent {G : HGraph V E} {A : Finset E} (hA : A ⊆ G.edges)
    {e : E} (he : e ∈ A) : G.IsInternalComponent A (G.intComp A e) := by
  classical
  refine ⟨G.intComp_subset A e, ⟨⟨e, G.mem_intComp_self he⟩, fun B₁ B₂ hu hd h1 h2 ⟨hb1, hb2⟩ => ?_⟩,
    fun C' hC'A hsub hC'ic => ?_⟩
  · obtain ⟨e₁, he₁⟩ := h1
    obtain ⟨e₂, he₂⟩ := h2
    have hr1 : (G.intAdj A).Reachable e e₁ :=
      (Finset.mem_filter.mp (hu ▸ Finset.mem_union_left _ he₁)).2
    have hr2 : (G.intAdj A).Reachable e e₂ :=
      (Finset.mem_filter.mp (hu ▸ Finset.mem_union_right _ he₂)).2
    obtain ⟨w⟩ := hr1.symm.trans hr2
    have hcross : ∀ {a b : E} (p : (G.intAdj A).Walk a b), a ∈ B₁ → b ∈ B₂ → False := by
      intro a b p
      induction p with
      | nil => intro ha hb; exact Finset.disjoint_left.mp hd ha hb
      | @cons a' b' c' hab' q ih =>
        intro ha' hc'
        by_cases hb'1 : b' ∈ B₁
        · exact ih hb'1 hc'
        · obtain ⟨_, ha'A, hb'A, v, hvInt, hva', hvb'⟩ := hab'
          have hvB₁ : v ∈ G.bd B₁ :=
            mem_bd.mpr ⟨⟨a', ha', hA ha'A, hva'⟩, ⟨b', hA hb'A, hb'1, hvb'⟩⟩
          exact (Finset.mem_sdiff.mp hvInt).2 (G.intComp_bd_subset (hb1 hvB₁))
    exact hcross w he₁ he₂
  · by_contra hne
    have hdiff_ne : (C' \ G.intComp A e).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hne
      apply Finset.Subset.antisymm _ hsub
      intro x hx
      by_contra hnot
      exact Finset.notMem_empty x (hemp ▸ Finset.mem_sdiff.mpr ⟨hx, hnot⟩)
    have hbd1 : G.bd (G.intComp A e) ⊆ G.bd C' := by
      intro v hv
      obtain ⟨⟨e₁, he₁, he₁G, hv₁⟩, _⟩ := mem_bd.mp hv
      obtain ⟨_, ⟨e₂, he₂G, he₂notA, hv₂⟩⟩ := mem_bd.mp (G.intComp_bd_subset hv)
      exact mem_bd.mpr ⟨⟨e₁, hsub he₁, he₁G, hv₁⟩, ⟨e₂, he₂G, fun h => he₂notA (hC'A h), hv₂⟩⟩
    have hbd2 : G.bd (C' \ G.intComp A e) ⊆ G.bd C' := by
      intro v hv
      obtain ⟨⟨e₁, he₁, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂not, hv₂⟩⟩ := mem_bd.mp hv
      have he₁C' : e₁ ∈ C' := (Finset.mem_sdiff.mp he₁).1
      by_cases he₂C' : e₂ ∈ C'
      · have he₂ic : e₂ ∈ G.intComp A e := by
          by_contra hnot; exact he₂not (Finset.mem_sdiff.mpr ⟨he₂C', hnot⟩)
        have hvic : v ∈ G.bd (G.intComp A e) :=
          mem_bd.mpr ⟨⟨e₂, he₂ic, he₂G, hv₂⟩, ⟨e₁, he₁G, (Finset.mem_sdiff.mp he₁).2, hv₁⟩⟩
        exact hbd1 hvic
      · exact mem_bd.mpr ⟨⟨e₁, he₁C', he₁G, hv₁⟩, ⟨e₂, he₂G, he₂C', hv₂⟩⟩
    exact hC'ic.2 (G.intComp A e) (C' \ G.intComp A e) (Finset.union_sdiff_of_subset hsub)
      Finset.disjoint_sdiff ⟨e, G.mem_intComp_self he⟩ hdiff_ne ⟨hbd1, hbd2⟩

lemma isInternalComponent_iff_exists_intComp {G : HGraph V E} {A C : Finset E} (hA : A ⊆ G.edges) :
    G.IsInternalComponent A C ↔ ∃ e ∈ A, C = G.intComp A e := by
  constructor
  · intro hC
    obtain ⟨e, heC⟩ := hC.2.1.1
    have heA : e ∈ A := hC.1 heC
    refine ⟨e, heA, ?_⟩
    -- Since `C` is internally connected, `C ⊆ intComp A e`? Actually show `C ∩ intComp = C`!
    have hsub : C ⊆ G.intComp A e := by
      by_contra hnot
      have hdiff_ne : (C \ G.intComp A e).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp; apply hnot
        intro x hx; by_contra hxnot
        exact Finset.notMem_empty x (hemp ▸ Finset.mem_sdiff.mpr ⟨hx, hxnot⟩)
      have h1_ne : (C ∩ G.intComp A e).Nonempty :=
        ⟨e, Finset.mem_inter.mpr ⟨heC, G.mem_intComp_self heA⟩⟩
      have hbd_ic : G.bd (G.intComp A e) ⊆ G.bd A := G.intComp_bd_subset
      have hbd1 : G.bd (C ∩ G.intComp A e) ⊆ G.bd C := by
        intro v hv
        obtain ⟨⟨e₁, he₁, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂not, hv₂⟩⟩ := mem_bd.mp hv
        rw [Finset.mem_inter] at he₁
        by_cases he₂C : e₂ ∈ C
        · have he₂notic : e₂ ∉ G.intComp A e := fun h => he₂not (Finset.mem_inter.mpr ⟨he₂C, h⟩)
          have hvic : v ∈ G.bd (G.intComp A e) :=
            mem_bd.mpr ⟨⟨e₁, he₁.2, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂notic, hv₂⟩⟩
          obtain ⟨_, ⟨e₃, he₃G, he₃notA, hv₃⟩⟩ := mem_bd.mp (hbd_ic hvic)
          exact mem_bd.mpr ⟨⟨e₁, he₁.1, he₁G, hv₁⟩, ⟨e₃, he₃G, fun h => he₃notA (hC.1 h), hv₃⟩⟩
        · exact mem_bd.mpr ⟨⟨e₁, he₁.1, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂C, hv₂⟩⟩
      have hbd2 : G.bd (C \ G.intComp A e) ⊆ G.bd C := by
        intro v hv
        obtain ⟨⟨e₁, he₁, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂not, hv₂⟩⟩ := mem_bd.mp hv
        rw [Finset.mem_sdiff] at he₁
        by_cases he₂C : e₂ ∈ C
        · have he₂ic : e₂ ∈ G.intComp A e := by
            by_contra hnot'; exact he₂not (Finset.mem_sdiff.mpr ⟨he₂C, hnot'⟩)
          have hvic : v ∈ G.bd (G.intComp A e) :=
            mem_bd.mpr ⟨⟨e₂, he₂ic, he₂G, hv₂⟩, ⟨e₁, he₁G, he₁.2, hv₁⟩⟩
          obtain ⟨_, ⟨e₃, he₃G, he₃notA, hv₃⟩⟩ := mem_bd.mp (hbd_ic hvic)
          exact mem_bd.mpr ⟨⟨e₁, he₁.1, he₁G, hv₁⟩, ⟨e₃, he₃G, fun h => he₃notA (hC.1 h), hv₃⟩⟩
        · exact mem_bd.mpr ⟨⟨e₁, he₁.1, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂C, hv₂⟩⟩
      exact hC.2.1.2 (C ∩ G.intComp A e) (C \ G.intComp A e)
        (by ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto)
        (Finset.disjoint_sdiff.mono_left Finset.inter_subset_right)
        h1_ne hdiff_ne ⟨hbd1, hbd2⟩
    exact (hC.2.2 (G.intComp A e) (G.intComp_subset A e) hsub
      (G.intComp_isInternalComponent hA heA).2.1).symm
  · rintro ⟨e, heA, rfl⟩
    exact G.intComp_isInternalComponent hA heA

/-- Union of internal components of `A` whose boundary equals `B`. -/
noncomputable def semiIntComp (G : HGraph V E) (A : Finset E) (B : Finset V) : Finset E :=
  A.filter (fun e => G.bd (G.intComp A e) = B)

lemma semiIntComp_subset (G : HGraph V E) (A : Finset E) (B : Finset V) :
    G.semiIntComp A B ⊆ A :=
  Finset.filter_subset _ _

lemma semiIntComp_props {G : HGraph V E} {A : Finset E} (hA : A ⊆ G.edges) {B : Finset V}
    (hne : (G.semiIntComp A B).Nonempty) :
    G.bd (G.semiIntComp A B) = B ∧ G.IsSemiInternallyConnected (G.semiIntComp A B) := by
  have hsubA : G.semiIntComp A B ⊆ A := G.semiIntComp_subset A B
  -- Every `e ∈ semiIntComp A B` has `intComp A e ⊆ semiIntComp A B`.
  have hic_in : ∀ e ∈ G.semiIntComp A B, G.intComp A e ⊆ G.semiIntComp A B := by
    intro e he x hx
    have hxA : x ∈ A := G.intComp_subset A e hx
    have hEq : G.intComp A x = G.intComp A e := G.intComp_eq_of_mem hx
    exact Finset.mem_filter.mpr ⟨hxA, hEq ▸ (Finset.mem_filter.mp he).2⟩
  have hbd_eq : G.bd (G.semiIntComp A B) = B := by
    apply Finset.Subset.antisymm
    · intro v hv
      obtain ⟨⟨e₁, he₁, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂not, hv₂⟩⟩ := mem_bd.mp hv
      have he₂notic : e₂ ∉ G.intComp A e₁ := fun h => he₂not (hic_in e₁ he₁ h)
      have hvic : v ∈ G.bd (G.intComp A e₁) :=
        mem_bd.mpr ⟨⟨e₁, G.mem_intComp_self (hsubA he₁), he₁G, hv₁⟩, ⟨e₂, he₂G, he₂notic, hv₂⟩⟩
      exact (Finset.mem_filter.mp he₁).2 ▸ hvic
    · obtain ⟨e₀, he₀⟩ := hne
      intro v hv
      have hvic : v ∈ G.bd (G.intComp A e₀) := (Finset.mem_filter.mp he₀).2.symm ▸ hv
      obtain ⟨⟨e₁, he₁, he₁G, hv₁⟩, _⟩ := mem_bd.mp hvic
      obtain ⟨_, ⟨e₂, he₂G, he₂notA, hv₂⟩⟩ := mem_bd.mp (G.intComp_bd_subset hvic)
      exact mem_bd.mpr ⟨⟨e₁, hic_in e₀ he₀ he₁, he₁G, hv₁⟩,
        ⟨e₂, he₂G, fun h => he₂notA (hsubA h), hv₂⟩⟩
  refine ⟨hbd_eq, fun C hC => ?_⟩
  rw [hbd_eq]
  obtain ⟨e, heC⟩ := hC.2.1.1
  have heS : e ∈ G.semiIntComp A B := hC.1 heC
  have heA : e ∈ A := hsubA heS
  have hic_ic := G.intComp_isInternalComponent hA heA
  -- `C` is internally connected in `A`, and `e ∈ C ∩ intComp A e`, so `C ⊆ intComp A e`,
  -- and `intComp A e ⊆ semiIntComp A B` is internally connected, so `C = intComp A e`!
  have hC_sub_ic : C ⊆ G.intComp A e := by
    obtain ⟨Cmax, hCmaxA, hCsub, hCmax_ic⟩ :
        ∃ Cmax, G.IsInternalComponent A Cmax ∧ C ⊆ Cmax ∧ True := by
      -- Take a maximal internally connected superset of `C` in `A`.
      classical
      let U := A.powerset.filter (fun D => C ⊆ D ∧ G.IsInternallyConnected D)
      have hUne : U.Nonempty := ⟨C, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (hC.1.trans hsubA), Finset.Subset.refl C, hC.2.1⟩⟩
      obtain ⟨M, hMU, hMmax⟩ := U.exists_max_image Finset.card hUne
      have hMA := Finset.mem_powerset.mp (Finset.mem_filter.mp hMU).1
      obtain ⟨hCM, hMic⟩ := (Finset.mem_filter.mp hMU).2
      refine ⟨M, ⟨hMA, hMic, fun D hDA hMD hDic => ?_⟩, hCM, trivial⟩
      have hle := hMmax D (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hDA, hCM.trans hMD, hDic⟩)
      exact (Finset.eq_of_subset_of_card_le hMD hle).symm
    obtain ⟨e', he'A, rfl⟩ := (G.isInternalComponent_iff_exists_intComp hA).mp hCmaxA
    have he_in : e ∈ G.intComp A e' := hCsub heC
    rwa [G.intComp_eq_of_mem he_in]
  have hCeq : G.intComp A e = C := hC.2.2 (G.intComp A e) (hic_in e heS) hC_sub_ic hic_ic.2.1
  rw [← hCeq]
  exact (Finset.mem_filter.mp heS).2

/-! ## Korhonen, Lemma 13.1 (`lem:bigenoughunbreak`) -/

/-- **Korhonen, Lemma 13.1 (`lem:bigenoughunbreak`):**
> Let `G` be a hypergraph that is `(s, k - 1)`-unbreakable, and let `C ⊆ E(G)` so that
> `λ(C) < k`, `|V(C)| ≥ 3s` and `|V(C̄)| ≥ s`. Then, `C` is tri-well-linked. -/
theorem isTriWellLinked_of_unbreakable {G : HGraph V E} {s k : ℕ} {C : Finset E}
    (hunbr : G.IsUnbreakable s (k - 1)) (hC : C ⊆ G.edges) (hlam : G.lam C < k)
    (hVC : 3 * s ≤ (G.edgeVerts C).card) (hVCc : s ≤ (G.edgeVerts (G.compl C)).card) :
    G.IsTriWellLinked C := by
  intro B₁ B₂ B₃ hu _ _ _
  by_contra hlt
  rw [not_or, not_or, not_le, not_le, not_le] at hlt
  have hVC_le : (G.edgeVerts C).card ≤
      (G.edgeVerts B₁).card + (G.edgeVerts B₂).card + (G.edgeVerts B₃).card := by
    rw [← hu, G.edgeVerts_union, G.edgeVerts_union]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have hcontra_part : ∀ B ⊆ C, G.lam B < G.lam C → s ≤ (G.edgeVerts B).card → False := by
    intro B hBC hBlam hBcard
    have hBG : B ⊆ G.edges := hBC.trans hC
    have hcomp_sub : G.compl C ⊆ G.compl B := fun e he =>
      mem_compl.mpr ⟨(mem_compl.mp he).1, fun h => (mem_compl.mp he).2 (hBC h)⟩
    have hVcomp : s ≤ (G.edgeVerts (G.compl B)).card :=
      hVCc.trans (Finset.card_le_card (G.edgeVerts_mono hcomp_sub))
    have h1 : G.edgeVerts B ∩ G.verts = G.edgeVerts B :=
      Finset.inter_eq_left.mpr (G.edgeVerts_subset_verts hBG)
    have h2 : G.edgeVerts (G.compl B) ∩ G.verts = G.edgeVerts (G.compl B) :=
      Finset.inter_eq_left.mpr (G.edgeVerts_subset_verts (G.compl_subset B))
    rcases hunbr B hBG (by omega) with ha | hb
    · rw [h1] at ha; omega
    · rw [h2] at hb; omega
  by_cases h1 : s ≤ (G.edgeVerts B₁).card
  · exact hcontra_part B₁ (hu ▸ Finset.subset_union_left.trans Finset.subset_union_left) hlt.1 h1
  · by_cases h2 : s ≤ (G.edgeVerts B₂).card
    · exact hcontra_part B₂ (hu ▸ Finset.subset_union_right.trans Finset.subset_union_left) hlt.2.1 h2
    · exact hcontra_part B₃ (hu ▸ Finset.subset_union_right) hlt.2.2 (by omega)

/-! ## Korhonen, Lemma 13.2 (`lem:ktubnsmallwitness`) -/

/-- **Korhonen, Lemma 13.2 (`lem:ktubnsmallwitness`):**
> Let `s₁`, `s₂`, and `k` be integers so that `s₁ ≥ 3 s₂` and `s₁ ≥ k`. If `G` is a normal
> hypergraph that is `k`-tangle-unbreakable and `(s₂, k - 1)`-unbreakable, but not
> `(s₁, k)`-unbreakable, then there exists a set `A ⊆ E(G)` so that `λ(A) < k`,
> `s₁ ≤ |V(A)| ≤ 2 s₁`, and `|V(Ā)| ≥ s₁`. -/
theorem exists_small_unbreak_witness {G : HGraph V E} {s₁ s₂ k : ℕ}
    (hs12 : 3 * s₂ ≤ s₁) (hks1 : k ≤ s₁) (hnorm : G.IsNormal)
    (htunb : G.IsTangleUnbreakable k) (hunbr2 : G.IsUnbreakable s₂ (k - 1))
    (hnot : ¬ G.IsUnbreakable s₁ k) :
    ∃ A ⊆ G.edges, G.lam A < k ∧ s₁ ≤ (G.edgeVerts A).card ∧
      (G.edgeVerts A).card ≤ 2 * s₁ ∧ s₁ ≤ (G.edgeVerts (G.compl A)).card := by
  classical
  unfold IsUnbreakable IsUnbreakableSet at hnot
  push Not at hnot
  obtain ⟨A₀, hA₀, hA₀lam, hA₀1, hA₀2⟩ := hnot
  rw [Finset.inter_eq_left.mpr (G.edgeVerts_subset_verts hA₀)] at hA₀1
  rw [Finset.inter_eq_left.mpr (G.edgeVerts_subset_verts (G.compl_subset A₀))] at hA₀2
  by_cases hle1 : (G.edgeVerts A₀).card ≤ 2 * s₁
  · exact ⟨A₀, hA₀, hA₀lam, hA₀1, hle1, hA₀2⟩
  by_cases hle2 : (G.edgeVerts (G.compl A₀)).card ≤ 2 * s₁
  · exact ⟨G.compl A₀, G.compl_subset A₀, by rwa [G.lam_compl], hA₀2, hle2,
      by rwa [G.compl_compl hA₀]⟩
  push Not at hle1 hle2
  -- Both `A₀` and `Ā₀` have `> 2 s₁ ≥ 3 s₂` vertices, so `(A₀, Ā₀)` is doubly tri-well-linked.
  have hdtwl : G.IsDoublyTriWellLinked A₀ :=
    ⟨isTriWellLinked_of_unbreakable hunbr2 hA₀ hA₀lam (by omega) (by omega),
     isTriWellLinked_of_unbreakable hunbr2 (G.compl_subset A₀) (by rwa [G.lam_compl])
       (by omega) (by rw [G.compl_compl hA₀]; omega)⟩
  -- Core step on the side `X ∈ {A₀, Ā₀}` with `bw(G ◁ X) ≤ λ(X)`.
  have hside : ∀ X : Finset E, X ⊆ G.edges → G.lam X < k →
      2 * s₁ < (G.edgeVerts X).card → 2 * s₁ < (G.edgeVerts (G.compl X)).card →
      (G.contractSet X).branchWidth ≤ G.lam X →
      ∃ A ⊆ G.edges, G.lam A < k ∧ s₁ ≤ (G.edgeVerts A).card ∧
        (G.edgeVerts A).card ≤ 2 * s₁ ∧ s₁ ≤ (G.edgeVerts (G.compl A)).card := by
    intro X hX hXlam hVX hVXc hbw
    -- Extract a cubic branch decomposition `𝒯` of `G ◁ X` of width `≤ λ(X)`.
    have hno_t : ¬ ∃ 𝒮 : Set (Finset (Option E)), (G.contractSet X).IsTangle (G.lam X + 1) 𝒮 :=
      ((G.contractSet X).branchWidth_le_iff_no_tangle (G.lam X)).mp hbw
    -- Since `|V(X̄)| > 2 s₁ ≥ 2 k > 2 λ(X)`, `G ◁ X` has at least 2 edges (cannot be just `{none}`).
    have hcard_ge2 : 2 ≤ (G.contractSet X).edges.card := by
      by_contra hlt
      have heq1 : (G.contractSet X).edges = {none} :=
        (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (G.none_mem_contractSet X))
          (by rw [Finset.card_singleton]; omega)).symm
      have hverts1 : (G.contractSet X).verts = G.bd X := by
        rw [verts, heq1, edgeVerts_singleton]; rfl
      rw [G.verts_contractSet X] at hverts1
      have hle : (G.edgeVerts (G.compl X)).card ≤ G.lam X := by rw [hverts1]; rfl
      omega
    -- Obtain a cubic branch decomposition of `G ◁ X` achieving `branchWidth`.
    have hex_bd : ∃ 𝒯 : SuperbranchDecomp (G.contractSet X), 𝒯.IsCubic ∧ 𝒯.adhSize ≤ G.lam X := by
      obtain ⟨𝒯, h𝒯c, h𝒯w⟩ := (G.contractSet X).exists_cubic_width_le_of_branchWidth_le hbw
      have hnot1 : ¬ (G.contractSet X).edges.card ≤ 1 := by omega
      rw [SuperbranchDecomp.width, ite_eq_right hnot1] at h𝒯w
      exact ⟨𝒯, h𝒯c, h𝒯w⟩
    obtain ⟨𝒯, hcubic, hadh⟩ := hex_bd
    let r := 𝒯.lmap.symm ⟨none, G.none_mem_contractSet X⟩
    have hT := 𝒯.isTree_of_nonempty ⟨r.1⟩
    let heavyEdges : Finset (𝒯.ι × 𝒯.ι) := Finset.univ.filter fun q =>
      𝒯.tree.Adj q.1 q.2 ∧ r.1 ∈ treeBranch 𝒯.tree q.1 q.2 ∧
      2 * s₁ ≤ ((G.contractSet X).edgeVerts (𝒯.edgeSide q.1 q.2)).card
    -- `r` has a neighbour `u₀`, and `(u₀, r) ∈ heavyEdges`!
    have hex_nbr_r : ∃ u₀ : 𝒯.ι, 𝒯.tree.Adj u₀ r.1 := by
      obtain ⟨y, hyG, hyne⟩ : ∃ y ∈ (G.contractSet X).edges, y ≠ none := by
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.contractSet X).edges.card)
        by_cases han : a = none
        · exact ⟨b, hb, han ▸ hab.symm⟩
        · exact ⟨a, ha, han⟩
      let ℓ := 𝒯.lmap.symm ⟨y, hyG⟩
      have hne : r.1 ≠ ℓ.1 := by
        intro h
        have := congrArg (fun z => (𝒯.lmap z).1) (Subtype.ext h : r = ℓ)
        simp [r, ℓ] at this; exact hyne this.symm
      obtain ⟨p, _, _⟩ := hT.existsUnique_path r.1 ℓ.1
      have hstep : ∀ {a b : 𝒯.ι}, a ≠ b → 𝒯.tree.Walk a b → ∃ w, 𝒯.tree.Adj a w := by
        intro a b hab q
        cases q with
        | nil => exact (hab rfl).elim
        | @cons _ w _ haw _ => exact ⟨w, haw⟩
      obtain ⟨u₀, hru₀⟩ := hstep hne p
      exact ⟨u₀, hru₀.symm⟩
    obtain ⟨u₀, hu₀r⟩ := hex_nbr_r
    have hu₀r_mem : (u₀, r.1) ∈ heavyEdges := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀r, adj_mem_treeBranch hT hu₀r, ?_⟩
      have hside_eq : 𝒯.edgeSide u₀ r.1 = (G.contractSet X).compl {none} := by
        rw [𝒯.edgeSide_symm hu₀r.symm, 𝒯.edgeSide_leaf r.2 hu₀r.symm]
        have hval : 𝒯.leafVal r.1 r.2 = none := by
          change (𝒯.lmap (𝒯.lmap.symm ⟨none, _⟩)).1 = none; simp
        rw [hval]
      have hVeq : (G.contractSet X).edgeVerts (𝒯.edgeSide u₀ r.1) = G.edgeVerts (G.compl X) := by
        rw [hside_eq]
        ext v
        simp only [mem_edgeVerts, mem_compl, Finset.mem_singleton]
        constructor
        · rintro ⟨y, ⟨hyG, hyne⟩, hvy⟩
          cases y with
          | none => exact (hyne rfl).elim
          | some e => exact ⟨e, mem_compl.mp (some_mem_contractSet.mp hyG), hvy⟩
        · rintro ⟨e, he, hve⟩
          exact ⟨some e, ⟨some_mem_contractSet.mpr (mem_compl.mpr he), Option.some_ne_none e⟩, hve⟩
      rw [hVeq]; omega
    -- Choose `(x, p) ∈ heavyEdges` maximizing `dist r.1 x`.
    obtain ⟨⟨x, p⟩, hxp_mem, hxp_max⟩ :=
      heavyEdges.exists_max_image (fun q => 𝒯.tree.dist r.1 q.1) ⟨(u₀, r.1), hu₀r_mem⟩
    obtain ⟨_, hxp, hr_in, hVxp⟩ := Finset.mem_filter.mp hxp_mem
    dsimp only at hxp hr_in hVxp
    -- `none ∉ 𝒯.edgeSide x p` because `r.1 ∈ treeBranch T x p`.
    have hnone_not : ∀ a b : 𝒯.ι, 𝒯.tree.Adj a b → r.1 ∈ treeBranch 𝒯.tree a b →
        none ∉ 𝒯.edgeSide a b := by
      intro a b hab hrb hmem
      obtain ⟨_, hm⟩ := (𝒯.mem_edgeSide).mp hmem
      exact notMem_treeBranch_symm hrb hm
    -- `x` cannot be a leaf (because `G ◁ X` is normal, so `|V(e)| = λ({e}) ≤ adhSize ≤ λ(X) < k ≤ 2 s₁`).
    have hx_not_leaf : ¬ 𝒯.tree.degree x ≤ 1 := by
      intro hxleaf
      have hside_x := 𝒯.edgeSide_leaf hxleaf hxp
      have hcard_x : ((G.contractSet X).edgeVerts (𝒯.edgeSide x p)).card ≤ G.lam X := by
        rw [hside_x, edgeVerts_singleton]
        have hnormX : (G.contractSet X).IsNormal := hnorm.contractSet X
        have hlam_x : (G.contractSet X).lam {𝒯.leafVal x hxleaf} =
            ((G.contractSet X).inc (𝒯.leafVal x hxleaf)).card :=
          hnormX.lam_singleton (𝒯.leafVal_mem x hxleaf)
        rw [← hlam_x]
        have hadh_x : (𝒯.adh x p).card ≤ G.lam X := (𝒯.card_adh_le_adhSize hxp).trans hadh
        rwa [SuperbranchDecomp.adh, hside_x] at hadh_x
      omega
    -- Since `𝒯` is cubic, `𝒯.tree.degree x = 3`, so `x` has two other neighbours `c₁, c₂ ≠ p`.
    have hdeg3 : 𝒯.tree.degree x = 3 := (hcubic x).resolve_left hx_not_leaf
    have hcard_rem : ((𝒯.tree.neighborFinset x).erase p).card = 2 := by
      rw [Finset.card_erase_of_mem (𝒯.mem_nbr.mpr hxp), SimpleGraph.card_neighborFinset_eq_degree, hdeg3]
    obtain ⟨c₁, c₂, hcne, hpair⟩ := Finset.card_eq_two.mp hcard_rem
    have hc1_mem : c₁ ∈ (𝒯.tree.neighborFinset x).erase p := hpair ▸ Finset.mem_insert_self _ _
    have hc2_mem : c₂ ∈ (𝒯.tree.neighborFinset x).erase p :=
      hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hxc1 : 𝒯.tree.Adj x c₁ := 𝒯.mem_nbr.mp (Finset.mem_of_mem_erase hc1_mem)
    have hxc2 : 𝒯.tree.Adj x c₂ := 𝒯.mem_nbr.mp (Finset.mem_of_mem_erase hc2_mem)
    have hc1ne : c₁ ≠ p := Finset.ne_of_mem_erase hc1_mem
    have hc2ne : c₂ ≠ p := Finset.ne_of_mem_erase hc2_mem
    -- Both `c₁, c₂` are children of `x` (so `r.1 ∈ treeBranch T cᵢ x` and `dist r.1 cᵢ = dist r.1 x + 1`).
    have hchild_props : ∀ c : 𝒯.ι, 𝒯.tree.Adj x c → c ≠ p →
        r.1 ∈ treeBranch 𝒯.tree c x ∧
        ((G.contractSet X).edgeVerts (𝒯.edgeSide c x)).card < 2 * s₁ := by
      intro c hxc hcne_p
      have hrc : r.1 ∈ treeBranch 𝒯.tree c x :=
        treeBranch_subset_of_adj_ne hT hxc.symm hxp hcne_p.symm hr_in
      refine ⟨hrc, ?_⟩
      by_contra hge
      push Not at hge
      have hc_mem : (c, x) ∈ heavyEdges :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxc.symm, hrc, hge⟩
      have hdist_c : 𝒯.tree.dist r.1 c = 𝒯.tree.dist r.1 x + 1 :=
        dist_eq_add_one_of_mem_treeBranch hT hxc.symm hrc
      have hle := hxp_max (c, x) hc_mem
      dsimp only at hle
      omega
    obtain ⟨hr1, hVc1⟩ := hchild_props c₁ hxc1 hc1ne
    obtain ⟨hr2, hVc2⟩ := hchild_props c₂ hxc2 hc2ne
    -- `𝒯.edgeSide x p = 𝒯.edgeSide c₁ x ∪ 𝒯.edgeSide c₂ x`.
    have hside_union : 𝒯.edgeSide x p = 𝒯.edgeSide c₁ x ∪ 𝒯.edgeSide c₂ x := by
      apply Finset.Subset.antisymm
      · intro y hy
        have hU : y ∈ (𝒯.tree.neighborFinset x).biUnion (fun s => 𝒯.edgeSide s x) := by
          rw [𝒯.biUnion_edgeSide_eq_edges (by omega)]; exact 𝒯.edgeSide_subset x p hy
        obtain ⟨s, hsN, hys⟩ := Finset.mem_biUnion.mp hU
        have hsp : s ≠ p := by
          rintro rfl
          rw [𝒯.edgeSide_symm hxp] at hys
          exact (mem_compl.mp hys).2 hy
        have hs_er : s ∈ (𝒯.tree.neighborFinset x).erase p := Finset.mem_erase.mpr ⟨hsp, hsN⟩
        rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hs_er
        rcases hs_er with rfl | rfl
        · exact Finset.mem_union_left _ hys
        · exact Finset.mem_union_right _ hys
      · exact Finset.union_subset
          (𝒯.edgeSide_subset_of_adj_ne hxp.symm hxc1 hc1ne)
          (𝒯.edgeSide_subset_of_adj_ne hxp.symm hxc2 hc2ne)
    have hVsum : 2 * s₁ ≤ ((G.contractSet X).edgeVerts (𝒯.edgeSide c₁ x)).card +
        ((G.contractSet X).edgeVerts (𝒯.edgeSide c₂ x)).card := by
      calc 2 * s₁ ≤ ((G.contractSet X).edgeVerts (𝒯.edgeSide x p)).card := hVxp
        _ = ((G.contractSet X).edgeVerts (𝒯.edgeSide c₁ x) ∪
            (G.contractSet X).edgeVerts (𝒯.edgeSide c₂ x)).card := by rw [hside_union, edgeVerts_union]
        _ ≤ _ := Finset.card_union_le _ _
    -- Pick the child `c ∈ {c₁, c₂}` with `s₁ ≤ |V(L(cx⃗))| < 2 s₁` and expand to `G`.
    have hfinish : ∀ c : 𝒯.ι, 𝒯.tree.Adj x c → r.1 ∈ treeBranch 𝒯.tree c x →
        s₁ ≤ ((G.contractSet X).edgeVerts (𝒯.edgeSide c x)).card →
        ((G.contractSet X).edgeVerts (𝒯.edgeSide c x)).card < 2 * s₁ →
        ∃ A ⊆ G.edges, G.lam A < k ∧ s₁ ≤ (G.edgeVerts A).card ∧
          (G.edgeVerts A).card ≤ 2 * s₁ ∧ s₁ ≤ (G.edgeVerts (G.compl A)).card := by
      intro c hxc hrc hlo hhi
      let D := 𝒯.edgeSide c x
      have hDsub : D ⊆ (G.contractSet X).edges := 𝒯.edgeSide_subset c x
      have hnoneD : none ∉ D := hnone_not c x hxc.symm hrc
      let A := expandSet X D
      have hAsub : A ⊆ G.edges := expandSet_subset_edges hX hDsub
      have hVA : G.edgeVerts A = (G.contractSet X).edgeVerts D := by
        ext v
        simp only [mem_edgeVerts, A, mem_expandSet]
        constructor
        · rintro ⟨e, ⟨h, _⟩ | hsome, hve⟩
          · exact (hnoneD h).elim
          · exact ⟨some e, hsome, hve⟩
        · rintro ⟨y, hyD, hvy⟩
          cases y with
          | none => exact (hnoneD hyD).elim
          | some e => exact ⟨e, Or.inr hyD, hvy⟩
      have hX_in_Ac : X ⊆ G.compl A := fun e heX =>
        mem_compl.mpr ⟨hX heX, fun heA => by
          rcases mem_expandSet.mp heA with ⟨h, _⟩ | hsome
          · exact hnoneD h
          · exact (mem_compl.mp (some_mem_contractSet.mp (hDsub hsome))).2 heX⟩
      have hlamA : G.lam A < k := by
        rw [← lam_contractSet hX hDsub]
        have hle := (𝒯.card_adh_le_adhSize hxc.symm).trans hadh
        exact lt_of_le_of_lt hle hXlam
      refine ⟨A, hAsub, hlamA, by rw [hVA]; exact hlo, by rw [hVA]; exact Nat.le_of_lt hhi, ?_⟩
      have := Finset.card_le_card (G.edgeVerts_mono hX_in_Ac)
      omega
    by_cases h1 : s₁ ≤ ((G.contractSet X).edgeVerts (𝒯.edgeSide c₁ x)).card
    · exact hfinish c₁ hxc1 hr1 h1 hVc1
    · exact hfinish c₂ hxc2 hr2 (by omega) hVc2
  rcases branchWidth_contractSet_le_or htunb hA₀ hdtwl hA₀lam with hbw1 | hbw2
  · exact hside A₀ hA₀ hA₀lam hle1 hle2 hbw1
  · exact hside (G.compl A₀) (G.compl_subset A₀) (by rwa [G.lam_compl]) hle2
      (by rwa [G.compl_compl hA₀]) (by rwa [G.lam_compl])

/-! ## Korhonen, Lemma 13.3 (`lem:tubrimprunbrklem`) -/

/-- **Korhonen, Lemma 13.3 (`lem:tubrimprunbrklem`):**
> If a normal hypergraph `G` is `k`-tangle-unbreakable and does not have `(s(p), h(p), p)`-chips
> for any `p ∈ [1, k]`, then `G` is `(u(k), k)`-unbreakable. -/
theorem isUnbreakable_of_no_chips {G : HGraph V E} {k : ℕ}
    (hnorm : G.IsNormal) (htunb : G.IsTangleUnbreakable k)
    (hnochip : ∀ p : ℕ, 1 ≤ p → p ≤ k → ∀ C : Finset E, ¬ G.IsChip (chipS p) (chipH p) p C) :
    G.IsUnbreakable (chipU k) k := by
  classical
  -- Prove by strong induction on `p ≤ k` that `G` is `(u(p), p)`-unbreakable.
  suffices ∀ p : ℕ, p ≤ k → G.IsUnbreakable (chipU p) p by exact this k le_rfl
  intro p
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro hpk
    by_cases hp0 : p = 0
    · subst hp0; intro A _ hlam; exact (Nat.not_lt_zero _ hlam).elim
    have hp1 : 1 ≤ p := by omega
    by_contra hnot
    -- `G` is `(u(p - 1), p - 1)`-unbreakable by IH, and `p`-tangle-unbreakable since `p ≤ k`.
    have hunbr_prev : G.IsUnbreakable (chipU (p - 1)) (p - 1) := ih (p - 1) (by omega) (by omega)
    have htunb_p : G.IsTangleUnbreakable p := fun A k₁ k₂ 𝒯₁ 𝒯₂ hd =>
      le_trans hpk (htunb A k₁ k₂ 𝒯₁ 𝒯₂ hd)
    have h3u : 3 * chipU (p - 1) ≤ chipU p := by
      by_cases hp2 : 2 ≤ p
      · exact le_trans (le_of_lt (three_mul_chipU_lt_chipS hp2)) (chipS_le_chipU p)
      · have : p - 1 = 0 := by omega
        rw [this]; simp [chipU]
    -- Apply Lemma 13.2 to get `A ⊆ E(G)` with `λ(A) < p`, `u(p) ≤ |V(A)| ≤ h(p)`, `|V(Ā)| ≥ u(p)`.
    obtain ⟨A, hA, hAlam, hVA_lo, hVA_hi, hVAc⟩ :=
      exists_small_unbreak_witness h3u (le_chipU hp1) hnorm htunb_p hunbr_prev hnot
    -- Cover `V(A)` by `V(semiIntComp A B)` over `B ∈ (G.bd A).powerset`, stratified by `d = B.card < p`.
    have hVcover : G.edgeVerts A ⊆
        (Finset.range p).biUnion fun d =>
          ((G.bd A).powersetCard d).biUnion fun B => G.edgeVerts (G.semiIntComp A B) := by
      intro v hv
      obtain ⟨e, heA, hve⟩ := mem_edgeVerts.mp hv
      let B := G.bd (G.intComp A e)
      have hBsub : B ⊆ G.bd A := G.intComp_bd_subset
      have hBcard : B.card < p := lt_of_le_of_lt (Finset.card_le_card hBsub) hAlam
      refine Finset.mem_biUnion.mpr ⟨B.card, Finset.mem_range.mpr hBcard,
        Finset.mem_biUnion.mpr ⟨B, Finset.mem_powersetCard.mpr ⟨hBsub, rfl⟩, ?_⟩⟩
      exact mem_edgeVerts.mpr ⟨e, Finset.mem_filter.mpr ⟨heA, rfl⟩, hve⟩
    have hsum_ge : chipU p ≤ ∑ d ∈ Finset.range p,
        ∑ B ∈ (G.bd A).powersetCard d, (G.edgeVerts (G.semiIntComp A B)).card := by
      calc chipU p ≤ (G.edgeVerts A).card := hVA_lo
        _ ≤ ((Finset.range p).biUnion fun d =>
              ((G.bd A).powersetCard d).biUnion fun B => G.edgeVerts (G.semiIntComp A B)).card :=
            Finset.card_le_card hVcover
        _ ≤ ∑ d ∈ Finset.range p,
              (((G.bd A).powersetCard d).biUnion fun B => G.edgeVerts (G.semiIntComp A B)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ d ∈ Finset.range p,
              ∑ B ∈ (G.bd A).powersetCard d, (G.edgeVerts (G.semiIntComp A B)).card :=
            Finset.sum_le_sum fun d _ => Finset.card_biUnion_le
    -- Pigeonhole 1: some `d < p` has inner sum `≥ s(p)`.
    have hex_d : ∃ d ∈ Finset.range p,
        chipS p ≤ ∑ B ∈ (G.bd A).powersetCard d, (G.edgeVerts (G.semiIntComp A B)).card := by
      by_contra hall
      push Not at hall
      have hlt_sum : ∑ d ∈ Finset.range p,
          ∑ B ∈ (G.bd A).powersetCard d, (G.edgeVerts (G.semiIntComp A B)).card <
          ∑ _d ∈ Finset.range p, chipS p :=
        Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩ hall
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← chipU_eq_mul_chipS] at hlt_sum
      omega
    obtain ⟨d, hd_mem, hd_sum⟩ := hex_d
    have hd_lt : d < p := Finset.mem_range.mp hd_mem
    -- Pigeonhole 2: `|powersetCard d (bd A)| = choose (λ(A)) d ≤ p^(p - 1 - d)`, so some `B` has
    -- `|V(semiIntComp A B)| ≥ s(d + 1)`.
    have hpow_card : ((G.bd A).powersetCard d).card ≤ p ^ (p - 1 - d) := by
      rw [Finset.card_powersetCard]
      by_cases hdle : d ≤ G.lam A
      · calc Nat.choose (G.lam A) d
            ≤ Nat.choose (p - 1) d := Nat.choose_le_choose d (by omega)
          _ = Nat.choose (p - 1) (p - 1 - d) := (Nat.choose_symm (by omega)).symm
          _ ≤ (p - 1) ^ (p - 1 - d) := choose_le_pow (p - 1) (p - 1 - d)
          _ ≤ p ^ (p - 1 - d) := Nat.pow_le_pow_left (by omega) _
      · have hlt : (G.bd A).card < d := by unfold lam at hdle; omega
        rw [Nat.choose_eq_zero_of_lt hlt]; exact Nat.zero_le _
    have hex_B : ∃ B ∈ (G.bd A).powersetCard d,
        chipS (d + 1) ≤ (G.edgeVerts (G.semiIntComp A B)).card := by
      by_contra hall
      push Not at hall
      have hle_sum : ∑ B ∈ (G.bd A).powersetCard d, (G.edgeVerts (G.semiIntComp A B)).card ≤
          ((G.bd A).powersetCard d).card * (chipS (d + 1) - 1) := by
        calc _ ≤ ∑ _B ∈ (G.bd A).powersetCard d, (chipS (d + 1) - 1) :=
              Finset.sum_le_sum fun B hB => by have := hall B hB; omega
          _ = _ := by rw [Finset.sum_const, smul_eq_mul]
      have hsp_eq : chipS p = p ^ (p - 1 - d) * p ^ (p + d) := by
        simp only [chipS, ite_eq_right hp0, ← pow_add]
        congr 1; omega
      have hsd_le : chipS (d + 1) ≤ p ^ (p + d) := chipS_le_pow_add hp1 hd_lt
      have hsd_pos : 1 ≤ chipS (d + 1) := chipS_pos (by omega)
      have hmul_lt : ((G.bd A).powersetCard d).card * (chipS (d + 1) - 1) <
          p ^ (p - 1 - d) * p ^ (p + d) := by
        calc ((G.bd A).powersetCard d).card * (chipS (d + 1) - 1)
            ≤ p ^ (p - 1 - d) * (chipS (d + 1) - 1) := Nat.mul_le_mul_right _ hpow_card
          _ < p ^ (p - 1 - d) * p ^ (p + d) :=
              Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by omega))
      omega
    obtain ⟨B, hBmem, hVC_lo⟩ := hex_B
    have hBcard : B.card = d := (Finset.mem_powersetCard.mp hBmem).2
    let C := G.semiIntComp A B
    have hCA : C ⊆ A := G.semiIntComp_subset A B
    have hCG : C ⊆ G.edges := hCA.trans hA
    have hCne : C.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have : (G.edgeVerts C).card = 0 := by rw [hemp, edgeVerts_empty, Finset.card_empty]
      dsimp only [C] at this
      have := chipS_pos (p := d + 1) (by omega)
      omega
    obtain ⟨hbdC, hsicC⟩ := G.semiIntComp_props hA hCne
    change G.bd C = B at hbdC
    change G.IsSemiInternallyConnected C at hsicC
    have hlamC : G.lam C = d := by simp only [lam, hbdC, hBcard]
    -- `|V(C)| ≤ h(d + 1)` (otherwise `d + 1 < p` and `(C, C̄)` contradicts `(u(d+1), d+1)`-unbreakability).
    have hVC_hi : (G.edgeVerts C).card ≤ chipH (d + 1) := by
      by_contra hgt
      push Not at hgt
      have hVC_leA : (G.edgeVerts C).card ≤ chipH p :=
        (Finset.card_le_card (G.edgeVerts_mono hCA)).trans (by simpa [chipH] using hVA_hi)
      have hd1_lt_p : d + 1 < p := by
        by_contra hge
        have : d + 1 = p := by omega
        rw [this] at hgt; omega
      have hunbr_d1 := ih (d + 1) hd1_lt_p (by omega)
      have hcomp_sub : G.compl A ⊆ G.compl C := fun e he =>
        mem_compl.mpr ⟨(mem_compl.mp he).1, fun h => (mem_compl.mp he).2 (hCA h)⟩
      have hVcomp : chipU (d + 1) ≤ (G.edgeVerts (G.compl C)).card :=
        (chipU_mono (by omega)).trans (hVAc.trans (Finset.card_le_card (G.edgeVerts_mono hcomp_sub)))
      have h1 : G.edgeVerts C ∩ G.verts = G.edgeVerts C :=
        Finset.inter_eq_left.mpr (G.edgeVerts_subset_verts hCG)
      have h2 : G.edgeVerts (G.compl C) ∩ G.verts = G.edgeVerts (G.compl C) :=
        Finset.inter_eq_left.mpr (G.edgeVerts_subset_verts (G.compl_subset C))
      rcases hunbr_d1 C hCG (by omega) with ha | hb
      · rw [h1] at ha; unfold chipH at hgt; omega
      · rw [h2] at hb; omega
    -- Case 1: some internal component `C'` of `C` has `|V(C')| > d` and `∃ e ∈ C', λ({e}) ≥ d`.
    by_cases hbig : ∃ C' : Finset E, G.IsInternalComponent C C' ∧
        d < (G.edgeVerts C').card ∧ ∃ e ∈ C', d ≤ G.lam {e}
    · obtain ⟨C', hC'ic, hC'V, e, heC', helam⟩ := hbig
      have hbdC' : G.bd C' = G.bd C := hsicC C' hC'ic
      have hlamC' : G.lam C' = d := by simp only [lam, hbdC', hbdC, hBcard]
      exact hnochip (d + 1) (by omega) (by omega) C' (Or.inr
        ⟨hC'ic.1.trans hCG, by omega, by omega,
         (Finset.card_le_card (G.edgeVerts_mono hC'ic.1)).trans hVC_hi,
         hC'ic.2.1, e, heC', by simpa using helam⟩)
    · -- Case 2: take `C''` = union of internal components of `C` whose edges all have `λ({e}) < d`.
      push Not at hbig
      let C'' : Finset E := C.filter (fun e => ∀ e' ∈ G.intComp C e, G.lam {e'} < d)
      have hC''C : C'' ⊆ C := Finset.filter_subset _ _
      have hic_closed : ∀ e ∈ C'', G.intComp C e ⊆ C'' := by
        intro e he x hx
        have hxC : x ∈ C := G.intComp_subset C e hx
        have hEq := G.intComp_eq_of_mem hx
        exact Finset.mem_filter.mpr ⟨hxC, hEq ▸ (Finset.mem_filter.mp he).2⟩
      -- Every vertex `v ∈ V(C) \ bd(C)` belongs to `V(C'')`.
      have hint_in_C'' : G.edgeVerts C \ G.bd C ⊆ G.edgeVerts C'' := by
        intro v hv
        rw [Finset.mem_sdiff] at hv
        obtain ⟨e, heC, hve⟩ := mem_edgeVerts.mp hv.1
        have hic := G.intComp_isInternalComponent hCG heC
        have hbd_ic : G.bd (G.intComp C e) = G.bd C := hsicC _ hic
        have hVgt : d < (G.edgeVerts (G.intComp C e)).card := by
          have hssub : G.bd C ⊂ G.edgeVerts (G.intComp C e) := by
            rw [Finset.ssubset_iff_of_subset (hbd_ic ▸ G.bd_subset_edgeVerts (hic.1.trans hCG))]
            exact ⟨v, mem_edgeVerts.mpr ⟨e, G.mem_intComp_self heC, hve⟩, hv.2⟩
          have hlt := Finset.card_lt_card hssub
          rw [hbdC, hBcard] at hlt; exact hlt
        have hall_lt : ∀ e' ∈ G.intComp C e, G.lam {e'} < d := hbig (G.intComp C e) hic hVgt
        exact mem_edgeVerts.mpr ⟨e, Finset.mem_filter.mpr ⟨heC, hall_lt⟩, hve⟩
      -- Since `|V(C)| ≥ s(d + 1) ≥ d + 1 > d = |bd(C)|`, `V(C) \ bd(C)` is nonempty, so `C''` is nonempty!
      have hsd_gt : d < (G.edgeVerts C).card := lt_of_lt_of_le (by have := le_chipS (p := d + 1) (by omega); omega) hVC_lo
      have hdiff_ne : (G.edgeVerts C \ G.bd C).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        have hsub : G.edgeVerts C ⊆ G.bd C := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hsub
        rw [hbdC, hBcard] at this; omega
      obtain ⟨v₀, hv₀⟩ := hdiff_ne
      obtain ⟨e₀, he₀C'', _⟩ := mem_edgeVerts.mp (hint_in_C'' hv₀)
      have hbdC'' : G.bd C'' = G.bd C := by
        apply Finset.Subset.antisymm
        · intro v hv
          obtain ⟨⟨e₁, he₁, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂not, hv₂⟩⟩ := mem_bd.mp hv
          have he₂notic : e₂ ∉ G.intComp C e₁ := fun h => he₂not (hic_closed e₁ he₁ h)
          have hvic : v ∈ G.bd (G.intComp C e₁) :=
            mem_bd.mpr ⟨⟨e₁, G.mem_intComp_self (hC''C he₁), he₁G, hv₁⟩, ⟨e₂, he₂G, he₂notic, hv₂⟩⟩
          exact (hsicC _ (G.intComp_isInternalComponent hCG (hC''C he₁))) ▸ hvic
        · intro v hv
          have hvic : v ∈ G.bd (G.intComp C e₀) :=
            (hsicC _ (G.intComp_isInternalComponent hCG (hC''C he₀C''))).symm ▸ hv
          obtain ⟨⟨e₁, he₁, he₁G, hv₁⟩, _⟩ := mem_bd.mp hvic
          obtain ⟨_, ⟨e₂, he₂G, he₂notC, hv₂⟩⟩ := mem_bd.mp hv
          exact mem_bd.mpr ⟨⟨e₁, hic_closed e₀ he₀C'' he₁, he₁G, hv₁⟩,
            ⟨e₂, he₂G, fun h => he₂notC (hC''C h), hv₂⟩⟩
      have hVC''_eq : G.edgeVerts C'' = G.edgeVerts C := by
        apply Finset.Subset.antisymm (G.edgeVerts_mono hC''C)
        intro v hv
        by_cases hvbd : v ∈ G.bd C
        · exact G.bd_subset_edgeVerts (hC''C.trans hCG) (hbdC''.symm ▸ hvbd)
        · exact hint_in_C'' (Finset.mem_sdiff.mpr ⟨hv, hvbd⟩)
      have hsicC'' : G.IsSemiInternallyConnected C'' := by
        intro D hD
        rw [hbdC'']
        obtain ⟨e, heD⟩ := hD.2.1.1
        have heC'' : e ∈ C'' := hD.1 heD
        have heC : e ∈ C := hC''C heC''
        have hic := G.intComp_isInternalComponent hCG heC
        have hDsub : D ⊆ G.intComp C e := by
          let U := C.powerset.filter (fun M => D ⊆ M ∧ G.IsInternallyConnected M)
          have hUne : U.Nonempty := ⟨D, Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (hD.1.trans hC''C), Finset.Subset.refl D, hD.2.1⟩⟩
          obtain ⟨M, hMU, hMmax⟩ := U.exists_max_image Finset.card hUne
          have hMC := Finset.mem_powerset.mp (Finset.mem_filter.mp hMU).1
          obtain ⟨hDM, hMic⟩ := (Finset.mem_filter.mp hMU).2
          have hM_ic : G.IsInternalComponent C M :=
            ⟨hMC, hMic, fun K hKC hMK hKic => (Finset.eq_of_subset_of_card_le hMK
              (hMmax K (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hKC, hDM.trans hMK, hKic⟩))).symm⟩
          obtain ⟨e', he'C, rfl⟩ := (G.isInternalComponent_iff_exists_intComp hCG).mp hM_ic
          rwa [G.intComp_eq_of_mem (hDM heD)]
        have hDeq : G.intComp C e = D := hD.2.2 (G.intComp C e) (hic_closed e heC'') hDsub hic.2.1
        rw [← hDeq]
        exact hsicC _ hic
      have hlamC'' : G.lam C'' = d := by simp only [lam, hbdC'', hbdC, hBcard]
      exact hnochip (d + 1) (by omega) (by omega) C'' (Or.inl
        ⟨hC''C.trans hCG, by omega, by rw [hVC''_eq]; exact hVC_lo,
         by rw [hVC''_eq]; exact hVC_hi, hsicC'',
         fun e he => by simpa using (Finset.mem_filter.mp he).2 e (G.mem_intComp_self (hC''C he))⟩)

/-! ## Korhonen, Lemma 13.4 (`lem:connchiptriwl`) -/

/-- **Korhonen, Lemma 13.4 (`lem:connchiptriwl`):**
> Let `G` be a normal hypergraph and `k ≥ 1` an integer so that `G` is `(u(k-1), k-1)`-unbreakable
> and `k`-tangle-unbreakable. Let also `|V(G)| ≥ 2 h(k) + 4 u(k-1)`. If `C ⊆ E(G)` is an
> `(h(k), k)`-bigchip of `G`, then `(C, C̄)` is doubly tri-well-linked, `|C|, |C̄| ≥ 2`, and
> `λ(C) = k - 1`. -/
theorem bigChip_props {G : HGraph V E} {k : ℕ} {C : Finset E}
    (hnorm : G.IsNormal) (hk : 1 ≤ k)
    (hunbr : G.IsUnbreakable (chipU (k - 1)) (k - 1))
    (htunb : G.IsTangleUnbreakable k)
    (hV : 2 * chipH k + 4 * chipU (k - 1) ≤ G.verts.card)
    (hbig : G.IsBigChip (chipH k) k C) :
    G.IsDoublyTriWellLinked C ∧ 2 ≤ C.card ∧ 2 ≤ (G.compl C).card ∧ G.lam C = k - 1 := by
  obtain ⟨hC, hClam, hCgt, hChi, _, e, heC, helam⟩ := hbig
  -- `|C| ≥ 2` and `|C̄| ≥ 2` by normality.
  have hC_card : 2 ≤ C.card := by
    by_contra hlt; push Not at hlt
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : C.card ≤ 1) with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, edgeVerts_empty, Finset.card_empty] at hCgt; omega
    · obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp h1
      have he₀G : e₀ ∈ G.edges := hC (he₀ ▸ Finset.mem_singleton_self e₀)
      rw [he₀, edgeVerts_singleton, hnorm.lam_singleton he₀G] at hCgt; omega
  have hCc_card : 2 ≤ (G.compl C).card := by
    by_contra hlt; push Not at hlt
    have hVlt : (G.edgeVerts C).card < G.verts.card := by
      have := chipU_pos hk; unfold chipH at hV hChi; omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : (G.compl C).card ≤ 1) with h0 | h1
    · have hCe : C = G.edges := by
        rw [← G.compl_compl hC, Finset.card_eq_zero.mp h0, G.compl_empty]
      rw [hCe] at hVlt; exact lt_irrefl _ hVlt
    · obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp h1
      have hCe : C = G.compl {e₀} := by rw [← G.compl_compl hC, he₀]
      rw [hCe, hnorm.edgeVerts_compl_singleton e₀] at hVlt
      exact lt_irrefl _ hVlt
  -- Handle `k = 1` directly: `λ(C) = 0 = k - 1`, so both sides are trivially tri-well-linked.
  by_cases hk1 : k = 1
  · subst hk1
    have hlam0 : G.lam C = 0 := by omega
    refine ⟨⟨fun _ _ _ _ _ _ _ => Or.inl (by omega),
      fun _ _ _ _ _ _ _ => Or.inl (by rw [G.lam_compl]; omega)⟩, hC_card, hCc_card, hlam0⟩
  have hk2 : 2 ≤ k := by omega
  -- Claim 1: no `C' ⊆ E(G)` has `e ∈ C'`, `|V(C')| ≤ h(k) + 2 u(k-1)`, and `λ(C') < k - 1`.
  have hclaim1 : ∀ C' : Finset E, C' ⊆ G.edges → e ∈ C' →
      (G.edgeVerts C').card ≤ chipH k + 2 * chipU (k - 1) → ¬ G.lam C' < k - 1 := by
    intro C' hC' heC' hVC' hlam'
    have h𝒯₁ := (G.edgeTangle_isTangle (hC heC)).truncation_isTangle helam
    have h𝒯₂ := vertexCardTangle_isTangle hnorm (by omega : 1 ≤ k - 1)
      (le_chipU (by omega : 1 ≤ k - 1)) hunbr (by omega)
    have hVC'_compl : (G.edgeVerts C').card ≤ (G.edgeVerts (G.compl C')).card := by
      have hcov : G.verts = G.edgeVerts C' ∪ G.edgeVerts (G.compl C') := by
        rw [verts, ← G.union_compl hC', G.edgeVerts_union]
      have hle := Finset.card_union_le (G.edgeVerts C') (G.edgeVerts (G.compl C'))
      rw [← hcov] at hle; omega
    have hC'_in2 : C' ∈ G.vertexCardTangle (k - 1) := ⟨hC', hVC'_compl, hlam'⟩
    have hcC'_in1 : G.compl C' ∈ G.truncation (G.edgeTangle e) (k - 1) :=
      ⟨⟨G.compl_subset C', fun h => (mem_compl.mp h).2 heC',
        lt_of_lt_of_le (by rwa [G.lam_compl]) helam⟩, by rwa [G.lam_compl]⟩
    have hge := htunb C' (k - 1) (k - 1) (G.vertexCardTangle (k - 1))
      (G.truncation (G.edgeTangle e) (k - 1)) ⟨hC', h𝒯₂, h𝒯₁, hC'_in2, hcC'_in1⟩
    omega
  have hlam_eq : G.lam C = k - 1 := by
    by_contra hne
    exact hclaim1 C hC heC (by omega) (by omega)
  refine ⟨⟨?_, ?_⟩, hC_card, hCc_card, hlam_eq⟩
  · -- `C` is tri-well-linked.
    intro B₁ B₂ B₃ hu _ _ _
    by_contra hlt
    rw [not_or, not_or, not_le, not_le, not_le] at hlt
    have heU : e ∈ B₁ ∪ B₂ ∪ B₃ := hu.symm ▸ heC
    simp only [Finset.mem_union] at heU
    have hB1sub : B₁ ⊆ C := hu ▸ Finset.subset_union_left.trans Finset.subset_union_left
    have hB2sub : B₂ ⊆ C := hu ▸ Finset.subset_union_right.trans Finset.subset_union_left
    have hB3sub : B₃ ⊆ C := hu ▸ Finset.subset_union_right
    rcases heU with (h1 | h2) | h3
    · exact hclaim1 B₁ (hB1sub.trans hC) h1
        ((Finset.card_le_card (G.edgeVerts_mono hB1sub)).trans (by omega)) (by omega)
    · exact hclaim1 B₂ (hB2sub.trans hC) h2
        ((Finset.card_le_card (G.edgeVerts_mono hB2sub)).trans (by omega)) (by omega)
    · exact hclaim1 B₃ (hB3sub.trans hC) h3
        ((Finset.card_le_card (G.edgeVerts_mono hB3sub)).trans (by omega)) (by omega)
  · -- `C̄` is tri-well-linked.
    intro B₁ B₂ B₃ hu hd12 hd13 hd23
    by_contra hlt
    rw [not_or, not_or, not_le, not_le, not_le, G.lam_compl] at hlt
    have hVsum : G.verts.card ≤ (G.edgeVerts C).card +
        (G.edgeVerts B₁).card + (G.edgeVerts B₂).card + (G.edgeVerts B₃).card := by
      have hcov : G.verts = G.edgeVerts C ∪ G.edgeVerts B₁ ∪ G.edgeVerts B₂ ∪ G.edgeVerts B₃ := by
        rw [verts, ← G.union_compl hC, ← hu, G.edgeVerts_union, G.edgeVerts_union, G.edgeVerts_union,
          Finset.union_assoc, Finset.union_assoc]
        simp [Finset.union_assoc]
      rw [hcov]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
    -- WLOG `X` is one of `B₁, B₂, B₃` with `|V(X)| ≥ u(k - 1)`, and `Y, Z` are the other two.
    have hcontra_perm : ∀ X Y Z : Finset E, X ∪ Y ∪ Z = G.compl C →
        Disjoint X Y → Disjoint X Z → Disjoint Y Z →
        G.lam X < k - 1 → G.lam Y < k - 1 → G.lam Z < k - 1 →
        chipU (k - 1) ≤ (G.edgeVerts X).card → False := by
      intro X Y Z hXYZ hdXY hdXZ _ hXlam hYlam hZlam hVX
      have hsub_compl : ∀ W : Finset E, W ⊆ G.compl C → Disjoint X W →
          G.lam W < k - 1 → (G.edgeVerts W).card < chipU (k - 1) := by
        intro W hW hdXW hWlam
        have hWG : W ⊆ G.edges := hW.trans (G.compl_subset C)
        have hX_in_Wc : X ⊆ G.compl W := fun x hx =>
          mem_compl.mpr ⟨G.compl_subset C (hXYZ ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hx)),
            Finset.disjoint_left.mp hdXW hx⟩
        have hVWc : chipU (k - 1) ≤ (G.edgeVerts (G.compl W)).card :=
          hVX.trans (Finset.card_le_card (G.edgeVerts_mono hX_in_Wc))
        have h1 : G.edgeVerts W ∩ G.verts = G.edgeVerts W :=
          Finset.inter_eq_left.mpr (G.edgeVerts_subset_verts hWG)
        have h2 : G.edgeVerts (G.compl W) ∩ G.verts = G.edgeVerts (G.compl W) :=
          Finset.inter_eq_left.mpr (G.edgeVerts_subset_verts (G.compl_subset W))
        rcases hunbr W hWG hWlam with ha | hb
        · rwa [h1] at ha
        · rw [h2] at hb; omega
      have hVY := hsub_compl Y (hXYZ ▸ Finset.subset_union_right.trans Finset.subset_union_left) hdXY hYlam
      have hVZ := hsub_compl Z (hXYZ ▸ Finset.subset_union_right) hdXZ hZlam
      let C' := C ∪ Y ∪ Z
      have hC'eq : C' = G.compl X := by
        ext x
        simp only [C', Finset.mem_union, mem_compl]
        constructor
        · rintro ((hxC | hxY) | hxZ)
          · refine ⟨hC hxC, fun hxX => (mem_compl.mp (hXYZ ▸
              Finset.mem_union_left _ (Finset.mem_union_left _ hxX))).2 hxC⟩
          · exact ⟨G.compl_subset C (hXYZ ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hxY)),
              Finset.disjoint_right.mp hdXY hxY⟩
          · exact ⟨G.compl_subset C (hXYZ ▸ Finset.mem_union_right _ hxZ),
              Finset.disjoint_right.mp hdXZ hxZ⟩
        · rintro ⟨hxG, hxnotX⟩
          by_cases hxC : x ∈ C
          · exact Or.inl (Or.inl hxC)
          · have hxU : x ∈ X ∪ Y ∪ Z := hXYZ.symm ▸ mem_compl.mpr ⟨hxG, hxC⟩
            simp only [Finset.mem_union] at hxU
            rcases hxU with (hxX | hxY) | hxZ
            · exact (hxnotX hxX).elim
            · exact Or.inl (Or.inr hxY)
            · exact Or.inr hxZ
      have hVC' : (G.edgeVerts C').card ≤ chipH k + 2 * chipU (k - 1) := by
        have hle : (G.edgeVerts C').card ≤
            (G.edgeVerts C).card + (G.edgeVerts Y).card + (G.edgeVerts Z).card := by
          simp only [C', G.edgeVerts_union]
          exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        omega
      exact hclaim1 C' (hC'eq ▸ G.compl_subset X) (Finset.mem_union_left _ (Finset.mem_union_left _ heC))
        hVC' (by rw [hC'eq, G.lam_compl]; exact hXlam)
    by_cases h1 : chipU (k - 1) ≤ (G.edgeVerts B₁).card
    · exact hcontra_perm B₁ B₂ B₃ hu hd12 hd13 hd23 (by omega) (by omega) (by omega) h1
    · by_cases h2 : chipU (k - 1) ≤ (G.edgeVerts B₂).card
      · exact hcontra_perm B₂ B₁ B₃ (by rw [Finset.union_comm B₂ B₁, hu]) hd12.symm hd23 hd13
          (by omega) (by omega) (by omega) h2
      · exact hcontra_perm B₃ B₁ B₂
          (by ext x; simp only [← hu, Finset.mem_union]; tauto) hd13.symm hd23.symm hd12
          (by omega) (by omega) (by omega) (by omega)

/-! ## Korhonen, Lemma 13.6 (`lem:turbchipproperties`) -/

/-- **Korhonen, Lemma 13.6 (`lem:turbchipproperties`):**
> Let `G` be a normal hypergraph and `k ≥ 1` an integer so that `G` is `k`-tangle-unbreakable.
> If `|V(G)| ≥ 6 h(k)` and `G` has no `(s(p), h(p), p)`-chips for any `p < k`, and `C ⊆ E(G)` is
> an `(s(k), h(k), k)`-chip, then:
> * `(C, C̄)` is doubly tri-well-linked,
> * `|C|, |C̄| ≥ 2`,
> * `λ(C) = k - 1`, and
> * `G ◁ C` has no `(s(p), h(p), p)`-chips for any `p < k`. -/
theorem chip_props {G : HGraph V E} {k : ℕ} {C : Finset E}
    (hnorm : G.IsNormal) (hk : 1 ≤ k) (htunb : G.IsTangleUnbreakable k)
    (hV : 6 * chipH k ≤ G.verts.card)
    (hnochip : ∀ p : ℕ, 1 ≤ p → p < k → ∀ D : Finset E, ¬ G.IsChip (chipS p) (chipH p) p D)
    (hchip : G.IsChip (chipS k) (chipH k) k C) :
    G.IsDoublyTriWellLinked C ∧ 2 ≤ C.card ∧ 2 ≤ (G.compl C).card ∧ G.lam C = k - 1 ∧
      ∀ p : ℕ, 1 ≤ p → p < k → ∀ D : Finset (Option E),
        ¬ (G.contractSet C).IsChip (chipS p) (chipH p) p D := by
  have htunb_prev : G.IsTangleUnbreakable (k - 1) := fun A k₁ k₂ 𝒯₁ 𝒯₂ hd =>
    le_trans (Nat.sub_le k 1) (htunb A k₁ k₂ 𝒯₁ 𝒯₂ hd)
  have hunbr_prev : G.IsUnbreakable (chipU (k - 1)) (k - 1) :=
    isUnbreakable_of_no_chips hnorm htunb_prev fun p hp1 hple D => hnochip p hp1 (by omega) D
  have hu_le_h : chipU (k - 1) ≤ chipH k :=
    (chipU_mono (Nat.sub_le k 1)).trans (by unfold chipH; omega)
  -- First prove the first 3 bullet points (`hdtwl, |C| ≥ 2, |C̄| ≥ 2, λ(C) = k - 1`).
  have hfirst3 : G.IsDoublyTriWellLinked C ∧ 2 ≤ C.card ∧ 2 ≤ (G.compl C).card ∧
      G.lam C = k - 1 ∧ C ⊆ G.edges ∧ (G.edgeVerts C).card ≤ chipH k := by
    rcases hchip with hsmall | hbig
    · obtain ⟨hC, hClam, hClo, hChi, _, _⟩ := hsmall
      have hVCc : 5 * chipH k ≤ (G.edgeVerts (G.compl C)).card := by
        have hcov : G.verts = G.edgeVerts C ∪ G.edgeVerts (G.compl C) := by
          rw [verts, ← G.union_compl hC, G.edgeVerts_union]
        have hle := Finset.card_union_le (G.edgeVerts C) (G.edgeVerts (G.compl C))
        rw [← hcov] at hle; omega
      have hC_card : 2 ≤ C.card := by
        by_contra hlt; push Not at hlt
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : C.card ≤ 1) with h0 | h1
        · have := chipS_pos hk
          rw [Finset.card_eq_zero.mp h0, edgeVerts_empty, Finset.card_empty] at hClo; omega
        · obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp h1
          have he₀G : e₀ ∈ G.edges := hC (he₀ ▸ Finset.mem_singleton_self e₀)
          have h1' := le_chipS hk
          rw [he₀, edgeVerts_singleton] at hClo
          rw [he₀, hnorm.lam_singleton he₀G] at hClam; omega
      have hCc_card : 2 ≤ (G.compl C).card := by
        by_contra hlt; push Not at hlt
        have hVlt : (G.edgeVerts C).card < G.verts.card := by
          have := chipU_pos hk; unfold chipH at hV hChi; omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : (G.compl C).card ≤ 1) with h0 | h1
        · have hCe : C = G.edges := by
            rw [← G.compl_compl hC, Finset.card_eq_zero.mp h0, G.compl_empty]
          rw [hCe] at hVlt; exact lt_irrefl _ hVlt
        · obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp h1
          have hCe : C = G.compl {e₀} := by rw [← G.compl_compl hC, he₀]
          rw [hCe, hnorm.edgeVerts_compl_singleton e₀] at hVlt; exact lt_irrefl _ hVlt
      by_cases hk1 : k = 1
      · subst hk1
        have hlam0 : G.lam C = 0 := by omega
        exact ⟨⟨fun _ _ _ _ _ _ _ => Or.inl (by omega),
          fun _ _ _ _ _ _ _ => Or.inl (by rw [G.lam_compl]; omega)⟩,
          hC_card, hCc_card, hlam0, hC, hChi⟩
      · have hk2 : 2 ≤ k := by omega
        have h3u : 3 * chipU (k - 1) ≤ chipS k := le_of_lt (three_mul_chipU_lt_chipS hk2)
        have hdtwl : G.IsDoublyTriWellLinked C :=
          ⟨isTriWellLinked_of_unbreakable hunbr_prev hC hClam (by omega) (by omega),
           isTriWellLinked_of_unbreakable hunbr_prev (G.compl_subset C) (by rwa [G.lam_compl])
             (by omega) (by rw [G.compl_compl hC]; omega)⟩
        have hlam_eq : G.lam C = k - 1 := by
          by_contra hne
          have h1 : G.edgeVerts C ∩ G.verts = G.edgeVerts C :=
            Finset.inter_eq_left.mpr (G.edgeVerts_subset_verts hC)
          have h2 : G.edgeVerts (G.compl C) ∩ G.verts = G.edgeVerts (G.compl C) :=
            Finset.inter_eq_left.mpr (G.edgeVerts_subset_verts (G.compl_subset C))
          rcases hunbr_prev C hC (by omega) with ha | hb
          · rw [h1] at ha; omega
          · rw [h2] at hb; omega
        exact ⟨hdtwl, hC_card, hCc_card, hlam_eq, hC, hChi⟩
    · obtain ⟨hdtwl, hC2, hCc2, hlam⟩ := bigChip_props hnorm hk hunbr_prev htunb (by omega) hbig
      exact ⟨hdtwl, hC2, hCc2, hlam, hbig.1, hbig.2.2.2.1⟩
  obtain ⟨hdtwl, hC2, hCc2, hlamC, hC, hChi⟩ := hfirst3
  refine ⟨hdtwl, hC2, hCc2, hlamC, fun p hp1 hpk D hDchip => ?_⟩
  have hk2 : 2 ≤ k := by omega
  -- Case 1: `none ∉ D` ⇒ `D ▷ C` is a chip of `G`, contradicting `hnochip`.
  by_cases hnone : none ∈ D
  · -- `none ∈ D`: cannot be a smallchip because `λ(none) = k - 1 ≥ p - 1`.
    rcases hDchip with hsmall | hbig
    · have hlt := hsmall.2.2.2.2.2 none hnone
      rw [lam_contractSet_singleton_none hC, hlamC] at hlt; omega
    · -- `D` is an `(h(p), p)`-bigchip of `G ◁ C` containing `none`, with `λ(D) < p ≤ k - 1 = λ(none)`.
      obtain ⟨hDsub, hDlam, _, hDhi, _, _⟩ := hbig
      have htunb_C : (G.contractSet C).IsTangleUnbreakable k :=
        (htunb.contractSet hC hdtwl).1
      have hunbr_C : (G.contractSet C).IsUnbreakable (chipU (k - 1)) (k - 1) := by
        intro X hX hXlam
        have hXsubG : expandSet C X ⊆ G.edges := expandSet_subset_edges hC hX
        have hXlamG : G.lam (expandSet C X) < k - 1 := by rwa [← lam_contractSet hC hX]
        have hsub1 : (G.contractSet C).edgeVerts X ⊆ G.edgeVerts (expandSet C X) := by
          intro v hv
          obtain ⟨y, hyX, hvy⟩ := mem_edgeVerts.mp hv
          cases y with
          | none =>
            obtain ⟨⟨e, heC, _, hve⟩, _⟩ := mem_bd.mp hvy
            exact mem_edgeVerts.mpr ⟨e, mem_expandSet.mpr (Or.inl ⟨hyX, heC⟩), hve⟩
          | some e => exact mem_edgeVerts.mpr ⟨e, mem_expandSet.mpr (Or.inr hyX), hvy⟩
        have hsub2 : (G.contractSet C).edgeVerts ((G.contractSet C).compl X) ⊆
            G.edgeVerts (G.compl (expandSet C X)) := by
          rw [← expandSet_compl hC hX]
          intro v hv
          obtain ⟨y, hyX, hvy⟩ := mem_edgeVerts.mp hv
          cases y with
          | none =>
            obtain ⟨⟨e, heC, _, hve⟩, _⟩ := mem_bd.mp hvy
            exact mem_edgeVerts.mpr ⟨e, mem_expandSet.mpr (Or.inl ⟨hyX, heC⟩), hve⟩
          | some e => exact mem_edgeVerts.mpr ⟨e, mem_expandSet.mpr (Or.inr hyX), hvy⟩
        have h1 : G.edgeVerts (expandSet C X) ∩ G.verts = G.edgeVerts (expandSet C X) :=
          Finset.inter_eq_left.mpr (G.edgeVerts_subset_verts hXsubG)
        have h2 : G.edgeVerts (G.compl (expandSet C X)) ∩ G.verts =
            G.edgeVerts (G.compl (expandSet C X)) :=
          Finset.inter_eq_left.mpr (G.edgeVerts_subset_verts (G.compl_subset _))
        rcases hunbr_prev (expandSet C X) hXsubG hXlamG with ha | hb
        · left; rw [h1] at ha
          exact lt_of_le_of_lt (Finset.card_le_card (Finset.inter_subset_left.trans hsub1)) ha
        · right; rw [h2] at hb
          exact lt_of_le_of_lt (Finset.card_le_card (Finset.inter_subset_left.trans hsub2)) hb
      have hVGC : 5 * chipH k ≤ (G.contractSet C).verts.card := by
        rw [G.verts_contractSet C]
        have hcov : G.verts = G.edgeVerts C ∪ G.edgeVerts (G.compl C) := by
          rw [verts, ← G.union_compl hC, G.edgeVerts_union]
        have hle := Finset.card_union_le (G.edgeVerts C) (G.edgeVerts (G.compl C))
        rw [← hcov] at hle; omega
      have h𝒯₁ := (G.contractSet C).edgeTangle_isTangle (G.none_mem_contractSet C)
      have h𝒯₂ := vertexCardTangle_isTangle (hnorm.contractSet C) (by omega : 1 ≤ k - 1)
        (le_chipU (by omega : 1 ≤ k - 1)) hunbr_C (by omega)
      have hVD_compl : ((G.contractSet C).edgeVerts D).card ≤
          ((G.contractSet C).edgeVerts ((G.contractSet C).compl D)).card := by
        have hcov : (G.contractSet C).verts = (G.contractSet C).edgeVerts D ∪
            (G.contractSet C).edgeVerts ((G.contractSet C).compl D) := by
          rw [verts, ← (G.contractSet C).union_compl hDsub, edgeVerts_union]
        have hle := Finset.card_union_le ((G.contractSet C).edgeVerts D)
          ((G.contractSet C).edgeVerts ((G.contractSet C).compl D))
        rw [← hcov] at hle
        have hhp : chipH p ≤ chipH k := by
          unfold chipH; have := chipU_mono (by omega : p ≤ k); omega
        omega
      have hD_in2 : D ∈ (G.contractSet C).vertexCardTangle (k - 1) :=
        ⟨hDsub, hVD_compl, by omega⟩
      have hcD_in1 : (G.contractSet C).compl D ∈ (G.contractSet C).edgeTangle none :=
        ⟨compl_subset _ _, fun h => (mem_compl.mp h).2 hnone,
         by rw [lam_compl, lam_contractSet_singleton_none hC, hlamC]; omega⟩
      have hge := htunb_C D (k - 1) ((G.contractSet C).lam {none})
        ((G.contractSet C).vertexCardTangle (k - 1)) ((G.contractSet C).edgeTangle none)
        ⟨hDsub, h𝒯₂, h𝒯₁, hD_in2, hcD_in1⟩
      omega
  · -- `none ∉ D`: `D ▷ C` has identical vertices, boundaries, internal connectedness, and edge ranks!
    have hD_sub : D ⊆ (G.contractSet C).edges := hDchip.elim (fun h => h.1) (fun h => h.1)
    let D' := expandSet C D
    have hD'G : D' ⊆ G.edges := expandSet_subset_edges hC hD_sub
    have hVD' : G.edgeVerts D' = (G.contractSet C).edgeVerts D := by
      ext v; simp only [mem_edgeVerts, D', mem_expandSet]
      constructor
      · rintro ⟨e, ⟨h, _⟩ | hs, hv⟩
        · exact (hnone h).elim
        · exact ⟨some e, hs, hv⟩
      · rintro ⟨y, hy, hv⟩
        cases y with
        | none => exact (hnone hy).elim
        | some e => exact ⟨e, Or.inr hy, hv⟩
    have hbd_sub : ∀ X ⊆ D', X.image some ⊆ D ∧ expandSet C (X.image some) = X ∧
        G.bd X = (G.contractSet C).bd (X.image some) := by
      intro X hX
      have him : X.image some ⊆ D := by
        intro y hy
        obtain ⟨e, heX, rfl⟩ := Finset.mem_image.mp hy
        rcases mem_expandSet.mp (hX heX) with ⟨h, _⟩ | hs
        · exact (hnone h).elim
        · exact hs
      have hexp : expandSet C (X.image some) = X := by ext e; simp [mem_expandSet]
      refine ⟨him, hexp, ?_⟩
      rw [bd_contractSet hC (him.trans hD_sub), hexp]
    have hic_iff : ∀ X ⊆ D', G.IsInternallyConnected X ↔
        (G.contractSet C).IsInternallyConnected (X.image some) := by
      intro X hX
      obtain ⟨him, hexp, hbdX⟩ := hbd_sub X hX
      constructor
      · rintro ⟨hXne, hXic⟩
        refine ⟨hXne.image some, fun B₁ B₂ hu hdisj h1 h2 ⟨hb1, hb2⟩ => ?_⟩
        have hB1sub : B₁ ⊆ D := (hu ▸ Finset.subset_union_left).trans him
        have hB2sub : B₂ ⊆ D := (hu ▸ Finset.subset_union_right).trans him
        have hnone1 : none ∉ B₁ := fun h => hnone (hB1sub h)
        have hnone2 : none ∉ B₂ := fun h => hnone (hB2sub h)
        refine hXic (expandSet C B₁) (expandSet C B₂)
          (by rw [← expandSet_union, hu, hexp])
          (expandSet_disjoint (hB1sub.trans hD_sub) (hB2sub.trans hD_sub) hdisj)
          ?_ ?_ ⟨?_, ?_⟩
        · obtain ⟨y, hy⟩ := h1; cases y with
          | none => exact (hnone1 hy).elim
          | some e => exact ⟨e, mem_expandSet.mpr (Or.inr hy)⟩
        · obtain ⟨y, hy⟩ := h2; cases y with
          | none => exact (hnone2 hy).elim
          | some e => exact ⟨e, mem_expandSet.mpr (Or.inr hy)⟩
        · rw [hbdX, ← bd_contractSet hC (hB1sub.trans hD_sub)]; exact hb1
        · rw [hbdX, ← bd_contractSet hC (hB2sub.trans hD_sub)]; exact hb2
      · rintro ⟨hXne, hXic⟩
        refine ⟨by obtain ⟨y, hy⟩ := hXne; obtain ⟨e, he, _⟩ := Finset.mem_image.mp hy; exact ⟨e, he⟩,
          fun B₁ B₂ hu hdisj h1 h2 ⟨hb1, hb2⟩ => ?_⟩
        obtain ⟨_, _, hbd1⟩ := hbd_sub B₁ ((hu ▸ Finset.subset_union_left).trans hX)
        obtain ⟨_, _, hbd2⟩ := hbd_sub B₂ ((hu ▸ Finset.subset_union_right).trans hX)
        refine hXic (B₁.image some) (B₂.image some) (by rw [← Finset.image_union, hu])
          (Finset.disjoint_left.mpr fun _ h1 h2 => by
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨b, hb, h⟩ := Finset.mem_image.mp h2
            cases h; exact Finset.disjoint_left.mp hdisj ha hb)
          (h1.image some) (h2.image some) ⟨by rwa [← hbd1, ← hbdX], by rwa [← hbd2, ← hbdX]⟩
    have hD'img : D'.image some = D := by
      apply Finset.Subset.antisymm (hbd_sub D' (Finset.Subset.refl _)).1
      intro y hy
      cases y with
      | none => exact (hnone hy).elim
      | some e => exact Finset.mem_image_of_mem some (mem_expandSet.mpr (Or.inr hy))
    have hlamD' : G.lam D' = (G.contractSet C).lam D := (lam_contractSet hC hD_sub).symm
    rcases hDchip with hsmall | hbig
    · refine hnochip p hp1 hpk D' (Or.inl ⟨hD'G, by rw [hlamD']; exact hsmall.2.1, by rw [hVD']; exact hsmall.2.2.1,
        by rw [hVD']; exact hsmall.2.2.2.1, ?_, ?_⟩)
      · intro K hK
        obtain ⟨hKim, hKexp, hKbd⟩ := hbd_sub K hK.1
        have hK_ic : (G.contractSet C).IsInternalComponent D (K.image some) := by
          refine ⟨hKim, (hic_iff K hK.1).mp hK.2.1, fun K' hK'D hKK' hK'ic => ?_⟩
          have hK'exp_sub : expandSet C K' ⊆ D' := expandSet_mono C hK'D
          have hK'img : (expandSet C K').image some = K' := by
            apply Finset.Subset.antisymm
            · intro y hy
              obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
              rcases mem_expandSet.mp he with ⟨h, _⟩ | hs
              · exact (hnone (hK'D h)).elim
              · exact hs
            · intro y hy; cases y with
              | none => exact (hnone (hK'D hy)).elim
              | some e => exact Finset.mem_image_of_mem some (mem_expandSet.mpr (Or.inr hy))
          have hKsub : K ⊆ expandSet C K' := hKexp ▸ expandSet_mono C hKK'
          have hKeq : expandSet C K' = K :=
            hK.2.2 _ hK'exp_sub hKsub ((hic_iff _ hK'exp_sub).mpr (hK'img.symm ▸ hK'ic))
          rw [← hK'img, hKeq]
        rw [hKbd, hsmall.2.2.2.2.1 _ hK_ic, bd_contractSet hC hD_sub]
      · intro e heD'
        have hse : some e ∈ D := by
          rcases mem_expandSet.mp heD' with ⟨h, _⟩ | hs
          · exact (hnone h).elim
          · exact hs
        have hlt := hsmall.2.2.2.2.2 (some e) hse
        rwa [lam_contractSet_singleton_some hC (some_mem_contractSet.mp (hD_sub hse))] at hlt
    · obtain ⟨e, heD, helam⟩ := hbig.2.2.2.2.2
      cases e with
      | none => exact (hnone heD).elim
      | some e₀ =>
        refine hnochip p hp1 hpk D' (Or.inr ⟨hD'G, by rw [hlamD']; exact hbig.2.1,
          by rw [hVD', hlamD']; exact hbig.2.2.1, by rw [hVD']; exact hbig.2.2.2.1,
          (hic_iff D' (Finset.Subset.refl _)).mpr (hD'img.symm ▸ hbig.2.2.2.2.1),
          e₀, mem_expandSet.mpr (Or.inr heD), ?_⟩)
        rwa [lam_contractSet_singleton_some hC (some_mem_contractSet.mp (hD_sub heD))] at helam

/-! ## Korhonen, Lemma 13.9 (`lem:tubr_to_ubr_chip_mult_ok`) -/

/-- **Korhonen, Lemma 13.9 (`lem:tubr_to_ubr_chip_mult_ok`):**
Let `G` be a normal hypergraph, `k ≥ 1`, and `C ⊆ E(G)` a multiplicity-`p`-violator (`p ≥ 1`)
such that **at least one hyperedge `e' ∈ E(G) \ C` shares the same vertex set as `C`**
(satisfied at every call site in Korhonen's Lemmas 13.10 and 13.11). Then:
* if `G` has no `(s(k), h(k), k)`-smallchips, neither does `G ◁ C`, and
* if `G` has no `(h(k), k)`-bigchips, neither does `G ◁ C`. -/
theorem no_chips_contractSet_of_isMultViolator_with_copy {G : HGraph V E} {k p : ℕ} {C : Finset E}
    (hnorm : G.IsNormal) (_hk : 1 ≤ k) (_hp : 1 ≤ p)
    (hviol : G.IsMultViolator p C)
    (hcopy : ∃ e' ∈ G.compl C, ∀ e ∈ C, G.inc e' = G.inc e) :
    ((∀ D : Finset E, ¬ G.IsSmallChip (chipS k) (chipH k) k D) →
      ∀ D : Finset (Option E), ¬ (G.contractSet C).IsSmallChip (chipS k) (chipH k) k D) ∧
    ((∀ D : Finset E, ¬ G.IsBigChip (chipH k) k D) →
      ∀ D : Finset (Option E), ¬ (G.contractSet C).IsBigChip (chipH k) k D) := by
  obtain ⟨hC, hCcard, hCeq⟩ := hviol
  obtain ⟨e_copy, he_copy, hcopy_eq⟩ := hcopy
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨e₀, he₀C⟩ := hCne
  -- Because `e_copy ∈ C̄` has `V(e_copy) = V(e₀) = V(e)` for all `e ∈ C`, `bd(C) = V(C) = V(e₀)`!
  have hbdC : G.bd C = G.inc e₀ := by
    apply Finset.Subset.antisymm
    · intro v hv
      obtain ⟨⟨e, heC, _, hve⟩, _⟩ := mem_bd.mp hv
      rwa [← hCeq e heC e₀ he₀C]
    · intro v hv
      exact mem_bd.mpr ⟨⟨e₀, he₀C, hC he₀C, hv⟩,
        ⟨e_copy, (mem_compl.mp he_copy).1, (mem_compl.mp he_copy).2,
         (hcopy_eq e₀ he₀C).symm ▸ hv⟩⟩
  have hVC_eq : G.edgeVerts C = G.inc e₀ := by
    apply Finset.Subset.antisymm
    · intro v hv
      obtain ⟨e, heC, hve⟩ := mem_edgeVerts.mp hv
      rwa [← hCeq e heC e₀ he₀C]
    · intro v hv; exact mem_edgeVerts.mpr ⟨e₀, he₀C, hv⟩
  -- For any `D ⊆ E(G ◁ C)`, `V_G(D ▷ C) = V_{G ◁ C}(D)`.
  have hVD_eq : ∀ D : Finset (Option E), G.edgeVerts (expandSet C D) = (G.contractSet C).edgeVerts D := by
    intro D
    ext v
    simp only [mem_edgeVerts, mem_expandSet]
    constructor
    · rintro ⟨e, ⟨hnone, heC⟩ | hs, hve⟩
      · refine ⟨none, hnone, ?_⟩
        change v ∈ G.bd C
        rw [hbdC, ← hCeq e heC e₀ he₀C]; exact hve
      · exact ⟨some e, hs, hve⟩
    · rintro ⟨y, hyD, hvy⟩
      cases y with
      | none =>
        change v ∈ G.bd C at hvy
        rw [hbdC] at hvy
        exact ⟨e₀, Or.inl ⟨hyD, he₀C⟩, hvy⟩
      | some e => exact ⟨e, Or.inr hyD, hvy⟩
  -- Also `λ_{G ◁ C}({none}) = λ_G({e})` for every `e ∈ C`.
  have hlam_none : ∀ e ∈ C, (G.contractSet C).lam {none} = G.lam {e} := by
    intro e heC
    rw [lam_contractSet_singleton_none hC, hnorm.lam_singleton (hC heC)]
    simp only [lam, hbdC, hCeq e heC e₀ he₀C]
  -- Helper: expanding an internally connected set `D ⊆ E(G ◁ C)` when `|D| ≥ 2` (or `none ∉ D`)
  -- preserves internal connectedness.
  have hexp_ic : ∀ D : Finset (Option E), D ⊆ (G.contractSet C).edges →
      (G.contractSet C).IsInternallyConnected D →
      (none ∉ D ∨ 2 ≤ D.card) → G.IsInternallyConnected (expandSet C D) := by
    intro D hDsub hDic hcond
    refine ⟨?_, fun B₁ B₂ hu hdisj h1 h2 ⟨hb1, hb2⟩ => ?_⟩
    · obtain ⟨y, hyD⟩ := hDic.1
      cases y with
      | none => exact ⟨e₀, mem_expandSet.mpr (Or.inl ⟨hyD, he₀C⟩)⟩
      | some e => exact ⟨e, mem_expandSet.mpr (Or.inr hyD)⟩
    · by_cases hnoneD : none ∈ D
      · have hD2 : 2 ≤ D.card := hcond.resolve_left (not_not.mpr hnoneD)
        -- Since `D` is internally connected and `|D| ≥ 2`, `({none}, D \ {none})` cannot split `D`
        -- with boundaries in `bd(D)`. Thus `V(none) = bd(C) = V(e₀)` contains a vertex `v ∉ bd(D)`!
        have hv_ex : ∃ v ∈ G.inc e₀, v ∉ (G.contractSet C).bd D := by
          by_contra hall
          push Not at hall
          have hDdiff_ne : (D \ {none}).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]; intro hemp
            have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
            rw [Finset.card_singleton] at hle; omega
          have hbd1 : (G.contractSet C).bd {none} ⊆ (G.contractSet C).bd D := fun v hv =>
            hall v (hbdC ▸ (G.contractSet C).bd_singleton_subset none hv)
          have hbd2 : (G.contractSet C).bd (D \ {none}) ⊆ (G.contractSet C).bd D := by
            intro v hv
            obtain ⟨⟨x₁, hx₁, hx₁G, hv₁⟩, ⟨x₂, hx₂G, hx₂not, hv₂⟩⟩ := mem_bd.mp hv
            have hx₁D : x₁ ∈ D := (Finset.mem_sdiff.mp hx₁).1
            by_cases hx₂D : x₂ ∈ D
            · have hx₂n : x₂ = none := by
                by_contra hne
                exact hx₂not (Finset.mem_sdiff.mpr ⟨hx₂D, Finset.notMem_singleton.mpr hne⟩)
              subst hx₂n
              exact hall v (hbdC ▸ hv₂)
            · exact mem_bd.mpr ⟨⟨x₁, hx₁D, hx₁G, hv₁⟩, ⟨x₂, hx₂G, hx₂D, hv₂⟩⟩
          exact hDic.2 {none} (D \ {none})
            (Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.mpr hnoneD))
            Finset.disjoint_sdiff (Finset.singleton_nonempty none) hDdiff_ne ⟨hbd1, hbd2⟩
        obtain ⟨v, hve₀, hvnot⟩ := hv_ex
        rw [bd_contractSet hC hDsub] at hvnot
        -- Every `e ∈ C` contains `v`, so `C` must lie entirely in `B₁` or entirely in `B₂`!
        have hC_one : C ⊆ B₁ ∨ C ⊆ B₂ := by
          by_contra hsplit
          rw [not_or, Finset.not_subset, Finset.not_subset] at hsplit
          obtain ⟨⟨e₁, he₁C, he₁not1⟩, ⟨e₂, he₂C, he₂not2⟩⟩ := hsplit
          have he₁B₂ : e₁ ∈ B₂ :=
            (Finset.mem_union.mp (hu.symm ▸ mem_expandSet.mpr (Or.inl ⟨hnoneD, he₁C⟩))).resolve_left he₁not1
          have he₂B₁ : e₂ ∈ B₁ :=
            (Finset.mem_union.mp (hu.symm ▸ mem_expandSet.mpr (Or.inl ⟨hnoneD, he₂C⟩))).resolve_right he₂not2
          have hvB₁ : v ∈ G.bd B₁ := mem_bd.mpr
            ⟨⟨e₂, he₂B₁, hC he₂C, (hCeq e₂ he₂C e₀ he₀C).symm ▸ hve₀⟩,
             ⟨e₁, hC he₁C, Finset.disjoint_right.mp hdisj he₁B₂,
              (hCeq e₁ he₁C e₀ he₀C).symm ▸ hve₀⟩⟩
          exact hvnot (hb1 hvB₁)
        -- Contract `(B₁, B₂)` back to a nontrivial bipartition of `D` with boundaries in `bd(D)`!
        have hcontra_side : ∀ X Y : Finset E, X ∪ Y = expandSet C D → Disjoint X Y →
            X.Nonempty → Y.Nonempty → G.bd X ⊆ G.bd (expandSet C D) →
            G.bd Y ⊆ G.bd (expandSet C D) → C ⊆ X → False := by
          intro X Y hXY hdXY _ hYne hbX hbY hCX
          let D₁ : Finset (Option E) := insert none ((X \ C).image some)
          let D₂ : Finset (Option E) := Y.image some
          have hD1_sub : D₁ ⊆ D := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hnoneD
            · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx'
              rw [Finset.mem_sdiff] at he
              rcases mem_expandSet.mp (hXY ▸ Finset.mem_union_left _ he.1) with ⟨_, heC⟩ | hs
              · exact (he.2 heC).elim
              · exact hs
          have hD2_sub : D₂ ⊆ D := by
            intro x hx
            obtain ⟨e, heY, rfl⟩ := Finset.mem_image.mp hx
            rcases mem_expandSet.mp (hXY ▸ Finset.mem_union_right _ heY) with ⟨_, heC⟩ | hs
            · exact (Finset.disjoint_left.mp hdXY (hCX heC) heY).elim
            · exact hs
          have hD1exp : expandSet C D₁ = X := by
            ext e
            simp only [D₁, mem_expandSet, Finset.mem_insert, Finset.mem_image, Finset.mem_sdiff,
              true_or, true_and]
            constructor
            · rintro (heC | h | ⟨e', ⟨he'X, _⟩, heq⟩)
              · exact hCX heC
              · exact absurd h (Option.some_ne_none e)
              · exact Option.some.inj heq ▸ he'X
            · intro heX
              by_cases heC : e ∈ C
              · exact Or.inl heC
              · exact Or.inr (Or.inr ⟨e, ⟨heX, heC⟩, rfl⟩)
          have hD2exp : expandSet C D₂ = Y := by ext e; simp [D₂, mem_expandSet]
          have hDu : D₁ ∪ D₂ = D := by
            apply Finset.Subset.antisymm (Finset.union_subset hD1_sub hD2_sub)
            intro x hxD
            cases x with
            | none => exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
            | some e =>
              have henotC : e ∉ C := (mem_compl.mp (some_mem_contractSet.mp (hDsub hxD))).2
              rcases Finset.mem_union.mp (hXY.symm ▸ mem_expandSet.mpr (Or.inr hxD)) with hX | hY
              · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
                  (Finset.mem_image.mpr ⟨e, Finset.mem_sdiff.mpr ⟨hX, henotC⟩, rfl⟩))
              · exact Finset.mem_union_right _ (Finset.mem_image_of_mem some hY)
          have hDdisj : Disjoint D₁ D₂ := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            obtain ⟨e, heY, rfl⟩ := Finset.mem_image.mp hx2
            rcases Finset.mem_insert.mp hx1 with h | hx1'
            · exact Option.some_ne_none e h
            · obtain ⟨e', heX, heq⟩ := Finset.mem_image.mp hx1'
              rw [Option.some.inj heq] at heX
              exact Finset.disjoint_left.mp hdXY (Finset.mem_sdiff.mp heX).1 heY
          exact hDic.2 D₁ D₂ hDu hDdisj ⟨none, Finset.mem_insert_self _ _⟩ (hYne.image some)
            ⟨by rw [bd_contractSet hC (hD1_sub.trans hDsub), bd_contractSet hC hDsub, hD1exp]; exact hbX,
             by rw [bd_contractSet hC (hD2_sub.trans hDsub), bd_contractSet hC hDsub, hD2exp]; exact hbY⟩
        rcases hC_one with hC1 | hC2
        · exact hcontra_side B₁ B₂ hu hdisj h1 h2 hb1 hb2 hC1
        · exact hcontra_side B₂ B₁ (by rw [Finset.union_comm, hu]) hdisj.symm h2 h1 hb2 hb1 hC2
      · -- `none ∉ D`: direct bijection with `some`.
        have him : ∀ X ⊆ expandSet C D, X.image some ⊆ D ∧ expandSet C (X.image some) = X := by
          intro X hX
          refine ⟨fun y hy => ?_, by ext e; simp [mem_expandSet]⟩
          obtain ⟨e, heX, rfl⟩ := Finset.mem_image.mp hy
          rcases mem_expandSet.mp (hX heX) with ⟨h, _⟩ | hs
          · exact (hnoneD h).elim
          · exact hs
        obtain ⟨h1sub, h1exp⟩ := him B₁ (hu ▸ Finset.subset_union_left)
        obtain ⟨h2sub, h2exp⟩ := him B₂ (hu ▸ Finset.subset_union_right)
        have hDu : B₁.image some ∪ B₂.image some = D := by
          apply Finset.Subset.antisymm (Finset.union_subset h1sub h2sub)
          intro x hxD; cases x with
          | none => exact (hnoneD hxD).elim
          | some e =>
            rcases Finset.mem_union.mp (hu.symm ▸ mem_expandSet.mpr (Or.inr hxD)) with h | h
            · exact Finset.mem_union_left _ (Finset.mem_image_of_mem some h)
            · exact Finset.mem_union_right _ (Finset.mem_image_of_mem some h)
        exact hDic.2 (B₁.image some) (B₂.image some) hDu
          (Finset.disjoint_left.mpr fun _ h1 h2 => by
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨b, hb, h⟩ := Finset.mem_image.mp h2
            cases h; exact Finset.disjoint_left.mp hdisj ha hb)
          (h1.image some) (h2.image some)
          ⟨by rw [bd_contractSet hC (h1sub.trans hDsub), bd_contractSet hC hDsub, h1exp]; exact hb1,
           by rw [bd_contractSet hC (h2sub.trans hDsub), bd_contractSet hC hDsub, h2exp]; exact hb2⟩
  constructor
  · -- Smallchips.
    intro hnosmall D ⟨hDsub, hDlam, hDlo, hDhi, hDsic, hDedges⟩
    refine hnosmall (expandSet C D) ⟨expandSet_subset_edges hC hDsub,
      by rwa [← lam_contractSet hC hDsub], by rw [hVD_eq]; exact hDlo,
      by rw [hVD_eq]; exact hDhi, ?_, ?_⟩
    · -- Semi-internally connected: check every internal component `K` of `D ▷ C`.
      intro K hK
      obtain ⟨e, heK⟩ := hK.2.1.1
      have hex_x : ∃ x₀ ∈ D, e ∈ expandSet C ( (G.contractSet C).intComp D x₀ ) := by
        rcases mem_expandSet.mp (hK.1 heK) with ⟨hnoneD, heC⟩ | hs
        · exact ⟨none, hnoneD, mem_expandSet.mpr (Or.inl ⟨(G.contractSet C).mem_intComp_self hnoneD, heC⟩)⟩
        · exact ⟨some e, hs, mem_expandSet.mpr (Or.inr ((G.contractSet C).mem_intComp_self hs))⟩
      obtain ⟨x₀, hx₀D, he_in⟩ := hex_x
      let KD := (G.contractSet C).intComp D x₀
      have hKD_ic := (G.contractSet C).intComp_isInternalComponent hDsub hx₀D
      have hKD_bd : (G.contractSet C).bd KD = (G.contractSet C).bd D := hDsic KD hKD_ic
      -- Show `K ⊆ KD ▷ C` (since `bd(KD ▷ C) = bd(D ▷ C)`!).
      have hKD_subD : KD ⊆ D := hKD_ic.1
      have hK_sub_KD : K ⊆ expandSet C KD := by
        by_contra hnot
        have hdiff_ne : (K \ expandSet C KD).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro hemp; apply hnot
          intro a ha; by_contra hanot
          exact Finset.notMem_empty a (hemp ▸ Finset.mem_sdiff.mpr ⟨ha, hanot⟩)
        have h1_ne : (K ∩ expandSet C KD).Nonempty := ⟨e, Finset.mem_inter.mpr ⟨heK, he_in⟩⟩
        have hbdKD : G.bd (expandSet C KD) = G.bd (expandSet C D) := by
          rw [← bd_contractSet hC (hKD_subD.trans hDsub), hKD_bd, bd_contractSet hC hDsub]
        have hbd1 : G.bd (K ∩ expandSet C KD) ⊆ G.bd K := by
          intro v hv
          obtain ⟨⟨e₁, he₁, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂not, hv₂⟩⟩ := mem_bd.mp hv
          rw [Finset.mem_inter] at he₁
          by_cases he₂K : e₂ ∈ K
          · have hvKD : v ∈ G.bd (expandSet C KD) :=
              mem_bd.mpr ⟨⟨e₁, he₁.2, he₁G, hv₁⟩,
                ⟨e₂, he₂G, fun h => he₂not (Finset.mem_inter.mpr ⟨he₂K, h⟩), hv₂⟩⟩
            rw [hbdKD] at hvKD
            obtain ⟨_, ⟨e₃, he₃G, he₃notD, hv₃⟩⟩ := mem_bd.mp hvKD
            exact mem_bd.mpr ⟨⟨e₁, he₁.1, he₁G, hv₁⟩, ⟨e₃, he₃G, fun h => he₃notD (hK.1 h), hv₃⟩⟩
          · exact mem_bd.mpr ⟨⟨e₁, he₁.1, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂K, hv₂⟩⟩
        have hbd2 : G.bd (K \ expandSet C KD) ⊆ G.bd K := by
          intro v hv
          obtain ⟨⟨e₁, he₁, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂not, hv₂⟩⟩ := mem_bd.mp hv
          rw [Finset.mem_sdiff] at he₁
          by_cases he₂K : e₂ ∈ K
          · have he₂KD : e₂ ∈ expandSet C KD := by
              by_contra hnot'; exact he₂not (Finset.mem_sdiff.mpr ⟨he₂K, hnot'⟩)
            have hvKD : v ∈ G.bd (expandSet C KD) :=
              mem_bd.mpr ⟨⟨e₂, he₂KD, he₂G, hv₂⟩, ⟨e₁, he₁G, he₁.2, hv₁⟩⟩
            rw [hbdKD] at hvKD
            obtain ⟨_, ⟨e₃, he₃G, he₃notD, hv₃⟩⟩ := mem_bd.mp hvKD
            exact mem_bd.mpr ⟨⟨e₁, he₁.1, he₁G, hv₁⟩, ⟨e₃, he₃G, fun h => he₃notD (hK.1 h), hv₃⟩⟩
          · exact mem_bd.mpr ⟨⟨e₁, he₁.1, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂K, hv₂⟩⟩
        exact hK.2.1.2 (K ∩ expandSet C KD) (K \ expandSet C KD)
          (by ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto)
          (Finset.disjoint_sdiff.mono_left Finset.inter_subset_right)
          h1_ne hdiff_ne ⟨hbd1, hbd2⟩
      by_cases hcond : none ∉ KD ∨ 2 ≤ KD.card
      · have hKD_exp_ic := hexp_ic KD (hKD_subD.trans hDsub) hKD_ic.2.1 hcond
        have hKeq : expandSet C KD = K :=
          hK.2.2 _ (expandSet_mono C hKD_subD) hK_sub_KD hKD_exp_ic
        rw [← hKeq, ← bd_contractSet hC (hKD_subD.trans hDsub), hKD_bd, bd_contractSet hC hDsub]
      · -- `none ∈ KD` and `KD.card ≤ 1`, so `KD = {none}` and `K ⊆ C`!
        rw [not_or, not_not, not_le] at hcond
        obtain ⟨hnoneKD, hKDlt⟩ := hcond
        have hKDeq : KD = {none} :=
          (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hnoneKD)
            (by rw [Finset.card_singleton]; omega)).symm
        rw [hKDeq, expandSet_singleton_none] at hK_sub_KD
        -- Every `e' ∈ K ⊆ C` has `V(e') = V(e₀) = bd(C) = bd(D ▷ C)`, so `bd(K) = bd(D ▷ C)`!
        have hbdD_eq : G.bd (expandSet C D) = G.inc e₀ := by
          rw [← bd_contractSet hC hDsub, ← hKD_bd, hKDeq,
            bd_contractSet hC (Finset.singleton_subset_iff.mpr (G.none_mem_contractSet C)),
            expandSet_singleton_none, hbdC]
        rw [hbdD_eq]
        apply Finset.Subset.antisymm
        · intro v hv
          obtain ⟨⟨e₁, he₁K, _, hv₁⟩, _⟩ := mem_bd.mp hv
          rwa [← hCeq e₁ (hK_sub_KD he₁K) e₀ he₀C]
        · intro v hv
          have hvD : v ∈ G.bd (expandSet C D) := hbdD_eq.symm ▸ hv
          obtain ⟨_, ⟨e₂, he₂G, he₂notD, hv₂⟩⟩ := mem_bd.mp hvD
          exact mem_bd.mpr ⟨⟨e, heK, hC (hK_sub_KD heK), (hCeq e (hK_sub_KD heK) e₀ he₀C).symm ▸ hv⟩,
            ⟨e₂, he₂G, fun h => he₂notD (hK.1 h), hv₂⟩⟩
    · -- All edges of `D ▷ C` have `λ({e}) < k - 1`.
      intro e heD'
      rcases mem_expandSet.mp heD' with ⟨hnoneD, heC⟩ | hs
      · rw [← hlam_none e heC]; exact hDedges none hnoneD
      · have hlt := hDedges (some e) hs
        rwa [lam_contractSet_singleton_some hC (some_mem_contractSet.mp (hDsub hs))] at hlt
  · -- Bigchips.
    intro hnobig D ⟨hDsub, hDlam, hDgt, hDhi, hDic, x, hxD, hxlam⟩
    have hcond : none ∉ D ∨ 2 ≤ D.card := by
      by_cases hnoneD : none ∈ D
      · right
        by_contra hlt; push Not at hlt
        have hDeq : D = {none} := (Finset.eq_of_subset_of_card_le
          (Finset.singleton_subset_iff.mpr hnoneD) (by rw [Finset.card_singleton]; omega)).symm
        rw [hDeq, lam_contractSet_singleton_none hC, edgeVerts_singleton] at hDgt
        change G.lam C < (G.bd C).card at hDgt
        exact lt_irrefl _ hDgt
      · exact Or.inl hnoneD
    refine hnobig (expandSet C D) ⟨expandSet_subset_edges hC hDsub,
      by rwa [← lam_contractSet hC hDsub],
      by rw [← lam_contractSet hC hDsub, hVD_eq]; exact hDgt,
      by rw [hVD_eq]; exact hDhi, hexp_ic D hDsub hDic hcond, ?_⟩
    cases x with
    | none =>
      refine ⟨e₀, mem_expandSet.mpr (Or.inl ⟨hxD, he₀C⟩), ?_⟩
      rwa [← hlam_none e₀ he₀C]
    | some e =>
      refine ⟨e, mem_expandSet.mpr (Or.inr hxD), ?_⟩
      rwa [← lam_contractSet_singleton_some hC (some_mem_contractSet.mp (hDsub hxD))]

end HGraph

end MinorDecomp
