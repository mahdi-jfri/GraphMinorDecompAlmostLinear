module

public import MinorDecomp.Drivers.DecomposeContracts
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

/-!
# The weight bound for private components

Lemma 5.2 uses the same weight assignment to bound the next boundary and to
decrease a positive potential. We prove these two estimates in their order in
the paper, using integer inequalities to avoid dividing by the parent size.
-/

public section

namespace MinorDecomp

open scoped BigOperators

/-- Lemma 5.2 (Recursion on interior components, Section 5), weight and potential
estimates. At most `R` child neighbours are in the centre. The others and the
child's vertices count towards the half-weight bound. The estimates preserve
the boundary bound and decrease the product by a factor of at least four thirds. -/
theorem lemma_5_2_weight {R m b c d outside : ℕ}
    (hm : 0 < m) (hc : c ≤ m) (hb : b ≤ 6 * R)
    (hcentre : d ≤ outside + R)
    (hhalf : 2 * (4 * R * c + m * outside) ≤ m * (4 * R + b)) :
    d ≤ 6 * R ∧ 4 * (c * (3 * R + d)) ≤ 3 * (m * (3 * R + b)) := by
  have hw : 8 * R * c + 2 * m * d ≤ m * (6 * R + b) := by
    have h := Nat.mul_le_mul_left (2 * m) hcentre
    nlinarith only [h, hhalf]
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hm
    have h := Nat.mul_le_mul_left m hb
    nlinarith only [hw, h, Nat.zero_le (8 * R * c)]
  · apply Nat.le_of_mul_le_mul_left _ hm
    have hwc := Nat.mul_le_mul_left (2 * c) hw
    have hcb := Nat.mul_le_mul_right (2 * m * b) hc
    have hsq : 0 ≤ (4 * (c : ℤ) - 3 * m) ^ 2 := sq_nonneg _
    have hsqR := mul_nonneg (Int.natCast_nonneg R) hsq
    zify at hwc hcb ⊢
    nlinarith only [hwc, hcb, hsqR, show 0 ≤ (m : ℤ) * m * b by positivity]

/-- The potential drop in Lemma 5.2 is strict for nonempty calls and a positive
split bound. -/
theorem lemma_5_2_potential_lt {R m b c d : ℕ}
    (hR : 0 < R) (hm : 0 < m)
    (hdrop : 4 * (c * (3 * R + d)) ≤ 3 * (m * (3 * R + b))) :
    c * (3 * R + d) < m * (3 * R + b) := by
  have hp : 0 < m * (3 * R + b) := Nat.mul_pos hm (by omega)
  omega

/-- A child component can reach each of its neighbours outside the centre
inside the larger component of the parent graph with only the centre deleted.
Every such neighbour is in the incoming boundary. This is the component
comparison used before the weight estimate in Lemma 5.2. -/
theorem lemma_5_2_component {J : Graph} {K X : Finset ℕ} {v : ℕ}
    (hv : v < J.n ∧ v ∉ K ∪ X) :
    let C := J.compOff (K ∪ X) v hv
    let D := J.compOff K v ⟨hv.1, fun h => hv.2 (Finset.mem_union_left _ h)⟩
    C ⊆ D ∧ J.openNbr C \ K ⊆ X ∩ D ∧
      J.openNbr C ∩ K ⊆ J.openNbr D := by
  intro C D
  have hincl (u : {x : ℕ // x < J.n ∧ x ∉ K ∪ X}) :
      u.val < J.n ∧ u.val ∉ K :=
    ⟨u.property.1, fun h => u.property.2 (Finset.mem_union_left _ h)⟩
  let incl : J.adj.induce {x | x < J.n ∧ x ∉ K ∪ X} →g
      J.adj.induce {x | x < J.n ∧ x ∉ K} :=
    ⟨fun u => ⟨u.val, hincl u⟩, fun h => h⟩
  have hCD : C ⊆ D := by
    intro u hu
    obtain ⟨hU, hreach⟩ := Graph.mem_compOff_iff.mp hu
    exact Graph.mem_compOff_iff.mpr ⟨hincl ⟨u, hU⟩, hreach.map incl⟩
  refine ⟨hCD, ?_, ?_⟩
  · intro u hu
    obtain ⟨huY, huK⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨hun, huC, a, haC, adj⟩ := Graph.mem_openNbr.mp huY
    obtain ⟨ha, haReach⟩ := Graph.mem_compOff_iff.mp haC
    have huX : u ∈ X := by
      by_contra hn
      have huP : u < J.n ∧ u ∉ K ∪ X :=
        ⟨hun, fun h => (Finset.mem_union.mp h).elim huK hn⟩
      have hAdj : (J.adj.induce {x | x < J.n ∧ x ∉ K ∪ X}).Adj
          ⟨a, ha⟩ ⟨u, huP⟩ := adj
      exact huC (Graph.mem_compOff_iff.mpr ⟨huP, haReach.trans ⟨.cons hAdj .nil⟩⟩)
    have hAdj : (J.adj.induce {x | x < J.n ∧ x ∉ K}).Adj
        (incl ⟨a, ha⟩) ⟨u, hun, huK⟩ := adj
    have huD : u ∈ D :=
      Graph.mem_compOff_iff.mpr ⟨⟨hun, huK⟩, (haReach.map incl).trans ⟨.cons hAdj .nil⟩⟩
    exact Finset.mem_inter.mpr ⟨huX, huD⟩
  · intro u hu
    obtain ⟨huY, huK⟩ := Finset.mem_inter.mp hu
    obtain ⟨hun, _, a, ha, adj⟩ := Graph.mem_openNbr.mp huY
    exact Graph.mem_openNbr.mpr ⟨hun, fun he => (Graph.mem_compOff_iff.mp he).choose.2 huK,
      a, hCD ha, adj⟩

/-- Lemma 5.2 (Recursion on interior components, Section 5), one recursive step.
The child's private vertices and its neighbours outside the centre are disjoint
subsets of the same component after deleting only the centre. Their combined
weight is bounded by half the total weight. -/
theorem lemma_5_2 {J : Graph} {U K X : Finset ℕ} {v R : ℕ} {weight : ℕ → ℕ}
    (hv : v < J.n ∧ v ∉ K ∪ X)
    (hcover : U ∪ X = Finset.range J.n) (hdisj : Disjoint U X)
    (hU : ∀ u ∈ U, weight u = 4 * R) (hX : ∀ x ∈ X, weight x = U.card)
    (hb : X.card ≤ 6 * R)
    (hbound : ∀ a (ha : a < J.n ∧ a ∉ K),
      let D := J.compOff K a ha
      (J.openNbr D).card ≤ R ∧
        2 * (∑ x ∈ D, weight x) ≤ ∑ x ∈ Finset.range J.n, weight x) :
    let C := J.compOff (K ∪ X) v hv
    let Y := J.openNbr C
    Y.card ≤ 6 * R ∧
      4 * (C.card * (3 * R + Y.card)) ≤ 3 * (U.card * (3 * R + X.card)) := by
  classical
  intro C Y
  let hvK : v < J.n ∧ v ∉ K := ⟨hv.1, fun h => hv.2 (Finset.mem_union_left _ h)⟩
  let D := J.compOff K v hvK
  obtain ⟨hCD, hYD, hYin⟩ := lemma_5_2_component hv
  have hCU : C ⊆ U := by
    intro a ha
    have h := (Graph.mem_compOff_iff.mp ha).choose
    have hmem : a ∈ U ∪ X := hcover ▸ Finset.mem_range.mpr h.1
    exact (Finset.mem_union.mp hmem).resolve_right
      (fun hX => h.2 (Finset.mem_union_right _ hX))
  have hm : 0 < U.card := by
    apply Finset.card_pos.mpr
    exact ⟨v, hCU (Graph.mem_compOff_iff.mpr ⟨hv, .rfl⟩)⟩
  have hout : Y \ K ⊆ X := fun _ h => (Finset.mem_inter.mp (hYD h)).1
  have hsub : C ∪ (Y \ K) ⊆ D :=
    Finset.union_subset hCD (fun _ h => (Finset.mem_inter.mp (hYD h)).2)
  have hweightU : (∑ u ∈ U, weight u) = U.card * (4 * R) := by
    rw [Finset.sum_congr rfl hU, Finset.sum_const, Nat.nsmul_eq_mul]
  have hweightX : (∑ x ∈ X, weight x) = X.card * U.card := by
    rw [Finset.sum_congr rfl hX, Finset.sum_const, Nat.nsmul_eq_mul]
  have hweightC : (∑ u ∈ C, weight u) = C.card * (4 * R) := by
    rw [Finset.sum_congr rfl (fun u hu => hU u (hCU hu)), Finset.sum_const, Nat.nsmul_eq_mul]
  have hweightY : (∑ x ∈ Y \ K, weight x) = (Y \ K).card * U.card := by
    rw [Finset.sum_congr rfl (fun x hx => hX x (hout hx)), Finset.sum_const, Nat.nsmul_eq_mul]
  have hpair : Disjoint C (Y \ K) := hdisj.mono hCU hout
  obtain ⟨hR, hbal⟩ := hbound v hvK
  have hneigh : (Y ∩ K).card ≤ R := (Finset.card_le_card hYin).trans hR
  have hcard := Finset.card_sdiff_add_card_inter Y K
  have hsum := Finset.sum_le_sum_of_subset hsub (f := weight)
  rw [Finset.sum_union hpair, hweightC, hweightY] at hsum
  rw [← hcover, Finset.sum_union hdisj, hweightU, hweightX] at hbal
  apply lemma_5_2_weight hm (Finset.card_le_card hCU) hb (outside := (Y \ K).card)
  · omega
  · simpa only [Nat.mul_comm C.card, Nat.mul_comm (Y \ K).card,
      Nat.mul_comm X.card U.card, Nat.mul_add] using
      (Nat.mul_le_mul_left 2 hsum).trans hbal

/-- A centre in Lemma 5.2 retains at least one private vertex. If it misses
the private set, the single child has that same set and boundary, contradicting
the strict drop in potential. -/
theorem lemma_5_2_centre_meets_private {J : Graph} {U K X : Finset ℕ} {R : ℕ}
    {weight : ℕ → ℕ} (hR : 0 < R)
    (hconn : J.IsConnectedSet U) (hcover : U ∪ X = Finset.range J.n) (hdisj : Disjoint U X)
    (hboundary : J.openNbr U = X)
    (hU : ∀ u ∈ U, weight u = 4 * R) (hX : ∀ x ∈ X, weight x = U.card)
    (hb : X.card ≤ 6 * R)
    (hbound : ∀ a (ha : a < J.n ∧ a ∉ K),
      let D := J.compOff K a ha
      (J.openNbr D).card ≤ R ∧
        2 * (∑ x ∈ D, weight x) ≤ ∑ x ∈ Finset.range J.n, weight x) :
    (K ∩ U).Nonempty := by
  by_contra hn
  have hKU : Disjoint K U := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hn)
  have ⟨v⟩ := hconn.nonempty
  have hvU : v.val ∈ U := v.property
  have hvertex (u : ℕ) (hu : u ∈ U) : u < J.n ∧ u ∉ K ∪ X := by
    refine ⟨Finset.mem_range.mp (hcover ▸ Finset.mem_union_left X hu), ?_⟩
    intro hx
    rcases Finset.mem_union.mp hx with hk | hx
    · exact Finset.disjoint_left.mp hKU hk hu
    · exact Finset.disjoint_left.mp hdisj hu hx
  let hv := hvertex v.val hvU
  have hchild : J.compOff (K ∪ X) v.val hv = U := by
    ext u
    constructor
    · intro hu
      have hh := Graph.compOff_mem_lt_and_notMem hu
      have hu' : u ∈ U ∪ X := hcover ▸ Finset.mem_range.mpr hh.1
      exact (Finset.mem_union.mp hu').resolve_right fun h => hh.2 (Finset.mem_union_right K h)
    · intro hu
      let f : J.adj.induce (U : Set ℕ) →g J.adj.induce {x | x < J.n ∧ x ∉ K ∪ X} :=
        ⟨fun a => ⟨a.val, hvertex a.val a.property⟩, fun h => h⟩
      exact Graph.mem_compOff_iff.mpr ⟨hvertex u hu,
        (hconn.preconnected v ⟨u, hu⟩).map f⟩
  obtain ⟨_, hdrop⟩ := lemma_5_2 hv hcover hdisj hU hX hb hbound
  rw [hchild, hboundary] at hdrop
  exact (Nat.lt_irrefl _) (lemma_5_2_potential_lt hR (Finset.card_pos.mpr ⟨v.val, hvU⟩) hdrop)

end MinorDecomp
