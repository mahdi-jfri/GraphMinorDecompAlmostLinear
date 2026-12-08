module

public import MinorDecomp.Rim.RimExtract
import MinorDecomp.Rim.PlanarOps
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.PackAtom
import MinorDecomp.Wram.LinkAuto
import MinorDecomp.Wram.FastArithHook

/-!
# Cycle retracing and post-sweep module for Theorem 9.1

This file completes the post-sweep pipeline of Theorem 9.1 (Section 9; Section 11) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026):

1. **Cycle-orientation invariance (`isPermittedPair_of_cycle_retrace`):** any cyclic rotation or
   reversal `(C', E_C')` of a permitted pair's boundary cycle `(C, E_C)` preserves `IsPermittedPair`
   (including society depth `≤ d` and exterior planarity with fresh hub).
2. **Pure 2-slot cycle-tracing model (`buildSlotsModel`, `traceCycleModel`, `cycleTrace_correct`):**
   inserts the decoded boundary cycle edge copies into 2-slot degree/edge/neighbour arrays and walks
   the simple cycle in `O(nJ + |E_C|)` steps, proving the traced `(rim, rimEdges)` is a cyclic
   rotation or reversal of `C` with the same edge-copy set.
3. **Verified Word-RAM procedure `traceRimAnswer` (`traceRimAnswerSpec`, `traceRimAnswer_meets`):**
   parses the `BagQuery` witness `encodeWitness [W_list] [E_Hk_list, E_Ck_list]`, traces
   `(boundary cycle, rimEdges)` in linear time, maps `E_Hk_list` back via `origAddr`, and writes
   `A.encode` for a valid `RimAnswer` satisfying `A.IsValid J Ω d`.
4. **Combined post-sweep module `rimPostMod`:** bundles `extractResidual`, `extendTreeDecomp`,
   `buildRimQuery`, and `traceRimAnswer`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Mso MinorDecomp.Wram

/-! ## Part 1: Cycle-retracing invariance for `IsPermittedPair` -/

private lemma embedsIn_sphere_iff_of_adj_eq' {G₁ G₂ : Graph}
    (h1 : G₁.IsValid) (h2 : G₂.IsValid) (hn : G₁.n = G₂.n)
    (hadj : ∀ u v, G₁.adj.Adj u v ↔ G₂.adj.Adj u v) :
    G₁.EmbedsIn 2 True ↔ G₂.EmbedsIn 2 True := by
  rw [embedsIn_sphere_iff_adj_nodeMap h1, embedsIn_sphere_iff_adj_nodeMap h2]
  constructor
  · rintro ⟨M, hM, hχ, hnd, ha⟩
    exact ⟨M, hM, hχ, fun v hv => hnd v (hn ▸ hv), fun u v huv => ha u v ((hadj u v).mpr huv)⟩
  · rintro ⟨M, hM, hχ, hnd, ha⟩
    exact ⟨M, hM, hχ, fun v hv => hnd v (hn.symm ▸ hv), fun u v huv => ha u v ((hadj u v).mp huv)⟩

private lemma nodup_getElem_inj {l : List ℕ} (hnd : l.Nodup) {a b : ℕ}
    (ha : a < l.length) (hb : b < l.length) (h : l[a]'ha = l[b]'hb) : a = b :=
  congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)

private lemma add_mod_right_mod (a b L : ℕ) : (a + b % L) % L = (a + b) % L := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private lemma add_mod_left_mod (a b L : ℕ) : (a % L + b) % L = (a + b) % L := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private lemma isSegment_of_rotation {C C' : List ℕ} (hL : 0 < C.length) (hlen : C'.length = C.length)
    (s : ℕ) (hrot : ∀ i (hi : i < C.length), C'[i]'(by wr_omega) = C[(s + i) % C.length]'(Nat.mod_lt _ hL))
    {A : Set ℕ} (hA : IsSegment C' A) : IsSegment C A := by
  obtain ⟨i, len, hle, rfl⟩ := hA
  refine ⟨s + i, len, by wr_omega, ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor <;> rintro ⟨j, hj, rfl⟩ <;> refine ⟨j, hj, ?_⟩
  · have hm1 : (i + j) % C'.length < C'.length := Nat.mod_lt _ (by wr_omega)
    have hm2 : (s + i + j) % C.length < C.length := Nat.mod_lt _ hL
    rw [List.getD_eq_getElem _ 0 hm1, List.getD_eq_getElem _ 0 hm2]
    have hidx : (i + j) % C'.length < C.length := by wr_omega
    rw [hrot _ hidx]
    congr 1
    rw [hlen, add_mod_right_mod, Nat.add_assoc]
  · have hm1 : (i + j) % C'.length < C'.length := Nat.mod_lt _ (by wr_omega)
    have hm2 : (s + i + j) % C.length < C.length := Nat.mod_lt _ hL
    rw [List.getD_eq_getElem _ 0 hm1, List.getD_eq_getElem _ 0 hm2]
    have hidx : (i + j) % C'.length < C.length := by wr_omega
    rw [hrot _ hidx]
    congr 1
    rw [hlen, add_mod_right_mod, Nat.add_assoc]

private lemma isSegment_of_reversal {C C' : List ℕ} (hL : 0 < C.length) (hlen : C'.length = C.length)
    (s : ℕ) (hrev : ∀ i (hi : i < C.length), C'[i]'(by wr_omega) = C[(s + C.length - i) % C.length]'(Nat.mod_lt _ hL))
    {A : Set ℕ} (hA : IsSegment C' A) : IsSegment C A := by
  obtain ⟨i, len, hle, rfl⟩ := hA
  wr_set L := C.length
  by_cases h0 : len = 0
  · subst h0
    refine ⟨0, 0, Nat.zero_le _, ?_⟩
    ext v; simp
  · have hlen_le : len ≤ L := by wr_omega
    wr_set i0 := i % L
    have hi0 : i0 < L := Nat.mod_lt i hL
    wr_set i' := s + 2 * L - i0 - (len - 1)
    have hmod_eq : ∀ j < len, (i' + (len - 1 - j)) % L = (s + L - ((i + j) % L)) % L := fun j hj => by
      have h1 : i' + (len - 1 - j) = s + 2 * L - (i0 + j) := by wr_omega
      rw [h1]
      have hij : (i + j) % L = (i0 + j) % L := (add_mod_left_mod i j L).symm
      rw [hij]
      by_cases hlt : i0 + j < L
      · rw [Nat.mod_eq_of_lt hlt, show s + 2 * L - (i0 + j) = (s + L - (i0 + j)) + L by wr_omega,
            Nat.add_mod_right]
      · have hge : L ≤ i0 + j := by wr_omega
        have hlt2 : i0 + j < 2 * L := by wr_omega
        have hmod : (i0 + j) % L = i0 + j - L := by
          have := Nat.mod_eq_sub_mod hge
          rw [this, Nat.mod_eq_of_lt (by wr_omega)]
        rw [hmod, show s + L - (i0 + j - L) = s + 2 * L - (i0 + j) by wr_omega]
    refine ⟨i', len, hlen_le, ?_⟩
    ext v
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨len - 1 - j, by wr_omega, ?_⟩
      have hm1 : (i + j) % C'.length < C'.length := Nat.mod_lt _ (by wr_omega)
      have hm2 : (i' + (len - 1 - j)) % L < L := Nat.mod_lt _ hL
      rw [List.getD_eq_getElem _ 0 hm1, List.getD_eq_getElem _ 0 hm2]
      have hidx : (i + j) % C'.length < L := by wr_omega
      rw [hrev _ hidx]
      congr 1
      rw [hlen]
      exact hmod_eq j hj
    · rintro ⟨j', hj', rfl⟩
      wr_set j := len - 1 - j'
      have hj : j < len := by wr_omega
      have hjj' : len - 1 - j = j' := by wr_omega
      refine ⟨j, hj, ?_⟩
      have hm1 : (i + j) % C'.length < C'.length := Nat.mod_lt _ (by wr_omega)
      have hm2 : (i' + j') % L < L := Nat.mod_lt _ hL
      rw [List.getD_eq_getElem _ 0 hm1, List.getD_eq_getElem _ 0 hm2]
      have hidx : (i + j) % C'.length < L := by wr_omega
      rw [hrev _ hidx]
      congr 1
      rw [hlen, ← hjj']
      exact (hmod_eq j hj).symm

public section

/-- Any cyclic rotation or reversal `(C', E_C')` of a permitted pair's boundary cycle `(C, E_C)`
with the same edge-copy set preserves `IsPermittedPair`. -/
theorem isPermittedPair_of_cycle_retrace {J : Graph} {Ω : List ℕ} {d : ℕ} {V_F : Finset ℕ}
    {C E_C C' E_C' : List ℕ} {W E_H : Finset ℕ}
    (hS : (Society.mk J Ω).IsValid)
    (hP : IsPermittedPair J Ω d V_F C E_C W E_H)
    (hC' : IsSimpleCycleCopies (rimAugGraph J Ω) (J.m + Ω.length) V_F C' E_C')
    (hEC'_eq : E_C'.toFinset = E_C.toFinset)
    (hC'_len : C'.length = C.length)
    (hrot :
      (∃ s, ∀ i (hi : i < C.length), C'[i]'(by wr_omega) = C[(s + i) % C.length]'(Nat.mod_lt _ (by have := hP.1.1; wr_omega))) ∨
      (∃ s, ∀ i (hi : i < C.length), C'[i]'(by wr_omega) = C[(s + C.length - i) % C.length]'(Nat.mod_lt _ (by have := hP.1.1; wr_omega)))) :
    IsPermittedPair J Ω d V_F C' E_C' W E_H := by
  have hL : 0 < C.length := by have := hP.1.1; wr_omega
  have hmem_iff : ∀ v, v ∈ C' ↔ v ∈ C := fun v => by
    rcases hrot with ⟨s, hr⟩ | ⟨s, hr⟩
    · constructor
      · intro hv
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
        rw [hr i (by wr_omega)]
        exact List.getElem_mem _
      · intro hv
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
        wr_set i := (k + C.length - s % C.length) % C.length
        have hi : i < C.length := Nat.mod_lt _ hL
        have hEq : (s + i) % C.length = k := by
          have hs : s % C.length < C.length := Nat.mod_lt s hL
          have h1 : (s + i) % C.length = (s % C.length + (k + C.length - s % C.length)) % C.length := by
            dsimp only [i]; rw [add_mod_right_mod, add_mod_left_mod]
          rw [h1, show s % C.length + (k + C.length - s % C.length) = k + C.length by wr_omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hk]
        have hge : C'[i]'(by wr_omega) = C[k]'hk := by
          rw [hr i hi]; simp only [hEq]
        rw [← hge]
        exact List.getElem_mem (by wr_omega)
    · constructor
      · intro hv
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
        rw [hr i (by wr_omega)]
        exact List.getElem_mem _
      · intro hv
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
        wr_set i := (s + C.length - k) % C.length
        have hi : i < C.length := Nat.mod_lt _ hL
        have hEq : (s + C.length - i) % C.length = k := by
          have h1 : s % C.length < C.length := Nat.mod_lt s hL
          have hdiv : (s / C.length) * C.length + s % C.length = s := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod s C.length
          by_cases hks : k ≤ s % C.length
          · have hi_eq : i = s % C.length - k := by
              dsimp only [i]
              rw [show s + C.length - k = (s % C.length - k) + (s / C.length + 1) * C.length by
                    rw [Nat.add_mul, Nat.one_mul]; wr_omega,
                  Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by wr_omega)]
            rw [hi_eq, show s + C.length - (s % C.length - k) = k + (s / C.length + 1) * C.length by
                  rw [Nat.add_mul, Nat.one_mul]; wr_omega,
                Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
          · have hi_eq : i = s % C.length + C.length - k := by
              dsimp only [i]
              rw [show s + C.length - k = (s % C.length + C.length - k) + (s / C.length) * C.length by wr_omega,
                  Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by wr_omega)]
            rw [hi_eq, show s + C.length - (s % C.length + C.length - k) = k + (s / C.length) * C.length by wr_omega,
                Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
        have hge : C'[i]'(by wr_omega) = C[k]'hk := by
          rw [hr i hi]; simp only [hEq]
        rw [← hge]
        exact List.getElem_mem (by wr_omega)
  have hfin_eq : C'.toFinset = C.toFinset := by
    ext v; simp [hmem_iff v]
  have hseg : ∀ A, IsSegment C' A → IsSegment C A := fun A hA => by
    rcases hrot with ⟨s, hr⟩ | ⟨s, hr⟩
    · exact isSegment_of_rotation hL hC'_len s hr hA
    · exact isSegment_of_reversal hL hC'_len s hr hA
  refine ⟨hC', fun v hv => hP.2.1 v ((hmem_iff v).mp hv), hP.2.2.1, hP.2.2.2.1,
    hfin_eq ▸ hP.2.2.2.2.1, fun v hv hnot => hP.2.2.2.2.2.1 v hv (fun hc => hnot ((hmem_iff v).mpr hc)),
    hP.2.2.2.2.2.2.1, hEC'_eq ▸ hP.2.2.2.2.2.2.2.1, ?_, hP.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
  · intro j hj
    apply hP.2.2.2.2.2.2.2.2.1 j
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, fun hc => h2 ((hmem_iff _).mpr hc)⟩
    · exact Or.inr ⟨h1, fun hc => h2 ((hmem_iff _).mpr hc)⟩
  · -- Depth `≤ d`: every transaction on `C'` is a transaction on `C`.
    rw [Society.depth_le_iff]
    intro T ⟨hpaths, hdisj, A, B, hA, hB, hAB, hends⟩
    have hT_C : T.IsTransaction ⟨edgeSubsetGraph J E_H, C⟩ :=
      ⟨fun P hP_mem => ⟨(hpaths P hP_mem).1, fun v hv hvc => (hpaths P hP_mem).2 v hv ((hmem_iff v).mpr hvc)⟩,
       hdisj, A, B, hseg A hA, hseg B hB, hAB, hends⟩
    exact (Society.depth_le_iff.mp hP.2.2.2.2.2.2.2.2.2.2.1) T hT_C
  · -- Planarity of `exteriorWithHub`: identical `.n` and `.adj`!
    have hext_val : ∀ (L : List ℕ), (∀ v ∈ L, v < J.n) → (exteriorWithHub J Ω V_F L W E_H).IsValid := fun L hLv => by
      have hF0_val := rimAugGraph_isValid hS
      intro e he
      simp only [exteriorWithHub, List.mem_append, List.mem_filterMap, List.mem_finRange, true_and,
        List.mem_map] at he
      rcases he with ⟨j, hj⟩ | ⟨c, hc, rfl⟩
      · split_ifs at hj with hcnd
        injection hj with heq; subst heq
        have hlt := hF0_val _ (List.getElem_mem j.2)
        rw [rimAugGraph_n] at hlt
        change ((rimAugGraph J Ω).edge j).1 < J.n + 2 ∧ ((rimAugGraph J Ω).edge j).2 < J.n + 2
        exact ⟨by dsimp [Graph.edge]; wr_omega, by dsimp [Graph.edge]; wr_omega⟩
      · have := hLv c hc
        change freshHub J < J.n + 2 ∧ c < J.n + 2
        exact ⟨by unfold freshHub; wr_omega, by wr_omega⟩
    have hval1 := hext_val C' (fun v hv => hP.2.1 v ((hmem_iff v).mp hv))
    have hval2 := hext_val C hP.2.1
    have hadj : ∀ u v, (exteriorWithHub J Ω V_F C' W E_H).adj.Adj u v ↔
        (exteriorWithHub J Ω V_F C W E_H).adj.Adj u v := fun u v => by
      simp only [Graph.adj, exteriorWithHub, hfin_eq, List.mem_append, List.mem_map]
      constructor
      · rintro ⟨hne, e, h1 | ⟨c, hc, rfl⟩, hJ⟩
        · exact ⟨hne, e, Or.inl h1, hJ⟩
        · exact ⟨hne, (freshHub J, c), Or.inr ⟨c, (hmem_iff c).mp hc, rfl⟩, hJ⟩
      · rintro ⟨hne, e, h1 | ⟨c, hc, rfl⟩, hJ⟩
        · exact ⟨hne, e, Or.inl h1, hJ⟩
        · exact ⟨hne, (freshHub J, c), Or.inr ⟨c, (hmem_iff c).mpr hc, rfl⟩, hJ⟩
    exact (embedsIn_sphere_iff_of_adj_eq' hval1 hval2 rfl hadj).mpr hP.2.2.2.2.2.2.2.2.2.2.2

end

/-! ## Part 2: Pure 2-slot cycle table and tracing model -/

/-- State of the five `nJ`-element 2-slot adjacency tables `(deg, e0, e1, n0, n1)`. -/
structure SlotTable where
  deg : List ℕ
  e0 : List ℕ
  e1 : List ℕ
  n0 : List ℕ
  n1 : List ℕ

/-- Initial all-zero 2-slot table of size `nJ`. -/
def SlotTable.init (nJ : ℕ) : SlotTable :=
  ⟨List.replicate nJ 0, List.replicate nJ 0, List.replicate nJ 0,
   List.replicate nJ 0, List.replicate nJ 0⟩

/-- Insert half-edge `(x → y)` with edge-copy ID `eid` into vertex `x`'s 2-slot entry. -/
def SlotTable.addHalf (st : SlotTable) (x y eid : ℕ) : SlotTable :=
  if st.deg.getD x 0 ≠ 0 then
    { st with deg := st.deg.set x 2, e1 := st.e1.set x eid, n1 := st.n1.set x y }
  else
    { st with deg := st.deg.set x 1, e0 := st.e0.set x eid, n0 := st.n0.set x y }

/-- Insert undirected edge `eid` with endpoints `(u, v)` into both endpoints' 2-slot entries. -/
def SlotTable.addEdge (st : SlotTable) (u v eid : ℕ) : SlotTable :=
  (st.addHalf u v eid).addHalf v u eid

/-- Build the 2-slot table by inserting the first `t` edges from `origEdges` (reading endpoints
from `F₀.edges`). -/
def buildSlotsModel (F₀ : Graph) (nJ : ℕ) (origEdges : List ℕ) : ℕ → SlotTable
  | 0 => SlotTable.init nJ
  | t + 1 =>
    let st := buildSlotsModel F₀ nJ origEdges t
    let eid := origEdges.getD t 0
    let e := F₀.edges.getD eid (0, 0)
    st.addEdge e.1 e.2 eid

/-- List of `(eid, nbr)` half-edges incident to `x` among the first `t` entries of `origEdges`. -/
def incPrefix (F₀ : Graph) (origEdges : List ℕ) (t x : ℕ) : List (ℕ × ℕ) :=
  (origEdges.take t).flatMap fun eid =>
    let e := F₀.edges.getD eid (0, 0)
    (if e.1 = x then [(eid, e.2)] else []) ++ (if e.2 = x then [(eid, e.1)] else [])

private lemma slotTable_addHalf_len (st : SlotTable) (x y eid : ℕ) (nJ : ℕ)
    (h1 : st.deg.length = nJ) (h2 : st.e0.length = nJ) (h3 : st.e1.length = nJ)
    (h4 : st.n0.length = nJ) (h5 : st.n1.length = nJ) :
    let st' := st.addHalf x y eid
    st'.deg.length = nJ ∧ st'.e0.length = nJ ∧ st'.e1.length = nJ ∧
    st'.n0.length = nJ ∧ st'.n1.length = nJ := by
  unfold SlotTable.addHalf; split_ifs <;> simp [h1, h2, h3, h4, h5]

private lemma buildSlotsModel_len (F₀ : Graph) (nJ : ℕ) (origEdges : List ℕ) (t : ℕ) :
    let st := buildSlotsModel F₀ nJ origEdges t
    st.deg.length = nJ ∧ st.e0.length = nJ ∧ st.e1.length = nJ ∧
    st.n0.length = nJ ∧ st.n1.length = nJ := by
  induction t with
  | zero => simp [buildSlotsModel, SlotTable.init]
  | succ k ih =>
    dsimp only [buildSlotsModel, SlotTable.addEdge]
    wr_set st0 := buildSlotsModel F₀ nJ origEdges k
    wr_set eid := origEdges.getD k 0
    wr_set e := F₀.edges.getD eid (0, 0)
    have h1 := slotTable_addHalf_len st0 e.1 e.2 eid nJ ih.1 ih.2.1 ih.2.2.1 ih.2.2.2.1 ih.2.2.2.2
    exact slotTable_addHalf_len (st0.addHalf e.1 e.2 eid) e.2 e.1 eid nJ h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2

/-- Representation invariant of `st` with respect to `incPrefix`: for every `x < nJ` whose
incident list `inc` has length `≤ 2`, `deg[x] = inc.length` and the filled slots match `inc`. -/
private def SlotMatches (st : SlotTable) (inc : ℕ → List (ℕ × ℕ)) (nJ : ℕ) : Prop :=
  ∀ x < nJ, (inc x).length ≤ 2 →
    st.deg.getD x 0 = (inc x).length ∧
    (∀ a, inc x = [a] → st.e0.getD x 0 = a.1 ∧ st.n0.getD x 0 = a.2) ∧
    (∀ a b, inc x = [a, b] →
      st.e0.getD x 0 = a.1 ∧ st.n0.getD x 0 = a.2 ∧
      st.e1.getD x 0 = b.1 ∧ st.n1.getD x 0 = b.2)

private lemma list_getD_set_eq {l : List ℕ} {i v : ℕ} (hi : i < l.length) :
    (l.set i v).getD i 0 = v := by
  rw [List.getD_eq_getElem _ 0 (by simp [hi]), List.getElem_set_self]

private lemma list_getD_set_ne {l : List ℕ} {i j v : ℕ} (hne : i ≠ j) :
    (l.set i v).getD j 0 = l.getD j 0 := by
  by_cases hj : j < l.length
  · rw [List.getD_eq_getElem _ 0 (by simp [hj]), List.getD_eq_getElem _ 0 hj,
        List.getElem_set_ne hne]
  · rw [List.getD_eq_default _ 0 (by simp; wr_omega), List.getD_eq_default _ 0 (by wr_omega)]

private lemma slotMatches_addHalf {st : SlotTable} {inc : ℕ → List (ℕ × ℕ)} {nJ x0 y0 eid : ℕ}
    (hlen : st.deg.length = nJ ∧ st.e0.length = nJ ∧ st.e1.length = nJ ∧
            st.n0.length = nJ ∧ st.n1.length = nJ)
    (hm : SlotMatches st inc nJ) :
    SlotMatches (st.addHalf x0 y0 eid)
      (fun x => inc x ++ if x0 = x then [(eid, y0)] else []) nJ := by
  intro x hx hle
  by_cases hxx : x0 = x
  · subst hxx
    simp only [↓reduceIte] at hle ⊢
    have hpre_le : (inc x0).length ≤ 1 := by simp at hle; wr_omega
    have hpre := hm x0 hx (by wr_omega)
    rcases hinc : inc x0 with _ | ⟨a, tl⟩
    · -- `inc x0 = []`, so `deg[x0] = 0`
      have hdeg0 : st.deg.getD x0 0 = 0 := by rw [hpre.1, hinc]; rfl
      unfold SlotTable.addHalf
      rw [ite_eq_right (by wr_omega)]
      refine ⟨by rw [list_getD_set_eq (by wr_omega)]; rfl, ?_, fun _ _ h => by simp at h⟩
      intro a' ha'
      simp only [List.nil_append, List.cons.injEq, and_true] at ha'; subst ha'
      exact ⟨list_getD_set_eq (by wr_omega), list_getD_set_eq (by wr_omega)⟩
    · -- `inc x0 = [a]`, since length `≤ 1`
      cases tl with
      | nil =>
        have hdeg1 : st.deg.getD x0 0 = 1 := by rw [hpre.1, hinc]; rfl
        have ha0 := hpre.2.1 a hinc
        unfold SlotTable.addHalf
        rw [ite_eq_left (by wr_omega)]
        refine ⟨by rw [list_getD_set_eq (by wr_omega)]; rfl, fun _ h => by simp at h, ?_⟩
        intro a' b' hab
        simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at hab
        rcases hab with ⟨rfl, rfl⟩
        exact ⟨ha0.1, ha0.2, list_getD_set_eq (by wr_omega), list_getD_set_eq (by wr_omega)⟩
      | cons _ _ => simp [hinc] at hpre_le
  · simp only [ite_eq_right hxx, List.append_nil] at hle ⊢
    have hpre := hm x hx hle
    unfold SlotTable.addHalf
    split_ifs
    · refine ⟨by rw [list_getD_set_ne hxx]; exact hpre.1,
        fun a ha => hpre.2.1 a ha,
        fun a b hab => ⟨(hpre.2.2 a b hab).1, (hpre.2.2 a b hab).2.1,
          by rw [list_getD_set_ne hxx]; exact (hpre.2.2 a b hab).2.2.1,
          by rw [list_getD_set_ne hxx]; exact (hpre.2.2 a b hab).2.2.2⟩⟩
    · refine ⟨by rw [list_getD_set_ne hxx]; exact hpre.1,
        fun a ha => ⟨by rw [list_getD_set_ne hxx]; exact (hpre.2.1 a ha).1,
          by rw [list_getD_set_ne hxx]; exact (hpre.2.1 a ha).2⟩,
        fun a b hab => ⟨by rw [list_getD_set_ne hxx]; exact (hpre.2.2 a b hab).1,
          by rw [list_getD_set_ne hxx]; exact (hpre.2.2 a b hab).2.1,
          (hpre.2.2 a b hab).2.2.1, (hpre.2.2 a b hab).2.2.2⟩⟩

private lemma buildSlotsModel_matches (F₀ : Graph) (nJ : ℕ) (origEdges : List ℕ)
    (t : ℕ) (ht : t ≤ origEdges.length) :
    SlotMatches (buildSlotsModel F₀ nJ origEdges t) (incPrefix F₀ origEdges t) nJ := by
  induction t with
  | zero =>
    intro x hx _
    refine ⟨?_, fun _ h => by simp [incPrefix] at h, fun _ _ h => by simp [incPrefix] at h⟩
    have hlen : (List.replicate nJ 0).length = nJ := List.length_replicate
    simp only [buildSlotsModel, SlotTable.init, incPrefix, List.take_zero, List.flatMap_nil,
      List.length_nil]
    rw [List.getD_eq_getElem _ 0 (by rw [hlen]; exact hx), List.getElem_replicate]
  | succ k ih =>
    have hk : k < origEdges.length := by wr_omega
    have hpre := ih (by wr_omega)
    have hlen := buildSlotsModel_len F₀ nJ origEdges k
    have h1 := slotMatches_addHalf (x0 := (F₀.edges.getD (origEdges.getD k 0) (0, 0)).1)
      (y0 := (F₀.edges.getD (origEdges.getD k 0) (0, 0)).2) (eid := origEdges.getD k 0) hlen hpre
    have hlen1 := slotTable_addHalf_len (buildSlotsModel F₀ nJ origEdges k)
      (F₀.edges.getD (origEdges.getD k 0) (0, 0)).1
      (F₀.edges.getD (origEdges.getD k 0) (0, 0)).2
      (origEdges.getD k 0) nJ hlen.1 hlen.2.1 hlen.2.2.1 hlen.2.2.2.1 hlen.2.2.2.2
    have h2 := slotMatches_addHalf (x0 := (F₀.edges.getD (origEdges.getD k 0) (0, 0)).2)
      (y0 := (F₀.edges.getD (origEdges.getD k 0) (0, 0)).1) (eid := origEdges.getD k 0) hlen1 h1
    have hinc_eq : (fun x =>
        (incPrefix F₀ origEdges k x ++
          if (F₀.edges.getD (origEdges.getD k 0) (0, 0)).1 = x
          then [(origEdges.getD k 0, (F₀.edges.getD (origEdges.getD k 0) (0, 0)).2)] else []) ++
        if (F₀.edges.getD (origEdges.getD k 0) (0, 0)).2 = x
        then [(origEdges.getD k 0, (F₀.edges.getD (origEdges.getD k 0) (0, 0)).1)] else []) =
        incPrefix F₀ origEdges (k + 1) := by
      funext x
      unfold incPrefix
      rw [List.take_succ_eq_append_getElem hk, List.flatMap_append, List.flatMap_singleton,
          List.getD_eq_getElem _ 0 hk, List.append_assoc]
    rw [hinc_eq] at h2
    exact h2

/-- A cycle edge in `IsSimpleCycleCopies` connects two distinct vertices. -/
private lemma cycle_edge_ne {F₀ : Graph} {maxEdge : ℕ} {V_F : Finset ℕ} {C E_C : List ℕ}
    (hC : IsSimpleCycleCopies F₀ maxEdge V_F C E_C) (i : Fin C.length) :
    C[i] ≠ C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (Fin.pos i)) := by
  intro heq
  have h1 := nodup_getElem_inj hC.2.1 i.2 (Nat.mod_lt _ (Fin.pos i)) heq
  have hlen := hC.1
  have hi := i.2
  by_cases hlast : i.1 + 1 < C.length
  · rw [Nat.mod_eq_of_lt hlast] at h1; wr_omega
  · have : i.1 + 1 = C.length := by wr_omega
    rw [this, Nat.mod_self] at h1; wr_omega

/-- Characterize `incPrefix` at the end (`t = origEdges.length`) for every cycle vertex `C[i]`:
it has length `2` and consists of the forward and backward cycle half-edges at `C[i]`. -/
private lemma incPrefix_full_cycle {F₀ : Graph} {maxEdge : ℕ} {V_F : Finset ℕ}
    {C E_C origEdges : List ℕ}
    (hC : IsSimpleCycleCopies F₀ maxEdge V_F C E_C)
    (hnd : origEdges.Nodup) (hfin : origEdges.toFinset = E_C.toFinset)
    (i : Fin C.length) :
    let L := C.length
    let fwd := (E_C.getD i.1 0, C[(i.1 + 1) % L]'(Nat.mod_lt _ (Fin.pos i)))
    let bwd := (E_C.getD ((i.1 + L - 1) % L) 0, C[(i.1 + L - 1) % L]'(Nat.mod_lt _ (Fin.pos i)))
    incPrefix F₀ origEdges origEdges.length C[i] = [fwd, bwd] ∨
    incPrefix F₀ origEdges origEdges.length C[i] = [bwd, fwd] := by
  intro L fwd bwd
  have hL4 : 4 ≤ L := hC.1
  have hEC_len : E_C.length = L := hC.2.2.2.1
  have hEC_nd : E_C.Nodup := hC.2.2.2.2.1
  wr_set iprev := (i.1 + L - 1) % L
  have hiprev_lt : iprev < L := Nat.mod_lt _ (by wr_omega)
  have hiprev_succ : (iprev + 1) % L = i.1 := by
    dsimp only [iprev]
    have hi_lt : i.1 < L := i.2
    have hL1 : L - 1 < L := by wr_omega
    by_cases hi0 : i.1 = 0
    · rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt hL1, show L - 1 + 1 = L by wr_omega, Nat.mod_self]
    · have him1 : i.1 - 1 < L := by wr_omega
      rw [show i.1 + L - 1 = (i.1 - 1) + L by wr_omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt him1, show i.1 - 1 + 1 = i.1 by wr_omega, Nat.mod_eq_of_lt hi_lt]
  have hf_ne_b : E_C.getD i.1 0 ≠ E_C.getD iprev 0 := by
    have hi_lt : i.1 < L := i.2
    rw [List.getD_eq_getElem _ 0 (by wr_omega), List.getD_eq_getElem _ 0 (by wr_omega)]
    intro heq
    have hidx := nodup_getElem_inj hEC_nd (by wr_omega) (by wr_omega) heq
    dsimp only [iprev] at hidx
    by_cases hi0 : i.1 = 0
    · rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by wr_omega)] at hidx; wr_omega
    · rw [show i.1 + L - 1 = (i.1 - 1) + L by wr_omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by wr_omega)] at hidx; wr_omega
  -- Helper: compute the per-edge contribution of `E_C.getD k 0` to `C[i]`.
  have hcontrib : ∀ k (hk : k < L),
      let eid := E_C.getD k 0
      let e := F₀.edges.getD eid (0, 0)
      (if e.1 = C[i] then [(eid, e.2)] else []) ++ (if e.2 = C[i] then [(eid, e.1)] else []) =
      if k = i.1 then [fwd] else if k = iprev then [bwd] else [] := fun k hk => by
    obtain ⟨hm, _, hJ⟩ := hC.2.2.2.2.2 ⟨k, hk⟩
    have he_eq : F₀.edges.getD (E_C.getD k 0) (0, 0) = F₀.edge ⟨E_C.getD k 0, hm⟩ :=
      List.getD_eq_getElem _ _ hm
    have hne_end : C[k]'hk ≠ C[(k + 1) % L]'(Nat.mod_lt _ (by wr_omega)) := cycle_edge_ne hC ⟨k, hk⟩
    have hc_inj : ∀ a b (ha : a < L) (hb : b < L), C[a]'ha = C[b]'hb → a = b := fun a b ha hb h =>
      nodup_getElem_inj hC.2.1 ha hb h
    have h1_iff : C[k]'hk = C[i] ↔ k = i.1 := ⟨fun h => hc_inj k i.1 hk i.2 h, fun h => by subst h; rfl⟩
    have h2_iff : C[(k + 1) % L]'(Nat.mod_lt _ (by wr_omega)) = C[i] ↔ k = iprev := by
      constructor
      · intro h
        have hmod := hc_inj _ i.1 (Nat.mod_lt _ (by wr_omega)) i.2 h
        dsimp only [iprev]
        by_cases hlast : k + 1 < L
        · rw [Nat.mod_eq_of_lt hlast] at hmod
          rw [show i.1 + L - 1 = k + L by wr_omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
        · have hk1 : k + 1 = L := by wr_omega
          rw [hk1, Nat.mod_self] at hmod
          rw [← hmod, Nat.zero_add, Nat.mod_eq_of_lt (by wr_omega)]; wr_omega
      · intro h; subst h
        change C[(iprev + 1) % L]'_ = C[i.1]'i.2
        simp only [hiprev_succ]
    -- Evaluate both orientations of `Joins`
    dsimp only
    rw [he_eq]
    rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; simp only [Fin.getElem_fin] at h1_iff h2_iff hne_end ⊢
      by_cases hki : k = i.1
      · subst hki
        have h2f : C[(i.1 + 1) % L]'(Nat.mod_lt _ (by wr_omega)) ≠ C[i.1]'i.2 := Ne.symm hne_end
        rw [ite_eq_left rfl, ite_eq_right h2f, List.append_nil, ite_eq_left rfl]
      · rw [ite_eq_right (fun h => hki (h1_iff.mp h)), List.nil_append, ite_eq_right hki]
        by_cases hkp : k = iprev
        · rw [ite_eq_left (h2_iff.mpr hkp), ite_eq_left hkp]; subst hkp; rfl
        · rw [ite_eq_right (fun h => hkp (h2_iff.mp h)), ite_eq_right hkp]
    · rw [h1, h2]; simp only [Fin.getElem_fin] at h1_iff h2_iff hne_end ⊢
      by_cases hki : k = i.1
      · subst hki
        have h2f : C[(i.1 + 1) % L]'(Nat.mod_lt _ (by wr_omega)) ≠ C[i.1]'i.2 := Ne.symm hne_end
        rw [ite_eq_right h2f, ite_eq_left rfl, List.nil_append, ite_eq_left rfl]
      · rw [ite_eq_right (fun h => hki (h1_iff.mp h)), List.append_nil, ite_eq_right hki]
        by_cases hkp : k = iprev
        · rw [ite_eq_left (h2_iff.mpr hkp), ite_eq_left hkp]; subst hkp; rfl
        · rw [ite_eq_right (fun h => hkp (h2_iff.mp h)), ite_eq_right hkp]
  -- Evaluate `incPrefix` by characterizing `flatMap` on `origEdges`: only `E_C[i]` and `E_C[iprev]` contribute!
  unfold incPrefix
  rw [List.take_length]
  let f : ℕ → List (ℕ × ℕ) := fun eid =>
    let e := F₀.edges.getD eid (0, 0)
    (if e.1 = C[i] then [(eid, e.2)] else []) ++ (if e.2 = C[i] then [(eid, e.1)] else [])
  have hf_all : ∀ eid ∈ origEdges,
      f eid = if eid = E_C.getD i.1 0 then [fwd] else if eid = E_C.getD iprev 0 then [bwd] else [] := by
    intro eid heid
    have heid_EC : eid ∈ E_C := List.mem_toFinset.mp (hfin ▸ List.mem_toFinset.mpr heid)
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp heid_EC
    have hkL : k < L := by wr_omega
    have hget : E_C[k]'hk = E_C.getD k 0 := (List.getD_eq_getElem _ 0 hk).symm
    rw [hget]
    change (let e := F₀.edges.getD (E_C.getD k 0) (0, 0);
      (if e.1 = C[i] then [(E_C.getD k 0, e.2)] else []) ++ (if e.2 = C[i] then [(E_C.getD k 0, e.1)] else [])) = _
    rw [hcontrib k hkL]
    have hki_iff : E_C.getD k 0 = E_C.getD i.1 0 ↔ k = i.1 := by
      have hi_lt : i.1 < L := i.2
      rw [List.getD_eq_getElem _ 0 hk, List.getD_eq_getElem _ 0 (by wr_omega)]
      exact ⟨fun h => nodup_getElem_inj hEC_nd hk (by wr_omega) h, fun h => by subst h; rfl⟩
    have hkp_iff : E_C.getD k 0 = E_C.getD iprev 0 ↔ k = iprev := by
      rw [List.getD_eq_getElem _ 0 hk, List.getD_eq_getElem _ 0 (by wr_omega)]
      exact ⟨fun h => nodup_getElem_inj hEC_nd hk (by wr_omega) h, fun h => by subst h; rfl⟩
    by_cases h1 : k = i.1
    · rw [ite_eq_left h1, ite_eq_left (hki_iff.mpr h1)]
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hki_iff.mp h))]
      by_cases h2 : k = iprev
      · rw [ite_eq_left h2, ite_eq_left (hkp_iff.mpr h2)]
      · rw [ite_eq_right h2, ite_eq_right (fun h => h2 (hkp_iff.mp h))]
  have hmem_f : E_C.getD i.1 0 ∈ origEdges :=
    List.mem_toFinset.mp (hfin.symm ▸ List.mem_toFinset.mpr
      (by rw [List.getD_eq_getElem _ 0 (by wr_omega)]; exact List.getElem_mem _))
  have hmem_b : E_C.getD iprev 0 ∈ origEdges :=
    List.mem_toFinset.mp (hfin.symm ▸ List.mem_toFinset.mpr
      (by rw [List.getD_eq_getElem _ 0 (by wr_omega)]; exact List.getElem_mem _))
  -- Generic helper: flatMap on a nodup list with exactly 2 non-empty elements `a ≠ b` yields `[fa, fb]` or `[fb, fa]`.
  have hflat2 : ∀ (l : List ℕ) (a b : ℕ) (va vb : ℕ × ℕ) (g : ℕ → List (ℕ × ℕ)),
      l.Nodup → a ≠ b → a ∈ l → b ∈ l →
      (∀ x ∈ l, g x = if x = a then [va] else if x = b then [vb] else []) →
      l.flatMap g = [va, vb] ∨ l.flatMap g = [vb, va] := by
    intro l
    induction l with
    | nil => intro _ _ _ _ _ _ _ ha; simp at ha
    | cons x tl ih =>
      intro a b va vb g hnd' hab ha hb hg
      rw [List.nodup_cons] at hnd'
      rw [List.flatMap_cons]
      have hflat1 : ∀ (m : List ℕ) (c : ℕ) (vc : ℕ × ℕ),
          m.Nodup → c ∈ m → (∀ y ∈ m, g y = if y = c then [vc] else []) →
          m.flatMap g = [vc] := by
        intro m
        induction m with
        | nil => intro _ _ _ hc; simp at hc
        | cons z zs ih1 =>
          intro c vc hnd1 hc hg1
          rw [List.nodup_cons] at hnd1
          rw [List.flatMap_cons, hg1 z (List.mem_cons_self ..)]
          by_cases hzc : z = c
          · subst hzc
            rw [ite_eq_left rfl]
            have hnil : zs.flatMap g = [] := by
              rw [List.flatMap_eq_nil_iff]
              intro y hy
              rw [hg1 y (List.mem_cons_of_mem z hy), ite_eq_right (fun h => hnd1.1 (by rwa [← h]))]
            rw [hnil, List.append_nil]
          · rw [ite_eq_right hzc, List.nil_append]
            exact ih1 c vc hnd1.2 ((List.mem_cons.mp hc).resolve_left (Ne.symm hzc))
              (fun y hy => hg1 y (List.mem_cons_of_mem z hy))
      by_cases hxa : x = a
      · subst hxa
        rw [hg x (List.mem_cons_self ..), ite_eq_left rfl]
        have hbtl : b ∈ tl := (List.mem_cons.mp hb).resolve_left (Ne.symm hab)
        have htl := hflat1 tl b vb hnd'.2 hbtl (fun y hy => by
          rw [hg y (List.mem_cons_of_mem x hy), ite_eq_right (fun h => hnd'.1 (by rwa [← h]))])
        rw [htl]; exact Or.inl rfl
      · by_cases hxb : x = b
        · subst hxb
          rw [hg x (List.mem_cons_self ..), ite_eq_right hxa, ite_eq_left rfl]
          have hatl : a ∈ tl := (List.mem_cons.mp ha).resolve_left hab
          have htl := hflat1 tl a va hnd'.2 hatl (fun y hy => by
            rw [hg y (List.mem_cons_of_mem x hy)]
            by_cases hya : y = a
            · rw [ite_eq_left hya, ite_eq_left hya]
            · rw [ite_eq_right hya, ite_eq_right hya, ite_eq_right (fun h => hnd'.1 (by rwa [← h]))])
          rw [htl]; exact Or.inr rfl
        · rw [hg x (List.mem_cons_self ..), ite_eq_right hxa, ite_eq_right hxb, List.nil_append]
          exact ih a b va vb g hnd'.2 hab
            ((List.mem_cons.mp ha).resolve_left (Ne.symm hxa))
            ((List.mem_cons.mp hb).resolve_left (Ne.symm hxb))
            (fun y hy => hg y (List.mem_cons_of_mem x hy))
  exact hflat2 origEdges (E_C.getD i.1 0) (E_C.getD iprev 0) fwd bwd f hnd hf_ne_b hmem_f hmem_b hf_all

/-- Pure tracing model matching `traceRimAnswer`'s loop: given 2-slot table `st`, starting vertex
`u0`, and step count `t`, returns `(rim_prefix, rimEdges_prefix, cur, prevE)` after `t` steps
(with `1 ≤ t`). -/
def traceStep (st : SlotTable) (cur prevE : ℕ) : ℕ × ℕ :=
  let ea := st.e0.getD cur 0
  if ea = prevE then (st.e1.getD cur 0, st.n1.getD cur 0)
  else (ea, st.n0.getD cur 0)

/-- Trace `t` steps (`1 ≤ t`) starting from `u0` via slot `0` on step `0` and `traceStep` thereafter. -/
def traceCycleModel (st : SlotTable) (u0 : ℕ) : ℕ → List ℕ × List ℕ × ℕ × ℕ
  | 0 => ([], [], u0, 0)
  | 1 =>
    let ne := st.e0.getD u0 0
    let nv := st.n0.getD u0 0
    ([u0], [ne], nv, ne)
  | t + 1 =>
    let (rim, rimE, cur, prevE) := traceCycleModel st u0 t
    let (ne, nv) := traceStep st cur prevE
    (rim ++ [cur], rimE ++ [ne], nv, ne)

private lemma traceCycleModel_succ (st : SlotTable) (u0 : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    traceCycleModel st u0 (t + 1) =
      ((traceCycleModel st u0 t).1 ++ [(traceCycleModel st u0 t).2.2.1],
       (traceCycleModel st u0 t).2.1 ++ [(traceStep st (traceCycleModel st u0 t).2.2.1 (traceCycleModel st u0 t).2.2.2).1],
       (traceStep st (traceCycleModel st u0 t).2.2.1 (traceCycleModel st u0 t).2.2.2).2,
       (traceStep st (traceCycleModel st u0 t).2.2.1 (traceCycleModel st u0 t).2.2.2).1) := by
  cases t with
  | zero => wr_omega
  | succ k => rfl

/-- Correctness of `traceCycleModel` on a valid simple cycle: after `L = C.length` steps starting
from `u0 = C[s]`, the traced `(rim, rimEdges)` is a valid `IsSimpleCycleCopies` with the exact same
edge-copy finset `E_C.toFinset` and is either a forward cyclic rotation or a reversal of `C`. -/
private theorem cycleTrace_correct {F₀ : Graph} {maxEdge nJ : ℕ} {V_F : Finset ℕ}
    {C E_C origEdges : List ℕ}
    (hC : IsSimpleCycleCopies F₀ maxEdge V_F C E_C)
    (hC_lt : ∀ v ∈ C, v < nJ)
    (hnd : origEdges.Nodup) (hfin : origEdges.toFinset = E_C.toFinset)
    {s : ℕ} (hs : s < C.length) :
    let st := buildSlotsModel F₀ nJ origEdges origEdges.length
    let res := traceCycleModel st (C[s]'hs) C.length
    let rim := res.1
    let rimE := res.2.1
    ∃ hrim_len : rim.length = C.length,
    rimE.length = C.length ∧
    IsSimpleCycleCopies F₀ maxEdge V_F rim rimE ∧
    rimE.toFinset = E_C.toFinset ∧
    ((∃ s0, ∀ i (hi : i < C.length), rim[i]'(by wr_omega) = C[(s0 + i) % C.length]'(Nat.mod_lt _ (by have := hC.1; wr_omega))) ∨
     (∃ s0, ∀ i (hi : i < C.length), rim[i]'(by wr_omega) = C[(s0 + C.length - i) % C.length]'(Nat.mod_lt _ (by have := hC.1; wr_omega)))) := by
  intro st res rim rimE
  wr_set L := C.length
  have hL4 : 4 ≤ L := hC.1
  have hs_lt : s < L := hs
  have hEC_len : E_C.length = L := hC.2.2.2.1
  have hEC_nd : E_C.Nodup := hC.2.2.2.2.1
  have hm := buildSlotsModel_matches F₀ nJ origEdges origEdges.length le_rfl
  -- Slot characterization for every cycle vertex `C[i]`.
  have hslot : ∀ i (hi : i < L),
      let fwd := (E_C.getD i 0, C[(i + 1) % L]'(Nat.mod_lt _ (by wr_omega)))
      let bwd := (E_C.getD ((i + L - 1) % L) 0, C[(i + L - 1) % L]'(Nat.mod_lt _ (by wr_omega)))
      ((st.e0.getD (C[i]'hi) 0, st.n0.getD (C[i]'hi) 0) = fwd ∧
       (st.e1.getD (C[i]'hi) 0, st.n1.getD (C[i]'hi) 0) = bwd) ∨
      ((st.e0.getD (C[i]'hi) 0, st.n0.getD (C[i]'hi) 0) = bwd ∧
       (st.e1.getD (C[i]'hi) 0, st.n1.getD (C[i]'hi) 0) = fwd) := fun i hi => by
    have hv_lt : C[i]'hi < nJ := hC_lt _ (List.getElem_mem hi)
    rcases incPrefix_full_cycle hC hnd hfin ⟨i, hi⟩ with h1 | h2
    · have h1' : incPrefix F₀ origEdges origEdges.length (C[i]'hi) =
          [(E_C.getD i 0, C[(i + 1) % L]'(Nat.mod_lt _ (by wr_omega))),
           (E_C.getD ((i + L - 1) % L) 0, C[(i + L - 1) % L]'(Nat.mod_lt _ (by wr_omega)))] := h1
      have h2s := (hm _ hv_lt (by rw [h1']; simp)).2.2 _ _ h1'
      exact Or.inl ⟨Prod.ext h2s.1 h2s.2.1, Prod.ext h2s.2.2.1 h2s.2.2.2⟩
    · have h2' : incPrefix F₀ origEdges origEdges.length (C[i]'hi) =
          [(E_C.getD ((i + L - 1) % L) 0, C[(i + L - 1) % L]'(Nat.mod_lt _ (by wr_omega))),
           (E_C.getD i 0, C[(i + 1) % L]'(Nat.mod_lt _ (by wr_omega)))] := h2
      have h2s := (hm _ hv_lt (by rw [h2']; simp)).2.2 _ _ h2'
      exact Or.inr ⟨Prod.ext h2s.1 h2s.2.1, Prod.ext h2s.2.2.1 h2s.2.2.2⟩
  have he_ne_adj : ∀ k (hk : k < L), E_C.getD k 0 ≠ E_C.getD ((k + L - 1) % L) 0 := fun k hk => by
    have hlt2 : (k + L - 1) % L < E_C.length := by rw [hEC_len]; exact Nat.mod_lt _ (by wr_omega)
    rw [List.getD_eq_getElem _ 0 (by wr_omega), List.getD_eq_getElem _ 0 hlt2]
    intro heq
    have hidx := nodup_getElem_inj hEC_nd (by wr_omega) hlt2 heq
    by_cases hk0 : k = 0
    · rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by wr_omega)] at hidx; wr_omega
    · rw [show k + L - 1 = (k - 1) + L by wr_omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by wr_omega)] at hidx; wr_omega
  -- Case split on whether step 0 at `C[s]` takes `fwd` or `bwd`.
  rcases hslot s hs with ⟨hs0, _⟩ | ⟨hs0, _⟩
  · -- Case 1: Forward rotation!
    have hind : ∀ t, 1 ≤ t → t ≤ L →
        let r := traceCycleModel st (C[s]'hs) t
        r.1 = (List.range t).map (fun i => C[(s + i) % L]'(Nat.mod_lt _ (by wr_omega))) ∧
        r.2.1 = (List.range t).map (fun i => E_C.getD ((s + i) % L) 0) ∧
        r.2.2.1 = C[(s + t) % L]'(Nat.mod_lt _ (by wr_omega)) ∧
        r.2.2.2 = E_C.getD ((s + t + L - 1) % L) 0 := by
      intro t ht1 htL
      induction t with
      | zero => wr_omega
      | succ k ih =>
        cases k with
        | zero =>
          change ([C[s]'hs] = [C[(s + 0) % L]'_]) ∧
            ([st.e0.getD (C[s]'hs) 0] = [E_C.getD ((s + 0) % L) 0]) ∧
            (st.n0.getD (C[s]'hs) 0 = C[(s + 1) % L]'_) ∧
            (st.e0.getD (C[s]'hs) 0 = E_C.getD ((s + 1 + L - 1) % L) 0)
          refine ⟨?_, ?_, congrArg Prod.snd hs0, ?_⟩
          · congr 1; congr 1; rw [Nat.add_zero, Nat.mod_eq_of_lt hs_lt]
          · rw [show st.e0.getD (C[s]'hs) 0 = E_C.getD s 0 from congrArg Prod.fst hs0,
                Nat.add_zero, Nat.mod_eq_of_lt hs_lt]
          · rw [show st.e0.getD (C[s]'hs) 0 = E_C.getD s 0 from congrArg Prod.fst hs0,
                show s + 1 + L - 1 = s + L by wr_omega, Nat.add_mod_right, Nat.mod_eq_of_lt hs_lt]
        | succ m =>
          obtain ⟨hr1, hr2, hcur, hprev⟩ := ih (by wr_omega) (by wr_omega)
          wr_set idx := (s + (m + 1)) % L
          have hidx_lt : idx < L := Nat.mod_lt _ (by wr_omega)
          have hprev_idx : (s + (m + 1) + L - 1) % L = (idx + L - 1) % L := by
            dsimp only [idx]
            have h1 : (s + m + L) % L = ((s + (m + 1)) % L + L - 1) % L := by
              have hdiv : ((s + (m + 1)) / L) * L + (s + (m + 1)) % L = s + (m + 1) := by
                rw [Nat.mul_comm]; exact Nat.div_add_mod (s + (m + 1)) L
              have hL1 : L - 1 < L := by wr_omega
              by_cases h0 : (s + (m + 1)) % L = 0
              · have hq_pos : 1 ≤ (s + (m + 1)) / L := by
                  by_contra hq0
                  have hqz : (s + (m + 1)) / L = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp hq0)
                  rw [hqz, Nat.zero_mul, h0, Nat.add_zero] at hdiv; wr_omega
                have hq_mul : ((s + (m + 1)) / L) * L = ((s + (m + 1)) / L - 1) * L + L := by
                  have := Nat.sub_add_cancel hq_pos
                  conv_lhs => rw [← this, Nat.add_mul, Nat.one_mul]
                rw [h0, Nat.zero_add, Nat.mod_eq_of_lt hL1,
                    show s + m + L = (L - 1) + ((s + (m + 1)) / L) * L by wr_omega,
                    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hL1]
              · have hltm : (s + (m + 1)) % L < L := Nat.mod_lt _ (by wr_omega)
                have hm1 : (s + (m + 1)) % L - 1 < L := by wr_omega
                calc (s + m + L) % L
                    = (((s + (m + 1)) % L - 1) + ((s + (m + 1)) / L + 1) * L) % L := by
                        congr 1; rw [Nat.add_mul, Nat.one_mul]; wr_omega
                  _ = ((s + (m + 1)) % L - 1) % L := Nat.add_mul_mod_self_right _ _ _
                  _ = (((s + (m + 1)) % L - 1) + L) % L := (Nat.add_mod_right _ L).symm
                  _ = ((s + (m + 1)) % L + L - 1) % L := by congr 1; wr_omega
            rw [show s + (m + 1) + L - 1 = s + m + L by wr_omega]; exact h1
          have hstep : traceStep st (C[idx]'hidx_lt) (E_C.getD ((idx + L - 1) % L) 0) =
              (E_C.getD idx 0, C[(idx + 1) % L]'(Nat.mod_lt _ (by wr_omega))) := by
            unfold traceStep
            rcases hslot idx hidx_lt with ⟨h0, _⟩ | ⟨h0, h1⟩
            · rw [show st.e0.getD (C[idx]'hidx_lt) 0 = E_C.getD idx 0 from congrArg Prod.fst h0,
                  ite_eq_right (he_ne_adj idx hidx_lt),
                  show st.n0.getD (C[idx]'hidx_lt) 0 = C[(idx + 1) % L]'(Nat.mod_lt _ (by wr_omega)) from congrArg Prod.snd h0]
            · rw [show st.e0.getD (C[idx]'hidx_lt) 0 = E_C.getD ((idx + L - 1) % L) 0 from congrArg Prod.fst h0,
                  ite_eq_left rfl,
                  show st.e1.getD (C[idx]'hidx_lt) 0 = E_C.getD idx 0 from congrArg Prod.fst h1,
                  show st.n1.getD (C[idx]'hidx_lt) 0 = C[(idx + 1) % L]'(Nat.mod_lt _ (by wr_omega)) from congrArg Prod.snd h1]
          rw [traceCycleModel_succ st (C[s]'hs) (t := m + 1) (by wr_omega),
              hr1, hr2, hcur, hprev, hprev_idx, hstep]
          dsimp only
          refine ⟨by conv_rhs => rw [List.range_succ, List.map_append, List.map_singleton],
                  by conv_rhs => rw [List.range_succ, List.map_append, List.map_singleton], ?_, ?_⟩
          · congr 1; dsimp only [idx]; rw [add_mod_left_mod, Nat.add_assoc]
          · congr 1
            rw [show s + (m + 1 + 1) + L - 1 = s + (m + 1) + L by wr_omega, Nat.add_mod_right]
    obtain ⟨hrim_eq, hrimE_eq, _, _⟩ := hind L (by wr_omega) le_rfl
    have hrim_len : rim.length = L := by change (traceCycleModel st (C[s]'hs) L).1.length = L; rw [hrim_eq]; simp
    have hrimE_len : rimE.length = L := by change (traceCycleModel st (C[s]'hs) L).2.1.length = L; rw [hrimE_eq]; simp
    have hrot_get : ∀ i (hi : i < L), rim[i]'(by wr_omega) = C[(s + i) % L]'(Nat.mod_lt _ (by wr_omega)) := fun i hi => by
      change (traceCycleModel st (C[s]'hs) L).1[i]'_ = _
      simp [hrim_eq]
    have hrimE_get : ∀ i (hi : i < L), rimE.getD i 0 = E_C.getD ((s + i) % L) 0 := fun i hi => by
      change (traceCycleModel st (C[s]'hs) L).2.1.getD i 0 = _
      rw [hrimE_eq, List.getD_eq_getElem _ 0 (by simp [hi]), List.getElem_map, List.getElem_range]
    -- Rotation preserves `Nodup`, membership, and `IsSimpleCycleCopies`!
    have hmod_inj : ∀ i j, i < L → j < L → (s + i) % L = (s + j) % L → i = j := fun i j hi hj h => by
      have h1 : (s % L + i) % L = (s % L + j) % L := by
        rw [add_mod_left_mod s i L, add_mod_left_mod s j L]; exact h
      have hsL : s % L < L := Nat.mod_lt s (by wr_omega)
      by_cases hi1 : s % L + i < L <;> by_cases hj1 : s % L + j < L
      · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at h1; wr_omega
      · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_sub_mod (show L ≤ s % L + j by wr_omega),
            Nat.mod_eq_of_lt (show s % L + j - L < L by wr_omega)] at h1; wr_omega
      · rw [Nat.mod_eq_sub_mod (show L ≤ s % L + i by wr_omega), Nat.mod_eq_of_lt (show s % L + i - L < L by wr_omega),
            Nat.mod_eq_of_lt hj1] at h1; wr_omega
      · rw [Nat.mod_eq_sub_mod (show L ≤ s % L + i by wr_omega), Nat.mod_eq_of_lt (show s % L + i - L < L by wr_omega),
            Nat.mod_eq_sub_mod (show L ≤ s % L + j by wr_omega), Nat.mod_eq_of_lt (show s % L + j - L < L by wr_omega)] at h1; wr_omega
    have hrim_nd : rim.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ heq
      have h1 := hrot_get i (by wr_omega)
      have h2 := hrot_get j (by wr_omega)
      have hc : C[(s + i) % L]'(Nat.mod_lt _ (by wr_omega)) = C[(s + j) % L]'(Nat.mod_lt _ (by wr_omega)) :=
        h1.symm.trans (heq.trans h2)
      have hm_eq := nodup_getElem_inj hC.2.1 (Nat.mod_lt _ (by wr_omega)) (Nat.mod_lt _ (by wr_omega)) hc
      exact Fin.ext (hmod_inj i j (by wr_omega) (by wr_omega) hm_eq)
    have hrimE_nd : rimE.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ heq
      have hmi : (s + i) % L < E_C.length := by rw [hEC_len]; exact Nat.mod_lt _ (by wr_omega)
      have hmj : (s + j) % L < E_C.length := by rw [hEC_len]; exact Nat.mod_lt _ (by wr_omega)
      have h1 : rimE[i]'hi = E_C[(s + i) % L]'hmi := by
        rw [← List.getD_eq_getElem _ 0 hi, hrimE_get i (by wr_omega), List.getD_eq_getElem _ 0 hmi]
      have h2 : rimE[j]'hj = E_C[(s + j) % L]'hmj := by
        rw [← List.getD_eq_getElem _ 0 hj, hrimE_get j (by wr_omega), List.getD_eq_getElem _ 0 hmj]
      have hm_eq := nodup_getElem_inj hEC_nd hmi hmj (h1.symm.trans (heq.trans h2))
      exact Fin.ext (hmod_inj i j (by wr_omega) (by wr_omega) hm_eq)
    have hrimE_fin : rimE.toFinset = E_C.toFinset := by
      ext e; simp only [List.mem_toFinset]
      constructor
      · intro he
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
        rw [← List.getD_eq_getElem _ 0 hi, hrimE_get i (by wr_omega),
            List.getD_eq_getElem _ 0 (by have := Nat.mod_lt (s + i) (by wr_omega : 0 < L); wr_omega)]
        exact List.getElem_mem _
      · intro he
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
        wr_set i := (k + L - s % L) % L
        have hi : i < L := Nat.mod_lt _ (by wr_omega)
        have hsi : (s + i) % L = k := by
          have hsL : s % L < L := Nat.mod_lt s (by wr_omega)
          have h1 : (s + i) % L = (s % L + (k + L - s % L)) % L := by
            dsimp only [i]; rw [add_mod_right_mod, add_mod_left_mod]
          rw [h1, show s % L + (k + L - s % L) = k + L by wr_omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
        have hEq : rimE[i]'(by wr_omega) = E_C[k]'hk := by
          rw [← List.getD_eq_getElem _ 0 (by wr_omega), hrimE_get i hi, hsi, List.getD_eq_getElem _ 0 hk]
        rw [← hEq]; exact List.getElem_mem _
    refine ⟨hrim_len, hrimE_len, ⟨by wr_omega, hrim_nd, ?_, by wr_omega, hrimE_nd, ?_⟩, hrimE_fin, Or.inl ⟨s, hrot_get⟩⟩
    · intro v hv
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      rw [hrot_get i (by wr_omega)]
      exact hC.2.2.1 _ (List.getElem_mem _)
    · intro ⟨i, hi⟩
      have hiL : i < L := by wr_omega
      wr_set k := (s + i) % L
      have hkL : k < L := Nat.mod_lt _ (by wr_omega)
      obtain ⟨hmF, hmax, hJ⟩ := hC.2.2.2.2.2 ⟨k, hkL⟩
      have hge := hrimE_get i hiL
      refine ⟨hge.symm ▸ hmF, hge.symm ▸ hmax, ?_⟩
      have hfin_eq : (⟨rimE.getD i 0, hge.symm ▸ hmF⟩ : Fin F₀.m) = ⟨E_C.getD k 0, hmF⟩ := Fin.ext hge
      have hget1 : rim[i]'hi = C[k]'hkL := hrot_get i hiL
      have hget2 : rim[(i + 1) % rim.length]'(Nat.mod_lt _ (by wr_omega)) =
          C[(s + (i + 1) % rim.length) % L]'(Nat.mod_lt _ (by wr_omega)) :=
        hrot_get ((i + 1) % rim.length) (by rw [hrim_len]; exact Nat.mod_lt _ (by wr_omega))
      have hnext_mod : (s + (i + 1) % rim.length) % L = (k + 1) % L := by
        rw [hrim_len]; dsimp only [k]
        rw [add_mod_right_mod, ← Nat.add_assoc, add_mod_left_mod]
      change Joins (F₀.edge ⟨rimE.getD i 0, _⟩) (rim[i]'hi) (rim[(i + 1) % rim.length]'_)
      rw [hfin_eq, hget1, hget2]
      have hJ' : Joins (F₀.edge ⟨E_C.getD k 0, hmF⟩) (C[k]'hkL) (C[(k + 1) % L]'(Nat.mod_lt _ (by wr_omega))) := hJ
      simpa only [hnext_mod] using hJ'
  · -- Case 2: Reversal!
    have hind : ∀ t, 1 ≤ t → t ≤ L →
        let r := traceCycleModel st (C[s]'hs) t
        r.1 = (List.range t).map (fun i => C[(s + L - i) % L]'(Nat.mod_lt _ (by wr_omega))) ∧
        r.2.1 = (List.range t).map (fun i => E_C.getD ((s + L - 1 - i) % L) 0) ∧
        r.2.2.1 = C[(s + L - t) % L]'(Nat.mod_lt _ (by wr_omega)) ∧
        r.2.2.2 = E_C.getD ((s + L - t) % L) 0 := by
      intro t ht1 htL
      induction t with
      | zero => wr_omega
      | succ k ih =>
        cases k with
        | zero =>
          change ([C[s]'hs] = [C[(s + L - 0) % L]'_]) ∧
            ([st.e0.getD (C[s]'hs) 0] = [E_C.getD ((s + L - 1 - 0) % L) 0]) ∧
            (st.n0.getD (C[s]'hs) 0 = C[(s + L - 1) % L]'_) ∧
            (st.e0.getD (C[s]'hs) 0 = E_C.getD ((s + L - 1) % L) 0)
          refine ⟨?_, ?_, congrArg Prod.snd hs0, congrArg Prod.fst hs0⟩
          · congr 1; congr 1; rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hs_lt]
          · rw [show st.e0.getD (C[s]'hs) 0 = E_C.getD ((s + L - 1) % L) 0 from congrArg Prod.fst hs0,
                Nat.sub_zero]
        | succ m =>
          obtain ⟨hr1, hr2, hcur, hprev⟩ := ih (by wr_omega) (by wr_omega)
          wr_set idx := (s + L - (m + 1)) % L
          have hidx_lt : idx < L := Nat.mod_lt _ (by wr_omega)
          have hstep : traceStep st (C[idx]'hidx_lt) (E_C.getD idx 0) =
              (E_C.getD ((idx + L - 1) % L) 0, C[(idx + L - 1) % L]'(Nat.mod_lt _ (by wr_omega))) := by
            unfold traceStep
            rcases hslot idx hidx_lt with ⟨h0, h1⟩ | ⟨h0, _⟩
            · rw [show st.e0.getD (C[idx]'hidx_lt) 0 = E_C.getD idx 0 from congrArg Prod.fst h0,
                  ite_eq_left rfl,
                  show st.e1.getD (C[idx]'hidx_lt) 0 = E_C.getD ((idx + L - 1) % L) 0 from congrArg Prod.fst h1,
                  show st.n1.getD (C[idx]'hidx_lt) 0 = C[(idx + L - 1) % L]'(Nat.mod_lt _ (by wr_omega)) from congrArg Prod.snd h1]
            · rw [show st.e0.getD (C[idx]'hidx_lt) 0 = E_C.getD ((idx + L - 1) % L) 0 from congrArg Prod.fst h0,
                  ite_eq_right (Ne.symm (he_ne_adj idx hidx_lt)),
                  show st.n0.getD (C[idx]'hidx_lt) 0 = C[(idx + L - 1) % L]'(Nat.mod_lt _ (by wr_omega)) from congrArg Prod.snd h0]
          have hprev_step : (idx + L - 1) % L = (s + L - 1 - (m + 1)) % L := by
            dsimp only [idx]
            have hle : m + 1 < L := by wr_omega
            by_cases hge : m + 1 ≤ s
            · have h1 : (s + L - (m + 1)) % L = s - (m + 1) := by
                rw [show s + L - (m + 1) = (s - (m + 1)) + L by wr_omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (show s - (m + 1) < L by wr_omega)]
              rw [h1]
              by_cases hlt1 : m + 1 < s
              · rw [show s - (m + 1) + L - 1 = (s - (m + 1) - 1) + L by wr_omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (show s - (m + 1) - 1 < L by wr_omega),
                    show s + L - 1 - (m + 1) = (s - (m + 1) - 1) + L by wr_omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (show s - (m + 1) - 1 < L by wr_omega)]
              · rw [show s - (m + 1) = 0 by wr_omega, Nat.zero_add,
                    show s + L - 1 - (m + 1) = L - 1 by wr_omega]
            · rw [Nat.mod_eq_of_lt (show s + L - (m + 1) < L by wr_omega),
                  show s + L - (m + 1) + L - 1 = (s + L - 1 - (m + 1)) + L by wr_omega,
                  Nat.add_mod_right]
          rw [traceCycleModel_succ st (C[s]'hs) (t := m + 1) (by wr_omega),
              hr1, hr2, hcur, hprev, hstep]
          dsimp only
          refine ⟨by conv_rhs => rw [List.range_succ, List.map_append, List.map_singleton],
                  by (conv_rhs => rw [List.range_succ, List.map_append, List.map_singleton]); rw [hprev_step], ?_, ?_⟩
          · congr 1; rw [hprev_step]; congr 1; wr_omega
          · congr 1; rw [hprev_step]; congr 1; wr_omega
    obtain ⟨hrim_eq, hrimE_eq, _, _⟩ := hind L (by wr_omega) le_rfl
    have hrim_len : rim.length = L := by change (traceCycleModel st (C[s]'hs) L).1.length = L; rw [hrim_eq]; simp
    have hrimE_len : rimE.length = L := by change (traceCycleModel st (C[s]'hs) L).2.1.length = L; rw [hrimE_eq]; simp
    have hrev_get : ∀ i (hi : i < L), rim[i]'(by wr_omega) = C[(s + L - i) % L]'(Nat.mod_lt _ (by wr_omega)) := fun i hi => by
      change (traceCycleModel st (C[s]'hs) L).1[i]'_ = _
      simp [hrim_eq]
    have hrimE_get : ∀ i (hi : i < L), rimE.getD i 0 = E_C.getD ((s + L - 1 - i) % L) 0 := fun i hi => by
      change (traceCycleModel st (C[s]'hs) L).2.1.getD i 0 = _
      rw [hrimE_eq, List.getD_eq_getElem _ 0 (by simp [hi]), List.getElem_map, List.getElem_range]
    have hrev_inj : ∀ i j, i < L → j < L → (s + L - i) % L = (s + L - j) % L → i = j := fun i j hi hj h => by
      by_cases hi1 : i ≤ s <;> by_cases hj1 : j ≤ s
      · rw [show s + L - i = (s - i) + L by wr_omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega),
            show s + L - j = (s - j) + L by wr_omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)] at h; wr_omega
      · rw [show s + L - i = (s - i) + L by wr_omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega),
            Nat.mod_eq_of_lt (by wr_omega)] at h; wr_omega
      · rw [Nat.mod_eq_of_lt (by wr_omega),
            show s + L - j = (s - j) + L by wr_omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)] at h; wr_omega
      · rw [Nat.mod_eq_of_lt (by wr_omega), Nat.mod_eq_of_lt (by wr_omega)] at h; wr_omega
    have hrevE_inj : ∀ i j, i < L → j < L → (s + L - 1 - i) % L = (s + L - 1 - j) % L → i = j := fun i j hi hj h => by
      by_cases hi1 : i + 1 ≤ s <;> by_cases hj1 : j + 1 ≤ s
      · rw [show s + L - 1 - i = (s - 1 - i) + L by wr_omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega),
            show s + L - 1 - j = (s - 1 - j) + L by wr_omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)] at h; wr_omega
      · rw [show s + L - 1 - i = (s - 1 - i) + L by wr_omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega),
            Nat.mod_eq_of_lt (by wr_omega)] at h; wr_omega
      · rw [Nat.mod_eq_of_lt (by wr_omega),
            show s + L - 1 - j = (s - 1 - j) + L by wr_omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)] at h; wr_omega
      · rw [Nat.mod_eq_of_lt (by wr_omega), Nat.mod_eq_of_lt (by wr_omega)] at h; wr_omega
    have hrim_nd : rim.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ heq
      have h1 := hrev_get i (by wr_omega)
      have h2 := hrev_get j (by wr_omega)
      have hm_eq := nodup_getElem_inj hC.2.1 (Nat.mod_lt _ (by wr_omega)) (Nat.mod_lt _ (by wr_omega)) (h1.symm.trans (heq.trans h2))
      exact Fin.ext (hrev_inj i j (by wr_omega) (by wr_omega) hm_eq)
    have hrimE_nd : rimE.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ heq
      have hmi : (s + L - 1 - i) % L < E_C.length := by rw [hEC_len]; exact Nat.mod_lt _ (by wr_omega)
      have hmj : (s + L - 1 - j) % L < E_C.length := by rw [hEC_len]; exact Nat.mod_lt _ (by wr_omega)
      have h1 : rimE[i]'hi = E_C[(s + L - 1 - i) % L]'hmi := by
        rw [← List.getD_eq_getElem _ 0 hi, hrimE_get i (by wr_omega), List.getD_eq_getElem _ 0 hmi]
      have h2 : rimE[j]'hj = E_C[(s + L - 1 - j) % L]'hmj := by
        rw [← List.getD_eq_getElem _ 0 hj, hrimE_get j (by wr_omega), List.getD_eq_getElem _ 0 hmj]
      have hm_eq := nodup_getElem_inj hEC_nd hmi hmj (h1.symm.trans (heq.trans h2))
      exact Fin.ext (hrevE_inj i j (by wr_omega) (by wr_omega) hm_eq)
    have hrimE_fin : rimE.toFinset = E_C.toFinset := by
      ext e; simp only [List.mem_toFinset]
      constructor
      · intro he
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
        rw [← List.getD_eq_getElem _ 0 hi, hrimE_get i (by wr_omega),
            List.getD_eq_getElem _ 0 (by have := Nat.mod_lt (s + L - 1 - i) (by wr_omega : 0 < L); wr_omega)]
        exact List.getElem_mem _
      · intro he
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
        wr_set i := (s + L - 1 - k) % L
        have hi : i < L := Nat.mod_lt _ (by wr_omega)
        have hsi : (s + L - 1 - i) % L = k := by
          by_cases hks : k + 1 ≤ s
          · have hi_eq : i = s - 1 - k := by
              dsimp only [i]
              rw [show s + L - 1 - k = (s - 1 - k) + L by wr_omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
            rw [hi_eq, show s + L - 1 - (s - 1 - k) = k + L by wr_omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
          · have hi_eq : i = s + L - 1 - k := by
              dsimp only [i]; rw [Nat.mod_eq_of_lt (by wr_omega)]
            rw [hi_eq, show s + L - 1 - (s + L - 1 - k) = k by wr_omega, Nat.mod_eq_of_lt (by wr_omega)]
        have hEq : rimE[i]'(by wr_omega) = E_C[k]'hk := by
          rw [← List.getD_eq_getElem _ 0 (by wr_omega), hrimE_get i hi, hsi, List.getD_eq_getElem _ 0 hk]
        rw [← hEq]; exact List.getElem_mem _
    refine ⟨hrim_len, hrimE_len, ⟨by wr_omega, hrim_nd, ?_, by wr_omega, hrimE_nd, ?_⟩, hrimE_fin, Or.inr ⟨s, hrev_get⟩⟩
    · intro v hv
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      rw [hrev_get i (by wr_omega)]
      exact hC.2.2.1 _ (List.getElem_mem _)
    · intro ⟨i, hi⟩
      have hiL : i < L := by wr_omega
      wr_set k := (s + L - 1 - i) % L
      have hkL : k < L := Nat.mod_lt _ (by wr_omega)
      obtain ⟨hmF, hmax, hJ⟩ := hC.2.2.2.2.2 ⟨k, hkL⟩
      have hge := hrimE_get i hiL
      refine ⟨hge.symm ▸ hmF, hge.symm ▸ hmax, ?_⟩
      have hfin_eq : (⟨rimE.getD i 0, hge.symm ▸ hmF⟩ : Fin F₀.m) = ⟨E_C.getD k 0, hmF⟩ := Fin.ext hge
      have hget1 : rim[i]'hi = C[(s + L - i) % L]'(Nat.mod_lt _ (by wr_omega)) := hrev_get i hiL
      have hget2 : rim[(i + 1) % rim.length]'(Nat.mod_lt _ (by wr_omega)) =
          C[(s + L - (i + 1) % rim.length) % L]'(Nat.mod_lt _ (by wr_omega)) :=
        hrev_get ((i + 1) % rim.length) (by rw [hrim_len]; exact Nat.mod_lt _ (by wr_omega))
      have h1_mod : (s + L - i) % L = (k + 1) % L := by
        dsimp only [k]
        rw [add_mod_left_mod, show s + L - 1 - i + 1 = s + L - i by wr_omega]
      have h2_mod : (s + L - (i + 1) % rim.length) % L = k := by
        rw [hrim_len]; dsimp only [k]
        by_cases hlast : i + 1 < L
        · rw [Nat.mod_eq_of_lt hlast, show s + L - (i + 1) = s + L - 1 - i by wr_omega]
        · have hi_eq : i = L - 1 := by wr_omega
          rw [show i + 1 = L by wr_omega, Nat.mod_self, Nat.sub_zero, Nat.add_mod_right,
              show s + L - 1 - i = s by wr_omega]
      change Joins (F₀.edge ⟨rimE.getD i 0, _⟩) (rim[i]'hi) (rim[(i + 1) % rim.length]'_)
      rw [hfin_eq, hget1, hget2]
      simp only [h1_mod, h2_mod]
      -- `Joins e (C[k]) (C[(k+1)%L])` implies `Joins e (C[(k+1)%L]) (C[k])`!
      rcases hJ with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inr ⟨ha, hb⟩
      · exact Or.inl ⟨ha, hb⟩

/-! ## Part 3: Verified Word-RAM procedure `traceRimAnswer` -/

@[expose] public section

/-- Scratch + output space (in words) for `traceRimAnswer`: 5 `nJ`-word 2-slot tables plus up to
`3 * nJ + F₀.m + 4` words for `RimAnswer.encode`. -/
def traceRimSpace (nJ m₀ : ℕ) : ℕ :=
  8 * nJ + m₀ + 4

/-- Time budget for `traceRimAnswer`. -/
def traceRimCost (nJ m₀ : ℕ) : ℕ :=
  200 * (nJ + m₀ + 1) + 300

/-- Decode the `BagQuery` witness at `bqOutAddr` (`encodeWitness [W_list] [E_Hk_list, E_Ck_list]`),
trace the boundary cycle `(rim, rimEdges)` via 2-slot tables at `h .. h + 5 * nJ - 1`, write
`RimAnswer.encode` starting at `ansPtr := h + 5 * nJ`, and return `ansLen := A.encode.length`. -/
wram_def traceRimAnswer (f0Addr, origAddr, bqOutAddr, nJ, h) {
  -- Parse `encodeWitness [W_list] [E_Hk_list, E_Ck_list]`
  lenW := mem[bqOutAddr + 1]
  wPos := bqOutAddr + 2
  ehHdr := wPos + lenW
  lenEH := mem[ehHdr + 1]
  ehPos := ehHdr + 2
  ecHdr := ehPos + lenEH
  lenEC := mem[ecHdr]
  ecPos := ecHdr + 1
  -- Five 2-slot tables of length `nJ`
  degA := h
  e0A := degA + nJ
  e1A := e0A + nJ
  n0A := e1A + nJ
  n1A := n0A + nJ
  ansPtr := n1A + nJ
  -- 1. Populate 2-slot tables from `E_Ck_list`
  for idx in 0 .. lenEC {
    k := mem[ecPos + idx]
    eid := mem[origAddr + k]
    u := mem[f0Addr + 2 + eid + eid]
    v := mem[f0Addr + 2 + eid + eid + 1]
    du := mem[degA + u]
    if du {
      mem[e1A + u] := eid
      mem[n1A + u] := v
      mem[degA + u] := 2
    } else {
      mem[e0A + u] := eid
      mem[n0A + u] := v
      mem[degA + u] := 1
    }
    dv := mem[degA + v]
    if dv {
      mem[e1A + v] := eid
      mem[n1A + v] := u
      mem[degA + v] := 2
    } else {
      mem[e0A + v] := eid
      mem[n0A + v] := u
      mem[degA + v] := 1
    }
    skip
  }
  -- 2. Trace `(rim, rimEdges)` of length `lenEC` directly into `ansPtr`
  reHdr := ansPtr + 1 + lenEC
  mem[ansPtr] := lenEC
  mem[reHdr] := lenEC
  k0 := mem[ecPos]
  eid0 := mem[origAddr + k0]
  cur := mem[f0Addr + 2 + eid0 + eid0]
  ne := mem[e0A + cur]
  nv := mem[n0A + cur]
  mem[ansPtr + 1] := cur
  mem[reHdr + 1] := ne
  prevE := ne
  cur := nv
  remEC := lenEC - 1
  for step in 0 .. remEC {
    mem[ansPtr + 2 + step] := cur
    ea := mem[e0A + cur]
    if ea == prevE {
      ne := mem[e1A + cur]
      nv := mem[n1A + cur]
    } else {
      ne := ea
      nv := mem[n0A + cur]
    }
    mem[reHdr + 2 + step] := ne
    prevE := ne
    cur := nv
  }
  -- 3. Copy `W_list` and map `E_Hk_list` via `origAddr`
  wOut := reHdr + 1 + lenEC
  mem[wOut] := lenW
  for i in 0 .. lenW {
    x := mem[wPos + i]
    mem[wOut + 1 + i] := x
  }
  ehOut := wOut + 1 + lenW
  mem[ehOut] := lenEH
  for j in 0 .. lenEH {
    k := mem[ehPos + j]
    eid := mem[origAddr + k]
    mem[ehOut + 1 + j] := eid
  }
  return 4 + lenEC + lenEC + lenW + lenEH
}

/-- Named argument bundle for `traceRimAnswer`. -/
structure TraceRimArg where
  S : Society
  V_F : Finset ℕ
  d : ℕ
  A_mso : Mso.Assignment 1 2
  vLists : List (List ℕ)
  eLists : List (List ℕ)
  r : ℕ

/-- Specification of `traceRimAnswer`: given `F₀.encode`, `origList` (`survivingRimEdges.map Fin.val`),
and a valid `BagQuery` witness encoding `(W, E_H, E_C)` that decodes to a permitted pair on `F₀`,
writes `A.encode` at `h + 5 * J.n` for a valid `RimAnswer` satisfying `A.IsValid J Ω d` and
returns `A.encode.length`. -/
noncomputable def traceRimAnswerSpec (w : ℕ) : Spec TraceRimArg where
  pre := fun a args => ⨆ (f0Addr : ℕ) (origAddr : ℕ) (bqOutAddr : ℕ) (h : ℕ),
    let J := a.S.graph
    let Ω := a.S.sites
    let F₀ := rimAugGraph J Ω
    let surv := survivingRimEdges J Ω a.V_F
    let encW := Mso.encodeWitness a.vLists a.eLists
    ⌜args = [f0Addr, origAddr, bqOutAddr, J.n, h] ∧
      a.S.IsValid ∧
      Mso.IsWitnessLists a.A_mso a.vLists a.eLists ∧
      (∀ k ∈ a.A_mso.eSets 0, k < surv.length) ∧
      (∀ k ∈ a.A_mso.eSets 1, k < surv.length) ∧
      (∃ C E_C : List ℕ,
        E_C.toFinset = (a.A_mso.eSets 1).image (rimQueryEdgeOrig J Ω a.V_F) ∧
        IsPermittedPair J Ω a.d (Finset.range F₀.n) C E_C
          (a.A_mso.vSets 0) ((a.A_mso.eSets 0).image (rimQueryEdgeOrig J Ω a.V_F))) ∧
      f0Addr + F₀.encode.length < 2 ^ w ∧
      origAddr + surv.length < 2 ^ w ∧
      bqOutAddr + encW.length < 2 ^ w ∧
      h + traceRimSpace J.n F₀.m + a.r < 2 ^ w ∧
      4 < 2 ^ w⌝ *
    Assn.list f0Addr F₀.encode *
    Assn.list origAddr (surv.map Fin.val) *
    Assn.list bqOutAddr encW *
    Assn.free h (traceRimSpace J.n F₀.m + a.r) *
    $ ((traceRimCost J.n F₀.m : ℕ) : ℤ)
  post := fun a args v => ⨆ (f0Addr : ℕ) (origAddr : ℕ) (bqOutAddr : ℕ) (h : ℕ) (A : RimAnswer),
    let J := a.S.graph
    let Ω := a.S.sites
    let F₀ := rimAugGraph J Ω
    let surv := survivingRimEdges J Ω a.V_F
    let encW := Mso.encodeWitness a.vLists a.eLists
    ⌜args = [f0Addr, origAddr, bqOutAddr, J.n, h] ∧
      v = A.encode.length ∧
      5 * J.n + A.encode.length ≤ traceRimSpace J.n F₀.m ∧
      A.IsValid J Ω a.d⌝ *
    Assn.list f0Addr F₀.encode *
    Assn.list origAddr (surv.map Fin.val) *
    Assn.list bqOutAddr encW *
    Assn.block h (5 * J.n) *
    Assn.list (h + 5 * J.n) A.encode *
    Assn.block (h + 5 * J.n + A.encode.length) (traceRimSpace J.n F₀.m - 5 * J.n - A.encode.length) *
    Assn.free (h + traceRimSpace J.n F₀.m) a.r

end

/-! ## Pure helpers for `traceRimAnswer_meets` -/

private lemma encodeWitness_1_2 (W_list E_Hk_list E_Ck_list : List ℕ) :
    Mso.encodeWitness [W_list] [E_Hk_list, E_Ck_list] =
      [1, W_list.length] ++ W_list ++ [2, E_Hk_list.length] ++ E_Hk_list ++
        [E_Ck_list.length] ++ E_Ck_list := by
  simp [Mso.encodeWitness, encLists, encList, List.append_assoc]

private lemma encodeWitness_1_2_split (bqOutAddr : ℕ) (W_list E_Hk_list E_Ck_list : List ℕ) :
    Assn.list bqOutAddr (Mso.encodeWitness [W_list] [E_Hk_list, E_Ck_list]) =
      (bqOutAddr ↦ 1) * (bqOutAddr + 1 ↦ W_list.length) *
      Assn.list (bqOutAddr + 2) W_list *
      (bqOutAddr + 2 + W_list.length ↦ 2) *
      (bqOutAddr + 2 + W_list.length + 1 ↦ E_Hk_list.length) *
      Assn.list (bqOutAddr + 2 + W_list.length + 2) E_Hk_list *
      (bqOutAddr + 2 + W_list.length + 2 + E_Hk_list.length ↦ E_Ck_list.length) *
      Assn.list (bqOutAddr + 2 + W_list.length + 2 + E_Hk_list.length + 1) E_Ck_list := by
  rw [encodeWitness_1_2]
  simp only [Assn.list_append, Assn.list_cons, Assn.list_nil, mul_one, List.length_append,
    List.length_cons, List.length_nil]
  simp only [show bqOutAddr + 1 + 1 = bqOutAddr + 2 by wr_omega,
    show bqOutAddr + (0 + 1 + 1 + W_list.length) = bqOutAddr + 2 + W_list.length by wr_omega,
    show bqOutAddr + (0 + 1 + 1 + W_list.length + (0 + 1 + 1)) = bqOutAddr + 2 + W_list.length + 2 by wr_omega,
    show bqOutAddr + (0 + 1 + 1 + W_list.length + (0 + 1 + 1) + E_Hk_list.length) =
      bqOutAddr + 2 + W_list.length + 2 + E_Hk_list.length by wr_omega,
    show bqOutAddr + (0 + 1 + 1 + W_list.length + (0 + 1 + 1) + E_Hk_list.length + (0 + 1)) =
      bqOutAddr + 2 + W_list.length + 2 + E_Hk_list.length + 1 by wr_omega]
  ac_rfl

private lemma rimAnswer_encode_split (p : ℕ) (A : RimAnswer) :
    Assn.list p A.encode =
      (p ↦ A.rim.length) * Assn.list (p + 1) A.rim *
      (p + 1 + A.rim.length ↦ A.rimEdges.length) *
      Assn.list (p + 1 + A.rim.length + 1) A.rimEdges *
      (p + 1 + A.rim.length + 1 + A.rimEdges.length ↦ A.insideVerts.length) *
      Assn.list (p + 1 + A.rim.length + 1 + A.rimEdges.length + 1) A.insideVerts *
      (p + 1 + A.rim.length + 1 + A.rimEdges.length + 1 + A.insideVerts.length ↦ A.insideEdges.length) *
      Assn.list (p + 1 + A.rim.length + 1 + A.rimEdges.length + 1 + A.insideVerts.length + 1) A.insideEdges := by
  unfold RimAnswer.encode encList
  simp only [Assn.list_append, Assn.list_cons, List.length_append, List.length_cons, Nat.add_assoc]
  ac_rfl

private lemma rimAnswer_encode_length (A : RimAnswer) :
    A.encode.length = 4 + A.rim.length + A.rimEdges.length + A.insideVerts.length + A.insideEdges.length := by
  unfold RimAnswer.encode encList
  simp only [List.length_append, List.length_cons]; wr_omega

private lemma graph_encode_split' (G : Graph) (g : ℕ) :
    Assn.list g G.encode = (g ↦ G.n) * (g + 1 ↦ G.m) * Assn.list (g + 2) (edgeCells G.edges) := by
  have h : G.encode = G.n :: G.m :: edgeCells G.edges := by
    simp [Graph.encode, Graph.m, encPairs, edgeCells]
  rw [h, Assn.list_cons, Assn.list_cons, show g + 1 + 1 = g + 2 by wr_omega]
  ac_rfl

private lemma edgeCells_getElem_even' (es : List (ℕ × ℕ)) {j : ℕ} (hj : j < es.length) :
    (edgeCells es)[j + j]'(by rw [length_edgeCells]; wr_omega) = (es[j]'hj).1 := by
  induction es generalizing j with
  | nil => simp at hj
  | cons p tl ih =>
    cases j with
    | zero => rfl
    | succ k =>
      have hk : k < tl.length := by simpa using hj
      have h1 : edgeCells (p :: tl) = p.1 :: p.2 :: edgeCells tl := rfl
      have hidx : k + 1 + (k + 1) = (k + k) + 2 := by wr_omega
      have h2 : (edgeCells (p :: tl))[k + 1 + (k + 1)]'(by rw [length_edgeCells]; simp at hj ⊢; wr_omega) =
          (p.1 :: p.2 :: edgeCells tl)[(k + k) + 2]'(by simp only [List.length_cons, length_edgeCells]; wr_omega) := by
        simp only [h1, hidx]
      rw [h2]; exact ih hk

private lemma edgeCells_getElem_odd' (es : List (ℕ × ℕ)) {j : ℕ} (hj : j < es.length) :
    (edgeCells es)[j + j + 1]'(by rw [length_edgeCells]; wr_omega) = (es[j]'hj).2 := by
  induction es generalizing j with
  | nil => simp at hj
  | cons p tl ih =>
    cases j with
    | zero => rfl
    | succ k =>
      have hk : k < tl.length := by simpa using hj
      have h1 : edgeCells (p :: tl) = p.1 :: p.2 :: edgeCells tl := rfl
      have hidx : k + 1 + (k + 1) + 1 = (k + k + 1) + 2 := by wr_omega
      have h2 : (edgeCells (p :: tl))[k + 1 + (k + 1) + 1]'(by rw [length_edgeCells]; simp at hj ⊢; wr_omega) =
          (p.1 :: p.2 :: edgeCells tl)[(k + k + 1) + 2]'(by simp only [List.length_cons, length_edgeCells]; wr_omega) := by
        simp only [h1, hidx]
      rw [h2]; exact ih hk

private lemma list_set_pad_one_at' {pre : List ℕ} {k rem v : ℕ}
    (hlen : pre.length = k) (hrem : 1 ≤ rem) :
    (pre ++ List.replicate rem 0).set k v = (pre ++ [v]) ++ List.replicate (rem - 1) 0 := by
  subst hlen
  cases rem with
  | zero => wr_omega
  | succ m =>
    rw [List.replicate_succ, List.set_append_right (h := Nat.le_refl _), Nat.sub_self, List.set_cons_zero]
    simp [List.append_assoc]

private lemma survivingRimEdges_inj {J : Graph} {Ω : List ℕ} {V_F : Finset ℕ}
    {k₁ k₂ : ℕ} (h1 : k₁ < (survivingRimEdges J Ω V_F).length)
    (h2 : k₂ < (survivingRimEdges J Ω V_F).length)
    (heq : rimQueryEdgeOrig J Ω V_F k₁ = rimQueryEdgeOrig J Ω V_F k₂) :
    k₁ = k₂ := by
  classical
  have hnd : (survivingRimEdges J Ω V_F).Nodup := (List.nodup_finRange _).filter _
  simp only [rimQueryEdgeOrig, h1, h2, ↓reduceDIte] at heq
  exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨k₁, h1⟩) (a₂ := ⟨k₂, h2⟩) (Fin.ext heq))

private lemma slot_merge_five (h nJ : ℕ) :
    Assn.block h nJ * Assn.block (h + nJ) nJ * Assn.block (h + nJ + nJ) nJ *
      Assn.block (h + nJ + nJ + nJ) nJ * Assn.block (h + nJ + nJ + nJ + nJ) nJ =
    Assn.block h (5 * nJ) := by
  have h1 := Assn.block_add h nJ nJ
  have h2 := Assn.block_add h (nJ + nJ) nJ
  have h3 := Assn.block_add h (nJ + nJ + nJ) nJ
  have h4 := Assn.block_add h (nJ + nJ + nJ + nJ) nJ
  rw [show 5 * nJ = (nJ + nJ + nJ + nJ) + nJ by wr_omega, h4, h3, h2, h1]
  simp only [Nat.add_assoc]


private def stmtDrop : ℕ → Stmt → Stmt
  | 0, s => s
  | n + 1, .seq _ t => stmtDrop n t
  | _ + 1, s => s

private def stmtHead : Stmt → Stmt
  | .seq h _ => h
  | s => s

private def traceRimNames : List String :=
  ["f0Addr", "origAddr", "bqOutAddr", "nJ", "h", "lenW", "wPos", "ehHdr", "lenEH", "ehPos",
   "ecHdr", "lenEC", "ecPos", "degA", "e0A", "e1A", "n0A", "n1A", "ansPtr",
   "idx", "k", "eid", "u", "v", "du", "dv", "reHdr", "k0", "eid0", "cur", "ne", "nv",
   "prevE", "remEC", "step", "ea", "wOut", "i", "x", "ehOut", "j"]

private theorem se_heap_eq' {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs Hs' : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (hh : Hs.prod = Hs'.prod) (hse : SE w p names l c Hs' s Q) :
    SE w p names l c Hs s Q := by
  unfold SE at hse ⊢; rwa [hh]

private structure TraceRimSetupProps (a : TraceRimArg)
    (W_list E_Hk_list E_Ck_list C E_C : List ℕ) (s0 : ℕ) : Prop where
  hvl : a.vLists = [W_list]
  hel : a.eLists = [E_Hk_list, E_Ck_list]
  hW_nd : W_list.Nodup
  hW_fin : W_list.toFinset = a.A_mso.vSets 0
  hEHk_nd : E_Hk_list.Nodup
  hEHk_fin : E_Hk_list.toFinset = a.A_mso.eSets 0
  hECk_nd : E_Ck_list.Nodup
  hECk_fin : E_Ck_list.toFinset = a.A_mso.eSets 1
  hEC_fin : E_C.toFinset = (a.A_mso.eSets 1).image (rimQueryEdgeOrig a.S.graph a.S.sites a.V_F)
  hP : IsPermittedPair a.S.graph a.S.sites a.d (Finset.range (rimAugGraph a.S.graph a.S.sites).n)
    C E_C (a.A_mso.vSets 0) ((a.A_mso.eSets 0).image (rimQueryEdgeOrig a.S.graph a.S.sites a.V_F))
  hL4 : 4 ≤ C.length
  hC_lt : ∀ v ∈ C, v < a.S.graph.n
  hEHk_lt : ∀ k ∈ E_Hk_list, k < (survivingRimEdges a.S.graph a.S.sites a.V_F).length
  hECk_lt : ∀ k ∈ E_Ck_list, k < (survivingRimEdges a.S.graph a.S.sites a.V_F).length
  hlenEC_eq : E_Ck_list.length = C.length
  hC_le_nJ : C.length ≤ a.S.graph.n
  hW_le_nJ : W_list.length ≤ a.S.graph.n
  hEH_le_m0 : E_Hk_list.length ≤ (rimAugGraph a.S.graph a.S.sites).m
  hEC_lt_m0 : ∀ eid ∈ E_Ck_list.map (((survivingRimEdges a.S.graph a.S.sites a.V_F).map Fin.val).getD · 0),
    eid < (rimAugGraph a.S.graph a.S.sites).m ∧
    ((rimAugGraph a.S.graph a.S.sites).edges.getD eid (0, 0)).1 < a.S.graph.n ∧
    ((rimAugGraph a.S.graph a.S.sites).edges.getD eid (0, 0)).2 < a.S.graph.n
  hs0 : s0 < C.length
  hu0_eq : C[s0]'hs0 = ((rimAugGraph a.S.graph a.S.sites).edges.getD
    ((E_Ck_list.map (((survivingRimEdges a.S.graph a.S.sites a.V_F).map Fin.val).getD · 0)).getD 0 0) (0, 0)).1
  hrim_len : (traceCycleModel (buildSlotsModel (rimAugGraph a.S.graph a.S.sites) a.S.graph.n
    (E_Ck_list.map (((survivingRimEdges a.S.graph a.S.sites a.V_F).map Fin.val).getD · 0))
    (E_Ck_list.map (((survivingRimEdges a.S.graph a.S.sites a.V_F).map Fin.val).getD · 0)).length)
    (C[s0]'hs0) C.length).1.length = C.length
  hrimE_len : (traceCycleModel (buildSlotsModel (rimAugGraph a.S.graph a.S.sites) a.S.graph.n
    (E_Ck_list.map (((survivingRimEdges a.S.graph a.S.sites a.V_F).map Fin.val).getD · 0))
    (E_Ck_list.map (((survivingRimEdges a.S.graph a.S.sites a.V_F).map Fin.val).getD · 0)).length)
    (C[s0]'hs0) C.length).2.1.length = C.length
  hA_valid : (RimAnswer.mk
    (traceCycleModel (buildSlotsModel (rimAugGraph a.S.graph a.S.sites) a.S.graph.n
      (E_Ck_list.map (((survivingRimEdges a.S.graph a.S.sites a.V_F).map Fin.val).getD · 0))
      (E_Ck_list.map (((survivingRimEdges a.S.graph a.S.sites a.V_F).map Fin.val).getD · 0)).length)
      (C[s0]'hs0) C.length).1
    (traceCycleModel (buildSlotsModel (rimAugGraph a.S.graph a.S.sites) a.S.graph.n
      (E_Ck_list.map (((survivingRimEdges a.S.graph a.S.sites a.V_F).map Fin.val).getD · 0))
      (E_Ck_list.map (((survivingRimEdges a.S.graph a.S.sites a.V_F).map Fin.val).getD · 0)).length)
      (C[s0]'hs0) C.length).2.1
    W_list
    (E_Hk_list.map (((survivingRimEdges a.S.graph a.S.sites a.V_F).map Fin.val).getD · 0))).IsValid a.S.graph a.S.sites a.d
  htrace_inv : ∀ step, 1 ≤ step → step ≤ C.length →
    let stFin := buildSlotsModel (rimAugGraph a.S.graph a.S.sites) a.S.graph.n
      (E_Ck_list.map (((survivingRimEdges a.S.graph a.S.sites a.V_F).map Fin.val).getD · 0))
      (E_Ck_list.map (((survivingRimEdges a.S.graph a.S.sites a.V_F).map Fin.val).getD · 0)).length
    let r := traceCycleModel stFin (C[s0]'hs0) step
    r.1.length = step ∧ r.2.1.length = step ∧ (step < C.length → r.2.2.1 < a.S.graph.n)

private theorem traceRim_setup (a : TraceRimArg)
    (hS : a.S.IsValid)
    (hWit : Mso.IsWitnessLists a.A_mso a.vLists a.eLists)
    (hE0_lt : ∀ k ∈ a.A_mso.eSets 0, k < (survivingRimEdges a.S.graph a.S.sites a.V_F).length)
    (hE1_lt : ∀ k ∈ a.A_mso.eSets 1, k < (survivingRimEdges a.S.graph a.S.sites a.V_F).length)
    (hPerm : ∃ C E_C : List ℕ,
      E_C.toFinset = (a.A_mso.eSets 1).image (rimQueryEdgeOrig a.S.graph a.S.sites a.V_F) ∧
      IsPermittedPair a.S.graph a.S.sites a.d (Finset.range (rimAugGraph a.S.graph a.S.sites).n)
        C E_C (a.A_mso.vSets 0) ((a.A_mso.eSets 0).image (rimQueryEdgeOrig a.S.graph a.S.sites a.V_F))) :
    ∃ W_list E_Hk_list E_Ck_list C E_C s0, TraceRimSetupProps a W_list E_Hk_list E_Ck_list C E_C s0 := by
  wr_set J := a.S.graph
  wr_set Ω := a.S.sites
  wr_set F₀ := rimAugGraph J Ω
  wr_set surv := survivingRimEdges J Ω a.V_F
  obtain ⟨hvlen, helen, hv_wit, he_wit⟩ := hWit
  rcases hvl : a.vLists with _ | ⟨W_list, vl_tl⟩
  · simp [hvl] at hvlen
  · cases vl_tl with
    | cons _ _ => simp [hvl] at hvlen
    | nil =>
      rcases hel : a.eLists with _ | ⟨E_Hk_list, el_tl⟩
      · simp [hel] at helen
      · rcases el_tl with _ | ⟨E_Ck_list, el_tl2⟩
        · simp [hel] at helen
        · cases el_tl2 with
          | cons _ _ => simp [hel] at helen
          | nil =>
            have ⟨_, hW_nd, hW_fin⟩ := hv_wit ⟨0, by decide⟩
            have ⟨_, hEHk_nd, hEHk_fin⟩ := he_wit ⟨0, by decide⟩
            have ⟨_, hECk_nd, hECk_fin⟩ := he_wit ⟨1, by decide⟩
            simp only [hvl, hel, List.getElem_cons_zero, List.getElem_cons_succ] at hW_nd hW_fin hEHk_nd hEHk_fin hECk_nd hECk_fin
            obtain ⟨C, E_C, hEC_fin, hP⟩ := hPerm
            have hL4 : 4 ≤ C.length := hP.1.1
            have hC_lt : ∀ v ∈ C, v < J.n := hP.2.1
            wr_set origList := surv.map Fin.val
            have horig_len : origList.length = surv.length := List.length_map ..
            have hEHk_lt : ∀ k ∈ E_Hk_list, k < surv.length := fun k hk =>
              hE0_lt k (hEHk_fin ▸ List.mem_toFinset.mpr hk)
            have hECk_lt : ∀ k ∈ E_Ck_list, k < surv.length := fun k hk =>
              hE1_lt k (hECk_fin ▸ List.mem_toFinset.mpr hk)
            have horig_get : ∀ k (hk : k < surv.length),
                origList.getD k 0 = rimQueryEdgeOrig J Ω a.V_F k := fun k hk => by
              rw [List.getD_eq_getElem _ 0 (by rw [horig_len]; exact hk)]
              dsimp only [origList, rimQueryEdgeOrig]
              rw [List.getElem_map, dite_eq_left hk]
            wr_set E_H_orig := E_Hk_list.map (origList.getD · 0)
            wr_set origEdges := E_Ck_list.map (origList.getD · 0)
            have hEH_orig_nd : E_H_orig.Nodup := by
              rw [List.nodup_map_iff_inj_on hEHk_nd]
              intro k1 hk1 k2 hk2 heq
              rw [horig_get k1 (hEHk_lt k1 hk1), horig_get k2 (hEHk_lt k2 hk2)] at heq
              exact survivingRimEdges_inj (hEHk_lt k1 hk1) (hEHk_lt k2 hk2) heq
            have hEH_orig_fin : E_H_orig.toFinset = (a.A_mso.eSets 0).image (rimQueryEdgeOrig J Ω a.V_F) := by
              ext x; simp only [E_H_orig, List.mem_toFinset, List.mem_map, Finset.mem_image]
              constructor
              · rintro ⟨k, hk, rfl⟩
                exact ⟨k, hEHk_fin ▸ List.mem_toFinset.mpr hk, (horig_get k (hEHk_lt k hk)).symm⟩
              · rintro ⟨k, hk, rfl⟩
                have hk' : k ∈ E_Hk_list := List.mem_toFinset.mp (hEHk_fin.symm ▸ hk)
                exact ⟨k, hk', horig_get k (hEHk_lt k hk')⟩
            have horigE_nd : origEdges.Nodup := by
              rw [List.nodup_map_iff_inj_on hECk_nd]
              intro k1 hk1 k2 hk2 heq
              rw [horig_get k1 (hECk_lt k1 hk1), horig_get k2 (hECk_lt k2 hk2)] at heq
              exact survivingRimEdges_inj (hECk_lt k1 hk1) (hECk_lt k2 hk2) heq
            have horigE_fin : origEdges.toFinset = E_C.toFinset := by
              rw [hEC_fin]
              ext x; simp only [origEdges, List.mem_toFinset, List.mem_map, Finset.mem_image]
              constructor
              · rintro ⟨k, hk, rfl⟩
                exact ⟨k, hECk_fin ▸ List.mem_toFinset.mpr hk, (horig_get k (hECk_lt k hk)).symm⟩
              · rintro ⟨k, hk, rfl⟩
                have hk' : k ∈ E_Ck_list := List.mem_toFinset.mp (hECk_fin.symm ▸ hk)
                exact ⟨k, hk', horig_get k (hECk_lt k hk')⟩
            have hlenEC_eq : E_Ck_list.length = C.length := by
              have h1 : origEdges.length = E_C.length := by
                rw [← List.toFinset_card_of_nodup horigE_nd, horigE_fin, List.toFinset_card_of_nodup hP.1.2.2.2.2.1]
              have h2 : origEdges.length = E_Ck_list.length := List.length_map ..
              have h3 : E_C.length = C.length := hP.1.2.2.2.1
              wr_omega
            have hC_le_nJ : C.length ≤ J.n := by
              rw [← List.toFinset_card_of_nodup hP.1.2.1]
              exact (Finset.card_le_card (fun v hv => Finset.mem_range.mpr (hC_lt v (List.mem_toFinset.mp hv)))).trans
                (by simp)
            have hW_le_nJ : W_list.length ≤ J.n := by
              rw [← List.toFinset_card_of_nodup hW_nd, hW_fin]
              exact (Finset.card_le_card (fun v hv => Finset.mem_range.mpr (hP.2.2.2.1 v hv))).trans (by simp)
            have hEH_le_m0 : E_Hk_list.length ≤ F₀.m := by
              have h1 : E_H_orig.length = E_Hk_list.length := List.length_map ..
              rw [← h1, ← List.toFinset_card_of_nodup hEH_orig_nd, hEH_orig_fin]
              have hsub : (a.A_mso.eSets 0).image (rimQueryEdgeOrig J Ω a.V_F) ⊆ Finset.range F₀.m := by
                intro j hj
                obtain ⟨hjm, _, _⟩ := hP.2.2.2.2.2.2.1 j hj
                exact Finset.mem_range.mpr (by rw [rimAugGraph_m]; wr_omega)
              exact (Finset.card_le_card hsub).trans (by simp)
            have hEC_lt_m0 : ∀ eid ∈ origEdges, eid < F₀.m ∧ (F₀.edges.getD eid (0, 0)).1 < J.n ∧
                (F₀.edges.getD eid (0, 0)).2 < J.n := by
              intro eid heid
              have heid_EC : eid ∈ E_C := List.mem_toFinset.mp (horigE_fin ▸ List.mem_toFinset.mpr heid)
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp heid_EC
              have hiC : i < C.length := by have := hP.1.2.2.2.1; wr_omega
              obtain ⟨hmF, _, hJ⟩ := hP.1.2.2.2.2.2 ⟨i, hiC⟩
              have hget : E_C.getD i 0 = E_C[i]'hi := List.getD_eq_getElem _ 0 hi
              have hm' : E_C[i]'hi < F₀.m := hget ▸ hmF
              have he_eq : F₀.edges.getD (E_C[i]'hi) (0, 0) = F₀.edge ⟨E_C.getD i 0, hmF⟩ := by
                rw [List.getD_eq_getElem _ _ hm']
                change F₀.edge ⟨E_C[i]'hi, hm'⟩ = F₀.edge ⟨E_C.getD i 0, hmF⟩
                congr 1; exact Fin.ext hget.symm
              refine ⟨hm', ?_, ?_⟩
              · rw [he_eq]
                rcases hJ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
                · exact hC_lt _ (List.getElem_mem hiC)
                · exact hC_lt _ (List.getElem_mem (Nat.mod_lt _ (by wr_omega)))
              · rw [he_eq]
                rcases hJ with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]
                · exact hC_lt _ (List.getElem_mem (Nat.mod_lt _ (by wr_omega)))
                · exact hC_lt _ (List.getElem_mem hiC)
            have h0_lt : 0 < origEdges.length := by rw [List.length_map]; wr_omega
            have hu0_memC : (F₀.edges.getD (origEdges.getD 0 0) (0, 0)).1 ∈ C := by
              have he0 : origEdges.getD 0 0 ∈ origEdges := by
                rw [List.getD_eq_getElem _ 0 h0_lt]; exact List.getElem_mem h0_lt
              have he0_EC : origEdges.getD 0 0 ∈ E_C := List.mem_toFinset.mp (horigE_fin ▸ List.mem_toFinset.mpr he0)
              obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp he0_EC
              have hiC : i < C.length := by have := hP.1.2.2.2.1; wr_omega
              obtain ⟨hmF, _, hJ⟩ := hP.1.2.2.2.2.2 ⟨i, hiC⟩
              have hget : E_C.getD i 0 = origEdges.getD 0 0 := (List.getD_eq_getElem _ 0 hi).trans heq
              have he_eq : F₀.edges.getD (origEdges.getD 0 0) (0, 0) = F₀.edge ⟨E_C.getD i 0, hmF⟩ := by
                rw [← hget, List.getD_eq_getElem _ _ hmF]; rfl
              rw [he_eq]
              rcases hJ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
              · exact List.getElem_mem hiC
              · exact List.getElem_mem (Nat.mod_lt _ (by wr_omega))
            obtain ⟨s0, hs0, hu0_eq⟩ := List.mem_iff_getElem.mp hu0_memC
            wr_set stFin := buildSlotsModel F₀ J.n origEdges origEdges.length
            wr_set traceRes := traceCycleModel stFin (C[s0]'hs0) C.length
            obtain ⟨hrim_len, hrimE_len, htr_cyc, htr_fin, htr_rot⟩ :=
              cycleTrace_correct hP.1 hC_lt horigE_nd horigE_fin hs0
            have hA_valid : (RimAnswer.mk traceRes.1 traceRes.2.1 W_list E_H_orig).IsValid J Ω a.d := by
              refine ⟨hW_nd, hEH_orig_nd, ?_⟩
              have hP' := isPermittedPair_of_cycle_retrace hS hP htr_cyc htr_fin hrim_len htr_rot
              rwa [hW_fin, hEH_orig_fin]
            have htrace_inv : ∀ step, 1 ≤ step → step ≤ C.length →
                let r := traceCycleModel stFin (C[s0]'hs0) step
                r.1.length = step ∧ r.2.1.length = step ∧ (step < C.length → r.2.2.1 < J.n) := by
              intro step hs1 hsL
              have hlen_r : ∀ t, 1 ≤ t → t ≤ C.length →
                  (traceCycleModel stFin (C[s0]'hs0) t).1.length = t ∧
                  (traceCycleModel stFin (C[s0]'hs0) t).2.1.length = t := by
                intro t ht1 htL
                induction t with
                | zero => wr_omega
                | succ k ih =>
                  cases k with
                  | zero => simp [traceCycleModel]
                  | succ m =>
                    rw [traceCycleModel_succ stFin _ (by wr_omega)]
                    have := ih (by wr_omega) (by wr_omega)
                    simp [this.1, this.2]
              refine ⟨(hlen_r step hs1 hsL).1, (hlen_r step hs1 hsL).2, fun hlt => ?_⟩
              have hpref : ∀ t, 1 ≤ t → t < C.length →
                  (traceCycleModel stFin (C[s0]'hs0) (t + 1)).1 =
                    (traceCycleModel stFin (C[s0]'hs0) t).1 ++ [(traceCycleModel stFin (C[s0]'hs0) t).2.2.1] :=
                fun t ht1 _ => by rw [traceCycleModel_succ stFin _ ht1]
              have hsub : ∀ t₁ t₂, 1 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ C.length →
                  (traceCycleModel stFin (C[s0]'hs0) t₁).1 <+: (traceCycleModel stFin (C[s0]'hs0) t₂).1 := by
                intro t₁ t₂ h1 h12 h2L
                induction t₂ with
                | zero => wr_omega
                | succ k ih =>
                  by_cases heq : t₁ = k + 1
                  · subst heq; exact List.prefix_rfl
                  · rw [hpref k (by wr_omega) (by wr_omega)]
                    exact (ih (by wr_omega) (by wr_omega)).trans (List.prefix_append _ _)
              have hp1 := hsub (step + 1) C.length (by wr_omega) (by wr_omega) le_rfl
              have hmem : (traceCycleModel stFin (C[s0]'hs0) step).2.2.1 ∈ traceRes.1 := by
                apply hp1.subset
                rw [hpref step hs1 hlt]
                exact List.mem_append_right _ (List.mem_singleton_self _)
              have hmemC : (traceCycleModel stFin (C[s0]'hs0) step).2.2.1 ∈ C := by
                obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
                rw [← heq]
                rcases htr_rot with ⟨s', hr⟩ | ⟨s', hr⟩
                · rw [hr i (by rw [← hrim_len]; exact hi)]; exact List.getElem_mem _
                · rw [hr i (by rw [← hrim_len]; exact hi)]; exact List.getElem_mem _
              exact hC_lt _ hmemC
            exact ⟨W_list, E_Hk_list, E_Ck_list, C, E_C, s0,
              ⟨hvl, hel, hW_nd, hW_fin, hEHk_nd, hEHk_fin, hECk_nd, hECk_fin, hEC_fin, hP,
               hL4, hC_lt, hEHk_lt, hECk_lt, hlenEC_eq, hC_le_nJ, hW_le_nJ, hEH_le_m0,
               hEC_lt_m0, hs0, hu0_eq, hrim_len, hrimE_len, hA_valid, htrace_inv⟩⟩

private theorem traceRim_heap_split (h nJ L lenW0 lenEH0 tailRem r sp : ℕ)
    (hsp : sp = 5 * nJ + (4 + L + L + lenW0 + lenEH0) + tailRem) :
    let ansP := h + nJ + nJ + nJ + nJ + nJ
    let reH := ansP + 1 + L
    let wO := reH + 1 + L
    let ehO := wO + 1 + lenW0
    Assn.free h (sp + r) =
      Assn.list h (SlotTable.init nJ).deg *
      Assn.list (h + nJ) (SlotTable.init nJ).e0 *
      Assn.list (h + nJ + nJ) (SlotTable.init nJ).e1 *
      Assn.list (h + nJ + nJ + nJ) (SlotTable.init nJ).n0 *
      Assn.list (h + nJ + nJ + nJ + nJ) (SlotTable.init nJ).n1 *
      (ansP ↦ 0) * Assn.list (ansP + 1) (List.replicate L 0) *
      (reH ↦ 0) * Assn.list (reH + 1) (List.replicate L 0) *
      (wO ↦ 0) * Assn.list (wO + 1) (List.replicate lenW0 0) *
      (ehO ↦ 0) * Assn.list (ehO + 1) (List.replicate lenEH0 0) *
      Assn.free (ehO + 1 + lenEH0) tailRem *
      Assn.free (h + sp) r := by
  dsimp only
  wr_set ansP := h + nJ + nJ + nJ + nJ + nJ
  wr_set reH := ansP + 1 + L
  wr_set wO := reH + 1 + L
  wr_set ehO := wO + 1 + lenW0
  rw [free_split_eq (b := sp) (c := r) rfl,
      free_split_eq (a := h) (b := 5 * nJ) (c := (4 + L + L + lenW0 + lenEH0) + tailRem) (by wr_omega),
      show h + 5 * nJ = ansP by dsimp only [ansP]; wr_omega,
      free_split_eq (a := h) (b := nJ) (c := 4 * nJ) (by wr_omega),
      free_split_eq (a := h + nJ) (b := nJ) (c := 3 * nJ) (by wr_omega),
      free_split_eq (a := h + nJ + nJ) (b := nJ) (c := 2 * nJ) (by wr_omega),
      free_split_eq (a := h + nJ + nJ + nJ) (b := nJ) (c := nJ) (by wr_omega),
      free_split_eq (a := ansP) (b := 1) (c := L + (1 + (L + (1 + (lenW0 + (1 + (lenEH0 + tailRem))))))) (by wr_omega),
      free_split_eq (a := ansP + 1) (b := L) (c := 1 + (L + (1 + (lenW0 + (1 + (lenEH0 + tailRem)))))) rfl,
      free_split_eq (a := reH) (b := 1) (c := L + (1 + (lenW0 + (1 + (lenEH0 + tailRem))))) rfl,
      free_split_eq (a := reH + 1) (b := L) (c := 1 + (lenW0 + (1 + (lenEH0 + tailRem)))) rfl,
      free_split_eq (a := wO) (b := 1) (c := lenW0 + (1 + (lenEH0 + tailRem))) rfl,
      free_split_eq (a := wO + 1) (b := lenW0) (c := 1 + (lenEH0 + tailRem)) rfl,
      free_split_eq (a := ehO) (b := 1) (c := lenEH0 + tailRem) rfl,
      free_split_eq (a := ehO + 1) (b := lenEH0) (c := tailRem) rfl]
  simp only [Assn.free, SlotTable.init, List.replicate_one, Assn.list_singleton, mul_assoc]

private theorem traceRim_loop1 {w : ℕ} {P : Program} {Q : Outcome → Regs → Assn}
    {F₀ : Graph} {origList E_Ck_list : List ℕ}
    {f0Addr origAddr bqOutAddr nJ h lenW0 lenEH0 L ansP cTail : ℕ} {c : ℤ} {F : Assn} {rest : Stmt}
    (hL4 : 4 ≤ L)
    (hlenEC_eq : E_Ck_list.length = L)
    (hECk_lt : ∀ k ∈ E_Ck_list, k < origList.length)
    (hEC_lt_m0 : ∀ eid ∈ E_Ck_list.map (origList.getD · 0),
      eid < F₀.m ∧ (F₀.edges.getD eid (0, 0)).1 < nJ ∧ (F₀.edges.getD eid (0, 0)).2 < nJ)
    (hf0F : f0Addr + (2 + 2 * F₀.m) < 2 ^ w)
    (hw4 : 4 < 2 ^ w)
    (hc : (104 * L + 8 + cTail : ℕ) ≤ c)
    (hcont : ∀ (kv eidv uv vv duv dvv : ℕ) (c' : ℤ),
      (cTail : ℤ) ≤ c' →
      let origEdges := E_Ck_list.map (origList.getD · 0)
      let stFin := buildSlotsModel F₀ nJ origEdges origEdges.length
      SE w P traceRimNames
        [f0Addr, origAddr, bqOutAddr, nJ, h, lenW0, bqOutAddr + 2,
         bqOutAddr + 2 + lenW0, lenEH0, bqOutAddr + 2 + lenW0 + 2,
         bqOutAddr + 2 + lenW0 + 2 + lenEH0, L, bqOutAddr + 2 + lenW0 + 2 + lenEH0 + 1,
         h, h + nJ, h + nJ + nJ, h + nJ + nJ + nJ, h + nJ + nJ + nJ + nJ, ansP,
         L, kv, eidv, uv, vv, duv, dvv,
         0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
        c'
        [Assn.list (f0Addr + 2) (edgeCells F₀.edges),
         Assn.list origAddr origList,
         Assn.list (bqOutAddr + 2 + lenW0 + 2 + lenEH0 + 1) E_Ck_list,
         Assn.list h stFin.deg, Assn.list (h + nJ) stFin.e0, Assn.list (h + nJ + nJ) stFin.e1,
         Assn.list (h + nJ + nJ + nJ) stFin.n0, Assn.list (h + nJ + nJ + nJ + nJ) stFin.n1,
         packAssn F]
        rest Q) :
    SE w P traceRimNames
      [f0Addr, origAddr, bqOutAddr, nJ, h, lenW0, bqOutAddr + 2,
       bqOutAddr + 2 + lenW0, lenEH0, bqOutAddr + 2 + lenW0 + 2,
       bqOutAddr + 2 + lenW0 + 2 + lenEH0, L, bqOutAddr + 2 + lenW0 + 2 + lenEH0 + 1,
       h, h + nJ, h + nJ + nJ, h + nJ + nJ + nJ, h + nJ + nJ + nJ + nJ, ansP,
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      c
      [Assn.list (f0Addr + 2) (edgeCells F₀.edges),
       Assn.list origAddr origList,
       Assn.list (bqOutAddr + 2 + lenW0 + 2 + lenEH0 + 1) E_Ck_list,
       Assn.list h (SlotTable.init nJ).deg, Assn.list (h + nJ) (SlotTable.init nJ).e0,
       Assn.list (h + nJ + nJ) (SlotTable.init nJ).e1,
       Assn.list (h + nJ + nJ + nJ) (SlotTable.init nJ).n0,
       Assn.list (h + nJ + nJ + nJ + nJ) (SlotTable.init nJ).n1,
       packAssn F]
      (.seq (stmtHead (stmtDrop 14 traceRimAnswer)) rest) Q := by
  dsimp only [stmtHead, stmtDrop, traceRimAnswer]
  wr_set origEdges := E_Ck_list.map (origList.getD · 0)
  have hF0m_def : F₀.edges.length = F₀.m := rfl
  have htot_ec0 : (edgeCells F₀.edges).length = 2 * F₀.m := by rw [length_edgeCells, hF0m_def]; wr_omega
  sep_for (fun idx (tmp : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let st := buildSlotsModel F₀ nJ origEdges idx
    (⟨[f0Addr, origAddr, bqOutAddr, nJ, h, lenW0, bqOutAddr + 2,
       bqOutAddr + 2 + lenW0, lenEH0, bqOutAddr + 2 + lenW0 + 2,
       bqOutAddr + 2 + lenW0 + 2 + lenEH0, L, bqOutAddr + 2 + lenW0 + 2 + lenEH0 + 1,
       h, h + nJ, h + nJ + nJ, h + nJ + nJ + nJ, h + nJ + nJ + nJ + nJ, ansP,
       idx, tmp.1, tmp.2.1, tmp.2.2.1, tmp.2.2.2.1, tmp.2.2.2.2.1, tmp.2.2.2.2.2,
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      idx ≤ L,
      95 * (L - idx) + cTail,
      [Assn.list (f0Addr + 2) (edgeCells F₀.edges),
       Assn.list origAddr origList,
       Assn.list (bqOutAddr + 2 + lenW0 + 2 + lenEH0 + 1) E_Ck_list,
       Assn.list h st.deg, Assn.list (h + nJ) st.e0, Assn.list (h + nJ + nJ) st.e1,
       Assn.list (h + nJ + nJ + nJ) st.n0, Assn.list (h + nJ + nJ + nJ + nJ) st.n1,
       packAssn F]⟩ : SInv))
    with ⟨kv, eidv, uv, vv, duv, dvv⟩
  · wr_set st := buildSlotsModel F₀ nJ origEdges idx
    have hst_len := buildSlotsModel_len F₀ nJ origEdges idx
    have hst_deg_l : st.deg.length = nJ := hst_len.1
    have hst_e0_l : st.e0.length = nJ := hst_len.2.1
    have hst_e1_l : st.e1.length = nJ := hst_len.2.2.1
    have hst_n0_l : st.n0.length = nJ := hst_len.2.2.2.1
    have hst_n1_l : st.n1.length = nJ := hst_len.2.2.2.2
    have hidx_ec : idx < E_Ck_list.length := by wr_omega
    have hidx_oe : idx < origEdges.length := by rw [List.length_map]; exact hidx_ec
    wr_set k_i := E_Ck_list[idx]'hidx_ec
    have hk_lt : k_i < origList.length := hECk_lt k_i (List.getElem_mem hidx_ec)
    wr_set eid_i := origEdges.getD idx 0
    have heid_eq : origList[k_i]'hk_lt = eid_i := by
      conv_rhs =>
        dsimp only [eid_i, origEdges]
        rw [List.getD_eq_getElem _ 0 hidx_oe, List.getElem_map, List.getD_eq_getElem _ 0 hk_lt]
    have heid_mem : eid_i ∈ origEdges := by
      dsimp only [eid_i]
      rw [List.getD_eq_getElem _ 0 hidx_oe]; exact List.getElem_mem hidx_oe
    obtain ⟨heid_m, hu_lt, hv_lt⟩ := hEC_lt_m0 eid_i heid_mem
    wr_set e_i := F₀.edges.getD eid_i (0, 0)
    have hu_deg : e_i.1 < st.deg.length := by wr_omega
    have hu_e0 : e_i.1 < st.e0.length := by wr_omega
    have hu_e1 : e_i.1 < st.e1.length := by wr_omega
    have hu_n0 : e_i.1 < st.n0.length := by wr_omega
    have hu_n1 : e_i.1 < st.n1.length := by wr_omega
    have hv_deg : e_i.2 < st.deg.length := by wr_omega
    have hv_e0 : e_i.2 < st.e0.length := by wr_omega
    have hv_e1 : e_i.2 < st.e1.length := by wr_omega
    have hv_n0 : e_i.2 < st.n0.length := by wr_omega
    have hv_n1 : e_i.2 < st.n1.length := by wr_omega
    have he_i_eq : e_i = F₀.edges[eid_i]'heid_m := List.getD_eq_getElem _ _ heid_m
    have hu_ec : (edgeCells F₀.edges)[eid_i + eid_i]'(by rw [htot_ec0]; wr_omega) = e_i.1 := by
      rw [edgeCells_getElem_even' F₀.edges heid_m, ← he_i_eq]
    have hv_ec : (edgeCells F₀.edges)[eid_i + eid_i + 1]'(by rw [htot_ec0]; wr_omega) = e_i.2 := by
      rw [edgeCells_getElem_odd' F₀.edges heid_m, ← he_i_eq]
    sep_step; sep_step
    have heid_reg : eid = eid_i := by rw [heid, heid_eq]
    subst heid_reg
    sep_step; sep_step
    have hu_reg : u = e_i.1 := by rw [hu, hu_ec]
    have hv_reg : v = e_i.2 := by rw [hv, hv_ec]
    subst hu_reg; subst hv_reg
    sep_step
    have hdu_get : du = st.deg.getD e_i.1 0 := by rw [hdu, ← List.getD_eq_getElem _ 0 (by wr_omega)]
    wr_set st1 := st.addHalf e_i.1 e_i.2 eid_i
    have hst1_len := slotTable_addHalf_len st e_i.1 e_i.2 eid_i nJ
      hst_len.1 hst_len.2.1 hst_len.2.2.1 hst_len.2.2.2.1 hst_len.2.2.2.2
    sep_step
    · have hst1_eq : st1 = SlotTable.mk (st.deg.set e_i.1 2) st.e0 (st.e1.set e_i.1 eid_i)
          st.n0 (st.n1.set e_i.1 e_i.2) := by
        unfold st1 SlotTable.addHalf; rw [ite_eq_left (by rw [← hdu_get]; exact hcond)]
      sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
      have hdv_get : dv = st1.deg.getD e_i.2 0 := by
        rw [hdv, hst1_eq, ← List.getD_eq_getElem _ 0 (by simp; wr_omega)]
      sep_step
      · have hst2_eq : buildSlotsModel F₀ nJ origEdges (idx + 1) =
            SlotTable.mk (st1.deg.set e_i.2 2) st1.e0 (st1.e1.set e_i.2 eid_i)
              st1.n0 (st1.n1.set e_i.2 e_i.1) := by
          change st1.addHalf e_i.2 e_i.1 eid_i = _
          unfold SlotTable.addHalf; rw [ite_eq_left (by rw [← hdv_get]; exact hcond_1)]
        sep_step; sep_step; sep_step; sep_step; sep_step
        rw [hst2_eq, hst1_eq]; sep_run
      · have hst2_eq : buildSlotsModel F₀ nJ origEdges (idx + 1) =
            SlotTable.mk (st1.deg.set e_i.2 1) (st1.e0.set e_i.2 eid_i) st1.e1
              (st1.n0.set e_i.2 e_i.1) st1.n1 := by
          change st1.addHalf e_i.2 e_i.1 eid_i = _
          unfold SlotTable.addHalf; rw [ite_eq_right (by rw [← hdv_get]; wr_omega)]
        sep_step; sep_step; sep_step; sep_step; sep_step
        rw [hst2_eq, hst1_eq]; sep_run
    · have hst1_eq : st1 = SlotTable.mk (st.deg.set e_i.1 1) (st.e0.set e_i.1 eid_i) st.e1
          (st.n0.set e_i.1 e_i.2) st.n1 := by
        unfold st1 SlotTable.addHalf; rw [ite_eq_right (by rw [← hdu_get]; wr_omega)]
      sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
      have hdv_get : dv = st1.deg.getD e_i.2 0 := by
        rw [hdv, hst1_eq, ← List.getD_eq_getElem _ 0 (by simp; wr_omega)]
      sep_step
      · have hst2_eq : buildSlotsModel F₀ nJ origEdges (idx + 1) =
            SlotTable.mk (st1.deg.set e_i.2 2) st1.e0 (st1.e1.set e_i.2 eid_i)
              st1.n0 (st1.n1.set e_i.2 e_i.1) := by
          change st1.addHalf e_i.2 e_i.1 eid_i = _
          unfold SlotTable.addHalf; rw [ite_eq_left (by rw [← hdv_get]; exact hcond_1)]
        sep_step; sep_step; sep_step; sep_step; sep_step
        rw [hst2_eq, hst1_eq]; sep_run
      · have hst2_eq : buildSlotsModel F₀ nJ origEdges (idx + 1) =
            SlotTable.mk (st1.deg.set e_i.2 1) (st1.e0.set e_i.2 eid_i) st1.e1
              (st1.n0.set e_i.2 e_i.1) st1.n1 := by
          change st1.addHalf e_i.2 e_i.1 eid_i = _
          unfold SlotTable.addHalf; rw [ite_eq_right (by rw [← hdv_get]; wr_omega)]
        sep_step; sep_step; sep_step; sep_step; sep_step
        rw [hst2_eq, hst1_eq]; sep_run
  · have hL_oe : L = origEdges.length := by rw [List.length_map, hlenEC_eq]
    rw [show buildSlotsModel F₀ nJ origEdges L = buildSlotsModel F₀ nJ origEdges origEdges.length by rw [hL_oe]]
    exact hcont kv eidv uv vv duv dvv _ (by wr_omega)

private theorem traceRim_loop2 {w : ℕ} {P : Program} {Q : Outcome → Regs → Assn}
    {stFin : SlotTable}
    {f0Addr origAddr bqOutAddr nJ h lenW0 lenEH0 L ansP reH kv eidv uv vv duv dvv k0v eid0v u0 cTail : ℕ}
    {c : ℤ} {F : Assn} {rest : Stmt}
    (hL4 : 4 ≤ L)
    (hstF_e0 : stFin.e0.length = nJ)
    (hstF_e1 : stFin.e1.length = nJ)
    (hstF_n0 : stFin.n0.length = nJ)
    (hstF_n1 : stFin.n1.length = nJ)
    (htrace_inv : ∀ step, 1 ≤ step → step ≤ L →
      let r := traceCycleModel stFin u0 step
      r.1.length = step ∧ r.2.1.length = step ∧ (step < L → r.2.2.1 < nJ))
    (hc : (54 * (L - 1) + 8 + cTail : ℕ) ≤ c)
    (hcont : ∀ (eav : ℕ) (c' : ℤ),
      (cTail : ℤ) ≤ c' →
      let traceRes := traceCycleModel stFin u0 L
      SE w P traceRimNames
        [f0Addr, origAddr, bqOutAddr, nJ, h, lenW0, bqOutAddr + 2,
         bqOutAddr + 2 + lenW0, lenEH0, bqOutAddr + 2 + lenW0 + 2,
         bqOutAddr + 2 + lenW0 + 2 + lenEH0, L, bqOutAddr + 2 + lenW0 + 2 + lenEH0 + 1,
         h, h + nJ, h + nJ + nJ, h + nJ + nJ + nJ, h + nJ + nJ + nJ + nJ, ansP,
         L, kv, eidv, uv, vv, duv, dvv, reH, k0v, eid0v,
         traceRes.2.2.1, traceRes.2.2.2, traceRes.2.2.1, traceRes.2.2.2, L - 1, L - 1, eav,
         0, 0, 0, 0, 0]
        c'
        [Assn.list (h + nJ) stFin.e0, Assn.list (h + nJ + nJ) stFin.e1,
         Assn.list (h + nJ + nJ + nJ) stFin.n0, Assn.list (h + nJ + nJ + nJ + nJ) stFin.n1,
         Assn.list (ansP + 1) traceRes.1, Assn.list (reH + 1) traceRes.2.1,
         packAssn F]
        rest Q) :
    SE w P traceRimNames
      [f0Addr, origAddr, bqOutAddr, nJ, h, lenW0, bqOutAddr + 2,
       bqOutAddr + 2 + lenW0, lenEH0, bqOutAddr + 2 + lenW0 + 2,
       bqOutAddr + 2 + lenW0 + 2 + lenEH0, L, bqOutAddr + 2 + lenW0 + 2 + lenEH0 + 1,
       h, h + nJ, h + nJ + nJ, h + nJ + nJ + nJ, h + nJ + nJ + nJ + nJ, ansP,
       L, kv, eidv, uv, vv, duv, dvv, reH, k0v, eid0v,
       stFin.n0.getD u0 0, stFin.e0.getD u0 0, stFin.n0.getD u0 0, stFin.e0.getD u0 0, L - 1, 0, 0,
       0, 0, 0, 0, 0]
      c
      [Assn.list (h + nJ) stFin.e0, Assn.list (h + nJ + nJ) stFin.e1,
       Assn.list (h + nJ + nJ + nJ) stFin.n0, Assn.list (h + nJ + nJ + nJ + nJ) stFin.n1,
       Assn.list (ansP + 1) ([u0] ++ List.replicate (L - 1) 0),
       Assn.list (reH + 1) ([stFin.e0.getD u0 0] ++ List.replicate (L - 1) 0),
       packAssn F]
      (.seq (stmtHead (stmtDrop 28 traceRimAnswer)) rest) Q := by
  dsimp only [stmtHead, stmtDrop, traceRimAnswer]
  sep_for (fun step (eav : ℕ) =>
    let r := traceCycleModel stFin u0 (step + 1)
    (⟨[f0Addr, origAddr, bqOutAddr, nJ, h, lenW0, bqOutAddr + 2,
       bqOutAddr + 2 + lenW0, lenEH0, bqOutAddr + 2 + lenW0 + 2,
       bqOutAddr + 2 + lenW0 + 2 + lenEH0, L, bqOutAddr + 2 + lenW0 + 2 + lenEH0 + 1,
       h, h + nJ, h + nJ + nJ, h + nJ + nJ + nJ, h + nJ + nJ + nJ + nJ, ansP,
       L, kv, eidv, uv, vv, duv, dvv, reH, k0v, eid0v,
       r.2.2.1, r.2.2.2, r.2.2.1, r.2.2.2, L - 1, step, eav, 0, 0, 0, 0, 0],
      step ≤ L - 1,
      45 * (L - 1 - step) + cTail,
      [Assn.list (h + nJ) stFin.e0, Assn.list (h + nJ + nJ) stFin.e1,
       Assn.list (h + nJ + nJ + nJ) stFin.n0, Assn.list (h + nJ + nJ + nJ + nJ) stFin.n1,
       Assn.list (ansP + 1) (r.1 ++ List.replicate (L - 1 - step) 0),
       Assn.list (reH + 1) (r.2.1 ++ List.replicate (L - 1 - step) 0),
       packAssn F]⟩ : SInv))
    with eav
  · wr_set r := traceCycleModel stFin u0 (step + 1)
    have ⟨hr1_len, hr2_len, hcur_lt⟩ := htrace_inv (step + 1) (by wr_omega) (by wr_omega)
    have hr1_len' : r.1.length = step + 1 := hr1_len
    have hr2_len' : r.2.1.length = step + 1 := hr2_len
    have hr1_pad : (r.1 ++ List.replicate (L - 1 - step) 0).length = L := by
      rw [List.length_append, List.length_replicate, hr1_len']; wr_omega
    have hr2_pad : (r.2.1 ++ List.replicate (L - 1 - step) 0).length = L := by
      rw [List.length_append, List.length_replicate, hr2_len']; wr_omega
    have hcur_ltJ : r.2.2.1 < nJ := hcur_lt (by wr_omega)
    sep_step; sep_step
    have hea_get : ea = stFin.e0.getD r.2.2.1 0 := by
      rw [hea, ← List.getD_eq_getElem _ 0 (by wr_omega)]
    sep_step
    · have hstep_eq : traceCycleModel stFin u0 (step + 1 + 1) =
          (r.1 ++ [r.2.2.1], r.2.1 ++ [stFin.e1.getD r.2.2.1 0],
           stFin.n1.getD r.2.2.1 0, stFin.e1.getD r.2.2.1 0) := by
        rw [traceCycleModel_succ stFin _ (by wr_omega)]
        unfold traceStep
        rw [ite_eq_left (by rw [← hea_get]; exact hcond)]
      sep_step; sep_step; sep_step
      have hne_g : ne = stFin.e1.getD r.2.2.1 0 := by rw [hne, ← List.getD_eq_getElem _ 0 (by wr_omega)]
      have hnv_g : nv = stFin.n1.getD r.2.2.1 0 := by rw [hnv, ← List.getD_eq_getElem _ 0 (by wr_omega)]
      subst hne_g; subst hnv_g
      sep_step; sep_step
      rw [list_set_pad_one_at' hr1_len' (by wr_omega),
          list_set_pad_one_at' hr2_len' (by wr_omega),
          show L - 1 - step - 1 = L - 1 - (step + 1) by wr_omega,
          hstep_eq]
      sep_step
    · have hstep_eq : traceCycleModel stFin u0 (step + 1 + 1) =
          (r.1 ++ [r.2.2.1], r.2.1 ++ [stFin.e0.getD r.2.2.1 0],
           stFin.n0.getD r.2.2.1 0, stFin.e0.getD r.2.2.1 0) := by
        rw [traceCycleModel_succ stFin _ (by wr_omega)]
        unfold traceStep
        rw [ite_eq_right (by rw [← hea_get]; exact hcond)]
      sep_step; sep_step; sep_step
      have hnv_g : nv = stFin.n0.getD r.2.2.1 0 := by rw [hnv, ← List.getD_eq_getElem _ 0 (by wr_omega)]
      subst hnv_g; subst hea_get
      sep_step; sep_step
      rw [list_set_pad_one_at' hr1_len' (by wr_omega),
          list_set_pad_one_at' hr2_len' (by wr_omega),
          show L - 1 - step - 1 = L - 1 - (step + 1) by wr_omega,
          hstep_eq]
      sep_step
  · rw [show L - 1 + 1 = L by wr_omega, Nat.sub_self, List.replicate_zero, List.append_nil, List.append_nil]
    exact hcont eav _ (by wr_omega)

private theorem traceRim_loop3 {w : ℕ} {P : Program} {Q : Outcome → Regs → Assn}
    {W_list : List ℕ}
    {f0Addr origAddr bqOutAddr nJ h lenEH0 L ansP reH wO kv eidv uv vv duv dvv k0v eid0v tr1 tr2 eav cTail : ℕ}
    {c : ℤ} {F : Assn} {rest : Stmt}
    (hwO_fit : wO + 1 + W_list.length < 2 ^ w)
    (hc : (29 * W_list.length + 8 + cTail : ℕ) ≤ c)
    (hcont : ∀ (xv : ℕ) (c' : ℤ),
      (cTail : ℤ) ≤ c' →
      SE w P traceRimNames
        [f0Addr, origAddr, bqOutAddr, nJ, h, W_list.length, bqOutAddr + 2,
         bqOutAddr + 2 + W_list.length, lenEH0, bqOutAddr + 2 + W_list.length + 2,
         bqOutAddr + 2 + W_list.length + 2 + lenEH0, L, bqOutAddr + 2 + W_list.length + 2 + lenEH0 + 1,
         h, h + nJ, h + nJ + nJ, h + nJ + nJ + nJ, h + nJ + nJ + nJ + nJ, ansP,
         L, kv, eidv, uv, vv, duv, dvv, reH, k0v, eid0v,
         tr1, tr2, tr1, tr2, L - 1, L - 1, eav,
         wO, W_list.length, xv, 0, 0]
        c'
        [Assn.list (bqOutAddr + 2) W_list, Assn.list (wO + 1) W_list, packAssn F]
        rest Q) :
    SE w P traceRimNames
      [f0Addr, origAddr, bqOutAddr, nJ, h, W_list.length, bqOutAddr + 2,
       bqOutAddr + 2 + W_list.length, lenEH0, bqOutAddr + 2 + W_list.length + 2,
       bqOutAddr + 2 + W_list.length + 2 + lenEH0, L, bqOutAddr + 2 + W_list.length + 2 + lenEH0 + 1,
       h, h + nJ, h + nJ + nJ, h + nJ + nJ + nJ, h + nJ + nJ + nJ + nJ, ansP,
       L, kv, eidv, uv, vv, duv, dvv, reH, k0v, eid0v,
       tr1, tr2, tr1, tr2, L - 1, L - 1, eav,
       wO, 0, 0, 0, 0]
      c
      [Assn.list (bqOutAddr + 2) W_list, Assn.list (wO + 1) (List.replicate W_list.length 0), packAssn F]
      (.seq (stmtHead (stmtDrop 31 traceRimAnswer)) rest) Q := by
  dsimp only [stmtHead, stmtDrop, traceRimAnswer]
  rw [show List.replicate W_list.length 0 = W_list.take 0 ++ List.replicate (W_list.length - 0) 0 by simp]
  sep_for (fun i (xv : ℕ) =>
    (⟨[f0Addr, origAddr, bqOutAddr, nJ, h, W_list.length, bqOutAddr + 2,
       bqOutAddr + 2 + W_list.length, lenEH0, bqOutAddr + 2 + W_list.length + 2,
       bqOutAddr + 2 + W_list.length + 2 + lenEH0, L, bqOutAddr + 2 + W_list.length + 2 + lenEH0 + 1,
       h, h + nJ, h + nJ + nJ, h + nJ + nJ + nJ, h + nJ + nJ + nJ + nJ, ansP,
       L, kv, eidv, uv, vv, duv, dvv, reH, k0v, eid0v,
       tr1, tr2, tr1, tr2, L - 1, L - 1, eav,
       wO, i, xv, 0, 0],
      i ≤ W_list.length,
      20 * (W_list.length - i) + cTail,
      [Assn.list (bqOutAddr + 2) W_list,
       Assn.list (wO + 1) (W_list.take i ++ List.replicate (W_list.length - i) 0),
       packAssn F]⟩ : SInv))
    with xv
  · have htake_len : (W_list.take i).length = i := List.length_take_of_le (by wr_omega)
    have hw_pad : (W_list.take i ++ List.replicate (W_list.length - i) 0).length = W_list.length := by
      simp [htake_len]; wr_omega
    sep_step; sep_step
    rw [list_set_pad_one_at' htake_len (by wr_omega), ← List.take_succ_eq_append_getElem hhi,
        show W_list.length - i - 1 = W_list.length - (i + 1) by wr_omega]
  · rw [List.take_length, Nat.sub_self, List.replicate_zero, List.append_nil]
    exact hcont xv _ (by wr_omega)

private theorem traceRim_loop4 {w : ℕ} {P : Program} {Q : Outcome → Regs → Assn}
    {E_Hk_list origList : List ℕ}
    {f0Addr origAddr bqOutAddr nJ h lenW0 L ansP reH wO ehO kv eidv uv vv duv dvv k0v eid0v tr1 tr2 eav xv cTail : ℕ}
    {c : ℤ} {F : Assn} {rest : Stmt}
    (hEHk_lt : ∀ k ∈ E_Hk_list, k < origList.length)
    (hehO_fit : ehO + 1 + E_Hk_list.length < 2 ^ w)
    (hc : (34 * E_Hk_list.length + 8 + cTail : ℕ) ≤ c)
    (hcont : ∀ (kv4 eidv4 : ℕ) (c' : ℤ),
      (cTail : ℤ) ≤ c' →
      SE w P traceRimNames
        [f0Addr, origAddr, bqOutAddr, nJ, h, lenW0, bqOutAddr + 2,
         bqOutAddr + 2 + lenW0, E_Hk_list.length, bqOutAddr + 2 + lenW0 + 2,
         bqOutAddr + 2 + lenW0 + 2 + E_Hk_list.length, L, bqOutAddr + 2 + lenW0 + 2 + E_Hk_list.length + 1,
         h, h + nJ, h + nJ + nJ, h + nJ + nJ + nJ, h + nJ + nJ + nJ + nJ, ansP,
         L, kv4, eidv4, uv, vv, duv, dvv, reH, k0v, eid0v,
         tr1, tr2, tr1, tr2, L - 1, L - 1, eav,
         wO, lenW0, xv, ehO, E_Hk_list.length]
        c'
        [Assn.list (bqOutAddr + 2 + lenW0 + 2) E_Hk_list,
         Assn.list origAddr origList,
         Assn.list (ehO + 1) (E_Hk_list.map (origList.getD · 0)),
         packAssn F]
        rest Q) :
    SE w P traceRimNames
      [f0Addr, origAddr, bqOutAddr, nJ, h, lenW0, bqOutAddr + 2,
       bqOutAddr + 2 + lenW0, E_Hk_list.length, bqOutAddr + 2 + lenW0 + 2,
       bqOutAddr + 2 + lenW0 + 2 + E_Hk_list.length, L, bqOutAddr + 2 + lenW0 + 2 + E_Hk_list.length + 1,
       h, h + nJ, h + nJ + nJ, h + nJ + nJ + nJ, h + nJ + nJ + nJ + nJ, ansP,
       L, kv, eidv, uv, vv, duv, dvv, reH, k0v, eid0v,
       tr1, tr2, tr1, tr2, L - 1, L - 1, eav,
       wO, lenW0, xv, ehO, 0]
      c
      [Assn.list (bqOutAddr + 2 + lenW0 + 2) E_Hk_list,
       Assn.list origAddr origList,
       Assn.list (ehO + 1) (List.replicate E_Hk_list.length 0),
       packAssn F]
      (.seq (stmtHead (stmtDrop 34 traceRimAnswer)) rest) Q := by
  dsimp only [stmtHead, stmtDrop, traceRimAnswer]
  wr_set E_H_orig := E_Hk_list.map (origList.getD · 0)
  rw [show List.replicate E_Hk_list.length 0 = E_H_orig.take 0 ++ List.replicate (E_Hk_list.length - 0) 0 by simp]
  sep_for (fun j (tmp4 : ℕ × ℕ) =>
    (⟨[f0Addr, origAddr, bqOutAddr, nJ, h, lenW0, bqOutAddr + 2,
       bqOutAddr + 2 + lenW0, E_Hk_list.length, bqOutAddr + 2 + lenW0 + 2,
       bqOutAddr + 2 + lenW0 + 2 + E_Hk_list.length, L, bqOutAddr + 2 + lenW0 + 2 + E_Hk_list.length + 1,
       h, h + nJ, h + nJ + nJ, h + nJ + nJ + nJ, h + nJ + nJ + nJ + nJ, ansP,
       L, tmp4.1, tmp4.2, uv, vv, duv, dvv, reH, k0v, eid0v,
       tr1, tr2, tr1, tr2, L - 1, L - 1, eav,
       wO, lenW0, xv, ehO, j],
      j ≤ E_Hk_list.length,
      25 * (E_Hk_list.length - j) + cTail,
      [Assn.list (bqOutAddr + 2 + lenW0 + 2) E_Hk_list,
       Assn.list origAddr origList,
       Assn.list (ehO + 1) (E_H_orig.take j ++ List.replicate (E_Hk_list.length - j) 0),
       packAssn F]⟩ : SInv))
    with ⟨kv4, eidv4⟩
  · have htake_len : (E_H_orig.take j).length = j := by
      rw [List.length_take_of_le (by simp [E_H_orig]; wr_omega)]
    have heh_pad : (E_H_orig.take j ++ List.replicate (E_Hk_list.length - j) 0).length = E_Hk_list.length := by
      simp [htake_len]; wr_omega
    have hkj_lt : E_Hk_list[j]'hhi < origList.length := hEHk_lt _ (List.getElem_mem hhi)
    have heid_j : origList[E_Hk_list[j]'hhi]'hkj_lt = E_H_orig[j]'(by simp [E_H_orig]; exact hhi) := by
      simp only [E_H_orig, List.getElem_map]
      rw [List.getD_eq_getElem _ 0 hkj_lt]
    sep_step; sep_step; sep_step
    rw [heid, heid_j, list_set_pad_one_at' htake_len (by wr_omega),
        ← List.take_succ_eq_append_getElem (by simp [E_H_orig]; exact hhi),
        show E_Hk_list.length - j - 1 = E_Hk_list.length - (j + 1) by wr_omega]
  · rw [List.take_of_length_le (by simp [E_H_orig]), Nat.sub_self, List.replicate_zero, List.append_nil]
    exact hcont kv4 eidv4 _ (by wr_omega)

private theorem se_heap_le' {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs Hs' : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (hh : Hs.prod ≤ Hs'.prod) (hse : SE w p names l c Hs' s Q) :
    SE w p names l c Hs s Q := by
  unfold SE at hse ⊢
  exact hse.mono_pre fun _ => Assn.mul_le_mul_of_le le_rfl hh

private theorem perm_init_hdr {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 : Assn} :
    a1 * a2 * a3 * (a4 * (a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12 *
      (a13 * a14 * a15 * a16 * a17 * a18 * a19 * a20 * a21 * a22 * a23 * a24 * a25 * a26 * a27))) =
    a6 * (a9 * (a11 * ((a3 * a4 * a12 * a13 * a14 * a15 * a16 * a17) *
      ((a1 * a2 * a5 * a8 * a26 * a27) * (a7 * a10) *
        ((a18 * a19 * a20 * a21) * (a22 * a23 * a24 * a25)))))) := by
  ac_rfl

private theorem perm_hdr_l1 {a3 a4 a6 a9 a11 a12 a13 a14 a15 a16 a17 R : Assn} :
    a6 * (a9 * (a11 * (((a3 * a4 * a12 * a13 * a14 * a15 * a16 * a17) * R) * 1))) =
    a3 * (a4 * (a12 * (a13 * (a14 * (a15 * (a16 * (a17 * (((a6 * a9 * a11) * R) * 1)))))))) := by
  ac_rfl

private theorem perm_l1_s0 {a3 a4 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 R1 R2 R3 R4 : Assn} :
    a3 * (a4 * (a12 * (a13 * (a14 * (a15 * (a16 * (a17 * ((R1 * (R2 * R3 * ((a18 * a19 * a20 * a21) * R4))) * 1)))))))) =
    a3 * (a4 * (a12 * (a14 * (a16 * (a18 * (a19 * (a20 * (a21 * ((R1 * R2 * R3 * a13 * a15 * a17 * R4) * 1))))))))) := by
  ac_rfl

private theorem perm_s0_l2 {a3 a4 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 R1 R2 : Assn} :
    a3 * (a4 * (a12 * (a14 * (a16 * (a18 * (a19 * (a20 * (a21 * ((R1 * a13 * a15 * a17 * R2) * 1))))))))) =
    a14 * (a15 * (a16 * (a17 * (a19 * (a21 * ((R1 * a3 * a4 * a12 * a13 * a18 * a20 * R2) * 1)))))) := by
  ac_rfl

private theorem perm_l2_pre3 {a3 a4 a7 a10 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 R_hd : Assn} :
    a14 * (a15 * (a16 * (a17 * (a19 * (a21 * (((R_hd * (a7 * a10)) * a3 * a4 * a12 * a13 * a18 * a20 * (a22 * a23 * a24 * a25)) * 1)))))) =
    a22 * ((a7 * a23 * (R_hd * a10 * (a3 * a4 * a12 * a13 * a18 * a20) * a14 * a15 * a16 * a17 * a19 * a21 * a24 * a25)) * 1) := by
  ac_rfl

private theorem perm_pre3_l3 {a7 a22 a23 R : Assn} :
    a22 * ((a7 * a23 * R) * 1) = a7 * (a23 * ((a22 * R) * 1)) := by
  ac_rfl

private theorem perm_l3_pre4 {a3 a4 a7 a10 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 R_hd : Assn} :
    a7 * (a23 * ((a22 * (R_hd * a10 * (a3 * a4 * a12 * a13 * a18 * a20) * a14 * a15 * a16 * a17 * a19 * a21 * a24 * a25)) * 1)) =
    a24 * ((a10 * a4 * a25 * (R_hd * a3 * a7 * a12 * a13 * a18 * a20 * a22 * a23 * (a14 * a15 * a16 * a17 * a19 * a21))) * 1) := by
  ac_rfl

private theorem perm_pre4_l4 {a4 a10 a24 a25 R : Assn} :
    a24 * ((a10 * a4 * a25 * R) * 1) = a10 * (a4 * (a25 * ((a24 * R) * 1))) := by
  ac_rfl

private theorem perm_l4_end {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 : Assn} :
    a10 * (a4 * (a25 * (a24 * (((a6 * a9 * a11) * (a1 * a2 * a5 * a8 * a26 * a27)) *
      a3 * a7 * a12 * a13 * a18 * a20 * a22 * a23 * (a14 * a15 * a16 * a17 * a19 * a21))))) =
    (a1 * a2 * a3) * a4 * (a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12) *
      (a13 * a14 * a15 * a16 * a17) *
      (a18 * a19 * a20 * a21 * a22 * a23 * a24 * a25) * a26 * a27 := by
  ac_rfl

private theorem traceRim_reassemble (f0Addr origAddr bqOutAddr h nJ L tailRem r sp : ℕ)
    (F₀ : Graph) (origList W_list E_Hk_list E_Ck_list : List ℕ) (stFin : SlotTable)
    (A_out : RimAnswer)
    (hL_ec : E_Ck_list.length = L)
    (hdeg : stFin.deg.length = nJ) (he0 : stFin.e0.length = nJ) (he1 : stFin.e1.length = nJ)
    (hn0 : stFin.n0.length = nJ) (hn1 : stFin.n1.length = nJ)
    (hrim : A_out.rim.length = L) (hrimE : A_out.rimEdges.length = L)
    (hW : A_out.insideVerts = W_list) (hEH : A_out.insideEdges = E_Hk_list.map (origList.getD · 0))
    (hsp_tail : h + nJ + nJ + nJ + nJ + nJ + 1 + L + 1 + L + 1 + W_list.length + 1 + E_Hk_list.length =
      h + 5 * nJ + A_out.encode.length) :
    let ansP := h + nJ + nJ + nJ + nJ + nJ
    let reH := ansP + 1 + L
    let wO := reH + 1 + L
    let ehO := wO + 1 + W_list.length
    ((f0Addr ↦ F₀.n) * (f0Addr + 1 ↦ F₀.m) * Assn.list (f0Addr + 2) (edgeCells F₀.edges)) *
      Assn.list origAddr origList *
      ((bqOutAddr ↦ 1) * (bqOutAddr + 1 ↦ W_list.length) * Assn.list (bqOutAddr + 2) W_list *
       (bqOutAddr + 2 + W_list.length ↦ 2) * (bqOutAddr + 2 + W_list.length + 1 ↦ E_Hk_list.length) *
       Assn.list (bqOutAddr + 2 + W_list.length + 2) E_Hk_list *
       (bqOutAddr + 2 + W_list.length + 2 + E_Hk_list.length ↦ L) *
       Assn.list (bqOutAddr + 2 + W_list.length + 2 + E_Hk_list.length + 1) E_Ck_list) *
      (Assn.list h stFin.deg * Assn.list (h + nJ) stFin.e0 * Assn.list (h + nJ + nJ) stFin.e1 *
       Assn.list (h + nJ + nJ + nJ) stFin.n0 * Assn.list (h + nJ + nJ + nJ + nJ) stFin.n1) *
      ((ansP ↦ L) * Assn.list (ansP + 1) A_out.rim *
       (reH ↦ L) * Assn.list (reH + 1) A_out.rimEdges *
       (wO ↦ W_list.length) * Assn.list (wO + 1) W_list *
       (ehO ↦ E_Hk_list.length) * Assn.list (ehO + 1) (E_Hk_list.map (origList.getD · 0))) *
      Assn.free (ehO + 1 + E_Hk_list.length) tailRem *
      Assn.free (h + sp) r ≤
    Assn.list f0Addr F₀.encode * (Assn.list origAddr origList *
      (Assn.list bqOutAddr (Mso.encodeWitness [W_list] [E_Hk_list, E_Ck_list]) *
      (Assn.block h (5 * nJ) * (Assn.list (h + 5 * nJ) A_out.encode *
      (Assn.block (h + 5 * nJ + A_out.encode.length) tailRem * Assn.free (h + sp) r))))) := by
  dsimp only
  have h1 : (f0Addr ↦ F₀.n) * (f0Addr + 1 ↦ F₀.m) * Assn.list (f0Addr + 2) (edgeCells F₀.edges) =
      Assn.list f0Addr F₀.encode := (graph_encode_split' F₀ f0Addr).symm
  have h2 : (bqOutAddr ↦ 1) * (bqOutAddr + 1 ↦ W_list.length) * Assn.list (bqOutAddr + 2) W_list *
      (bqOutAddr + 2 + W_list.length ↦ 2) * (bqOutAddr + 2 + W_list.length + 1 ↦ E_Hk_list.length) *
      Assn.list (bqOutAddr + 2 + W_list.length + 2) E_Hk_list *
      (bqOutAddr + 2 + W_list.length + 2 + E_Hk_list.length ↦ L) *
      Assn.list (bqOutAddr + 2 + W_list.length + 2 + E_Hk_list.length + 1) E_Ck_list =
      Assn.list bqOutAddr (Mso.encodeWitness [W_list] [E_Hk_list, E_Ck_list]) := by
    rw [← hL_ec]; exact (encodeWitness_1_2_split bqOutAddr W_list E_Hk_list E_Ck_list).symm
  have h3 : Assn.list h stFin.deg * Assn.list (h + nJ) stFin.e0 * Assn.list (h + nJ + nJ) stFin.e1 *
      Assn.list (h + nJ + nJ + nJ) stFin.n0 * Assn.list (h + nJ + nJ + nJ + nJ) stFin.n1 ≤
      Assn.block h (5 * nJ) := by
    rw [← slot_merge_five h nJ]
    exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.list_le_block hdeg) (Assn.list_le_block he0))
      (Assn.list_le_block he1)) (Assn.list_le_block hn0)) (Assn.list_le_block hn1)
  have h4 : (h + nJ + nJ + nJ + nJ + nJ ↦ L) * Assn.list (h + nJ + nJ + nJ + nJ + nJ + 1) A_out.rim *
      (h + nJ + nJ + nJ + nJ + nJ + 1 + L ↦ L) *
      Assn.list (h + nJ + nJ + nJ + nJ + nJ + 1 + L + 1) A_out.rimEdges *
      (h + nJ + nJ + nJ + nJ + nJ + 1 + L + 1 + L ↦ W_list.length) *
      Assn.list (h + nJ + nJ + nJ + nJ + nJ + 1 + L + 1 + L + 1) W_list *
      (h + nJ + nJ + nJ + nJ + nJ + 1 + L + 1 + L + 1 + W_list.length ↦ E_Hk_list.length) *
      Assn.list (h + nJ + nJ + nJ + nJ + nJ + 1 + L + 1 + L + 1 + W_list.length + 1) (E_Hk_list.map (origList.getD · 0)) =
      Assn.list (h + 5 * nJ) A_out.encode := by
    rw [rimAnswer_encode_split (h + 5 * nJ) A_out, hrim, hrimE, hW, hEH, List.length_map,
        show h + nJ + nJ + nJ + nJ + nJ = h + 5 * nJ by wr_omega]
  have h5 : Assn.free (h + nJ + nJ + nJ + nJ + nJ + 1 + L + 1 + L + 1 + W_list.length + 1 + E_Hk_list.length) tailRem ≤
      Assn.block (h + 5 * nJ + A_out.encode.length) tailRem := by
    rw [hsp_tail]; exact Assn.list_le_block List.length_replicate
  rw [h1, h2, h4]
  exact (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le le_rfl h3) le_rfl) h5) le_rfl).trans (le_of_eq (by simp only [mul_assoc]))

public section

/-- Verification of `traceRimAnswer`: runs in `traceRimCost J.n F₀.m` time and
`traceRimSpace J.n F₀.m` space and outputs a valid `RimAnswer` satisfying `A.IsValid J Ω d`. -/
theorem traceRimAnswer_meets {w : ℕ} {P : Program} {f : ℕ}
    (hp : P.procs[f]? = some traceRimAnswer) :
    Meets w P f (traceRimAnswerSpec w) := by
  sep_enter a with hS hWit hE0_lt hE1_lt hPerm hf0F horigF hbqF hhF hw4
  wr_set J := a.S.graph
  wr_set Ω := a.S.sites
  wr_set F₀ := rimAugGraph J Ω
  wr_set surv := survivingRimEdges J Ω a.V_F
  obtain ⟨W_list, E_Hk_list, E_Ck_list, C, E_C, s0, setup⟩ :=
    traceRim_setup a hS hWit hE0_lt hE1_lt hPerm
  obtain ⟨hvl, hel, hW_nd, hW_fin, hEHk_nd, hEHk_fin, hECk_nd, hECk_fin, hEC_fin, hP,
    hL4, hC_lt, hEHk_lt, hECk_lt, hlenEC_eq, hC_le_nJ, hW_le_nJ, hEH_le_m0,
    hEC_lt_m0, hs0, hu0_eq, hrim_len, hrimE_len, hA_valid, htrace_inv⟩ := setup
  wr_set origList := surv.map Fin.val
  have horig_len : origList.length = surv.length := List.length_map ..
  wr_set E_H_orig := E_Hk_list.map (origList.getD · 0)
  wr_set origEdges := E_Ck_list.map (origList.getD · 0)
  wr_set stFin := buildSlotsModel F₀ J.n origEdges origEdges.length
  wr_set traceRes := traceCycleModel stFin (C[s0]'hs0) C.length
  wr_set rim := traceRes.1
  wr_set rimE := traceRes.2.1
  wr_set A_out : RimAnswer := ⟨rim, rimE, W_list, E_H_orig⟩
  have hA_len : A_out.encode.length = 4 + C.length + C.length + W_list.length + E_Hk_list.length := by
    rw [rimAnswer_encode_length]
    change 4 + rim.length + rimE.length + W_list.length + E_H_orig.length = _
    rw [hrim_len, hrimE_len, List.length_map]
  have hA_fit : 5 * J.n + A_out.encode.length ≤ traceRimSpace J.n F₀.m := by
    dsimp only [J, F₀, Ω] at *; unfold traceRimSpace; wr_omega
  wr_set L := C.length
  wr_set lenW0 := W_list.length
  wr_set lenEH0 := E_Hk_list.length
  wr_set ansP := h + J.n + J.n + J.n + J.n + J.n
  wr_set reH := ansP + 1 + L
  wr_set wO := reH + 1 + L
  wr_set ehO := wO + 1 + lenW0
  wr_set tailRem := traceRimSpace J.n F₀.m - 5 * J.n - A_out.encode.length
  have hbq_len : (Mso.encodeWitness [W_list] [E_Hk_list, E_Ck_list]).length = 5 + lenW0 + lenEH0 + L := by
    rw [encodeWitness_1_2]; simp only [List.length_append, List.length_cons, List.length_nil]; wr_omega
  rw [hvl, hel, hbq_len] at hbqF
  have hf0_enc_len : F₀.encode.length = 2 + 2 * F₀.m := graph_encode_length F₀
  have hsp_val : traceRimSpace J.n F₀.m = 8 * J.n + F₀.m + 4 := rfl
  have hcost_val : traceRimCost J.n (rimAugGraph J Ω).m = 200 * (J.n + F₀.m + 1) + 300 := rfl
  rw [hsp_val] at hhF
  rw [hf0_enc_len] at hf0F
  have hansP1_fit : ansP + 1 < 2 ^ w := by dsimp only [ansP]; wr_omega
  have hansP2_fit : ansP + 2 < 2 ^ w := by dsimp only [ansP]; wr_omega
  have hansP_fit : ansP + 1 + L < 2 ^ w := by dsimp only [ansP]; wr_omega
  have hreH1_fit : reH + 1 < 2 ^ w := by dsimp only [reH, ansP]; wr_omega
  have hreH_fit : reH + 1 + L < 2 ^ w := by dsimp only [reH, ansP]; wr_omega
  have hreH2_fit : reH + 2 < 2 ^ w := by dsimp only [reH, ansP]; wr_omega
  have hwO1_fit : wO + 1 < 2 ^ w := by dsimp only [wO, reH, ansP]; wr_omega
  have hwO_fit : wO + 1 + lenW0 < 2 ^ w := by dsimp only [wO, reH, ansP]; wr_omega
  have hehO1_fit : ehO + 1 < 2 ^ w := by dsimp only [ehO, wO, reH, ansP]; wr_omega
  have hehO_fit : ehO + 1 + lenEH0 < 2 ^ w := by dsimp only [ehO, wO, reH, ansP]; wr_omega
  -- Split and pack initial heap for 14 header steps (4 atoms!)
  obtain ⟨F0, hF0⟩ := pack_exists
    ((Assn.list (f0Addr + 2) (edgeCells F₀.edges) * Assn.list origAddr origList *
      Assn.list (bqOutAddr + 2 + lenW0 + 2 + lenEH0 + 1) E_Ck_list *
      Assn.list h (SlotTable.init J.n).deg * Assn.list (h + J.n) (SlotTable.init J.n).e0 *
      Assn.list (h + J.n + J.n) (SlotTable.init J.n).e1 *
      Assn.list (h + J.n + J.n + J.n) (SlotTable.init J.n).n0 *
      Assn.list (h + J.n + J.n + J.n + J.n) (SlotTable.init J.n).n1) *
     (((f0Addr ↦ F₀.n) * (f0Addr + 1 ↦ F₀.m) * (bqOutAddr ↦ 1) * (bqOutAddr + 2 + lenW0 ↦ 2) *
       Assn.free (ehO + 1 + lenEH0) tailRem * Assn.free (h + traceRimSpace J.n F₀.m) a.r) *
      (Assn.list (bqOutAddr + 2) W_list * Assn.list (bqOutAddr + 2 + lenW0 + 2) E_Hk_list) *
      (((ansP ↦ 0) * Assn.list (ansP + 1) (List.replicate L 0) *
       (reH ↦ 0) * Assn.list (reH + 1) (List.replicate L 0)) *
       ((wO ↦ 0) * Assn.list (wO + 1) (List.replicate lenW0 0) *
       (ehO ↦ 0) * Assn.list (ehO + 1) (List.replicate lenEH0 0)))))
  refine se_heap_eq' (Hs' :=
    [bqOutAddr + 1 ↦ lenW0,
     bqOutAddr + 2 + lenW0 + 1 ↦ lenEH0,
     bqOutAddr + 2 + lenW0 + 2 + lenEH0 ↦ E_Ck_list.length,
     packAssn F0]) ?_ ?_
  · simp only [List.prod_cons, List.prod_nil, mul_one]
    rw [hvl, hel, graph_encode_split' F₀ f0Addr, encodeWitness_1_2_split bqOutAddr W_list E_Hk_list E_Ck_list,
        traceRim_heap_split h J.n L lenW0 lenEH0 tailRem a.r (traceRimSpace J.n F₀.m) (by dsimp only [tailRem]; wr_omega)]
    rw [← hF0, perm_init_hdr]
  -- 14 header steps on 4 atoms
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step
  try subst ansPtr; try subst n1A; try subst n0A; try subst e1A; try subst e0A; try subst degA
  subst hecHdr; subst hehHdr
  rw [hlenEC_eq]
  -- Repack for Loop 1 (9 atoms!)
  obtain ⟨F1, hF1⟩ := pack_exists
    (((bqOutAddr + 1 ↦ lenW0) * (bqOutAddr + 2 + lenW0 + 1 ↦ lenEH0) * (bqOutAddr + 2 + lenW0 + 2 + lenEH0 ↦ L)) *
     (((f0Addr ↦ F₀.n) * (f0Addr + 1 ↦ F₀.m) * (bqOutAddr ↦ 1) * (bqOutAddr + 2 + lenW0 ↦ 2) *
       Assn.free (ehO + 1 + lenEH0) tailRem * Assn.free (h + traceRimSpace J.n F₀.m) a.r) *
      (Assn.list (bqOutAddr + 2) W_list * Assn.list (bqOutAddr + 2 + lenW0 + 2) E_Hk_list) *
      (((ansP ↦ 0) * Assn.list (ansP + 1) (List.replicate L 0) *
       (reH ↦ 0) * Assn.list (reH + 1) (List.replicate L 0)) *
       ((wO ↦ 0) * Assn.list (wO + 1) (List.replicate lenW0 0) *
       (ehO ↦ 0) * Assn.list (ehO + 1) (List.replicate lenEH0 0)))))
  refine se_heap_eq' (Hs' :=
    [Assn.list (f0Addr + 2) (edgeCells F₀.edges),
     Assn.list origAddr origList,
     Assn.list (bqOutAddr + 2 + lenW0 + 2 + lenEH0 + 1) E_Ck_list,
     Assn.list h (SlotTable.init J.n).deg, Assn.list (h + J.n) (SlotTable.init J.n).e0,
     Assn.list (h + J.n + J.n) (SlotTable.init J.n).e1,
     Assn.list (h + J.n + J.n + J.n) (SlotTable.init J.n).n0,
     Assn.list (h + J.n + J.n + J.n + J.n) (SlotTable.init J.n).n1,
     packAssn F1])
    (by simp only [List.prod_cons, List.prod_nil]; rw [← hF0, ← hF1, perm_hdr_l1]) ?_
  refine traceRim_loop1 hL4 hlenEC_eq (fun k hk => by rw [horig_len]; exact hECk_lt k hk) hEC_lt_m0
    hf0F hw4
    (cTail := 55 * L + 30 * lenW0 + 35 * lenEH0 + 170) (by rw [hcost_val]; dsimp only [J, F₀, Ω] at *; wr_omega) ?_
  intro kv eidv uv vv duv dvv c1 hc1
  -- Repack for Step 0 (10 atoms!)
  obtain ⟨Fs0, hFs0⟩ := pack_exists
    (((bqOutAddr + 1 ↦ lenW0) * (bqOutAddr + 2 + lenW0 + 1 ↦ lenEH0) * (bqOutAddr + 2 + lenW0 + 2 + lenEH0 ↦ L)) *
     ((f0Addr ↦ F₀.n) * (f0Addr + 1 ↦ F₀.m) * (bqOutAddr ↦ 1) * (bqOutAddr + 2 + lenW0 ↦ 2) *
      Assn.free (ehO + 1 + lenEH0) tailRem * Assn.free (h + traceRimSpace J.n F₀.m) a.r) *
     (Assn.list (bqOutAddr + 2) W_list * Assn.list (bqOutAddr + 2 + lenW0 + 2) E_Hk_list) *
     Assn.list h stFin.deg * Assn.list (h + J.n + J.n) stFin.e1 * Assn.list (h + J.n + J.n + J.n + J.n) stFin.n1 *
     ((wO ↦ 0) * Assn.list (wO + 1) (List.replicate lenW0 0) *
      (ehO ↦ 0) * Assn.list (ehO + 1) (List.replicate lenEH0 0)))
  refine se_heap_eq' (Hs' :=
    [Assn.list (f0Addr + 2) (edgeCells F₀.edges),
     Assn.list origAddr origList,
     Assn.list (bqOutAddr + 2 + lenW0 + 2 + lenEH0 + 1) E_Ck_list,
     Assn.list (h + J.n) stFin.e0,
     Assn.list (h + J.n + J.n + J.n) stFin.n0,
     ansP ↦ 0, Assn.list (ansP + 1) (List.replicate L 0),
     reH ↦ 0, Assn.list (reH + 1) (List.replicate L 0),
     packAssn Fs0])
    (by simp only [List.prod_cons, List.prod_nil]; rw [← hF1, ← hFs0, perm_l1_s0]) ?_
  have hstF_len := buildSlotsModel_len F₀ J.n origEdges origEdges.length
  have hstF_e0 : stFin.e0.length = J.n := hstF_len.2.1
  have hstF_e1 : stFin.e1.length = J.n := hstF_len.2.2.1
  have hstF_n0 : stFin.n0.length = J.n := hstF_len.2.2.2.1
  have hstF_n1 : stFin.n1.length = J.n := hstF_len.2.2.2.2
  have hF0m_def : F₀.edges.length = F₀.m := rfl
  have htot_ec0 : (edgeCells F₀.edges).length = 2 * F₀.m := by rw [length_edgeCells, hF0m_def]; wr_omega
  have h0_lt : 0 < origEdges.length := by rw [List.length_map]; wr_omega
  have hk0_lt : E_Ck_list[0]'(by wr_omega) < surv.length := hECk_lt _ (List.getElem_mem _)
  have heid0_eq : origList[E_Ck_list[0]'(by wr_omega)]'(by rw [horig_len]; exact hk0_lt) = origEdges.getD 0 0 := by
    conv_rhs =>
      dsimp only [origEdges]
      rw [List.getD_eq_getElem _ 0 h0_lt, List.getElem_map,
          List.getD_eq_getElem _ 0 (by rw [horig_len]; exact hk0_lt)]
  have heid0_mem : origEdges.getD 0 0 ∈ origEdges := by
    rw [List.getD_eq_getElem _ 0 h0_lt]; exact List.getElem_mem h0_lt
  obtain ⟨heid0_m, _, _⟩ := hEC_lt_m0 (origEdges.getD 0 0) heid0_mem
  have heid0_m' : origEdges.getD 0 0 < F₀.m := heid0_m
  have hu0_ec : (edgeCells F₀.edges)[origEdges.getD 0 0 + origEdges.getD 0 0]'(by rw [htot_ec0]; wr_omega) = C[s0]'hs0 := by
    rw [edgeCells_getElem_even' F₀.edges heid0_m', ← List.getD_eq_getElem _ (0, 0) heid0_m', ← hu0_eq]
  have hu0_ltJ : C[s0]'hs0 < J.n := hC_lt _ (List.getElem_mem hs0)
  sep_step; subst hreHdr
  sep_step; sep_step; sep_step; sep_step; sep_step
  have heid0_reg : eid0 = origEdges.getD 0 0 := by rw [heid0, heid0_eq]
  subst heid0_reg
  have hcur0_reg : cur = C[s0]'hs0 := by rw [hcur, hu0_ec]
  subst hcur0_reg
  sep_step; sep_step
  have hne0 : ne = stFin.e0.getD (C[s0]'hs0) 0 := by rw [hne, ← List.getD_eq_getElem _ 0 (by wr_omega)]
  have hnv0 : nv = stFin.n0.getD (C[s0]'hs0) 0 := by rw [hnv, ← List.getD_eq_getElem _ 0 (by wr_omega)]
  sep_step; sep_step; sep_step; sep_step; sep_step
  have hrep_set1 : ∀ x : ℕ, (List.replicate L 0).set 0 x = [x] ++ List.replicate (L - 1) 0 := fun x => by
    cases hL_eq : L with
    | zero => wr_omega
    | succ m => simp [List.replicate_succ]
  rw [hrep_set1 (C[s0]'hs0), hrep_set1 ne, hne0, hnv0]
  -- Repack for Loop 2 (7 atoms!)
  obtain ⟨F2, hF2⟩ := pack_exists
    ((((bqOutAddr + 1 ↦ lenW0) * (bqOutAddr + 2 + lenW0 + 1 ↦ lenEH0) * (bqOutAddr + 2 + lenW0 + 2 + lenEH0 ↦ L)) *
      ((f0Addr ↦ F₀.n) * (f0Addr + 1 ↦ F₀.m) * (bqOutAddr ↦ 1) * (bqOutAddr + 2 + lenW0 ↦ 2) *
       Assn.free (ehO + 1 + lenEH0) tailRem * Assn.free (h + traceRimSpace J.n F₀.m) a.r) *
      (Assn.list (bqOutAddr + 2) W_list * Assn.list (bqOutAddr + 2 + lenW0 + 2) E_Hk_list)) *
     Assn.list (f0Addr + 2) (edgeCells F₀.edges) * Assn.list origAddr origList *
     Assn.list (bqOutAddr + 2 + lenW0 + 2 + lenEH0 + 1) E_Ck_list * Assn.list h stFin.deg *
     (ansP ↦ L) * (reH ↦ L) *
     ((wO ↦ 0) * Assn.list (wO + 1) (List.replicate lenW0 0) *
      (ehO ↦ 0) * Assn.list (ehO + 1) (List.replicate lenEH0 0)))
  refine se_heap_eq' (Hs' :=
    [Assn.list (h + J.n) stFin.e0, Assn.list (h + J.n + J.n) stFin.e1,
     Assn.list (h + J.n + J.n + J.n) stFin.n0, Assn.list (h + J.n + J.n + J.n + J.n) stFin.n1,
     Assn.list (ansP + 1) ([C[s0]'hs0] ++ List.replicate (L - 1) 0),
     Assn.list (reH + 1) ([stFin.e0.getD (C[s0]'hs0) 0] ++ List.replicate (L - 1) 0),
     packAssn F2])
    (by simp only [List.prod_cons, List.prod_nil]; rw [← hFs0, ← hF2, perm_s0_l2]) ?_
  refine traceRim_loop2 hL4 hstF_e0 hstF_e1 hstF_n0 hstF_n1 htrace_inv
    (cTail := 30 * lenW0 + 35 * lenEH0 + 100) (by wr_omega) ?_
  intro eav c2 hc2
  -- Repack for pre-Loop 3 (2 atoms!) + Loop 3 (3 atoms!)
  obtain ⟨F3p, hF3p⟩ := pack_exists
    (Assn.list (bqOutAddr + 2) W_list * Assn.list (wO + 1) (List.replicate lenW0 0) *
     ((((bqOutAddr + 1 ↦ lenW0) * (bqOutAddr + 2 + lenW0 + 1 ↦ lenEH0) * (bqOutAddr + 2 + lenW0 + 2 + lenEH0 ↦ L)) *
       ((f0Addr ↦ F₀.n) * (f0Addr + 1 ↦ F₀.m) * (bqOutAddr ↦ 1) * (bqOutAddr + 2 + lenW0 ↦ 2) *
        Assn.free (ehO + 1 + lenEH0) tailRem * Assn.free (h + traceRimSpace J.n F₀.m) a.r)) *
      Assn.list (bqOutAddr + 2 + lenW0 + 2) E_Hk_list *
      (Assn.list (f0Addr + 2) (edgeCells F₀.edges) * Assn.list origAddr origList *
       Assn.list (bqOutAddr + 2 + lenW0 + 2 + lenEH0 + 1) E_Ck_list * Assn.list h stFin.deg *
       (ansP ↦ L) * (reH ↦ L)) *
      Assn.list (h + J.n) stFin.e0 * Assn.list (h + J.n + J.n) stFin.e1 *
      Assn.list (h + J.n + J.n + J.n) stFin.n0 * Assn.list (h + J.n + J.n + J.n + J.n) stFin.n1 *
      Assn.list (ansP + 1) rim * Assn.list (reH + 1) rimE *
      (ehO ↦ 0) * Assn.list (ehO + 1) (List.replicate lenEH0 0)))
  refine se_heap_eq' (Hs' := [wO ↦ 0, packAssn F3p])
    (by simp only [List.prod_cons, List.prod_nil]; rw [← hF2, ← hF3p, perm_l2_pre3]) ?_
  sep_step; subst hwOut; sep_step
  obtain ⟨F3, hF3⟩ := pack_exists
    ((wO ↦ lenW0) *
     ((((bqOutAddr + 1 ↦ lenW0) * (bqOutAddr + 2 + lenW0 + 1 ↦ lenEH0) * (bqOutAddr + 2 + lenW0 + 2 + lenEH0 ↦ L)) *
       ((f0Addr ↦ F₀.n) * (f0Addr + 1 ↦ F₀.m) * (bqOutAddr ↦ 1) * (bqOutAddr + 2 + lenW0 ↦ 2) *
        Assn.free (ehO + 1 + lenEH0) tailRem * Assn.free (h + traceRimSpace J.n F₀.m) a.r)) *
      Assn.list (bqOutAddr + 2 + lenW0 + 2) E_Hk_list *
      (Assn.list (f0Addr + 2) (edgeCells F₀.edges) * Assn.list origAddr origList *
       Assn.list (bqOutAddr + 2 + lenW0 + 2 + lenEH0 + 1) E_Ck_list * Assn.list h stFin.deg *
       (ansP ↦ L) * (reH ↦ L)) *
      Assn.list (h + J.n) stFin.e0 * Assn.list (h + J.n + J.n) stFin.e1 *
      Assn.list (h + J.n + J.n + J.n) stFin.n0 * Assn.list (h + J.n + J.n + J.n + J.n) stFin.n1 *
      Assn.list (ansP + 1) rim * Assn.list (reH + 1) rimE *
      (ehO ↦ 0) * Assn.list (ehO + 1) (List.replicate lenEH0 0)))
  refine se_heap_eq' (Hs' := [Assn.list (bqOutAddr + 2) W_list, Assn.list (wO + 1) (List.replicate lenW0 0), packAssn F3])
    (by simp only [List.prod_cons, List.prod_nil]; rw [← hF3p, ← hF3, perm_pre3_l3]) ?_
  refine traceRim_loop3 hwO_fit (cTail := 35 * lenEH0 + 70) (by wr_omega) ?_
  intro xv c3 hc3
  -- Repack for pre-Loop 4 (2 atoms!) + Loop 4 (4 atoms!)
  obtain ⟨F4p, hF4p⟩ := pack_exists
    (Assn.list (bqOutAddr + 2 + lenW0 + 2) E_Hk_list * Assn.list origAddr origList *
     Assn.list (ehO + 1) (List.replicate lenEH0 0) *
     ((((bqOutAddr + 1 ↦ lenW0) * (bqOutAddr + 2 + lenW0 + 1 ↦ lenEH0) * (bqOutAddr + 2 + lenW0 + 2 + lenEH0 ↦ L)) *
       ((f0Addr ↦ F₀.n) * (f0Addr + 1 ↦ F₀.m) * (bqOutAddr ↦ 1) * (bqOutAddr + 2 + lenW0 ↦ 2) *
        Assn.free (ehO + 1 + lenEH0) tailRem * Assn.free (h + traceRimSpace J.n F₀.m) a.r)) *
      Assn.list (f0Addr + 2) (edgeCells F₀.edges) * Assn.list (bqOutAddr + 2) W_list *
      Assn.list (bqOutAddr + 2 + lenW0 + 2 + lenEH0 + 1) E_Ck_list * Assn.list h stFin.deg *
      (ansP ↦ L) * (reH ↦ L) * (wO ↦ lenW0) * Assn.list (wO + 1) W_list *
      (Assn.list (h + J.n) stFin.e0 * Assn.list (h + J.n + J.n) stFin.e1 *
       Assn.list (h + J.n + J.n + J.n) stFin.n0 * Assn.list (h + J.n + J.n + J.n + J.n) stFin.n1 *
       Assn.list (ansP + 1) rim * Assn.list (reH + 1) rimE)))
  refine se_heap_eq' (Hs' := [ehO ↦ 0, packAssn F4p])
    (by simp only [List.prod_cons, List.prod_nil]; rw [← hF3, ← hF4p, perm_l3_pre4]) ?_
  sep_step; subst hehOut; sep_step
  obtain ⟨F4, hF4⟩ := pack_exists
    ((ehO ↦ lenEH0) *
     ((((bqOutAddr + 1 ↦ lenW0) * (bqOutAddr + 2 + lenW0 + 1 ↦ lenEH0) * (bqOutAddr + 2 + lenW0 + 2 + lenEH0 ↦ L)) *
       ((f0Addr ↦ F₀.n) * (f0Addr + 1 ↦ F₀.m) * (bqOutAddr ↦ 1) * (bqOutAddr + 2 + lenW0 ↦ 2) *
        Assn.free (ehO + 1 + lenEH0) tailRem * Assn.free (h + traceRimSpace J.n F₀.m) a.r)) *
      Assn.list (f0Addr + 2) (edgeCells F₀.edges) * Assn.list (bqOutAddr + 2) W_list *
      Assn.list (bqOutAddr + 2 + lenW0 + 2 + lenEH0 + 1) E_Ck_list * Assn.list h stFin.deg *
      (ansP ↦ L) * (reH ↦ L) * (wO ↦ lenW0) * Assn.list (wO + 1) W_list *
      (Assn.list (h + J.n) stFin.e0 * Assn.list (h + J.n + J.n) stFin.e1 *
       Assn.list (h + J.n + J.n + J.n) stFin.n0 * Assn.list (h + J.n + J.n + J.n + J.n) stFin.n1 *
       Assn.list (ansP + 1) rim * Assn.list (reH + 1) rimE)))
  refine se_heap_eq' (Hs' :=
    [Assn.list (bqOutAddr + 2 + lenW0 + 2) E_Hk_list,
     Assn.list origAddr origList,
     Assn.list (ehO + 1) (List.replicate lenEH0 0),
     packAssn F4])
    (by simp only [List.prod_cons, List.prod_nil]; rw [← hF4p, ← hF4, perm_pre4_l4]) ?_
  refine traceRim_loop4 (fun k hk => by rw [horig_len]; exact hEHk_lt k hk)
    hehO_fit (cTail := 40) (by wr_omega) ?_
  intro kv4 eidv4 c4 hc4
  -- Reassemble & return!
  refine se_heap_le' (Hs' :=
    [Assn.list f0Addr F₀.encode,
     Assn.list origAddr origList,
     Assn.list bqOutAddr (Mso.encodeWitness a.vLists a.eLists),
     Assn.block h (5 * J.n),
     Assn.list (h + 5 * J.n) A_out.encode,
     Assn.block (h + 5 * J.n + A_out.encode.length) tailRem,
     Assn.free (h + traceRimSpace J.n F₀.m) a.r]) ?_ ?_
  · simp only [List.prod_cons, List.prod_nil, mul_one]
    rw [← hF4, perm_l4_end, hvl, hel]
    exact traceRim_reassemble f0Addr origAddr bqOutAddr h J.n L tailRem a.r (traceRimSpace J.n F₀.m)
      F₀ origList W_list E_Hk_list E_Ck_list stFin A_out hlenEC_eq
      hstF_len.1 hstF_e0 hstF_e1 hstF_n0 hstF_n1 hrim_len hrimE_len rfl rfl (by wr_omega)
  · sep_run
    all_goals wr_omega

end

/-! ## Part 4: Combined post-sweep module `rimPostMod` -/

@[expose] public section

/-- Combined post-sweep module for Theorem 9.1: `extractResidual`, `extendTreeDecomp`,
`buildRimQuery`, and `traceRimAnswer`. -/
def rimPostMod : Module String :=
  ⟨[("extractResidual", fun _ => extractResidual),
    ("extendTreeDecomp", fun _ => extendTreeDecomp),
    ("buildRimQuery", fun _ => buildRimQuery),
    ("traceRimAnswer", fun _ => traceRimAnswer)]⟩

end

public section

theorem rimPostMod_noRand : rimPostMod.NoRand := by
  unfold rimPostMod; wram_no_rand

theorem rimPostMod_names_nodup : rimPostMod.names.Nodup := by
  simp [rimPostMod, Module.names]

theorem rimPostMod_meets {w : ℕ} {P : Program} {idx : String → ℕ}
    (hp : rimPostMod.Placed P idx) :
    Meets w P (idx "extractResidual") (extractResidualSpec w) ∧
    Meets w P (idx "extendTreeDecomp") (extendTreeDecompSpec w) ∧
    Meets w P (idx "buildRimQuery") (buildRimQuerySpec w) ∧
    Meets w P (idx "traceRimAnswer") (traceRimAnswerSpec w) := by
  exact ⟨extractResidual_meets (get_proc hp "extractResidual"),
         extendTreeDecomp_meets (get_proc hp "extendTreeDecomp"),
         buildRimQuery_meets (get_proc hp "buildRimQuery"),
         traceRimAnswer_meets (get_proc hp "traceRimAnswer")⟩

end

end MinorDecomp
