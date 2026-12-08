module

public import MinorDecomp.Nest.KTW45
public import MinorDecomp.Nest.KTW46
public import MinorDecomp.Crooked.Bijection
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Fintype.Card
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 10.4 (Existence): Crooked paths on prescribed radial paths

This file formalizes the existence half of **Lemma 10.4** ("Find crooked paths on prescribed radial
paths", `\label{lem:root-crooked}`, Section 10) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026):

> Let `r` be an integer at least four. In a cylinder with `4r` orthogonal radial paths and
> `6r + 13` cycles, prescribe `2r` of their ends in cyclic order, with a first end. The first `r`
> and last `r` are the two boundary intervals. Return a crooked `r`-transaction between them with
> its true outer prefixes fixed at `C_{6r+13}`, or certify that the whole society has no crooked
> `r`-transaction. The time on size `s` is `O_r(s^{1+o(1)})`.

## Proof pipeline
1. Apply `[KTW, Lemma 4.5]` (`TracedMap.ktw_lemma_4_5`) to the first `2r + 7` cycles and any
   `2r + 6 ≤ 4r` of the supplied radial paths to obtain a proper crooked transaction `Q₁` of exact
   order `r` (since `r ≥ 4`, `(if r ≤ 2 then 2 else max 4 r) = r`) whose `2r` endpoints lie on
   `2r` of the supplied radial paths and which is coterminal with them on `O_{2r+6}` (0-indexed).
2. Extract consecutive ordered boundaries `a_r, b_r : Fin r → ℕ` and a bijection
   `π_r : Equiv.Perm (Fin r)` from `Q₁` via `IsTwoBankPairing.exists_banks_perm`, orient the paths
   of `Q₁` from `a_r` to `b_r`, and deduce `π_r 0 ≠ r - 1 ∧ π_r (r - 1) ≠ 0` from
   `Transaction.isCrooked_bijection_iff`.
3. Apply `[KTW, Lemma 4.6]` / Claim 10.B (`TracedMap.ktw_lemma_4_6`) on the shifted nest starting at
   cycle `2r + 6` (of length `4r + 2`, ending at cycle `6r + 7`) using all `4r` radial paths to
   rotate the `2r` endpoints onto the prescribed `2r` radial paths while preserving the pairing
   `π_r`.
4. Transfer coterminality from `O_{6r+7}^{full}` to every `O_idx^{full}` and `O_idx^{std}` with
   `6r + 8 ≤ idx` via `IsNest.fullTrace_outer_anti` and `IsNest.stdTrack_outer_subset_fullTrace_of_lt`.
-/

namespace MinorDecomp

public section

namespace TracedMap

/-! ## 1. Nest shifting, cross-convention outer inclusion, and coterminality helpers -/

/-- Shifting a nest `C : Fin s → Cycle` by an offset `off` produces a nest of size `s'` whenever
`off + s' ≤ s`. -/
theorem IsNest.shift {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (off s' : ℕ) (hbound : off + s' ≤ s) :
    T.IsNest hR (fun i : Fin s' => C ⟨off + i.1, by omega⟩) where
  grounded i := hN.grounded ⟨off + i.1, by omega⟩
  avoids_center i := hN.avoids_center ⟨off + i.1, by omega⟩
  disjoint i j hij := hN.disjoint ⟨off + i.1, by omega⟩ ⟨off + j.1, by omega⟩
    (fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))
  separates i := hN.separates ⟨off + i.1, by omega⟩
  nested i j hij := hN.nested ⟨off + i.1, by omega⟩ ⟨off + j.1, by omega⟩
    (Fin.mk_lt_mk.mpr (by have := hij; exact Nat.add_lt_add_left hij off))

/-- Any radial path orthogonal to a nest `C` is also orthogonal to the shifted nest starting at
`off`. -/
theorem IsOrthogonal.shift {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {P : Path}
    (hP : T.IsOrthogonal arcChoice hs
      (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C P)
    (off s' : ℕ) (hs' : 0 < s') (hbound : off + s' ≤ s) :
    T.IsOrthogonal arcChoice hs'
      (fun k => T.fullTrace hR ((hN.shift off s' hbound).grounded k)
        ((hN.shift off s' hbound).avoids_center k))
      (fun k : Fin s' => C ⟨off + k.1, by omega⟩) P := by
  refine ⟨⟨hP.1.1, hP.1.2.1, ?_, hP.1.2.2.2⟩, fun i => hP.2 ⟨off + i.1, by omega⟩⟩
  have hmono := (hN.fullTrace_inner_mono arcChoice
    (show (⟨0, hs⟩ : Fin s) ≤ ⟨off + 0, by omega⟩ from Fin.mk_le_mk.mpr (Nat.zero_le _))).1
  exact hmono hP.1.2.2.1

/-- Cross-convention outer inclusion: for `i < j` in a nest, the `stdTrack` outer subgraph of `C_j`
is contained in the `fullTrace` outer subgraph of `C_i` in both vertices and edges. -/
theorem IsNest.stdTrack_outer_subset_fullTrace_of_lt {S : Society} {R : Rendition}
    {T : TracedMap S R} {hR : R.IsRendition S} {s : ℕ} {C : Fin s → Cycle}
    (hN : T.IsNest hR C) (arcChoice : Fin R.cells.length → Bool)
    {i j : Fin s} (hij : i < j) :
    (T.outerSubgraph arcChoice (T.stdTrack hR (hN.grounded j) (hN.avoids_center j))).verts ⊆
      (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded i) (hN.avoids_center i))).verts ∧
    (T.outerSubgraph arcChoice (T.stdTrack hR (hN.grounded j) (hN.avoids_center j))).edges ⊆
      (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded i) (hN.avoids_center i))).edges := by
  have hne : i ≠ j := ne_of_lt hij
  have hV : ∀ c₁ ∈ T.fullTrace hR (hN.grounded i) (hN.avoids_center i),
      ∀ c₂ ∈ T.stdTrack hR (hN.grounded j) (hN.avoids_center j), ¬ T.map.SameVertex c₁ c₂ := by
    intro c₁ hc₁ c₂ hc₂ hsv
    have hlab1 : ∃ v ∈ (C i).verts, T.map.lab c₁ = some v := by
      have hm : T.map.lab c₁ ∈ (T.fullTrace hR (hN.grounded i) (hN.avoids_center i)).map T.map.lab :=
        List.mem_map.mpr ⟨c₁, hc₁, rfl⟩
      rw [(T.fullTrace_labs hR (hN.grounded i) (hN.avoids_center i)).1, List.mem_map] at hm
      rcases hm with ⟨v, hv, hEq⟩
      exact ⟨v, (Rendition.cycleNodes_sublist_verts R (C i)).subset hv, hEq.symm⟩
    have hlab2 : ∃ v ∈ (C j).verts, T.map.lab c₂ = some v := by
      have hm : T.map.lab c₂ ∈ (T.stdTrack hR (hN.grounded j) (hN.avoids_center j)).map T.map.lab :=
        List.mem_map.mpr ⟨c₂, hc₂, rfl⟩
      rw [(T.stdTrack_labs hR (hN.grounded j) (hN.avoids_center j)).1, List.mem_map] at hm
      rcases hm with ⟨v, hv, hEq⟩
      exact ⟨v, (Rendition.cycleNodes_sublist_verts R (C j)).subset
        ((Rendition.transitionNodes_sublist_cycleNodes hR (hN.grounded j).1).subset hv), hEq.symm⟩
    rcases hlab1 with ⟨v₁, hv₁, hl₁⟩
    rcases hlab2 with ⟨v₂, hv₂, hl₂⟩
    have hEq : v₁ = v₂ := Option.some.inj (hl₁.symm.trans ((T.valid.lab_eq_of_sameVertex hsv).trans hl₂))
    exact Set.disjoint_left.mp (hN.disjoint i j hne) hv₁ (hEq ▸ hv₂)
  have hE : ∀ c₁ ∈ T.fullTrace hR (hN.grounded i) (hN.avoids_center i),
      ∀ c₂ ∈ T.stdTrack hR (hN.grounded j) (hN.avoids_center j), ¬ T.map.SameEdge c₁ c₂ := by
    intro c₁ hc₁ c₂ hc₂ hse
    rcases (T.map.toMap.sameEdge_iff T.valid.1).mp hse with h | h | h | h
    · exact hV c₁ hc₁ c₂ hc₂ (h ▸ T.map.toMap.sameVertex_refl c₁)
    · rcases List.mem_iff_getElem.mp hc₁ with ⟨t, ht, rfl⟩
      have hnext := (T.fullTrace_isCycle hR (hN.grounded i) (hN.avoids_center i)).2.2.2 ⟨t, ht⟩
      exact hV _ (List.getElem_mem _) c₂ hc₂ (h ▸ hnext.symm)
    · exact hV c₁ hc₁ c₂ hc₂ (h ▸ T.map.toMap.sameVertex_t2 c₁)
    · rcases List.mem_iff_getElem.mp hc₁ with ⟨t, ht, rfl⟩
      have hnext := (T.fullTrace_isCycle hR (hN.grounded i) (hN.avoids_center i)).2.2.2 ⟨t, ht⟩
      have ht02 : T.map.SameVertex (T.map.t0 (T.fullTrace hR (hN.grounded i) (hN.avoids_center i))[t])
          (T.map.t0 (T.map.t2 (T.fullTrace hR (hN.grounded i) (hN.avoids_center i))[t])) := by
        rw [T.valid.1.t0_t2]; exact T.map.toMap.sameVertex_t2 _
      exact hV _ (List.getElem_mem _) c₂ hc₂ (h ▸ hnext.symm.trans ht02)
  exact T.outerSubgraph_anti_of_nested arcChoice
    (T.stdTrack_isCycle hR (hN.grounded j) (hN.avoids_center j))
    (hN.stdTrack_nested.1 j)
    hE
    (fun c hc => (T.stdTrack_preserves_disjoint_cycle hR (hN.grounded j) (hN.avoids_center j)
      (hN.grounded i) (hN.avoids_center i) (hN.disjoint j i hne.symm)
      (hN.separates j) (Or.inl hc)).1.mpr (hN.nested i j hij c hc))

end TracedMap

/-- Coterminality is hereditary to smaller subgraphs. -/
theorem isCoterminal_of_subset {L Rs : List Path} {W W' : Subgraph}
    (hcot : IsCoterminal L Rs W)
    (hsub : W'.verts ⊆ W.verts ∧ W'.edges ⊆ W.edges) :
    IsCoterminal L Rs W' := by
  constructor
  · ext v; simp only [Set.mem_inter_iff]
    constructor
    · rintro ⟨hvL, hvW'⟩
      have h1 : v ∈ (unionPaths L).verts ∩ W.verts := ⟨hvL, hsub.1 hvW'⟩
      rw [hcot.1] at h1
      exact ⟨h1.1, hvW'⟩
    · rintro ⟨hvR, hvW'⟩
      have h1 : v ∈ (unionPaths Rs).verts ∩ W.verts := ⟨hvR, hsub.1 hvW'⟩
      rw [← hcot.1] at h1
      exact ⟨h1.1, hvW'⟩
  · ext e; simp only [Set.mem_inter_iff]
    constructor
    · rintro ⟨heL, heW'⟩
      have h1 : e ∈ (unionPaths L).edges ∩ W.edges := ⟨heL, hsub.2 heW'⟩
      rw [hcot.2] at h1
      exact ⟨h1.1, heW'⟩
    · rintro ⟨heR, heW'⟩
      have h1 : e ∈ (unionPaths Rs).edges ∩ W.edges := ⟨heR, hsub.2 heW'⟩
      rw [← hcot.2] at h1
      exact ⟨h1.1, heW'⟩

private theorem list_ofFn_append_split {α : Type*} {r : ℕ} (f : Fin (2 * r) → α) :
    List.ofFn f =
      List.ofFn (fun i : Fin r => f ⟨i.1, by omega⟩) ++
      List.ofFn (fun j : Fin r => f ⟨r + j.1, by omega⟩) := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    simp only [List.getElem_ofFn]
    by_cases hlt : i < r
    · rw [List.getElem_append_left (by simp; exact hlt), List.getElem_ofFn]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
      congr 1; ext; simp; omega

private theorem path_reverse_first' {P : Path} (hne : P.verts ≠ []) : P.reverse.first = P.last := by
  unfold Path.reverse Path.first Path.last
  generalize P.verts = vs at hne ⊢
  induction vs using List.reverseRecOn with
  | nil => exact (hne rfl).elim
  | append_singleton xs x _ => simp

private theorem path_reverse_last' {P : Path} (hne : P.verts ≠ []) : P.reverse.last = P.first := by
  unfold Path.reverse Path.first Path.last
  cases hv : P.verts with
  | nil => exact (hne hv).elim
  | cons x xs => simp

private def finEquiv {a b : ℕ} (h : a = b) : Fin a ≃ Fin b where
  toFun i := ⟨i.1, h ▸ i.2⟩
  invFun j := ⟨j.1, h.symm ▸ j.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem path_reverse_inner' {P : Path} (v : ℕ) :
    v ∈ P.reverse.inner ↔ v ∈ P.inner := by
  have h1 : ∀ vs : List ℕ, vs.dropLast.tail = vs.tail.dropLast := by
    intro vs
    cases vs with
    | nil => rfl
    | cons a as =>
      cases as with
      | nil => rfl
      | cons b bs => rfl
  unfold Path.inner Path.reverse
  simp only [List.tail_reverse, List.dropLast_reverse, List.mem_reverse, h1]

/-! ## 2. Lemma 10.4 (Existence): Crooked paths on prescribed radial paths -/

namespace TracedMap

/-- **Lemma 10.4, existence half** ("Find crooked paths on prescribed radial paths",
`\label{lem:root-crooked}`, Section 10):

Let `r ≥ 4`. In a cylinder with a nest of `s ≥ 6r + 13` cycles and `4r` pairwise vertex-disjoint
orthogonal radial paths `P`, prescribe `2r` of their society ends `sel` in cyclic order (the first
`r` and last `r` forming the two boundaries). If `S` has a proper crooked transaction of order at
least `r`, then `S` has a proper crooked `r`-transaction `Q` realizing one of the listed crooked
boundary pairings `π : Equiv.Perm (Fin r)` (`π 0 ≠ r - 1 ∧ π (r - 1) ≠ 0`) between the two
prescribed boundaries, coterminal with the `2r` prescribed radial paths on `O_{6r+7}` (0-indexed) in
`fullTrace` and on every outer cycle `O_idx` (`6r + 8 ≤ idx`, including the restriction-test cycle
`C_{6r+11}` at `idx = 6r + 10` and the final cycle `C_{6r+13}` at `idx = 6r + 12`) in both
`fullTrace` and `stdTrack`. -/
theorem lemma_10_4_exists {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {r : ℕ} (hr : 4 ≤ r) {s : ℕ} (hs : 6 * r + 13 ≤ s)
    {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (P : Fin (4 * r) → Path)
    (hP_orth : ∀ c : Fin (4 * r), T.IsOrthogonal arcChoice (by omega)
      (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C (P c))
    (hP_disj : ∀ c₁ c₂ : Fin (4 * r), c₁ ≠ c₂ →
      Disjoint {v | v ∈ (P c₁).verts} {v | v ∈ (P c₂).verts})
    (sel : Fin (2 * r) → Fin (4 * r))
    (hsel_cyc : CyclicSublist (List.ofFn fun i : Fin (2 * r) => (P (sel i)).first) S.sites)
    {Q₀ : Transaction} (hQ₀ : Q₀.IsTransaction S) (hC₀ : Q₀.IsCrooked S.sites)
    (hord₀ : r ≤ Q₀.paths.length) :
    ∃ (Q : Transaction) (π : Equiv.Perm (Fin r)),
      Q.IsTransaction S ∧ Q.IsCrooked S.sites ∧
      Q.paths.length = r ∧
      π ⟨0, by omega⟩ ≠ ⟨r - 1, by omega⟩ ∧
      π ⟨r - 1, by omega⟩ ≠ ⟨0, by omega⟩ ∧
      (Q.paths.map fun p => (p.first, p.last)) =
        bijectionPairs
          (fun i : Fin r => (P (sel ⟨i.1, by omega⟩)).first)
          (fun j : Fin r => (P (sel ⟨r + j.1, by omega⟩)).first) π ∧
      IsCoterminal Q.paths (List.ofFn fun i : Fin (2 * r) => P (sel i))
        (T.outerSubgraph arcChoice
          (T.fullTrace hR (hN.grounded ⟨6 * r + 7, by omega⟩) (hN.avoids_center ⟨6 * r + 7, by omega⟩))) ∧
      (∀ idx : Fin s, 6 * r + 8 ≤ idx.1 →
        IsCoterminal Q.paths (List.ofFn fun i : Fin (2 * r) => P (sel i))
          (T.outerSubgraph arcChoice
            (T.fullTrace hR (hN.grounded idx) (hN.avoids_center idx))) ∧
        IsCoterminal Q.paths (List.ofFn fun i : Fin (2 * r) => P (sel i))
          (T.outerSubgraph arcChoice
            (T.stdTrack hR (hN.grounded idx) (hN.avoids_center idx)))) := by
  classical
  -- Step 1: Apply `[KTW, Lemma 4.5]` to the first `2r + 6 ≤ 4r` radial paths.
  let P_sub : Fin (2 * r + 6) → Path := fun j => P ⟨j.1, by omega⟩
  have hP_sub_orth : ∀ j : Fin (2 * r + 6), T.IsOrthogonal arcChoice (by omega)
      (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C (P_sub j) :=
    fun j => hP_orth ⟨j.1, by omega⟩
  have hP_sub_disj : ∀ j₁ j₂ : Fin (2 * r + 6), j₁ ≠ j₂ →
      Disjoint {v | v ∈ (P_sub j₁).verts} {v | v ∈ (P_sub j₂).verts} :=
    fun j₁ j₂ hne => hP_disj ⟨j₁.1, by omega⟩ ⟨j₂.1, by omega⟩
      (fun h => hne (Fin.ext (by have := congrArg Fin.val h; exact this)))
  obtain ⟨Q₁, sel₁, hQ₁, hC₁, hQ₁_ge, hQ₁_le, hsel₁_inj, hQ₁_ends, hQ₁_cot⟩ :=
    T.ktw_lemma_4_5 hS hR hCyl arcChoice (by omega : 1 ≤ r) (by omega : 2 * r + 7 ≤ s)
      hN P_sub hP_sub_orth hP_sub_disj hQ₀ hC₀ hord₀
  have hQ₁_len : Q₁.paths.length = r := by
    have h1 : ¬ r ≤ 2 := by omega
    simp only [h1, ↓reduceIte] at hQ₁_le
    omega
  -- Step 2: Extract consecutive ordered boundaries `a_r, b_r` and crooked bijection `π_r` from
  -- `Q₁`.
  have hQ₁_pair := hQ₁.isCrookedPairing hC₁
  obtain ⟨a, b, π, e, hord_ab, hmatch⟩ := IsTwoBankPairing.exists_banks_perm hS.2.1 hQ₁_pair.1
  let ps := Q₁.paths.map fun p => (p.first, p.last)
  have hps_len : ps.length = r := by simp [ps, hQ₁_len]
  let φ : Fin ps.length ≃ Fin r := finEquiv hps_len
  let a_r : Fin r → ℕ := fun i => a (φ.symm i)
  let b_r : Fin r → ℕ := fun j => b (φ.symm j)
  let π_r : Equiv.Perm (Fin r) := (φ.symm.trans π).trans φ
  let e_r : Fin Q₁.paths.length ≃ Fin r := (finEquiv (List.length_map _).symm).trans (e.trans φ)
  have hofFn_a : List.ofFn a_r = List.ofFn a := by
    apply List.ext_getElem (by simp [hQ₁_len])
    intro i hi1 hi2
    simp only [List.getElem_ofFn, a_r, φ, finEquiv]; rfl
  have hofFn_b : List.ofFn b_r = List.ofFn b := by
    apply List.ext_getElem (by simp [hQ₁_len])
    intro i hi1 hi2
    simp only [List.getElem_ofFn, b_r, φ, finEquiv]; rfl
  have hord_r : CyclicSublist (List.ofFn a_r ++ List.ofFn b_r) S.sites := by
    rwa [hofFn_a, hofFn_b]
  have hmatch_r : ∀ k : Fin Q₁.paths.length,
      (Q₁.paths[k].first = a_r (e_r k) ∧ Q₁.paths[k].last = b_r (π_r (e_r k))) ∨
      (Q₁.paths[k].first = b_r (π_r (e_r k)) ∧ Q₁.paths[k].last = a_r (e_r k)) := by
    intro k
    have hk_lt : k.1 < ps.length := by simp [ps, k.2]
    let kp : Fin ps.length := ⟨k.1, hk_lt⟩
    have hk := hmatch kp
    have hps_k : ps[kp] = (Q₁.paths[k].first, Q₁.paths[k].last) := by
      simp [ps, kp]
    rw [hps_k] at hk
    have ha_eq : a_r (e_r k) = a (e kp) := by
      simp [a_r, e_r, φ, finEquiv, kp]
    have hb_eq : b_r (π_r (e_r k)) = b (π (e kp)) := by
      simp [b_r, π_r, e_r, φ, finEquiv, kp]
    rw [ha_eq, hb_eq]
    exact hk
  -- Deduce `π_r 0 ≠ r - 1 ∧ π_r (r - 1) ≠ 0` via `Transaction.isCrooked_bijection_iff`.
  have hπ_crooked : π_r ⟨0, by omega⟩ ≠ ⟨r - 1, by omega⟩ ∧ π_r ⟨r - 1, by omega⟩ ≠ ⟨0, by omega⟩ := by
    refine (Transaction.isCrooked_bijection_iff (by omega : 2 ≤ r) hS.2.1 a_r b_r hord_r π_r Q₁ ?_).mp hC₁
    have hnd_ab := hord_r.nodup hS.2.1
    have hnd_a := (List.nodup_append.mp hnd_ab).1
    have ha_inj : Function.Injective a_r := fun i j hij => by
      have hget : (List.ofFn a_r)[i.1]'(by simp) = (List.ofFn a_r)[j.1]'(by simp) := by simpa using hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd_a).mp hget)
    have hab_ne : ∀ i j : Fin r, a_r i ≠ b_r j := fun i j =>
      (List.nodup_append.mp hnd_ab).2.2 _ (List.mem_ofFn.mpr ⟨i, rfl⟩) _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
    have hnd1 : (Q₁.paths.map fun p => s(p.first, p.last)).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i j hij
      have hi : i.1 < Q₁.paths.length := by simpa using i.2
      have hj : j.1 < Q₁.paths.length := by simpa using j.2
      let ifin : Fin Q₁.paths.length := ⟨i.1, hi⟩
      let jfin : Fin Q₁.paths.length := ⟨j.1, hj⟩
      simp only [List.getElem_map] at hij
      have hmi := hmatch_r ifin
      have hmj := hmatch_r jfin
      have hsi : s((Q₁.paths[i.1]'hi).first, (Q₁.paths[i.1]'hi).last) =
          s(a_r (e_r ifin), b_r (π_r (e_r ifin))) := by
        simp only [ifin, Fin.getElem_fin] at hmi
        rcases hmi with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, Sym2.eq_swap]
      have hsj : s((Q₁.paths[j.1]'hj).first, (Q₁.paths[j.1]'hj).last) =
          s(a_r (e_r jfin), b_r (π_r (e_r jfin))) := by
        simp only [jfin, Fin.getElem_fin] at hmj
        rcases hmj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, Sym2.eq_swap]
      have heq : s(a_r (e_r ifin), b_r (π_r (e_r ifin))) =
          s(a_r (e_r jfin), b_r (π_r (e_r jfin))) := hsi.symm.trans (hij.trans hsj)
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨ha, _⟩ | ⟨hab, _⟩
      · have he_eq : ifin = jfin := e_r.injective (ha_inj ha)
        exact Fin.ext (by have := congrArg Fin.val he_eq; exact this)
      · exact (hab_ne _ _ hab).elim
    have hnd2 : ((bijectionPairs a_r b_r π_r).map fun p => s(p.1, p.2)).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i j hij
      have hi : i.1 < r := by simpa [bijectionPairs] using i.2
      have hj : j.1 < r := by simpa [bijectionPairs] using j.2
      simp only [bijectionPairs, List.getElem_map, List.getElem_ofFn, Sym2.eq_iff] at hij
      rcases hij with ⟨ha, _⟩ | ⟨hab, _⟩
      · have heq := ha_inj ha
        exact Fin.ext (by have := congrArg Fin.val heq; exact this)
      · exact (hab_ne _ _ hab).elim
    rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
    intro x
    simp only [List.mem_map, bijectionPairs, List.mem_ofFn]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
      let kf : Fin Q₁.paths.length := ⟨k, hk⟩
      refine ⟨(a_r (e_r kf), b_r (π_r (e_r kf))), ⟨e_r kf, rfl⟩, ?_⟩
      have hmk := hmatch_r kf
      simp only [kf, Fin.getElem_fin] at hmk
      rcases hmk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · dsimp only; rw [h1, h2]
      · dsimp only; rw [h1, h2, Sym2.eq_swap]
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      let k := e_r.symm q
      refine ⟨Q₁.paths[k], List.getElem_mem k.2, ?_⟩
      have hmk := hmatch_r k
      simp only [k, Equiv.apply_symm_apply] at hmk
      rcases hmk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, Sym2.eq_swap]
  -- Step 3: Orient `Q₁` as `Q_ord : Fin r → Path` with `first = a_r q`, `last = b_r (π_r q)`,
  -- and index the `2r` old radial paths in cyclic order `a_r ++ b_r`.
  have hne_a_b : ∀ i j : Fin r, a_r i ≠ b_r j := fun i j =>
    (List.nodup_append.mp (hord_r.nodup hS.2.1)).2.2 _ (List.mem_ofFn.mpr ⟨i, rfl⟩) _
      (List.mem_ofFn.mpr ⟨j, rfl⟩)
  let Q_ord : Fin r → Path := fun q =>
    if Q₁.paths[e_r.symm q].first = a_r q then Q₁.paths[e_r.symm q]
    else Q₁.paths[e_r.symm q].reverse
  have hQ_ord_path : ∀ q : Fin r,
      (Q_ord q).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      ∀ v ∈ (Q_ord q).inner, v ∉ S.sites := by
    intro q
    have hpk := hQ₁.1 _ (List.getElem_mem (e_r.symm q).2)
    dsimp only [Q_ord]
    split_ifs
    · exact hpk
    · exact ⟨Path.reverse_isPathIn hpk.1, fun v hv => hpk.2 v ((path_reverse_inner' v).mp hv)⟩
  have hQ_ord_verts : ∀ q : Fin r, ∀ v, v ∈ (Q_ord q).verts ↔ v ∈ Q₁.paths[e_r.symm q].verts := by
    intro q v; dsimp only [Q_ord]; split_ifs
    · exact Iff.rfl
    · exact List.mem_reverse
  have hQ_ord_edges : ∀ q : Fin r, ∀ e, e ∈ (Q_ord q).edges ↔ e ∈ Q₁.paths[e_r.symm q].edges := by
    intro q e; dsimp only [Q_ord]; split_ifs
    · exact Iff.rfl
    · exact List.mem_reverse
  have hQ_ord_disj : ∀ q₁ q₂ : Fin r, q₁ ≠ q₂ →
      Disjoint {v | v ∈ (Q_ord q₁).verts} {v | v ∈ (Q_ord q₂).verts} := by
    intro q₁ q₂ hne
    rw [Set.disjoint_left]
    intro v hv1 hv2
    exact hQ₁.2.1 (e_r.symm q₁) (e_r.symm q₂) (fun h => hne (e_r.symm.injective h)) v
      ((hQ_ord_verts q₁ v).mp hv1) ((hQ_ord_verts q₂ v).mp hv2)
  have hQ_ord_ends : ∀ q : Fin r, (Q_ord q).first = a_r q ∧ (Q_ord q).last = b_r (π_r q) := by
    intro q
    have hmk := hmatch_r (e_r.symm q)
    simp only [Equiv.apply_symm_apply] at hmk
    have hne_v := (hQ₁.1 _ (List.getElem_mem (e_r.symm q).2)).1.1
    dsimp only [Q_ord]
    split_ifs with hf
    · rcases hmk with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact ⟨h1, h2⟩
      · exact (hne_a_b q (π_r q) (hf.symm.trans h1)).elim
    · rcases hmk with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact (hf h1).elim
      · exact ⟨(path_reverse_first' hne_v).trans h2, (path_reverse_last' hne_v).trans h1⟩
  let v_old : Fin (2 * r) → ℕ := fun u =>
    if h : u.1 < r then a_r ⟨u.1, h⟩ else b_r ⟨u.1 - r, by omega⟩
  have hv_old_ends : ∀ u : Fin (2 * r), ∃ t : Fin (2 * Q₁.paths.length),
      v_old u = (P_sub (sel₁ t)).first := by
    intro u
    rw [← hQ₁_ends]
    rw [Transaction.ends, List.mem_flatMap]
    dsimp only [v_old]
    split_ifs with hu
    · let q : Fin r := ⟨u.1, hu⟩
      refine ⟨Q₁.paths[e_r.symm q], List.getElem_mem (e_r.symm q).2, ?_⟩
      have hmk := hmatch_r (e_r.symm q); simp only [Equiv.apply_symm_apply] at hmk
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases hmk with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl h1.symm
      · exact Or.inr h2.symm
    · let q : Fin r := π_r.symm ⟨u.1 - r, by omega⟩
      refine ⟨Q₁.paths[e_r.symm q], List.getElem_mem (e_r.symm q).2, ?_⟩
      have hmk := hmatch_r (e_r.symm q); simp only [Equiv.apply_symm_apply, q] at hmk
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases hmk with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Or.inr h2.symm
      · exact Or.inl h1.symm
  choose tOf htOf using hv_old_ends
  let oldSel : Fin (2 * r) → Fin (4 * r) := fun u => ⟨(sel₁ (tOf u)).1, by omega⟩
  have holdSel_first : ∀ u : Fin (2 * r), (P (oldSel u)).first = v_old u := fun u =>
    (htOf u).symm
  have hofFn_v_old : List.ofFn v_old = List.ofFn a_r ++ List.ofFn b_r := by
    rw [list_ofFn_append_split v_old]
    congr 1
    · apply List.ext_getElem (by simp)
      intro i hi _; simp [v_old]
    · apply List.ext_getElem (by simp)
      intro j hj _; simp [v_old]
  have hold_cyc : CyclicSublist (List.ofFn fun u : Fin (2 * r) => (P (oldSel u)).first) S.sites := by
    have hfun : (fun u : Fin (2 * r) => (P (oldSel u)).first) = v_old := funext holdSel_first
    rw [hfun, hofFn_v_old]
    exact hord_r
  have htOf_inj : Function.Injective tOf := by
    have hv_nd : (List.ofFn v_old).Nodup := by
      rw [hofFn_v_old]; exact hord_r.nodup hS.2.1
    intro u₁ u₂ heq
    have hv_eq : v_old u₁ = v_old u₂ := (htOf u₁).trans (heq ▸ (htOf u₂).symm)
    have hget : (List.ofFn v_old)[u₁.1]'(by simp) = (List.ofFn v_old)[u₂.1]'(by simp) := by
      simpa using hv_eq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hv_nd).mp hget)
  have htOf_surj : Function.Surjective tOf := by
    let ψ : Fin (2 * Q₁.paths.length) ≃ Fin (2 * r) := finEquiv (by omega)
    have hbij : Function.Bijective (ψ ∘ tOf) :=
      Finite.injective_iff_bijective.mp (ψ.injective.comp htOf_inj)
    intro t
    obtain ⟨u, hu⟩ := hbij.2 (ψ t)
    exact ⟨u, ψ.injective hu⟩
  -- Transfer coterminality of `(Q₁, sel₁)` to `(Q_ord, oldSel)` on `O_{2r+6}^{full}`.
  have hQ_ord_cot : IsCoterminal (List.ofFn Q_ord) (List.ofFn fun u : Fin (2 * r) => P (oldSel u))
      (T.outerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨2 * r + 6, by omega⟩) (hN.avoids_center ⟨2 * r + 6, by omega⟩))) := by
    have hU_Q : unionPaths (List.ofFn Q_ord) = unionPaths Q₁.paths := by
      cases h1 : unionPaths (List.ofFn Q_ord) with | mk V1 E1 =>
      cases h2 : unionPaths Q₁.paths with | mk V2 E2 =>
      have hV : V1 = V2 := by
        have hV1 : V1 = (unionPaths (List.ofFn Q_ord)).verts := by rw [h1]
        have hV2 : V2 = (unionPaths Q₁.paths).verts := by rw [h2]
        rw [hV1, hV2]; ext v; simp only [unionPaths, Set.mem_ofPred_eq, List.mem_ofFn]
        constructor
        · rintro ⟨_, ⟨q, rfl⟩, hv⟩
          exact ⟨Q₁.paths[e_r.symm q], List.getElem_mem _, (hQ_ord_verts q v).mp hv⟩
        · rintro ⟨p, hp, hv⟩
          rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
          refine ⟨Q_ord (e_r ⟨k, hk⟩), ⟨e_r ⟨k, hk⟩, rfl⟩, (hQ_ord_verts _ v).mpr ?_⟩
          simpa using hv
      have hE : E1 = E2 := by
        have hE1 : E1 = (unionPaths (List.ofFn Q_ord)).edges := by rw [h1]
        have hE2 : E2 = (unionPaths Q₁.paths).edges := by rw [h2]
        rw [hE1, hE2]; ext e; simp only [unionPaths, Set.mem_ofPred_eq, List.mem_ofFn]
        constructor
        · rintro ⟨_, ⟨q, rfl⟩, he⟩
          exact ⟨Q₁.paths[e_r.symm q], List.getElem_mem _, (hQ_ord_edges q e).mp he⟩
        · rintro ⟨p, hp, he⟩
          rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
          refine ⟨Q_ord (e_r ⟨k, hk⟩), ⟨e_r ⟨k, hk⟩, rfl⟩, (hQ_ord_edges _ e).mpr ?_⟩
          simpa using he
      rw [hV, hE]
    have hU_R : unionPaths (List.ofFn fun u : Fin (2 * r) => P (oldSel u)) =
        unionPaths (List.ofFn fun t : Fin (2 * Q₁.paths.length) => P_sub (sel₁ t)) := by
      cases h1 : unionPaths (List.ofFn fun u : Fin (2 * r) => P (oldSel u)) with | mk V1 E1 =>
      cases h2 : unionPaths (List.ofFn fun t : Fin (2 * Q₁.paths.length) => P_sub (sel₁ t)) with | mk V2 E2 =>
      have hV : V1 = V2 := by
        have hV1 : V1 = (unionPaths (List.ofFn fun u : Fin (2 * r) => P (oldSel u))).verts := by rw [h1]
        have hV2 : V2 = (unionPaths (List.ofFn fun t : Fin (2 * Q₁.paths.length) => P_sub (sel₁ t))).verts := by rw [h2]
        rw [hV1, hV2]; ext v; simp only [unionPaths, Set.mem_ofPred_eq, List.mem_ofFn]
        constructor
        · rintro ⟨_, ⟨u, rfl⟩, hv⟩; exact ⟨P_sub (sel₁ (tOf u)), ⟨tOf u, rfl⟩, hv⟩
        · rintro ⟨_, ⟨t, rfl⟩, hv⟩
          obtain ⟨u, rfl⟩ := htOf_surj t
          exact ⟨P (oldSel u), ⟨u, rfl⟩, hv⟩
      have hE : E1 = E2 := by
        have hE1 : E1 = (unionPaths (List.ofFn fun u : Fin (2 * r) => P (oldSel u))).edges := by rw [h1]
        have hE2 : E2 = (unionPaths (List.ofFn fun t : Fin (2 * Q₁.paths.length) => P_sub (sel₁ t))).edges := by rw [h2]
        rw [hE1, hE2]; ext e; simp only [unionPaths, Set.mem_ofPred_eq, List.mem_ofFn]
        constructor
        · rintro ⟨_, ⟨u, rfl⟩, he⟩; exact ⟨P_sub (sel₁ (tOf u)), ⟨tOf u, rfl⟩, he⟩
        · rintro ⟨_, ⟨t, rfl⟩, he⟩
          obtain ⟨u, rfl⟩ := htOf_surj t
          exact ⟨P (oldSel u), ⟨u, rfl⟩, he⟩
      rw [hV, hE]
    unfold IsCoterminal Subgraph.AgreesOn
    rw [hU_Q, hU_R]
    exact hQ₁_cot
  -- Step 4: Rotate the `2r` endpoints onto `sel` using `[KTW, Lemma 4.6]` on the shifted nest
  -- starting at `2r + 6` of length `4r + 2` (ending at `6r + 7`).
  let hN_shift := hN.shift (2 * r + 6) (4 * r + 2) (by omega)
  have hP_shift : ∀ c : Fin (4 * r), T.IsOrthogonal arcChoice (by omega)
      (fun k => T.fullTrace hR (hN_shift.grounded k) (hN_shift.avoids_center k))
      (fun k : Fin (4 * r + 2) => C ⟨2 * r + 6 + k.1, by omega⟩) (P c) :=
    fun c => (hP_orth c).shift arcChoice (by omega) hN (2 * r + 6) (4 * r + 2) (by omega) (by omega)
  let pairA : Fin r → Fin (2 * r) := fun q => ⟨q.1, by omega⟩
  let pairB : Fin r → Fin (2 * r) := fun q => ⟨r + (π_r q).1, by omega⟩
  have hQ_ord_ends' : ∀ q : Fin r,
      (Q_ord q).first = (P (oldSel (pairA q))).first ∧
      (Q_ord q).last = (P (oldSel (pairB q))).first := by
    intro q
    rw [holdSel_first, holdSel_first]
    dsimp only [v_old, pairA, pairB]
    simp only [q.2, ↓reduceDIte, show ¬ r + (π_r q).1 < r by omega]
    have hsub : r + (π_r q).1 - r = (π_r q).1 := by omega
    have hq_eq : (⟨r + (π_r q).1 - r, by omega⟩ : Fin r) = π_r q := Fin.ext hsub
    rw [hq_eq]
    exact hQ_ord_ends q
  obtain ⟨Q', hQ'_path, hQ'_disj, hQ'_ends, hQ'_cot⟩ :=
    T.ktw_lemma_4_6 hS hR hCyl arcChoice hN_shift (by omega : 1 ≤ r) (le_refl (4 * r + 2))
      (le_refl (4 * r)) P hP_shift hP_disj oldSel sel hold_cyc hsel_cyc
      Q_ord pairA pairB (fun q h => by have := congrArg Fin.val h; dsimp [pairA, pairB] at this; omega)
      hQ_ord_path hQ_ord_disj hQ_ord_ends' hQ_ord_cot
  -- Step 5: Package `Q := ⟨List.ofFn Q'⟩` and transfer coterminality to every cycle `idx ≥ 6r + 8`.
  let a_new : Fin r → ℕ := fun i => (P (sel ⟨i.1, by omega⟩)).first
  let b_new : Fin r → ℕ := fun j => (P (sel ⟨r + j.1, by omega⟩)).first
  have hord_new : CyclicSublist (List.ofFn a_new ++ List.ofFn b_new) S.sites := by
    rwa [← list_ofFn_append_split (fun i : Fin (2 * r) => (P (sel i)).first)]
  let Q : Transaction := ⟨List.ofFn Q'⟩
  have hQ_map : (Q.paths.map fun p => (p.first, p.last)) = bijectionPairs a_new b_new π_r := by
    apply List.ext_getElem (by simp [Q, bijectionPairs])
    intro i hi1 hi2
    have hi : i < r := by simpa [Q] using hi1
    simp only [Q, bijectionPairs, List.getElem_map, List.getElem_ofFn, a_new, b_new]
    ext
    · exact (hQ'_ends ⟨i, hi⟩).1
    · exact (hQ'_ends ⟨i, hi⟩).2
  have hQ_cp : IsCrookedPairing S.sites (Q.paths.map fun p => (p.first, p.last)) := by
    rw [hQ_map]
    exact (isCrookedPairing_bijection_iff (by omega : 2 ≤ r) hS.2.1 a_new b_new hord_new π_r).mpr hπ_crooked
  have hQ_trans := transaction_of_crookedPairing (S := S) (Ps := Q.paths)
    (fun p hp => by rcases List.mem_ofFn.mp hp with ⟨q, rfl⟩; exact hQ'_path q)
    (fun i j hij v hvi hvj => by
      have hi : i.1 < r := by simpa [Q] using i.2
      have hj : j.1 < r := by simpa [Q] using j.2
      simp only [Q, Fin.getElem_fin, List.getElem_ofFn] at hvi hvj
      exact Set.disjoint_left.mp (hQ'_disj ⟨i.1, hi⟩ ⟨j.1, hj⟩
        (fun h => hij (Fin.ext (by have := congrArg Fin.val h; exact this)))) hvi hvj)
    hQ_cp
  have hcot_6r7 : IsCoterminal Q.paths (List.ofFn fun i : Fin (2 * r) => P (sel i))
      (T.outerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨6 * r + 7, by omega⟩) (hN.avoids_center ⟨6 * r + 7, by omega⟩))) := by
    have hidx : (⟨2 * r + 6 + (4 * r + 1), by omega⟩ : Fin s) = ⟨6 * r + 7, by omega⟩ := by
      ext; dsimp only; omega
    simpa only [Q, hN_shift, IsNest.shift, hidx] using hQ'_cot
  refine ⟨Q, π_r, hQ_trans.1, hQ_trans.2, by simp [Q], hπ_crooked.1, hπ_crooked.2, hQ_map,
    hcot_6r7, fun idx hidx => ?_⟩
  have hlt : (⟨6 * r + 7, by omega⟩ : Fin s) < idx := Fin.mk_lt_mk.mpr (by omega)
  exact ⟨isCoterminal_of_subset hcot_6r7 (hN.fullTrace_outer_anti arcChoice (le_of_lt hlt)),
    isCoterminal_of_subset hcot_6r7 (hN.stdTrack_outer_subset_fullTrace_of_lt arcChoice hlt)⟩

end TracedMap

end

end MinorDecomp
