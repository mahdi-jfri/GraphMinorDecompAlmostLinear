module

public import MinorDecomp.Nest.KTW82
public import MinorDecomp.Nest.Lemma104
public import MinorDecomp.Crooked.Bijection
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 10.5 (Disjoint crossing pairs on a cycle)

This file formalizes the mathematics of **Lemma 10.5** ("Disjoint crossing pairs on a cycle",
`\label{lem:crossing-budget}`, Section 10) of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026):

> Fix integers `p` at least five and `r` at least four. Let `L` be the number of mutually
> consistent crossing pairs we will retain, and define `L = max {4r, 2p^2}`, `B_p(r) = 37^{36L}`.
> The first equality reserves either two groups of `2r` pairs for a handle or `2p^2` pairs for a
> clique minor. The second defines the initial supply for the finite selection argument in the
> proof. Let `t` be an index in the supplied nest. Suppose a transaction follows orthogonal radial
> paths outside `C_t`, and there are `4p^2 + 1` more cycles. If it contains `B_p(r)` disjoint
> crossing pairs, then the graph contains `K_p` as a minor or a subfamily forms a thickness-`r`
> handle or crosscap, following its own radial paths outside `C_{t+1}`. Given any first vertex on
> the circle, the selected pairing reads `AA` or `ABA^R B^R` from that vertex after unused ends
> are skipped.

## Main definitions and results
* `crossingBudget p r`: `37 ^ (36 * max (4 * r) (2 * p ^ 2))`.
* `PathsCross Ω P Q`: two paths whose ends alternate along the cyclic order `Ω`.
* `interleaveCode` and `pairRecord`: the `6` interleavings of two ordered pairs on a line and
  the `36 = 6 × 6` combined interleaving records across two boundaries.
* `ramseyExtract` and `ramsey_monochromatic_pairs`: the `36L`-step greedy monochromatic-record
  extraction from `37^{36L}` pairs.
* `IsCrosscapLetter Ω s₀ As` and `IsHandleLetter Ω s₀ As Bs`: endpoint patterns reading `AA`
  or `ABA^R B^R` clockwise from a given first society vertex `s₀`.
* `TracedMap.lemma_10_5`: full proof of Lemma 10.5 (using
  `[KTW, Corollary 8.2]`).
-/

namespace MinorDecomp

/-! ## 1. Definitions: budget, crossing paths, interleaving records, and genus letters -/

@[expose] public section

/-- The threshold `B_p(r) = 37^{36 L}` with `L = max (4 * r) (2 * p ^ 2)` of Lemma 10.5. -/
def crossingBudget (p r : ℕ) : ℕ :=
  37 ^ (36 * max (4 * r) (2 * p ^ 2))

/-- Two paths *cross* in a society with boundary order `Ω` when their four ends alternate in the
cyclic order of `Ω`. -/
def PathsCross (Ω : List ℕ) (P Q : Path) : Prop :=
  CyclicSublist [P.first, Q.first, P.last, Q.last] Ω ∨
  CyclicSublist [P.first, Q.last, P.last, Q.first] Ω

/-- The `6 = C(4, 2)` relative orderings ("interleavings") of two disjoint ordered pairs
`(a₁ < b₁)` and `(a₂ < b₂)` on a line:
* `0`: `a₁ < b₁ < a₂ < b₂`
* `1`: `a₁ < a₂ < b₁ < b₂`
* `2`: `a₁ < a₂ < b₂ < b₁`
* `3`: `a₂ < a₁ < b₁ < b₂`
* `4`: `a₂ < a₁ < b₂ < b₁`
* `5`: `a₂ < b₂ < a₁ < b₁` -/
def interleaveCode (a₁ b₁ a₂ b₂ : ℕ) : Fin 6 :=
  if b₁ < a₂ then ⟨0, by omega⟩
  else if b₂ < a₁ then ⟨5, by omega⟩
  else if a₁ < a₂ then
    if b₁ < b₂ then ⟨1, by omega⟩
    else ⟨2, by omega⟩
  else
    if b₁ < b₂ then ⟨3, by omega⟩
    else ⟨4, by omega⟩

/-- The `36 = 6 × 6` combined interleaving record of two crossing pairs across two boundaries. -/
def pairRecord (x₁a x₁b y₁a y₁b x₂a x₂b y₂a y₂b : ℕ) : Fin 36 :=
  ⟨(interleaveCode x₁a x₁b x₂a x₂b).1 * 6 + (interleaveCode y₁a y₁b y₂a y₂b).1, by
    have h1 := (interleaveCode x₁a x₁b x₂a x₂b).2
    have h2 := (interleaveCode y₁a y₁b y₂a y₂b).2
    omega⟩

/-- A family `As : Fin r → Path` reads the crosscap letter `AA` starting from `s₀` along `Ω`:
reading `Ω.rotate (Ω.idxOf s₀)` and skipping unused ends yields `x_0, …, x_{r-1}, y_0, …, y_{r-1}`
where `As i` has ends `{x i, y i}`. -/
def IsCrosscapLetter (Ω : List ℕ) (s₀ : ℕ) {r : ℕ} (As : Fin r → Path) : Prop :=
  ∃ x y : Fin r → ℕ,
    (∀ i : Fin r, ((As i).first = x i ∧ (As i).last = y i) ∨
      ((As i).first = y i ∧ (As i).last = x i)) ∧
    (List.ofFn x ++ List.ofFn y).Sublist (Ω.rotate (Ω.idxOf s₀))

/-- Two families `As, Bs : Fin r → Path` read the handle letter `ABA^R B^R` starting from `s₀`
along `Ω`: reading `Ω.rotate (Ω.idxOf s₀)` and skipping unused ends yields
`xa_0, …, xa_{r-1}, xb_0, …, xb_{r-1}, ya_{r-1}, …, ya_0, yb_{r-1}, …, yb_0` where `As i` has ends
`{xa i, ya i}` and `Bs i` has ends `{xb i, yb i}`. -/
def IsHandleLetter (Ω : List ℕ) (s₀ : ℕ) {r : ℕ} (As Bs : Fin r → Path) : Prop :=
  ∃ xa ya xb yb : Fin r → ℕ,
    (∀ i : Fin r, ((As i).first = xa i ∧ (As i).last = ya i) ∨
      ((As i).first = ya i ∧ (As i).last = xa i)) ∧
    (∀ i : Fin r, ((Bs i).first = xb i ∧ (Bs i).last = yb i) ∨
      ((Bs i).first = yb i ∧ (Bs i).last = xb i)) ∧
    (List.ofFn xa ++ List.ofFn xb ++ (List.ofFn ya).reverse ++ (List.ofFn yb).reverse).Sublist
      (Ω.rotate (Ω.idxOf s₀))

end

/-! ## 2. Interleaving-code characterization and two-boundary crossing criterion -/

public section

/-- For any two disjoint ordered pairs `(a₁ < b₁)` and `(a₂ < b₂)`, `interleaveCode` recovers the
exact total ordering of the four positions. -/
theorem interleaveCode_spec {a₁ b₁ a₂ b₂ : ℕ}
    (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (h12 : a₁ ≠ a₂) (h1b : a₁ ≠ b₂) (hb2 : b₁ ≠ a₂) (hbb : b₁ ≠ b₂) :
    match (interleaveCode a₁ b₁ a₂ b₂).1 with
    | 0 => a₁ < b₁ ∧ b₁ < a₂ ∧ a₂ < b₂
    | 1 => a₁ < a₂ ∧ a₂ < b₁ ∧ b₁ < b₂
    | 2 => a₁ < a₂ ∧ a₂ < b₂ ∧ b₂ < b₁
    | 3 => a₂ < a₁ ∧ a₁ < b₁ ∧ b₁ < b₂
    | 4 => a₂ < a₁ ∧ a₁ < b₂ ∧ b₂ < b₁
    | _ => a₂ < b₂ ∧ b₂ < a₁ ∧ a₁ < b₁ := by
  unfold interleaveCode
  split_ifs <;> simp only <;> omega

/-- Two pairs have the same `interleaveCode` iff they agree on all four cross-comparisons. -/
theorem interleaveCode_comparisons {a₁ b₁ a₂ b₂ a₁' b₁' a₂' b₂' : ℕ}
    (h1 : a₁ < b₁) (h2 : a₂ < b₂) (hd1 : a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₁ ≠ b₂)
    (h1' : a₁' < b₁') (h2' : a₂' < b₂') (hd2 : a₁' ≠ a₂' ∧ a₁' ≠ b₂' ∧ b₁' ≠ a₂' ∧ b₁' ≠ b₂')
    (heq : interleaveCode a₁ b₁ a₂ b₂ = interleaveCode a₁' b₁' a₂' b₂') :
    (a₁ < a₂ ↔ a₁' < a₂') ∧ (b₁ < b₂ ↔ b₁' < b₂') ∧
    (a₁ < b₂ ↔ a₁' < b₂') ∧ (b₁ < a₂ ↔ b₁' < a₂') := by
  have hs1 := interleaveCode_spec h1 h2 hd1.1 hd1.2.1 hd1.2.2.1 hd1.2.2.2
  have hs2 := interleaveCode_spec h1' h2' hd2.1 hd2.2.1 hd2.2.2.1 hd2.2.2.2
  have hv : (interleaveCode a₁ b₁ a₂ b₂).1 = (interleaveCode a₁' b₁' a₂' b₂').1 :=
    congrArg Fin.val heq
  rw [← hv] at hs2
  have hlt := (interleaveCode a₁ b₁ a₂ b₂).2
  generalize (interleaveCode a₁ b₁ a₂ b₂).1 = c at hs1 hs2 hlt
  match c with
  | 0 => simp only at hs1 hs2; exact ⟨by omega, by omega, by omega, by omega⟩
  | 1 => simp only at hs1 hs2; exact ⟨by omega, by omega, by omega, by omega⟩
  | 2 => simp only at hs1 hs2; exact ⟨by omega, by omega, by omega, by omega⟩
  | 3 => simp only at hs1 hs2; exact ⟨by omega, by omega, by omega, by omega⟩
  | 4 => simp only at hs1 hs2; exact ⟨by omega, by omega, by omega, by omega⟩
  | 5 => simp only at hs1 hs2; exact ⟨by omega, by omega, by omega, by omega⟩

private theorem cyclicSublist_rotate_right {xs Ω : List ℕ} (h : CyclicSublist xs Ω) (k : ℕ) :
    CyclicSublist xs (Ω.rotate k) := by
  rcases h with ⟨m, hsub⟩
  by_cases hlen : Ω.length = 0
  · have hnil : Ω = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil; exact ⟨0, by simpa using hsub⟩
  · refine ⟨(m + Ω.length - k % Ω.length), ?_⟩
    rw [List.rotate_rotate]
    have hmod : (k + (m + Ω.length - k % Ω.length)) % Ω.length = m % Ω.length := by
      have hk : k % Ω.length < Ω.length := Nat.mod_lt k (Nat.pos_of_ne_zero hlen)
      have hle : k % Ω.length ≤ k := Nat.mod_le k Ω.length
      have h1 : k + (m + Ω.length - k % Ω.length) = (k - k % Ω.length) + m + Ω.length := by omega
      have h2 : k - k % Ω.length = Ω.length * (k / Ω.length) := by
        have := Nat.div_add_mod k Ω.length; omega
      rw [h1, h2, Nat.add_mod_right, Nat.mul_add_mod]
    rw [← List.rotate_mod, hmod, List.rotate_mod]
    exact hsub

private theorem append_sublist_split {α : Type*} {a b l : List α} (h : (a ++ b).Sublist l) :
    ∃ l₁ l₂, l = l₁ ++ l₂ ∧ a.Sublist l₁ ∧ b.Sublist l₂ := by
  induction a generalizing l with
  | nil => exact ⟨[], l, rfl, List.nil_sublist _, h⟩
  | cons x xs ih =>
    simp only [List.cons_append] at h
    induction l with
    | nil => cases h
    | cons y ys ihl =>
      cases h with
      | cons _ h' =>
        obtain ⟨l₁, l₂, heq, ha, hb⟩ := ihl h'
        exact ⟨y :: l₁, l₂, by simp [heq], List.Sublist.cons y ha, hb⟩
      | cons_cons _ h' =>
        obtain ⟨l₁, l₂, heq, ha, hb⟩ := ih h'
        exact ⟨x :: l₁, l₂, by simp [heq], List.Sublist.cons_cons x ha, hb⟩

private theorem cyclicSublist_rotate_left_iff {xs Ω : List ℕ} (k : ℕ) :
    CyclicSublist (xs.rotate k) Ω ↔ CyclicSublist xs Ω := by
  have hdir : ∀ (a : List ℕ) (j : ℕ), CyclicSublist a Ω → CyclicSublist (a.rotate j) Ω := by
    intro a j ⟨m, hsub⟩
    by_cases ha : a.length = 0
    · have hnil : a = [] := List.eq_nil_of_length_eq_zero ha
      subst hnil; exact ⟨m, by simp⟩
    · have hrot : a.rotate j = a.drop (j % a.length) ++ a.take (j % a.length) := by
        rw [← List.rotate_mod, List.rotate_eq_drop_append_take (Nat.le_of_lt (Nat.mod_lt j (Nat.pos_of_ne_zero ha)))]
      have hsplit : a = a.take (j % a.length) ++ a.drop (j % a.length) :=
        (List.take_append_drop _ _).symm
      rw [hsplit] at hsub
      obtain ⟨l₁, l₂, heq, hl1, hl2⟩ := append_sublist_split hsub
      refine ⟨m + l₁.length, ?_⟩
      rw [← List.rotate_rotate, heq, List.rotate_append_length_eq, hrot]
      exact hl2.append hl1
  constructor
  · intro h
    by_cases ha : xs.length = 0
    · have hnil : xs = [] := List.eq_nil_of_length_eq_zero ha
      subst hnil; exact ⟨0, List.nil_sublist _⟩
    · have hback : xs = (xs.rotate k).rotate (xs.length - k % xs.length) := by
        rw [List.rotate_rotate]
        have hk : k % xs.length < xs.length := Nat.mod_lt k (Nat.pos_of_ne_zero ha)
        have h1 : (k + (xs.length - k % xs.length)) % xs.length = 0 := by
          have h2 : k + (xs.length - k % xs.length) = xs.length * (k / xs.length + 1) := by
            have := Nat.div_add_mod k xs.length; rw [Nat.mul_succ]; omega
          rw [h2, Nat.mul_mod_right]
        rw [← List.rotate_mod, h1, List.rotate_zero]
      rw [hback]; exact hdir _ _ h
  · exact hdir xs k

/-- On two consecutive ordered boundaries `bank1 ++ bank2` (`CyclicSublist (bank1 ++ bank2) Ω`), two
paths `P, Q` each with one end on `bank1` and one end on `bank2` (at distinct positions `xP, xQ`
and `yP, yQ`) cross iff `(xP < xQ ↔ yP < yQ)`. -/
theorem pathsCross_between_banks_iff {Ω bank1 bank2 : List ℕ} (hΩ : Ω.Nodup)
    (hord : CyclicSublist (bank1 ++ bank2) Ω)
    {P Q : Path} {xP xQ yP yQ : ℕ}
    (hxP : xP < bank1.length) (hxQ : xQ < bank1.length)
    (hyP : yP < bank2.length) (hyQ : yQ < bank2.length)
    (hP_ends : (P.first = bank1[xP]'hxP ∧ P.last = bank2[yP]'hyP) ∨
               (P.first = bank2[yP]'hyP ∧ P.last = bank1[xP]'hxP))
    (hQ_ends : (Q.first = bank1[xQ]'hxQ ∧ Q.last = bank2[yQ]'hyQ) ∨
               (Q.first = bank2[yQ]'hyQ ∧ Q.last = bank1[xQ]'hxQ))
    (hx_ne : xP ≠ xQ) (hy_ne : yP ≠ yQ) :
    PathsCross Ω P Q ↔ (xP < xQ ↔ yP < yQ) := by
  set xs := bank1 ++ bank2
  have hnd : xs.Nodup := hord.nodup hΩ
  have hmem_xP : bank1[xP]'hxP ∈ xs := List.mem_append_left _ (List.getElem_mem hxP)
  have hmem_xQ : bank1[xQ]'hxQ ∈ xs := List.mem_append_left _ (List.getElem_mem hxQ)
  have hmem_yP : bank2[yP]'hyP ∈ xs := List.mem_append_right _ (List.getElem_mem hyP)
  have hmem_yQ : bank2[yQ]'hyQ ∈ xs := List.mem_append_right _ (List.getElem_mem hyQ)
  have hget_x : ∀ (i : ℕ) (hi : i < bank1.length), xs[i]'(by simp [xs]; omega) = bank1[i]'hi := by
    intro i hi; simp [xs, List.getElem_append_left hi]
  have hget_y : ∀ (j : ℕ) (hj : j < bank2.length),
      xs[bank1.length + j]'(by simp [xs]; omega) = bank2[j]'hj := by
    intro j hj; simp [xs, List.getElem_append_right (Nat.le_add_right bank1.length j)]
  have hsub_of_lt : ∀ (i₁ i₂ i₃ i₄ : ℕ) (h1 : i₁ < xs.length) (h2 : i₂ < xs.length)
      (h3 : i₃ < xs.length) (h4 : i₄ < xs.length),
      i₁ < i₂ → i₂ < i₃ → i₃ < i₄ →
      CyclicSublist [xs[i₁]'h1, xs[i₂]'h2, xs[i₃]'h3, xs[i₄]'h4] Ω := by
    intro i₁ i₂ i₃ i₄ h1 h2 h3 h4 h12 h23 h34
    have hsub : [xs[i₁]'h1, xs[i₂]'h2, xs[i₃]'h3, xs[i₄]'h4].Sublist xs := by
      have hpair : ([i₁, i₂, i₃, i₄] : List ℕ).Pairwise (· < ·) := by simp [h12, h23, h34]; omega
      have hsub_r : [i₁, i₂, i₃, i₄].Sublist (List.range xs.length) := by
        -- Build sublist directly by splitting `List.range xs.length`
        have hstep : ∀ (l : List ℕ) (a : ℕ), l.Pairwise (· < ·) → (∀ z ∈ l, a ≤ z ∧ z < xs.length) →
            l.Sublist (List.range' a (xs.length - a)) := by
          intro l
          induction l with
          | nil => intro _ _ _; exact List.nil_sublist _
          | cons u us ih =>
            intro a hpw hbd
            have hu := hbd u (by simp)
            have hpw_us := (List.pairwise_cons.mp hpw)
            have h1' : xs.length - a = (u - a) + (1 + (xs.length - (u + 1))) := by omega
            rw [h1', ← List.range'_append]
            simp only [Nat.one_mul]
            have htail : (u :: us).Sublist (List.range' (a + (u - a)) (1 + (xs.length - (u + 1)))) := by
              have haeq : a + (u - a) = u := by omega
              have hadd : 1 + (xs.length - (u + 1)) = (xs.length - (u + 1)) + 1 := Nat.add_comm _ _
              rw [haeq, hadd, List.range'_succ]
              exact List.Sublist.cons_cons u (ih (u + 1) hpw_us.2 fun z hz =>
                ⟨by have := hpw_us.1 z hz; omega, (hbd z (List.mem_cons_of_mem _ hz)).2⟩)
            exact htail.trans (List.sublist_append_right _ _)
        simpa [List.range_eq_range'] using hstep [i₁, i₂, i₃, i₄] 0 hpair (by intro z hz; simp at hz; omega)
      have hmap := hsub_r.map (fun idx => xs.getD idx 0)
      have hxs_eq : (List.range xs.length).map (fun idx => xs.getD idx 0) = xs := by
        apply List.ext_getElem (by simp)
        intro i hi _
        rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem xs 0 (by simpa using hi)]
      rw [hxs_eq] at hmap
      simp only [List.map_cons, List.map_nil] at hmap
      rwa [List.getD_eq_getElem xs 0 h1, List.getD_eq_getElem xs 0 h2,
        List.getD_eq_getElem xs 0 h3, List.getD_eq_getElem xs 0 h4] at hmap
    exact (CyclicSublist.of_sublist hsub).trans hord
  -- Helper: if `CyclicSublist [u, v, w, z] Ω` with `u, v, w, z ∈ xs`, then `[u, v, w, z]` is a
  -- cyclic rotation of the sorted order of their indices in `xs`.
  have hcyc_xs : ∀ a b c d : ℕ, a ∈ xs → b ∈ xs → c ∈ xs → d ∈ xs →
      CyclicSublist [a, b, c, d] Ω → CyclicSublist [a, b, c, d] xs := by
    intro a b c d ha hb hc hd hcs
    -- Every element of `[a, b, c, d]` lies in `xs`, and `xs` is a cyclic sublist of `Ω`.
    rcases hord with ⟨k, hxs_sub⟩
    have hcs' : CyclicSublist [a, b, c, d] (Ω.rotate k) := cyclicSublist_rotate_right hcs k
    -- Restrict `Ω.rotate k` to `xs`!
    rcases hcs' with ⟨m, hsub_m⟩
    have hΩk_nd : (Ω.rotate k).Nodup := List.nodup_rotate.mpr hΩ
    -- Use `hxs_sub : xs.Sublist (Ω.rotate k)` and `hsub_m : [a, b, c, d].Sublist ((Ω.rotate k).rotate m)`:
    -- `xs.Sublist (Ω.rotate k)` implies `(xs.rotate m').Sublist ((Ω.rotate k).rotate m)` for some `m'`!
    have hrot_sub : ∀ (l₁ l₂ : List ℕ) (r : ℕ), l₁.Sublist l₂ →
        ∃ r', (l₁.rotate r').Sublist (l₂.rotate r) := by
      intro l₁ l₂ r hsub
      by_cases hl2 : l₂.length = 0
      · have h2 : l₂ = [] := List.eq_nil_of_length_eq_zero hl2
        subst h2; have h1 : l₁ = [] := List.eq_nil_of_sublist_nil hsub
        subst h1; exact ⟨0, by simp⟩
      · have hmod : l₂.rotate r = l₂.drop (r % l₂.length) ++ l₂.take (r % l₂.length) := by
          rw [← List.rotate_mod, List.rotate_eq_drop_append_take (Nat.le_of_lt (Nat.mod_lt r (Nat.pos_of_ne_zero hl2)))]
        have hsplit : l₂ = l₂.take (r % l₂.length) ++ l₂.drop (r % l₂.length) :=
          (List.take_append_drop _ _).symm
        rw [hsplit] at hsub
        rcases List.sublist_append_iff.mp hsub with ⟨p₁, p₂, rfl, hp1, hp2⟩
        refine ⟨p₁.length, ?_⟩
        rw [List.rotate_append_length_eq, hmod]
        exact hp2.append hp1
    obtain ⟨m', hxs_m⟩ := hrot_sub xs (Ω.rotate k) m hxs_sub
    have hnd_rot : ((Ω.rotate k).rotate m).Nodup := List.nodup_rotate.mpr hΩk_nd
    -- Both `[a, b, c, d]` and `xs.rotate m'` are sublists of the same nodup list `(Ω.rotate k).rotate m`,
    -- and every element of `[a, b, c, d]` is in `xs.rotate m'`, so `[a, b, c, d].Sublist (xs.rotate m')`!
    have hsub_of_nodup : ∀ {A B L : List ℕ}, L.Nodup → A.Sublist L → B.Sublist L →
        (∀ z ∈ A, z ∈ B) → A.Sublist B := by
      intro A B L
      induction L generalizing A B with
      | nil =>
        intro _ hA hB _
        rw [List.eq_nil_of_sublist_nil hA]; exact List.nil_sublist _
      | cons x xs' ih =>
        intro hndL hA hB hmem
        have ⟨hx_not, hnd_xs'⟩ := List.nodup_cons.mp hndL
        cases hA with
        | cons _ hA' =>
          cases hB with
          | cons _ hB' => exact ih hnd_xs' hA' hB' hmem
          | cons_cons _ hB' =>
            exact List.Sublist.cons x (ih hnd_xs' hA' hB' fun z hz => by
              have hzb := hmem z hz
              simp only [List.mem_cons] at hzb
              rcases hzb with rfl | hzb
              · exact (hx_not (hA'.subset hz)).elim
              · exact hzb)
        | cons_cons _ hA' =>
          cases hB with
          | cons _ hB' =>
            exact (hx_not (hB'.subset (hmem x (List.mem_cons_self ..)))).elim
          | cons_cons _ hB' =>
            exact List.Sublist.cons_cons x (ih hnd_xs' hA' hB' fun z hz => by
              have hzb := hmem z (List.mem_cons_of_mem _ hz)
              simp only [List.mem_cons] at hzb
              rcases hzb with rfl | hzb
              · exact (hx_not (hA'.subset hz)).elim
              · exact hzb)
    exact ⟨m', hsub_of_nodup hnd_rot hsub_m hxs_m fun z hz => by
      rw [List.mem_rotate]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption⟩
  -- For 4 distinct indices `i₁, i₂, i₃, i₄ < xs.length`, `CyclicSublist [xs[i₁], xs[i₂], xs[i₃], xs[i₄]] xs`
  -- holds iff `(i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ < i₄) ∨ (i₂ < i₃ ∧ i₃ < i₄ ∧ i₄ < i₁) ∨ ...` (4 cyclic shifts)!
  have hcyc4_idx : ∀ {i₁ i₂ i₃ i₄ : ℕ} (h1 : i₁ < xs.length) (h2 : i₂ < xs.length)
      (h3 : i₃ < xs.length) (h4 : i₄ < xs.length),
      CyclicSublist [xs[i₁]'h1, xs[i₂]'h2, xs[i₃]'h3, xs[i₄]'h4] xs →
      (i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ < i₄) ∨ (i₂ < i₃ ∧ i₃ < i₄ ∧ i₄ < i₁) ∨
      (i₃ < i₄ ∧ i₄ < i₁ ∧ i₁ < i₂) ∨ (i₄ < i₁ ∧ i₁ < i₂ ∧ i₂ < i₃) := by
    intro i₁ i₂ i₃ i₄ h1 h2 h3 h4 ⟨r, hsub⟩
    have hpos : 0 < xs.length := by omega
    have hmod : xs.rotate r = xs.drop (r % xs.length) ++ xs.take (r % xs.length) := by
      rw [← List.rotate_mod, List.rotate_eq_drop_append_take (Nat.le_of_lt (Nat.mod_lt r hpos))]
    rw [hmod] at hsub
    rcases List.sublist_append_iff.mp hsub with ⟨p₁, p₂, heq, hp1, hp2⟩
    have hidx_sub : ∀ {a b : ℕ} (ha : a < xs.length) (hb : b < xs.length) (L : List ℕ),
        [xs[a]'ha, xs[b]'hb].Sublist L → L.Sublist xs → a < b := by
      intro a b ha hb L h1' h2'
      have hab : [xs[a]'ha, xs[b]'hb].Sublist xs := h1'.trans h2'
      have hpw : [xs[a]'ha, xs[b]'hb].Pairwise (fun u v => xs.idxOf u < xs.idxOf v) := by
        have hpw_xs : xs.Pairwise (fun u v => xs.idxOf u < xs.idxOf v) := by
          rw [List.pairwise_iff_getElem]
          intro p q hp hq hpq
          rw [List.Nodup.idxOf_getElem hnd p hp, List.Nodup.idxOf_getElem hnd q hq]
          exact hpq
        exact hpw_xs.sublist hab
      have hlt := (List.pairwise_cons.mp hpw).1 (xs[b]'hb) (by simp)
      rwa [List.Nodup.idxOf_getElem hnd a ha, List.Nodup.idxOf_getElem hnd b hb] at hlt
    have hidx_drop_take : ∀ {a b : ℕ} (ha : a < xs.length) (hb : b < xs.length),
        xs[a]'ha ∈ xs.drop (r % xs.length) → xs[b]'hb ∈ xs.take (r % xs.length) → b < a := by
      intro a b ha hb hda htb
      have h1' : r % xs.length ≤ a := by
        rcases List.mem_iff_getElem.mp hda with ⟨d, hd, hdeq⟩
        rw [List.getElem_drop] at hdeq
        have := (List.Nodup.getElem_inj_iff hnd).mp hdeq; omega
      have h2' : b < r % xs.length := by
        rcases List.mem_iff_getElem.mp htb with ⟨d, hd, hdeq⟩
        rw [List.getElem_take] at hdeq
        have := (List.Nodup.getElem_inj_iff hnd).mp hdeq
        have hdlt : d < r % xs.length := by
          have := List.length_take_le (r % xs.length) xs; omega
        omega
      omega
    have hd_sub : (xs.drop (r % xs.length)).Sublist xs := List.drop_sublist _ _
    have ht_sub : (xs.take (r % xs.length)).Sublist xs := List.take_sublist _ _
    -- Case split on `p₁.length ∈ {0, 1, 2, 3, 4}`!
    cases p₁ with
    | nil =>
      simp only [List.nil_append] at heq; subst heq
      left
      exact ⟨hidx_sub h1 h2 _ ((List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))).trans hp2) ht_sub,
        hidx_sub h2 h3 _ ((List.Sublist.cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _)))).trans hp2) ht_sub,
        hidx_sub h3 h4 _ ((List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))))).trans hp2) ht_sub⟩
    | cons u₁ r₁ =>
      cases r₁ with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        right; left
        exact ⟨hidx_sub h2 h3 _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _)) |>.trans hp2) ht_sub,
          hidx_sub h3 h4 _ (List.Sublist.cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))) |>.trans hp2) ht_sub,
          hidx_drop_take h1 h4 (hp1.subset (by simp)) (hp2.subset (by simp))⟩
      | cons u₂ r₂ =>
        cases r₂ with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, rfl, rfl⟩
          right; right; left
          exact ⟨hidx_sub h3 h4 _ hp2 ht_sub,
            hidx_drop_take h1 h4 (hp1.subset (by simp)) (hp2.subset (by simp)),
            hidx_sub h1 h2 _ hp1 hd_sub⟩
        | cons u₃ r₃ =>
          cases r₃ with
          | nil =>
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
            rcases heq with ⟨rfl, rfl, rfl, rfl⟩
            right; right; right
            exact ⟨hidx_drop_take h1 h4 (hp1.subset (by simp)) (hp2.subset (by simp)),
              hidx_sub h1 h2 _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _)) |>.trans hp1) hd_sub,
              hidx_sub h2 h3 _ (List.Sublist.cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))) |>.trans hp1) hd_sub⟩
          | cons u₄ r₄ =>
            cases r₄ with
            | nil =>
              simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
              rcases heq with ⟨rfl, rfl, rfl, rfl, rfl⟩
              left
              exact ⟨hidx_sub h1 h2 _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _)) |>.trans hp1) hd_sub,
                hidx_sub h2 h3 _ (List.Sublist.cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))) |>.trans hp1) hd_sub,
                hidx_sub h3 h4 _ (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _)))) |>.trans hp1) hd_sub⟩
            | cons _ _ =>
              have := congrArg List.length heq; simp at this
  -- Now finish both directions of `PathsCross Ω P Q ↔ (xP < xQ ↔ yP < yQ)`!
  have hlen_xs : xs.length = bank1.length + bank2.length := List.length_append
  have h1 : xP < xs.length := by omega
  have h2 : xQ < xs.length := by omega
  have h3 : bank1.length + yP < xs.length := by omega
  have h4 : bank1.length + yQ < xs.length := by omega
  -- Helper for both orientations of `P` and `Q`:
  have hcross_std :
      (CyclicSublist [xs[xP]'h1, xs[xQ]'h2, xs[bank1.length + yP]'h3, xs[bank1.length + yQ]'h4] Ω ∨
       CyclicSublist [xs[xP]'h1, xs[bank1.length + yQ]'h4, xs[bank1.length + yP]'h3, xs[xQ]'h2] Ω) ↔
      (xP < xQ ↔ yP < yQ) := by
    constructor
    · rintro (hc | hc)
      · have hc' := hcyc4_idx h1 h2 h3 h4 (hcyc_xs _ _ _ _ (List.getElem_mem _) (List.getElem_mem _)
          (List.getElem_mem _) (List.getElem_mem _) hc)
        omega
      · have hc' := hcyc4_idx h1 h4 h3 h2 (hcyc_xs _ _ _ _ (List.getElem_mem _) (List.getElem_mem _)
          (List.getElem_mem _) (List.getElem_mem _) hc)
        omega
    · intro hiff
      by_cases hx : xP < xQ
      · left; exact hsub_of_lt xP xQ (bank1.length + yP) (bank1.length + yQ) h1 h2 h3 h4
          hx (by omega) (by have := hiff.mp hx; omega)
      · right
        have hlt : CyclicSublist [xs[xQ]'h2, xs[xP]'h1, xs[bank1.length + yQ]'h4, xs[bank1.length + yP]'h3] Ω :=
          hsub_of_lt xQ xP (bank1.length + yQ) (bank1.length + yP) h2 h1 h4 h3
            (by omega) (by omega) (by have : ¬ yP < yQ := fun h => hx (hiff.mpr h); omega)
        -- Rotating `[xQ, xP, yQ, yP]` by 1 gives `[xP, yQ, yP, xQ]`!
        have hrot : [xs[xP]'h1, xs[bank1.length + yQ]'h4, xs[bank1.length + yP]'h3, xs[xQ]'h2] =
            [xs[xQ]'h2, xs[xP]'h1, xs[bank1.length + yQ]'h4, xs[bank1.length + yP]'h3].rotate 1 := rfl
        rw [hrot]
        exact (cyclicSublist_rotate_left_iff 1).mpr hlt
  unfold PathsCross
  rcases hP_ends with ⟨hPf, hPl⟩ | ⟨hPf, hPl⟩ <;> rcases hQ_ends with ⟨hQf, hQl⟩ | ⟨hQf, hQl⟩
  · rw [hPf, hPl, hQf, hQl, ← hget_x xP hxP, ← hget_x xQ hxQ, ← hget_y yP hyP, ← hget_y yQ hyQ]
    exact hcross_std
  · rw [hPf, hPl, hQf, hQl, ← hget_x xP hxP, ← hget_x xQ hxQ, ← hget_y yP hyP, ← hget_y yQ hyQ]
    rw [or_comm]; exact hcross_std
  · rw [hPf, hPl, hQf, hQl, ← hget_x xP hxP, ← hget_x xQ hxQ, ← hget_y yP hyP, ← hget_y yQ hyQ]
    have hrot1 : [xs[bank1.length + yP]'h3, xs[xQ]'h2, xs[xP]'h1, xs[bank1.length + yQ]'h4] =
        [xs[xP]'h1, xs[bank1.length + yQ]'h4, xs[bank1.length + yP]'h3, xs[xQ]'h2].rotate 2 := rfl
    have hrot2 : [xs[bank1.length + yP]'h3, xs[bank1.length + yQ]'h4, xs[xP]'h1, xs[xQ]'h2] =
        [xs[xP]'h1, xs[xQ]'h2, xs[bank1.length + yP]'h3, xs[bank1.length + yQ]'h4].rotate 2 := rfl
    rw [hrot1, hrot2, cyclicSublist_rotate_left_iff, cyclicSublist_rotate_left_iff, or_comm]
    exact hcross_std
  · rw [hPf, hPl, hQf, hQl, ← hget_x xP hxP, ← hget_x xQ hxQ, ← hget_y yP hyP, ← hget_y yQ hyQ]
    have hrot1 : [xs[bank1.length + yP]'h3, xs[bank1.length + yQ]'h4, xs[xP]'h1, xs[xQ]'h2] =
        [xs[xP]'h1, xs[xQ]'h2, xs[bank1.length + yP]'h3, xs[bank1.length + yQ]'h4].rotate 2 := rfl
    have hrot2 : [xs[bank1.length + yP]'h3, xs[xQ]'h2, xs[xP]'h1, xs[bank1.length + yQ]'h4] =
        [xs[xP]'h1, xs[bank1.length + yQ]'h4, xs[bank1.length + yP]'h3, xs[xQ]'h2].rotate 2 := rfl
    rw [hrot1, hrot2, cyclicSublist_rotate_left_iff, cyclicSublist_rotate_left_iff]
    exact hcross_std

/-! ## 3. Constructive greedy Ramsey extraction (`37^{36 L}` → `L` monochromatic pairs) -/

/-- Pick a color `c : Fin 36` maximizing `(xs.filter fun j => color i j == c).length`. -/
@[expose] def bestColor (color : ℕ → ℕ → Fin 36) (i : ℕ) (xs : List ℕ) : Fin 36 :=
  (List.finRange 36).foldl
    (fun best c =>
      if (xs.filter fun j => color i j == best).length <
         (xs.filter fun j => color i j == c).length then c else best)
    ⟨0, by omega⟩

theorem bestColor_ge (color : ℕ → ℕ → Fin 36) (i : ℕ) (xs : List ℕ) (c : Fin 36) :
    (xs.filter fun j => color i j == c).length ≤
      (xs.filter fun j => color i j == bestColor color i xs).length := by
  have hfold : ∀ (cs : List (Fin 36)) (init : Fin 36),
      let res := cs.foldl (fun best c =>
        if (xs.filter fun j => color i j == best).length <
           (xs.filter fun j => color i j == c).length then c else best) init
      (xs.filter fun j => color i j == init).length ≤ (xs.filter fun j => color i j == res).length ∧
      ∀ c ∈ cs, (xs.filter fun j => color i j == c).length ≤ (xs.filter fun j => color i j == res).length := by
    intro cs
    induction cs with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by simp at h⟩
    | cons d ds ih =>
      intro init
      dsimp only [List.foldl_cons]
      set next := if (xs.filter fun j => color i j == init).length <
          (xs.filter fun j => color i j == d).length then d else init
      have h1 : (xs.filter fun j => color i j == init).length ≤
          (xs.filter fun j => color i j == next).length := by
        dsimp only [next]; split_ifs <;> omega
      have h2 : (xs.filter fun j => color i j == d).length ≤
          (xs.filter fun j => color i j == next).length := by
        dsimp only [next]; split_ifs <;> omega
      obtain ⟨ih1, ih2⟩ := ih next
      refine ⟨le_trans h1 ih1, fun c hc => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact le_trans h2 ih1
      · exact ih2 c hc'
  exact (hfold (List.finRange 36) ⟨0, by omega⟩).2 c (List.mem_finRange c)

private theorem sum_filter_colors (color : ℕ → ℕ → Fin 36) (i : ℕ) (xs : List ℕ) :
    ((List.finRange 36).map fun c => (xs.filter fun j => color i j == c).length).sum = xs.length := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have hsplit : ∀ (cs : List (Fin 36)), cs.Nodup →
        (cs.map fun c => ((y :: ys).filter fun j => color i j == c).length).sum =
        (cs.map fun c => (ys.filter fun j => color i j == c).length).sum +
        if color i y ∈ cs then 1 else 0 := by
      intro cs
      induction cs with
      | nil => intro _; simp
      | cons d ds ihc =>
        intro hnd
        have ⟨hd_not, hnd'⟩ := List.nodup_cons.mp hnd
        simp only [List.map_cons, List.sum_cons, List.mem_cons]
        rw [ihc hnd', List.filter_cons]
        by_cases hdy : color i y = d
        · simp [hdy, hd_not]; omega
        · have hbeq : (color i y == d) = false := beq_false_of_ne hdy
          simp [hbeq, hdy]; omega
    rw [hsplit (List.finRange 36) (List.nodup_finRange 36), ih]
    simp [List.mem_finRange]

theorem bestColor_lower_bound (color : ℕ → ℕ → Fin 36) (i : ℕ) (xs : List ℕ) :
    xs.length ≤ 36 * (xs.filter fun j => color i j == bestColor color i xs).length := by
  rw [← sum_filter_colors color i xs]
  have hle : ∀ (cs : List (Fin 36)),
      (cs.map fun c => (xs.filter fun j => color i j == c).length).sum ≤
        cs.length * (xs.filter fun j => color i j == bestColor color i xs).length := by
    intro cs
    induction cs with
    | nil => simp
    | cons d ds ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have hd := bestColor_ge color i xs d
      omega
  simpa [List.length_finRange] using hle (List.finRange 36)

/-- Greedy `steps`-round Ramsey chain extraction: at each round, pick the head `i` of the
remaining list, choose `c := bestColor color i rest`, record `(i, c)`, and filter `rest` to
elements with `color i j = c`. -/
@[expose] def ramseyChain (color : ℕ → ℕ → Fin 36) : ℕ → List ℕ → List (ℕ × Fin 36)
  | 0, _ => []
  | _ + 1, [] => []
  | h + 1, i :: rest =>
    let c := bestColor color i rest
    (i, c) :: ramseyChain color h (rest.filter fun j => color i j == c)

theorem ramseyChain_spec (color : ℕ → ℕ → Fin 36) :
    ∀ (h : ℕ) (xs : List ℕ), 37 ^ h ≤ xs.length →
      let ch := ramseyChain color h xs
      ch.length = h ∧
      (ch.map Prod.fst).Sublist xs ∧
      ∀ a (ha : a < ch.length) b (hb : b < ch.length), a < b →
        color (ch[a]'ha).1 (ch[b]'hb).1 = (ch[a]'ha).2 := by
  intro h
  induction h with
  | zero =>
    intro xs _; exact ⟨rfl, List.nil_sublist _, fun a ha => by simp [ramseyChain] at ha⟩
  | succ h ih =>
    intro xs hlen
    cases xs with
    | nil =>
      have : 1 ≤ 37 ^ (h + 1) := Nat.one_le_pow _ _ (by omega)
      simp at hlen
    | cons i rest =>
      dsimp only [ramseyChain]
      set c := bestColor color i rest
      set rest' := rest.filter fun j => color i j == c
      have hrest_len : 37 ^ (h + 1) - 1 ≤ rest.length := by simp at hlen; omega
      have h36 : 36 * 37 ^ h ≤ rest.length := by
        have hpow : 37 ^ (h + 1) = 37 * 37 ^ h := by rw [Nat.pow_succ, Nat.mul_comm]
        have hpos : 1 ≤ 37 ^ h := Nat.one_le_pow _ _ (by omega)
        omega
      have hrest'_len : 37 ^ h ≤ rest'.length := by
        have hb := bestColor_lower_bound color i rest
        dsimp only [rest', c] at hb ⊢
        omega
      obtain ⟨hlen', hsub', hcol'⟩ := ih rest' hrest'_len
      refine ⟨by simp [hlen'], ?_, ?_⟩
      · simp only [List.map_cons]
        exact List.Sublist.cons_cons i (hsub'.trans (List.filter_sublist))
      · intro a ha b hb hab
        cases a with
        | zero =>
          cases b with
          | zero => omega
          | succ b' =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            have hmem : (ramseyChain color h rest')[b']'(by simp at hb; exact hb) ∈
                ramseyChain color h rest' := List.getElem_mem _
            have hmem_fst : ((ramseyChain color h rest')[b']'(by simp at hb; exact hb)).1 ∈ rest' :=
              hsub'.subset (List.mem_map.mpr ⟨_, hmem, rfl⟩)
            have hf := (List.mem_filter.mp hmem_fst).2
            exact beq_iff_eq.mp hf
        | succ a' =>
          cases b with
          | zero => omega
          | succ b' =>
            simp only [List.getElem_cons_succ]
            exact hcol' a' (by simp at ha; exact ha) b' (by simp at hb; exact hb) (by omega)

/-- **Greedy monochromatic-record extraction** (Lemma 10.5):
from any strictly increasing list `xs` of length at least `37 ^ (36 * L)` and any `36`-coloring
of pairs, extract a sublist of length `L` on which every pair `(u < v)` has the same color `c`. -/
theorem ramsey_monochromatic_pairs (color : ℕ → ℕ → Fin 36) (L : ℕ)
    (xs : List ℕ) (hlen : 37 ^ (36 * L) ≤ xs.length) :
    ∃ (c : Fin 36) (ys : List ℕ),
      ys.length = L ∧ ys.Sublist xs ∧
      ∀ a (ha : a < ys.length) b (hb : b < ys.length), a < b →
        color (ys[a]'ha) (ys[b]'hb) = c := by
  set ch := ramseyChain color (36 * L) xs
  obtain ⟨hch_len, hch_sub, hch_col⟩ := ramseyChain_spec color (36 * L) xs hlen
  -- Pick the most frequent color in `ch` (pigeonhole: `36 * L` items in `36` bins → some bin `≥ L`).
  let bestC := (List.finRange 36).foldl
    (fun best c =>
      if (ch.filter fun p => p.2 == best).length <
         (ch.filter fun p => p.2 == c).length then c else best)
    ⟨0, by omega⟩
  have hbest_ge : ∀ c : Fin 36,
      (ch.filter fun p => p.2 == c).length ≤ (ch.filter fun p => p.2 == bestC).length := by
    have hfold : ∀ (cs : List (Fin 36)) (init : Fin 36),
        let res := cs.foldl (fun best c =>
          if (ch.filter fun p => p.2 == best).length <
             (ch.filter fun p => p.2 == c).length then c else best) init
        (ch.filter fun p => p.2 == init).length ≤ (ch.filter fun p => p.2 == res).length ∧
        ∀ c ∈ cs, (ch.filter fun p => p.2 == c).length ≤ (ch.filter fun p => p.2 == res).length := by
      intro cs
      induction cs with
      | nil => intro init; exact ⟨le_refl _, fun _ h => by simp at h⟩
      | cons d ds ih =>
        intro init; dsimp only [List.foldl_cons]
        set next := if (ch.filter fun p => p.2 == init).length <
            (ch.filter fun p => p.2 == d).length then d else init
        have h1 : (ch.filter fun p => p.2 == init).length ≤ (ch.filter fun p => p.2 == next).length := by
          dsimp only [next]; split_ifs <;> omega
        have h2 : (ch.filter fun p => p.2 == d).length ≤ (ch.filter fun p => p.2 == next).length := by
          dsimp only [next]; split_ifs <;> omega
        obtain ⟨ih1, ih2⟩ := ih next
        refine ⟨le_trans h1 ih1, fun c hc => ?_⟩
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact le_trans h2 ih1
        · exact ih2 c hc'
    exact fun c => (hfold (List.finRange 36) ⟨0, by omega⟩).2 c (List.mem_finRange c)
  have hsum : ((List.finRange 36).map fun c => (ch.filter fun p => p.2 == c).length).sum = ch.length := by
    generalize ch = ch'
    induction ch' with
    | nil => simp
    | cons y ys ih =>
      have hsplit : ∀ (cs : List (Fin 36)), cs.Nodup →
          (cs.map fun c => ((y :: ys).filter fun p => p.2 == c).length).sum =
          (cs.map fun c => (ys.filter fun p => p.2 == c).length).sum +
          if y.2 ∈ cs then 1 else 0 := by
        intro cs
        induction cs with
        | nil => intro _; simp
        | cons d ds ihc =>
          intro hnd
          have ⟨hd_not, hnd'⟩ := List.nodup_cons.mp hnd
          simp only [List.map_cons, List.sum_cons, List.mem_cons]
          rw [ihc hnd', List.filter_cons]
          by_cases hdy : y.2 = d
          · simp [hdy, hd_not]; omega
          · have hbeq : (y.2 == d) = false := beq_false_of_ne hdy
            simp [hbeq, hdy]; omega
      rw [hsplit (List.finRange 36) (List.nodup_finRange 36), ih]
      simp [List.mem_finRange]
  have hle_sum : ch.length ≤ 36 * (ch.filter fun p => p.2 == bestC).length := by
    rw [← hsum]
    have hle : ∀ (cs : List (Fin 36)),
        (cs.map fun c => (ch.filter fun p => p.2 == c).length).sum ≤
          cs.length * (ch.filter fun p => p.2 == bestC).length := by
      intro cs
      induction cs with
      | nil => simp
      | cons d ds ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have := hbest_ge d; omega
    simpa [List.length_finRange] using hle (List.finRange 36)
  have hfilt_ge : L ≤ (ch.filter fun p => p.2 == bestC).length := by rw [hch_len] at hle_sum; omega
  let sub := (ch.filter fun p => p.2 == bestC).take L
  refine ⟨bestC, sub.map Prod.fst, by simp [sub, hfilt_ge], ?_, ?_⟩
  · have h1 : sub.Sublist ch := (List.take_sublist L _).trans List.filter_sublist
    exact (h1.map Prod.fst).trans hch_sub
  · -- Sublist preserves order of indices in `ch`!
    have hsub_ch : sub.Sublist ch := (List.take_sublist L _).trans List.filter_sublist
    have hsub_idx : ∀ {A B : List (ℕ × Fin 36)}, A.Sublist B →
        ∀ (a : ℕ) (ha : a < A.length) (b : ℕ) (hb : b < A.length), a < b →
        ∃ (ia : ℕ) (hia : ia < B.length) (ib : ℕ) (hib : ib < B.length),
          ia < ib ∧ B[ia]'hia = A[a]'ha ∧ B[ib]'hib = A[b]'hb := by
      intro A B hsub
      induction hsub with
      | slnil => intro a ha; simp at ha
      | @cons l₁ l₂ x _ ih =>
        intro a ha b hb hab
        obtain ⟨ia, hia, ib, hib, hlt, e1, e2⟩ := ih a ha b hb hab
        exact ⟨ia + 1, Nat.succ_lt_succ hia, ib + 1, Nat.succ_lt_succ hib, by omega, e1, e2⟩
      | @cons_cons l₁ l₂ x hsub' ih =>
        intro a ha b hb hab
        cases a with
        | zero =>
          cases b with
          | zero => omega
          | succ b' =>
            have hmem : l₁[b']'(by simp at hb; exact hb) ∈ l₂ :=
              hsub'.subset (List.getElem_mem _)
            rcases List.mem_iff_getElem.mp hmem with ⟨ib, hib, heq⟩
            exact ⟨0, by simp, ib + 1, Nat.succ_lt_succ hib, by omega, rfl, heq⟩
        | succ a' =>
          cases b with
          | zero => omega
          | succ b' =>
            obtain ⟨ia, hia, ib, hib, hlt, e1, e2⟩ :=
              ih a' (by simp at ha; exact ha) b' (by simp at hb; exact hb) (by omega)
            exact ⟨ia + 1, Nat.succ_lt_succ hia, ib + 1, Nat.succ_lt_succ hib, by omega, e1, e2⟩
    intro a ha b hb hab
    have ha' : a < sub.length := by simpa using ha
    have hb' : b < sub.length := by simpa using hb
    obtain ⟨ia, hia, ib, hib, hlt, e1, e2⟩ := hsub_idx hsub_ch a ha' b hb' hab
    simp only [List.getElem_map]
    have hcol_ab := hch_col ia hia ib hib hlt
    rw [e1, e2] at hcol_ab
    have hmem_a : sub[a]'ha' ∈ ch.filter fun p => p.2 == bestC :=
      (List.take_sublist L _).subset (List.getElem_mem ha')
    have hc_eq : (sub[a]'ha').2 = bestC := beq_iff_eq.mp (List.mem_filter.mp hmem_a).2
    rwa [hc_eq] at hcol_ab

/-! ## 4. Cutting a thickness-`2r` crosscap or handle at an arbitrary first society vertex `s₀` -/

theorem cyclicSublist_rotate_sublist {xs Ω : List ℕ} (h : CyclicSublist xs Ω) (s₀ : ℕ) :
    ∃ rot < xs.length + 1, (xs.rotate rot).Sublist (Ω.rotate (Ω.idxOf s₀)) := by
  have h' : CyclicSublist xs (Ω.rotate (Ω.idxOf s₀)) := cyclicSublist_rotate_right h (Ω.idxOf s₀)
  rcases h' with ⟨k, hsub⟩
  set Ω' := Ω.rotate (Ω.idxOf s₀)
  by_cases hlen : Ω'.length = 0
  · have hnil : Ω' = [] := List.eq_nil_of_length_eq_zero hlen
    rw [hnil] at hsub
    have hxnil : xs = [] := List.eq_nil_of_sublist_nil (by simpa using hsub)
    subst hxnil; exact ⟨0, by simp, List.nil_sublist _⟩
  · have hmod : Ω'.rotate k = Ω'.drop (k % Ω'.length) ++ Ω'.take (k % Ω'.length) := by
      rw [← List.rotate_mod, List.rotate_eq_drop_append_take (Nat.le_of_lt (Nat.mod_lt k (Nat.pos_of_ne_zero hlen)))]
    rw [hmod] at hsub
    rcases List.sublist_append_iff.mp hsub with ⟨p₁, p₂, heq, hp1, hp2⟩
    refine ⟨p₁.length, by have := congrArg List.length heq; simp at this; omega, ?_⟩
    rw [heq, List.rotate_append_length_eq]
    have hback : Ω' = Ω'.take (k % Ω'.length) ++ Ω'.drop (k % Ω'.length) :=
      (List.take_append_drop _ _).symm
    rw [hback]
    exact hp2.append hp1

/-- Cutting a thickness-`2r` crosscap (`X ++ Y` cyclic sublist of `Ω`) at any first society vertex
`s₀` yields a thickness-`r` crosscap reading `AA` starting from `s₀`. -/
theorem cut_crosscap_at_site {Ω : List ℕ} (s₀ : ℕ) {r : ℕ}
    (As : Fin (2 * r) → Path) (X Y : Fin (2 * r) → ℕ)
    (hAs : ∀ i : Fin (2 * r), ((As i).first = X i ∧ (As i).last = Y i) ∨
      ((As i).first = Y i ∧ (As i).last = X i))
    (hcyc : CyclicSublist (List.ofFn X ++ List.ofFn Y) Ω) :
    ∃ f : Fin r → Fin (2 * r), Function.Injective f ∧
      IsCrosscapLetter Ω s₀ (fun i => As (f i)) := by
  obtain ⟨rot, hrot_le, hsub⟩ := cyclicSublist_rotate_sublist hcyc s₀
  set L := List.ofFn X ++ List.ofFn Y
  have hL_len : L.length = 4 * r := by simp [L]; omega
  by_cases hrot_eq : rot = L.length
  · subst hrot_eq
    rw [List.rotate_length] at hsub
    refine ⟨fun i => ⟨i.1, by omega⟩, fun _ _ h => Fin.ext (by have := congrArg Fin.val h; exact this),
      fun i => X ⟨i.1, by omega⟩, fun i => Y ⟨i.1, by omega⟩, fun i => hAs ⟨i.1, by omega⟩, ?_⟩
    have hx : (List.ofFn fun i : Fin r => X ⟨i.1, by omega⟩).Sublist (List.ofFn X) := by
      have : List.ofFn (fun i : Fin r => X ⟨i.1, by omega⟩) = (List.ofFn X).take r := by
        apply List.ext_getElem (by simp; omega)
        intro i hi _; simp
      rw [this]; exact List.take_sublist _ _
    have hy : (List.ofFn fun i : Fin r => Y ⟨i.1, by omega⟩).Sublist (List.ofFn Y) := by
      have : List.ofFn (fun i : Fin r => Y ⟨i.1, by omega⟩) = (List.ofFn Y).take r := by
        apply List.ext_getElem (by simp; omega)
        intro i hi _; simp
      rw [this]; exact List.take_sublist _ _
    exact (hx.append hy).trans hsub
  · have hrot_lt : rot < 4 * r := by omega
    rw [List.rotate_eq_drop_append_take (by omega : rot ≤ L.length)] at hsub
    -- Helper: for any `off + r ≤ 2 * r`, `(List.ofFn fun i : Fin r => Z ⟨off + i.1, _⟩)` is a
    -- sublist of `(List.ofFn Z).drop off` and of `(List.ofFn Z).take (off + r)`.
    have hsub_drop : ∀ (Z : Fin (2 * r) → ℕ) (off : ℕ) (hoff : off + r ≤ 2 * r),
        (List.ofFn fun i : Fin r => Z ⟨off + i.1, by omega⟩).Sublist ((List.ofFn Z).drop off) := by
      intro Z off hoff
      have : List.ofFn (fun i : Fin r => Z ⟨off + i.1, by omega⟩) = ((List.ofFn Z).drop off).take r := by
        apply List.ext_getElem (by simp; omega)
        intro i hi _; simp
      rw [this]; exact List.take_sublist _ _
    have hsub_take : ∀ (Z : Fin (2 * r) → ℕ) (d : ℕ) (hd : r ≤ d) (hd2 : d ≤ 2 * r),
        (List.ofFn fun i : Fin r => Z ⟨i.1, by omega⟩).Sublist ((List.ofFn Z).take d) := by
      intro Z d hd hd2
      have : List.ofFn (fun i : Fin r => Z ⟨i.1, by omega⟩) = ((List.ofFn Z).take d).take r := by
        apply List.ext_getElem (by simp; omega)
        intro i hi _; simp
      rw [this]; exact List.take_sublist _ _
    by_cases hhalf : rot < 2 * r
    · -- Cut inside `X`: `L.drop rot ++ L.take rot = (X.drop rot ++ Y) ++ X.take rot`.
      have hdrop : L.drop rot = (List.ofFn X).drop rot ++ List.ofFn Y := by
        simp [L, List.drop_append_of_le_length (show rot ≤ (List.ofFn X).length by simp; omega)]
      have htake : L.take rot = (List.ofFn X).take rot := by
        simp [L, List.take_append_of_le_length (show rot ≤ (List.ofFn X).length by simp; omega)]
      rw [hdrop, htake] at hsub
      by_cases hr_le : r ≤ rot
      · -- Keep `0 .. r - 1`: `Y[0..r) ++ X[0..r) ⊆ Y ++ X.take rot ⊆ L.drop rot ++ L.take rot`.
        refine ⟨fun i => ⟨i.1, by omega⟩, fun _ _ h => Fin.ext (by have := congrArg Fin.val h; exact this),
          fun i => Y ⟨i.1, by omega⟩, fun i => X ⟨i.1, by omega⟩,
          fun i => (hAs ⟨i.1, by omega⟩).symm, ?_⟩
        have hy : (List.ofFn fun i : Fin r => Y ⟨i.1, by omega⟩).Sublist (List.ofFn Y) :=
          (hsub_take Y (2 * r) (by omega) (le_refl _)).trans (List.take_sublist _ _)
        have hx := hsub_take X rot hr_le (by omega)
        exact ((hy.append hx).trans (by
          rw [List.append_assoc]; exact List.sublist_append_right _ _)).trans hsub
      · -- Keep `rot .. rot + r - 1`: `X[rot..rot+r) ++ Y[rot..rot+r) ⊆ X.drop rot ++ Y`.
        refine ⟨fun i => ⟨rot + i.1, by omega⟩,
          fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega),
          fun i => X ⟨rot + i.1, by omega⟩, fun i => Y ⟨rot + i.1, by omega⟩,
          fun i => hAs ⟨rot + i.1, by omega⟩, ?_⟩
        have hx := hsub_drop X rot (by omega)
        have hy := (hsub_drop Y rot (by omega)).trans (List.drop_sublist _ _)
        exact ((hx.append hy).trans (List.sublist_append_left _ _)).trans hsub
    · -- Cut inside `Y` (`rot = 2r + d`, `d < 2r`): `L.drop rot ++ L.take rot = Y.drop d ++ (X ++ Y.take d)`.
      let d := rot - 2 * r
      have hdrop : L.drop rot = (List.ofFn Y).drop d := by
        dsimp only [L]
        rw [List.drop_append, List.drop_of_length_le (show (List.ofFn X).length ≤ rot by simp; omega)]
        simp [d]
      have htake : L.take rot = List.ofFn X ++ (List.ofFn Y).take d := by
        dsimp only [L]
        rw [List.take_append]
        simp [d, List.take_of_length_le (show (List.ofFn X).length ≤ rot by simp; omega)]
      rw [hdrop, htake] at hsub
      by_cases hr_le : r ≤ d
      · -- Keep `0 .. r - 1`: `X[0..r) ++ Y[0..r) ⊆ X ++ Y.take d`.
        refine ⟨fun i => ⟨i.1, by omega⟩, fun _ _ h => Fin.ext (by have := congrArg Fin.val h; exact this),
          fun i => X ⟨i.1, by omega⟩, fun i => Y ⟨i.1, by omega⟩,
          fun i => hAs ⟨i.1, by omega⟩, ?_⟩
        have hx := (hsub_take X (2 * r) (by omega) (le_refl _)).trans (List.take_sublist _ _)
        have hy := hsub_take Y d hr_le (by omega)
        exact ((hx.append hy).trans (List.sublist_append_right _ _)).trans hsub
      · -- Keep `d .. d + r - 1`: `Y[d..d+r) ++ X[d..d+r) ⊆ Y.drop d ++ X`.
        refine ⟨fun i => ⟨d + i.1, by omega⟩,
          fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega),
          fun i => Y ⟨d + i.1, by omega⟩, fun i => X ⟨d + i.1, by omega⟩,
          fun i => (hAs ⟨d + i.1, by omega⟩).symm, ?_⟩
        have hy := hsub_drop Y d (by omega)
        have hx := (hsub_drop X d (by omega)).trans (List.drop_sublist _ _)
        exact ((hy.append hx).trans (by
          rw [← List.append_assoc]; exact List.sublist_append_left _ _)).trans hsub

/-- Cutting a thickness-`2r` handle (`X1 ++ X2 ++ Y1^R ++ Y2^R` cyclic sublist of `Ω`) at any
first society vertex `s₀` yields a thickness-`r` handle reading `ABA^R B^R` starting from `s₀`. -/
theorem cut_handle_at_site {Ω : List ℕ} (s₀ : ℕ) {r : ℕ}
    (As Bs : Fin (2 * r) → Path) (Xa Ya Xb Yb : Fin (2 * r) → ℕ)
    (hAs : ∀ i : Fin (2 * r), ((As i).first = Xa i ∧ (As i).last = Ya i) ∨
      ((As i).first = Ya i ∧ (As i).last = Xa i))
    (hBs : ∀ i : Fin (2 * r), ((Bs i).first = Xb i ∧ (Bs i).last = Yb i) ∨
      ((Bs i).first = Yb i ∧ (Bs i).last = Xb i))
    (hcyc : CyclicSublist
      (List.ofFn Xa ++ List.ofFn Xb ++ (List.ofFn Ya).reverse ++ (List.ofFn Yb).reverse) Ω) :
    ∃ (swapped : Bool) (fA fB : Fin r → Fin (2 * r)),
      Function.Injective fA ∧ Function.Injective fB ∧
      IsHandleLetter Ω s₀
        (fun i => if swapped then Bs (fA i) else As (fA i))
        (fun i => if swapped then As (fB i) else Bs (fB i)) := by
  -- Helper: reducing to the 4 whole-block rotations of `A ++ B ++ A^R ++ B^R`!
  have hblocks : ∀ (A1 A2 B1 B2 : Fin r → ℕ) (F1 F2 : Fin r → Path),
      (∀ i, ((F1 i).first = A1 i ∧ (F1 i).last = A2 i) ∨ ((F1 i).first = A2 i ∧ (F1 i).last = A1 i)) →
      (∀ i, ((F2 i).first = B1 i ∧ (F2 i).last = B2 i) ∨ ((F2 i).first = B2 i ∧ (F2 i).last = B1 i)) →
      ∀ (caseIdx : Fin 4),
        (match caseIdx.1 with
         | 0 => List.ofFn A1 ++ List.ofFn B1 ++ (List.ofFn A2).reverse ++ (List.ofFn B2).reverse
         | 1 => List.ofFn B1 ++ (List.ofFn A2).reverse ++ (List.ofFn B2).reverse ++ List.ofFn A1
         | 2 => (List.ofFn A2).reverse ++ (List.ofFn B2).reverse ++ List.ofFn A1 ++ List.ofFn B1
         | _ => (List.ofFn B2).reverse ++ List.ofFn A1 ++ List.ofFn B1 ++ (List.ofFn A2).reverse).Sublist
          (Ω.rotate (Ω.idxOf s₀)) →
        ∃ (sw : Bool) (g1 g2 : Fin r → Fin r), Function.Injective g1 ∧ Function.Injective g2 ∧
          IsHandleLetter Ω s₀
            (fun i => if sw then F2 (g1 i) else F1 (g1 i))
            (fun i => if sw then F1 (g2 i) else F2 (g2 i)) := by
    intro A1 A2 B1 B2 F1 F2 hF1 hF2 caseIdx hsub
    let revIdx : Fin r → Fin r := fun i => ⟨r - 1 - i.1, by omega⟩
    have hrev_inj : Function.Injective revIdx := fun i j h => Fin.ext (by
      have := congrArg Fin.val h; dsimp only [revIdx] at this; omega)
    have hofFn_rev : ∀ Z : Fin r → ℕ, List.ofFn (fun i => Z (revIdx i)) = (List.ofFn Z).reverse := by
      intro Z; apply List.ext_getElem (by simp)
      intro i hi _; simp [revIdx, List.getElem_reverse]
    have hofFn_rev2 : ∀ Z : Fin r → ℕ, (List.ofFn fun i => Z (revIdx i)).reverse = List.ofFn Z := by
      intro Z; rw [hofFn_rev, List.reverse_reverse]
    match caseIdx with
    | ⟨0, _⟩ =>
      exact ⟨false, id, id, Function.injective_id, Function.injective_id,
        A1, A2, B1, B2, hF1, hF2, hsub⟩
    | ⟨1, _⟩ =>
      -- `B1 ++ A2^R ++ B2^R ++ A1` = `B1 ++ (A2∘rev) ++ B2^R ++ (A1∘rev)^R`!
      refine ⟨true, id, revIdx, Function.injective_id, hrev_inj,
        B1, B2, fun i => A2 (revIdx i), fun i => A1 (revIdx i), hF2,
        fun i => (hF1 (revIdx i)).symm, ?_⟩
      simpa only [hofFn_rev, List.reverse_reverse] using hsub
    | ⟨2, _⟩ =>
      -- `A2^R ++ B2^R ++ A1 ++ B1` = `(A2∘rev) ++ (B2∘rev) ++ (A1∘rev)^R ++ (B1∘rev)^R`!
      refine ⟨false, revIdx, revIdx, hrev_inj, hrev_inj,
        fun i => A2 (revIdx i), fun i => A1 (revIdx i),
        fun i => B2 (revIdx i), fun i => B1 (revIdx i),
        fun i => (hF1 (revIdx i)).symm, fun i => (hF2 (revIdx i)).symm, ?_⟩
      simpa only [hofFn_rev, List.reverse_reverse] using hsub
    | ⟨3, _⟩ =>
      -- `B2^R ++ A1 ++ B1 ++ A2^R` = `(B2∘rev) ++ A1 ++ (B1∘rev)^R ++ A2^R`!
      refine ⟨true, revIdx, id, hrev_inj, Function.injective_id,
        fun i => B2 (revIdx i), fun i => B1 (revIdx i), A1, A2,
        fun i => (hF2 (revIdx i)).symm, hF1, ?_⟩
      simpa only [hofFn_rev, List.reverse_reverse] using hsub
  -- Split `L = Xa ++ Xb ++ Ya^R ++ Yb^R` at `rot`.
  set b0 := List.ofFn Xa
  set b1 := List.ofFn Xb
  set b2 := (List.ofFn Ya).reverse
  set b3 := (List.ofFn Yb).reverse
  set L := b0 ++ b1 ++ b2 ++ b3
  obtain ⟨rot, hrot_le, hsub⟩ := cyclicSublist_rotate_sublist hcyc s₀
  have hlen0 : b0.length = 2 * r := by simp [b0]
  have hlen1 : b1.length = 2 * r := by simp [b1]
  have hlen2 : b2.length = 2 * r := by simp [b2]
  have hlen3 : b3.length = 2 * r := by simp [b3]
  have hL_len : L.length = 8 * r := by simp [L, hlen0, hlen1, hlen2, hlen3]; omega
  -- Helper: taking `r` consecutive indices `off .. off + r - 1` from a `2r`-family gives sublists
  -- of both `List.ofFn Z` (at `drop off` / `take (off + r)`) and `(List.ofFn Z).reverse`!
  have hsub_fwd_drop : ∀ (Z : Fin (2 * r) → ℕ) (off : ℕ) (hoff : off + r ≤ 2 * r),
      (List.ofFn fun i : Fin r => Z ⟨off + i.1, by omega⟩).Sublist ((List.ofFn Z).drop off) := by
    intro Z off hoff
    have : List.ofFn (fun i : Fin r => Z ⟨off + i.1, by omega⟩) = ((List.ofFn Z).drop off).take r := by
      apply List.ext_getElem (by simp; omega); intro i hi _; simp
    rw [this]; exact List.take_sublist _ _
  have hsub_fwd_take : ∀ (Z : Fin (2 * r) → ℕ) (d : ℕ) (hd : r ≤ d) (hd2 : d ≤ 2 * r),
      (List.ofFn fun i : Fin r => Z ⟨i.1, by omega⟩).Sublist ((List.ofFn Z).take d) := by
    intro Z d hd hd2
    have : List.ofFn (fun i : Fin r => Z ⟨i.1, by omega⟩) = ((List.ofFn Z).take d).take r := by
      apply List.ext_getElem (by simp; omega); intro i hi _; simp
    rw [this]; exact List.take_sublist _ _
  have hsub_rev_full : ∀ (Z : Fin (2 * r) → ℕ) (off : ℕ) (hoff : off + r ≤ 2 * r),
      (List.ofFn fun i : Fin r => Z ⟨off + i.1, by omega⟩).reverse.Sublist (List.ofFn Z).reverse := by
    intro Z off hoff
    exact List.reverse_sublist.mpr ((hsub_fwd_drop Z off hoff).trans (List.drop_sublist _ _))
  have hsub_rev_full0 : ∀ (Z : Fin (2 * r) → ℕ),
      (List.ofFn fun i : Fin r => Z ⟨i.1, by omega⟩).reverse.Sublist (List.ofFn Z).reverse := by
    intro Z
    exact List.reverse_sublist.mpr ((hsub_fwd_take Z (2 * r) (by omega) (le_refl _)).trans (List.take_sublist _ _))
  have hsub_rev_drop : ∀ (Z : Fin (2 * r) → ℕ) (d : ℕ) (hd : d + r ≤ 2 * r),
      (List.ofFn fun i : Fin r => Z ⟨i.1, by omega⟩).reverse.Sublist ((List.ofFn Z).reverse.drop d) := by
    intro Z d hd
    -- `((List.ofFn Z).reverse.drop d) = ((List.ofFn Z).take (2r - d)).reverse`!
    have heq : (List.ofFn Z).reverse.drop d = ((List.ofFn Z).take (2 * r - d)).reverse := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simp only [List.getElem_drop, List.getElem_reverse, List.getElem_take, List.getElem_ofFn,
        List.length_ofFn, List.length_take]
      congr 1; apply Fin.ext; dsimp only; omega
    rw [heq]
    exact List.reverse_sublist.mpr (hsub_fwd_take Z (2 * r - d) (by omega) (by omega))
  have hsub_rev_take : ∀ (Z : Fin (2 * r) → ℕ) (d : ℕ) (hd : r ≤ d) (hd2 : d ≤ 2 * r),
      (List.ofFn fun i : Fin r => Z ⟨2 * r - d + i.1, by omega⟩).reverse.Sublist ((List.ofFn Z).reverse.take d) := by
    intro Z d hd hd2
    have heq : (List.ofFn Z).reverse.take d = ((List.ofFn Z).drop (2 * r - d)).reverse := by
      apply List.ext_getElem (by simp; omega)
      intro i hi _
      have hi_lt : i < d := by
        simp only [List.length_take, List.length_reverse, List.length_ofFn] at hi; omega
      simp only [List.getElem_take, List.getElem_reverse, List.getElem_drop, List.getElem_ofFn,
        List.length_ofFn, List.length_drop]
      congr 1; apply Fin.ext; dsimp only; omega
    rw [heq]
    exact List.reverse_sublist.mpr (hsub_fwd_drop Z (2 * r - d) (by omega))
  -- Package helper turning a `hblocks` result into the final goal!
  have hwrap : ∀ (f1 f2 : Fin r → Fin (2 * r)) (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
      (caseIdx : Fin 4),
      (match caseIdx.1 with
       | 0 => List.ofFn (Xa ∘ f1) ++ List.ofFn (Xb ∘ f2) ++ (List.ofFn (Ya ∘ f1)).reverse ++ (List.ofFn (Yb ∘ f2)).reverse
       | 1 => List.ofFn (Xb ∘ f2) ++ (List.ofFn (Ya ∘ f1)).reverse ++ (List.ofFn (Yb ∘ f2)).reverse ++ List.ofFn (Xa ∘ f1)
       | 2 => (List.ofFn (Ya ∘ f1)).reverse ++ (List.ofFn (Yb ∘ f2)).reverse ++ List.ofFn (Xa ∘ f1) ++ List.ofFn (Xb ∘ f2)
       | _ => (List.ofFn (Yb ∘ f2)).reverse ++ List.ofFn (Xa ∘ f1) ++ List.ofFn (Xb ∘ f2) ++ (List.ofFn (Ya ∘ f1)).reverse).Sublist
        (Ω.rotate (Ω.idxOf s₀)) →
      ∃ (swapped : Bool) (fA fB : Fin r → Fin (2 * r)),
        Function.Injective fA ∧ Function.Injective fB ∧
        IsHandleLetter Ω s₀
          (fun i => if swapped then Bs (fA i) else As (fA i))
          (fun i => if swapped then As (fB i) else Bs (fB i)) := by
    intro f1 f2 hf1 hf2 caseIdx hsub'
    obtain ⟨sw, g1, g2, hg1, hg2, hhl⟩ :=
      hblocks (Xa ∘ f1) (Ya ∘ f1) (Xb ∘ f2) (Yb ∘ f2) (As ∘ f1) (Bs ∘ f2)
        (fun i => hAs (f1 i)) (fun i => hBs (f2 i)) caseIdx hsub'
    cases sw
    · exact ⟨false, f1 ∘ g1, f2 ∘ g2, hf1.comp hg1, hf2.comp hg2, hhl⟩
    · exact ⟨true, f2 ∘ g1, f1 ∘ g2, hf2.comp hg1, hf1.comp hg2, hhl⟩
  have hfin_off_inj : ∀ (off : ℕ) (hoff : off + r ≤ 2 * r),
      Function.Injective (fun i : Fin r => (⟨off + i.1, by omega⟩ : Fin (2 * r))) :=
    fun off hoff i j h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
  have hfin_zero_inj : Function.Injective (fun i : Fin r => (⟨i.1, by omega⟩ : Fin (2 * r))) :=
    fun i j h => Fin.ext (by have := congrArg Fin.val h; exact this)
  by_cases hr0 : r = 0
  · subst hr0
    exact ⟨false, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp⟩
  have hrot_mod : ∃ rot' < 8 * r, (L.rotate rot').Sublist (Ω.rotate (Ω.idxOf s₀)) := by
    refine ⟨rot % (8 * r), Nat.mod_lt _ (by omega), ?_⟩
    rwa [← hL_len, List.rotate_mod]
  obtain ⟨rot', hrot'_lt, hsub'⟩ := hrot_mod
  rw [List.rotate_eq_drop_append_take (by omega : rot' ≤ L.length)] at hsub'
  -- Four blocks of length `2r` each: case split on which block `rot'` falls in!
  by_cases hc0 : rot' < 2 * r
  · -- Cut inside `b0 = Xa`: `L.drop rot' ++ L.take rot' = b0.drop rot' ++ b1 ++ b2 ++ b3 ++ b0.take rot'`.
    have heq : L.drop rot' ++ L.take rot' = b0.drop rot' ++ b1 ++ b2 ++ b3 ++ b0.take rot' := by
      have hd : L.drop rot' = b0.drop rot' ++ b1 ++ b2 ++ b3 := by
        simp only [L, List.append_assoc]
        rw [List.drop_append_of_le_length (by omega : rot' ≤ b0.length)]
      have ht : L.take rot' = b0.take rot' := by
        simp only [L, List.append_assoc]
        rw [List.take_append_of_le_length (by omega : rot' ≤ b0.length)]
      rw [hd, ht]
    rw [heq] at hsub'
    by_cases hge : r ≤ rot'
    · -- Case 1 (`b1 ++ b2 ++ b3 ++ b0.take rot'`): keep `0..r` of `A` and `0..r` of `B`.
      apply hwrap (fun i => ⟨i.1, by omega⟩) (fun i => ⟨i.1, by omega⟩)
        hfin_zero_inj hfin_zero_inj ⟨1, by omega⟩
      have s0 := hsub_fwd_take Xa rot' hge (by omega)
      have s1 := (hsub_fwd_take Xb (2 * r) (by omega) (le_refl _)).trans (List.take_sublist _ _)
      have s2 := hsub_rev_full0 Ya
      have s3 := hsub_rev_full0 Yb
      have hall : (List.ofFn (Xb ∘ fun i : Fin r => ⟨i.1, by omega⟩) ++
          (List.ofFn (Ya ∘ fun i : Fin r => ⟨i.1, by omega⟩)).reverse ++
          (List.ofFn (Yb ∘ fun i : Fin r => ⟨i.1, by omega⟩)).reverse ++
          List.ofFn (Xa ∘ fun i : Fin r => ⟨i.1, by omega⟩)).Sublist
          (b1 ++ b2 ++ b3 ++ b0.take rot') :=
        (((s1.append s2).append s3).append s0)
      have hdrop_l : (b1 ++ b2 ++ b3 ++ b0.take rot').Sublist
          (b0.drop rot' ++ b1 ++ b2 ++ b3 ++ b0.take rot') := by
        simp only [List.append_assoc]; exact List.sublist_append_right _ _
      exact (hall.trans hdrop_l).trans hsub'
    · -- Case 0 (`b0.drop rot' ++ b1 ++ b2 ++ b3`): keep `rot'..rot'+r` of `A` and `0..r` of `B`.
      apply hwrap (fun i => ⟨rot' + i.1, by omega⟩) (fun i => ⟨i.1, by omega⟩)
        (hfin_off_inj rot' (by omega)) hfin_zero_inj ⟨0, by omega⟩
      have s0 := hsub_fwd_drop Xa rot' (by omega)
      have s1 := (hsub_fwd_take Xb (2 * r) (by omega) (le_refl _)).trans (List.take_sublist _ _)
      have s2 := hsub_rev_full Ya rot' (by omega)
      have s3 := hsub_rev_full0 Yb
      have hall : (List.ofFn (Xa ∘ fun i : Fin r => ⟨rot' + i.1, by omega⟩) ++
          List.ofFn (Xb ∘ fun i : Fin r => ⟨i.1, by omega⟩) ++
          (List.ofFn (Ya ∘ fun i : Fin r => ⟨rot' + i.1, by omega⟩)).reverse ++
          (List.ofFn (Yb ∘ fun i : Fin r => ⟨i.1, by omega⟩)).reverse).Sublist
          (b0.drop rot' ++ b1 ++ b2 ++ b3) :=
        (((s0.append s1).append s2).append s3)
      exact (hall.trans (List.sublist_append_left _ _)).trans hsub'
  · by_cases hc1 : rot' < 4 * r
    · -- Cut inside `b1 = Xb` (`d = rot' - 2r < 2r`): `b1.drop d ++ b2 ++ b3 ++ b0 ++ b1.take d`.
      let d := rot' - 2 * r
      have heq : L.drop rot' ++ L.take rot' = b1.drop d ++ b2 ++ b3 ++ b0 ++ b1.take d := by
        have h12 : L = (b0 ++ b1) ++ (b2 ++ b3) := by simp [L, List.append_assoc]
        have hlen01 : (b0 ++ b1).length = 4 * r := by simp [hlen0, hlen1]; omega
        have hd : L.drop rot' = b1.drop d ++ b2 ++ b3 := by
          rw [h12, List.drop_append_of_le_length (by omega : rot' ≤ (b0 ++ b1).length),
            List.drop_append, List.drop_of_length_le (show b0.length ≤ rot' by omega)]
          simp [hlen0, d, List.append_assoc]
        have ht : L.take rot' = b0 ++ b1.take d := by
          rw [h12, List.take_append_of_le_length (by omega : rot' ≤ (b0 ++ b1).length),
            List.take_append]
          simp [hlen0, List.take_of_length_le (show b0.length ≤ rot' by omega), d]
        rw [hd, ht]; simp only [List.append_assoc]
      rw [heq] at hsub'
      by_cases hge : r ≤ d
      · -- Case 2 (`b2 ++ b3 ++ b0 ++ b1.take d`): keep `0..r` of `A` and `0..r` of `B`.
        apply hwrap (fun i => ⟨i.1, by omega⟩) (fun i => ⟨i.1, by omega⟩)
          hfin_zero_inj hfin_zero_inj ⟨2, by omega⟩
        have s0 := (hsub_fwd_take Xa (2 * r) (by omega) (le_refl _)).trans (List.take_sublist _ _)
        have s1 := hsub_fwd_take Xb d hge (by omega)
        have s2 := hsub_rev_full0 Ya
        have s3 := hsub_rev_full0 Yb
        have hall : ((List.ofFn (Ya ∘ fun i : Fin r => ⟨i.1, by omega⟩)).reverse ++
            (List.ofFn (Yb ∘ fun i : Fin r => ⟨i.1, by omega⟩)).reverse ++
            List.ofFn (Xa ∘ fun i : Fin r => ⟨i.1, by omega⟩) ++
            List.ofFn (Xb ∘ fun i : Fin r => ⟨i.1, by omega⟩)).Sublist
            (b2 ++ b3 ++ b0 ++ b1.take d) :=
          (((s2.append s3).append s0).append s1)
        have hdrop_l : (b2 ++ b3 ++ b0 ++ b1.take d).Sublist
            (b1.drop d ++ b2 ++ b3 ++ b0 ++ b1.take d) := by
          simp only [List.append_assoc]; exact List.sublist_append_right _ _
        exact (hall.trans hdrop_l).trans hsub'
      · -- Case 1 (`b1.drop d ++ b2 ++ b3 ++ b0`): keep `0..r` of `A` and `d..d+r` of `B`.
        apply hwrap (fun i => ⟨i.1, by omega⟩) (fun i => ⟨d + i.1, by omega⟩)
          hfin_zero_inj (hfin_off_inj d (by omega)) ⟨1, by omega⟩
        have s0 := (hsub_fwd_take Xa (2 * r) (by omega) (le_refl _)).trans (List.take_sublist _ _)
        have s1 := hsub_fwd_drop Xb d (by omega)
        have s2 := hsub_rev_full0 Ya
        have s3 := hsub_rev_full Yb d (by omega)
        have hall : (List.ofFn (Xb ∘ fun i : Fin r => ⟨d + i.1, by omega⟩) ++
            (List.ofFn (Ya ∘ fun i : Fin r => ⟨i.1, by omega⟩)).reverse ++
            (List.ofFn (Yb ∘ fun i : Fin r => ⟨d + i.1, by omega⟩)).reverse ++
            List.ofFn (Xa ∘ fun i : Fin r => ⟨i.1, by omega⟩)).Sublist
            (b1.drop d ++ b2 ++ b3 ++ b0) :=
          (((s1.append s2).append s3).append s0)
        exact (hall.trans (List.sublist_append_left _ _)).trans hsub'
    · by_cases hc2 : rot' < 6 * r
      · -- Cut inside `b2 = Ya^R` (`d = rot' - 4r < 2r`): `b2.drop d ++ b3 ++ b0 ++ b1 ++ b2.take d`.
        let d := rot' - 4 * r
        have heq : L.drop rot' ++ L.take rot' = b2.drop d ++ b3 ++ b0 ++ b1 ++ b2.take d := by
          have hd : L.drop rot' = b2.drop d ++ b3 := by
            have h12 : L = (b0 ++ b1) ++ (b2 ++ b3) := by simp [L, List.append_assoc]
            rw [h12, List.drop_append]
            have hlen01 : (b0 ++ b1).length = 4 * r := by simp [hlen0, hlen1]; omega
            rw [List.drop_of_length_le (by omega), List.nil_append, hlen01,
              List.drop_append_of_le_length (by omega : d ≤ b2.length)]
          have ht : L.take rot' = b0 ++ b1 ++ b2.take d := by
            have h12 : L = (b0 ++ b1) ++ (b2 ++ b3) := by simp [L, List.append_assoc]
            rw [h12, List.take_append]
            have hlen01 : (b0 ++ b1).length = 4 * r := by simp [hlen0, hlen1]; omega
            rw [List.take_of_length_le (by omega), hlen01,
              List.take_append_of_le_length (by omega : d ≤ b2.length)]
          rw [hd, ht]; simp only [List.append_assoc]
        rw [heq] at hsub'
        by_cases hge : r ≤ d
        · -- Case 3 (`b3 ++ b0 ++ b1 ++ b2.take d`): keep `(2r-d)..(2r-d+r)` of `A` and `0..r` of `B`.
          apply hwrap (fun i => ⟨2 * r - d + i.1, by omega⟩) (fun i => ⟨i.1, by omega⟩)
            (hfin_off_inj (2 * r - d) (by omega)) hfin_zero_inj ⟨3, by omega⟩
          have s0 := (hsub_fwd_drop Xa (2 * r - d) (by omega)).trans (List.drop_sublist _ _)
          have s1 := (hsub_fwd_take Xb (2 * r) (by omega) (le_refl _)).trans (List.take_sublist _ _)
          have s2 := hsub_rev_take Ya d hge (by omega)
          have s3 := hsub_rev_full0 Yb
          have hall : ((List.ofFn (Yb ∘ fun i : Fin r => ⟨i.1, by omega⟩)).reverse ++
              List.ofFn (Xa ∘ fun i : Fin r => ⟨2 * r - d + i.1, by omega⟩) ++
              List.ofFn (Xb ∘ fun i : Fin r => ⟨i.1, by omega⟩) ++
              (List.ofFn (Ya ∘ fun i : Fin r => ⟨2 * r - d + i.1, by omega⟩)).reverse).Sublist
              (b3 ++ b0 ++ b1 ++ b2.take d) :=
            (((s3.append s0).append s1).append s2)
          have hdrop_l : (b3 ++ b0 ++ b1 ++ b2.take d).Sublist
              (b2.drop d ++ b3 ++ b0 ++ b1 ++ b2.take d) := by
            simp only [List.append_assoc]; exact List.sublist_append_right _ _
          exact (hall.trans hdrop_l).trans hsub'
        · -- Case 2 (`b2.drop d ++ b3 ++ b0 ++ b1`): keep `0..r` of `A` and `0..r` of `B`.
          apply hwrap (fun i => ⟨i.1, by omega⟩) (fun i => ⟨i.1, by omega⟩)
            hfin_zero_inj hfin_zero_inj ⟨2, by omega⟩
          have s0 := (hsub_fwd_take Xa (2 * r) (by omega) (le_refl _)).trans (List.take_sublist _ _)
          have s1 := (hsub_fwd_take Xb (2 * r) (by omega) (le_refl _)).trans (List.take_sublist _ _)
          have s2 := hsub_rev_drop Ya d (by omega)
          have s3 := hsub_rev_full0 Yb
          have hall : ((List.ofFn (Ya ∘ fun i : Fin r => ⟨i.1, by omega⟩)).reverse ++
              (List.ofFn (Yb ∘ fun i : Fin r => ⟨i.1, by omega⟩)).reverse ++
              List.ofFn (Xa ∘ fun i : Fin r => ⟨i.1, by omega⟩) ++
              List.ofFn (Xb ∘ fun i : Fin r => ⟨i.1, by omega⟩)).Sublist
              (b2.drop d ++ b3 ++ b0 ++ b1) :=
            (((s2.append s3).append s0).append s1)
          exact (hall.trans (List.sublist_append_left _ _)).trans hsub'
      · -- Cut inside `b3 = Yb^R` (`d = rot' - 6r < 2r`): `b3.drop d ++ b0 ++ b1 ++ b2 ++ b3.take d`.
        let d := rot' - 6 * r
        have heq : L.drop rot' ++ L.take rot' = b3.drop d ++ b0 ++ b1 ++ b2 ++ b3.take d := by
          have h012 : (b0 ++ b1 ++ b2).length = 6 * r := by simp [hlen0, hlen1, hlen2]; omega
          have hd : L.drop rot' = b3.drop d := by
            dsimp only [L]; rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, h012]
          have ht : L.take rot' = b0 ++ b1 ++ b2 ++ b3.take d := by
            dsimp only [L]; rw [List.take_append, List.take_of_length_le (by omega), h012]
          rw [hd, ht]; simp only [List.append_assoc]
        rw [heq] at hsub'
        by_cases hge : r ≤ d
        · -- Case 0 (`b0 ++ b1 ++ b2 ++ b3.take d`): keep `0..r` of `A` and `(2r-d)..(2r-d+r)` of `B`.
          apply hwrap (fun i => ⟨i.1, by omega⟩) (fun i => ⟨2 * r - d + i.1, by omega⟩)
            hfin_zero_inj (hfin_off_inj (2 * r - d) (by omega)) ⟨0, by omega⟩
          have s0 := (hsub_fwd_take Xa (2 * r) (by omega) (le_refl _)).trans (List.take_sublist _ _)
          have s1 := (hsub_fwd_drop Xb (2 * r - d) (by omega)).trans (List.drop_sublist _ _)
          have s2 := hsub_rev_full0 Ya
          have s3 := hsub_rev_take Yb d hge (by omega)
          have hall : (List.ofFn (Xa ∘ fun i : Fin r => ⟨i.1, by omega⟩) ++
              List.ofFn (Xb ∘ fun i : Fin r => ⟨2 * r - d + i.1, by omega⟩) ++
              (List.ofFn (Ya ∘ fun i : Fin r => ⟨i.1, by omega⟩)).reverse ++
              (List.ofFn (Yb ∘ fun i : Fin r => ⟨2 * r - d + i.1, by omega⟩)).reverse).Sublist
              (b0 ++ b1 ++ b2 ++ b3.take d) :=
            (((s0.append s1).append s2).append s3)
          have hdrop_l : (b0 ++ b1 ++ b2 ++ b3.take d).Sublist
              (b3.drop d ++ b0 ++ b1 ++ b2 ++ b3.take d) := by
            simp only [List.append_assoc]; exact List.sublist_append_right _ _
          exact (hall.trans hdrop_l).trans hsub'
        · -- Case 3 (`b3.drop d ++ b0 ++ b1 ++ b2`): keep `0..r` of `A` and `0..r` of `B`.
          apply hwrap (fun i => ⟨i.1, by omega⟩) (fun i => ⟨i.1, by omega⟩)
            hfin_zero_inj hfin_zero_inj ⟨3, by omega⟩
          have s0 := (hsub_fwd_take Xa (2 * r) (by omega) (le_refl _)).trans (List.take_sublist _ _)
          have s1 := (hsub_fwd_take Xb (2 * r) (by omega) (le_refl _)).trans (List.take_sublist _ _)
          have s2 := hsub_rev_full0 Ya
          have s3 := hsub_rev_drop Yb d (by omega)
          have hall : ((List.ofFn (Yb ∘ fun i : Fin r => ⟨i.1, by omega⟩)).reverse ++
              List.ofFn (Xa ∘ fun i : Fin r => ⟨i.1, by omega⟩) ++
              List.ofFn (Xb ∘ fun i : Fin r => ⟨i.1, by omega⟩) ++
              (List.ofFn (Ya ∘ fun i : Fin r => ⟨i.1, by omega⟩)).reverse).Sublist
              (b3.drop d ++ b0 ++ b1 ++ b2) :=
            (((s3.append s0).append s1).append s2)
          exact (hall.trans (List.sublist_append_left _ _)).trans hsub'

/-! ## 5. Restricting coterminality to a subfamily via Lemma 10.3 Part 3 -/

/-- If a transaction `Q` is coterminal with `k` pairwise vertex-disjoint orthogonal radial paths `P`
on `O_t^{full}`, then any subfamily of `m` paths of `Q` (whose `2m` ends match `2m` distinct
radial paths `P (radSel j)`) is coterminal with those `2m` radial paths on `O_{t'}^{full}` for every
`t' > t` (Lemma 10.3 Part 3). -/
theorem subfamily_coterminal_next_ring {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {t t' : Fin s} (htt' : t < t')
    {k : ℕ} (P : Fin k → Path)
    (hP_orth : ∀ c : Fin k, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (P c))
    (hP_disj : ∀ c₁ c₂ : Fin k, c₁ ≠ c₂ →
      Disjoint {v | v ∈ (P c₁).verts} {v | v ∈ (P c₂).verts})
    {Q : Transaction} (hQ : Q.IsTransaction S)
    (hQ_cot : IsCoterminal Q.paths (List.ofFn P)
      (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded t) (hN.avoids_center t))))
    {m : ℕ} (sub : Fin m → Path) (hsub_mem : ∀ i : Fin m, sub i ∈ Q.paths)
    (radA radB : Fin m → Fin k)
    (hrad_ne : ∀ i : Fin m, radA i ≠ radB i)
    (hsub_ends : ∀ i : Fin m, (sub i).first = (P (radA i)).first ∧ (sub i).last = (P (radB i)).first) :
    IsCoterminal (List.ofFn sub)
      (List.ofFn fun j : Fin (2 * m) =>
        P (if h : j.1 < m then radA ⟨j.1, h⟩ else radB ⟨j.1 - m, by omega⟩))
      (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded t') (hN.avoids_center t'))) := by
  let H := unionPaths Q.paths
  have hH_sub : H.IsSubgraphOf S.graph := by
    refine ⟨fun v hv => ?_, fun e he => ?_⟩
    · rcases hv with ⟨p, hp, hvp⟩; exact (hQ.1 p hp).1.2.2.2.1 v hvp
    · rcases he with ⟨p, hp, hep⟩
      have hpin := (hQ.1 p hp).1
      rcases List.mem_iff_getElem.mp hep with ⟨idx, hidx, rfl⟩
      obtain ⟨hlt, _, hJ⟩ := hpin.2.2.2.2 ⟨idx, hidx⟩
      have hEL := hpin.2.2.1
      rw [List.getD_eq_getElem _ _ (by omega : idx < p.verts.length),
          List.getD_eq_getElem _ _ (by omega : idx + 1 < p.verts.length)] at hJ
      refine ⟨hlt, ?_, ?_⟩
      · rcases hJ with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact ⟨p, hp, h1 ▸ List.getElem_mem _⟩
        · exact ⟨p, hp, h1 ▸ List.getElem_mem _⟩
      · rcases hJ with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact ⟨p, hp, h2 ▸ List.getElem_mem _⟩
        · exact ⟨p, hp, h2 ▸ List.getElem_mem _⟩
  have hsingle : ∀ i : Fin m,
      (sub i).toSubgraph.AgreesOn (unionPaths [P (radA i), P (radB i)])
        (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded t') (hN.avoids_center t'))) := by
    intro i
    have hpi := (hQ.1 _ (hsub_mem i)).1
    have hpi_H : (sub i).IsPathIn S.graph H.verts H.edges :=
      ⟨hpi.1, hpi.2.1, hpi.2.2.1, fun v hv => ⟨sub i, hsub_mem i, hv⟩,
        fun idx => ⟨(hpi.2.2.2.2 idx).1, ⟨sub i, hsub_mem i, List.getElem_mem idx.2⟩,
          (hpi.2.2.2.2 idx).2.2⟩⟩
    exact T.lemma_10_3_part3 hR hCyl arcChoice hs hN htt' P hP_orth hP_disj hH_sub hQ_cot
      (hrad_ne i) hpi_H (hsub_ends i).1 (hsub_ends i).2
  set O := T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded t') (hN.avoids_center t'))
  constructor
  · ext v; simp only [Set.mem_inter_iff, unionPaths, Set.mem_ofPred_eq, List.mem_ofFn]
    constructor
    · rintro ⟨⟨_, ⟨i, rfl⟩, hv⟩, hvO⟩
      have h1 : v ∈ (sub i).toSubgraph.verts ∩ O.verts := ⟨hv, hvO⟩
      rw [(hsingle i).1] at h1
      rcases h1.1 with ⟨p, hp, hvp⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨⟨P (radA i), ⟨⟨i.1, by omega⟩, by simp [i.2]⟩, hvp⟩, hvO⟩
      · exact ⟨⟨P (radB i), ⟨⟨m + i.1, by omega⟩, by simp [show ¬ m + i.1 < m by omega]⟩, hvp⟩, hvO⟩
    · rintro ⟨⟨_, ⟨j, rfl⟩, hv⟩, hvO⟩
      by_cases hj : j.1 < m
      · let i : Fin m := ⟨j.1, hj⟩
        have hv' : v ∈ (P (radA i)).verts := by simpa [hj, i] using hv
        have h1 : v ∈ (unionPaths [P (radA i), P (radB i)]).verts ∩ O.verts :=
          ⟨⟨P (radA i), by simp, hv'⟩, hvO⟩
        rw [← (hsingle i).1] at h1
        exact ⟨⟨sub i, ⟨i, rfl⟩, h1.1⟩, hvO⟩
      · let i : Fin m := ⟨j.1 - m, by omega⟩
        have hv' : v ∈ (P (radB i)).verts := by simpa [hj, i] using hv
        have h1 : v ∈ (unionPaths [P (radA i), P (radB i)]).verts ∩ O.verts :=
          ⟨⟨P (radB i), by simp, hv'⟩, hvO⟩
        rw [← (hsingle i).1] at h1
        exact ⟨⟨sub i, ⟨i, rfl⟩, h1.1⟩, hvO⟩
  · ext e; simp only [Set.mem_inter_iff, unionPaths, Set.mem_ofPred_eq, List.mem_ofFn]
    constructor
    · rintro ⟨⟨_, ⟨i, rfl⟩, he⟩, heO⟩
      have h1 : e ∈ (sub i).toSubgraph.edges ∩ O.edges := ⟨he, heO⟩
      rw [(hsingle i).2] at h1
      rcases h1.1 with ⟨p, hp, hep⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨⟨P (radA i), ⟨⟨i.1, by omega⟩, by simp [i.2]⟩, hep⟩, heO⟩
      · exact ⟨⟨P (radB i), ⟨⟨m + i.1, by omega⟩, by simp [show ¬ m + i.1 < m by omega]⟩, hep⟩, heO⟩
    · rintro ⟨⟨_, ⟨j, rfl⟩, he⟩, heO⟩
      by_cases hj : j.1 < m
      · let i : Fin m := ⟨j.1, hj⟩
        have he' : e ∈ (P (radA i)).edges := by simpa [hj, i] using he
        have h1 : e ∈ (unionPaths [P (radA i), P (radB i)]).edges ∩ O.edges :=
          ⟨⟨P (radA i), by simp, he'⟩, heO⟩
        rw [← (hsingle i).2] at h1
        exact ⟨⟨sub i, ⟨i, rfl⟩, h1.1⟩, heO⟩
      · let i : Fin m := ⟨j.1 - m, by omega⟩
        have he' : e ∈ (P (radB i)).edges := by simpa [hj, i] using he
        have h1 : e ∈ (unionPaths [P (radA i), P (radB i)]).edges ∩ O.edges :=
          ⟨⟨P (radB i), by simp, he'⟩, heO⟩
        rw [← (hsingle i).2] at h1
        exact ⟨⟨sub i, ⟨i, rfl⟩, h1.1⟩, heO⟩

/-! ## 6. Lemma 10.5 (Disjoint crossing pairs on a cycle) -/

/-- Helper: sort a strictly monotone or anti-monotone `n`-element sequence of indices in `Fin n`
into strictly increasing order by reversing if anti-monotone. -/
private theorem mono_or_anti_sort {n : ℕ} (x : Fin n → ℕ)
    (h : (∀ i j : Fin n, i < j → x i < x j) ∨ (∀ i j : Fin n, i < j → x j < x i)) :
    ∃ (rev : Bool),
      let σ : Fin n ≃ Fin n :=
        if rev then ⟨fun i => ⟨n - 1 - i.1, by omega⟩, fun i => ⟨n - 1 - i.1, by omega⟩,
          fun i => Fin.ext (by dsimp only; omega), fun i => Fin.ext (by dsimp only; omega)⟩
        else Equiv.refl _
      ∀ i j : Fin n, i < j → x (σ i) < x (σ j) := by
  rcases h with hinc | hdec
  · exact ⟨false, hinc⟩
  · refine ⟨true, fun i j hij => hdec _ _ (Fin.mk_lt_mk.mpr (by omega))⟩

/-- Helper: if `f : Fin m → ℕ` is strictly increasing with `f i < xs.length`, then
`List.ofFn (fun i => xs[f i])` is a sublist of `xs`. -/
theorem ofFn_getElem_sublist {xs : List ℕ} {m : ℕ} (f : Fin m → ℕ)
    (hf_lt : ∀ i : Fin m, f i < xs.length)
    (hf_mono : ∀ i j : Fin m, i < j → f i < f j) :
    (List.ofFn fun i : Fin m => xs[f i]'(hf_lt i)).Sublist xs := by
  have hstep : ∀ (k : ℕ) (g : Fin k → ℕ) (hg_lt : ∀ i, g i < xs.length)
      (hg_mono : ∀ i j : Fin k, i < j → g i < g j) (a : ℕ) (ha : ∀ i, a ≤ g i),
      (List.ofFn fun i : Fin k => g i).Sublist (List.range' a (xs.length - a)) := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _; simp
    | succ k ih =>
      intro g hg_lt hg_mono a ha
      rw [List.ofFn_succ]
      have h0 := ha ⟨0, by omega⟩
      have h0_lt := hg_lt ⟨0, by omega⟩
      have hsplit : xs.length - a = (g ⟨0, by omega⟩ - a) + (1 + (xs.length - (g ⟨0, by omega⟩ + 1))) := by omega
      rw [hsplit, ← List.range'_append]
      simp only [Nat.one_mul]
      have htail : (g ⟨0, by omega⟩ :: List.ofFn fun i : Fin k => g i.succ).Sublist
          (List.range' (a + (g ⟨0, by omega⟩ - a)) (1 + (xs.length - (g ⟨0, by omega⟩ + 1)))) := by
        have haeq : a + (g ⟨0, by omega⟩ - a) = g ⟨0, by omega⟩ := by omega
        have hadd : 1 + (xs.length - (g ⟨0, by omega⟩ + 1)) = (xs.length - (g ⟨0, by omega⟩ + 1)) + 1 := Nat.add_comm _ _
        rw [haeq, hadd, List.range'_succ]
        exact List.Sublist.cons_cons _ (ih (fun i => g i.succ) (fun i => hg_lt i.succ)
          (fun i j hij => hg_mono i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij))
          (g ⟨0, by omega⟩ + 1) (fun i => by have := hg_mono ⟨0, by omega⟩ i.succ (Fin.mk_lt_mk.mpr (Nat.zero_lt_succ i.1)); omega))
      exact htail.trans (List.sublist_append_right _ _)
  have hsub_r : (List.ofFn f).Sublist (List.range xs.length) := by
    simpa [List.range_eq_range'] using hstep m f hf_lt hf_mono 0 (fun _ => Nat.zero_le _)
  have hmap := hsub_r.map (fun idx => xs.getD idx 0)
  have hxs_eq : (List.range xs.length).map (fun idx => xs.getD idx 0) = xs := by
    apply List.ext_getElem (by simp)
    intro i hi _
    rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem xs 0 (by simpa using hi)]
  rw [hxs_eq] at hmap
  have hlhs : (List.ofFn f).map (fun idx => xs.getD idx 0) = List.ofFn fun i : Fin m => xs[f i]'(hf_lt i) := by
    apply List.ext_getElem (by simp)
    intro i hi _
    rw [List.getElem_map, List.getElem_ofFn, List.getElem_ofFn,
      List.getD_eq_getElem xs 0 (hf_lt ⟨i, by simpa using hi⟩)]
  rwa [hlhs] at hmap

namespace TracedMap

/-- Helper for Lemma 10.5: from a monotone `2r`-family of paths in `Q`, build a thickness-`r`
crosscap reading `AA` from `s₀` and coterminal with its `2r` radial paths on `O_{t+1}^{full}`. -/
private theorem lemma_10_5_build_crosscap {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {r s k : ℕ} (_hr : 1 ≤ r) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (t : Fin s) (ht1 : t.1 + 1 < s) (P : Fin k → Path)
    (hP_orth : ∀ c : Fin k, T.IsOrthogonal arcChoice (by omega)
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (P c))
    (hP_disj : ∀ c₁ c₂ : Fin k, c₁ ≠ c₂ →
      Disjoint {v | v ∈ (P c₁).verts} {v | v ∈ (P c₂).verts})
    {Q : Transaction} (hQ : Q.IsTransaction S)
    (hQ_cot : IsCoterminal Q.paths (List.ofFn P)
      (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded t) (hN.avoids_center t))))
    {bank1 bank2 : List ℕ} (hord_AB : CyclicSublist (bank1 ++ bank2) S.sites)
    (pos1 pos2 : Fin Q.paths.length → ℕ)
    (hpos1_lt : ∀ q, pos1 q < bank1.length) (hpos2_lt : ∀ q, pos2 q < bank2.length)
    (hq_ends : ∀ q : Fin Q.paths.length,
      (Q.paths[q].first = bank1[pos1 q]'(hpos1_lt q) ∧ Q.paths[q].last = bank2[pos2 q]'(hpos2_lt q)) ∨
      (Q.paths[q].first = bank2[pos2 q]'(hpos2_lt q) ∧ Q.paths[q].last = bank1[pos1 q]'(hpos1_lt q)))
    (radF radL : Fin Q.paths.length → Fin k)
    (hradF : ∀ q, Q.paths[q].first = (P (radF q)).first)
    (hradL : ∀ q, Q.paths[q].last = (P (radL q)).first)
    (hrad_ne : ∀ q, radF q ≠ radL q)
    (hrad_disj_paths : ∀ {q₁ q₂ : Fin Q.paths.length}, q₁ ≠ q₂ →
      radF q₁ ≠ radF q₂ ∧ radF q₁ ≠ radL q₂ ∧ radL q₁ ≠ radF q₂ ∧ radL q₁ ≠ radL q₂)
    (s₀ : ℕ)
    (fam : Fin (2 * r) → Fin Q.paths.length) (hfam_inj : Function.Injective fam)
    (hmono : (∀ i j : Fin (2 * r), i < j → pos1 (fam i) < pos1 (fam j) ∧ pos2 (fam i) < pos2 (fam j)) ∨
             (∀ i j : Fin (2 * r), i < j → pos1 (fam j) < pos1 (fam i) ∧ pos2 (fam j) < pos2 (fam i))) :
    ∃ (idx : Fin r → Fin Q.paths.length) (radSel : Fin (2 * r) → Fin k),
      Function.Injective idx ∧ Function.Injective radSel ∧
      IsCrosscapLetter S.sites s₀ (fun i => Q.paths[idx i]) ∧
      IsCoterminal (List.ofFn fun i => Q.paths[idx i]) (List.ofFn fun j => P (radSel j))
        (T.outerSubgraph arcChoice
          (T.fullTrace hR (hN.grounded ⟨t.1 + 1, ht1⟩) (hN.avoids_center ⟨t.1 + 1, ht1⟩))) := by
  obtain ⟨rev, hrev⟩ := mono_or_anti_sort (fun i => pos1 (fam i))
    (hmono.imp (fun h i j hij => (h i j hij).1) (fun h i j hij => (h i j hij).1))
  let σ : Fin (2 * r) ≃ Fin (2 * r) :=
    if rev then ⟨fun i => ⟨2 * r - 1 - i.1, by omega⟩, fun i => ⟨2 * r - 1 - i.1, by omega⟩,
      fun i => Fin.ext (by dsimp only; omega), fun i => Fin.ext (by dsimp only; omega)⟩
    else Equiv.refl _
  have hinc1 : ∀ i j : Fin (2 * r), i < j → pos1 (fam (σ i)) < pos1 (fam (σ j)) := hrev
  have hinc2 : ∀ i j : Fin (2 * r), i < j → pos2 (fam (σ i)) < pos2 (fam (σ j)) := by
    intro i j hij
    have h1 := hinc1 i j hij
    rcases hmono with hi | hd
    · by_contra hle
      have hgt : σ j < σ i := by
        rcases lt_trichotomy (σ i) (σ j) with hlt | heq | hgt
        · exact (hle (hi _ _ hlt).2).elim
        · exact absurd (σ.injective heq) (ne_of_lt hij)
        · exact hgt
      have := (hi _ _ hgt).1; omega
    · by_contra hle
      have hlt : σ i < σ j := by
        rcases lt_trichotomy (σ i) (σ j) with hlt | heq | hgt
        · exact hlt
        · exact absurd (σ.injective heq) (ne_of_lt hij)
        · exact (hle (hd _ _ hgt).2).elim
      have := (hd _ _ hlt).1; omega
  let fam' : Fin (2 * r) → Fin Q.paths.length := fun i => fam (σ i)
  have hsub1 := ofFn_getElem_sublist (fun i => pos1 (fam' i)) (fun i => hpos1_lt _) hinc1
  have hsub2 := ofFn_getElem_sublist (fun i => pos2 (fam' i)) (fun i => hpos2_lt _) hinc2
  have hcyc_cc : CyclicSublist
      (List.ofFn (fun i => bank1[pos1 (fam' i)]'(hpos1_lt _)) ++
       List.ofFn (fun i => bank2[pos2 (fam' i)]'(hpos2_lt _))) S.sites :=
    (CyclicSublist.of_sublist (hsub1.append hsub2)).trans hord_AB
  obtain ⟨f, hf_inj, hcc⟩ := cut_crosscap_at_site s₀ (fun i => Q.paths[fam' i])
    (fun i => bank1[pos1 (fam' i)]'(hpos1_lt _)) (fun i => bank2[pos2 (fam' i)]'(hpos2_lt _))
    (fun i => hq_ends (fam' i)) hcyc_cc
  let idx : Fin r → Fin Q.paths.length := fun i => fam' (f i)
  have hidx_inj : Function.Injective idx := (hfam_inj.comp σ.injective).comp hf_inj
  let radSel : Fin (2 * r) → Fin k := fun j =>
    if h : j.1 < r then radF (idx ⟨j.1, h⟩) else radL (idx ⟨j.1 - r, by omega⟩)
  have hradSel_inj : Function.Injective radSel := by
    intro j₁ j₂ heq
    dsimp only [radSel] at heq
    split_ifs at heq with h1 h2 h2
    · by_contra hne
      have h1' : idx ⟨j₁.1, h1⟩ ≠ idx ⟨j₂.1, h2⟩ := fun h => hne (Fin.ext (by
        have := congrArg Fin.val (hidx_inj h); exact this))
      exact (hrad_disj_paths h1').1 heq
    · by_cases hi : j₁.1 = j₂.1 - r
      · have heq' : (⟨j₁.1, h1⟩ : Fin r) = ⟨j₂.1 - r, by omega⟩ := Fin.ext hi
        rw [heq'] at heq; exact (hrad_ne _ heq).elim
      · have h1' : idx ⟨j₁.1, h1⟩ ≠ idx ⟨j₂.1 - r, by omega⟩ := fun h => hi (congrArg Fin.val (hidx_inj h))
        exact ((hrad_disj_paths h1').2.1 heq).elim
    · by_cases hi : j₁.1 - r = j₂.1
      · have heq' : (⟨j₁.1 - r, by omega⟩ : Fin r) = ⟨j₂.1, h2⟩ := Fin.ext hi
        rw [heq'] at heq; exact (hrad_ne _ heq.symm).elim
      · have h1' : idx ⟨j₁.1 - r, by omega⟩ ≠ idx ⟨j₂.1, h2⟩ := fun h => hi (congrArg Fin.val (hidx_inj h))
        exact ((hrad_disj_paths h1').2.2.1 heq).elim
    · by_contra hne
      have h1' : idx ⟨j₁.1 - r, by omega⟩ ≠ idx ⟨j₂.1 - r, by omega⟩ := fun h => hne (Fin.ext (by
        have := congrArg Fin.val (hidx_inj h); dsimp only at this; omega))
      exact (hrad_disj_paths h1').2.2.2 heq
  have hcot := subfamily_coterminal_next_ring T hR hCyl arcChoice (by omega) hN
    (show t < ⟨t.1 + 1, ht1⟩ from Fin.mk_lt_mk.mpr (by omega)) P hP_orth hP_disj
    hQ hQ_cot (fun i => Q.paths[idx i]) (fun i => List.getElem_mem _)
    (fun i => radF (idx i)) (fun i => radL (idx i)) (fun i => hrad_ne _)
    (fun i => ⟨hradF _, hradL _⟩)
  exact ⟨idx, radSel, hidx_inj, hradSel_inj, hcc, hcot⟩

/-- Helper for Lemma 10.5: from two separated anti-crossing `2r`-families of paths in `Q`, build a
thickness-`r` handle reading `ABA^R B^R` from `s₀` and coterminal with its `4r` radial paths on
`O_{t+1}^{full}`. -/
private theorem lemma_10_5_build_handle {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {r s k : ℕ} (_hr : 1 ≤ r) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (t : Fin s) (ht1 : t.1 + 1 < s) (P : Fin k → Path)
    (hP_orth : ∀ c : Fin k, T.IsOrthogonal arcChoice (by omega)
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (P c))
    (hP_disj : ∀ c₁ c₂ : Fin k, c₁ ≠ c₂ →
      Disjoint {v | v ∈ (P c₁).verts} {v | v ∈ (P c₂).verts})
    {Q : Transaction} (hQ : Q.IsTransaction S)
    (hQ_cot : IsCoterminal Q.paths (List.ofFn P)
      (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded t) (hN.avoids_center t))))
    {bank1 bank2 : List ℕ} (hord_AB : CyclicSublist (bank1 ++ bank2) S.sites)
    (pos1 pos2 : Fin Q.paths.length → ℕ)
    (hpos1_lt : ∀ q, pos1 q < bank1.length) (hpos2_lt : ∀ q, pos2 q < bank2.length)
    (hq_ends : ∀ q : Fin Q.paths.length,
      (Q.paths[q].first = bank1[pos1 q]'(hpos1_lt q) ∧ Q.paths[q].last = bank2[pos2 q]'(hpos2_lt q)) ∨
      (Q.paths[q].first = bank2[pos2 q]'(hpos2_lt q) ∧ Q.paths[q].last = bank1[pos1 q]'(hpos1_lt q)))
    (radF radL : Fin Q.paths.length → Fin k)
    (hradF : ∀ q, Q.paths[q].first = (P (radF q)).first)
    (hradL : ∀ q, Q.paths[q].last = (P (radL q)).first)
    (hrad_ne : ∀ q, radF q ≠ radL q)
    (hrad_disj_paths : ∀ {q₁ q₂ : Fin Q.paths.length}, q₁ ≠ q₂ →
      radF q₁ ≠ radF q₂ ∧ radF q₁ ≠ radL q₂ ∧ radL q₁ ≠ radF q₂ ∧ radL q₁ ≠ radL q₂)
    (s₀ : ℕ)
    (fam1 fam2 : Fin (2 * r) → Fin Q.paths.length)
    (hf1 : Function.Injective fam1) (hf2 : Function.Injective fam2) (hdisj12 : ∀ i j, fam1 i ≠ fam2 j)
    (hsep12 : ∀ i j : Fin (2 * r), pos1 (fam1 i) < pos1 (fam2 j) ∧ pos2 (fam1 i) < pos2 (fam2 j))
    (hanti1 : (∀ i j : Fin (2 * r), i < j → pos1 (fam1 i) < pos1 (fam1 j) ∧ pos2 (fam1 j) < pos2 (fam1 i)) ∨
              (∀ i j : Fin (2 * r), i < j → pos1 (fam1 j) < pos1 (fam1 i) ∧ pos2 (fam1 i) < pos2 (fam1 j)))
    (hanti2 : (∀ i j : Fin (2 * r), i < j → pos1 (fam2 i) < pos1 (fam2 j) ∧ pos2 (fam2 j) < pos2 (fam2 i)) ∨
              (∀ i j : Fin (2 * r), i < j → pos1 (fam2 j) < pos1 (fam2 i) ∧ pos2 (fam2 i) < pos2 (fam2 j))) :
    ∃ (idxA idxB : Fin r → Fin Q.paths.length) (radSel : Fin (4 * r) → Fin k),
      Function.Injective idxA ∧ Function.Injective idxB ∧ (∀ i j, idxA i ≠ idxB j) ∧
      Function.Injective radSel ∧
      IsHandleLetter S.sites s₀ (fun i => Q.paths[idxA i]) (fun i => Q.paths[idxB i]) ∧
      IsCoterminal (List.ofFn (fun i => Q.paths[idxA i]) ++ List.ofFn (fun i => Q.paths[idxB i]))
        (List.ofFn fun j => P (radSel j))
        (T.outerSubgraph arcChoice
          (T.fullTrace hR (hN.grounded ⟨t.1 + 1, ht1⟩) (hN.avoids_center ⟨t.1 + 1, ht1⟩))) := by
  obtain ⟨rev1, hrev1⟩ := mono_or_anti_sort (fun i => pos1 (fam1 i))
    (hanti1.imp (fun h i j hij => (h i j hij).1) (fun h i j hij => (h i j hij).1))
  obtain ⟨rev2, hrev2⟩ := mono_or_anti_sort (fun i => pos1 (fam2 i))
    (hanti2.imp (fun h i j hij => (h i j hij).1) (fun h i j hij => (h i j hij).1))
  let σ1 : Fin (2 * r) ≃ Fin (2 * r) :=
    if rev1 then ⟨fun i => ⟨2 * r - 1 - i.1, by omega⟩, fun i => ⟨2 * r - 1 - i.1, by omega⟩,
      fun i => Fin.ext (by dsimp only; omega), fun i => Fin.ext (by dsimp only; omega)⟩
    else Equiv.refl _
  let σ2 : Fin (2 * r) ≃ Fin (2 * r) :=
    if rev2 then ⟨fun i => ⟨2 * r - 1 - i.1, by omega⟩, fun i => ⟨2 * r - 1 - i.1, by omega⟩,
      fun i => Fin.ext (by dsimp only; omega), fun i => Fin.ext (by dsimp only; omega)⟩
    else Equiv.refl _
  let g1 := fun i => fam1 (σ1 i)
  let g2 := fun i => fam2 (σ2 i)
  have hg1_1 : ∀ i j : Fin (2 * r), i < j → pos1 (g1 i) < pos1 (g1 j) := hrev1
  have hg2_1 : ∀ i j : Fin (2 * r), i < j → pos1 (g2 i) < pos1 (g2 j) := hrev2
  have hg1_2 : ∀ i j : Fin (2 * r), i < j → pos2 (g1 j) < pos2 (g1 i) := by
    intro i j hij; have h1 := hg1_1 i j hij; dsimp only [g1] at h1 ⊢
    rcases hanti1 with ha | hd
    · rcases lt_trichotomy (σ1 i) (σ1 j) with hlt | heq | hgt
      · exact (ha _ _ hlt).2
      · exact absurd (σ1.injective heq) (ne_of_lt hij)
      · have := (ha _ _ hgt).1; omega
    · rcases lt_trichotomy (σ1 i) (σ1 j) with hlt | heq | hgt
      · have := (hd _ _ hlt).1; omega
      · exact absurd (σ1.injective heq) (ne_of_lt hij)
      · exact (hd _ _ hgt).2
  have hg2_2 : ∀ i j : Fin (2 * r), i < j → pos2 (g2 j) < pos2 (g2 i) := by
    intro i j hij; have h1 := hg2_1 i j hij; dsimp only [g2] at h1 ⊢
    rcases hanti2 with ha | hd
    · rcases lt_trichotomy (σ2 i) (σ2 j) with hlt | heq | hgt
      · exact (ha _ _ hlt).2
      · exact absurd (σ2.injective heq) (ne_of_lt hij)
      · have := (ha _ _ hgt).1; omega
    · rcases lt_trichotomy (σ2 i) (σ2 j) with hlt | heq | hgt
      · have := (hd _ _ hlt).1; omega
      · exact absurd (σ2.injective heq) (ne_of_lt hij)
      · exact (hd _ _ hgt).2
  let b1Idx : Fin (4 * r) → ℕ := fun u =>
    if h : u.1 < 2 * r then pos1 (g1 ⟨u.1, h⟩) else pos1 (g2 ⟨u.1 - 2 * r, by omega⟩)
  let b2Idx : Fin (4 * r) → ℕ := fun u =>
    if h : u.1 < 2 * r then pos2 (g1 ⟨2 * r - 1 - u.1, by omega⟩)
    else pos2 (g2 ⟨4 * r - 1 - u.1, by omega⟩)
  have hb1_mono : ∀ u v : Fin (4 * r), u < v → b1Idx u < b1Idx v := by
    intro u v huv; dsimp only [b1Idx]
    split_ifs with hu hv hv
    · exact hg1_1 _ _ (Fin.mk_lt_mk.mpr huv)
    · exact (hsep12 _ _).1
    · omega
    · exact hg2_1 _ _ (Fin.mk_lt_mk.mpr (by omega))
  have hb2_mono : ∀ u v : Fin (4 * r), u < v → b2Idx u < b2Idx v := by
    intro u v huv; dsimp only [b2Idx]
    split_ifs with hu hv hv
    · exact hg1_2 _ _ (Fin.mk_lt_mk.mpr (by omega))
    · exact (hsep12 _ _).2
    · omega
    · exact hg2_2 _ _ (Fin.mk_lt_mk.mpr (by omega))
  have hb1_lt : ∀ u : Fin (4 * r), b1Idx u < bank1.length := fun u => by
    dsimp only [b1Idx]; split_ifs <;> exact hpos1_lt _
  have hb2_lt : ∀ u : Fin (4 * r), b2Idx u < bank2.length := fun u => by
    dsimp only [b2Idx]; split_ifs <;> exact hpos2_lt _
  have hsub1 := ofFn_getElem_sublist b1Idx hb1_lt hb1_mono
  have hsub2 := ofFn_getElem_sublist b2Idx hb2_lt hb2_mono
  have hcat1 : List.ofFn (fun u => bank1[b1Idx u]'(hb1_lt u)) =
      List.ofFn (fun i => bank1[pos1 (g1 i)]'(hpos1_lt _)) ++
      List.ofFn (fun i => bank1[pos1 (g2 i)]'(hpos1_lt _)) := by
    apply List.ext_getElem (by simp; omega)
    intro i hi _
    rw [List.getElem_ofFn]
    by_cases hlt : i < 2 * r
    · rw [List.getElem_append_left (by simp; omega), List.getElem_ofFn]
      simp only [b1Idx, hlt, ↓reduceDIte]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
      simp only [b1Idx, hlt, ↓reduceDIte, List.length_ofFn]
  have hcat2 : List.ofFn (fun u => bank2[b2Idx u]'(hb2_lt u)) =
      (List.ofFn (fun i => bank2[pos2 (g1 i)]'(hpos2_lt _))).reverse ++
      (List.ofFn (fun i => bank2[pos2 (g2 i)]'(hpos2_lt _))).reverse := by
    apply List.ext_getElem (by simp; omega)
    intro i hi _
    rw [List.getElem_ofFn]
    by_cases hlt : i < 2 * r
    · rw [List.getElem_append_left (by simp; omega), List.getElem_reverse, List.getElem_ofFn]
      simp only [b2Idx, hlt, ↓reduceDIte, List.length_ofFn]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_reverse, List.getElem_ofFn]
      simp only [b2Idx, hlt, ↓reduceDIte, List.length_ofFn]
      congr 1; apply congrArg pos2; apply congrArg g2
      apply Fin.ext; simp only [List.length_reverse, List.length_ofFn]; omega
  have hcyc_h : CyclicSublist
      (List.ofFn (fun i => bank1[pos1 (g1 i)]'(hpos1_lt _)) ++
       List.ofFn (fun i => bank1[pos1 (g2 i)]'(hpos1_lt _)) ++
       (List.ofFn (fun i => bank2[pos2 (g1 i)]'(hpos2_lt _))).reverse ++
       (List.ofFn (fun i => bank2[pos2 (g2 i)]'(hpos2_lt _))).reverse) S.sites := by
    have happ : List.ofFn (fun i => bank1[pos1 (g1 i)]'(hpos1_lt _)) ++
        List.ofFn (fun i => bank1[pos1 (g2 i)]'(hpos1_lt _)) ++
        (List.ofFn (fun i => bank2[pos2 (g1 i)]'(hpos2_lt _))).reverse ++
        (List.ofFn (fun i => bank2[pos2 (g2 i)]'(hpos2_lt _))).reverse =
        List.ofFn (fun u => bank1[b1Idx u]'(hb1_lt u)) ++
        List.ofFn (fun u => bank2[b2Idx u]'(hb2_lt u)) := by
      rw [hcat1, hcat2]; simp only [List.append_assoc]
    rw [happ]
    exact (CyclicSublist.of_sublist (hsub1.append hsub2)).trans hord_AB
  obtain ⟨sw, fA, fB, hfA, hfB, hhl⟩ := cut_handle_at_site s₀
    (fun i => Q.paths[g1 i]) (fun i => Q.paths[g2 i])
    (fun i => bank1[pos1 (g1 i)]'(hpos1_lt _)) (fun i => bank2[pos2 (g1 i)]'(hpos2_lt _))
    (fun i => bank1[pos1 (g2 i)]'(hpos1_lt _)) (fun i => bank2[pos2 (g2 i)]'(hpos2_lt _))
    (fun i => hq_ends (g1 i)) (fun i => hq_ends (g2 i)) hcyc_h
  let idxA : Fin r → Fin Q.paths.length := fun i => if sw then g2 (fA i) else g1 (fA i)
  let idxB : Fin r → Fin Q.paths.length := fun i => if sw then g1 (fB i) else g2 (fB i)
  have hidxA_inj : Function.Injective idxA := by
    cases sw
    · exact (hf1.comp σ1.injective).comp hfA
    · exact (hf2.comp σ2.injective).comp hfA
  have hidxB_inj : Function.Injective idxB := by
    cases sw
    · exact (hf2.comp σ2.injective).comp hfB
    · exact (hf1.comp σ1.injective).comp hfB
  have hidx_disj : ∀ i j, idxA i ≠ idxB j := by
    intro i j; cases sw
    · exact hdisj12 _ _
    · exact fun h => hdisj12 _ _ h.symm
  have hhl' : IsHandleLetter S.sites s₀ (fun i => Q.paths[idxA i]) (fun i => Q.paths[idxB i]) := by
    cases sw <;> simpa only [idxA, idxB, Bool.false_eq_true, ↓reduceIte] using hhl
  let both : Fin (2 * r) → Fin Q.paths.length := fun u =>
    if h : u.1 < r then idxA ⟨u.1, h⟩ else idxB ⟨u.1 - r, by omega⟩
  have hboth_inj : Function.Injective both := by
    intro u₁ u₂ heq; dsimp only [both] at heq
    split_ifs at heq with h1 h2 h2
    · exact Fin.ext (by have := congrArg Fin.val (hidxA_inj heq); exact this)
    · exact (hidx_disj _ _ heq).elim
    · exact (hidx_disj _ _ heq.symm).elim
    · exact Fin.ext (by have := congrArg Fin.val (hidxB_inj heq); dsimp only at this; omega)
  let radSel : Fin (4 * r) → Fin k := fun j =>
    if h : j.1 < 2 * r then radF (both ⟨j.1, h⟩) else radL (both ⟨j.1 - 2 * r, by omega⟩)
  have hradSel_inj : Function.Injective radSel := by
    intro j₁ j₂ heq; dsimp only [radSel] at heq
    split_ifs at heq with h1 h2 h2
    · by_contra hne
      have h1' : both ⟨j₁.1, h1⟩ ≠ both ⟨j₂.1, h2⟩ := fun h => hne (Fin.ext (by
        have := congrArg Fin.val (hboth_inj h); exact this))
      exact (hrad_disj_paths h1').1 heq
    · by_cases hi : j₁.1 = j₂.1 - 2 * r
      · have heq' : (⟨j₁.1, h1⟩ : Fin (2 * r)) = ⟨j₂.1 - 2 * r, by omega⟩ := Fin.ext hi
        rw [heq'] at heq; exact (hrad_ne _ heq).elim
      · have h1' : both ⟨j₁.1, h1⟩ ≠ both ⟨j₂.1 - 2 * r, by omega⟩ := fun h => hi (congrArg Fin.val (hboth_inj h))
        exact ((hrad_disj_paths h1').2.1 heq).elim
    · by_cases hi : j₁.1 - 2 * r = j₂.1
      · have heq' : (⟨j₁.1 - 2 * r, by omega⟩ : Fin (2 * r)) = ⟨j₂.1, h2⟩ := Fin.ext hi
        rw [heq'] at heq; exact (hrad_ne _ heq.symm).elim
      · have h1' : both ⟨j₁.1 - 2 * r, by omega⟩ ≠ both ⟨j₂.1, h2⟩ := fun h => hi (congrArg Fin.val (hboth_inj h))
        exact ((hrad_disj_paths h1').2.2.1 heq).elim
    · by_contra hne
      have h1' : both ⟨j₁.1 - 2 * r, by omega⟩ ≠ both ⟨j₂.1 - 2 * r, by omega⟩ := fun h =>
        hne (Fin.ext (by have := congrArg Fin.val (hboth_inj h); dsimp only at this; omega))
      exact (hrad_disj_paths h1').2.2.2 heq
  have hcot_raw := subfamily_coterminal_next_ring T hR hCyl arcChoice (by omega) hN
    (show t < ⟨t.1 + 1, ht1⟩ from Fin.mk_lt_mk.mpr (by omega)) P hP_orth hP_disj
    hQ hQ_cot (fun u => Q.paths[both u]) (fun u => List.getElem_mem _)
    (fun u => radF (both u)) (fun u => radL (both u)) (fun u => hrad_ne _)
    (fun u => ⟨hradF _, hradL _⟩)
  have hboth_list : List.ofFn (fun u => Q.paths[both u]) =
      List.ofFn (fun i => Q.paths[idxA i]) ++ List.ofFn (fun i => Q.paths[idxB i]) := by
    apply List.ext_getElem (by simp; omega)
    intro i hi _; simp only [List.getElem_ofFn]
    by_cases hlt : i < r
    · rw [List.getElem_append_left (by simp; omega), List.getElem_ofFn]; simp [both, hlt]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]; simp [both, hlt]
  have hrad_list : (List.ofFn fun j : Fin (2 * (2 * r)) =>
        P (if h : j.1 < 2 * r then radF (both ⟨j.1, h⟩) else radL (both ⟨j.1 - 2 * r, by omega⟩))) =
      List.ofFn fun j : Fin (4 * r) => P (radSel j) := by
    apply List.ext_getElem (by simp; omega)
    intro i hi _; simp only [List.getElem_ofFn, radSel]
  rw [hboth_list, hrad_list] at hcot_raw
  exact ⟨idxA, idxB, radSel, hidxA_inj, hidxB_inj, hidx_disj, hradSel_inj, hhl', hcot_raw⟩

/-- Helper for Lemma 10.5 (Case 4): from `k_nc = 2 * p ^ 2` pairwise disjoint crossing pairs
`(pa u, pb u)` whose ends nest monotonically (`pos1(pb u) < pos1(pa v)` and
`pos2(pb v) < pos2(pa u)` for `u < v`), build a `K_p` minor in `S.graph` via
`[KTW, Corollary 8.2]`. -/
theorem lemma_10_5_build_nested_crosses {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {p s k : ℕ} (hp : 1 ≤ p) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (t : Fin s) (ht_rings : t.1 + 4 * p ^ 2 + 1 < s)
    (P : Fin k → Path)
    (hP_orth : ∀ c : Fin k, T.IsOrthogonal arcChoice (by omega)
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (P c))
    (hP_disj : ∀ c₁ c₂ : Fin k, c₁ ≠ c₂ →
      Disjoint {v | v ∈ (P c₁).verts} {v | v ∈ (P c₂).verts})
    {Q : Transaction} (hQ : Q.IsTransaction S)
    (hQ_cot : IsCoterminal Q.paths (List.ofFn P)
      (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded t) (hN.avoids_center t))))
    {bank1 bank2 : List ℕ} (hord_AB : CyclicSublist (bank1 ++ bank2) S.sites)
    (pos1 pos2 : Fin Q.paths.length → ℕ)
    (hpos1_lt : ∀ q, pos1 q < bank1.length) (hpos2_lt : ∀ q, pos2 q < bank2.length)
    (hq_ends : ∀ q : Fin Q.paths.length,
      (Q.paths[q].first = bank1[pos1 q]'(hpos1_lt q) ∧ Q.paths[q].last = bank2[pos2 q]'(hpos2_lt q)) ∨
      (Q.paths[q].first = bank2[pos2 q]'(hpos2_lt q) ∧ Q.paths[q].last = bank1[pos1 q]'(hpos1_lt q)))
    (radF radL : Fin Q.paths.length → Fin k)
    (hradF : ∀ q, Q.paths[q].first = (P (radF q)).first)
    (hradL : ∀ q, Q.paths[q].last = (P (radL q)).first)
    (hrad_ne : ∀ q, radF q ≠ radL q)
    (pa pb : Fin (2 * p ^ 2) → Fin Q.paths.length)
    (hpa_inj : Function.Injective pa) (hpb_inj : Function.Injective pb)
    (hpab_disj : ∀ u v, pa u ≠ pb v)
    (hpa_lt_pb1 : ∀ u, pos1 (pa u) < pos1 (pb u))
    (hpa_lt_pb2 : ∀ u, pos2 (pa u) < pos2 (pb u))
    (hnc_order : ∀ u v : Fin (2 * p ^ 2), u < v →
      pos1 (pb u) < pos1 (pa v) ∧ pos2 (pb v) < pos2 (pa u)) :
    (completeGraph p).HasMinor S.graph := by
  classical
  let k_nc : ℕ := 2 * p ^ 2
  have hnd_banks : (bank1 ++ bank2).Nodup := hord_AB.nodup hS.2.1
  let pathNC (m : Fin (2 * k_nc)) : Fin Q.paths.length :=
    if m.1 % 2 = 0 then pa ⟨m.1 / 2, by omega⟩ else pb ⟨m.1 / 2, by omega⟩
  have hpathNC_inj : Function.Injective pathNC := by
    intro m₁ m₂ h; dsimp only [pathNC] at h
    split_ifs at h with h1 h2 h2
    · have := hpa_inj h
      exact Fin.ext (by have := congrArg Fin.val this; dsimp only at this; omega)
    · exact (hpab_disj _ _ h).elim
    · exact (hpab_disj _ _ h.symm).elim
    · have := hpb_inj h
      exact Fin.ext (by have := congrArg Fin.val this; dsimp only at this; omega)
  let radOfBank1 (q : Fin Q.paths.length) : Fin k :=
    if Q.paths[q].first = bank1[pos1 q]'(hpos1_lt q) then radF q else radL q
  let radOfBank2 (q : Fin Q.paths.length) : Fin k :=
    if Q.paths[q].first = bank1[pos1 q]'(hpos1_lt q) then radL q else radF q
  have hradB1_first : ∀ q : Fin Q.paths.length,
      (P (radOfBank1 q)).first = bank1[pos1 q]'(hpos1_lt q) := by
    intro q; dsimp only [radOfBank1]; split_ifs with hf
    · rw [← hradF q, hf]
    · rcases hq_ends q with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact (hf h1).elim
      · rw [← hradL q, h2]
  have hradB2_first : ∀ q : Fin Q.paths.length,
      (P (radOfBank2 q)).first = bank2[pos2 q]'(hpos2_lt q) := by
    intro q; dsimp only [radOfBank2]; split_ifs with hf
    · rcases hq_ends q with ⟨_, h2⟩ | ⟨h1, h2⟩
      · rw [← hradL q, h2]
      · exfalso
        have hne := (List.nodup_append.mp hnd_banks).2.2 _ (List.getElem_mem (hpos1_lt q))
          _ (List.getElem_mem (hpos2_lt q))
        exact hne (hf.symm.trans h1)
    · rcases hq_ends q with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (hf h1).elim
      · rw [← hradF q, h1]
  let colToRad (c : Fin (4 * k_nc)) : Fin k :=
    if hc : c.1 < 2 * k_nc then radOfBank1 (pathNC ⟨c.1, hc⟩)
    else
      let d := c.1 - 2 * k_nc
      let mVal := if d % 2 = 0 then 2 * k_nc - 2 - d else 2 * k_nc - d
      radOfBank2 (pathNC ⟨mVal, by dsimp only [mVal, d]; split_ifs <;> omega⟩)
  have hcol1_mono : ∀ c₁ c₂ : Fin (2 * k_nc), c₁ < c₂ →
      pos1 (pathNC c₁) < pos1 (pathNC c₂) := by
    intro c₁ c₂ hlt
    dsimp only [pathNC]
    by_cases hdiv : c₁.1 / 2 = c₂.1 / 2
    · have h1 : c₁.1 % 2 = 0 := by omega
      have h2 : c₂.1 % 2 ≠ 0 := by omega
      simp only [h1, h2, ↓reduceIte]
      have heq : (⟨c₁.1 / 2, by omega⟩ : Fin k_nc) = ⟨c₂.1 / 2, by omega⟩ := Fin.ext hdiv
      rw [heq]; exact hpa_lt_pb1 _
    · have hdiv_lt : (⟨c₁.1 / 2, by omega⟩ : Fin k_nc) < ⟨c₂.1 / 2, by omega⟩ :=
        Fin.mk_lt_mk.mpr (by omega)
      have hnc := (hnc_order _ _ hdiv_lt).1
      have ha1 := hpa_lt_pb1 ⟨c₁.1 / 2, by omega⟩
      have ha2 := hpa_lt_pb1 ⟨c₂.1 / 2, by omega⟩
      split_ifs <;> omega
  let bank2Path (d : Fin (2 * k_nc)) : Fin Q.paths.length :=
    pathNC ⟨if d.1 % 2 = 0 then 2 * k_nc - 2 - d.1 else 2 * k_nc - d.1, by split_ifs <;> omega⟩
  have hbank2Path_eq : ∀ d : Fin (2 * k_nc),
      bank2Path d = if d.1 % 2 = 0 then pa ⟨k_nc - 1 - d.1 / 2, by omega⟩
                    else pb ⟨k_nc - 1 - d.1 / 2, by omega⟩ := by
    intro d
    dsimp only [bank2Path, pathNC]
    by_cases he : d.1 % 2 = 0
    · have hm : (2 * k_nc - 2 - d.1) % 2 = 0 := by omega
      simp only [he, hm, ↓reduceIte]
      congr 1; exact Fin.ext (by dsimp only; omega)
    · have hm : (2 * k_nc - d.1) % 2 ≠ 0 := by omega
      simp only [he, hm, ↓reduceIte]
      congr 1; exact Fin.ext (by dsimp only; omega)
  have hcol2_mono : ∀ d₁ d₂ : Fin (2 * k_nc), d₁ < d₂ →
      pos2 (bank2Path d₁) < pos2 (bank2Path d₂) := by
    intro d₁ d₂ hlt
    rw [hbank2Path_eq d₁, hbank2Path_eq d₂]
    by_cases hdiv : d₁.1 / 2 = d₂.1 / 2
    · have h1 : d₁.1 % 2 = 0 := by omega
      have h2 : d₂.1 % 2 ≠ 0 := by omega
      simp only [h1, h2, ↓reduceIte]
      have heq : (⟨k_nc - 1 - d₁.1 / 2, by omega⟩ : Fin k_nc) = ⟨k_nc - 1 - d₂.1 / 2, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [heq]; exact hpa_lt_pb2 _
    · have hdiv_lt : (⟨k_nc - 1 - d₂.1 / 2, by omega⟩ : Fin k_nc) < ⟨k_nc - 1 - d₁.1 / 2, by omega⟩ :=
        Fin.mk_lt_mk.mpr (by omega)
      have hnc := (hnc_order _ _ hdiv_lt).2
      have ha1 := hpa_lt_pb2 ⟨k_nc - 1 - d₁.1 / 2, by omega⟩
      have ha2 := hpa_lt_pb2 ⟨k_nc - 1 - d₂.1 / 2, by omega⟩
      split_ifs <;> omega
  have hPnc_cyc : CyclicSublist (List.ofFn fun c : Fin (4 * k_nc) => (P (colToRad c)).first) S.sites := by
    have hsub1 := ofFn_getElem_sublist (fun c => pos1 (pathNC c)) (fun c => hpos1_lt _) hcol1_mono
    have hsub2 := ofFn_getElem_sublist (fun d => pos2 (bank2Path d)) (fun d => hpos2_lt _) hcol2_mono
    have heq : (List.ofFn fun c : Fin (4 * k_nc) => (P (colToRad c)).first) =
        List.ofFn (fun c : Fin (2 * k_nc) => bank1[pos1 (pathNC c)]'(hpos1_lt _)) ++
        List.ofFn (fun d : Fin (2 * k_nc) => bank2[pos2 (bank2Path d)]'(hpos2_lt _)) := by
      apply List.ext_getElem (by simp; omega)
      intro i hi _
      rw [List.getElem_ofFn]
      by_cases hlt : i < 2 * k_nc
      · rw [List.getElem_append_left (by simp; omega), List.getElem_ofFn]
        simp only [colToRad, hlt, ↓reduceDIte, hradB1_first]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
        simp only [colToRad, hlt, ↓reduceDIte, List.length_ofFn, bank2Path, hradB2_first]
    rw [heq]
    exact (CyclicSublist.of_sublist (hsub1.append hsub2)).trans hord_AB
  have hcolToRad_inj : Function.Injective colToRad := by
    have hnd_nc := hPnc_cyc.nodup hS.2.1
    intro c₁ c₂ heq
    have hget : (List.ofFn fun c : Fin (4 * k_nc) => (P (colToRad c)).first)[c₁.1]'(by simp) =
        (List.ofFn fun c : Fin (4 * k_nc) => (P (colToRad c)).first)[c₂.1]'(by simp) := by
      simp [heq]
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd_nc).mp hget)
  let hN_shift := hN.shift (t.1 + 1) (4 * p ^ 2) (by omega)
  let P_nc : Fin (4 * k_nc) → Path := fun c => P (colToRad c)
  let L_nc : Fin (2 * k_nc) → Path := fun m => Q.paths[pathNC m]
  have hPnc_orth : ∀ c : Fin (4 * k_nc), T.IsOrthogonal arcChoice (by nlinarith)
      (fun m => T.fullTrace hR (hN_shift.grounded m) (hN_shift.avoids_center m))
      (fun m : Fin (4 * p ^ 2) => C ⟨t.1 + 1 + m.1, by omega⟩) (P_nc c) :=
    fun c => (hP_orth (colToRad c)).shift arcChoice (by omega) hN (t.1 + 1) (4 * p ^ 2)
      (by nlinarith) (by omega)
  have hPnc_disj : ∀ c₁ c₂ : Fin (4 * k_nc), c₁ ≠ c₂ →
      Disjoint {v | v ∈ (P_nc c₁).verts} {v | v ∈ (P_nc c₂).verts} :=
    fun c₁ c₂ hne => hP_disj _ _ (fun h => hne (hcolToRad_inj h))
  have hLnc_nc : IsNestedCrosses P_nc L_nc := by
    refine ⟨Equiv.refl _, fun m => ?_⟩
    have h1 : (P_nc (nestedCrossesPairA k_nc m)).first = bank1[pos1 (pathNC m)]'(hpos1_lt _) := by
      simp only [P_nc, nestedCrossesPairA, colToRad, m.2, ↓reduceDIte, hradB1_first]
    have h2 : (P_nc (nestedCrossesPairB k_nc m)).first = bank2[pos2 (pathNC m)]'(hpos2_lt _) := by
      dsimp only [P_nc, nestedCrossesPairB, colToRad]
      have hge : ¬ (if m.1 % 2 = 0 then 4 * k_nc - 2 - m.1 else 4 * k_nc - m.1) < 2 * k_nc := by
        split_ifs <;> omega
      rw [dite_eq_right hge, hradB2_first]
      have hsub_eq : (⟨if ((if m.1 % 2 = 0 then 4 * k_nc - 2 - m.1 else 4 * k_nc - m.1) - 2 * k_nc) % 2 = 0
          then 2 * k_nc - 2 - ((if m.1 % 2 = 0 then 4 * k_nc - 2 - m.1 else 4 * k_nc - m.1) - 2 * k_nc)
          else 2 * k_nc - ((if m.1 % 2 = 0 then 4 * k_nc - 2 - m.1 else 4 * k_nc - m.1) - 2 * k_nc),
          by split_ifs <;> omega⟩ : Fin (2 * k_nc)) = m := by
        apply Fin.ext; dsimp only; split_ifs <;> omega
      congr 1; apply congrArg pos2; apply congrArg pathNC; exact hsub_eq
    rw [h1, h2]
    exact hq_ends (pathNC m)
  have hLnc_cot : IsCoterminal (List.ofFn L_nc) (List.ofFn P_nc)
      (T.outerSubgraph arcChoice
        (T.fullTrace hR (hN_shift.grounded ⟨0, by nlinarith⟩) (hN_shift.avoids_center ⟨0, by nlinarith⟩))) := by
    have hcot_raw := subfamily_coterminal_next_ring T hR hCyl arcChoice (by omega) hN
      (show t < ⟨t.1 + 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega)) P hP_orth hP_disj
      hQ hQ_cot L_nc (fun m => List.getElem_mem _)
      (fun m => radF (pathNC m)) (fun m => radL (pathNC m)) (fun m => hrad_ne _)
      (fun m => ⟨hradF _, hradL _⟩)
    have hU_P : unionPaths (List.ofFn fun j : Fin (2 * (2 * k_nc)) =>
          P (if h : j.1 < 2 * k_nc then radF (pathNC ⟨j.1, h⟩) else radL (pathNC ⟨j.1 - 2 * k_nc, by omega⟩))) =
        unionPaths (List.ofFn P_nc) := by
      have hset_eq : ∀ q : Fin (2 * k_nc),
          ({P (radF (pathNC q)), P (radL (pathNC q))} : Set Path) =
          {P (radOfBank1 (pathNC q)), P (radOfBank2 (pathNC q))} := fun q => by
        dsimp only [radOfBank1, radOfBank2]; split_ifs
        · rfl
        · exact Set.pair_comm _ _
      have hmem_iff : ∀ rPath : Path,
          (rPath ∈ List.ofFn fun j : Fin (2 * (2 * k_nc)) =>
            P (if h : j.1 < 2 * k_nc then radF (pathNC ⟨j.1, h⟩) else radL (pathNC ⟨j.1 - 2 * k_nc, by omega⟩))) ↔
          rPath ∈ List.ofFn P_nc := by
        intro rPath
        simp only [List.mem_ofFn]
        constructor
        · rintro ⟨j, rfl⟩
          by_cases hj : j.1 < 2 * k_nc
          · let m : Fin (2 * k_nc) := ⟨j.1, hj⟩
            have hmem : P (if h : j.1 < 2 * k_nc then radF (pathNC ⟨j.1, h⟩) else radL (pathNC ⟨j.1 - 2 * k_nc, by omega⟩)) ∈
                ({P (radOfBank1 (pathNC m)), P (radOfBank2 (pathNC m))} : Set Path) := by
              rw [← hset_eq m]; simp [hj, m]
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
            rcases hmem with h1 | h2
            · refine ⟨nestedCrossesPairA k_nc m, ?_⟩
              rw [h1]; simp [P_nc, nestedCrossesPairA, colToRad, m.2]
            · refine ⟨nestedCrossesPairB k_nc m, ?_⟩
              rw [h2]; dsimp only [P_nc, nestedCrossesPairB, colToRad]
              have hge : ¬ (if m.1 % 2 = 0 then 4 * k_nc - 2 - m.1 else 4 * k_nc - m.1) < 2 * k_nc := by
                split_ifs <;> omega
              rw [dite_eq_right hge]
              congr 3; apply Fin.ext; dsimp only; split_ifs <;> omega
          · let m : Fin (2 * k_nc) := ⟨j.1 - 2 * k_nc, by omega⟩
            have hmem : P (if h : j.1 < 2 * k_nc then radF (pathNC ⟨j.1, h⟩) else radL (pathNC ⟨j.1 - 2 * k_nc, by omega⟩)) ∈
                ({P (radOfBank1 (pathNC m)), P (radOfBank2 (pathNC m))} : Set Path) := by
              rw [← hset_eq m]; simp [hj, m]
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
            rcases hmem with h1 | h2
            · refine ⟨nestedCrossesPairA k_nc m, ?_⟩
              rw [h1]; simp [P_nc, nestedCrossesPairA, colToRad, m.2]
            · refine ⟨nestedCrossesPairB k_nc m, ?_⟩
              rw [h2]; dsimp only [P_nc, nestedCrossesPairB, colToRad]
              have hge : ¬ (if m.1 % 2 = 0 then 4 * k_nc - 2 - m.1 else 4 * k_nc - m.1) < 2 * k_nc := by
                split_ifs <;> omega
              rw [dite_eq_right hge]
              congr 3; apply Fin.ext; dsimp only; split_ifs <;> omega
        · rintro ⟨c, rfl⟩
          by_cases hc : c.1 < 2 * k_nc
          · let m : Fin (2 * k_nc) := ⟨c.1, hc⟩
            have hmem : P_nc c ∈ ({P (radF (pathNC m)), P (radL (pathNC m))} : Set Path) := by
              rw [hset_eq m]; left; simp [P_nc, colToRad, hc, m]
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
            rcases hmem with h1 | h2
            · exact ⟨⟨m.1, by omega⟩, by simp [m.2, ← h1]⟩
            · exact ⟨⟨2 * k_nc + m.1, by omega⟩, by simp [show ¬ 2 * k_nc + m.1 < 2 * k_nc by omega, ← h2]⟩
          · let m : Fin (2 * k_nc) := ⟨if (c.1 - 2 * k_nc) % 2 = 0 then 2 * k_nc - 2 - (c.1 - 2 * k_nc)
                else 2 * k_nc - (c.1 - 2 * k_nc), by split_ifs <;> omega⟩
            have hmem : P_nc c ∈ ({P (radF (pathNC m)), P (radL (pathNC m))} : Set Path) := by
              rw [hset_eq m]; right; simp [P_nc, colToRad, hc, m]
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
            rcases hmem with h1 | h2
            · exact ⟨⟨m.1, by omega⟩, by simp [m.2, ← h1]⟩
            · exact ⟨⟨2 * k_nc + m.1, by omega⟩, by simp [show ¬ 2 * k_nc + m.1 < 2 * k_nc by omega, ← h2]⟩
      unfold unionPaths
      congr 1
      · ext v; simp only [Set.mem_ofPred_eq]
        exact ⟨fun ⟨q, hq, hv⟩ => ⟨q, (hmem_iff q).mp hq, hv⟩,
          fun ⟨q, hq, hv⟩ => ⟨q, (hmem_iff q).mpr hq, hv⟩⟩
      · ext e; simp only [Set.mem_ofPred_eq]
        exact ⟨fun ⟨q, hq, he⟩ => ⟨q, (hmem_iff q).mp hq, he⟩,
          fun ⟨q, hq, he⟩ => ⟨q, (hmem_iff q).mpr hq, he⟩⟩
    unfold IsCoterminal Subgraph.AgreesOn at hcot_raw ⊢
    rw [← hU_P]
    have hidx0 : (⟨t.1 + 1 + 0, by omega⟩ : Fin s) = ⟨t.1 + 1, by omega⟩ := Fin.ext (Nat.add_zero _)
    simpa only [hN_shift, IsNest.shift, hidx0] using hcot_raw
  obtain ⟨M_K, hM_K, _⟩ := T.ktw_corollary_8_2 hR hCyl hS.2.1 arcChoice
    hp (le_refl k_nc) (le_refl (4 * p ^ 2)) hN_shift P_nc hPnc_orth
    hPnc_disj hPnc_cyc L_nc
    (fun m => (hQ.1 _ (List.getElem_mem _)).1)
    (fun m₁ m₂ hne => Set.disjoint_left.mpr fun v hv1 hv2 =>
      hQ.2.1 (pathNC m₁) (pathNC m₂) (fun h => hne (hpathNC_inj h)) v hv1 hv2)
    (Or.inl hLnc_nc) hLnc_cot
  exact ⟨M_K, hM_K⟩

/-- **Lemma 10.5 (Disjoint crossing pairs on a cycle)** (`\label{lem:crossing-budget}`, Section 10):

Fix `p ≥ 5`, `r ≥ 4`. Put `L = max {4r, 2p^2}` and `B_p(r) = 37^{36L}`.
In a cylindrical rendition `(S, R)` with nest `C` of size `s`, let `t : Fin s` satisfy
`t.1 + 4p^2 + 1 < s` (so `4p^2 + 1` more cycles follow `C_t`). Let `Q` be a transaction of `S`
coterminal on `O_t^{full}` with `k` pairwise vertex-disjoint orthogonal radial paths `P` whose
society ends contain all endpoints of `Q`, and suppose `Q` contains `M ≥ B_p(r)` pairwise disjoint
crossing pairs `(pair1 i, pair2 i)`. Given any first society vertex `s₀ ∈ S.sites`:
* either `S.graph` contains `K_p` as a minor (`(completeGraph p).HasMinor S.graph`),
* or `Q` has a thickness-`r` crosscap subfamily reading `AA` from `s₀` and coterminal with its
  `2r` radial paths on `O_{t+1}^{full}`,
* or `Q` has a thickness-`r` handle subfamily reading `ABA^R B^R` from `s₀` and coterminal with
  its `4r` radial paths on `O_{t+1}^{full}`. -/
theorem lemma_10_5 {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {p r s : ℕ} (hp : 5 ≤ p) (hr : 4 ≤ r)
    {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (t : Fin s) (ht_rings : t.1 + 4 * p ^ 2 + 1 < s)
    {k : ℕ} (P : Fin k → Path)
    (hP_orth : ∀ c : Fin k, T.IsOrthogonal arcChoice (by omega)
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (P c))
    (hP_disj : ∀ c₁ c₂ : Fin k, c₁ ≠ c₂ →
      Disjoint {v | v ∈ (P c₁).verts} {v | v ∈ (P c₂).verts})
    {Q : Transaction} (hQ : Q.IsTransaction S)
    (hQ_ends_in_P : ∀ v ∈ Q.ends, ∃ c : Fin k, v = (P c).first)
    (hQ_cot : IsCoterminal Q.paths (List.ofFn P)
      (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded t) (hN.avoids_center t))))
    {M : ℕ} (hM : crossingBudget p r ≤ M)
    (pair1 pair2 : Fin M → Fin Q.paths.length)
    (hdisj_pairs : (∀ i : Fin M, pair1 i ≠ pair2 i) ∧
      Function.Injective pair1 ∧ Function.Injective pair2 ∧
      ∀ i j : Fin M, pair1 i ≠ pair2 j)
    (hcross : ∀ i : Fin M, PathsCross S.sites Q.paths[pair1 i] Q.paths[pair2 i])
    (s₀ : ℕ) :
    (completeGraph p).HasMinor S.graph ∨
    (∃ (idx : Fin r → Fin Q.paths.length) (radSel : Fin (2 * r) → Fin k),
      Function.Injective idx ∧ Function.Injective radSel ∧
      IsCrosscapLetter S.sites s₀ (fun i => Q.paths[idx i]) ∧
      IsCoterminal (List.ofFn fun i => Q.paths[idx i]) (List.ofFn fun j => P (radSel j))
        (T.outerSubgraph arcChoice
          (T.fullTrace hR (hN.grounded ⟨t.1 + 1, by omega⟩) (hN.avoids_center ⟨t.1 + 1, by omega⟩)))) ∨
    (∃ (idxA idxB : Fin r → Fin Q.paths.length) (radSel : Fin (4 * r) → Fin k),
      Function.Injective idxA ∧ Function.Injective idxB ∧ (∀ i j, idxA i ≠ idxB j) ∧
      Function.Injective radSel ∧
      IsHandleLetter S.sites s₀ (fun i => Q.paths[idxA i]) (fun i => Q.paths[idxB i]) ∧
      IsCoterminal (List.ofFn (fun i => Q.paths[idxA i]) ++ List.ofFn (fun i => Q.paths[idxB i]))
        (List.ofFn fun j => P (radSel j))
        (T.outerSubgraph arcChoice
          (T.fullTrace hR (hN.grounded ⟨t.1 + 1, by omega⟩) (hN.avoids_center ⟨t.1 + 1, by omega⟩)))) := by
  classical
  -- Step 1: Extract the two consecutive ordered boundaries `bank1, bank2` for `Q`.
  have hQ_tb : IsTwoBankPairing S.sites (Q.paths.map fun q => (q.first, q.last)) :=
    hQ.isTwoBankPairing
  obtain ⟨bankA, bankB, πQ, eQ, hord_AB, hmatch_Q⟩ :=
    IsTwoBankPairing.exists_banks_perm hS.2.1 hQ_tb
  let mQ := Q.paths.length
  let ps := Q.paths.map fun q => (q.first, q.last)
  let bank1 := List.ofFn bankA
  let bank2 := List.ofFn bankB
  have hnd_banks : (bank1 ++ bank2).Nodup := hord_AB.nodup hS.2.1
  have hlen_b1 : bank1.length = ps.length := by simp [bank1, ps]
  have hlen_b2 : bank2.length = ps.length := by simp [bank2, ps]
  -- For each path `q : Fin Q.paths.length`, record its unique boundary-1 index `pos1 q` and
  -- boundary-2 index `pos2 q`.
  let pos1 (q : Fin Q.paths.length) : ℕ := (eQ ⟨q.1, by simp [q.2]⟩).1
  let pos2 (q : Fin Q.paths.length) : ℕ := (πQ (eQ ⟨q.1, by simp [q.2]⟩)).1
  have hpos1_lt : ∀ q : Fin Q.paths.length, pos1 q < bank1.length := fun q => by
    rw [hlen_b1]; exact (eQ ⟨q.1, by simp [q.2]⟩).2
  have hpos2_lt : ∀ q : Fin Q.paths.length, pos2 q < bank2.length := fun q => by
    rw [hlen_b2]; exact (πQ (eQ ⟨q.1, by simp [q.2]⟩)).2
  have hpos1_inj : Function.Injective pos1 := fun q₁ q₂ h => by
    have he := eQ.injective (Fin.ext h)
    exact Fin.ext (by have := congrArg Fin.val he; exact this)
  have hpos2_inj : Function.Injective pos2 := fun q₁ q₂ h => by
    have he := eQ.injective (πQ.injective (Fin.ext h))
    exact Fin.ext (by have := congrArg Fin.val he; exact this)
  have hq_ends : ∀ q : Fin Q.paths.length,
      (Q.paths[q].first = bank1[pos1 q]'(hpos1_lt q) ∧ Q.paths[q].last = bank2[pos2 q]'(hpos2_lt q)) ∨
      (Q.paths[q].first = bank2[pos2 q]'(hpos2_lt q) ∧ Q.paths[q].last = bank1[pos1 q]'(hpos1_lt q)) := by
    intro q
    let qp : Fin ps.length := ⟨q.1, by simp [ps, q.2]⟩
    have hm := hmatch_Q qp
    have hps_q : ps[qp] = (Q.paths[q].first, Q.paths[q].last) := by simp [ps, qp]
    rw [hps_q] at hm
    simpa [bank1, bank2, pos1, pos2, qp] using hm
  -- Helper: radial lookup for any path `q` of `Q`.
  have hP_first_inj : Function.Injective (fun c : Fin k => (P c).first) := fun c₁ c₂ hEq => by
    by_contra hne
    have hmem : ∀ c : Fin k, (P c).first ∈ (P c).verts := fun c => by
      cases hv : (P c).verts with
      | nil => exact ((hP_orth c).1.1.1 hv).elim
      | cons x xs => simp [Path.first, hv]
    dsimp only at hEq
    exact Set.disjoint_left.mp (hP_disj c₁ c₂ hne) (hmem c₁) (hEq.symm ▸ hmem c₂)
  have hrad_of_first : ∀ q : Fin Q.paths.length, ∃ c : Fin k, Q.paths[q].first = (P c).first := fun q =>
    hQ_ends_in_P _ (by rw [Transaction.ends, List.mem_flatMap]; exact ⟨Q.paths[q], List.getElem_mem q.2, by simp⟩)
  have hrad_of_last : ∀ q : Fin Q.paths.length, ∃ c : Fin k, Q.paths[q].last = (P c).first := fun q =>
    hQ_ends_in_P _ (by rw [Transaction.ends, List.mem_flatMap]; exact ⟨Q.paths[q], List.getElem_mem q.2, by simp⟩)
  choose radF hradF using hrad_of_first
  choose radL hradL using hrad_of_last
  have hrad_ne : ∀ q : Fin Q.paths.length, radF q ≠ radL q := fun q h => by
    have hne := hQ_tb.fst_ne_snd (List.mem_map.mpr ⟨Q.paths[q], List.getElem_mem q.2, rfl⟩)
    exact hne ((hradF q).trans (h ▸ (hradL q).symm))
  have hrad_disj_paths : ∀ {q₁ q₂ : Fin Q.paths.length}, q₁ ≠ q₂ →
      radF q₁ ≠ radF q₂ ∧ radF q₁ ≠ radL q₂ ∧ radL q₁ ≠ radF q₂ ∧ radL q₁ ≠ radL q₂ := by
    intro q₁ q₂ hne
    have hdisj := hQ.2.1 q₁ q₂ hne
    have hf1 : Q.paths[q₁].first ∈ Q.paths[q₁].verts := by
      cases hv : Q.paths[q₁].verts with
      | nil => exact ((hQ.1 _ (List.getElem_mem q₁.2)).1.1 hv).elim
      | cons x xs => rw [Path.first, hv]; simp
    have hl1 : Q.paths[q₁].last ∈ Q.paths[q₁].verts := by
      have hne' := (hQ.1 _ (List.getElem_mem q₁.2)).1.1
      unfold Path.last; generalize Q.paths[q₁].verts = vs at hne' ⊢
      induction vs using List.reverseRecOn with
      | nil => exact (hne' rfl).elim
      | append_singleton xs x _ => simp
    have hf2 : Q.paths[q₂].first ∈ Q.paths[q₂].verts := by
      cases hv : Q.paths[q₂].verts with
      | nil => exact ((hQ.1 _ (List.getElem_mem q₂.2)).1.1 hv).elim
      | cons x xs => rw [Path.first, hv]; simp
    have hl2 : Q.paths[q₂].last ∈ Q.paths[q₂].verts := by
      have hne' := (hQ.1 _ (List.getElem_mem q₂.2)).1.1
      unfold Path.last; generalize Q.paths[q₂].verts = vs at hne' ⊢
      induction vs using List.reverseRecOn with
      | nil => exact (hne' rfl).elim
      | append_singleton xs x _ => simp
    refine ⟨fun h => hdisj _ hf1 (((hradF q₁).trans (h ▸ (hradF q₂).symm)) ▸ hf2),
      fun h => hdisj _ hf1 (((hradF q₁).trans (h ▸ (hradL q₂).symm)) ▸ hl2),
      fun h => hdisj _ hl1 (((hradL q₁).trans (h ▸ (hradF q₂).symm)) ▸ hf2),
      fun h => hdisj _ hl1 (((hradL q₁).trans (h ▸ (hradL q₂).symm)) ▸ hl2)⟩
  -- Step 2: Order each crossing pair `i : Fin M` as `(aIdx i, bIdx i)` with `pos1 (aIdx i) < pos1 (bIdx i)`
  -- (and hence also `pos2 (aIdx i) < pos2 (bIdx i)` since they cross!).
  let aIdx (i : Fin M) : Fin Q.paths.length :=
    if pos1 (pair1 i) < pos1 (pair2 i) then pair1 i else pair2 i
  let bIdx (i : Fin M) : Fin Q.paths.length :=
    if pos1 (pair1 i) < pos1 (pair2 i) then pair2 i else pair1 i
  have ha_lt_b_1 : ∀ i : Fin M, pos1 (aIdx i) < pos1 (bIdx i) := by
    intro i
    have hne : pos1 (pair1 i) ≠ pos1 (pair2 i) := fun h => hdisj_pairs.1 i (hpos1_inj h)
    dsimp only [aIdx, bIdx]; split_ifs <;> omega
  have ha_lt_b_2 : ∀ i : Fin M, pos2 (aIdx i) < pos2 (bIdx i) := by
    intro i
    have hc := hcross i
    have hne1 : pos1 (pair1 i) ≠ pos1 (pair2 i) := fun h => hdisj_pairs.1 i (hpos1_inj h)
    have hne2 : pos2 (pair1 i) ≠ pos2 (pair2 i) := fun h => hdisj_pairs.1 i (hpos2_inj h)
    have hiff := (pathsCross_between_banks_iff hS.2.1 hord_AB (hpos1_lt _) (hpos1_lt _)
      (hpos2_lt _) (hpos2_lt _) (hq_ends (pair1 i)) (hq_ends (pair2 i)) hne1 hne2).mp hc
    dsimp only [aIdx, bIdx]; split_ifs with hlt
    · exact hiff.mp hlt
    · have : ¬ pos2 (pair1 i) < pos2 (pair2 i) := fun h => hlt (hiff.mpr h)
      omega
  have hab_disj : (∀ i : Fin M, aIdx i ≠ bIdx i) ∧
      Function.Injective aIdx ∧ Function.Injective bIdx ∧
      ∀ i j : Fin M, aIdx i ≠ bIdx j := by
    refine ⟨fun i => fun h => by have := ha_lt_b_1 i; rw [h] at this; omega,
      fun i j h => ?_, fun i j h => ?_, fun i j h => ?_⟩
    · dsimp only [aIdx] at h; split_ifs at h
      · exact hdisj_pairs.2.1 h
      · exact (hdisj_pairs.2.2.2 i j h).elim
      · exact (hdisj_pairs.2.2.2 j i h.symm).elim
      · exact hdisj_pairs.2.2.1 h
    · dsimp only [bIdx] at h; split_ifs at h
      · exact hdisj_pairs.2.2.1 h
      · exact (hdisj_pairs.2.2.2 j i h.symm).elim
      · exact (hdisj_pairs.2.2.2 i j h).elim
      · exact hdisj_pairs.2.1 h
    · dsimp only [aIdx, bIdx] at h; split_ifs at h
      · exact hdisj_pairs.2.2.2 i j h
      · have hij := hdisj_pairs.2.1 h; subst hij; omega
      · have hij := hdisj_pairs.2.2.1 h; subst hij; omega
      · exact hdisj_pairs.2.2.2 j i h.symm
  -- Step 3: Apply greedy monochromatic-record extraction (`ramsey_monochromatic_pairs`) to `List.range M`.
  let L : ℕ := max (4 * r) (2 * p ^ 2)
  let pairColor (i j : ℕ) : Fin 36 :=
    if hi : i < M then
      if hj : j < M then
        pairRecord (pos1 (aIdx ⟨i, hi⟩)) (pos1 (bIdx ⟨i, hi⟩))
          (pos2 (aIdx ⟨i, hi⟩)) (pos2 (bIdx ⟨i, hi⟩))
          (pos1 (aIdx ⟨j, hj⟩)) (pos1 (bIdx ⟨j, hj⟩))
          (pos2 (aIdx ⟨j, hj⟩)) (pos2 (bIdx ⟨j, hj⟩))
      else ⟨0, by omega⟩
    else ⟨0, by omega⟩
  obtain ⟨cStar, ys, hys_len, hys_sub, hys_col⟩ :=
    ramsey_monochromatic_pairs pairColor L (List.range M) (by simpa [crossingBudget, L] using hM)
  have hys_lt : ∀ i : Fin L, ys[i.1]'(by omega) < M := fun i =>
    List.mem_range.mp (hys_sub.subset (List.getElem_mem (by omega)))
  let idxP (i : Fin L) : Fin M := ⟨ys[i.1]'(by omega), hys_lt i⟩
  have hidxP_inj : Function.Injective idxP := by
    have hnd_ys : ys.Nodup := hys_sub.nodup List.nodup_range
    intro i j h
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd_ys).mp (congrArg Fin.val h))
  -- All pairs `i < j < L` have the exact same 4 boundary-1 comparisons and 4 boundary-2
  -- comparisons!
  have hrec_eq : ∀ i j : Fin L, i < j →
      pairRecord (pos1 (aIdx (idxP i))) (pos1 (bIdx (idxP i)))
        (pos2 (aIdx (idxP i))) (pos2 (bIdx (idxP i)))
        (pos1 (aIdx (idxP j))) (pos1 (bIdx (idxP j)))
        (pos2 (aIdx (idxP j))) (pos2 (bIdx (idxP j))) = cStar := by
    intro i j hij
    have h := hys_col i.1 (by omega) j.1 (by omega) hij
    simp only [pairColor, hys_lt i, hys_lt j, ↓reduceDIte] at h
    exact h
  have hL_ge2 : 2 ≤ L := by dsimp only [L]; omega
  let i0 : Fin L := ⟨0, by omega⟩
  let i1 : Fin L := ⟨1, by omega⟩
  have hcmp : ∀ i j : Fin L, i < j →
      ((pos1 (aIdx (idxP i)) < pos1 (aIdx (idxP j)) ↔ pos1 (aIdx (idxP i0)) < pos1 (aIdx (idxP i1))) ∧
       (pos1 (bIdx (idxP i)) < pos1 (bIdx (idxP j)) ↔ pos1 (bIdx (idxP i0)) < pos1 (bIdx (idxP i1))) ∧
       (pos1 (aIdx (idxP i)) < pos1 (bIdx (idxP j)) ↔ pos1 (aIdx (idxP i0)) < pos1 (bIdx (idxP i1))) ∧
       (pos1 (bIdx (idxP i)) < pos1 (aIdx (idxP j)) ↔ pos1 (bIdx (idxP i0)) < pos1 (aIdx (idxP i1)))) ∧
      ((pos2 (aIdx (idxP i)) < pos2 (aIdx (idxP j)) ↔ pos2 (aIdx (idxP i0)) < pos2 (aIdx (idxP i1))) ∧
       (pos2 (bIdx (idxP i)) < pos2 (bIdx (idxP j)) ↔ pos2 (bIdx (idxP i0)) < pos2 (bIdx (idxP i1))) ∧
       (pos2 (aIdx (idxP i)) < pos2 (bIdx (idxP j)) ↔ pos2 (aIdx (idxP i0)) < pos2 (bIdx (idxP i1))) ∧
       (pos2 (bIdx (idxP i)) < pos2 (aIdx (idxP j)) ↔ pos2 (bIdx (idxP i0)) < pos2 (aIdx (idxP i1)))) := by
    intro i j hij
    have heq := (hrec_eq i j hij).trans (hrec_eq i0 i1 (Fin.mk_lt_mk.mpr (by omega))).symm
    have hval := congrArg Fin.val heq
    dsimp only [pairRecord] at hval
    have hc1 : interleaveCode (pos1 (aIdx (idxP i))) (pos1 (bIdx (idxP i)))
        (pos1 (aIdx (idxP j))) (pos1 (bIdx (idxP j))) =
        interleaveCode (pos1 (aIdx (idxP i0))) (pos1 (bIdx (idxP i0)))
        (pos1 (aIdx (idxP i1))) (pos1 (bIdx (idxP i1))) := by
      apply Fin.ext; omega
    have hc2 : interleaveCode (pos2 (aIdx (idxP i))) (pos2 (bIdx (idxP i)))
        (pos2 (aIdx (idxP j))) (pos2 (bIdx (idxP j))) =
        interleaveCode (pos2 (aIdx (idxP i0))) (pos2 (bIdx (idxP i0)))
        (pos2 (aIdx (idxP i1))) (pos2 (bIdx (idxP i1))) := by
      apply Fin.ext; omega
    have hne_ij : idxP i ≠ idxP j := fun h => absurd (hidxP_inj h) (ne_of_lt hij)
    have hne_01 : idxP i0 ≠ idxP i1 := fun h => absurd (hidxP_inj h) (by simp [i0, i1])
    refine ⟨interleaveCode_comparisons (ha_lt_b_1 _) (ha_lt_b_1 _)
      ⟨fun h => hne_ij (hab_disj.2.1 (hpos1_inj h)),
       fun h => hab_disj.2.2.2 _ _ (hpos1_inj h),
       fun h => hab_disj.2.2.2 _ _ (hpos1_inj h).symm,
       fun h => hne_ij (hab_disj.2.2.1 (hpos1_inj h))⟩
      (ha_lt_b_1 _) (ha_lt_b_1 _)
      ⟨fun h => hne_01 (hab_disj.2.1 (hpos1_inj h)),
       fun h => hab_disj.2.2.2 _ _ (hpos1_inj h),
       fun h => hab_disj.2.2.2 _ _ (hpos1_inj h).symm,
       fun h => hne_01 (hab_disj.2.2.1 (hpos1_inj h))⟩ hc1,
      interleaveCode_comparisons (ha_lt_b_2 _) (ha_lt_b_2 _)
      ⟨fun h => hne_ij (hab_disj.2.1 (hpos2_inj h)),
       fun h => hab_disj.2.2.2 _ _ (hpos2_inj h),
       fun h => hab_disj.2.2.2 _ _ (hpos2_inj h).symm,
       fun h => hne_ij (hab_disj.2.2.1 (hpos2_inj h))⟩
      (ha_lt_b_2 _) (ha_lt_b_2 _)
      ⟨fun h => hne_01 (hab_disj.2.1 (hpos2_inj h)),
       fun h => hab_disj.2.2.2 _ _ (hpos2_inj h),
       fun h => hab_disj.2.2.2 _ _ (hpos2_inj h).symm,
       fun h => hne_01 (hab_disj.2.2.1 (hpos2_inj h))⟩ hc2⟩
  -- Helper calls to the extracted crosscap and handle builders!
  let hbuild_crosscap := lemma_10_5_build_crosscap T hR hCyl arcChoice (by omega : 1 ≤ r) hN t (by omega)
    P hP_orth hP_disj hQ hQ_cot hord_AB pos1 pos2 hpos1_lt hpos2_lt hq_ends radF radL hradF hradL
    hrad_ne hrad_disj_paths s₀
  let hbuild_handle := lemma_10_5_build_handle T hR hCyl arcChoice (by omega : 1 ≤ r) hN t (by omega)
    P hP_orth hP_disj hQ hQ_cot hord_AB pos1 pos2 hpos1_lt hpos2_lt hq_ends radF radL hradF hradL
    hrad_ne hrad_disj_paths s₀
  -- Step 4: Four-way case split on the monochromatic record `cStar`!
  -- Case 1: `a`'s cross (`pos1(a_0) < pos1(a_1) ↔ pos2(a_0) < pos2(a_1)`).
  by_cases ha_cross : pos1 (aIdx (idxP i0)) < pos1 (aIdx (idxP i1)) ↔
      pos2 (aIdx (idxP i0)) < pos2 (aIdx (idxP i1))
  · right; left
    let fam : Fin (2 * r) → Fin Q.paths.length := fun i => aIdx (idxP ⟨i.1, by dsimp [L]; omega⟩)
    apply hbuild_crosscap fam
      (fun i j h => Fin.ext (by
        have := congrArg Fin.val (hidxP_inj (hab_disj.2.1 h)); exact this))
    by_cases h1 : pos1 (aIdx (idxP i0)) < pos1 (aIdx (idxP i1))
    · left; intro i j hij
      have hc := hcmp ⟨i.1, by dsimp [L]; omega⟩ ⟨j.1, by dsimp [L]; omega⟩ (Fin.mk_lt_mk.mpr hij)
      exact ⟨hc.1.1.mpr h1, hc.2.1.mpr (ha_cross.mp h1)⟩
    · right; intro i j hij
      have hc := hcmp ⟨i.1, by dsimp [L]; omega⟩ ⟨j.1, by dsimp [L]; omega⟩ (Fin.mk_lt_mk.mpr hij)
      have hne1 : pos1 (fam i) ≠ pos1 (fam j) := fun h =>
        absurd (hidxP_inj (hab_disj.2.1 (hpos1_inj h))) (by
          intro h'; exact ne_of_lt hij (Fin.ext (by have := congrArg Fin.val h'; exact this)))
      have hne2 : pos2 (fam i) ≠ pos2 (fam j) := fun h =>
        absurd (hidxP_inj (hab_disj.2.1 (hpos2_inj h))) (by
          intro h'; exact ne_of_lt hij (Fin.ext (by have := congrArg Fin.val h'; exact this)))
      have hnl1 : ¬ pos1 (fam i) < pos1 (fam j) := fun h => h1 (hc.1.1.mp h)
      have hnl2 : ¬ pos2 (fam i) < pos2 (fam j) := fun h => h1 (ha_cross.mpr (hc.2.1.mp h))
      exact ⟨by omega, by omega⟩
  -- Case 2: `b`'s cross (`pos1(b_0) < pos1(b_1) ↔ pos2(b_0) < pos2(b_1)`).
  · by_cases hb_cross : pos1 (bIdx (idxP i0)) < pos1 (bIdx (idxP i1)) ↔
        pos2 (bIdx (idxP i0)) < pos2 (bIdx (idxP i1))
    · right; left
      let fam : Fin (2 * r) → Fin Q.paths.length := fun i => bIdx (idxP ⟨i.1, by dsimp [L]; omega⟩)
      apply hbuild_crosscap fam
        (fun i j h => Fin.ext (by
          have := congrArg Fin.val (hidxP_inj (hab_disj.2.2.1 h)); exact this))
      by_cases h1 : pos1 (bIdx (idxP i0)) < pos1 (bIdx (idxP i1))
      · left; intro i j hij
        have hc := hcmp ⟨i.1, by dsimp [L]; omega⟩ ⟨j.1, by dsimp [L]; omega⟩ (Fin.mk_lt_mk.mpr hij)
        exact ⟨hc.1.2.1.mpr h1, hc.2.2.1.mpr (hb_cross.mp h1)⟩
      · right; intro i j hij
        have hc := hcmp ⟨i.1, by dsimp [L]; omega⟩ ⟨j.1, by dsimp [L]; omega⟩ (Fin.mk_lt_mk.mpr hij)
        have hne1 : pos1 (fam i) ≠ pos1 (fam j) := fun h =>
          absurd (hidxP_inj (hab_disj.2.2.1 (hpos1_inj h))) (by
            intro h'; exact ne_of_lt hij (Fin.ext (by have := congrArg Fin.val h'; exact this)))
        have hne2 : pos2 (fam i) ≠ pos2 (fam j) := fun h =>
          absurd (hidxP_inj (hab_disj.2.2.1 (hpos2_inj h))) (by
            intro h'; exact ne_of_lt hij (Fin.ext (by have := congrArg Fin.val h'; exact this)))
        have hnl1 : ¬ pos1 (fam i) < pos1 (fam j) := fun h => h1 (hc.1.2.1.mp h)
        have hnl2 : ¬ pos2 (fam i) < pos2 (fam j) := fun h => h1 (hb_cross.mpr (hc.2.2.1.mp h))
        exact ⟨by omega, by omega⟩
    -- Now neither `a`'s nor `b`'s cross: both families reverse order between boundaries!
    have hanti_a : ∀ (off : ℕ) (hoff : off + 2 * r ≤ L),
        (∀ i j : Fin (2 * r), i < j →
          pos1 (aIdx (idxP ⟨off + i.1, by omega⟩)) < pos1 (aIdx (idxP ⟨off + j.1, by omega⟩)) ∧
          pos2 (aIdx (idxP ⟨off + j.1, by omega⟩)) < pos2 (aIdx (idxP ⟨off + i.1, by omega⟩))) ∨
        (∀ i j : Fin (2 * r), i < j →
          pos1 (aIdx (idxP ⟨off + j.1, by omega⟩)) < pos1 (aIdx (idxP ⟨off + i.1, by omega⟩)) ∧
          pos2 (aIdx (idxP ⟨off + i.1, by omega⟩)) < pos2 (aIdx (idxP ⟨off + j.1, by omega⟩))) := by
      intro off hoff
      by_cases h1 : pos1 (aIdx (idxP i0)) < pos1 (aIdx (idxP i1))
      · left; intro i j hij
        have hc := hcmp ⟨off + i.1, by omega⟩ ⟨off + j.1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        have hlt1 := hc.1.1.mpr h1
        have hnl2 : ¬ pos2 (aIdx (idxP ⟨off + i.1, by omega⟩)) < pos2 (aIdx (idxP ⟨off + j.1, by omega⟩)) :=
          fun h => ha_cross ⟨fun _ => hc.2.1.mp h, fun _ => h1⟩
        have hne2 : pos2 (aIdx (idxP ⟨off + i.1, by omega⟩)) ≠ pos2 (aIdx (idxP ⟨off + j.1, by omega⟩)) := fun h =>
          absurd (hidxP_inj (hab_disj.2.1 (hpos2_inj h))) (by intro h'; have := congrArg Fin.val h'; dsimp only at this; omega)
        exact ⟨hlt1, by omega⟩
      · right; intro i j hij
        have hc := hcmp ⟨off + i.1, by omega⟩ ⟨off + j.1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        have hlt2_01 : pos2 (aIdx (idxP i0)) < pos2 (aIdx (idxP i1)) := by
          by_contra h2; exact ha_cross ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩
        have hlt2 := hc.2.1.mpr hlt2_01
        have hnl1 : ¬ pos1 (aIdx (idxP ⟨off + i.1, by omega⟩)) < pos1 (aIdx (idxP ⟨off + j.1, by omega⟩)) :=
          fun h => h1 (hc.1.1.mp h)
        have hne1 : pos1 (aIdx (idxP ⟨off + i.1, by omega⟩)) ≠ pos1 (aIdx (idxP ⟨off + j.1, by omega⟩)) := fun h =>
          absurd (hidxP_inj (hab_disj.2.1 (hpos1_inj h))) (by intro h'; have := congrArg Fin.val h'; dsimp only at this; omega)
        exact ⟨by omega, hlt2⟩
    have hanti_b : ∀ (off : ℕ) (hoff : off + 2 * r ≤ L),
        (∀ i j : Fin (2 * r), i < j →
          pos1 (bIdx (idxP ⟨off + i.1, by omega⟩)) < pos1 (bIdx (idxP ⟨off + j.1, by omega⟩)) ∧
          pos2 (bIdx (idxP ⟨off + j.1, by omega⟩)) < pos2 (bIdx (idxP ⟨off + i.1, by omega⟩))) ∨
        (∀ i j : Fin (2 * r), i < j →
          pos1 (bIdx (idxP ⟨off + j.1, by omega⟩)) < pos1 (bIdx (idxP ⟨off + i.1, by omega⟩)) ∧
          pos2 (bIdx (idxP ⟨off + i.1, by omega⟩)) < pos2 (bIdx (idxP ⟨off + j.1, by omega⟩))) := by
      intro off hoff
      by_cases h1 : pos1 (bIdx (idxP i0)) < pos1 (bIdx (idxP i1))
      · left; intro i j hij
        have hc := hcmp ⟨off + i.1, by omega⟩ ⟨off + j.1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        have hlt1 := hc.1.2.1.mpr h1
        have hnl2 : ¬ pos2 (bIdx (idxP ⟨off + i.1, by omega⟩)) < pos2 (bIdx (idxP ⟨off + j.1, by omega⟩)) :=
          fun h => hb_cross ⟨fun _ => hc.2.2.1.mp h, fun _ => h1⟩
        have hne2 : pos2 (bIdx (idxP ⟨off + i.1, by omega⟩)) ≠ pos2 (bIdx (idxP ⟨off + j.1, by omega⟩)) := fun h =>
          absurd (hidxP_inj (hab_disj.2.2.1 (hpos2_inj h))) (by intro h'; have := congrArg Fin.val h'; dsimp only at this; omega)
        exact ⟨hlt1, by omega⟩
      · right; intro i j hij
        have hc := hcmp ⟨off + i.1, by omega⟩ ⟨off + j.1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        have hlt2_01 : pos2 (bIdx (idxP i0)) < pos2 (bIdx (idxP i1)) := by
          by_contra h2; exact hb_cross ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩
        have hlt2 := hc.2.2.1.mpr hlt2_01
        have hnl1 : ¬ pos1 (bIdx (idxP ⟨off + i.1, by omega⟩)) < pos1 (bIdx (idxP ⟨off + j.1, by omega⟩)) :=
          fun h => h1 (hc.1.2.1.mp h)
        have hne1 : pos1 (bIdx (idxP ⟨off + i.1, by omega⟩)) ≠ pos1 (bIdx (idxP ⟨off + j.1, by omega⟩)) := fun h =>
          absurd (hidxP_inj (hab_disj.2.2.1 (hpos1_inj h))) (by intro h'; have := congrArg Fin.val h'; dsimp only at this; omega)
        exact ⟨by omega, hlt2⟩
    -- Case 3a: `a_0` crosses `b_1` (`pos1(a_0) < pos1(b_1) ↔ pos2(a_0) < pos2(b_1)`).
    by_cases hab_cross : pos1 (aIdx (idxP i0)) < pos1 (bIdx (idxP i1)) ↔
        pos2 (aIdx (idxP i0)) < pos2 (bIdx (idxP i1))
    · right; right
      let famA : Fin (2 * r) → Fin Q.paths.length := fun i => aIdx (idxP ⟨0 + i.1, by dsimp [L]; omega⟩)
      let famB : Fin (2 * r) → Fin Q.paths.length := fun j => bIdx (idxP ⟨2 * r + j.1, by dsimp [L]; omega⟩)
      have hfA : Function.Injective famA := fun i j h => Fin.ext (by
        have := congrArg Fin.val (hidxP_inj (hab_disj.2.1 h)); dsimp only at this; omega)
      have hfB : Function.Injective famB := fun i j h => Fin.ext (by
        have := congrArg Fin.val (hidxP_inj (hab_disj.2.2.1 h)); dsimp only at this; omega)
      by_cases h1 : pos1 (aIdx (idxP i0)) < pos1 (bIdx (idxP i1))
      · exact hbuild_handle famA famB hfA hfB (fun _ _ => hab_disj.2.2.2 _ _)
          (fun i j => by
            have hc := hcmp ⟨0 + i.1, by dsimp [L]; omega⟩ ⟨2 * r + j.1, by dsimp [L]; omega⟩ (Fin.mk_lt_mk.mpr (by omega))
            exact ⟨hc.1.2.2.1.mpr h1, hc.2.2.2.1.mpr (hab_cross.mp h1)⟩)
          (hanti_a 0 (by dsimp [L]; omega)) (hanti_b (2 * r) (by dsimp [L]; omega))
      · exact hbuild_handle famB famA hfB hfA (fun _ _ h => hab_disj.2.2.2 _ _ h.symm)
          (fun i j => by
            have hc := hcmp ⟨0 + j.1, by dsimp [L]; omega⟩ ⟨2 * r + i.1, by dsimp [L]; omega⟩ (Fin.mk_lt_mk.mpr (by omega))
            have hne1 : pos1 (famA j) ≠ pos1 (famB i) := fun h => hab_disj.2.2.2 _ _ (hpos1_inj h)
            have hne2 : pos2 (famA j) ≠ pos2 (famB i) := fun h => hab_disj.2.2.2 _ _ (hpos2_inj h)
            have hnl1 : ¬ pos1 (famA j) < pos1 (famB i) := fun h => h1 (hc.1.2.2.1.mp h)
            have hnl2 : ¬ pos2 (famA j) < pos2 (famB i) := fun h => h1 (hab_cross.mpr (hc.2.2.2.1.mp h))
            exact ⟨by omega, by omega⟩)
          (hanti_b (2 * r) (by dsimp [L]; omega)) (hanti_a 0 (by dsimp [L]; omega))
    -- Case 3b: `b_0` crosses `a_1` (`pos1(b_0) < pos1(a_1) ↔ pos2(b_0) < pos2(a_1)`).
    · by_cases hba_cross : pos1 (bIdx (idxP i0)) < pos1 (aIdx (idxP i1)) ↔
          pos2 (bIdx (idxP i0)) < pos2 (aIdx (idxP i1))
      · right; right
        let famB : Fin (2 * r) → Fin Q.paths.length := fun i => bIdx (idxP ⟨0 + i.1, by dsimp [L]; omega⟩)
        let famA : Fin (2 * r) → Fin Q.paths.length := fun j => aIdx (idxP ⟨2 * r + j.1, by dsimp [L]; omega⟩)
        have hfB : Function.Injective famB := fun i j h => Fin.ext (by
          have := congrArg Fin.val (hidxP_inj (hab_disj.2.2.1 h)); dsimp only at this; omega)
        have hfA : Function.Injective famA := fun i j h => Fin.ext (by
          have := congrArg Fin.val (hidxP_inj (hab_disj.2.1 h)); dsimp only at this; omega)
        by_cases h1 : pos1 (bIdx (idxP i0)) < pos1 (aIdx (idxP i1))
        · exact hbuild_handle famB famA hfB hfA (fun _ _ h => hab_disj.2.2.2 _ _ h.symm)
            (fun i j => by
              have hc := hcmp ⟨0 + i.1, by dsimp [L]; omega⟩ ⟨2 * r + j.1, by dsimp [L]; omega⟩ (Fin.mk_lt_mk.mpr (by omega))
              exact ⟨hc.1.2.2.2.mpr h1, hc.2.2.2.2.mpr (hba_cross.mp h1)⟩)
            (hanti_b 0 (by dsimp [L]; omega)) (hanti_a (2 * r) (by dsimp [L]; omega))
        · exact hbuild_handle famA famB hfA hfB (fun _ _ => hab_disj.2.2.2 _ _)
            (fun i j => by
              have hc := hcmp ⟨0 + j.1, by dsimp [L]; omega⟩ ⟨2 * r + i.1, by dsimp [L]; omega⟩ (Fin.mk_lt_mk.mpr (by omega))
              have hne1 : pos1 (famB j) ≠ pos1 (famA i) := fun h => hab_disj.2.2.2 _ _ (hpos1_inj h).symm
              have hne2 : pos2 (famB j) ≠ pos2 (famA i) := fun h => hab_disj.2.2.2 _ _ (hpos2_inj h).symm
              have hnl1 : ¬ pos1 (famB j) < pos1 (famA i) := fun h => h1 (hc.1.2.2.2.mp h)
              have hnl2 : ¬ pos2 (famB j) < pos2 (famA i) := fun h => h1 (hba_cross.mpr (hc.2.2.2.2.mp h))
              exact ⟨by omega, by omega⟩)
            (hanti_a (2 * r) (by dsimp [L]; omega)) (hanti_b 0 (by dsimp [L]; omega))
      -- Case 4: ONLY mates cross! Keep `k_nc = 2 * p ^ 2 ≤ L` pairs, forming a `2p^2`-nested
      -- crosses transaction, and apply `[KTW, Corollary 8.2]` on the shifted nest starting at `t + 1`!
      · left
        let k_nc : ℕ := 2 * p ^ 2
        have hk_nc_le : k_nc ≤ L := le_max_right _ _
        have hpos1_01 : pos1 (aIdx (idxP i0)) < pos1 (aIdx (idxP i1)) →
            pos1 (bIdx (idxP i0)) < pos1 (aIdx (idxP i1)) ∧
            pos2 (bIdx (idxP i1)) < pos2 (aIdx (idxP i0)) := by
          intro ha1
          have ha2 : ¬ pos2 (aIdx (idxP i0)) < pos2 (aIdx (idxP i1)) :=
            fun h => ha_cross ⟨fun _ => h, fun _ => ha1⟩
          have hne_a2 : pos2 (aIdx (idxP i0)) ≠ pos2 (aIdx (idxP i1)) := fun h =>
            absurd (hidxP_inj (hab_disj.2.1 (hpos2_inj h))) (by simp [i0, i1])
          have hy_a : pos2 (aIdx (idxP i1)) < pos2 (aIdx (idxP i0)) := by omega
          have hy_b0 : pos2 (aIdx (idxP i0)) < pos2 (bIdx (idxP i0)) := ha_lt_b_2 _
          have hy_ba : ¬ pos2 (bIdx (idxP i0)) < pos2 (aIdx (idxP i1)) := by omega
          have hx_ba : pos1 (bIdx (idxP i0)) < pos1 (aIdx (idxP i1)) := by
            by_contra hnot; exact hba_cross ⟨fun h => (hnot h).elim, fun h => (hy_ba h).elim⟩
          have hx_ab : pos1 (aIdx (idxP i0)) < pos1 (bIdx (idxP i1)) :=
            lt_trans (ha_lt_b_1 _) (lt_trans hx_ba (ha_lt_b_1 _))
          have hy_ab : ¬ pos2 (aIdx (idxP i0)) < pos2 (bIdx (idxP i1)) :=
            fun h => hab_cross ⟨fun _ => h, fun _ => hx_ab⟩
          have hne_ab2 : pos2 (aIdx (idxP i0)) ≠ pos2 (bIdx (idxP i1)) := fun h =>
            hab_disj.2.2.2 _ _ (hpos2_inj h)
          exact ⟨hx_ba, by omega⟩
        have hpos1_10 : ¬ pos1 (aIdx (idxP i0)) < pos1 (aIdx (idxP i1)) →
            pos1 (bIdx (idxP i1)) < pos1 (aIdx (idxP i0)) ∧
            pos2 (bIdx (idxP i0)) < pos2 (aIdx (idxP i1)) := by
          intro hna1
          have hne_a1 : pos1 (aIdx (idxP i0)) ≠ pos1 (aIdx (idxP i1)) := fun h =>
            absurd (hidxP_inj (hab_disj.2.1 (hpos1_inj h))) (by simp [i0, i1])
          have hx_a : pos1 (aIdx (idxP i1)) < pos1 (aIdx (idxP i0)) := by omega
          have hy_a : pos2 (aIdx (idxP i0)) < pos2 (aIdx (idxP i1)) := by
            by_contra hnot; exact ha_cross ⟨fun h => (hna1 h).elim, fun h => (hnot h).elim⟩
          have hx_ba : ¬ pos1 (bIdx (idxP i0)) < pos1 (aIdx (idxP i1)) := by
            have := ha_lt_b_1 (idxP i0); omega
          have hy_ba : pos2 (bIdx (idxP i0)) < pos2 (aIdx (idxP i1)) := by
            by_contra hnot; exact hba_cross ⟨fun h => (hx_ba h).elim, fun h => (hnot h).elim⟩
          have hy_ab : pos2 (aIdx (idxP i0)) < pos2 (bIdx (idxP i1)) :=
            lt_trans hy_a (ha_lt_b_2 _)
          have hx_ab : ¬ pos1 (aIdx (idxP i0)) < pos1 (bIdx (idxP i1)) :=
            fun h => hab_cross ⟨fun _ => hy_ab, fun _ => h⟩
          have hne_ab1 : pos1 (aIdx (idxP i0)) ≠ pos1 (bIdx (idxP i1)) := fun h =>
            hab_disj.2.2.2 _ _ (hpos1_inj h)
          exact ⟨by omega, hy_ba⟩
        -- Sort the `k_nc` pairs so `pos1 (a_u) < pos1 (b_u) < pos1 (a_v) < pos1 (b_v)` and
        -- `pos2 (a_v) < pos2 (b_v) < pos2 (a_u) < pos2 (b_u)` for all `u < v < k_nc`!
        let revNC : Bool := !decide (pos1 (aIdx (idxP i0)) < pos1 (aIdx (idxP i1)))
        let pOrd (u : Fin k_nc) : Fin L :=
          if revNC then ⟨k_nc - 1 - u.1, by omega⟩ else ⟨u.1, by omega⟩
        have hpOrd_inj : Function.Injective pOrd := by
          intro u v h; dsimp only [pOrd] at h; split_ifs at h <;>
            exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
        have hnc_order : ∀ u v : Fin k_nc, u < v →
            pos1 (bIdx (idxP (pOrd u))) < pos1 (aIdx (idxP (pOrd v))) ∧
            pos2 (bIdx (idxP (pOrd v))) < pos2 (aIdx (idxP (pOrd u))) := by
          intro u v huv
          by_cases h01 : pos1 (aIdx (idxP i0)) < pos1 (aIdx (idxP i1))
          · have hrev : revNC = false := by simp [revNC, h01]
            have hlt : pOrd u < pOrd v := by simp [pOrd, hrev]; exact huv
            have hc := hcmp (pOrd u) (pOrd v) hlt
            obtain ⟨hx, hy⟩ := hpos1_01 h01
            have h1 := hc.1.2.2.2.mpr hx
            have hne2 : pos2 (aIdx (idxP (pOrd u))) ≠ pos2 (bIdx (idxP (pOrd v))) := fun h =>
              hab_disj.2.2.2 _ _ (hpos2_inj h)
            have h2 : ¬ pos2 (aIdx (idxP (pOrd u))) < pos2 (bIdx (idxP (pOrd v))) :=
              fun h => by have := hc.2.2.2.1.mp h; omega
            exact ⟨h1, by omega⟩
          · have hrev : revNC = true := by simp [revNC, h01]
            have hlt : pOrd v < pOrd u := by simp [pOrd, hrev]; omega
            have hc := hcmp (pOrd v) (pOrd u) hlt
            obtain ⟨hx, hy⟩ := hpos1_10 h01
            have hne1 : pos1 (aIdx (idxP (pOrd v))) ≠ pos1 (bIdx (idxP (pOrd u))) := fun h =>
              hab_disj.2.2.2 _ _ (hpos1_inj h)
            have h1 : ¬ pos1 (aIdx (idxP (pOrd v))) < pos1 (bIdx (idxP (pOrd u))) :=
              fun h => by have := hc.1.2.2.1.mp h; omega
            have h2 := hc.2.2.2.2.mpr hy
            exact ⟨by omega, h2⟩
        exact lemma_10_5_build_nested_crosses T hS hR hCyl arcChoice (by omega : 1 ≤ p)
          hN t ht_rings P hP_orth hP_disj hQ hQ_cot hord_AB pos1 pos2 hpos1_lt hpos2_lt hq_ends
          radF radL hradF hradL hrad_ne
          (fun u => aIdx (idxP (pOrd u))) (fun u => bIdx (idxP (pOrd u)))
          (fun _ _ h => hpOrd_inj (hidxP_inj (hab_disj.2.1 h)))
          (fun _ _ h => hpOrd_inj (hidxP_inj (hab_disj.2.2.1 h)))
          (fun _ _ => hab_disj.2.2.2 _ _)
          (fun u => ha_lt_b_1 _) (fun u => ha_lt_b_2 _) hnc_order

end TracedMap

end

end MinorDecomp
