module

public import MinorDecomp.Nest.Lemma107Color
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import MinorDecomp.Wram.FastArithHook

/-!
# Multi-Path Mod-2 Telescoping Colorings and Cyclic Run Decomposition (`MultiChordColor`)

Provides the `ℤ/2ℤ` (`xor`) homology machinery shared by all three band surfaces (`AA^R` with
arbitrary `C_g`-excursions, crosscap `AA`, and handle `ABA^R B^R`) of **Lemma 10.7**
(`lem:band-step`):

1. **`xorParity p L`:** computes the mod-2 parity of `{x ∈ L | p x = true}`, invariant under
   `List.Perm` and equal to `decide ((L.filter p).length % 2 = 1)`.
2. **`sphere_multiPath_telescoping_color`:** extends `sphere_path_telescoping_color`
   (`Lemma107Color.lean`) by `foldl xor` to any list of pairwise edge-disjoint simple internal chord
   paths ending on a simple face `f` of a sphere map (`χ = 2`).
3. **`splitCyclicRuns`:** decomposes any cyclic sequence `Γ` carrying a `Bool` side classification
   that takes both values into maximal contiguous `true`-runs and `false`-runs whose endpoint lists
   are a 1-step rotation (`List.Perm`) of each other.
-/

namespace MinorDecomp

@[expose] public section

/-- Mod-2 parity of the number of elements `x ∈ L` with `p x = true`. -/
def xorParity {α : Type*} (p : α → Bool) (L : List α) : Bool :=
  L.foldl (fun acc x => xor acc (p x)) false

end

public section

/-! ## 1. Elementary `xorParity` lemmas -/

private theorem foldl_xor_init {α : Type*} (p : α → Bool) (L : List α) (b : Bool) :
    L.foldl (fun acc x => xor acc (p x)) b = xor b (xorParity p L) := by
  induction L generalizing b with
  | nil => simp [xorParity]
  | cons a tl ih =>
    simp only [List.foldl_cons, xorParity]
    rw [ih (xor b (p a)), ih (xor false (p a)), Bool.false_xor, Bool.xor_assoc]

theorem xorParity_nil {α : Type*} (p : α → Bool) : xorParity p [] = false := rfl

theorem xorParity_cons {α : Type*} (p : α → Bool) (a : α) (L : List α) :
    xorParity p (a :: L) = xor (p a) (xorParity p L) := by
  simp only [xorParity, List.foldl_cons, Bool.false_xor]
  exact foldl_xor_init p L (p a)

theorem xorParity_append {α : Type*} (p : α → Bool) (L₁ L₂ : List α) :
    xorParity p (L₁ ++ L₂) = xor (xorParity p L₁) (xorParity p L₂) := by
  induction L₁ with
  | nil => simp [xorParity_nil]
  | cons a tl ih => rw [List.cons_append, xorParity_cons, xorParity_cons, ih, Bool.xor_assoc]

theorem xorParity_perm {α : Type*} (p : α → Bool) {L₁ L₂ : List α} (h : L₁.Perm L₂) :
    xorParity p L₁ = xorParity p L₂ := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [xorParity_cons, xorParity_cons, ih]
  | swap a b L =>
    rw [xorParity_cons, xorParity_cons, xorParity_cons, xorParity_cons,
        ← Bool.xor_assoc, Bool.xor_comm (p b) (p a), Bool.xor_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem xorParity_eq_filter_mod2 {α : Type*} (p : α → Bool) (L : List α) :
    xorParity p L = decide ((L.filter p).length % 2 = 1) := by
  induction L with
  | nil => simp [xorParity_nil]
  | cons a tl ih =>
    rw [xorParity_cons, ih, List.filter_cons]
    cases hpa : p a <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor, Bool.true_xor,
      List.length_cons]
    have hmod : (tl.filter p).length % 2 = 0 ∨ (tl.filter p).length % 2 = 1 := by omega
    rcases hmod with h | h <;> simp [Nat.add_mod, h]

theorem xorParity_congr {α : Type*} {p q : α → Bool} {L : List α}
    (h : ∀ x ∈ L, p x = q x) : xorParity p L = xorParity q L := by
  induction L with
  | nil => rfl
  | cons a tl ih =>
    rw [xorParity_cons, xorParity_cons, h a List.mem_cons_self,
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem xorParity_map {α β : Type*} (p : β → Bool) (f : α → β) (L : List α) :
    xorParity p (L.map f) = xorParity (fun x => p (f x)) L := by
  induction L with
  | nil => rfl
  | cons a tl ih => rw [List.map_cons, xorParity_cons, xorParity_cons, ih]

theorem xorParity_false {α : Type*} {p : α → Bool} {L : List α}
    (h : ∀ x ∈ L, p x = false) : xorParity p L = false := by
  induction L with
  | nil => rfl
  | cons a tl ih =>
    rw [xorParity_cons, h a List.mem_cons_self, Bool.false_xor,
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem xorParity_true {α : Type*} {p : α → Bool} {L : List α}
    (h : ∀ x ∈ L, p x = true) : xorParity p L = decide (L.length % 2 = 1) := by
  rw [xorParity_eq_filter_mod2]
  have hflt : L.filter p = L := List.filter_eq_self.mpr h
  rw [hflt]

/-! ## 2. Multi-path mod-2 telescoping coloring on a sphere map -/

/-- **Multi-path mod-2 telescoping sphere coloring (Lemma 10.7):**
Given a closed sphere map `M` (`χ = 2`), a simple face `f`, a reference boundary edge index
`k_ref : Fin (M.faceLength f)`, and any list `Ps` of pairwise edge-disjoint simple internal chord
paths `(P_tr, idx₁, idx₂)` ending at corners `idx₁, idx₂` of `f`, produces a face-invariant Boolean
coloring `col : Fin M.F → Bool` that is `t2`-invariant off `f` and off all paths in `Ps`, flips
across every edge of every path in `Ps`, and satisfies on every boundary edge `k` of `f`:
  `col (M.t2 (M.faceStep^[k.1] f)) = xorParity (fun x => decide (pos x ≤ pos k)) (Ps.flatMap fun p => [p.2.1, p.2.2])`. -/
theorem sphere_multiPath_telescoping_color {M : Map} (hM : M.IsClosed) (hχ : M.eulerChar = 2)
    {f : Fin M.F} (hSf : M.IsSimpleFace f)
    (k_ref : Fin (M.faceLength f))
    (Ps : List (List (Fin M.F) × Fin (M.faceLength f) × Fin (M.faceLength f)))
    (hPs_valid : ∀ p ∈ Ps,
      ∃ hne : 0 < p.1.length,
        (∀ c ∈ p.1, ¬ M.SameFace f c ∧ ¬ M.SameFace f (M.t2 c)) ∧
        (∀ i j : Fin p.1.length, i ≠ j → ¬ M.SameVertex p.1[i] p.1[j]) ∧
        (∀ i : Fin p.1.length, ¬ M.SameVertex p.1[i] (M.t0 (p.1[p.1.length - 1]'(by omega)))) ∧
        (∀ i j : Fin p.1.length, i ≠ j → ¬ M.SameEdge p.1[i] p.1[j]) ∧
        (∀ i : Fin p.1.length, ∀ hi : i.1 + 1 < p.1.length, M.SameVertex (M.t0 p.1[i]) (p.1[i.1 + 1]'hi)) ∧
        M.SameVertex (p.1[0]'hne) (M.faceStep^[p.2.1.1] f) ∧
        M.SameVertex (M.t0 (p.1[p.1.length - 1]'(by omega))) (M.faceStep^[p.2.2.1] f))
    (hPs_disj : ∀ a b : Fin Ps.length, a ≠ b →
      ∀ c₁ ∈ Ps[a].1, ∀ c₂ ∈ Ps[b].1, ¬ M.SameEdge c₁ c₂) :
    let L := M.faceLength f
    let base := (k_ref.1 + 1) % L
    let pos : Fin L → ℕ := fun x => (x.1 + L - base) % L
    ∃ col : Fin M.F → Bool,
      (∀ z, col (M.t0 z) = col z) ∧
      (∀ z, col (M.t1 z) = col z) ∧
      (∀ z, ¬ M.SameFace f z → ¬ M.SameFace f (M.t2 z) →
        (∀ p ∈ Ps, ∀ c ∈ p.1, ¬ M.SameEdge z c) → col (M.t2 z) = col z) ∧
      (∀ p ∈ Ps, ∀ c ∈ p.1, col (M.t2 c) ≠ col c) ∧
      (∀ k : Fin L, col (M.t2 (M.faceStep^[k.1] f)) =
        xorParity (fun x : Fin L => decide (pos x ≤ pos k)) (Ps.flatMap fun p => [p.2.1, p.2.2])) := by
  intro L base pos
  induction Ps with
  | nil =>
    exact ⟨fun _ => false, fun _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl,
      fun _ hp => (List.not_mem_nil hp).elim, fun _ => rfl⟩
  | cons p tl ih =>
    obtain ⟨hne, hoff, hvnd, hendnd, hednd, hlink, hst, hen⟩ := hPs_valid p List.mem_cons_self
    obtain ⟨col_p, hp_t0, hp_t1, hp_t2, hp_flip, hp_bdry⟩ :=
      sphere_path_telescoping_color hM hχ hSf k_ref p.1.length p.1 p.2.1 p.2.2 rfl
        hne hoff hvnd hendnd hednd hlink hst hen
    obtain ⟨col_tl, htl_t0, htl_t1, htl_t2, htl_flip, htl_bdry⟩ :=
      ih (fun q hq => hPs_valid q (List.mem_cons_of_mem _ hq))
        (fun a b hab => hPs_disj ⟨a.1 + 1, Nat.succ_lt_succ a.2⟩ ⟨b.1 + 1, Nat.succ_lt_succ b.2⟩
          (fun h => hab (Fin.ext (by have := Fin.mk.inj h; omega))))
    have hdisj_head : ∀ q ∈ tl, ∀ c₁ ∈ p.1, ∀ c₂ ∈ q.1, ¬ M.SameEdge c₁ c₂ := by
      intro q hq c₁ hc₁ c₂ hc₂
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
      exact hPs_disj ⟨0, Nat.zero_lt_succ _⟩ ⟨j + 1, Nat.succ_lt_succ hj⟩
        (fun h => Nat.noConfusion (Fin.mk.inj h)) c₁ hc₁ c₂ hc₂
    refine ⟨fun z => xor (col_p z) (col_tl z),
      fun z => by dsimp only; rw [hp_t0 z, htl_t0 z],
      fun z => by dsimp only; rw [hp_t1 z, htl_t1 z],
      fun z hzf hz2f hmiss => by
        dsimp only
        rw [hp_t2 z hzf hz2f (hmiss p List.mem_cons_self),
            htl_t2 z hzf hz2f (fun q hq => hmiss q (List.mem_cons_of_mem _ hq))],
      fun q hq c hc => by
        dsimp only
        rcases List.mem_cons.mp hq with rfl | hq_tl
        · obtain ⟨hcf, hc2f⟩ := hoff c hc
          have hinv_tl : col_tl (M.t2 c) = col_tl c :=
            htl_t2 c hcf hc2f (fun q' hq' c' hc' => hdisj_head q' hq' c hc c' hc')
          rw [hinv_tl]
          intro heq; apply hp_flip c hc
          have := congrArg (fun b => xor b (col_tl c)) heq
          simpa [Bool.xor_assoc] using this
        · obtain ⟨_, hqoff, _, _, _, _, _, _⟩ := hPs_valid q (List.mem_cons_of_mem _ hq_tl)
          obtain ⟨hcf, hc2f⟩ := hqoff c hc
          have hinv_p : col_p (M.t2 c) = col_p c :=
            hp_t2 c hcf hc2f (fun c' hc' hse => hdisj_head q hq_tl c' hc' c hc hse.symm)
          rw [hinv_p]
          intro heq; apply htl_flip q hq_tl c hc
          have := congrArg (fun b => xor (col_p c) b) heq
          simpa [← Bool.xor_assoc] using this,
      fun k => by
        dsimp only
        rw [hp_bdry k, htl_bdry k, List.flatMap_cons, xorParity_append, xorParity_cons,
            xorParity_cons, xorParity_nil, Bool.xor_false]⟩

/-! ## 3. Maximal alternating cyclic run decomposition -/

/-- Helper: decompose a non-empty list `xs` whose head has `side = true` and last has `side = false`
into maximal alternating contiguous runs `(tRun, fRun)` with `lo < mid < hi`. -/
private theorem splitLinearAltRuns {α : Type*} (side : α → Bool) :
    ∀ (m : ℕ) (xs : List α) (offset : ℕ), xs.length = m →
      (hne : 0 < xs.length) →
      side (xs[0]'hne) = true →
      side (xs[xs.length - 1]'(by omega)) = false →
      ∃ (pairs : List ((ℕ × ℕ) × (ℕ × ℕ))) (hpos_p : 0 < pairs.length),
        (pairs[0]'hpos_p).1.1 = offset ∧
        (pairs[pairs.length - 1]'(by omega)).2.2 = offset + xs.length ∧
        (∀ i : Fin pairs.length,
          pairs[i].1.1 < pairs[i].1.2 ∧
          pairs[i].1.2 = pairs[i].2.1 ∧
          pairs[i].2.1 < pairs[i].2.2 ∧
          (∀ q (hq : q < xs.length), pairs[i].1.1 ≤ offset + q → offset + q < pairs[i].1.2 → side (xs[q]'hq) = true) ∧
          (∀ q (hq : q < xs.length), pairs[i].2.1 ≤ offset + q → offset + q < pairs[i].2.2 → side (xs[q]'hq) = false)) ∧
        (∀ i : Fin pairs.length, ∀ hi : i.1 + 1 < pairs.length,
          pairs[i].2.2 = (pairs[i.1 + 1]'hi).1.1) := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro xs offset hlen hne hfirst hlast
    -- Find first `f0 < xs.length` with `side xs[f0] = false`:
    let Fset : Finset ℕ := (Finset.range xs.length).filter fun q => ∃ hq : q < xs.length, side (xs[q]'hq) = false
    have hF_ne : Fset.Nonempty := ⟨xs.length - 1, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by omega, hlast⟩⟩
    let f0 := Fset.min' hF_ne
    have hf0_mem := Finset.mem_filter.mp (Finset.min'_mem Fset hF_ne)
    have hf0_lt : f0 < xs.length := Finset.mem_range.mp hf0_mem.1
    have hf0_false : side (xs[f0]'hf0_lt) = false := hf0_mem.2.choose_spec
    have hf0_pos : 0 < f0 := by
      by_contra h0; have hf0z : f0 = 0 := by omega
      have h0eq : xs[f0]'hf0_lt = xs[0]'hne := by congr 1
      rw [h0eq, hfirst] at hf0_false; exact Bool.noConfusion hf0_false
    have hT_all : ∀ q (hq : q < xs.length), q < f0 → side (xs[q]'hq) = true := by
      intro q hq hqf
      by_contra hnt
      have hfl : side (xs[q]'hq) = false := Bool.eq_false_iff.mpr hnt
      have hle := Finset.min'_le Fset q (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, hq, hfl⟩)
      omega
    -- Check if there is any `t1 > f0` with `side xs[t1] = true`:
    by_cases hexT : ∃ q : ℕ, f0 < q ∧ ∃ hq : q < xs.length, side (xs[q]'hq) = true
    · let Tset : Finset ℕ := (Finset.range xs.length).filter fun q =>
        f0 < q ∧ ∃ hq : q < xs.length, side (xs[q]'hq) = true
      have hT_ne : Tset.Nonempty := by
        obtain ⟨q, hqf, hq, hqt⟩ := hexT
        exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, hqf, hq, hqt⟩⟩
      let t1 := Tset.min' hT_ne
      have ht1_mem := Finset.mem_filter.mp (Finset.min'_mem Tset hT_ne)
      have ht1_lt : t1 < xs.length := Finset.mem_range.mp ht1_mem.1
      have hf0_lt_t1 : f0 < t1 := ht1_mem.2.1
      have ht1_true : side (xs[t1]'ht1_lt) = true := ht1_mem.2.2.choose_spec
      have hF_all : ∀ q (hq : q < xs.length), f0 ≤ q → q < t1 → side (xs[q]'hq) = false := by
        intro q hq hfq hqt
        rcases eq_or_lt_of_le hfq with rfl | hgt
        · exact hf0_false
        · by_contra hnf
          have htr : side (xs[q]'hq) = true := Bool.eq_true_of_not_eq_false hnf
          have hle := Finset.min'_le Tset q (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, hgt, hq, htr⟩)
          omega
      let rest := xs.drop t1
      have hrest_len : rest.length = xs.length - t1 := List.length_drop
      have hrest_pos : 0 < rest.length := by omega
      have hrest_first : side (rest[0]'hrest_pos) = true := by
        simp only [rest, List.getElem_drop, Nat.add_zero]; exact ht1_true
      have hrest_last : side (rest[rest.length - 1]'(by omega)) = false := by
        have hidx : t1 + (rest.length - 1) = xs.length - 1 := by omega
        simp only [rest, List.getElem_drop]
        have heq : xs[t1 + (rest.length - 1)]'(by omega) = xs[xs.length - 1]'(by omega) := by congr 1
        rw [heq]; exact hlast
      obtain ⟨tl, htl_pos, htl_hd, htl_last, htl_props, htl_link⟩ :=
        ih rest.length (by omega) rest (offset + t1) rfl hrest_pos hrest_first hrest_last
      refine ⟨((offset, offset + f0), (offset + f0, offset + t1)) :: tl,
        Nat.zero_lt_succ _, rfl, ?_, ?_, ?_⟩
      · rw [show (offset + t1) + rest.length = offset + xs.length by omega] at htl_last
        cases htl : tl with
        | nil => simp [htl] at htl_pos
        | cons x xs' =>
          simp only [htl, List.length_cons, Nat.add_sub_cancel] at htl_last ⊢
          exact htl_last
      · intro ⟨k, hk⟩
        cases k with
        | zero =>
          simp only [Fin.getElem_fin, List.getElem_cons_zero]
          refine ⟨by omega, trivial, by omega,
            fun q hq h1 h2 => hT_all q hq (by omega),
            fun q hq h1 h2 => hF_all q hq (by omega) (by omega)⟩
        | succ j =>
          have hj : j < tl.length := by simp only [List.length_cons] at hk; omega
          simp only [Fin.getElem_fin, List.getElem_cons_succ]
          obtain ⟨h1, h2, h3, h4, h5⟩ := htl_props ⟨j, hj⟩
          simp only [Fin.getElem_fin] at h1 h2 h3 h4 h5
          refine ⟨h1, h2, h3, fun q hq hq1 hq2 => ?_, fun q hq hq1 hq2 => ?_⟩
          · have hqt1 : t1 ≤ q := by
              have hge : offset + t1 ≤ tl[j].1.1 := by
                have hmono : ∀ (k : ℕ) (hk : k < tl.length), offset + t1 ≤ (tl[k]'hk).1.1 := by
                  intro k; induction k with
                  | zero => intro _; rw [htl_hd]
                  | succ k' ihk =>
                    intro hk'
                    have hk0 : k' < tl.length := by omega
                    have hlk := htl_link ⟨k', hk0⟩ hk'
                    have hp := htl_props ⟨k', hk0⟩
                    have := ihk hk0
                    simp only [Fin.getElem_fin] at hlk hp; omega
                exact hmono j hj
              omega
            have hq' : q - t1 < rest.length := by omega
            have hval := h4 (q - t1) hq' (by omega) (by omega)
            simp only [rest, List.getElem_drop] at hval
            have heq : xs[t1 + (q - t1)]'(by omega) = xs[q]'hq := by congr 1; omega
            exact heq ▸ hval
          · have hqt1 : t1 ≤ q := by
              have hmono : ∀ (k : ℕ) (hk : k < tl.length), offset + t1 ≤ (tl[k]'hk).1.1 := by
                intro k; induction k with
                | zero => intro _; rw [htl_hd]
                | succ k' ihk =>
                  intro hk'
                  have hk0 : k' < tl.length := by omega
                  have hlk := htl_link ⟨k', hk0⟩ hk'
                  have hp := htl_props ⟨k', hk0⟩
                  have := ihk hk0
                  simp only [Fin.getElem_fin] at hlk hp; omega
              have := hmono j hj; omega
            have hq' : q - t1 < rest.length := by omega
            have hval := h5 (q - t1) hq' (by omega) (by omega)
            simp only [rest, List.getElem_drop] at hval
            have heq : xs[t1 + (q - t1)]'(by omega) = xs[q]'hq := by congr 1; omega
            exact heq ▸ hval
      · intro ⟨k, hk⟩ hi
        cases k with
        | zero =>
          simp only [Fin.getElem_fin, List.getElem_cons_zero, Nat.zero_add, List.getElem_cons_succ]
          exact htl_hd.symm
        | succ j =>
          have hj : j + 1 < tl.length := by simp only [List.length_cons] at hi; omega
          have hget1 : (((offset, offset + f0), (offset + f0, offset + t1)) :: tl)[(⟨j + 1, hk⟩ : Fin _)] = tl[j]'(by omega) := by
            simp only [Fin.getElem_fin, List.getElem_cons_succ]
          have hget2 : (((offset, offset + f0), (offset + f0, offset + t1)) :: tl)[j + 1 + 1]'hi = tl[j + 1]'hj := by
            simp only [List.getElem_cons_succ]
          rw [hget1, hget2]
          exact htl_link ⟨j, by omega⟩ hj
    · -- No `true` after `f0`: single pair `[(offset, offset + f0), (offset + f0, offset + xs.length)]`!
      push Not at hexT
      refine ⟨[((offset, offset + f0), (offset + f0, offset + xs.length))],
        Nat.zero_lt_one, rfl, rfl, fun i => ?_, fun i hi => by simp only [List.length_singleton] at hi; omega⟩
      have hi0 : i.1 = 0 := by have := i.2; simp only [List.length_singleton] at this; omega
      simp only [Fin.getElem_fin, hi0, List.getElem_cons_zero]
      refine ⟨by omega, trivial, by omega,
        fun q hq h1 h2 => hT_all q hq (by omega),
        fun q hq h1 h2 => ?_⟩
      rcases eq_or_lt_of_le (show f0 ≤ q by omega) with rfl | hgt
      · exact hf0_false
      · exact Bool.eq_false_iff.mpr (hexT q hgt hq)

/-- **Cyclic alternating run decomposition:**
Given any list `Γ` and a predicate `side : α → Bool` that takes BOTH `true` and `false` on `Γ`,
produces a rotation `rot < Γ.length` (`Γ' := Γ.rotate rot`) and a non-empty list `pairs` of
alternating contiguous intervals `[a_k, b_k)` (`true`) and `[b_k, c_k)` (`false`) partitioning
`[0, Γ.length)` cleanly (`a_0 = 0`, `c_{k} = a_{k+1}`, `c_{last} = Γ.length`).
In particular, the endpoint index lists
  `epsT := pairs.flatMap fun p => [p.1.1, p.1.2 % Γ.length]`
and
  `epsF := pairs.flatMap fun p => [p.2.1, p.2.2 % Γ.length]`
are `List.Perm` of each other! -/
theorem splitCyclicRuns {α : Type*} (Γ : List α) (side : α → Bool)
    (hT : ∃ c ∈ Γ, side c = true) (hF : ∃ c ∈ Γ, side c = false) :
    ∃ (rot : ℕ) (_hrot : rot < Γ.length) (pairs : List ((ℕ × ℕ) × (ℕ × ℕ))) (hpos_p : 0 < pairs.length),
      let Γ' := Γ.rotate rot
      (pairs[0]'hpos_p).1.1 = 0 ∧
      (pairs[pairs.length - 1]'(by omega)).2.2 = Γ.length ∧
      (∀ i : Fin pairs.length,
        pairs[i].1.1 < pairs[i].1.2 ∧
        pairs[i].1.2 = pairs[i].2.1 ∧
        pairs[i].2.1 < pairs[i].2.2 ∧
        pairs[i].2.2 ≤ Γ.length ∧
        (∀ q (hq : q < Γ'.length), pairs[i].1.1 ≤ q → q < pairs[i].1.2 → side (Γ'[q]'hq) = true) ∧
        (∀ q (hq : q < Γ'.length), pairs[i].2.1 ≤ q → q < pairs[i].2.2 → side (Γ'[q]'hq) = false)) ∧
      (∀ i : Fin pairs.length, ∀ hi : i.1 + 1 < pairs.length,
        pairs[i].2.2 = (pairs[i.1 + 1]'hi).1.1) ∧
      (pairs.flatMap fun p => [p.1.1, p.1.2 % Γ.length]).Perm
        (pairs.flatMap fun p => [p.2.1, p.2.2 % Γ.length]) := by
  classical
  obtain ⟨cT, hcT, hstT⟩ := hT
  obtain ⟨cF, hcF, hstF⟩ := hF
  have hpos : 0 < Γ.length := List.length_pos_of_mem hcT
  -- Find a switch index `rot < Γ.length` with `side Γ[rot] = true` and `side Γ[(rot + Γ.length - 1) % Γ.length] = false`:
  have hswitch : ∃ rot : ℕ, ∃ hrot : rot < Γ.length,
      side (Γ[rot]'hrot) = true ∧ side (Γ[(rot + Γ.length - 1) % Γ.length]'(Nat.mod_lt _ hpos)) = false := by
    by_contra hno; push Not at hno
    obtain ⟨iT, hiT, rfl⟩ := List.mem_iff_getElem.mp hcT
    obtain ⟨iF, hiF, rfl⟩ := List.mem_iff_getElem.mp hcF
    -- Walking backwards from `iT`, `side` stays `true` forever, contradicting `side Γ[iF] = false`:
    have hback : ∀ d : ℕ, side (Γ[(iT + d * (Γ.length - 1)) % Γ.length]'(Nat.mod_lt _ hpos)) = true := by
      intro d
      induction d with
      | zero => simpa [Nat.mod_eq_of_lt hiT] using hstT
      | succ d ih =>
        have hstep := hno ((iT + d * (Γ.length - 1)) % Γ.length) (Nat.mod_lt _ hpos) ih
        have htr : side (Γ[((iT + d * (Γ.length - 1)) % Γ.length + Γ.length - 1) % Γ.length]'(Nat.mod_lt _ hpos)) = true :=
          Bool.eq_true_of_not_eq_false hstep
        have hmod : ((iT + d * (Γ.length - 1)) % Γ.length + Γ.length - 1) % Γ.length =
            (iT + (d + 1) * (Γ.length - 1)) % Γ.length := by
          have hlt := Nat.mod_lt (iT + d * (Γ.length - 1)) hpos
          rw [show (iT + d * (Γ.length - 1)) % Γ.length + Γ.length - 1 =
                (iT + d * (Γ.length - 1)) % Γ.length + (Γ.length - 1) by omega,
              Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1; rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
        have heq : Γ[((iT + d * (Γ.length - 1)) % Γ.length + Γ.length - 1) % Γ.length]'(Nat.mod_lt _ hpos) =
            Γ[(iT + (d + 1) * (Γ.length - 1)) % Γ.length]'(Nat.mod_lt _ hpos) := by congr 1
        exact heq ▸ htr
    let d := (iT + Γ.length - iF) % Γ.length
    have hd_mod : (iT + d * (Γ.length - 1)) % Γ.length = iF := by
      have h1 : iT + d * (Γ.length - 1) + d = iT + d * Γ.length := by
        have : d * (Γ.length - 1) + d = d * Γ.length := by
          cases hL : Γ.length with
          | zero => omega
          | succ k => simp [Nat.mul_succ]
        omega
      have h2 : (iT + d * (Γ.length - 1) + d) % Γ.length = iT % Γ.length := by
        rw [h1, Nat.add_mul_mod_self_right]
      have h3 : (iF + d) % Γ.length = iT % Γ.length := by
        dsimp only [d]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show iF + (iT + Γ.length - iF) = iT + Γ.length by omega, Nat.add_mod_right]
      have h4 : (iT + d * (Γ.length - 1)) % Γ.length < Γ.length := Nat.mod_lt _ hpos
      have h5 : ((iT + d * (Γ.length - 1)) % Γ.length + d % Γ.length) % Γ.length = (iF + d % Γ.length) % Γ.length := by
        rw [← Nat.add_mod, h2, ← h3, Nat.add_mod iF d, Nat.add_mod iF (d % Γ.length), Nat.mod_mod]
        simp only [Nat.mod_mod]
      have h6 := Nat.mod_lt d hpos
      have hcancel : ∀ a b c L : ℕ, a < L → b < L → c < L → (a + c) % L = (b + c) % L → a = b := by
        intro a b c L ha hb hc heq
        by_cases h1' : a + c < L <;> by_cases h2' : b + c < L
        · rw [Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2'] at heq; omega
        · rw [Nat.mod_eq_of_lt h1', show b + c = L + (b + c - L) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at heq; omega
        · rw [show a + c = L + (a + c - L) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2'] at heq; omega
        · rw [show a + c = L + (a + c - L) by omega, show b + c = L + (b + c - L) by omega,
              Nat.add_mod_left, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
      exact hcancel _ iF (d % Γ.length) Γ.length h4 hiF h6 h5
    have htr := hback d
    have heq : Γ[(iT + d * (Γ.length - 1)) % Γ.length]'(Nat.mod_lt _ hpos) = Γ[iF]'hiF := by congr 1
    rw [heq, hstF] at htr; exact Bool.noConfusion htr
  obtain ⟨rot, hrot, hrot_T, hrot_F⟩ := hswitch
  let Γ' := Γ.rotate rot
  have hΓ'_len : Γ'.length = Γ.length := List.length_rotate Γ rot
  have hΓ'_pos : 0 < Γ'.length := hΓ'_len ▸ hpos
  have hΓ'_first : side (Γ'[0]'hΓ'_pos) = true := by
    simp only [Γ', List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt hrot]; exact hrot_T
  have hΓ'_last : side (Γ'[Γ'.length - 1]'(by omega)) = false := by
    simp only [Γ', List.getElem_rotate]
    have hmod : (Γ'.length - 1 + rot) % Γ.length = (rot + Γ.length - 1) % Γ.length := by congr 1; omega
    have heq : Γ[(Γ'.length - 1 + rot) % Γ.length]'(Nat.mod_lt _ hpos) =
        Γ[(rot + Γ.length - 1) % Γ.length]'(Nat.mod_lt _ hpos) := by congr 1
    rw [heq]; exact hrot_F
  obtain ⟨pairs, hp_pos, hp_hd, hp_last, hp_props, hp_link⟩ :=
    splitLinearAltRuns side Γ'.length Γ' 0 rfl hΓ'_pos hΓ'_first hΓ'_last
  rw [Nat.zero_add, hΓ'_len] at hp_last
  have hle_len : ∀ i : Fin pairs.length, pairs[i].2.2 ≤ Γ.length := by
    intro i
    have hmono : ∀ d (hd : i.1 + d < pairs.length), pairs[i].2.2 ≤ (pairs[i.1 + d]'hd).2.2 := by
      intro d; induction d with
      | zero => intro _; exact le_rfl
      | succ d ihd =>
        intro hd
        have hd0 : i.1 + d < pairs.length := by omega
        have hlk := hp_link ⟨i.1 + d, hd0⟩ hd
        have hp' := hp_props ⟨i.1 + d + 1, hd⟩
        have := ihd hd0
        simp only [Fin.getElem_fin] at hlk hp'
        have hstep_le : pairs[i.1 + d].2.2 ≤ pairs[i.1 + d + 1].2.2 := by omega
        exact le_trans this (by simpa [Nat.add_assoc] using hstep_le)
    have := hmono (pairs.length - 1 - i.1) (by omega)
    have heq : pairs[i.1 + (pairs.length - 1 - i.1)]'(by omega) = pairs[pairs.length - 1]'(by omega) := by congr 1; omega
    rw [heq, hp_last] at this; exact this
  -- Prove `epsT.Perm epsF`: `epsT = [a_0, b_0, a_1, b_1, ...]` and `epsF = [b_0, a_1, b_1, ..., a_0]`!
  have htail : ∀ (M : List ((ℕ × ℕ) × (ℕ × ℕ))) (hM : 0 < M.length),
      (∀ i : Fin M.length, M[i].1.2 = M[i].2.1) →
      (∀ i : Fin M.length, ∀ hi : i.1 + 1 < M.length, M[i].2.2 = (M[i.1 + 1]'hi).1.1) →
      (∀ i : Fin M.length, M[i].2.1 < Γ.length) →
      (∀ i : Fin M.length, ∀ hi : i.1 + 1 < M.length, (M[i.1 + 1]'hi).1.1 < Γ.length) →
      ∃ mid : List ℕ,
        (M.flatMap fun p => [p.1.1, p.1.2 % Γ.length]) = (M[0]'hM).1.1 :: mid ∧
        (M.flatMap fun p => [p.2.1, p.2.2 % Γ.length]) = mid ++ [(M[M.length - 1]'(by omega)).2.2 % Γ.length] := by
    intro M
    induction M with
    | nil => intro hM; simp at hM
    | cons a tl ihm =>
      intro _ hm hl hlt1 hlt2
      cases tl with
      | nil =>
        have h12 : a.1.2 = a.2.1 := hm ⟨0, by simp⟩
        have hlt : a.2.1 < Γ.length := hlt1 ⟨0, by simp⟩
        refine ⟨[a.2.1], ?_, ?_⟩
        · simp [h12, Nat.mod_eq_of_lt hlt]
        · simp
      | cons b rest =>
        obtain ⟨mid, hmid1, hmid2⟩ := ihm (by simp)
          (fun i => hm ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
          (fun i hi => hl ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ (Nat.succ_lt_succ hi))
          (fun i => hlt1 ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
          (fun i hi => hlt2 ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ (Nat.succ_lt_succ hi))
        have h12 : a.1.2 = a.2.1 := hm ⟨0, by simp⟩
        have hlt_a : a.2.1 < Γ.length := hlt1 ⟨0, by simp⟩
        have hlk0 : a.2.2 = b.1.1 := hl ⟨0, by simp⟩ (by simp)
        have hlt_b : b.1.1 < Γ.length := hlt2 ⟨0, by simp⟩ (by simp)
        refine ⟨a.2.1 :: b.1.1 :: mid, ?_, ?_⟩
        · rw [List.flatMap_cons, List.cons_append, List.singleton_append, h12, Nat.mod_eq_of_lt hlt_a, hmid1]; rfl
        · rw [List.flatMap_cons, List.cons_append, List.singleton_append, hlk0, Nat.mod_eq_of_lt hlt_b, hmid2]
          simp only [List.cons_append, List.length_cons, Nat.add_sub_cancel]
          congr 2
  obtain ⟨mid, hm1, hm2⟩ := htail pairs hp_pos
    (fun i => (hp_props i).2.1) hp_link
    (fun i => lt_of_lt_of_le (hp_props i).2.2.1 (hle_len i))
    (fun i hi => by
      have hp' := hp_props ⟨i.1 + 1, hi⟩
      have hl' := hle_len ⟨i.1 + 1, hi⟩
      simp only [Fin.getElem_fin] at hp' hl'
      omega)
  have hperm : (pairs.flatMap fun p => [p.1.1, p.1.2 % Γ.length]).Perm
      (pairs.flatMap fun p => [p.2.1, p.2.2 % Γ.length]) := by
    rw [hm1, hm2, hp_hd, hp_last, Nat.mod_self]
    simpa using (List.perm_append_comm (l₁ := [0]) (l₂ := mid))
  refine ⟨rot, hrot, pairs, hp_pos, hp_hd, hp_last, fun i => ?_, hp_link, hperm⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp_props i
  exact ⟨h1, h2, h3, hle_len i, fun q hq hq1 hq2 => h4 q hq (by omega) (by omega),
    fun q hq hq1 hq2 => h5 q hq (by omega) (by omega)⟩

/-- **Telescoping XOR of Boolean transitions:** for any sequence `f : ℕ → Bool` and any `a ≤ b`,
the XOR-parity of the transitions `xor (f (a + d)) (f (a + d + 1))` for `d < b - a` equals
`xor (f a) (f b)`. In particular, if `f a = true` and `f b = false`, the number of transitions
between `a` and `b` is odd; if `f a = f b`, it is even. -/
theorem xorParity_bool_transitions (f : ℕ → Bool) (a b : ℕ) (hab : a ≤ b) :
    xorParity (fun d => xor (f (a + d)) (f (a + d + 1))) (List.range (b - a)) =
      xor (f a) (f b) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => simp [xorParity_nil]
  | succ k ih =>
    rw [List.range_succ, xorParity_append, ih,
        xorParity_cons, xorParity_nil, Bool.xor_false]
    cases f a <;> cases f (a + k) <;> cases f (a + (k + 1)) <;> rfl

end

end MinorDecomp
