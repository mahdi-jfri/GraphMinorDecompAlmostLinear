module

public import MinorDecomp.Wall.Claim13ASubwallAlgo
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Linear-Time Word-RAM Subwall Mask Extraction (Claim 13.A)

Given a `Q × Q` wall `W` in flat CSR vertex-path encoding (`wallHorizVerts W`, `wallVertVerts W`),
this file implements and verifies `markSubwallMasks` (via `markSubwallHoriz`, `markSubwallVert`,
and `diffMask`), which for any proper `h' × h'` subwall `W_sub` at shift `(r₀, j₀)` (`2 ≤ h'`)
fills three `n`-word mark arrays `mSub`, `mPer`, `mIn` with exact `0/1` indicators of
`W_sub.verts`, `W_sub.perimeterVerts`, and `W_sub.insideVerts` in `O(G.n + G.m + 1)` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp.Wall

/-! ## 1. Targets-slice membership helper -/

lemma targets_slice_getD_mem {K : ℕ} {f : ℕ → List ℕ} {lo hi : ℕ}
    (hlo : lo ≤ hi) (hhi : hi ≤ K) :
    ∀ x : ℕ, (∃ t < start f hi - start f lo, (targets K f).getD (start f lo + t) 0 = x) ↔
      ∃ e, lo ≤ e ∧ e < hi ∧ x ∈ f e := by
  intro x
  induction hi with
  | zero =>
    have hlo0 : lo = 0 := by wr_omega
    subst hlo0; simp
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
    · simp only [Nat.sub_self, Nat.not_lt_zero, false_and, exists_false, false_iff, not_exists, not_and]
      intro e he1 he2; wr_omega
    · have hle : lo ≤ k := by wr_omega
      have hk : k < K := by wr_omega
      have hst_mono : start f lo ≤ start f k := start_mono f hle
      have hst_succ : start f (k + 1) = start f k + (f k).length := start_succ f k
      constructor
      · rintro ⟨t, ht, hget⟩
        by_cases ht' : t < start f k - start f lo
        · rcases (ih hle (by wr_omega)).mp ⟨t, ht', hget⟩ with ⟨e, he1, he2, hmem⟩
          exact ⟨e, he1, by wr_omega, hmem⟩
        · let r := t - (start f k - start f lo)
          have hr : r < (f k).length := by wr_omega
          have hadd : start f lo + t = start f k + r := by wr_omega
          rw [hadd, targets_getD hk hr] at hget
          refine ⟨k, hle, Nat.lt_succ_self k, ?_⟩
          rw [← hget, List.getD_eq_getElem _ _ hr]
          exact List.getElem_mem hr
      · rintro ⟨e, he1, he2, hmem⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp he2 with hlt' | heq
        · rcases (ih hle (by wr_omega)).mpr ⟨e, he1, hlt', hmem⟩ with ⟨t, ht, hget⟩
          exact ⟨t, by wr_omega, hget⟩
        · subst heq
          rcases List.mem_iff_getElem.mp hmem with ⟨r, hr, hrx⟩
          refine ⟨(start f e - start f lo) + r, by wr_omega, ?_⟩
          rw [show start f lo + ((start f e - start f lo) + r) = start f e + r by wr_omega,
            targets_getD hk hr, List.getD_eq_getElem _ _ hr, hrx]

lemma targets_getD_lt_of_forall {K M : ℕ} {f : ℕ → List ℕ}
    (hf : ∀ e < K, ∀ x ∈ f e, x < M) {lo hi t : ℕ}
    (hlo : lo ≤ hi) (hhi : hi ≤ K) (ht : t < start f hi - start f lo) :
    (targets K f).getD (start f lo + t) 0 < M := by
  have hx := (targets_slice_getD_mem hlo hhi ((targets K f).getD (start f lo + t) 0)).mp ⟨t, ht, rfl⟩
  rcases hx with ⟨e, _, he2, hmem⟩
  exact hf e (by wr_omega) _ hmem

lemma offsets_getElem_eq {K i : ℕ} (f : ℕ → List ℕ) (hi : i ≤ K) :
    (offsets K f)[i]'(by rw [length_offsets]; wr_omega) = start f i := by
  simp [offsets]

lemma offsets_getElem_of_eq {K idx i : ℕ} (f : ℕ → List ℕ) (h : idx = i) (hi : i ≤ K) :
    (offsets K f)[idx]'(by rw [length_offsets]; wr_omega) = start f i := by
  subst h; exact offsets_getElem_eq f hi

/-! ## 2. Pure row-by-row models for `markSubwallHoriz` and `markSubwallVert` -/

/-- Horizontal slice range `(loJ, hiJ)` for local row `di < h'` of an `h' × h'` subwall. -/
def subHorizRange (h' di : ℕ) : ℕ × ℕ :=
  if di = 0 then (0, 2 * h' - 2)
  else if di = h' - 1 then (h' % 2, 2 * h' - 2 + h' % 2)
  else (0, 2 * h' - 1)

/-- Pure prefix of `mSub` after marking the first `di` horizontal rows. -/
def subHorizSubPrefix (K : ℕ) (f : ℕ → List ℕ) (Q h' r₀ j₀ : ℕ) (M : List ℕ) : ℕ → List ℕ
  | 0 => M
  | di + 1 =>
    let prev := subHorizSubPrefix K f Q h' r₀ j₀ M di
    let rb := (r₀ + di) * (2 * Q - 1) + j₀
    let r := subHorizRange h' di
    let s := start f (rb + r.1)
    let t := start f (rb + r.2)
    markSlicePrefix (targets K f) prev s (t - s)

/-- Pure prefix of `mPer` after marking the first `di` horizontal perimeter rows. -/
def subHorizPerPrefix (K : ℕ) (f : ℕ → List ℕ) (Q h' r₀ j₀ : ℕ) (M : List ℕ) : ℕ → List ℕ
  | 0 => M
  | di + 1 =>
    let prev := subHorizPerPrefix K f Q h' r₀ j₀ M di
    let rb := (r₀ + di) * (2 * Q - 1) + j₀
    if di = 0 then
      let s := start f rb
      let t := start f (rb + (2 * h' - 2))
      markSlicePrefix (targets K f) prev s (t - s)
    else if di = h' - 1 then
      let odd := h' % 2
      let s := start f (rb + odd)
      let t := start f (rb + (2 * h' - 2) + odd)
      markSlicePrefix (targets K f) prev s (t - s)
    else
      let s0 := start f rb
      let t0 := start f (rb + 1)
      let prev1 := markSlicePrefix (targets K f) prev s0 (t0 - s0)
      let s1 := start f (rb + (2 * h' - 2))
      let t1 := start f (rb + (2 * h' - 1))
      markSlicePrefix (targets K f) prev1 s1 (t1 - s1)

lemma length_subHorizSubPrefix (K : ℕ) (f : ℕ → List ℕ) (Q h' r₀ j₀ : ℕ) (M : List ℕ) (di : ℕ) :
    (subHorizSubPrefix K f Q h' r₀ j₀ M di).length = M.length := by
  induction di with
  | zero => rfl
  | succ di ih => simp only [subHorizSubPrefix, length_markSlicePrefix, ih]

lemma length_subHorizPerPrefix (K : ℕ) (f : ℕ → List ℕ) (Q h' r₀ j₀ : ℕ) (M : List ℕ) (di : ℕ) :
    (subHorizPerPrefix K f Q h' r₀ j₀ M di).length = M.length := by
  induction di with
  | zero => rfl
  | succ di ih =>
    simp only [subHorizPerPrefix]
    split_ifs <;> simp [length_markSlicePrefix, ih]

/-- Pure prefix of `mSub` after marking the first `di` vertical rows. -/
def subVertSubPrefix (K : ℕ) (f : ℕ → List ℕ) (Q h' r₀ j₀ : ℕ) (M : List ℕ) : ℕ → List ℕ
  | 0 => M
  | di + 1 =>
    let prev := subVertSubPrefix K f Q h' r₀ j₀ M di
    let rb := (r₀ + di) * (2 * Q) + j₀
    let s := start f rb
    let t := start f (rb + 2 * h')
    markSlicePrefix (targets K f) prev s (t - s)

/-- Pure prefix of `mPer` after marking the first `di` vertical perimeter rows. -/
def subVertPerPrefix (K : ℕ) (f : ℕ → List ℕ) (Q h' r₀ j₀ : ℕ) (M : List ℕ) : ℕ → List ℕ
  | 0 => M
  | di + 1 =>
    let prev := subVertPerPrefix K f Q h' r₀ j₀ M di
    let rb := (r₀ + di) * (2 * Q) + j₀
    let s0 := start f rb
    let t0 := start f (rb + 2)
    let prev1 := markSlicePrefix (targets K f) prev s0 (t0 - s0)
    let s1 := start f (rb + (2 * h' - 2))
    let t1 := start f (rb + 2 * h')
    markSlicePrefix (targets K f) prev1 s1 (t1 - s1)

lemma length_subVertSubPrefix (K : ℕ) (f : ℕ → List ℕ) (Q h' r₀ j₀ : ℕ) (M : List ℕ) (di : ℕ) :
    (subVertSubPrefix K f Q h' r₀ j₀ M di).length = M.length := by
  induction di with
  | zero => rfl
  | succ di ih => simp only [subVertSubPrefix, length_markSlicePrefix, ih]

lemma length_subVertPerPrefix (K : ℕ) (f : ℕ → List ℕ) (Q h' r₀ j₀ : ℕ) (M : List ℕ) (di : ℕ) :
    (subVertPerPrefix K f Q h' r₀ j₀ M di).length = M.length := by
  induction di with
  | zero => rfl
  | succ di ih => simp only [subVertPerPrefix, length_markSlicePrefix, ih]

/-! ## 3. Exact membership characterization for subwall masks -/

lemma subHorizSubPrefix_getD_ne_zero_iff {K : ℕ} {f : ℕ → List ℕ} {Q h' r₀ j₀ : ℕ}
    (hK : K = Q * (2 * Q - 1)) (hh' : 2 ≤ h') (hr : r₀ + h' ≤ Q) (hj : j₀ + 2 * h' ≤ 2 * Q)
    (M : List ℕ) {di x : ℕ} (hdi : di ≤ h') (hx : x < M.length) :
    (subHorizSubPrefix K f Q h' r₀ j₀ M di).getD x 0 ≠ 0 ↔
      M.getD x 0 ≠ 0 ∨
      ∃ a < di, ∃ dj,
        (subHorizRange h' a).1 ≤ dj ∧ dj < (subHorizRange h' a).2 ∧
        x ∈ f ((r₀ + a) * (2 * Q - 1) + j₀ + dj) := by
  induction di with
  | zero => simp [subHorizSubPrefix]
  | succ a ih =>
    simp only [subHorizSubPrefix]
    have hlen := length_subHorizSubPrefix K f Q h' r₀ j₀ M a
    rw [markSlicePrefix_getD_ne_zero_iff _ _ _ _ _ (by wr_omega), ih (by wr_omega)]
    have hrange_le : (subHorizRange h' a).1 ≤ (subHorizRange h' a).2 ∧
        (subHorizRange h' a).2 ≤ 2 * h' - 1 := by
      unfold subHorizRange; split_ifs <;> wr_omega
    have hhiK : (r₀ + a) * (2 * Q - 1) + j₀ + (subHorizRange h' a).2 ≤ K := by
      rw [hK]
      have h1 : (r₀ + a + 1) * (2 * Q - 1) ≤ Q * (2 * Q - 1) :=
        Nat.mul_le_mul_right _ (by wr_omega)
      have h2 : (r₀ + a + 1) * (2 * Q - 1) = (r₀ + a) * (2 * Q - 1) + (2 * Q - 1) := by ring
      wr_omega
    rw [targets_slice_getD_mem (by wr_omega) hhiK]
    constructor
    · rintro ((hm | ⟨b, hb, dj, h1, h2, hmem⟩) | ⟨e, he1, he2, hmem⟩)
      · exact Or.inl hm
      · exact Or.inr ⟨b, by wr_omega, dj, h1, h2, hmem⟩
      · refine Or.inr ⟨a, Nat.lt_succ_self a, e - ((r₀ + a) * (2 * Q - 1) + j₀), by wr_omega, by wr_omega, ?_⟩
        rwa [show (r₀ + a) * (2 * Q - 1) + j₀ + (e - ((r₀ + a) * (2 * Q - 1) + j₀)) = e by wr_omega]
    · rintro (hm | ⟨b, hb, dj, h1, h2, hmem⟩)
      · exact Or.inl (Or.inl hm)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
        · exact Or.inl (Or.inr ⟨b, hlt, dj, h1, h2, hmem⟩)
        · exact Or.inr ⟨(r₀ + b) * (2 * Q - 1) + j₀ + dj, by wr_omega, by wr_omega, hmem⟩

lemma subHorizPerPrefix_getD_ne_zero_iff {K : ℕ} {f : ℕ → List ℕ} {Q h' r₀ j₀ : ℕ}
    (hK : K = Q * (2 * Q - 1)) (hh' : 2 ≤ h') (hr : r₀ + h' ≤ Q) (hj : j₀ + 2 * h' ≤ 2 * Q)
    (M : List ℕ) {di x : ℕ} (hdi : di ≤ h') (hx : x < M.length) :
    (subHorizPerPrefix K f Q h' r₀ j₀ M di).getD x 0 ≠ 0 ↔
      M.getD x 0 ≠ 0 ∨
      ∃ a < di, ∃ dj,
        (subHorizRange h' a).1 ≤ dj ∧ dj < (subHorizRange h' a).2 ∧
        (a = 0 ∨ a = h' - 1 ∨ dj = 0 ∨ dj = 2 * h' - 2) ∧
        x ∈ f ((r₀ + a) * (2 * Q - 1) + j₀ + dj) := by
  induction di with
  | zero => simp [subHorizPerPrefix]
  | succ a ih =>
    simp only [subHorizPerPrefix]
    have hlen := length_subHorizPerPrefix K f Q h' r₀ j₀ M a
    have hrbK : (r₀ + a) * (2 * Q - 1) + j₀ + (2 * h' - 1) ≤ K := by
      rw [hK]
      have h1 : (r₀ + a + 1) * (2 * Q - 1) ≤ Q * (2 * Q - 1) :=
        Nat.mul_le_mul_right _ (by wr_omega)
      have h2 : (r₀ + a + 1) * (2 * Q - 1) = (r₀ + a) * (2 * Q - 1) + (2 * Q - 1) := by ring
      wr_omega
    split_ifs with ha0 ha1
    · have ha0_mul : (r₀ + a) * (2 * Q - 1) = (r₀ + 0) * (2 * Q - 1) := by rw [ha0]
      rw [markSlicePrefix_getD_ne_zero_iff _ _ _ _ _ (by wr_omega), ih (by wr_omega),
        targets_slice_getD_mem (by wr_omega) (by wr_omega)]
      constructor
      · rintro ((hm | ⟨b, hb, dj, h1, h2, hp, hmem⟩) | ⟨e, he1, he2, hmem⟩)
        · exact Or.inl hm
        · exact Or.inr ⟨b, by wr_omega, dj, h1, h2, hp, hmem⟩
        · refine Or.inr ⟨a, Nat.lt_succ_self a, e - ((r₀ + a) * (2 * Q - 1) + j₀), ?_, ?_, Or.inl ha0, ?_⟩
          · simp [subHorizRange, ha0]
          · simp only [subHorizRange, ha0, ↓reduceIte]; wr_omega
          · rwa [show (r₀ + a) * (2 * Q - 1) + j₀ + (e - ((r₀ + a) * (2 * Q - 1) + j₀)) = e by wr_omega]
      · rintro (hm | ⟨b, hb, dj, h1, h2, hp, hmem⟩)
        · exact Or.inl (Or.inl hm)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
          · exact Or.inl (Or.inr ⟨b, hlt, dj, h1, h2, hp, hmem⟩)
          · simp only [subHorizRange, ha0, ↓reduceIte] at h1 h2
            exact Or.inr ⟨(r₀ + b) * (2 * Q - 1) + j₀ + dj, by wr_omega, by wr_omega, hmem⟩
    · have ha1_mul : (r₀ + a) * (2 * Q - 1) = (r₀ + (h' - 1)) * (2 * Q - 1) := by rw [ha1]
      rw [markSlicePrefix_getD_ne_zero_iff _ _ _ _ _ (by wr_omega), ih (by wr_omega),
        targets_slice_getD_mem (by wr_omega) (by wr_omega)]
      have hne0 : h' - 1 ≠ 0 := by wr_omega
      constructor
      · rintro ((hm | ⟨b, hb, dj, h1, h2, hp, hmem⟩) | ⟨e, he1, he2, hmem⟩)
        · exact Or.inl hm
        · exact Or.inr ⟨b, by wr_omega, dj, h1, h2, hp, hmem⟩
        · refine Or.inr ⟨a, Nat.lt_succ_self a, e - ((r₀ + a) * (2 * Q - 1) + j₀), ?_, ?_, Or.inr (Or.inl ha1), ?_⟩
          · simp only [subHorizRange, ha1, hne0, ↓reduceIte]; wr_omega
          · simp only [subHorizRange, ha1, hne0, ↓reduceIte]; wr_omega
          · rwa [show (r₀ + a) * (2 * Q - 1) + j₀ + (e - ((r₀ + a) * (2 * Q - 1) + j₀)) = e by wr_omega]
      · rintro (hm | ⟨b, hb, dj, h1, h2, hp, hmem⟩)
        · exact Or.inl (Or.inl hm)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
          · exact Or.inl (Or.inr ⟨b, hlt, dj, h1, h2, hp, hmem⟩)
          · simp only [subHorizRange, ha1, hne0, ↓reduceIte] at h1 h2
            exact Or.inr ⟨(r₀ + b) * (2 * Q - 1) + j₀ + dj, by wr_omega, by wr_omega, hmem⟩
    · rw [markSlicePrefix_getD_ne_zero_iff _ _ _ _ _ (by rw [length_markSlicePrefix]; wr_omega),
        markSlicePrefix_getD_ne_zero_iff _ _ _ _ _ (by wr_omega), ih (by wr_omega),
        targets_slice_getD_mem (by wr_omega) (by wr_omega),
        targets_slice_getD_mem (by wr_omega) (by wr_omega)]
      constructor
      · rintro (((hm | ⟨b, hb, dj, h1, h2, hp, hmem⟩) | ⟨e, he1, he2, hmem⟩) | ⟨e, he1, he2, hmem⟩)
        · exact Or.inl hm
        · exact Or.inr ⟨b, by wr_omega, dj, h1, h2, hp, hmem⟩
        · have heq : e = (r₀ + a) * (2 * Q - 1) + j₀ + 0 := by wr_omega
          subst heq
          exact Or.inr ⟨a, Nat.lt_succ_self a, 0, by simp [subHorizRange, ha0, ha1],
            by simp [subHorizRange, ha0, ha1]; wr_omega, Or.inr (Or.inr (Or.inl rfl)), hmem⟩
        · have heq : e = (r₀ + a) * (2 * Q - 1) + j₀ + (2 * h' - 2) := by wr_omega
          subst heq
          exact Or.inr ⟨a, Nat.lt_succ_self a, 2 * h' - 2, by simp [subHorizRange, ha0, ha1],
            by simp [subHorizRange, ha0, ha1]; wr_omega, Or.inr (Or.inr (Or.inr rfl)), hmem⟩
      · rintro (hm | ⟨b, hb, dj, h1, h2, hp, hmem⟩)
        · exact Or.inl (Or.inl (Or.inl hm))
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
          · exact Or.inl (Or.inl (Or.inr ⟨b, hlt, dj, h1, h2, hp, hmem⟩))
          · rcases hp with h0 | h1' | rfl | rfl
            · exact (ha0 h0).elim
            · exact (ha1 h1').elim
            · exact Or.inl (Or.inr ⟨(r₀ + b) * (2 * Q - 1) + j₀ + 0, by wr_omega, by wr_omega, hmem⟩)
            · exact Or.inr ⟨(r₀ + b) * (2 * Q - 1) + j₀ + (2 * h' - 2), by wr_omega, by wr_omega, hmem⟩

lemma subVertSubPrefix_getD_ne_zero_iff {K : ℕ} {f : ℕ → List ℕ} {Q h' r₀ j₀ : ℕ}
    (hK : K = (Q - 1) * (2 * Q)) (hh' : 2 ≤ h') (hr : r₀ + h' ≤ Q) (hj : j₀ + 2 * h' ≤ 2 * Q)
    (M : List ℕ) {di x : ℕ} (hdi : di ≤ h' - 1) (hx : x < M.length) :
    (subVertSubPrefix K f Q h' r₀ j₀ M di).getD x 0 ≠ 0 ↔
      M.getD x 0 ≠ 0 ∨
      ∃ a < di, ∃ dj < 2 * h', x ∈ f ((r₀ + a) * (2 * Q) + j₀ + dj) := by
  induction di with
  | zero => simp [subVertSubPrefix]
  | succ a ih =>
    simp only [subVertSubPrefix]
    have hlen := length_subVertSubPrefix K f Q h' r₀ j₀ M a
    have hhiK : (r₀ + a) * (2 * Q) + j₀ + 2 * h' ≤ K := by
      rw [hK]
      have h1 : (r₀ + a + 1) * (2 * Q) ≤ (Q - 1) * (2 * Q) :=
        Nat.mul_le_mul_right _ (by wr_omega)
      have h2 : (r₀ + a + 1) * (2 * Q) = (r₀ + a) * (2 * Q) + 2 * Q := by ring
      wr_omega
    rw [markSlicePrefix_getD_ne_zero_iff _ _ _ _ _ (by wr_omega), ih (by wr_omega),
      targets_slice_getD_mem (by wr_omega) hhiK]
    constructor
    · rintro ((hm | ⟨b, hb, dj, hdj, hmem⟩) | ⟨e, he1, he2, hmem⟩)
      · exact Or.inl hm
      · exact Or.inr ⟨b, by wr_omega, dj, hdj, hmem⟩
      · refine Or.inr ⟨a, Nat.lt_succ_self a, e - ((r₀ + a) * (2 * Q) + j₀), by wr_omega, ?_⟩
        rwa [show (r₀ + a) * (2 * Q) + j₀ + (e - ((r₀ + a) * (2 * Q) + j₀)) = e by wr_omega]
    · rintro (hm | ⟨b, hb, dj, hdj, hmem⟩)
      · exact Or.inl (Or.inl hm)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
        · exact Or.inl (Or.inr ⟨b, hlt, dj, hdj, hmem⟩)
        · exact Or.inr ⟨(r₀ + b) * (2 * Q) + j₀ + dj, by wr_omega, by wr_omega, hmem⟩

lemma subVertPerPrefix_getD_ne_zero_iff {K : ℕ} {f : ℕ → List ℕ} {Q h' r₀ j₀ : ℕ}
    (hK : K = (Q - 1) * (2 * Q)) (hh' : 2 ≤ h') (hr : r₀ + h' ≤ Q) (hj : j₀ + 2 * h' ≤ 2 * Q)
    (M : List ℕ) {di x : ℕ} (hdi : di ≤ h' - 1) (hx : x < M.length) :
    (subVertPerPrefix K f Q h' r₀ j₀ M di).getD x 0 ≠ 0 ↔
      M.getD x 0 ≠ 0 ∨
      ∃ a < di, ∃ dj < 2 * h', (dj ≤ 1 ∨ 2 * h' - 2 ≤ dj) ∧
        x ∈ f ((r₀ + a) * (2 * Q) + j₀ + dj) := by
  induction di with
  | zero => simp [subVertPerPrefix]
  | succ a ih =>
    simp only [subVertPerPrefix]
    have hlen := length_subVertPerPrefix K f Q h' r₀ j₀ M a
    have hhiK : (r₀ + a) * (2 * Q) + j₀ + 2 * h' ≤ K := by
      rw [hK]
      have h1 : (r₀ + a + 1) * (2 * Q) ≤ (Q - 1) * (2 * Q) :=
        Nat.mul_le_mul_right _ (by wr_omega)
      have h2 : (r₀ + a + 1) * (2 * Q) = (r₀ + a) * (2 * Q) + 2 * Q := by ring
      wr_omega
    rw [markSlicePrefix_getD_ne_zero_iff _ _ _ _ _ (by rw [length_markSlicePrefix]; wr_omega),
      markSlicePrefix_getD_ne_zero_iff _ _ _ _ _ (by wr_omega), ih (by wr_omega),
      targets_slice_getD_mem (by wr_omega) (by wr_omega),
      targets_slice_getD_mem (by wr_omega) hhiK]
    constructor
    · rintro (((hm | ⟨b, hb, dj, hdj, hp, hmem⟩) | ⟨e, he1, he2, hmem⟩) | ⟨e, he1, he2, hmem⟩)
      · exact Or.inl hm
      · exact Or.inr ⟨b, by wr_omega, dj, hdj, hp, hmem⟩
      · refine Or.inr ⟨a, Nat.lt_succ_self a, e - ((r₀ + a) * (2 * Q) + j₀), by wr_omega, Or.inl (by wr_omega), ?_⟩
        rwa [show (r₀ + a) * (2 * Q) + j₀ + (e - ((r₀ + a) * (2 * Q) + j₀)) = e by wr_omega]
      · refine Or.inr ⟨a, Nat.lt_succ_self a, e - ((r₀ + a) * (2 * Q) + j₀), by wr_omega, Or.inr (by wr_omega), ?_⟩
        rwa [show (r₀ + a) * (2 * Q) + j₀ + (e - ((r₀ + a) * (2 * Q) + j₀)) = e by wr_omega]
    · rintro (hm | ⟨b, hb, dj, hdj, hp, hmem⟩)
      · exact Or.inl (Or.inl (Or.inl hm))
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
        · exact Or.inl (Or.inl (Or.inr ⟨b, hlt, dj, hdj, hp, hmem⟩))
        · rcases hp with hL | hR
          · exact Or.inl (Or.inr ⟨(r₀ + b) * (2 * Q) + j₀ + dj, by wr_omega, by wr_omega, hmem⟩)
          · exact Or.inr ⟨(r₀ + b) * (2 * Q) + j₀ + dj, by wr_omega, by wr_omega, hmem⟩

/-! ## 4. Equivalence with `W_sub.verts`, `W_sub.perimeterVerts`, `W_sub.insideVerts` -/

private lemma wallHorizVerts_eq_edgePath {G : Graph} {Q : ℕ} (W : Wall G Q Q)
    {i j : ℕ} (hi : i < Q) (hj : j + 1 < 2 * Q)
    (hc1 : isElemWallCorner Q Q i j = false) (hc2 : isElemWallCorner Q Q i (j + 1) = false) :
    wallHorizVerts W (i * (2 * Q - 1) + j) =
      (W.subdiv.edgePath s(gridVertex (2 * Q) i j, gridVertex (2 * Q) i (j + 1))).verts := by
  have hwpos : 0 < 2 * Q - 1 := by wr_omega
  have hdiv : (i * (2 * Q - 1) + j) / (2 * Q - 1) = i := by
    rw [show i * (2 * Q - 1) + j = j + (2 * Q - 1) * i by rw [Nat.add_comm]; congr 1; exact Nat.mul_comm _ _,
      Nat.add_mul_div_left _ _ hwpos, Nat.div_eq_of_lt (by wr_omega), Nat.zero_add]
  have hmod : (i * (2 * Q - 1) + j) % (2 * Q - 1) = j := by
    rw [show i * (2 * Q - 1) + j = j + (2 * Q - 1) * i by rw [Nat.add_comm]; congr 1; exact Nat.mul_comm _ _,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by wr_omega)]
  unfold wallHorizVerts
  simp only [show 2 * Q - 1 ≠ 0 by wr_omega, ↓reduceIte, hdiv, hmod, hi, hj, hc1, hc2, and_self]

private lemma wallVertVerts_eq_edgePath {G : Graph} {Q : ℕ} (W : Wall G Q Q)
    {i j : ℕ} (hi : i + 1 < Q) (hj : j < 2 * Q) (hpar : i % 2 = j % 2)
    (hc1 : isElemWallCorner Q Q i j = false) (hc2 : isElemWallCorner Q Q (i + 1) j = false) :
    wallVertVerts W (i * (2 * Q) + j) =
      (W.subdiv.edgePath s(gridVertex (2 * Q) i j, gridVertex (2 * Q) (i + 1) j)).verts := by
  have hwpos : 0 < 2 * Q := by wr_omega
  have hdiv : (i * (2 * Q) + j) / (2 * Q) = i := by
    rw [show i * (2 * Q) + j = j + (2 * Q) * i by rw [Nat.add_comm]; congr 1; exact Nat.mul_comm _ _,
      Nat.add_mul_div_left _ _ hwpos, Nat.div_eq_of_lt hj, Nat.zero_add]
  have hmod : (i * (2 * Q) + j) % (2 * Q) = j := by
    rw [show i * (2 * Q) + j = j + (2 * Q) * i by rw [Nat.add_comm]; congr 1; exact Nat.mul_comm _ _,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  unfold wallVertVerts
  simp only [show 2 * Q ≠ 0 by wr_omega, ↓reduceIte, hdiv, hmod, hi, hj, hpar, hc1, hc2, and_self]

private lemma wallVertVerts_eq_nil_of_par_ne {G : Graph} {Q : ℕ} (W : Wall G Q Q)
    {i j : ℕ} (hj : j < 2 * Q) (hpar : i % 2 ≠ j % 2) :
    wallVertVerts W (i * (2 * Q) + j) = [] := by
  have hwpos : 0 < 2 * Q := by wr_omega
  have hdiv : (i * (2 * Q) + j) / (2 * Q) = i := by
    rw [show i * (2 * Q) + j = j + (2 * Q) * i by rw [Nat.add_comm]; congr 1; exact Nat.mul_comm _ _,
      Nat.add_mul_div_left _ _ hwpos, Nat.div_eq_of_lt hj, Nat.zero_add]
  have hmod : (i * (2 * Q) + j) % (2 * Q) = j := by
    rw [show i * (2 * Q) + j = j + (2 * Q) * i by rw [Nat.add_comm]; congr 1; exact Nat.mul_comm _ _,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  unfold wallVertVerts
  simp only [show 2 * Q ≠ 0 by wr_omega, ↓reduceIte, hdiv, hmod, hpar, false_and, and_false]

private lemma subHorizRange_iff_noCorner {h' a dj : ℕ} (hh' : 2 ≤ h') (ha : a < h') :
    ((subHorizRange h' a).1 ≤ dj ∧ dj < (subHorizRange h' a).2) ↔
      (dj + 1 < 2 * h' ∧
        isElemWallCorner h' h' a dj = false ∧ isElemWallCorner h' h' a (dj + 1) = false) := by
  unfold subHorizRange
  rw [isElemWallCorner_eq_false_iff, isElemWallCorner_eq_false_iff]
  rcases Nat.mod_two_eq_zero_or_one h' with hm | hm
  · simp only [hm, ↓reduceIte]
    by_cases h0 : a = 0
    · subst h0; simp only [↓reduceIte]
      exact ⟨fun ⟨_, h2⟩ => ⟨by wr_omega, ⟨fun ⟨_, _⟩ => by wr_omega, fun ⟨_, _⟩ => by wr_omega⟩,
          ⟨fun ⟨_, _⟩ => by wr_omega, fun ⟨_, _⟩ => by wr_omega⟩⟩,
        fun ⟨h1, _, ⟨h3, _⟩⟩ => ⟨by wr_omega, by by_contra hge; apply h3; exact ⟨trivial, by wr_omega⟩⟩⟩
    · by_cases h1 : a = h' - 1
      · subst h1; simp only [h0, ↓reduceIte]
        exact ⟨fun ⟨_, h2⟩ => ⟨by wr_omega, ⟨fun ⟨_, _⟩ => by wr_omega, fun ⟨_, _⟩ => by wr_omega⟩,
            ⟨fun ⟨_, _⟩ => by wr_omega, fun ⟨_, _⟩ => by wr_omega⟩⟩,
          fun ⟨h1', _, ⟨_, h3⟩⟩ => ⟨by wr_omega, by by_contra hge; apply h3; exact ⟨trivial, by wr_omega⟩⟩⟩
      · simp only [h0, h1, ↓reduceIte]
        exact ⟨fun ⟨_, h2⟩ => ⟨by wr_omega, ⟨fun ⟨_, _⟩ => by wr_omega, fun ⟨_, _⟩ => by wr_omega⟩,
            ⟨fun ⟨_, _⟩ => by wr_omega, fun ⟨_, _⟩ => by wr_omega⟩⟩,
          fun ⟨h1', _, _⟩ => ⟨by wr_omega, by wr_omega⟩⟩
  · simp only [hm, Nat.one_ne_zero, ↓reduceIte]
    by_cases h0 : a = 0
    · subst h0; simp only [↓reduceIte]
      exact ⟨fun ⟨_, h2⟩ => ⟨by wr_omega, ⟨fun ⟨_, _⟩ => by wr_omega, fun ⟨_, _⟩ => by wr_omega⟩,
          ⟨fun ⟨_, _⟩ => by wr_omega, fun ⟨_, _⟩ => by wr_omega⟩⟩,
        fun ⟨h1, _, ⟨h3, _⟩⟩ => ⟨by wr_omega, by by_contra hge; apply h3; exact ⟨trivial, by wr_omega⟩⟩⟩
    · by_cases h1 : a = h' - 1
      · subst h1; simp only [h0, ↓reduceIte]
        exact ⟨fun ⟨h1', h2⟩ => ⟨by wr_omega, ⟨fun ⟨_, _⟩ => by wr_omega, fun ⟨_, _⟩ => by wr_omega⟩,
            ⟨fun ⟨_, _⟩ => by wr_omega, fun ⟨_, _⟩ => by wr_omega⟩⟩,
          fun ⟨h1', ⟨_, h2⟩, _⟩ => ⟨by by_contra hlt; apply h2; exact ⟨trivial, by wr_omega⟩, by wr_omega⟩⟩
      · simp only [h0, h1, ↓reduceIte]
        exact ⟨fun ⟨_, h2⟩ => ⟨by wr_omega, ⟨fun ⟨_, _⟩ => by wr_omega, fun ⟨_, _⟩ => by wr_omega⟩,
            ⟨fun ⟨_, _⟩ => by wr_omega, fun ⟨_, _⟩ => by wr_omega⟩⟩,
          fun ⟨h1', _, _⟩ => ⟨by wr_omega, by wr_omega⟩⟩

private lemma vert_noCorner_of_par {h' a dj : ℕ} (hh' : 2 ≤ h') (ha : a + 1 < h')
    (_hdj : dj < 2 * h') (hpar : a % 2 = dj % 2) :
    isElemWallCorner h' h' a dj = false ∧ isElemWallCorner h' h' (a + 1) dj = false := by
  rw [isElemWallCorner_eq_false_iff, isElemWallCorner_eq_false_iff]
  split_ifs with hev <;> constructor <;> constructor <;> intro ⟨h1, h2⟩ <;> wr_omega

/-- Final `mSub` mask after running horizontal and vertical subwall marking on `0`-initialized memory. -/
def subwallSubMask {G : Graph} {Q : ℕ} (W : Wall G Q Q) (h' r₀ j₀ : ℕ) : List ℕ :=
  let m1 := subHorizSubPrefix (Q * (2 * Q - 1)) (wallHorizVerts W) Q h' r₀ j₀ (List.replicate G.n 0) h'
  subVertSubPrefix ((Q - 1) * (2 * Q)) (wallVertVerts W) Q h' r₀ j₀ m1 (h' - 1)

/-- Final `mPer` mask after running horizontal and vertical perimeter marking on `0`-initialized memory. -/
def subwallPerMask {G : Graph} {Q : ℕ} (W : Wall G Q Q) (h' r₀ j₀ : ℕ) : List ℕ :=
  let m1 := subHorizPerPrefix (Q * (2 * Q - 1)) (wallHorizVerts W) Q h' r₀ j₀ (List.replicate G.n 0) h'
  subVertPerPrefix ((Q - 1) * (2 * Q)) (wallVertVerts W) Q h' r₀ j₀ m1 (h' - 1)

/-- Final `mIn` mask (`mSub \ mPer`). -/
def subwallInMask {G : Graph} {Q : ℕ} (W : Wall G Q Q) (h' r₀ j₀ : ℕ) : List ℕ :=
  diffMaskPrefix G.n (subwallSubMask W h' r₀ j₀) (subwallPerMask W h' r₀ j₀) G.n

theorem length_subwallSubMask {G : Graph} {Q : ℕ} (W : Wall G Q Q) (h' r₀ j₀ : ℕ) :
    (subwallSubMask W h' r₀ j₀).length = G.n := by
  simp [subwallSubMask, length_subVertSubPrefix, length_subHorizSubPrefix]

theorem length_subwallPerMask {G : Graph} {Q : ℕ} (W : Wall G Q Q) (h' r₀ j₀ : ℕ) :
    (subwallPerMask W h' r₀ j₀).length = G.n := by
  simp [subwallPerMask, length_subVertPerPrefix, length_subHorizPerPrefix]

theorem length_subwallInMask {G : Graph} {Q : ℕ} (W : Wall G Q Q) (h' r₀ j₀ : ℕ) :
    (subwallInMask W h' r₀ j₀).length = G.n := by
  simp [subwallInMask, length_diffMaskPrefix]

private lemma vertMap_mem_edgePath_verts {G : Graph} {h' : ℕ} (W' : Wall G h' h')
    {u v : ℕ} (hu : u ∈ elemWallVerts h' h') (hv : v ∈ elemWallVerts h' h')
    (hadj : (elemWallAdj h' h').Adj u v) :
    W'.subdiv.vertMap u ∈ (W'.subdiv.edgePath s(u, v)).verts ∧
    W'.subdiv.vertMap v ∈ (W'.subdiv.edgePath s(u, v)).verts := by
  have hV := W'.subdiv.edgePath_valid u hu v hv hadj
  have hne := hV.1.1
  have hfm : (W'.subdiv.edgePath s(u, v)).first ∈ (W'.subdiv.edgePath s(u, v)).verts := by
    cases h : (W'.subdiv.edgePath s(u, v)).verts with
    | nil => exact (hne h).elim
    | cons a as => simp [Path.first, h]
  have hlm : (W'.subdiv.edgePath s(u, v)).last ∈ (W'.subdiv.edgePath s(u, v)).verts := by
    have h1 := List.getLast_mem hne
    have h2 : (W'.subdiv.edgePath s(u, v)).verts.getLast hne = (W'.subdiv.edgePath s(u, v)).last := by
      unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil hne]; rfl
    rwa [← h2]
  rcases hV.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1 ▸ hfm, h2 ▸ hlm⟩
  · exact ⟨h2 ▸ hlm, h1 ▸ hfm⟩

private lemma outerBoundary_sub_verts {h' u : ℕ} (hh' : 2 ≤ h')
    (hu : u ∈ elemWallOuterBoundary h' h') : u ∈ elemWallVerts h' h' := by
  rcases (mem_elemWallOuterBoundary_iff (by wr_omega) (by wr_omega)).mp hu with ⟨a, dj, rfl, ha, hdj, hnc, _⟩
  exact gridVertex_mem_elemWallVerts ha hdj hnc

theorem markSet_subwallSubMask {G : Graph} {Q h' r₀ j₀ : ℕ}
    (W : Wall G Q Q) (hh' : 2 ≤ h') (hpar : r₀ % 2 = j₀ % 2)
    (hr : r₀ + h' ≤ Q) (hj : j₀ + 2 * h' ≤ 2 * Q)
    (hnc : ∀ i j, i < h' → j < 2 * h' → isElemWallCorner h' h' i j = false →
      isElemWallCorner Q Q (r₀ + i) (j₀ + j) = false) :
    let W_sub := W.properSubwall h' h' r₀ j₀ (by wr_omega) (by wr_omega) hpar hr hj hnc
    markSet (subwallSubMask W h' r₀ j₀) = W_sub.verts := by
  intro W_sub
  ext x
  simp only [markSet, Set.mem_ofPred_eq, length_subwallSubMask]
  have hzero_get : ∀ y < G.n, (List.replicate G.n 0).getD y 0 = 0 := fun y hy => by
    rw [List.getD_eq_getElem _ _ (by simp [hy]), List.getElem_replicate]
  constructor
  · rintro ⟨hx, hne⟩
    unfold subwallSubMask at hne
    rw [subVertSubPrefix_getD_ne_zero_iff rfl hh' hr hj _ le_rfl
          (by rw [length_subHorizSubPrefix, List.length_replicate]; exact hx),
        subHorizSubPrefix_getD_ne_zero_iff rfl hh' hr hj _ le_rfl (by simp [hx])] at hne
    rcases hne with ((h0 | ⟨a, ha, dj, h1, h2, hmem⟩) | ⟨a, ha, dj, hdj, hmem⟩)
    · exact (h0 (hzero_get x hx)).elim
    · have hrc := (subHorizRange_iff_noCorner hh' ha).mp ⟨h1, h2⟩
      have hnc1 := hnc a dj ha (by wr_omega) hrc.2.1
      have hnc2 := hnc a (dj + 1) ha hrc.1 hrc.2.2
      rw [show (r₀ + a) * (2 * Q - 1) + j₀ + dj = (r₀ + a) * (2 * Q - 1) + (j₀ + dj) by wr_omega,
        wallHorizVerts_eq_edgePath W (by wr_omega) (by wr_omega) hnc1
          (by simpa only [Nat.add_assoc] using hnc2)] at hmem
      have hep := W.properSubwall_edgePath h' h' r₀ j₀ (by wr_omega) (by wr_omega) hpar hr hj hnc
        (i₁ := a) (j₁ := dj) (i₂ := a) (j₂ := dj + 1) (by wr_omega) hrc.1
      have hu := gridVertex_mem_elemWallVerts ha (by wr_omega) hrc.2.1
      have hv := gridVertex_mem_elemWallVerts ha hrc.1 hrc.2.2
      have hadj : (elemWallAdj h' h').Adj (gridVertex (2 * h') a dj) (gridVertex (2 * h') a (dj + 1)) :=
        ⟨a, dj, a, dj + 1, rfl, rfl, ha, by wr_omega, ha, hrc.1, hrc.2.1, hrc.2.2, Or.inl ⟨rfl, Or.inl rfl⟩⟩
      exact Or.inr ⟨gridVertex (2 * h') a dj, hu, gridVertex (2 * h') a (dj + 1), hv, hadj,
        by rw [hep]; exact by simpa only [Nat.add_assoc] using hmem⟩
    · by_cases hp : (r₀ + a) % 2 = (j₀ + dj) % 2
      · have hpa : a % 2 = dj % 2 := by wr_omega
        have hvc := vert_noCorner_of_par hh' (by wr_omega) hdj hpa
        have hnc1 := hnc a dj (by wr_omega) hdj hvc.1
        have hnc2 := hnc (a + 1) dj (by wr_omega) hdj hvc.2
        rw [show (r₀ + a) * (2 * Q) + j₀ + dj = (r₀ + a) * (2 * Q) + (j₀ + dj) by wr_omega,
          wallVertVerts_eq_edgePath W (by wr_omega) (by wr_omega) hp hnc1
            (by simpa only [Nat.add_assoc] using hnc2)] at hmem
        have hep := W.properSubwall_edgePath h' h' r₀ j₀ (by wr_omega) (by wr_omega) hpar hr hj hnc
          (i₁ := a) (j₁ := dj) (i₂ := a + 1) (j₂ := dj) hdj hdj
        have hu := gridVertex_mem_elemWallVerts (by wr_omega) hdj hvc.1
        have hv := gridVertex_mem_elemWallVerts (by wr_omega) hdj hvc.2
        have hadj : (elemWallAdj h' h').Adj (gridVertex (2 * h') a dj) (gridVertex (2 * h') (a + 1) dj) :=
          ⟨a, dj, a + 1, dj, rfl, rfl, by wr_omega, hdj, by wr_omega, hdj, hvc.1, hvc.2,
            Or.inr ⟨rfl, Or.inl ⟨rfl, hpa⟩⟩⟩
        exact Or.inr ⟨gridVertex (2 * h') a dj, hu, gridVertex (2 * h') (a + 1) dj, hv, hadj,
          by rw [hep]; exact by simpa only [Nat.add_assoc] using hmem⟩
      · rw [show (r₀ + a) * (2 * Q) + j₀ + dj = (r₀ + a) * (2 * Q) + (j₀ + dj) by wr_omega,
          wallVertVerts_eq_nil_of_par_ne W (by wr_omega) hp] at hmem
        simp at hmem
  · intro hxW
    have hxlt : x < G.n := W_sub.verts_lt hxW
    refine ⟨hxlt, ?_⟩
    unfold subwallSubMask
    rw [subVertSubPrefix_getD_ne_zero_iff rfl hh' hr hj _ le_rfl
          (by rw [length_subHorizSubPrefix, List.length_replicate]; exact hxlt),
        subHorizSubPrefix_getD_ne_zero_iff rfl hh' hr hj _ le_rfl (by simp [hxlt])]
    -- Every vertex of `W_sub` lies on some horizontal or vertical edge path of `W_sub`.
    have hedge_mem : ∃ u ∈ elemWallVerts h' h', ∃ v ∈ elemWallVerts h' h',
        (elemWallAdj h' h').Adj u v ∧ x ∈ (W_sub.subdiv.edgePath s(u, v)).verts := by
      rcases hxW with ⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, hadj, hmem⟩
      · rcases mem_elemWallVerts_iff.mp hu with ⟨a, dj, rfl, ha, hdj, hncu⟩
        by_cases hnext : dj + 1 < 2 * h' ∧ isElemWallCorner h' h' a (dj + 1) = false
        · have hv := gridVertex_mem_elemWallVerts ha hnext.1 hnext.2
          have hadj : (elemWallAdj h' h').Adj (gridVertex (2 * h') a dj) (gridVertex (2 * h') a (dj + 1)) :=
            ⟨a, dj, a, dj + 1, rfl, rfl, ha, hdj, ha, hnext.1, hncu, hnext.2, Or.inl ⟨rfl, Or.inl rfl⟩⟩
          exact ⟨_, hu, _, hv, hadj, (vertMap_mem_edgePath_verts W_sub hu hv hadj).1⟩
        · have hprev : 0 < dj ∧ isElemWallCorner h' h' a (dj - 1) = false := by
            rw [isElemWallCorner_eq_false_iff] at hncu ⊢
            by_cases h0 : dj = 0
            · exfalso; apply hnext; refine ⟨by wr_omega, ?_⟩
              rw [isElemWallCorner_eq_false_iff]
              rcases Nat.mod_two_eq_zero_or_one h' with hm | hm <;>
                simp only [hm, ↓reduceIte, Nat.one_ne_zero] <;>
                exact ⟨fun ⟨_, _⟩ => by wr_omega, fun ⟨_, _⟩ => by wr_omega⟩
            · refine ⟨by wr_omega, ?_⟩
              rcases Nat.mod_two_eq_zero_or_one h' with hm | hm <;>
                simp only [hm, ↓reduceIte, Nat.one_ne_zero] at hncu ⊢
              · exact ⟨fun ⟨_, _⟩ => by wr_omega, fun ⟨_, _⟩ => by wr_omega⟩
              · refine ⟨fun ⟨_, _⟩ => by wr_omega, fun ⟨h1, h2⟩ => ?_⟩
                have hdj1 : dj = 1 := by wr_omega
                subst hdj1
                exact hnext ⟨by wr_omega, by
                  rw [isElemWallCorner_eq_false_iff]; simp only [hm, Nat.one_ne_zero, ↓reduceIte]
                  exact ⟨fun ⟨_, _⟩ => by wr_omega, fun ⟨_, _⟩ => by wr_omega⟩⟩
          have hv := gridVertex_mem_elemWallVerts ha (by wr_omega) hprev.2
          have hadj : (elemWallAdj h' h').Adj (gridVertex (2 * h') a (dj - 1)) (gridVertex (2 * h') a dj) :=
            ⟨a, dj - 1, a, dj, rfl, rfl, ha, by wr_omega, ha, hdj, hprev.2, hncu, Or.inl ⟨rfl, Or.inl (by wr_omega)⟩⟩
          exact ⟨_, hv, _, hu, hadj, (vertMap_mem_edgePath_verts W_sub hv hu hadj).2⟩
      · exact ⟨u, hu, v, hv, hadj, hmem⟩
    rcases hedge_mem with ⟨u, hu, v, hv, ⟨i₁, j₁, i₂, j₂, rfl, rfl, hi₁, hj₁, hi₂, hj₂, hc₁, hc₂, hdir⟩, hmem⟩
    rcases hdir with ⟨rfl, hj12 | hj21⟩ | ⟨rfl, ⟨hi12, hpa⟩ | ⟨hi21, hpa⟩⟩
    · subst hj12
      have hrc := (subHorizRange_iff_noCorner hh' hi₁).mpr ⟨hj₂, hc₁, hc₂⟩
      have hep := W.properSubwall_edgePath h' h' r₀ j₀ (by wr_omega) (by wr_omega) hpar hr hj hnc
        (i₁ := i₁) (j₁ := j₁) (i₂ := i₁) (j₂ := j₁ + 1) hj₁ hj₂
      rw [hep] at hmem
      refine Or.inl (Or.inr ⟨i₁, hi₁, j₁, hrc.1, hrc.2, ?_⟩)
      rw [show (r₀ + i₁) * (2 * Q - 1) + j₀ + j₁ = (r₀ + i₁) * (2 * Q - 1) + (j₀ + j₁) by wr_omega,
        wallHorizVerts_eq_edgePath W (by wr_omega) (by wr_omega) (hnc i₁ j₁ hi₁ hj₁ hc₁)
          (by simpa only [Nat.add_assoc] using hnc i₁ (j₁ + 1) hi₁ hj₂ hc₂)]
      simpa only [Nat.add_assoc] using hmem
    · subst hj21
      have hrc := (subHorizRange_iff_noCorner hh' hi₁).mpr ⟨hj₁, hc₂, hc₁⟩
      have hep := W.properSubwall_edgePath h' h' r₀ j₀ (by wr_omega) (by wr_omega) hpar hr hj hnc
        (i₁ := i₁) (j₁ := j₂) (i₂ := i₁) (j₂ := j₂ + 1) hj₂ hj₁
      rw [Sym2.eq_swap, hep] at hmem
      refine Or.inl (Or.inr ⟨i₁, hi₁, j₂, hrc.1, hrc.2, ?_⟩)
      rw [show (r₀ + i₁) * (2 * Q - 1) + j₀ + j₂ = (r₀ + i₁) * (2 * Q - 1) + (j₀ + j₂) by wr_omega,
        wallHorizVerts_eq_edgePath W (by wr_omega) (by wr_omega) (hnc i₁ j₂ hi₁ hj₂ hc₂)
          (by simpa only [Nat.add_assoc] using hnc i₁ (j₂ + 1) hi₁ hj₁ hc₁)]
      simpa only [Nat.add_assoc] using hmem
    · subst hi12
      have hep := W.properSubwall_edgePath h' h' r₀ j₀ (by wr_omega) (by wr_omega) hpar hr hj hnc
        (i₁ := i₁) (j₁ := j₁) (i₂ := i₁ + 1) (j₂ := j₁) hj₁ hj₁
      rw [hep] at hmem
      refine Or.inr ⟨i₁, by wr_omega, j₁, hj₁, ?_⟩
      rw [show (r₀ + i₁) * (2 * Q) + j₀ + j₁ = (r₀ + i₁) * (2 * Q) + (j₀ + j₁) by wr_omega,
        wallVertVerts_eq_edgePath W (by wr_omega) (by wr_omega) (by wr_omega) (hnc i₁ j₁ hi₁ hj₁ hc₁)
          (by simpa only [Nat.add_assoc] using hnc (i₁ + 1) j₁ hi₂ hj₁ hc₂)]
      simpa only [Nat.add_assoc] using hmem
    · subst hi21
      have hep := W.properSubwall_edgePath h' h' r₀ j₀ (by wr_omega) (by wr_omega) hpar hr hj hnc
        (i₁ := i₂) (j₁ := j₁) (i₂ := i₂ + 1) (j₂ := j₁) hj₁ hj₁
      rw [Sym2.eq_swap, hep] at hmem
      refine Or.inr ⟨i₂, by wr_omega, j₁, hj₁, ?_⟩
      rw [show (r₀ + i₂) * (2 * Q) + j₀ + j₁ = (r₀ + i₂) * (2 * Q) + (j₀ + j₁) by wr_omega,
        wallVertVerts_eq_edgePath W (by wr_omega) (by wr_omega) (by wr_omega) (hnc i₂ j₁ hi₂ hj₁ hc₂)
          (by simpa only [Nat.add_assoc] using hnc (i₂ + 1) j₁ hi₁ hj₁ hc₁)]
      simpa only [Nat.add_assoc] using hmem

theorem markSet_subwallPerMask {G : Graph} {Q h' r₀ j₀ : ℕ}
    (W : Wall G Q Q) (hh' : 2 ≤ h') (hpar : r₀ % 2 = j₀ % 2)
    (hr : r₀ + h' ≤ Q) (hj : j₀ + 2 * h' ≤ 2 * Q)
    (hnc : ∀ i j, i < h' → j < 2 * h' → isElemWallCorner h' h' i j = false →
      isElemWallCorner Q Q (r₀ + i) (j₀ + j) = false) :
    let W_sub := W.properSubwall h' h' r₀ j₀ (by wr_omega) (by wr_omega) hpar hr hj hnc
    markSet (subwallPerMask W h' r₀ j₀) = W_sub.perimeterVerts := by
  intro W_sub
  ext x
  simp only [markSet, Set.mem_ofPred_eq, length_subwallPerMask]
  have hzero_get : ∀ y < G.n, (List.replicate G.n 0).getD y 0 = 0 := fun y hy => by
    rw [List.getD_eq_getElem _ _ (by simp [hy]), List.getElem_replicate]
  constructor
  · rintro ⟨hx, hne⟩
    unfold subwallPerMask at hne
    rw [subVertPerPrefix_getD_ne_zero_iff rfl hh' hr hj _ le_rfl
          (by rw [length_subHorizPerPrefix, List.length_replicate]; exact hx),
        subHorizPerPrefix_getD_ne_zero_iff rfl hh' hr hj _ le_rfl (by simp [hx])] at hne
    rcases hne with ((h0 | ⟨a, ha, dj, h1, h2, hbd, hmem⟩) | ⟨a, ha, dj, hdj, hbd, hmem⟩)
    · exact (h0 (hzero_get x hx)).elim
    · have hrc := (subHorizRange_iff_noCorner hh' ha).mp ⟨h1, h2⟩
      have hnc1 := hnc a dj ha (by wr_omega) hrc.2.1
      have hnc2 := hnc a (dj + 1) ha hrc.1 hrc.2.2
      rw [show (r₀ + a) * (2 * Q - 1) + j₀ + dj = (r₀ + a) * (2 * Q - 1) + (j₀ + dj) by wr_omega,
        wallHorizVerts_eq_edgePath W (by wr_omega) (by wr_omega) hnc1
          (by simpa only [Nat.add_assoc] using hnc2)] at hmem
      have hep := W.properSubwall_edgePath h' h' r₀ j₀ (by wr_omega) (by wr_omega) hpar hr hj hnc
        (i₁ := a) (j₁ := dj) (i₂ := a) (j₂ := dj + 1) (by wr_omega) hrc.1
      have hu : gridVertex (2 * h') a dj ∈ elemWallOuterBoundary h' h' :=
        (mem_elemWallOuterBoundary_iff (by wr_omega) (by wr_omega)).mpr
          ⟨a, dj, rfl, ha, by wr_omega, hrc.2.1, by wr_omega⟩
      have hv : gridVertex (2 * h') a (dj + 1) ∈ elemWallOuterBoundary h' h' :=
        (mem_elemWallOuterBoundary_iff (by wr_omega) (by wr_omega)).mpr
          ⟨a, dj + 1, rfl, ha, hrc.1, hrc.2.2, by wr_omega⟩
      have hadj : (elemWallAdj h' h').Adj (gridVertex (2 * h') a dj) (gridVertex (2 * h') a (dj + 1)) :=
        ⟨a, dj, a, dj + 1, rfl, rfl, ha, by wr_omega, ha, hrc.1, hrc.2.1, hrc.2.2, Or.inl ⟨rfl, Or.inl rfl⟩⟩
      exact Or.inr ⟨gridVertex (2 * h') a dj, hu, gridVertex (2 * h') a (dj + 1), hv, hadj,
        by rw [hep]; exact by simpa only [Nat.add_assoc] using hmem⟩
    · by_cases hp : (r₀ + a) % 2 = (j₀ + dj) % 2
      · have hpa : a % 2 = dj % 2 := by wr_omega
        have hvc := vert_noCorner_of_par hh' (by wr_omega) hdj hpa
        have hnc1 := hnc a dj (by wr_omega) hdj hvc.1
        have hnc2 := hnc (a + 1) dj (by wr_omega) hdj hvc.2
        rw [show (r₀ + a) * (2 * Q) + j₀ + dj = (r₀ + a) * (2 * Q) + (j₀ + dj) by wr_omega,
          wallVertVerts_eq_edgePath W (by wr_omega) (by wr_omega) hp hnc1
            (by simpa only [Nat.add_assoc] using hnc2)] at hmem
        have hep := W.properSubwall_edgePath h' h' r₀ j₀ (by wr_omega) (by wr_omega) hpar hr hj hnc
          (i₁ := a) (j₁ := dj) (i₂ := a + 1) (j₂ := dj) hdj hdj
        have hu : gridVertex (2 * h') a dj ∈ elemWallOuterBoundary h' h' :=
          (mem_elemWallOuterBoundary_iff (by wr_omega) (by wr_omega)).mpr
            ⟨a, dj, rfl, by wr_omega, hdj, hvc.1, by wr_omega⟩
        have hv : gridVertex (2 * h') (a + 1) dj ∈ elemWallOuterBoundary h' h' :=
          (mem_elemWallOuterBoundary_iff (by wr_omega) (by wr_omega)).mpr
            ⟨a + 1, dj, rfl, by wr_omega, hdj, hvc.2, by wr_omega⟩
        have hadj : (elemWallAdj h' h').Adj (gridVertex (2 * h') a dj) (gridVertex (2 * h') (a + 1) dj) :=
          ⟨a, dj, a + 1, dj, rfl, rfl, by wr_omega, hdj, by wr_omega, hdj, hvc.1, hvc.2,
            Or.inr ⟨rfl, Or.inl ⟨rfl, hpa⟩⟩⟩
        exact Or.inr ⟨gridVertex (2 * h') a dj, hu, gridVertex (2 * h') (a + 1) dj, hv, hadj,
          by rw [hep]; exact by simpa only [Nat.add_assoc] using hmem⟩
      · rw [show (r₀ + a) * (2 * Q) + j₀ + dj = (r₀ + a) * (2 * Q) + (j₀ + dj) by wr_omega,
          wallVertVerts_eq_nil_of_par_ne W (by wr_omega) hp] at hmem
        simp at hmem
  · intro hxP
    have hxlt : x < G.n := by
      rcases hxP with ⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, hadj, hmem⟩
      · exact W_sub.subdiv.vertMap_lt u (outerBoundary_sub_verts hh' hu)
      · exact W_sub.verts_lt (Or.inr ⟨u, outerBoundary_sub_verts hh' hu,
          v, outerBoundary_sub_verts hh' hv, hadj, hmem⟩)
    refine ⟨hxlt, ?_⟩
    unfold subwallPerMask
    rw [subVertPerPrefix_getD_ne_zero_iff rfl hh' hr hj _ le_rfl
          (by rw [length_subHorizPerPrefix, List.length_replicate]; exact hxlt),
        subHorizPerPrefix_getD_ne_zero_iff rfl hh' hr hj _ le_rfl (by simp [hxlt])]
    -- Every vertex of `W_sub.perimeterVerts` lies on some boundary edge path of `W_sub`.
    have hedge_mem : ∃ u ∈ elemWallOuterBoundary h' h', ∃ v ∈ elemWallOuterBoundary h' h',
        (elemWallAdj h' h').Adj u v ∧ x ∈ (W_sub.subdiv.edgePath s(u, v)).verts := by
      rcases hxP with ⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, hadj, hmem⟩
      · rcases (mem_elemWallOuterBoundary_iff (by wr_omega) (by wr_omega)).mp hu with
          ⟨a, dj, rfl, ha, hdj, hncu, hbd⟩
        by_cases hnext : dj + 1 < 2 * h' ∧ isElemWallCorner h' h' a (dj + 1) = false ∧
            (a = 0 ∨ a = h' - 1 ∨ dj + 1 ≤ 1 ∨ 2 * h' - 2 ≤ dj + 1)
        · have hv : gridVertex (2 * h') a (dj + 1) ∈ elemWallOuterBoundary h' h' :=
            (mem_elemWallOuterBoundary_iff (by wr_omega) (by wr_omega)).mpr
              ⟨a, dj + 1, rfl, ha, hnext.1, hnext.2.1, hnext.2.2⟩
          have hadj : (elemWallAdj h' h').Adj (gridVertex (2 * h') a dj) (gridVertex (2 * h') a (dj + 1)) :=
            ⟨a, dj, a, dj + 1, rfl, rfl, ha, hdj, ha, hnext.1, hncu, hnext.2.1, Or.inl ⟨rfl, Or.inl rfl⟩⟩
          exact ⟨_, hu, _, hv, hadj,
            (vertMap_mem_edgePath_verts W_sub (outerBoundary_sub_verts hh' hu)
              (outerBoundary_sub_verts hh' hv) hadj).1⟩
        · have hprev : 0 < dj ∧ isElemWallCorner h' h' a (dj - 1) = false ∧
              (a = 0 ∨ a = h' - 1 ∨ dj - 1 ≤ 1 ∨ 2 * h' - 2 ≤ dj - 1) := by
            rw [isElemWallCorner_eq_false_iff] at hncu ⊢
            by_cases h0 : dj = 0
            · exfalso; apply hnext; refine ⟨by wr_omega, ?_, Or.inr (Or.inr (Or.inl (by wr_omega)))⟩
              rw [isElemWallCorner_eq_false_iff]
              rcases Nat.mod_two_eq_zero_or_one h' with hm | hm <;>
                simp only [hm, ↓reduceIte, Nat.one_ne_zero] at hncu ⊢ <;>
                exact ⟨fun ⟨h1, h2⟩ => by wr_omega, fun ⟨h1, h2⟩ => by wr_omega⟩
            · refine ⟨by wr_omega, ?_, ?_⟩
              · rcases Nat.mod_two_eq_zero_or_one h' with hm | hm <;>
                  simp only [hm, ↓reduceIte, Nat.one_ne_zero] at hncu ⊢
                · exact ⟨fun ⟨_, _⟩ => by wr_omega, fun ⟨_, _⟩ => by wr_omega⟩
                · refine ⟨fun ⟨_, _⟩ => by wr_omega, fun ⟨h1, h2⟩ => ?_⟩
                  have hdj1 : dj = 1 := by wr_omega
                  subst hdj1
                  exact hnext ⟨by wr_omega, by
                    rw [isElemWallCorner_eq_false_iff]; simp only [hm, Nat.one_ne_zero, ↓reduceIte]
                    exact ⟨fun ⟨_, _⟩ => by wr_omega, fun ⟨_, _⟩ => by wr_omega⟩,
                    Or.inr (Or.inl h1)⟩
              · rcases hbd with rfl | rfl | hle | hge
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl (by wr_omega)))
                · by_cases ha0 : a = 0
                  · exact Or.inl ha0
                  · by_cases ha1 : a = h' - 1
                    · exact Or.inr (Or.inl ha1)
                    · by_cases heq : dj = 2 * h' - 2
                      · exfalso; apply hnext; refine ⟨by wr_omega, ?_, Or.inr (Or.inr (Or.inr (by wr_omega)))⟩
                        rw [isElemWallCorner_eq_false_iff]
                        rcases Nat.mod_two_eq_zero_or_one h' with hm | hm <;>
                          simp only [hm, ↓reduceIte, Nat.one_ne_zero] <;>
                          exact ⟨fun ⟨h1, _⟩ => ha0 h1, fun ⟨h1, _⟩ => ha1 h1⟩
                      · exact Or.inr (Or.inr (Or.inr (by wr_omega)))
          have hv : gridVertex (2 * h') a (dj - 1) ∈ elemWallOuterBoundary h' h' :=
            (mem_elemWallOuterBoundary_iff (by wr_omega) (by wr_omega)).mpr
              ⟨a, dj - 1, rfl, ha, by wr_omega, hprev.2.1, hprev.2.2⟩
          have hadj : (elemWallAdj h' h').Adj (gridVertex (2 * h') a (dj - 1)) (gridVertex (2 * h') a dj) :=
            ⟨a, dj - 1, a, dj, rfl, rfl, ha, by wr_omega, ha, hdj, hprev.2.1, hncu, Or.inl ⟨rfl, Or.inl (by wr_omega)⟩⟩
          exact ⟨_, hv, _, hu, hadj,
            (vertMap_mem_edgePath_verts W_sub (outerBoundary_sub_verts hh' hv)
              (outerBoundary_sub_verts hh' hu) hadj).2⟩
      · exact ⟨u, hu, v, hv, hadj, hmem⟩
    rcases hedge_mem with ⟨u, hu, v, hv, ⟨i₁, j₁, i₂, j₂, rfl, rfl, hi₁, hj₁, hi₂, hj₂, hc₁, hc₂, hdir⟩, hmem⟩
    have hbd₁ : i₁ = 0 ∨ i₁ = h' - 1 ∨ j₁ ≤ 1 ∨ 2 * h' - 2 ≤ j₁ := by
      rcases (mem_elemWallOuterBoundary_iff (by wr_omega) (by wr_omega)).mp hu with ⟨a, b, hab, _, hb, _, hbd⟩
      have := gridVertex_inj hj₁ hb hab; rcases this with ⟨rfl, rfl⟩; exact hbd
    have hbd₂ : i₂ = 0 ∨ i₂ = h' - 1 ∨ j₂ ≤ 1 ∨ 2 * h' - 2 ≤ j₂ := by
      rcases (mem_elemWallOuterBoundary_iff (by wr_omega) (by wr_omega)).mp hv with ⟨a, b, hab, _, hb, _, hbd⟩
      have := gridVertex_inj hj₂ hb hab; rcases this with ⟨rfl, rfl⟩; exact hbd
    rcases hdir with ⟨rfl, hj12 | hj21⟩ | ⟨rfl, ⟨hi12, hpa⟩ | ⟨hi21, hpa⟩⟩
    · subst hj12
      have hrc := (subHorizRange_iff_noCorner hh' hi₁).mpr ⟨hj₂, hc₁, hc₂⟩
      have hep := W.properSubwall_edgePath h' h' r₀ j₀ (by wr_omega) (by wr_omega) hpar hr hj hnc
        (i₁ := i₁) (j₁ := j₁) (i₂ := i₁) (j₂ := j₁ + 1) hj₁ hj₂
      rw [hep] at hmem
      refine Or.inl (Or.inr ⟨i₁, hi₁, j₁, hrc.1, hrc.2, by wr_omega, ?_⟩)
      rw [show (r₀ + i₁) * (2 * Q - 1) + j₀ + j₁ = (r₀ + i₁) * (2 * Q - 1) + (j₀ + j₁) by wr_omega,
        wallHorizVerts_eq_edgePath W (by wr_omega) (by wr_omega) (hnc i₁ j₁ hi₁ hj₁ hc₁)
          (by simpa only [Nat.add_assoc] using hnc i₁ (j₁ + 1) hi₁ hj₂ hc₂)]
      simpa only [Nat.add_assoc] using hmem
    · subst hj21
      have hrc := (subHorizRange_iff_noCorner hh' hi₁).mpr ⟨hj₁, hc₂, hc₁⟩
      have hep := W.properSubwall_edgePath h' h' r₀ j₀ (by wr_omega) (by wr_omega) hpar hr hj hnc
        (i₁ := i₁) (j₁ := j₂) (i₂ := i₁) (j₂ := j₂ + 1) hj₂ hj₁
      rw [Sym2.eq_swap, hep] at hmem
      refine Or.inl (Or.inr ⟨i₁, hi₁, j₂, hrc.1, hrc.2, by wr_omega, ?_⟩)
      rw [show (r₀ + i₁) * (2 * Q - 1) + j₀ + j₂ = (r₀ + i₁) * (2 * Q - 1) + (j₀ + j₂) by wr_omega,
        wallHorizVerts_eq_edgePath W (by wr_omega) (by wr_omega) (hnc i₁ j₂ hi₁ hj₂ hc₂)
          (by simpa only [Nat.add_assoc] using hnc i₁ (j₂ + 1) hi₁ hj₁ hc₁)]
      simpa only [Nat.add_assoc] using hmem
    · subst hi12
      have hep := W.properSubwall_edgePath h' h' r₀ j₀ (by wr_omega) (by wr_omega) hpar hr hj hnc
        (i₁ := i₁) (j₁ := j₁) (i₂ := i₁ + 1) (j₂ := j₁) hj₁ hj₁
      rw [hep] at hmem
      refine Or.inr ⟨i₁, by wr_omega, j₁, hj₁, by wr_omega, ?_⟩
      rw [show (r₀ + i₁) * (2 * Q) + j₀ + j₁ = (r₀ + i₁) * (2 * Q) + (j₀ + j₁) by wr_omega,
        wallVertVerts_eq_edgePath W (by wr_omega) (by wr_omega) (by wr_omega) (hnc i₁ j₁ hi₁ hj₁ hc₁)
          (by simpa only [Nat.add_assoc] using hnc (i₁ + 1) j₁ hi₂ hj₁ hc₂)]
      simpa only [Nat.add_assoc] using hmem
    · subst hi21
      have hep := W.properSubwall_edgePath h' h' r₀ j₀ (by wr_omega) (by wr_omega) hpar hr hj hnc
        (i₁ := i₂) (j₁ := j₁) (i₂ := i₂ + 1) (j₂ := j₁) hj₁ hj₁
      rw [Sym2.eq_swap, hep] at hmem
      refine Or.inr ⟨i₂, by wr_omega, j₁, hj₁, by wr_omega, ?_⟩
      rw [show (r₀ + i₂) * (2 * Q) + j₀ + j₁ = (r₀ + i₂) * (2 * Q) + (j₀ + j₁) by wr_omega,
        wallVertVerts_eq_edgePath W (by wr_omega) (by wr_omega) (by wr_omega) (hnc i₂ j₁ hi₂ hj₁ hc₂)
          (by simpa only [Nat.add_assoc] using hnc (i₂ + 1) j₁ hi₁ hj₁ hc₁)]
      simpa only [Nat.add_assoc] using hmem

theorem markSet_subwallInMask {G : Graph} {Q h' r₀ j₀ : ℕ}
    (W : Wall G Q Q) (hh' : 2 ≤ h') (hpar : r₀ % 2 = j₀ % 2)
    (hr : r₀ + h' ≤ Q) (hj : j₀ + 2 * h' ≤ 2 * Q)
    (hnc : ∀ i j, i < h' → j < 2 * h' → isElemWallCorner h' h' i j = false →
      isElemWallCorner Q Q (r₀ + i) (j₀ + j) = false) :
    let W_sub := W.properSubwall h' h' r₀ j₀ (by wr_omega) (by wr_omega) hpar hr hj hnc
    markSet (subwallInMask W h' r₀ j₀) = W_sub.insideVerts := by
  intro W_sub
  unfold subwallInMask Wall.insideVerts
  rw [markSet_diffMaskPrefix G.n _ _ (length_subwallSubMask W h' r₀ j₀)
        (length_subwallPerMask W h' r₀ j₀),
      markSet_subwallSubMask W hh' hpar hr hj hnc,
      markSet_subwallPerMask W hh' hpar hr hj hnc]

/-! ## 5. Word-RAM procedures `markSubwallHoriz` and `markSubwallVert` -/

/-- Mark horizontal subwall and perimeter slices row by row via `markSlice`. -/
wram_def markSubwallHoriz (fMark : ℕ) (q, hp, r0, j0, oh, vh, mSub, mPer) {
  wRow := q + q - 1
  h2 := hp + hp
  hm1 := hp - 1
  odd := hp % 2
  rb := 0
  s := 0
  t := 0
  s2 := 0
  t2 := 0
  u := 0
  for di in 0 .. hp {
    rb := (r0 + di) * wRow + j0
    if di == 0 {
      s := mem[oh + rb]
      t := mem[oh + rb + h2 - 2]
      u := fMark(vh, s, t - s, mSub)
      u := fMark(vh, s, t - s, mPer)
    } else {
      if di == hm1 {
        s := mem[oh + rb + odd]
        t := mem[oh + rb + h2 - 2 + odd]
        u := fMark(vh, s, t - s, mSub)
        u := fMark(vh, s, t - s, mPer)
      } else {
        s := mem[oh + rb]
        t := mem[oh + rb + h2 - 1]
        u := fMark(vh, s, t - s, mSub)
        t2 := mem[oh + rb + 1]
        u := fMark(vh, s, t2 - s, mPer)
        s2 := mem[oh + rb + h2 - 2]
        u := fMark(vh, s2, t - s2, mPer)
      }
    }
  }
  return 0
}

def markSubwallHorizSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × ℕ × (ℕ → List ℕ) × List ℕ × List ℕ) where
  pre := fun (Q, h', r₀, j₀, f, M_sub, M_per) args =>
    ⨆ (oh : ℕ) (vh : ℕ) (mSub : ℕ) (mPer : ℕ),
      ⌜args = [Q, h', r₀, j₀, oh, vh, mSub, mPer] ∧
        2 ≤ h' ∧ r₀ + h' ≤ Q ∧ j₀ + 2 * h' ≤ 2 * Q ∧
        M_sub.length = M_per.length ∧
        (∀ e < Q * (2 * Q - 1), ∀ x ∈ f e, x < M_sub.length) ∧
        oh + Q * (2 * Q - 1) + 1 < 2 ^ w ∧
        vh + start f (Q * (2 * Q - 1)) < 2 ^ w ∧
        mSub + M_sub.length < 2 ^ w ∧
        mPer + M_per.length < 2 ^ w ∧
        2 < 2 ^ w⌝ *
      Assn.adj oh vh (Q * (2 * Q - 1)) f *
      Assn.list mSub M_sub * Assn.list mPer M_per
  post := fun (Q, h', r₀, j₀, f, M_sub, M_per) args ret =>
    ⨆ (oh : ℕ) (vh : ℕ) (mSub : ℕ) (mPer : ℕ),
      ⌜args = [Q, h', r₀, j₀, oh, vh, mSub, mPer] ∧ ret = 0⌝ *
      Assn.adj oh vh (Q * (2 * Q - 1)) f *
      Assn.list mSub (subHorizSubPrefix (Q * (2 * Q - 1)) f Q h' r₀ j₀ M_sub h') *
      Assn.list mPer (subHorizPerPrefix (Q * (2 * Q - 1)) f Q h' r₀ j₀ M_per h')

theorem markSubwallHoriz_meets {w : ℕ} {p : Program} {f fMark : ℕ}
    (hproc : p.procs[f]? = some (markSubwallHoriz fMark))
    (hMark : Meets w p fMark ((markSliceSpec w).withCost fun (_, _, _, len) _ => 50 * len + 30)) :
    Meets w p f ((markSubwallHorizSpec w).withCost fun (Q, h', _, _, fh, _, _) _ =>
      150 * start fh (Q * (2 * Q - 1)) + 300 * h' + 120) := by
  sep_enter ⟨Q, h', r₀, j₀, fh, M_sub, M_per⟩ with hh' hr hj hlenEq hflt hoh hvh hmS hmP hw2
  wr_set K := Q * (2 * Q - 1)
  have hQ2 : 2 ≤ Q := by wr_omega
  have h2Q_le : 2 * Q ≤ K + 1 := by
    change 2 * Q ≤ Q * (2 * Q - 1) + 1
    have h1 : 2 * Q ≤ Q * 3 := by wr_omega
    have h2 : Q * 3 ≤ Q * (2 * Q - 1) := Nat.mul_le_mul_left Q (by wr_omega)
    wr_omega
  have h2Q_lt : Q + Q < 2 ^ w := by wr_omega
  have hlenT : (targets K fh).length = start fh K := length_targets K fh
  have hlenO : (offsets K fh).length = K + 1 := length_offsets K fh
  sep_apply (adj_eq oh vh K fh).symm
  sep_run
  sep_for (fun di (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[Q, h', r₀, j₀, oh, vh, mSub, mPer,
      Q + Q - 1, h' + h', h' - 1, h' % 2,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2, di],
      di ≤ h',
      150 * (start fh K - start fh ((r₀ + di) * (2 * Q - 1))) + 270 * (h' - di) + 25,
      [Assn.list oh (offsets K fh), Assn.list vh (targets K fh),
       Assn.list mSub (subHorizSubPrefix K fh Q h' r₀ j₀ M_sub di),
       Assn.list mPer (subHorizPerPrefix K fh Q h' r₀ j₀ M_per di)]⟩) with st
  · have hSlen := length_subHorizSubPrefix K fh Q h' r₀ j₀ M_sub di
    have hPlen := length_subHorizPerPrefix K fh Q h' r₀ j₀ M_per di
    have hrow_le : (r₀ + (di + 1)) * (2 * Q - 1) ≤ K := Nat.mul_le_mul_right _ (by wr_omega)
    have hrow_eq : (r₀ + (di + 1)) * (2 * Q - 1) = (r₀ + di) * (2 * Q - 1) + (2 * Q - 1) := by ring
    have hrb_ge : (r₀ + di) * (2 * Q - 1) ≤ (r₀ + di) * (2 * Q - 1) + j₀ := by wr_omega
    have hrb_hi : (r₀ + di) * (2 * Q - 1) + j₀ + (2 * h' - 1) ≤ (r₀ + (di + 1)) * (2 * Q - 1) := by wr_omega
    have h2Q : Q + Q - 1 = 2 * Q - 1 := by wr_omega
    have h2h : h' + h' = 2 * h' := by wr_omega
    have hmul_eq : (r₀ + di) * (Q + Q - 1) = (r₀ + di) * (2 * Q - 1) := by rw [h2Q]
    have hst_row_le : start fh ((r₀ + di) * (2 * Q - 1)) ≤ start fh ((r₀ + (di + 1)) * (2 * Q - 1)) :=
      start_mono fh (by wr_omega)
    have hst_next_le : start fh ((r₀ + (di + 1)) * (2 * Q - 1)) ≤ start fh K :=
      start_mono fh hrow_le
    sep_step -- rb := (r0 + di) * wRow + j0
    rw [hmul_eq] at hrb; subst hrb
    sep_step -- if di == 0
    · have hs_idx : (r₀ + di) * (2 * Q - 1) + j₀ ≤ K := by wr_omega
      have ht_idx : (r₀ + di) * (2 * Q - 1) + j₀ + (2 * h' - 2) ≤ K := by wr_omega
      have hst_lo : start fh ((r₀ + di) * (2 * Q - 1)) ≤
          start fh ((r₀ + di) * (2 * Q - 1) + j₀) := start_mono fh (by wr_omega)
      have hst_hi : start fh ((r₀ + di) * (2 * Q - 1) + j₀) ≤
          start fh ((r₀ + di) * (2 * Q - 1) + j₀ + (2 * h' - 2)) := start_mono fh (by wr_omega)
      have hst_end : start fh ((r₀ + di) * (2 * Q - 1) + j₀ + (2 * h' - 2)) ≤
          start fh ((r₀ + (di + 1)) * (2 * Q - 1)) := start_mono fh (by wr_omega)
      sep_step -- s := mem[oh + rb]
      rw [offsets_getElem_of_eq fh (by wr_omega) hs_idx] at hs; subst hs
      sep_step -- t := mem[oh + rb + h2 - 2]
      rw [offsets_getElem_of_eq fh (by wr_omega) ht_idx] at ht; subst ht
      have hlt_S : ∀ t < start fh ((r₀ + di) * (2 * Q - 1) + j₀ + (2 * h' - 2)) -
            start fh ((r₀ + di) * (2 * Q - 1) + j₀),
          (targets K fh).getD (start fh ((r₀ + di) * (2 * Q - 1) + j₀) + t) 0 <
            (subHorizSubPrefix K fh Q h' r₀ j₀ M_sub di).length := by
        intro t ht'; rw [hSlen]; exact targets_getD_lt_of_forall hflt (by wr_omega) ht_idx ht'
      have hlt_P : ∀ t < start fh ((r₀ + di) * (2 * Q - 1) + j₀ + (2 * h' - 2)) -
            start fh ((r₀ + di) * (2 * Q - 1) + j₀),
          (targets K fh).getD (start fh ((r₀ + di) * (2 * Q - 1) + j₀) + t) 0 <
            (subHorizPerPrefix K fh Q h' r₀ j₀ M_per di).length := by
        intro t ht'; rw [hPlen, ← hlenEq]; exact targets_getD_lt_of_forall hflt (by wr_omega) ht_idx ht'
      have hSnext : markSlicePrefix (targets K fh) (subHorizSubPrefix K fh Q h' r₀ j₀ M_sub di)
            (start fh ((r₀ + di) * (2 * Q - 1) + j₀))
            (start fh ((r₀ + di) * (2 * Q - 1) + j₀ + (2 * h' - 2)) -
              start fh ((r₀ + di) * (2 * Q - 1) + j₀)) =
          subHorizSubPrefix K fh Q h' r₀ j₀ M_sub (di + 1) := by
        simp only [subHorizSubPrefix, subHorizRange, hcond, ↓reduceIte, Nat.add_zero]
      have hPnext : markSlicePrefix (targets K fh) (subHorizPerPrefix K fh Q h' r₀ j₀ M_per di)
            (start fh ((r₀ + di) * (2 * Q - 1) + j₀))
            (start fh ((r₀ + di) * (2 * Q - 1) + j₀ + (2 * h' - 2)) -
              start fh ((r₀ + di) * (2 * Q - 1) + j₀)) =
          subHorizPerPrefix K fh Q h' r₀ j₀ M_per (di + 1) := by
        simp only [subHorizPerPrefix, hcond, ↓reduceIte]
      sep_step from (targets K fh, subHorizSubPrefix K fh Q h' r₀ j₀ M_sub di,
          start fh ((r₀ + di) * (2 * Q - 1) + j₀),
          start fh ((r₀ + di) * (2 * Q - 1) + j₀ + (2 * h' - 2)) -
            start fh ((r₀ + di) * (2 * Q - 1) + j₀))
      sep_step from (targets K fh, subHorizPerPrefix K fh Q h' r₀ j₀ M_per di,
          start fh ((r₀ + di) * (2 * Q - 1) + j₀),
          start fh ((r₀ + di) * (2 * Q - 1) + j₀ + (2 * h' - 2)) -
            start fh ((r₀ + di) * (2 * Q - 1) + j₀))
    · sep_step -- if di == hm1
      · have hs_idx : (r₀ + di) * (2 * Q - 1) + j₀ + h' % 2 ≤ K := by wr_omega
        have ht_idx : (r₀ + di) * (2 * Q - 1) + j₀ + (2 * h' - 2) + h' % 2 ≤ K := by wr_omega
        have hst_lo : start fh ((r₀ + di) * (2 * Q - 1)) ≤
            start fh ((r₀ + di) * (2 * Q - 1) + j₀ + h' % 2) := start_mono fh (by wr_omega)
        have hst_hi : start fh ((r₀ + di) * (2 * Q - 1) + j₀ + h' % 2) ≤
            start fh ((r₀ + di) * (2 * Q - 1) + j₀ + (2 * h' - 2) + h' % 2) := start_mono fh (by wr_omega)
        have hst_end : start fh ((r₀ + di) * (2 * Q - 1) + j₀ + (2 * h' - 2) + h' % 2) ≤
            start fh ((r₀ + (di + 1)) * (2 * Q - 1)) := start_mono fh (by wr_omega)
        sep_step -- s := mem[oh + rb + odd]
        rw [offsets_getElem_of_eq fh (by wr_omega) hs_idx] at hs; subst hs
        sep_step -- t := mem[oh + rb + h2 - 2 + odd]
        rw [offsets_getElem_of_eq fh (by wr_omega) ht_idx] at ht; subst ht
        have hlt_S : ∀ t < start fh ((r₀ + di) * (2 * Q - 1) + j₀ + (2 * h' - 2) + h' % 2) -
              start fh ((r₀ + di) * (2 * Q - 1) + j₀ + h' % 2),
            (targets K fh).getD (start fh ((r₀ + di) * (2 * Q - 1) + j₀ + h' % 2) + t) 0 <
              (subHorizSubPrefix K fh Q h' r₀ j₀ M_sub di).length := by
          intro t ht'; rw [hSlen]; exact targets_getD_lt_of_forall hflt (by wr_omega) ht_idx ht'
        have hlt_P : ∀ t < start fh ((r₀ + di) * (2 * Q - 1) + j₀ + (2 * h' - 2) + h' % 2) -
              start fh ((r₀ + di) * (2 * Q - 1) + j₀ + h' % 2),
            (targets K fh).getD (start fh ((r₀ + di) * (2 * Q - 1) + j₀ + h' % 2) + t) 0 <
              (subHorizPerPrefix K fh Q h' r₀ j₀ M_per di).length := by
          intro t ht'; rw [hPlen, ← hlenEq]; exact targets_getD_lt_of_forall hflt (by wr_omega) ht_idx ht'
        have hne0 : h' - 1 ≠ 0 := by wr_omega
        have hSnext : markSlicePrefix (targets K fh) (subHorizSubPrefix K fh Q h' r₀ j₀ M_sub di)
              (start fh ((r₀ + di) * (2 * Q - 1) + j₀ + h' % 2))
              (start fh ((r₀ + di) * (2 * Q - 1) + j₀ + (2 * h' - 2) + h' % 2) -
                start fh ((r₀ + di) * (2 * Q - 1) + j₀ + h' % 2)) =
            subHorizSubPrefix K fh Q h' r₀ j₀ M_sub (di + 1) := by
          simp only [subHorizSubPrefix, subHorizRange, hcond_1, hne0, ↓reduceIte, Nat.add_assoc]
        have hPnext : markSlicePrefix (targets K fh) (subHorizPerPrefix K fh Q h' r₀ j₀ M_per di)
              (start fh ((r₀ + di) * (2 * Q - 1) + j₀ + h' % 2))
              (start fh ((r₀ + di) * (2 * Q - 1) + j₀ + (2 * h' - 2) + h' % 2) -
                start fh ((r₀ + di) * (2 * Q - 1) + j₀ + h' % 2)) =
            subHorizPerPrefix K fh Q h' r₀ j₀ M_per (di + 1) := by
          simp only [subHorizPerPrefix, hcond_1, hne0, ↓reduceIte]
        sep_step from (targets K fh, subHorizSubPrefix K fh Q h' r₀ j₀ M_sub di,
            start fh ((r₀ + di) * (2 * Q - 1) + j₀ + h' % 2),
            start fh ((r₀ + di) * (2 * Q - 1) + j₀ + (2 * h' - 2) + h' % 2) -
              start fh ((r₀ + di) * (2 * Q - 1) + j₀ + h' % 2))
        sep_step from (targets K fh, subHorizPerPrefix K fh Q h' r₀ j₀ M_per di,
            start fh ((r₀ + di) * (2 * Q - 1) + j₀ + h' % 2),
            start fh ((r₀ + di) * (2 * Q - 1) + j₀ + (2 * h' - 2) + h' % 2) -
              start fh ((r₀ + di) * (2 * Q - 1) + j₀ + h' % 2))
      · have hs_idx : (r₀ + di) * (2 * Q - 1) + j₀ ≤ K := by wr_omega
        have ht_idx : (r₀ + di) * (2 * Q - 1) + j₀ + (2 * h' - 1) ≤ K := by wr_omega
        have ht2_idx : (r₀ + di) * (2 * Q - 1) + j₀ + 1 ≤ K := by wr_omega
        have hs2_idx : (r₀ + di) * (2 * Q - 1) + j₀ + (2 * h' - 2) ≤ K := by wr_omega
        have hst0 : start fh ((r₀ + di) * (2 * Q - 1)) ≤
            start fh ((r₀ + di) * (2 * Q - 1) + j₀) := start_mono fh (by wr_omega)
        have hst1 : start fh ((r₀ + di) * (2 * Q - 1) + j₀) ≤
            start fh ((r₀ + di) * (2 * Q - 1) + j₀ + 1) := start_mono fh (by wr_omega)
        have hst2 : start fh ((r₀ + di) * (2 * Q - 1) + j₀ + 1) ≤
            start fh ((r₀ + di) * (2 * Q - 1) + j₀ + (2 * h' - 2)) := start_mono fh (by wr_omega)
        have hst3 : start fh ((r₀ + di) * (2 * Q - 1) + j₀ + (2 * h' - 2)) ≤
            start fh ((r₀ + di) * (2 * Q - 1) + j₀ + (2 * h' - 1)) := start_mono fh (by wr_omega)
        have hst4 : start fh ((r₀ + di) * (2 * Q - 1) + j₀ + (2 * h' - 1)) ≤
            start fh ((r₀ + (di + 1)) * (2 * Q - 1)) := start_mono fh (by wr_omega)
        sep_step -- s := mem[oh + rb]
        rw [offsets_getElem_of_eq fh (by wr_omega) hs_idx] at hs; subst hs
        sep_step -- t := mem[oh + rb + h2 - 1]
        rw [offsets_getElem_of_eq fh (by wr_omega) ht_idx] at ht; subst ht
        have hlt_S : ∀ t < start fh ((r₀ + di) * (2 * Q - 1) + j₀ + (2 * h' - 1)) -
              start fh ((r₀ + di) * (2 * Q - 1) + j₀),
            (targets K fh).getD (start fh ((r₀ + di) * (2 * Q - 1) + j₀) + t) 0 <
              (subHorizSubPrefix K fh Q h' r₀ j₀ M_sub di).length := by
          intro t ht'; rw [hSlen]; exact targets_getD_lt_of_forall hflt (by wr_omega) ht_idx ht'
        sep_step from (targets K fh, subHorizSubPrefix K fh Q h' r₀ j₀ M_sub di,
            start fh ((r₀ + di) * (2 * Q - 1) + j₀),
            start fh ((r₀ + di) * (2 * Q - 1) + j₀ + (2 * h' - 1)) -
              start fh ((r₀ + di) * (2 * Q - 1) + j₀))
        sep_step -- t2 := mem[oh + rb + 1]
        rw [offsets_getElem_of_eq fh (by wr_omega) ht2_idx] at ht2; subst ht2
        have hlt_P1 : ∀ t < start fh ((r₀ + di) * (2 * Q - 1) + j₀ + 1) -
              start fh ((r₀ + di) * (2 * Q - 1) + j₀),
            (targets K fh).getD (start fh ((r₀ + di) * (2 * Q - 1) + j₀) + t) 0 <
              (subHorizPerPrefix K fh Q h' r₀ j₀ M_per di).length := by
          intro t ht'; rw [hPlen, ← hlenEq]; exact targets_getD_lt_of_forall hflt (by wr_omega) ht2_idx ht'
        sep_step from (targets K fh, subHorizPerPrefix K fh Q h' r₀ j₀ M_per di,
            start fh ((r₀ + di) * (2 * Q - 1) + j₀),
            start fh ((r₀ + di) * (2 * Q - 1) + j₀ + 1) -
              start fh ((r₀ + di) * (2 * Q - 1) + j₀))
        sep_step -- s2 := mem[oh + rb + h2 - 2]
        rw [offsets_getElem_of_eq fh (by wr_omega) hs2_idx] at hs2; subst hs2
        have hlt_P2 : ∀ t < start fh ((r₀ + di) * (2 * Q - 1) + j₀ + (2 * h' - 1)) -
              start fh ((r₀ + di) * (2 * Q - 1) + j₀ + (2 * h' - 2)),
            (targets K fh).getD (start fh ((r₀ + di) * (2 * Q - 1) + j₀ + (2 * h' - 2)) + t) 0 <
              (markSlicePrefix (targets K fh) (subHorizPerPrefix K fh Q h' r₀ j₀ M_per di)
                (start fh ((r₀ + di) * (2 * Q - 1) + j₀))
                (start fh ((r₀ + di) * (2 * Q - 1) + j₀ + 1) -
                  start fh ((r₀ + di) * (2 * Q - 1) + j₀))).length := by
          intro t ht'; rw [length_markSlicePrefix, hPlen, ← hlenEq]
          exact targets_getD_lt_of_forall hflt (by wr_omega) ht_idx ht'
        have hmP1_fit : mPer + (markSlicePrefix (targets K fh) (subHorizPerPrefix K fh Q h' r₀ j₀ M_per di)
              (start fh ((r₀ + di) * (2 * Q - 1) + j₀))
              (start fh ((r₀ + di) * (2 * Q - 1) + j₀ + 1) -
                start fh ((r₀ + di) * (2 * Q - 1) + j₀))).length < 2 ^ w := by
          rw [length_markSlicePrefix, hPlen]; exact hmP
        have hSnext : markSlicePrefix (targets K fh) (subHorizSubPrefix K fh Q h' r₀ j₀ M_sub di)
              (start fh ((r₀ + di) * (2 * Q - 1) + j₀))
              (start fh ((r₀ + di) * (2 * Q - 1) + j₀ + (2 * h' - 1)) -
                start fh ((r₀ + di) * (2 * Q - 1) + j₀)) =
            subHorizSubPrefix K fh Q h' r₀ j₀ M_sub (di + 1) := by
          simp only [subHorizSubPrefix, subHorizRange, hcond, hcond_1, ↓reduceIte, Nat.add_zero]
        have hPnext : markSlicePrefix (targets K fh)
              (markSlicePrefix (targets K fh) (subHorizPerPrefix K fh Q h' r₀ j₀ M_per di)
                (start fh ((r₀ + di) * (2 * Q - 1) + j₀))
                (start fh ((r₀ + di) * (2 * Q - 1) + j₀ + 1) -
                  start fh ((r₀ + di) * (2 * Q - 1) + j₀)))
              (start fh ((r₀ + di) * (2 * Q - 1) + j₀ + (2 * h' - 2)))
              (start fh ((r₀ + di) * (2 * Q - 1) + j₀ + (2 * h' - 1)) -
                start fh ((r₀ + di) * (2 * Q - 1) + j₀ + (2 * h' - 2))) =
            subHorizPerPrefix K fh Q h' r₀ j₀ M_per (di + 1) := by
          simp only [subHorizPerPrefix, hcond, hcond_1, ↓reduceIte]
        sep_step from (targets K fh,
            markSlicePrefix (targets K fh) (subHorizPerPrefix K fh Q h' r₀ j₀ M_per di)
              (start fh ((r₀ + di) * (2 * Q - 1) + j₀))
              (start fh ((r₀ + di) * (2 * Q - 1) + j₀ + 1) -
                start fh ((r₀ + di) * (2 * Q - 1) + j₀)),
            start fh ((r₀ + di) * (2 * Q - 1) + j₀ + (2 * h' - 2)),
            start fh ((r₀ + di) * (2 * Q - 1) + j₀ + (2 * h' - 1)) -
              start fh ((r₀ + di) * (2 * Q - 1) + j₀ + (2 * h' - 2)))
  · have hst_fin : start fh ((r₀ + h') * (2 * Q - 1)) ≤ start fh K :=
      start_mono fh (Nat.mul_le_mul_right _ hr)
    sep_apply (adj_eq oh vh K fh)
    sep_run

/-- Mark vertical subwall and perimeter slices row by row via `markSlice`. -/
wram_def markSubwallVert (fMark : ℕ) (q, hp, r0, j0, ov, vv, mSub, mPer) {
  wRow := q + q
  h2 := hp + hp
  hm1 := hp - 1
  rb := 0
  s := 0
  t := 0
  s2 := 0
  t2 := 0
  u := 0
  for di in 0 .. hm1 {
    rb := (r0 + di) * wRow + j0
    s := mem[ov + rb]
    t := mem[ov + rb + h2]
    u := fMark(vv, s, t - s, mSub)
    t2 := mem[ov + rb + 2]
    u := fMark(vv, s, t2 - s, mPer)
    s2 := mem[ov + rb + h2 - 2]
    u := fMark(vv, s2, t - s2, mPer)
  }
  return 0
}

def markSubwallVertSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × ℕ × (ℕ → List ℕ) × List ℕ × List ℕ) where
  pre := fun (Q, h', r₀, j₀, f, M_sub, M_per) args =>
    ⨆ (ov : ℕ) (vv : ℕ) (mSub : ℕ) (mPer : ℕ),
      ⌜args = [Q, h', r₀, j₀, ov, vv, mSub, mPer] ∧
        2 ≤ h' ∧ r₀ + h' ≤ Q ∧ j₀ + 2 * h' ≤ 2 * Q ∧
        M_sub.length = M_per.length ∧
        (∀ e < (Q - 1) * (2 * Q), ∀ x ∈ f e, x < M_sub.length) ∧
        ov + (Q - 1) * (2 * Q) + 1 < 2 ^ w ∧
        vv + start f ((Q - 1) * (2 * Q)) < 2 ^ w ∧
        mSub + M_sub.length < 2 ^ w ∧
        mPer + M_per.length < 2 ^ w ∧
        2 < 2 ^ w⌝ *
      Assn.adj ov vv ((Q - 1) * (2 * Q)) f *
      Assn.list mSub M_sub * Assn.list mPer M_per
  post := fun (Q, h', r₀, j₀, f, M_sub, M_per) args ret =>
    ⨆ (ov : ℕ) (vv : ℕ) (mSub : ℕ) (mPer : ℕ),
      ⌜args = [Q, h', r₀, j₀, ov, vv, mSub, mPer] ∧ ret = 0⌝ *
      Assn.adj ov vv ((Q - 1) * (2 * Q)) f *
      Assn.list mSub (subVertSubPrefix ((Q - 1) * (2 * Q)) f Q h' r₀ j₀ M_sub (h' - 1)) *
      Assn.list mPer (subVertPerPrefix ((Q - 1) * (2 * Q)) f Q h' r₀ j₀ M_per (h' - 1))

theorem markSubwallVert_meets {w : ℕ} {p : Program} {f fMark : ℕ}
    (hproc : p.procs[f]? = some (markSubwallVert fMark))
    (hMark : Meets w p fMark ((markSliceSpec w).withCost fun (_, _, _, len) _ => 50 * len + 30)) :
    Meets w p f ((markSubwallVertSpec w).withCost fun (Q, h', _, _, fv, _, _) _ =>
      150 * start fv ((Q - 1) * (2 * Q)) + 300 * h' + 120) := by
  sep_enter ⟨Q, h', r₀, j₀, fv, M_sub, M_per⟩ with hh' hr hj hlenEq hflt hov hvv hmS hmP hw2
  wr_set K := (Q - 1) * (2 * Q)
  have hQ2 : 2 ≤ Q := by wr_omega
  have h2Q_le : 2 * Q ≤ K := by
    change 2 * Q ≤ (Q - 1) * (2 * Q)
    have h1 : 1 * (2 * Q) ≤ (Q - 1) * (2 * Q) := Nat.mul_le_mul_right _ (by wr_omega)
    wr_omega
  have h2Q_lt : Q + Q < 2 ^ w := by wr_omega
  have hlenT : (targets K fv).length = start fv K := length_targets K fv
  have hlenO : (offsets K fv).length = K + 1 := length_offsets K fv
  sep_apply (adj_eq ov vv K fv).symm
  sep_run
  sep_for (fun di (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[Q, h', r₀, j₀, ov, vv, mSub, mPer,
      Q + Q, h' + h', h' - 1,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2, di],
      di ≤ h' - 1,
      150 * (start fv K - start fv ((r₀ + di) * (2 * Q))) + 270 * (h' - 1 - di) + 25,
      [Assn.list ov (offsets K fv), Assn.list vv (targets K fv),
       Assn.list mSub (subVertSubPrefix K fv Q h' r₀ j₀ M_sub di),
       Assn.list mPer (subVertPerPrefix K fv Q h' r₀ j₀ M_per di)]⟩) with st
  · have hSlen := length_subVertSubPrefix K fv Q h' r₀ j₀ M_sub di
    have hPlen := length_subVertPerPrefix K fv Q h' r₀ j₀ M_per di
    have hrow_le : (r₀ + (di + 1)) * (2 * Q) ≤ K := Nat.mul_le_mul_right _ (by wr_omega)
    have hrow_eq : (r₀ + (di + 1)) * (2 * Q) = (r₀ + di) * (2 * Q) + 2 * Q := by ring
    have h2Q : Q + Q = 2 * Q := by wr_omega
    have h2h : h' + h' = 2 * h' := by wr_omega
    have hmul_eq : (r₀ + di) * (Q + Q) = (r₀ + di) * (2 * Q) := by rw [h2Q]
    have hs_idx : (r₀ + di) * (2 * Q) + j₀ ≤ K := by wr_omega
    have ht_idx : (r₀ + di) * (2 * Q) + j₀ + 2 * h' ≤ K := by wr_omega
    have ht2_idx : (r₀ + di) * (2 * Q) + j₀ + 2 ≤ K := by wr_omega
    have hs2_idx : (r₀ + di) * (2 * Q) + j₀ + (2 * h' - 2) ≤ K := by wr_omega
    have hst0 : start fv ((r₀ + di) * (2 * Q)) ≤
        start fv ((r₀ + di) * (2 * Q) + j₀) := start_mono fv (by wr_omega)
    have hst1 : start fv ((r₀ + di) * (2 * Q) + j₀) ≤
        start fv ((r₀ + di) * (2 * Q) + j₀ + 2) := start_mono fv (by wr_omega)
    have hst2 : start fv ((r₀ + di) * (2 * Q) + j₀ + 2) ≤
        start fv ((r₀ + di) * (2 * Q) + j₀ + (2 * h' - 2)) := start_mono fv (by wr_omega)
    have hst3 : start fv ((r₀ + di) * (2 * Q) + j₀ + (2 * h' - 2)) ≤
        start fv ((r₀ + di) * (2 * Q) + j₀ + 2 * h') := start_mono fv (by wr_omega)
    have hst4 : start fv ((r₀ + di) * (2 * Q) + j₀ + 2 * h') ≤
        start fv ((r₀ + (di + 1)) * (2 * Q)) := start_mono fv (by wr_omega)
    have hst_next_le : start fv ((r₀ + (di + 1)) * (2 * Q)) ≤ start fv K := start_mono fv hrow_le
    sep_step -- rb := (r0 + di) * wRow + j0
    rw [hmul_eq] at hrb; subst hrb
    sep_step -- s := mem[ov + rb]
    rw [offsets_getElem_of_eq fv (by wr_omega) hs_idx] at hs; subst hs
    sep_step -- t := mem[ov + rb + h2]
    rw [offsets_getElem_of_eq fv (by wr_omega) ht_idx] at ht; subst ht
    have hlt_S : ∀ t < start fv ((r₀ + di) * (2 * Q) + j₀ + 2 * h') -
          start fv ((r₀ + di) * (2 * Q) + j₀),
        (targets K fv).getD (start fv ((r₀ + di) * (2 * Q) + j₀) + t) 0 <
          (subVertSubPrefix K fv Q h' r₀ j₀ M_sub di).length := by
      intro t ht'; rw [hSlen]; exact targets_getD_lt_of_forall hflt (by wr_omega) ht_idx ht'
    sep_step from (targets K fv, subVertSubPrefix K fv Q h' r₀ j₀ M_sub di,
        start fv ((r₀ + di) * (2 * Q) + j₀),
        start fv ((r₀ + di) * (2 * Q) + j₀ + 2 * h') -
          start fv ((r₀ + di) * (2 * Q) + j₀))
    sep_step -- t2 := mem[ov + rb + 2]
    rw [offsets_getElem_of_eq fv (by wr_omega) ht2_idx] at ht2; subst ht2
    have hlt_P1 : ∀ t < start fv ((r₀ + di) * (2 * Q) + j₀ + 2) -
          start fv ((r₀ + di) * (2 * Q) + j₀),
        (targets K fv).getD (start fv ((r₀ + di) * (2 * Q) + j₀) + t) 0 <
          (subVertPerPrefix K fv Q h' r₀ j₀ M_per di).length := by
      intro t ht'; rw [hPlen, ← hlenEq]; exact targets_getD_lt_of_forall hflt (by wr_omega) ht2_idx ht'
    sep_step from (targets K fv, subVertPerPrefix K fv Q h' r₀ j₀ M_per di,
        start fv ((r₀ + di) * (2 * Q) + j₀),
        start fv ((r₀ + di) * (2 * Q) + j₀ + 2) -
          start fv ((r₀ + di) * (2 * Q) + j₀))
    sep_step -- s2 := mem[ov + rb + h2 - 2]
    rw [offsets_getElem_of_eq fv (by wr_omega) hs2_idx] at hs2; subst hs2
    have hlt_P2 : ∀ t < start fv ((r₀ + di) * (2 * Q) + j₀ + 2 * h') -
          start fv ((r₀ + di) * (2 * Q) + j₀ + (2 * h' - 2)),
        (targets K fv).getD (start fv ((r₀ + di) * (2 * Q) + j₀ + (2 * h' - 2)) + t) 0 <
          (markSlicePrefix (targets K fv) (subVertPerPrefix K fv Q h' r₀ j₀ M_per di)
            (start fv ((r₀ + di) * (2 * Q) + j₀))
            (start fv ((r₀ + di) * (2 * Q) + j₀ + 2) -
              start fv ((r₀ + di) * (2 * Q) + j₀))).length := by
      intro t ht'; rw [length_markSlicePrefix, hPlen, ← hlenEq]
      exact targets_getD_lt_of_forall hflt (by wr_omega) ht_idx ht'
    have hmP1_fit : mPer + (markSlicePrefix (targets K fv) (subVertPerPrefix K fv Q h' r₀ j₀ M_per di)
          (start fv ((r₀ + di) * (2 * Q) + j₀))
          (start fv ((r₀ + di) * (2 * Q) + j₀ + 2) -
            start fv ((r₀ + di) * (2 * Q) + j₀))).length < 2 ^ w := by
      rw [length_markSlicePrefix, hPlen]; exact hmP
    have hSnext : markSlicePrefix (targets K fv) (subVertSubPrefix K fv Q h' r₀ j₀ M_sub di)
          (start fv ((r₀ + di) * (2 * Q) + j₀))
          (start fv ((r₀ + di) * (2 * Q) + j₀ + 2 * h') -
            start fv ((r₀ + di) * (2 * Q) + j₀)) =
        subVertSubPrefix K fv Q h' r₀ j₀ M_sub (di + 1) := by
      simp only [subVertSubPrefix]
    have hPnext : markSlicePrefix (targets K fv)
          (markSlicePrefix (targets K fv) (subVertPerPrefix K fv Q h' r₀ j₀ M_per di)
            (start fv ((r₀ + di) * (2 * Q) + j₀))
            (start fv ((r₀ + di) * (2 * Q) + j₀ + 2) -
              start fv ((r₀ + di) * (2 * Q) + j₀)))
          (start fv ((r₀ + di) * (2 * Q) + j₀ + (2 * h' - 2)))
          (start fv ((r₀ + di) * (2 * Q) + j₀ + 2 * h') -
            start fv ((r₀ + di) * (2 * Q) + j₀ + (2 * h' - 2))) =
        subVertPerPrefix K fv Q h' r₀ j₀ M_per (di + 1) := by
      simp only [subVertPerPrefix]
    sep_step from (targets K fv,
        markSlicePrefix (targets K fv) (subVertPerPrefix K fv Q h' r₀ j₀ M_per di)
          (start fv ((r₀ + di) * (2 * Q) + j₀))
          (start fv ((r₀ + di) * (2 * Q) + j₀ + 2) -
            start fv ((r₀ + di) * (2 * Q) + j₀)),
        start fv ((r₀ + di) * (2 * Q) + j₀ + (2 * h' - 2)),
        start fv ((r₀ + di) * (2 * Q) + j₀ + 2 * h') -
          start fv ((r₀ + di) * (2 * Q) + j₀ + (2 * h' - 2)))
  · have hst_fin : start fv ((r₀ + (h' - 1)) * (2 * Q)) ≤ start fv K :=
      start_mono fv (Nat.mul_le_mul_right _ (by wr_omega))
    sep_apply (adj_eq ov vv K fv)
    sep_run

end MinorDecomp.Wall
