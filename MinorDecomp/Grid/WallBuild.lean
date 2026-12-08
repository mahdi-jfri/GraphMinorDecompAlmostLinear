module

public import MinorDecomp.Grid.WallFlat
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Constructing walls from subdivisions and extracting proper subwalls

This file provides two general wall constructors on top of `MinorDecomp/Grid/WallFlat.lean`:

* `Wall.ofSubdivision`: builds a `Wall G h r` (`2 ≤ h, 2 ≤ r`) from any
  `Subdivision (elemWallAdj h r) (elemWallVerts h r) G`, constructing its canonical
  `outerBoundary : Cycle` by lifting the elementary perimeter cycle `R_0 → C_{r-1} → R_{h-1}⁻¹ → C_0⁻¹`.
* `Wall.properSubwall`: extracts a proper `h' × r'` subwall `W'` of `W : Wall G h r` at any
  parity-preserving coordinate shift `(r₀, j₀)` with `r₀ % 2 = j₀ % 2`, `r₀ + h' ≤ h`,
  `j₀ + 2 * r' ≤ 2 * r`, `2 ≤ h'`, `2 ≤ r'`, together with `Wall.properSubwall_isProperSubwall`
  and `Wall.properSubwall_isStrictlyInterior` (when `1 ≤ r₀`, `2 ≤ j₀`, `r₀ + h' + 1 ≤ h`,
  `j₀ + 2 * r' + 2 ≤ 2 * r`).
-/

namespace MinorDecomp

/-! ## Elementary outer boundary cycle -/

/-- The vertices of the canonical outer boundary cycle of the elementary `h × r`-wall
(`2 ≤ h, 2 ≤ r`), listed in clockwise cyclic order: top row `R_0` left-to-right, right column
`C_{r-1}` top-to-bottom (interior), bottom row `R_{h-1}` right-to-left, and left column `C_0`
bottom-to-top (interior). -/
private def elemWallOuterCycleVerts (h r : ℕ) : List ℕ :=
  elemWallRow h r 0 ++
  (elemWallCol h r (r - 1)).tail.dropLast ++
  (elemWallRow h r (h - 1)).reverse ++
  (elemWallCol h r 0).reverse.tail.dropLast

private lemma elemWallRow_ne_nil {h r i : ℕ} (_hh : 2 ≤ h) (hr : 2 ≤ r) (_hi : i < h) :
    elemWallRow h r i ≠ [] := by
  intro hnil
  have hmem : gridVertex (2 * r) i 1 ∈ elemWallRow h r i := by
    simp only [elemWallRow, List.mem_map, List.mem_filter, List.mem_range, Bool.not_eq_true']
    refine ⟨1, ⟨by omega, ?_⟩, rfl⟩
    rw [isElemWallCorner_eq_false_iff]; split_ifs <;> refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> omega
  rw [hnil] at hmem; cases hmem

private lemma mem_elemWallRow_iff' {h r i v : ℕ} :
    v ∈ elemWallRow h r i ↔ ∃ j < 2 * r, isElemWallCorner h r i j = false ∧ v = gridVertex (2 * r) i j := by
  simp only [elemWallRow, List.mem_map, List.mem_filter, List.mem_range, Bool.not_eq_true']
  constructor
  · rintro ⟨j, ⟨hj, hc⟩, rfl⟩; exact ⟨j, hj, hc, rfl⟩
  · rintro ⟨j, hj, hc, rfl⟩; exact ⟨j, ⟨hj, hc⟩, rfl⟩

private lemma elemWallRow_nodup (h r i : ℕ) : (elemWallRow h r i).Nodup := by
  unfold elemWallRow
  exact (List.nodup_range.filter _).map fun j₁ j₂ h => by
    unfold gridVertex at h; omega

private lemma eq_of_pairwise_lt_mem_iff :
    ∀ {l₁ l₂ : List ℕ}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => by have := (h b).mpr (List.mem_cons_self ..); cases this
  | a :: _, [], _, _, h => by have := (h a).mp (List.mem_cons_self ..); cases this
  | a :: as, b :: bs, h1, h2, h => by
    rw [List.pairwise_cons] at h1 h2
    have hab : a = b := by
      have ha : a ∈ b :: bs := (h a).mp (List.mem_cons_self ..)
      have hb : b ∈ a :: as := (h b).mpr (List.mem_cons_self ..)
      rcases List.mem_cons.mp ha with rfl | ha'
      · rfl
      · rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · have := h1.1 b hb'; have := h2.1 a ha'; omega
    subst hab
    congr 1
    apply eq_of_pairwise_lt_mem_iff h1.2 h2.2
    intro x
    constructor
    · intro hx
      have hne : x ≠ a := fun heq => by subst heq; exact Nat.lt_irrefl _ (h1.1 _ hx)
      rcases List.mem_cons.mp ((h x).mp (List.mem_cons_of_mem _ hx)) with rfl | h'
      · exact (hne rfl).elim
      · exact h'
    · intro hx
      have hne : x ≠ a := fun heq => by subst heq; exact Nat.lt_irrefl _ (h2.1 _ hx)
      rcases List.mem_cons.mp ((h x).mpr (List.mem_cons_of_mem _ hx)) with rfl | h'
      · exact (hne rfl).elim
      · exact h'

private lemma elemWallRow_adj {h r i : ℕ} (hh : 2 ≤ h) (hi : i < h) (hr : 2 ≤ r) :
    ∀ k (hk : k + 1 < (elemWallRow h r i).length),
      (elemWallAdj h r).Adj ((elemWallRow h r i)[k]'(by omega)) ((elemWallRow h r i)[k + 1]'hk) := by
  have hjs : ∀ (lo hi_j : ℕ), hi_j ≤ 2 * r →
      (∀ j, lo ≤ j → j < hi_j → isElemWallCorner h r i j = false) →
      ∀ (L : List ℕ), L = ((List.range' lo (hi_j - lo)).map fun j => gridVertex (2 * r) i j) →
      ∀ k (hk : k + 1 < L.length), (elemWallAdj h r).Adj (L[k]'(by omega)) (L[k + 1]'hk) := by
    intro lo hi_j hle hnc L hL k hk
    subst hL
    have hlen : ((List.range' lo (hi_j - lo)).map fun j => gridVertex (2 * r) i j).length = hi_j - lo := by simp
    simp only [List.getElem_map, List.getElem_range', one_mul]
    refine ⟨i, lo + k, i, lo + (k + 1), rfl, rfl, hi, by omega, hi, by omega,
      hnc (lo + k) (by omega) (by omega), hnc (lo + (k + 1)) (by omega) (by omega),
      Or.inl ⟨rfl, Or.inl (by omega)⟩⟩
  have hfilt_eq : ∀ (a b : ℕ), b ≤ 2 * r → a ≤ b →
      ((List.range (2 * r)).filter fun j => !isElemWallCorner h r i j) = List.range' a (b - a) →
      (∀ j, a ≤ j → j < b → isElemWallCorner h r i j = false) := by
    intro a b _ hab heq j h1 h2
    have hmem : j ∈ List.range' a (b - a) := List.mem_range'_1.mpr ⟨h1, by omega⟩
    rw [← heq, List.mem_filter, Bool.not_eq_true'] at hmem
    exact hmem.2
  have hrange_eq : ∀ (p : ℕ → Bool) (a b : ℕ), a ≤ b → b ≤ 2 * r →
      (∀ j < 2 * r, p j = true ↔ a ≤ j ∧ j < b) →
      (List.range (2 * r)).filter p = List.range' a (b - a) := by
    intro p a b hab hle hp
    have hsorted1 : ((List.range (2 * r)).filter p).Pairwise (· < ·) :=
      List.pairwise_lt_range.filter _
    have hsorted2 : (List.range' a (b - a)).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro x y _ hy hxy; simp only [List.getElem_range', one_mul]; omega
    apply eq_of_pairwise_lt_mem_iff hsorted1 hsorted2
    intro j
    rw [List.mem_filter, List.mem_range, List.mem_range'_1]
    constructor
    · rintro ⟨hj, hpj⟩; have := (hp j hj).mp hpj; omega
    · rintro ⟨h1, h2⟩; exact ⟨by omega, (hp j (by omega)).mpr ⟨h1, by omega⟩⟩
  by_cases hi0 : i = 0
  · subst hi0
    have heq := hrange_eq (fun j => !isElemWallCorner h r 0 j) 0 (2 * r - 1) (by omega) (by omega) (fun j hj => by
      simp only [Bool.not_eq_true', isElemWallCorner, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        beq_eq_false_iff_ne]
      split_ifs <;> omega)
    exact hjs 0 (2 * r - 1) (by omega) (hfilt_eq 0 (2 * r - 1) (by omega) (by omega) heq)
      (elemWallRow h r 0) (by unfold elemWallRow; rw [heq])
  · by_cases hil : i = h - 1
    · subst hil
      by_cases hpar : h % 2 = 0
      · have heq := hrange_eq (fun j => !isElemWallCorner h r (h - 1) j) 0 (2 * r - 1) (by omega) (by omega) (fun j hj => by
          simp only [Bool.not_eq_true', isElemWallCorner, hpar, ↓reduceIte, Bool.or_eq_false_iff,
            Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          omega)
        exact hjs 0 (2 * r - 1) (by omega) (hfilt_eq 0 (2 * r - 1) (by omega) (by omega) heq)
          (elemWallRow h r (h - 1)) (by unfold elemWallRow; rw [heq])
      · have heq := hrange_eq (fun j => !isElemWallCorner h r (h - 1) j) 1 (2 * r) (by omega) (by omega) (fun j hj => by
          simp only [Bool.not_eq_true', isElemWallCorner, hpar, ↓reduceIte, Bool.or_eq_false_iff,
            Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          omega)
        exact hjs 1 (2 * r) (by omega) (hfilt_eq 1 (2 * r) (by omega) (by omega) heq)
          (elemWallRow h r (h - 1)) (by unfold elemWallRow; rw [heq])
    · have heq := hrange_eq (fun j => !isElemWallCorner h r i j) 0 (2 * r) (by omega) (by omega) (fun j hj => by
        simp only [Bool.not_eq_true', isElemWallCorner_eq_false_iff]
        split_ifs <;> constructor <;> intro _
        · exact ⟨Nat.zero_le _, hj⟩
        · exact ⟨fun ⟨h2, _⟩ => hi0 h2, fun ⟨h2, _⟩ => hil h2⟩
        · exact ⟨Nat.zero_le _, hj⟩
        · exact ⟨fun ⟨h2, _⟩ => hi0 h2, fun ⟨h2, _⟩ => hil h2⟩)
      exact hjs 0 (2 * r) (by omega) (hfilt_eq 0 (2 * r) (by omega) (by omega) heq)
        (elemWallRow h r i) (by unfold elemWallRow; rw [heq])

private lemma elemWallCol_nodup {h r c : ℕ} (hc : c < r) : (elemWallCol h r c).Nodup := by
  unfold elemWallCol
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · split_ifs <;> simp [gridVertex]
  · refine List.Pairwise.imp_of_mem (fun {i₁ i₂} _ _ hne x hx₁ hx₂ => ?_) List.nodup_range
    have hrow : ∀ i v, v ∈ (if i % 2 = 0 then
        if i = 0 then [gridVertex (2 * r) 0 (2 * c)]
        else if i + 1 = h then [gridVertex (2 * r) i (2 * c + 1)]
        else [gridVertex (2 * r) i (2 * c + 1), gridVertex (2 * r) i (2 * c)]
      else
        if i + 1 = h then [gridVertex (2 * r) i (2 * c)]
        else [gridVertex (2 * r) i (2 * c), gridVertex (2 * r) i (2 * c + 1)]) →
      ∃ j < 2 * r, v = gridVertex (2 * r) i j := by
      intro i v hv
      split_ifs at hv <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      · subst_vars; exact ⟨2 * c, by omega, rfl⟩
      · exact ⟨2 * c + 1, by omega, hv⟩
      · rcases hv with rfl | rfl
        · exact ⟨2 * c + 1, by omega, rfl⟩
        · exact ⟨2 * c, by omega, rfl⟩
      · exact ⟨2 * c, by omega, hv⟩
      · rcases hv with rfl | rfl
        · exact ⟨2 * c, by omega, rfl⟩
        · exact ⟨2 * c + 1, by omega, rfl⟩
    obtain ⟨j₁, hj₁, hx₁'⟩ := hrow i₁ x hx₁
    obtain ⟨j₂, hj₂, hx₂'⟩ := hrow i₂ x hx₂
    exact hne (gridVertex_inj hj₁ hj₂ (hx₁'.symm.trans hx₂')).1

private lemma elemWallCol_head_last_adj {h r c : ℕ} (hh : 2 ≤ h) (hr : 2 ≤ r) (hc : c < r) :
    (elemWallCol h r c).head? = some (gridVertex (2 * r) 0 (2 * c)) ∧
    (elemWallCol h r c).getLast? = some (gridVertex (2 * r) (h - 1) (if h % 2 = 0 then 2 * c else 2 * c + 1)) ∧
    (∀ k (hk : k + 1 < (elemWallCol h r c).length),
      (elemWallAdj h r).Adj ((elemWallCol h r c)[k]'(by omega)) ((elemWallCol h r c)[k + 1]'hk)) := by
  let blk : ℕ → List ℕ := fun i =>
    if i % 2 = 0 then
      if i = 0 then [gridVertex (2 * r) 0 (2 * c)]
      else if i + 1 = h then [gridVertex (2 * r) i (2 * c + 1)]
      else [gridVertex (2 * r) i (2 * c + 1), gridVertex (2 * r) i (2 * c)]
    else
      if i + 1 = h then [gridVertex (2 * r) i (2 * c)]
      else [gridVertex (2 * r) i (2 * c), gridVertex (2 * r) i (2 * c + 1)]
  have hnc_blk : ∀ i < h, ∀ j, (j = 2 * c ∨ j = 2 * c + 1) →
      (i = 0 → j = 2 * c) →
      (i + 1 = h → j = if h % 2 = 0 then 2 * c else 2 * c + 1) →
      isElemWallCorner h r i j = false := by
    intro i hi j hj h0 hl
    rw [isElemWallCorner_eq_false_iff]
    split_ifs with hpar <;> refine ⟨?_, ?_⟩ <;> rintro ⟨ha, hb⟩
    · have := h0 ha; omega
    · have := hl (by omega); simp [hpar] at this; omega
    · have := h0 ha; omega
    · have := hl (by omega); simp [hpar] at this; omega
  -- Helper: prove for prefix `(List.range m).flatMap blk` (`1 ≤ m ≤ h`)!
  have hpref : ∀ m, 1 ≤ m → m ≤ h →
      let L := (List.range m).flatMap blk
      L.head? = some (gridVertex (2 * r) 0 (2 * c)) ∧
      L.getLast? = some (gridVertex (2 * r) (m - 1)
        (if m = h then (if h % 2 = 0 then 2 * c else 2 * c + 1)
         else (if (m - 1) % 2 = 0 then 2 * c else 2 * c + 1))) ∧
      (∀ k (hk : k + 1 < L.length), (elemWallAdj h r).Adj (L[k]'(by omega)) (L[k + 1]'hk)) := by
    intro m hm1 hmh
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        have h1 : (List.range 1).flatMap blk = [gridVertex (2 * r) 0 (2 * c)] := by
          simp [blk]
        refine ⟨by rw [h1]; rfl, ?_, by intro k hk; rw [h1] at hk; simp at hk⟩
        rw [h1, List.getLast?_singleton]
        simp only [show (1 : ℕ) ≠ h by omega, ↓reduceIte, Nat.sub_self, Nat.zero_mod]
      · obtain ⟨ih_hd, ih_last, ih_adj⟩ := ih (by omega) (by omega)
        have hsplit : (List.range (m + 1)).flatMap blk = (List.range m).flatMap blk ++ blk m := by
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        set A := (List.range m).flatMap blk
        have hAne : A ≠ [] := by intro h; simp [h] at ih_hd
        have hblk_ne : blk m ≠ [] := by dsimp [blk]; split_ifs <;> simp
        have hA_last_val : A[A.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hAne) Nat.one_pos) =
            gridVertex (2 * r) (m - 1) (if (m - 1) % 2 = 0 then 2 * c else 2 * c + 1) := by
          have hgl := List.getLast?_eq_getLast_of_ne_nil hAne
          rw [ih_last, Option.some.injEq] at hgl
          have hne_h : m ≠ h := by omega
          simp only [hne_h, ↓reduceIte] at hgl
          rw [← List.getLast_eq_getElem hAne]; exact hgl.symm
        have hstep_join : ∀ a b, a = A[A.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hAne) Nat.one_pos) →
            b = (blk m)[0]'(List.length_pos_of_ne_nil hblk_ne) → (elemWallAdj h r).Adj a b := by
          intro a b rfl rfl
          rw [hA_last_val]
          have hjm_eq : (blk m)[0]'(List.length_pos_of_ne_nil hblk_ne) =
              gridVertex (2 * r) m (if (m - 1) % 2 = 0 then 2 * c else 2 * c + 1) := by
            dsimp [blk]
            by_cases hmpar : m % 2 = 0
            · have hm1par : ¬ (m - 1) % 2 = 0 := by omega
              simp only [hmpar, ↓reduceIte, hm0, hm1par]
              split_ifs <;> rfl
            · have hm1par : (m - 1) % 2 = 0 := by omega
              simp only [hmpar, ↓reduceIte, hm1par]
              split_ifs <;> rfl
          rw [hjm_eq]
          set jv := if (m - 1) % 2 = 0 then 2 * c else 2 * c + 1
          have hjv_lt : jv < 2 * r := by dsimp [jv]; split_ifs <;> omega
          have hjv_par : (m - 1) % 2 = jv % 2 := by dsimp [jv]; split_ifs <;> omega
          have hnc1 : isElemWallCorner h r (m - 1) jv = false :=
            hnc_blk (m - 1) (by omega) jv (by dsimp [jv]; split_ifs <;> simp)
              (fun h0 => by dsimp [jv]; rw [h0]; rfl) (fun hl => by omega)
          have hnc2 : isElemWallCorner h r m jv = false :=
            hnc_blk m (by omega) jv (by dsimp [jv]; split_ifs <;> simp)
              (fun h0 => by omega) (fun hl => by dsimp [jv]; split_ifs <;> omega)
          exact ⟨m - 1, jv, m, jv, rfl, rfl, by omega, hjv_lt, by omega, hjv_lt, hnc1, hnc2,
            Or.inr ⟨rfl, Or.inl ⟨by omega, hjv_par⟩⟩⟩
        have hblk_adj : ∀ k (hk : k + 1 < (blk m).length),
            (elemWallAdj h r).Adj ((blk m)[k]'(by omega)) ((blk m)[k + 1]'hk) := by
          intro k hk
          dsimp [blk] at hk ⊢
          by_cases hmpar : m % 2 = 0
          · simp only [hmpar, ↓reduceIte, hm0] at hk ⊢
            split_ifs at hk ⊢ with hmh'
            · simp at hk
            · have hk0 : k = 0 := by simp at hk; omega
              subst hk0
              refine ⟨m, 2 * c + 1, m, 2 * c, rfl, rfl, by omega, by omega, by omega, by omega,
                hnc_blk m (by omega) (2 * c + 1) (Or.inr rfl) (fun h0 => by omega) (fun hl => by omega),
                hnc_blk m (by omega) (2 * c) (Or.inl rfl) (fun h0 => by omega) (fun hl => by omega),
                Or.inl ⟨rfl, Or.inr rfl⟩⟩
          · simp only [hmpar, ↓reduceIte] at hk ⊢
            split_ifs at hk ⊢ with hmh'
            · simp at hk
            · have hk0 : k = 0 := by simp at hk; omega
              subst hk0
              refine ⟨m, 2 * c, m, 2 * c + 1, rfl, rfl, by omega, by omega, by omega, by omega,
                hnc_blk m (by omega) (2 * c) (Or.inl rfl) (fun h0 => by omega) (fun hl => by omega),
                hnc_blk m (by omega) (2 * c + 1) (Or.inr rfl) (fun h0 => by omega) (fun hl => by omega),
                Or.inl ⟨rfl, Or.inl rfl⟩⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [hsplit, List.head?_append, ih_hd]; rfl
        · rw [hsplit, List.getLast?_append_of_ne_nil _ hblk_ne]
          dsimp [blk]
          by_cases hmpar : m % 2 = 0
          · simp only [hmpar, ↓reduceIte, hm0]
            split_ifs <;> simp
            omega
          · simp only [hmpar, ↓reduceIte]
            split_ifs <;> simp
            omega
        · have hadj_cat : ∀ k (hk : k + 1 < (A ++ blk m).length),
              (elemWallAdj h r).Adj ((A ++ blk m)[k]'(by omega)) ((A ++ blk m)[k + 1]'hk) := by
            intro k hk
            rw [List.length_append] at hk
            by_cases h1 : k + 1 < A.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
              exact ih_adj k h1
            · by_cases h2 : k < A.length
              · have hk_eq : k = A.length - 1 := by omega
                rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
                have h0 : k + 1 - A.length = 0 := by omega
                have ha_eq : A[k]'h2 = A[A.length - 1]'(by omega) := by congr 1
                have hb_eq : (blk m)[k + 1 - A.length]'(by omega) = (blk m)[0]'(List.length_pos_of_ne_nil hblk_ne) := by congr 1
                rw [ha_eq, hb_eq]; exact hstep_join _ _ rfl rfl
              · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
                have hidx : k + 1 - A.length = (k - A.length) + 1 := by omega
                have hres := hblk_adj (k - A.length) (by omega)
                simpa only [hidx] using hres
          simpa only [hsplit] using hadj_cat
  obtain ⟨h1, h2, h3⟩ := hpref h (by omega) le_rfl
  exact ⟨h1, by show (List.flatMap blk (List.range h)).getLast? = _; simpa using h2, h3⟩

private lemma elemWallOuterCycleVerts_props {h r : ℕ} (hh : 2 ≤ h) (hr : 2 ≤ r) :
    let vs := elemWallOuterCycleVerts h r
    0 < vs.length ∧ vs.Nodup ∧
    (∀ v, v ∈ vs ↔ v ∈ elemWallOuterBoundary h r) ∧
    (∀ i (hi : i < vs.length),
      (elemWallAdj h r).Adj (vs[i]'hi) (vs[(i + 1) % vs.length]'(Nat.mod_lt _ (by omega)))) := by
  intro vs
  set R0 := elemWallRow h r 0
  set Rh := (elemWallRow h r (h - 1)).reverse
  set Cr := elemWallCol h r (r - 1)
  set C0 := elemWallCol h r 0
  set CrM := Cr.tail.dropLast
  set C0M := C0.reverse.tail.dropLast
  have hvs_eq : vs = R0 ++ CrM ++ Rh ++ C0M := rfl
  have hR0_ne : R0 ≠ [] := elemWallRow_ne_nil hh hr (by omega)
  have hRh_ne : Rh ≠ [] := List.reverse_ne_nil_iff.mpr (elemWallRow_ne_nil hh hr (by omega))
  obtain ⟨hCr_hd, hCr_last, hCr_adj⟩ := elemWallCol_head_last_adj (c := r - 1) hh hr (by omega)
  obtain ⟨hC0_hd, hC0_last, hC0_adj⟩ := elemWallCol_head_last_adj (c := 0) hh hr (by omega)
  have hCr_ne : Cr ≠ [] := by intro hnil; have h' : elemWallCol h r (r - 1) = [] := hnil; rw [h'] at hCr_hd; cases hCr_hd
  have hC0_ne : C0 ≠ [] := by intro hnil; have h' : elemWallCol h r 0 = [] := hnil; rw [h'] at hC0_hd; cases hC0_hd
  -- Endpoints of `R0` and `Rh`:
  have hR0_hd : R0.head? = some (gridVertex (2 * r) 0 0) := by
    have h0 : (elemWallRow h r 0)[0]'(List.length_pos_of_ne_nil hR0_ne) = gridVertex (2 * r) 0 0 := by
      have hne_f : ((List.range (2 * r)).filter fun j => !isElemWallCorner h r 0 j) ≠ [] := by
        intro h; apply hR0_ne; unfold R0 elemWallRow; rw [h]; rfl
      have h0mem : 0 ∈ (List.range (2 * r)).filter fun j => !isElemWallCorner h r 0 j := by
        rw [List.mem_filter, List.mem_range, Bool.not_eq_true', isElemWallCorner_eq_false_iff]
        exact ⟨by omega, by split_ifs <;> refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> omega⟩
      have hpw : ((List.range (2 * r)).filter fun j => !isElemWallCorner h r 0 j).Pairwise (· < ·) :=
        List.pairwise_lt_range.filter _
      have hfirst0 : ((List.range (2 * r)).filter fun j => !isElemWallCorner h r 0 j)[0]'(List.length_pos_of_ne_nil hne_f) = 0 := by
        rcases List.mem_iff_getElem.mp h0mem with ⟨k, hk, hgk⟩
        by_cases hk0 : k = 0
        · subst hk0; exact hgk
        · have hlt := List.pairwise_iff_getElem.mp hpw 0 k (List.length_pos_of_ne_nil hne_f) hk (by omega)
          omega
      simp only [elemWallRow, List.getElem_map, hfirst0]
    rw [List.head?_eq_some_head hR0_ne, List.head_eq_getElem_zero, h0]
  have hR0_last : R0.getLast? = some (gridVertex (2 * r) 0 (2 * r - 2)) := by
    set F := (List.range (2 * r)).filter fun j => !isElemWallCorner h r 0 j
    have hne_f : F ≠ [] := by
      intro hnil; apply hR0_ne; unfold R0 elemWallRow; exact List.map_eq_nil_iff.mpr hnil
    have hmax : F.getLast hne_f = 2 * r - 2 := by
      have hmem : 2 * r - 2 ∈ F := by
        rw [List.mem_filter, List.mem_range, Bool.not_eq_true', isElemWallCorner_eq_false_iff]
        exact ⟨by omega, by split_ifs <;> refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> omega⟩
      have hpw : F.Pairwise (· < ·) := List.pairwise_lt_range.filter _
      have hlast_mem := List.getLast_mem hne_f
      rw [List.mem_filter, List.mem_range, Bool.not_eq_true', isElemWallCorner_eq_false_iff] at hlast_mem
      have hle : F.getLast hne_f ≤ 2 * r - 2 := by
        split_ifs at hlast_mem <;> omega
      rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hgk⟩
      rw [List.getLast_eq_getElem] at hle ⊢
      by_cases hkl : k = F.length - 1
      · exact (show F[F.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne_f) Nat.one_pos) = F[k]'hk by congr 1; exact hkl.symm).trans hgk
      · have hlt := List.pairwise_iff_getElem.mp hpw k (F.length - 1) hk (Nat.sub_lt (List.length_pos_of_ne_nil hne_f) Nat.one_pos) (by omega)
        omega
    rw [List.getLast?_eq_getLast_of_ne_nil hR0_ne]; congr 1
    simp only [R0, elemWallRow, List.getLast_map]
    exact congrArg (gridVertex (2 * r) 0) hmax
  have hRh_ends : Rh.head? = some (gridVertex (2 * r) (h - 1) (if h % 2 = 0 then 2 * r - 2 else 2 * r - 1)) ∧
      Rh.getLast? = some (gridVertex (2 * r) (h - 1) (if h % 2 = 0 then 0 else 1)) := by
    have hh1_lt : h - 1 < h := by omega
    set F := (List.range (2 * r)).filter fun j => !isElemWallCorner h r (h - 1) j
    have hne_f : F ≠ [] := by
      intro hnil; apply elemWallRow_ne_nil hh hr hh1_lt; unfold elemWallRow; exact List.map_eq_nil_iff.mpr hnil
    have hpw : F.Pairwise (· < ·) := List.pairwise_lt_range.filter _
    have hlo : F[0]'(List.length_pos_of_ne_nil hne_f) = (if h % 2 = 0 then 0 else 1) := by
      have hmem : (if h % 2 = 0 then 0 else 1) ∈ F := by
        rw [List.mem_filter, List.mem_range, Bool.not_eq_true', isElemWallCorner_eq_false_iff]
        split_ifs <;> refine ⟨by omega, ?_, ?_⟩ <;> intro ⟨_, _⟩ <;> omega
      have h0mem := List.getElem_mem (List.length_pos_of_ne_nil hne_f)
      rw [List.mem_filter, List.mem_range, Bool.not_eq_true', isElemWallCorner_eq_false_iff] at h0mem
      rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hgk⟩
      by_cases hk0 : k = 0
      · subst hk0; exact hgk
      · have hlt := List.pairwise_iff_getElem.mp hpw 0 k (List.length_pos_of_ne_nil hne_f) hk (by omega)
        split_ifs at h0mem hgk <;> omega
    have hhi : F.getLast hne_f = (if h % 2 = 0 then 2 * r - 2 else 2 * r - 1) := by
      have hmem : (if h % 2 = 0 then 2 * r - 2 else 2 * r - 1) ∈ F := by
        rw [List.mem_filter, List.mem_range, Bool.not_eq_true', isElemWallCorner_eq_false_iff]
        split_ifs <;> refine ⟨by omega, ?_, ?_⟩ <;> intro ⟨_, _⟩ <;> omega
      have hlm := List.getLast_mem hne_f
      rw [List.mem_filter, List.mem_range, Bool.not_eq_true', isElemWallCorner_eq_false_iff] at hlm
      rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hgk⟩
      rw [List.getLast_eq_getElem] at hlm ⊢
      by_cases hkl : k = F.length - 1
      · exact (show F[F.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne_f) Nat.one_pos) = F[k]'hk by congr 1; exact hkl.symm).trans hgk
      · have hlt := List.pairwise_iff_getElem.mp hpw k (F.length - 1) hk (Nat.sub_lt (List.length_pos_of_ne_nil hne_f) Nat.one_pos) (by omega)
        split_ifs at hlm hgk <;> omega
    constructor
    · rw [show Rh.head? = (elemWallRow h r (h - 1)).getLast? from List.head?_reverse,
          List.getLast?_eq_getLast_of_ne_nil (elemWallRow_ne_nil hh hr hh1_lt)]
      congr 1; simp only [elemWallRow, List.getLast_map]
      exact congrArg (gridVertex (2 * r) (h - 1)) hhi
    · rw [show Rh.getLast? = (elemWallRow h r (h - 1)).head? from List.getLast?_reverse,
          List.head?_eq_some_head (elemWallRow_ne_nil hh hr hh1_lt), List.head_eq_getElem_zero]
      congr 1; simp only [elemWallRow, List.getElem_map]
      exact congrArg (gridVertex (2 * r) (h - 1)) hlo
  -- Match `Cr` and `C0` endpoints with `R0` and `Rh`:
  have hCr_hd' : Cr.head? = R0.getLast? := by
    rw [hCr_hd, hR0_last]; congr 1; congr 1; omega
  have hCr_last' : Cr.getLast? = Rh.head? := by
    rw [hCr_last, hRh_ends.1]; congr 1; congr 1; split_ifs <;> omega
  have hC0_last' : C0.reverse.head? = Rh.getLast? := by
    rw [List.head?_reverse, hC0_last, hRh_ends.2]
  have hC0_hd' : C0.reverse.getLast? = R0.head? := by
    rw [List.getLast?_reverse, hC0_hd, hR0_hd]
  -- Every vertex in `CrM` has row `0 < i < h - 1` and col `2 * r - 2 ≤ j < 2 * r`;
  -- every vertex in `C0M` has row `0 < i < h - 1` and col `j ≤ 1`!
  have hcol_inner : ∀ {c : ℕ} (hc : c < r) {v : ℕ}, v ∈ (elemWallCol h r c).tail.dropLast →
      ∃ i j, 0 < i ∧ i + 1 < h ∧ (j = 2 * c ∨ j = 2 * c + 1) ∧ v = gridVertex (2 * r) i j := by
    intro c hc v hv
    have hv_col : v ∈ elemWallCol h r c := List.mem_of_mem_tail (List.mem_of_mem_dropLast hv)
    have hnd := elemWallCol_nodup (h := h) hc
    obtain ⟨hch, hcl, _⟩ := elemWallCol_head_last_adj hh hr hc
    have hv_ne_hd : v ≠ gridVertex (2 * r) 0 (2 * c) := by
      intro heq; subst heq
      cases hcol : elemWallCol h r c with
      | nil => simp [hcol] at hch
      | cons a as =>
        rw [hcol] at hch hnd hv
        simp only [List.head?_cons, Option.some.injEq] at hch
        subst hch
        exact (List.nodup_cons.mp hnd).1 (List.mem_of_mem_dropLast hv)
    have hv_ne_last : v ≠ gridVertex (2 * r) (h - 1) (if h % 2 = 0 then 2 * c else 2 * c + 1) := by
      intro heq; subst heq
      have hne_col : elemWallCol h r c ≠ [] := by intro h; simp [h] at hch
      have hne_tail : (elemWallCol h r c).tail ≠ [] := by
        intro h; rw [h] at hv; simp at hv
      have htl_last : (elemWallCol h r c).tail.getLast hne_tail =
          gridVertex (2 * r) (h - 1) (if h % 2 = 0 then 2 * c else 2 * c + 1) := by
        have haux : ∀ (L : List ℕ) (hL : L.tail ≠ []), L.getLast? = some (L.tail.getLast hL) := by
          intro L hL
          cases L with
          | nil => simp at hL
          | cons a as =>
            simp only [List.tail_cons] at hL ⊢
            rw [List.getLast?_cons_of_ne_nil hL, List.getLast?_eq_getLast_of_ne_nil hL]
        exact Option.some.inj ((haux _ hne_tail).symm.trans hcl)
      have hnd_tl : (elemWallCol h r c).tail.Nodup := hnd.tail
      have hsplit := (List.dropLast_append_getLast hne_tail).symm
      rw [hsplit, List.nodup_append] at hnd_tl
      exact hnd_tl.2.2 _ hv _ (List.mem_singleton_self _) htl_last.symm
    simp only [elemWallCol, List.mem_flatMap, List.mem_range] at hv_col
    rcases hv_col with ⟨i, hi, hmem⟩
    split_ifs at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    · exact (hv_ne_hd hmem).elim
    · have hpar : ¬ h % 2 = 0 := by omega
      have : i = h - 1 := by omega
      subst this; simp [hpar] at hv_ne_last; exact (hv_ne_last hmem).elim
    · rcases hmem with rfl | rfl
      · exact ⟨i, 2 * c + 1, by omega, by omega, Or.inr rfl, rfl⟩
      · exact ⟨i, 2 * c, by omega, by omega, Or.inl rfl, rfl⟩
    · have hpar : h % 2 = 0 := by omega
      have : i = h - 1 := by omega
      subst this; simp [hpar] at hv_ne_last; exact (hv_ne_last hmem).elim
    · rcases hmem with rfl | rfl
      · exact ⟨i, 2 * c, by omega, by omega, Or.inl rfl, rfl⟩
      · exact ⟨i, 2 * c + 1, by omega, by omega, Or.inr rfl, rfl⟩
  have hC0M_rev : ∀ v, v ∈ C0M ↔ v ∈ C0.tail.dropLast := by
    intro v
    have hrev_td : ∀ L : List ℕ, L.reverse.tail.dropLast = L.tail.dropLast.reverse := by
      intro L
      cases L with
      | nil => rfl
      | cons a as =>
        cases as using List.reverseRecOn with
        | nil => rfl
        | append_singleton mid b =>
          simp only [List.reverse_cons, List.reverse_append, List.reverse_nil, List.nil_append,
            List.cons_append, List.tail_cons, List.dropLast_concat]
    rw [show C0M = C0.tail.dropLast.reverse from hrev_td C0, List.mem_reverse]
  -- Helper: adjacent elements inside `Cr`, `C0.reverse`, `R0`, `Rh`, and splice helper!
  have hCrM_nodup : CrM.Nodup := ((elemWallCol_nodup (h := h) (by omega : r - 1 < r)).tail).sublist (List.dropLast_sublist _)
  have hC0M_nodup : C0M.Nodup := ((List.nodup_reverse.mpr (elemWallCol_nodup (h := h) (by omega : 0 < r))).tail).sublist (List.dropLast_sublist _)
  have hvs_nodup : vs.Nodup := by
    rw [hvs_eq]
    have hd1 : ∀ a ∈ R0, ∀ b ∈ CrM, a ≠ b := by
      intro a ha b hb heq; subst heq
      obtain ⟨j1, hj1, _, rfl⟩ := mem_elemWallRow_iff'.mp ha
      obtain ⟨i2, j2, hi2, _, hj2, heq⟩ := hcol_inner (by omega) hb
      have := gridVertex_inj hj1 (by omega) heq; omega
    have hd2 : ∀ a ∈ R0 ++ CrM, ∀ b ∈ Rh, a ≠ b := by
      intro a ha b hb heq; subst heq
      rw [List.mem_reverse] at hb
      obtain ⟨j2, hj2, _, rfl⟩ := mem_elemWallRow_iff'.mp hb
      rcases List.mem_append.mp ha with ha1 | ha2
      · obtain ⟨j1, hj1, _, heq⟩ := mem_elemWallRow_iff'.mp ha1
        have := gridVertex_inj hj2 hj1 heq; omega
      · obtain ⟨i1, j1, _, hi1, hj1, heq⟩ := hcol_inner (by omega) ha2
        have := gridVertex_inj hj2 (by omega) heq; omega
    have hd3 : ∀ a ∈ R0 ++ CrM ++ Rh, ∀ b ∈ C0M, a ≠ b := by
      intro a ha b hb heq; subst heq
      obtain ⟨i2, j2, hi2a, hi2b, hj2, rfl⟩ := hcol_inner (by omega) ((hC0M_rev _).mp hb)
      rcases List.mem_append.mp ha with ha12 | ha3
      · rcases List.mem_append.mp ha12 with ha1 | ha2
        · obtain ⟨j1, hj1, _, heq⟩ := mem_elemWallRow_iff'.mp ha1
          have := gridVertex_inj (by omega) hj1 heq; omega
        · obtain ⟨i1, j1, _, _, hj1, heq⟩ := hcol_inner (by omega) ha2
          have := gridVertex_inj (by omega) (by omega) heq; omega
      · rw [List.mem_reverse] at ha3
        obtain ⟨j1, hj1, _, heq⟩ := mem_elemWallRow_iff'.mp ha3
        have := gridVertex_inj (by omega) hj1 heq; omega
    exact List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨elemWallRow_nodup h r 0, hCrM_nodup, hd1⟩,
      List.nodup_reverse.mpr (elemWallRow_nodup h r (h - 1)), hd2⟩, hC0M_nodup, hd3⟩
  have hvs_mem : ∀ v, v ∈ vs ↔ v ∈ elemWallOuterBoundary h r := by
    intro v
    have hmem_col_decomp : ∀ (L : List ℕ), L ≠ [] → ∀ x, x ∈ L ↔
        L.head? = some x ∨ L.getLast? = some x ∨ x ∈ L.tail.dropLast := by
      intro L hL x
      cases L with
      | nil => exact (hL rfl).elim
      | cons a as =>
        simp only [List.head?_cons, Option.some.injEq, List.tail_cons, List.mem_cons]
        cases as with
        | nil => simp [eq_comm]
        | cons b bs =>
          have hne : b :: bs ≠ [] := List.cons_ne_nil _ _
          rw [List.getLast?_cons_of_ne_nil hne, List.getLast?_eq_getLast_of_ne_nil hne, Option.some.injEq]
          conv_lhs => rw [← List.dropLast_append_getLast hne]
          simp [eq_comm, or_comm]
    rw [hvs_eq]
    simp only [List.mem_append, elemWallOuterBoundary, Finset.mem_union, List.mem_toFinset]
    rw [hC0M_rev]
    constructor
    · rintro (((h | h) | h) | h)
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inr (List.mem_of_mem_tail (List.mem_of_mem_dropLast h))
      · exact Or.inl (Or.inl (Or.inr (List.mem_reverse.mp h)))
      · exact Or.inl (Or.inr (List.mem_of_mem_tail (List.mem_of_mem_dropLast h)))
    · rintro (((h | h) | h) | h)
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inr (List.mem_reverse.mpr h))
      · rcases (hmem_col_decomp C0 hC0_ne v).mp h with h1 | h2 | h3
        · have : v ∈ R0 := by
            have := h1.symm.trans (by rw [← List.getLast?_reverse, hC0_hd'])
            rw [List.head?_eq_some_head hR0_ne, Option.some.injEq] at this
            exact this ▸ List.head_mem hR0_ne
          exact Or.inl (Or.inl (Or.inl this))
        · have : v ∈ Rh := by
            have := h2.symm.trans (by rw [← List.head?_reverse, hC0_last'])
            rw [List.getLast?_eq_getLast_of_ne_nil hRh_ne, Option.some.injEq] at this
            exact this ▸ List.getLast_mem hRh_ne
          exact Or.inl (Or.inr this)
        · exact Or.inr h3
      · rcases (hmem_col_decomp Cr hCr_ne v).mp h with h1 | h2 | h3
        · have : v ∈ R0 := by
            have := h1.symm.trans hCr_hd'
            rw [List.getLast?_eq_getLast_of_ne_nil hR0_ne, Option.some.injEq] at this
            exact this ▸ List.getLast_mem hR0_ne
          exact Or.inl (Or.inl (Or.inl this))
        · have : v ∈ Rh := by
            have := h2.symm.trans hCr_last'
            rw [List.head?_eq_some_head hRh_ne, Option.some.injEq] at this
            exact this ▸ List.head_mem hRh_ne
          exact Or.inl (Or.inr this)
        · exact Or.inl (Or.inl (Or.inr h3))
  -- Prove cyclic adjacency by chaining the four pieces!
  have hpiece_chain : ∀ {A B : List ℕ} (hA : A ≠ []) (hB : B ≠ [])
      (hA_adj : ∀ k (hk : k + 1 < A.length), (elemWallAdj h r).Adj (A[k]'(by omega)) (A[k + 1]'hk))
      (hB_adj : ∀ k (hk : k + 1 < B.length), (elemWallAdj h r).Adj (B[k]'(by omega)) (B[k + 1]'hk))
      (hjoin : A.getLast? = B.head?),
      (∀ k (hk : k + 1 < (A ++ B.tail).length),
        (elemWallAdj h r).Adj ((A ++ B.tail)[k]'(by omega)) ((A ++ B.tail)[k + 1]'hk)) ∧
      (A ++ B.tail).head? = A.head? ∧ (A ++ B.tail).getLast? = B.getLast? := by
    intro A B hA hB hAa hBa hjoin
    cases B with
    | nil => exact (hB rfl).elim
    | cons b bs =>
      simp only [List.tail_cons, List.head?_cons] at hjoin ⊢
      have hAlast : A[A.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hA) Nat.one_pos) = b := by
        rw [← List.getLast_eq_getElem hA]
        rw [List.getLast?_eq_getLast_of_ne_nil hA, Option.some.injEq] at hjoin; exact hjoin
      refine ⟨?_, by rw [List.head?_append, List.head?_eq_some_head hA]; rfl, ?_⟩
      · intro k hk
        rw [List.length_append] at hk
        by_cases h1 : k + 1 < A.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]; exact hAa k h1
        · by_cases h2 : k < A.length
          · have hkeq : k = A.length - 1 := by omega
            rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
            have h0 : k + 1 - A.length = 0 := by omega
            have hA_eq : A[k]'h2 = b := (show A[k]'h2 = A[A.length - 1]'(by omega) by congr 1).trans hAlast
            rw [hA_eq]; have hb0 := hBa 0 (by simp; omega); simpa [h0] using hb0
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            have hstep := hBa (k - A.length + 1) (by simp; omega)
            have hidx : k + 1 - A.length = k - A.length + 1 := by omega
            simpa [hidx] using hstep
      · cases bs with
        | nil => simpa using hjoin
        | cons b1 bs1 =>
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
              List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)]
  have hR0_adj := elemWallRow_adj (h := h) (r := r) (i := 0) hh (by omega) hr
  have hRh_adj : ∀ k (hk : k + 1 < Rh.length), (elemWallAdj h r).Adj (Rh[k]'(by omega)) (Rh[k + 1]'hk) := by
    intro k hk
    simp only [Rh, List.length_reverse] at hk ⊢
    simp only [List.getElem_reverse]
    have hstep := elemWallRow_adj (h := h) (r := r) (i := h - 1) hh (by omega) hr ((elemWallRow h r (h - 1)).length - 1 - (k + 1)) (by omega)
    have hidx : (elemWallRow h r (h - 1)).length - 1 - (k + 1) + 1 = (elemWallRow h r (h - 1)).length - 1 - k := by omega
    simpa only [hidx] using hstep.symm
  have hC0r_adj : ∀ k (hk : k + 1 < C0.reverse.length),
      (elemWallAdj h r).Adj (C0.reverse[k]'(by omega)) (C0.reverse[k + 1]'hk) := by
    intro k hk
    simp only [List.length_reverse] at hk ⊢
    simp only [List.getElem_reverse]
    have hC0_eq : C0.length = (elemWallCol h r 0).length := rfl
    have hstep := hC0_adj (C0.length - 1 - (k + 1)) (by omega)
    have hidx : C0.length - 1 - (k + 1) + 1 = C0.length - 1 - k := by omega
    simpa only [hidx] using hstep.symm
  -- Build full closed walk `W := R0 ++ Cr.tail ++ Rh.tail ++ C0.reverse.tail` (whose `dropLast` IS `vs`!):
  have hCr_len2 : 2 ≤ Cr.length := by
    by_contra hlt
    have h1 : Cr.length = 1 := by have := List.length_pos_of_ne_nil hCr_ne; omega
    have hhd : Cr.head? = some (Cr[0]'(by omega)) := by rw [List.head?_eq_some_head hCr_ne, List.head_eq_getElem_zero]
    have hgl : Cr.getLast? = some (Cr[0]'(by omega)) := by
      rw [List.getLast?_eq_getLast_of_ne_nil hCr_ne, List.getLast_eq_getElem]; congr 2; omega
    rw [show elemWallCol h r (r - 1) = Cr from rfl] at hCr_hd hCr_last
    rw [hCr_hd] at hhd; rw [hCr_last] at hgl
    have heq := Option.some.inj (hhd.trans hgl.symm)
    have := gridVertex_inj (by omega) (by split_ifs <;> omega) heq; omega
  have hC0_len2 : 2 ≤ C0.length := by
    by_contra hlt
    have h1 : C0.length = 1 := by have := List.length_pos_of_ne_nil hC0_ne; omega
    have hhd : C0.head? = some (C0[0]'(by omega)) := by rw [List.head?_eq_some_head hC0_ne, List.head_eq_getElem_zero]
    have hgl : C0.getLast? = some (C0[0]'(by omega)) := by
      rw [List.getLast?_eq_getLast_of_ne_nil hC0_ne, List.getLast_eq_getElem]; congr 2; omega
    rw [show elemWallCol h r 0 = C0 from rfl] at hC0_hd hC0_last
    rw [hC0_hd] at hhd; rw [hC0_last] at hgl
    have heq := Option.some.inj (hhd.trans hgl.symm)
    have := gridVertex_inj (by omega) (by split_ifs <;> omega) heq; omega
  obtain ⟨hP1_adj, hP1_hd, hP1_last⟩ := hpiece_chain hR0_ne hCr_ne hR0_adj hCr_adj hCr_hd'.symm
  have hP1_ne : R0 ++ Cr.tail ≠ [] := by intro h; exact hR0_ne (List.append_eq_nil_iff.mp h).1
  obtain ⟨hP2_adj, hP2_hd, hP2_last⟩ := hpiece_chain hP1_ne hRh_ne hP1_adj hRh_adj (hP1_last.trans hCr_last')
  have hP2_ne : R0 ++ Cr.tail ++ Rh.tail ≠ [] := by intro h; exact hP1_ne (List.append_eq_nil_iff.mp h).1
  obtain ⟨hP3_adj, hP3_hd, hP3_last⟩ := hpiece_chain hP2_ne (List.reverse_ne_nil_iff.mpr hC0_ne) hP2_adj hC0r_adj (hP2_last.trans hC0_last'.symm)
  -- Identify `vs` with `(R0 ++ Cr.tail ++ Rh.tail ++ C0.reverse.tail).dropLast`:
  have hCr_tl_ne : Cr.tail ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_tail]; omega)
  have hC0r_tl_ne : C0.reverse.tail ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_tail, List.length_reverse]; omega)
  have htail_getLast : ∀ (L : List ℕ) (hL : L.tail ≠ []), L.getLast? = some (L.tail.getLast hL) := by
    intro L hL
    cases L with
    | nil => simp at hL
    | cons a as =>
      simp only [List.tail_cons] at hL ⊢
      rw [List.getLast?_cons_of_ne_nil hL, List.getLast?_eq_getLast_of_ne_nil hL]
  have hCr_decomp : Cr.tail = CrM ++ [Rh.head hRh_ne] := by
    have h1 := (List.dropLast_append_getLast hCr_tl_ne).symm
    have h2 : Cr.tail.getLast hCr_tl_ne = Rh.head hRh_ne :=
      Option.some.inj ((htail_getLast Cr hCr_tl_ne).symm.trans (hCr_last'.trans (List.head?_eq_some_head hRh_ne)))
    rw [h2] at h1; exact h1
  have hRh_decomp : Rh.head hRh_ne :: Rh.tail = Rh := List.cons_head_tail hRh_ne
  have hW_eq : R0 ++ Cr.tail ++ Rh.tail ++ C0.reverse.tail = vs ++ [R0.head hR0_ne] := by
    have hC0r_decomp : C0.reverse.tail = C0M ++ [R0.head hR0_ne] := by
      have h1 := (List.dropLast_append_getLast hC0r_tl_ne).symm
      have h2 : C0.reverse.tail.getLast hC0r_tl_ne = R0.head hR0_ne :=
        Option.some.inj ((htail_getLast C0.reverse hC0r_tl_ne).symm.trans (hC0_hd'.trans (List.head?_eq_some_head hR0_ne)))
      rw [h2] at h1; exact h1
    rw [hvs_eq, hCr_decomp, hC0r_decomp]
    simp only [List.append_assoc, List.cons_append, List.nil_append, hRh_decomp]
  have hvs_pos : 0 < vs.length := by
    rw [hvs_eq]; simp only [List.length_append]
    have := List.length_pos_of_ne_nil hR0_ne; omega
  refine ⟨hvs_pos, hvs_nodup, hvs_mem, fun i hi => ?_⟩
  have hstep : (elemWallAdj h r).Adj ((vs ++ [R0.head hR0_ne])[i]'(by simp; omega))
      ((vs ++ [R0.head hR0_ne])[i + 1]'(by simp; omega)) := by
    have hlen_w : (R0 ++ Cr.tail ++ Rh.tail ++ C0.reverse.tail).length = vs.length + 1 := by
      rw [hW_eq]; simp
    have hraw := hP3_adj i (by omega)
    have h1 : (R0 ++ Cr.tail ++ Rh.tail ++ C0.reverse.tail)[i]'(by omega) = (vs ++ [R0.head hR0_ne])[i]'(by simp; omega) := by
      simp only [hW_eq]
    have h2 : (R0 ++ Cr.tail ++ Rh.tail ++ C0.reverse.tail)[i + 1]'(by omega) = (vs ++ [R0.head hR0_ne])[i + 1]'(by simp; omega) := by
      simp only [hW_eq]
    rwa [h1, h2] at hraw
  by_cases hlast : i + 1 = vs.length
  · have hmod : (i + 1) % vs.length = 0 := by rw [hlast, Nat.mod_self]
    rw [List.getElem_append_left hi, List.getElem_append_right (by omega)] at hstep
    have hsub0 : i + 1 - vs.length = 0 := by omega
    simp only [hsub0, List.getElem_cons_zero] at hstep
    have hvs0 : vs[0]'hvs_pos = R0.head hR0_ne := by
      have h0 : vs[0]'hvs_pos = (R0 ++ (CrM ++ Rh ++ C0M))[0]'(by simpa [hvs_eq, List.append_assoc] using hvs_pos) := by
        simp only [hvs_eq, List.append_assoc]
      rw [h0, List.getElem_append_left (List.length_pos_of_ne_nil hR0_ne), List.head_eq_getElem_zero]
    have hget0 : vs[(i + 1) % vs.length]'(Nat.mod_lt _ hvs_pos) = R0.head hR0_ne := by
      rw [← hvs0]; congr 1
    rwa [hget0]
  · have hmod : (i + 1) % vs.length = i + 1 := Nat.mod_eq_of_lt (by omega)
    rw [List.getElem_append_left hi, List.getElem_append_left (by omega)] at hstep
    have hget : vs[(i + 1) % vs.length]'(Nat.mod_lt _ hvs_pos) = vs[i + 1]'(by omega) := by congr 1
    rwa [hget]

/-! ## Lifting an elementary cycle through a subdivision -/

private lemma path_first_eq_zero {P : Path} (h : P.verts ≠ []) :
    P.verts[0]'(List.length_pos_of_ne_nil h) = P.first := by
  unfold Path.first
  rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (List.length_pos_of_ne_nil h)]; rfl

private lemma path_last_eq_end {P : Path} (h : P.verts ≠ []) :
    P.verts[P.verts.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil h) Nat.one_pos) = P.last := by
  unfold Path.last
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (Nat.sub_lt (List.length_pos_of_ne_nil h) Nat.one_pos)]; rfl

private lemma oriented_subdiv_path {G : Graph} {h r : ℕ}
    (S : Subdivision (elemWallAdj h r) (elemWallVerts h r) G)
    {u v : ℕ} (hu : u ∈ elemWallVerts h r) (hv : v ∈ elemWallVerts h r)
    (hadj : (elemWallAdj h r).Adj u v) :
    ∃ P : Path, P.IsPathIn G {x | x < G.n} {e | e < G.m} ∧
      P.first = S.vertMap u ∧ P.last = S.vertMap v ∧
      2 ≤ P.verts.length ∧
      (∀ x ∈ P.verts, x ∈ (S.edgePath s(u, v)).verts) ∧
      (∀ x ∈ P.inner, x ∈ (S.edgePath s(u, v)).inner) ∧
      (∀ e ∈ P.edges, e ∈ (S.edgePath s(u, v)).edges) := by
  have hP := S.edgePath_valid u hu v hv hadj
  have hne_uv : S.vertMap u ≠ S.vertMap v := fun heq => hadj.ne (S.vertMap_inj u hu v hv heq)
  have hlen2 : 2 ≤ (S.edgePath s(u, v)).verts.length := by
    have hpos := List.length_pos_of_ne_nil hP.1.1
    by_contra hlt
    have h1 : (S.edgePath s(u, v)).verts.length = 1 := by omega
    have hf := path_first_eq_zero hP.1.1
    have hl := path_last_eq_end hP.1.1
    have heq : (S.edgePath s(u, v)).verts[0]'hpos = (S.edgePath s(u, v)).verts[(S.edgePath s(u, v)).verts.length - 1]'(by omega) := by
      congr 1; omega
    rcases hP.2 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact hne_uv (h1'.symm.trans (hf.symm.trans (heq.trans (hl.trans h2'))))
    · exact hne_uv.symm (h1'.symm.trans (hf.symm.trans (heq.trans (hl.trans h2'))))
  rcases hP.2 with ⟨hf, hl⟩ | ⟨hf, hl⟩
  · exact ⟨S.edgePath s(u, v), hP.1, hf, hl, hlen2, fun _ h => h, fun _ h => h, fun _ h => h⟩
  · let Q : Path := ⟨(S.edgePath s(u, v)).verts.reverse, (S.edgePath s(u, v)).edges.reverse⟩
    have hQne : Q.verts ≠ [] := List.reverse_ne_nil_iff.mpr hP.1.1
    have hQ_in : Q.IsPathIn G {x | x < G.n} {e | e < G.m} := by
      refine ⟨hQne, List.nodup_reverse.mpr hP.1.2.1,
        by simp [Q, hP.1.2.2.1],
        fun x hx => hP.1.2.2.2.1 x (List.mem_reverse.mp hx), ?_⟩
      intro ⟨i, hi⟩
      have hie : i < (S.edgePath s(u, v)).edges.length := by simpa [Q] using hi
      have hrev_idx : (S.edgePath s(u, v)).edges.length - 1 - i < (S.edgePath s(u, v)).edges.length := by omega
      obtain ⟨hm, _, hj⟩ := hP.1.2.2.2.2 ⟨(S.edgePath s(u, v)).edges.length - 1 - i, hrev_idx⟩
      have he_eq : Q.edges[i]'hi = (S.edgePath s(u, v)).edges[(S.edgePath s(u, v)).edges.length - 1 - i]'hrev_idx := by
        simp [Q, List.getElem_reverse]
      refine ⟨he_eq ▸ hm, he_eq ▸ hm, ?_⟩
      have hlenP := hP.1.2.2.1
      have hv1 : Q.verts.getD i 0 = (S.edgePath s(u, v)).verts.getD ((S.edgePath s(u, v)).edges.length - 1 - i + 1) 0 := by
        rw [List.getD_eq_getElem _ _ (by simp [Q]; omega), List.getD_eq_getElem _ _ (by omega)]
        simp only [Q, List.getElem_reverse]; congr 1; omega
      have hv2 : Q.verts.getD (i + 1) 0 = (S.edgePath s(u, v)).verts.getD ((S.edgePath s(u, v)).edges.length - 1 - i) 0 := by
        rw [List.getD_eq_getElem _ _ (by simp [Q]; omega), List.getD_eq_getElem _ _ (by omega)]
        simp only [Q, List.getElem_reverse]; congr 1; omega
      have hed : G.edge ⟨Q.edges[i]'hi, he_eq ▸ hm⟩ =
          G.edge ⟨(S.edgePath s(u, v)).edges[(S.edgePath s(u, v)).edges.length - 1 - i]'hrev_idx, hm⟩ := by
        congr 1; exact Fin.ext he_eq
      change Joins (G.edge ⟨Q.edges[i]'hi, he_eq ▸ hm⟩) (Q.verts.getD i 0) (Q.verts.getD (i + 1) 0)
      rw [hed, hv1, hv2]; exact hj.symm
    have hQf : Q.first = S.vertMap u := by
      rw [← path_first_eq_zero hQne]
      simp only [Q, List.getElem_reverse, Nat.sub_zero]
      exact (path_last_eq_end hP.1.1).trans hl
    have hQl : Q.last = S.vertMap v := by
      rw [← path_last_eq_end hQne]
      simp only [Q, List.length_reverse, List.getElem_reverse]
      have h0 : (S.edgePath s(u, v)).verts.length - 1 - ((S.edgePath s(u, v)).verts.length - 1) = 0 := Nat.sub_self _
      exact (show (S.edgePath s(u, v)).verts[(S.edgePath s(u, v)).verts.length - 1 - ((S.edgePath s(u, v)).verts.length - 1)]'_ =
          (S.edgePath s(u, v)).verts[0]'(List.length_pos_of_ne_nil hP.1.1) by congr 1).trans ((path_first_eq_zero hP.1.1).trans hf)
    have hQin : ∀ x ∈ Q.inner, x ∈ (S.edgePath s(u, v)).inner := by
      intro x hx
      unfold Path.inner at hx ⊢
      rcases List.mem_iff_getElem.mp hx with ⟨k, hk, hget⟩
      rw [List.length_dropLast, List.length_tail] at hk
      simp only [Q, List.length_reverse] at hk
      rw [List.getElem_dropLast, List.getElem_tail] at hget
      simp only [Q, List.getElem_reverse] at hget
      rw [List.mem_iff_getElem]
      refine ⟨(S.edgePath s(u, v)).verts.length - 3 - k, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
      rw [List.getElem_dropLast, List.getElem_tail]
      have hidx : (S.edgePath s(u, v)).verts.length - 3 - k + 1 = (S.edgePath s(u, v)).verts.length - 1 - (k + 1) := by omega
      simpa only [hidx] using hget
    exact ⟨Q, hQ_in, hQf, hQl, by simp [Q, hlen2],
      fun x hx => List.mem_reverse.mp hx, hQin, fun e he => List.mem_reverse.mp he⟩

private lemma flatMap_cycle_step {G : Graph} {n : ℕ} (hn : 0 < n) (seg : Fin n → Path)
    (hseg_in : ∀ i : Fin n, (seg i).IsPathIn G {x | x < G.n} {e | e < G.m})
    (hseg_len2 : ∀ i : Fin n, 2 ≤ (seg i).verts.length)
    (hseg_chain : ∀ i : Fin n, (seg i).last = (seg ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩).first) :
    let cycV : List ℕ := (List.finRange n).flatMap fun i => (seg i).verts.dropLast
    let cycE : List ℕ := (List.finRange n).flatMap fun i => (seg i).edges
    cycV.length = cycE.length ∧ 0 < cycV.length ∧
    ∀ (k : ℕ) (hk : k < cycE.length),
      ∃ (i : Fin n) (t : ℕ) (ht : t < (seg i).edges.length),
        cycE[k]'hk = (seg i).edges[t]'ht ∧
        cycV.getD k 0 = (seg i).verts.getD t 0 ∧
        cycV.getD ((k + 1) % cycV.length) 0 = (seg i).verts.getD (t + 1) 0 := by
  intro cycV cycE
  have hlen_seg : ∀ i : Fin n, (seg i).verts.dropLast.length = (seg i).edges.length := by
    intro i; rw [List.length_dropLast]; have := (hseg_in i).2.2.1; omega
  have hlen_flat : ∀ (L : List (Fin n)),
      (L.flatMap fun i => (seg i).verts.dropLast).length = (L.flatMap fun i => (seg i).edges).length := by
    intro L; rw [List.length_flatMap, List.length_flatMap]
    congr 1; apply List.map_congr_left; intro i _; exact hlen_seg i
  have hcyc_len : cycV.length = cycE.length := hlen_flat (List.finRange n)
  have hcyc_pos : 0 < cycV.length := by
    have h0 : (⟨0, hn⟩ : Fin n) ∈ List.finRange n := List.mem_finRange _
    have hlen0 : 0 < (seg ⟨0, hn⟩).verts.dropLast.length := by
      rw [List.length_dropLast]; have := hseg_len2 ⟨0, hn⟩; omega
    have hne : cycV ≠ [] := by
      intro hnil
      have hx : (seg ⟨0, hn⟩).verts.dropLast[0]'hlen0 ∈ cycV :=
        List.mem_flatMap.mpr ⟨⟨0, hn⟩, h0, List.getElem_mem hlen0⟩
      rw [hnil] at hx; cases hx
    exact List.length_pos_of_ne_nil hne
  have haux : ∀ (L : List (Fin n)) (k : ℕ)
      (hk : k < (L.flatMap fun i => (seg i).edges).length),
      ∃ (idx : ℕ) (hidx : idx < L.length) (t : ℕ) (ht : t < (seg (L[idx]'hidx)).edges.length),
        (L.flatMap fun i => (seg i).edges)[k]'hk = (seg (L[idx]'hidx)).edges[t]'ht ∧
        (L.flatMap fun i => (seg i).verts.dropLast).getD k 0 = (seg (L[idx]'hidx)).verts.getD t 0 ∧
        (if t + 1 < (seg (L[idx]'hidx)).edges.length then
          k + 1 < (L.flatMap fun i => (seg i).edges).length ∧
          (L.flatMap fun i => (seg i).verts.dropLast).getD (k + 1) 0 = (seg (L[idx]'hidx)).verts.getD (t + 1) 0
         else if hnext : idx + 1 < L.length then
          k + 1 < (L.flatMap fun i => (seg i).edges).length ∧
          (L.flatMap fun i => (seg i).verts.dropLast).getD (k + 1) 0 = (seg (L[idx + 1]'hnext)).first
         else k + 1 = (L.flatMap fun i => (seg i).edges).length) := by
    intro L
    induction L with
    | nil => intro k hk; simp at hk
    | cons a as ih =>
      intro k hk
      simp only [List.flatMap_cons, List.length_append] at hk
      by_cases hka : k < (seg a).edges.length
      · have haEL := (hseg_in a).2.2.1
        have haDL := hlen_seg a
        refine ⟨0, by simp, k, hka, ?_, ?_, ?_⟩
        · simp only [List.flatMap_cons, List.getElem_cons_zero]; exact List.getElem_append_left hka
        · simp only [List.flatMap_cons, List.getElem_cons_zero]
          rw [List.getD_eq_getElem _ _ (by rw [List.length_append, haDL]; omega),
              List.getElem_append_left (by rw [haDL]; exact hka),
              List.getElem_dropLast,
              List.getD_eq_getElem _ _ (by omega)]
        · simp only [List.getElem_cons_zero]
          split_ifs with ht1 hnext
          · refine ⟨by simp only [List.flatMap_cons, List.length_append]; omega, ?_⟩
            simp only [List.flatMap_cons]
            rw [List.getD_eq_getElem _ _ (by rw [List.length_append, haDL]; omega),
                List.getElem_append_left (by rw [haDL]; exact ht1),
                List.getElem_dropLast,
                List.getD_eq_getElem _ _ (by omega)]
          · cases as with
            | nil => simp at hnext
            | cons b bs =>
              have hblen : 0 < (seg b).verts.dropLast.length := by
                rw [List.length_dropLast]; have := hseg_len2 b; omega
              have hbelen : 0 < (seg b).edges.length := by rw [← hlen_seg]; exact hblen
              refine ⟨by simp only [List.flatMap_cons, List.length_append]; omega, ?_⟩
              simp only [List.flatMap_cons, List.getElem_cons_succ, List.getElem_cons_zero]
              rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, haDL]; omega),
                  List.getElem_append_right (by rw [haDL]; omega)]
              have hsub0 : k + 1 - (seg a).verts.dropLast.length = 0 := by rw [haDL]; omega
              have hget0 : ((seg b).verts.dropLast ++ List.flatMap (fun i => (seg i).verts.dropLast) bs)[k + 1 - (seg a).verts.dropLast.length]'(by simp only [List.length_append]; omega) =
                  ((seg b).verts.dropLast ++ List.flatMap (fun i => (seg i).verts.dropLast) bs)[0]'(by simp only [List.length_append]; omega) := by
                congr 1
              rw [hget0, List.getElem_append_left hblen, List.getElem_dropLast]
              exact path_first_eq_zero (hseg_in b).1
          · cases as with
            | nil => simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; omega
            | cons b bs => simp at hnext
      · obtain ⟨idx, hidx, t, ht, he_eq, hv1, hv2⟩ := ih (k - (seg a).edges.length) (by omega)
        have hle := hlen_flat as
        have haDL := hlen_seg a
        refine ⟨idx + 1, by simp; omega, t, ht, ?_, ?_, ?_⟩
        · simp only [List.flatMap_cons, List.getElem_cons_succ]
          rw [List.getElem_append_right (by omega)]; exact he_eq
        · simp only [List.flatMap_cons, List.getElem_cons_succ]
          rw [List.getD_eq_getElem _ _ (by rw [List.length_append, haDL, hle]; omega),
              List.getElem_append_right (by rw [haDL]; omega)]
          have hsub : k - (seg a).verts.dropLast.length = k - (seg a).edges.length := by rw [haDL]
          rw [List.getD_eq_getElem _ _ (by rw [hle]; omega)] at hv1
          exact (show (as.flatMap fun i => (seg i).verts.dropLast)[k - (seg a).verts.dropLast.length]'(by rw [hle, haDL]; omega) =
              (as.flatMap fun i => (seg i).verts.dropLast)[k - (seg a).edges.length]'(by rw [hle]; omega) by congr 1).trans hv1
        · simp only [List.getElem_cons_succ, List.length_cons, Nat.add_lt_add_iff_right] at hv2 ⊢
          split_ifs at hv2 ⊢ with ht1 hnext
          · refine ⟨by simp only [List.flatMap_cons, List.length_append]; omega, ?_⟩
            simp only [List.flatMap_cons]
            rw [List.getD_eq_getElem _ _ (by rw [List.length_append, haDL, hle]; omega),
                List.getElem_append_right (by rw [haDL]; omega)]
            have hsub : k + 1 - (seg a).verts.dropLast.length = k - (seg a).edges.length + 1 := by rw [haDL]; omega
            rw [List.getD_eq_getElem _ _ (by rw [hle]; exact hv2.1)] at hv2
            exact (show (as.flatMap fun i => (seg i).verts.dropLast)[k + 1 - (seg a).verts.dropLast.length]'(by rw [hle, haDL]; omega) =
                (as.flatMap fun i => (seg i).verts.dropLast)[k - (seg a).edges.length + 1]'(by rw [hle]; exact hv2.1) by congr 1).trans hv2.2
          · refine ⟨by simp only [List.flatMap_cons, List.length_append]; omega, ?_⟩
            simp only [List.flatMap_cons]
            rw [List.getD_eq_getElem _ _ (by rw [List.length_append, haDL, hle]; omega),
                List.getElem_append_right (by rw [haDL]; omega)]
            have hsub : k + 1 - (seg a).verts.dropLast.length = k - (seg a).edges.length + 1 := by rw [haDL]; omega
            rw [List.getD_eq_getElem _ _ (by rw [hle]; exact hv2.1)] at hv2
            exact (show (as.flatMap fun i => (seg i).verts.dropLast)[k + 1 - (seg a).verts.dropLast.length]'(by rw [hle, haDL]; omega) =
                (as.flatMap fun i => (seg i).verts.dropLast)[k - (seg a).edges.length + 1]'(by rw [hle]; exact hv2.1) by congr 1).trans hv2.2
          · simp only [List.flatMap_cons, List.length_append]; omega
  refine ⟨hcyc_len, hcyc_pos, fun k hk => ?_⟩
  obtain ⟨idx, hidx, t, ht, he_eq, hv1, hv2⟩ := haux (List.finRange n) k hk
  have hidx' : idx < n := by simpa using hidx
  have hLget : (List.finRange n)[idx]'hidx = ⟨idx, hidx'⟩ := List.getElem_finRange _
  set i : Fin n := ⟨idx, hidx'⟩
  have ht_i : t < (seg i).edges.length := hLget ▸ ht
  refine ⟨i, t, ht_i, ?_, ?_, ?_⟩
  · simpa [cycE, hLget] using he_eq
  · simpa [cycV, hLget] using hv1
  · simp only [hLget] at hv2
    split_ifs at hv2 with ht1 hnext
    · have hmod : (k + 1) % cycV.length = k + 1 := Nat.mod_eq_of_lt (by rw [hcyc_len]; exact hv2.1)
      rw [hmod]; exact hv2.2
    · have hmod : (k + 1) % cycV.length = k + 1 := Nat.mod_eq_of_lt (by rw [hcyc_len]; exact hv2.1)
      rw [hmod, hv2.2]
      have hLnext : (List.finRange n)[idx + 1]'hnext = ⟨idx + 1, by simpa using hnext⟩ := List.getElem_finRange _
      rw [hLnext]
      have hlast_eq : (seg i).verts.getD (t + 1) 0 = (seg i).last := by
        have hEL := (hseg_in i).2.2.1
        rw [List.getD_eq_getElem _ _ (by omega : t + 1 < (seg i).verts.length),
            ← path_last_eq_end (hseg_in i).1]
        congr 1; omega
      rw [hlast_eq, hseg_chain i]
      have hfin_eq : (⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨idx + 1, by simpa using hnext⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by simpa using hnext))
      rw [hfin_eq]
    · have hmod : (k + 1) % cycV.length = 0 := by rw [hcyc_len, hv2, Nat.mod_self]
      rw [hmod]
      have h0_eq : cycV.getD 0 0 = (seg ⟨0, hn⟩).first := by
        have hfr : List.finRange n = ⟨0, hn⟩ :: (List.finRange n).tail := by
          cases hL : List.finRange n with
          | nil => have := congrArg List.length hL; simp at this; omega
          | cons a as =>
            have ha : a = ⟨0, hn⟩ := by
              have := List.getElem_finRange (n := n) (i := 0) (by simp [hL])
              simpa [hL] using this
            rw [ha]; rfl
        have h0len : 0 < (seg ⟨0, hn⟩).verts.dropLast.length := by
          rw [List.length_dropLast]; have := hseg_len2 ⟨0, hn⟩; omega
        rw [List.getD_eq_getElem _ _ hcyc_pos]
        have hcycV_eq : cycV = (seg ⟨0, hn⟩).verts.dropLast ++ ((List.finRange n).tail.flatMap fun j => (seg j).verts.dropLast) := by
          show (List.finRange n).flatMap _ = _
          conv_lhs => rw [hfr]
          rfl
        have hg0 : cycV[0]'hcyc_pos = ((seg ⟨0, hn⟩).verts.dropLast ++ ((List.finRange n).tail.flatMap fun j => (seg j).verts.dropLast))[0]'(by rw [← hcycV_eq]; exact hcyc_pos) := by
          simp only [hcycV_eq]
        rw [hg0, List.getElem_append_left h0len, List.getElem_dropLast]
        exact path_first_eq_zero (hseg_in ⟨0, hn⟩).1
      rw [h0_eq]
      have hlast_eq : (seg i).verts.getD (t + 1) 0 = (seg i).last := by
        have hEL := (hseg_in i).2.2.1
        rw [List.getD_eq_getElem _ _ (by omega : t + 1 < (seg i).verts.length),
            ← path_last_eq_end (hseg_in i).1]
        congr 1; omega
      rw [hlast_eq, hseg_chain i]
      have hidx_last : i.1 + 1 = n := by
        have : (List.finRange n).length = n := List.length_finRange
        change idx + 1 = n; omega
      have hfin_eq : (⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨0, hn⟩ :=
        Fin.ext (by change (i.1 + 1) % n = 0; rw [hidx_last, Nat.mod_self])
      rw [hfin_eq]

/-! ## Main constructors: `Wall.ofSubdivision` and `Wall.properSubwall` -/

public section

/-- Construct a `Wall G h r` (`2 ≤ h, 2 ≤ r`) from any subdivision of the elementary `h × r`-wall
in `G`, automatically building its canonical `outerBoundary` cycle. -/
noncomputable def Wall.ofSubdivision {G : Graph} {h r : ℕ} (hh : 2 ≤ h) (hr : 2 ≤ r)
    (S : Subdivision (elemWallAdj h r) (elemWallVerts h r) G) : Wall G h r := by
  classical
  let vs := elemWallOuterCycleVerts h r
  obtain ⟨hvs_pos, hvs_nd, hvs_mem, hvs_adj⟩ := elemWallOuterCycleVerts_props hh hr
  have hvs_inV : ∀ i (hi : i < vs.length), vs[i]'hi ∈ elemWallVerts h r := fun i hi =>
    elemWallOuterBoundary_subset_verts hh hr ((hvs_mem _).mp (List.getElem_mem hi))
  have hseg_ex : ∀ i : Fin vs.length,
      ∃ P : Path, P.IsPathIn G {x | x < G.n} {e | e < G.m} ∧
        P.first = S.vertMap (vs[i.1]'i.2) ∧
        P.last = S.vertMap (vs[(i.1 + 1) % vs.length]'(Nat.mod_lt _ hvs_pos)) ∧
        2 ≤ P.verts.length ∧
        (∀ x ∈ P.verts, x ∈ (S.edgePath s(vs[i.1]'i.2, vs[(i.1 + 1) % vs.length]'(Nat.mod_lt _ hvs_pos))).verts) ∧
        (∀ x ∈ P.inner, x ∈ (S.edgePath s(vs[i.1]'i.2, vs[(i.1 + 1) % vs.length]'(Nat.mod_lt _ hvs_pos))).inner) ∧
        (∀ e ∈ P.edges, e ∈ (S.edgePath s(vs[i.1]'i.2, vs[(i.1 + 1) % vs.length]'(Nat.mod_lt _ hvs_pos))).edges) :=
    fun i => oriented_subdiv_path S (hvs_inV i.1 i.2) (hvs_inV _ _) (hvs_adj i.1 i.2)
  let seg : Fin vs.length → Path := fun i => (hseg_ex i).choose
  have hseg : ∀ i : Fin vs.length,
      (seg i).IsPathIn G {x | x < G.n} {e | e < G.m} ∧
      (seg i).first = S.vertMap (vs[i.1]'i.2) ∧
      (seg i).last = S.vertMap (vs[(i.1 + 1) % vs.length]'(Nat.mod_lt _ hvs_pos)) ∧
      2 ≤ (seg i).verts.length ∧
      (∀ x ∈ (seg i).verts, x ∈ (S.edgePath s(vs[i.1]'i.2, vs[(i.1 + 1) % vs.length]'(Nat.mod_lt _ hvs_pos))).verts) ∧
      (∀ x ∈ (seg i).inner, x ∈ (S.edgePath s(vs[i.1]'i.2, vs[(i.1 + 1) % vs.length]'(Nat.mod_lt _ hvs_pos))).inner) ∧
      (∀ e ∈ (seg i).edges, e ∈ (S.edgePath s(vs[i.1]'i.2, vs[(i.1 + 1) % vs.length]'(Nat.mod_lt _ hvs_pos))).edges) :=
    fun i => (hseg_ex i).choose_spec
  let cycV : List ℕ := (List.finRange vs.length).flatMap fun i => (seg i).verts.dropLast
  let cycE : List ℕ := (List.finRange vs.length).flatMap fun i => (seg i).edges
  have hvs_len3 : 3 ≤ vs.length := by
    have h0 : elemWallCorner h r 0 ∈ vs := (hvs_mem _).mpr (elemWallCorner_mem_outerBoundary hh hr 0)
    have h1 : elemWallCorner h r 1 ∈ vs := (hvs_mem _).mpr (elemWallCorner_mem_outerBoundary hh hr 1)
    have h2 : elemWallCorner h r 2 ∈ vs := (hvs_mem _).mpr (elemWallCorner_mem_outerBoundary hh hr 2)
    have hinj := elemWallCorner_injective hh hr
    have hsub : ({elemWallCorner h r 0, elemWallCorner h r 1, elemWallCorner h r 2} : Finset ℕ) ⊆ vs.toFinset := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [List.mem_toFinset]; rcases hx with rfl | rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hinj.ne (by decide : (0 : Fin 4) ≠ 1), hinj.ne (by decide : (0 : Fin 4) ≠ 2)]),
        Finset.card_insert_of_notMem (by simp [hinj.ne (by decide : (1 : Fin 4) ≠ 2)]),
        Finset.card_singleton] at hc
    have hle := List.toFinset_card_le vs
    omega
  -- Distinct cyclic steps represent distinct unordered edges of `elemWallAdj h r`!
  have hsym_ne : ∀ i j : Fin vs.length, i ≠ j →
      s(vs[i.1]'i.2, vs[(i.1 + 1) % vs.length]'(Nat.mod_lt _ hvs_pos)) ≠
      s(vs[j.1]'j.2, vs[(j.1 + 1) % vs.length]'(Nat.mod_lt _ hvs_pos)) := by
    intro i j hij heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hvs_nd).mp h1))
    · have hi1 := (List.Nodup.getElem_inj_iff hvs_nd).mp h1
      have hi2 := (List.Nodup.getElem_inj_iff hvs_nd).mp h2
      by_cases hi : i.1 + 1 < vs.length <;> by_cases hj : j.1 + 1 < vs.length
      · rw [Nat.mod_eq_of_lt hi] at hi2; rw [Nat.mod_eq_of_lt hj] at hi1; omega
      · have hj' : j.1 = vs.length - 1 := by omega
        rw [show (j.1 + 1) % vs.length = 0 by rw [show j.1 + 1 = vs.length by omega, Nat.mod_self]] at hi1
        rw [Nat.mod_eq_of_lt hi] at hi2; omega
      · have hi' : i.1 = vs.length - 1 := by omega
        rw [show (i.1 + 1) % vs.length = 0 by rw [show i.1 + 1 = vs.length by omega, Nat.mod_self]] at hi2
        rw [Nat.mod_eq_of_lt hj] at hi1; omega
      · omega
  -- Helper: any element of `(seg i).verts.dropLast` is either `S.vertMap vs[i]` or in `(seg i).inner`!
  have hdl_cases : ∀ (i : Fin vs.length) (x : ℕ), x ∈ (seg i).verts.dropLast →
      x = S.vertMap (vs[i.1]'i.2) ∨ x ∈ (seg i).inner := by
    intro i x hx
    rcases List.mem_iff_getElem.mp hx with ⟨k, hk, hget⟩
    rw [List.length_dropLast] at hk
    rw [List.getElem_dropLast] at hget
    by_cases hk0 : k = 0
    · subst hk0
      left; exact hget.symm.trans ((path_first_eq_zero (hseg i).1.1).trans (hseg i).2.1)
    · right
      unfold Path.inner; rw [List.mem_iff_getElem]
      refine ⟨k - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
      rw [List.getElem_dropLast, List.getElem_tail]
      have : k - 1 + 1 = k := by omega
      simpa only [this] using hget
  -- Pairwise disjointness of `(seg i).verts.dropLast`:
  have hdl_disj : ∀ i j : Fin vs.length, i ≠ j →
      ∀ x ∈ (seg i).verts.dropLast, x ∉ (seg j).verts.dropLast := by
    intro i j hij x hxi hxj
    rcases hdl_cases i x hxi with hxi_eq | hin_i <;> rcases hdl_cases j x hxj with hxj_eq | hin_j
    · exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hvs_nd).mp
        (S.vertMap_inj _ (hvs_inV i.1 i.2) _ (hvs_inV j.1 j.2) (hxi_eq.symm.trans hxj_eq))))
    · exact S.inner_disjoint_verts _ (hvs_inV j.1 j.2) _ (hvs_inV _ _) (hvs_adj j.1 j.2)
        _ (hvs_inV i.1 i.2) (hxi_eq ▸ (hseg j).2.2.2.2.2.1 _ hin_j)
    · exact S.inner_disjoint_verts _ (hvs_inV i.1 i.2) _ (hvs_inV _ _) (hvs_adj i.1 i.2)
        _ (hvs_inV j.1 j.2) (hxj_eq ▸ (hseg i).2.2.2.2.2.1 _ hin_i)
    · exact S.edgePath_disjoint _ (hvs_inV i.1 i.2) _ (hvs_inV _ _) (hvs_adj i.1 i.2)
        _ (hvs_inV j.1 j.2) _ (hvs_inV _ _) (hvs_adj j.1 j.2) (hsym_ne i j hij)
        x ((hseg i).2.2.2.2.2.1 _ hin_i) ((hseg j).2.2.2.2.1 _ (List.mem_of_mem_dropLast hxj))
  -- Distinct `seg i` have disjoint edge lists (and each `(seg i).edges` is `Nodup` since `(seg i).verts` is `Nodup`!):
  have hseg_edges_nodup : ∀ i : Fin vs.length, (seg i).edges.Nodup := by
    intro i
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ heq
    by_contra hne
    have hab : a ≠ b := fun h => hne (Fin.ext h)
    obtain ⟨hma, _, hja⟩ := (hseg i).1.2.2.2.2 ⟨a, ha⟩
    obtain ⟨hmb, _, hjb⟩ := (hseg i).1.2.2.2.2 ⟨b, hb⟩
    have hed : G.edge ⟨(seg i).edges[a]'ha, hma⟩ = G.edge ⟨(seg i).edges[b]'hb, hmb⟩ := by
      congr 1; exact Fin.ext heq
    have hEL := (hseg i).1.2.2.1
    simp only [Fin.getElem_fin] at hja hjb
    rw [hed] at hja
    rw [List.getD_eq_getElem _ _ (by omega : a < (seg i).verts.length),
        List.getD_eq_getElem _ _ (by omega : a + 1 < (seg i).verts.length)] at hja
    rw [List.getD_eq_getElem _ _ (by omega : b < (seg i).verts.length),
        List.getD_eq_getElem _ _ (by omega : b + 1 < (seg i).verts.length)] at hjb
    have hnd := (hseg i).1.2.1
    rcases hja with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hjb with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have := (List.Nodup.getElem_inj_iff hnd).mp (h1.symm.trans h3); omega
    · have := (List.Nodup.getElem_inj_iff hnd).mp (h1.symm.trans h3)
      have := (List.Nodup.getElem_inj_iff hnd).mp (h2.symm.trans h4); omega
    · have := (List.Nodup.getElem_inj_iff hnd).mp (h1.symm.trans h3)
      have := (List.Nodup.getElem_inj_iff hnd).mp (h2.symm.trans h4); omega
    · have := (List.Nodup.getElem_inj_iff hnd).mp (h1.symm.trans h3); omega
  have hseg_edges_disj : ∀ i j : Fin vs.length, i ≠ j →
      ∀ e ∈ (seg i).edges, e ∉ (seg j).edges := by
    intro i j hij e hei hej
    -- If two distinct edge-paths shared an edge `e`, both endpoints of `e` would lie in BOTH edge-paths!
    -- Since `hsym_ne i j hij`, they share at most 1 branch vertex (actually ≤ 1 endpoint since `vs.length ≥ 3`),
    -- and no internal vertex, contradicting that `e` has two distinct endpoints!
    rcases List.mem_iff_getElem.mp hei with ⟨a, ha, rfl⟩
    rcases List.mem_iff_getElem.mp hej with ⟨b, hb, heq⟩
    obtain ⟨hma, _, hja⟩ := (hseg i).1.2.2.2.2 ⟨a, ha⟩
    obtain ⟨hmb, _, hjb⟩ := (hseg j).1.2.2.2.2 ⟨b, hb⟩
    have hed : G.edge ⟨(seg i).edges[a]'ha, hma⟩ = G.edge ⟨(seg j).edges[b]'hb, hmb⟩ := by
      congr 1; exact Fin.ext heq.symm
    have hELi := (hseg i).1.2.2.1; have hELj := (hseg j).1.2.2.1
    simp only [Fin.getElem_fin] at hja hjb
    rw [hed] at hja
    rw [List.getD_eq_getElem _ _ (by omega : a < (seg i).verts.length),
        List.getD_eq_getElem _ _ (by omega : a + 1 < (seg i).verts.length)] at hja
    rw [List.getD_eq_getElem _ _ (by omega : b < (seg j).verts.length),
        List.getD_eq_getElem _ _ (by omega : b + 1 < (seg j).verts.length)] at hjb
    set x1 := (seg i).verts[a]'(by omega)
    set x2 := (seg i).verts[a + 1]'(by omega)
    have hx12_ne : x1 ≠ x2 := fun h => by
      have := (List.Nodup.getElem_inj_iff (hseg i).1.2.1).mp h; omega
    have hboth_j : x1 ∈ (seg j).verts ∧ x2 ∈ (seg j).verts := by
      rcases hja with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hjb with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact ⟨by rw [← h1, h3]; exact List.getElem_mem _, by rw [← h2, h4]; exact List.getElem_mem _⟩
      · exact ⟨by rw [← h1, h3]; exact List.getElem_mem _, by rw [← h2, h4]; exact List.getElem_mem _⟩
      · exact ⟨by rw [← h2, h4]; exact List.getElem_mem _, by rw [← h1, h3]; exact List.getElem_mem _⟩
      · exact ⟨by rw [← h2, h4]; exact List.getElem_mem _, by rw [← h1, h3]; exact List.getElem_mem _⟩
    -- Neither `x1` nor `x2` can be internal to `seg i`, so `{x1, x2} = {seg i .first, seg i .last}`,
    -- and similarly `{x1, x2} = {seg j .first, seg j .last}`, contradicting `hsym_ne i j hij`!
    have hnot_in : ∀ {x : ℕ}, x ∈ (seg i).verts → x ∈ (seg j).verts →
        x = (seg i).first ∨ x = (seg i).last := by
      intro x hxi hxj
      by_contra hnot
      push Not at hnot
      rcases List.mem_iff_getElem.mp hxi with ⟨k, hk, hgk⟩
      have hk0 : 0 < k := by
        by_contra h0
        have hk0' : k = 0 := by omega
        subst hk0'
        exact hnot.1 (hgk.symm.trans (path_first_eq_zero (hseg i).1.1))
      have hkl : k + 1 < (seg i).verts.length := by
        by_contra hge; have hkeq : k = (seg i).verts.length - 1 := by omega
        exact hnot.2 ((by simpa [hkeq] using hgk : (seg i).verts[(seg i).verts.length - 1]'(by omega) = x).symm.trans
          (path_last_eq_end (hseg i).1.1))
      have hin : x ∈ (seg i).inner := by
        unfold Path.inner; rw [List.mem_iff_getElem]
        refine ⟨k - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
        rw [List.getElem_dropLast, List.getElem_tail]
        have : k - 1 + 1 = k := by omega
        simpa only [this] using hgk
      exact S.edgePath_disjoint _ (hvs_inV i.1 i.2) _ (hvs_inV _ _) (hvs_adj i.1 i.2)
        _ (hvs_inV j.1 j.2) _ (hvs_inV _ _) (hvs_adj j.1 j.2) (hsym_ne i j hij)
        x ((hseg i).2.2.2.2.2.1 _ hin) ((hseg j).2.2.2.2.1 _ hxj)
    have hnot_in_j : ∀ {x : ℕ}, x ∈ (seg i).verts → x ∈ (seg j).verts →
        x = (seg j).first ∨ x = (seg j).last := by
      intro x hxi hxj
      by_contra hnot
      push Not at hnot
      rcases List.mem_iff_getElem.mp hxj with ⟨k, hk, hgk⟩
      have hk0 : 0 < k := by
        by_contra h0
        have hk0' : k = 0 := by omega
        subst hk0'
        exact hnot.1 (hgk.symm.trans (path_first_eq_zero (hseg j).1.1))
      have hkl : k + 1 < (seg j).verts.length := by
        by_contra hge; have hkeq : k = (seg j).verts.length - 1 := by omega
        exact hnot.2 ((by simpa [hkeq] using hgk : (seg j).verts[(seg j).verts.length - 1]'(by omega) = x).symm.trans
          (path_last_eq_end (hseg j).1.1))
      have hin : x ∈ (seg j).inner := by
        unfold Path.inner; rw [List.mem_iff_getElem]
        refine ⟨k - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
        rw [List.getElem_dropLast, List.getElem_tail]
        have : k - 1 + 1 = k := by omega
        simpa only [this] using hgk
      exact S.edgePath_disjoint _ (hvs_inV j.1 j.2) _ (hvs_inV _ _) (hvs_adj j.1 j.2)
        _ (hvs_inV i.1 i.2) _ (hvs_inV _ _) (hvs_adj i.1 i.2) (hsym_ne i j hij).symm
        x ((hseg j).2.2.2.2.2.1 _ hin) ((hseg i).2.2.2.2.1 _ hxi)
    have h1i := hnot_in (List.getElem_mem _) hboth_j.1
    have h2i := hnot_in (List.getElem_mem _) hboth_j.2
    have h1j := hnot_in_j (List.getElem_mem _) hboth_j.1
    have h2j := hnot_in_j (List.getElem_mem _) hboth_j.2
    rw [(hseg i).2.1, (hseg i).2.2.1] at h1i h2i
    rw [(hseg j).2.1, (hseg j).2.2.1] at h1j h2j
    apply hsym_ne i j hij
    rcases h1i with h1a | h1a <;> rcases h2i with h2a | h2a <;>
    rcases h1j with h1b | h1b <;> rcases h2j with h2b | h2b
    · exact (hx12_ne (h1a.trans h2a.symm)).elim
    · exact (hx12_ne (h1a.trans h2a.symm)).elim
    · exact (hx12_ne (h1a.trans h2a.symm)).elim
    · exact (hx12_ne (h1a.trans h2a.symm)).elim
    · exact (hx12_ne (h1b.trans h2b.symm)).elim
    · rw [S.vertMap_inj _ (hvs_inV i.1 i.2) _ (hvs_inV j.1 j.2) (h1a.symm.trans h1b),
          S.vertMap_inj _ (hvs_inV _ _) _ (hvs_inV _ _) (h2a.symm.trans h2b)]
    · rw [S.vertMap_inj _ (hvs_inV i.1 i.2) _ (hvs_inV _ _) (h1a.symm.trans h1b),
          S.vertMap_inj _ (hvs_inV _ _) _ (hvs_inV j.1 j.2) (h2a.symm.trans h2b), Sym2.eq_swap]
    · exact (hx12_ne (h1b.trans h2b.symm)).elim
    · exact (hx12_ne (h1b.trans h2b.symm)).elim
    · rw [S.vertMap_inj _ (hvs_inV _ _) _ (hvs_inV j.1 j.2) (h1a.symm.trans h1b),
          S.vertMap_inj _ (hvs_inV i.1 i.2) _ (hvs_inV _ _) (h2a.symm.trans h2b), Sym2.eq_swap]
    · rw [S.vertMap_inj _ (hvs_inV _ _) _ (hvs_inV _ _) (h1a.symm.trans h1b),
          S.vertMap_inj _ (hvs_inV i.1 i.2) _ (hvs_inV j.1 j.2) (h2a.symm.trans h2b)]
    · exact (hx12_ne (h1b.trans h2b.symm)).elim
    · exact (hx12_ne (h1a.trans h2a.symm)).elim
    · exact (hx12_ne (h1a.trans h2a.symm)).elim
    · exact (hx12_ne (h1a.trans h2a.symm)).elim
    · exact (hx12_ne (h1a.trans h2a.symm)).elim
  obtain ⟨hcyc_len, hcyc_pos, hflat_step⟩ :=
    flatMap_cycle_step hvs_pos seg (fun i => (hseg i).1) (fun i => (hseg i).2.2.2.1)
      (fun i => (hseg i).2.2.1.trans (hseg ⟨(i.1 + 1) % vs.length, Nat.mod_lt _ hvs_pos⟩).2.1.symm)
  exact
    { subdiv := S
      outerBoundary := ⟨cycV, cycE⟩
      outerBoundary_valid := by
        refine ⟨hcyc_pos, hcyc_len.symm, ?_, ?_, ?_, ?_⟩
        · exact List.nodup_flatMap.mpr ⟨fun i _ => (hseg i).1.2.1.sublist (List.dropLast_sublist _),
            List.Pairwise.imp_of_mem (fun {i j} _ _ hij => hdl_disj i j hij) (List.nodup_finRange _)⟩
        · exact List.nodup_flatMap.mpr ⟨fun i _ => hseg_edges_nodup i,
            List.Pairwise.imp_of_mem (fun {i j} _ _ hij => hseg_edges_disj i j hij) (List.nodup_finRange _)⟩
        · intro v hv
          rcases List.mem_flatMap.mp hv with ⟨i, _, hvi⟩
          exact (hseg i).1.2.2.2.1 v (List.mem_of_mem_dropLast hvi)
        · intro ⟨k, hk⟩
          obtain ⟨i, t, ht, he_eq, hv1, hv2⟩ := hflat_step k hk
          obtain ⟨hm, _, hj⟩ := (hseg i).1.2.2.2.2 ⟨t, ht⟩
          simp only [Fin.getElem_fin] at hj
          refine ⟨he_eq ▸ hm, ?_⟩
          have hed : G.edge ⟨cycE[k]'hk, he_eq ▸ hm⟩ = G.edge ⟨(seg i).edges[t]'ht, hm⟩ := by
            congr 1; exact Fin.ext he_eq
          change Joins (G.edge ⟨cycE[k]'hk, he_eq ▸ hm⟩) (cycV.getD k 0) (cycV.getD ((k + 1) % cycV.length) 0)
          rw [hed, hv1, hv2]; exact hj
      outerBoundary_verts := fun v hv => by
        rcases List.mem_flatMap.mp hv with ⟨i, _, hvi⟩
        exact Or.inr ⟨vs[i.1]'i.2, hvs_inV i.1 i.2, vs[(i.1 + 1) % vs.length]'(Nat.mod_lt _ hvs_pos),
          hvs_inV _ _, hvs_adj i.1 i.2, (hseg i).2.2.2.2.1 v (List.mem_of_mem_dropLast hvi)⟩
      pegs_on_boundary := fun v hv => by
        have hmem : v ∈ vs := (hvs_mem v).mpr hv.1
        rcases List.mem_iff_getElem.mp hmem with ⟨idx, hidx, rfl⟩
        refine List.mem_flatMap.mpr ⟨⟨idx, hidx⟩, List.mem_finRange _, ?_⟩
        have hpos : 0 < (seg ⟨idx, hidx⟩).verts.dropLast.length := by
          rw [List.length_dropLast]; have := (hseg ⟨idx, hidx⟩).2.2.2.1; omega
        have h0 : (seg ⟨idx, hidx⟩).verts.dropLast[0]'hpos = S.vertMap (vs[idx]'hidx) := by
          rw [List.getElem_dropLast, path_first_eq_zero (hseg ⟨idx, hidx⟩).1.1, (hseg ⟨idx, hidx⟩).2.1]
        exact h0 ▸ List.getElem_mem hpos }

/-- Extract a proper `h' × r'` subwall of `W : Wall G h r` at parity-preserving shift `(r₀, j₀)`
(`r₀ % 2 = j₀ % 2`, `r₀ + h' ≤ h`, `j₀ + 2 * r' ≤ 2 * r`, `2 ≤ h'`, `2 ≤ r'`). -/
noncomputable def Wall.properSubwall {G : Graph} {h r : ℕ} (W : Wall G h r)
    (h' r' r₀ j₀ : ℕ) (hh' : 2 ≤ h') (hr' : 2 ≤ r')
    (hpar : r₀ % 2 = j₀ % 2) (hrh : r₀ + h' ≤ h) (hjr : j₀ + 2 * r' ≤ 2 * r)
    (hnc_shift : ∀ i j, i < h' → j < 2 * r' → isElemWallCorner h' r' i j = false →
      isElemWallCorner h r (r₀ + i) (j₀ + j) = false) : Wall G h' r' :=
  let shiftV : ℕ → ℕ := fun u => gridVertex (2 * r) (r₀ + u / (2 * r')) (j₀ + u % (2 * r'))
  have hshift_eq : ∀ i j, j < 2 * r' → shiftV (gridVertex (2 * r') i j) = gridVertex (2 * r) (r₀ + i) (j₀ + j) := by
    intro i j hj
    have hpos : 0 < 2 * r' := by omega
    dsimp [shiftV, gridVertex]
    rw [show i * (2 * r') + j = j + (2 * r') * i by rw [Nat.add_comm, Nat.mul_comm],
        Nat.add_mul_div_left _ _ hpos,
        Nat.div_eq_of_lt hj, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  have hshift_mem : ∀ u ∈ elemWallVerts h' r', shiftV u ∈ elemWallVerts h r := by
    intro u hu
    obtain ⟨i, j, rfl, hi, hj, hc⟩ := mem_elemWallVerts_iff.mp hu
    rw [hshift_eq i j hj]
    exact gridVertex_mem_elemWallVerts (by omega) (by omega) (hnc_shift i j hi hj hc)
  have hshift_inj : ∀ u ∈ elemWallVerts h' r', ∀ v ∈ elemWallVerts h' r', shiftV u = shiftV v → u = v := by
    intro u hu v hv heq
    obtain ⟨i₁, j₁, rfl, hi₁, hj₁, _⟩ := mem_elemWallVerts_iff.mp hu
    obtain ⟨i₂, j₂, rfl, hi₂, hj₂, _⟩ := mem_elemWallVerts_iff.mp hv
    rw [hshift_eq i₁ j₁ hj₁, hshift_eq i₂ j₂ hj₂] at heq
    obtain ⟨h1, h2⟩ := gridVertex_inj (by omega) (by omega) heq
    congr 1 <;> omega
  have hshift_adj : ∀ u ∈ elemWallVerts h' r', ∀ v ∈ elemWallVerts h' r',
      (elemWallAdj h' r').Adj u v → (elemWallAdj h r).Adj (shiftV u) (shiftV v) := by
    intro u _ v _ hadj
    rcases hadj with ⟨i₁, j₁, i₂, j₂, rfl, rfl, hi₁, hj₁, hi₂, hj₂, hc₁, hc₂, hdir⟩
    rw [hshift_eq i₁ j₁ hj₁, hshift_eq i₂ j₂ hj₂]
    refine ⟨r₀ + i₁, j₀ + j₁, r₀ + i₂, j₀ + j₂, rfl, rfl, by omega, by omega, by omega, by omega,
      hnc_shift i₁ j₁ hi₁ hj₁ hc₁, hnc_shift i₂ j₂ hi₂ hj₂ hc₂, ?_⟩
    rcases hdir with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
    · exact Or.inl ⟨rfl, by omega⟩
    · refine Or.inr ⟨rfl, ?_⟩
      rcases hs with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
  Wall.ofSubdivision hh' hr'
    { vertMap := fun u => W.subdiv.vertMap (shiftV u)
      edgePath := Sym2.lift ⟨fun u v => W.subdiv.edgePath s(shiftV u, shiftV v),
        fun u v => by simp [Sym2.eq_swap]⟩
      vertMap_lt := fun u hu => W.subdiv.vertMap_lt _ (hshift_mem u hu)
      vertMap_inj := fun u hu v hv heq =>
        hshift_inj u hu v hv (W.subdiv.vertMap_inj _ (hshift_mem u hu) _ (hshift_mem v hv) heq)
      edgePath_valid := fun u hu v hv hadj =>
        W.subdiv.edgePath_valid _ (hshift_mem u hu) _ (hshift_mem v hv) (hshift_adj u hu v hv hadj)
      edgePath_disjoint := fun u₁ hu₁ v₁ hv₁ h1 u₂ hu₂ v₂ hv₂ h2 hne x hx => by
        have hne' : s(shiftV u₁, shiftV v₁) ≠ s(shiftV u₂, shiftV v₂) := by
          intro heq; apply hne
          rcases Sym2.eq_iff.mp heq with ⟨a, b⟩ | ⟨a, b⟩
          · rw [hshift_inj u₁ hu₁ u₂ hu₂ a, hshift_inj v₁ hv₁ v₂ hv₂ b]
          · rw [hshift_inj u₁ hu₁ v₂ hv₂ a, hshift_inj v₁ hv₁ u₂ hu₂ b, Sym2.eq_swap]
        exact W.subdiv.edgePath_disjoint _ (hshift_mem u₁ hu₁) _ (hshift_mem v₁ hv₁) (hshift_adj u₁ hu₁ v₁ hv₁ h1)
          _ (hshift_mem u₂ hu₂) _ (hshift_mem v₂ hv₂) (hshift_adj u₂ hu₂ v₂ hv₂ h2) hne' x hx
      inner_disjoint_verts := fun u hu v hv hadj w hw hx =>
        W.subdiv.inner_disjoint_verts _ (hshift_mem u hu) _ (hshift_mem v hv) (hshift_adj u hu v hv hadj)
          _ (hshift_mem w hw) hx }

lemma Wall.properSubwall_isProperSubwall {G : Graph} {h r : ℕ} (W : Wall G h r)
    (h' r' r₀ j₀ : ℕ) (hh' : 2 ≤ h') (hr' : 2 ≤ r')
    (hpar : r₀ % 2 = j₀ % 2) (hrh : r₀ + h' ≤ h) (hjr : j₀ + 2 * r' ≤ 2 * r)
    (hnc_shift : ∀ i j, i < h' → j < 2 * r' → isElemWallCorner h' r' i j = false →
      isElemWallCorner h r (r₀ + i) (j₀ + j) = false) :
    (W.properSubwall h' r' r₀ j₀ hh' hr' hpar hrh hjr hnc_shift).IsProperSubwall W := by
  have hshift_eq : ∀ i j, j < 2 * r' →
      gridVertex (2 * r) (r₀ + gridVertex (2 * r') i j / (2 * r')) (j₀ + gridVertex (2 * r') i j % (2 * r')) =
        gridVertex (2 * r) (r₀ + i) (j₀ + j) := by
    intro i j hj
    have hpos : 0 < 2 * r' := by omega
    dsimp [gridVertex]
    rw [show i * (2 * r') + j = j + (2 * r') * i by rw [Nat.add_comm, Nat.mul_comm],
        Nat.add_mul_div_left _ _ hpos,
        Nat.div_eq_of_lt hj, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  refine ⟨r₀, j₀, hpar, hrh, hjr, ?_, ?_⟩
  · intro i j hi hj hc
    refine ⟨hnc_shift i j hi hj hc, ?_⟩
    change W.subdiv.vertMap _ = _
    dsimp only
    rw [hshift_eq i j hj]
  · intro i₁ j₁ i₂ j₂ he
    change W.subdiv.edgePath s(_, _) = _
    dsimp only
    rw [hshift_eq i₁ j₁ he.2.1, hshift_eq i₂ j₂ he.2.2.2.1]

lemma Wall.properSubwall_vertMap {G : Graph} {h r : ℕ} (W : Wall G h r)
    (h' r' r₀ j₀ : ℕ) (hh' : 2 ≤ h') (hr' : 2 ≤ r')
    (hpar : r₀ % 2 = j₀ % 2) (hrh : r₀ + h' ≤ h) (hjr : j₀ + 2 * r' ≤ 2 * r)
    (hnc_shift : ∀ i j, i < h' → j < 2 * r' → isElemWallCorner h' r' i j = false →
      isElemWallCorner h r (r₀ + i) (j₀ + j) = false)
    {i j : ℕ} (hj : j < 2 * r') :
    (W.properSubwall h' r' r₀ j₀ hh' hr' hpar hrh hjr hnc_shift).subdiv.vertMap
      (gridVertex (2 * r') i j) = W.subdiv.vertMap (gridVertex (2 * r) (r₀ + i) (j₀ + j)) := by
  change W.subdiv.vertMap _ = _
  dsimp only [gridVertex]
  have hpos : 0 < 2 * r' := by omega
  rw [show i * (2 * r') + j = j + (2 * r') * i by rw [Nat.add_comm]; congr 1; exact Nat.mul_comm _ _,
      Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hj, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

lemma Wall.properSubwall_edgePath {G : Graph} {h r : ℕ} (W : Wall G h r)
    (h' r' r₀ j₀ : ℕ) (hh' : 2 ≤ h') (hr' : 2 ≤ r')
    (hpar : r₀ % 2 = j₀ % 2) (hrh : r₀ + h' ≤ h) (hjr : j₀ + 2 * r' ≤ 2 * r)
    (hnc_shift : ∀ i j, i < h' → j < 2 * r' → isElemWallCorner h' r' i j = false →
      isElemWallCorner h r (r₀ + i) (j₀ + j) = false)
    {i₁ j₁ i₂ j₂ : ℕ} (hj₁ : j₁ < 2 * r') (hj₂ : j₂ < 2 * r') :
    (W.properSubwall h' r' r₀ j₀ hh' hr' hpar hrh hjr hnc_shift).subdiv.edgePath
      s(gridVertex (2 * r') i₁ j₁, gridVertex (2 * r') i₂ j₂) =
    W.subdiv.edgePath s(gridVertex (2 * r) (r₀ + i₁) (j₀ + j₁), gridVertex (2 * r) (r₀ + i₂) (j₀ + j₂)) := by
  change W.subdiv.edgePath s(_, _) = _
  have hsh : ∀ i j, j < 2 * r' →
      gridVertex (2 * r) (r₀ + gridVertex (2 * r') i j / (2 * r')) (j₀ + gridVertex (2 * r') i j % (2 * r')) =
        gridVertex (2 * r) (r₀ + i) (j₀ + j) := by
    intro i j hj
    have hpos : 0 < 2 * r' := by omega
    dsimp only [gridVertex]
    rw [show i * (2 * r') + j = j + (2 * r') * i by rw [Nat.add_comm]; congr 1; exact Nat.mul_comm _ _,
        Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hj, Nat.zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  dsimp only
  rw [hsh i₁ j₁ hj₁, hsh i₂ j₂ hj₂]

/-- The underlying subdivision of `Wall.ofSubdivision hh hr S` is `S` itself. -/
theorem Wall.ofSubdivision_subdiv {G : Graph} {h r : ℕ} (hh : 2 ≤ h) (hr : 2 ≤ r)
    (S : Subdivision (elemWallAdj h r) (elemWallVerts h r) G) :
    (Wall.ofSubdivision hh hr S).subdiv = S := by
  unfold Wall.ofSubdivision; rfl

end

end MinorDecomp
