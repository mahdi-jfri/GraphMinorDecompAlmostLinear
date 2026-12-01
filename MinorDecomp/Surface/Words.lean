module

public import MinorDecomp.Surface.Lemma101Hyps

/-!
# Surface words: appending a letter

The proof of Lemma 10.1 (`lem:r5g-local`, Section 10) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026), adds one letter to the word of the current surface at each hit. This file collects what the
proof uses about it:

* the Euler characteristic, the orientability and the number of column blocks of `W ++ W'`;
* the pairs of the mesh of `W ++ W'` are those of `W`, then those of `W'` shifted by the columns of
  `W` (`surfaceWordPairs_append`);
* the pairs of a word form a perfect matching of its columns (`isPartialMatching_surfaceWordPairs`,
  `surfaceWordPairs_cover`);
* the paths of a letter: for a letter linkage of width `r` and `M` chosen paths
  per family, the pairs of the mesh block of the letter, read through the column map `letterCol`,
  are the pairs of the chosen paths (`letterCol_pairs`), and `letterCol` is increasing.
-/

namespace MinorDecomp

public section

namespace SurfaceWord

theorem numHandles_append (W W' : SurfaceWord) :
    (W ++ W').numHandles = W.numHandles + W'.numHandles :=
  List.count_append ..

theorem numCrosscaps_append (W W' : SurfaceWord) :
    (W ++ W').numCrosscaps = W.numCrosscaps + W'.numCrosscaps :=
  List.count_append ..

theorem blockCount_append (W W' : SurfaceWord) :
    (W ++ W').blockCount = W.blockCount + W'.blockCount := by
  simp only [blockCount, numHandles_append, numCrosscaps_append]
  ring

/-- Gluing the surfaces of `W` and `W'` along a disk: `χ(W W') = χ(W) + χ(W') - 2`. -/
theorem eulerChar_append (W W' : SurfaceWord) :
    (W ++ W').eulerChar = W.eulerChar + W'.eulerChar - 2 := by
  simp only [eulerChar, eulerGenus, numHandles_append, numCrosscaps_append]
  push_cast
  ring

theorem isOrientable_append (W W' : SurfaceWord) :
    (W ++ W').isOrientable = (W.isOrientable && W'.isOrientable) := by
  simp only [isOrientable, numCrosscaps_append]
  cases W.numCrosscaps <;> cases W'.numCrosscaps <;> simp

theorem blockCount_singleton (ℓ : SurfaceLetter) : blockCount [ℓ] = 2 * letterFamilies ℓ := by
  cases ℓ <;> rfl

end SurfaceWord

/-- Shift both entries of a pair by `off`. -/
@[expose] def shiftPair (off : ℕ) (q : ℕ × ℕ) : ℕ × ℕ :=
  (off + q.1, off + q.2)

theorem surfaceWordPairsAux_eq_map (W : SurfaceWord) (M off : ℕ) :
    surfaceWordPairsAux W M off = (surfaceWordPairs W M).map (shiftPair off) := by
  unfold surfaceWordPairs
  induction W generalizing off with
  | nil => rfl
  | cons x rest ih =>
    cases x
    · simp only [surfaceWordPairsAux, List.map_append, List.map_map]
      rw [ih (off + 4 * M), ih (0 + 4 * M), List.map_map]
      congr 1
      · congr 1
        · refine List.map_congr_left fun j hj => ?_
          simp only [List.mem_range] at hj
          simp only [Function.comp, shiftPair, Prod.mk.injEq]
          omega
        · refine List.map_congr_left fun j hj => ?_
          simp only [List.mem_range] at hj
          simp only [Function.comp, shiftPair, Prod.mk.injEq]
          omega
      · refine List.map_congr_left fun q _ => ?_
        simp only [Function.comp, shiftPair, Prod.mk.injEq]
        omega
    · simp only [surfaceWordPairsAux, List.map_append, List.map_map]
      rw [ih (off + 2 * M), ih (0 + 2 * M), List.map_map]
      congr 1
      · refine List.map_congr_left fun j _ => ?_
        simp only [Function.comp, shiftPair, Prod.mk.injEq]
        omega
      · refine List.map_congr_left fun q _ => ?_
        simp only [Function.comp, shiftPair, Prod.mk.injEq]
        omega

private theorem surfaceWordPairsAux_append (W W' : SurfaceWord) (M off : ℕ) :
    surfaceWordPairsAux (W ++ W') M off =
      surfaceWordPairsAux W M off ++ surfaceWordPairsAux W' M (off + W.blockCount * M) := by
  induction W generalizing off with
  | nil => simp [surfaceWordPairsAux, SurfaceWord.blockCount, SurfaceWord.numHandles,
      SurfaceWord.numCrosscaps]
  | cons x rest ih =>
    cases x
    · simp only [List.cons_append, surfaceWordPairsAux, ih, List.append_assoc,
        SurfaceWord.blockCount_cons_handle]
      rw [show off + 4 * M + SurfaceWord.blockCount rest * M =
        off + (SurfaceWord.blockCount rest + 4) * M by ring]
    · simp only [List.cons_append, surfaceWordPairsAux, ih, List.append_assoc,
        SurfaceWord.blockCount_cons_crosscap]
      rw [show off + 2 * M + SurfaceWord.blockCount rest * M =
        off + (SurfaceWord.blockCount rest + 2) * M by ring]

/-- The pairs of the mesh of `W ++ W'`: those of `W`, then those of `W'` shifted by the columns
of `W`. -/
theorem surfaceWordPairs_append (W W' : SurfaceWord) (M : ℕ) :
    surfaceWordPairs (W ++ W') M =
      surfaceWordPairs W M ++ (surfaceWordPairs W' M).map (shiftPair (W.blockCount * M)) := by
  unfold surfaceWordPairs
  rw [surfaceWordPairsAux_append, surfaceWordPairsAux_eq_map W' M (0 + W.blockCount * M),
    Nat.zero_add]
  rfl

private theorem surfaceWordPairsAux_length (W : SurfaceWord) (M off : ℕ) :
    2 * (surfaceWordPairsAux W M off).length = W.blockCount * M := by
  induction W generalizing off with
  | nil => simp [surfaceWordPairsAux, SurfaceWord.blockCount, SurfaceWord.numHandles,
      SurfaceWord.numCrosscaps]
  | cons x rest ih =>
    cases x
    · simp only [surfaceWordPairsAux, List.length_append, List.length_map, List.length_range,
        SurfaceWord.blockCount_cons_handle]
      rw [Nat.mul_add, ih, Nat.add_mul]
      ring
    · simp only [surfaceWordPairsAux, List.length_append, List.length_map, List.length_range,
        SurfaceWord.blockCount_cons_crosscap]
      rw [Nat.mul_add, ih, Nat.add_mul]
      ring

theorem surfaceWordPairs_length (W : SurfaceWord) (M : ℕ) :
    2 * (surfaceWordPairs W M).length = W.blockCount * M :=
  surfaceWordPairsAux_length W M 0

private theorem surfaceWordPairsAux_bounds (W : SurfaceWord) (M off : ℕ) :
    ∀ q ∈ surfaceWordPairsAux W M off,
      off ≤ q.1 ∧ q.1 < off + W.blockCount * M ∧ off ≤ q.2 ∧ q.2 < off + W.blockCount * M := by
  induction W generalizing off with
  | nil => simp [surfaceWordPairsAux]
  | cons x rest ih =>
    cases x
    · intro q hq
      rw [SurfaceWord.blockCount_cons_handle, Nat.add_mul]
      simp only [surfaceWordPairsAux, List.mem_append, List.mem_map, List.mem_range] at hq
      rcases hq with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | hq
      · dsimp only; omega
      · dsimp only; omega
      · have := ih (off + 4 * M) q hq
        omega
    · intro q hq
      rw [SurfaceWord.blockCount_cons_crosscap, Nat.add_mul]
      simp only [surfaceWordPairsAux, List.mem_append, List.mem_map, List.mem_range] at hq
      rcases hq with ⟨j, hj, rfl⟩ | hq
      · dsimp only; omega
      · have := ih (off + 2 * M) q hq
        omega

theorem surfaceWordPairs_lt (W : SurfaceWord) (M : ℕ) :
    ∀ q ∈ surfaceWordPairs W M, q.1 < W.blockCount * M ∧ q.2 < W.blockCount * M := by
  intro q hq
  have := surfaceWordPairsAux_bounds W M 0 q hq
  omega

private theorem surfaceWordPairsAux_cover (W : SurfaceWord) (M off : ℕ) :
    ∀ x, off ≤ x → x < off + W.blockCount * M →
      ∃ q ∈ surfaceWordPairsAux W M off, q.1 = x ∨ q.2 = x := by
  induction W generalizing off with
  | nil => intro x h1 h2; simp [SurfaceWord.blockCount, SurfaceWord.numHandles,
      SurfaceWord.numCrosscaps] at h2; omega
  | cons l rest ih =>
    cases l
    · intro x h1 h2
      rw [SurfaceWord.blockCount_cons_handle, Nat.add_mul] at h2
      simp only [surfaceWordPairsAux, List.mem_append, List.mem_map, List.mem_range]
      by_cases ha : x < off + M
      · exact ⟨_, Or.inl (Or.inl ⟨x - off, by omega, rfl⟩), Or.inl (by dsimp only; omega)⟩
      by_cases hb : x < off + 2 * M
      · exact ⟨_, Or.inl (Or.inr ⟨x - off - M, by omega, rfl⟩), Or.inl (by dsimp only; omega)⟩
      by_cases hc : x < off + 3 * M
      · exact ⟨_, Or.inl (Or.inl ⟨off + 3 * M - 1 - x, by omega, rfl⟩),
          Or.inr (by dsimp only; omega)⟩
      by_cases hd : x < off + 4 * M
      · exact ⟨_, Or.inl (Or.inr ⟨off + 4 * M - 1 - x, by omega, rfl⟩),
          Or.inr (by dsimp only; omega)⟩
      obtain ⟨q, hq, hx⟩ := ih (off + 4 * M) x (by omega) (by omega)
      exact ⟨q, Or.inr hq, hx⟩
    · intro x h1 h2
      rw [SurfaceWord.blockCount_cons_crosscap, Nat.add_mul] at h2
      simp only [surfaceWordPairsAux, List.mem_append, List.mem_map, List.mem_range]
      by_cases ha : x < off + M
      · exact ⟨_, Or.inl ⟨x - off, by omega, rfl⟩, Or.inl (by dsimp only; omega)⟩
      by_cases hb : x < off + 2 * M
      · exact ⟨_, Or.inl ⟨x - off - M, by omega, rfl⟩, Or.inr (by dsimp only; omega)⟩
      obtain ⟨q, hq, hx⟩ := ih (off + 2 * M) x (by omega) (by omega)
      exact ⟨q, Or.inr hq, hx⟩

/-- Every column of the mesh of `W` lies in a pair. -/
theorem surfaceWordPairs_cover (W : SurfaceWord) (M : ℕ) :
    ∀ x < W.blockCount * M, ∃ q ∈ surfaceWordPairs W M, q.1 = x ∨ q.2 = x := fun x hx =>
  surfaceWordPairsAux_cover W M 0 x (Nat.zero_le _) (by omega)

/-- A list of length `n` that contains every number below `n` has no repeated entry. -/
private theorem nodup_of_length_of_cover {l : List ℕ} {n : ℕ} (hlen : l.length = n)
    (hcov : ∀ x < n, x ∈ l) : l.Nodup := by
  have hsub : (List.range n).Subperm l :=
    (List.nodup_range).subperm fun x hx => hcov x (List.mem_range.mp hx)
  have hperm := hsub.perm_of_length_le (by simp [hlen])
  exact hperm.nodup_iff.mp List.nodup_range

/-- The pairs of the mesh of `W` form a perfect matching of its `W.blockCount * M` columns. -/
theorem isPartialMatching_surfaceWordPairs (W : SurfaceWord) (M : ℕ) :
    IsPartialMatching (W.blockCount * M) (surfaceWordPairs W M) := by
  have hnd : ((surfaceWordPairs W M).flatMap fun q => [q.1, q.2]).Nodup := by
    refine nodup_of_length_of_cover (n := W.blockCount * M) ?_ fun x hx => ?_
    · rw [← surfaceWordPairs_length W M]
      induction surfaceWordPairs W M with
      | nil => rfl
      | cons q rest ih => simp only [List.flatMap_cons, List.length_append, ih]; simp; ring
    · obtain ⟨q, hq, hx⟩ := surfaceWordPairs_cover W M x hx
      refine List.mem_flatMap.mpr ⟨q, hq, ?_⟩
      rcases hx with rfl | rfl <;> simp
  refine ⟨fun q hq => ⟨(surfaceWordPairs_lt W M q hq).1, (surfaceWordPairs_lt W M q hq).2, ?_⟩,
    hnd⟩
  have := (List.nodup_flatMap.mp hnd).1 q hq
  simpa using this

/-! ## The paths of a letter -/

/-- Column `x` of the mesh block of the letter `ℓ` (with `M` columns per end block), read as a
radial path index of a letter linkage of width `r` whose path `t` of family `φ` is path `sel φ t` of
the family. For the handle `ABA^RB^R` the ends of family `A` come first, then those of `B`, then the
other ends of `A` and of `B` in reverse order. -/
@[expose] def letterCol (ℓ : SurfaceLetter) (M r : ℕ) (sel : ℕ → ℕ → ℕ) (x : ℕ) : ℕ :=
  match ℓ with
  | .crosscap => if x < M then sel 0 x else r + sel 0 (x - M)
  | .handle =>
    if x < M then sel 0 x
    else if x < 2 * M then r + sel 1 (x - M)
    else if x < 3 * M then 3 * r - 1 - sel 0 (3 * M - 1 - x)
    else 4 * r - 1 - sel 1 (4 * M - 1 - x)

/-- The position in a letter linkage of width `r` of path `k`: path `k mod M` of family
`k / M`. -/
@[expose] def railPos (M r : ℕ) (sel : ℕ → ℕ → ℕ) (k : ℕ) : ℕ :=
  k / M * r + sel (k / M) (k % M)

/-- The pairs of the mesh block of a letter, read through `letterCol`, are the pairs of the paths
of the letter linkage, in the order of `railPos`. -/
theorem letterCol_pairs (ℓ : SurfaceLetter) {M r : ℕ} {sel : ℕ → ℕ → ℕ}
    (hsel : ∀ φ t, sel φ t < r) :
    (surfaceWordPairs [ℓ] M).map (fun q => (letterCol ℓ M r sel q.1, letterCol ℓ M r sel q.2)) =
      (List.range (letterFamilies ℓ * M)).map
        (fun k => (surfaceWordPairs [ℓ] r).getD (railPos M r sel k) (0, 0)) := by
  cases ℓ
  · -- The handle.
    simp only [surfaceWordPairs, surfaceWordPairsAux, List.append_nil, letterFamilies]
    refine List.ext_getElem (by simp; ring) fun k hk₁ hk₂ => ?_
    simp only [List.length_map, List.length_range] at hk₂
    rw [List.getElem_map, List.getElem_map, List.getElem_range]
    have hr := hsel 0 0
    by_cases hkM : k < M
    · rw [List.getElem_append_left (by simpa using hkM), List.getElem_map, List.getElem_range]
      have hpos : railPos M r sel k = sel 0 k := by
        simp [railPos, Nat.div_eq_of_lt hkM, Nat.mod_eq_of_lt hkM]
      have h0 := hsel 0 k
      rw [hpos, List.getD_eq_getElem _ _ (by simp; omega),
        List.getElem_append_left (by simpa using h0), List.getElem_map, List.getElem_range]
      simp only [letterCol, Prod.mk.injEq, Nat.zero_add]
      have : 3 * M - 1 - (3 * M - 1 - k) = k := by omega
      rw [this]
      constructor <;> split_ifs <;> omega
    · rw [List.getElem_append_right (by simpa using hkM), List.getElem_map, List.getElem_range]
      simp only [List.length_map, List.length_range]
      have hdiv : k / M = 1 := by
        rw [Nat.div_eq_iff (by omega)]; constructor <;> omega
      have hmod : k % M = k - M := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hpos : railPos M r sel k = r + sel 1 (k - M) := by
        simp [railPos, hdiv, hmod]
      have h1 := hsel 1 (k - M)
      rw [hpos, List.getD_eq_getElem _ _ (by simp; omega),
        List.getElem_append_right (by simp), List.getElem_map, List.getElem_range]
      simp only [List.length_map, List.length_range, letterCol, Prod.mk.injEq, Nat.zero_add]
      have e1 : M + (k - M) - M = k - M := by omega
      have e2 : 4 * M - 1 - (4 * M - 1 - (k - M)) = k - M := by omega
      rw [e1, e2]
      constructor <;> split_ifs <;> omega
  · -- The crosscap.
    simp only [surfaceWordPairs, surfaceWordPairsAux, List.append_nil, letterFamilies]
    refine List.ext_getElem (by simp) fun k hk₁ hk₂ => ?_
    simp only [List.length_map, List.length_range, Nat.one_mul] at hk₂
    rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_map,
      List.getElem_range]
    have hpos : railPos M r sel k = sel 0 k := by
      simp [railPos, Nat.div_eq_of_lt hk₂, Nat.mod_eq_of_lt hk₂]
    have h0 := hsel 0 k
    rw [hpos, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
    simp only [letterCol, Prod.mk.injEq, Nat.zero_add]
    have e1 : M + k - M = k := by omega
    rw [e1]
    constructor <;> split_ifs <;> omega

/-- `letterCol` is increasing on the columns of the letter, and its values are radial path indices
of the letter linkage. -/
theorem letterCol_strictMono (ℓ : SurfaceLetter) {M r : ℕ} {sel : ℕ → ℕ → ℕ}
    (hsel : ∀ φ t, sel φ t < r)
    (hmono : ∀ φ t u, t < u → u < M → sel φ t < sel φ u) {x y : ℕ} (hxy : x < y)
    (hy : y < SurfaceWord.blockCount [ℓ] * M) :
    letterCol ℓ M r sel x < letterCol ℓ M r sel y := by
  have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) (hsel 0 0)
  cases ℓ
  · rw [SurfaceWord.blockCount_singleton] at hy
    simp only [letterFamilies] at hy
    simp only [letterCol]
    have h1 := hsel 0 x
    have h2 := hsel 0 y
    have h3 := hsel 1 (x - M)
    have h4 := hsel 1 (y - M)
    have h5 := hsel 0 (3 * M - 1 - x)
    have h6 := hsel 0 (3 * M - 1 - y)
    have h7 := hsel 1 (4 * M - 1 - x)
    have h8 := hsel 1 (4 * M - 1 - y)
    split_ifs <;>
      first
      | omega
      | (have := hmono 0 x y hxy (by omega); omega)
      | (have := hmono 1 (x - M) (y - M) (by omega) (by omega); omega)
      | (have := hmono 0 (3 * M - 1 - y) (3 * M - 1 - x) (by omega) (by omega); omega)
      | (have := hmono 1 (4 * M - 1 - y) (4 * M - 1 - x) (by omega) (by omega); omega)
  · rw [SurfaceWord.blockCount_singleton] at hy
    simp only [letterFamilies] at hy
    simp only [letterCol]
    have h1 := hsel 0 x
    have h2 := hsel 0 y
    have h3 := hsel 0 (x - M)
    have h4 := hsel 0 (y - M)
    split_ifs <;>
      first
      | omega
      | (have := hmono 0 x y hxy (by omega); omega)
      | (have := hmono 0 (x - M) (y - M) (by omega) (by omega); omega)

theorem letterCol_lt (ℓ : SurfaceLetter) {M r : ℕ} {sel : ℕ → ℕ → ℕ}
    (hsel : ∀ φ t, sel φ t < r) (x : ℕ) :
    letterCol ℓ M r sel x < SurfaceWord.blockCount [ℓ] * r := by
  cases ℓ
  · have h1 := hsel 0 x
    have h3 := hsel 1 (x - M)
    simp only [letterCol, SurfaceWord.blockCount_singleton, letterFamilies]
    split_ifs <;> omega
  · have h1 := hsel 0 x
    have h3 := hsel 0 (x - M)
    simp only [letterCol, SurfaceWord.blockCount_singleton, letterFamilies]
    split_ifs <;> omega

/-- The paths sit at distinct positions of the letter linkage. -/
theorem railPos_injOn (ℓ : SurfaceLetter) {M r : ℕ} {sel : ℕ → ℕ → ℕ}
    (hsel : ∀ φ t, sel φ t < r)
    (hmono : ∀ φ t u, t < u → u < M → sel φ t < sel φ u) {k k' : ℕ}
    (hk : k < letterFamilies ℓ * M)
    (h : railPos M r sel k = railPos M r sel k') : k = k' := by
  have hM : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · simp [h0] at hk
    · exact h0
  unfold railPos at h
  have hq : k / M = k' / M := by
    have h1 := hsel (k / M) (k % M)
    have h2 := hsel (k' / M) (k' % M)
    rcases Nat.lt_trichotomy (k / M) (k' / M) with hlt | heq | hgt
    · have : (k / M + 1) * r ≤ k' / M * r := Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul] at this
      omega
    · exact heq
    · have : (k' / M + 1) * r ≤ k / M * r := Nat.mul_le_mul_right _ hgt
      rw [Nat.add_mul] at this
      omega
  rw [hq] at h
  have hsel_eq : sel (k' / M) (k % M) = sel (k' / M) (k' % M) := by omega
  have hmod : k % M = k' % M := by
    rcases Nat.lt_trichotomy (k % M) (k' % M) with hlt | heq | hgt
    · have := hmono (k' / M) _ _ hlt (Nat.mod_lt _ hM); omega
    · exact heq
    · have := hmono (k' / M) _ _ hgt (Nat.mod_lt _ hM); omega
  rw [← Nat.div_add_mod k, ← Nat.div_add_mod k', hq, hmod]

theorem railPos_lt (ℓ : SurfaceLetter) {M r : ℕ} {sel : ℕ → ℕ → ℕ}
    (hsel : ∀ φ t, sel φ t < r) {k : ℕ} (hk : k < letterFamilies ℓ * M) :
    railPos M r sel k < (surfaceWordPairs [ℓ] r).length := by
  have hlen := surfaceWordPairs_length [ℓ] r
  rw [SurfaceWord.blockCount_singleton] at hlen
  have hM : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · simp [h0] at hk
    · exact h0
  have hdiv : k / M < letterFamilies ℓ := by
    rw [Nat.div_lt_iff_lt_mul hM]; linarith
  have h1 := hsel (k / M) (k % M)
  unfold railPos
  have : (k / M + 1) * r ≤ letterFamilies ℓ * r := Nat.mul_le_mul_right _ hdiv
  rw [Nat.add_mul] at this
  nlinarith

end

end MinorDecomp
