module

public import MinorDecomp.Nest.Lemma107LetterHandleSetup
import all MinorDecomp.Nest.Lemma107PlanarTop
import MinorDecomp.Wram.FastArithHook

/-!
# The input of Lemma 10.7 for one handle, in the form of the restriction

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) gets the two families of a
handle as one linkage `L` on the radial paths `P`. Path `j` of family `A` joins the radial path of
block position `j` to the radial path of block position `3r - 1 - j`, and path `j` of family `B`
joins position `r + j` to position `4r - 1 - j`. The paths agree with their radial paths outside the
cycle `C_c`. The gap radial paths of the opening come after all four blocks.

Here we read the facts that the restriction needs off this input: around the society the radial
paths come in the order of `letterHandleAll` (`letterHandle_all_eq`), they are disjoint and in
cyclic order, and the paths of both families are disjoint paths of the linkage that end on their two
radial paths.
-/

namespace MinorDecomp

@[expose] public section

section Blk

variable {K r : ℕ} (blk : Fin ((BandKind.letter .handle).blocks * r) → Fin K)

/-- The radial path pairs of a handle: the `X` radial path `j` of `A` with its `Y` radial path `j`,
then the same for `B`. -/
theorem letterHandle_bandRayPairs :
    bandRayPairs (.letter .handle) r blk =
      (List.finRange r).map (fun j => ((letterHBlkX blk 0 j).1, (letterHBlkY blk 0 j).1)) ++
      (List.finRange r).map (fun j => ((letterHBlkX blk 1 j).1, (letterHBlkY blk 1 j).1)) := by
  unfold bandRayPairs
  rw [letterHandle_pairs, List.map_append, List.map_map, List.map_map]
  congr 1
  · apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    have h3 : i < (BandKind.letter .handle).blocks * r := by rw [letterHandle_blocks]; wr_omega
    have h4 : 3 * r - 1 - i < (BandKind.letter .handle).blocks * r := by
      rw [letterHandle_blocks]; wr_omega
    simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, Function.comp_apply,
      blkIdx, h3, h4, ↓reduceDIte, letterHBlkX, letterHBlkY]
    congr 3
    simp
  · apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    have h3 : r + i < (BandKind.letter .handle).blocks * r := by rw [letterHandle_blocks]; wr_omega
    have h4 : 4 * r - 1 - i < (BandKind.letter .handle).blocks * r := by
      rw [letterHandle_blocks]; wr_omega
    simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, Function.comp_apply,
      blkIdx, h3, h4, ↓reduceDIte, letterHBlkX, letterHBlkY]
    congr 3
    simp

/-- A handle of width `r` has `2r` pairs. -/
theorem letterHandle_pairs_len : (bandRayPairs (.letter .handle) r blk).length = 2 * r := by
  rw [letterHandle_bandRayPairs]; simp; wr_omega

/-- Pair `φ r + j` of a handle joins the `X` radial path `j` of family `φ` to its `Y` radial path
`j`. -/
theorem letterHandle_pair_get (φ : Fin 2) (j : Fin r)
    (h : φ.1 * r + j.1 < (bandRayPairs (.letter .handle) r blk).length) :
    (bandRayPairs (.letter .handle) r blk)[φ.1 * r + j.1] =
      ((letterHBlkX blk φ j).1, (letterHBlkY blk φ j).1) := by
  rw [List.getElem_of_eq (letterHandle_bandRayPairs blk)]
  have hj := j.2
  rcases (show φ = 0 ∨ φ = 1 by wr_omega) with rfl | rfl
  · rw [List.getElem_append_left (by simp only [List.length_map, List.length_finRange]; wr_omega)]
    simp
  · rw [List.getElem_append_right (by simp only [List.length_map, List.length_finRange]; wr_omega)]
    simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
    congr 3
    all_goals ext; simp

/-- The radial path indices of a handle in index order: the four blocks, then the gap radial paths.
-/
def letterHandleIdx {g : ℕ} (gp : Fin g → Fin K) (t : Fin (4 * r + g)) : Fin K :=
  if h : t.1 < 4 * r then blk ⟨t.1, by rw [letterHandle_blocks]; exact h⟩
  else gp ⟨t.1 - 4 * r, by have := t.2; wr_omega⟩

/-- The radial path indices of a handle come in increasing order. -/
theorem letterHandleIdx_strictMono (hblk : StrictMono blk) {g : ℕ} {gp : Fin g → Fin K}
    (hgp : StrictMono gp) (hin : ∀ k i, (blk i).1 < (gp k).1) :
    StrictMono (letterHandleIdx blk gp) := by
  intro a b hab
  have hab' : a.1 < b.1 := hab
  unfold letterHandleIdx
  by_cases ha : a.1 < 4 * r
  · by_cases hb : b.1 < 4 * r
    · simp only [ha, hb, ↓reduceDIte]
      exact hblk (Fin.mk_lt_mk.mpr hab')
    · simp only [ha, hb, ↓reduceDIte]
      exact hin _ _
  · have hb : ¬ b.1 < 4 * r := by wr_omega
    simp only [ha, hb, ↓reduceDIte]
    exact hgp (Fin.mk_lt_mk.mpr (by wr_omega))

/-- The boundary radial paths of a handle, two for each pair: for family `A` and then `B`, the `X`
radial path `j` and the `Y` radial path `j`. -/
def letterHandleSel : List (Fin K) :=
  (List.finRange r).flatMap (fun j => [letterHBlkX blk 0 j, letterHBlkY blk 0 j]) ++
  (List.finRange r).flatMap (fun j => [letterHBlkX blk 1 j, letterHBlkY blk 1 j])

/-- Two boundary radial paths of a handle are equal only for the same family, boundary and index. -/
theorem letterHBlk_inj (hblk : StrictMono blk) :
    (∀ φ ψ (i j : Fin r), letterHBlkX blk φ i = letterHBlkX blk ψ j → φ = ψ ∧ i = j) ∧
    (∀ φ ψ (i j : Fin r), letterHBlkY blk φ i = letterHBlkY blk ψ j → φ = ψ ∧ i = j) ∧
    (∀ φ ψ (i j : Fin r), letterHBlkX blk φ i ≠ letterHBlkY blk ψ j) := by
  have hφ : ∀ φ : Fin 2, φ.1 = 0 ∨ φ.1 = 1 := fun φ => by wr_omega
  have hinj : ∀ {a b : ℕ} (ha : a < (BandKind.letter .handle).blocks * r)
      (hb : b < (BandKind.letter .handle).blocks * r), blk ⟨a, ha⟩ = blk ⟨b, hb⟩ → a = b :=
    fun ha hb h => Fin.mk.inj_iff.mp (hblk.injective h)
  refine ⟨fun φ ψ i j h => ?_, fun φ ψ i j h => ?_, fun φ ψ i j h => ?_⟩
  · have h1 := hinj _ _ h
    have := i.2
    have := j.2
    have hφψ : φ.1 = ψ.1 := by
      rcases hφ φ with h2 | h2 <;> rcases hφ ψ with h3 | h3 <;> simp [h2, h3] at h1 ⊢ <;> wr_omega
    refine ⟨Fin.ext hφψ, Fin.ext ?_⟩
    rw [hφψ] at h1
    wr_omega
  · have h1 := hinj _ _ h
    have := i.2
    have := j.2
    have hφψ : φ.1 = ψ.1 := by
      rcases hφ φ with h2 | h2 <;> rcases hφ ψ with h3 | h3 <;> simp [h2, h3] at h1 ⊢ <;> wr_omega
    refine ⟨Fin.ext hφψ, Fin.ext ?_⟩
    rw [hφψ] at h1
    have : r ≤ (3 + ψ.1) * r := Nat.le_mul_of_pos_left r (by wr_omega)
    wr_omega
  · have h1 := hinj _ _ h
    have := i.2
    have := j.2
    rcases hφ φ with h2 | h2 <;> rcases hφ ψ with h3 | h3 <;> simp [h2, h3] at h1 <;> wr_omega

/-- The radial paths selected by the pairs are the boundary radial paths. -/
theorem letterHandle_selectedRays (P : Fin K → Path) :
    selectedRays P (bandRayPairs (.letter .handle) r blk) = (letterHandleSel blk).map P := by
  rw [letterHandle_bandRayPairs, selectedRays, List.flatMap_append, List.flatMap_map,
    List.flatMap_map, letterHandleSel, List.map_append, List.map_flatMap, List.map_flatMap]
  congr 1 <;>
  · congr 1
    funext j
    simp only [Fin.is_lt, and_self, ↓reduceDIte, List.map_cons, List.map_nil]

/-- No boundary radial path is selected twice. -/
theorem letterHandleSel_nodup (hblk : StrictMono blk) : (letterHandleSel blk).Nodup := by
  obtain ⟨hX, hY, hXY⟩ := letterHBlk_inj blk hblk
  have hpart : ∀ φ : Fin 2,
      ((List.finRange r).flatMap fun j => [letterHBlkX blk φ j, letterHBlkY blk φ j]).Nodup := by
    intro φ
    rw [List.nodup_flatMap]
    refine ⟨fun j _ => ?_, ?_⟩
    · refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
      simp only [List.mem_singleton]
      exact hXY φ φ j j
    · refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange r)
      intro j j' _ _ hjj u hu hu'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hu'
      rcases hu with rfl | rfl <;> rcases hu' with h | h
      · exact hjj (hX φ φ j j' h).2
      · exact hXY φ φ j j' h
      · exact hXY φ φ j' j h.symm
      · exact hjj (hY φ φ j j' h).2
  unfold letterHandleSel
  refine List.nodup_append.mpr ⟨hpart 0, hpart 1, ?_⟩
  intro u hu u' hu' heq
  subst heq
  obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp hu
  obtain ⟨j', -, hj'⟩ := List.mem_flatMap.mp hu'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj hj'
  rcases hj with rfl | rfl <;> rcases hj' with h | h
  · exact absurd (hX 0 1 j j' h).1 (by decide)
  · exact hXY 0 1 j j' h
  · exact hXY 1 0 j' j h.symm
  · exact absurd (hY 0 1 j j' h).1 (by decide)

/-- The `X` radial path `j` of family `φ` is selected. -/
theorem letterHBlkX_mem_sel (φ : Fin 2) (j : Fin r) : letterHBlkX blk φ j ∈ letterHandleSel blk := by
  unfold letterHandleSel
  rcases (show φ = 0 ∨ φ = 1 by wr_omega) with rfl | rfl
  · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, by simp⟩)
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, by simp⟩)

/-- The `Y` radial path `j` of family `φ` is selected. -/
theorem letterHBlkY_mem_sel (φ : Fin 2) (j : Fin r) : letterHBlkY blk φ j ∈ letterHandleSel blk := by
  unfold letterHandleSel
  rcases (show φ = 0 ∨ φ = 1 by wr_omega) with rfl | rfl
  · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, by simp⟩)
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, by simp⟩)

end Blk

section Rays

variable {K r : ℕ} (P : Fin K → Path) (blk : Fin ((BandKind.letter .handle).blocks * r) → Fin K)
  {g : ℕ} (gp : Fin g → Fin K)

/-- The radial paths of a handle in the order of `letterHandleAll` are the radial paths in index
order. -/
theorem letterHandle_all_eq :
    letterHandleAll (fun φ j => P (letterHBlkX blk φ j)) (fun φ j => P (letterHBlkY blk φ j))
        (fun k => P (gp k)) =
      List.ofFn fun t => P (letterHandleIdx blk gp t) := by
  apply List.ext_getElem (by simp; wr_omega)
  intro t h1 h2
  simp only [letterHandleAll, List.length_append, List.length_ofFn, List.length_reverse] at h1
  simp only [List.getElem_ofFn, letterHandleIdx]
  by_cases ht1 : t < r
  · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega),
      List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega)]
    simp only [List.getElem_ofFn, letterHBlkX, Fin.val_zero, Nat.zero_mul, Nat.zero_add,
      show t < 4 * r by wr_omega, ↓reduceDIte]
  · by_cases ht2 : t < 2 * r
    · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega),
        List.getElem_append_left (by simp; wr_omega), List.getElem_append_right (by simp; wr_omega)]
      simp only [List.length_ofFn, List.getElem_ofFn, letterHBlkX, Fin.val_one, Nat.one_mul,
        show t < 4 * r by wr_omega, ↓reduceDIte]
      congr 2
      ext
      simp only
      wr_omega
    · by_cases ht3 : t < 3 * r
      · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega),
          List.getElem_append_right (by simp; wr_omega)]
        simp only [List.length_append, List.length_ofFn, List.getElem_reverse,
          List.getElem_ofFn, letterHBlkY, Fin.val_zero, Nat.add_zero,
          show t < 4 * r by wr_omega, ↓reduceDIte]
        congr 2
        ext
        simp only
        wr_omega
      · by_cases ht4 : t < 4 * r
        · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_right (by simp; wr_omega)]
          simp only [List.length_append, List.length_ofFn, List.length_reverse,
            List.getElem_reverse, List.getElem_ofFn, letterHBlkY, Fin.val_one, ht4, ↓reduceDIte]
          congr 2
          ext
          simp only
          wr_omega
        · rw [List.getElem_append_right (by simp; wr_omega)]
          simp only [List.length_append, List.length_ofFn, List.length_reverse,
            List.getElem_ofFn, ht4, ↓reduceDIte]
          congr 2
          ext
          simp only
          wr_omega

end Rays

section Extract

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle}
  {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} (hP : T.IsRays hR arcChoice hN hs P)
  {r : ℕ} {blk : Fin ((BandKind.letter .handle).blocks * r) → Fin K} (hblk : StrictMono blk)
  {g : ℕ} {gp : Fin g → Fin K} (hgp : StrictMono gp) (hin : ∀ k i, (blk i).1 < (gp k).1)
include hP hblk hgp hin

/-- The radial paths of a handle are disjoint. -/
theorem letterHandle_all_disj :
    let all := letterHandleAll (fun φ j => P (letterHBlkX blk φ j))
      (fun φ j => P (letterHBlkY blk φ j)) (fun k => P (gp k))
    ∀ a b : Fin all.length, a ≠ b → Disjoint {v | v ∈ all[a].verts} {v | v ∈ all[b].verts} := by
  intro all a b hab
  have heq := letterHandle_all_eq P blk gp
  have ha : all[a] = P (letterHandleIdx blk gp ⟨a.1, by
      have := a.2; simp [all, letterHandleAll] at this; wr_omega⟩) := by
    simp only [all, Fin.getElem_fin, List.getElem_of_eq heq, List.getElem_ofFn]
  have hb : all[b] = P (letterHandleIdx blk gp ⟨b.1, by
      have := b.2; simp [all, letterHandleAll] at this; wr_omega⟩) := by
    simp only [all, Fin.getElem_fin, List.getElem_of_eq heq, List.getElem_ofFn]
  rw [ha, hb]
  refine hP.2.1 _ _ fun h => hab (Fin.ext ?_)
  exact Fin.mk.inj_iff.mp ((letterHandleIdx_strictMono blk hblk hgp hin).injective h)

/-- The radial paths of a handle come around the society in the order of `letterHandleAll`. -/
theorem letterHandle_all_cyc :
    CyclicSublist ((letterHandleAll (fun φ j => P (letterHBlkX blk φ j))
      (fun φ j => P (letterHBlkY blk φ j)) (fun k => P (gp k))).map Path.first) S.sites := by
  rw [letterHandle_all_eq, List.map_ofFn]
  exact CyclicSublist.of_sublist_left
    (sublist_ofFn_strictMono _ (letterHandleIdx_strictMono blk hblk hgp hin) fun i => (P i).first)
    hP.2.2

end Extract

section Link

variable {S : Society} {K r : ℕ} {P : Fin K → Path}
  {blk : Fin ((BandKind.letter .handle).blocks * r) → Fin K} {L : List Path} {O : Subgraph}
  (hL : L.length = ((BandKind.letter .handle).pairs r).length)
  (hlink : IsRayLinkage S P (bandRayPairs (.letter .handle) r blk) L O)
include hL hlink

omit hlink in
/-- The linkage has one path for each pair. -/
theorem letterHandle_L_len : L.length = 2 * r := by
  rw [hL, letterHandle_pairs]; simp; wr_omega

omit hL in
/-- Path `j` of family `φ` joins its `X` radial path `j` to its `Y` radial path `j`. -/
theorem letterHandle_L_spec (φ : Fin 2) (j : Fin r) :
    (L.getD (φ.1 * r + j.1) ⟨[], []⟩).IsPathIn S.graph {v | v < S.graph.n}
      {e | e < S.graph.m} ∧
    (L.getD (φ.1 * r + j.1) ⟨[], []⟩).first = (P (letterHBlkX blk φ j)).first ∧
    (L.getD (φ.1 * r + j.1) ⟨[], []⟩).last = (P (letterHBlkY blk φ j)).first := by
  have hlen := letterHandle_pairs_len blk
  have hφ : φ.1 * r + j.1 < 2 * r := by
    have := j.2
    rcases (show φ.1 = 0 ∨ φ.1 = 1 by wr_omega) with h | h <;> simp [h] <;> wr_omega
  obtain ⟨hpath, hf, hl, -⟩ := hlink.2.1.2.1 (φ.1 * r + j.1) (by wr_omega)
  simp only [letterHandle_pair_get blk φ j (by wr_omega)] at hf hl
  refine ⟨hpath, ?_, ?_⟩
  · rw [hf, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  · rw [hl, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

omit hL in
/-- The paths of the linkage are disjoint. -/
theorem letterHandle_L_disj (i j : ℕ) (hi : i < 2 * r) (hj : j < 2 * r) (hij : i ≠ j) :
    Disjoint {v | v ∈ (L.getD i ⟨[], []⟩).verts} {v | v ∈ (L.getD j ⟨[], []⟩).verts} := by
  have hlen := letterHandle_pairs_len blk
  exact hlink.2.1.2.2 i (by wr_omega) j (by wr_omega) hij

omit hL in
/-- The linkage agrees with its boundary radial paths on `O`. -/
theorem letterHandle_cot :
    IsCoterminal L
      (List.ofFn fun t : Fin (letterHandleSel blk).length => P (letterHandleSel blk)[t]) O := by
  have h := hlink.2.2.2
  rw [letterHandle_selectedRays] at h
  have heq : List.ofFn (fun t : Fin (letterHandleSel blk).length => P (letterHandleSel blk)[t]) =
      (letterHandleSel blk).map P := by
    apply List.ext_getElem (by simp); intro i h1 h2; simp
  rw [heq]; exact h

/-- The paths of the linkage are paths of `S`. -/
theorem letterHandle_L_path :
    ∀ q ∈ L, q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} := by
  have hLlen := letterHandle_L_len hL
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
  have hφ : (i / r) * r + i % r = i := Nat.div_add_mod' i r
  have hr : 0 < r := by wr_omega
  have h := (letterHandle_L_spec hlink ⟨i / r, by
    rw [Nat.div_lt_iff_lt_mul hr]; wr_omega⟩ ⟨i % r, Nat.mod_lt _ hr⟩).1
  simp only [hφ] at h
  rwa [List.getD_eq_getElem _ _ hi] at h

/-- The paths of the linkage are disjoint, by place in the list. -/
theorem letterHandle_L_disj' :
    ∀ i j : Fin L.length, i ≠ j → Disjoint {v | v ∈ L[i].verts} {v | v ∈ L[j].verts} := by
  have hLlen := letterHandle_L_len hL
  intro i j hij
  have h := letterHandle_L_disj hlink i.1 j.1 (by wr_omega) (by wr_omega) (fun h => hij (Fin.ext h))
  rwa [List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ j.2] at h

/-- Path `j` of family `φ` is in the linkage, and its ends are those of its two boundary radial
paths. -/
theorem letterHandle_P_in_crop (hblk : StrictMono blk) (φ : Fin 2) :
    ∀ j : Fin r, L.getD (φ.1 * r + j.1) ⟨[], []⟩ ∈ L ∧
    ∃ a b : Fin (letterHandleSel blk).length, a ≠ b ∧
      P (letterHandleSel blk)[a] = P (letterHBlkX blk φ j) ∧
      P (letterHandleSel blk)[b] = P (letterHBlkY blk φ j) ∧
      (L.getD (φ.1 * r + j.1) ⟨[], []⟩).first = (P (letterHBlkX blk φ j)).first ∧
      (L.getD (φ.1 * r + j.1) ⟨[], []⟩).last = (P (letterHBlkY blk φ j)).first := by
  have hLlen := letterHandle_L_len hL
  intro j
  obtain ⟨a, ha, hae⟩ := List.mem_iff_getElem.mp (letterHBlkX_mem_sel blk φ j)
  obtain ⟨b, hb, hbe⟩ := List.mem_iff_getElem.mp (letterHBlkY_mem_sel blk φ j)
  obtain ⟨-, hf, hl⟩ := letterHandle_L_spec hlink φ j
  have hφ : φ.1 * r + j.1 < 2 * r := by
    have := j.2
    rcases (show φ.1 = 0 ∨ φ.1 = 1 by wr_omega) with h | h <;> simp [h] <;> wr_omega
  refine ⟨?_, ⟨a, ha⟩, ⟨b, hb⟩, fun h => ?_, by simp [hae], by simp [hbe], hf, hl⟩
  · rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
  · have hab : a = b := congrArg Fin.val h
    subst hab
    exact (letterHBlk_inj blk hblk).2.2 φ φ j j (hae.symm.trans hbe)

omit hL in
/-- The paths of the two families are disjoint. -/
theorem letterHandle_P_disj : ∀ (φ ψ : Fin 2) (i j : Fin r), (φ ≠ ψ ∨ i ≠ j) →
    Disjoint {v | v ∈ (L.getD (φ.1 * r + i.1) ⟨[], []⟩).verts}
      {v | v ∈ (L.getD (ψ.1 * r + j.1) ⟨[], []⟩).verts} := by
  intro φ ψ i j hne
  have hi := i.2
  have hj := j.2
  have hφ : φ.1 = 0 ∨ φ.1 = 1 := by wr_omega
  have hψ : ψ.1 = 0 ∨ ψ.1 = 1 := by wr_omega
  refine letterHandle_L_disj hlink _ _ ?_ ?_ ?_
  · rcases hφ with h | h <;> simp [h] <;> wr_omega
  · rcases hψ with h | h <;> simp [h] <;> wr_omega
  · intro heq
    rcases hne with hne | hne
    · apply hne
      rcases hφ with h1 | h1 <;> rcases hψ with h2 | h2 <;> simp only [h1, h2] at heq
      · exact Fin.ext (h1.trans h2.symm)
      · simp at heq; wr_omega
      · simp at heq; wr_omega
      · exact Fin.ext (h1.trans h2.symm)
    · apply hne
      rcases hφ with h1 | h1 <;> rcases hψ with h2 | h2 <;> simp only [h1, h2] at heq <;>
        first | (simp at heq; exact Fin.ext heq) | (simp at heq; wr_omega)

end Link

end

end MinorDecomp
