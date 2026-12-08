module

public import MinorDecomp.Surface.MeshOrderEmbed
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import MinorDecomp.Wram.FastArithHook

/-!
# The cylindrical mesh of Lemma 10.9 as a list of words

The program of the mesh order `M` of Lemma 10.9 (`surfaceMeshBound`, `IsMeshOrder`) tests, for
each surface word `W`, whether `H` is a minor of `surfaceMesh W M`. To call the minor search it
writes the mesh as words. This file gives the facts that the writer and the minor search need.

* `wordOfDigits`: the word of a list of digits, where `1` is a handle. Every word arises this
  way (`wordOfDigits_digitsOfWord`), and its genus and orientability are read from the number of
  ones (`eulerGenus_wordOfDigits`, `isOrientable_wordOfDigits`).
* `surfaceMesh_edges` and `surfaceMesh_encode`: the edges of the mesh as three simple lists (the
  cycle edges `ringEdge`, the column edges and the matching edges).
* `surfaceMesh_isSimple`: the mesh of order at least two is a simple graph. The minor search
  needs this.
* `writeMesh`: the program that writes `(surfaceMesh (wordOfDigits ds) M).encode`, in time linear
  in the number of edges of the mesh (`writeMeshSpec`). It writes the cycle edges, the column edges
  and the matching edges with one loop each (`writeRingEdges`, `writeUpPairs`,
  `writeMeshPairs`). `countOnes` counts the handles of the word.
-/

@[expose] public section

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Words from digits -/

/-- The letter of a digit: `1` is a handle, and every other digit is a crosscap. -/
def letterOfDigit (d : ℕ) : SurfaceLetter :=
  if d = 1 then .handle else .crosscap

/-- The surface word of a list of digits. -/
def wordOfDigits (ds : List ℕ) : SurfaceWord :=
  ds.map letterOfDigit

/-- The digits of a surface word: `1` for a handle and `0` for a crosscap. -/
def digitsOfWord (W : SurfaceWord) : List ℕ :=
  W.map fun l => if l = .handle then 1 else 0

theorem wordOfDigits_digitsOfWord (W : SurfaceWord) : wordOfDigits (digitsOfWord W) = W := by
  induction W with
  | nil => rfl
  | cons l W ih =>
    cases l <;> simp_all [wordOfDigits, digitsOfWord, letterOfDigit]

theorem digitsOfWord_lt (W : SurfaceWord) : ∀ v ∈ digitsOfWord W, v < 2 := by
  intro v hv
  simp only [digitsOfWord, List.mem_map] at hv
  obtain ⟨l, -, rfl⟩ := hv
  split <;> wr_omega

theorem length_digitsOfWord (W : SurfaceWord) : (digitsOfWord W).length = W.length := by
  simp [digitsOfWord]

theorem numHandles_wordOfDigits (ds : List ℕ) :
    (wordOfDigits ds).numHandles = ds.count 1 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    unfold SurfaceWord.numHandles at ih ⊢
    by_cases h : d = 1
    · subst h; simp [wordOfDigits, letterOfDigit] at ih ⊢; wr_omega
    · simp [wordOfDigits, letterOfDigit, h] at ih ⊢; wr_omega

theorem numCrosscaps_wordOfDigits (ds : List ℕ) :
    (wordOfDigits ds).numCrosscaps + ds.count 1 = ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    unfold SurfaceWord.numCrosscaps at ih ⊢
    by_cases h : d = 1
    · subst h; simp [wordOfDigits, letterOfDigit] at ih ⊢; wr_omega
    · simp [wordOfDigits, letterOfDigit, h] at ih ⊢; wr_omega

theorem eulerGenus_wordOfDigits (ds : List ℕ) :
    (wordOfDigits ds).eulerGenus = ds.length + ds.count 1 := by
  have h1 := numHandles_wordOfDigits ds
  have h2 := numCrosscaps_wordOfDigits ds
  unfold SurfaceWord.eulerGenus
  wr_omega

theorem blockCount_eq (W : SurfaceWord) : W.blockCount = 2 * W.eulerGenus := by
  unfold SurfaceWord.blockCount SurfaceWord.eulerGenus
  wr_omega

theorem isOrientable_wordOfDigits (ds : List ℕ) :
    (wordOfDigits ds).isOrientable = (ds.count 1 == ds.length) := by
  have h2 := numCrosscaps_wordOfDigits ds
  unfold SurfaceWord.isOrientable
  by_cases h : ds.count 1 = ds.length
  · simp [h]; wr_omega
  · simp [h]; wr_omega

/-! ## The words of a list of pairs -/

/-- The two ends of each pair, in order. -/
def pairWords (ps : List (ℕ × ℕ)) : List ℕ :=
  ps.flatMap fun p => [p.1, p.2]

@[simp] theorem pairWords_nil : pairWords [] = [] := rfl

@[simp] theorem pairWords_append (ps qs : List (ℕ × ℕ)) :
    pairWords (ps ++ qs) = pairWords ps ++ pairWords qs := by
  simp [pairWords]

@[simp] theorem length_pairWords (ps : List (ℕ × ℕ)) :
    (pairWords ps).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [pairWords, List.flatMap_cons] at ih ⊢; wr_omega

theorem getElem_pairWords (ps : List (ℕ × ℕ)) (j : ℕ) (hj : j < ps.length) :
    (pairWords ps)[2 * j]'(by simp; wr_omega) = (ps[j]).1 ∧
      (pairWords ps)[2 * j + 1]'(by simp; wr_omega) = (ps[j]).2 := by
  induction ps generalizing j with
  | nil => simp at hj
  | cons p ps ih =>
    cases j with
    | zero => simp [pairWords]
    | succ j =>
      have hj' : j < ps.length := by simp at hj; wr_omega
      have h := ih j hj'
      have e : pairWords (p :: ps) = [p.1, p.2] ++ pairWords ps := rfl
      simp only [e, List.getElem_cons_succ]
      refine ⟨?_, ?_⟩
      · rw [List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; wr_omega)]
        simp only [List.length_cons, List.length_nil]
        rw [← h.1]
        congr 1
      · rw [List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; wr_omega)]
        simp only [List.length_cons, List.length_nil]
        rw [← h.2]
        congr 1

/-! ## The edges of the mesh -/

/-- Cycle edge number `i` of a cylinder with `k` columns: it joins `i` to the next vertex of its
cycle. -/
def ringEdge (k i : ℕ) : ℕ × ℕ :=
  (i, i + 1 - k * ((i % k + 1) / k))

private theorem flatMap_range_map {α : Type*} (h k : ℕ) (f : ℕ → ℕ → α) :
    (List.range h).flatMap (fun r => (List.range k).map (f r)) =
      (List.range (h * k)).map (fun i => f (i / k) (i % k)) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add,
      List.map_append, List.map_map]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_cancel_left_eq]
    apply List.map_congr_left
    intro c hc
    have hc' : c < k := List.mem_range.mp hc
    have hk : 0 < k := by wr_omega
    simp only [Function.comp_apply]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hc', Nat.zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc']

private theorem ringEdge_eq {k : ℕ} (hk : 0 < k) (i : ℕ) :
    (gridVertex k (i / k) (i % k), gridVertex k (i / k) ((i % k + 1) % k)) = ringEdge k i := by
  unfold gridVertex ringEdge
  have hdm := Nat.div_add_mod i k
  have hc := Nat.mod_lt i hk
  rw [Nat.mul_comm] at hdm
  rcases Nat.lt_or_eq_of_le (show i % k + 1 ≤ k by wr_omega) with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt]
    simp only [Prod.mk.injEq]
    wr_omega
  · rw [heq, Nat.mod_self, Nat.div_self hk]
    simp only [Prod.mk.injEq]
    wr_omega

theorem surfaceWordPairsAux_append (W₁ W₂ : SurfaceWord) (M off : ℕ) :
    surfaceWordPairsAux (W₁ ++ W₂) M off =
      surfaceWordPairsAux W₁ M off ++ surfaceWordPairsAux W₂ M (off + W₁.blockCount * M) := by
  induction W₁ generalizing off with
  | nil => simp [surfaceWordPairsAux, SurfaceWord.blockCount, SurfaceWord.numHandles,
      SurfaceWord.numCrosscaps]
  | cons l W ih =>
    cases l with
    | crosscap =>
      simp only [List.cons_append, surfaceWordPairsAux, ih, List.append_assoc]
      congr 3
      simp [SurfaceWord.blockCount, SurfaceWord.numHandles, SurfaceWord.numCrosscaps]
      ring
    | handle =>
      simp only [List.cons_append, surfaceWordPairsAux, ih, List.append_assoc]
      congr 4
      simp [SurfaceWord.blockCount, SurfaceWord.numHandles, SurfaceWord.numCrosscaps]
      ring

theorem length_surfaceWordPairsAux (W : SurfaceWord) (M off : ℕ) :
    (surfaceWordPairsAux W M off).length = W.eulerGenus * M := by
  induction W generalizing off with
  | nil => simp [surfaceWordPairsAux, SurfaceWord.eulerGenus, SurfaceWord.numHandles,
      SurfaceWord.numCrosscaps]
  | cons l W ih =>
    cases l with
    | crosscap =>
      simp [surfaceWordPairsAux, ih, SurfaceWord.eulerGenus, SurfaceWord.numHandles,
        SurfaceWord.numCrosscaps]
      ring
    | handle =>
      simp [surfaceWordPairsAux, ih, SurfaceWord.eulerGenus, SurfaceWord.numHandles,
        SurfaceWord.numCrosscaps]
      ring

@[simp] theorem blockCount_cons_handle (W : SurfaceWord) :
    SurfaceWord.blockCount (.handle :: W) = W.blockCount + 4 := by
  simp only [SurfaceWord.blockCount, SurfaceWord.numHandles, SurfaceWord.numCrosscaps,
    List.count_cons]
  simp
  ring

@[simp] theorem blockCount_cons_crosscap (W : SurfaceWord) :
    SurfaceWord.blockCount (.crosscap :: W) = W.blockCount + 2 := by
  simp only [SurfaceWord.blockCount, SurfaceWord.numHandles, SurfaceWord.numCrosscaps,
    List.count_cons]
  simp
  ring

/-- Each matching pair lies in the columns of its letters, and its ends are far apart. -/
theorem surfaceWordPairsAux_bounds (W : SurfaceWord) (M off : ℕ) :
    ∀ p ∈ surfaceWordPairsAux W M off, off ≤ p.1 ∧ p.1 + M ≤ p.2 ∧
      p.2 + M ≤ p.1 + W.blockCount * M ∧ p.2 < off + W.blockCount * M := by
  induction W generalizing off with
  | nil => simp [surfaceWordPairsAux]
  | cons l W ih =>
    intro p hp
    cases l with
    | crosscap =>
      rw [blockCount_cons_crosscap]
      simp only [surfaceWordPairsAux, List.mem_append, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩ | hp
      · simp only
        constructor <;> [wr_omega; constructor <;> [wr_omega; constructor <;> wr_nlinarith]]
      · have := ih (off + 2 * M) p hp
        refine ⟨by wr_omega, this.2.1, ?_, ?_⟩ <;> wr_nlinarith [this.2.2.1, this.2.2.2]
    | handle =>
      rw [blockCount_cons_handle]
      simp only [surfaceWordPairsAux, List.mem_append, List.mem_map, List.mem_range] at hp
      rcases hp with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | hp
      · simp only
        refine ⟨by wr_omega, by wr_omega, ?_, ?_⟩ <;> (rw [Nat.add_mul]; wr_omega)
      · simp only
        refine ⟨by wr_omega, by wr_omega, ?_, ?_⟩ <;> (rw [Nat.add_mul]; wr_omega)
      · have := ih (off + 4 * M) p hp
        refine ⟨by wr_omega, this.2.1, ?_, ?_⟩ <;> wr_nlinarith [this.2.2.1, this.2.2.2]

/-- The first ends of the matching pairs increase. -/
theorem surfaceWordPairsAux_sorted (W : SurfaceWord) (M off : ℕ) :
    (surfaceWordPairsAux W M off).Pairwise fun p q => p.1 < q.1 := by
  induction W generalizing off with
  | nil => simp [surfaceWordPairsAux]
  | cons l W ih =>
    cases l with
    | crosscap =>
      simp only [surfaceWordPairsAux]
      rw [List.pairwise_append]
      refine ⟨?_, ih _, ?_⟩
      · rw [List.pairwise_map]
        exact (List.pairwise_lt_range).imp fun h => by wr_omega
      · intro p hp q hq
        simp only [List.mem_map, List.mem_range] at hp
        obtain ⟨j, hj, rfl⟩ := hp
        have := (surfaceWordPairsAux_bounds W M _ q hq).1
        simp only
        wr_omega
    | handle =>
      simp only [surfaceWordPairsAux]
      rw [List.pairwise_append, List.pairwise_append]
      refine ⟨⟨?_, ?_, ?_⟩, ih _, ?_⟩
      · rw [List.pairwise_map]
        exact (List.pairwise_lt_range).imp fun h => by wr_omega
      · rw [List.pairwise_map]
        exact (List.pairwise_lt_range).imp fun h => by wr_omega
      · intro p hp q hq
        simp only [List.mem_map, List.mem_range] at hp hq
        obtain ⟨j, hj, rfl⟩ := hp
        obtain ⟨j', hj', rfl⟩ := hq
        simp only
        wr_omega
      · intro p hp q hq
        have := (surfaceWordPairsAux_bounds W M _ q hq).1
        simp only [List.mem_append, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;> simp only <;> wr_omega

/-- The edges of the mesh: the cycle edges, the column edges, then the matching edges. -/
theorem surfaceMesh_edges (W : SurfaceWord) (M : ℕ) :
    (surfaceMesh W M).edges =
      (List.range (M * (W.blockCount * M))).map (ringEdge (W.blockCount * M)) ++
      (List.range ((M - 1) * (W.blockCount * M))).map
        (fun j => (0 + j, W.blockCount * M + j)) ++
      surfaceWordPairs W M := by
  wr_set k := W.blockCount * M with hk
  simp only [surfaceMesh, cylGridWithMatching, cylGrid]
  rw [← hk]
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · have hp : surfaceWordPairs W M = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [surfaceWordPairs, length_surfaceWordPairsAux]
      have := blockCount_eq W
      rcases Nat.eq_zero_or_pos M with hM | hM
      · simp [hM]
      · have : W.blockCount = 0 := by
          rcases Nat.eq_zero_or_pos W.blockCount with h | h
          · exact h
          · exfalso; have := Nat.mul_pos h hM; wr_omega
        have : W.eulerGenus = 0 := by wr_omega
        simp [this]
    rw [hp, h0]
    simp
  rw [flatMap_range_map, flatMap_range_map]
  congr 1
  · congr 1
    · exact List.map_congr_left fun i _ => ringEdge_eq hpos i
    · apply List.map_congr_left
      intro i _
      have hdm := Nat.div_add_mod' i k
      unfold gridVertex
      simp only [Prod.mk.injEq, Nat.add_mul, Nat.one_mul]
      wr_omega
  · conv_rhs => rw [← List.map_id (surfaceWordPairs W M)]
    apply List.map_congr_left
    intro pr _
    simp [gridVertex]

/-- A number for an unordered pair `lo < hi` of vertices of the mesh with `k` columns. Distinct
edges of the mesh get distinct numbers. -/
private def pairKey (k lo hi : ℕ) : ℕ :=
  if hi - lo = k then 3 * lo + 1 else if hi - lo = 1 then 3 * lo
  else if hi - lo + 1 = k then 3 * hi else 3 * lo + 2

private def edgeKey (k : ℕ) (e : Sym2 ℕ) : ℕ :=
  Sym2.lift ⟨fun a b => pairKey k (min a b) (max a b),
    fun a b => by dsimp only; rw [min_comm, max_comm]⟩ e

private theorem ringEdge_cases (k i : ℕ) (hk : 0 < k) :
    ((i % k + 1) / k = 0 ∧ i % k + 1 < k) ∨ ((i % k + 1) / k = 1 ∧ i % k + 1 = k) := by
  have hc := Nat.mod_lt i hk
  rcases Nat.lt_or_eq_of_le (show i % k + 1 ≤ k by wr_omega) with hlt | heq
  · exact Or.inl ⟨Nat.div_eq_of_lt hlt, hlt⟩
  · exact Or.inr ⟨by rw [heq, Nat.div_self hk], heq⟩

/-- The cylindrical mesh of order at least two is a simple graph. -/
theorem surfaceMesh_isSimple (W : SurfaceWord) {M : ℕ} (hM : 2 ≤ M) :
    (surfaceMesh W M).IsSimple := by
  wr_set k := W.blockCount * M with hk
  have hkM : k = 0 ∨ 2 * M ≤ k := by
    have := blockCount_eq W
    rcases Nat.eq_zero_or_pos W.eulerGenus with h | h
    · left; rw [hk, this, h]; simp
    · right; rw [hk, this]; wr_nlinarith
  have hn : (surfaceMesh W M).n = M * k := rfl
  have hE := surfaceMesh_edges W M
  rw [← hk] at hE
  have hP := surfaceWordPairsAux_bounds W M 0
  rw [← hk] at hP
  -- the two ends of each edge
  have hR : ∀ i < M * k, 0 < k ∧ i < M * k ∧ (ringEdge k i).1 = i ∧
      ((ringEdge k i).2 = i + 1 ∧ i % k + 1 < k ∨ (ringEdge k i).2 + k = i + 1 ∧ k ≤ i + 1) := by
    intro i hi
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h] at hi; simp at hi
      · exact h
    refine ⟨hk0, hi, rfl, ?_⟩
    have hmod := Nat.mod_le i k
    rcases ringEdge_cases k i hk0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; simp only [ringEdge, h1]; wr_omega
    · right; simp only [ringEdge, h1]; wr_omega
  refine ⟨?_, ?_, ?_⟩
  · -- the ends are vertices
    intro e he
    rw [hE] at he
    rw [hn]
    simp only [List.mem_append, List.mem_map, List.mem_range] at he
    rcases he with (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) | he
    · obtain ⟨hk0, -, -, -⟩ := hR i hi
      rw [← ringEdge_eq hk0 i]
      have hr : i / k < M := (Nat.div_lt_iff_lt_mul hk0).mpr hi
      exact ⟨gridVertex_lt hr (Nat.mod_lt i hk0), gridVertex_lt hr (Nat.mod_lt _ hk0)⟩
    · obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by wr_omega⟩
      simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul] at hj ⊢
      wr_omega
    · have := hP e he
      have : k ≤ M * k := Nat.le_mul_of_pos_left k (by wr_omega)
      wr_omega
  · -- no loops
    intro e he
    rw [hE] at he
    simp only [List.mem_append, List.mem_map, List.mem_range] at he
    rcases he with (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) | he
    · obtain ⟨hk0, -, h1, h2⟩ := hR i hi
      rw [h1]
      rcases h2 with ⟨h2, -⟩ | ⟨h2, -⟩ <;> wr_omega
    · have hk0 : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · rw [h] at hj; simp at hj
        · exact h
      simp only
      wr_omega
    · have := hP e he
      wr_omega
  · -- distinct edges
    apply List.Nodup.of_map (edgeKey k)
    rw [List.map_map, hE]
    have kR : ∀ i < M * k, (edgeKey k ∘ fun e => s(e.1, e.2)) (ringEdge k i) = 3 * i := by
      intro i hi
      obtain ⟨hk0, -, h1, h2⟩ := hR i hi
      have hk4 : 4 ≤ k := by wr_omega
      simp only [Function.comp_apply, edgeKey, Sym2.lift_mk, pairKey]
      rcases h2 with ⟨h2, -⟩ | ⟨h2, -⟩
      · rw [h1, h2, min_eq_left (by wr_omega), max_eq_right (by wr_omega)]
        split_ifs <;> wr_omega
      · rw [h1, min_eq_right (by wr_omega), max_eq_left (by wr_omega)]
        split_ifs <;> wr_omega
    have kC : ∀ j < (M - 1) * k, (edgeKey k ∘ fun e => s(e.1, e.2)) (0 + j, k + j) =
        3 * j + 1 := by
      intro j hj
      simp only [Function.comp_apply, edgeKey, Sym2.lift_mk, pairKey]
      rw [min_eq_left (by wr_omega), max_eq_right (by wr_omega)]
      split_ifs <;> wr_omega
    have kP : ∀ e ∈ surfaceWordPairs W M, (edgeKey k ∘ fun e => s(e.1, e.2)) e = 3 * e.1 + 2 := by
      intro e he
      have := hP e he
      simp only [Function.comp_apply, edgeKey, Sym2.lift_mk, pairKey]
      rw [min_eq_left (by wr_omega), max_eq_right (by wr_omega)]
      split_ifs <;> wr_omega
    rw [List.map_append, List.map_append, List.map_map, List.map_map]
    have e1 : List.map ((edgeKey k ∘ fun e => s(e.1, e.2)) ∘ ringEdge k) (List.range (M * k)) =
        (List.range (M * k)).map fun i => 3 * i :=
      List.map_congr_left fun i hi => kR i (List.mem_range.mp hi)
    have e2 : List.map ((edgeKey k ∘ fun e => s(e.1, e.2)) ∘ fun j => (0 + j, k + j))
        (List.range ((M - 1) * k)) = (List.range ((M - 1) * k)).map fun j => 3 * j + 1 :=
      List.map_congr_left fun j hj => kC j (List.mem_range.mp hj)
    rw [e1, e2, List.map_congr_left kP]
    have n1 : ((List.range (M * k)).map fun i => 3 * i).Nodup :=
      List.nodup_range.map fun a b (h : 3 * a = 3 * b) => by wr_omega
    have n2 : ((List.range ((M - 1) * k)).map fun j => 3 * j + 1).Nodup :=
      List.nodup_range.map fun a b (h : 3 * a + 1 = 3 * b + 1) => by wr_omega
    have n3 : ((surfaceWordPairs W M).map fun e => 3 * e.1 + 2).Nodup := by
      rw [List.Nodup, List.pairwise_map]
      exact (surfaceWordPairsAux_sorted W M 0).imp fun h => by wr_omega
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨n1, n2, ?_⟩, n3, ?_⟩
    · intro a ha b hb
      simp only [List.mem_map] at ha hb
      obtain ⟨_, _, rfl⟩ := ha
      obtain ⟨_, _, rfl⟩ := hb
      wr_omega
    · intro a ha b hb
      simp only [List.mem_append, List.mem_map] at ha hb
      obtain ⟨_, _, rfl⟩ := hb
      rcases ha with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> wr_omega

theorem surfaceMesh_m (W : SurfaceWord) (M : ℕ) :
    (surfaceMesh W M).m = M * (W.blockCount * M) + (M - 1) * (W.blockCount * M) +
      W.eulerGenus * M := by
  show (surfaceMesh W M).edges.length = _
  rw [surfaceMesh_edges]
  simp only [List.length_append, List.length_map, List.length_range, surfaceWordPairs,
    length_surfaceWordPairsAux]

/-- The words of the mesh: the counts of vertices and edges, then the cycle edges, the column
edges and the matching edges. -/
theorem surfaceMesh_encode (W : SurfaceWord) (M : ℕ) :
    (surfaceMesh W M).encode = M * (W.blockCount * M) ::
      (M * (W.blockCount * M) + (M - 1) * (W.blockCount * M) + W.eulerGenus * M) ::
      (pairWords ((List.range (M * (W.blockCount * M))).map (ringEdge (W.blockCount * M))) ++
        pairWords ((List.range ((M - 1) * (W.blockCount * M))).map
          (fun j => (0 + j, W.blockCount * M + j))) ++
        pairWords (surfaceWordPairs W M)) := by
  have hm := surfaceMesh_m W M
  have he := surfaceMesh_edges W M
  show (surfaceMesh W M).n :: (surfaceMesh W M).edges.length ::
    pairWords (surfaceMesh W M).edges = _
  rw [show (surfaceMesh W M).edges.length = (surfaceMesh W M).m from rfl, hm, he,
    pairWords_append, pairWords_append]
  rfl

/-- The mesh has at most as many vertices as edges. -/
theorem surfaceMesh_n_le_m (W : SurfaceWord) (M : ℕ) :
    (surfaceMesh W M).n ≤ (surfaceMesh W M).m := by
  rw [surfaceMesh_m]
  show M * (W.blockCount * M) ≤ _
  wr_omega

/-- Two writes at `2 * j` and `2 * j + 1` move the boundary of the written part by two. -/
theorem set2_take_append_drop {P Y : List ℕ} {j : ℕ} (hj : 2 * j + 1 < P.length)
    (hy : P.length ≤ Y.length) {u v : ℕ} (hu : P[2 * j] = u) (hv : P[2 * j + 1] = v) :
    ((P.take (2 * j) ++ Y.drop (2 * j)).set (2 * j) u).set (2 * j + 1) v =
      P.take (2 * (j + 1)) ++ Y.drop (2 * (j + 1)) := by
  rw [set_take_append_drop (by wr_omega) hy hu, set_take_append_drop hj hy hv,
    show 2 * (j + 1) = 2 * j + 1 + 1 by wr_omega]

/-- Write the pairs `(a + j, b + j)` for `j < n` at `out`. -/
wram_def writeUpPairs (out, a, b, n) {
  for j in 0 .. n {
    mem[out + 2 * j] := a + j
    mem[out + 2 * j + 1] := b + j
  }
  return 0
}

/-- The writer leaves the pairs `(a + j, b + j)` in the block. -/
def writeUpPairsSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (a, b, n) args => ⨆ out : ℕ,
    ⌜args = [out, a, b, n] ∧ 1 < 2 ^ w ∧ out + 2 * n < 2 ^ w ∧ a + n < 2 ^ w ∧
      b + n < 2 ^ w⌝ *
    Assn.block out (2 * n) * $ ((40 * n + 20 : ℕ) : ℤ)
  post := fun (a, b, n) args r => ⨆ out : ℕ,
    ⌜args = [out, a, b, n] ∧ r = 0⌝ *
    Assn.list out (pairWords ((List.range n).map fun j => (a + j, b + j)))

theorem writeUpPairs_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some writeUpPairs) : Meets w p f (writeUpPairsSpec w) := by
  sep_enter ⟨a, b, n⟩ with hw hout ha hb
  sep_apply (show Assn.block out (2 * n) =
    ⨆ ys : List ℕ, ⌜ys.length = 2 * n⌝ * Assn.list out ys from rfl)
  have hys : ys.length = 2 * n := by assumption
  wr_set ps := (List.range n).map fun j => (a + j, b + j) with hps
  have hP : (pairWords ps).length = 2 * n := by simp [ps]
  sep_for fun j => ⟨[out, a, b, n, j], j ≤ n, 30 * (n - j) + 10,
    [Assn.list out ((pairWords ps).take (2 * j) ++ ys.drop (2 * j))]⟩
  · have hg := getElem_pairWords ps j (by simp [ps]; wr_omega)
    have hlen : ((pairWords ps).take (2 * j) ++ ys.drop (2 * j)).length = 2 * n := by
      simp only [List.length_append, List.length_take, List.length_drop, hP, hys]; wr_omega
    sep_run
    exact set2_take_append_drop (by wr_omega) (by wr_omega) (by simp [hg.1, ps]) (by simp [hg.2, ps])
  · have he : (pairWords ps).take (2 * n) = pairWords ps := List.take_of_length_le hP.le
    rw [he, show 2 * n = ys.length from hys.symm, List.drop_length, List.append_nil]
    sep_run

/-- Write the pairs `(a + j, b - j)` for `j < n` at `out`. -/
wram_def writeDownPairs (out, a, b, n) {
  for j in 0 .. n {
    mem[out + 2 * j] := a + j
    mem[out + 2 * j + 1] := b - j
  }
  return 0
}

/-- The writer leaves the pairs `(a + j, b - j)` in the block. -/
def writeDownPairsSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (a, b, n) args => ⨆ out : ℕ,
    ⌜args = [out, a, b, n] ∧ 1 < 2 ^ w ∧ out + 2 * n < 2 ^ w ∧ a + n < 2 ^ w ∧
      b < 2 ^ w⌝ *
    Assn.block out (2 * n) * $ ((40 * n + 20 : ℕ) : ℤ)
  post := fun (a, b, n) args r => ⨆ out : ℕ,
    ⌜args = [out, a, b, n] ∧ r = 0⌝ *
    Assn.list out (pairWords ((List.range n).map fun j => (a + j, b - j)))

theorem writeDownPairs_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some writeDownPairs) : Meets w p f (writeDownPairsSpec w) := by
  sep_enter ⟨a, b, n⟩ with hw hout ha hb
  sep_apply (show Assn.block out (2 * n) =
    ⨆ ys : List ℕ, ⌜ys.length = 2 * n⌝ * Assn.list out ys from rfl)
  have hys : ys.length = 2 * n := by assumption
  wr_set ps := (List.range n).map fun j => (a + j, b - j) with hps
  have hP : (pairWords ps).length = 2 * n := by simp [ps]
  sep_for fun j => ⟨[out, a, b, n, j], j ≤ n, 30 * (n - j) + 10,
    [Assn.list out ((pairWords ps).take (2 * j) ++ ys.drop (2 * j))]⟩
  · have hg := getElem_pairWords ps j (by simp [ps]; wr_omega)
    have hlen : ((pairWords ps).take (2 * j) ++ ys.drop (2 * j)).length = 2 * n := by
      simp only [List.length_append, List.length_take, List.length_drop, hP, hys]; wr_omega
    sep_run
    exact set2_take_append_drop (by wr_omega) (by wr_omega) (by simp [hg.1, ps]) (by simp [hg.2, ps])
  · have he : (pairWords ps).take (2 * n) = pairWords ps := List.take_of_length_le hP.le
    rw [he, show 2 * n = ys.length from hys.symm, List.drop_length, List.append_nil]
    sep_run

/-- Write the cycle edges `ringEdge k i` for `i < n` at `out`. -/
wram_def writeRingEdges (out, n, k) {
  for i in 0 .. n {
    c := i % k
    e := (c + 1) / k
    mem[out + 2 * i] := i
    mem[out + 2 * i + 1] := i + 1 - k * e
  }
  return 0
}

/-- The writer leaves the first `n` cycle edges of a cylinder with `k` columns in the block. -/
def writeRingEdgesSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (n, k) args => ⨆ out : ℕ,
    ⌜args = [out, n, k] ∧ 1 < 2 ^ w ∧ out + 2 * n < 2 ^ w ∧ n + k < 2 ^ w⌝ *
    Assn.block out (2 * n) * $ ((60 * n + 20 : ℕ) : ℤ)
  post := fun (n, k) args r => ⨆ out : ℕ,
    ⌜args = [out, n, k] ∧ r = 0⌝ *
    Assn.list out (pairWords ((List.range n).map (ringEdge k)))

theorem writeRingEdges_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some writeRingEdges) : Meets w p f (writeRingEdgesSpec w) := by
  sep_enter ⟨n, k⟩ with hw hout hnk
  sep_apply (show Assn.block out (2 * n) =
    ⨆ ys : List ℕ, ⌜ys.length = 2 * n⌝ * Assn.list out ys from rfl)
  have hys : ys.length = 2 * n := by assumption
  wr_set ps := (List.range n).map (ringEdge k) with hps
  have hP : (pairWords ps).length = 2 * n := by simp [ps]
  sep_for (fun i (st : ℕ × ℕ) => ⟨[out, n, k, i, st.1, st.2], i ≤ n, 50 * (n - i) + 10,
    [Assn.list out ((pairWords ps).take (2 * i) ++ ys.drop (2 * i))]⟩) with ⟨oldC, oldE⟩
  · have hg := getElem_pairWords ps i (by simp [ps]; wr_omega)
    have hlen : ((pairWords ps).take (2 * i) ++ ys.drop (2 * i)).length = 2 * n := by
      simp only [List.length_append, List.length_take, List.length_drop, hP, hys]; wr_omega
    have hcle : i % k ≤ i := Nat.mod_le i k
    have hele : (i % k + 1) / k ≤ 1 := by
      rcases Nat.eq_zero_or_pos k with h | h
      · simp [h]
      · exact Nat.div_le_of_le_mul (by have := Nat.mod_lt i h; wr_omega)
    have hke : k * ((i % k + 1) / k) ≤ k := by wr_nlinarith
    sep_step
    sep_step
    subst he
    sep_run
    exact set2_take_append_drop (by wr_omega) (by wr_omega) (by simp [hg.1, ps, ringEdge])
      (by simp [hg.2, ps, ringEdge])
  · have he : (pairWords ps).take (2 * n) = pairWords ps := List.take_of_length_le hP.le
    rw [he, show 2 * n = ys.length from hys.symm, List.drop_length, List.append_nil]
    sep_run

@[simp] theorem meshBlockCount_nil : SurfaceWord.blockCount [] = 0 := rfl

/-- The number of column blocks of a word is additive. -/
theorem meshBlockCount_append (W₁ W₂ : SurfaceWord) :
    SurfaceWord.blockCount (W₁ ++ W₂) = W₁.blockCount + W₂.blockCount := by
  simp only [SurfaceWord.blockCount, SurfaceWord.numHandles, SurfaceWord.numCrosscaps,
    List.count_append]
  ring

/-- Write the matching pairs of the letter of digit `d`, whose columns start at `off`. -/
wram_def writeLetterPairs (up down : ℕ) (out, d, off, m) {
  if d == 1 {
    t := down(out, off, off + 3 * m - 1, m)
    t := down(out + 2 * m, off + m, off + 4 * m - 1, m)
    return off + 4 * m
  } else {
    t := up(out, off, off + m, m)
    return off + 2 * m
  }
}

/-- The writer leaves the matching pairs of one letter in the block, and returns the first
column of the next letter. -/
def writeLetterPairsSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (d, off, M) args => ⨆ out : ℕ,
    ⌜args = [out, d, off, M] ∧ 4 < 2 ^ w ∧
      out + SurfaceWord.blockCount [letterOfDigit d] * M < 2 ^ w ∧
      off + SurfaceWord.blockCount [letterOfDigit d] * M < 2 ^ w⌝ *
    Assn.block out (SurfaceWord.blockCount [letterOfDigit d] * M) *
    $ ((80 * M + 80 : ℕ) : ℤ)
  post := fun (d, off, M) args r => ⨆ out : ℕ,
    ⌜args = [out, d, off, M] ∧ r = off + SurfaceWord.blockCount [letterOfDigit d] * M⌝ *
    Assn.list out (pairWords (surfaceWordPairsAux [letterOfDigit d] M off))

theorem writeLetterPairs_meets {w : ℕ} {p : Program} {f up down : ℕ}
    (hp : p.procs[f]? = some (writeLetterPairs up down))
    (hUp : Meets w p up (writeUpPairsSpec w)) (hDown : Meets w p down (writeDownPairsSpec w)) :
    Meets w p f (writeLetterPairsSpec w) := by
  sep_enter ⟨d, off, M⟩ with hw hout hoff
  sep_step
  · have hd : d = 1 := by assumption
    subst hd
    have hl : letterOfDigit 1 = .handle := rfl
    simp only [hl, blockCount_cons_handle, meshBlockCount_nil, Nat.zero_add] at hout hoff ⊢
    sep_apply (show Assn.block out (4 * M) = Assn.block out (2 * M) *
      Assn.block (out + 2 * M) (2 * M) by rw [← Assn.block_add]; congr 1; wr_omega)
    sep_step from (off, off + 3 * M - 1, M)
    sep_step from (off + M, off + 4 * M - 1, M)
    have hlen : (pairWords ((List.range M).map fun j => (off + j, off + 3 * M - 1 - j))).length =
        2 * M := by simp
    sep_apply (show Assn.list out (pairWords ((List.range M).map
        fun j => (off + j, off + 3 * M - 1 - j))) *
        Assn.list (out + 2 * M) (pairWords ((List.range M).map
          fun j => (off + M + j, off + 4 * M - 1 - j))) =
        Assn.list out (pairWords (surfaceWordPairsAux [.handle] M off)) by
      simp only [surfaceWordPairsAux, List.append_nil, pairWords_append, Assn.list_append, hlen])
    sep_run
  · have hd : d ≠ 1 := by assumption
    have hl : letterOfDigit d = .crosscap := by simp [letterOfDigit, hd]
    simp only [hl, blockCount_cons_crosscap, meshBlockCount_nil, Nat.zero_add] at hout hoff ⊢
    sep_step from (off, off + M, M)
    sep_apply (show Assn.list out (pairWords ((List.range M).map
        fun j => (off + j, off + M + j))) =
        Assn.list out (pairWords (surfaceWordPairsAux [.crosscap] M off)) by
      simp only [surfaceWordPairsAux, List.append_nil])
    sep_run

/-- One more digit adds one letter at the end. -/
theorem wordOfDigits_take_succ (ds : List ℕ) {i : ℕ} (hi : i < ds.length) :
    wordOfDigits (ds.take (i + 1)) = wordOfDigits (ds.take i) ++ [letterOfDigit ds[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [wordOfDigits, Option.toList_some, List.map_append, List.map_cons, List.map_nil]

/-- A prefix of the digits has at most as many column blocks. -/
theorem blockCount_take_le (ds : List ℕ) (i : ℕ) :
    (wordOfDigits (ds.take i)).blockCount ≤ (wordOfDigits ds).blockCount := by
  have h : wordOfDigits ds = wordOfDigits (ds.take i) ++ wordOfDigits (ds.drop i) := by
    rw [wordOfDigits, wordOfDigits, wordOfDigits, ← List.map_append, List.take_append_drop]
  rw [h, meshBlockCount_append]
  wr_omega

/-- The matching pairs of a word take one word per column. -/
theorem length_pairWords_aux (W : SurfaceWord) (M off : ℕ) :
    (pairWords (surfaceWordPairsAux W M off)).length = W.blockCount * M := by
  rw [length_pairWords, length_surfaceWordPairsAux, blockCount_eq]
  ring

/-- Write the matching pairs of the word of the digits at `a`. -/
wram_def writeMeshPairs (letter : ℕ) (a, len, m, out) {
  off := 0
  for i in 0 .. len {
    d := mem[a + i]
    t := letter(out + off, d, off, m)
    off := t
  }
  return 0
}

/-- The writer leaves the matching pairs of the whole word in the block. -/
def writeMeshPairsSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (ds, M) args => ⨆ (a : ℕ) (out : ℕ),
    ⌜args = [a, ds.length, M, out] ∧ 4 < 2 ^ w ∧ a + ds.length < 2 ^ w ∧
      out + (wordOfDigits ds).blockCount * M < 2 ^ w⌝ *
    Assn.list a ds * Assn.block out ((wordOfDigits ds).blockCount * M) *
    $ (((80 * M + 130) * ds.length + 30 : ℕ) : ℤ)
  post := fun (ds, M) args r => ⨆ (a : ℕ) (out : ℕ),
    ⌜args = [a, ds.length, M, out] ∧ r = 0⌝ *
    Assn.list a ds * Assn.list out (pairWords (surfaceWordPairs (wordOfDigits ds) M))

theorem writeMeshPairs_meets {w : ℕ} {p : Program} {f letter : ℕ}
    (hp : p.procs[f]? = some (writeMeshPairs letter))
    (hLetter : Meets w p letter (writeLetterPairsSpec w)) :
    Meets w p f (writeMeshPairsSpec w) := by
  sep_enter ⟨ds, M⟩ with hw ha hout
  wr_set T := (wordOfDigits ds).blockCount * M with hT
  sep_step
  sep_apply (show Assn.block out T =
      Assn.list out (pairWords (surfaceWordPairsAux (wordOfDigits (ds.take 0)) M 0)) *
      Assn.block (out + (wordOfDigits (ds.take 0)).blockCount * M)
        (T - (wordOfDigits (ds.take 0)).blockCount * M) by
    simp [wordOfDigits, surfaceWordPairsAux])
  sep_for (fun i (st : ℕ × ℕ) => ⟨[a, ds.length, M, out,
      (wordOfDigits (ds.take i)).blockCount * M, i, st.1, st.2], i ≤ ds.length,
    (80 * M + 120) * (ds.length - i) + 10,
    [Assn.list a ds, Assn.list out (pairWords (surfaceWordPairsAux (wordOfDigits (ds.take i)) M 0)),
      Assn.block (out + (wordOfDigits (ds.take i)).blockCount * M)
        (T - (wordOfDigits (ds.take i)).blockCount * M)]⟩) with ⟨oldD, oldT⟩
  · have hstep := wordOfDigits_take_succ ds hhi
    have hbc : (wordOfDigits (ds.take (i + 1))).blockCount =
        (wordOfDigits (ds.take i)).blockCount + SurfaceWord.blockCount [letterOfDigit ds[i]] := by
      rw [hstep, meshBlockCount_append]
    have hle := blockCount_take_le ds (i + 1)
    have hT1 : (wordOfDigits (ds.take (i + 1))).blockCount * M =
        (wordOfDigits (ds.take i)).blockCount * M +
          SurfaceWord.blockCount [letterOfDigit ds[i]] * M := by
      rw [hbc, Nat.add_mul]
    have hle' : (wordOfDigits (ds.take (i + 1))).blockCount * M ≤ T :=
      Nat.mul_le_mul_right M hle
    rw [hT1] at hle'
    have hlenW := length_pairWords_aux (wordOfDigits (ds.take i)) M 0
    sep_step
    sep_apply (show Assn.block (out + (wordOfDigits (ds.take i)).blockCount * M)
        (T - (wordOfDigits (ds.take i)).blockCount * M) =
        Assn.block (out + (wordOfDigits (ds.take i)).blockCount * M)
          (SurfaceWord.blockCount [letterOfDigit ds[i]] * M) *
        Assn.block (out + (wordOfDigits (ds.take (i + 1))).blockCount * M)
          (T - (wordOfDigits (ds.take (i + 1))).blockCount * M) by
      rw [hT1, ← Nat.add_assoc, ← Assn.block_add]; congr 1; wr_omega)
    sep_step from (ds[i], (wordOfDigits (ds.take i)).blockCount * M, M)
    sep_apply (show Assn.list out (pairWords (surfaceWordPairsAux (wordOfDigits (ds.take i)) M 0)) *
        Assn.list (out + (wordOfDigits (ds.take i)).blockCount * M)
          (pairWords (surfaceWordPairsAux [letterOfDigit ds[i]] M
            ((wordOfDigits (ds.take i)).blockCount * M))) =
        Assn.list out (pairWords (surfaceWordPairsAux (wordOfDigits (ds.take (i + 1))) M 0)) by
      rw [hstep, surfaceWordPairsAux_append, pairWords_append, Assn.list_append, hlenW,
        Nat.zero_add])
    sep_run
  · sep_apply (show Assn.block (out + (wordOfDigits (ds.take ds.length)).blockCount * M)
        (T - (wordOfDigits (ds.take ds.length)).blockCount * M) = 1 by
      rw [List.take_length, ← hT, Nat.sub_self, Assn.block_zero])
    sep_apply (show Assn.list out
        (pairWords (surfaceWordPairsAux (wordOfDigits (ds.take ds.length)) M 0)) =
        Assn.list out (pairWords (surfaceWordPairs (wordOfDigits ds) M)) by
      rw [List.take_length]; rfl)
    sep_run
  · simp [wordOfDigits]

/-- Count the digits equal to `1` at `a`. -/
wram_def countOnes (a, len) {
  s := 0
  for i in 0 .. len {
    s := s + (mem[a + i] == 1)
  }
  return s
}

/-- The count is the number of ones. -/
def countOnesSpec (w : ℕ) : Spec (List ℕ) where
  pre := fun ds args => ⨆ a : ℕ,
    ⌜args = [a, ds.length] ∧ 1 < 2 ^ w ∧ a + ds.length < 2 ^ w⌝ *
    Assn.list a ds * $ ((25 * ds.length + 20 : ℕ) : ℤ)
  post := fun ds args r => ⨆ a : ℕ,
    ⌜args = [a, ds.length] ∧ r = ds.count 1⌝ * Assn.list a ds

theorem countOnes_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some countOnes) : Meets w p f (countOnesSpec w) := by
  sep_enter ds with hw ha
  sep_step
  sep_for fun i => ⟨[a, ds.length, (ds.take i).count 1, i], i ≤ ds.length,
    15 * (ds.length - i) + 5, [Assn.list a ds]⟩
  · have hcnt : (ds.take (i + 1)).count 1 = (ds.take i).count 1 + if ds[i] = 1 then 1 else 0 := by
      rw [List.take_add_one, List.getElem?_eq_getElem hhi]
      simp only [Option.toList_some, List.count_append, List.count_singleton]
      by_cases h : ds[i] = 1 <;> simp [h]
    have hle : (ds.take i).count 1 ≤ i := by
      have := List.count_le_length (a := 1) (l := ds.take i)
      simp only [List.length_take] at this
      wr_omega
    have hb : (ds.take i).count 1 + (if ds[i] = 1 then 1 else 0) < 2 ^ w := by
      split <;> wr_omega
    sep_run
  · rw [List.take_length]
    sep_run

/-- A list of words in four parts. -/
theorem list_encode_split (out A B : ℕ) (X Y Z : List ℕ) :
    Assn.list out [A, B] * Assn.list (out + 2) X * Assn.list (out + 2 + X.length) Y *
      Assn.list (out + 2 + X.length + Y.length) Z = Assn.list out (A :: B :: (X ++ Y ++ Z)) := by
  rw [show A :: B :: (X ++ Y ++ Z) = [A, B] ++ (X ++ (Y ++ Z)) by simp, Assn.list_append,
    Assn.list_append, Assn.list_append]
  simp only [mul_assoc, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd]

/-- Write the mesh of order `m` of the word of the digits at `a`, whose Euler genus is `g`. -/
wram_def writeMesh (ring up pairs : ℕ) (a, len, g, m, out) {
  k := 2 * g * m
  n := m * k
  c := (m - 1) * k
  mem[out] := n
  mem[out + 1] := n + c + g * m
  t := ring(out + 2, n, k)
  t := up(out + 2 + 2 * n, 0, k, c)
  t := pairs(a, len, m, out + 2 + 2 * n + 2 * c)
  return 0
}

/-- The writer leaves the words of the mesh `surfaceMesh (wordOfDigits ds) M` in the block. Its
cost is linear in the number of edges of the mesh. -/
def writeMeshSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (ds, M) args => ⨆ (a : ℕ) (out : ℕ),
    ⌜args = [a, ds.length, (wordOfDigits ds).eulerGenus, M, out] ∧ 4 < 2 ^ w ∧ 1 ≤ M ∧
      a + ds.length < 2 ^ w ∧ out + (surfaceMesh (wordOfDigits ds) M).encode.length < 2 ^ w⌝ *
    Assn.list a ds * Assn.block out (surfaceMesh (wordOfDigits ds) M).encode.length *
    $ ((60 * (surfaceMesh (wordOfDigits ds) M).m + (80 * M + 130) * ds.length + 200 : ℕ) : ℤ)
  post := fun (ds, M) args r => ⨆ (a : ℕ) (out : ℕ),
    ⌜args = [a, ds.length, (wordOfDigits ds).eulerGenus, M, out] ∧ r = 0⌝ *
    Assn.list a ds * Assn.list out (surfaceMesh (wordOfDigits ds) M).encode

theorem writeMesh_meets {w : ℕ} {p : Program} {f ring up pairs : ℕ}
    (hp : p.procs[f]? = some (writeMesh ring up pairs))
    (hRing : Meets w p ring (writeRingEdgesSpec w)) (hUp : Meets w p up (writeUpPairsSpec w))
    (hPairs : Meets w p pairs (writeMeshPairsSpec w)) :
    Meets w p f (writeMeshSpec w) := by
  sep_enter ⟨ds, M⟩ with hw hM ha hout
  wr_set g := (wordOfDigits ds).eulerGenus with hg
  have hbck : (wordOfDigits ds).blockCount * M = 2 * g * M := by rw [blockCount_eq]
  have henc := surfaceMesh_encode (wordOfDigits ds) M
  have hm := surfaceMesh_m (wordOfDigits ds) M
  rw [hbck, ← hg] at henc hm
  have hlen : (surfaceMesh (wordOfDigits ds) M).encode.length =
      2 + 2 * (M * (2 * g * M)) + 2 * ((M - 1) * (2 * g * M)) + 2 * g * M := by
    rw [henc]
    simp only [List.length_cons, List.length_append, length_pairWords, List.length_map,
      List.length_range, surfaceWordPairs, length_surfaceWordPairsAux, ← hg]
    ring
  have hkn : 2 * g * M ≤ M * (2 * g * M) := Nat.le_mul_of_pos_left _ (by wr_omega)
  sep_apply (show Assn.block out (surfaceMesh (wordOfDigits ds) M).encode.length =
      Assn.block out 2 * Assn.block (out + 2) (2 * (M * (2 * g * M))) *
      Assn.block (out + 2 + 2 * (M * (2 * g * M))) (2 * ((M - 1) * (2 * g * M))) *
      Assn.block (out + 2 + 2 * (M * (2 * g * M)) + 2 * ((M - 1) * (2 * g * M)))
        ((wordOfDigits ds).blockCount * M) by
    rw [hlen, hbck, show 2 + 2 * (M * (2 * g * M)) + 2 * ((M - 1) * (2 * g * M)) + 2 * g * M =
      2 + (2 * (M * (2 * g * M)) + (2 * ((M - 1) * (2 * g * M)) + 2 * g * M)) by ring,
      Assn.block_add, Assn.block_add, Assn.block_add]
    simp only [mul_assoc, Nat.add_assoc])
  sep_apply (show Assn.block out 2 = ⨆ ys : List ℕ, ⌜ys.length = 2⌝ * Assn.list out ys from rfl)
  have hys : ys.length = 2 := by assumption
  have hgm : 2 * g * M = 2 * (g * M) := by ring
  have h2g : 2 * g ≤ 2 * g * M := Nat.le_mul_of_pos_right _ hM
  rw [hm]
  sep_step
  subst hk
  sep_step
  sep_step
  subst hc
  sep_step
  sep_step
  have hys2 : (ys.set 0 (M * (2 * g * M))).set 1
      (M * (2 * g * M) + (M - 1) * (2 * g * M) + g * M) =
      [M * (2 * g * M), M * (2 * g * M) + (M - 1) * (2 * g * M) + g * M] := by
    match ys, hys with
    | [_, _], _ => rfl
  sep_apply (show Assn.list out ((ys.set 0 (M * (2 * g * M))).set 1
      (M * (2 * g * M) + (M - 1) * (2 * g * M) + g * M)) =
      Assn.list out [M * (2 * g * M), M * (2 * g * M) + (M - 1) * (2 * g * M) + g * M] by
    rw [hys2])
  sep_step from (M * (2 * g * M), 2 * g * M)
  sep_step from (0, 2 * g * M, (M - 1) * (2 * g * M))
  sep_step from (ds, M)
  have hR : (pairWords ((List.range (M * (2 * g * M))).map (ringEdge (2 * g * M)))).length =
      2 * (M * (2 * g * M)) := by simp
  have hC : (pairWords ((List.range ((M - 1) * (2 * g * M))).map
      (fun j => (0 + j, 2 * g * M + j)))).length = 2 * ((M - 1) * (2 * g * M)) := by simp
  sep_apply (show Assn.list out [M * (2 * g * M), M * (2 * g * M) + (M - 1) * (2 * g * M) + g * M] *
      Assn.list (out + 2) (pairWords ((List.range (M * (2 * g * M))).map (ringEdge (2 * g * M)))) *
      Assn.list (out + 2 + 2 * (M * (2 * g * M)))
        (pairWords ((List.range ((M - 1) * (2 * g * M))).map (fun j => (0 + j, 2 * g * M + j)))) *
      Assn.list (out + 2 + 2 * (M * (2 * g * M)) + 2 * ((M - 1) * (2 * g * M)))
        (pairWords (surfaceWordPairs (wordOfDigits ds) M)) =
      Assn.list out (surfaceMesh (wordOfDigits ds) M).encode by
    rw [henc, ← list_encode_split, hR, hC])
  sep_run

end MinorDecomp
