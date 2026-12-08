module

public import MinorDecomp.Dyn.WramPrefixData
public import MinorDecomp.Statement.Graph

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Flat Tree Decomposition Graph Extraction (`tdExtractGraph`)

Extracts the encoded simple graph `Graph.encode G₀` (`G₀.IsSimple ∧ G₀.adj = G`) directly from
the flat annotated binary tree decomposition arrays `(bagLen, bag, edges)` in `O(m · (B² + 1) + 1)`
time, used by `dynShrink` before invoking `LeanContract`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

section GraphExtractMath

/-- Flat encoding of an edge list `(u, v)` as `[u₀, v₀, u₁, v₁, ...]`. -/
def flatPairs (ps : List (ℕ × ℕ)) : List ℕ :=
  ps.flatMap fun p => [p.1, p.2]

lemma flatPairs_append (ps qs : List (ℕ × ℕ)) :
    flatPairs (ps ++ qs) = flatPairs ps ++ flatPairs qs := by
  simp [flatPairs]

lemma flatPairs_singleton (p : ℕ × ℕ) : flatPairs [p] = [p.1, p.2] := by
  simp [flatPairs]

lemma flatPairs_length (ps : List (ℕ × ℕ)) : (flatPairs ps).length = 2 * ps.length := by
  induction ps with
  | nil => simp [flatPairs]
  | cons p tl ih =>
    simp only [flatPairs, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    wr_omega

lemma graph_encode_eq_cons_flatPairs (G : Graph) :
    G.encode = G.n :: G.m :: flatPairs G.edges := rfl

/-- Edges `(bagRow[i], bagRow[j])` with `i < j < k` where `adjRow[i * B + j] = 1`. -/
def extractRowEdgesTake (B : ℕ) (bagRow adjRow : List ℕ) (i : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | j + 1 =>
    extractRowEdgesTake B bagRow adjRow i j ++
      (if i < j ∧ adjRow.getD (i * B + j) 0 = 1 then [(bagRow.getD i 0, bagRow.getD j 0)] else [])

/-- All edges `(bagRow[i], bagRow[j])` for `i < j < lx` where `adjRow[i * B + j] = 1`. -/
def extractRowEdges (B : ℕ) (bagRow adjRow : List ℕ) (i lx : ℕ) : List (ℕ × ℕ) :=
  extractRowEdgesTake B bagRow adjRow i lx

lemma extractRowEdgesTake_le (B : ℕ) (bagRow adjRow : List ℕ) (i : ℕ) :
    ∀ k ≤ i + 1, extractRowEdgesTake B bagRow adjRow i k = []
  | 0, _ => rfl
  | j + 1, hk => by
    dsimp only [extractRowEdgesTake]
    have hnot : ¬ (i < j ∧ adjRow.getD (i * B + j) 0 = 1) := by wr_omega
    simp only [hnot, ↓reduceIte, List.append_nil]
    exact extractRowEdgesTake_le B bagRow adjRow i j (by wr_omega)

lemma mem_extractRowEdgesTake_iff (B : ℕ) (bagRow adjRow : List ℕ) (i : ℕ) :
    ∀ k p, p ∈ extractRowEdgesTake B bagRow adjRow i k ↔
      ∃ j, i < j ∧ j < k ∧ adjRow.getD (i * B + j) 0 = 1 ∧ p = (bagRow.getD i 0, bagRow.getD j 0)
  | 0, p => by simp [extractRowEdgesTake]
  | j + 1, p => by
    simp only [extractRowEdgesTake, List.mem_append, mem_extractRowEdgesTake_iff B bagRow adjRow i j]
    constructor
    · rintro (⟨j', h1, h2, h3, h4⟩ | h)
      · exact ⟨j', h1, by wr_omega, h3, h4⟩
      · split_ifs at h with hc
        · simp only [List.mem_singleton] at h
          exact ⟨j, hc.1, by wr_omega, hc.2, h⟩
        · simp at h
    · rintro ⟨j', h1, h2, h3, h4⟩
      by_cases hlt : j' < j
      · exact Or.inl ⟨j', h1, hlt, h3, h4⟩
      · have heq : j' = j := by wr_omega
        subst heq; right
        simp only [h1, h3, and_self, ↓reduceIte, List.mem_singleton]
        exact h4

/-- Edges in rows `0 .. r - 1` of one bag. -/
def extractBagEdgesTake (B : ℕ) (bagRow adjRow : List ℕ) (lx : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | i + 1 => extractBagEdgesTake B bagRow adjRow lx i ++ extractRowEdges B bagRow adjRow i lx

/-- All edges of one bag `lx`. -/
def extractBagEdges (B : ℕ) (bagRow adjRow : List ℕ) (lx : ℕ) : List (ℕ × ℕ) :=
  extractBagEdgesTake B bagRow adjRow lx lx

lemma mem_extractBagEdgesTake_iff (B : ℕ) (bagRow adjRow : List ℕ) (lx : ℕ) :
    ∀ r p, p ∈ extractBagEdgesTake B bagRow adjRow lx r ↔
      ∃ i j, i < r ∧ i < j ∧ j < lx ∧ adjRow.getD (i * B + j) 0 = 1 ∧
        p = (bagRow.getD i 0, bagRow.getD j 0)
  | 0, p => by simp [extractBagEdgesTake]
  | r + 1, p => by
    simp only [extractBagEdgesTake, List.mem_append, mem_extractBagEdgesTake_iff B bagRow adjRow lx r,
      extractRowEdges, mem_extractRowEdgesTake_iff]
    constructor
    · rintro (⟨i, j, h1, h2, h3, h4, h5⟩ | ⟨j, h2, h3, h4, h5⟩)
      · exact ⟨i, j, by wr_omega, h2, h3, h4, h5⟩
      · exact ⟨r, j, by wr_omega, h2, h3, h4, h5⟩
    · rintro ⟨i, j, h1, h2, h3, h4, h5⟩
      by_cases hlt : i < r
      · exact Or.inl ⟨i, j, hlt, h2, h3, h4, h5⟩
      · have heq : i = r := by wr_omega
        subst heq; exact Or.inr ⟨j, h2, h3, h4, h5⟩

/-- Edges extracted across nodes `0 .. x - 1`. -/
def extractGraphEdges (B : ℕ) (blList bagFlat edgesFlat : List ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | x + 1 =>
    extractGraphEdges B blList bagFlat edgesFlat x ++
      extractBagEdges B (flatRow bagFlat B x) (flatRow edgesFlat (B * B) x) (blList.getD x 0)

lemma mem_extractGraphEdges_iff (B : ℕ) (blList bagFlat edgesFlat : List ℕ) :
    ∀ m p, p ∈ extractGraphEdges B blList bagFlat edgesFlat m ↔
      ∃ x < m, p ∈ extractBagEdges B (flatRow bagFlat B x) (flatRow edgesFlat (B * B) x) (blList.getD x 0)
  | 0, p => by simp [extractGraphEdges]
  | m + 1, p => by
    simp only [extractGraphEdges, List.mem_append, mem_extractGraphEdges_iff B blList bagFlat edgesFlat m]
    constructor
    · rintro (⟨x, hx, hp⟩ | hp)
      · exact ⟨x, by wr_omega, hp⟩
      · exact ⟨m, by wr_omega, hp⟩
    · rintro ⟨x, hx, hp⟩
      by_cases hlt : x < m
      · exact Or.inl ⟨x, hlt, hp⟩
      · have heq : x = m := by wr_omega
        subst heq; exact Or.inr hp

/-- For a canonical `FinGraph` `H` (`H.verts.card ≤ B`), `extractBagEdges` produces the exact
canonical ordered edge list `{(u, v) | u < v ∧ s(u, v) ∈ H.edges}` with no duplicates. -/
lemma extractBagEdges_canonical_spec {B : ℕ} {H : FinGraph}
    (hcan : H.IsCanonical) (hB : H.verts.card ≤ B) :
    (∀ p ∈ extractBagEdges B (encodeBagRow B H.verts) (encodeClAdj B H) H.verts.card,
      p.1 < p.2 ∧ s(p.1, p.2) ∈ H.edges) ∧
    (∀ u v, u < v → s(u, v) ∈ H.edges →
      (u, v) ∈ extractBagEdges B (encodeBagRow B H.verts) (encodeClAdj B H) H.verts.card) ∧
    ((extractBagEdges B (encodeBagRow B H.verts) (encodeClAdj B H) H.verts.card).map
      fun p => s(p.1, p.2)).Nodup := by
  wr_set vs := H.verts.sort (· ≤ ·)
  have hvs_len : vs.length = H.verts.card := Finset.length_sort _
  have hvs_pw : vs.Pairwise (· < ·) :=
    ((Finset.pairwise_sort H.verts (· ≤ ·)).and (Finset.sort_nodup H.verts (· ≤ ·))).imp
      fun h => lt_of_le_of_ne h.1 h.2
  have hrow_get : ∀ i < H.verts.card, (encodeBagRow B H.verts).getD i 0 = vs.getD i 0 := by
    intro i hi
    unfold encodeBagRow
    rw [List.getD_eq_getElem _ 0 (by rw [List.length_append, Finset.length_sort]; wr_omega),
      List.getElem_append_left (by rw [Finset.length_sort]; wr_omega),
      List.getD_eq_getElem _ 0 (by wr_omega)]
  have hlt_of_idx : ∀ i j, i < j → j < H.verts.card → vs.getD i 0 < vs.getD j 0 := by
    intro i j hij hj
    rw [List.getD_eq_getElem _ 0 (by wr_omega), List.getD_eq_getElem _ 0 (by wr_omega)]
    exact List.pairwise_iff_getElem.mp hvs_pw i j (by wr_omega) (by wr_omega) hij
  have hadj_iff : ∀ i j, i < H.verts.card → j < H.verts.card →
      ((encodeClAdj B H).getD (i * B + j) 0 = 1 ↔
        vs.getD i 0 ≠ vs.getD j 0 ∧ s(vs.getD i 0, vs.getD j 0) ∈ H.edges) := by
    intro i j hi hj
    rw [encodeClAdj_getD_lt hB hi hj]
    split_ifs with h
    · simp only [true_iff]
      rcases h with ⟨hne, _, _, he⟩
      exact ⟨hne, he⟩
    · simp only [show (0 : ℕ) ≠ 1 by wr_omega, false_iff]
      rintro ⟨hne, he⟩
      apply h
      have hi_mem : vs.getD i 0 ∈ H.verts := by
        rw [List.getD_eq_getElem _ 0 (by wr_omega)]
        exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
      have hj_mem : vs.getD j 0 ∈ H.verts := by
        rw [List.getD_eq_getElem _ 0 (by wr_omega)]
        exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
      exact ⟨hne, hi_mem, hj_mem, he⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rw [extractBagEdges, mem_extractBagEdgesTake_iff] at hp
    rcases hp with ⟨i, j, hi, hij, hj, hadj, rfl⟩
    rw [hrow_get i hi, hrow_get j hj]
    exact ⟨hlt_of_idx i j hij hj, ((hadj_iff i j hi hj).mp hadj).2⟩
  · intro u v huv he
    have hu_mem : u ∈ H.verts := (hcan s(u, v) he).2 u (by simp)
    have hv_mem : v ∈ H.verts := (hcan s(u, v) he).2 v (by simp)
    have hu_vs : u ∈ vs := (Finset.mem_sort (· ≤ ·)).mpr hu_mem
    have hv_vs : v ∈ vs := (Finset.mem_sort (· ≤ ·)).mpr hv_mem
    obtain ⟨i, hi, hui⟩ := List.getElem_of_mem hu_vs
    obtain ⟨j, hj, hvj⟩ := List.getElem_of_mem hv_vs
    have hi' : i < H.verts.card := by wr_omega
    have hj' : j < H.verts.card := by wr_omega
    have hu_gd : vs.getD i 0 = u := by rw [List.getD_eq_getElem _ 0 hi, hui]
    have hv_gd : vs.getD j 0 = v := by rw [List.getD_eq_getElem _ 0 hj, hvj]
    have hij : i < j := by
      by_contra hge
      rcases lt_or_eq_of_le (Nat.le_of_not_lt hge) with hji | rfl
      · have := hlt_of_idx j i hji hi'; wr_omega
      · wr_omega
    rw [extractBagEdges, mem_extractBagEdgesTake_iff]
    refine ⟨i, j, hi', hij, hj', (hadj_iff i j hi' hj').mpr ⟨by wr_omega, by rw [hu_gd, hv_gd]; exact he⟩, ?_⟩
    rw [hrow_get i hi', hrow_get j hj', hu_gd, hv_gd]
  · -- Pairwise distinctness of `s(u, v)` from strictly increasing `(i, j)`
    have hnd_row : ∀ i (hi : i < H.verts.card) k (hk : k ≤ H.verts.card),
        ((extractRowEdgesTake B (encodeBagRow B H.verts) (encodeClAdj B H) i k).map
          fun p => s(p.1, p.2)).Nodup := by
      intro i hi k hk
      induction k with
      | zero => simp [extractRowEdgesTake]
      | succ j ih =>
        dsimp only [extractRowEdgesTake]
        rw [List.map_append, List.nodup_append]
        refine ⟨ih (by wr_omega), ?_, ?_⟩
        · split_ifs <;> simp
        · intro a ha b hb
          split_ifs at hb with hc
          · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
            subst hb
            rw [List.mem_map] at ha
            rcases ha with ⟨p, hp, rfl⟩
            rw [mem_extractRowEdgesTake_iff] at hp
            rcases hp with ⟨j', h1, h2, _, rfl⟩
            intro heq
            rw [hrow_get i hi, hrow_get j' (by wr_omega), hrow_get j (by wr_omega)] at heq
            have hlt1 := hlt_of_idx i j' h1 (by wr_omega)
            have hlt2 := hlt_of_idx j' j h2 (by wr_omega)
            rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩ <;> wr_omega
          · simp at hb
    have hnd_bag : ∀ r (hr : r ≤ H.verts.card),
        ((extractBagEdgesTake B (encodeBagRow B H.verts) (encodeClAdj B H) H.verts.card r).map
          fun p => s(p.1, p.2)).Nodup := by
      intro r hr
      induction r with
      | zero => simp [extractBagEdgesTake]
      | succ i ih =>
        dsimp only [extractBagEdgesTake]
        rw [List.map_append, List.nodup_append]
        refine ⟨ih (by wr_omega), hnd_row i (by wr_omega) H.verts.card le_rfl, ?_⟩
        intro a ha b hb
        rw [List.mem_map] at ha hb
        rcases ha with ⟨p1, hp1, rfl⟩
        rcases hb with ⟨p2, hp2, rfl⟩
        rw [mem_extractBagEdgesTake_iff] at hp1
        rw [extractRowEdges, mem_extractRowEdgesTake_iff] at hp2
        rcases hp1 with ⟨i1, j1, hi1, hij1, hj1, _, rfl⟩
        rcases hp2 with ⟨j2, hij2, hj2, _, rfl⟩
        intro heq
        rw [hrow_get i1 (by wr_omega), hrow_get j1 hj1, hrow_get i (by wr_omega), hrow_get j2 hj2] at heq
        have h1 := hlt_of_idx i1 i hi1 (by wr_omega)
        have h2 := hlt_of_idx i1 j1 hij1 hj1
        have h3 := hlt_of_idx i j2 hij2 hj2
        rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> wr_omega
    exact hnd_bag H.verts.card le_rfl

end GraphExtractMath

/-! ## Verified Word-RAM Graph Extraction Procedures (`graphExtractMod`) -/

section WramGraphExtract

private lemma block_two_pop_ge (p cap : ℕ) (h : 2 ≤ cap) :
    Assn.block p cap = (⨆ a : ℕ, ⨆ b : ℕ, Assn.list p [a, b]) * Assn.block (p + 2) (cap - 2) := by
  have hc : cap = 2 + (cap - 2) := by wr_omega
  conv_lhs => rw [hc, Assn.block_add]
  congr 1
  simp only [Assn.block]
  apply le_antisymm
  · rw [iSup_le_iff]; intro l
    by_cases hl : l.length = 2
    · cases l with
      | nil => simp at hl
      | cons a l1 =>
        cases l1 with
        | nil => simp at hl
        | cons b l2 =>
          cases l2 with
          | nil =>
            simp only [hl, Assn.pure_true, one_mul]
            exact le_trans (le_iSup (fun b' => Assn.list p [a, b']) b)
              (le_iSup (fun a' => ⨆ b', Assn.list p [a', b']) a)
          | cons _ _ => simp at hl
    · simp only [hl, Assn.pure_false_mul]; exact bot_le
  · rw [iSup_le_iff]; intro a; rw [iSup_le_iff]; intro b
    exact le_trans (by simp) (le_iSup (fun l : List ℕ => ⌜l.length = 2⌝ * Assn.list p l) [a, b])

/-- Scans `j = i + 1 .. lx - 1` for one row `i` of a bag adjacency matrix, appending `(u, v)`
pairs to `pPairs + 2 * cnt` and returning the updated pair count. -/
wram_def tdExtractEdgesRow (pBagRow, pAdjRow, B, lx, i, pPairs, cnt0) {
  u := mem[pBagRow + i]
  cnt := cnt0
  j := i + 1
  while j < lx {
    e := mem[pAdjRow + i * B + j]
    if e == 1 {
      v := mem[pBagRow + j]
      off := 2 * cnt
      mem[pPairs + off] := u
      mem[pPairs + off + 1] := v
      cnt := cnt + 1
    }
    j := j + 1
  }
  return cnt
}

structure ExtractRowIn where
  B : ℕ
  lx : ℕ
  i : ℕ
  capPairs : ℕ
  bagRow : List ℕ
  adjRow : List ℕ
  acc0 : List (ℕ × ℕ)

def tdExtractEdgesRowSpec (ws : ℕ) : Spec ExtractRowIn where
  pre := fun d args =>
    ⨆ (pBagRow : ℕ) (pAdjRow : ℕ) (pPairs : ℕ),
      ⌜args = [pBagRow, pAdjRow, d.B, d.lx, d.i, pPairs, d.acc0.length] ∧
        d.i < d.lx ∧ d.lx ≤ d.B ∧ d.bagRow.length = d.B ∧ d.adjRow.length = d.B * d.B ∧
        d.acc0.length + (extractRowEdges d.B d.bagRow d.adjRow d.i d.lx).length ≤ d.capPairs ∧
        pPairs + 2 * d.capPairs < 2 ^ ws ∧
        d.B * d.B + 2 * d.capPairs + 32 < 2 ^ ws⌝ *
      Assn.list pBagRow d.bagRow * Assn.list pAdjRow d.adjRow *
      Assn.list pPairs (flatPairs d.acc0) *
      Assn.block (pPairs + 2 * d.acc0.length) (2 * (d.capPairs - d.acc0.length))
  post := fun d args cntOut =>
    ⨆ (pBagRow : ℕ) (pAdjRow : ℕ) (pPairs : ℕ),
      let acc' := d.acc0 ++ extractRowEdges d.B d.bagRow d.adjRow d.i d.lx
      ⌜args = [pBagRow, pAdjRow, d.B, d.lx, d.i, pPairs, d.acc0.length] ∧
        cntOut = acc'.length⌝ *
      Assn.list pBagRow d.bagRow * Assn.list pAdjRow d.adjRow *
      Assn.list pPairs (flatPairs acc') *
      Assn.block (pPairs + 2 * acc'.length) (2 * (d.capPairs - acc'.length))

private irreducible_def ExtractRowInv (d : ExtractRowIn) (j : ℕ) (cur : List (ℕ × ℕ)) : Prop :=
  d.i + 1 ≤ j ∧ j ≤ d.lx ∧ cur = d.acc0 ++ extractRowEdgesTake d.B d.bagRow d.adjRow d.i j

set_option maxHeartbeats 600000 in
theorem tdExtractEdgesRow_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some tdExtractEdgesRow) :
    Meets ws prog f ((tdExtractEdgesRowSpec ws).withCost fun d _ => 80 * d.lx + 40) := by
  sep_enter d with hi_lx hlx_B hblen halen hfit hpP_ws hws
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have h2_ws : 2 < 2 ^ ws := by wr_omega
  have hpB_end : pBagRow + d.B ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpA_end : pAdjRow + d.B * d.B ≤ 2 ^ ws := by
    have := hwords_2 (List.ne_nil_of_length_pos (by rw [halen]; exact Nat.mul_pos (by wr_omega) (by wr_omega))); wr_omega
  have hpP_end : pPairs + 2 * d.capPairs < 2 ^ ws := hpP_ws
  have hiB_le : d.i * d.B + d.lx ≤ d.B * d.B := by
    have h1 : (d.i + 1) * d.B ≤ d.B * d.B := Nat.mul_le_mul_right d.B (by wr_omega)
    have h2 : (d.i + 1) * d.B = d.i * d.B + d.B := by ring
    wr_omega
  have hi_get : d.bagRow[d.i]'(by wr_omega) = d.bagRow.getD d.i 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  sep_step -- u := mem[pBagRow + i]
  sep_step -- cnt := cnt0
  sep_step -- j := i + 1
  sep_while (fun st : ℕ × List (ℕ × ℕ) × ℕ × ℕ × ℕ =>
    (⟨[pBagRow, pAdjRow, d.B, d.lx, d.i, pPairs, d.acc0.length,
        d.bagRow[d.i]'(by wr_omega), st.2.1.length, st.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
      ExtractRowInv d st.1 st.2.1,
      80 * (d.lx - st.1) + 12,
      [Assn.list pBagRow d.bagRow, Assn.list pAdjRow d.adjRow,
       Assn.list pPairs (flatPairs st.2.1),
       Assn.block (pPairs + 2 * st.2.1.length) (2 * (d.capPairs - st.2.1.length))]⟩ : SInv))
    (fun st => d.lx - st.1)
    from (d.i + 1, d.acc0, 0, 0, 0)
    with ⟨j, cur, e0, v0, off0⟩
  · rw [ExtractRowInv_def] at hinv
    rcases hinv with ⟨hj_ge, hj_le, hcur⟩
    have hj_lt : j < d.lx := by wr_omega
    have hcur_le : cur.length ≤ d.capPairs := by
      have hsub : (extractRowEdgesTake d.B d.bagRow d.adjRow d.i j).length ≤
          (extractRowEdges d.B d.bagRow d.adjRow d.i d.lx).length := by
        have hmono : ∀ a b, a ≤ b →
            (extractRowEdgesTake d.B d.bagRow d.adjRow d.i a).length ≤
            (extractRowEdgesTake d.B d.bagRow d.adjRow d.i b).length := by
          intro a b hab; induction hab with
          | refl => exact le_rfl
          | step _ ih => dsimp only [extractRowEdgesTake]; rw [List.length_append]; wr_omega
        exact hmono j d.lx hj_le
      rw [hcur, List.length_append]; wr_omega
    have hiBj_lt : d.i * d.B + j < d.adjRow.length := by wr_omega
    have hiBj_get : d.adjRow[d.i * d.B + j]'hiBj_lt = d.adjRow.getD (d.i * d.B + j) 0 :=
      (List.getD_eq_getElem _ 0 hiBj_lt).symm
    have hj_get : d.bagRow[j]'(by wr_omega) = d.bagRow.getD j 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hpA_ij : pAdjRow + d.i * d.B + j < 2 ^ ws := by wr_omega
    have hiB_ws : d.i * d.B < 2 ^ ws := by wr_omega
    have hpA_iB : pAdjRow + d.i * d.B < 2 ^ ws := by wr_omega
    sep_step -- e := mem[pAdjRow + i * B + j]
    subst he
    sep_step -- seq_assoc
    sep_step -- if e == 1
    · have he1 : d.adjRow.getD (d.i * d.B + j) 0 = 1 := by rw [← hiBj_get]; exact hcond_1
      have hcur_lt : cur.length < d.capPairs := by
        have hstep_le : (extractRowEdgesTake d.B d.bagRow d.adjRow d.i (j + 1)).length ≤
            (extractRowEdges d.B d.bagRow d.adjRow d.i d.lx).length := by
          have hmono : ∀ a b, a ≤ b →
              (extractRowEdgesTake d.B d.bagRow d.adjRow d.i a).length ≤
              (extractRowEdgesTake d.B d.bagRow d.adjRow d.i b).length := by
            intro a b hab; induction hab with
            | refl => exact le_rfl
            | step _ ih => dsimp only [extractRowEdgesTake]; rw [List.length_append]; wr_omega
          exact hmono (j + 1) d.lx (by wr_omega)
        have hadd1 : (extractRowEdgesTake d.B d.bagRow d.adjRow d.i (j + 1)).length =
            (extractRowEdgesTake d.B d.bagRow d.adjRow d.i j).length + 1 := by
          dsimp only [extractRowEdgesTake]
          simp only [show d.i < j by wr_omega, he1, and_self, ↓reduceIte, List.length_append, List.length_singleton]
        rw [hcur, List.length_append]; wr_omega
      have h2cnt_ws : 2 * cur.length < 2 ^ ws := by wr_omega
      have hpP_off : pPairs + 2 * cur.length < 2 ^ ws := by wr_omega
      have hpP_off1 : pPairs + 2 * cur.length + 1 < 2 ^ ws := by wr_omega
      have hpB_j : pBagRow + j < 2 ^ ws := by wr_omega
      sep_step -- seq_assoc
      sep_step -- v := mem[pBagRow + j]
      subst hv
      sep_step -- off := 2 * cnt
      subst hoff
      sep_apply (block_two_pop_ge (pPairs + 2 * cur.length) (2 * (d.capPairs - cur.length)) (by wr_omega))
      sep_step -- seq_assoc
      sep_step -- mem[pPairs + off] := u
      sep_step -- seq_assoc
      sep_step -- mem[pPairs + off + 1] := v
      wr_set cur' := cur ++ [(d.bagRow.getD d.i 0, d.bagRow.getD j 0)]
      have hcur'_eq : cur' = d.acc0 ++ extractRowEdgesTake d.B d.bagRow d.adjRow d.i (j + 1) := by
        dsimp only [cur', extractRowEdgesTake]
        rw [hcur, List.append_assoc]
        simp only [show d.i < j by wr_omega, he1, and_self, ↓reduceIte]
      have hlist_merge : Assn.list pPairs (flatPairs cur) *
          Assn.list (pPairs + 2 * cur.length)
            (([a, b].set 0 (d.bagRow[d.i]'(by wr_omega))).set 1 (d.bagRow[j]'(by wr_omega))) =
          Assn.list pPairs (flatPairs cur') := by
        have hfp : flatPairs cur' = flatPairs cur ++ [d.bagRow.getD d.i 0, d.bagRow.getD j 0] := by
          simp [cur', flatPairs_append, flatPairs_singleton]
        rw [hfp, Assn.list_append, flatPairs_length, hi_get, hj_get]; rfl
      have hblk_eq : Assn.block (pPairs + 2 * cur.length + 2) (2 * (d.capPairs - cur.length) - 2) =
          Assn.block (pPairs + 2 * cur'.length) (2 * (d.capPairs - cur'.length)) := by
        have hlen' : cur'.length = cur.length + 1 := by simp [cur']
        rw [hlen']; congr 1 <;> wr_omega
      sep_apply hlist_merge
      sep_apply hblk_eq
      sep_step -- cnt := cnt + 1
      have hcnt'_eq : cur.length + 1 = cur'.length := by simp [cur']
      sep_step -- j := j + 1
      rw [ExtractRowInv_def]; exact ⟨by wr_omega, by wr_omega, hcur'_eq⟩
    · have he0 : d.adjRow.getD (d.i * d.B + j) 0 ≠ 1 := by rw [← hiBj_get]; exact hcond_1
      have hcur'_eq : cur = d.acc0 ++ extractRowEdgesTake d.B d.bagRow d.adjRow d.i (j + 1) := by
        dsimp only [extractRowEdgesTake]
        rw [hcur]
        simp only [he0, and_false, ↓reduceIte, List.append_nil]
      sep_step -- skip
      sep_step -- j := j + 1
      rw [ExtractRowInv_def]; exact ⟨by wr_omega, by wr_omega, hcur'_eq⟩
  · rw [ExtractRowInv_def] at hinv
    rcases hinv with ⟨hj_ge, hj_le, hcur⟩
    have hj_eq : j = d.lx := by wr_omega
    subst hj_eq; subst hcur
    dsimp only [extractRowEdges]
    sep_step -- return cnt
  · rw [ExtractRowInv_def]
    refine ⟨le_rfl, by wr_omega, ?_⟩
    rw [extractRowEdgesTake_le d.B d.bagRow d.adjRow d.i (d.i + 1) le_rfl, List.append_nil]

/-- Extracts all edges from one bag `(pBagRow, pAdjRow, lx)` into `pPairs`, returning updated count. -/
wram_def tdExtractEdgesBag (rowP : ℕ) (pBagRow, pAdjRow, B, lx, pPairs, cnt0) {
  cnt := cnt0
  i := 0
  while i < lx {
    cnt := rowP(pBagRow, pAdjRow, B, lx, i, pPairs, cnt)
    i := i + 1
  }
  return cnt
}

structure ExtractBagIn where
  B : ℕ
  lx : ℕ
  capPairs : ℕ
  bagRow : List ℕ
  adjRow : List ℕ
  acc0 : List (ℕ × ℕ)

def tdExtractEdgesBagSpec (ws : ℕ) : Spec ExtractBagIn where
  pre := fun d args =>
    ⨆ (pBagRow : ℕ) (pAdjRow : ℕ) (pPairs : ℕ),
      ⌜args = [pBagRow, pAdjRow, d.B, d.lx, pPairs, d.acc0.length] ∧
        d.lx ≤ d.B ∧ d.bagRow.length = d.B ∧ d.adjRow.length = d.B * d.B ∧
        d.acc0.length + (extractBagEdges d.B d.bagRow d.adjRow d.lx).length ≤ d.capPairs ∧
        pPairs + 2 * d.capPairs < 2 ^ ws ∧
        d.B * d.B + 2 * d.capPairs + 32 < 2 ^ ws⌝ *
      Assn.list pBagRow d.bagRow * Assn.list pAdjRow d.adjRow *
      Assn.list pPairs (flatPairs d.acc0) *
      Assn.block (pPairs + 2 * d.acc0.length) (2 * (d.capPairs - d.acc0.length))
  post := fun d args cntOut =>
    ⨆ (pBagRow : ℕ) (pAdjRow : ℕ) (pPairs : ℕ),
      let acc' := d.acc0 ++ extractBagEdges d.B d.bagRow d.adjRow d.lx
      ⌜args = [pBagRow, pAdjRow, d.B, d.lx, pPairs, d.acc0.length] ∧
        cntOut = acc'.length⌝ *
      Assn.list pBagRow d.bagRow * Assn.list pAdjRow d.adjRow *
      Assn.list pPairs (flatPairs acc') *
      Assn.block (pPairs + 2 * acc'.length) (2 * (d.capPairs - acc'.length))

private irreducible_def ExtractBagInv (d : ExtractBagIn) (i : ℕ) (cur : List (ℕ × ℕ)) : Prop :=
  i ≤ d.lx ∧ cur = d.acc0 ++ extractBagEdgesTake d.B d.bagRow d.adjRow d.lx i

set_option maxHeartbeats 600000 in
theorem tdExtractEdgesBag_meets {ws : ℕ} {prog : Program} {f rowP : ℕ}
    (hp : prog.procs[f]? = some (tdExtractEdgesBag rowP))
    (hrow : Meets ws prog rowP ((tdExtractEdgesRowSpec ws).withCost fun d _ => 80 * d.lx + 40)) :
    Meets ws prog f ((tdExtractEdgesBagSpec ws).withCost fun d _ => d.lx * (80 * d.lx + 75) + 40) := by
  sep_enter d with hlx_B hblen halen hfit hpP_ws hws
  sep_words
  wr_set stepC := 80 * d.lx + 75 with hsc_def
  sep_step -- cnt := cnt0
  sep_step -- i := 0
  sep_while (fun st : ℕ × List (ℕ × ℕ) =>
    (⟨[pBagRow, pAdjRow, d.B, d.lx, pPairs, d.acc0.length, st.2.length, st.1],
      ExtractBagInv d st.1 st.2,
      (d.lx - st.1) * stepC + 12,
      [Assn.list pBagRow d.bagRow, Assn.list pAdjRow d.adjRow,
       Assn.list pPairs (flatPairs st.2),
       Assn.block (pPairs + 2 * st.2.length) (2 * (d.capPairs - st.2.length))]⟩ : SInv))
    (fun st => d.lx - st.1)
    from (0, d.acc0)
    with ⟨i, cur⟩
  · rw [ExtractBagInv_def] at hinv
    rcases hinv with ⟨hi_le, hcur⟩
    have hi_lt : i < d.lx := by wr_omega
    have hfit_i : cur.length + (extractRowEdges d.B d.bagRow d.adjRow i d.lx).length ≤ d.capPairs := by
      have hmono : ∀ a b, a ≤ b →
          (extractBagEdgesTake d.B d.bagRow d.adjRow d.lx a).length ≤
          (extractBagEdgesTake d.B d.bagRow d.adjRow d.lx b).length := by
        intro a b hab; induction hab with
        | refl => exact le_rfl
        | step _ ih => dsimp only [extractBagEdgesTake]; rw [List.length_append]; wr_omega
      have h1 := hmono (i + 1) d.lx (by wr_omega)
      dsimp only [extractBagEdgesTake] at h1
      dsimp only [extractBagEdges] at hfit
      rw [List.length_append] at h1
      rw [hcur, List.length_append]; wr_omega
    have hsplit : ((d.lx : ℤ) - (i : ℤ)) * (stepC : ℤ) =
        ((d.lx : ℤ) - ((i + 1 : ℕ) : ℤ)) * (stepC : ℤ) + (stepC : ℤ) := by push_cast; ring
    sep_step from (ExtractRowIn.mk d.B d.lx i d.capPairs d.bagRow d.adjRow cur)
    sep_step -- i := i + 1
    rw [ExtractBagInv_def]; refine ⟨by wr_omega, ?_⟩
    rw [hcur, List.append_assoc]; rfl
  · rw [ExtractBagInv_def] at hinv
    rcases hinv with ⟨hi_le, hcur⟩
    have hi_eq : i = d.lx := by wr_omega
    subst hi_eq; subst hcur
    dsimp only [extractBagEdges]
    sep_step -- return cnt
  · rw [ExtractBagInv_def]; exact ⟨Nat.zero_le _, by simp [extractBagEdgesTake]⟩

/-- Extracts `Graph.encode ⟨n, edges⟩` from a flat TD `(pBagLen, pBag, pEdges)` on `m` nodes
into `pOut[0..2 + 2 * capPairs)`, returning `edges.length`. -/
wram_def tdExtractGraph (bagP : ℕ) (pBagLen, pBag, pEdges, m, n, B, pOut) {
  mem[pOut] := n
  pPairs := pOut + 2
  cnt := 0
  x := 0
  while x < m {
    lx := mem[pBagLen + x]
    pBR := pBag + x * B
    pAR := pEdges + x * (B * B)
    cnt := bagP(pBR, pAR, B, lx, pPairs, cnt)
    x := x + 1
  }
  mem[pOut + 1] := cnt
  return cnt
}

structure ExtractGraphIn where
  m : ℕ
  n : ℕ
  B : ℕ
  capPairs : ℕ
  blList : List ℕ
  bagFlat : List ℕ
  edgesFlat : List ℕ

def tdExtractGraphSpec (ws : ℕ) : Spec ExtractGraphIn where
  pre := fun d args =>
    ⨆ (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ) (pOut : ℕ),
      ⌜args = [pBagLen, pBag, pEdges, d.m, d.n, d.B, pOut] ∧
        1 ≤ d.B ∧ d.blList.length = d.m ∧ d.bagFlat.length = d.m * d.B ∧
        d.edgesFlat.length = d.m * (d.B * d.B) ∧
        (∀ x < d.m, d.blList.getD x 0 ≤ d.B) ∧
        (extractGraphEdges d.B d.blList d.bagFlat d.edgesFlat d.m).length ≤ d.capPairs ∧
        pOut + 2 + 2 * d.capPairs < 2 ^ ws ∧
        d.n + d.m * (d.B * d.B) + 2 * d.capPairs + 64 < 2 ^ ws⌝ *
      Assn.list pBagLen d.blList * Assn.list pBag d.bagFlat * Assn.list pEdges d.edgesFlat *
      Assn.block pOut (2 + 2 * d.capPairs)
  post := fun d args cntOut =>
    ⨆ (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ) (pOut : ℕ),
      let G0 : Graph := ⟨d.n, extractGraphEdges d.B d.blList d.bagFlat d.edgesFlat d.m⟩
      ⌜args = [pBagLen, pBag, pEdges, d.m, d.n, d.B, pOut] ∧ cntOut = G0.m⌝ *
      Assn.list pBagLen d.blList * Assn.list pBag d.bagFlat * Assn.list pEdges d.edgesFlat *
      Assn.list pOut G0.encode *
      Assn.block (pOut + G0.encode.length) (2 * (d.capPairs - G0.m))

private irreducible_def ExtractGraphInv (d : ExtractGraphIn) (x : ℕ) (cur : List (ℕ × ℕ)) : Prop :=
  x ≤ d.m ∧ cur = extractGraphEdges d.B d.blList d.bagFlat d.edgesFlat x

set_option maxHeartbeats 700000 in
theorem tdExtractGraph_meets {ws : ℕ} {prog : Program} {f bagP : ℕ}
    (hp : prog.procs[f]? = some (tdExtractGraph bagP))
    (hbag : Meets ws prog bagP ((tdExtractEdgesBagSpec ws).withCost fun d _ => d.lx * (80 * d.lx + 75) + 40)) :
    Meets ws prog f ((tdExtractGraphSpec ws).withCost fun d _ =>
      d.m * (d.B * (80 * d.B + 75) + 110) + 60) := by
  sep_enter d with hB1 hbllen hbaglen hedglen hbl_le hfit hpOut_ws hws
  sep_apply (block_two_pop_ge pOut (2 + 2 * d.capPairs) (by wr_omega))
  sep_words
  wr_set stepC := d.B * (80 * d.B + 75) + 110 with hsc_def
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have h2_ws : 2 < 2 ^ ws := by wr_omega
  have hpBL_end : 0 < d.m → pBagLen + d.m ≤ 2 ^ ws := fun h => by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpBag_end : 0 < d.m * d.B → pBag + d.m * d.B ≤ 2 ^ ws := fun h => by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpEdg_end : 0 < d.m * (d.B * d.B) → pEdges + d.m * (d.B * d.B) ≤ 2 ^ ws := fun h => by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpOut_2 : pOut + 2 < 2 ^ ws := by wr_omega
  sep_step -- mem[pOut] := n
  sep_step -- pPairs := pOut + 2
  sep_step -- cnt := 0
  sep_step -- x := 0
  sep_apply (show Assn.block (pOut + 2) (2 + 2 * d.capPairs - 2) =
      Assn.list (pOut + 2) (flatPairs []) * Assn.block (pOut + 2 + 2 * ([] : List (ℕ × ℕ)).length)
        (2 * (d.capPairs - ([] : List (ℕ × ℕ)).length)) by simp [flatPairs])
  sep_while (fun st : ℕ × List (ℕ × ℕ) × ℕ × ℕ × ℕ =>
    (⟨[pBagLen, pBag, pEdges, d.m, d.n, d.B, pOut, pOut + 2, st.2.1.length, st.1,
        st.2.2.1, st.2.2.2.1, st.2.2.2.2],
      ExtractGraphInv d st.1 st.2.1,
      (d.m - st.1) * stepC + 25,
      [Assn.list pBagLen d.blList, Assn.list pBag d.bagFlat, Assn.list pEdges d.edgesFlat,
       Assn.list pOut [d.n, b],
       Assn.list (pOut + 2) (flatPairs st.2.1),
       Assn.block (pOut + 2 + 2 * st.2.1.length) (2 * (d.capPairs - st.2.1.length))]⟩ : SInv))
    (fun st => d.m - st.1)
    from (0, [], 0, 0, 0)
    with ⟨x, cur, lx0, pBR0, pAR0⟩
  · rw [ExtractGraphInv_def] at hinv
    rcases hinv with ⟨hx_le, hcur⟩
    have hx_lt : x < d.m := by wr_omega
    have hlx_le : d.blList.getD x 0 ≤ d.B := hbl_le x hx_lt
    have hlx_get : d.blList[x]'(by wr_omega) = d.blList.getD x 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hB2_ws : d.B * d.B + 2 * d.capPairs + 32 < 2 ^ ws := by
      have : d.B * d.B ≤ d.m * (d.B * d.B) := Nat.le_mul_of_pos_left _ (by wr_omega)
      wr_omega
    have hxB_le : x * d.B ≤ d.m * d.B := Nat.mul_le_mul_right d.B hx_le
    have hxBB_le : x * (d.B * d.B) ≤ d.m * (d.B * d.B) := Nat.mul_le_mul_right (d.B * d.B) hx_le
    have hxB_ws : x * d.B < 2 ^ ws := by
      have h1 : d.B ≤ d.B * d.B := Nat.le_mul_self d.B
      have h2 : d.m * d.B ≤ d.m * (d.B * d.B) := Nat.mul_le_mul_left d.m h1
      wr_omega
    have hxBB_ws : x * (d.B * d.B) < 2 ^ ws := by wr_omega
    have hpBL_x : pBagLen + x < 2 ^ ws := by have := hpBL_end (by wr_omega); wr_omega
    have hpB_x : pBag + x * d.B < 2 ^ ws := by
      have := hpBag_end (Nat.mul_pos (by wr_omega) (by wr_omega))
      have : (x + 1) * d.B ≤ d.m * d.B := Nat.mul_le_mul_right d.B (by wr_omega)
      have : x * d.B + d.B = (x + 1) * d.B := by ring
      wr_omega
    have hpE_x : pEdges + x * (d.B * d.B) < 2 ^ ws := by
      have h1 := hpEdg_end (Nat.mul_pos (by wr_omega) (Nat.mul_pos (by wr_omega) (by wr_omega)))
      have h2 : (x + 1) * (d.B * d.B) ≤ d.m * (d.B * d.B) := Nat.mul_le_mul_right (d.B * d.B) (by wr_omega)
      have h3 : x * (d.B * d.B) + d.B * d.B = (x + 1) * (d.B * d.B) := by ring
      have h4 : 1 ≤ d.B * d.B := Nat.mul_pos (by wr_omega) (by wr_omega)
      wr_omega
    have hfit_x : cur.length +
        (extractBagEdges d.B (flatRow d.bagFlat d.B x) (flatRow d.edgesFlat (d.B * d.B) x)
          (d.blList.getD x 0)).length ≤ d.capPairs := by
      have hmono : ∀ a b, a ≤ b →
          (extractGraphEdges d.B d.blList d.bagFlat d.edgesFlat a).length ≤
          (extractGraphEdges d.B d.blList d.bagFlat d.edgesFlat b).length := by
        intro a b hab; induction hab with
        | refl => exact le_rfl
        | step _ ih => dsimp only [extractGraphEdges]; rw [List.length_append]; wr_omega
      have h1 := hmono (x + 1) d.m (by wr_omega)
      dsimp only [extractGraphEdges] at h1
      rw [hcur]; rw [List.length_append] at h1; wr_omega
    have hbag_cost : d.blList.getD x 0 * (80 * d.blList.getD x 0 + 75) + 40 ≤
        d.B * (80 * d.B + 75) + 40 := by
      have h1 := Nat.mul_le_mul hlx_le (show 80 * d.blList.getD x 0 + 75 ≤ 80 * d.B + 75 by wr_omega)
      wr_omega
    have hsplit : ((d.m : ℤ) - (x : ℤ)) * (stepC : ℤ) =
        ((d.m : ℤ) - ((x + 1 : ℕ) : ℤ)) * (stepC : ℤ) + (stepC : ℤ) := by push_cast; ring
    sep_step -- lx := mem[pBagLen + x]
    subst hlx
    sep_step -- pBR := pBag + x * B
    subst hpBR
    sep_step -- pAR := pEdges + x * (B * B)
    subst hpAR
    sep_apply (assn_flat_split_row pBag hbaglen hx_lt)
    sep_apply (assn_flat_split_row pEdges hedglen hx_lt)
    have hrowB_len : (flatRow d.bagFlat d.B x).length = d.B := by
      unfold flatRow; rw [List.length_take, List.length_drop, hbaglen]
      have : (x + 1) * d.B ≤ d.m * d.B := Nat.mul_le_mul_right d.B (by wr_omega)
      have : x * d.B + d.B = (x + 1) * d.B := by ring
      wr_omega
    have hrowE_len : (flatRow d.edgesFlat (d.B * d.B) x).length = d.B * d.B := by
      unfold flatRow; rw [List.length_take, List.length_drop, hedglen]
      have : (x + 1) * (d.B * d.B) ≤ d.m * (d.B * d.B) := Nat.mul_le_mul_right (d.B * d.B) (by wr_omega)
      have : x * (d.B * d.B) + d.B * d.B = (x + 1) * (d.B * d.B) := by ring
      wr_omega
    rw [hlx_get]
    sep_step from (ExtractBagIn.mk d.B (d.blList.getD x 0) d.capPairs
      (flatRow d.bagFlat d.B x) (flatRow d.edgesFlat (d.B * d.B) x) cur)
    sep_apply (assn_flat_split_row pBag hbaglen hx_lt).symm
    sep_apply (assn_flat_split_row pEdges hedglen hx_lt).symm
    sep_step -- x := x + 1
    rw [ExtractGraphInv_def]; exact ⟨by wr_omega, by rw [hcur]; rfl⟩
  · rw [ExtractGraphInv_def] at hinv
    rcases hinv with ⟨hx_le, hcur⟩
    have hx_eq : x = d.m := by wr_omega
    subst hx_eq; subst hcur
    have hpOut_1 : pOut + 1 < 2 ^ ws := by wr_omega
    sep_step -- mem[pOut + 1] := cnt
    wr_set G0 : Graph := ⟨d.n, extractGraphEdges d.B d.blList d.bagFlat d.edgesFlat d.m⟩
    sep_apply (show Assn.list pOut ([d.n, b].set 1 G0.edges.length) *
        Assn.list (pOut + 2) (flatPairs G0.edges) = Assn.list pOut G0.encode by
      rw [graph_encode_eq_cons_flatPairs]
      have h1 : ([d.n, b].set 1 G0.edges.length) = [G0.n, G0.m] := rfl
      rw [h1, show G0.n :: G0.m :: flatPairs G0.edges = [G0.n, G0.m] ++ flatPairs G0.edges from rfl,
        Assn.list_append]; simp)
    sep_apply (show Assn.block (pOut + 2 + 2 * G0.edges.length) (2 * (d.capPairs - G0.edges.length)) =
        Assn.block (pOut + G0.encode.length) (2 * (d.capPairs - G0.m)) by
      have hl : G0.encode.length = 2 + 2 * G0.m := by
        rw [graph_encode_eq_cons_flatPairs]; simp [flatPairs_length, Graph.m]; wr_omega
      rw [hl]; congr 1; dsimp only [Graph.m]; wr_omega)
    sep_step -- return cnt
  · rw [ExtractGraphInv_def]; exact ⟨Nat.zero_le _, rfl⟩

/-- Deterministic Word-RAM module for flat-TD graph extraction (`tdExtractGraph`). -/
def graphExtractMod : Module String :=
  ⟨[
    ("tdExtractEdgesRow", fun _ => tdExtractEdgesRow),
    ("tdExtractEdgesBag", fun i => tdExtractEdgesBag (i "tdExtractEdgesRow")),
    ("tdExtractGraph", fun i => tdExtractGraph (i "tdExtractEdgesBag"))
  ]⟩

theorem graphExtractMod_noRand : graphExtractMod.NoRand := by
  wram_no_rand

end WramGraphExtract

end MinorDecomp.Dyn
