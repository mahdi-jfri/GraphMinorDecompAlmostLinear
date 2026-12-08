module

public import MinorDecomp.Lean.BodlMatchCount
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 5.8: the greedy matching as a program

`mmGreedy` reads the edges of `G` in order and takes an edge when both ends are free
(`mmStep`). It keeps the array `mt`, with `mt[v] = idx v + 1` for a matched vertex `v` and `0`
for a free one (`mmIdx`), and writes the matched vertices two by two. It takes `O(|E(G)|)` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-- The array of numbers of the matched vertices: `idx v + 1` for `v ∈ vl`, and `0` otherwise. -/
def mmIdx (n : ℕ) (vl : List ℕ) : List ℕ :=
  (List.range n).map fun v => if v ∈ vl then vl.idxOf v + 1 else 0

lemma length_mmIdx (n : ℕ) (vl : List ℕ) : (mmIdx n vl).length = n := by simp [mmIdx]

lemma mmIdx_getElem {n : ℕ} {vl : List ℕ} {v : ℕ} (hv : v < (mmIdx n vl).length) :
    (mmIdx n vl)[v] = if v ∈ vl then vl.idxOf v + 1 else 0 := by
  simp [mmIdx]

lemma mmIdx_getD {n : ℕ} {vl : List ℕ} {v : ℕ} (hv : v < n) :
    (mmIdx n vl).getD v 0 = if v ∈ vl then vl.idxOf v + 1 else 0 := by
  rw [List.getD_eq_getElem _ _ (by rw [length_mmIdx]; exact hv), mmIdx_getElem]

lemma mmIdx_nil (n : ℕ) : mmIdx n [] = List.replicate n 0 := by
  simp [mmIdx, List.map_const']

/-- Taking the edge `(a, b)` sets the numbers of `a` and `b` to `|vl| + 1` and `|vl| + 2`. -/
lemma mmIdx_append {n : ℕ} {vl : List ℕ} {a b : ℕ} (hab : a ≠ b) (ha : a ∉ vl) (hb : b ∉ vl)
    (han : a < n) (hbn : b < n) :
    ((mmIdx n vl).set a (vl.length + 1)).set b (vl.length + 2) = mmIdx n (vl ++ [a, b]) := by
  refine List.ext_getElem (by simp [length_mmIdx]) fun y h1 h2 => ?_
  simp only [List.length_set, length_mmIdx] at h1
  rw [mmIdx_getElem, List.getElem_set, List.getElem_set, mmIdx_getElem]
  have hia : (vl ++ [a, b]).idxOf a = vl.length := by
    rw [List.idxOf_append_of_notMem ha]; simp
  have hib : (vl ++ [a, b]).idxOf b = vl.length + 1 := by
    rw [List.idxOf_append_of_notMem hb, List.idxOf_cons_ne _ hab]; simp
  by_cases hyb : b = y
  · subst hyb; simp [hib]
  · by_cases hya : a = y
    · subst hya; simp [hyb, hia]
    · simp only [hyb, hya, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      by_cases hy : y ∈ vl
      · rw [ite_eq_left hy, ite_eq_left (Or.inl hy), List.idxOf_append_of_mem hy]
      · rw [ite_eq_right hy, ite_eq_right]
        rintro (h | h | h)
        · exact hy h
        · exact hya h.symm
        · exact hyb h.symm

/-- The cells of the matched vertices, with zeros after them. -/
lemma mm_om {n : ℕ} (M : List (ℕ × ℕ)) (a b : ℕ) (hn : (mmVerts M).length + 2 ≤ n) :
    (((mmVerts M ++ List.replicate (n - (mmVerts M).length) 0).set (mmVerts M).length a).set
      ((mmVerts M).length + 1) b) =
    mmVerts (M ++ [(a, b)]) ++ List.replicate (n - (mmVerts (M ++ [(a, b)])).length) 0 := by
  obtain ⟨r, hr⟩ : ∃ r, n - (mmVerts M).length = r + 2 := ⟨n - (mmVerts M).length - 2, by wr_omega⟩
  rw [hr, mmVerts_append, mmVerts_single, List.length_append]
  simp only [List.length_cons, List.length_nil]
  rw [show n - ((mmVerts M).length + (0 + 1 + 1)) = r by wr_omega]
  rw [List.set_append_right _ _ (le_refl _), Nat.sub_self,
    List.set_append_right _ _ (by simp), show (mmVerts M).length + 1 - (mmVerts M).length = 1 by wr_omega]
  simp [List.replicate_succ]

/-- A list without repeats of vertices `< n` has at most `n` entries. -/
lemma length_le_of_nodup {l : List ℕ} {n : ℕ} (hnd : l.Nodup) (hl : ∀ v ∈ l, v < n) :
    l.length ≤ n := by
  rw [← List.toFinset_card_of_nodup hnd]
  calc l.toFinset.card ≤ (Finset.range n).card :=
        Finset.card_le_card fun v hv => Finset.mem_range.mpr (hl v (List.mem_toFinset.mp hv))
    _ = n := Finset.card_range n

/-- The greedy matching of the `m` edges at `e`: the array `mt` of `n` zeros becomes
`mmIdx n vl`, the matched vertices `vl` are written at `om`, and the result is `|vl|`. -/
wram_def mmGreedy (e, m, mt, om) {
  c := 0
  for i in 0 .. m {
    a := mem[e + i + i]
    b := mem[e + i + i + 1]
    if mem[mt + a] == 0 {
      if mem[mt + b] == 0 {
        mem[mt + a] := c + 1
        mem[mt + b] := c + 2
        mem[om + c] := a
        mem[om + c + 1] := b
        c := c + 2
      }
    }
    a := 0
    b := 0
  }
  return c
}

/-- The spec of `mmGreedy`. Pre: `G` is simple, its edges are at `e`, and `mt` and `om` hold `n`
zeros. Post: `vl = mmVerts (mmRun G.edges)`, `mt = mmIdx n vl`, and `vl` is at `om`. -/
def mmGreedySpec (w : ℕ) : Spec Graph where
  pre := fun G args => ⨆ (e : ℕ) (mt : ℕ) (om : ℕ),
    ⌜args = [e, G.m, mt, om] ∧ G.IsSimple ∧ G.m + G.m < 2 ^ w ∧ G.n + 2 < 2 ^ w⌝ *
    Assn.list e (edgeCells G.edges) * Assn.list mt (List.replicate G.n 0) *
      Assn.list om (List.replicate G.n 0)
  post := fun G args r => ⨆ (e : ℕ) (mt : ℕ) (om : ℕ),
    ⌜args = [e, G.m, mt, om] ∧ r = (mmVerts (mmRun G.edges)).length⌝ *
    Assn.list e (edgeCells G.edges) * Assn.list mt (mmIdx G.n (mmVerts (mmRun G.edges))) *
      Assn.list om (mmVerts (mmRun G.edges) ++
        List.replicate (G.n - (mmVerts (mmRun G.edges)).length) 0)

set_option maxHeartbeats 2000000 in
theorem mmGreedy_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some mmGreedy) :
    Meets w p f ((mmGreedySpec w).withCost fun G _ => 110 * G.m + 30) := by
  sep_enter G with hG hm2 hn2
  have hE : ∀ e ∈ G.edges, e.1 ≠ e.2 := hG.2.1
  sep_apply (show Assn.list mt (List.replicate G.n 0) =
    Assn.list mt (mmIdx G.n (mmVerts ((G.edges.take 0).foldl mmStep []))) by
      simp [mmVerts, mmIdx_nil])
  sep_apply (show Assn.list om (List.replicate G.n 0) =
    Assn.list om (mmVerts ((G.edges.take 0).foldl mmStep []) ++
      List.replicate (G.n - (mmVerts ((G.edges.take 0).foldl mmStep [])).length) 0) by
      simp [mmVerts])
  sep_step
  sep_for fun i => ⟨[e, G.m, mt, om, (mmVerts ((G.edges.take i).foldl mmStep [])).length, i, 0, 0],
    i ≤ G.m, 90 * (G.m - i) + 5,
    [Assn.list e (edgeCells G.edges),
      Assn.list mt (mmIdx G.n (mmVerts ((G.edges.take i).foldl mmStep []))),
      Assn.list om (mmVerts ((G.edges.take i).foldl mmStep []) ++
        List.replicate (G.n - (mmVerts ((G.edges.take i).foldl mmStep [])).length) 0)]⟩
  · have hl : (edgeCells G.edges).length = G.m + G.m := length_edgeCells G.edges
    have hmem : G.edges.getD i (0, 0) ∈ G.edges := by
      rw [List.getD_eq_getElem _ _ hhi]; exact List.getElem_mem hhi
    have hx : (G.edges.getD i (0, 0)).1 < G.n := (hG.1 _ hmem).1
    have hy : (G.edges.getD i (0, 0)).2 < G.n := (hG.1 _ hmem).2
    have hxy : (G.edges.getD i (0, 0)).1 ≠ (G.edges.getD i (0, 0)).2 := hE _ hmem
    have hU : (edgeCells G.edges)[i + i]'(by wr_omega) = (G.edges.getD i (0, 0)).1 :=
      edgeCells_getElem_fst hhi _
    have hV : (edgeCells G.edges)[i + i + 1]'(by wr_omega) = (G.edges.getD i (0, 0)).2 :=
      edgeCells_getElem_snd hhi _
    obtain ⟨⟨M', hM', hM'E⟩, hnd, -⟩ := mmFold_spec (G.edges.take i)
      (fun e he => hE e (List.mem_of_mem_take he)) [] (by simp [mmVerts])
    have htake : G.edges.take (i + 1) = G.edges.take i ++ [G.edges.getD i (0, 0)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some,
        List.getD_eq_getElem _ _ hhi]
    have hfold : (G.edges.take (i + 1)).foldl mmStep [] =
        mmStep ((G.edges.take i).foldl mmStep []) (G.edges.getD i (0, 0)) := by
      rw [htake, List.foldl_append]; rfl
    rw [hfold]
    generalize hM : (G.edges.take i).foldl mmStep [] = M at hM' hnd ⊢
    generalize hxy' : G.edges.getD i (0, 0) = xy at hx hy hxy hU hV
    obtain ⟨x, y⟩ := xy
    simp only at hx hy hxy hU hV
    have hMG : ∀ e ∈ M, e ∈ G.edges := by
      intro e he
      rw [hM'] at he
      exact List.mem_of_mem_take (hM'E e (by simpa using he))
    have hvlt := mmVerts_lt hG.1 hMG
    have hlen := length_le_of_nodup hnd hvlt
    have hmt := length_mmIdx G.n (mmVerts M)
    have hxg := mmIdx_getD (vl := mmVerts M) hx
    have hyg := mmIdx_getD (vl := mmVerts M) hy
    rw [List.getD_eq_getElem _ _ (by wr_omega)] at hxg hyg
    sep_step
    rw [hU] at ha
    subst a
    sep_step
    rw [hV] at hb
    subst b
    sep_step
    · have hxv : x ∉ mmVerts M := by
        intro h; rw [hxg, ite_eq_left h] at hcond; wr_omega
      sep_step
      sep_step
      · have hyv : y ∉ mmVerts M := by
          intro h; rw [hyg, ite_eq_left h] at hcond_1; wr_omega
        have hstep : mmStep M (x, y) = M ++ [(x, y)] := by
          unfold mmStep; rw [ite_eq_left ⟨hxv, hyv⟩]
        rw [hstep]
        have hnd2 : (mmVerts M ++ [x, y]).Nodup := by
          rw [List.nodup_append]
          refine ⟨hnd, by simpa using hxy, ?_⟩
          intro a ha b hb hab
          subst hab
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · exact hxv ha
          · exact hyv ha
        have hlen2 := length_le_of_nodup hnd2 (by
          intro v hv
          rcases List.mem_append.mp hv with h | h
          · exact hvlt v h
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl
            · exact hx
            · exact hy)
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen2
        sep_step
        sep_step
        sep_step
        rw [mmIdx_append hxy hxv hyv hx hy]
        sep_step
        sep_step
        sep_step
        sep_step
        rw [mm_om M x y (by wr_omega)]
        sep_run
        all_goals first
          | rfl
          | (simp only [mmVerts_append, mmVerts_single]; done)
          | (rw [mmVerts_append, mmVerts_single, List.length_append]; simp only [List.length_cons, List.length_nil]; wr_omega)
      · have hyv : y ∈ mmVerts M := by
          by_contra h; rw [hyg, ite_eq_right h] at hcond_1; exact hcond_1 rfl
        have hstep : mmStep M (x, y) = M := by
          unfold mmStep; rw [ite_eq_right (fun h => h.2 hyv)]
        rw [hstep]
        sep_run
    · have hxv : x ∈ mmVerts M := by
        by_contra h; rw [hxg, ite_eq_right h] at hcond; exact hcond rfl
      have hstep : mmStep M (x, y) = M := by
        unfold mmStep; rw [ite_eq_right (fun h => h.1 hxv)]
      rw [hstep]
      sep_run
  · rw [show G.edges.take G.m = G.edges from List.take_length]
    sep_run
  all_goals first | wr_omega | (simp [mmVerts]) | skip

end MinorDecomp
