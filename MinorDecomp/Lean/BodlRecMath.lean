module

public import MinorDecomp.Lean.BodlMatchCount
public import MinorDecomp.Lean.UnbrLeanSolveAdj
public import MinorDecomp.Lean.BodlSmallLift
public import MinorDecomp.Lean.BodlMatchGreedy
import MinorDecomp.Wram.FastArithHook

/-!
# Main Lemma 4.1: the two smaller graphs

The driver of Main Lemma 4.1 (proof of `the:highlevel:bodl`) recurses on a smaller
graph: `G / M` for a matching `M`, or `G * I'` for an independent set `I'`. This file defines the
two graphs as the programs build them and proves the facts that Lemmas 5.7, 5.4 and 5.5 need.

* `G / M` is `cmGraph G vl`, where `vl` lists the ends of the edges of `M` in order. A matched
  vertex at place `i` of `vl` gets the number `i / 2`, and the `j`-th free vertex (in increasing
  order) gets the number `|M| + j` (`cmPi`). The edges are those of `G` renamed, loops included.
  `cm_isContractMatching` proves that this is `G / M`.
* `G * I'` is the graph `G★` of Lemma 5.8 (`gsGraph`) for the list `elPhi n I'` of the vertices
  outside `I'`: the free vertices are then exactly those of `I'`, so `G★` has the edges of `G`
  outside `I'` and all pairs of neighbours of each vertex of `I'`. `el_isElimIndep` proves that
  this is `G * I'`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-! ## Counting the vertices outside a list -/

/-- The vertices `u < n` outside `l`, in increasing order. -/
def elPhi (n : ℕ) (l : List ℕ) : List ℕ := (List.range n).filter fun u => decide (u ∉ l)

/-- The number of vertices `u < v` outside `l`. -/
def elCnt (l : List ℕ) (v : ℕ) : ℕ := (elPhi v l).length

lemma mem_elPhi {n : ℕ} {l : List ℕ} {u : ℕ} : u ∈ elPhi n l ↔ u < n ∧ u ∉ l := by
  simp [elPhi]

lemma nodup_elPhi (n : ℕ) (l : List ℕ) : (elPhi n l).Nodup :=
  (List.nodup_range).filter _

lemma elPhi_succ (n : ℕ) (l : List ℕ) :
    elPhi (n + 1) l = elPhi n l ++ (if n ∈ l then [] else [n]) := by
  unfold elPhi
  rw [List.range_succ, List.filter_append]
  by_cases h : n ∈ l <;> simp [h]

lemma elCnt_succ (l : List ℕ) (v : ℕ) :
    elCnt l (v + 1) = elCnt l v + (if v ∈ l then 0 else 1) := by
  unfold elCnt
  rw [elPhi_succ]
  by_cases h : v ∈ l <;> simp [h]

lemma elPhi_add (l : List ℕ) (v d : ℕ) : ∃ T, elPhi (v + d) l = elPhi v l ++ T := by
  induction d with
  | zero => exact ⟨[], by simp⟩
  | succ d ih =>
    obtain ⟨T, hT⟩ := ih
    refine ⟨T ++ (if v + d ∈ l then [] else [v + d]), ?_⟩
    rw [← Nat.add_assoc, elPhi_succ, hT, List.append_assoc]

/-- The vertex `v` outside `l` is entry number `elCnt l v` of `elPhi n l`. -/
lemma elPhi_getD_elCnt {n : ℕ} {l : List ℕ} {v : ℕ} (hv : v < n) (hvl : v ∉ l) :
    elCnt l v < (elPhi n l).length ∧ (elPhi n l).getD (elCnt l v) 0 = v := by
  obtain ⟨T, hT⟩ := elPhi_add l (v + 1) (n - (v + 1))
  rw [show v + 1 + (n - (v + 1)) = n by wr_omega, elPhi_succ, if_neg hvl] at hT
  rw [hT]
  unfold elCnt
  refine ⟨by simp, ?_⟩
  rw [List.append_assoc, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
  rfl

lemma idxOf_elPhi {n : ℕ} {l : List ℕ} {v : ℕ} (hv : v < n) (hvl : v ∉ l) :
    (elPhi n l).idxOf v = elCnt l v := by
  obtain ⟨h1, h2⟩ := elPhi_getD_elCnt (n := n) hv hvl
  conv_lhs => rw [← h2]
  exact bm_idxOf_getD_of_nodup (nodup_elPhi n l) h1

/-- A vertex outside `l` has more vertices outside `l` below a larger vertex. -/
lemma elCnt_lt {l : List ℕ} {u v : ℕ} (huv : u < v) (hu : u ∉ l) : elCnt l u < elCnt l v := by
  obtain ⟨T, hT⟩ := elPhi_add l (u + 1) (v - (u + 1))
  rw [show u + 1 + (v - (u + 1)) = v by wr_omega] at hT
  unfold elCnt
  rw [hT, List.length_append, elPhi_succ, if_neg hu]
  simp only [List.length_append, List.length_singleton]
  wr_omega

lemma elCnt_le (l : List ℕ) (v : ℕ) : elCnt l v ≤ v := by
  unfold elCnt elPhi
  exact (List.length_filter_le _ _).trans (by simp)

/-- The number of vertices below `n` outside a list `l` of distinct vertices below `n`. -/
lemma length_elPhi {n : ℕ} {l : List ℕ} (hnd : l.Nodup) (hl : ∀ v ∈ l, v < n) :
    (elPhi n l).length = n - l.length := by
  have hsum := List.length_eq_length_filter_add (l := List.range n) (fun u => decide (u ∉ l))
  have hin : ((List.range n).filter fun u => !decide (u ∉ l)).length = l.length := by
    have h1 : ((List.range n).filter fun u => !decide (u ∉ l)).toFinset = l.toFinset := by
      ext u
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_not, Bool.not_not,
        decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hl u h, h⟩⟩
    have h2 := List.toFinset_card_of_nodup ((List.nodup_range).filter
      (fun u => !decide (u ∉ l)) (l := List.range n))
    rw [h1, List.toFinset_card_of_nodup hnd] at h2
    exact h2.symm
  simp only [List.length_range] at hsum
  unfold elPhi
  wr_omega

/-! ## `G / M` -/

/-- The number of a vertex in `G / M`, where `vl` lists the ends of the edges of `M`. -/
def cmPi (vl : List ℕ) (v : ℕ) : ℕ :=
  if v ∈ vl then vl.idxOf v / 2 else vl.length / 2 + elCnt vl v

/-- The list of the numbers of the vertices `v < n`. -/
def cmPiL (n : ℕ) (vl : List ℕ) : List ℕ := (List.range n).map (cmPi vl)

lemma length_cmPiL (n : ℕ) (vl : List ℕ) : (cmPiL n vl).length = n := by simp [cmPiL]

lemma cmPiL_getD {n : ℕ} {vl : List ℕ} {v : ℕ} (hv : v < n) :
    (cmPiL n vl).getD v 0 = cmPi vl v := by
  simp [cmPiL, List.getD_eq_getElem?_getD, hv]

/-- The graph `G / M` as the program writes it: the edges of `G` renamed by `cmPi`. -/
def cmGraph (G : Graph) (vl : List ℕ) : Graph :=
  ⟨G.n - vl.length / 2, G.edges.map fun e => (cmPi vl e.1, cmPi vl e.2)⟩

lemma cmGraph_m (G : Graph) (vl : List ℕ) : (cmGraph G vl).m = G.m := by
  simp [cmGraph, Graph.m]

/-- The ends of the matching, two by two. -/
lemma mmVerts_getElem {M : List (ℕ × ℕ)} {i : ℕ} (hi : i < M.length) :
    (mmVerts M)[i + i]'(by rw [length_mmVerts]; wr_omega) = M[i].1 ∧
      (mmVerts M)[i + i + 1]'(by rw [length_mmVerts]; wr_omega) = M[i].2 := by
  induction M generalizing i with
  | nil => simp at hi
  | cons e M ih =>
    cases i with
    | zero => simp [mmVerts]
    | succ i =>
      have hi' : i < M.length := by simpa using hi
      have h := ih hi'
      have heq : mmVerts (e :: M) = [e.1, e.2] ++ mmVerts M := by simp [mmVerts]
      simp only [heq, List.getElem_cons_succ]
      rw [List.getElem_append_right (by simp; wr_omega), List.getElem_append_right (by simp; wr_omega)]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, ?_⟩
      · rw [← h.1]; congr 1; wr_omega
      · rw [← h.2]; congr 1; wr_omega

/-- **`G / M`.** With `vl` the ends of a matching `M` of distinct ends, `cmGraph G vl` with the
numbers `cmPi` is the contraction `G / M`. -/
theorem cm_isContractMatching {G : Graph} (hG : G.IsValid) {M : List (ℕ × ℕ)}
    (hnd : (mmVerts M).Nodup) (hvl : ∀ v ∈ mmVerts M, v < G.n) :
    G.IsContractMatching M.toFinset (cmGraph G (mmVerts M))
      (fun v => (cmPiL G.n (mmVerts M)).getD v 0) := by
  wr_set vl := mmVerts M with hvlM
  have hlen : vl.length = M.length + M.length := length_mmVerts M
  have hvn : vl.length ≤ G.n := length_le_of_nodup hnd hvl
  have hphi := length_elPhi (n := G.n) hnd hvl
  have h2 : vl.length / 2 = M.length := by wr_omega
  -- the numbers are below `n - |M|`
  have hlt : ∀ v < G.n, cmPi vl v < G.n - vl.length / 2 := by
    intro v hv
    unfold cmPi
    split_ifs with h
    · have := List.idxOf_lt_length_iff.mpr h
      wr_omega
    · have := (elPhi_getD_elCnt (n := G.n) hv h).1
      wr_omega
  -- the ends of edge `i` of `M` are at places `2i` and `2i + 1`
  have hidx : ∀ i (hi : i < M.length), vl.idxOf M[i].1 = i + i ∧ vl.idxOf M[i].2 = i + i + 1 := by
    intro i hi
    obtain ⟨h1, h2⟩ := mmVerts_getElem hi
    refine ⟨?_, ?_⟩
    · rw [← h1]; exact hnd.idxOf_getElem _ _
    · rw [← h2]; exact hnd.idxOf_getElem _ _
  have hmemM : ∀ e ∈ M, e.1 ∈ vl ∧ e.2 ∈ vl := by
    intro e he
    exact ⟨List.mem_flatMap.mpr ⟨e, he, by simp⟩, List.mem_flatMap.mpr ⟨e, he, by simp⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [cmGraph, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    exact ⟨hlt _ (hG e' he').1, hlt _ (hG e' he').2⟩
  · intro v hv
    simp only [cmPiL_getD hv]
    exact hlt v hv
  · intro y hy
    simp only [cmGraph] at hy
    by_cases hyM : y < M.length
    · have hm : vl[y + y]'(by wr_omega) ∈ vl := List.getElem_mem _
      refine ⟨vl[y + y]'(by wr_omega), hvl _ hm, ?_⟩
      simp only [cmPiL_getD (hvl _ hm)]
      rw [cmPi, if_pos hm, hnd.idxOf_getElem]
      wr_omega
    · wr_set t := y - M.length
      have ht : t < (elPhi G.n vl).length := by wr_omega
      have hmem := getD_mem_of_lt ht
      obtain ⟨hvn', hvnot⟩ := mem_elPhi.mp hmem
      refine ⟨(elPhi G.n vl).getD t 0, hvn', ?_⟩
      simp only [cmPiL_getD hvn']
      rw [cmPi, if_neg hvnot, ← idxOf_elPhi hvn' hvnot, bm_idxOf_getD_of_nodup (nodup_elPhi _ _) ht]
      wr_omega
  · intro u hu v hv huv
    simp only [cmPiL_getD hu, cmPiL_getD hv]
    by_cases hum : u ∈ vl <;> by_cases hvm : v ∈ vl
    · rw [cmPi, if_pos hum, cmPi, if_pos hvm]
      constructor
      · intro heq
        have hiu := List.idxOf_lt_length_iff.mpr hum
        have hiv := List.idxOf_lt_length_iff.mpr hvm
        have hne : vl.idxOf u ≠ vl.idxOf v := fun h => huv (by
          rw [← bm_getD_idxOf_of_mem hum, ← bm_getD_idxOf_of_mem hvm, h])
        wr_set q := vl.idxOf u / 2
        have hq : q < M.length := by wr_omega
        obtain ⟨hq1, hq2⟩ := hidx q hq
        refine ⟨M[q], List.mem_toFinset.mpr (List.getElem_mem hq), ?_⟩
        have hu' : vl.idxOf u = q + q ∨ vl.idxOf u = q + q + 1 := by wr_omega
        have hv' : vl.idxOf v = q + q ∨ vl.idxOf v = q + q + 1 := by wr_omega
        have key : ∀ a, a ∈ vl → (vl.idxOf a = q + q → a = M[q].1) ∧
            (vl.idxOf a = q + q + 1 → a = M[q].2) := by
          intro a ha
          refine ⟨fun h => ?_, fun h => ?_⟩
          · rw [← bm_getD_idxOf_of_mem ha, h, ← hq1, bm_getD_idxOf_of_mem (hmemM _ (List.getElem_mem hq)).1]
          · rw [← bm_getD_idxOf_of_mem ha, h, ← hq2, bm_getD_idxOf_of_mem (hmemM _ (List.getElem_mem hq)).2]
        rcases hu' with hu' | hu' <;> rcases hv' with hv' | hv'
        · exact absurd (hu'.trans hv'.symm) hne
        · exact Or.inl ⟨((key u hum).1 hu').symm, ((key v hvm).2 hv').symm⟩
        · exact Or.inr ⟨((key v hvm).1 hv').symm, ((key u hum).2 hu').symm⟩
        · exact absurd (hu'.trans hv'.symm) hne
      · rintro ⟨e, he, hj⟩
        have he' := List.mem_toFinset.mp he
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he'
        obtain ⟨h1, h2⟩ := hidx i hi
        rcases hj with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [← ha, ← hb, h1, h2]; wr_omega
        · rw [← ha, ← hb, h1, h2]; wr_omega
    · rw [cmPi, if_pos hum, cmPi, if_neg hvm]
      have := List.idxOf_lt_length_iff.mpr hum
      constructor
      · intro h; wr_omega
      · rintro ⟨e, he, hj⟩
        have hm := hmemM e (List.mem_toFinset.mp he)
        rcases hj with ⟨_, hb⟩ | ⟨ha, _⟩
        · exact absurd (hb ▸ hm.2) hvm
        · exact absurd (ha ▸ hm.1) hvm
    · rw [cmPi, if_neg hum, cmPi, if_pos hvm]
      have := List.idxOf_lt_length_iff.mpr hvm
      constructor
      · intro h; wr_omega
      · rintro ⟨e, he, hj⟩
        have hm := hmemM e (List.mem_toFinset.mp he)
        rcases hj with ⟨ha, _⟩ | ⟨_, hb⟩
        · exact absurd (ha ▸ hm.1) hum
        · exact absurd (hb ▸ hm.2) hum
    · rw [cmPi, if_neg hum, cmPi, if_neg hvm]
      constructor
      · intro h
        exfalso
        rcases Nat.lt_or_gt_of_ne huv with h' | h'
        · have := elCnt_lt h' hum; wr_omega
        · have := elCnt_lt h' hvm; wr_omega
      · rintro ⟨e, he, hj⟩
        have hm := hmemM e (List.mem_toFinset.mp he)
        rcases hj with ⟨ha, _⟩ | ⟨ha, _⟩
        · exact absurd (ha ▸ hm.1) hum
        · exact absurd (ha ▸ hm.1) hvm
  · intro x y
    constructor
    · rintro ⟨hxy, e, he, hj⟩
      simp only [cmGraph, List.mem_map] at he
      obtain ⟨e', he', rfl⟩ := he
      have hv := hG e' he'
      rcases hj with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · refine ⟨hxy, e'.1, hv.1, e'.2, hv.2, ?_, ?_, ?_⟩
        · simp only [cmPiL_getD hv.1]; exact ha
        · simp only [cmPiL_getD hv.2]; exact hb
        · exact ⟨fun h => hxy (by rw [← ha, ← hb, h]), e', he', Or.inl ⟨rfl, rfl⟩⟩
      · refine ⟨hxy, e'.2, hv.2, e'.1, hv.1, ?_, ?_, ?_⟩
        · simp only [cmPiL_getD hv.2]; exact hb
        · simp only [cmPiL_getD hv.1]; exact ha
        · exact ⟨fun h => hxy (by rw [← ha, ← hb, h]), e', he', Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨hxy, u, hu, v, hv, rfl, rfl, _, e, he, hj⟩
      simp only [cmPiL_getD hu, cmPiL_getD hv] at hxy ⊢
      refine ⟨hxy, (cmPi vl e.1, cmPi vl e.2), List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
      rcases hj with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl ⟨by rw [ha], by rw [hb]⟩
      · exact Or.inr ⟨by rw [ha], by rw [hb]⟩

/-! ## `G * I'` -/

/-- The new numbers of the vertices: `elCnt l v` for every `v < n`. -/
def elPsiL (n : ℕ) (l : List ℕ) : List ℕ := (List.range n).map (elCnt l)

lemma length_elPsiL (n : ℕ) (l : List ℕ) : (elPsiL n l).length = n := by simp [elPsiL]

lemma elPsiL_getD {n : ℕ} {l : List ℕ} {v : ℕ} (hv : v < n) : (elPsiL n l).getD v 0 = elCnt l v := by
  simp [elPsiL, List.getD_eq_getElem?_getD, hv]

/-- The marks that `gsBuild` reads for `G * I'`: `elCnt l v + 1` outside `l`, and `0` on `l`. -/
lemma mmIdx_elPhi (n : ℕ) (l : List ℕ) :
    mmIdx n (elPhi n l) = (List.range n).map fun v => if v ∈ l then 0 else elCnt l v + 1 := by
  unfold mmIdx
  refine List.map_congr_left fun v hv => ?_
  have hv' := List.mem_range.mp hv
  by_cases h : v ∈ l
  · rw [if_neg (fun h' => (mem_elPhi.mp h').2 h), if_pos h]
  · rw [if_pos (mem_elPhi.mpr ⟨hv', h⟩), if_neg h, idxOf_elPhi hv' h]

/-- **`G * I'`.** For an independent set `I'` of vertices of degree at most `4k` in a simple graph,
the graph `G★` on the vertices outside `I'` is `G * I'`, with the map `elPhi n I'`. -/
theorem el_isElimIndep {G : Graph} (hG : G.IsSimple) {k : ℕ} {l : List ℕ}
    (hind : G.IsIndepSet l.toFinset) (hdeg : ∀ w ∈ l, (incNbrList G w).length ≤ 4 * k) :
    G.IsElimIndep l.toFinset (gsGraph G (elPhi G.n l) k)
      (fun y => (elPhi G.n l).getD y 0) := by
  wr_set φ := elPhi G.n l with hφ
  have hV := hG.1
  have hcov : ∀ e ∈ G.edges, e.1 ∈ φ ∨ e.2 ∈ φ := by
    intro e he
    have hv := hV e he
    by_contra h
    push_neg at h
    have h1 : e.1 ∈ l := by
      by_contra h'; exact h.1 (mem_elPhi.mpr ⟨hv.1, h'⟩)
    have h2 : e.2 ∈ l := by
      by_contra h'; exact h.2 (mem_elPhi.mpr ⟨hv.2, h'⟩)
    exact hind.2 _ (List.mem_toFinset.mpr h1) _ (List.mem_toFinset.mpr h2)
      ⟨hG.2.1 e he, e, he, Or.inl ⟨rfl, rfl⟩⟩
  have hnd := nodup_elPhi G.n l
  have hlow : ∀ w ∈ l, gsLow G φ k w := fun w hw =>
    ⟨fun h => (mem_elPhi.mp h).2 hw, hdeg w hw⟩
  have hinj : ∀ x < φ.length, ∀ y < φ.length, φ.getD x 0 = φ.getD y 0 → x = y := by
    intro x hx y hy h
    rw [← bm_idxOf_getD_of_nodup hnd hx, ← bm_idxOf_getD_of_nodup hnd hy, h]
  refine ⟨gsGraph_valid hcov, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨h1, h2⟩ := mem_elPhi.mp (getD_mem_of_lt hx)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr h1, fun h => h2 (List.mem_toFinset.mp h)⟩
  · exact hinj
  · intro u hu
    obtain ⟨hu1, hu2⟩ := Finset.mem_sdiff.mp hu
    have hun : u ∉ l := fun h => hu2 (List.mem_toFinset.mpr h)
    obtain ⟨h1, h2⟩ := elPhi_getD_elCnt (n := G.n) (Finset.mem_range.mp hu1) hun
    exact ⟨elCnt l u, h1, h2⟩
  · intro x y
    constructor
    · intro h
      obtain ⟨hx, hy, hor⟩ := gsGraph_adj hV hnd hcov h
      refine ⟨hx, hy, h.ne, ?_⟩
      rcases hor with h' | ⟨w, hw, hwl, h1, h2⟩
      · exact Or.inl h'
      · refine Or.inr ⟨w, List.mem_toFinset.mpr ?_, h1, h2⟩
        by_contra hn
        exact hwl.1 (mem_elPhi.mpr ⟨hw, hn⟩)
    · rintro ⟨hx, hy, hxy, hor⟩
      have hidx : ∀ z < φ.length, φ.idxOf (φ.getD z 0) = z := fun z hz =>
        bm_idxOf_getD_of_nodup hnd hz
      rcases hor with ⟨hne, e, he, hj⟩ | ⟨w, hw, h1, h2⟩
      · have hmx := getD_mem_of_lt hx
        have hmy := getD_mem_of_lt hy
        have hin : e.1 ∈ φ ∧ e.2 ∈ φ := by
          rcases hj with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact ⟨ha ▸ hmx, hb ▸ hmy⟩
          · exact ⟨ha ▸ hmy, hb ▸ hmx⟩
        refine ⟨hxy, (φ.idxOf e.1, φ.idxOf e.2), List.mem_append_right _ ?_, ?_⟩
        · exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, by simp [hin.1, hin.2]⟩, rfl⟩
        · rcases hj with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inl ⟨by simp only; rw [ha, hidx x hx], by simp only; rw [hb, hidx y hy]⟩
          · exact Or.inr ⟨by simp only; rw [ha, hidx y hy], by simp only; rw [hb, hidx x hx]⟩
      · have hwl := List.mem_toFinset.mp hw
        have hne : φ.getD x 0 ≠ φ.getD y 0 := fun h => hxy (hinj x hx y hy h)
        rcases exists_gsTri hV (hlow w hwl) h1 h2 hne with ht | ht
        · have := gsGraph_adj_of_tri ht (by simp only; rw [hidx x hx, hidx y hy]; exact hxy)
          simpa only [hidx x hx, hidx y hy] using this
        · have := gsGraph_adj_of_tri ht (by simp only; rw [hidx x hx, hidx y hy]; exact hxy.symm)
          simpa only [hidx x hx, hidx y hy] using this.symm

/-- The maps of `G * I'` go back and forth: `ψ = elPsiL`, `φ = elPhi`. -/
lemma el_psi {n : ℕ} {l : List ℕ} {v : ℕ} (hv : v < n) (hvl : v ∉ l) :
    (elPsiL n l).getD v 0 < (elPhi n l).length ∧
      (elPhi n l).getD ((elPsiL n l).getD v 0) 0 = v := by
  rw [elPsiL_getD hv]
  exact elPhi_getD_elCnt hv hvl

/-- The degree of a vertex of a simple graph is the length of its incidence list. -/
lemma card_nbrFinset_eq {G : Graph} (hG : G.IsSimple) {w : ℕ} (hw : w < G.n) :
    (G.nbrFinset w).card = (incNbrList G w).length := by
  rw [← toFinset_incNbrList hG hw, List.toFinset_card_of_nodup (ml_incNbrList_nodup hG w)]

end MinorDecomp
