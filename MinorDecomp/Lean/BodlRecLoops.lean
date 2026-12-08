module

public import MinorDecomp.Lean.BodlRecMath
public import MinorDecomp.Lean.BodlMatchRow
import MinorDecomp.Wram.FastArithHook

/-!
# Main Lemma 4.1: the loops that build `G / M` and `G * I'`

* `cmPiP` writes the numbers `cmPi vl v` of `G / M`, from the marks `mmIdx n vl` of the matching.
* `cmEdges` writes the edges of `G`, renamed by a list.
* `elMark` marks the vertices of a list `l`.
* `elPhiP` writes, from the marks, the marks `mmIdx n (elPhi n l)` that `gsBuild` reads, the new
  numbers `elPsiL n l`, and the list `elPhi n l` of the vertices outside `l`.
* `ipSplit` splits a list of vertices into those of degree `< k` and the others.

Each loop takes `O(1)` time per entry.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-! ## The numbers of `G / M` -/

lemma cmPiL_succ (v : ℕ) (vl : List ℕ) : cmPiL (v + 1) vl = cmPiL v vl ++ [cmPi vl v] := by
  simp [cmPiL, List.range_succ]

lemma cmPiL_succ' {v : ℕ} {vl : List ℕ} {y : ℕ} (hy : y = cmPi vl v) :
    cmPiL v vl ++ [y] = cmPiL (v + 1) vl := by
  rw [cmPiL_succ, hy]

/-- Write the numbers of `G / M`: a free vertex gets the next free number `c`, and a matched
vertex at place `i` of `vl` (mark `i + 1`) gets `i / 2`. -/
wram_def cmPiP (mt, pl, n, c) {
  for i in 0 .. n {
    x := mem[mt + i]
    if x == 0 {
      mem[pl + i] := c
      c := c + 1
    } else {
      mem[pl + i] := (x - 1) / 2
    }
    x := 0
  }
  return c
}

/-- The spec of `cmPiP`: the marks `mmIdx n vl` at `mt` give the numbers `cmPiL n vl` at `pl`. -/
def cmPiSpec (w : ℕ) : Spec (ℕ × List ℕ) where
  pre := fun (n, vl) args => ⨆ (mt : ℕ) (pl : ℕ),
    ⌜args = [mt, pl, n, vl.length / 2] ∧ vl.length / 2 + n < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list mt (mmIdx n vl) * Assn.list pl (List.replicate n 0)
  post := fun (n, vl) args r => ⨆ (mt : ℕ) (pl : ℕ),
    ⌜args = [mt, pl, n, vl.length / 2] ∧ r = vl.length / 2 + elCnt vl n⌝ *
    Assn.list mt (mmIdx n vl) * Assn.list pl (cmPiL n vl)

set_option maxHeartbeats 2000000 in
theorem cmPiP_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some cmPiP) :
    Meets w p f ((cmPiSpec w).withCost fun x _ => 50 * x.1 + 20) := by
  sep_enter ⟨n, vl⟩ with hw hw1
  sep_apply (show Assn.list pl (List.replicate n 0) =
    Assn.list pl (cmPiL 0 vl ++ List.replicate (n - 0) 0) by simp [cmPiL])
  sep_for fun i => ⟨[mt, pl, n, vl.length / 2 + elCnt vl i, i, 0], i ≤ n, 30 * (n - i) + 5,
    [Assn.list mt (mmIdx n vl), Assn.list pl (cmPiL i vl ++ List.replicate (n - i) 0)]⟩
  · have hml := length_mmIdx n vl
    have hmi : (mmIdx n vl)[i]'(by wr_omega) = if i ∈ vl then vl.idxOf i + 1 else 0 :=
      mmIdx_getElem _
    have hcl : (cmPiL i vl).length = i := length_cmPiL i vl
    have hcn := elCnt_le vl i
    have hpl : (cmPiL i vl ++ List.replicate (n - i) 0).length = n := by
      simp [length_cmPiL]; wr_omega
    sep_step
    rw [hmi] at hx
    subst x
    sep_step
    · have hvl : i ∉ vl := by
        intro h; rw [ite_eq_left h] at hcond; wr_omega
      sep_step
      sep_step
      rw [gs_wf_write _ _ hcl (by wr_omega), cmPiL_succ' (show vl.length / 2 + elCnt vl i = cmPi vl i by
        rw [cmPi, if_neg hvl]), show n - i - 1 = n - (i + 1) by wr_omega]
      sep_step
      sep_step
      sep_run
      all_goals first | (rw [elCnt_succ, if_neg hvl]; wr_omega) | wr_omega | skip
    · have hvl : i ∈ vl := by
        by_contra h; rw [ite_eq_right h] at hcond; exact hcond rfl
      sep_step
      rw [gs_wf_write _ _ hcl (by wr_omega), cmPiL_succ' (show ((if i ∈ vl then vl.idxOf i + 1 else 0)
        - 1) / 2 = cmPi vl i by rw [cmPi, ite_eq_left hvl, ite_eq_left hvl, Nat.add_sub_cancel]),
        show n - i - 1 = n - (i + 1) by wr_omega]
      sep_step
      sep_run
      all_goals first | (rw [elCnt_succ, if_pos hvl]; wr_omega) | wr_omega | skip
  · rw [Nat.sub_self, List.replicate_zero, List.append_nil]
    sep_run
  all_goals first | wr_omega | (simp [elCnt, elPhi]) | (rintro rfl; simp at hw1) | skip

/-! ## Renaming the edges -/

/-- The edges `E` renamed by the list `pll`. -/
def edMap (pll : List ℕ) (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  E.map fun e => (pll.getD e.1 0, pll.getD e.2 0)

lemma edMap_succ (pll : List ℕ) {E : List (ℕ × ℕ)} {j : ℕ} (hj : j < E.length) :
    edMap pll (E.take j) ++ [(pll.getD (E.getD j (0, 0)).1 0, pll.getD (E.getD j (0, 0)).2 0)] =
      edMap pll (E.take (j + 1)) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
    List.getD_eq_getElem _ _ hj]
  unfold edMap
  rw [List.map_append, List.map_singleton]

/-- Write the edges at `e`, renamed by the list at `pl`, at `out`. -/
wram_def cmEdges (e, pl, m, out) {
  for j in 0 .. m {
    a := mem[e + j + j]
    b := mem[e + j + j + 1]
    x := mem[pl + a]
    y := mem[pl + b]
    mem[out + j + j] := x
    mem[out + j + j + 1] := y
    a := 0
    b := 0
    x := 0
    y := 0
  }
  return 0
}

/-- The spec of `cmEdges`. -/
def cmEdgesSpec (w : ℕ) : Spec (Graph × List ℕ) where
  pre := fun (G, pll) args => ⨆ (e : ℕ) (pl : ℕ) (out : ℕ),
    ⌜args = [e, pl, G.m, out] ∧ G.IsValid ∧ pll.length = G.n ∧ G.m + G.m < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list e (edgeCells G.edges) * Assn.list pl pll *
      Assn.list out (List.replicate (G.m + G.m) 0)
  post := fun (G, pll) args r => ⨆ (e : ℕ) (pl : ℕ) (out : ℕ),
    ⌜args = [e, pl, G.m, out] ∧ r = 0⌝ *
    Assn.list e (edgeCells G.edges) * Assn.list pl pll *
      Assn.list out (edgeCells (edMap pll G.edges))

set_option maxHeartbeats 2000000 in
theorem cmEdges_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some cmEdges) :
    Meets w p f ((cmEdgesSpec w).withCost fun x _ => 80 * x.1.m + 20) := by
  sep_enter ⟨G, pll⟩ with hG hpl hm2 hw1
  sep_apply (show Assn.list out (List.replicate (G.m + G.m) 0) =
    Assn.list out (edgeCells (edMap pll (G.edges.take 0)) ++
      List.replicate (2 * (G.m - 0)) 0) by
        rw [List.take_zero, Nat.sub_zero, two_mul]; simp [edMap, edgeCells])
  sep_for fun j => ⟨[e, pl, G.m, out, j, 0, 0, 0, 0], j ≤ G.m, 60 * (G.m - j) + 5,
    [Assn.list e (edgeCells G.edges), Assn.list pl pll,
      Assn.list out (edgeCells (edMap pll (G.edges.take j)) ++
        List.replicate (2 * (G.m - j)) 0)]⟩
  · have hl : (edgeCells G.edges).length = G.m + G.m := length_edgeCells G.edges
    have hmem : G.edges.getD j (0, 0) ∈ G.edges := by
      rw [List.getD_eq_getElem _ _ hhi]; exact List.getElem_mem hhi
    have hx : (G.edges.getD j (0, 0)).1 < G.n := (hG _ hmem).1
    have hy : (G.edges.getD j (0, 0)).2 < G.n := (hG _ hmem).2
    have hU : (edgeCells G.edges)[j + j]'(by wr_omega) = (G.edges.getD j (0, 0)).1 :=
      edgeCells_getElem_fst hhi _
    have hV : (edgeCells G.edges)[j + j + 1]'(by wr_omega) = (G.edges.getD j (0, 0)).2 :=
      edgeCells_getElem_snd hhi _
    have hPx : pll[(G.edges.getD j (0, 0)).1]'(by wr_omega) = pll.getD (G.edges.getD j (0, 0)).1 0 :=
      (List.getD_eq_getElem _ _ _).symm
    have hPy : pll[(G.edges.getD j (0, 0)).2]'(by wr_omega) = pll.getD (G.edges.getD j (0, 0)).2 0 :=
      (List.getD_eq_getElem _ _ _).symm
    have htake : G.edges.take (j + 1) = G.edges.take j ++ [G.edges.getD j (0, 0)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some,
        List.getD_eq_getElem _ _ hhi]
    have hjm : j < G.edges.length := hhi
    have hlen : (edMap pll (G.edges.take j)).length = j := by
      simp [edMap]; wr_omega
    have hol : (edgeCells (edMap pll (G.edges.take j)) ++
        List.replicate (2 * (G.m - j)) 0).length = j + j + 2 * (G.m - j) := by
      simp only [List.length_append, length_edgeCells, hlen, List.length_replicate]
    sep_step
    rw [hU] at ha
    subst a
    sep_step
    rw [hV] at hb
    subst b
    sep_step
    rw [hPx] at hx_1
    subst x
    sep_step
    rw [hPy] at hy_1
    subst y
    sep_step
    sep_step
    rw [gs_cells_write _ _ _ hlen (by wr_omega), edMap_succ pll hjm,
      show 2 * (G.m - j) - 2 = 2 * (G.m - (j + 1)) by wr_omega]
    sep_run
  · rw [Nat.sub_self, Nat.mul_zero, List.replicate_zero, List.append_nil,
      show G.edges.take G.m = G.edges from List.take_length]
    sep_run
  all_goals first | wr_omega | (rintro rfl; simp at hw1) | skip

/-! ## The marks of a list -/

/-- The marks of the list `l`: `1` on `l`, `0` elsewhere. -/
def elMk (n : ℕ) (l : List ℕ) : List ℕ := (List.range n).map fun v => if v ∈ l then 1 else 0

lemma length_elMk (n : ℕ) (l : List ℕ) : (elMk n l).length = n := by simp [elMk]

lemma elMk_set {n : ℕ} (l : List ℕ) {v : ℕ} (hv : v < n) :
    (elMk n l).set v 1 = elMk n (l ++ [v]) := by
  refine List.ext_getElem (by simp [elMk]) fun i h1 h2 => ?_
  simp only [elMk, List.getElem_set, List.getElem_map, List.getElem_range, List.mem_append,
    List.mem_singleton]
  by_cases h : v = i
  · subst h; simp
  · rw [if_neg h]
    by_cases hi : i ∈ l
    · simp [hi]
    · simp [hi, Ne.symm h]

/-- Mark the vertices of the list at `pI`. -/
wram_def elMark (pI, KI, mk) {
  for i in 0 .. KI {
    v := mem[pI + i]
    mem[mk + v] := 1
    v := 0
  }
  return 0
}

/-- The spec of `elMark`. -/
def elMarkSpec (w : ℕ) : Spec (ℕ × List ℕ) where
  pre := fun (n, l) args => ⨆ (pI : ℕ) (mk : ℕ),
    ⌜args = [pI, l.length, mk] ∧ (∀ v ∈ l, v < n) ∧ 1 < 2 ^ w⌝ *
    Assn.list pI l * Assn.list mk (List.replicate n 0)
  post := fun (n, l) args r => ⨆ (pI : ℕ) (mk : ℕ),
    ⌜args = [pI, l.length, mk] ∧ r = 0⌝ * Assn.list pI l * Assn.list mk (elMk n l)

set_option maxHeartbeats 2000000 in
theorem elMark_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some elMark) :
    Meets w p f ((elMarkSpec w).withCost fun x _ => 30 * x.2.length + 20) := by
  sep_enter ⟨n, l⟩ with hl hw
  sep_apply (show Assn.list mk (List.replicate n 0) = Assn.list mk (elMk n (l.take 0)) by
    simp [elMk])
  sep_for fun i => ⟨[pI, l.length, mk, i, 0], i ≤ l.length, 15 * (l.length - i) + 5,
    [Assn.list pI l, Assn.list mk (elMk n (l.take i))]⟩
  · have hmem : l[i] ∈ l := List.getElem_mem hhi
    have hv := hl _ hmem
    have hk := length_elMk n (l.take i)
    have htake : l.take (i + 1) = l.take i ++ [l[i]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some]
    sep_step
    try subst v
    sep_step
    rw [elMk_set _ hv, ← htake]
    sep_run
  · rw [show l.take l.length = l from List.take_length]
    sep_run
  all_goals first | wr_omega | skip

/-! ## The vertices outside a list -/

/-- The marks that `gsBuild` reads, for the vertices `u < v`. -/
def elMtL (v : ℕ) (l : List ℕ) : List ℕ :=
  (List.range v).map fun u => if u ∈ l then 0 else elCnt l u + 1

lemma elMtL_succ (v : ℕ) (l : List ℕ) :
    elMtL (v + 1) l = elMtL v l ++ [if v ∈ l then 0 else elCnt l v + 1] := by
  simp [elMtL, List.range_succ]

lemma elPsiL_succ (v : ℕ) (l : List ℕ) : elPsiL (v + 1) l = elPsiL v l ++ [elCnt l v] := by
  simp [elPsiL, List.range_succ]

lemma elMtL_succ' {v : ℕ} {l : List ℕ} {y : ℕ} (hy : y = if v ∈ l then 0 else elCnt l v + 1) :
    elMtL v l ++ [y] = elMtL (v + 1) l := by
  rw [elMtL_succ, hy]

/-- Write the marks `mmIdx n (elPhi n l)` at `mt`, the numbers `elPsiL n l` at `ps`, and the list
`elPhi n l` at `ph`, from the marks of `l` at `mk`. -/
wram_def elPhiP (mk, mt, ps, ph, n) {
  c := 0
  for i in 0 .. n {
    x := mem[mk + i]
    mem[ps + i] := c
    if x == 0 {
      mem[mt + i] := c + 1
      mem[ph + c] := i
      c := c + 1
    } else {
      mem[mt + i] := 0
    }
    x := 0
  }
  return c
}

/-- The spec of `elPhiP`. -/
def elPhiSpec (w : ℕ) : Spec (ℕ × List ℕ) where
  pre := fun (n, l) args => ⨆ (mk : ℕ) (mt : ℕ) (ps : ℕ) (ph : ℕ),
    ⌜args = [mk, mt, ps, ph, n] ∧ n + 1 < 2 ^ w⌝ *
    Assn.list mk (elMk n l) * Assn.list mt (List.replicate n 0) *
      Assn.list ps (List.replicate n 0) * Assn.list ph (List.replicate n 0)
  post := fun (n, l) args r => ⨆ (mk : ℕ) (mt : ℕ) (ps : ℕ) (ph : ℕ),
    ⌜args = [mk, mt, ps, ph, n] ∧ r = elCnt l n⌝ *
    Assn.list mk (elMk n l) * Assn.list mt (mmIdx n (elPhi n l)) *
      Assn.list ps (elPsiL n l) * Assn.list ph (elPhi n l ++ List.replicate (n - elCnt l n) 0)

set_option maxHeartbeats 4000000 in
theorem elPhiP_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some elPhiP) :
    Meets w p f ((elPhiSpec w).withCost fun x _ => 60 * x.1 + 20) := by
  sep_enter ⟨n, l⟩ with hw
  sep_apply (show Assn.list mt (List.replicate n 0) =
    Assn.list mt (elMtL 0 l ++ List.replicate (n - 0) 0) by simp [elMtL])
  sep_apply (show Assn.list ps (List.replicate n 0) =
    Assn.list ps (elPsiL 0 l ++ List.replicate (n - 0) 0) by simp [elPsiL])
  sep_apply (show Assn.list ph (List.replicate n 0) =
    Assn.list ph (elPhi 0 l ++ List.replicate (n - elCnt l 0) 0) by simp [elPhi, elCnt])
  sep_step
  sep_for fun i => ⟨[mk, mt, ps, ph, n, elCnt l i, i, 0], i ≤ n, 40 * (n - i) + 5,
    [Assn.list mk (elMk n l), Assn.list mt (elMtL i l ++ List.replicate (n - i) 0),
      Assn.list ps (elPsiL i l ++ List.replicate (n - i) 0),
      Assn.list ph (elPhi i l ++ List.replicate (n - elCnt l i) 0)]⟩
  · have hkl := length_elMk n l
    have hki : (elMk n l)[i]'(by wr_omega) = if i ∈ l then 1 else 0 := by simp [elMk]
    have hml : (elMtL i l).length = i := by simp [elMtL]
    have hpl : (elPsiL i l).length = i := length_elPsiL i l
    have hhl : (elPhi i l).length = elCnt l i := rfl
    have hcn := elCnt_le l i
    have hmtl : (elMtL i l ++ List.replicate (n - i) 0).length = n := by
      simp only [List.length_append, hml, List.length_replicate]; wr_omega
    have hpsl : (elPsiL i l ++ List.replicate (n - i) 0).length = n := by
      simp only [List.length_append, hpl, List.length_replicate]; wr_omega
    have hphl : (elPhi i l ++ List.replicate (n - elCnt l i) 0).length = n := by
      simp only [List.length_append, hhl, List.length_replicate]; wr_omega
    sep_step
    rw [hki] at hx
    subst x
    sep_step
    rw [gs_wf_write _ _ hpl (by wr_omega), ← elPsiL_succ, show n - i - 1 = n - (i + 1) by wr_omega]
    sep_step
    · have hvl : i ∉ l := by
        intro h; rw [ite_eq_left h] at hcond; wr_omega
      have hph : elPhi (i + 1) l = elPhi i l ++ [i] := by rw [elPhi_succ, if_neg hvl]
      have hcs : elCnt l (i + 1) = elCnt l i + 1 := by rw [elCnt_succ, if_neg hvl]
      sep_step
      sep_step
      rw [gs_wf_write _ _ hml (by wr_omega), elMtL_succ' (show elCnt l i + 1 =
        (if i ∈ l then 0 else elCnt l i + 1) by rw [if_neg hvl]),
        show n - i - 1 = n - (i + 1) by wr_omega]
      sep_step
      sep_step
      rw [gs_wf_write _ _ hhl (by wr_omega)]
      sep_step
      sep_step
      rw [← hph, show n - elCnt l i - 1 = n - elCnt l (i + 1) by wr_omega]
      try sep_run
      all_goals first | wr_omega | (rw [if_neg hvl]) | skip
    · have hvl : i ∈ l := by
        by_contra h; rw [ite_eq_right h] at hcond; exact hcond rfl
      have hph : elPhi (i + 1) l = elPhi i l := by rw [elPhi_succ, if_pos hvl, List.append_nil]
      have hcs : elCnt l (i + 1) = elCnt l i := by rw [elCnt_succ, if_pos hvl, Nat.add_zero]
      sep_step
      rw [gs_wf_write _ _ hml (by wr_omega), elMtL_succ' (show (0 : ℕ) =
        (if i ∈ l then 0 else elCnt l i + 1) by rw [if_pos hvl]),
        show n - i - 1 = n - (i + 1) by wr_omega]
      rw [← hph, show elCnt l i = elCnt l (i + 1) from hcs.symm]
      sep_step
      try sep_run
      all_goals first | wr_omega | skip
  · rw [Nat.sub_self, List.replicate_zero, List.append_nil, List.append_nil]
    have hmt : elMtL n l = mmIdx n (elPhi n l) := (mmIdx_elPhi n l).symm
    rw [hmt]
    sep_run
  all_goals first | wr_omega | (simp [elCnt, elPhi]) | skip

/-! ## Splitting by degree -/

/-- The vertices of `l` of degree `< k`. -/
def ipS (G : Graph) (k : ℕ) (l : List ℕ) : List ℕ :=
  l.filter fun w => decide ((incNbrList G w).length < k)

/-- The vertices of `l` of degree `≥ k`. -/
def ipB (G : Graph) (k : ℕ) (l : List ℕ) : List ℕ :=
  l.filter fun w => !decide ((incNbrList G w).length < k)

lemma ipS_add_ipB (G : Graph) (k : ℕ) (l : List ℕ) :
    (ipS G k l).length + (ipB G k l).length = l.length :=
  (List.length_eq_length_filter_add _).symm

/-- Split the `KI` vertices at `pI` by degree: those of degree `< k` go to `A`, the others to
`B`. The result is the number of the first. -/
wram_def ipSplit (o, pI, KI, k, A, B) {
  a := 0
  for i in 0 .. KI {
    u := mem[pI + i]
    lo := mem[o + u]
    hi := mem[o + u + 1]
    if hi - lo < k {
      mem[A + a] := u
      a := a + 1
    } else {
      mem[B + i - a] := u
    }
    u := 0
    lo := 0
    hi := 0
  }
  return a
}

/-- The spec of `ipSplit`. -/
def ipSplitSpec (w : ℕ) : Spec (Graph × ℕ × List ℕ) where
  pre := fun (G, k, l) args => ⨆ (o : ℕ) (pI : ℕ) (A : ℕ) (B : ℕ),
    ⌜args = [o, pI, l.length, k, A, B] ∧ (∀ v ∈ l, v < G.n) ∧ l.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list o (offsets G.n (incNbrList G)) * Assn.list pI l *
      Assn.list A (List.replicate l.length 0) * Assn.list B (List.replicate l.length 0)
  post := fun (G, k, l) args r => ⨆ (o : ℕ) (pI : ℕ) (A : ℕ) (B : ℕ),
    ⌜args = [o, pI, l.length, k, A, B] ∧ r = (ipS G k l).length⌝ *
    Assn.list o (offsets G.n (incNbrList G)) * Assn.list pI l *
      Assn.list A (ipS G k l ++ List.replicate (l.length - (ipS G k l).length) 0) *
      Assn.list B (ipB G k l ++ List.replicate (l.length - (ipB G k l).length) 0)

set_option maxHeartbeats 4000000 in
theorem ipSplit_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some ipSplit) :
    Meets w p f ((ipSplitSpec w).withCost fun x _ => 70 * x.2.2.length + 20) := by
  sep_enter ⟨G, k, l⟩ with hl hw hw1
  sep_apply (show Assn.list A (List.replicate l.length 0) =
    Assn.list A (ipS G k (l.take 0) ++
      List.replicate (l.length - (ipS G k (l.take 0)).length) 0) by simp [ipS])
  sep_apply (show Assn.list B (List.replicate l.length 0) =
    Assn.list B (ipB G k (l.take 0) ++
      List.replicate (l.length - (ipB G k (l.take 0)).length) 0) by simp [ipB])
  sep_step
  sep_for fun i => ⟨[o, pI, l.length, k, A, B, (ipS G k (l.take i)).length, i, 0, 0, 0],
    i ≤ l.length, 55 * (l.length - i) + 5,
    [Assn.list o (offsets G.n (incNbrList G)), Assn.list pI l,
      Assn.list A (ipS G k (l.take i) ++
        List.replicate (l.length - (ipS G k (l.take i)).length) 0),
      Assn.list B (ipB G k (l.take i) ++
        List.replicate (l.length - (ipB G k (l.take i)).length) 0)]⟩
  · have hmem : l[i] ∈ l := List.getElem_mem hhi
    have hv := hl _ hmem
    have hol := length_offsets G.n (incNbrList G)
    have hO0 : (offsets G.n (incNbrList G))[l[i]]'(by wr_omega) = start (incNbrList G) l[i] := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega)]
    have hO1 : (offsets G.n (incNbrList G))[l[i] + 1]'(by wr_omega) =
        start (incNbrList G) l[i] + (incNbrList G l[i]).length := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega), start_succ]
    have htake : l.take (i + 1) = l.take i ++ [l[i]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some]
    have hsum := ipS_add_ipB G k (l.take i)
    have hti : (l.take i).length = i := by simp; wr_omega
    have hsl : (ipS G k (l.take i) ++
        List.replicate (l.length - (ipS G k (l.take i)).length) 0).length = l.length := by
      simp only [List.length_append, List.length_replicate]; wr_omega
    have hbl : (ipB G k (l.take i) ++
        List.replicate (l.length - (ipB G k (l.take i)).length) 0).length = l.length := by
      simp only [List.length_append, List.length_replicate]; wr_omega
    sep_step
    try subst u
    sep_step
    rw [hO0] at hlo_1
    subst lo
    sep_step
    rw [hO1] at hhi_1
    subst hi
    sep_step
    · have hd : (incNbrList G l[i]).length < k := by wr_omega
      have hS : ipS G k (l.take (i + 1)) = ipS G k (l.take i) ++ [l[i]] := by
        rw [ipS, ipS, htake, List.filter_append]; simp [hd]
      have hB : ipB G k (l.take (i + 1)) = ipB G k (l.take i) := by
        rw [ipB, ipB, htake, List.filter_append]; simp [hd]
      have hSl : (ipS G k (l.take (i + 1))).length = (ipS G k (l.take i)).length + 1 := by
        rw [hS, List.length_append, List.length_singleton]
      sep_step
      sep_step
      rw [gs_wf_write _ _ rfl (by wr_omega), ← hS, show l.length - (ipS G k (l.take i)).length - 1 =
        l.length - (ipS G k (l.take (i + 1))).length by wr_omega]
      sep_step
      rw [← hB]
      sep_run
      all_goals first | wr_omega | skip
    · have hd : ¬ (incNbrList G l[i]).length < k := by wr_omega
      have hS : ipS G k (l.take (i + 1)) = ipS G k (l.take i) := by
        rw [ipS, ipS, htake, List.filter_append]; simp [hd]
      have hB : ipB G k (l.take (i + 1)) = ipB G k (l.take i) ++ [l[i]] := by
        rw [ipB, ipB, htake, List.filter_append]; simp [hd]
      have hBl : (ipB G k (l.take (i + 1))).length = (ipB G k (l.take i)).length + 1 := by
        rw [hB, List.length_append, List.length_singleton]
      sep_step
      rw [show i - (ipS G k (l.take i)).length = (ipB G k (l.take i)).length by wr_omega,
        gs_wf_write _ _ rfl (by wr_omega), ← hB, ← hS, show l.length - (ipB G k (l.take i)).length - 1 =
        l.length - (ipB G k (l.take (i + 1))).length by wr_omega]
      sep_run
      all_goals first | wr_omega | skip
  · rw [show l.take l.length = l from List.take_length]
    sep_run
  all_goals first | wr_omega | (simp [ipS, ipB]) | (rintro rfl; simp at hw1) | skip

end MinorDecomp
