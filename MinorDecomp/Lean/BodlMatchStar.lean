module

public import MinorDecomp.Lean.BodlMatchRow
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 5.8: the graph `G★` as a program

* `gsTris` runs over the vertices `w` and calls `gsRow` on each free vertex of degree at most
  `4k`. It writes the edges of all triples (`gsTri`) and their free vertices (the array `wf`).
* `gsOldE` runs over the edges of `G` and writes those with both ends matched (`gsOld`).
* `gsBuild` calls both and writes the header, so that `G★` (`gsGraph`) is written as a graph.

The time is `O(n + |E(G)| + Σ_{w ∈ X'} deg(w)²)`, which is `O(k |E(G)| + n)` since each vertex of
`X'` has degree at most `4k` (`gsTrisCost_le`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-- The triples of the vertices `0, …, w - 1`. -/
def gsTriP (G : Graph) (vl : List ℕ) (k w : ℕ) : List ((ℕ × ℕ) × ℕ) :=
  (List.range w).flatMap (gsTriW G vl k)

lemma gsTriP_succ (G : Graph) (vl : List ℕ) (k w : ℕ) :
    gsTriP G vl k (w + 1) = gsTriP G vl k w ++ gsTriW G vl k w := by
  simp [gsTriP, List.range_succ, List.flatMap_append]

lemma gsTriP_n (G : Graph) (vl : List ℕ) (k : ℕ) : gsTriP G vl k G.n = gsTri G vl k := rfl

lemma length_gsTriW {G : Graph} {vl : List ℕ} {k w : ℕ} :
    (gsTriW G vl k w).length =
      if gsLow G vl k w then (incNbrList G w).length * (incNbrList G w).length else 0 := by
  by_cases h : gsLow G vl k w
  · rw [gsTriW_eq h, ite_eq_left h, ← gsRowP_length, length_gsRowP _ _ _ le_rfl]
  · simp [gsTriW, h]

lemma length_gsTriP_mono (G : Graph) (vl : List ℕ) (k : ℕ) {w w' : ℕ} (h : w ≤ w') :
    (gsTriP G vl k w).length ≤ (gsTriP G vl k w').length := by
  induction w' with
  | zero => rw [Nat.le_zero.mp h]
  | succ w' ih =>
    rcases Nat.lt_or_ge w (w' + 1) with hlt | hge
    · rw [gsTriP_succ, List.length_append]
      have := ih (by wr_omega)
      wr_omega
    · rw [Nat.le_antisymm h hge]

/-- The cost of the triples, summed over the vertices `0, …, w - 1`. -/
def gsTrisSum (G : Graph) (vl : List ℕ) (k w : ℕ) : ℕ :=
  ((List.range w).map fun v => if gsLow G vl k v then gsRowCost (incNbrList G v).length else 0).sum

lemma gsTrisSum_succ (G : Graph) (vl : List ℕ) (k w : ℕ) :
    gsTrisSum G vl k (w + 1) = gsTrisSum G vl k w +
      (if gsLow G vl k w then gsRowCost (incNbrList G w).length else 0) := by
  simp [gsTrisSum, List.range_succ]

/-- The cost of `gsTris`. -/
def gsTrisCost (G : Graph) (vl : List ℕ) (k : ℕ) : ℕ := gsTrisSum G vl k G.n + 50 * G.n + 30

/-- The argument of `gsTris`: the graph `G`, the matched vertices `vl`, `k`, and the room `L`
for the triples. -/
structure GsTrisArg where
  G : Graph
  vl : List ℕ
  k : ℕ
  L : ℕ
  R : ℕ

/-- Write all triples: `gsRow` on each free vertex of degree at most `4k`. -/
wram_def gsTris (row : ℕ) (o, nb, mt, n, k, gs, wf) {
  j := 0
  for v in 0 .. n {
    if mem[mt + v] == 0 {
      if mem[o + v + 1] - mem[o + v] < 4 * k + 1 {
        j := row(o, nb, mt, v, gs, wf, j)
      }
    }
  }
  return j
}

/-- The spec of `gsTris`. -/
def gsTrisSpec (w : ℕ) : Spec GsTrisArg where
  pre := fun x args => ⨆ (o : ℕ) (nb : ℕ) (mt : ℕ) (gs : ℕ) (wf : ℕ),
    ⌜args = [o, nb, mt, x.G.n, x.k, gs, wf] ∧ x.G.IsValid ∧
      (∀ e ∈ x.G.edges, e.1 ∈ x.vl ∨ e.2 ∈ x.vl) ∧ (gsTri x.G x.vl x.k).length ≤ x.L ∧
      x.L + x.L ≤ x.R ∧ x.L < 2 ^ w ∧ x.vl.length < 2 ^ w ∧ 4 * x.k + 4 < 2 ^ w⌝ *
    Assn.adj o nb x.G.n (incNbrList x.G) * Assn.list mt (mmIdx x.G.n x.vl) *
      Assn.list gs (List.replicate x.R 0) * Assn.list wf (List.replicate x.L 0)
  post := fun x args r => ⨆ (o : ℕ) (nb : ℕ) (mt : ℕ) (gs : ℕ) (wf : ℕ),
    ⌜args = [o, nb, mt, x.G.n, x.k, gs, wf] ∧ r = (gsTri x.G x.vl x.k).length⌝ *
    Assn.adj o nb x.G.n (incNbrList x.G) * Assn.list mt (mmIdx x.G.n x.vl) *
      Assn.list gs (edgeCells ((gsTri x.G x.vl x.k).map Prod.fst) ++
        List.replicate (x.R - 2 * (gsTri x.G x.vl x.k).length) 0) *
      Assn.list wf ((gsTri x.G x.vl x.k).map Prod.snd ++
        List.replicate (x.L - (gsTri x.G x.vl x.k).length) 0)

set_option maxHeartbeats 4000000 in
theorem gsTris_meets {w : ℕ} {p : Program} {f row : ℕ} (hp : p.procs[f]? = some (gsTris row))
    (hrow : Meets w p row ((gsRowSpec w).withCost fun x _ => gsRowCost (x.F x.w).length)) :
    Meets w p f ((gsTrisSpec w).withCost fun x _ => gsTrisCost x.G x.vl x.k) := by
  sep_enter x with hG hcov hL hR hLw hvw hkw
  have hlo := length_offsets x.G.n (incNbrList x.G)
  have hml := length_mmIdx x.G.n x.vl
  sep_apply (show Assn.list gs (List.replicate x.R 0) =
    Assn.list gs (edgeCells ((gsTriP x.G x.vl x.k 0).map Prod.fst) ++
      List.replicate (x.R - 2 * (gsTriP x.G x.vl x.k 0).length) 0) by simp [gsTriP, edgeCells])
  sep_apply (show Assn.list wf (List.replicate x.L 0) =
    Assn.list wf ((gsTriP x.G x.vl x.k 0).map Prod.snd ++
      List.replicate (x.L - (gsTriP x.G x.vl x.k 0).length) 0) by simp [gsTriP])
  sep_step
  sep_for fun v => ⟨[o, nb, mt, x.G.n, x.k, gs, wf, (gsTriP x.G x.vl x.k v).length, v],
    v ≤ x.G.n, ((gsTrisSum x.G x.vl x.k x.G.n : ℕ) : ℤ) - gsTrisSum x.G x.vl x.k v +
      40 * (x.G.n - v) + 5,
    [Assn.adj o nb x.G.n (incNbrList x.G), Assn.list mt (mmIdx x.G.n x.vl),
      Assn.list gs (edgeCells ((gsTriP x.G x.vl x.k v).map Prod.fst) ++
        List.replicate (x.R - 2 * (gsTriP x.G x.vl x.k v).length) 0),
      Assn.list wf ((gsTriP x.G x.vl x.k v).map Prod.snd ++
        List.replicate (x.L - (gsTriP x.G x.vl x.k v).length) 0)]⟩
  · have hsum := gsTrisSum_succ x.G x.vl x.k v
    have hmono := length_gsTriP_mono x.G x.vl x.k (show v + 1 ≤ x.G.n by wr_omega)
    rw [gsTriP_n] at hmono
    have hsucc := gsTriP_succ x.G x.vl x.k v
    have hlw := length_gsTriW (G := x.G) (vl := x.vl) (k := x.k) (w := v)
    rw [hsucc, List.length_append] at hmono
    have hmtv : (mmIdx x.G.n x.vl)[v]'(by wr_omega) = if v ∈ x.vl then x.vl.idxOf v + 1 else 0 :=
      mmIdx_getElem _
    rw [hsucc]
    sep_step
    · have hv : v ∉ x.vl := by
        intro h; rw [hmtv, ite_eq_left h] at hcond; wr_omega
      sep_apply (adj_eq o nb x.G.n (incNbrList x.G)).symm
      have hO0 : (offsets x.G.n (incNbrList x.G))[v]'(by wr_omega) = start (incNbrList x.G) v := by
        rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega)]
      have hO1 : (offsets x.G.n (incNbrList x.G))[v + 1]'(by wr_omega) =
          start (incNbrList x.G) v + (incNbrList x.G v).length := by
        rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega), start_succ]
      sep_step
      · rw [hO0, hO1, Nat.add_sub_cancel_left] at hcond_1
        have hlow : gsLow x.G x.vl x.k v := ⟨hv, by wr_omega⟩
        rw [gsTriW_eq hlow]
        rw [ite_eq_left hlow] at hsum hlw
        rw [gsTriW_eq hlow] at hlw hmono
        sep_apply adj_eq o nb x.G.n (incNbrList x.G)
        sep_step from (⟨x.G.n, incNbrList x.G, x.vl, gsTriP x.G x.vl x.k v, v,
          x.R - 2 * (gsTriP x.G x.vl x.k v).length,
          x.L - (gsTriP x.G x.vl x.k v).length⟩ : GsRowArg)
        · exact fun b hb => ⟨gs_nbr_mem hcov hv hb, incNbrList_lt hG hb⟩
        have hA : x.R - 2 * (gsTriP x.G x.vl x.k v).length -
            ((incNbrList x.G v).length * (incNbrList x.G v).length +
              (incNbrList x.G v).length * (incNbrList x.G v).length) =
          x.R - 2 * (gsTriP x.G x.vl x.k v ++ gsRowL x.vl (incNbrList x.G v) v).length := by
            rw [List.length_append, hlw]; wr_omega
        have hB : x.L - (gsTriP x.G x.vl x.k v).length -
            (incNbrList x.G v).length * (incNbrList x.G v).length =
          x.L - (gsTriP x.G x.vl x.k v ++ gsRowL x.vl (incNbrList x.G v) v).length := by
            rw [List.length_append, hlw]; wr_omega
        all_goals try rw [hA]
        all_goals try (show _ = _; congr 2; simp only [List.length_append, hlw]; wr_omega)
      · rw [hO0, hO1, Nat.add_sub_cancel_left] at hcond_1
        have hlow : ¬ gsLow x.G x.vl x.k v := fun h => by have := h.2; wr_omega
        rw [show gsTriW x.G x.vl x.k v = [] by simp [gsTriW, hlow], List.append_nil]
        rw [ite_eq_right hlow] at hsum
        sep_apply adj_eq o nb x.G.n (incNbrList x.G)
        sep_run
    · have hv : v ∈ x.vl := by
        by_contra h; rw [hmtv, ite_eq_right h] at hcond; exact hcond rfl
      have hlow : ¬ gsLow x.G x.vl x.k v := fun h => h.1 hv
      rw [show gsTriW x.G x.vl x.k v = [] by simp [gsTriW, hlow], List.append_nil]
      rw [ite_eq_right hlow] at hsum
      sep_run
  · rw [gsTriP_n]
    sep_run
  all_goals first | wr_omega | (simp)
  · have h0 : gsTrisSum x.G x.vl x.k 0 = 0 := by simp [gsTrisSum]
    simp only [gsTrisCost]
    push_cast
    wr_omega

/-! ## The edges of `G` with both ends matched -/

/-- The edges among the first `i` edges of `G` with both ends matched, renamed. -/
def gsOldP (G : Graph) (vl : List ℕ) (i : ℕ) : List (ℕ × ℕ) :=
  ((G.edges.take i).filter fun e => e.1 ∈ vl ∧ e.2 ∈ vl).map fun e => (vl.idxOf e.1, vl.idxOf e.2)

lemma gsOldP_succ (G : Graph) (vl : List ℕ) {i : ℕ} (hi : i < G.m) :
    gsOldP G vl (i + 1) = gsOldP G vl i ++
      if (G.edges.getD i (0, 0)).1 ∈ vl ∧ (G.edges.getD i (0, 0)).2 ∈ vl then
        [(vl.idxOf (G.edges.getD i (0, 0)).1, vl.idxOf (G.edges.getD i (0, 0)).2)] else [] := by
  rw [gsOldP, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.filter_append, List.map_append, ← List.getD_eq_getElem _ (0, 0) hi]
  simp only [List.filter_cons, List.filter_nil]
  split_ifs with h1 h2 h2 <;> simp_all [gsOldP]

lemma length_gsOldP_le (G : Graph) (vl : List ℕ) (i : ℕ) : (gsOldP G vl i).length ≤ i := by
  simp only [gsOldP, List.length_map]
  exact (List.length_filter_le _ _).trans (List.length_take_le _ _)

lemma gsOldP_m (G : Graph) (vl : List ℕ) : gsOldP G vl G.m = gsOld G vl := by
  simp [gsOldP, gsOld, Graph.m]

/-- The argument of `gsOldE`. -/
structure GsOldArg where
  G : Graph
  vl : List ℕ
  P : List (ℕ × ℕ)
  R : ℕ

/-- Write the edges of `G` with both ends matched, renamed, after the cells of `P`. -/
wram_def gsOldE (e, m, mt, gs, j) {
  for i in 0 .. m {
    x := mem[e + i + i]
    y := mem[e + i + i + 1]
    a := mem[mt + x]
    b := mem[mt + y]
    if a == 0 {
      skip
    } else {
      if b == 0 {
        skip
      } else {
        mem[gs + j + j] := a - 1
        mem[gs + j + j + 1] := b - 1
        j := j + 1
      }
    }
    x := 0
    y := 0
    a := 0
    b := 0
  }
  return j
}

/-- The spec of `gsOldE`. -/
def gsOldSpec (w : ℕ) : Spec GsOldArg where
  pre := fun x args => ⨆ (e : ℕ) (mt : ℕ) (gs : ℕ),
    ⌜args = [e, x.G.m, mt, gs, x.P.length] ∧ x.G.IsValid ∧ x.G.m + x.G.m ≤ x.R ∧
      x.P.length + x.G.m < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list e (edgeCells x.G.edges) * Assn.list mt (mmIdx x.G.n x.vl) *
      Assn.list gs (edgeCells x.P ++ List.replicate x.R 0)
  post := fun x args r => ⨆ (e : ℕ) (mt : ℕ) (gs : ℕ),
    ⌜args = [e, x.G.m, mt, gs, x.P.length] ∧ r = (x.P ++ gsOld x.G x.vl).length⌝ *
    Assn.list e (edgeCells x.G.edges) * Assn.list mt (mmIdx x.G.n x.vl) *
      Assn.list gs (edgeCells (x.P ++ gsOld x.G x.vl) ++
        List.replicate (x.R - 2 * (gsOld x.G x.vl).length) 0)

set_option maxHeartbeats 4000000 in
theorem gsOldE_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some gsOldE) :
    Meets w p f ((gsOldSpec w).withCost fun x _ => 110 * x.G.m + 20) := by
  sep_enter x with hG hR hPw hw1
  have hml := length_mmIdx x.G.n x.vl
  have hl : (edgeCells x.G.edges).length = x.G.m + x.G.m := length_edgeCells x.G.edges
  sep_apply (show Assn.list gs (edgeCells x.P ++ List.replicate x.R 0) =
    Assn.list gs (edgeCells (x.P ++ gsOldP x.G x.vl 0) ++
      List.replicate (x.R - 2 * (gsOldP x.G x.vl 0).length) 0) by
    simp only [gsOldP, List.take_zero, List.filter_nil, List.map_nil, List.append_nil,
      List.length_nil, Nat.mul_zero, Nat.sub_zero])
  sep_for fun i => ⟨[e, x.G.m, mt, gs, (x.P ++ gsOldP x.G x.vl i).length, i, 0, 0, 0, 0],
    i ≤ x.G.m, 90 * (x.G.m - i) + 5,
    [Assn.list e (edgeCells x.G.edges), Assn.list mt (mmIdx x.G.n x.vl),
      Assn.list gs (edgeCells (x.P ++ gsOldP x.G x.vl i) ++
        List.replicate (x.R - 2 * (gsOldP x.G x.vl i).length) 0)]⟩
  · have hmem : x.G.edges.getD i (0, 0) ∈ x.G.edges := by
      rw [List.getD_eq_getElem _ _ hhi]; exact List.getElem_mem hhi
    have hx : (x.G.edges.getD i (0, 0)).1 < x.G.n := (hG _ hmem).1
    have hy : (x.G.edges.getD i (0, 0)).2 < x.G.n := (hG _ hmem).2
    have hU : (edgeCells x.G.edges)[i + i]'(by wr_omega) = (x.G.edges.getD i (0, 0)).1 :=
      edgeCells_getElem_fst hhi _
    have hV : (edgeCells x.G.edges)[i + i + 1]'(by wr_omega) = (x.G.edges.getD i (0, 0)).2 :=
      edgeCells_getElem_snd hhi _
    have hsucc := gsOldP_succ x.G x.vl hhi
    have hle := length_gsOldP_le x.G x.vl i
    have hgl : (edgeCells (x.P ++ gsOldP x.G x.vl i) ++
        List.replicate (x.R - 2 * (gsOldP x.G x.vl i).length) 0).length =
        (x.P ++ gsOldP x.G x.vl i).length + (x.P ++ gsOldP x.G x.vl i).length +
          (x.R - 2 * (gsOldP x.G x.vl i).length) := by
      simp only [List.length_append, length_edgeCells, List.length_replicate]
    rw [hsucc]
    generalize x.G.edges.getD i (0, 0) = ab at hx hy hU hV
    obtain ⟨a', b'⟩ := ab
    simp only at hx hy hU hV
    dsimp only
    have hmx := mmIdx_getElem (n := x.G.n) (vl := x.vl) (v := a') (by wr_omega)
    have hmy := mmIdx_getElem (n := x.G.n) (vl := x.vl) (v := b') (by wr_omega)
    sep_step
    rw [hU] at hx_1
    subst x_1
    sep_step
    rw [hV] at hy_1
    subst y
    sep_step
    rw [hmx] at ha
    subst a
    sep_step
    rw [hmy] at hb
    subst b
    sep_step
    · have ha' : a' ∉ x.vl := by
        by_contra h; rw [ite_eq_left h] at hcond; wr_omega
      simp only [ha', false_and, ↓reduceIte, List.append_nil]
      sep_run
    · have ha' : a' ∈ x.vl := by
        by_contra h; rw [ite_eq_right h] at hcond; exact hcond rfl
      sep_step
      sep_step
      · have hb' : b' ∉ x.vl := by
          by_contra h; rw [ite_eq_left h] at hcond_1; wr_omega
        simp only [hb', and_false, ↓reduceIte, List.append_nil]
        sep_run
      · have hb' : b' ∈ x.vl := by
          by_contra h; rw [ite_eq_right h] at hcond_1; exact hcond_1 rfl
        simp only [ha', hb', and_self, ↓reduceIte] at hcond hcond_1 ⊢
        rw [← List.append_assoc, show x.R - 2 * (gsOldP x.G x.vl i ++
            [(x.vl.idxOf a', x.vl.idxOf b')]).length = x.R - 2 * (gsOldP x.G x.vl i).length - 2 by
          simp only [List.length_append, List.length_singleton]; wr_omega]
        sep_step
        sep_step
        sep_step
        sep_step
        rw [gs_cells_write _ _ _ rfl (by wr_omega)]
        sep_run
  · rw [gsOldP_m]
    sep_run
  all_goals first | wr_omega | (simp [gsOldP])

/-! ## The graph `G★` -/

/-- The argument of `gsBuild`: the graph `G`, the matched vertices `vl`, `k`, the room `L` for
the triples and the room `R` for the edges of `G★`. -/
structure GsBuildArg where
  G : Graph
  vl : List ℕ
  k : ℕ
  L : ℕ
  R : ℕ

lemma list_encode_two (g : ℕ) (G : Graph) :
    Assn.list g G.encode = (g ↦ G.n) * (g + 1 ↦ G.m) * Assn.list (g + 2) (edgeCells G.edges) :=
  list_encode_eq g G

lemma gs_encode_list (G : Graph) (vl : List ℕ) (k gh : ℕ) (l : List ℕ) :
    Assn.list gh ((gsGraph G vl k).encode ++ l) = (gh ↦ vl.length) *
      (gh + 1 ↦ ((gsTri G vl k).map Prod.fst ++ gsOld G vl).length) *
      Assn.list (gh + 2) (edgeCells ((gsTri G vl k).map Prod.fst ++ gsOld G vl) ++ l) := by
  rw [encode_eq_cons, List.cons_append, List.cons_append, Assn.list_cons, Assn.list_cons,
    mul_assoc]
  rfl

/-- Write `G★`: its triples, then the edges of `G` with both ends matched, then its header. -/
wram_def gsBuild (tris old : ℕ) (ge, o, nb, mt, c, k, gh, wf) {
  n := mem[ge]
  m := mem[ge + 1]
  t := tris(o, nb, mt, n, k, gh + 2, wf)
  j := old(ge + 2, m, mt, gh + 2, t)
  mem[gh] := c
  mem[gh + 1] := j
  return t
}

/-- The spec of `gsBuild`. It returns the number of triples. -/
def gsBuildSpec (w : ℕ) : Spec GsBuildArg where
  pre := fun x args => ⨆ (ge : ℕ) (o : ℕ) (nb : ℕ) (mt : ℕ) (gh : ℕ) (wf : ℕ),
    ⌜args = [ge, o, nb, mt, x.vl.length, x.k, gh, wf] ∧ x.G.IsValid ∧
      (∀ e ∈ x.G.edges, e.1 ∈ x.vl ∨ e.2 ∈ x.vl) ∧ (gsTri x.G x.vl x.k).length ≤ x.L ∧
      x.L + x.L + (x.G.m + x.G.m) ≤ x.R ∧ x.L + x.G.m < 2 ^ w ∧ x.vl.length < 2 ^ w ∧
      4 * x.k + 4 < 2 ^ w ∧ ge + 2 < 2 ^ w ∧ gh + 2 < 2 ^ w⌝ *
    Assn.list ge x.G.encode * Assn.adj o nb x.G.n (incNbrList x.G) *
      Assn.list mt (mmIdx x.G.n x.vl) * Assn.list gh (List.replicate (x.R + 2) 0) *
      Assn.list wf (List.replicate x.L 0)
  post := fun x args r => ⨆ (ge : ℕ) (o : ℕ) (nb : ℕ) (mt : ℕ) (gh : ℕ) (wf : ℕ),
    ⌜args = [ge, o, nb, mt, x.vl.length, x.k, gh, wf] ∧ r = (gsTri x.G x.vl x.k).length⌝ *
    Assn.list ge x.G.encode * Assn.adj o nb x.G.n (incNbrList x.G) *
      Assn.list mt (mmIdx x.G.n x.vl) *
      Assn.list gh ((gsGraph x.G x.vl x.k).encode ++ List.replicate
        (x.R - 2 * (gsTri x.G x.vl x.k).length - 2 * (gsOld x.G x.vl).length) 0) *
      Assn.list wf ((gsTri x.G x.vl x.k).map Prod.snd ++
        List.replicate (x.L - (gsTri x.G x.vl x.k).length) 0)

/-- The cost of `gsBuild`. -/
def gsBuildCost (G : Graph) (vl : List ℕ) (k : ℕ) : ℕ := gsTrisCost G vl k + 110 * G.m + 70

set_option maxHeartbeats 4000000 in
theorem gsBuild_meets {w : ℕ} {p : Program} {f tris old : ℕ}
    (hp : p.procs[f]? = some (gsBuild tris old))
    (htris : Meets w p tris ((gsTrisSpec w).withCost fun x _ => gsTrisCost x.G x.vl x.k))
    (hold : Meets w p old ((gsOldSpec w).withCost fun x _ => 110 * x.G.m + 20)) :
    Meets w p f ((gsBuildSpec w).withCost fun x _ => gsBuildCost x.G x.vl x.k) := by
  sep_enter x with hG hcov hL hR hLw hvw hkw hge hgh
  have hle := length_gsOldP_le x.G x.vl x.G.m
  rw [gsOldP_m] at hle
  sep_apply list_encode_two ge x.G
  sep_apply (show Assn.list gh (List.replicate (x.R + 2) 0) =
      (gh ↦ 0) * (gh + 1 ↦ 0) * Assn.list (gh + 2) (List.replicate x.R 0) by
    rw [show x.R + 2 = x.R + 1 + 1 from rfl, List.replicate_succ, List.replicate_succ,
      Assn.list_cons, Assn.list_cons, mul_assoc])
  sep_step
  subst n
  sep_step
  subst m
  sep_step from (⟨x.G, x.vl, x.k, x.L, x.R⟩ : GsTrisArg)
  all_goals try wr_omega
  sep_step from (⟨x.G, x.vl, (gsTri x.G x.vl x.k).map Prod.fst,
    x.R - 2 * (gsTri x.G x.vl x.k).length⟩ : GsOldArg)
  all_goals try (simp only [List.length_map]; wr_omega)
  sep_step
  sep_step
  sep_step
  subst j
  simp only [gs_encode_list, list_encode_two]
  sep_run
  all_goals try sep_entail
  all_goals first | rfl | (simp [gsBuildCost]; wr_omega) | skip

end MinorDecomp
