module

public import MinorDecomp.Lean.BodlMatchGreedy
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 5.8: the triples of one free vertex

For a free vertex `w` of degree at most `4k`, the graph `G★` gets one edge for each ordered pair
`(a, b)` of neighbours of `w`, between the numbers `idx a` and `idx b`, and the array `wf` records
`w` for this edge. `gsCol` writes the pairs `(a, ·)` for one number `a`, and `gsRow` calls it for
each neighbour of `w`. The edges are written as cells after those already written (`Tr`), so the
two procedures take `O(deg(w)²)` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-- The triples `((a, idx b), w)` for the entries `b` of `l`. -/
def gsColL (vl l : List ℕ) (a w : ℕ) : List ((ℕ × ℕ) × ℕ) := l.map fun b => ((a, vl.idxOf b), w)

/-- The triples of `w` with neighbour list `l`: `((idx a, idx b), w)` for all entries `a, b`. -/
def gsRowL (vl l : List ℕ) (w : ℕ) : List ((ℕ × ℕ) × ℕ) :=
  l.flatMap fun a => gsColL vl l (vl.idxOf a) w

lemma length_gsColL (vl l : List ℕ) (a w : ℕ) : (gsColL vl l a w).length = l.length := by
  simp [gsColL]

lemma gsTriW_eq {G : Graph} {vl : List ℕ} {k w : ℕ} (hlow : gsLow G vl k w) :
    gsTriW G vl k w = gsRowL vl (incNbrList G w) w := by
  simp [gsTriW, hlow, gsPairs, gsRowL, gsColL, List.map_flatMap, Function.comp_def]

lemma gsColL_take_succ (vl l : List ℕ) (a w : ℕ) {r : ℕ} (hr : r < l.length) :
    gsColL vl (l.take (r + 1)) a w = gsColL vl (l.take r) a w ++ [((a, vl.idxOf (l.getD r 0)), w)] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some, gsColL, List.map_append,
    List.getD_eq_getElem _ _ hr]
  rfl

/-- Writing the pair `(a, b)` after the cells of `P`. -/
lemma gs_cells_write (P : List (ℕ × ℕ)) (a b : ℕ) {R j : ℕ} (hj : P.length = j) (hR : 2 ≤ R) :
    ((edgeCells P ++ List.replicate R 0).set (j + j) a).set (j + j + 1) b =
      edgeCells (P ++ [(a, b)]) ++ List.replicate (R - 2) 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, R = r + 2 := ⟨R - 2, by wr_omega⟩
  subst hj
  have hl : (edgeCells P).length = P.length + P.length := length_edgeCells P
  rw [List.set_append_right _ _ (by wr_omega), List.set_append_right _ _ (by wr_omega)]
  rw [show P.length + P.length - (edgeCells P).length = 0 by wr_omega,
    show P.length + P.length + 1 - (edgeCells P).length = 1 by wr_omega]
  simp [List.replicate_succ, edgeCells, List.flatMap_append]

/-- Writing `w` after `Q`. -/
lemma gs_wf_write (Q : List ℕ) (w : ℕ) {R j : ℕ} (hj : Q.length = j) (hR : 1 ≤ R) :
    (Q ++ List.replicate R 0).set j w = (Q ++ [w]) ++ List.replicate (R - 1) 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, R = r + 1 := ⟨R - 1, by wr_omega⟩
  subst hj
  rw [List.set_append_right _ _ le_rfl, Nat.sub_self]
  simp [List.replicate_succ]

/-- The argument of `gsCol` and `gsRow`: the adjacency lists `F` of `n` vertices, the matched
vertices `vl`, the triples `Tr` already written, the free vertex `w`, the number `a`, and the
free room `R` (cells) and `R'` (entries of `wf`). -/
structure GsColArg where
  n : ℕ
  F : ℕ → List ℕ
  vl : List ℕ
  Tr : List ((ℕ × ℕ) × ℕ)
  w : ℕ
  a : ℕ
  R : ℕ
  R' : ℕ

/-- Write the triples `((a, idx b), w)` for the neighbours `b` of `w`. -/
wram_def gsCol (o, nb, mt, w, a, gs, wf, j) {
  lo := mem[o + w]
  hi := mem[o + w + 1]
  for i in lo .. hi {
    v := mem[nb + i]
    b := mem[mt + v] - 1
    mem[gs + j + j] := a
    mem[gs + j + j + 1] := b
    mem[wf + j] := w
    j := j + 1
    v := 0
    b := 0
  }
  return j
}

/-- The spec of `gsCol`. -/
def gsColSpec (w : ℕ) : Spec GsColArg where
  pre := fun x args => ⨆ (o : ℕ) (nb : ℕ) (mt : ℕ) (gs : ℕ) (wf : ℕ),
    ⌜args = [o, nb, mt, x.w, x.a, gs, wf, x.Tr.length] ∧ x.w < x.n ∧
      (∀ b ∈ x.F x.w, b ∈ x.vl ∧ b < x.n) ∧ (x.F x.w).length + (x.F x.w).length ≤ x.R ∧
      (x.F x.w).length ≤ x.R' ∧ x.Tr.length + x.R' < 2 ^ w ∧ x.a < 2 ^ w⌝ *
    Assn.adj o nb x.n x.F * Assn.list mt (mmIdx x.n x.vl) *
      Assn.list gs (edgeCells (x.Tr.map Prod.fst) ++ List.replicate x.R 0) *
      Assn.list wf (x.Tr.map Prod.snd ++ List.replicate x.R' 0)
  post := fun x args r => ⨆ (o : ℕ) (nb : ℕ) (mt : ℕ) (gs : ℕ) (wf : ℕ),
    ⌜args = [o, nb, mt, x.w, x.a, gs, wf, x.Tr.length] ∧
      r = (x.Tr ++ gsColL x.vl (x.F x.w) x.a x.w).length⌝ *
    Assn.adj o nb x.n x.F * Assn.list mt (mmIdx x.n x.vl) *
      Assn.list gs (edgeCells ((x.Tr ++ gsColL x.vl (x.F x.w) x.a x.w).map Prod.fst) ++
        List.replicate (x.R - ((x.F x.w).length + (x.F x.w).length)) 0) *
      Assn.list wf ((x.Tr ++ gsColL x.vl (x.F x.w) x.a x.w).map Prod.snd ++
        List.replicate (x.R' - (x.F x.w).length) 0)

set_option maxHeartbeats 2000000 in
theorem gsCol_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some gsCol) :
    Meets w p f ((gsColSpec w).withCost fun x _ => 70 * (x.F x.w).length + 30) := by
  sep_enter x with hwn hF hR hR' hTw haw
  sep_apply (adj_eq o nb x.n x.F).symm
  have hlo := length_offsets x.n x.F
  have hO0 : (offsets x.n x.F)[x.w]'(by wr_omega) = start x.F x.w := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD x.F (by wr_omega)]
  have hO1 : (offsets x.n x.F)[x.w + 1]'(by wr_omega) = start x.F x.w + (x.F x.w).length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD x.F (by wr_omega), start_succ]
  sep_step
  sep_step
  rw [hO0] at hlo_1; rw [hO1] at hhi
  subst hlo_1 hhi
  have hlt := length_targets x.n x.F
  have hsu := start_succ x.F x.w
  have hsn := start_mono x.F (show x.w + 1 ≤ x.n by wr_omega)
  wr_set s := start x.F x.w
  wr_set l := x.F x.w
  sep_for fun i => ⟨[o, nb, mt, x.w, x.a, gs, wf,
      (x.Tr ++ gsColL x.vl (l.take (i - s)) x.a x.w).length, s, s + l.length, i, 0, 0], s ≤ i,
    50 * (s + l.length - i) + 5,
    [Assn.list o (offsets x.n x.F), Assn.list nb (targets x.n x.F), Assn.list mt (mmIdx x.n x.vl),
      Assn.list gs (edgeCells ((x.Tr ++ gsColL x.vl (l.take (i - s)) x.a x.w).map Prod.fst) ++
        List.replicate (x.R - 2 * (i - s)) 0),
      Assn.list wf ((x.Tr ++ gsColL x.vl (l.take (i - s)) x.a x.w).map Prod.snd ++
        List.replicate (x.R' - (i - s)) 0)]⟩
  · obtain ⟨r, rfl⟩ : ∃ r, i = s + r := ⟨i - s, by wr_omega⟩
    have hr : r < l.length := by wr_omega
    rw [Nat.add_sub_cancel_left, show s + r + 1 - s = r + 1 by wr_omega,
      gsColL_take_succ _ _ _ _ hr]
    have hT : (targets x.n x.F)[s + r]'(by wr_omega) = l.getD r 0 := by
      rw [← List.getD_eq_getElem _ 0, targets_getD hwn hr]
    have hvmem : l.getD r 0 ∈ l := by
      rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
    obtain ⟨hvl, hvn⟩ := hF _ hvmem
    have hmt : (mmIdx x.n x.vl)[l.getD r 0]'(by rw [length_mmIdx]; exact hvn) =
        x.vl.idxOf (l.getD r 0) + 1 := by
      rw [mmIdx_getElem, ite_eq_left hvl]
    have hml := length_mmIdx x.n x.vl
    have hlen : (x.Tr ++ gsColL x.vl (l.take r) x.a x.w).length = x.Tr.length + r := by
      simp [length_gsColL]; wr_omega
    have hgl : (edgeCells ((x.Tr ++ gsColL x.vl (l.take r) x.a x.w).map Prod.fst) ++
        List.replicate (x.R - 2 * r) 0).length =
        (x.Tr ++ gsColL x.vl (l.take r) x.a x.w).length +
          (x.Tr ++ gsColL x.vl (l.take r) x.a x.w).length + (x.R - 2 * r) := by
      simp only [List.length_append, length_edgeCells, List.length_map, List.length_replicate]
    have hwl : ((x.Tr ++ gsColL x.vl (l.take r) x.a x.w).map Prod.snd ++
        List.replicate (x.R' - r) 0).length =
        (x.Tr ++ gsColL x.vl (l.take r) x.a x.w).length + (x.R' - r) := by
      simp only [List.length_append, List.length_map, List.length_replicate]
    sep_step
    rw [hT] at hv
    subst v
    sep_step
    rw [hmt, Nat.add_sub_cancel] at hb
    subst b
    rw [← List.append_assoc, List.map_append (l₂ := [((x.a, x.vl.idxOf (l.getD r 0)), x.w)]),
      List.map_append (l₂ := [((x.a, x.vl.idxOf (l.getD r 0)), x.w)]), List.map_singleton,
      List.map_singleton, show x.R - 2 * (r + 1) = x.R - 2 * r - 2 by wr_omega,
      show x.R' - (r + 1) = x.R' - r - 1 by wr_omega]
    sep_step
    sep_step
    rw [gs_cells_write _ _ _ (by rw [List.length_map]) (by wr_omega)]
    sep_step
    rw [gs_wf_write _ _ (by rw [List.length_map]) (by wr_omega)]
    sep_run
    all_goals first
      | (simp [length_gsColL]; wr_omega)
      | skip
  · rw [show s + l.length - s = l.length by wr_omega, List.take_length,
      show 2 * l.length = l.length + l.length by wr_omega]
    sep_run
    rw [← adj_eq]
    sep_entail
  all_goals first | wr_omega | (simp [gsColL]) | skip

/-- The triples of the first `r` neighbours of `w`. -/
def gsRowP (vl l : List ℕ) (w r : ℕ) : List ((ℕ × ℕ) × ℕ) :=
  (l.take r).flatMap fun a => gsColL vl l (vl.idxOf a) w

lemma gsRowP_succ (vl l : List ℕ) (w : ℕ) {r : ℕ} (hr : r < l.length) :
    gsRowP vl l w (r + 1) = gsRowP vl l w r ++ gsColL vl l (vl.idxOf (l.getD r 0)) w := by
  rw [gsRowP, List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some,
    List.flatMap_append, List.getD_eq_getElem _ _ hr]
  simp [gsRowP]

lemma length_gsRowP (vl l : List ℕ) (w : ℕ) {r : ℕ} (hr : r ≤ l.length) :
    (gsRowP vl l w r).length = r * l.length := by
  induction r with
  | zero => simp [gsRowP]
  | succ r ih =>
    rw [gsRowP_succ _ _ _ (by wr_omega), List.length_append, ih (by wr_omega), length_gsColL,
      Nat.add_one_mul]

lemma gsRowP_length (vl l : List ℕ) (w : ℕ) : gsRowP vl l w l.length = gsRowL vl l w := by
  rw [gsRowP, List.take_length]; rfl

/-- The argument of `gsRow`. -/
structure GsRowArg where
  n : ℕ
  F : ℕ → List ℕ
  vl : List ℕ
  Tr : List ((ℕ × ℕ) × ℕ)
  w : ℕ
  R : ℕ
  R' : ℕ

/-- Write the triples of the free vertex `w`: `gsCol` for each neighbour `a` of `w`. -/
wram_def gsRow (col : ℕ) (o, nb, mt, w, gs, wf, j) {
  lo := mem[o + w]
  hi := mem[o + w + 1]
  for i in lo .. hi {
    v := mem[nb + i]
    a := mem[mt + v] - 1
    j := col(o, nb, mt, w, a, gs, wf, j)
    v := 0
    a := 0
  }
  return j
}

/-- The spec of `gsRow`. -/
def gsRowSpec (w : ℕ) : Spec GsRowArg where
  pre := fun x args => ⨆ (o : ℕ) (nb : ℕ) (mt : ℕ) (gs : ℕ) (wf : ℕ),
    ⌜args = [o, nb, mt, x.w, gs, wf, x.Tr.length] ∧ x.w < x.n ∧
      (∀ b ∈ x.F x.w, b ∈ x.vl ∧ b < x.n) ∧
      (x.F x.w).length * (x.F x.w).length + (x.F x.w).length * (x.F x.w).length ≤ x.R ∧
      (x.F x.w).length * (x.F x.w).length ≤ x.R' ∧ x.Tr.length + x.R' < 2 ^ w ∧
      x.vl.length < 2 ^ w⌝ *
    Assn.adj o nb x.n x.F * Assn.list mt (mmIdx x.n x.vl) *
      Assn.list gs (edgeCells (x.Tr.map Prod.fst) ++ List.replicate x.R 0) *
      Assn.list wf (x.Tr.map Prod.snd ++ List.replicate x.R' 0)
  post := fun x args r => ⨆ (o : ℕ) (nb : ℕ) (mt : ℕ) (gs : ℕ) (wf : ℕ),
    ⌜args = [o, nb, mt, x.w, gs, wf, x.Tr.length] ∧
      r = (x.Tr ++ gsRowL x.vl (x.F x.w) x.w).length⌝ *
    Assn.adj o nb x.n x.F * Assn.list mt (mmIdx x.n x.vl) *
      Assn.list gs (edgeCells ((x.Tr ++ gsRowL x.vl (x.F x.w) x.w).map Prod.fst) ++
        List.replicate (x.R - ((x.F x.w).length * (x.F x.w).length +
          (x.F x.w).length * (x.F x.w).length)) 0) *
      Assn.list wf ((x.Tr ++ gsRowL x.vl (x.F x.w) x.w).map Prod.snd ++
        List.replicate (x.R' - (x.F x.w).length * (x.F x.w).length) 0)

/-- The cost of `gsRow` for a vertex of degree `d`. -/
def gsRowCost (d : ℕ) : ℕ := d * (70 * d + 80) + 40

set_option maxHeartbeats 4000000 in
theorem gsRow_meets {w : ℕ} {p : Program} {f col : ℕ} (hp : p.procs[f]? = some (gsRow col))
    (hcol : Meets w p col ((gsColSpec w).withCost fun x _ => 70 * (x.F x.w).length + 30)) :
    Meets w p f ((gsRowSpec w).withCost fun x _ => gsRowCost (x.F x.w).length) := by
  sep_enter x with hwn hF hR hR' hTw hvw
  sep_apply (adj_eq o nb x.n x.F).symm
  have hlo := length_offsets x.n x.F
  have hO0 : (offsets x.n x.F)[x.w]'(by wr_omega) = start x.F x.w := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD x.F (by wr_omega)]
  have hO1 : (offsets x.n x.F)[x.w + 1]'(by wr_omega) = start x.F x.w + (x.F x.w).length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD x.F (by wr_omega), start_succ]
  sep_step
  sep_step
  rw [hO0] at hlo_1; rw [hO1] at hhi
  subst hlo_1 hhi
  have hlt := length_targets x.n x.F
  have hsu := start_succ x.F x.w
  have hsn := start_mono x.F (show x.w + 1 ≤ x.n by wr_omega)
  have hml := length_mmIdx x.n x.vl
  wr_set s := start x.F x.w
  wr_set l := x.F x.w with hl
  sep_for fun i => ⟨[o, nb, mt, x.w, gs, wf, (x.Tr ++ gsRowP x.vl l x.w (i - s)).length, s,
      s + l.length, i, 0, 0], s ≤ i,
    (70 * l.length + 60) * (s + l.length - i) + 5,
    [Assn.list o (offsets x.n x.F), Assn.list nb (targets x.n x.F), Assn.list mt (mmIdx x.n x.vl),
      Assn.list gs (edgeCells ((x.Tr ++ gsRowP x.vl l x.w (i - s)).map Prod.fst) ++
        List.replicate (x.R - 2 * ((i - s) * l.length)) 0),
      Assn.list wf ((x.Tr ++ gsRowP x.vl l x.w (i - s)).map Prod.snd ++
        List.replicate (x.R' - (i - s) * l.length) 0)]⟩
  · obtain ⟨r, rfl⟩ : ∃ r, i = s + r := ⟨i - s, by wr_omega⟩
    have hr : r < l.length := by wr_omega
    rw [Nat.add_sub_cancel_left, show s + r + 1 - s = r + 1 by wr_omega,
      gsRowP_succ _ _ _ hr, ← List.append_assoc]
    have hT : (targets x.n x.F)[s + r]'(by wr_omega) = l.getD r 0 := by
      rw [← List.getD_eq_getElem _ 0, targets_getD hwn hr]
    have hvmem : l.getD r 0 ∈ l := by
      rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
    obtain ⟨hvl, hvn⟩ := hF _ hvmem
    have hmt : (mmIdx x.n x.vl)[l.getD r 0]'(by rw [length_mmIdx]; exact hvn) =
        x.vl.idxOf (l.getD r 0) + 1 := by
      rw [mmIdx_getElem, ite_eq_left hvl]
    have hia : x.vl.idxOf (l.getD r 0) < x.vl.length := List.idxOf_lt_length_iff.mpr hvl
    have hP := length_gsRowP x.vl l x.w (r := r) (by wr_omega)
    have hr1 : (r + 1) * l.length = r * l.length + l.length := Nat.add_one_mul _ _
    have hrl : (r + 1) * l.length ≤ l.length * l.length := Nat.mul_le_mul_right _ hr
    rw [Nat.add_one_mul] at hrl
    sep_step
    rw [hT] at hv
    subst v
    sep_step
    rw [hmt, Nat.add_sub_cancel] at ha
    subst a
    sep_apply adj_eq o nb x.n x.F
    sep_step from (⟨x.n, x.F, x.vl, x.Tr ++ gsRowP x.vl l x.w r, x.w,
      x.vl.idxOf (l.getD r 0), x.R - 2 * (r * l.length), x.R' - r * l.length⟩ : GsColArg)
    all_goals try (simp only [← hl, List.length_append, hP]; wr_omega)
    sep_apply (adj_eq o nb x.n x.F).symm
    rw [← hl]
    rw [show x.R - 2 * (r * l.length) - (l.length + l.length) =
      x.R - 2 * ((r + 1) * l.length) by wr_omega,
      show x.R' - r * l.length - l.length = x.R' - (r + 1) * l.length by wr_omega]
    sep_run
  · rw [show s + l.length - s = l.length by wr_omega, gsRowP_length,
      show 2 * (l.length * l.length) = l.length * l.length + l.length * l.length by wr_omega]
    sep_run
    rw [← adj_eq]
    sep_entail
  all_goals first | wr_omega | (simp [gsRowP]) | skip
  · simp only [gsRowCost]
    push_cast
    ring_nf
    wr_omega

end MinorDecomp
