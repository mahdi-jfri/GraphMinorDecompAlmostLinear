module

public import MinorDecomp.Lean.CombineAlgoMain
public import MinorDecomp.Lean.MainLemmaSpecs
import MinorDecomp.Wram.FastArithHook

/-!
# One record of Main Lemma 4.8 in the form of `combineMain`

The stage spec of Main Lemma 4.8 (`ml48Spec`) gives, for each internal node `t`, a record
`TorsoLean`: the map `vMap` of the vertices of the torso, the bags of a tree decomposition `D` as
`encLists D.bags` and its tree edges as `encPairs D.treeEdges`. The program `combineMain` reads
another form, `TorsoTDData`: a descriptor of nine words, the bags and the
tree in the form of offsets and targets (`Assn.adj`), and the tree edges as `edgeCells`.

This file writes the second form from the first, for one record (`ml48One`), in time linear in
the size of the record. The record itself is not changed: the program copies what it needs.
The steps are:

* copy `vMap`, and the cells of the tree edges;
* write the cells of the edges in both directions, and build the lists of neighbours of the
  tree from them (`adjBuild`), so that each node lists each neighbour once;
* write the offsets of the bags and the bags one after the other (`ml48Bags`);
* write the descriptor.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## The tree edges in both directions -/

/-- Write the cells of the `m` edges at `src` with their ends swapped, at `dst`. -/
wram_def ml48Swap (src, m, dst) {
  for j in 0 .. m {
    a := mem[src + 2 * j]
    b := mem[(src + 2 * j) + 1]
    mem[dst + 2 * j] := b
    mem[(dst + 2 * j) + 1] := a
  }
  return 0
}

/-- `ml48Swap` writes `edgeCells (E.map Prod.swap)` over `2 |E|` words at `dst`. -/
def ml48SwapSpec (w : ℕ) : Spec (List (ℕ × ℕ) × List ℕ) where
  pre := fun (E, ys) args => ⨆ (s : ℕ) (d : ℕ),
    ⌜args = [s, E.length, d] ∧ ys.length = 2 * E.length ∧ s + 2 * E.length < 2 ^ w ∧
      d + 2 * E.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list s (edgeCells E) * Assn.list d ys
  post := fun (E, _) args r => ⨆ (s : ℕ) (d : ℕ), ⌜args = [s, E.length, d] ∧ r = 0⌝ *
    Assn.list s (edgeCells E) * Assn.list d (edgeCells (E.map Prod.swap))

lemma ml48_edgeCells_swap_length (E : List (ℕ × ℕ)) :
    (edgeCells (E.map Prod.swap)).length = 2 * E.length := by
  rw [length_edgeCells, List.length_map]; ring

lemma ml48_swap_fst {E : List (ℕ × ℕ)} {j : ℕ} (hj : j < E.length) :
    (edgeCells (E.map Prod.swap))[2 * j]'(by rw [ml48_edgeCells_swap_length]; wr_omega) =
      (edgeCells E)[2 * j + 1]'(by rw [length_edgeCells]; wr_omega) := by
  simp only [two_mul]
  rw [edgeCells_getElem_fst (by simpa using hj), edgeCells_getElem_snd hj]
  simp [List.getElem?_eq_getElem hj]

lemma ml48_swap_snd {E : List (ℕ × ℕ)} {j : ℕ} (hj : j < E.length) :
    (edgeCells (E.map Prod.swap))[2 * j + 1]'(by rw [ml48_edgeCells_swap_length]; wr_omega) =
      (edgeCells E)[2 * j]'(by rw [length_edgeCells]; wr_omega) := by
  simp only [two_mul]
  rw [edgeCells_getElem_snd (by simpa using hj), edgeCells_getElem_fst hj]
  simp [List.getElem?_eq_getElem hj]

theorem ml48Swap_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some ml48Swap) :
    Meets w p f ((ml48SwapSpec w).withCost fun x _ => 50 * x.1.length + 20) := by
  sep_enter ⟨E, ys⟩ with hys hs hd hw
  have hlE : (edgeCells E).length = 2 * E.length := by rw [length_edgeCells]; ring
  have hlS := ml48_edgeCells_swap_length E
  sep_for (fun j (t : ℕ × ℕ) => ⟨[s, E.length, d, j, t.1, t.2], j ≤ E.length,
    40 * (E.length - j) + 5,
    [Assn.list s (edgeCells E),
      Assn.list d ((edgeCells (E.map Prod.swap)).take (2 * j) ++ ys.drop (2 * j))]⟩) with
    ⟨ta, tb⟩
  · sep_run
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring,
      set_take_append_drop (by wr_omega) (by wr_omega) ((ml48_swap_fst hhi).trans hb.symm),
      set_take_append_drop (by wr_omega) (by wr_omega) ((ml48_swap_snd hhi).trans ha.symm)]
  · sep_run
    rw [List.take_of_length_le (by wr_omega), List.drop_eq_nil_of_le (by wr_omega), List.append_nil]

/-! ## The bags as offsets and targets -/

section Bags

variable (D : TreeDecomp)

lemma ml48_cliqBags_eq {i : ℕ} (hi : i < D.bags.length) : cliqBags D i = D.bags[i] := by
  unfold cliqBags; rw [List.getD_eq_getElem _ _ hi]

/-- The words of the first `i` bags in `encLists`: `i` lengths and the bags. -/
lemma ml48_take_flatMap_length {i : ℕ} (hi : i ≤ D.bags.length) :
    ((D.bags.take i).flatMap encList).length = i + start (cliqBags D) i := by
  induction i with
  | zero => simp [start_zero]
  | succ i ih =>
    rw [List.take_add_one, List.getElem?_eq_getElem (by wr_omega), Option.toList_some,
      List.flatMap_append, List.length_append, ih (by wr_omega), start_succ,
      ml48_cliqBags_eq D (by wr_omega)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, encList, List.length_cons]
    ring

/-- `encLists D.bags` cut at bag `i`. -/
lemma ml48_enc_split {i : ℕ} (hi : i < D.bags.length) :
    encLists D.bags = (D.bags.length :: (D.bags.take i).flatMap encList) ++
      (D.bags[i].length :: (D.bags[i] ++ (D.bags.drop (i + 1)).flatMap encList)) := by
  unfold encLists
  rw [List.cons_append]
  congr 1
  have e : D.bags = D.bags.take i ++ D.bags[i] :: D.bags.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  conv_lhs => rw [e]
  rw [List.flatMap_append, List.flatMap_cons]
  simp only [encList, List.cons_append]

lemma ml48_enc_prefix_length {i : ℕ} (hi : i < D.bags.length) :
    (D.bags.length :: (D.bags.take i).flatMap encList).length = 1 + i + start (cliqBags D) i := by
  rw [List.length_cons, ml48_take_flatMap_length D hi.le]; ring

lemma ml48_enc_len {i : ℕ} (hi : i < D.bags.length) (hq : 1 + i + start (cliqBags D) i <
    (encLists D.bags).length) :
    (encLists D.bags)[1 + i + start (cliqBags D) i]'hq = D.bags[i].length := by
  have hl := ml48_enc_prefix_length D hi
  simp only [ml48_enc_split D hi]
  rw [List.getElem_append_right (by rw [hl])]
  simp [hl]

lemma ml48_enc_slice {i : ℕ} (hi : i < D.bags.length) :
    ((encLists D.bags).drop (1 + i + start (cliqBags D) i + 1)).take D.bags[i].length =
      D.bags[i] := by
  have hl := ml48_enc_prefix_length D hi
  rw [ml48_enc_split D hi, show 1 + i + start (cliqBags D) i + 1 =
    (D.bags.length :: (D.bags.take i).flatMap encList).length + 1 by rw [hl],
    List.drop_length_add_append]
  simp

lemma ml48_enc_length :
    (encLists D.bags).length = 1 + D.bags.length + start (cliqBags D) D.bags.length := by
  have := ml48_take_flatMap_length D (le_refl _)
  rw [List.take_of_length_le (le_refl _)] at this
  rw [encLists, List.length_cons, this]; ring

end Bags

/-- The targets up to node `j` are the first `start G j` targets up to node `n`. -/
lemma ml48_targets_take (G : ℕ → List ℕ) {j n : ℕ} (h : j ≤ n) :
    (targets n G).take (start G j) = targets j G := by
  induction n with
  | zero =>
    have : j = 0 := by wr_omega
    subst this; simp [targets, start_zero]
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le h) with h' | h'
    · have hj : j ≤ n := by wr_omega
      rw [targets_succ, List.take_append_of_le_length
        (by rw [length_targets]; exact start_mono G hj), ih hj]
    · subst h'
      rw [List.take_of_length_le (by rw [length_targets])]

lemma ml48_drop_add {T R : List ℕ} {a : ℕ} (h : T.length = a) (b : ℕ) :
    (T ++ R).drop (a + b) = R.drop b := by
  subst h; exact List.drop_length_add_append b

/-- One bag more in the targets: the step of the loop of `ml48Bags`. -/
lemma ml48_targets_step (G : ℕ → List ℕ) {i K : ℕ} (hi : i < K) (ds : List ℕ) :
    ((targets K G).take (start G i) ++ ds.drop (start G i)).take (start G i) ++
      (G i ++ ((targets K G).take (start G i) ++ ds.drop (start G i)).drop
        (start G i + (G i).length)) =
    (targets K G).take (start G (i + 1)) ++ ds.drop (start G (i + 1)) := by
  have hm := start_mono G hi.le
  have hlt : ((targets K G).take (start G i)).length = start G i := by
    rw [List.length_take, length_targets]; wr_omega
  rw [List.take_left' hlt, ml48_drop_add hlt, List.drop_drop, ml48_targets_take G hi,
    ml48_targets_take G hi.le, targets_succ, start_succ, List.append_assoc]

lemma ml48_offsets_getElem (G : ℕ → List ℕ) {n i : ℕ} (hi : i ≤ n) :
    (offsets n G)[i]'(by rw [length_offsets]; wr_omega) = start G i := by
  simp [offsets]

/-- Write the bags of `encLists bags` at `bP` as offsets at `bo` and targets at `bb`. -/
wram_def ml48Bags (sliceP : ℕ) (bP, K, bo, bb) {
  q := 1
  acc := 0
  for i in 0 .. K {
    mem[bo + i] := acc
    len := mem[bP + q]
    z := sliceP(bP, q + 1, bb, acc, len)
    acc := acc + len
    q := (q + len) + 1
  }
  mem[bo + K] := acc
  return acc
}

/-- `ml48Bags`: from `encLists D.bags`, the offsets and the targets of the bags. -/
def ml48BagsSpec (w : ℕ) : Spec (TreeDecomp × List ℕ × List ℕ) where
  pre := fun (D, os, ds) args => ⨆ (b : ℕ) (o : ℕ) (d : ℕ),
    ⌜args = [b, D.bags.length, o, d] ∧ os.length = D.bags.length + 1 ∧
      ds.length = start (cliqBags D) D.bags.length ∧ 1 < 2 ^ w ∧
      b + (encLists D.bags).length < 2 ^ w ∧ o + D.bags.length + 1 < 2 ^ w ∧
      d + ds.length < 2 ^ w⌝ *
    Assn.list b (encLists D.bags) * Assn.list o os * Assn.list d ds
  post := fun (D, _, _) args r => ⨆ (b : ℕ) (o : ℕ) (d : ℕ),
    ⌜args = [b, D.bags.length, o, d] ∧ r = start (cliqBags D) D.bags.length⌝ *
    Assn.list b (encLists D.bags) * Assn.adj o d D.bags.length (cliqBags D)

theorem ml48Bags_meets {w : ℕ} {p : Program} {f sliceP : ℕ}
    (hp : p.procs[f]? = some (ml48Bags sliceP))
    (hsl : Meets w p sliceP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15)) :
    Meets w p f ((ml48BagsSpec w).withCost fun x _ =>
      70 * x.1.bags.length + 30 * start (cliqBags x.1) x.1.bags.length + 40) := by
  sep_enter ⟨D, os, ds⟩ with hos hds hw hb ho hd
  have hel := ml48_enc_length D
  sep_step
  sep_step
  sep_for (fun i (t : ℕ × ℕ) => ⟨[b, D.bags.length, o, d, 1 + i + start (cliqBags D) i,
      start (cliqBags D) i, i, t.1, t.2], i ≤ D.bags.length,
    60 * (D.bags.length - i) + 30 * (start (cliqBags D) D.bags.length - start (cliqBags D) i) + 10,
    [Assn.list b (encLists D.bags),
      Assn.list o ((offsets D.bags.length (cliqBags D)).take i ++ os.drop i),
      Assn.list d ((targets D.bags.length (cliqBags D)).take (start (cliqBags D) i) ++
        ds.drop (start (cliqBags D) i))]⟩) with
    ⟨tl, tz⟩
  · have hK : i < D.bags.length := hhi
    have hcl := ml48_cliqBags_eq D hK
    have hm := start_mono (cliqBags D) hK.le
    have hm1 := start_mono (cliqBags D) (show i + 1 ≤ D.bags.length by wr_omega)
    have hs1 := start_succ (cliqBags D) i
    have hlo : ((offsets D.bags.length (cliqBags D)).take i ++ os.drop i).length =
        D.bags.length + 1 := by
      simp only [List.length_append, List.length_take, List.length_drop, length_offsets, hos]
      wr_omega
    have hld : ((targets D.bags.length (cliqBags D)).take (start (cliqBags D) i) ++
        ds.drop (start (cliqBags D) i)).length = start (cliqBags D) D.bags.length := by
      simp only [List.length_append, List.length_take, List.length_drop, length_targets, hds]
      wr_omega
    have hEl := ml48_enc_len D hK (by wr_omega)
    have hSl := ml48_enc_slice D hK
    have hst := ml48_targets_step (cliqBags D) hK ds
    rw [hcl] at hs1 hst
    sep_step
    rw [set_take_append_drop (by rw [length_offsets]; wr_omega) (by rw [length_offsets]; wr_omega)
      (ml48_offsets_getElem _ hK.le)]
    sep_step
    rw [hEl] at hlen
    subst hlen
    sep_step
    rw [hSl, hst]
    sep_run
  · have hlo : ((offsets D.bags.length (cliqBags D)).take D.bags.length ++
        os.drop D.bags.length).length = D.bags.length + 1 := by
      simp only [List.length_append, List.length_take, List.length_drop, length_offsets, hos]
      wr_omega
    sep_step
    rw [set_take_append_drop (by rw [length_offsets]; wr_omega) (by rw [length_offsets]; wr_omega)
        (ml48_offsets_getElem _ le_rfl),
      List.take_of_length_le (l := offsets D.bags.length (cliqBags D))
        (by rw [length_offsets]),
      List.drop_eq_nil_of_le (as := os) (by wr_omega), List.append_nil,
      List.take_of_length_le (l := targets D.bags.length (cliqBags D))
        (by rw [length_targets]),
      List.drop_eq_nil_of_le (as := ds) (by wr_omega), List.append_nil]
    sep_run
    rw [← adj_eq]
    sep_entail

/-! ## One record -/

/-- The tree edges in both directions. -/
def ml48Sym (E : List (ℕ × ℕ)) : List (ℕ × ℕ) := E ++ E.map Prod.swap

lemma ml48_sym_length (E : List (ℕ × ℕ)) : (ml48Sym E).length = 2 * E.length := by
  simp [ml48Sym]; ring

/-- The cells of the edges in both directions, from the two halves. -/
lemma ml48_cells_merge (c : ℕ) (E : List (ℕ × ℕ)) :
    Assn.list c (edgeCells E) * Assn.list (c + 2 * E.length) (edgeCells (E.map Prod.swap)) =
      Assn.list c (edgeCells (ml48Sym E)) := by
  rw [ml48Sym, show edgeCells (E ++ E.map Prod.swap) = edgeCells E ++ edgeCells (E.map Prod.swap)
    by simp [edgeCells, List.flatMap_append], Assn.list_append, length_edgeCells, two_mul]

/-- The number of words that `ml48One` writes for the record `T`: the descriptor (`9`), `vMap`
(`n`), the cells of the tree edges in both directions (`4m`), the offsets of the bags (`K + 1`),
the words of the bags, and the lists of neighbours of the tree (`K + 1 + 2m`). -/
def ml48Area (T : TorsoLean) : ℕ :=
  9 + T.Pt.n + 4 * T.D.treeEdges.length + (T.D.bags.length + 1) +
    start (cliqBags T.D) T.D.bags.length + (T.D.bags.length + 1 + 2 * T.D.treeEdges.length)

/-- The second form of the record `T`, written at `h` by `ml48One`. Its tree edges are the first
half of the cells in both directions. -/
def ml48TD (T : TorsoLean) (h : ℕ) : TorsoTDData where
  layout :=
    { descP := h
      toP := h + 9 + T.Pt.n + 4 * T.D.treeEdges.length + T.D.bags.length + 1 +
        start (cliqBags T.D) T.D.bags.length
      tbP := h + 9 + T.Pt.n + 4 * T.D.treeEdges.length + T.D.bags.length + 1 +
        start (cliqBags T.D) T.D.bags.length + T.D.bags.length + 1
      boP := h + 9 + T.Pt.n + 4 * T.D.treeEdges.length
      bbP := h + 9 + T.Pt.n + 4 * T.D.treeEdges.length + T.D.bags.length + 1
      teP := h + 9 + T.Pt.n
      vMapP := h + 9 }
  Pt := T.Pt
  Dt := T.D
  Tadj := adjOf (ml48Sym T.D.treeEdges)
  vMap := T.vMap

/-- The words of a record, with the length of the tree edges apart from their cells. -/
lemma ml48_assn_eq (T : TorsoLean) :
    T.assn = Assn.list T.vP T.vMap * Assn.list T.bP (encLists T.D.bags) *
      (T.eP ↦ T.D.treeEdges.length) * Assn.list (T.eP + 1) (edgeCells T.D.treeEdges) := by
  simp only [TorsoLean.assn, encPairs, Assn.list, edgeCells, mul_assoc]

/-- The scratch area of `ml48One`, cut into its parts. -/
lemma ml48_one_split (h n m K bw r : ℕ) :
    Assn.tank h (9 + n + 4 * m + (K + 1) + bw + (K + 1 + 2 * m) + r) ≤
      Assn.list h (List.replicate 9 0) * Assn.list (h + 9) (List.replicate n 0) *
      Assn.list (h + 9 + n) (List.replicate (2 * m) 0) *
      Assn.list (h + 9 + n + 2 * m) (List.replicate (2 * m) 0) *
      Assn.list (h + 9 + n + 4 * m) (List.replicate (K + 1) 0) *
      Assn.list (h + 9 + n + 4 * m + (K + 1)) (List.replicate bw 0) *
      Assn.tank (h + 9 + n + 4 * m + (K + 1) + bw) (K + 1 + 2 * m + 0) *
      Assn.tank (h + 9 + n + 4 * m + (K + 1) + bw + (K + 1 + 2 * m)) r * Assn.gc := by
  rw [show 9 + n + 4 * m + (K + 1) + bw + (K + 1 + 2 * m) + r =
    (9 + n + 2 * m + 2 * m + (K + 1) + bw) + ((K + 1 + 2 * m + 0) + r) by ring]
  refine le_trans (Assn.tank_take h _ _) (le_of_eq ?_)
  rw [Assn.tank, Assn.free_add', Nat.cast_add, Assn.credits_add,
    show Assn.list h (List.replicate (9 + n + 2 * m + 2 * m + (K + 1) + bw) 0) =
      Assn.free h (9 + n + 2 * m + 2 * m + (K + 1) + bw) from rfl,
    Assn.free_add' h (9 + n + 2 * m + 2 * m + (K + 1)) bw,
    Assn.free_add' h (9 + n + 2 * m + 2 * m) (K + 1),
    Assn.free_add' h (9 + n + 2 * m) (2 * m), Assn.free_add' h (9 + n) (2 * m),
    Assn.free_add' h 9 n]
  simp only [Assn.tank, Assn.free, Nat.add_assoc, show 2 * m + 2 * m = 4 * m by ring,
    Nat.add_zero]
  ac_rfl

lemma ml48_set9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℕ) :
    (((((((((List.replicate 9 0).set 0 a0).set 1 a1).set 2 a2).set 3 a3).set 4 a4).set 5 a5).set
      6 a6).set 7 a7).set 8 a8 = [a0, a1, a2, a3, a4, a5, a6, a7, a8] := rfl

/-- **The second form of one record.** The record has `n` vertices, `vMap` at `vP`, the bags at
`bP` and the tree edges at `eP`; the program writes the second form at `h` and returns the end
of what it wrote. -/
wram_def ml48One (copyP swapP bagsP adjP : ℕ) (n, vP, bP, eP, h) {
  K := mem[bP]
  m := mem[eP]
  vM := h + 9
  z := copyP(vP, vM, n)
  c2 := vM + n
  z := copyP(eP + 1, c2, 2 * m)
  z := swapP(eP + 1, m, c2 + 2 * m)
  bo := c2 + 4 * m
  bb := (bo + K) + 1
  bw := bagsP(bP, K, bo, bb)
  tA := bb + bw
  z := adjP(c2, K, 2 * m, tA)
  mem[h] := n
  mem[h + 1] := K
  mem[h + 2] := tA
  mem[h + 3] := (tA + K) + 1
  mem[h + 4] := bo
  mem[h + 5] := bb
  mem[h + 6] := c2
  mem[h + 7] := m
  mem[h + 8] := vM
  return ((tA + K) + 1) + 2 * m
}

/-- `ml48One`: the record `T` is kept, and its second form `ml48TD T h` is written at `h`, from a
tank of `ml48Area T + r` words. The ends of the tree edges must be nodes of the tree. -/
def ml48OneSpec (w : ℕ) : Spec (TorsoLean × ℕ) where
  pre := fun (T, r) args => ⨆ (h : ℕ),
    ⌜args = [T.Pt.n, T.vP, T.bP, T.eP, h] ∧ T.vMap.length = T.Pt.n ∧
      (∀ e ∈ T.D.treeEdges, e.1 < T.D.bags.length ∧ e.2 < T.D.bags.length) ∧ T.AddrsOk w ∧
      1 < 2 ^ w ∧ h + ml48Area T + r < 2 ^ w⌝ *
    T.assn * Assn.tank h (ml48Area T + r)
  post := fun (T, r) args v => ⨆ (h : ℕ),
    ⌜args = [T.Pt.n, T.vP, T.bP, T.eP, h] ∧ v = h + ml48Area T⌝ *
    T.assn * torsoTDAssn (ml48TD T h) * Assn.tank (h + ml48Area T) r * Assn.gc

theorem ml48One_meets {w : ℕ} {p : Program} {f copyP swapP bagsP adjP : ℕ}
    (hp : p.procs[f]? = some (ml48One copyP swapP bagsP adjP))
    (hcp : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hsw : Meets w p swapP ((ml48SwapSpec w).withCost fun x _ => 50 * x.1.length + 20))
    (hbg : Meets w p bagsP ((ml48BagsSpec w).withCost fun x _ =>
      70 * x.1.bags.length + 30 * start (cliqBags x.1) x.1.bags.length + 40))
    (had' : 1 < 2 ^ w → Meets w p adjP ((adjBuildSpec w).withCost fun x _ =>
      adjBuildCost x.1 x.2.1.length)) :
    Meets w p f ((ml48OneSpec w).withCost fun x _ => 300 * ml48Area x.1) := by
  sep_enter ⟨T, r⟩ with hvl hE hAd hw hfit
  have had := had' hw
  obtain ⟨hvA, hbA, heA⟩ := hAd
  have hlE : (edgeCells T.D.treeEdges).length = 2 * T.D.treeEdges.length := by
    rw [length_edgeCells]; ring
  have hpl : (encPairs T.D.treeEdges).length = 1 + 2 * T.D.treeEdges.length := by
    simp only [encPairs, List.length_cons]
    rw [show T.D.treeEdges.flatMap (fun p => [p.1, p.2]) = edgeCells T.D.treeEdges from rfl, hlE]
    ring
  have hel := ml48_enc_length T.D
  have hA : ml48Area T = 9 + T.Pt.n + 4 * T.D.treeEdges.length + (T.D.bags.length + 1) +
    start (cliqBags T.D) T.D.bags.length + (T.D.bags.length + 1 + 2 * T.D.treeEdges.length) := rfl
  sep_apply (ml48_assn_eq T)
  sep_apply (ml48_one_split h T.Pt.n T.D.treeEdges.length T.D.bags.length
    (start (cliqBags T.D) T.D.bags.length) r)
  have hsym : ∀ x ∈ ml48Sym T.D.treeEdges, x.1 < T.D.bags.length := by
    intro x hx
    simp only [ml48Sym, List.mem_append, List.mem_map] at hx
    rcases hx with hx | ⟨y, hy, rfl⟩
    · exact (hE x hx).1
    · exact (hE y hy).2
  have hsl := ml48_sym_length T.D.treeEdges
  sep_step
  sep_step
  simp only [encLists, List.getElem_cons_zero] at hK
  subst hK hm
  sep_step
  sep_step from (T.vMap, List.replicate T.Pt.n 0)
  sep_step
  sep_step from (edgeCells T.D.treeEdges, List.replicate (2 * T.D.treeEdges.length) 0)
  sep_step from (T.D.treeEdges, List.replicate (2 * T.D.treeEdges.length) 0)
  sep_step
  sep_step
  sep_step from (T.D, List.replicate (T.D.bags.length + 1) 0,
    List.replicate (start (cliqBags T.D) T.D.bags.length) 0)
  sep_step
  sep_apply (ml48_cells_merge (h + 9 + T.Pt.n) T.D.treeEdges)
  sep_step from (T.D.bags.length, ml48Sym T.D.treeEdges, 0)
  sep_apply (ml48_cells_merge c2 T.D.treeEdges).symm
  subst_vars
  sep_run
  rw [ml48_assn_eq, torsoTDAssn_unfold]
  simp only [ml48TD, TorsoTDLayout.descList, TreeDecomp.k, ml48_set9, adjBuildCost]
  sep_entail

end MinorDecomp
