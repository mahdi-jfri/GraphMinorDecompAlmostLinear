module

public import MinorDecomp.Drivers.SmallSocietyDepthTest
public import MinorDecomp.Drivers.SmallSocietyCells
public import MinorDecomp.Drivers.SmallSocietyVortex
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-- Pack seven arguments into the record read by the depth candidate test. -/
wram_def writeDepthContext (info, ea, m, cap, ps, np, order, scratch) {
  mem[info] := ea
  mem[info + 1] := m
  mem[info + 2] := cap
  mem[info + 3] := ps
  mem[info + 4] := np
  mem[info + 5] := order
  mem[info + 6] := scratch
  return 0
}

/-- The output words are exactly the argument record of the candidate test. -/
def writeDepthContextSpec (w : ℕ) : Spec DepthTestData where
  pre := fun x args => ⨆ info : ℕ,
    ⌜args = [info, x.edgesAddr, x.society.graph.m, x.society.graph.n, x.portsAddr,
      x.society.sites.length, x.order, x.scratch] ∧ info + 7 < 2 ^ w⌝ * Assn.block info 7 * $ 70
  post := fun x args r => ⨆ info : ℕ,
    ⌜args = [info, x.edgesAddr, x.society.graph.m, x.society.graph.n, x.portsAddr,
      x.society.sites.length, x.order, x.scratch] ∧ r = 0⌝ * Assn.list info x.fields

private theorem depth_record (xs : List ℕ) (h : xs.length = 7) :
    ∃ y0 y1 y2 y3 y4 y5 y6 : ℕ, xs = [y0, y1, y2, y3, y4, y5, y6] := by
  obtain ⟨a, t1, h0, l1⟩ := List.length_eq_succ_iff.mp h
  obtain ⟨b, t2, h1, l2⟩ := List.length_eq_succ_iff.mp l1
  obtain ⟨c, t3, h2, l3⟩ := List.length_eq_succ_iff.mp l2
  obtain ⟨d, t4, h3, l4⟩ := List.length_eq_succ_iff.mp l3
  obtain ⟨e, t5, h4, l5⟩ := List.length_eq_succ_iff.mp l4
  obtain ⟨f, t6, h5, l6⟩ := List.length_eq_succ_iff.mp l5
  obtain ⟨g, t7, h6, l7⟩ := List.length_eq_succ_iff.mp l6
  exact ⟨a, b, c, d, e, f, g, by rw [← h0, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6,
    List.length_eq_zero_iff.mp l7]⟩

private theorem depth_rec_array (info y0 y1 y2 y3 y4 y5 y6 : ℕ) :
    Assn.list info [y0, y1, y2, y3, y4, y5, y6] =
      (info ↦ y0) * ((info + 1) ↦ y1) * ((info + 2) ↦ y2) * ((info + 3) ↦ y3) *
      ((info + 4) ↦ y4) * ((info + 5) ↦ y5) * ((info + 6) ↦ y6) := by
  simp only [Assn.list_cons, Assn.list_nil, mul_one]
  have h2 : info + 1 + 1 = info + 2 := by wr_omega
  have h3 : info + 2 + 1 = info + 3 := by wr_omega
  have h4 : info + 3 + 1 = info + 4 := by wr_omega
  have h5 : info + 4 + 1 = info + 5 := by wr_omega
  have h6 : info + 5 + 1 = info + 6 := by wr_omega
  rw [h2, h3, h4, h5, h6]
  ac_rfl

/-- Packing the argument record takes constant space and time. -/
theorem writeDepthContext_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some writeDepthContext) :
    Meets w p f (writeDepthContextSpec w) := by
  sep_enter x with hi
  sep_apply (show Assn.block info 7 = ⨆ xs : List ℕ, ⌜xs.length = 7⌝ * Assn.list info xs from rfl)
  obtain ⟨a, b, c, d, e, f, g, h⟩ := depth_record xs (by assumption)
  subst xs
  sep_apply depth_rec_array info a b c d e f g
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_apply (depthTest_context_layout info x).symm
  sep_run

/-- Write the two endpoints if the edge is present in the cell and zeros otherwise. -/
wram_def writeMaskedEdge (findWord : ℕ) (a, m, b, n, d, i) {
  found := findWord(b, n, i)
  if found < n {
    u := mem[a + (i + i)]
    v := mem[a + (i + i + 1)]
    mem[d] := u
    mem[d + 1] := v
  } else {
    mem[d] := 0
    mem[d + 1] := 0
  }
  return 0
}

/-- Write an edge pair to two owned words, preserving the input arrays. -/
def writeMaskedEdgeSpec (w : ℕ) : Spec (Graph × Cell × ℕ) where
  pre := fun (G, c, i) args => ⨆ (a : ℕ) (b : ℕ) (d : ℕ) (oldU : ℕ) (oldV : ℕ),
    ⌜args = [a, G.m, b, c.edges.length, d, i] ∧ i < G.m ∧
      a + G.m + G.m < 2 ^ w ∧ b + c.edges.length < 2 ^ w ∧ d + 2 < 2 ^ w⌝ *
    Assn.list a (edgeCells G.edges) * Assn.list b c.edges * (d ↦ oldU) * ((d + 1) ↦ oldV) *
    $ ((20 * c.edges.length + 150 : ℕ) : ℤ)
  post := fun (G, c, i) args r => ⨆ (a : ℕ) (b : ℕ) (d : ℕ),
    ⌜args = [a, G.m, b, c.edges.length, d, i] ∧ r = 0⌝ *
    Assn.list a (edgeCells G.edges) * Assn.list b c.edges *
    let e := (cellCheckSociety G c).graph.edges.getD i (0, 0)
    (d ↦ e.1) * ((d + 1) ↦ e.2)

private theorem masked_getD {G : Graph} {c : Cell} {i : ℕ} (hi : i < G.m) :
    (cellCheckSociety G c).graph.edges.getD i (0, 0) =
      if i ∈ c.edges then G.edge ⟨i, hi⟩ else (0, 0) := by
  rw [List.getD_eq_getElem _ _ (show i < (cellCheckSociety G c).graph.m by rwa [cellCheckSociety_m])]
  exact cellCheckSociety_edge G c ⟨i, by rwa [cellCheckSociety_m]⟩

/-- Membership in the cell's list controls which pair is written. -/
theorem writeMaskedEdge_meets {w : ℕ} {p : Program} {f findWord : ℕ}
    (hp : p.procs[f]? = some (writeMaskedEdge findWord))
    (hFind : p.procs[findWord]? = some WordRAM.Std.find) :
    Meets w p f (writeMaskedEdgeSpec w) := by
  have hcall := find_meets (w := w) hFind
  sep_enter ⟨G, c, i⟩ with hi ha hb hd
  have hl : (edgeCells G.edges).length = G.m + G.m := length_edgeCells G.edges
  have hU : (edgeCells G.edges)[i + i]'(by wr_omega) = (G.edge ⟨i, hi⟩).1 := by
    rw [edgeCells_getElem_fst hi, List.getD_eq_getElem _ _ hi]
    rfl
  have hV : (edgeCells G.edges)[i + i + 1]'(by wr_omega) = (G.edge ⟨i, hi⟩).2 := by
    rw [edgeCells_getElem_snd hi, List.getD_eq_getElem _ _ hi]
    rfl
  sep_step from (c.edges, i) with _ hBefore hHit
  have hm := findResult_lt_iff_mem _ _ _ hBefore hHit
  sep_step
  · have he := (masked_getD hi).trans (ite_eq_left (hm.mp hcond))
    sep_step
    sep_step
    rw [hU] at hu
    subst hu
    sep_step
    sep_step
    rw [hV] at hv
    subst hv
    sep_step
    sep_step
    sep_step
    sep_apply (congrArg (fun e : ℕ × ℕ => (d ↦ e.1) * ((d + 1) ↦ e.2)) he.symm)
    sep_run
  · have he := (masked_getD hi).trans (ite_eq_right (mt hm.mpr (Nat.not_lt.mpr hcond)))
    sep_step
    sep_step
    sep_step
    sep_apply (congrArg (fun e : ℕ × ℕ => (d ↦ e.1) * ((d + 1) ↦ e.2)) he.symm)
    sep_run

/-- Fill one output array, visiting the input edge numbers in order. -/
wram_def buildMaskedEdges (writeOne : ℕ) (a, m, b, n, d) {
  for i in 0 .. m {
    ignored := writeOne(a, m, b, n, d + (i + i), i)
    skip
  }
  return 0
}

/-- The output is the edge array of the version of the cell society used by the checker. -/
def buildMaskedEdgesSpec (w : ℕ) : Spec (Graph × Cell) where
  pre := fun (G, c) args => ⨆ (a : ℕ) (b : ℕ) (d : ℕ),
    ⌜args = [a, G.m, b, c.edges.length, d] ∧ a + G.m + G.m < 2 ^ w ∧
      b + c.edges.length < 2 ^ w ∧ d + G.m + G.m < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list a (edgeCells G.edges) * Assn.list b c.edges *
    Assn.list d (List.replicate (G.m + G.m) 0) *
    $ (((20 * c.edges.length + 200) * G.m + 40 : ℕ) : ℤ)
  post := fun (G, c) args r => ⨆ (a : ℕ) (b : ℕ) (d : ℕ),
    ⌜args = [a, G.m, b, c.edges.length, d] ∧ r = 0⌝ *
    Assn.list a (edgeCells G.edges) * Assn.list b c.edges *
    Assn.list d (edgeCells (cellCheckSociety G c).graph.edges)

private theorem take_edgeCells_succ {es : List (ℕ × ℕ)} {i : ℕ} (hi : i < es.length) :
    (edgeCells es).take (i + 1 + (i + 1)) =
      (edgeCells es).take (i + i) ++ [(es.getD i (0, 0)).1, (es.getD i (0, 0)).2] := by
  have hl := length_edgeCells es
  rw [show i + 1 + (i + 1) = i + i + 1 + 1 by wr_omega,
    List.take_succ_eq_append_getElem (by wr_omega), List.take_succ_eq_append_getElem (by wr_omega),
    edgeCells_getElem_fst hi, edgeCells_getElem_snd hi]
  simp

private theorem pair_suffix (d : ℕ) (x y : ℕ) (xs : List ℕ) :
    Assn.list d (x :: y :: xs) = (d ↦ x) * ((d + 1) ↦ y) * Assn.list (d + 1 + 1) xs := by
  simp only [Assn.list_cons, mul_assoc]

/-- The scan builds the complete masked graph with linear scratch. -/
theorem buildMaskedEdges_meets {w : ℕ} {p : Program} {f writeOne : ℕ}
    (hp : p.procs[f]? = some (buildMaskedEdges writeOne))
    (hWrite : Meets w p writeOne (writeMaskedEdgeSpec w)) :
    Meets w p f (buildMaskedEdgesSpec w) := by
  sep_enter ⟨G, c⟩ with ha hb hd hw
  let es := (cellCheckSociety G c).graph.edges
  have hm : es.length = G.m := cellCheckSociety_m G c
  have hl : (edgeCells es).length = G.m + G.m := by rw [length_edgeCells, hm]
  sep_for (fun i (r : ℕ) =>
    ⟨[a, G.m, b, c.edges.length, d, i, r], i ≤ G.m, (20 * c.edges.length + 180) * (G.m - i) + 5,
      [Assn.list a (edgeCells G.edges), Assn.list b c.edges,
        Assn.list d ((edgeCells es).take (i + i) ++ List.replicate (G.m + G.m - (i + i)) 0)]⟩) with old
  · have hsplitArray (j : ℕ) (hj : j ≤ G.m) :
        Assn.list d ((edgeCells es).take (j + j) ++ List.replicate (G.m + G.m - (j + j)) 0) =
          Assn.list d ((edgeCells es).take (j + j)) *
            Assn.list (d + (j + j)) (List.replicate (G.m + G.m - (j + j)) 0) := by
      rw [Assn.list_append, List.length_take, hl, Nat.min_eq_left (by wr_omega)]
    sep_apply hsplitArray i (by wr_omega)
    have hsplit : List.replicate (G.m + G.m - (i + i)) (0 : ℕ) =
        0 :: 0 :: List.replicate (G.m + G.m - (i + 1 + (i + 1))) 0 := by
      rw [show G.m + G.m - (i + i) =
          (G.m + G.m - (i + 1 + (i + 1))) + 1 + 1 by wr_omega,
        List.replicate_succ, List.replicate_succ]
    sep_apply congrArg (Assn.list (d + (i + i))) hsplit
    sep_apply pair_suffix (d + (i + i)) 0 0 _
    sep_step from (G, c, i)
    let e := es.getD i (0, 0)
    have ht := take_edgeCells_succ (es := es) (i := i) (by wr_omega)
    have hpLen : ((edgeCells es).take (i + i)).length = i + i := by
      rw [List.length_take, hl, Nat.min_eq_left (by wr_omega)]
    have hjoin : Assn.list d ((edgeCells es).take (i + 1 + (i + 1))) =
        Assn.list d ((edgeCells es).take (i + i)) *
          ((d + (i + i)) ↦ e.1) * ((d + (i + i) + 1) ↦ e.2) := by
      rw [ht, Assn.list_append, hpLen]
      simp only [e, Assn.list_cons, Assn.list_nil, mul_one, mul_assoc]
    sep_apply hjoin.symm
    have haddr : d + (i + i) + 1 + 1 = d + (i + 1 + (i + 1)) := by wr_omega
    sep_apply congrArg (fun j => Assn.list j (List.replicate (G.m + G.m - (i + 1 + (i + 1))) 0)) haddr
    sep_apply (hsplitArray (i + 1) (by wr_omega)).symm
    sep_run
  · have ht : (edgeCells es).take (G.m + G.m) ++ List.replicate (G.m + G.m - (G.m + G.m)) 0 = edgeCells es := by
      have hh := hl.symm
      rw [Nat.sub_self, List.replicate_zero, List.append_nil, hh, List.take_length]
    sep_apply congrArg (Assn.list d) ht
    sep_run

def cellDepthLimit (G : Graph) : ℕ := 4 * G.n + 2

def cellDepthSpace (G : Graph) : ℕ := G.m + G.m + 7 + cellDepthLimit G + (3 * cellDepthLimit G + 8)

def cellDepthCost (G : Graph) (C : Cell) (d : ℕ) : ℕ :=
  let x : DepthTestData := ⟨cellCheckSociety G C, 0, 0, d + 1, 0⟩
  (20 * C.edges.length + 200) * G.m + 40 + (14 * (G.m + G.m) + 10) +
    (scanDepthRoundCost (depthTestCost x) (cellDepthLimit G) (4 * G.n + G.m + 3) + 15) *
      (cellDepthLimit G + 1) + 500

def cellDepthOK (G : Graph) (C : Cell) (d : ℕ) : Prop :=
  4 ≤ C.ports.length → ∀ T : Transaction,
    T.IsTransactionIn G {v | v ∈ C.verts} {j | j ∈ C.edges} C.ports → T.paths.length ≤ d

/-- Initialize the graph and argument record that remain fixed during the scan. -/
wram_def checkedCellDepth (fill build pack scan : ℕ) (ea, m, cap, es, ne, ps, np, bound, h) {
  if np < 4 { return 1 }
  span := m + m
  info := h + span
  buf := info + 7
  lim := 4 * cap + 2
  scratch := buf + lim
  packed := pack(info, h, m, cap, ps, np, bound + 1, scratch)
  cleared := fill(h, span, 0)
  made := build(ea, m, es, ne, h)
  bad := scan(info, buf, lim, lim + m + 1)
  return 1 - bad
}

def checkedCellDepthSpec (w : ℕ) : Spec (Graph × Cell × ℕ) where
  pre := fun (G, C, d) args => ⨆ (ea : ℕ) (es : ℕ) (ps : ℕ) (h : ℕ),
    ⌜args = [ea, G.m, G.n, es, C.edges.length, ps, C.ports.length, d, h] ∧
      ea + G.m + G.m < 2 ^ w ∧ es + C.edges.length < 2 ^ w ∧ ps + C.ports.length < 2 ^ w ∧
      h + cellDepthSpace G < 2 ^ w ∧ d + 1 < 2 ^ w ∧
      C.ports.length + C.ports.length + 1 < 2 ^ w ∧ C.ports.Nodup ∧
      (∀ v ∈ C.verts, v < G.n) ∧ (∀ j ∈ C.edges, CellContainsEdge G C.verts j)⌝ *
    Assn.list ea (edgeCells G.edges) * Assn.list es C.edges * Assn.list ps C.ports *
    Assn.block h (cellDepthSpace G) * $ (cellDepthCost G C d : ℤ)
  post := fun (G, C, d) args r => ⨆ (ea : ℕ) (es : ℕ) (ps : ℕ) (h : ℕ),
    ⌜args = [ea, G.m, G.n, es, C.edges.length, ps, C.ports.length, d, h] ∧
      r ≤ 1 ∧ (r = 1 ↔ cellDepthOK G C d)⌝ *
    Assn.list ea (edgeCells G.edges) * Assn.list es C.edges * Assn.list ps C.ports *
    Assn.block h (cellDepthSpace G)

private theorem depth_space_layout (G : Graph) (h : ℕ) :
    Assn.block h (cellDepthSpace G) =
      Assn.block h (G.m + G.m) * Assn.block (h + (G.m + G.m)) 7 *
      Assn.block (h + (G.m + G.m) + 7) (cellDepthLimit G) *
      Assn.block (h + (G.m + G.m) + 7 + cellDepthLimit G) (3 * cellDepthLimit G + 8) := by
  rw [cellDepthSpace, Assn.block_add, Assn.block_add, Assn.block_add]
  simp only [Nat.add_assoc]

private theorem depth_cell_credits (a b c : ℕ) :
    (0 : ℤ) ≤ ↑(a + b + c + 500) - 115 - ↑b - 5 - ↑a - 7 - ↑(c + 40) - 14 := by
  push_cast
  wr_omega

/-- With an already validated cell, the bounded scan implements its depth implication. -/
theorem checkedCellDepth_meets {w : ℕ} {p : Program} {f fill build pack scan : ℕ}
    (hp : p.procs[f]? = some (checkedCellDepth fill build pack scan))
    (hFill : p.procs[fill]? = some WordRAM.Std.fill)
    (hBuild : Meets w p build (buildMaskedEdgesSpec w))
    (hPack : Meets w p pack (writeDepthContextSpec w))
    (hScan : Meets w p scan (scanDepthLengthsSpec w (depthTestFrame w) depthTestAccept depthTestCost)) :
    Meets w p f (checkedCellDepthSpec w) := by
  have hFillSpec := fill_meets (w := w) hFill
  sep_enter ⟨G, C, d⟩ with ha he hs hh hd hsum hnd hv hin
  let x : DepthTestData := ⟨cellCheckSociety G C, h, ps, d + 1,
    h + (G.m + G.m) + 7 + cellDepthLimit G⟩
  have hlim : x.limit = cellDepthLimit G := rfl
  have hm : x.society.graph.m = G.m := cellCheckSociety_m G C
  have hxSpace : x.scratch + (3 * x.limit + 8) < 2 ^ w := by
    rw [hlim]
    simpa only [x, cellDepthSpace, Nat.add_assoc] using hh
  have hh' : h + (G.m + G.m) + 7 + cellDepthLimit G + 1 < 2 ^ w := by
    unfold cellDepthSpace at hh
    wr_omega
  have hw : 7 < 2 ^ w := by wr_omega
  have hbase : cellDepthLimit G + G.m + 1 = 4 * G.n + G.m + 3 := by
    simp only [cellDepthLimit]
    wr_omega
  simp only [cellDepthCost]
  sep_step
  · sep_run
    exact ⟨fun _ hn => (not_le_of_gt hcond hn).elim, fun _ => rfl⟩
  · sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_apply depth_space_layout G h
    subst span
    subst buf
    subst lim
    let raw : DepthTestData := ⟨⟨G, C.ports⟩, h, ps, d + 1,
      h + (G.m + G.m) + 7 + (4 * G.n + 2)⟩
    have hfields : raw.fields = x.fields := by
      unfold DepthTestData.fields
      rw [hm]
      rfl
    sep_step from raw
    sep_apply congrArg (Assn.list (h + (G.m + G.m))) hfields
    sep_apply (show Assn.block h (G.m + G.m) = ⨆ zs : List ℕ,
      ⌜zs.length = G.m + G.m⌝ * Assn.list h zs from rfl)
    have hz : zs.length = G.m + G.m := by assumption
    sep_step from (zs, 0)
    sep_apply congrArg (fun n => Assn.list h (List.replicate n 0)) hz
    sep_step from (G, C)
    have hFrame' : Assn.list (h + (G.m + G.m)) x.fields *
        Assn.list h (edgeCells x.society.graph.edges) * Assn.list ps C.ports *
        Assn.block x.scratch (3 * x.limit + 8) ≤ depthTestFrame w x (h + (G.m + G.m)) := by
      unfold depthTestFrame
      simp only [mul_assoc]
      have hea : x.edgesAddr + x.society.graph.m + x.society.graph.m < 2 ^ w := by
        change h + x.society.graph.m + x.society.graph.m < 2 ^ w
        rw [hm]
        wr_omega
      exact Assn.le_pure_mul ⟨by wr_omega, hea, hs,
        by simpa only [Nat.add_assoc] using hxSpace, hsum, hnd⟩ le_rfl
    sep_apply hFrame'
    sep_step from (x, h + (G.m + G.m), x.limit, 4 * G.n + G.m + 3)
    have hgood : bad = 1 ↔ ∃ T : Transaction, T.IsTransactionIn G {v | v ∈ C.verts}
        {j | j ∈ C.edges} C.ports ∧ d < T.paths.length := by
      refine Iff.trans (by assumption) (vortexScan_bounds_iff rfl rfl hv hin)
    sep_apply (show depthTestFrame w x (h + (G.m + G.m)) =
      ⌜(h + (G.m + G.m)) + 7 < 2 ^ w ∧
        x.edgesAddr + x.society.graph.m + x.society.graph.m < 2 ^ w ∧
        x.portsAddr + x.society.sites.length < 2 ^ w ∧ x.scratch + 3 * x.limit + 8 < 2 ^ w ∧
        x.society.sites.length + x.society.sites.length + 1 < 2 ^ w ∧ x.society.sites.Nodup⌝ *
      Assn.list (h + (G.m + G.m)) x.fields * Assn.list h (edgeCells x.society.graph.edges) *
      Assn.list ps C.ports * Assn.block x.scratch (3 * x.limit + 8) from rfl)
    sep_apply Assn.list_le_block (a := h + (G.m + G.m)) (show x.fields.length = 7 from rfl)
    have hmLen : (edgeCells x.society.graph.edges).length = G.m + G.m := by
      rw [length_edgeCells]
      change x.society.graph.m + x.society.graph.m = _
      rw [hm]
    sep_apply Assn.list_le_block (a := h) hmLen
    sep_apply (depth_space_layout G h).symm
    have hcost : depthTestCost x =
        depthTestCost ⟨cellCheckSociety G C, 0, 0, d + 1, 0⟩ := rfl
    sep_run
    · rw [hz, hlim, hcost]
      exact depth_cell_credits _ _ _
    have hb : bad ≤ 1 := by assumption
    have hcell : 4 ≤ C.ports.length := by wr_omega
    rw [show 1 - bad = 1 ↔ ¬ bad = 1 by wr_omega, hgood, cellDepthOK]
    constructor
    · intro hNone _ T hT
      exact Nat.le_of_not_gt fun hT' => hNone ⟨T, hT, hT'⟩
    · rintro hOK ⟨T, hT, hT'⟩
      exact Nat.not_lt_of_ge (hOK hcell T hT) hT'

end MinorDecomp
