module

public import MinorDecomp.Drivers.SmallSocietyCells
public import MinorDecomp.Drivers.SmallSocietyVortex
import WordRAM.Sep.Tactic

/-!
# Building the edge array for a vortex depth check

Each output pair is written at its original edge number.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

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

end MinorDecomp
