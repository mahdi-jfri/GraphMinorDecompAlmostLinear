module

public import MinorDecomp.Drivers.PlanarIncidence
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Writing edge indices for the planarity test

Each original edge contributes two directed records. Bucketing these
records by tail gives the original edge index at each incidence.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

private def indexStreamWords (E : List (ℕ × ℕ)) : List ℕ :=
  E.zipIdx.flatMap fun (e, i) => [e.1, i, e.2, i]

private theorem indexStreamWords_length (E : List (ℕ × ℕ)) :
    (indexStreamWords E).length = 4 * E.length := by
  unfold indexStreamWords
  have h (l : List ((ℕ × ℕ) × ℕ)) :
      (l.flatMap fun (e, i) => [e.1, i, e.2, i]).length = 4 * l.length := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      obtain ⟨e, i⟩ := e
      simp [ih]
      wr_omega
  rw [h, List.length_zipIdx]

private theorem indexStreamWords_take_succ {E : List (ℕ × ℕ)} {i : ℕ} (hi : i < E.length) :
    indexStreamWords (E.take (i + 1)) = indexStreamWords (E.take i) ++ [E[i].1, i, E[i].2, i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [Option.toList_some, indexStreamWords, List.zipIdx_append, List.flatMap_append,
    List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_take, Nat.min_eq_left hi.le, Nat.zero_add]

/-- Emit the two directed edge-index records for each input edge. -/
wram_def writePlanarEdgeIndices (e, m, dst) {
  si := 0
  di := 0
  for i in 0 .. m {
    a := mem[e + si]
    b := mem[e + si + 1]
    mem[dst + di] := a
    mem[dst + di + 1] := i
    mem[dst + di + 2] := b
    mem[dst + di + 3] := i
    si := si + 2
    di := di + 4
  }
  return 0
}

def writePlanarEdgeIndicesSpec (w : ℕ) : Spec (Graph × List ℕ) where
  pre := fun (G, ys) args => ⨆ (e : ℕ) (dst : ℕ),
    ⌜args = [e, G.m, dst] ∧ ys.length = 4 * G.m ∧ 4 * G.m < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list e (edgeCells G.edges) * Assn.list dst ys
  post := fun (G, _) args v => ⨆ (e : ℕ) (dst : ℕ),
    ⌜args = [e, G.m, dst] ∧ v = 0⌝ * Assn.list e (edgeCells G.edges) *
    Assn.list dst (edgeCells (planarIncidenceStream (fun _ i => i) G))

private theorem indexStreamWords_eq (G : Graph) :
    indexStreamWords G.edges = edgeCells (planarIncidenceStream (fun _ i => i) G) := by
  simp only [indexStreamWords, edgeCells, planarIncidenceStream, List.flatMap_assoc]
  rfl

private theorem set_index_record {xs ys : List ℕ} {a b i : ℕ} (hlen : 4 ≤ ys.length) :
    ((((xs ++ ys).set xs.length a).set (xs.length + 1) i).set (xs.length + 2) b).set
      (xs.length + 3) i = (xs ++ [a, i, b, i]) ++ ys.drop 4 := by
  rcases ys with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, yr⟩⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp [List.set_append_right]

/-- The index stream is written in linear time in the number of edges. -/
theorem writePlanarEdgeIndices_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some writePlanarEdgeIndices) :
    Meets w p f ((writePlanarEdgeIndicesSpec w).withCost fun x _ => 80 * x.1.m + 25) := by
  sep_enter ⟨G, ys⟩ with hys hfit hw
  have hl := length_edgeCells G.edges
  sep_run
  sep_for (fun i (st : ℕ × ℕ) =>
    ⟨[e, G.m, dst, 2 * i, 4 * i, i, st.1, st.2], i ≤ G.m,
      70 * (G.m - i) + 5,
      [Assn.list e (edgeCells G.edges),
        Assn.list dst (indexStreamWords (G.edges.take i) ++ ys.drop (4 * i))]⟩) with ⟨av, bv⟩
  · have hi : i < G.edges.length := hhi
    have hprefix : (indexStreamWords (G.edges.take i)).length = 4 * i := by
      rw [indexStreamWords_length, List.length_take, Nat.min_eq_left hi.le]
    have hdrop : 4 ≤ (ys.drop (4 * i)).length := by
      rw [List.length_drop, hys]
      wr_omega
    have hread := edgeCells_getD hi
    have hboth : 2 * i + 1 < (edgeCells G.edges).length := by wr_omega
    rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ hi] at hread
    obtain ⟨h₁, h₂⟩ := hread
    simp only [show i + i = 2 * i by wr_omega] at h₁ h₂
    rw [List.getD_eq_getElem _ _ hboth] at h₂
    sep_words
    sep_run
    rw [indexStreamWords_take_succ hi]
    rw [show 4 * (i + 1) = 4 * i + 4 by wr_omega, ← List.drop_drop, ha, hb, h₁, h₂]
    simpa only [hprefix] using
      (set_index_record (xs := indexStreamWords (G.edges.take i)) (a := G.edges[i].1)
        (b := G.edges[i].2) (i := i) hdrop)
  · have ht : G.edges.take G.m = G.edges := List.take_length
    rw [ht, indexStreamWords_eq]
    sep_run

end MinorDecomp
