module

public import MinorDecomp.Nest.Lemma108Graph
public import MinorDecomp.Wram.Incidence
public import WordRAM.Std.Adjacency
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The graph with the edges of a mask (a step of `splitEntry`)

The separation step of Lemma 10.8 and the fans work in graphs
`G.keepEdges E`: the graph `G` with only the edges in a set `E` (`Lemma108Graph.lean`). The program
gets `E` as a mask, one word per edge, positive on the edges of `E`. It writes the words of the
graph with the kept edges, in order. The flow and the components then build its incidence arrays
(`incBuild`).

* `l108Keep G mk`: the graph `G` with the edges whose word in `mk` is positive.
* `l108Keep_eq`: it is `G.keepEdges E` when the mask is the mask of `E`.
* `l108KeepG`, `l108KeepG_meets`: write `(l108Keep G mk).encode` in time `60 m + 40`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- The edges `j < k` of `G` whose word in `mk` is positive, in order. -/
def l108KeepL (G : Graph) (mk : List ℕ) (k : ℕ) : List (ℕ × ℕ) :=
  ((List.range k).filter fun j => 0 < mk.getD j 0).map fun j => G.edges.getD j (0, 0)

/-- The graph `G` with only the edges whose word in `mk` is positive. -/
def l108Keep (G : Graph) (mk : List ℕ) : Graph := ⟨G.n, l108KeepL G mk G.m⟩

theorem l108KeepL_zero (G : Graph) (mk : List ℕ) : l108KeepL G mk 0 = [] := rfl

theorem l108KeepL_succ (G : Graph) (mk : List ℕ) (k : ℕ) :
    l108KeepL G mk (k + 1) =
      l108KeepL G mk k ++ if 0 < mk.getD k 0 then [G.edges.getD k (0, 0)] else [] := by
  unfold l108KeepL
  rw [List.range_succ, List.filter_append, List.map_append]
  congr 1
  simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]
  split_ifs <;> rfl

theorem l108KeepL_length_le (G : Graph) (mk : List ℕ) (k : ℕ) : (l108KeepL G mk k).length ≤ k := by
  unfold l108KeepL
  rw [List.length_map]
  exact le_trans (List.length_filter_le _ _) (by simp)

theorem l108Keep_m_le (G : Graph) (mk : List ℕ) : (l108Keep G mk).m ≤ G.m :=
  l108KeepL_length_le G mk G.m

/-- **The graph of the mask is `G.keepEdges E`** when the mask is positive exactly on the edges
of `E`. -/
theorem l108Keep_eq {G : Graph} {mk : List ℕ} {E : Set ℕ}
    (h : ∀ j < G.m, (0 < mk.getD j 0 ↔ j ∈ E)) : l108Keep G mk = G.keepEdges E := by
  classical
  have hedge : G.edge = (fun j : ℕ => G.edges.getD j (0, 0)) ∘ Fin.val := by
    funext j
    simp only [Function.comp_apply, Graph.edge]
    rw [List.getD_eq_getElem _ _ j.2]
  unfold l108Keep Graph.keepEdges l108KeepL
  congr 1
  rw [hedge, ← List.map_map,
    show (fun j : Fin G.m => decide (j.1 ∈ E)) = (fun j : ℕ => decide (j ∈ E)) ∘ Fin.val from rfl,
    ← List.filter_map, List.map_coe_finRange_eq_range]
  congr 1
  refine List.filter_congr fun j hj => ?_
  rw [List.mem_range] at hj
  simp only [h j hj]

/-- Two more cells of a list of edges, written in a free block. -/
theorem l108_set_pair (L : List (ℕ × ℕ)) (r a b : ℕ) :
    ((edgeCells L ++ List.replicate (r + 2) 0).set (L.length + L.length) a).set
        (L.length + L.length + 1) b = edgeCells (L ++ [(a, b)]) ++ List.replicate r 0 := by
  have hl := length_edgeCells L
  have e1 : List.replicate (r + 2) 0 = 0 :: 0 :: List.replicate r 0 := by
    simp [List.replicate_succ]
  have e2 : edgeCells (L ++ [(a, b)]) = edgeCells L ++ [a, b] := by simp [edgeCells]
  rw [e1, e2, List.set_append_right _ _ (by wr_omega), List.set_append_right _ _ (by wr_omega), hl,
    Nat.sub_self, show L.length + L.length + 1 - (L.length + L.length) = 1 by wr_omega,
    List.set_cons_zero, List.set_cons_succ, List.set_cons_zero, List.append_assoc]
  rfl

/-- The words of the graph of the mask, with the free rest of the block. -/
theorem l108_keep_out (dst : ℕ) (G : Graph) (mk : List ℕ) (r : ℕ) :
    (dst ↦ G.n) * (dst + 1 ↦ (l108Keep G mk).m) *
      Assn.list (dst + 1 + 1) (edgeCells (l108KeepL G mk G.m) ++ List.replicate r 0) =
    Assn.list dst (l108Keep G mk).encode * Assn.free (dst + (l108Keep G mk).encode.length) r := by
  rw [Wram.list_encode_eq, Assn.list_append, Assn.free]
  have h : dst + 1 + 1 + (edgeCells (l108KeepL G mk G.m)).length =
      dst + (l108Keep G mk).encode.length := by
    simp only [l108Keep, Wram.encode_eq_cons, List.length_cons, Graph.m]
    wr_omega
  rw [h]
  simp only [mul_assoc]
  rfl

/-- Write the graph at `g` with only the edges whose word in the mask at `mk` is positive. -/
wram_def l108KeepG (g, mk, dst) {
  n := mem[g]
  m := mem[g + 1]
  mem[dst] := n
  c := 0
  for j in 0 .. m {
    if 0 < mem[mk + j] {
      mem[dst + 2 + c + c] := mem[g + 2 + j + j]
      mem[dst + 2 + c + c + 1] := mem[g + 2 + j + j + 1]
      c := c + 1
    }
  }
  mem[dst + 1] := c
  return c
}

/-- `l108KeepG` writes `(l108Keep G mk).encode` in a free block of `2 + 2m` words and returns the
number of kept edges. -/
def l108KeepGSpec (w : ℕ) : Spec (Graph × List ℕ) where
  pre := fun (G, mk) args => ⨆ (g : ℕ) (mkP : ℕ) (dst : ℕ),
    ⌜args = [g, mkP, dst] ∧ 1 < 2 ^ w ∧ mk.length = G.m ∧ g + 2 + (G.m + G.m) < 2 ^ w ∧
      mkP + G.m < 2 ^ w ∧ dst + 2 + (G.m + G.m) < 2 ^ w⌝ *
    Assn.list g G.encode * Assn.list mkP mk * Assn.free dst (2 + (G.m + G.m))
  post := fun (G, mk) args v => ⨆ (g : ℕ) (mkP : ℕ) (dst : ℕ),
    ⌜args = [g, mkP, dst] ∧ v = (l108Keep G mk).m⌝ *
    Assn.list g G.encode * Assn.list mkP mk * Assn.list dst (l108Keep G mk).encode *
    Assn.free (dst + (l108Keep G mk).encode.length) (G.m + G.m - ((l108Keep G mk).m +
      (l108Keep G mk).m))

/-- `l108KeepG` meets `l108KeepGSpec` in time `60 m + 40`. -/
theorem l108KeepG_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some l108KeepG) :
    Meets w p f ((l108KeepGSpec w).withCost fun x _ => 60 * x.1.m + 40) := by
  sep_enter ⟨G, mk⟩ with hw hmk hg hmkP hdst
  have hl : (edgeCells G.edges).length = G.m + G.m := length_edgeCells G.edges
  sep_apply Wram.list_encode_eq g G
  sep_apply (show Assn.free dst (2 + (G.m + G.m)) = (dst ↦ 0) * (dst + 1 ↦ 0) *
      Assn.list (dst + 1 + 1) (edgeCells (l108KeepL G mk 0) ++
        List.replicate (G.m + G.m - ((l108KeepL G mk 0).length + (l108KeepL G mk 0).length)) 0) by
    rw [show 2 + (G.m + G.m) = (G.m + G.m) + 1 + 1 by wr_omega]
    simp [Assn.free, List.replicate_succ, l108KeepL_zero, edgeCells, mul_assoc])
  sep_step
  sep_step
  sep_step
  sep_step
  sep_for (fun j => ⟨[g, mkP, dst, G.n, G.m, (l108KeepL G mk j).length, j],
    j ≤ G.m, 50 * (G.m - j) + 12,
    [(g ↦ G.n), (g + 1 ↦ G.m), Assn.list (g + 1 + 1) (edgeCells G.edges), Assn.list mkP mk,
      (dst ↦ G.n), (dst + 1 ↦ 0),
      Assn.list (dst + 1 + 1) (edgeCells (l108KeepL G mk j) ++
        List.replicate (G.m + G.m - ((l108KeepL G mk j).length + (l108KeepL G mk j).length)) 0)]⟩)
  · have hkl := l108KeepL_length_le G mk j
    have hsucc := l108KeepL_succ G mk j
    have hg : mk.getD j 0 = mk[j] := List.getD_eq_getElem _ _ (by wr_omega)
    have hU := edgeCells_getElem_fst (E := G.edges) (i := j) hhi (by wr_omega)
    have hV := edgeCells_getElem_snd (E := G.edges) (i := j) hhi (by wr_omega)
    have hel := length_edgeCells (l108KeepL G mk j)
    sep_step
    · rw [← hg] at hcond
      simp only [hsucc, hcond, ↓reduceIte, List.length_append, List.length_singleton]
      sep_step
      sep_step
      sep_step
      · rw [hU, hV, show G.m + G.m - ((l108KeepL G mk j).length + (l108KeepL G mk j).length) =
          (G.m + G.m - ((l108KeepL G mk j).length + 1 + ((l108KeepL G mk j).length + 1))) + 2 by
            wr_omega, l108_set_pair]
    · have hc0 : ¬ 0 < mk.getD j 0 := by wr_omega
      simp only [hsucc, hc0, ↓reduceIte, List.append_nil]
      sep_step
  · sep_step
    rw [show (l108KeepL G mk G.m).length = (l108Keep G mk).m from rfl]
    sep_apply (Wram.list_encode_eq g G).symm
    sep_apply (l108_keep_out dst G mk (G.m + G.m - ((l108Keep G mk).m + (l108Keep G mk).m)))
    sep_run

end

end MinorDecomp
