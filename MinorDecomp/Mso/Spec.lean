module

public import MinorDecomp.Mso.Formula
public import WordRAM.Sep.CostSpec
public import WordRAM.Sep.Layouts
public import WordRAM.Std.Adjacency
import MinorDecomp.Wram.FastArithHook

/-!
# Memory layout and output of `BagQuery`

This file gives the memory layout and the output assertion of the word-RAM procedure `BagQuery`
(Section 11, paragraph "BagQuery") of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026):

> Given bounded-width bags and a fixed MSO₂ formula, return the original vertex and edge sets of a
> satisfying assignment, or report a negative outcome. Korhonen, Pilipczuk and Stamoulis
> [KPS, Theorem 4.3] give this operation in deterministic linear time with computable dependence on
> width and formula.

## Memory layout

This specification uses a plain flat-array layout built on `WordRAM.Assn.list` and
`WordRAM.Std.edgeCells`:

* **Labelled graph `L`** (`L.IsValid lv le`, with `n = L.graph.n`, `m = L.graph.m`):
  - `eAddr`: edge endpoints `WordRAM.Std.edgeCells L.graph.edges` (`2 * m` words: `u₀, v₀, …`).
  - `vlAddr`: vertex labels `L.vLabel` (`n` words, each `< lv`).
  - `elAddr`: edge labels `L.eLabel` (`m` words, each `< le`).
* **Tree decomposition `D`** (`D.IsTreeDecomposition L.graph`, `WidthAtMost D k`, with `kBags = D.k`):
  - `boAddr`: prefix-sum bag offsets `bagOffsets D` (`D.k + 1` words).
  - `beAddr`: concatenated bag lists `D.bags.flatten` (`bagTotalSize D` words).
  - `teAddr`: tree edges `WordRAM.Std.edgeCells D.treeEdges` (`2 * D.treeEdges.length` words).
* **Output buffer `outAddr`**: `witnessBound nV nE n m` free cells. On a hit (`return 1`), it
  holds `encLists vLists ++ encLists eLists` for a satisfying assignment `A` (followed by unused
  cells). On a miss (`return 0`), no assignment satisfies `φ`.
* **Scratch buffer `hp`**: `spaceConst * bagQueryInputSize L D` free cells, returned as
  `Assn.block` after the call. All input arrays are preserved unchanged.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace MinorDecomp.Mso

/-! ## Input size and output witness encoding -/

/-- Represented input size `n + m + |D| + 1` of a labelled graph and tree decomposition. -/
def bagQueryInputSize (L : LabelledGraph) (D : TreeDecomp) : ℕ :=
  L.graph.n + L.graph.m + decompSize D + 1

/-- Worst-case length of `encLists vLists ++ encLists eLists` for `nV` vertex sets of size at most
`n` and `nE` edge sets of size at most `m`. -/
def witnessBound (nV nE n m : ℕ) : ℕ :=
  (nV + 1) + nV * n + (nE + 1) + nE * m

/-- Encode a witness given as lists of vertices and lists of edges using `encLists`. -/
def encodeWitness (vLists eLists : List (List ℕ)) : List ℕ :=
  encLists vLists ++ encLists eLists

/-- `vLists` and `eLists` are duplicate-free lists representing the vertex sets and edge sets of
assignment `A`. -/
def IsWitnessLists {nV nE : ℕ} (A : Assignment nV nE) (vLists eLists : List (List ℕ)) : Prop :=
  vLists.length = nV ∧ eLists.length = nE ∧
  (∀ i : Fin nV, ∃ hi : i.1 < vLists.length,
    (vLists[i.1]'hi).Nodup ∧ (vLists[i.1]'hi).toFinset = A.vSets i) ∧
  (∀ j : Fin nE, ∃ hj : j.1 < eLists.length,
    (eLists[j.1]'hj).Nodup ∧ (eLists[j.1]'hj).toFinset = A.eSets j)

theorem length_encLists_le (ls : List (List ℕ)) (bound : ℕ)
    (h : ∀ l ∈ ls, l.length ≤ bound) :
    (encLists ls).length ≤ (ls.length + 1) + ls.length * bound := by
  unfold encLists encList
  simp only [List.length_cons, List.length_flatMap]
  suffices hs : (ls.map fun x => x.length + 1).sum ≤ ls.length + ls.length * bound by wr_omega
  induction ls with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hx : x.length ≤ bound := h x (List.mem_cons_self ..)
    have hxs := ih fun l hl => h l (List.mem_cons_of_mem x hl)
    have hmul : (xs.length + 1) * bound = xs.length * bound + bound := Nat.succ_mul xs.length bound
    wr_omega

theorem length_encodeWitness_le {nV nE : ℕ} {G : Graph} {A : Assignment nV nE}
    {vLists eLists : List (List ℕ)} (hA : A.Valid G) (hw : IsWitnessLists A vLists eLists) :
    (encodeWitness vLists eLists).length ≤ witnessBound nV nE G.n G.m := by
  obtain ⟨hvlen, helen, hv, he⟩ := hw
  unfold encodeWitness witnessBound
  rw [List.length_append]
  have h1 : (encLists vLists).length ≤ (nV + 1) + nV * G.n := by
    rw [← hvlen]
    refine length_encLists_le vLists G.n fun l hl => ?_
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hl
    obtain ⟨_, hnodup, hfin⟩ := hv ⟨idx, hvlen ▸ hidx⟩
    rw [← List.toFinset_card_of_nodup hnodup, hfin]
    exact (Finset.card_le_card (hA.1 ⟨idx, hvlen ▸ hidx⟩)).trans (by simp)
  have h2 : (encLists eLists).length ≤ (nE + 1) + nE * G.m := by
    rw [← helen]
    refine length_encLists_le eLists G.m fun l hl => ?_
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hl
    obtain ⟨_, hnodup, hfin⟩ := he ⟨idx, helen ▸ hidx⟩
    rw [← List.toFinset_card_of_nodup hnodup, hfin]
    exact (Finset.card_le_card (hA.2 ⟨idx, helen ▸ hidx⟩)).trans (by simp)
  wr_omega

/-! ## Word-RAM specification -/

/-- Own the flat-array representation of a labelled graph `L` and tree decomposition `D`. -/
def bagQueryInputAssn (eAddr vlAddr elAddr boAddr beAddr teAddr : ℕ)
    (L : LabelledGraph) (D : TreeDecomp) : Assn :=
  Assn.list eAddr (WordRAM.Std.edgeCells L.graph.edges) *
  Assn.list vlAddr L.vLabel *
  Assn.list elAddr L.eLabel *
  Assn.list boAddr (bagOffsets D) *
  Assn.list beAddr D.bags.flatten *
  Assn.list teAddr (WordRAM.Std.edgeCells D.treeEdges)

/-- Output assertion for `BagQuery`: on miss (`v = 0`) no assignment satisfies `φ`; on hit
(`v = 1`) the output buffer at `outAddr` holds an encoded satisfying assignment of `φ`. -/
def bagQueryOutAssn {lv le nV nE : ℕ} (φ : Formula lv le 0 0 nV nE)
    (outAddr : ℕ) (L : LabelledGraph) (v : ℕ) : Assn :=
  let cap := witnessBound nV nE L.graph.n L.graph.m
  (⌜v = 0 ∧ ¬ ∃ A : Assignment nV nE, φ.Satisfies L A⌝ * Assn.block outAddr cap) ⊔
  (⨆ A : Assignment nV nE, ⨆ vLists : List (List ℕ), ⨆ eLists : List (List ℕ),
    ⌜v = 1 ∧ φ.Satisfies L A ∧ IsWitnessLists A vLists eLists⌝ *
    Assn.list outAddr (encodeWitness vLists eLists) *
    Assn.block (outAddr + (encodeWitness vLists eLists).length)
      (cap - (encodeWitness vLists eLists).length))

end MinorDecomp.Mso
