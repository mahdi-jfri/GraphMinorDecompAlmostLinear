module

public import MinorDecomp.Wall.FlatTransAlgoPairTest
public import MinorDecomp.Wram.Incidence
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Searching for a direct terminal extension

The maximal-forest proof used by GSW Lemma 7.1 must consider an
edge between two available terminals as well as paths through nonterminal
components. This pass scans the shared edge-pair encoding and tests its ends.
It returns the first usable edge, or the edge count if none exists.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- Scan edge endpoint pairs for an available independent terminal pair. -/
wram_def flatFindTerminalEdge (testP : ℕ) (ep, m, lp, bp) {
  for i in 0 .. m {
    u := mem[ep + i + i]
    v := mem[ep + i + i + 1]
    yes := testP(lp, bp, u, v)
    if yes { return i }
    u := 0
    v := 0
    yes := 0
  }
  return m
}

/-- All input arrays are preserved. A returned edge below the edge count is
usable, and every earlier edge fails the endpoint test. -/
def flatFindTerminalEdgeSpec (w : ℕ) :
    Spec (List (ℕ × ℕ) × List ℕ × List ℕ) where
  pre := fun (edges, labels, blocked) args => ⨆ (ep : ℕ) (lp : ℕ) (bp : ℕ),
    ⌜args = [ep, edges.length, lp, bp] ∧
      (∀ e ∈ edges, e.1 < labels.length ∧ e.2 < labels.length ∧
        labels.getD e.1 0 ≤ blocked.length ∧ labels.getD e.2 0 ≤ blocked.length) ∧
      edges.length + edges.length < 2 ^ w ∧ blocked.length + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list ep (edgeCells edges) * Assn.list lp labels * Assn.list bp blocked
  post := fun (edges, labels, blocked) args ret => ⨆ (ep : ℕ) (lp : ℕ) (bp : ℕ),
    ⌜args = [ep, edges.length, lp, bp] ∧ ret ≤ edges.length ∧
      (ret < edges.length → FlatAvailablePair labels blocked
        (edges.getD ret (0, 0)).1 (edges.getD ret (0, 0)).2) ∧
      (∀ j < ret, ¬ FlatAvailablePair labels blocked
        (edges.getD j (0, 0)).1 (edges.getD j (0, 0)).2)⌝ *
    Assn.list ep (edgeCells edges) * Assn.list lp labels * Assn.list bp blocked

/-- The edge scan costs at most `180 * edges.length + 40` steps. -/
theorem flatFindTerminalEdge_meets {w : ℕ} {p : Program} {f testP : ℕ}
    (hproc : p.procs[f]? = some (flatFindTerminalEdge testP))
    (htest : Meets w p testP ((flatTestAvailablePairSpec w).withCost fun _ _ => 120)) :
    Meets w p f ((flatFindTerminalEdgeSpec w).withCost fun x _ => 180 * x.1.length + 40) := by
  sep_enter ⟨edges, labels, blocked⟩ with hedges hm hfit hw
  sep_for fun i => ⟨[ep, edges.length, lp, bp, i, 0, 0, 0],
    i ≤ edges.length ∧ (∀ j < i, ¬ FlatAvailablePair labels blocked
      (edges.getD j (0, 0)).1 (edges.getD j (0, 0)).2),
    160 * (edges.length - i) + 10,
    [Assn.list ep (edgeCells edges), Assn.list lp labels, Assn.list bp blocked]⟩
  · have hlen := length_edgeCells edges
    have hmem : edges.getD i (0, 0) ∈ edges := by
      rw [List.getD_eq_getElem edges (0, 0) hhi]
      exact List.getElem_mem hhi
    obtain ⟨hu, hv, hlu, hlv⟩ := hedges _ hmem
    have hU : (edgeCells edges)[i + i]'(by wr_omega) = (edges.getD i (0, 0)).1 :=
      edgeCells_getElem_fst hhi _
    have hV : (edgeCells edges)[i + i + 1]'(by wr_omega) = (edges.getD i (0, 0)).2 :=
      edgeCells_getElem_snd hhi _
    sep_step
    sep_step
    sep_step from (labels, blocked, (edges.getD i (0, 0)).1, (edges.getD i (0, 0)).2)
    subst yes
    sep_step
    · sep_run
      split_ifs at hcond <;> simp_all
    · sep_run
      intro j hj
      rcases Nat.lt_or_ge j i with hlt | hge
      · exact hinv_1 j hlt
      · have heq : j = i := by wr_omega
        subst j
        split_ifs at hcond <;> simp_all
  · sep_run

/-- The module scans direct terminal edges for every column count. -/
def flatTerminalEdgeMod : Module String :=
  ⟨[("flat_find_terminal_edge", fun idx => flatFindTerminalEdge (idx "flat_test_available_pair")),
    ("flat_test_available_pair", fun _ => flatTestAvailablePair)]⟩

/-- Every placing program implements the direct-edge search with its linear cost. -/
theorem flatTerminalEdgeMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : flatTerminalEdgeMod.Placed p idx) :
    Meets w p (idx "flat_find_terminal_edge")
      ((flatFindTerminalEdgeSpec w).withCost fun x _ => 180 * x.1.length + 40) := by
  apply flatFindTerminalEdge_meets
  · exact hp.get (n := "flat_find_terminal_edge")
      (b := fun idx => flatFindTerminalEdge (idx "flat_test_available_pair"))
      (by first | mem_step | simp [flatTerminalEdgeMod])
  · exact flatTestAvailablePair_meets (hp.get (n := "flat_test_available_pair")
      (b := fun _ => flatTestAvailablePair) (by first | mem_step | simp [flatTerminalEdgeMod]))

/-- The direct-edge module is deterministic and has distinct procedure names. -/
theorem flatTerminalEdgeMod_deterministic :
    flatTerminalEdgeMod.NoRand ∧ flatTerminalEdgeMod.names.Nodup := by
  constructor
  · intro pair hmem idx
    simp only [flatTerminalEdgeMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · simp [flatFindTerminalEdge, forRange, forUp, Stmt.NoRand]
    · exact flatTestAvailablePair_noRand
  · decide

end

end MinorDecomp.Wall
