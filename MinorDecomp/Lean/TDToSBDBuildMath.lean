module

public import MinorDecomp.Lean.TDToSBDLoop
public import MinorDecomp.Lean.TDToSBDStore
import MinorDecomp.Wram.FastArithHook

/-!
# The room that the builder of Main Lemma 4.2 needs

The split loop of the builder needs room in the store for all splits (`LoopCaps`). The edges
split off at the branching nodes have at most `2N + k a` vertices in all, when each adhesion of
`T` has at most `a` vertices (`remW_wB_le`), and there are at most `N + k` items. So the room
`buildRoom N k a = 3N + k (a + 1)` bounds both, and `loopCaps_star` shows that the star has room
for all splits when the capacities exceed the star by this room.
-/

public section

open Finset

namespace MinorDecomp

/-- The room for all splits: `3N + k (a + 1)`, for `N` hyperedges, `k` nodes of `T`, and
adhesions of `T` of at most `a` vertices. -/
@[expose] def buildRoom (N k a : ℕ) : ℕ := 3 * N + k * (a + 1)

/-- The capacities that the builder needs, for `N` hyperedges, `n` vertices, `k` nodes of `T`,
and adhesions of `T` of at most `a` vertices. -/
structure BuildCaps (N n k a capN capTE capA capV capE capI capVG : ℕ) : Prop where
  capN : N + k + 2 ≤ capN
  capTE : N + k + 2 ≤ capTE
  capA : 2 * N + 1 + buildRoom N k a ≤ capA
  capV : n + 2 * buildRoom N k a ≤ capV
  capE : N + buildRoom N k a + 2 * k ≤ capE
  capI : 1 + 2 * N + 3 * buildRoom N k a ≤ capI
  capVG : n ≤ capVG

/-- The capacities fit in a word of `w` bits, with room for the counters of the store. -/
structure BuildWords (w N k a capN capTE capA capV capE capI : ℕ) : Prop where
  wN : capN < 2 ^ w
  wTE : 2 * capTE < 2 ^ w
  wA : capA < 2 ^ w
  wV : capV + 1 < 2 ^ w
  wNE : N + 2 * k + 4 < 2 ^ w
  wTI : 2 * N + 3 * buildRoom N k a < 2 ^ w
  wI : capI + buildRoom N k a + 3 < 2 ^ w
  wEI : capE + capI + 3 < 2 ^ w
  wNS : 3 * N + 2 * buildRoom N k a + 3 < 2 ^ w

namespace LeafCtx

variable {G : Graph} {X : LeafCtx}

/-- **The star has room for all splits.** -/
theorem loopCaps_star (hG : G.IsValid) (hD : X.D.IsTreeDecomposition G) (hN : X.N = G.n + G.m)
    (hatt : ∀ e < X.N, (HGraph.ofGraphNat G).inc e ⊆ X.D.bag (X.att e)) {a : ℕ}
    (hadh : ∀ s t : Fin X.D.k, X.D.tree.Adj s t → (X.D.bag s ∩ X.D.bag t).card ≤ a)
    (c : Fin X.D.k) {w capN capTE capA capV capE capI capVG : ℕ}
    (hcap : BuildCaps X.N G.n X.D.k a capN capTE capA capV capE capI capVG)
    (hw : BuildWords w X.N X.D.k a capN capTE capA capV capE capI)
    {hg : HGState} {aH aL aV aN : List ℕ}
    (hout : StarHGOut G (emptySBDState capN capTE capA capV capE capI capVG).hg hg aH aL aV aN
      (1 + bdSum G (G.n + G.m))) :
    LoopCaps G X c w (buildRoom X.N X.D.k a)
      (starFin (emptySBDState capN capTE capA capV capE capI capVG) G hg aH aL aV aN) := by
  have hW := X.remW_wB_le (c := c) hG hD hN hatt hadh
  have hbs := bdSum_le G (G.n + G.m)
  have hka : X.D.k * a ≤ X.D.k * (a + 1) := Nat.mul_le_mul_left _ (Nat.le_succ a)
  have hk1 : X.D.k ≤ X.D.k * (a + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos a)
  have h1 := hout.capV
  have h2 := hout.capE
  have h3 := hout.capI
  have h4 := hout.edgeNext
  have h5 := hout.incNext
  have h6 := hout.totalInc
  have h7 := hout.numEdges
  simp only [emptySBDState, emptyHGState] at h1 h2 h3 h5
  have hns : (starFin (emptySBDState capN capTE capA capV capE capI capVG) G hg aH aL aV
      aN).nSize.getD 0 0 = G.n + G.m + bdSum G (G.n + G.m) := by
    simp only [starFin, starArr, emptySBDState]
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simp; have := hcap.capN; wr_omega),
      Option.getD_some]
  have := hcap.capN; have := hcap.capTE; have := hcap.capA; have := hcap.capV
  have := hcap.capE; have := hcap.capI
  have := hw.wN; have := hw.wTE; have := hw.wA; have := hw.wV; have := hw.wNE; have := hw.wTI
  have := hw.wI; have := hw.wNS
  unfold buildRoom at *
  refine ⟨by wr_omega, by wr_omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (try rw [hns])
  all_goals (try simp only [starFin, starArr, emptySBDState])
  all_goals wr_omega

/-- **The work of the split loop** is at most the room, whatever the center. -/
theorem remW_cost_le (hG : G.IsValid) (hD : X.D.IsTreeDecomposition G) (hN : X.N = G.n + G.m)
    (hatt : ∀ e < X.N, (HGraph.ofGraphNat G).inc e ⊆ X.D.bag (X.att e)) {a : ℕ}
    (hadh : ∀ s t : Fin X.D.k, X.D.tree.Adj s t → (X.D.bag s ∩ X.D.bag t).card ≤ a)
    (c : Fin X.D.k) :
    X.remW c (fun b => X.wB G b + (X.kidsI b).card) X.D.k ≤ buildRoom X.N X.D.k a := by
  rw [remW_add (X.wB G) (fun b => (X.kidsI b).card)]
  have h1 := X.remW_wB_le (c := c) hG hD hN hatt hadh
  have h2 := X.remW_kids_le (c := c)
  unfold buildRoom
  rw [Nat.mul_succ]
  wr_omega

end LeafCtx

end MinorDecomp
