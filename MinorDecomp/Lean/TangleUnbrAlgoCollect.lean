module

public import MinorDecomp.Lean.TangleUnbrAlgoParentEdge
import MinorDecomp.Wram.FastArithHook

/-!
# Collecting the full torso before local initialization

The initialization in Lemma 11.4 needs the torso's edge list. The existing
collector writes the child edges. This wrapper appends the parent arena edge
when the node is not the root, preserving every source array.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

wram_def connChipCollectTorso (collectP parentP : ℕ)
    (parP, headP, edgeP, nextP, torsoP, nodeP, t, out) {
  n := collectP(parP, headP, edgeP, nextP, torsoP, t, out)
  pe := mem[parP + t]
  if pe == 0 { return n }
  e := parentP(parP, nodeP, torsoP, t)
  mem[out + n] := e
  result := n + 1
  return result
}

/-- A buffer as long as the node's half-edge list receives every torso edge.
The returned prefix is the duplicate-free full list proved in `connChipTorsoEdges_facts`. -/
def connChipCollectTorsoSpec (w : ℕ) : Spec SBDState.DwCollectIn where
  pre x args := ⨆ (out : ℕ),
    ⌜args = [x.L.nParEdgeP, x.L.nEdgeHeadP, x.L.hEdgeP, x.L.hNextP, x.L.hTorsoEP,
        x.L.hNodeP, x.y, out] ∧ x.S.Valid x.G ∧ x.y < x.S.capN ∧
      x.S.nActive.getD x.y 0 = 1 ∧ x.S.nIsLeaf.getD x.y 0 = 0 ∧
      (x.S.nodeHalfEdges x.y).length ≤ x.A0.length ∧ x.L.AddrsOk x.S w ∧
      out + x.A0.length < 2 ^ w⌝ *
    Assn.list out x.A0 * SBDState.collectAssn x.L x.S * Assn.list x.L.hNodeP x.S.hNode
  post x args result := ⨆ (out : ℕ) (A : List ℕ),
    ⌜args = [x.L.nParEdgeP, x.L.nEdgeHeadP, x.L.hEdgeP, x.L.hNextP, x.L.hTorsoEP,
        x.L.hNodeP, x.y, out] ∧ result = (connChipTorsoEdges x.S x.y).length ∧
      A.take result = connChipTorsoEdges x.S x.y ∧ A.length = x.A0.length⌝ *
    Assn.list out A * SBDState.collectAssn x.L x.S * Assn.list x.L.hNodeP x.S.hNode

/-- Collecting the complete torso costs at most `50 deg(t)+200` steps,
including the existing child collector and the constant parent lookup. -/
theorem connChipCollectTorso_meets {w : ℕ} {prog : Program} {f collectP parentP : ℕ}
    (hp : prog.procs[f]? = some (connChipCollectTorso collectP parentP))
    (hc : Meets w prog collectP ((SBDState.dwCollectSpec w).withCost fun x _ =>
      50 * (x.S.nodeHalfEdges x.y).length + 30))
    (hparent : Meets w prog parentP ((connChipParentEdgeSpec w).withCost fun _ _ => 60)) :
    Meets w prog f ((connChipCollectTorsoSpec w).withCost fun x _ =>
      50 * (x.S.nodeHalfEdges x.y).length + 200) := by
  sep_enter ⟨G,L,S,t,A0⟩ with hV ht ha hi hlenA hAd hout
  have hparLen := hV.len_nParEdge
  have hparA := hAd.nParEdgeP
  have hfull := connChipTorsoEdges_facts hV ht ha hi
  sep_step from (SBDState.DwCollectIn.mk G L S t A0) with hlen hpref hn
  sep_apply (SBDState.collectAssn_unfold L S)
  sep_step
  rw [List.getElem_eq_getD 0] at hpe
  sep_step
  · have hzero : S.nParEdge.getD t 0 = 0 := by wr_omega
    have hlist : connChipTorsoEdges S t = S.childArena t := by simp only [connChipTorsoEdges, hzero, ↓reduceIte]
    sep_apply (SBDState.collectAssn_unfold L S).symm
    sep_run
  · have hnzero : S.nParEdge.getD t 0 ≠ 0 := by wr_omega
    have hroot : t ≠ S.root := by intro h; have := hV.par_root; rw [← h] at this; wr_omega
    have hlist : connChipTorsoEdges S t = S.childArena t ++
        [S.hTorsoE.getD (connChipParentHalf S t) 0] := by
      simp only [connChipTorsoEdges, hnzero, ↓reduceIte]
    have hchildLen : (S.childArena t).length + 1 = (S.nodeHalfEdges t).length := by
      simpa only [hlist, List.length_append, List.length_singleton] using hfull.2.2
    have hnlt : n < A.length := by wr_omega
    sep_step
    sep_step from (G,L,S,t) with he
    have htake : (A.set n e).take (n + 1) = connChipTorsoEdges S t := by
      rw [List.take_add_one, List.getElem?_set_self hnlt, Option.toList_some,
        List.take_set_of_le (le_refl n), hn, hpref, he, hlist]
    have hnfull : n + 1 = (connChipTorsoEdges S t).length := by
      rw [hlist, List.length_append, List.length_singleton]
      wr_omega
    sep_apply (SBDState.collectAssn_unfold L S).symm
    sep_run

end MinorDecomp
