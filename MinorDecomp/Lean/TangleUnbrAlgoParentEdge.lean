module

public import MinorDecomp.Lean.TangleUnbrAlgoTorsoEdges
import MinorDecomp.Wram.FastArithHook

/-!
# Looking up a torso's parent edge in the arena

The full torso collector of Lemma 11.4 reuses `dwCollect` and appends the
parent edge. This procedure finds that arena edge by reading the parent tree
edge, testing its two endpoints, and reading its torso-edge label.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

wram_def connChipParentEdge (parP, nodeP, torsoP, t) {
  pe := mem[parP + t]
  h := 2 * pe
  u := mem[nodeP + h]
  if u == t { return mem[torsoP + h] }
  return mem[torsoP + h + 1]
}

/-- A non-root active node has a parent half-edge. Only the parent array,
endpoint array and arena edge-label array are read and preserved. -/
def connChipParentEdgeSpec (w : ℕ) : Spec (HGraph ℕ ℕ × SBDLayout × SBDState × ℕ) where
  pre := fun (G,L,S,t) args =>
    ⌜args = [L.nParEdgeP, L.hNodeP, L.hTorsoEP, t] ∧ S.Valid G ∧ t < S.capN ∧
      S.nActive.getD t 0 = 1 ∧ t ≠ S.root ∧ L.AddrsOk S w⌝ *
    Assn.list L.nParEdgeP S.nParEdge * Assn.list L.hNodeP S.hNode * Assn.list L.hTorsoEP S.hTorsoE
  post := fun (_,L,S,t) args result =>
    ⌜args = [L.nParEdgeP, L.hNodeP, L.hTorsoEP, t] ∧
      result = S.hTorsoE.getD (connChipParentHalf S t) 0⌝ *
    Assn.list L.nParEdgeP S.nParEdge * Assn.list L.hNodeP S.hNode * Assn.list L.hTorsoEP S.hTorsoE

/-- The parent arena-edge lookup takes at most sixty steps. -/
theorem connChipParentEdge_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some connChipParentEdge) :
    Meets w prog f ((connChipParentEdgeSpec w).withCost fun _ _ => 60) := by
  sep_enter ⟨G,L,S,t⟩ with hV ht ha hroot hAd
  let x : S.ActiveNode := ⟨t, ht, ha⟩
  have hte := (hV.par_nonroot x hroot).1
  have hteB := hte.2.1
  change S.nParEdge.getD t 0 < S.teNext at hteB
  have hcap := hV.teNext_le
  have hparLen := hV.len_nParEdge
  have hnodeLen := hV.len_hNode
  have htorsoLen := hV.len_hTorsoE
  have hparA := hAd.nParEdgeP
  have hnodeA := hAd.hNodeP
  have htorsoA := hAd.hTorsoEP
  have hw2 : 2 < 2 ^ w := by have hpos := hV.teNext_pos; wr_omega
  have h0 : 2 * S.nParEdge.getD t 0 < 2 * S.capTE := by wr_omega
  have h1 : 2 * S.nParEdge.getD t 0 + 1 < 2 * S.capTE := by wr_omega
  sep_step
  rw [List.getElem_eq_getD 0] at hpe
  subst pe
  sep_step
  sep_step
  rw [List.getElem_eq_getD 0, hh] at hu
  sep_step
  · have hparent : connChipParentHalf S t = 2 * S.nParEdge.getD t 0 := by
      simp only [connChipParentHalf]
      exact ite_eq_left (by wr_omega)
    sep_run
  · have hparent : connChipParentHalf S t = 2 * S.nParEdge.getD t 0 + 1 := by
      simp only [connChipParentHalf]
      exact ite_eq_right (by wr_omega)
    sep_run

end MinorDecomp
