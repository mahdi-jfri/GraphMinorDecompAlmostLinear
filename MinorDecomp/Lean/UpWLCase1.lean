module

public import MinorDecomp.Lean.SBDContract
public import MinorDecomp.Lean.SmallAdhesionTree
import MinorDecomp.Wram.FastArithHook

/-!
# Case 1 of Main Lemma 4.4 as a program

In Case 1 the parent `p` of the node `t` has a small torso, and the loop
contracts `t` into `p`. The program `upCase1` reads the parent edge `te` of `t` and its two
half-edges, and calls the directed form of Lemma 8.1 (`sbdContractInto`) with `t` as the node
that is absorbed, so that the merged node keeps the number of `p`. Its cost is
`700 ‖torso(t)‖ + O(1)`: the torso of `t` is paid for once, since `t` disappears.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- **Case 1 of Main Lemma 4.4.** Contract `t` into its parent. -/
wram_def upCase1 (intoP : ℕ) (sbdDescP, t, tcP, o2P) {
  nParP := mem[sbdDescP + 7]
  hNodeP := mem[sbdDescP + 12]
  te := mem[nParP + t]
  h0 := 2 * te
  h1 := h0 + 1
  a := mem[hNodeP + h0]
  if a == t {
    b := mem[hNodeP + h1]
    z := intoP(sbdDescP, te, t, b, h0, h1, tcP, o2P)
  } else {
    z := intoP(sbdDescP, te, t, a, h1, h0, tcP, o2P)
  }
  return 0
}

/-- The input of `upCase1`: the store `S`, the node `t` and the scratch list `tc` of
Lemma 8.1. -/
structure UpC1In where
  G : HGraph ℕ ℕ
  L : SBDLayout
  S : SBDState
  t : ℕ
  tc : List ℕ

/-- **Case 1 of Main Lemma 4.4.** For an internal node `t` other than the root whose parent `p`
is internal, with room in the store for the torso of `t`, `upCase1` contracts `t` into `p` along
the parent edge of `t` (`IsContractedState`). -/
@[expose] def upCase1Spec (w : ℕ) : Spec UpC1In where
  pre := fun x args => ⨆ (tcP : ℕ) (o2P : ℕ) (a0 : ℕ) (a1 : ℕ),
    ⌜args = [x.L.descP, x.t, tcP, o2P] ∧ x.S.ValidAdh x.G ∧ x.t < x.S.capN ∧
      x.S.nActive.getD x.t 0 = 1 ∧ x.t ≠ x.S.root ∧ x.S.nIsLeaf.getD x.t 0 = 0 ∧
      x.S.nIsLeaf.getD (x.S.parNode x.t) 0 = 0 ∧
      x.S.vNext + x.S.nSize.getD x.t 0 ≤ x.S.hg.capV ∧
      x.S.hg.edgeNext + x.S.nDeg.getD x.t 0 ≤ x.S.hg.capE ∧
      x.S.hg.incNext + x.S.nSize.getD x.t 0 ≤ x.S.hg.capI ∧
      x.S.nSize.getD x.t 0 ≤ x.tc.length ∧
      x.S.vNext + x.S.nSize.getD x.t 0 + 1 < 2 ^ w ∧
      x.S.hg.numEdges + 2 < 2 ^ w ∧
      x.S.hg.totalInc + x.S.nSize.getD x.t 0 < 2 ^ w ∧
      (∀ lv < x.S.hg.capV, x.S.hg.vDeg.getD lv 0 + x.S.nDeg.getD x.t 0 < 2 ^ w) ∧
      x.S.nSize.getD x.t 0 + x.S.nSize.getD (x.S.parNode x.t) 0 < 2 ^ w ∧
      x.S.nSize.getD x.t 0 + 1 < 2 ^ w ∧
      x.L.AddrsOk x.S w ∧ tcP + x.tc.length < 2 ^ w ∧ o2P + 2 < 2 ^ w⌝ *
    sbdAssn x.L x.S * Assn.list tcP x.tc * (o2P ↦ a0) * (o2P + 1 ↦ a1)
  post := fun x args r =>
    ⨆ (tcP : ℕ) (o2P : ℕ) (S' : SBDState) (tc' : List ℕ) (b0 : ℕ) (b1 : ℕ),
    ⌜args = [x.L.descP, x.t, tcP, o2P] ∧ r = 0 ∧ tc'.length = x.tc.length ∧
      IsContractedState x.S S' (x.S.nParEdge.getD x.t 0) x.t (x.S.parNode x.t) ∧
      S'.ValidAdh x.G ∧
      S'.hg.capV = x.S.hg.capV ∧ S'.hg.capE = x.S.hg.capE ∧ S'.hg.capI = x.S.hg.capI ∧
      S'.vNext ≤ x.S.vNext + x.S.nSize.getD x.t 0 ∧
      S'.hg.edgeNext ≤ x.S.hg.edgeNext + x.S.nDeg.getD x.t 0 ∧
      S'.hg.incNext ≤ x.S.hg.incNext + x.S.nSize.getD x.t 0 ∧
      S'.hg.numEdges ≤ x.S.hg.numEdges ∧ S'.hg.totalInc ≤ x.S.hg.totalInc ∧
      x.L.AddrsOk S' w⌝ *
    sbdAssn x.L S' * Assn.list tcP tc' * (o2P ↦ b0) * (o2P + 1 ↦ b1)

set_option maxHeartbeats 1600000 in
theorem upCase1_meets {w : ℕ} {p : Program} {f intoP : ℕ}
    (hp : p.procs[f]? = some (upCase1 intoP))
    (hinto : Meets w p intoP ((sbdContractIntoSpec w).withCost fun x _ =>
      700 * x.2.2.1.nSize.getD x.2.2.2.2.1 0 + 1100)) :
    Meets w p f ((upCase1Spec w).withCost fun x _ => 700 * x.S.nSize.getD x.t 0 + 1200) := by
  sep_enter ⟨G, L, S, t, tc⟩ with hVA ht_lt ht_act htr ht_int hp_int hvC heC hiC htcC hvW hnW htW
    hdW hsW hs1W hAd htcP ho2P
  have hV := hVA.1
  let tN : S.ActiveNode := ⟨t, ht_lt, ht_act⟩
  obtain ⟨pN, hpN, -, -, hte, hends⟩ := hV.parNode_spec tN htr
  have hteN := hV.teNext_le
  have hte_lt : S.nParEdge.getD t 0 < S.teNext := hte.2.1
  have hlP := hV.len_nParEdge
  have hlN := hV.len_hNode
  have hte_g : S.nParEdge[t]'(by rw [hlP]; exact ht_lt) = S.nParEdge.getD t 0 :=
    (List.getD_eq_getElem _ _ _).symm
  have h0_g : S.hNode[2 * S.nParEdge.getD t 0]'(by rw [hlN]; wr_omega) =
      S.hNode.getD (2 * S.nParEdge.getD t 0) 0 := (List.getD_eq_getElem _ _ _).symm
  have h1_g : S.hNode[2 * S.nParEdge.getD t 0 + 1]'(by rw [hlN]; wr_omega) =
      S.hNode.getD (2 * S.nParEdge.getD t 0 + 1) 0 := (List.getD_eq_getElem _ _ _).symm
  have hD := hAd.descP; have hHN := hAd.hNodeP; have hHP := hAd.nParEdgeP
  have hpar : S.parNode t = if S.hNode.getD (2 * S.nParEdge.getD t 0) 0 = t then
      S.hNode.getD (2 * S.nParEdge.getD t 0 + 1) 0 else S.hNode.getD (2 * S.nParEdge.getD t 0) 0 :=
    rfl
  sep_apply (sbdAssn_unfold L S)
  sep_apply (sbdNodeAssn_unfold L S)
  sep_apply (sbdEdgeAssn_unfold L S)
  sep_apply (sbd_list_23_eq L)
  sep_step; sep_step
  sep_apply (sbd_list_23_eq L).symm
  sep_step; rw [hte_g] at *; try subst te
  sep_step; try subst h0
  sep_step; try subst h1
  sep_step; rw [h0_g] at *; try subst a
  sep_step
  · -- The half-edge `2 te` is at `t`.
    have ha' : S.hNode.getD (2 * S.nParEdge.getD t 0) 0 = t := by simpa using hcond
    rw [ite_eq_left ha'] at hpar
    sep_step
    sep_step; rw [h1_g] at *; try subst b
    sep_apply (sbdEdgeAssn_unfold L S).symm
    sep_apply (sbdNodeAssn_unfold L S).symm
    sep_apply (sbdAssn_unfold L S).symm
    rw [← hpar] at *
    sep_step from (G, L, S, S.nParEdge.getD t 0, t, S.parNode t, 2 * S.nParEdge.getD t 0,
      2 * S.nParEdge.getD t 0 + 1, tc)
    sep_run
    unfold SBDState.parNode SBDState.otherEnd
    rw [ite_eq_left ha']
  · -- The half-edge `2 te + 1` is at `t`.
    have ha' : S.hNode.getD (2 * S.nParEdge.getD t 0) 0 ≠ t := by simpa using hcond
    rw [ite_eq_right ha'] at hpar
    have h1t : S.hNode.getD (2 * S.nParEdge.getD t 0 + 1) 0 = t := by
      rcases hends with ⟨h0, -⟩ | ⟨-, h1⟩
      · exact absurd h0 ha'
      · exact h1
    sep_apply (sbdEdgeAssn_unfold L S).symm
    sep_apply (sbdNodeAssn_unfold L S).symm
    sep_apply (sbdAssn_unfold L S).symm
    rw [← hpar] at *
    sep_step from (G, L, S, S.nParEdge.getD t 0, t, S.parNode t, 2 * S.nParEdge.getD t 0 + 1,
      2 * S.nParEdge.getD t 0, tc)
    sep_run

end MinorDecomp
