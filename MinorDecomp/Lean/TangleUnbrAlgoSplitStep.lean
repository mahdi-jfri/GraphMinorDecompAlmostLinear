module

public import MinorDecomp.Lean.TangleUnbrAlgoSplitStepDefs
import MinorDecomp.Lean.TangleUnbrAlgoSplitData
import MinorDecomp.Wram.FastArithHook

/-!
# Correctness of the stored split and local-label update

The caller saves the new tree-edge index, invokes the verified stored split,
and reads its two actual boundary arena labels. The existing split relation
supplies their bounds and the moved-prefix properties. The label update
then preserves the stored decomposition by the frame rule.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

set_option maxHeartbeats 600000 in
/-- The stored split and its local-label maintenance take linear selected
incidence work, using exactly the existing split postcondition. -/
theorem connChipSplitStep_meets {w : ℕ} {prog : Program} {f splitP labelsP : ℕ}
    (hp : prog.procs[f]? = some (connChipSplitStep splitP labelsP))
    (hsplit : Meets w prog splitP ((sbdSplitSpec w).withCost fun x _ =>
      1700*edgeSetWork x.2.2.1.hg.toHGraph x.2.2.2.2.1+2200))
    (hlabels : Meets w prog labelsP ((connChipSplitLabelsSpec w).withCost fun x _ => 100*x.n+250)) :
    Meets w prog f ((connChipSplitStepSpec w).withCost fun x _ =>
      1700*edgeSetWork x.S.hg.toHGraph x.C+100*x.C.length+3200) := by
  sep_enter x with hParent hChild hReverse hpWord hcWord hrWord
  have hVA : x.S.ValidAdh x.G := by assumption
  have hAddrs : x.L.AddrsOk x.S w := by assumption
  have hDesc := hAddrs.descP
  have hHdr := hAddrs.hdrP
  have hLenDesc : x.L.descList.length = 23 := rfl
  sep_apply (sbdAssn_unfold x.L x.S)
  sep_step
  change hdrP = x.L.hdrP at hhdrP
  subst hdrP
  sep_step
  change teNew = x.S.teNext at hteNew
  subst teNew
  sep_step
  change hTorsoEP = x.L.hTorsoEP at hhTorsoEP
  subst hTorsoEP
  sep_apply (sbdAssn_unfold x.L x.S).symm
  sep_step from x.splitInput
  dsimp only [ConnChipSplitStepIn.splitInput] at *
  have hSp : IsSplitState x.S S' x.t x.C mapOut' := h_4
  have hNewAddrs : x.L.AddrsOk S' w := h_65
  have hRoom : x.S.teNext+1 ≤ x.S.capTE := by assumption
  have hArenaLen := hSp.struct'.len_hTorsoE
  have hArenaWord := hNewAddrs.hTorsoEP
  have hParIndex : x.S.teNext+x.S.teNext < S'.hTorsoE.length := by
    rw [hArenaLen,hSp.capTE_eq]
    wr_omega
  have hChildIndex : x.S.teNext+x.S.teNext+1 < S'.hTorsoE.length := by
    rw [hArenaLen,hSp.capTE_eq]
    wr_omega
  sep_apply (sbdAssn_unfold x.L S')
  sep_apply (sbdEdgeAssn_unfold x.L S')
  sep_step
  sep_step
  have hParentLabel : parentArena = S'.hTorsoE.getD (2*x.S.teNext) 0 := by
    rw [Nat.two_mul,List.getD_eq_getElem _ _ hParIndex]
    exact hparentArena
  have hChildLabel : childArena = S'.hTorsoE.getD (2*x.S.teNext+1) 0 := by
    rw [Nat.two_mul,List.getD_eq_getElem _ _ hChildIndex]
    exact hchildArena
  have hBoundary := connChipSplit_boundary_labels hSp
  have hReverseCap : S'.hg.capE ≤ x.reverse.length := h_49.trans_le hReverse
  have hParentBound : parentArena < x.reverse.length := by
    rw [hParentLabel]
    exact hBoundary.1.trans_le hReverseCap
  have hChildBound : childArena < x.reverse.length := by
    rw [hChildLabel]
    exact hBoundary.2.1.trans_le hReverseCap
  have hMovedBounds : ∀ i < x.C.length, mapOut'.getD i 0 < x.reverse.length := by
    intro i hi
    exact (connChipSplit_moved_labels hVA.1 hSp hi).1.trans_le hReverseCap
  have hMapLen : x.C.length ≤ mapOut'.length := by rwa [h_64]
  have hMapWord : moP+mapOut'.length < 2^w := by rwa [h_64]
  have hnWord : x.C.length+1 < 2^w := by wr_omega
  have hNodup := connChipSplit_moved_nodup hVA.1 hSp hMapLen
  sep_apply (sbdEdgeAssn_unfold x.L S').symm
  sep_apply (sbdAssn_unfold x.L S').symm
  sep_step from (ConnChipSplitLabelsIn.mk x.parent x.child x.reverse mapOut' x.C.length
    x.parentLocal parentArena childArena)
  rw [hParentLabel,hChildLabel] at *
  refine SE.ret (EvalsTo.reg 19) rfl rfl ?_
  sep_exists cP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P,
    parentP, childP, reverseP, S', vOut', bdOut', gBdOut', touched', mapOut',
    a0', a1', b0', b1', c0', c1'
  simp only [Expr.size]
  wr_omega
  -- register 19 holds `result = x.S.nodeNext`
  exact hresult

end MinorDecomp
