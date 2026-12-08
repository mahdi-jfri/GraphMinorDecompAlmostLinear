module

public import MinorDecomp.Lean.TangleUnbrAlgoPrepareStarSpec
import MinorDecomp.Lean.TangleUnbrAlgoPrepareStarData
import MinorDecomp.Wram.FastArithHook

/-!
# Copying a torso and allocating its initial star

The caller first prepares the independent torso copy. Its inverse vertex
prefix supplies the original labels for the semantic star builder. The
remaining inverse array and the source decomposition are kept by the frame
rule. The separate destination reservation passes unchanged across copying.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

private def sourceAssn (x : ConnChipPrepareStarIn) : Assn :=
  hgAssn x.prep.init.L.hgL x.prep.init.S.hg *
    SBDState.collectAssn x.prep.init.L x.prep.init.S *
    Assn.list x.prep.init.L.hNodeP x.prep.init.S.hNode

set_option maxHeartbeats 600000 in
/-- The composed initialization stage of Lemma 11.4 has linear copying and
star-building cost under its explicit reserved-memory precondition. -/
theorem connChipPrepareStar_meets {w : ℕ} {prog : Program} {f prepareP starP : ℕ}
    (hp : prog.procs[f]? = some (connChipPrepareStar prepareP starP))
    (hprepare : Meets w prog prepareP ((connChipPrepareNextFrameSpec w).withCost fun x _ =>
      1350 * edgeSetWork x.1.init.S.hg.toHGraph x.1.init.C + 2100))
    (hstar : Meets w prog starP ((connChipStarAllocSpec w).withCost fun x _ =>
      2000*x.2.1.loop.src.toHGraph.size + 550*x.2.1.loop.m + 60*x.2.1.vertexLabels.length + 3300)) :
    Meets w prog f ((connChipPrepareStarSpec w).withCost fun x _ =>
      1350*edgeSetWork x.1.prep.init.S.hg.toHGraph x.1.prep.init.C +
      2000*(x.1.prep.init.S.torsoHGraph x.1.prep.init.t).size +
      550*x.1.prep.init.C.length +
      60*(x.1.prep.init.S.hg.toHGraph.edgeVerts x.1.prep.init.C.toFinset).card + 6000) := by
  sep_enter ⟨x,rem⟩
  sep_step from (x.prep,x.starSpace+rem)
  have hStarH : starH = dstH+connChipPrepareSpace x.prep := hstarH
  have hCapV : S'.capV = vLen := h_54.trans h_58.symm
  have hSrcSpace : dstH+hgSpace S'.capV S'.capE S'.capI < 2^w := by
    rwa [h_54,h_55,h_56]
  have hDstSpace : starH+x.starSpace < 2^w := by rwa [hStarH]
  have hw28 : 28 < 2^w := by
    dsimp only [ConnChipPrepareStarIn.starSpace,sbdSpace,hgSpace] at hDstSpace
    wr_omega
  have hCLen := (connChipTorsoEdges_facts h_19 h_20 h_21 h_22).2.2
  have hCWord : cPtr+x.prep.init.C.length < 2^w := by
    rw [h_24,hCLen]
    exact lt_of_le_of_lt (Nat.add_le_add_left h_25 _) h_45
  have hVWord : vOutP+vOut'.length < 2^w := by rwa [h_60]
  have hBWord : bdOutP+bdOut'.length < 2^w := by rwa [h_61]
  have hBuf : (x.prep.init.S.torsoHGraph x.prep.init.t).size ≤ x.vertices.length ∧
      (x.prep.init.S.torsoHGraph x.prep.init.t).size ≤ bdOut'.length ∧
      (x.prep.init.S.torsoHGraph x.prep.init.t).size ≤ x.mapped.length :=
    ⟨h_8, by rwa [h_61], h_10⟩
  have hData := x.starInput_semantic (copy := S') (vs := vOut') (bd := bdOut')
    (copyH := dstH) (starH := starH) h_30 h_27 h_32 h_31 h_64 h_62 h_63 h_58
    h_66 h_65 h_1 h_2 h_3 h (by wr_omega) (by wr_omega) h_5
  have hCond := x.starInput_conditions (copy := S') (vs := vOut') (bd := bdOut')
    (copyH := dstH) (starH := starH) h_51 h_64 h_67 hCapV h_69
    (by wr_omega) h_1 h_2 h_3 (h_58 ▸ h_4) h_6 h_7 hBuf hSrcSpace hDstSpace h_18 h_12 h_13
    ⟨hCWord,hVWord,h_14,h_15,hBWord,h_16,h_17⟩
  have hLayout : mkHGLayout dstH (x.prep.init.S.hg.toHGraph.edgeVerts x.prep.init.C.toFinset).card
      (2*(x.prep.init.C.length+1)) x.prep.init.dstCapI =
      mkHGLayout dstH S'.capV S'.capE S'.capI := by rw [h_54,h_55,h_56]
  have hSplit : Assn.list vOutP vOut' = Assn.list vOutP (vOut'.take vLen) *
      Assn.list (vOutP+vLen) (vOut'.drop vLen) := by
    conv_lhs => rw [← List.take_append_drop vLen vOut']
    rw [Assn.list_append,List.length_take,Nat.min_eq_left h_67]
  sep_apply (congrArg (fun L => hgAssn L S') hLayout)
  have hTankAddr :
      [x.prep.init.L.hgL.descP,x.prep.init.L.nParEdgeP,x.prep.init.L.nEdgeHeadP,
        x.prep.init.L.hEdgeP,x.prep.init.L.hNextP,x.prep.init.L.hTorsoEP,x.prep.init.L.hNodeP,
        x.prep.init.t,cPtr,vOutP,bdOutP,outHdr,dstH,x.prep.init.r].getD 12 0 +
        connChipPrepareSpace x.prep = starH := by
    change dstH+connChipPrepareSpace x.prep = starH
    exact hStarH.symm
  sep_apply (congrArg (fun h => Assn.tank h (x.starSpace+rem)) hTankAddr)
  sep_apply (show Assn.tank starH (x.starSpace+rem) =
    Assn.tank starH (sbdSpace
      (x.starInput S' vOut' bdOut' vLen dstH starH).loop.S.capN
      (x.starInput S' vOut' bdOut' vLen dstH starH).loop.S.capTE
      (x.starInput S' vOut' bdOut' vLen dstH starH).loop.S.capA
      (x.starInput S' vOut' bdOut' vLen dstH starH).loop.S.hg.capV
      (x.starInput S' vOut' bdOut' vLen dstH starH).loop.S.hg.capE
      (x.starInput S' vOut' bdOut' vLen dstH starH).loop.S.hg.capI
      0+rem) from rfl)
  have hcvg : (x.starInput S' vOut' bdOut' vLen dstH starH).loop.S.capVG = x.capVG := rfl
  have hgmW : x.gmP + (x.starInput S' vOut' bdOut' vLen dstH starH).loop.S.capVG < 2^w := h_18
  have hPrefixLen : vLen = (x.starInput S' vOut' bdOut' vLen dstH starH).vertexLabels.length := by
    change vLen = (vOut'.take vLen).length
    rw [List.length_take,Nat.min_eq_left h_67]
  have hDstSpace' : starH + sbdSpace
      (x.starInput S' vOut' bdOut' vLen dstH starH).loop.S.capN
      (x.starInput S' vOut' bdOut' vLen dstH starH).loop.S.capTE
      (x.starInput S' vOut' bdOut' vLen dstH starH).loop.S.capA
      (x.starInput S' vOut' bdOut' vLen dstH starH).loop.S.hg.capV
      (x.starInput S' vOut' bdOut' vLen dstH starH).loop.S.hg.capE
      (x.starInput S' vOut' bdOut' vLen dstH starH).loop.S.hg.capI 0 < 2 ^ w := hDstSpace
  sep_apply hSplit
  sep_apply (show hgAssn x.prep.init.L.hgL x.prep.init.S.hg *
    SBDState.collectAssn x.prep.init.L x.prep.init.S *
    Assn.list x.prep.init.L.hNodeP x.prep.init.S.hNode = sourceAssn x from rfl)
  sep_step
  sep_step from (x.prep.init.S.torsoHGraph x.prep.init.t,
    x.starInput S' vOut' bdOut' vLen dstH starH,rem)
  sep_apply (show sourceAssn x = hgAssn x.prep.init.L.hgL x.prep.init.S.hg *
    SBDState.collectAssn x.prep.init.L x.prep.init.S *
    Assn.list x.prep.init.L.hNodeP x.prep.init.S.hNode from rfl)
  rw [hStarH] at *
  refine SE.ret (EvalsTo.reg 28) rfl rfl ?_
  sep_exists cPtr, vOutP, bdOutP, outHdr, dstH, singleP, verticesP, mappedP, starHdr,
    S', vOut', bdOut', vLen, bdLen
  · simp only [Expr.size,ConnChipPrepareStarIn.starInput,List.length_take,
      h_69,h_58]
    wr_omega
  · dsimp [argRegs]; assumption

end MinorDecomp
