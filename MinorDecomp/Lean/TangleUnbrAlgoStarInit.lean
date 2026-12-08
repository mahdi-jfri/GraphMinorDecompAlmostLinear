module

public import MinorDecomp.Lean.TangleUnbrAlgoStarInitDefs
public import MinorDecomp.Lean.TangleUnbrAlgoStarLoop
import MinorDecomp.Lean.SBDContractHelpers
import MinorDecomp.Wram.FastArithHook

/-!
# Composing the initial-star builder of Lemma 11.4

This procedure builds the labelled tree arrays, runs the verified arena loop,
and writes the final header. The loop owns only the arena and adhesion arrays.
The frame rule retains the rest of the store, and the ownership lemmas
reassemble it before the header-writing call.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

wram_def connChipStarInit (arrayP loopP finishP : ℕ)
    (srcDescP, descP, edgeP, m, labelP, n, singleP, vP, bP, mapP, hdr) {
  z := arrayP(descP, edgeP, m, labelP, n)
  dstDescP := mem[descP + 1]
  ahP := mem[descP + 10]
  alP := mem[descP + 11]
  avP := mem[descP + 18]
  anP := mem[descP + 19]
  globP := mem[descP + 20]
  adh := loopP(srcDescP, dstDescP, ahP, alP, avP, anP, globP, m, singleP, vP, bP, mapP, hdr)
  z := finishP(descP, m, n, adh)
  return 0
}

set_option maxHeartbeats 600000 in
/-- The composed initial-star builder returns its complete stored arrays
and the exact arena invariant, with linear cost in the source and labels. -/
theorem connChipStarInit_meets {w : ℕ} {prog : Program} {f arrayP loopP finishP : ℕ}
    (hp : prog.procs[f]? = some (connChipStarInit arrayP loopP finishP))
    (harray : Meets w prog arrayP ((connChipStarArraysSpec w).withCost
      fun x _ => 550 * x.2.2.1.length + 60 * x.2.2.2.length + 800))
    (hloop : Meets w prog loopP ((connChipStarLoopSpec w).withCost
      fun x _ => 2000 * x.src.toHGraph.size + 300))
    (hfinish : Meets w prog finishP ((connChipStarFinishSpec w).withCost fun _ _ => 150)) :
    Meets w prog f ((connChipStarInitSpec w).withCost fun x _ =>
      2000 * x.loop.src.toHGraph.size + 550 * x.loop.m + 60 * x.vertexLabels.length + 2300) := by
  dsimp only [connChipStarInitSpec,connChipStarInitConditions]
  sep_enter x with hsrc hsrcE hS hA hE hnum hedges htot hadh hlabels hm hN hTE hcapE
    hlabelsV hwArr hcapV hcapI hcapA hw hbuf hd hvd hvm heh hiv hin hep hlp hsp hvp hbp hmp hhdr
  have hSV := connChipStarArrays_structValid (edges := x.edgeLabels) (vertices := x.vertexLabels)
    hS (by wr_omega) hlabelsV
  have hAV := connChipStarArrays_addrsOk hA x.edgeLabels x.vertexLabels
  sep_step from (x.loop.L,x.loop.S,x.edgeLabels,x.vertexLabels)
  sep_apply (sbdAssn_unfold x.loop.L (connChipStarArrays x.loop.S x.edgeLabels x.vertexLabels))
  sep_apply (sbd_list_23_eq x.loop.L)
  have hdesc := hA.descP
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_apply (sbd_list_23_eq x.loop.L).symm
  sep_apply (sbdAssn_unfold x.loop.L (connChipStarArrays x.loop.S x.edgeLabels x.vertexLabels)).symm
  sep_apply (sbdAssn_split_starArena x.loop.L (connChipStarArrays x.loop.S x.edgeLabels x.vertexLabels))
  simp only [connChipStarArenaAssn]
  have hcapTE : x.loop.m+1 < x.loop.S.capTE := by wr_omega
  -- fields of `x.loop.S` preserved by `connChipStarArrays`
  have hE' : (connChipStarArrays x.loop.S x.edgeLabels x.vertexLabels).hg.edgeNext = 0 := hE
  have hnum' : (connChipStarArrays x.loop.S x.edgeLabels x.vertexLabels).hg.numEdges = 0 := hnum
  have htot' : (connChipStarArrays x.loop.S x.edgeLabels x.vertexLabels).hg.totalInc = 0 := htot
  have hadh' : (connChipStarArrays x.loop.S x.edgeLabels x.vertexLabels).adhNext = 1 := hadh
  have hcapE' : x.loop.m ≤ (connChipStarArrays x.loop.S x.edgeLabels x.vertexLabels).hg.capE := hcapE
  have hcapTE' : x.loop.m + 1 < (connChipStarArrays x.loop.S x.edgeLabels x.vertexLabels).capTE := hcapTE
  have hcapV' : x.loop.src.capV ≤ (connChipStarArrays x.loop.S x.edgeLabels x.vertexLabels).hg.capV := hcapV
  have hcapI' : (connChipStarArrays x.loop.S x.edgeLabels x.vertexLabels).hg.incNext +
      connChipStarAdhSum x.loop.src.toHGraph x.loop.m ≤
      (connChipStarArrays x.loop.S x.edgeLabels x.vertexLabels).hg.capI := hcapI
  have hcapA' : 1 + connChipStarAdhSum x.loop.src.toHGraph x.loop.m ≤
      (connChipStarArrays x.loop.S x.edgeLabels x.vertexLabels).capA := hcapA
  have hw' : (connChipStarArrays x.loop.S x.edgeLabels x.vertexLabels).hg.capI +
      (connChipStarArrays x.loop.S x.edgeLabels x.vertexLabels).hg.capE + 3 < 2 ^ w := hw
  sep_step from ({ x.loop with S := connChipStarArrays x.loop.S x.edgeLabels x.vertexLabels } : ConnChipStarLoopIn)
  have hInv : ConnChipStarLoopInv x.prepared q := by assumption
  have hqi : q.i = x.loop.m := by assumption
  have hstore := connChipStarLoopStored_eq hInv
  have hstoredSV := connChipStarLoopStored_structValid hSV hInv
  rcases hInv with ⟨hi,hI,hcN,hcTE,hcA,hcVG,hcV,hcE,hcI,hvg,hlvo,hlbo,hlmo,hframe⟩
  have hInv : ConnChipStarLoopInv x.prepared q :=
    ⟨hi,hI,hcN,hcTE,hcA,hcVG,hcV,hcE,hcI,hvg,hlvo,hlbo,hlmo,hframe⟩
  sep_apply (congrArg (Assn.list x.loop.L.vGlobP) hvg)
  sep_apply (sbdAssn_starArenaUpdated_split x.loop.L
    (connChipStarArrays x.loop.S x.edgeLabels x.vertexLabels) q.S.hg
    q.S.teAdhHead q.S.teAdhLen q.S.aVert q.S.aNext).symm
  sep_apply (congrArg (sbdAssn x.loop.L) hstore.symm)
  have hstoredA : x.loop.L.AddrsOk (connChipStarLoopStored x.prepared q) w :=
    hAV.of_same_caps hcN hcTE hcA hcVG hcV hcE hcI
  have hAdh : q.S.adhNext = 1 + connChipStarAdhSum x.loop.src.toHGraph x.loop.m := by
    simpa only [ConnChipStarInitIn.prepared,hqi] using hI.cursor
  have hfinalN : x.loop.m+1 ≤ (connChipStarLoopStored x.prepared q).capN := by
    change x.loop.m+1 ≤ q.S.capN
    rw [hcN]
    exact hN
  have hfinalTE : x.loop.m+1 ≤ (connChipStarLoopStored x.prepared q).capTE := by
    change x.loop.m+1 ≤ q.S.capTE
    rw [hcTE]
    change x.loop.m+1 ≤ x.loop.S.capTE
    wr_omega
  have hfinalV : x.vertexLabels.length ≤ (connChipStarLoopStored x.prepared q).hg.capV := by
    change x.vertexLabels.length ≤ q.S.hg.capV
    rw [hcV]
    exact hlabelsV
  have hfinalA : q.S.adhNext ≤ (connChipStarLoopStored x.prepared q).capA := hI.structural.adhNext_le
  have hsizeFit : x.loop.m + q.S.adhNext < 2^w := by
    rw [hAdh]
    have hpos := hS.hg_valid.incNext_pos
    wr_omega
  sep_step from (x.loop.L,connChipStarLoopStored x.prepared q,
    x.loop.m,x.vertexLabels.length,q.S.adhNext)
  have hfinal : (x.result q).StructValid := by assumption
  sep_run

end MinorDecomp
