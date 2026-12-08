module

public import MinorDecomp.Lean.TangleUnbrAlgoPrepare
public import MinorDecomp.Lean.TangleUnbrAlgoHGEnd
import MinorDecomp.Wram.FastArithHook

/-!
# Continuing allocation after the independent torso copy

This entry collects and copies the selected torso with the verified
preparation procedure, then queries the end of its canonical allocation.
Its postcondition retains the actual labels, unbreakability, and rank and
also records compact vertex indices and exact source-torso size. The unused
tank starts at the returned address, ready for initial-star allocation.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

wram_def connChipPrepareNext (prepareP endP : ℕ)
    (descP, parP, headP, edgeP, nextP, torsoP, nodeP, t, cPtr, vOut, bdOut, outHdr, dstH, r) {
  copy := prepareP(descP, parP, headP, edgeP, nextP, torsoP, nodeP, t, cPtr, vOut, bdOut, outHdr, dstH, r)
  next := endP(copy)
  return next
}

/-- The same inputs as torso preparation, with an allocation-end return and
explicit compactness and exact-size postconditions from the copy labels. -/
def connChipPrepareNextSpec (w : ℕ) : Spec ConnChipPrepareIn where
  pre := (connChipPrepareTorsoSpec w).pre
  post x args result :=
    let L := x.init.L.hgL
    let S := x.init.S.hg
    let C := x.init.C
    let vOut := x.init.vOut
    let bdOut := x.init.bdOut
    let dstCapI := x.init.dstCapI
    ⨆ (cPtr : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (outHdr : ℕ)
      (dstH : ℕ) (remTank : ℕ)
      (S' : HGState) (vOut' : List ℕ) (bdOut' : List ℕ) (vLen : ℕ) (bdLen : ℕ),
      let capV' := (S.toHGraph.edgeVerts C.toFinset).card
      let L' := mkHGLayout dstH capV' (2 * (C.length + 1)) dstCapI
      ⌜args = [L.descP, x.init.L.nParEdgeP, x.init.L.nEdgeHeadP, x.init.L.hEdgeP,
        x.init.L.hNextP, x.init.L.hTorsoEP, x.init.L.hNodeP, x.init.t,
        cPtr, vOutP, bdOutP, outHdr, dstH, x.init.r] ∧
        result = dstH + hgSpace capV' (2 * (C.length + 1)) dstCapI ∧ S'.Valid ∧ S'.toHGraph.IsUnbreakable x.init.s x.init.k ∧
        S'.toHGraph.rank ≤ x.init.r ∧ S'.capV = capV' ∧
        S'.capE = 2 * (C.length + 1) ∧ S'.capI = dstCapI ∧ S'.edgeNext = C.length + 1 ∧ vLen = capV' ∧ bdLen = S.toHGraph.lam C.toFinset ∧
        vOut'.length = vOut.length ∧ bdOut'.length = bdOut.length ∧
        (vOut'.take vLen).Nodup ∧ (vOut'.take vLen).toFinset = S.toHGraph.edgeVerts C.toFinset ∧
        S'.toHGraph.edges = Finset.range C.length ∧
        (∀ i (hi : i < C.length),
          (S'.toHGraph.inc i).image (fun j => vOut'.getD j 0) = S.toHGraph.inc (C[i]'hi)) ∧
        (∀ e' ∈ S'.toHGraph.edges, ∀ j ∈ S'.toHGraph.inc e', j < vLen) ∧
        vLen ≤ vOut'.length ∧ S'.toHGraph.verts = Finset.range vLen ∧
        S'.toHGraph.size = (x.init.S.torsoHGraph x.init.t).size ∧
        S'.incNext = 1 + (C.map fun e => (S.toHGraph.inc e).card).sum + S.toHGraph.lam C.toFinset⌝ *
      hgAssn L S * Assn.list cPtr C * Assn.list vOutP vOut' * Assn.list bdOutP bdOut' *
      (outHdr ↦ vLen) * (outHdr + 1 ↦ bdLen) *
      hgAssn L' S' * Assn.tank (dstH + hgSpace capV' (2 * (C.length + 1)) dstCapI) remTank *
      SBDState.collectAssn x.init.L x.init.S * Assn.list x.init.L.hNodeP x.init.S.hNode


/-- The next free tank address and the copied torso's exact shape are
returned in linear selected-incidence work. -/
theorem connChipPrepareNext_meets {w : ℕ} {prog : Program} {f prepareP endP : ℕ}
    (hp : prog.procs[f]? = some (connChipPrepareNext prepareP endP))
    (hprepare : Meets w prog prepareP ((connChipPrepareTorsoSpec w).withCost fun x _ =>
      1350 * edgeSetWork x.init.S.hg.toHGraph x.init.C + 2000))
    (hend : Meets w prog endP ((connChipHGEndStoreSpec w).withCost fun _ _ => 40)) :
    Meets w prog f ((connChipPrepareNextSpec w).withCost fun x _ =>
      1350 * edgeSetWork x.init.S.hg.toHGraph x.init.C + 2100) := by
  sep_enter x
  sep_step from x
  have hcapV : S'.capV = (x.init.S.hg.toHGraph.edgeVerts x.init.C.toFinset).card := by assumption
  have hcapE : S'.capE = 2*(x.init.C.length+1) := by assumption
  have hcapI : S'.capI = x.init.dstCapI := by assumption
  have hshape := connChipCopy_torso_shape (K := S'.toHGraph) (C := x.init.C)
    (vs := vOut') (n := vLen) (by assumption) (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
  rcases hshape with ⟨hnLength,hcompact,hsize⟩
  have hLayout : mkHGLayout dstH (x.init.S.hg.toHGraph.edgeVerts x.init.C.toFinset).card
      (2*(x.init.C.length+1)) x.init.dstCapI = mkHGLayout dstH S'.capV S'.capE S'.capI := by
    rw [hcapV,hcapE,hcapI]
  have hspace : dstH + hgSpace S'.capV S'.capE S'.capI < 2^w := by
    rwa [hcapV,hcapE,hcapI]
  sep_apply (congrArg (fun L => hgAssn L S') hLayout)
  sep_step from (dstH,S')
  sep_apply (congrArg (fun L => hgAssn L S') hLayout.symm)
  have hnext : next = dstH + hgSpace (x.init.S.hg.toHGraph.edgeVerts x.init.C.toFinset).card
      (2*(x.init.C.length+1)) x.init.dstCapI := by
    rwa [← hcapV,← hcapE,← hcapI]
  refine SE.ret (EvalsTo.reg 15) rfl rfl ?_
  sep_exists cPtr, vOutP, bdOutP, outHdr, dstH, remTank_1, S', vOut', bdOut', vLen, bdLen
  · simp only [Expr.size]
    wr_omega
  · exact hnext

/-- The exact copied-store space, computed from the source torso and the
reserved capacities used by its copying program. -/
def connChipPrepareSpace (x : ConnChipPrepareIn) : ℕ :=
  hgSpace (x.init.S.hg.toHGraph.edgeVerts x.init.C.toFinset).card
    (2*(x.init.C.length+1)) x.init.dstCapI

/-- A caller may reserve the next allocation separately from the copied
store's own remainder. This exact future tank is retained by the frame rule;
no lower copying contract is strengthened. -/
def connChipPrepareNextFrameSpec (w : ℕ) : Spec (ConnChipPrepareIn × ℕ) where
  pre := fun (x,reserve) args => (connChipPrepareNextSpec w).pre x args *
    Assn.tank (args.getD 12 0 + connChipPrepareSpace x) reserve
  post := fun (x,reserve) args result => (connChipPrepareNextSpec w).post x args result *
    Assn.tank (args.getD 12 0 + connChipPrepareSpace x) reserve

/-- Torso preparation keeps the caller's exact future-allocation reservation
framed throughout copying and descriptor inspection, at the same linear cost. -/
theorem connChipPrepareNext_frame_meets {w : ℕ} {prog : Program} {f prepareP endP : ℕ}
    (hp : prog.procs[f]? = some (connChipPrepareNext prepareP endP))
    (hprepare : Meets w prog prepareP ((connChipPrepareTorsoSpec w).withCost fun x _ =>
      1350 * edgeSetWork x.init.S.hg.toHGraph x.init.C + 2000))
    (hend : Meets w prog endP ((connChipHGEndStoreSpec w).withCost fun _ _ => 40)) :
    Meets w prog f ((connChipPrepareNextFrameSpec w).withCost fun x _ =>
      1350 * edgeSetWork x.1.init.S.hg.toHGraph x.1.init.C + 2100) := by
  obtain ⟨body,hbody,ht⟩ := connChipPrepareNext_meets hp hprepare hend
  refine ⟨body,hbody,fun ⟨x,reserve⟩ args => ?_⟩
  apply ((ht x args).frame (Assn.tank (args.getD 12 0 + connChipPrepareSpace x) reserve)).mono_pre
  intro regs
  simp only [Spec.withCost,connChipPrepareNextFrameSpec]
  apply le_of_eq
  ac_rfl

end MinorDecomp
