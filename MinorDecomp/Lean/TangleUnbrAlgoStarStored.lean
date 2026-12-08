module

public import MinorDecomp.Lean.TangleUnbrAlgoStarLoopDefs
import MinorDecomp.Wram.FastArithHook

/-!
# Reassembling the store after the initial arena loop

The arena loop keeps its adhesion cursor in a register while the old
superbranch header stays in memory. Its output records that all tree arrays
and other header fields are unchanged. Before the final header write, the
heap therefore represents the updated arena and adhesions with the old
cursor. This file identifies that store and proves structural validity.
-/

@[expose] public section

namespace MinorDecomp

/-- The physical store after the arena loop, before writing its final cursor. -/
def connChipStarLoopStored (x : ConnChipStarLoopIn) (q : ConnChipStarLoopState) : SBDState :=
  { q.S with adhNext := x.S.adhNext }

/-- The loop's unchanged-tree invariant determines the whole stored state,
including the header which the loop does not own. -/
theorem connChipStarLoopStored_eq {x : ConnChipStarLoopIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x q) :
    connChipStarLoopStored x q = connChipStarArenaUpdated x.S q.S.hg
      q.S.teAdhHead q.S.teAdhLen q.S.aVert q.S.aNext x.S.adhNext := by
  rcases h with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hf⟩
  exact congrArg (fun S : SBDState => { S with adhNext := x.S.adhNext }) hf

/-- Keeping the old cursor until the header write preserves structural
validity, since it was already within the same adhesion-pool capacity. -/
theorem connChipStarLoopStored_structValid {x : ConnChipStarLoopIn} {q : ConnChipStarLoopState}
    (hS : x.S.StructValid) (h : ConnChipStarLoopInv x q) :
    (connChipStarLoopStored x q).StructValid := by
  rcases h with ⟨_,hI,_,_,hcA,_,_,_,_,_,_,_,_,_⟩
  exact { hI.structural with
    adhNext_pos := hS.adhNext_pos
    adhNext_le := by change x.S.adhNext ≤ q.S.capA; rw [hcA]; exact hS.adhNext_le }

open WordRAM WordRAM.Sep

/-- The part of the stored star which its arena loop leaves framed. -/
def connChipStarRestAssn (L : SBDLayout) (S : SBDState) : Assn :=
  Assn.list L.descP L.descList *
  Assn.list L.hdrP [S.nodeNext,S.teNext,S.adhNext,S.vNext,S.root] *
  sbdNodeAssn L S * Assn.list L.teActiveP S.teActive *
  Assn.list L.hNodeP S.hNode * Assn.list L.hOppP S.hOpp * Assn.list L.hEdgeP S.hEdge *
  Assn.list L.hPrevP S.hPrev * Assn.list L.hNextP S.hNext * Assn.list L.hTorsoEP S.hTorsoE *
  Assn.list L.eToHP S.eToH * Assn.list L.gMarkP S.gMark

/-- The portion owned by the arena loop, separated from its unchanged frame. -/
def connChipStarArenaAssn (L : SBDLayout) (S : SBDState) : Assn :=
  hgAssn L.hgL S.hg * Assn.list L.teAdhHeadP S.teAdhHead *
  Assn.list L.teAdhLenP S.teAdhLen * Assn.list L.aVertP S.aVert *
  Assn.list L.aNextP S.aNext * Assn.list L.vGlobP S.vGlob

/-- Split full ownership into the arena-loop footprint and its frame. -/
theorem sbdAssn_split_starArena (L : SBDLayout) (S : SBDState) :
    sbdAssn L S = connChipStarRestAssn L S * connChipStarArenaAssn L S := by
  simp only [sbdAssn,connChipStarRestAssn,connChipStarArenaAssn,
    sbdEdgeAssn,sbdAdhAssn,sbdArenaAssn]
  ac_rfl

/-- Reassemble the full physical store from the updated arena footprint
and the original header and tree frame. -/
theorem sbdAssn_starArenaUpdated_split (L : SBDLayout) (S : SBDState) (hg : HGState)
    (aH aL aV aN : List ℕ) :
    sbdAssn L (connChipStarArenaUpdated S hg aH aL aV aN S.adhNext) =
      connChipStarRestAssn L S * hgAssn L.hgL hg * Assn.list L.teAdhHeadP aH *
      Assn.list L.teAdhLenP aL * Assn.list L.aVertP aV * Assn.list L.aNextP aN *
      Assn.list L.vGlobP S.vGlob := by
  simp only [sbdAssn,connChipStarArenaUpdated,connChipStarRestAssn,
    sbdNodeAssn,sbdEdgeAssn,sbdAdhAssn,sbdArenaAssn]
  ac_rfl

end MinorDecomp
