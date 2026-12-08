module

public import MinorDecomp.Wall.FlatTransAlgoSearchMarks
public import MinorDecomp.Wram.ComponentsOff
public import MinorDecomp.Wall.GallaiJumps
import MinorDecomp.Wram.FastArithHook

/-!
# Sets represented by the extension-search masks

GSW Lemma 7.1 calls the existing escape-path and component
procedures using vertex mark arrays. This file identifies their source,
target, and barrier sets. It also proves the disjointness needed by the
escape-path specification from the forest's terminal-leaf condition.
-/

namespace MinorDecomp.Wall

public section

private theorem writeMask_markSet (bit : ℕ → ℕ) (old : List ℕ) (n : ℕ)
    (hlen : old.length = n) :
    Wram.markSet (flatWriteMaskPrefix bit old n) = {v | v < n ∧ bit v ≠ 0} := by
  ext v
  change (v < (flatWriteMaskPrefix bit old n).length ∧
    (flatWriteMaskPrefix bit old n).getD v 0 ≠ 0) ↔ v < n ∧ bit v ≠ 0
  rw [flatWriteMaskPrefix_length, hlen]
  by_cases hv : v < n
  · rw [flatWriteMaskPrefix_getD bit old hv (by rw [hlen])]
  · simp only [hv, false_and]

/-- The source mask represents precisely the available terminal labels. -/
theorem flatSearchMarks_source_set (x : FlatSearchMarksData)
    (hlen : x.source.length = x.active.length) :
    Wram.markSet (flatWriteMaskPrefix (flatAvailableVertexBit x.labels x.columns)
      x.source x.active.length) =
      {v | v < x.active.length ∧ x.labels.getD v 0 ≠ 0 ∧
        x.columns.getD (x.labels.getD v 0 - 1) 0 = 0} := by
  rw [writeMask_markSet _ _ _ hlen]
  ext v
  exact and_congr_right fun _ => flatAvailableVertexBit_ne_zero_iff x.labels x.columns v

/-- The target mask represents precisely the active degree-two vertices. -/
theorem flatSearchMarks_target_set (x : FlatSearchMarksData)
    (hlen : x.target.length = x.active.length) :
    Wram.markSet (flatWriteMaskPrefix
      (flatAttachmentVertexBit x.active.length x.parents x.kids x.active) x.target x.active.length) =
      {v | v < x.active.length ∧ x.active.getD v 0 ≠ 0 ∧
        flatForestDegree x.active.length x.parents x.kids v = 2} := by
  rw [writeMask_markSet _ _ _ hlen]
  ext v
  exact and_congr_right fun _ =>
    flatAttachmentVertexBit_ne_zero_iff x.active.length x.parents x.kids x.active v

/-- The barrier mask represents the forest vertices and all terminal labels. -/
theorem flatSearchMarks_barrier_set (x : FlatSearchMarksData)
    (hlen : x.barrier.length = x.active.length) :
    Wram.markSet (flatWriteMaskPrefix (flatBarrierVertexBit x.active x.labels)
      x.barrier x.active.length) =
      {v | v < x.active.length ∧ (x.active.getD v 0 ≠ 0 ∨ x.labels.getD v 0 ≠ 0)} := by
  rw [writeMask_markSet _ _ _ hlen]
  ext v
  exact and_congr_right fun _ => flatBarrierVertexBit_ne_zero_iff x.active x.labels v

/-- Source terminals and degree-two attachment society vertices are disjoint because
terminals lying in the forest are exactly its leaves. -/
theorem flatSearchMarks_source_target_disjoint {G : SimpleGraph ℕ}
    (F : FinSubgraph G) (𝒜 : Finset (Finset ℕ)) (x : FlatSearchMarksData)
    (hsource : x.source.length = x.active.length) (htarget : x.target.length = x.active.length)
    (hdegrees : ∀ v < x.active.length, flatForestDegree x.active.length x.parents x.kids v = F.deg v)
    (hactive : ∀ v < x.active.length, x.active.getD v 0 ≠ 0 ↔ v ∈ F.verts)
    (hterminal : ∀ v < x.active.length, x.labels.getD v 0 ≠ 0 ↔ v ∈ unionFamily 𝒜)
    (hleaf : ∀ v ∈ F.verts, F.deg v = 1 ↔ v ∈ unionFamily 𝒜) :
    Disjoint
      (Wram.markSet (flatWriteMaskPrefix (flatAvailableVertexBit x.labels x.columns)
        x.source x.active.length))
      (Wram.markSet (flatWriteMaskPrefix
        (flatAttachmentVertexBit x.active.length x.parents x.kids x.active) x.target x.active.length)) := by
  apply Set.disjoint_left.mpr
  intro v hs ht
  rw [flatSearchMarks_source_set x hsource] at hs
  rw [flatSearchMarks_target_set x htarget] at ht
  have hvF := (hactive v ht.1).mp ht.2.1
  have hvA := (hterminal v hs.1).mp hs.2.1
  have hd1 := (hleaf v hvF).mpr hvA
  have hd2 := (hdegrees v ht.1).symm.trans ht.2.2
  wr_omega

end

end MinorDecomp.Wall
