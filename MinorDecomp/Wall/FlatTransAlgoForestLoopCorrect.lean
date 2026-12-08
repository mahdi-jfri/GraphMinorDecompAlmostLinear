module

public import MinorDecomp.Wall.FlatTransAlgoForestLoop
public import MinorDecomp.Wall.FlatTransAlgoForestCredits
import MinorDecomp.Wall.FlatTransAlgoLeafCount
import Mathlib.Tactic.ClearExcept
import MinorDecomp.Wram.FastArithHook

/-!
# Correctness and cost of the repeated Gallai forest search

In the negative-linkage case of GSW Lemma 7.1, each successful
iteration adds leaves, and fewer than `4q` leaves can occur. The executor
uses the remaining leaf increases as its termination measure and pays for
each iteration from the verified credit reserve. On failure it computes
and identifies the forest cut and bounds the blocked columns.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

public section

set_option maxHeartbeats 1000000 in
/-- Repeated forest extension and final cut marking run in linear time at
fixed `q`, with explicit coefficient `20000(4q + 1)`. -/
theorem flatForestLoop_meets {w : ℕ} {prog : Program} {f stepP fillP cutP : ℕ}
    (hproc : prog.procs[f]? = some (flatForestLoop stepP fillP cutP))
    (G : Graph) (cols q : ℕ) (labels : List ℕ) (parts : Fin cols → Finset ℕ)
    (𝒜 : Finset (Finset ℕ))
    (hstep : Meets w prog stepP ((flatForestStepSpec w G cols labels parts 𝒜).withCost fun _ _ =>
      10000 * (G.n + G.m + 1)))
    (hfill : Meets w prog fillP ((flatFillBlockSpec w).withCost fun x _ => 14 * x.1 + 10))
    (hcut : Meets w prog cutP ((flatPrepareCutMaskSpec w).withCost fun x _ =>
      150 * x.2.2.1.length + 50)) :
    Meets w prog f ((flatForestLoopSpec w G cols q labels parts 𝒜).withCost fun _ _ =>
      20000 * (4 * q + 1) * (G.n + G.m + 1)) := by
  sep_enter s with hNo hG hcols hlabels hcap hparts hdisj hfamily hterminal hrep hacyclic
    hdegree hleaf hfamilyLeaf hcolFit hm ho hnb hsrc htgt hblk hap hbp hwork hout hspace hw
  let compBase := h_1
  let P (t : FlatForestState G cols) : Prop := t.Represents parts ∧ t.forest.adj.IsAcyclic ∧
    (∀ v ∈ t.forest.verts, 1 ≤ t.forest.deg v ∧ t.forest.deg v ≤ 3) ∧
    (∀ v ∈ t.forest.verts, t.forest.deg v = 1 ↔ v ∈ unionFamily 𝒜) ∧
    (∀ X ∈ 𝒜, (t.forest.leaves ∩ X).card ≤ 1)
  have hInitial : P s := ⟨hrep, hacyclic, hdegree, hleaf, hfamilyLeaf⟩
  have hsize : 1 ≤ G.n + G.m + 1 := by wr_omega
  have hbudget := flatForestCredits_initial q s.forest.leaves.card (G.n + G.m + 1) hsize
  let I (t : FlatForestState G cols) : SInv :=
    ⟨[ep, G.m, o, nb, G.n, fp, kp, ap, lp, bp, cols, src, tgt, blk, work, out,
      compBase, tl, th, tv, tw, pair, kind, 0, 0], P t,
      flatForestCredits q t.forest.leaves.card (G.n + G.m + 1),
      [Assn.list ep (edgeCells G.edges), Assn.adj o nb G.n (incNbrList G),
       Assn.list fp t.parents, Assn.list kp t.kids, Assn.list ap t.active,
       Assn.list lp labels, Assn.list bp t.columns,
       Assn.block src G.n, Assn.block tgt G.n, Assn.list blk t.barrier,
       Assn.block work (G.n + G.n), Assn.block out G.n,
       Assn.block compBase (G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1),
       Assn.block tl G.n, Assn.block th G.n, Assn.block tv G.n, Assn.block tw G.n,
       Assn.block pair 2, Assn.block kind 1]⟩
  sep_while I (fun t => 4 * q - t.forest.leaves.card) from s with current
  · have hCurrent : P current := hinv
    rcases hCurrent with ⟨hCurrentRep, hCurrentAcyclic, hCurrentDegree, hCurrentLeaf, hCurrentFamily⟩
    have hsmall := flatGallaiForest_leaves_lt G.adj 𝒜 q current.forest
      hCurrentAcyclic hCurrentDegree hCurrentLeaf hCurrentFamily hNo
    have hbank := flatForestCredits_exit q current.forest.leaves.card (G.n + G.m + 1) hsmall hsize
    sep_step from current
    have hNext : P next := ⟨h_2, h_3, h_4, h_5, h_6⟩
    have hNextSmall := flatGallaiForest_leaves_lt G.adj 𝒜 q next.forest h_3 h_4 h_5 h_6 hNo
    sep_step
    · have hGrowth := h_7 hcond_1
      have hMeasure : 4 * q - next.forest.leaves.card < 4 * q - current.forest.leaves.card := by wr_omega
      have hPaid := flatForestCredits_step q current.forest.leaves.card next.forest.leaves.card
        (G.n + G.m + 1) hNextSmall hGrowth hsize
      sep_run
      dsimp only [I]
      clear * - hPaid
      push_cast at hPaid ⊢
      wr_omega
    · have hStop := h_8 hcond_1
      have hNextRep := h_2
      rcases h_2 with ⟨hParents, hKids, hActiveLen, hColumns, hBarrierLen, hDegrees, hActive,
        hFBound, hHistory, hIndependent, hCover, hWitness⟩
      have hpA : next.parents.length = next.active.length := hParents.trans hActiveLen.symm
      have hkA : next.kids.length = next.active.length := hKids.trans hActiveLen.symm
      have hmA : (List.replicate G.n 0).length = next.active.length := by
        rw [List.length_replicate, hActiveLen]
      have hDA : ∀ v < next.active.length,
          flatForestDegree next.active.length next.parents next.kids v = next.forest.deg v := by
        simpa only [hActiveLen] using hDegrees
      have hAA : ∀ v < next.active.length, next.active.getD v 0 ≠ 0 ↔ v ∈ next.forest.verts := by
        simpa only [hActiveLen] using hActive
      have hFA : ∀ v ∈ next.forest.verts, v < next.active.length := by
        simpa only [hActiveLen] using hFBound
      have hDegreeFit := flatForestDegree_fit_of_agrees next.forest next.parents next.kids
        (fun v hv => (h_4 v hv).2) hDegrees hw
      have hDegreeFitA : ∀ v < next.active.length,
          flatForestDegree next.active.length next.parents next.kids v < 2 ^ w := by
        simpa only [hActiveLen] using hDegreeFit
      let mask := flatWriteMaskPrefix (flatCutVertexBit next.active.length next.parents next.kids next.active)
        (List.replicate G.n 0) next.active.length
      have hMaskLen : mask.length = G.n :=
        (flatWriteMaskPrefix_length _ _ _).trans List.length_replicate
      have hMaskSet : markSet mask = (↑(next.forest.leaves ∪ next.forest.deg3Verts) : Set ℕ) :=
        flatPrepareCutMask_set next.forest next.parents next.kids next.active (List.replicate G.n 0)
          hmA hDA hAA hFA
      have hCutBound : (next.forest.leaves ∪ next.forest.deg3Verts).card < 4 * q :=
        (flatGallaiForest_packing_or_cut G.adj 𝒜 q next.forest h_3 h_4 h_5 h_6).resolve_left hNo
      have hBlocked : ((Finset.univ : Finset (Fin cols)).filter
          fun j => next.columns.getD j.1 0 ≠ 0).card < 12 * q := by
        simpa only [Finset.filter_congr_decidable] using
          flatLeafHistory_blocked_card_lt parts next.used next.forest.leaves next.columns
            hdisj hWitness hHistory hNextSmall
      sep_step
      sep_step from (G.n, 0)
      sep_step
      sep_step from (next.parents, next.kids, next.active, List.replicate G.n 0)
      refine SE.ret_seq (EvalsTo.const (k := 0) (by wr_omega)) rfl rfl ?_
      dsimp only [SE.loopPost, outcomePost]
      sep_exists ep, o, nb, fp, kp, ap, lp, bp, src, tgt, blk, work, out, compBase,
        tl, th, tv, tw, pair, kind, next, mask
      all_goals
        dsimp only [I]
        clear * - hbank hActiveLen
        simp only [Expr.size]
        push_cast at hbank ⊢
        wr_omega
  · dsimp only [I]
    clear * - hbudget
    wr_omega

end

end MinorDecomp.Wall
