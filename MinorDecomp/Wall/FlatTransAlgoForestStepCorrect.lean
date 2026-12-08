module

public import MinorDecomp.Wall.FlatTransAlgoForestStep
public import MinorDecomp.Wall.FlatTransAlgoStoreGraft
public import MinorDecomp.Wall.FlatTransAlgoStoreNewTree
import MinorDecomp.Wall.FlatTransAlgoGrowState
import MinorDecomp.Wall.FlatTransAlgoNewTreeState
import MinorDecomp.Wall.FlatTransAlgoStateSources
import MinorDecomp.Wall.FlatTransAlgoPairSources
import MinorDecomp.Wall.FlatTransAlgoSearchForestSets
import MinorDecomp.Wall.FlatTransAlgoEscapeGrow
import MinorDecomp.Wall.FlatTransAlgoEscapeNewTree
import MinorDecomp.Wall.FlatTransAlgoStopping
import Mathlib.Tactic.ClearExcept
import MinorDecomp.Wram.FastArithHook

/-!
# Correctness of one Gallai forest iteration

The search-and-store iteration used by GSW Lemma 7.1 preserves
the forest conditions and its array representation. A successful search
adds leaves. The three failed searches give the cut-avoiding path-hitting
condition at termination. The proof composes the verified search and
storage procedures with their graph and leaf-history invariants.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

public section

set_option maxHeartbeats 1200000 in
/-- One search-and-store iteration preserves the represented forest and either
adds leaves or proves its stopping condition, in `10000(n + m + 1)` credits. -/
theorem flatForestStep_meets {w : ℕ} {prog : Program} {f fillP findP : ℕ} {idx : String → ℕ}
    (hproc : prog.procs[f]? = some (flatForestStep fillP findP (idx "flat_store_extension")))
    (hfill : Meets w prog fillP ((flatFillBlockSpec w).withCost fun x _ => 14 * x.1 + 10))
    (hfind : Meets w prog findP ((flatFindExtensionSpec w).withCost fun x _ =>
      5000 * x.1.n + 5000 * x.1.m + 7000))
    (hstore : flatStoreExtensionMod.Placed prog idx)
    (G : Graph) (cols : ℕ) (labels : List ℕ) (parts : Fin cols → Finset ℕ)
    (𝒜 : Finset (Finset ℕ)) :
    Meets w prog f ((flatForestStepSpec w G cols labels parts 𝒜).withCost fun _ _ =>
      10000 * (G.n + G.m + 1)) := by
  sep_enter s with hG hcols hlabels hcap hparts hdisj hfamily hterminal hrep hacyclic
    hdegree hleaf hfamilyLeaf hcolFit hm ho hnb hsrc htgt hblk hap hbp hwork hout hspace hw
  have hrep0 := hrep
  rcases hrep with ⟨hparents, hkids, hactiveLen, hcolumns, hbarrierLen, hdegrees, hactive,
    hbound, hhistory, hind, hcover, hwitness⟩
  let x := s.searchData labels
  let S := flatWriteMaskPrefix (flatAvailableVertexBit labels s.columns) (List.replicate G.n 0) G.n
  let T := flatWriteMaskPrefix (flatAttachmentVertexBit G.n s.parents s.kids s.active)
    (List.replicate G.n 0) G.n
  let B := flatWriteMaskPrefix (flatBarrierVertexBit s.active labels) s.barrier G.n
  have hSL : x.source.length = x.active.length := by simp only [x, FlatForestState.searchData,
    List.length_replicate, hactiveLen]
  have hTL : x.target.length = x.active.length := hSL
  have hXL : x.barrier.length = x.active.length := hbarrierLen.trans hactiveLen.symm
  have hXA : x.active.length = G.n := hactiveLen
  have hDA : ∀ v < x.active.length,
      flatForestDegree x.active.length x.parents x.kids v = s.forest.deg v := by
    simpa only [x, FlatForestState.searchData, hactiveLen] using hdegrees
  have hAA : ∀ v < x.active.length, x.active.getD v 0 ≠ 0 ↔ v ∈ s.forest.verts := by
    simpa only [x, FlatForestState.searchData, hactiveLen] using hactive
  have hTA : ∀ v < x.active.length, x.labels.getD v 0 ≠ 0 ↔ v ∈ unionFamily 𝒜 := by
    simpa only [x, FlatForestState.searchData, hactiveLen] using hterminal
  have hST : Disjoint (markSet S) (markSet T) := by
    simpa only [x, FlatForestState.searchData, hactiveLen] using
      flatSearchMarks_source_target_disjoint s.forest 𝒜 x hSL hTL hDA hAA hTA hleaf
  have hTarget : ∀ v ∈ markSet T, v ∈ s.forest.verts ∧ s.forest.deg v = 2 := by
    simpa only [x, FlatForestState.searchData, hactiveLen] using
      flatSearchMarks_target_degree s.forest x hTL hDA hAA
  have hTargetComplete : ∀ v < G.n, v ∈ s.forest.verts → s.forest.deg v = 2 → v ∈ markSet T := by
    simpa only [x, FlatForestState.searchData, hactiveLen] using
      flatSearchMarks_target_of_degree s.forest x hTL hDA hAA
  have hSset : markSet S = {v | v < G.n ∧ labels.getD v 0 ≠ 0 ∧
      s.columns.getD (labels.getD v 0 - 1) 0 = 0} := by
    simpa only [x, FlatForestState.searchData, hactiveLen] using flatSearchMarks_source_set x hSL
  have hSource : ∀ v ∈ markSet S, v ∈ unionFamily 𝒜 ∧ v ∉ s.forest.verts ∧
      ∀ X ∈ 𝒜, v ∈ X → s.forest.leaves ∩ X = ∅ := by
    intro v hv
    rw [hSset] at hv
    exact flatForestState_available_source s parts 𝒜 labels hrep0 hcap hparts hdisj hfamily
      hterminal hleaf hv.1 hv.2.1 hv.2.2
  have hBiff : ∀ v < G.n, v ∈ markSet B ↔ v ∈ s.forest.verts ∨ v ∈ unionFamily 𝒜 := by
    simpa only [x, FlatForestState.searchData, hactiveLen] using
      flatSearchMarks_barrier_iff s.forest 𝒜 x hXL hAA hTA
  have hBcover : ∀ v < G.n, (v ∈ s.forest.verts ∨ v ∈ unionFamily 𝒜) → v ∈ markSet B :=
    fun v hv => (hBiff v hv).mpr
  have hBL : B.length = G.n := (flatWriteMaskPrefix_length _ _ _).trans hbarrierLen
  have hfit := flatForestDegree_fit_of_agrees s.forest s.parents s.kids
    (fun v hv => (hdegree v hv).2) hdegrees hw
  have hxparents : x.parents.length = G.n := hparents
  have hxkids : x.kids.length = G.n := hkids
  have hxactive : x.active.length = G.n := hactiveLen
  have hxlabels : x.labels.length = G.n := hlabels
  have hxcolumns : x.columns.length = cols := hcolumns
  have hxsource : x.source.length = G.n := List.length_replicate
  have hxtarget : x.target.length = G.n := List.length_replicate
  have hxbarrier : x.barrier.length = G.n := hbarrierLen
  have hxcap : ∀ v < G.n, x.labels.getD v 0 ≤ x.columns.length := by
    intro v hv
    simpa only [x, FlatForestState.searchData, hcolumns] using hcap v hv
  have hxcolFit : x.columns.length + 1 < 2 ^ w := by rw [hxcolumns]; exact hcolFit
  have hxfit : ∀ v < G.n, flatForestDegree G.n x.parents x.kids v < 2 ^ w := hfit
  have hxpositive : 0 < x.columns.length := by rw [hxcolumns]; exact hcols
  have hw2 : 2 < 2 ^ w := by wr_omega
  sep_step from (G.n, 0)
  sep_step from (G.n, 0)
  sep_step from (G, x)
  sep_step
  · rcases h_4 hcond with hGraft | hNew
    · obtain ⟨hMode, hPath⟩ := hGraft
      subst mode
      have hPath' : IsEscapePath G (markSet S) (markSet T) (markSet B) vs := hPath
      obtain ⟨p, hp, hsupp, hValid⟩ := flatEscapePath_grow_valid s.forest 𝒜 hPath'
        hacyclic hdegree hleaf hfamilyLeaf hTarget hSource hBcover
      let ha := (hTarget _ hPath'.2.2.2.1).1
      have hGraftData := flatEscapePath_graft_meets s.forest hPath' hTarget
        (fun v hv => (hSource v hv).2.1) (fun v hv hF => hBcover v hv (Or.inl hF))
      have hmeet : ∀ v ∈ p.support, v ∈ s.forest.verts → v = vs.headD 0 := by
        rw [hsupp]
        exact hGraftData.2.2
      have hpathBound : ∀ v ∈ p.support, v < G.n := by
        rw [hsupp]
        exact hPath'.2.2.1
      have hpos : 0 < p.length := by
        have hlen := hPath'.1
        rw [← hsupp, p.length_support] at hlen
        wr_omega
      have hpathLen : p.support.length ≤ G.n := by rw [hsupp]; exact h_2
      have hSupportLen : vs.length = p.support.length := by rw [hsupp]
      have hEndS := hPath'.2.2.2.2.1
      rw [hSset] at hEndS
      have hEndCap := hcap _ hEndS.1
      let col : Fin cols := ⟨labels.getD (vs.getLastD 0) 0 - 1, by have := hEndS.2.1; wr_omega⟩
      have hcolLabel : labels.getD (vs.getLastD 0) 0 = col.1 + 1 := by
        dsimp [col]
        have := hEndS.2.1
        wr_omega
      have hPart := (hparts _ hEndS.1 col).mpr hcolLabel
      have hFree : s.columns.getD col.1 0 = 0 := hEndS.2.2
      let next := s.graft p ha col B
      have hNextRep : next.Represents parts := flatForestState_graft_represents s parts hrep0
        p ha hp hmeet hGraftData.2.1 hpos hpathBound col hPart hFree B hBL
      have hNextAcyclic : next.forest.adj.IsAcyclic := hValid.1
      have hNextDegree : ∀ v ∈ next.forest.verts, 1 ≤ next.forest.deg v ∧ next.forest.deg v ≤ 3 := hValid.2.1
      have hNextLeaf : ∀ v ∈ next.forest.verts, next.forest.deg v = 1 ↔ v ∈ unionFamily 𝒜 := hValid.2.2.1
      have hNextFamily : ∀ X ∈ 𝒜, (next.forest.leaves ∩ X).card ≤ 1 := hValid.2.2.2.1
      have hGrowth : s.forest.leaves.card < next.forest.leaves.card := by
        change s.forest.leaves.card < (flatGrowForestPath p s.forest ha).leaves.card
        rw [hValid.2.2.2.2]
        wr_omega
      have hStore := flatStoreExtensionMod_graft_meets (w := w) hstore p s.forest ha
      have hdegreesStore : ∀ v < s.kids.length,
          flatForestDegree s.kids.length s.parents s.kids v = s.forest.deg v := by
        simpa only [hkids] using hdegrees
      have hactiveStore : ∀ v < s.kids.length, s.active.getD v 0 ≠ 0 ↔ v ∈ s.forest.verts := by
        simpa only [hkids] using hactive
      have hboundStore : ∀ v ∈ p.support, v < s.kids.length := by simpa only [hkids] using hpathBound
      have hEndCapStore : labels.getD (vs.getLastD 0) 0 ≤ s.columns.length := by
        simpa only [hcolumns] using hEndCap
      sep_apply (congrArg (Assn.list out) (congrArg (padList G.n) hsupp)).symm
      sep_apply Assn.list_append out p.support (List.replicate (G.n - p.support.length) 0)
      sep_step
      sep_step
      sep_step
      have hAttach : s.forest.deg (vs.headD 0) = 2 := hGraftData.2.1
      have hEndTerminal : labels.getD (vs.getLastD 0) 0 ≠ 0 := hEndS.2.1
      clear * - hStore hparents hkids hactiveLen hlabels hcolumns hdegreesStore hactiveStore
        hp hmeet hAttach hboundStore hpos hEndTerminal hEndCapStore hbp hout hap hw hpathLen hSupportLen
        hNextRep hNextAcyclic hNextDegree hNextLeaf hNextFamily hGrowth next
      sep_step from (s.parents, s.kids, s.active, labels, s.columns)
      sep_apply (Assn.list_append out p.support (List.replicate (G.n - p.support.length) 0)).symm
      sep_apply (Assn.list_le_block (a := out) (length_padList hpathLen))
      have hkind : (kind ↦ 0) ≤ Assn.block kind 1 := by
        simpa using (Assn.list_le_block (a := kind) (l := [0]) rfl)
      sep_apply hkind
      refine SE.ret_seq (EvalsTo.const (k := 1) (by wr_omega)) rfl rfl ?_
      sep_exists ep, o, nb, fp, kp, ap, lp, bp, src, tgt, blk, work, out, h, tl, th, tv, tw, pair, kind, next
      all_goals first | assumption | (exact fun _ => hGrowth) |
        (clear * - hkids; try simp only [Expr.size]; push_cast; wr_omega)
    · obtain ⟨hMode, a, b, hPair, hEscape⟩ := hNew
      subst mode
      have hPair' : FlatAvailablePair labels s.columns a b := hPair
      have hEscape' : IsEscapePath G {b} {a} (markSet B) vs := hEscape
      have hEnds := flatPairEscape_endpoints_bound hEscape'
      have haS : a ∈ markSet S := by
        rw [hSset]
        exact ⟨hEnds.1, hPair'.1, hPair'.2.2.1⟩
      have hbS : b ∈ markSet S := by
        rw [hSset]
        exact ⟨hEnds.2, hPair'.2.1, hPair'.2.2.2.1⟩
      have hPairCap : ∀ v < G.n, labels.getD v 0 ≤ s.columns.length := by
        intro v hv
        simpa only [hcolumns] using hcap v hv
      have hNoCommon := flatAvailablePair_no_common_family parts 𝒜 labels s.columns hcolumns
        hPairCap hparts hdisj hfamily hEnds.1 hEnds.2 hPair'
      have hATarget : ∀ v ∈ ({a} : Set ℕ), v ∈ unionFamily 𝒜 ∧ v ∉ s.forest.verts ∧
          ∀ X ∈ 𝒜, v ∈ X → s.forest.leaves ∩ X = ∅ := by
        intro v hv
        have heq : v = a := hv
        subst v
        exact hSource a haS
      have hBSource : ∀ v ∈ ({b} : Set ℕ), v ∈ unionFamily 𝒜 ∧ v ∉ s.forest.verts ∧
          ∀ X ∈ 𝒜, v ∈ X → s.forest.leaves ∩ X = ∅ := by
        intro v hv
        have heq : v = b := hv
        subst v
        exact hSource b hbS
      have hSeparate : ∀ u ∈ ({a} : Set ℕ), ∀ v ∈ ({b} : Set ℕ),
          ∀ X ∈ 𝒜, ¬ (u ∈ X ∧ v ∈ X) := by
        intro u hu v hv X hX
        have hu' : u = a := hu
        have hv' : v = b := hv
        simpa only [hu', hv'] using hNoCommon X hX
      obtain ⟨p, hp, hsupp, hValid⟩ := flatEscapePath_newTree_valid s.forest 𝒜 hEscape'
        hacyclic hdegree hleaf hfamilyLeaf hATarget hBSource hSeparate hBcover
      have hpathBound : ∀ v ∈ p.support, v < G.n := by
        rw [hsupp]
        exact hEscape'.2.2.1
      have hPathDisjoint : ∀ v ∈ p.support, v ∉ s.forest.verts := by
        rw [hsupp]
        exact flatEscapePath_disjoint s.forest hEscape'
          (fun v hv => (hBSource v hv).2.1) (fun v hv => (hATarget v hv).2.1)
          (fun v hv hF => hBcover v hv (Or.inl hF))
      have hpos : 0 < p.length := by
        have hlen := hEscape'.1
        rw [← hsupp, p.length_support] at hlen
        wr_omega
      have hpathLen : p.support.length ≤ G.n := by rw [hsupp]; exact h_2
      have hSupportLen : vs.length = p.support.length := by rw [hsupp]
      have hHead : vs.headD 0 = a := hEscape'.2.2.2.1
      have hLast : vs.getLastD 0 = b := hEscape'.2.2.2.2.1
      obtain ⟨first, second, hFirstLabel, hSecondLabel, hIndependent, hFirstFree, hSecondFree⟩ :=
        flatAvailablePair_columns_fixed (hcap a hEnds.1) (hcap b hEnds.2) hPair'
      have hFirstPart : vs.headD 0 ∈ parts first := by
        rw [hHead]
        exact (hparts a hEnds.1 first).mpr hFirstLabel
      have hSecondPart : vs.getLastD 0 ∈ parts second := by
        rw [hLast]
        exact (hparts b hEnds.2 second).mpr hSecondLabel
      let next := s.newTree p first second B
      have hNextRep : next.Represents parts := flatForestState_newTree_represents s parts hrep0
        p hp hPathDisjoint hpos hpathBound first second hFirstPart hSecondPart
        hFirstFree hSecondFree hIndependent B hBL
      have hNextAcyclic : next.forest.adj.IsAcyclic := hValid.1
      have hNextDegree : ∀ v ∈ next.forest.verts, 1 ≤ next.forest.deg v ∧ next.forest.deg v ≤ 3 := hValid.2.1
      have hNextLeaf : ∀ v ∈ next.forest.verts, next.forest.deg v = 1 ↔ v ∈ unionFamily 𝒜 := hValid.2.2.1
      have hNextFamily : ∀ X ∈ 𝒜, (next.forest.leaves ∩ X).card ≤ 1 := hValid.2.2.2.1
      have hGrowth : s.forest.leaves.card < next.forest.leaves.card := by
        change s.forest.leaves.card <
          (flatGrowForestPath p (flatInsertForestRoot s.forest (vs.headD 0))
            (flatInsertForestRoot_mem s.forest (vs.headD 0))).leaves.card
        rw [hValid.2.2.2.2]
        wr_omega
      have hStore := flatStoreExtensionMod_newTree_meets (w := w) hstore p s.forest
      have hdegreesStore : ∀ v < s.kids.length,
          flatForestDegree s.kids.length s.parents s.kids v = s.forest.deg v := by
        simpa only [hkids] using hdegrees
      have hactiveStore : ∀ v < s.kids.length, s.active.getD v 0 ≠ 0 ↔ v ∈ s.forest.verts := by
        simpa only [hkids] using hactive
      have hboundStore : ∀ v ∈ p.support, v < s.kids.length := by simpa only [hkids] using hpathBound
      have hFirstTerminal : labels.getD (vs.headD 0) 0 ≠ 0 := by rw [hHead]; exact hPair'.1
      have hSecondTerminal : labels.getD (vs.getLastD 0) 0 ≠ 0 := by rw [hLast]; exact hPair'.2.1
      have hFirstCap : labels.getD (vs.headD 0) 0 ≤ s.columns.length := by
        rw [hHead, hcolumns]; exact hcap a hEnds.1
      have hSecondCap : labels.getD (vs.getLastD 0) 0 ≤ s.columns.length := by
        rw [hLast, hcolumns]; exact hcap b hEnds.2
      have hFirstColumn : labels.getD (vs.headD 0) 0 - 1 = first.1 := by
        rw [hHead, hFirstLabel, Nat.add_sub_cancel]
      have hSecondColumn : labels.getD (vs.getLastD 0) 0 - 1 = second.1 := by
        rw [hLast, hSecondLabel, Nat.add_sub_cancel]
      sep_apply (congrArg (Assn.list out) (congrArg (padList G.n) hsupp)).symm
      sep_apply Assn.list_append out p.support (List.replicate (G.n - p.support.length) 0)
      sep_step
      sep_step
      sep_step
      clear * - hStore hparents hkids hactiveLen hlabels hcolumns hdegreesStore hactiveStore
        hp hPathDisjoint hpos hboundStore hFirstTerminal hSecondTerminal hFirstCap hSecondCap
        hbp hout hap hw hpathLen hSupportLen hNextRep hNextAcyclic hNextDegree hNextLeaf hNextFamily
        hGrowth hFirstColumn hSecondColumn next
      sep_step from (s.parents, s.kids, s.active, labels, s.columns)
      have hColumnsUpdate : flatLeafMarks (flatLeafMarks s.columns
          (labels.getD (vs.headD 0) 0 - 1)) (labels.getD (vs.getLastD 0) 0 - 1) = next.columns := by
        simp only [hFirstColumn, hSecondColumn, next, FlatForestState.newTree]
      sep_apply congrArg (Assn.list bp) hColumnsUpdate
      sep_apply (Assn.list_append out p.support (List.replicate (G.n - p.support.length) 0)).symm
      sep_apply (Assn.list_le_block (a := out) (length_padList hpathLen))
      have hkind : (kind ↦ 1) ≤ Assn.block kind 1 := by
        simpa using (Assn.list_le_block (a := kind) (l := [1]) rfl)
      sep_apply hkind
      refine SE.ret_seq (EvalsTo.const (k := 1) (by wr_omega)) rfl rfl ?_
      sep_exists ep, o, nb, fp, kp, ap, lp, bp, src, tgt, blk, work, out, h, tl, th, tv, tw, pair, kind, next
      all_goals first | assumption | (exact fun _ => hGrowth) |
        (clear * - hkids; try simp only [Expr.size]; push_cast; wr_omega)
  · have hFailed := h_5 hcond
    have hnoGraft : ∀ ws, ¬ IsEscapePath G (markSet S) (markSet T) (markSet B) ws := hFailed.1
    have hnoEdge : ∀ e < G.m, ¬ FlatAvailablePair labels s.columns
        (G.edges.getD e (0, 0)).1 (G.edges.getD e (0, 0)).2 := hFailed.2.1
    obtain ⟨count, L, rows, low, high, lowSite, highSite, hO, hR, hNoWide⟩ := hFailed.2.2
    let next : FlatForestState G cols := {s with barrier := B}
    have hnextRep : next.Represents parts := flatForestState_represents_with_barrier s parts hrep0 B hBL
    have hstop : ∀ (a b : ℕ) (p : G.adj.Walk a b), p.IsPath → 0 < p.length →
        (∀ v ∈ p.support, v < G.n) →
        (∀ v ∈ p.support, v ≠ a → v ≠ b → v ∉ unionFamily 𝒜) →
        (∀ v ∈ p.support, v ∉ s.forest.leaves ∪ s.forest.deg3Verts) →
        ∀ i j : Fin cols, labels.getD a 0 = i.1 + 1 → labels.getD b 0 = j.1 + 1 →
          SeqIndep i j → s.columns.getD i.1 0 ≠ 0 ∨ s.columns.getD j.1 0 ≠ 0 := by
      intro a b p hp hpos hpath hinner havoid i j hA hB hindependent
      by_cases hi : s.columns.getD i.1 0 = 0
      · by_cases hj : s.columns.getD j.1 0 = 0
        · have haS : a ∈ markSet S := by
            rw [hSset]
            refine ⟨hpath a p.start_mem_support, by rw [hA]; wr_omega, ?_⟩
            simpa only [hA, Nat.add_sub_cancel] using hi
          have hbS : b ∈ markSet S := by
            rw [hSset]
            refine ⟨hpath b p.end_mem_support, by rw [hB]; wr_omega, ?_⟩
            simpa only [hB, Nat.add_sub_cancel] using hj
          let i' : Fin s.columns.length := ⟨i.1, by rw [hcolumns]; exact i.2⟩
          let j' : Fin s.columns.length := ⟨j.1, by rw [hcolumns]; exact j.2⟩
          have hind' : SeqIndep i' j' := by simpa only [SeqIndep] using hindependent
          exact flatForest_stopping_columns s.forest 𝒜 hO hR p hp hpos hpath haS hbS
            (fun v hv => ⟨(hSource v hv).2.1, (hSource v hv).1⟩)
            hTargetComplete (fun v hv => (hTarget v hv).1) hBiff hdegree hinner havoid
            (i := i') (j := j') hA hB hind' hnoGraft hnoEdge hNoWide
        · exact Or.inr hj
      · exact Or.inl hi
    sep_apply (Assn.list_le_block (a := out) (length_padList h_2))
    have hkind : (kind ↦ mode) ≤ Assn.block kind 1 := by
      simpa using (Assn.list_le_block (a := kind) (l := [mode]) rfl)
    sep_apply hkind
    sep_run
    sep_exists ep, o, nb, fp, kp, ap, lp, bp, src, tgt, blk, work, out, h, tl, th, tv, tw, pair, kind, next
    all_goals first | assumption | exact fun _ => hstop


end

end MinorDecomp.Wall
