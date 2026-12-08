module

public import MinorDecomp.Wall.FlatTransAlgoComponentSelect
public import MinorDecomp.Wall.FlatTransAlgoComponentBlock
public import MinorDecomp.Wall.FlatTransAlgoResetTank
public import MinorDecomp.Wall.FlatTransAlgoEdgeSearch
public import MinorDecomp.Wall.FlatTransAlgoEdgeEscape
public import MinorDecomp.Wall.FlatTransAlgoComponentEscape
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Searching for a disjoint forest extension

GSW Lemma 7.1 first tests direct edges between available independent
terminal columns. If none exists, it computes components outside the barrier
and tests their extreme attachment columns. A successful result gives a
terminal pair and an escape-path witness. Failure retains both absence
certificates. The component workspace and tables are reclaimed for reuse.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

@[expose] public section

/-- Select a direct terminal edge, or independent attachments of a barrier component. -/
wram_def flatSearchDisjoint (edgeP resetP componentP : ℕ)
    (ep, m, o, nb, n, mx, labels, columns, cols, h, lp, hp, lv, hv, pair, cp) {
  edge := edgeP(ep, m, labels, columns)
  if edge < m {
    left := mem[ep + edge + edge]
    right := mem[ep + edge + edge + 1]
    mem[pair] := left
    mem[pair + 1] := right
    return 1
  }
  unused := resetP(h, n + (n + 1) + (m + m) + n + n + 1)
  found := componentP(o, nb, n, mx, labels, columns, cols, h, lp, hp, lv, hv, pair, cp)
  count := mem[cp]
  if found < count { return 1 }
  return 0
}

/-- Success gives a bounded available independent terminal pair and an actual
escape-path instance. Failure gives absence of usable direct edges and a
component certificate with no wide attachment entry. All large workspaces
are returned as owned blocks for the next pass. -/
def flatSearchDisjointSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ × List ℕ) where
  pre := fun (G, barrier, labels, columns) args =>
    ⨆ (ep : ℕ) (o : ℕ) (nb : ℕ) (mx : ℕ) (labelPtr : ℕ) (blockPtr : ℕ) (h : ℕ)
      (lp : ℕ) (hp : ℕ) (lv : ℕ) (hv : ℕ) (pair : ℕ) (cp : ℕ),
    ⌜args = [ep, G.m, o, nb, G.n, mx, labelPtr, blockPtr, columns.length, h, lp, hp, lv, hv, pair, cp] ∧
      G.IsValid ∧ barrier.length = G.n ∧ labels.length = G.n ∧ 0 < columns.length ∧
      columns.length + 1 < 2 ^ w ∧ (∀ v < G.n, labels.getD v 0 ≤ columns.length) ∧
      G.m + G.m < 2 ^ w ∧
      h + G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list ep (edgeCells G.edges) * Assn.adj o nb G.n (incNbrList G) *
    Assn.list mx barrier * Assn.list labelPtr labels * Assn.list blockPtr columns *
    Assn.block h (G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1) *
    Assn.block lp G.n * Assn.block hp G.n * Assn.block lv G.n * Assn.block hv G.n *
    Assn.block pair 2 * Assn.block cp 1
  post := fun (G, barrier, labels, columns) args ret =>
    ⨆ (ep : ℕ) (o : ℕ) (nb : ℕ) (mx : ℕ) (labelPtr : ℕ) (blockPtr : ℕ) (h : ℕ)
      (lp : ℕ) (hp : ℕ) (lv : ℕ) (hv : ℕ) (pair : ℕ) (cp : ℕ) (a : ℕ) (b : ℕ),
    ⌜args = [ep, G.m, o, nb, G.n, mx, labelPtr, blockPtr, columns.length, h, lp, hp, lv, hv, pair, cp] ∧
      ret ≤ 1 ∧
      (ret ≠ 0 → a < G.n ∧ b < G.n ∧ FlatAvailablePair labels columns a b ∧
        ∃ vs, IsEscapePath G {b} {a} (markSet barrier) vs) ∧
      (ret = 0 →
        (∀ e < G.m, ¬ FlatAvailablePair labels columns
          (G.edges.getD e (0, 0)).1 (G.edges.getD e (0, 0)).2) ∧
        ∃ (count : ℕ) (L : List ℕ) (rows : ℕ → List ℕ)
          (low high lowSite highSite : List ℕ),
          IsCompOff G (markSet barrier) count L rows ∧
          FlatExtremaRep count columns.length (flatAllAttachmentTrace labels columns rows count)
            low high lowSite highSite ∧
          ∀ c < count, ¬ (low.getD c 0 + 1 < high.getD c 0))⌝ *
    Assn.list ep (edgeCells G.edges) * Assn.adj o nb G.n (incNbrList G) *
    Assn.list mx barrier * Assn.list labelPtr labels * Assn.list blockPtr columns *
    Assn.block h (G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1) *
    Assn.block lp G.n * Assn.block hp G.n * Assn.block lv G.n * Assn.block hv G.n *
    Assn.list pair [a, b] * Assn.block cp 1

/-- Direct-edge and component searches together cost at most
`2000n + 2000m + 3000` credits, including resetting the allocation workspace. -/
theorem flatSearchDisjoint_meets {w : ℕ} {p : Program} {f edgeP resetP componentP : ℕ}
    (hproc : p.procs[f]? = some (flatSearchDisjoint edgeP resetP componentP))
    (hedge : Meets w p edgeP ((flatFindTerminalEdgeSpec w).withCost fun x _ => 180 * x.1.length + 40))
    (hreset : Meets w p resetP ((flatResetTankSpec w).withCost fun n _ => 15 * n + 40))
    (hcomponent : Meets w p componentP ((flatComponentSelectSpec w).withCost fun x _ =>
      600 * x.1.n + 600 * x.1.m + 1000)) :
    Meets w p f ((flatSearchDisjointSpec w).withCost fun x _ =>
      2000 * x.1.n + 2000 * x.1.m + 3000) := by
  sep_enter ⟨G, barrier, labels, columns⟩ with hG hbar hlabels hcols hfit hcap hm hspace hw
  -- edge cell count fits in a word
  have hm' : G.edges.length + G.edges.length < 2 ^ w := hm
  have hedges : ∀ e ∈ G.edges, e.1 < labels.length ∧ e.2 < labels.length ∧
      labels.getD e.1 0 ≤ columns.length ∧ labels.getD e.2 0 ≤ columns.length := by
    intro e he
    obtain ⟨ha, hb⟩ := hG e he
    exact ⟨hlabels.symm ▸ ha, hlabels.symm ▸ hb, hcap _ ha, hcap _ hb⟩
  sep_step from (G.edges, labels, columns)
  sep_step
  · have hi : edge < G.edges.length := hcond
    have he : G.edges.getD edge (0, 0) ∈ G.edges := by
      rw [List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem hi
    have hpair := h_3 hi
    have hCellLen := length_edgeCells G.edges
    have hU := edgeCells_getElem_fst hi (by rw [length_edgeCells]; wr_omega)
    have hV := edgeCells_getElem_snd hi (by rw [length_edgeCells]; wr_omega)
    sep_apply Assn.block_succ pair 1
    sep_apply Assn.block_succ (pair + 1) 0
    simp only [Assn.block_zero]
    have hEnds := hG _ he
    have hEscape := flatTerminalEdge_escape hG he hpair (markSet barrier)
    sep_step
    sep_step
    sep_step
    sep_step
    rw [hU] at hleft
    rw [hV] at hright
    subst left right
    sep_run
    all_goals simp only [Assn.list_cons, Assn.list_nil, mul_one]
    all_goals try sep_entail
    all_goals exact fun _ => ⟨hEnds.1, hEnds.2, hpair, _, hEscape⟩
  · sep_step
    sep_step from (G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1)
    sep_step from (G, barrier, labels, columns)
    sep_apply flatCompOff_memory_block h_5 h_6 h
    have reclaim (base : ℕ) (xs : List ℕ) (hlen : xs.length = count) :
        Assn.list base xs * Assn.block (base + count) (G.n - count) ≤
          Assn.block base G.n * Assn.gc := by
      sep_apply (Assn.list_le_block (a := base) hlen)
      have hjoin : Assn.block base count * Assn.block (base + count) (G.n - count) =
          Assn.block base G.n := by
        rw [← Assn.block_add, Nat.add_sub_of_le h_5.2.1]
      sep_apply hjoin
      sep_entail
    sep_apply reclaim lp low h_7.1
    sep_apply reclaim hp high h_7.2.1
    sep_apply reclaim lv lowSite h_7.2.2.1
    sep_apply reclaim hv highSite h_7.2.2.2.1
    sep_step
    have hcp : (cp ↦ count) ≤ Assn.block cp 1 := by
      simpa using (Assn.list_le_block (a := cp) (l := [count]) rfl)
    sep_apply hcp
    sep_step
    · have hpairData := flatExtremaRep_available_pair h_7 hcond_1 (h_9 hcond_1)
      have hboundary := h_5.2.2.2.2.2.2.2 found hcond_1
      have hLeft := ((hboundary.2 _).mp hpairData.2.1).1
      have hRight := ((hboundary.2 _).mp hpairData.2.2).1
      have hEscape := flatAttachmentSearch_escape h_5 h_7 hcond_1 (h_9 hcond_1)
      simp only [ite_eq_left hcond_1]
      sep_run
      exact fun _ => ⟨hLeft, hRight, hpairData.1, hEscape⟩
    · have hfound : found = count := by wr_omega
      have hnoEdge : ∀ e < G.m, ¬ FlatAvailablePair labels columns
          (G.edges.getD e (0, 0)).1 (G.edges.getD e (0, 0)).2 := by
        intro e he
        exact h_4 e (by wr_omega)
      have hnoWide : ∀ c < count, ¬ (low.getD c 0 + 1 < high.getD c 0) := by
        intro c hc hw
        have hle := h_10 c (by wr_omega)
        wr_omega
      simp only [ite_eq_right (by wr_omega : ¬ found < count)]
      sep_run
      exact fun _ => ⟨hnoEdge, count, componentLabels, rows, low, high, lowSite, highSite,
        h_5, h_7, hnoWide⟩

/-- One uniform module searches direct edges and barrier components. -/
def flatDisjointSearchMod : Module String :=
  ⟨[("flat_search_disjoint", fun idx => flatSearchDisjoint
      (idx "flat_find_terminal_edge") (idx "flat_disjoint_reset") (idx "flat_component_select")),
    ("flat_disjoint_reset", fun idx => flatResetTank (idx "flat_attachment_fill"))] ++
    flatTerminalEdgeMod.procs ++ flatComponentSelectMod.procs⟩

/-- Every placing program implements the complete disjoint search within the
explicit linear bound, including workspace reuse. -/
theorem flatDisjointSearchMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 1 < 2 ^ w) (hp : flatDisjointSearchMod.Placed p idx) :
    Meets w p (idx "flat_search_disjoint")
      ((flatSearchDisjointSpec w).withCost fun x _ =>
        2000 * x.1.n + 2000 * x.1.m + 3000) := by
  have he : flatTerminalEdgeMod.Placed p idx := by
    intro n b hb
    exact hp n b (List.mem_append_left _ (List.mem_append_right _ hb))
  have hc : flatComponentSelectMod.Placed p idx := by
    intro n b hb
    exact hp n b (List.mem_append_right _ hb)
  apply flatSearchDisjoint_meets
  · exact hp.get (n := "flat_search_disjoint")
      (b := fun idx => flatSearchDisjoint (idx "flat_find_terminal_edge")
        (idx "flat_disjoint_reset") (idx "flat_component_select"))
      (by first | mem_step | simp [flatDisjointSearchMod])
  · exact flatTerminalEdgeMod_meets he
  · apply flatResetTank_meets
    · exact hp.get (n := "flat_disjoint_reset")
        (b := fun idx => flatResetTank (idx "flat_attachment_fill"))
        (by first | mem_step | simp [flatDisjointSearchMod])
    · exact flatFillBlock_meets (hc.get (n := "flat_attachment_fill")
        (b := fun _ => fill) (by simp [flatComponentSelectMod, flatSelectPairMod,
          flatAttachmentBlockMod, flatAttachmentSearchMod]))
  · exact flatComponentSelectMod_meets hw hc

/-- The disjoint search has no random instructions and distinct procedure names. -/
theorem flatDisjointSearchMod_deterministic :
    flatDisjointSearchMod.NoRand ∧ flatDisjointSearchMod.names.Nodup := by
  constructor
  · intro pair hmem idx
    rcases List.mem_append.mp hmem with hl | hc
    · rcases List.mem_append.mp hl with hm | he
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · simp [flatSearchDisjoint, Stmt.NoRand]
        · exact flatResetTank_noRand _
      · exact flatTerminalEdgeMod_deterministic.1 pair he idx
    · exact flatComponentSelectMod_deterministic.1 pair hc idx
  · decide

end

end MinorDecomp.Wall
