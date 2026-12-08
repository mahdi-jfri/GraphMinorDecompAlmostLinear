module

public import MinorDecomp.Wall.FlatTransAlgoForestLoopModule
public import MinorDecomp.Wall.FlatTransAlgoInitForest
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Starting the Gallai forest search from owned workspace

GSW Lemma 7.1 begins its negative-linkage forest search with an
empty forest. This wrapper initializes the parent sentinel, child counts,
active vertices, column marks, and barrier before calling the verified loop.
The column-count bound keeps its initialization linear in graph size.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

@[expose] public section

/-- Initialize the empty forest and run its repeated extension search. -/
wram_def flatForestSearch (initP fillP loopP : ℕ)
    (ep, m, o, nb, n, fp, kp, ap, lp, bp, cols, src, tgt, blk, work, out,
      h, tl, th, tv, tw, pair, kind) {
  unused := initP(fp, kp, ap, bp, n, cols)
  unused := fillP(blk, n, 0)
  done := loopP(ep, m, o, nb, n, fp, kp, ap, lp, bp, cols, src, tgt, blk, work, out,
    h, tl, th, tv, tw, pair, kind)
  return done
}

/-- Fresh owned workspace suffices for the complete negative-linkage forest
pass. Its output is the loop's cut mask, blocked columns, and path-hitting
certificate. The cylinder application must supply the no-linkage property. -/
def flatForestSearchSpec (w : ℕ) (G : Graph) (cols q : ℕ) (labels : List ℕ)
    (parts : Fin cols → Finset ℕ) (𝒜 : Finset (Finset ℕ)) : Spec Unit where
  pre := fun _ args =>
    ⨆ (ep : ℕ) (o : ℕ) (nb : ℕ) (fp : ℕ) (kp : ℕ) (ap : ℕ) (lp : ℕ) (bp : ℕ)
      (src : ℕ) (tgt : ℕ) (blk : ℕ) (work : ℕ) (out : ℕ) (h : ℕ)
      (tl : ℕ) (th : ℕ) (tv : ℕ) (tw : ℕ) (pair : ℕ) (kind : ℕ),
    ⌜args = [ep, G.m, o, nb, G.n, fp, kp, ap, lp, bp, cols, src, tgt, blk, work, out,
      h, tl, th, tv, tw, pair, kind] ∧ G.IsValid ∧ 0 < cols ∧ labels.length = G.n ∧
      (∀ v < G.n, labels.getD v 0 ≤ cols) ∧
      (∀ v < G.n, ∀ i : Fin cols, v ∈ parts i ↔ labels.getD v 0 = i.1 + 1) ∧
      (∀ i j, i ≠ j → Disjoint (parts i) (parts j)) ∧
      (∀ X ∈ 𝒜, ∃ k : Fin (cols - 1),
        X = parts ⟨k.1, by wr_omega⟩ ∪ parts ⟨k.1 + 1, by wr_omega⟩) ∧
      (∀ v < G.n, labels.getD v 0 ≠ 0 ↔ v ∈ unionFamily 𝒜) ∧
      (¬ ∃ ℛ : Finset (List ℕ), IsFamilyLinkage G.adj 𝒜 ℛ ∧ ℛ.card = q) ∧
      cols ≤ G.n ∧
      cols + 1 < 2 ^ w ∧ G.m + G.m < 2 ^ w ∧
      o + G.n + 1 < 2 ^ w ∧ nb + start (incNbrList G) G.n < 2 ^ w ∧
      src + G.n < 2 ^ w ∧ tgt + G.n < 2 ^ w ∧ blk + G.n < 2 ^ w ∧ ap + G.n < 2 ^ w ∧ bp + cols < 2 ^ w ∧
      work + G.n + G.n < 2 ^ w ∧ out + G.n < 2 ^ w ∧
      h + G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1 < 2 ^ w ∧ 3 < 2 ^ w⌝ *
    Assn.list ep (edgeCells G.edges) * Assn.adj o nb G.n (incNbrList G) *
    Assn.block fp G.n * Assn.block kp G.n * Assn.block ap G.n *
    Assn.list lp labels * Assn.block bp cols *
    Assn.block src G.n * Assn.block tgt G.n * Assn.block blk G.n *
    Assn.block work (G.n + G.n) * Assn.block out G.n *
    Assn.block h (G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1) *
    Assn.block tl G.n * Assn.block th G.n * Assn.block tv G.n * Assn.block tw G.n *
    Assn.block pair 2 * Assn.block kind 1
  post := fun _ args ret =>
    (flatForestLoopSpec w G cols q labels parts 𝒜).post (flatInitialForestState G cols) args ret

/-- Initialization and the repeated search cost at most
`(20000(4q + 1) + 250)(n + m + 1)` credits. -/
theorem flatForestSearch_meets {w : ℕ} {prog : Program} {f initP fillP loopP : ℕ}
    (hproc : prog.procs[f]? = some (flatForestSearch initP fillP loopP))
    (G : Graph) (cols q : ℕ) (labels : List ℕ) (parts : Fin cols → Finset ℕ)
    (𝒜 : Finset (Finset ℕ))
    (hinit : Meets w prog initP ((flatInitForestSpec w).withCost fun x _ => 42 * x.1 + 14 * x.2 + 100))
    (hfill : Meets w prog fillP ((flatFillBlockSpec w).withCost fun x _ => 14 * x.1 + 10))
    (hloop : Meets w prog loopP ((flatForestLoopSpec w G cols q labels parts 𝒜).withCost fun _ _ =>
      20000 * (4 * q + 1) * (G.n + G.m + 1))) :
    Meets w prog f ((flatForestSearchSpec w G cols q labels parts 𝒜).withCost fun _ _ =>
      (20000 * (4 * q + 1) + 250) * (G.n + G.m + 1)) := by
  sep_enter _ with hG hcols hlabels hcap hparts hdisj hfamily hterminal hNo hcolLE
    hcolFit hm ho hnb hsrc htgt hblk hap hbp hwork hout hspace hw
  have hRep := flatInitialForestState_represents G cols parts
  have hValid := flatEmptyForest_valid G.adj 𝒜
  have hAcyclic : (flatInitialForestState G cols).forest.adj.IsAcyclic := hValid.1
  have hDegree : ∀ v ∈ (flatInitialForestState G cols).forest.verts,
      1 ≤ (flatInitialForestState G cols).forest.deg v ∧ (flatInitialForestState G cols).forest.deg v ≤ 3 := hValid.2.1
  have hLeaf : ∀ v ∈ (flatInitialForestState G cols).forest.verts,
      (flatInitialForestState G cols).forest.deg v = 1 ↔ v ∈ unionFamily 𝒜 := hValid.2.2.1
  have hFamilyLeaf : ∀ X ∈ 𝒜, ((flatInitialForestState G cols).forest.leaves ∩ X).card ≤ 1 := hValid.2.2.2
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_step from (G.n, cols)
  sep_step from (G.n, 0)
  sep_step from (flatInitialForestState G cols)
  sep_run

/-- One uniform module initializes and executes the complete forest pass. -/
def flatForestSearchMod : Module String :=
  ⟨[("flat_forest_search", fun idx => flatForestSearch (idx "flat_init_forest")
      (idx "flat_pair_fill") (idx "flat_forest_loop")),
    ("flat_init_forest", fun idx => flatInitForest (idx "flat_pair_fill"))] ++
    flatForestLoopMod.procs⟩

/-- Every placing program initializes and runs the negative-linkage forest
pass with the explicit computable linear coefficient. -/
theorem flatForestSearchMod_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    (hw : 1 < 2 ^ w) (hp : flatForestSearchMod.Placed prog idx)
    (G : Graph) (cols q : ℕ) (labels : List ℕ) (parts : Fin cols → Finset ℕ)
    (𝒜 : Finset (Finset ℕ)) :
    Meets w prog (idx "flat_forest_search")
      ((flatForestSearchSpec w G cols q labels parts 𝒜).withCost fun _ _ =>
        (20000 * (4 * q + 1) + 250) * (G.n + G.m + 1)) := by
  have hl : flatForestLoopMod.Placed prog idx := by
    intro n b hb
    exact hp n b (List.mem_append_right _ hb)
  have hfillProc : prog.procs[idx "flat_pair_fill"]? = some fill :=
    hp.get (n := "flat_pair_fill") (b := fun _ => fill)
      (by simp [flatForestSearchMod, flatForestLoopMod, flatForestStepMod,
        flatFindExtensionMod, flatDisjointPathMod, flatPairEscapeMod])
  have hfill := flatFillBlock_meets (w := w) hfillProc
  exact flatForestSearch_meets
    (hp.get (n := "flat_forest_search")
      (b := fun idx => flatForestSearch (idx "flat_init_forest") (idx "flat_pair_fill") (idx "flat_forest_loop"))
      (by first | mem_step | simp [flatForestSearchMod])) G cols q labels parts 𝒜
    (flatInitForest_meets (hp.get (n := "flat_init_forest")
      (b := fun idx => flatInitForest (idx "flat_pair_fill"))
      (by first | mem_step | simp [flatForestSearchMod])) hfill)
    hfill (flatForestLoopMod_meets hw hl G cols q labels parts 𝒜)

/-- The initialized forest pass is deterministic and has distinct procedure names. -/
theorem flatForestSearchMod_deterministic :
    flatForestSearchMod.NoRand ∧ flatForestSearchMod.names.Nodup := by
  constructor
  · intro pair hmem idx
    rcases List.mem_append.mp hmem with hm | hl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · simp [flatForestSearch, Stmt.NoRand]
      · simp [flatInitForest, Stmt.NoRand]
    · exact flatForestLoopMod_deterministic.1 pair hl idx
  · decide

end

end MinorDecomp.Wall
