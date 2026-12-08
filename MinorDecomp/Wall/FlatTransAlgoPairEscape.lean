module

public import MinorDecomp.Wall.FlatTransAlgoEscapeModule
public import MinorDecomp.Wall.FlatTransAlgoFillBlock
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Finding a path between two selected terminals

A direct edge or a wide component boundary in GSW Lemma 7.1
supplies two distinct terminals. This file clears reusable BFS workspace,
marks those singleton endpoints, and calls the existing escape search.
The barrier marks are preserved. Thus a selected pair is realized by an
actual stored path before the forest is extended.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

@[expose] public section

/-- A zero mask with one marked entry represents that singleton vertex. -/
theorem flatSingleton_markSet {n a : ℕ} (ha : a < n) :
    markSet ((List.replicate n 0).set a 1) = {a} := by
  ext v
  by_cases hv : v = a
  · subst v
    have hget : ((List.replicate n 0).set a 1).getD a 0 = 1 := by
      rw [List.getD_eq_getElem _ 0 (by simpa using ha), List.getElem_set_self]
    simp only [markSet, Set.mem_ofPred_eq, List.length_set, List.length_replicate,
      hget, ne_eq, one_ne_zero, not_false_eq_true, and_true, Set.mem_singleton_iff]
    exact iff_of_true ha True.intro
  · have hget : ((List.replicate n 0).set a 1).getD v 0 = 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm hv, ↓reduceIte]
      simp
    simp only [markSet, Set.mem_ofPred_eq, hget, ne_eq, not_true_eq_false, and_false,
      Set.mem_singleton_iff]
    exact iff_of_false (fun h => h) hv

/-- Reset the singleton masks and BFS buffers, then search from `a` to `b`. -/
wram_def flatFindPairEscape (fillP bfsP : ℕ)
    (o, nb, n, src, tgt, blk, work, out, a, b) {
  unused := fillP(src, n, 0)
  unused := fillP(tgt, n, 0)
  unused := fillP(work, n + n, 0)
  unused := fillP(out, n, 0)
  mem[src + b] := 1
  mem[tgt + a] := 1
  found := bfsP(o, nb, n, src, tgt, blk, work, out)
  return found
}

/-- The selected endpoints are distinct bounded vertices. The barrier and graph
are preserved, and the returned list is a singleton-endpoint escape path or an
absence certificate. All reusable workspace may initially have arbitrary contents. -/
def flatFindPairEscapeSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ × ℕ) where
  pre := fun (G, barrier, a, b) args =>
    ⨆ (o : ℕ) (nb : ℕ) (src : ℕ) (tgt : ℕ) (blk : ℕ) (work : ℕ) (out : ℕ),
    ⌜args = [o, nb, G.n, src, tgt, blk, work, out, a, b] ∧ G.IsValid ∧
      barrier.length = G.n ∧ a < G.n ∧ b < G.n ∧ a ≠ b ∧
      o + G.n + 1 < 2 ^ w ∧ nb + start (incNbrList G) G.n < 2 ^ w ∧
      src + G.n < 2 ^ w ∧ tgt + G.n < 2 ^ w ∧ blk + G.n < 2 ^ w ∧
      work + G.n + G.n < 2 ^ w ∧ out + G.n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.adj o nb G.n (incNbrList G) * Assn.list blk barrier *
    Assn.block src G.n * Assn.block tgt G.n *
    Assn.block work (G.n + G.n) * Assn.block out G.n
  post := fun (G, barrier, a, b) args len =>
    ⨆ (o : ℕ) (nb : ℕ) (src : ℕ) (tgt : ℕ) (blk : ℕ) (work : ℕ) (out : ℕ) (vs : List ℕ),
    ⌜args = [o, nb, G.n, src, tgt, blk, work, out, a, b] ∧ len = vs.length ∧
      vs.length ≤ G.n ∧
      (len = 0 → ∀ ws, ¬ IsEscapePath G {b} {a} (markSet barrier) ws) ∧
      (len ≠ 0 → IsEscapePath G {b} {a} (markSet barrier) vs)⌝ *
    Assn.adj o nb G.n (incNbrList G) * Assn.list blk barrier *
    Assn.list src ((List.replicate G.n 0).set b 1) *
    Assn.list tgt ((List.replicate G.n 0).set a 1) *
    Assn.block work (G.n + G.n) * Assn.list out (padList G.n vs)

/-- Singleton preparation, workspace clearing, and searching cost at most
`450n + 200m + 500` steps. -/
theorem flatFindPairEscape_meets {w : ℕ} {p : Program} {f fillP bfsP : ℕ}
    (hproc : p.procs[f]? = some (flatFindPairEscape fillP bfsP))
    (hfill : Meets w p fillP ((flatFillBlockSpec w).withCost fun x _ => 14 * x.1 + 10))
    (hbfs : Meets w p bfsP ((escapeBfsSpec w).withCost fun x _ => escapeBfsCost x.1.n x.1.m)) :
    Meets w p f ((flatFindPairEscapeSpec w).withCost fun x _ =>
      450 * x.1.n + 200 * x.1.m + 500) := by
  sep_enter ⟨G, barrier, a, b⟩ with hG hbar ha hb hab ho hnb hsrc htgt hblk hwork hout hw
  have hS := flatSingleton_markSet hb
  have hT := flatSingleton_markSet ha
  have hdisj : Disjoint (markSet ((List.replicate G.n 0).set b 1))
      (markSet ((List.replicate G.n 0).set a 1)) := by
    rw [hS, hT]
    exact Set.disjoint_singleton.mpr (Ne.symm hab)
  sep_step from (G.n, 0)
  sep_step from (G.n, 0)
  sep_step from (G.n + G.n, 0)
  sep_step from (G.n, 0)
  sep_step
  sep_step
  sep_step from (G, (List.replicate G.n 0).set b 1,
    (List.replicate G.n 0).set a 1, barrier)
  dsimp only [escapeBfsCost]
  simp only [hS, hT] at *
  sep_run

/-- One uniform module prepares singleton masks and searches for their path. -/
def flatPairEscapeMod : Module String :=
  ⟨[("flat_find_pair_escape", fun idx => flatFindPairEscape
      (idx "flat_pair_fill") (idx "flat_escape_bfs")),
    ("flat_pair_fill", fun _ => fill)] ++ flatEscapeMod.procs⟩

/-- Every placing program searches the selected pair with the explicit linear bound. -/
theorem flatPairEscapeMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : flatPairEscapeMod.Placed p idx) :
    Meets w p (idx "flat_find_pair_escape")
      ((flatFindPairEscapeSpec w).withCost fun x _ =>
        450 * x.1.n + 200 * x.1.m + 500) := by
  have he : flatEscapeMod.Placed p idx := by
    intro n b hb
    exact hp n b (List.mem_append_right _ hb)
  apply flatFindPairEscape_meets
  · exact hp.get (n := "flat_find_pair_escape")
      (b := fun idx => flatFindPairEscape (idx "flat_pair_fill") (idx "flat_escape_bfs"))
      (by first | mem_step | simp [flatPairEscapeMod])
  · exact flatFillBlock_meets (hp.get (n := "flat_pair_fill")
      (b := fun _ => fill) (by first | mem_step | simp [flatPairEscapeMod]))
  · exact flatEscapeMod_meets he

/-- Pair searching has no random instructions and distinct procedure names. -/
theorem flatPairEscapeMod_deterministic :
    flatPairEscapeMod.NoRand ∧ flatPairEscapeMod.names.Nodup := by
  constructor
  · intro pair hmem idx
    rcases List.mem_append.mp hmem with hmain | he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmain
      rcases hmain with rfl | rfl
      · simp [flatFindPairEscape, Stmt.NoRand]
      · simp [fill, forRange, forUp, Stmt.NoRand]
    · exact flatEscapeMod_deterministic.1 pair he idx
  · decide

end

end MinorDecomp.Wall
