module

public import MinorDecomp.Wall.FlatTransAlgoForestStepModule
public import MinorDecomp.Wall.FlatTransAlgoCutMask
public import MinorDecomp.Wall.FlatTransAlgoForestBound
import MinorDecomp.Wram.FastArithHook

/-!
# Repeating the forest search until its cut is ready

In the negative-linkage case used by GSW Lemma 7.1, each
successful iteration increases the leaf count, which is less than `4q`.
The program repeats the same parameter-independent iteration until it
fails, then writes the leaf and degree-three cut mask. The specification
retains the blocked-column bound and the cut-avoiding path-hitting condition.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

@[expose] public section

/-- Repeat extensions, then mark the final leaf and degree-three cut. -/
wram_def flatForestLoop (stepP fillP cutP : ℕ)
    (ep, m, o, nb, n, fp, kp, ap, lp, bp, cols, src, tgt, blk, work, out,
      h, tl, th, tv, tw, pair, kind) {
  while 1 {
    grew := stepP(ep, m, o, nb, n, fp, kp, ap, lp, bp, cols, src, tgt, blk, work, out,
      h, tl, th, tv, tw, pair, kind)
    if grew { grew := 0 }
    else {
      unused := fillP(src, n, 0)
      unused := cutP(fp, kp, ap, src, n)
      return 0
    }
    unused := 0
  }
  return 0
}

/-- Without a family linkage of order `q`, the final forest provides a cut of
size less than `4q`, fewer than `12q` blocked columns, and the path-hitting
condition of one Gallai pass. The graph and terminal labels are preserved. -/
def flatForestLoopSpec (w : ℕ) (G : Graph) (cols q : ℕ) (labels : List ℕ)
    (parts : Fin cols → Finset ℕ) (𝒜 : Finset (Finset ℕ)) : Spec (FlatForestState G cols) where
  pre := fun s args =>
    ⌜¬ ∃ ℛ : Finset (List ℕ), IsFamilyLinkage G.adj 𝒜 ℛ ∧ ℛ.card = q⌝ *
      (flatForestStepSpec w G cols labels parts 𝒜).pre s args
  post := fun _s args ret =>
    ⨆ (ep : ℕ) (o : ℕ) (nb : ℕ) (fp : ℕ) (kp : ℕ) (ap : ℕ) (lp : ℕ) (bp : ℕ)
      (src : ℕ) (tgt : ℕ) (blk : ℕ) (work : ℕ) (out : ℕ) (h : ℕ)
      (tl : ℕ) (th : ℕ) (tv : ℕ) (tw : ℕ) (pair : ℕ) (kind : ℕ)
      (next : FlatForestState G cols) (mask : List ℕ),
    ⌜args = [ep, G.m, o, nb, G.n, fp, kp, ap, lp, bp, cols, src, tgt, blk, work, out,
      h, tl, th, tv, tw, pair, kind] ∧ ret = 0 ∧ next.Represents parts ∧
      next.forest.adj.IsAcyclic ∧
      (∀ v ∈ next.forest.verts, 1 ≤ next.forest.deg v ∧ next.forest.deg v ≤ 3) ∧
      (∀ v ∈ next.forest.verts, next.forest.deg v = 1 ↔ v ∈ unionFamily 𝒜) ∧
      (∀ X ∈ 𝒜, (next.forest.leaves ∩ X).card ≤ 1) ∧
      mask.length = G.n ∧ markSet mask = (↑(next.forest.leaves ∪ next.forest.deg3Verts) : Set ℕ) ∧
      (next.forest.leaves ∪ next.forest.deg3Verts).card < 4 * q ∧
      ((Finset.univ : Finset (Fin cols)).filter fun j => next.columns.getD j.1 0 ≠ 0).card < 12 * q ∧
      (∀ (a b : ℕ) (p : G.adj.Walk a b), p.IsPath → 0 < p.length →
        (∀ v ∈ p.support, v < G.n) →
        (∀ v ∈ p.support, v ≠ a → v ≠ b → v ∉ unionFamily 𝒜) →
        (∀ v ∈ p.support, v ∉ next.forest.leaves ∪ next.forest.deg3Verts) →
        ∀ i j : Fin cols, labels.getD a 0 = i.1 + 1 → labels.getD b 0 = j.1 + 1 →
          SeqIndep i j → next.columns.getD i.1 0 ≠ 0 ∨ next.columns.getD j.1 0 ≠ 0)⌝ *
    Assn.list ep (edgeCells G.edges) * Assn.adj o nb G.n (incNbrList G) *
    Assn.list fp next.parents * Assn.list kp next.kids * Assn.list ap next.active *
    Assn.list lp labels * Assn.list bp next.columns *
    Assn.list src mask * Assn.block tgt G.n * Assn.list blk next.barrier *
    Assn.block work (G.n + G.n) * Assn.block out G.n *
    Assn.block h (G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1) *
    Assn.block tl G.n * Assn.block th G.n * Assn.block tv G.n * Assn.block tw G.n *
    Assn.block pair 2 * Assn.block kind 1


end

end MinorDecomp.Wall
