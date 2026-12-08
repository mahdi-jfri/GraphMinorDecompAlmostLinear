module

public import MinorDecomp.Wall.FlatTransAlgoFindExtension
public import MinorDecomp.Wall.FlatTransAlgoStoreExtension
public import MinorDecomp.Wall.FlatTransAlgoForestState
import MinorDecomp.Wram.FastArithHook

/-!
# One search-and-store iteration of the Gallai forest construction

GSW Lemma 7.1 repeats an extension search until none succeeds.
An iteration clears its endpoint masks, searches for either extension kind,
and stores a successful path together with its new leaf columns. The
specification below preserves the represented forest and states the strict
leaf growth or the path-hitting condition needed at termination.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

@[expose] public section

/-- Search for one extension and store it, returning one exactly on success. -/
wram_def flatForestStep (fillP findP storeP : ℕ)
    (ep, m, o, nb, n, fp, kp, ap, lp, bp, cols, src, tgt, blk, work, out,
      h, tl, th, tv, tw, pair, kind) {
  unused := fillP(src, n, 0)
  unused := fillP(tgt, n, 0)
  len := findP(ep, m, o, nb, n, fp, kp, ap, lp, bp, cols, src, tgt, blk, work, out,
    h, tl, th, tv, tw, pair, kind)
  if len {
    mode := mem[kind]
    unused := storeP(out, len, fp, kp, ap, n, lp, bp, cols, mode)
    return 1
  }
  return 0
}

/-- One iteration preserves the forest conditions and its array representation.
Success strictly increases its number of leaves. Failure proves that every
cut-avoiding path between independent terminal columns has a blocked endpoint. -/
def flatForestStepSpec (w : ℕ) (G : Graph) (cols : ℕ) (labels : List ℕ)
    (parts : Fin cols → Finset ℕ) (𝒜 : Finset (Finset ℕ)) : Spec (FlatForestState G cols) where
  pre := fun s args =>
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
      s.Represents parts ∧ s.forest.adj.IsAcyclic ∧
      (∀ v ∈ s.forest.verts, 1 ≤ s.forest.deg v ∧ s.forest.deg v ≤ 3) ∧
      (∀ v ∈ s.forest.verts, s.forest.deg v = 1 ↔ v ∈ unionFamily 𝒜) ∧
      (∀ X ∈ 𝒜, (s.forest.leaves ∩ X).card ≤ 1) ∧
      cols + 1 < 2 ^ w ∧ G.m + G.m < 2 ^ w ∧
      o + G.n + 1 < 2 ^ w ∧ nb + start (incNbrList G) G.n < 2 ^ w ∧
      src + G.n < 2 ^ w ∧ tgt + G.n < 2 ^ w ∧ blk + G.n < 2 ^ w ∧ ap + G.n < 2 ^ w ∧ bp + cols < 2 ^ w ∧
      work + G.n + G.n < 2 ^ w ∧ out + G.n < 2 ^ w ∧
      h + G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1 < 2 ^ w ∧ 3 < 2 ^ w⌝ *
    Assn.list ep (edgeCells G.edges) * Assn.adj o nb G.n (incNbrList G) *
    Assn.list fp s.parents * Assn.list kp s.kids * Assn.list ap s.active *
    Assn.list lp labels * Assn.list bp s.columns *
    Assn.block src G.n * Assn.block tgt G.n * Assn.list blk s.barrier *
    Assn.block work (G.n + G.n) * Assn.block out G.n *
    Assn.block h (G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1) *
    Assn.block tl G.n * Assn.block th G.n * Assn.block tv G.n * Assn.block tw G.n *
    Assn.block pair 2 * Assn.block kind 1
  post := fun s args ret =>
    ⨆ (ep : ℕ) (o : ℕ) (nb : ℕ) (fp : ℕ) (kp : ℕ) (ap : ℕ) (lp : ℕ) (bp : ℕ)
      (src : ℕ) (tgt : ℕ) (blk : ℕ) (work : ℕ) (out : ℕ) (h : ℕ)
      (tl : ℕ) (th : ℕ) (tv : ℕ) (tw : ℕ) (pair : ℕ) (kind : ℕ)
      (next : FlatForestState G cols),
    ⌜args = [ep, G.m, o, nb, G.n, fp, kp, ap, lp, bp, cols, src, tgt, blk, work, out,
      h, tl, th, tv, tw, pair, kind] ∧ ret ≤ 1 ∧ next.Represents parts ∧
      next.forest.adj.IsAcyclic ∧
      (∀ v ∈ next.forest.verts, 1 ≤ next.forest.deg v ∧ next.forest.deg v ≤ 3) ∧
      (∀ v ∈ next.forest.verts, next.forest.deg v = 1 ↔ v ∈ unionFamily 𝒜) ∧
      (∀ X ∈ 𝒜, (next.forest.leaves ∩ X).card ≤ 1) ∧
      (ret ≠ 0 → s.forest.leaves.card < next.forest.leaves.card) ∧
      (ret = 0 → ∀ (a b : ℕ) (p : G.adj.Walk a b), p.IsPath → 0 < p.length →
        (∀ v ∈ p.support, v < G.n) →
        (∀ v ∈ p.support, v ≠ a → v ≠ b → v ∉ unionFamily 𝒜) →
        (∀ v ∈ p.support, v ∉ next.forest.leaves ∪ next.forest.deg3Verts) →
        ∀ i j : Fin cols, labels.getD a 0 = i.1 + 1 → labels.getD b 0 = j.1 + 1 →
          SeqIndep i j → next.columns.getD i.1 0 ≠ 0 ∨ next.columns.getD j.1 0 ≠ 0)⌝ *
    Assn.list ep (edgeCells G.edges) * Assn.adj o nb G.n (incNbrList G) *
    Assn.list fp next.parents * Assn.list kp next.kids * Assn.list ap next.active *
    Assn.list lp labels * Assn.list bp next.columns *
    Assn.block src G.n * Assn.block tgt G.n * Assn.list blk next.barrier *
    Assn.block work (G.n + G.n) * Assn.block out G.n *
    Assn.block h (G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1) *
    Assn.block tl G.n * Assn.block th G.n * Assn.block tv G.n * Assn.block tw G.n *
    Assn.block pair 2 * Assn.block kind 1

end

end MinorDecomp.Wall
