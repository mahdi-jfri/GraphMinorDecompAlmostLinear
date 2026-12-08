module

public import MinorDecomp.Wall.FlatTransAlgoSearchMarks
public import MinorDecomp.Wall.FlatTransAlgoEscapeModule
import MinorDecomp.Wram.FastArithHook

/-!
# Searching for a forest graft

A pass of GSW Lemma 7.1 first prepares its three vertex masks and
then uses the existing escape search. This file verifies their composition.
A successful result is a path from a degree-two target to an available
terminal source. A zero result certifies absence of all paths with those
endpoint and barrier masks. The cost is linear in graph size.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

@[expose] public section

/-- Prepare the masks and search for a graft through their unblocked vertices. -/
wram_def flatFindForestGraft (markP bfsP : ℕ)
    (o, b, n, fp, kp, ap, lp, bp, src, tgt, blk, work, out) {
  unused := markP(fp, kp, ap, lp, bp, src, tgt, blk, n)
  found := bfsP(o, b, n, src, tgt, blk, work, out)
  return found
}

/-- The graph and forest input arrays are preserved. The masks are prepared,
and the output is the existing escape search's path or absence certificate. -/
def flatFindForestGraftSpec (w : ℕ) : Spec (Graph × FlatSearchMarksData) where
  pre := fun (G, x) args =>
    ⨆ (o : ℕ) (b : ℕ) (fp : ℕ) (kp : ℕ) (ap : ℕ) (lp : ℕ) (bp : ℕ)
      (src : ℕ) (tgt : ℕ) (blk : ℕ) (work : ℕ) (out : ℕ),
    let S := flatWriteMaskPrefix (flatAvailableVertexBit x.labels x.columns) x.source G.n
    let T := flatWriteMaskPrefix (flatAttachmentVertexBit G.n x.parents x.kids x.active) x.target G.n
    ⌜args = [o, b, G.n, fp, kp, ap, lp, bp, src, tgt, blk, work, out] ∧ G.IsValid ∧
      x.parents.length = G.n ∧ x.kids.length = G.n ∧ x.active.length = G.n ∧ x.labels.length = G.n ∧
      x.source.length = G.n ∧ x.target.length = G.n ∧ x.barrier.length = G.n ∧
      (∀ v < G.n, x.labels.getD v 0 ≤ x.columns.length) ∧
      (∀ v < G.n, flatForestDegree G.n x.parents x.kids v < 2 ^ w) ∧
      Disjoint (markSet S) (markSet T) ∧
      o + G.n + 1 < 2 ^ w ∧ b + start (incNbrList G) G.n < 2 ^ w ∧
      src + G.n < 2 ^ w ∧ tgt + G.n < 2 ^ w ∧ blk + G.n < 2 ^ w ∧
      work + G.n + G.n < 2 ^ w ∧ out + G.n < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.adj o b G.n (incNbrList G) *
    Assn.list fp x.parents * Assn.list kp x.kids * Assn.list ap x.active *
    Assn.list lp x.labels * Assn.list bp x.columns *
    Assn.list src x.source * Assn.list tgt x.target * Assn.list blk x.barrier *
    Assn.list work (List.replicate (G.n + G.n) 0) * Assn.list out (List.replicate G.n 0)
  post := fun (G, x) args len =>
    ⨆ (o : ℕ) (b : ℕ) (fp : ℕ) (kp : ℕ) (ap : ℕ) (lp : ℕ) (bp : ℕ)
      (src : ℕ) (tgt : ℕ) (blk : ℕ) (work : ℕ) (out : ℕ) (vs : List ℕ),
    let S := flatWriteMaskPrefix (flatAvailableVertexBit x.labels x.columns) x.source G.n
    let T := flatWriteMaskPrefix (flatAttachmentVertexBit G.n x.parents x.kids x.active) x.target G.n
    let B := flatWriteMaskPrefix (flatBarrierVertexBit x.active x.labels) x.barrier G.n
    ⌜args = [o, b, G.n, fp, kp, ap, lp, bp, src, tgt, blk, work, out] ∧
      len = vs.length ∧ vs.length ≤ G.n ∧
      (len = 0 → ∀ ws, ¬ IsEscapePath G (markSet S) (markSet T) (markSet B) ws) ∧
      (len ≠ 0 → IsEscapePath G (markSet S) (markSet T) (markSet B) vs)⌝ *
    Assn.adj o b G.n (incNbrList G) *
    Assn.list fp x.parents * Assn.list kp x.kids * Assn.list ap x.active *
    Assn.list lp x.labels * Assn.list bp x.columns *
    Assn.list src S * Assn.list tgt T * Assn.list blk B *
    Assn.block work (G.n + G.n) * Assn.list out (padList G.n vs)

/-- Mask preparation and graft searching cost at most
`600 * G.n + 200 * G.m + 400` steps. -/
theorem flatFindForestGraft_meets {w : ℕ} {p : Program} {f markP bfsP : ℕ}
    (hproc : p.procs[f]? = some (flatFindForestGraft markP bfsP))
    (hmark : Meets w p markP ((flatPrepareSearchMarksSpec w).withCost fun x _ => 220 * x.active.length + 50))
    (hbfs : Meets w p bfsP ((escapeBfsSpec w).withCost fun x _ => escapeBfsCost x.1.n x.1.m)) :
    Meets w p f ((flatFindForestGraftSpec w).withCost fun x _ => 600 * x.1.n + 200 * x.1.m + 400) := by
  sep_enter ⟨G, x⟩ with hG hparents hkids hactive hlabels hsource htarget hbarrier
    hcols hfit hdisjoint ho hb hsrc htgt hblk hwork hout hw
  let S := flatWriteMaskPrefix (flatAvailableVertexBit x.labels x.columns) x.source G.n
  let T := flatWriteMaskPrefix (flatAttachmentVertexBit G.n x.parents x.kids x.active) x.target G.n
  let B := flatWriteMaskPrefix (flatBarrierVertexBit x.active x.labels) x.barrier G.n
  have hSL : S.length = G.n := (flatWriteMaskPrefix_length _ _ _).trans hsource
  have hTL : T.length = G.n := (flatWriteMaskPrefix_length _ _ _).trans htarget
  have hBL : B.length = G.n := (flatWriteMaskPrefix_length _ _ _).trans hbarrier
  have hpa : x.parents.length = x.active.length := hparents.trans hactive.symm
  have hka : x.kids.length = x.active.length := hkids.trans hactive.symm
  have hla : x.labels.length = x.active.length := hlabels.trans hactive.symm
  have hsa : x.source.length = x.active.length := hsource.trans hactive.symm
  have hta : x.target.length = x.active.length := htarget.trans hactive.symm
  have hba : x.barrier.length = x.active.length := hbarrier.trans hactive.symm
  have hcols' : ∀ v < x.active.length, x.labels.getD v 0 ≤ x.columns.length := by
    simpa only [hactive] using hcols
  have hfit' : ∀ v < x.active.length, flatForestDegree x.active.length x.parents x.kids v < 2 ^ w := by
    simpa only [hactive] using hfit
  sep_step from x
  simp only [hactive]
  sep_step from (G, S, T, B)
  dsimp only [escapeBfsCost]
  sep_run

end

end MinorDecomp.Wall
