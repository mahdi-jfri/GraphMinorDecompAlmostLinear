module

public import MinorDecomp.Lean.TangleUnbrAlgoCopy
public import MinorDecomp.Lean.TangleUnbrAlgoCopyTorso
import MinorDecomp.Wram.FastArithHook

/-!
# Initializing an unbreakable local torso store

The global arena is preserved while one torso is copied into its own store.
The source torso's unbreakability and rank bound transfer through the actual
edge and inverse vertex arrays. Thus the local test receives a store satisfying
its graph hypotheses without assuming that the entire arena is unbreakable.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The source torso and the buffers used for its independent local copy. -/
structure ConnChipCopyLocalIn where
  L : SBDLayout
  S : SBDState
  t : ℕ
  C : List ℕ
  vOut : List ℕ
  bdOut : List ℕ
  dstCapI : ℕ
  s : ℕ
  k : ℕ
  r : ℕ

wram_def connChipCopyLocal (copyP : ℕ)
    (descP, cPtr, cLen, vOut, bdOut, outHdr, dstH, dstCapI) {
  result := copyP(descP, cPtr, cLen, vOut, bdOut, outHdr, dstH, dstCapI)
  return result
}

/-- The torso-store initialization used by Lemma 11.4. The source edge list
is exactly the selected torso's edge set, which is unbreakable and has the
stated rank bound. The returned independent store retains these properties. -/
def connChipCopyLocalSpec (w : ℕ) : Spec ConnChipCopyLocalIn where
  pre x args := ⌜x.C.toFinset = x.S.torsoEdgeSet x.t ∧
      (x.S.torsoHGraph x.t).IsUnbreakable x.s x.k ∧ (x.S.torsoHGraph x.t).rank ≤ x.r⌝ *
    (connChipCopyEdgesSpec w).pre (x.L.hgL, x.S.hg, x.C, x.vOut, x.bdOut, x.dstCapI) args
  post x args result :=
    let L := x.L.hgL
    let S := x.S.hg
    let C := x.C
    let vOut := x.vOut
    let bdOut := x.bdOut
    let dstCapI := x.dstCapI
    ⨆ (cPtr : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (outHdr : ℕ)
      (dstH : ℕ) (remTank : ℕ)
      (S' : HGState) (vOut' : List ℕ) (bdOut' : List ℕ) (vLen : ℕ) (bdLen : ℕ),
      let capV' := (S.toHGraph.edgeVerts C.toFinset).card
      let L' := mkHGLayout dstH capV' (2 * (C.length + 1)) dstCapI
      ⌜args = [L.descP, cPtr, C.length, vOutP, bdOutP, outHdr, dstH, dstCapI] ∧
        result = dstH ∧ S'.Valid ∧ S'.toHGraph.IsUnbreakable x.s x.k ∧
        S'.toHGraph.rank ≤ x.r ∧ S'.capV = capV' ∧
        S'.capE = 2 * (C.length + 1) ∧ S'.capI = dstCapI ∧ S'.edgeNext = C.length + 1 ∧ vLen = capV' ∧ bdLen = S.toHGraph.lam C.toFinset ∧
        vOut'.length = vOut.length ∧ bdOut'.length = bdOut.length ∧
        (vOut'.take vLen).Nodup ∧ (vOut'.take vLen).toFinset = S.toHGraph.edgeVerts C.toFinset ∧
        S'.toHGraph.edges = Finset.range C.length ∧
        (∀ i (hi : i < C.length),
          (S'.toHGraph.inc i).image (fun j => vOut'.getD j 0) = S.toHGraph.inc (C[i]'hi)) ∧
        (∀ e' ∈ S'.toHGraph.edges, ∀ j ∈ S'.toHGraph.inc e', j < vLen) ∧
        S'.incNext = 1 + (C.map fun e => (S.toHGraph.inc e).card).sum + S.toHGraph.lam C.toFinset⌝ *
      hgAssn L S * Assn.list cPtr C * Assn.list vOutP vOut' * Assn.list bdOutP bdOut' *
      (outHdr ↦ vLen) * (outHdr + 1 ↦ bdLen) *
      hgAssn L' S' * Assn.tank (dstH + hgSpace capV' (2 * (C.length + 1)) dstCapI) remTank

/-- The independent torso initialization, including its transfer of
unbreakability and rank, has linear cost in the selected incidences and edges. -/
theorem connChipCopyLocal_meets {w : ℕ} {prog : Program} {f copyP : ℕ}
    (hp : prog.procs[f]? = some (connChipCopyLocal copyP))
    (hcopy : Meets w prog copyP ((connChipCopyEdgesSpec w).withCost fun x _ =>
      1300 * edgeSetWork x.2.1.toHGraph x.2.2.1 + 1200)) :
    Meets w prog f ((connChipCopyLocalSpec w).withCost fun x _ =>
      1300 * edgeSetWork x.S.hg.toHGraph x.C + 1300) := by
  sep_enter x with hCset hun hr hV hndC hCsub hcapVOut hcapBOut hdstCapI hlenW hsumW
    hw17 hdesc hvD hvM heH hiV heiN hcP hvOutP hbdOutP hhdrP hdstTank
  sep_step from (x.L.hgL, x.S.hg, x.C, x.vOut, x.bdOut, x.dstCapI)
    with hV' hcapV hcapE hcapI hNext hvLen hbdLen hvOLen hbOLen hvnd hvset hedges hmap hverts
  obtain ⟨hUn, hRank⟩ := connChipCopy_torso_properties hedges hndC hCset hvnd hvset hvLen hverts hmap hun hr
  sep_run

end MinorDecomp
