module

public import MinorDecomp.Lean.TangleUnbrAlgoCopyLocal
public import MinorDecomp.Lean.TangleUnbrAlgoCopyRoom
import MinorDecomp.Wram.FastArithHook

/-!
# Computing the reservation and initializing a local torso store

The chipping loop reads the torso's rank bound and edge count, computes its
incidence reservation, and then copies the torso into an independent store.
The copied graph retains unbreakability and rank, with spare edge identifiers
and incidence slots for later chipping steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

wram_def connChipInitLocal (capacityP copyP : ℕ)
    (descP, cPtr, cLen, vOut, bdOut, outHdr, dstH, r) {
  capI := capacityP(r, cLen)
  result := copyP(descP, cPtr, cLen, vOut, bdOut, outHdr, dstH, capI)
  return result
}

/-- Initialization for the local stores of Lemma 11.4, with incidence
capacity `1+2r(|C|+1)` computed from the run-time arguments. -/
def connChipInitLocalSpec (w : ℕ) : Spec ConnChipCopyLocalIn where
  pre x args :=
    let L := x.L.hgL
    let S := x.S.hg
    let C := x.C
    let vOut := x.vOut
    let bdOut := x.bdOut
    let dstCapI := x.dstCapI
    ⨆ (cPtr : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (outHdr : ℕ) (a0 : ℕ) (a1 : ℕ)
      (dstH : ℕ) (remTank : ℕ),
      let capV' := (S.toHGraph.edgeVerts C.toFinset).card
      let sumInc := (C.map fun e => (S.toHGraph.inc e).card).sum
      ⌜args = [L.descP, cPtr, C.length, vOutP, bdOutP, outHdr, dstH, x.r] ∧
        dstCapI = 1 + 2 * x.r * (C.length + 1) ∧ C.toFinset = x.S.torsoEdgeSet x.t ∧
        (x.S.torsoHGraph x.t).IsUnbreakable x.s x.k ∧ (x.S.torsoHGraph x.t).rank ≤ x.r ∧
        S.Valid ∧ C.Nodup ∧ (∀ e ∈ C, e ∈ S.toHGraph.edges) ∧
        sumInc ≤ vOut.length ∧ sumInc ≤ bdOut.length ∧
        1 + sumInc + S.toHGraph.lam C.toFinset ≤ dstCapI ∧
        2 * (C.length + 1) + 2 < 2 ^ w ∧ sumInc + S.toHGraph.lam C.toFinset + 2 < 2 ^ w ∧
        17 < 2 ^ w ∧
        L.descP + 13 < 2 ^ w ∧ L.vDegP + S.capV < 2 ^ w ∧ L.vMarkP + S.capV < 2 ^ w ∧
        L.eIncHeadP + S.capE < 2 ^ w ∧ L.incVP + S.capI < 2 ^ w ∧ L.eiNextP + S.capI < 2 ^ w ∧
        cPtr + C.length < 2 ^ w ∧ vOutP + vOut.length < 2 ^ w ∧
        bdOutP + bdOut.length < 2 ^ w ∧ outHdr + 2 < 2 ^ w ∧
        dstH + hgSpace capV' (2 * (C.length + 1)) dstCapI < 2 ^ w⌝ *
      hgAssn L S * Assn.list cPtr C * Assn.list vOutP vOut * Assn.list bdOutP bdOut *
      (outHdr ↦ a0) * (outHdr + 1 ↦ a1) *
      Assn.tank dstH (hgSpace capV' (2 * (C.length + 1)) dstCapI + remTank)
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
      ⌜args = [L.descP, cPtr, C.length, vOutP, bdOutP, outHdr, dstH, x.r] ∧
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

/-- Computing the reservation and copying the torso costs at most
`1300 edgeSetWork + 1400` steps and establishes the local-test graph hypotheses. -/
theorem connChipInitLocal_meets {w : ℕ} {prog : Program} {f capacityP copyP : ℕ}
    (hp : prog.procs[f]? = some (connChipInitLocal capacityP copyP))
    (hcapacity : Meets w prog capacityP ((connChipCopyIncCapacitySpec w).withCost fun _ _ => 20))
    (hcopy : Meets w prog copyP ((connChipCopyLocalSpec w).withCost fun x _ =>
      1300 * edgeSetWork x.S.hg.toHGraph x.C + 1300)) :
    Meets w prog f ((connChipInitLocalSpec w).withCost fun x _ =>
      1300 * edgeSetWork x.S.hg.toHGraph x.C + 1400) := by
  sep_enter x with hcanon hCset hun hr hV hndC hCsub hcapVOut hcapBOut hdstCapI hlenW hsumW
    hw17 hdesc hvD hvM heH hiV heiN hcP hvOutP hbdOutP hhdrP hdstTank
  have hm : x.C.length + 1 < 2 ^ w := by wr_omega
  have hcapIword : x.dstCapI < 2 ^ w := by
    dsimp only [hgSpace] at hdstTank
    wr_omega
  have hcap : 1 + 2 * x.r * (x.C.length + 1) < 2 ^ w := hcanon ▸ hcapIword
  sep_step from (x.r, x.C.length)
  sep_step from x with hV' hun' hr' hcapV hcapE hcapI hNext hvLen hbdLen hvOLen hbOLen
    hvnd hvset hedges hmap hverts
  sep_run

end MinorDecomp
