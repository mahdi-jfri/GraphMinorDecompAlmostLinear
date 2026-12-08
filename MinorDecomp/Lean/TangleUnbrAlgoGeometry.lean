module

public import MinorDecomp.Lean.TangleUnbrAlgoConnected
public import MinorDecomp.Lean.TangleUnbrAlgoTest
import MinorDecomp.Wram.FastArithHook

/-!
# The geometric checks in Korhonen's Lemma 11.2

In Section 11 of arXiv:2411.02658v1, the connchip test first checks the
boundary order, the sizes of the two sides, the number of incident vertices, and
internal connectivity. This file computes the boundary and vertex counts with
Lemma 3.10, performs the numerical tests, and uses Lemma 3.13 for connectivity.
The total edge count is a runtime argument obtained from the hypergraph store.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The hypergraph, tested edge list, work arrays, and parameters of Lemma 11.2. -/
structure ConnChipGeometryIn where
  L : HGLayout
  S : HGState
  A : List ℕ
  vOut : List ℕ
  bdOut : List ℕ
  bipEs : List ℕ
  s : ℕ
  k : ℕ

/-- Compute and test the geometric conditions before the two linkedness tests. -/
wram_def connChipGeometry (bdP sizesP connectedP : ℕ)
    (descP, aPtr, aLen, vOut, bdOut, outHdr, bipBuf, tankP, total, s, k) {
  boundary := bdP(descP, aPtr, aLen, vOut, bdOut, outHdr)
  vertices := mem[outHdr]
  ok := sizesP(boundary, aLen, total, vertices, s, k)
  if ok == 0 { return 0 }
  r := connectedP(descP, aPtr, aLen, vOut, bdOut, outHdr, bipBuf, tankP)
  return r
}

/-- Lemma 11.2 up to the linkedness tests. The workspace is that of Lemma 3.13.
The result is 1 exactly when all connchip conditions other than well-linkedness
hold. The hypergraph and the tested list are preserved. -/
def connChipGeometrySpec (w : ℕ) : Spec ConnChipGeometryIn where
  pre x args :=
    ⨆ (aPtr : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (outHdr : ℕ) (a0 : ℕ) (a1 : ℕ) (a2 : ℕ)
      (bipBuf : ℕ) (b0 : ℕ) (b1 : ℕ) (tankP : ℕ) (remTank : ℕ),
      let sumInc := (x.A.map fun e => (x.S.toHGraph.inc e).card).sum
      let tankNeed := 3 * (x.A.length + sumInc) + 1 + 4 * sumInc
      ⌜args = [x.L.descP, aPtr, x.A.length, vOutP, bdOutP, outHdr, bipBuf, tankP,
          x.S.numEdges, x.s, x.k] ∧
        x.S.Valid ∧ x.A.Nodup ∧ (∀ e ∈ x.A, e ∈ x.S.toHGraph.edges) ∧
        sumInc ≤ x.vOut.length ∧ sumInc ≤ x.bdOut.length ∧ 2 * sumInc ≤ x.bipEs.length ∧
        x.A.length + sumInc + 2 < 2 ^ w ∧ 2 < 2 ^ w ∧
        x.L.descP + 13 < 2 ^ w ∧ x.L.vDegP + x.S.capV < 2 ^ w ∧
        x.L.vMarkP + x.S.capV < 2 ^ w ∧ x.L.eIncHeadP + x.S.capE < 2 ^ w ∧
        x.L.incVP + x.S.capI < 2 ^ w ∧ x.L.eiNextP + x.S.capI < 2 ^ w ∧
        aPtr + x.A.length < 2 ^ w ∧ vOutP + x.vOut.length < 2 ^ w ∧
        bdOutP + x.bdOut.length < 2 ^ w ∧ outHdr + 3 < 2 ^ w ∧
        bipBuf + 2 + x.bipEs.length < 2 ^ w ∧ tankP + tankNeed < 2 ^ w⌝ *
      hgAssn x.L x.S * Assn.list aPtr x.A * Assn.list vOutP x.vOut *
      Assn.list bdOutP x.bdOut * (outHdr ↦ a0) * (outHdr + 1 ↦ a1) * (outHdr + 2 ↦ a2) *
      (bipBuf ↦ b0) * (bipBuf + 1 ↦ b1) * Assn.list (bipBuf + 2) x.bipEs *
      Assn.tank tankP (tankNeed + remTank)
  post x args r :=
    ⨆ (aPtr : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (outHdr : ℕ) (bipBuf : ℕ) (tankP : ℕ),
      ⌜args = [x.L.descP, aPtr, x.A.length, vOutP, bdOutP, outHdr, bipBuf, tankP,
          x.S.numEdges, x.s, x.k] ∧ (r = 0 ∨ r = 1) ∧
        (r = 1 ↔ x.S.toHGraph.lam x.A.toFinset < x.k ∧ 2 ≤ x.A.length ∧
          2 ≤ (x.S.toHGraph.compl x.A.toFinset).card ∧
          (x.S.toHGraph.edgeVerts x.A.toFinset).card ≤ x.s ∧
          x.S.toHGraph.IsInternallyConnected x.A.toFinset)⌝ *
      hgAssn x.L x.S * Assn.list aPtr x.A

/-- All geometric tests of Lemma 11.2 take linear incidence work. -/
theorem connChipGeometry_meets {w : ℕ} {p : Program} {f bdP sizesP connectedP : ℕ}
    (hp : p.procs[f]? = some (connChipGeometry bdP sizesP connectedP))
    (hb : Meets w p bdP ((hgComputeBdSpec w).withCost fun x _ =>
      220 * edgeSetWork x.2.1.toHGraph x.2.2.1 + 150))
    (hsz : Meets w p sizesP ((connChipSizesSpec w).withCost fun _ _ => 60))
    (hc : Meets w p connectedP ((connChipConnectedSpec w).withCost fun x _ =>
      1800 * edgeSetWork x.2.1.toHGraph x.2.2.1 + 1400)) :
    Meets w p f ((connChipGeometrySpec w).withCost fun x _ =>
      2200 * edgeSetWork x.S.toHGraph x.A + 1800) := by
  sep_enter ⟨L, S, A, vOut, bdOut, bipEs, s, k⟩ with hV hnd hAE hv hbO he hfit hw
    hd hdeg hmark hhead hinc hnext haP hvP hbP hhP heP htP
  have hA : A.toFinset ⊆ S.toHGraph.edges := fun e he => hAE e (List.mem_toFinset.mp he)
  have hcard : A.toFinset.card = A.length := List.toFinset_card_of_nodup hnd
  have htotal : S.toHGraph.edges.card = S.numEdges := hV.numEdges_eq.symm
  sep_step from (L, S, A, vOut, bdOut)
  have hvlen : vOut'.length = vOut.length := by assumption
  have hblen : bdOut'.length = bdOut.length := by assumption
  have hbval : boundary = S.toHGraph.lam A.toFinset := by assumption
  have hvval : vLen = (S.toHGraph.edgeVerts A.toFinset).card := by assumption
  sep_step
  sep_step from (S.toHGraph, A.toFinset, s, k)
  sep_step
  · have hnot : ¬ (S.toHGraph.lam A.toFinset < k ∧ 2 ≤ A.length ∧
        2 ≤ (S.toHGraph.compl A.toFinset).card ∧
        (S.toHGraph.edgeVerts A.toFinset).card ≤ s) := by
      intro hnum
      have := h_10.mpr (by simpa only [hcard] using hnum)
      wr_omega
    sep_run
  · have hnum := h_10.mp (show ok = 1 by wr_omega)
    sep_step
    sep_step from (L, S, A, vOut', bdOut', bipEs)
    sep_run
    exact ⟨fun hr => ⟨hnum.1, hcard ▸ hnum.2.1, hnum.2.2.1,
      hnum.2.2.2, h_12.mp hr⟩, fun hgeo => h_12.mpr hgeo.2.2.2.2⟩

end MinorDecomp
