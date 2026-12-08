module

public import MinorDecomp.Lean.HGraphDelBd
import MinorDecomp.Lean.TangleUnbrAlgoStarCost
import MinorDecomp.Wram.FastArithHook

/-!
# Computing one leaf adhesion of the initial star

In Lemma 11.4 the initial star's leaf for hyperedge `e` has adhesion
`bd({e})`. This procedure writes the singleton into a one-word scratch list
and calls the existing boundary computation. It preserves the source
hypergraph, including its cleared scratch marks, and returns lists for both
the incidence set and the boundary. Private vertices are omitted from the
boundary by the existing computation.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

wram_def connChipStarBoundary (boundaryP : ℕ)
    (descP, e, singletonP, vOut, bdOut, outHdr) {
  mem[singletonP] := e
  result := boundaryP(descP, singletonP, 1, vOut, bdOut, outHdr)
  return result
}

/-- Computing the leaf adhesion from an arbitrary initial scratch word.
Both output arrays have room for all incidences of the source hyperedge. -/
def connChipStarBoundarySpec (w : ℕ) : Spec (HGLayout × HGState × ℕ × List ℕ × List ℕ) where
  pre := fun (L,S,e,vOut,bdOut) args =>
    ⨆ (singleP : ℕ) (vP : ℕ) (bP : ℕ) (hdr : ℕ) (scratch : ℕ) (a0 : ℕ) (a1 : ℕ),
      ⌜args = [L.descP,e,singleP,vP,bP,hdr] ∧ S.Valid ∧ e ∈ S.toHGraph.edges ∧
        (S.toHGraph.inc e).card ≤ vOut.length ∧ (S.toHGraph.inc e).card ≤ bdOut.length ∧
        2 < 2 ^ w ∧ L.descP + 13 < 2 ^ w ∧
        L.vDegP + S.capV < 2 ^ w ∧ L.vMarkP + S.capV < 2 ^ w ∧
        L.eIncHeadP + S.capE < 2 ^ w ∧ L.incVP + S.capI < 2 ^ w ∧
        L.eiNextP + S.capI < 2 ^ w ∧ singleP + 1 < 2 ^ w ∧
        vP + vOut.length < 2 ^ w ∧ bP + bdOut.length < 2 ^ w ∧ hdr + 2 < 2 ^ w⌝ *
      hgAssn L S * Assn.list singleP [scratch] * Assn.list vP vOut * Assn.list bP bdOut *
      (hdr ↦ a0) * (hdr + 1 ↦ a1)
  post := fun (L,S,e,vOut,bdOut) args result =>
    ⨆ (singleP : ℕ) (vP : ℕ) (bP : ℕ) (hdr : ℕ)
      (vs : List ℕ) (bs : List ℕ) (vLen : ℕ),
      ⌜args = [L.descP,e,singleP,vP,bP,hdr] ∧
        vs.length = vOut.length ∧ bs.length = bdOut.length ∧
        vLen ≤ vOut.length ∧ result ≤ bdOut.length ∧
        (vs.take vLen).Nodup ∧ (vs.take vLen).toFinset = S.toHGraph.inc e ∧
        (bs.take result).Nodup ∧ (bs.take result).toFinset = S.toHGraph.bd {e} ∧
        vLen = (S.toHGraph.inc e).card ∧ result = S.toHGraph.lam {e}⌝ *
      hgAssn L S * Assn.list singleP [e] * Assn.list vP vs * Assn.list bP bs *
      (hdr ↦ vLen) * (hdr + 1 ↦ result)

/-- One initial leaf adhesion is computed in time linear in its hyperedge's
incidences, using the verified boundary procedure. -/
theorem connChipStarBoundary_meets {w : ℕ} {prog : Program} {f boundaryP : ℕ}
    (hp : prog.procs[f]? = some (connChipStarBoundary boundaryP))
    (hboundary : Meets w prog boundaryP ((hgComputeBdSpec w).withCost
      fun x _ => 220 * edgeSetWork x.2.1.toHGraph x.2.2.1 + 150)) :
    Meets w prog f ((connChipStarBoundarySpec w).withCost
      fun x _ => 220 * (x.2.1.toHGraph.inc x.2.2.1).card + 700) := by
  sep_enter ⟨L,S,e,vOut,bdOut⟩ with hV he hv hb hw hd hvd hvm heh hiv hin hsp hvp hbp hhp
  have hnd : ([e] : List ℕ).Nodup := List.nodup_singleton e
  have hsub : ∀ a ∈ ([e] : List ℕ), a ∈ S.toHGraph.edges := by
    intro a ha
    simpa only [List.mem_singleton.mp ha] using he
  have hvs : S.toHGraph.edgeVerts ({e} : Finset ℕ) = S.toHGraph.inc e :=
    S.toHGraph.edgeVerts_singleton e
  have hwork : edgeSetWork S.toHGraph [e] = (S.toHGraph.inc e).card + 2 := by
    simp [edgeSetWork]
  -- single-edge incidence sums fit in the output buffers
  have hvSum : (List.map (fun e => (S.toHGraph.inc e).card) [e]).sum ≤ vOut.length := by
    simpa using hv
  have hbSum : (List.map (fun e => (S.toHGraph.inc e).card) [e]).sum ≤ bdOut.length := by
    simpa using hb
  sep_step
  sep_step from (L,S,[e],vOut,bdOut)
  simp only [List.toFinset_cons,List.toFinset_nil,Finset.insert_empty,HGraph.edgeVerts_singleton] at *
  sep_run

end MinorDecomp
