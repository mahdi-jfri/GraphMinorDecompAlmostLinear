module

public import MinorDecomp.Lean.HGraphOpsBase
public import MinorDecomp.Lean.SBDSplitHelpers
import MinorDecomp.Lean.SBDContractHelpers
import MinorDecomp.Lean.LocalChipPick
import MinorDecomp.Wram.FastArithHook

/-!
# Installing one initial star edge

The initial star in Lemma 11.4 has one center-torso edge for each original
hyperedge. Its incidences are the singleton boundary in local arena labels.
The corresponding tree-edge adhesion uses the same boundary in original
vertex labels. This procedure inserts the arena edge, maps its vertices
through the arena map, and appends that mapped list to the adhesion pool.
All three operations reuse the stored hypergraph and superbranch procedures.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Input arrays and the current allocation positions for one star edge. -/
structure ConnChipStarInstallIn where
  L : SBDLayout
  S : SBDState
  localVertices : List ℕ
  mappedBuffer : List ℕ
  len : ℕ

/-- The logical store after inserting one center edge and its adhesion.
The header's adhesion cursor is represented by the loop's current cursor
until the star initializer writes the final header. -/
def connChipStarInstalled (S : SBDState) (hg : HGState)
    (aV aN slots : List ℕ) (len : ℕ) : SBDState :=
  { S with hg := hg
           teAdhHead := S.teAdhHead.set (S.hg.edgeNext + 1) (slots.headD 0)
           teAdhLen := S.teAdhLen.set (S.hg.edgeNext + 1) len
           aVert := aV
           aNext := aN
           adhNext := S.adhNext + len }

/-- Inserting the next star edge preserves the structural capacities and
array lengths needed for the next insertion. -/
theorem connChipStarInstalled_structValid {S : SBDState} {hg : HGState}
    {aV aN slots : List ℕ} {len : ℕ}
    (hS : S.StructValid) (hhg : hg.Valid)
    (hcV : hg.capV = S.hg.capV) (hcE : hg.capE = S.hg.capE)
    (hlV : aV.length = S.aVert.length) (hlN : aN.length = S.aNext.length)
    (hroom : S.adhNext + len ≤ S.capA) :
    (connChipStarInstalled S hg aV aN slots len).StructValid := by
  exact ⟨hS.len_nActive,hS.len_nIsLeaf,hS.len_nLeafEdge,hS.len_nDeg,hS.len_nSize,
    hS.len_nParEdge,hS.len_nEdgeHead,hS.len_teActive,
    by simpa only [connChipStarInstalled,List.length_set] using hS.len_teAdhHead,
    by simpa only [connChipStarInstalled,List.length_set] using hS.len_teAdhLen,
    hS.len_hNode,hS.len_hOpp,hS.len_hEdge,hS.len_hPrev,hS.len_hNext,hS.len_hTorsoE,
    hlV.trans hS.len_aVert,hlN.trans hS.len_aNext,
    hS.len_vGlob.trans hcV.symm,hS.len_eToH.trans hcE.symm,hS.len_gMark,
    hS.nodeNext_le,hS.teNext_pos,hS.teNext_le,
    by dsimp only [connChipStarInstalled]; have := hS.adhNext_pos; wr_omega,
    hroom,by dsimp only [connChipStarInstalled]; rw [hcV]; exact hS.vNext_le,
    hhg,hS.gMark_zero⟩

/-- An insertion leaves every earlier adhesion list intact, including its
links and original vertex labels, while increasing the pool bound. -/
theorem connChipStarInstalled_preserves_adhesion {S : SBDState} {hg : HGState}
    {aV aN slots oldSlots : List ℕ} {len te : ℕ}
    (hne : te ≠ S.hg.edgeNext + 1)
    (hsll : ValidSLL (S.teAdhHead.getD te 0) S.aNext S.adhNext oldSlots)
    (hold : ∀ s < S.adhNext,
      aV.getD s 0 = S.aVert.getD s 0 ∧ aN.getD s 0 = S.aNext.getD s 0) :
    let T := connChipStarInstalled S hg aV aN slots len
    ValidSLL (T.teAdhHead.getD te 0) T.aNext T.adhNext oldSlots ∧
    oldSlots.map (fun s => T.aVert.getD s 0) = oldSlots.map (fun s => S.aVert.getD s 0) := by
  dsimp only [connChipStarInstalled]
  constructor
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by wr_omega),
      ← List.getD_eq_getElem?_getD]
    exact (hsll.congr_nxt fun s hs => (hold s (hsll.bounds s hs).2).2).mono_cap (by wr_omega)
  · exact List.map_congr_left fun s hs => (hold s (hsll.bounds s hs).2).1

wram_def connChipStarInstall (edgeP incP mapP adhP : ℕ)
    (hgDescP, ahP, alP, avP, anP, globP, localP, mappedP, adhNext, len) {
  e := edgeP(hgDescP)
  z := incP(hgDescP, e, localP, len)
  z := mapP(globP, localP, mappedP, len)
  next := adhP(ahP, alP, avP, anP, adhNext, e + 1, mappedP, len)
  return next
}

/-- Install a boundary in local labels in the arena and in original labels
in the adhesion pool. The header is written after all star edges are installed. -/
def connChipStarInstallSpec (w : ℕ) : Spec ConnChipStarInstallIn where
  pre x args := ⨆ (localP : ℕ) (mappedP : ℕ),
    let L := x.L
    let S := x.S
    ⌜args = [L.hgL.descP,L.teAdhHeadP,L.teAdhLenP,L.aVertP,L.aNextP,L.vGlobP,
        localP,mappedP,S.adhNext,x.len] ∧ S.StructValid ∧ L.AddrsOk S w ∧
      S.hg.edgeNext < S.hg.capE ∧ S.hg.incNext + x.len ≤ S.hg.capI ∧
      S.hg.totalInc + x.len < 2 ^ w ∧ S.hg.numEdges + 1 < 2 ^ w ∧
      (∀ v < S.hg.capV, S.hg.vDeg.getD v 0 + 1 < 2 ^ w) ∧
      S.adhNext + x.len ≤ S.capA ∧ S.hg.edgeNext + 1 < S.capTE ∧
      x.len ≤ x.localVertices.length ∧ x.len ≤ x.mappedBuffer.length ∧
      (x.localVertices.take x.len).Nodup ∧
      (∀ v ∈ x.localVertices.take x.len, v < S.hg.capV) ∧
      x.len + 1 < 2 ^ w ∧ localP + x.localVertices.length < 2 ^ w ∧
      mappedP + x.mappedBuffer.length < 2 ^ w⌝ *
    hgAssn L.hgL S.hg * Assn.list L.teAdhHeadP S.teAdhHead *
    Assn.list L.teAdhLenP S.teAdhLen * Assn.list L.aVertP S.aVert *
    Assn.list L.aNextP S.aNext * Assn.list L.vGlobP S.vGlob *
    Assn.list localP x.localVertices * Assn.list mappedP x.mappedBuffer
  post x args result := ⨆ (localP : ℕ) (mappedP : ℕ) (hg : HGState)
      (aV : List ℕ) (aN : List ℕ) (slots : List ℕ) (mapped : List ℕ),
    let L := x.L
    let S := x.S
    let e := S.hg.edgeNext
    ⌜args = [L.hgL.descP,L.teAdhHeadP,L.teAdhLenP,L.aVertP,L.aNextP,L.vGlobP,
        localP,mappedP,S.adhNext,x.len] ∧ result = S.adhNext + x.len ∧
      hg.Valid ∧ hg.capV = S.hg.capV ∧ hg.capE = S.hg.capE ∧ hg.capI = S.hg.capI ∧
      hg.edgeNext = e + 1 ∧ hg.incNext = S.hg.incNext + x.len ∧
      hg.totalInc = S.hg.totalInc + x.len ∧
      hg.toHGraph.edges = insert e S.hg.toHGraph.edges ∧
      hg.toHGraph.inc e = (x.localVertices.take x.len).toFinset ∧
      (∀ e' ≠ e, hg.toHGraph.inc e' = S.hg.toHGraph.inc e') ∧
      aV.length = S.aVert.length ∧ aN.length = S.aNext.length ∧
      ValidSLL (slots.headD 0) aN result slots ∧ slots.length = x.len ∧
      (∀ s ∈ slots, S.adhNext ≤ s ∧ s < S.adhNext + x.len) ∧
      slots.map (fun s => aV.getD s 0) =
        ((x.localVertices.take x.len).map (fun v => S.vGlob.getD v 0)).reverse ∧
      (∀ s < S.adhNext, aV.getD s 0 = S.aVert.getD s 0 ∧ aN.getD s 0 = S.aNext.getD s 0) ∧
      mapped.length = x.mappedBuffer.length ∧
      mapped.take x.len = (x.localVertices.take x.len).map (fun v => S.vGlob.getD v 0) ∧
      (connChipStarInstalled S hg aV aN slots x.len).StructValid⌝ *
    hgAssn L.hgL hg * Assn.list L.teAdhHeadP (S.teAdhHead.set (e+1) (slots.headD 0)) *
    Assn.list L.teAdhLenP (S.teAdhLen.set (e+1) x.len) * Assn.list L.aVertP aV *
    Assn.list L.aNextP aN * Assn.list L.vGlobP S.vGlob *
    Assn.list localP x.localVertices * Assn.list mappedP mapped

/-- The arena incidence list and its mapped adhesion are installed in linear
time by the verified insertion, map, and adhesion procedures. -/
theorem connChipStarInstall_meets {w : ℕ} {prog : Program} {f edgeP incP mapP adhP : ℕ}
    (hp : prog.procs[f]? = some (connChipStarInstall edgeP incP mapP adhP))
    (hedge : Meets w prog edgeP ((hgAddEdgeSpec w).withCost fun _ _ => 80))
    (hinc : Meets w prog incP ((hgAddIncListSpec w).withCost fun x _ => 240 * x.2.2.2.2 + 50))
    (hmap : Meets w prog mapP ((sbdMapGlobListSpec w).withCost fun x _ => 45 * x.2.2.2 + 30))
    (hadh : Meets w prog adhP ((sbdAddAdhListSpec w).withCost
      fun x _ => 50 * x.2.2.2.2.2.2.2 + 50)) :
    Meets w prog f ((connChipStarInstallSpec w).withCost fun x _ => 400 * x.len + 400) := by
  sep_enter ⟨L,S,vs,buf,len⟩ with hSV hA hE hI htot hnum hdeg hpool hte hlen hbuf hnd hlocal hw hvp hbp
  have hV := hSV.hg_valid
  have a1 := hA.hgDescP
  have a2 := hA.hgHdrP
  have a3 := hA.hgEActiveP
  have a4 := hA.hgESizeP
  have a5 := hA.hgEIncHeadP
  sep_step from (L.hgL,S.hg)
  have hmem : S.hg.edgeNext ∈ S.hg.addEdge.toHGraph.edges := by
    rw [h_2]
    exact Finset.mem_insert_self _ _
  -- expose `S.hg.addEdge` bounds without unfolding inside `sep_step`
  have b1 : L.hgL.vDegP + S.hg.addEdge.capV < 2 ^ w := hA.hgVDegP
  have b2 : L.hgL.vIncHeadP + S.hg.addEdge.capV < 2 ^ w := hA.hgVIncHeadP
  have b3 : L.hgL.incVP + S.hg.addEdge.capI < 2 ^ w := hA.hgIncVP
  have b4 : L.hgL.incEP + S.hg.addEdge.capI < 2 ^ w := hA.hgIncEP
  have b5 : L.hgL.viPrevP + S.hg.addEdge.capI < 2 ^ w := hA.hgViPrevP
  have b6 : L.hgL.viNextP + S.hg.addEdge.capI < 2 ^ w := hA.hgViNextP
  have b7 : L.hgL.eiNextP + S.hg.addEdge.capI < 2 ^ w := hA.hgEiNextP
  have b8 : L.hgL.eSizeP + S.hg.addEdge.capE < 2 ^ w := a4
  have b9 : L.hgL.eIncHeadP + S.hg.addEdge.capE < 2 ^ w := a5
  have b10 : S.hg.addEdge.incNext + len ≤ S.hg.addEdge.capI := hI
  have b11 : S.hg.addEdge.totalInc + len < 2 ^ w := htot
  sep_step from (L.hgL,S.hg.addEdge,S.hg.edgeNext,vs,len)
  have hvg := hSV.len_vGlob
  have hvgP := hA.vGlobP
  have hindices : ∀ i < len, vs.getD i 0 < S.vGlob.length := by
    intro i hi
    rw [hvg]
    apply hlocal
    exact getD_mem_take hi hlen
  sep_step from (S.vGlob,vs,buf,len)
  have c1 := hSV.len_teAdhHead
  have c2 := hSV.len_teAdhLen
  have c3 := hSV.len_aVert
  have c4 := hSV.len_aNext
  have c5 := hSV.adhNext_pos
  have d1 := hA.teAdhHeadP
  have d2 := hA.teAdhLenP
  have d3 := hA.aVertP
  have d4 := hA.aNextP
  sep_step from (S.teAdhHead,S.teAdhLen,S.aVert,S.aNext,S.adhNext,S.hg.edgeNext+1,outBuf',len)
  have hstate : (connChipStarInstalled S S' aVert' aNext' slots len).StructValid :=
    connChipStarInstalled_structValid hSV (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) hpool
  rw [h_17] at h_24
  sep_run
  -- unfold `addEdge` fields to match `S.hg`
  all_goals (dsimp only [HGState.addEdge] at *; assumption)

end MinorDecomp
