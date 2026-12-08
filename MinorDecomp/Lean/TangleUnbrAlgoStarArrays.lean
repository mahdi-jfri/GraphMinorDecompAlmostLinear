module

public import MinorDecomp.Lean.TDToSBDStarArr
public import WordRAM.Std.Array
import MinorDecomp.Lean.SBDContractHelpers
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Labelled star arrays for the initialization of Lemma 11.4

The one-internal-node decomposition in the proof of Lemma 11.4 is a star.
The existing star-array builder writes its tree. Two standard slice copies
then install the original hyperedge labels at its leaves and the original
vertex labels in the arena map. This file constructs those arrays; the arena
incidences, adhesion lists, and final header are assembled separately.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The tree arrays of the initial star, with the edge and vertex labels of
the torso being decomposed in Lemma 11.4. -/
def connChipStarArrays (S : SBDState) (edges vertices : List ℕ) : SBDState :=
  let T := starArr S edges.length vertices.length
  { T with
    nLeafEdge := T.nLeafEdge.take 1 ++ (edges ++ T.nLeafEdge.drop (1 + edges.length))
    vGlob := vertices ++ T.vGlob.drop vertices.length }

private theorem starArr_structValid {S : SBDState} (hS : S.StructValid) (N n : ℕ) :
    (starArr S N n).StructValid := by
  obtain ⟨l1,l2,l3,l4,l5,l6,l7,l8,l9,l10,l11,l12,l13,l14,l15,l16,l17,l18,l19,l20,
    l21,h1,h2,h3,h4,h5,h6,h7,h8⟩ := hS
  exact ⟨by simp [starArr,l1], by simp [starArr,l2], by simp [starArr,l3], by simp [starArr,l4],
    l5, by simp [starArr,l6], by simp [starArr,l7], by simp [starArr,l8], l9,l10,
    by simp [starArr,l11], by simp [starArr,l12], by simp [starArr,l13], by simp [starArr,l14],
    by simp [starArr,l15], by simp [starArr,l16], l17,l18, by simp [starArr,l19],
    by simp [starArr,l20], l21,h1,h2,h3,h4,h5,h6,h7,h8⟩

/-- Installing labels preserves the structural array lengths and capacities. -/
theorem connChipStarArrays_structValid {S : SBDState} {edges vertices : List ℕ}
    (hS : S.StructValid) (hE : edges.length + 1 ≤ S.capN) (hV : vertices.length ≤ S.hg.capV) :
    (connChipStarArrays S edges vertices).StructValid := by
  have hT := starArr_structValid hS edges.length vertices.length
  have hLE : (connChipStarArrays S edges vertices).nLeafEdge.length = S.capN := by
    simp only [connChipStarArrays, List.length_append, List.length_take, List.length_drop,
      hT.len_nLeafEdge]
    dsimp only [starArr]
    wr_omega
  have hVG : (connChipStarArrays S edges vertices).vGlob.length = S.hg.capV := by
    simp only [connChipStarArrays, List.length_append, List.length_drop, hT.len_vGlob]
    dsimp only [starArr]
    wr_omega
  exact ⟨hT.len_nActive,hT.len_nIsLeaf,hLE,hT.len_nDeg,hT.len_nSize,hT.len_nParEdge,
    hT.len_nEdgeHead,hT.len_teActive,hT.len_teAdhHead,hT.len_teAdhLen,hT.len_hNode,hT.len_hOpp,
    hT.len_hEdge,hT.len_hPrev,hT.len_hNext,hT.len_hTorsoE,hT.len_aVert,hT.len_aNext,hVG,
    hT.len_eToH,hT.len_gMark,hT.nodeNext_le,hT.teNext_pos,hT.teNext_le,hT.adhNext_pos,
    hT.adhNext_le,hT.vNext_le,hT.hg_valid,hT.gMark_zero⟩

/-- Tree-array and label writes preserve the address bounds used by the
arena and adhesion initialization calls. -/
theorem connChipStarArrays_addrsOk {w : ℕ} {L : SBDLayout} {S : SBDState}
    (hL : L.AddrsOk S w) (edges vertices : List ℕ) :
    L.AddrsOk (connChipStarArrays S edges vertices) w :=
  hL.of_same_caps rfl rfl rfl rfl rfl rfl rfl

/-- Leaf `i+1` keeps the label of the `i`th input hyperedge. -/
theorem connChipStarArrays_leafLabel {S : SBDState} {edges vertices : List ℕ}
    (hS : S.StructValid) (hE : edges.length + 1 ≤ S.capN)
    {i : ℕ} (hi : i < edges.length) :
    (connChipStarArrays S edges vertices).nLeafEdge.getD (i + 1) 0 = edges.getD i 0 := by
  have hT := starArr_structValid hS edges.length vertices.length
  have hlen : ((starArr S edges.length vertices.length).nLeafEdge.take 1).length = 1 := by
    simp only [List.length_take, hT.len_nLeafEdge]
    change min 1 S.capN = 1
    wr_omega
  change (_ ++ (edges ++ _)).getD (i + 1) 0 = _
  rw [List.getD_append_right _ _ _ _ (by rw [hlen]; wr_omega), hlen]
  simp only [Nat.add_sub_cancel]
  exact List.getD_append _ _ _ _ hi

/-- The arena map retains the supplied original vertex labels. -/
theorem connChipStarArrays_vertexLabel (S : SBDState) (edges vertices : List ℕ)
    {i : ℕ} (hi : i < vertices.length) :
    (connChipStarArrays S edges vertices).vGlob.getD i 0 = vertices.getD i 0 :=
  List.getD_append _ _ _ _ hi

wram_def connChipStarArraysInit (arrP copyP : ℕ) (descP, edgeLabels, m, vertexLabels, n) {
  z := arrP(descP, m, n)
  leafP := mem[descP + 4]
  globP := mem[descP + 20]
  z := copyP(edgeLabels, 0, leafP, 1, m)
  z := copyP(vertexLabels, 0, globP, 0, n)
  return 0
}

/-- The star tree builder is reused for arbitrary stored torso labels.
The input store is structurally valid with room for the star and both maps. -/
def connChipStarArraysSpec (w : ℕ) : Spec (SBDLayout × SBDState × List ℕ × List ℕ) where
  pre := fun (L,S,edges,vertices) args => ⨆ (eP : ℕ) (vP : ℕ),
    ⌜args = [L.descP,eP,edges.length,vP,vertices.length] ∧ S.StructValid ∧ L.AddrsOk S w ∧
      1 ≤ edges.length ∧ edges.length + 1 ≤ S.capN ∧ edges.length + 2 ≤ S.capTE ∧
      edges.length ≤ S.hg.capE ∧ vertices.length ≤ S.hg.capV ∧
      2 * edges.length + 5 < 2 ^ w⌝ *
    sbdAssn L S * Assn.list eP edges * Assn.list vP vertices
  post := fun (L,S,edges,vertices) args result => ⨆ (eP : ℕ) (vP : ℕ),
    ⌜args = [L.descP,eP,edges.length,vP,vertices.length] ∧ result = 0 ∧
      (connChipStarArrays S edges vertices).StructValid⌝ *
    sbdAssn L (connChipStarArrays S edges vertices) * Assn.list eP edges * Assn.list vP vertices

/-- The initial star's tree arrays and arbitrary labels are built using
the existing star builder and standard slice copies, in linear time. -/
theorem connChipStarArraysInit_meets {w : ℕ} {prog : Program} {f arrP copyP : ℕ}
    (hp : prog.procs[f]? = some (connChipStarArraysInit arrP copyP))
    (harr : Meets w prog arrP ((tdsStarArrSpec w).withCost fun x _ =>
      500 * x.2.2.1 + 25 * x.2.2.2 + 600))
    (hcopy : Meets w prog copyP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15)) :
    Meets w prog f ((connChipStarArraysSpec w).withCost fun x _ =>
      550 * x.2.2.1.length + 60 * x.2.2.2.length + 800) := by
  sep_enter ⟨L,S,edges,vertices⟩ with hS hAd hpos hN hTE hE hV hw
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hnew := connChipStarArrays_structValid (edges := edges) (vertices := vertices) hS hN hV
  have hT := starArr_structValid hS edges.length vertices.length
  have hleafFits : 1 + edges.length ≤ (starArr S edges.length vertices.length).nLeafEdge.length := by
    rw [hT.len_nLeafEdge]
    change 1 + edges.length ≤ S.capN
    wr_omega
  have hvertexFits : vertices.length ≤ (starArr S edges.length vertices.length).vGlob.length := by
    rw [hT.len_vGlob]
    exact hV
  sep_step from (L,S,edges.length,vertices.length)
  sep_apply (sbdAssn_unfold L (starArr S edges.length vertices.length))
  sep_apply (sbd_list_23_eq L)
  have hdesc := hAd.descP
  sep_step
  sep_step
  sep_apply (sbd_list_23_eq L).symm
  sep_apply (sbdNodeAssn_unfold L (starArr S edges.length vertices.length))
  sep_apply (sbdArenaAssn_unfold L (starArr S edges.length vertices.length))
  sep_step from (edges, (starArr S edges.length vertices.length).nLeafEdge, 0, 1, edges.length)
  sep_step from (vertices, (starArr S edges.length vertices.length).vGlob, 0, 0, vertices.length)
  simp only [List.drop_zero,List.take_length,List.take_zero,List.nil_append,Nat.zero_add]
  simp only [sbdEdgeAssn,sbdAdhAssn]
  sep_run
  simp only [connChipStarArrays,sbdAssn,sbdNodeAssn,sbdArenaAssn,sbdEdgeAssn,sbdAdhAssn]
  sep_entail

end MinorDecomp
