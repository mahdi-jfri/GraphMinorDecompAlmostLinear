module

public import MinorDecomp.Lean.TangleUnbrAlgoMain
public import MinorDecomp.Lean.TangleUnbrAlgoDecompMod
import MinorDecomp.Lean.SBDReplaceRewireLeaf

/-!
# Linked deterministic Word-RAM program for Korhonen, Main Lemma 4.5

Links `sbdReplaceMod` (the 18 procedures of Lemmas 8.5 and 8.6) and `tangleUnbrMainMod`
(`tangleUnbrCollectRun`, `tangleUnbrMain`) on top of `lemma_11_4_modules` to obtain a complete,
self-contained deterministic Word-RAM program `link main_lemma_4_5_modules`:

* `sbdReplaceMod_noRand` and `tangleUnbrMainMod_noRand`: the two modules are deterministic;
* `sbdReplaceMod_tangleUnbrRefine_meets`: the refinement pass of Main Lemma 4.5;
* `tangleUnbrMainMod_meets`: `tangleUnbrMain` in every program that places the modules.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The 18 procedures of Korhonen, Lemmas 8.5 and 8.6 (`sbdReplaceNode` and `sbdRefineBySet`). -/
def sbdReplaceMod : Module String :=
  ⟨[("sbdCopyVertsOffset", fun _ => sbdCopyVertsOffset),
    ("sbdCopyEdgeShifted", fun idx => sbdCopyEdgeShifted (idx "hgAddEdge") (idx "hgAddInc")),
    ("sbdCopyAdhMapped", fun _ => sbdCopyAdhMapped),
    ("sbdCopyIntNodes", fun _ => sbdCopyIntNodes),
    ("sbdCopyOneIntEdgeMeta", fun idx => sbdCopyOneIntEdgeMeta (idx "sbdCopyAdhMapped")
      (idx "sbdLinkHalf")),
    ("sbdCopyOneIntEdgeHG", fun idx => sbdCopyOneIntEdgeHG (idx "sbdCopyEdgeShifted")),
    ("sbdCopyOneIntEdge", fun idx => sbdCopyOneIntEdge (idx "sbdCopyOneIntEdgeMeta")
      (idx "sbdCopyOneIntEdgeHG")),
    ("sbdCopyIntEdges", fun idx => sbdCopyIntEdges (idx "sbdCopyOneIntEdge")),
    ("sbdRewireOneLeaf", fun idx => sbdRewireOneLeaf (idx "sbdCopyEdgeShifted")
      (idx "hgDelEdge") (idx "sbdLinkHalf")),
    ("sbdRewireLeaves", fun idx => sbdRewireLeaves (idx "sbdRewireOneLeaf")),
    ("sbdSubtreeBfs", fun _ => sbdSubtreeBfs),
    ("sbdDeactPickRoot", fun _ => sbdDeactPickRoot),
    ("sbdRecomputeSubtreePar", fun idx => sbdRecomputeSubtreePar (idx "sbdDeactPickRoot")
      (idx "sbdSubtreeBfs")),
    ("sbdReplaceCopyVerts", fun idx => sbdReplaceCopyVerts (idx "sbdCopyVertsOffset")),
    ("sbdReplaceCopyNodes", fun idx => sbdReplaceCopyNodes (idx "sbdCopyIntNodes")),
    ("sbdReplaceRecompPar", fun idx => sbdReplaceRecompPar (idx "sbdRecomputeSubtreePar")),
    ("sbdReplaceNode", fun idx => sbdReplaceNode (idx "sbdReplaceCopyVerts")
      (idx "sbdReplaceCopyNodes") (idx "sbdCopyIntEdges") (idx "sbdRewireLeaves")
      (idx "sbdReplaceRecompPar")),
    ("sbdRefineBySet", fun idx => sbdRefineBySet (idx "sbdReplaceNode"))]⟩

theorem sbdReplaceMod_noRand : sbdReplaceMod.NoRand := by
  wram_no_rand

/-- Top-level Main Lemma 4.5 module (`tangleUnbrCollectRun` and `tangleUnbrMain`). -/
def tangleUnbrMainMod : Module String :=
  ⟨[("tangleUnbrCollectRun", fun idx => tangleUnbrCollectRun (idx "connChipDecomp")),
    ("tangleUnbrMain", fun idx => tangleUnbrMain (idx "tangleUnbrCollectRun")
      (idx "sbdRefineBySet"))]⟩

theorem tangleUnbrMainMod_noRand : tangleUnbrMainMod.NoRand := by
  wram_no_rand

private lemma main_hg_list_thirteen (p a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : ℕ) :
    Assn.list p [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12] =
      (p ↦ a0) * (p + 1 ↦ a1) * (p + 2 ↦ a2) * (p + 3 ↦ a3) * (p + 4 ↦ a4) *
      (p + 5 ↦ a5) * (p + 6 ↦ a6) * (p + 7 ↦ a7) * (p + 8 ↦ a8) * (p + 9 ↦ a9) *
      (p + 10 ↦ a10) * (p + 11 ↦ a11) * (p + 12 ↦ a12) := by
  simp only [Assn.list, mul_one, mul_assoc]

private lemma main_hg_list_four (p a0 a1 a2 a3 : ℕ) :
    Assn.list p [a0, a1, a2, a3] =
      (p ↦ a0) * (p + 1 ↦ a1) * (p + 2 ↦ a2) * (p + 3 ↦ a3) := by
  simp only [Assn.list, mul_one, mul_assoc]

/-- Tight 180-step cost bound for `hgAddInc` (matching the 180-step callee hypothesis of
`sbdCopyEdgeShifted_meets` in `MinorDecomp/Lean/SBDReplaceHelpers.lean`). -/
private theorem hgAddInc_meets_180 {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some hgAddInc) :
    Meets w p f ((hgAddIncSpec w).withCost fun _ _ => 180) := by
  sep_enter ⟨L, S, e, v⟩ with hV he hv hv_not hcapI hdesc hhdr hvD hvH heS heH hiV hiE hviP hviN heiN htot hdv hse
  have hres := S.addInc_valid hV he hv hv_not hcapI
  have he_lt := (hV.mem_edges_iff.mp he).1
  have he_cap : e < S.capE := lt_of_lt_of_le he_lt hV.edgeNext_le
  have hlen_vD := hV.len_vDeg
  have hlen_vH := hV.len_vIncHead
  have hlen_eS := hV.len_eSize
  have hlen_eH := hV.len_eIncHead
  have hlen_iV := hV.len_incV
  have hlen_iE := hV.len_incE
  have hlen_viP := hV.len_viPrev
  have hlen_viN := hV.len_viNext
  have hlen_eiN := hV.len_eiNext
  have hvOld_lt : S.vIncHead.getD v 0 < S.capI := by
    obtain ⟨hdll, _, _⟩ := hV.vDLL v hv
    cases hvs : S.vSlots v with
    | nil =>
      have : S.vIncHead.getD v 0 = 0 := by rw [hdll.head_eq, hvs]; rfl
      wr_omega
    | cons a as =>
      have : S.vIncHead.getD v 0 = a := by rw [hdll.head_eq, hvs]; rfl
      rw [this]
      exact lt_of_lt_of_le (hdll.bounds a (hvs ▸ List.mem_cons_self ..)).2 hV.incNext_le
  have hvH_g : S.vIncHead[v]'(by wr_omega) = S.vIncHead.getD v 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega)]; rfl
  have hvD_g : S.vDeg[v]'(by wr_omega) = S.vDeg.getD v 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega)]; rfl
  have heH_g : S.eIncHead[e]'(by wr_omega) = S.eIncHead.getD e 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega)]; rfl
  have heS_g : S.eSize[e]'(by wr_omega) = S.eSize.getD e 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega)]; rfl
  unfold hgAssn HGLayout.descList
  rw [main_hg_list_thirteen, main_hg_list_four]
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step
  rw [hvH_g] at hvOld
  sep_step -- if 0 < vOld
  · sep_step; sep_step; sep_step; sep_step; sep_step
    sep_step; sep_step; sep_step; sep_step
    rw [hvD_g] at hd; rw [heH_g] at heOld; rw [heS_g] at hsz
    have hviP_eq : ((S.viPrev.set S.incNext 0).set (S.vIncHead.getD v 0) S.incNext) =
        (S.addInc e v).viPrev := by
      dsimp only [HGState.addInc]; rw [ite_eq_left (by wr_omega : S.vIncHead.getD v 0 ≠ 0)]
    sep_apply (congrArg (Assn.list L.viPrevP) hviP_eq)
    sep_apply (main_hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
      L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP).symm
    sep_apply (main_hg_list_four L.hdrP S.edgeNext (S.incNext + 1) S.numEdges (S.totalInc + 1)).symm
    subst hvOld hd heOld hsz
    have hreasm : Assn.list L.descP L.descList *
        Assn.list L.hdrP [S.edgeNext, S.incNext + 1, S.numEdges, S.totalInc + 1] *
        Assn.list L.vDegP (S.vDeg.set v (S.vDeg.getD v 0 + 1)) *
        Assn.list L.vIncHeadP (S.vIncHead.set v S.incNext) *
        Assn.list L.vMarkP S.vMark * Assn.list L.eActiveP S.eActive *
        Assn.list L.eSizeP (S.eSize.set e (S.eSize.getD e 0 + 1)) *
        Assn.list L.eIncHeadP (S.eIncHead.set e S.incNext) *
        Assn.list L.eMarkP S.eMark * Assn.list L.incVP (S.incV.set S.incNext v) *
        Assn.list L.incEP (S.incE.set S.incNext e) * Assn.list L.viPrevP (S.addInc e v).viPrev *
        Assn.list L.viNextP (S.viNext.set S.incNext (S.vIncHead.getD v 0)) *
        Assn.list L.eiNextP (S.eiNext.set S.incNext (S.eIncHead.getD e 0)) =
        hgAssn L (S.addInc e v) := rfl
    sep_apply hreasm
    sep_run
    exact hres.1
  · sep_step; sep_step; sep_step; sep_step; sep_step
    sep_step; sep_step; sep_step; sep_step
    rw [hvD_g] at hd; rw [heH_g] at heOld; rw [heS_g] at hsz
    have hviP_eq : S.viPrev.set S.incNext 0 = (S.addInc e v).viPrev := by
      dsimp only [HGState.addInc]; rw [ite_eq_right (by wr_omega : ¬ S.vIncHead.getD v 0 ≠ 0)]
    sep_apply (congrArg (Assn.list L.viPrevP) hviP_eq)
    sep_apply (main_hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
      L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP).symm
    sep_apply (main_hg_list_four L.hdrP S.edgeNext (S.incNext + 1) S.numEdges (S.totalInc + 1)).symm
    subst hvOld hd heOld hsz
    have hreasm : Assn.list L.descP L.descList *
        Assn.list L.hdrP [S.edgeNext, S.incNext + 1, S.numEdges, S.totalInc + 1] *
        Assn.list L.vDegP (S.vDeg.set v (S.vDeg.getD v 0 + 1)) *
        Assn.list L.vIncHeadP (S.vIncHead.set v S.incNext) *
        Assn.list L.vMarkP S.vMark * Assn.list L.eActiveP S.eActive *
        Assn.list L.eSizeP (S.eSize.set e (S.eSize.getD e 0 + 1)) *
        Assn.list L.eIncHeadP (S.eIncHead.set e S.incNext) *
        Assn.list L.eMarkP S.eMark * Assn.list L.incVP (S.incV.set S.incNext v) *
        Assn.list L.incEP (S.incE.set S.incNext e) * Assn.list L.viPrevP (S.addInc e v).viPrev *
        Assn.list L.viNextP (S.viNext.set S.incNext (S.vIncHead.getD v 0)) *
        Assn.list L.eiNextP (S.eiNext.set S.incNext (S.eIncHead.getD e 0)) =
        hgAssn L (S.addInc e v) := rfl
    sep_apply hreasm
    sep_run
    exact hres.1

/-- Tight 60-step cost bound for `sbdLinkHalf` (matching the 60-step callee hypothesis of
`sbdCopyOneIntEdgeMeta_meets` and `sbdRewireOneLeaf_meets`). -/
private theorem sbdLinkHalf_meets_60 {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some sbdLinkHalf) :
    Meets w p f ((sbdLinkHalfSpec w).withCost fun _ _ => 60) := by
  sep_enter ⟨nEdgeHead, hNode, hPrev, hNext, capH, t, h, slots⟩
    with ht_lt hh_hn hh_pos hh_cap hh_not hpl hnl hdll heh hhn hhp hhx
  have hh_p : h < hPrev.length := lt_of_lt_of_le hh_cap hpl
  have hh_n : h < hNext.length := lt_of_lt_of_le hh_cap hnl
  have hold_g : nEdgeHead.getD t 0 = nEdgeHead[t]'ht_lt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_lt]; rfl
  wr_set old := nEdgeHead.getD t 0
  have hold_mem : 0 < old → old ∈ slots := fun hpos => by
    rw [hdll.head_eq] at hpos ⊢
    cases hslots : slots with
    | nil => simp [hslots] at hpos
    | cons s _ => exact List.mem_cons_self
  have hcons := hdll.cons_fresh hh_pos hh_cap hh_not hpl hnl
  sep_step; rw [← hold_g]
  sep_step; sep_step; sep_step; sep_step
  · have hold_p : old < hPrev.length := lt_of_lt_of_le (hdll.bounds old (hold_mem hcond)).2 hpl
    have hc : ValidDLL h ((hPrev.set h 0).set old h) (hNext.set h old) capH (h :: slots) := by
      have hne : ¬ (nEdgeHead.getD t 0 == 0) = true := by
        rw [beq_iff_eq]; intro heq; have : 0 < nEdgeHead.getD t 0 := hcond; wr_omega
      have h1 : ValidDLL h (if (nEdgeHead.getD t 0 == 0) = true then hPrev.set h 0
          else (hPrev.set h 0).set (nEdgeHead.getD t 0) h) (hNext.set h (nEdgeHead.getD t 0))
          capH (h :: slots) := hcons
      rw [ite_eq_right hne] at h1; exact h1
    sep_run
    · rw [hg_getD_set_self ht_lt]; exact hc
    · intro x hx1 hx2
      have hx_old : old ≠ x := fun heq => hx2 (heq ▸ hold_mem hcond)
      exact ⟨by rw [hg_getD_set_ne hx_old, hg_getD_set_ne (Ne.symm hx1)],
             hg_getD_set_ne (Ne.symm hx1)⟩
  · have hc : ValidDLL h (hPrev.set h 0) (hNext.set h old) capH (h :: slots) := by
      have heq : (nEdgeHead.getD t 0 == 0) = true := by
        rw [beq_iff_eq]; have : nEdgeHead.getD t 0 ≤ 0 := hcond; wr_omega
      have h1 : ValidDLL h (if (nEdgeHead.getD t 0 == 0) = true then hPrev.set h 0
          else (hPrev.set h 0).set (nEdgeHead.getD t 0) h) (hNext.set h (nEdgeHead.getD t 0))
          capH (h :: slots) := hcons
      rw [ite_eq_left heq] at h1; exact h1
    sep_run
    · rw [hg_getD_set_self ht_lt]; exact hc

/-- Linked Main Lemma 4.5 refinement pass for `sbdRefineBySet` inside any program placing
`hgOpsMod`, `connChipDecompMod` (for `sbdLinkHalf`), and `sbdReplaceMod`. -/
theorem sbdReplaceMod_tangleUnbrRefine_meets {w kTangle : ℕ} {prog : Program} {idx : String → ℕ}
    (hhg : hgOpsMod.Placed prog idx) (hdec : connChipDecompMod.Placed prog idx)
    (hrep : sbdReplaceMod.Placed prog idx) :
    Meets w prog (idx "sbdRefineBySet") ((tangleUnbrRefineSpec w kTangle).withCost fun x _ =>
      tangleUnbrRefineRemWork x.1 0 + 40) := by
  have hInc := hgAddInc_meets_180 (w := w) (hhg.get (n := "hgAddInc") (by unfold hgOpsMod; wram_module_mem))
  have hAddE := hgAddEdge_meets (w := w) (hhg.get (n := "hgAddEdge") (by unfold hgOpsMod; wram_module_mem))
  have hUnl := hgUnlinkSlot_meets (w := w) (hhg.get (n := "hgUnlinkSlot") (by unfold hgOpsMod; wram_module_mem))
  have hDel := hgDelEdge_meets (hhg.get (n := "hgDelEdge") (by unfold hgOpsMod; wram_module_mem)) hUnl
  have hLink := sbdLinkHalf_meets_60 (w := w) (hdec.get (n := "sbdLinkHalf") (by unfold connChipDecompMod; wram_module_mem))
  have hCV := sbdCopyVertsOffset_meets (w := w)
    (hrep.get (n := "sbdCopyVertsOffset") (by unfold sbdReplaceMod; wram_module_mem))
  have hCE := sbdCopyEdgeShifted_meets
    (hrep.get (n := "sbdCopyEdgeShifted") (by unfold sbdReplaceMod; wram_module_mem)) hAddE hInc
  have hCA := sbdCopyAdhMapped_meets (w := w)
    (hrep.get (n := "sbdCopyAdhMapped") (by unfold sbdReplaceMod; wram_module_mem))
  have hCN := sbdCopyIntNodes_meets (w := w)
    (hrep.get (n := "sbdCopyIntNodes") (by unfold sbdReplaceMod; wram_module_mem))
  have hOM := sbdCopyOneIntEdgeMeta_meets
    (hrep.get (n := "sbdCopyOneIntEdgeMeta") (by unfold sbdReplaceMod; wram_module_mem)) hCA hLink
  have hOH := sbdCopyOneIntEdgeHG_meets
    (hrep.get (n := "sbdCopyOneIntEdgeHG") (by unfold sbdReplaceMod; wram_module_mem)) hCE
  have hOE := sbdCopyOneIntEdge_meets
    (hrep.get (n := "sbdCopyOneIntEdge") (by unfold sbdReplaceMod; wram_module_mem)) hOM hOH
  have hCIE := sbdCopyIntEdges_meets
    (hrep.get (n := "sbdCopyIntEdges") (by unfold sbdReplaceMod; wram_module_mem)) hOE
  have hROL := sbdRewireOneLeaf_meets
    (hrep.get (n := "sbdRewireOneLeaf") (by unfold sbdReplaceMod; wram_module_mem)) hCE hDel hLink
  have hRL := sbdRewireLeaves_meets
    (hrep.get (n := "sbdRewireLeaves") (by unfold sbdReplaceMod; wram_module_mem)) hROL
  have hBfs := sbdSubtreeBfs_meets (w := w)
    (hrep.get (n := "sbdSubtreeBfs") (by unfold sbdReplaceMod; wram_module_mem))
  have hPick := sbdDeactPickRoot_meets (w := w)
    (hrep.get (n := "sbdDeactPickRoot") (by unfold sbdReplaceMod; wram_module_mem))
  have hRP := sbdRecomputeSubtreePar_meets
    (hrep.get (n := "sbdRecomputeSubtreePar") (by unfold sbdReplaceMod; wram_module_mem)) hPick hBfs
  have hRCV := sbdReplaceCopyVerts_meets
    (hrep.get (n := "sbdReplaceCopyVerts") (by unfold sbdReplaceMod; wram_module_mem)) hCV
  have hRCN := sbdReplaceCopyNodes_meets
    (hrep.get (n := "sbdReplaceCopyNodes") (by unfold sbdReplaceMod; wram_module_mem)) hCN
  have hRRP := sbdReplaceRecompPar_meets
    (hrep.get (n := "sbdReplaceRecompPar") (by unfold sbdReplaceMod; wram_module_mem)) hRP
  have hRN := sbdReplaceNode_meets
    (hrep.get (n := "sbdReplaceNode") (by unfold sbdReplaceMod; wram_module_mem))
    hRCV hRCN hCIE hRL hRRP
  exact tangleUnbrRefine_meets
    (hrep.get (n := "sbdRefineBySet") (by unfold sbdReplaceMod; wram_module_mem)) hRN

/-! ## Complete 10-module deterministic Word-RAM program for Main Lemma 4.5 -/

/-- The 10 pairwise-disjoint deterministic modules forming the complete program for
**Korhonen, Main Lemma 4.5 (`the:highlevel:makektangleunbreakable`)**. -/
def main_lemma_4_5_modules : List (Module String) :=
  lemma_11_4_modules ++ [sbdReplaceMod, tangleUnbrMainMod]

/-- Generic linked **Korhonen, Main Lemma 4.5** inside any program placing all 10 modules. -/
theorem tangleUnbrMainMod_meets {w : ℕ} {prog : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (harr : arrayMod.Placed prog idx) (hstk : stackMod.Placed prog idx)
    (hinc : MinorDecomp.Wram.incMod.Placed prog idx) (hcomp : MinorDecomp.Wram.compMod.Placed prog idx)
    (hfl : Flow.flowMod.Placed prog idx) (hhg : hgOpsMod.Placed prog idx)
    (hseed : connChipSeedMod.Placed prog idx) (hdec : connChipDecompMod.Placed prog idx)
    (hrep : sbdReplaceMod.Placed prog idx) (hmain : tangleUnbrMainMod.Placed prog idx) :
    Meets w prog (idx "tangleUnbrMain")
      ((tangleUnbrMainSpec w).withCost fun I _ => tangleUnbrMainCost I.S0 I.s I.k) := by
  have hDecomp := connChipDecompMod_meets hw harr hstk hinc hcomp hfl hhg hseed hdec
  have hCollect := tangleUnbrCollectRun_meets
    (hmain.get (n := "tangleUnbrCollectRun") (by unfold tangleUnbrMainMod; wram_module_mem)) hDecomp
  exact tangleUnbrMain_meets
    (hmain.get (n := "tangleUnbrMain") (by unfold tangleUnbrMainMod; wram_module_mem))
    hCollect (fun _ => sbdReplaceMod_tangleUnbrRefine_meets hhg hdec hrep)

end MinorDecomp
