module

public import MinorDecomp.Dyn.WramClosureEnumStep
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Single-Iteration Body (`clEnumIter`) for `clEnumSubsets`

Implements and verifies `clEnumIter` (`clEnumIter_meets`), the branch-free
iteration wrapper for `clEnumSubsets` (`[Dyn2023, App. A.2, Lemma A.4]`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

section ClEnumIter

/-- One full iteration of `clEnumSubsets` for a given bitmask `mask`:
filters `Xset`, forms `Xset ∪ Y ∪ Z`, and if `|Xset ∪ Y ∪ Z| ≤ c` calls `stepP`. -/
wram_def clEnumIter (filterSubP unionP stepP : ℕ)
    (c, ell, M, E, depth0, pBsub, kBsub, pX, kX, pYZ, kYZ, pV, N, nn, pR0, pOut, lenOut,
     pmask, pXset, pXYZ, pA, pR, pcand, pscrIns) {
  kXset := filterSubP(pBsub, kBsub, pmask, pXset)
  kXYZ := unionP(pXset, kXset, pYZ, kYZ, pXYZ)
  c1 := c + 1
  if kXYZ < c1 {
    lenOut := stepP(c, ell, M, E, depth0, pXYZ, kXYZ, pX, kX, pV, N, nn, pR0, pOut, lenOut, pA, pR, pcand, pscrIns)
  }
  return lenOut
}

noncomputable def clEnumIterSpec (ws : ℕ) :
    Spec (ℕ × ℕ × FinGraph × Finset ℕ × Finset ℕ × Finset ℕ ×
      (ℕ × FinGraph) × (ℕ × FinGraph) ×
      ClosureState × List (ℕ × FinGraph) × List ℕ × ℕ) where
  pre := fun (c, ell, HB, X, Y_adh, Z_adh, qy, qz, Cprev, qsCur, mask, capOut) args =>
    ⨆ (pBsub : ℕ) (pX : ℕ) (pYZ : ℕ) (pV : ℕ) (pR0 : ℕ) (pOut : ℕ)
      (pmask : ℕ) (pXset : ℕ) (pXYZ : ℕ) (pA : ℕ) (pR : ℕ) (pcand : ℕ) (pscrIns : ℕ),
      let M := clMaxVerts c ell
      let E := clEntryWords c ell
      let Y := qy.2.verts \ Y_adh
      let Z := qz.2.verts \ Z_adh
      let depth0 := qy.1 + qz.1 + Y.card + Z.card
      let vList := (Y ∪ Z ∪ HB.verts).sort (· ≤ ·)
      let Gxyz := combinedSimpleGraph qy.2 qz.2 HB.verts HB.edges
      let bs := List.replicate (HB.verts \ X).card 2
      ⌜args = [c, ell, M, E, depth0, pBsub, (HB.verts \ X).card, pX, X.card,
          pYZ, (Y ∪ Z).card, pV, vList.length, vList.length * vList.length, pR0, pOut, qsCur.length,
          pmask, pXset, pXYZ, pA, pR, pcand, pscrIns] ∧
        X ⊆ HB.verts ∧ HB.verts.card ≤ ell + 1 ∧
        Y.card ≤ c ∧ Z.card ≤ c ∧
        depth0 < 2 ^ ws ∧
        OdoValid mask bs ∧
        (∀ q ∈ Cprev, X ⊆ q.2.verts) ∧
        ClStateRep c ell X qsCur
          (filterCandidates X (Cprev ∪ clPairCandsLt c HB X Y_adh Z_adh qy qz (odoVal mask bs))) ∧
        CandUniqOnClass X (Cprev ∪ clPairCands c HB X Y_adh Z_adh qy qz) ∧
        clMaxStates c ell ≤ capOut ∧
        capOut * E + clEnumScrWords c ell + 64 < 2 ^ ws⌝ *
      Assn.list pBsub ((HB.verts \ X).sort (· ≤ ·)) *
      Assn.list pX (X.sort (· ≤ ·)) *
      Assn.list pYZ ((Y ∪ Z).sort (· ≤ ·)) *
      Assn.list pV vList *
      Assn.list pR0 (encodeBoolMat vList.length (fun i j =>
        decide (Gxyz.Adj (vList.getD i 0) (vList.getD j 0)))) *
      Assn.list pOut (encodeClState c ell qsCur) *
      Assn.block (pOut + qsCur.length * E) ((capOut - qsCur.length) * E) *
      Assn.list pmask mask *
      Assn.block pXset M *
      Assn.block pXYZ (3 * M) *
      Assn.block pA (2 * M) *
      Assn.block pR (vList.length * vList.length) *
      Assn.block pcand E *
      Assn.block pscrIns (clFixBndIsoScrWords M)
  post := fun (c, ell, HB, X, Y_adh, Z_adh, qy, qz, Cprev, qsCur, mask, capOut) args lenOut =>
    ⨆ (pBsub : ℕ) (pX : ℕ) (pYZ : ℕ) (pV : ℕ) (pR0 : ℕ) (pOut : ℕ)
      (pmask : ℕ) (pXset : ℕ) (pXYZ : ℕ) (pA : ℕ) (pR : ℕ) (pcand : ℕ) (pscrIns : ℕ)
      (qsNext : List (ℕ × FinGraph)),
      let M := clMaxVerts c ell
      let E := clEntryWords c ell
      let Y := qy.2.verts \ Y_adh
      let Z := qz.2.verts \ Z_adh
      let depth0 := qy.1 + qz.1 + Y.card + Z.card
      let vList := (Y ∪ Z ∪ HB.verts).sort (· ≤ ·)
      let Gxyz := combinedSimpleGraph qy.2 qz.2 HB.verts HB.edges
      let bs := List.replicate (HB.verts \ X).card 2
      ⌜args = [c, ell, M, E, depth0, pBsub, (HB.verts \ X).card, pX, X.card,
          pYZ, (Y ∪ Z).card, pV, vList.length, vList.length * vList.length, pR0, pOut, qsCur.length,
          pmask, pXset, pXYZ, pA, pR, pcand, pscrIns] ∧
        lenOut = qsNext.length ∧
        ClStateRep c ell X qsNext
          (filterCandidates X (Cprev ∪ clPairCandsLt c HB X Y_adh Z_adh qy qz (odoVal mask bs + 1)))⌝ *
      Assn.list pBsub ((HB.verts \ X).sort (· ≤ ·)) *
      Assn.list pX (X.sort (· ≤ ·)) *
      Assn.list pYZ ((Y ∪ Z).sort (· ≤ ·)) *
      Assn.list pV vList *
      Assn.list pR0 (encodeBoolMat vList.length (fun i j =>
        decide (Gxyz.Adj (vList.getD i 0) (vList.getD j 0)))) *
      Assn.list pOut (encodeClState c ell qsNext) *
      Assn.block (pOut + qsNext.length * E) ((capOut - qsNext.length) * E) *
      Assn.list pmask mask *
      Assn.block pXset M *
      Assn.block pXYZ (3 * M) *
      Assn.block pA (2 * M) *
      Assn.block pR (vList.length * vList.length) *
      Assn.block pcand E *
      Assn.block pscrIns (clFixBndIsoScrWords M)

set_option maxHeartbeats 800000 in
theorem clEnumIter_meets {ws : ℕ} {prog : Program}
    {f filterSubP unionP stepP : ℕ}
    {Tfilt : ℕ → ℕ} {Tunion Tstep : ℕ → ℕ → ℕ}
    (hp : prog.procs[f]? = some (clEnumIter filterSubP unionP stepP))
    (hfilt : Meets ws prog filterSubP ((clFilterSubSpec ws).withCost fun (bSub, _, _) _ => Tfilt bSub.length))
    (hunion : Meets ws prog unionP ((clSortedUnion2Spec ws).withCost fun (as, bs, _) _ => Tunion as.length bs.length))
    (hstep : Meets ws prog stepP ((clEnumStepSpec ws).withCost fun (c, ell, _, _, _, _, _, _, _, _, _, _) _ => Tstep c ell))
    (hfilt_mono : ∀ a b, a ≤ b → Tfilt a ≤ Tfilt b)
    (hunion_mono : ∀ a1 a2 b1 b2, a1 ≤ a2 → b1 ≤ b2 → Tunion a1 b1 ≤ Tunion a2 b2) :
    Meets ws prog f ((clEnumIterSpec ws).withCost fun (c, ell, _, _, _, _, _, _, _, _, _, _) _ =>
      let M := clMaxVerts c ell
      Tfilt M + Tunion M (2 * M) + Tstep c ell + 100) := by
  sep_enter ⟨c, ell, HB, X, Y_adh, Z_adh, qy, qz, Cprev, qsCur, mask, capOut⟩ with
    hXsub hBcard hYcard hZcard hdepth_ws hmask_val hCprev_sub hrepCur huniq hcapOut hws
  sep_words
  let M := clMaxVerts c ell
  let E := clEntryWords c ell
  let Y := qy.2.verts \ Y_adh
  let Z := qz.2.verts \ Z_adh
  let depth0 := qy.1 + qz.1 + Y.card + Z.card
  let bSub := (HB.verts \ X).sort (· ≤ ·)
  let vList := (Y ∪ Z ∪ HB.verts).sort (· ≤ ·)
  let Gxyz := combinedSimpleGraph qy.2 qz.2 HB.verts HB.edges
  let bs := List.replicate (HB.verts \ X).card 2
  have hM_pos : 0 < M := clMaxVerts_pos c ell
  have hBsub_le : (HB.verts \ X).card ≤ M := by
    have := Finset.card_le_card (Finset.sdiff_subset (s := HB.verts) (t := X))
    dsimp only [M, clMaxVerts]; wr_omega
  have hYZ_le : (Y ∪ Z).card ≤ 2 * M := by
    have := Finset.card_union_le Y Z; dsimp only [Y, Z, M, clMaxVerts] at *; wr_omega
  have hscr_eq : clEnumScrWords c ell = 14 * M + 9 * M * M + E := rfl
  have h9MM_eq : 9 * M * M = 9 * (M * M) := by ring
  have hws' : capOut * E + (14 * M + 9 * (M * M) + E) + 64 < 2 ^ ws := by
    rw [← h9MM_eq, ← hscr_eq]; exact hws
  have hc1_ws : c + 1 < 2 ^ ws := by dsimp only [M, clMaxVerts] at hws'; wr_omega
  have hval_lt : odoVal mask bs < bs.prod := odoVal_lt_prod hmask_val
  have hmask_len : mask.length = (HB.verts \ X).card := by simpa [bs] using hmask_val.1
  have hbSub_len : bSub.length = (HB.verts \ X).card := Finset.length_sort _
  have hws_filt : M + 16 < 2 ^ ws := by wr_omega
  have hws_u1 : 3 * M + 16 < 2 ^ ws := by wr_omega
  -- 1. `kXset := filterSubP(pBsub, kBsub, pmask, pXset)`
  sep_step from (bSub, mask, M)
  subst kXset
  wr_set Xset := clMaskToFinset bSub mask
  have hXset_list : clMaskList bSub mask = Xset.sort (· ≤ ·) :=
    clMaskList_eq_sort (finset_sort_pairwise_lt _)
  have hXset_len : (clMaskList bSub mask).length = Xset.card := by rw [hXset_list, Finset.length_sort]
  have hXset_le : Xset.card ≤ M := by have := clMaskList_length_le bSub mask; wr_omega
  have hlen_u1 : (clMaskList bSub mask).length + ((Y ∪ Z).sort (· ≤ ·)).length ≤ 3 * M := by
    rw [hXset_len, Finset.length_sort]; wr_omega
  have hYZ_card_eq : (qy.2.verts \ Y_adh ∪ qz.2.verts \ Z_adh).card = ((Y ∪ Z).sort (· ≤ ·)).length :=
    (Finset.length_sort _).symm
  -- 2. `kXYZ := unionP(pXset, kXset, pYZ, kYZ, pXYZ)`
  sep_step from (clMaskList bSub mask, (Y ∪ Z).sort (· ≤ ·), 3 * M)
  subst kXYZ
  have hXYZ_eq : sortedMerge (clMaskList bSub mask) ((Y ∪ Z).sort (· ≤ ·)) = (Xset ∪ Y ∪ Z).sort (· ≤ ·) := by
    rw [hXset_list, ← finset_union_sort_eq_merge, Finset.union_assoc]
  have hXYZ_len : (sortedMerge (clMaskList bSub mask) ((Y ∪ Z).sort (· ≤ ·))).length = (Xset ∪ Y ∪ Z).card := by
    rw [hXYZ_eq, Finset.length_sort]
  sep_apply (list_block_le_block_ca (p := pXset) (l := clMaskList bSub mask) rfl (by wr_omega))
  have hTfilt_le : (Tfilt bSub.length : ℤ) ≤ Tfilt M :=
    Nat.cast_le.mpr (by rw [hbSub_len]; exact hfilt_mono _ _ hBsub_le)
  have hTu1_le : (Tunion (clMaskList bSub mask).length ((Y ∪ Z).sort (· ≤ ·)).length : ℤ) ≤ Tunion M (2 * M) :=
    Nat.cast_le.mpr (hunion_mono _ _ _ _ (by wr_omega) (by rw [Finset.length_sort]; exact hYZ_le))
  sep_step -- c1 := c + 1
  sep_step -- if kXYZ < c1
  · have hcard_c : (Xset ∪ Y ∪ Z).card ≤ c := by wr_omega
    wr_set Ccur := Cprev ∪ clPairCandsLt c HB X Y_adh Z_adh qy qz (odoVal mask bs)
    wr_set cand := clMakeCand HB X Y_adh Z_adh qy qz Xset
    have hXset_sub : Xset ⊆ HB.verts \ X := clMaskToFinset_subset
    have hCcur_sub : ∀ q ∈ Ccur, X ⊆ q.2.verts := fun q hq => by
      rcases Finset.mem_union.mp hq with h1 | h2
      · exact hCprev_sub q h1
      · exact clPairCandsLt_verts_sup h2
    have hstep_pos : clPairCandsLt c HB X Y_adh Z_adh qy qz (odoVal mask bs + 1) =
        insert cand (clPairCandsLt c HB X Y_adh Z_adh qy qz (odoVal mask bs)) := by
      have hstep' := clPairCandsLt_succ (c := c) (HB := HB) (X := X) (Y_adh := Y_adh) (Z_adh := Z_adh)
        (qy := qy) (qz := qz) hmask_val
      have hcc' : (clMaskToFinset ((HB.verts \ X).sort (· ≤ ·)) mask ∪ qy.2.verts \ Y_adh ∪ qz.2.verts \ Z_adh).card ≤ c := hcard_c
      simp only [hcc', ↓reduceIte] at hstep'
      exact hstep'
    have hCsub_next : insert cand Ccur ⊆ Cprev ∪ clPairCands c HB X Y_adh Z_adh qy qz := by
      have hsub1 : clPairCandsLt c HB X Y_adh Z_adh qy qz (odoVal mask bs + 1) ⊆
          clPairCands c HB X Y_adh Z_adh qy qz :=
        clPairCandsLt_subset (by dsimp only [bs] at hval_lt ⊢; wr_omega)
      dsimp only [Ccur]; rw [← Finset.union_insert, ← hstep_pos]
      exact Finset.union_subset_union_right hsub1
    have huniq_cur : CandUniqOnClass X (insert cand Ccur) := candUniqOnClass_mono hCsub_next huniq
    have hws_step : capOut * E + 9 * M * M + 6 * M + E + 64 < 2 ^ ws := by rw [h9MM_eq]; wr_omega
    sep_apply (show Assn.list pXYZ (sortedMerge (clMaskList bSub mask) ((Y ∪ Z).sort (· ≤ ·))) =
      Assn.list pXYZ ((Xset ∪ Y ∪ Z).sort (· ≤ ·)) from congrArg _ hXYZ_eq)
    sep_step from (c, ell, HB, X, Y_adh, Z_adh, qy, qz, Xset, Ccur, qsCur, capOut)
    sep_apply (show Assn.block (pXYZ + (sortedMerge (clMaskList bSub mask) ((Y ∪ Z).sort (· ≤ ·))).length)
        (3 * M - (sortedMerge (clMaskList bSub mask) ((Y ∪ Z).sort (· ≤ ·))).length) =
      Assn.block (pXYZ + (Xset ∪ Y ∪ Z).card) (3 * M - (Xset ∪ Y ∪ Z).card) from by rw [hXYZ_len])
    sep_apply (list_block_le_block_ca (p := pXYZ)
      (l := (Xset ∪ Y ∪ Z).sort (· ≤ ·)) (Finset.length_sort _) (by dsimp only [M, clMaxVerts]; wr_omega))
    have hcand_val : ClEntryValid c ell X cand := clMakeCand_valid hcard_c
    have hrepNext : ClStateRep c ell X (clInsertModel X qsCur cand)
        (filterCandidates X (Cprev ∪ clPairCandsLt c HB X Y_adh Z_adh qy qz (odoVal mask bs + 1))) := by
      rw [hstep_pos, Finset.union_insert]
      exact clStateRep_clInsertModel hrepCur hCcur_sub huniq_cur hcand_val
    sep_step -- return lenOut
    push_cast; dsimp only [M] at hTfilt_le hTu1_le; wr_linarith
  · have hnot_c : ¬ (Xset ∪ Y ∪ Z).card ≤ c := by wr_omega
    sep_step -- skip
    have hlen_m : (sortedMerge (clMaskList bSub mask) ((Y ∪ Z).sort (· ≤ ·))).length ≤ 3 * M := by
      rw [hXYZ_len]
      have h1 := Finset.card_union_le Xset Y
      have h2 := Finset.card_union_le (Xset ∪ Y) Z
      have hYM : Y.card ≤ M := by dsimp only [Y, M, clMaxVerts]; wr_omega
      have hZM : Z.card ≤ M := by dsimp only [Z, M, clMaxVerts]; wr_omega
      wr_omega
    sep_apply (list_block_le_block_ca (p := pXYZ)
      (l := sortedMerge (clMaskList bSub mask) ((Y ∪ Z).sort (· ≤ ·))) rfl hlen_m)
    have hstep_neg : clPairCandsLt c HB X Y_adh Z_adh qy qz (odoVal mask bs + 1) =
        clPairCandsLt c HB X Y_adh Z_adh qy qz (odoVal mask bs) := by
      have hstep' := clPairCandsLt_succ (c := c) (HB := HB) (X := X) (Y_adh := Y_adh) (Z_adh := Z_adh)
        (qy := qy) (qz := qz) hmask_val
      have hnc' : ¬ (clMaskToFinset ((HB.verts \ X).sort (· ≤ ·)) mask ∪ qy.2.verts \ Y_adh ∪ qz.2.verts \ Z_adh).card ≤ c := hnot_c
      simp only [hnc', ↓reduceIte] at hstep'
      exact hstep'
    have hrepNext : ClStateRep c ell X qsCur
        (filterCandidates X (Cprev ∪ clPairCandsLt c HB X Y_adh Z_adh qy qz (odoVal mask bs + 1))) := by
      rw [hstep_neg]; exact hrepCur
    have hnn_step : (0 : ℤ) ≤ Tstep c ell := Nat.cast_nonneg _
    sep_step -- return lenOut
    push_cast; dsimp only [M] at hTfilt_le hTu1_le; wr_linarith

end ClEnumIter

end MinorDecomp.Dyn
