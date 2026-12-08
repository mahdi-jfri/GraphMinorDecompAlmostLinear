module

public import MinorDecomp.Dyn.WramClosureAutMath
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Single-Subset Step (`clEnumStep`) for `closureAutomaton`

Implements and verifies `clEnumStep` (`clEnumStep_meets`), the inner
torso-extraction and online-insertion step for a single `c`-small subset `Xset ⊆ HB.verts \ X`
used by `clEnumSubsets` (`[Dyn2023, App. A.2, Lemma A.4]`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

section ClEnumStep

/-- Scratch words needed by `clEnumSubsets`:
`pmask(M) + pbounds(M) + pXset(M) + pXYZ(3M) + pA(2M) + pR(9M²) + pcand(E) + pscrIns(6M)`. -/
def clEnumScrWords (c ell : ℕ) : ℕ :=
  let M := clMaxVerts c ell
  let E := clEntryWords c ell
  14 * M + 9 * M * M + E

/-- Single-subset step of `clEnumSubsets` when `|Xset ∪ Y ∪ Z| ≤ c`: forms `A = (Xset ∪ Y ∪ Z) ∪ X`,
copies `pR0` into `pR`, runs restricted Floyd–Warshall `fwAllP`, extracts `encodeClEntry`, and
inserts online via `insertP`. -/
wram_def clEnumStep (unionP copyP fwAllP extractP insertP : ℕ)
    (c, ell, M, E, depth0, pXYZ, kXYZ, pX, kX, pV, N, nn, pR0, pOut, lenOut, pA, pR, pcand, pscrIns) {
  kA := unionP(pXYZ, kXYZ, pX, kX, pA)
  _r := copyP(pR0, pR, nn)
  _r := fwAllP(pV, N, pA, kA, pR)
  _r := extractP(pV, N, pA, kA, pR, depth0, M, pcand)
  lenOut := insertP(pOut, lenOut, pcand, M, E, pX, kX, pscrIns)
  return lenOut
}

noncomputable def clEnumStepSpec (ws : ℕ) :
    Spec (ℕ × ℕ × FinGraph × Finset ℕ × Finset ℕ × Finset ℕ ×
      (ℕ × FinGraph) × (ℕ × FinGraph) × Finset ℕ ×
      ClosureState × List (ℕ × FinGraph) × ℕ) where
  pre := fun (c, ell, HB, X, Y_adh, Z_adh, qy, qz, Xset, Ccur, qsCur, capOut) args =>
    ⨆ (pXYZ : ℕ) (pX : ℕ) (pV : ℕ) (pR0 : ℕ) (pOut : ℕ)
      (pA : ℕ) (pR : ℕ) (pcand : ℕ) (pscrIns : ℕ),
      let M := clMaxVerts c ell
      let E := clEntryWords c ell
      let Y := qy.2.verts \ Y_adh
      let Z := qz.2.verts \ Z_adh
      let depth0 := qy.1 + qz.1 + Y.card + Z.card
      let vList := (Y ∪ Z ∪ HB.verts).sort (· ≤ ·)
      let Gxyz := combinedSimpleGraph qy.2 qz.2 HB.verts HB.edges
      let cand := clMakeCand HB X Y_adh Z_adh qy qz Xset
      ⌜args = [c, ell, M, E, depth0, pXYZ, (Xset ∪ Y ∪ Z).card, pX, X.card,
          pV, vList.length, vList.length * vList.length, pR0, pOut, qsCur.length,
          pA, pR, pcand, pscrIns] ∧
        X ⊆ HB.verts ∧ Xset ⊆ HB.verts \ X ∧ HB.verts.card ≤ ell + 1 ∧
        Y.card ≤ c ∧ Z.card ≤ c ∧ (Xset ∪ Y ∪ Z).card ≤ c ∧
        depth0 < 2 ^ ws ∧
        (∀ q ∈ Ccur, X ⊆ q.2.verts) ∧
        ClStateRep c ell X qsCur (filterCandidates X Ccur) ∧
        CandUniqOnClass X (insert cand Ccur) ∧
        clMaxStates c ell ≤ capOut ∧
        capOut * E + 9 * M * M + 6 * M + E + 64 < 2 ^ ws⌝ *
      Assn.list pXYZ ((Xset ∪ Y ∪ Z).sort (· ≤ ·)) *
      Assn.list pX (X.sort (· ≤ ·)) *
      Assn.list pV vList *
      Assn.list pR0 (encodeBoolMat vList.length (fun i j =>
        decide (Gxyz.Adj (vList.getD i 0) (vList.getD j 0)))) *
      Assn.list pOut (encodeClState c ell qsCur) *
      Assn.block (pOut + qsCur.length * E) ((capOut - qsCur.length) * E) *
      Assn.block pA (2 * M) *
      Assn.block pR (vList.length * vList.length) *
      Assn.block pcand E *
      Assn.block pscrIns (clFixBndIsoScrWords M)
  post := fun (c, ell, HB, X, Y_adh, Z_adh, qy, qz, Xset, _Ccur, qsCur, capOut) args lenOut =>
    ⨆ (pXYZ : ℕ) (pX : ℕ) (pV : ℕ) (pR0 : ℕ) (pOut : ℕ)
      (pA : ℕ) (pR : ℕ) (pcand : ℕ) (pscrIns : ℕ),
      let M := clMaxVerts c ell
      let E := clEntryWords c ell
      let Y := qy.2.verts \ Y_adh
      let Z := qz.2.verts \ Z_adh
      let depth0 := qy.1 + qz.1 + Y.card + Z.card
      let vList := (Y ∪ Z ∪ HB.verts).sort (· ≤ ·)
      let Gxyz := combinedSimpleGraph qy.2 qz.2 HB.verts HB.edges
      let cand := clMakeCand HB X Y_adh Z_adh qy qz Xset
      let qsNext := clInsertModel X qsCur cand
      ⌜args = [c, ell, M, E, depth0, pXYZ, (Xset ∪ Y ∪ Z).card, pX, X.card,
          pV, vList.length, vList.length * vList.length, pR0, pOut, qsCur.length,
          pA, pR, pcand, pscrIns] ∧
        lenOut = qsNext.length⌝ *
      Assn.list pXYZ ((Xset ∪ Y ∪ Z).sort (· ≤ ·)) *
      Assn.list pX (X.sort (· ≤ ·)) *
      Assn.list pV vList *
      Assn.list pR0 (encodeBoolMat vList.length (fun i j =>
        decide (Gxyz.Adj (vList.getD i 0) (vList.getD j 0)))) *
      Assn.list pOut (encodeClState c ell qsNext) *
      Assn.block (pOut + qsNext.length * E) ((capOut - qsNext.length) * E) *
      Assn.block pA (2 * M) *
      Assn.block pR (vList.length * vList.length) *
      Assn.block pcand E *
      Assn.block pscrIns (clFixBndIsoScrWords M)

set_option maxHeartbeats 800000 in
theorem clEnumStep_meets {ws : ℕ} {prog : Program}
    {f unionP copyP fwAllP extractP insertP : ℕ}
    {Tunion : ℕ → ℕ → ℕ} {Tcopy : ℕ → ℕ} {Tfw : ℕ → ℕ → ℕ}
    {Text : ℕ → ℕ → ℕ → ℕ → ℕ} {Tins : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hp : prog.procs[f]? = some (clEnumStep unionP copyP fwAllP extractP insertP))
    (hunion : Meets ws prog unionP ((clSortedUnion2Spec ws).withCost fun (as, bs, _) _ => Tunion as.length bs.length))
    (hcopy : Meets ws prog copyP ((copySpec ws).withCost fun (xs, _) _ => Tcopy xs.length))
    (hfw : Meets ws prog fwAllP ((clFwAllSpec ws).withCost fun (_, vList, A) _ => Tfw vList.length A.card))
    (hext : Meets ws prog extractP ((clExtractTorsoSpec ws).withCost fun (c, ell, _, vList, A, _) _ => Text c ell vList.length A.card))
    (hins : Meets ws prog insertP ((clCandInsertSpec ws).withCost fun (c, ell, X, qs, _, _) _ => Tins c ell X.card qs.length))
    (hunion_mono : ∀ a1 a2 b1 b2, a1 ≤ a2 → b1 ≤ b2 → Tunion a1 b1 ≤ Tunion a2 b2)
    (hcopy_mono : ∀ a b, a ≤ b → Tcopy a ≤ Tcopy b)
    (hfw_mono : ∀ n1 n2 a1 a2, n1 ≤ n2 → a1 ≤ a2 → Tfw n1 a1 ≤ Tfw n2 a2)
    (hext_mono : ∀ c ell n1 n2 a1 a2, n1 ≤ n2 → a1 ≤ a2 → Text c ell n1 a1 ≤ Text c ell n2 a2)
    (hins_mono : ∀ c ell x1 x2 l1 l2, x1 ≤ x2 → l1 ≤ l2 → Tins c ell x1 l1 ≤ Tins c ell x2 l2) :
    Meets ws prog f ((clEnumStepSpec ws).withCost fun (c, ell, _, _, _, _, _, _, _, _, _, _) _ =>
      let M := clMaxVerts c ell
      Tunion M M + Tcopy (9 * M * M) + Tfw (3 * M) M + Text c ell (3 * M) M +
        Tins c ell M (clMaxStates c ell) + 120) := by
  sep_enter ⟨c, ell, HB, X, Y_adh, Z_adh, qy, qz, Xset, Ccur, qsCur, capOut⟩
    with hXsub hXsetSub hBcard hYcard hZcard hcard_c hdepth_ws hCcur_sub hrepCur huniq hcapOut hws
  sep_words
  wr_set M := clMaxVerts c ell
  wr_set E := clEntryWords c ell
  wr_set Y := qy.2.verts \ Y_adh
  wr_set Z := qz.2.verts \ Z_adh
  wr_set depth0 := qy.1 + qz.1 + Y.card + Z.card
  wr_set vList := (Y ∪ Z ∪ HB.verts).sort (· ≤ ·)
  wr_set Gxyz := combinedSimpleGraph qy.2 qz.2 HB.verts HB.edges
  wr_set cand := clMakeCand HB X Y_adh Z_adh qy qz Xset
  wr_set A := Xset ∪ Y ∪ Z ∪ X
  have hM_pos : 0 < M := by unfold M clMaxVerts; wr_omega
  have hXcard : X.card ≤ ell + 1 := le_trans (Finset.card_le_card hXsub) hBcard
  have hXleM : X.card ≤ M := by dsimp only [M, clMaxVerts]; wr_omega
  have hXYZ_le_M : (Xset ∪ Y ∪ Z).card ≤ M := by dsimp only [M, clMaxVerts]; wr_omega
  have hA_card : A.card ≤ M := by
    have := Finset.card_union_le (Xset ∪ Y ∪ Z) X
    dsimp only [A, M, clMaxVerts]; wr_omega
  have hN_le : vList.length ≤ 3 * M := by
    rw [show vList.length = (Y ∪ Z ∪ HB.verts).card from Finset.length_sort _]
    have h1 := Finset.card_union_le Y Z
    have h2 := Finset.card_union_le (Y ∪ Z) HB.verts
    dsimp only [M, clMaxVerts]; wr_omega
  have hNN_le : vList.length * vList.length ≤ 9 * M * M := by
    have := Nat.mul_le_mul hN_le hN_le; wr_linarith
  have h9MM_eq : 9 * M * M = 9 * (M * M) := by ring
  have hM_le_M2 : M ≤ M * M := Nat.le_mul_self M
  have hM2_le_E : M * M < E := by
    have : E = 2 + M + M * M := rfl
    wr_omega
  have hlen_qs_le : qsCur.length ≤ clMaxStates c ell := clStateRep_length_le hXcard hrepCur
  have hA_sub : A ⊆ vList.toFinset := by
    intro u hu
    rw [List.mem_toFinset, Finset.mem_sort]
    have hXset_B : Xset ⊆ HB.verts := Finset.Subset.trans hXsetSub Finset.sdiff_subset
    simp only [A, Finset.mem_union] at hu ⊢
    rcases hu with ((h | h) | h) | h
    · exact Or.inr (hXset_B h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (hXsub h)
  have hvList_nd : vList.Nodup := Finset.sort_nodup _ _
  have hlen_u2 : ((Xset ∪ Y ∪ Z).sort (· ≤ ·)).length + (X.sort (· ≤ ·)).length ≤ 2 * M := by
    rw [Finset.length_sort, Finset.length_sort]; wr_omega
  have hws_u2 : 2 * M + 16 < 2 ^ ws := by wr_omega
  have hws_fw : vList.length * vList.length + M + 32 < 2 ^ ws := by rw [h9MM_eq] at hNN_le hws; wr_omega
  have hws_ext : M * M + vList.length * vList.length + 32 < 2 ^ ws := by rw [h9MM_eq] at hNN_le hws; wr_omega
  have hws_ins : capOut * E + 6 * M + X.card + 32 < 2 ^ ws := by wr_omega
  -- 1. `kA := unionP(pXYZ, kXYZ, pX, kX, pA)`
  sep_step from ((Xset ∪ Y ∪ Z).sort (· ≤ ·), X.sort (· ≤ ·), 2 * M)
  subst kA
  have hA_list : sortedMerge ((Xset ∪ Y ∪ Z).sort (· ≤ ·)) (X.sort (· ≤ ·)) = A.sort (· ≤ ·) :=
    (finset_union_sort_eq_merge (Xset ∪ Y ∪ Z) X).symm
  have hA_len : (sortedMerge ((Xset ∪ Y ∪ Z).sort (· ≤ ·)) (X.sort (· ≤ ·))).length = A.card := by
    rw [hA_list, Finset.length_sort]
  sep_apply (show Assn.list pA (sortedMerge ((Xset ∪ Y ∪ Z).sort (· ≤ ·)) (X.sort (· ≤ ·))) =
    Assn.list pA (A.sort (· ≤ ·)) from congrArg _ hA_list)
  sep_apply (show Assn.block (pA + (sortedMerge ((Xset ∪ Y ∪ Z).sort (· ≤ ·)) (X.sort (· ≤ ·))).length)
      (2 * M - (sortedMerge ((Xset ∪ Y ∪ Z).sort (· ≤ ·)) (X.sort (· ≤ ·))).length) =
    Assn.block (pA + A.card) (2 * M - A.card) from by rw [hA_len])
  -- 2. `_r := copyP(pR0, pR, nn)`
  sep_apply (show Assn.block pR (vList.length * vList.length) =
    ⨆ initR : List ℕ, ⌜initR.length = vList.length * vList.length⌝ * Assn.list pR initR from rfl)
  have hinitR_len : initR.length = vList.length * vList.length := by assumption
  have hR0_len : (encodeBoolMat vList.length (fun i j =>
      decide (Gxyz.Adj (vList.getD i 0) (vList.getD j 0)))).length = vList.length * vList.length :=
    encodeBoolMat_length _ _
  sep_step from (encodeBoolMat vList.length (fun i j =>
      decide (Gxyz.Adj (vList.getD i 0) (vList.getD j 0))), initR)
  have hfw0 : encodeBoolMat vList.length (fun i j =>
      decide (Gxyz.Adj (vList.getD i 0) (vList.getD j 0))) =
      encodeBoolMat vList.length (fwRel Gxyz vList A 0) :=
    encodeBoolMat_congr (fun i hi j hj => by simp [fwRel, hi, hj])
  sep_apply (show Assn.list pR (encodeBoolMat vList.length (fun i j =>
      decide (Gxyz.Adj (vList.getD i 0) (vList.getD j 0)))) =
    Assn.list pR (encodeBoolMat vList.length (fwRel Gxyz vList A 0)) from congrArg _ hfw0)
  -- 3. `_r := fwAllP(pV, N, pA, kA, pR)`
  sep_step from (Gxyz, vList, A)
  -- 4. `_r := extractP(pV, N, pA, kA, pR, depth0, M, pcand)`
  sep_step from (c, ell, Gxyz, vList, A, depth0)
  -- Re-merge `pA` and `pR` back into blocks
  sep_apply (list_block_le_block_ca (p := pA) (l := A.sort (· ≤ ·)) (Finset.length_sort _) (by wr_omega))
  sep_apply (Assn.list_le_block (a := pR) (encodeBoolMat_length vList.length (fwRel Gxyz vList A vList.length)))
  -- 5. `lenOut := insertP(pOut, lenOut, pcand, M, E, pX, kX, pscrIns)`
  have hvList_fin : vList.toFinset = Y ∪ Z ∪ HB.verts := by ext u; simp [vList]
  have hcand_eq : (depth0, torsoFinGraph Gxyz vList.toFinset A) = cand := by
    simp only [cand, clMakeCand, hvList_fin, depth0, Y, Z, Gxyz, A]
  sep_apply (show Assn.list pcand (encodeClEntry c ell (depth0, torsoFinGraph Gxyz vList.toFinset A)) =
    Assn.list pcand (encodeClEntry c ell cand) from congrArg _ (congrArg _ hcand_eq))
  have hcand_val : ClEntryValid c ell X cand := clMakeCand_valid hcard_c
  have hrepNext : ClStateRep c ell X (clInsertModel X qsCur cand)
      (filterCandidates X (insert cand Ccur)) :=
    clStateRep_clInsertModel hrepCur hCcur_sub huniq hcand_val
  have hins_len_le : (clInsertModel X qsCur cand).length ≤ capOut :=
    le_trans (clStateRep_length_le hXcard hrepNext) hcapOut
  have hqsCur_val : ∀ q ∈ qsCur, ClEntryValid c ell X q := hrepCur.2.2
  sep_step from (c, ell, X, qsCur, cand, capOut)
  sep_apply (Assn.list_le_block (a := pcand) (encodeClEntry_length (clEntryValid_card_le hXcard hcand_val)))
  have hTu2_le : (Tunion ((Xset ∪ Y ∪ Z).sort (· ≤ ·)).length (X.sort (· ≤ ·)).length : ℤ) ≤ Tunion M M :=
    Nat.cast_le.mpr (hunion_mono _ _ _ _ (by rw [Finset.length_sort]; exact hXYZ_le_M) (by rw [Finset.length_sort]; exact hXleM))
  have hTcopy_le : (Tcopy (encodeBoolMat vList.length (fun i j =>
      decide (Gxyz.Adj (vList.getD i 0) (vList.getD j 0)))).length : ℤ) ≤ Tcopy (9 * M * M) :=
    Nat.cast_le.mpr (by rw [hR0_len]; exact hcopy_mono _ _ hNN_le)
  have hTfw_le : (Tfw vList.length A.card : ℤ) ≤ Tfw (3 * M) M :=
    Nat.cast_le.mpr (hfw_mono _ _ _ _ hN_le hA_card)
  have hText_le : (Text c ell vList.length A.card : ℤ) ≤ Text c ell (3 * M) M :=
    Nat.cast_le.mpr (hext_mono _ _ _ _ _ _ hN_le hA_card)
  have hTins_le : (Tins c ell X.card qsCur.length : ℤ) ≤ Tins c ell M (clMaxStates c ell) :=
    Nat.cast_le.mpr (hins_mono _ _ _ _ _ _ hXleM hlen_qs_le)
  sep_step -- return lenOut

/-- Cost upper bound of a single `clEnumStep` call. -/
def clEnumStepCost (c ell : ℕ) : ℕ :=
  let M := clMaxVerts c ell
  let S := clMaxStates c ell
  (S + 1) * clFixBndIsoCost c ell M + M * M * M + 1

end ClEnumStep

end MinorDecomp.Dyn
