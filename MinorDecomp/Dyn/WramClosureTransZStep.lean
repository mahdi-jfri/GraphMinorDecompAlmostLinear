module

public import MinorDecomp.Dyn.WramClosureEnum
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Single-`qz` Step (`clTransZStep`) for `clTransZLoop`

Implements and verifies `clTransZStep` (`clTransZStep_meets`), processing a single child-2
representative `qz` by computing `Z`, `Y ∪ Z`, `V = Y ∪ Z ∪ B`, building `R₀`, and calling
`clEnumSubsets` (`[Dyn2023, App. A.2, Lemma A.4]`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

section ClTransZStep

/-- Scratch words needed by `clTransZLoop`:
`pZ(M) + pYZ(2M) + pV(3M) + pR0(9M²) + pscrEnum`. -/
def clTransZScrWords (c ell : ℕ) : ℕ :=
  let M := clMaxVerts c ell
  6 * M + 9 * M * M + clEnumScrWords c ell

/-- Scratch words needed by `clTrans`: `pBsub(M) + pY(M) + pscrZ`. -/
def clTransScrWords (c ell : ℕ) : ℕ :=
  2 * clMaxVerts c ell + clTransZScrWords c ell

/-- Scratch words needed by `clEval`: `pdummy1(E) + pdummy2(E) + pscrTrans`. -/
def clEvalScrWords (c ell : ℕ) : ℕ :=
  2 * clEntryWords c ell + clTransScrWords c ell

/-- Single-`qz` step of `clTransZLoop`. -/
wram_def clTransZStep (diffP unionP fillCombP enumP : ℕ)
    (c, ell, M, E, py, pvHy, kHy, padjHy, pY, kY, pqz, pZadh, kZadh, pvB, kB, padjB,
      pX, kX, pBsub, kBsub, pOut, lenOut, pZ, pYZ, pV, pR0, pscrEnum) {
  pz := mem[pqz]
  kHz := mem[pqz + 1]
  pvHz := pqz + 2
  padjHz := pvHz + M
  kZ := diffP(pvHz, kHz, pZadh, kZadh, pZ)
  kYZ := unionP(pY, kY, pZ, kZ, pYZ)
  N := unionP(pYZ, kYZ, pvB, kB, pV)
  _r := fillCombP(pvHy, kHy, padjHy, pvHz, kHz, padjHz, pvB, kB, padjB, M, pV, N, pR0)
  depth0 := py + pz + kY + kZ
  lenOut := enumP(c, ell, M, E, depth0, pBsub, kBsub, pX, kX, pYZ, kYZ, pV, N, pR0, pOut, lenOut, pscrEnum)
  return lenOut
}

noncomputable def clTransZStepSpec (ws : ℕ) :
    Spec (ℕ × ℕ × FinGraph × Finset ℕ × Finset ℕ × Finset ℕ ×
      (ℕ × FinGraph) × (ℕ × FinGraph) ×
      ClosureState × List (ℕ × FinGraph) × ℕ) where
  pre := fun (c, ell, HB, X, Y_adh, Z_adh, qy, qz, Ccur, qsCur, capOut) args =>
    ⨆ (pvHy : ℕ) (padjHy : ℕ) (pY : ℕ) (pqz : ℕ) (pZadh : ℕ) (pvB : ℕ) (padjB : ℕ)
      (pX : ℕ) (pBsub : ℕ) (pOut : ℕ) (pZ : ℕ) (pYZ : ℕ) (pV : ℕ) (pR0 : ℕ) (pscrEnum : ℕ),
      let M := clMaxVerts c ell
      let E := clEntryWords c ell
      let Y := qy.2.verts \ Y_adh
      ⌜args = [c, ell, M, E, qy.1, pvHy, qy.2.verts.card, padjHy, pY, Y.card,
          pqz, pZadh, Z_adh.card, pvB, HB.verts.card, padjB, pX, X.card,
          pBsub, (HB.verts \ X).card, pOut, qsCur.length, pZ, pYZ, pV, pR0, pscrEnum] ∧
        X ⊆ HB.verts ∧ Y_adh ⊆ HB.verts ∧ Z_adh ⊆ HB.verts ∧ HB.verts.card ≤ ell + 1 ∧
        ClEntryValid c ell Y_adh qy ∧ ClEntryValid c ell Z_adh qz ∧
        qy.1 + qz.1 + 2 * c < 2 ^ ws ∧
        (∀ q ∈ Ccur, X ⊆ q.2.verts) ∧
        ClStateRep c ell X qsCur (filterCandidates X Ccur) ∧
        CandUniqOnClass X (Ccur ∪ clPairCands c HB X Y_adh Z_adh qy qz) ∧
        clMaxStates c ell ≤ capOut ∧
        capOut * E + clTransZScrWords c ell + 64 < 2 ^ ws⌝ *
      Assn.list pvHy (qy.2.verts.sort (· ≤ ·)) *
      Assn.list padjHy (encodeClAdj M qy.2) *
      Assn.list pY (Y.sort (· ≤ ·)) *
      Assn.list pqz (encodeClEntry c ell qz) *
      Assn.list pZadh (Z_adh.sort (· ≤ ·)) *
      Assn.list pvB (HB.verts.sort (· ≤ ·)) *
      Assn.list padjB (encodeClAdj M HB) *
      Assn.list pX (X.sort (· ≤ ·)) *
      Assn.list pBsub ((HB.verts \ X).sort (· ≤ ·)) *
      Assn.list pOut (encodeClState c ell qsCur) *
      Assn.block (pOut + qsCur.length * E) ((capOut - qsCur.length) * E) *
      Assn.block pZ M *
      Assn.block pYZ (2 * M) *
      Assn.block pV (3 * M) *
      Assn.block pR0 (9 * M * M) *
      Assn.block pscrEnum (clEnumScrWords c ell)
  post := fun (c, ell, HB, X, Y_adh, Z_adh, qy, qz, Ccur, qsCur, capOut) args lenOut =>
    ⨆ (pvHy : ℕ) (padjHy : ℕ) (pY : ℕ) (pqz : ℕ) (pZadh : ℕ) (pvB : ℕ) (padjB : ℕ)
      (pX : ℕ) (pBsub : ℕ) (pOut : ℕ) (pZ : ℕ) (pYZ : ℕ) (pV : ℕ) (pR0 : ℕ) (pscrEnum : ℕ)
      (qsOut : List (ℕ × FinGraph)),
      let M := clMaxVerts c ell
      let E := clEntryWords c ell
      let Y := qy.2.verts \ Y_adh
      ⌜args = [c, ell, M, E, qy.1, pvHy, qy.2.verts.card, padjHy, pY, Y.card,
          pqz, pZadh, Z_adh.card, pvB, HB.verts.card, padjB, pX, X.card,
          pBsub, (HB.verts \ X).card, pOut, qsCur.length, pZ, pYZ, pV, pR0, pscrEnum] ∧
        lenOut = qsOut.length ∧
        ClStateRep c ell X qsOut
          (filterCandidates X (Ccur ∪ clPairCands c HB X Y_adh Z_adh qy qz))⌝ *
      Assn.list pvHy (qy.2.verts.sort (· ≤ ·)) *
      Assn.list padjHy (encodeClAdj M qy.2) *
      Assn.list pY (Y.sort (· ≤ ·)) *
      Assn.list pqz (encodeClEntry c ell qz) *
      Assn.list pZadh (Z_adh.sort (· ≤ ·)) *
      Assn.list pvB (HB.verts.sort (· ≤ ·)) *
      Assn.list padjB (encodeClAdj M HB) *
      Assn.list pX (X.sort (· ≤ ·)) *
      Assn.list pBsub ((HB.verts \ X).sort (· ≤ ·)) *
      Assn.list pOut (encodeClState c ell qsOut) *
      Assn.block (pOut + qsOut.length * E) ((capOut - qsOut.length) * E) *
      Assn.block pZ M *
      Assn.block pYZ (2 * M) *
      Assn.block pV (3 * M) *
      Assn.block pR0 (9 * M * M) *
      Assn.block pscrEnum (clEnumScrWords c ell)

set_option maxHeartbeats 800000 in
theorem clTransZStep_meets {ws : ℕ} {prog : Program}
    {f diffP unionP fillCombP enumP : ℕ}
    {Tdiff Tunion : ℕ → ℕ → ℕ} {Tcomb : ℕ → ℕ → ℕ} {Tenum : ℕ → ℕ → ℕ}
    (hp : prog.procs[f]? = some (clTransZStep diffP unionP fillCombP enumP))
    (hdiff : Meets ws prog diffP ((clSortedDiffSpec ws).withCost fun (as, bs, _) _ => Tdiff as.length bs.length))
    (hunion : Meets ws prog unionP ((clSortedUnion2Spec ws).withCost fun (as, bs, _) _ => Tunion as.length bs.length))
    (hcomb : Meets ws prog fillCombP ((clFillCombAdjSpec ws).withCost fun (_, _, _, M, vList) _ => Tcomb M vList.length))
    (henum : Meets ws prog enumP ((clEnumSubsetsSpec ws).withCost fun (c, ell, _, _, _, _, _, _, _, _, _) _ => Tenum c ell))
    (hdiff_mono : ∀ a1 a2 b1 b2, a1 ≤ a2 → b1 ≤ b2 → Tdiff a1 b1 ≤ Tdiff a2 b2)
    (hunion_mono : ∀ a1 a2 b1 b2, a1 ≤ a2 → b1 ≤ b2 → Tunion a1 b1 ≤ Tunion a2 b2)
    (hcomb_mono : ∀ M n1 n2, n1 ≤ n2 → Tcomb M n1 ≤ Tcomb M n2) :
    Meets ws prog f ((clTransZStepSpec ws).withCost fun (c, ell, _, _, _, _, _, _, _, _, _) _ =>
      let M := clMaxVerts c ell
      Tdiff M M + Tunion M M + Tunion (2 * M) M + Tcomb M (3 * M) + Tenum c ell + 120) := by
  sep_enter ⟨c, ell, HB, X, Y_adh, Z_adh, qy, qz, Ccur, qsCur, capOut⟩
    with hXsub hYsub hZsub hBcard hqy_val hqz_val hdepth_ws hCcur_sub hrepCur huniq hcapOut hws
  sep_words
  wr_set M := clMaxVerts c ell
  wr_set E := clEntryWords c ell
  wr_set Y := qy.2.verts \ Y_adh
  wr_set Z := qz.2.verts \ Z_adh
  have hM_pos : 0 < M := by unfold M clMaxVerts; wr_omega
  have hE_eq : E = 2 + M + M * M := rfl
  have hYadh_card : Y_adh.card ≤ ell + 1 := le_trans (Finset.card_le_card hYsub) hBcard
  have hZadh_card : Z_adh.card ≤ ell + 1 := le_trans (Finset.card_le_card hZsub) hBcard
  have hHy_card : qy.2.verts.card ≤ M := clEntryValid_card_le hYadh_card hqy_val
  have hHz_card : qz.2.verts.card ≤ M := clEntryValid_card_le hZadh_card hqz_val
  have hY_le_c : Y.card ≤ c := hqy_val.2.2
  have hZ_le_c : Z.card ≤ c := hqz_val.2.2
  have hY_le_M : Y.card ≤ M := by dsimp only [M, clMaxVerts]; wr_omega
  have hZ_le_M : Z.card ≤ M := by dsimp only [M, clMaxVerts]; wr_omega
  have hB_leM : HB.verts.card ≤ M := by dsimp only [M, clMaxVerts]; wr_omega
  have hZadh_leM : Z_adh.card ≤ M := by dsimp only [M, clMaxVerts]; wr_omega
  have h9MM_eq : 9 * M * M = 9 * (M * M) := by ring
  have hM_le_M2 : M ≤ M * M := Nat.le_mul_self M
  have hscr_ge : 6 * M + 9 * M * M + clEnumScrWords c ell ≤ clTransZScrWords c ell := by
    unfold clTransZScrWords; dsimp only [M]; wr_omega
  have hpqz_end : pqz + E ≤ 2 ^ ws := by
    have hlen : (encodeClEntry c ell qz).length = E := encodeClEntry_length hHz_card
    have := hwords_4 (List.ne_nil_of_length_pos (by rw [hlen]; wr_omega))
    rwa [hlen] at this
  have hpqz_1 : pqz + 1 < 2 ^ ws := by wr_omega
  have hpqz_2 : pqz + 2 < 2 ^ ws := by wr_omega
  have hpqz_2M : pqz + 2 + M < 2 ^ ws := by have := Nat.mul_pos hM_pos hM_pos; wr_omega
  sep_apply (assn_encodeClEntry_split pqz hHz_card)
  sep_step -- pz := mem[pqz]
  try subst pz
  sep_step -- kHz := mem[pqz + 1]
  sep_step -- pvHz := pqz + 2
  sep_step -- padjHz := pvHz + M
  -- 1. `kZ := diffP(pvHz, kHz, pZadh, kZadh, pZ)`
  have hHz_sort_le : (qz.2.verts.sort (· ≤ ·)).length ≤ M := by rw [Finset.length_sort]; exact hHz_card
  have hws_diff : M + (Z_adh.sort (· ≤ ·)).length + 16 < 2 ^ ws := by rw [Finset.length_sort]; wr_omega
  sep_step from (qz.2.verts.sort (· ≤ ·), Z_adh.sort (· ≤ ·), M)
  subst kZ
  have hZ_list : (qz.2.verts.sort (· ≤ ·)).filter (fun x => decide (x ∉ Z_adh.sort (· ≤ ·))) = Z.sort (· ≤ ·) := by
    rw [finset_sdiff_sort_eq_filter]; congr 1; funext x; simp [Finset.mem_sort]
  have hZ_len : ((qz.2.verts.sort (· ≤ ·)).filter (fun x => decide (x ∉ Z_adh.sort (· ≤ ·)))).length = Z.card := by
    rw [hZ_list, Finset.length_sort]
  have hZ_len_sort : ((qz.2.verts.sort (· ≤ ·)).filter (fun x => decide (x ∉ Z_adh.sort (· ≤ ·)))).length =
      (Z.sort (· ≤ ·)).length := congrArg List.length hZ_list
  sep_apply (show Assn.list pZ ((qz.2.verts.sort (· ≤ ·)).filter (fun x => decide (x ∉ Z_adh.sort (· ≤ ·)))) =
    Assn.list pZ (Z.sort (· ≤ ·)) from congrArg _ hZ_list)
  sep_apply (show Assn.block (pZ + ((qz.2.verts.sort (· ≤ ·)).filter (fun x => decide (x ∉ Z_adh.sort (· ≤ ·)))).length)
      (M - ((qz.2.verts.sort (· ≤ ·)).filter (fun x => decide (x ∉ Z_adh.sort (· ≤ ·)))).length) =
    Assn.block (pZ + Z.card) (M - Z.card) from by rw [hZ_len])
  -- 2. `kYZ := unionP(pY, kY, pZ, kZ, pYZ)`
  have hYZ_sum_le : (Y.sort (· ≤ ·)).length + (Z.sort (· ≤ ·)).length ≤ 2 * M := by
    rw [Finset.length_sort, Finset.length_sort]; wr_omega
  have hws_u1 : 2 * M + 16 < 2 ^ ws := by wr_omega
  sep_step from (Y.sort (· ≤ ·), Z.sort (· ≤ ·), 2 * M)
  subst kYZ
  have hYZ_list : sortedMerge (Y.sort (· ≤ ·)) (Z.sort (· ≤ ·)) = (Y ∪ Z).sort (· ≤ ·) :=
    (finset_union_sort_eq_merge Y Z).symm
  have hYZ_len : (sortedMerge (Y.sort (· ≤ ·)) (Z.sort (· ≤ ·))).length = (Y ∪ Z).card := by
    rw [hYZ_list, Finset.length_sort]
  have hYZ_len_sort : (sortedMerge (Y.sort (· ≤ ·)) (Z.sort (· ≤ ·))).length =
      ((Y ∪ Z).sort (· ≤ ·)).length := congrArg List.length hYZ_list
  have hYZ_le : (Y ∪ Z).card ≤ 2 * M := le_trans (Finset.card_union_le Y Z) (by wr_omega)
  sep_apply (show Assn.list pYZ (sortedMerge (Y.sort (· ≤ ·)) (Z.sort (· ≤ ·))) =
    Assn.list pYZ ((Y ∪ Z).sort (· ≤ ·)) from congrArg _ hYZ_list)
  sep_apply (show Assn.block (pYZ + (sortedMerge (Y.sort (· ≤ ·)) (Z.sort (· ≤ ·))).length)
      (2 * M - (sortedMerge (Y.sort (· ≤ ·)) (Z.sort (· ≤ ·))).length) =
    Assn.block (pYZ + (Y ∪ Z).card) (2 * M - (Y ∪ Z).card) from by rw [hYZ_len])
  sep_apply (list_block_le_block_ca (p := pZ) (l := Z.sort (· ≤ ·)) (Finset.length_sort _) hZ_le_M)
  -- 3. `N := unionP(pYZ, kYZ, pvB, kB, pV)`
  have hV_sum_le : ((Y ∪ Z).sort (· ≤ ·)).length + (HB.verts.sort (· ≤ ·)).length ≤ 3 * M := by
    rw [Finset.length_sort, Finset.length_sort]; wr_omega
  have hws_u2 : 3 * M + 16 < 2 ^ ws := by wr_omega
  sep_step from ((Y ∪ Z).sort (· ≤ ·), HB.verts.sort (· ≤ ·), 3 * M)
  subst N
  wr_set vList := (Y ∪ Z ∪ HB.verts).sort (· ≤ ·)
  have hV_list : sortedMerge ((Y ∪ Z).sort (· ≤ ·)) (HB.verts.sort (· ≤ ·)) = vList :=
    (finset_union_sort_eq_merge (Y ∪ Z) HB.verts).symm
  have hV_len : (sortedMerge ((Y ∪ Z).sort (· ≤ ·)) (HB.verts.sort (· ≤ ·))).length = vList.length :=
    congrArg List.length hV_list
  have hN_le : vList.length ≤ 3 * M := by
    rw [show vList.length = (Y ∪ Z ∪ HB.verts).card from Finset.length_sort _]
    exact le_trans (Finset.card_union_le _ _) (by wr_omega)
  have hNN_le : vList.length * vList.length ≤ 9 * M * M := by
    have := Nat.mul_le_mul hN_le hN_le; wr_linarith
  sep_apply (show Assn.list pV (sortedMerge ((Y ∪ Z).sort (· ≤ ·)) (HB.verts.sort (· ≤ ·))) =
    Assn.list pV vList from congrArg _ hV_list)
  sep_apply (show Assn.block (pV + (sortedMerge ((Y ∪ Z).sort (· ≤ ·)) (HB.verts.sort (· ≤ ·))).length)
      (3 * M - (sortedMerge ((Y ∪ Z).sort (· ≤ ·)) (HB.verts.sort (· ≤ ·))).length) =
    Assn.block (pV + vList.length) (3 * M - vList.length) from by rw [hV_len])
  -- 4. `_r := fillCombP(...)`
  sep_apply (block_prefix_split_ca pR0 (vList.length * vList.length) (9 * M * M) hNN_le)
  have hHy_subV : qy.2.verts ⊆ vList.toFinset := by
    intro u hu; rw [List.mem_toFinset, Finset.mem_sort]
    by_cases huY : u ∈ Y_adh
    · exact Finset.mem_union_right _ (hYsub huY)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu, huY⟩))
  have hHz_subV : qz.2.verts ⊆ vList.toFinset := by
    intro u hu; rw [List.mem_toFinset, Finset.mem_sort]
    by_cases huZ : u ∈ Z_adh
    · exact Finset.mem_union_right _ (hZsub huZ)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hu, huZ⟩))
  have hHB_subV : HB.verts ⊆ vList.toFinset := by
    intro u hu; rw [List.mem_toFinset, Finset.mem_sort]; exact Finset.mem_union_right _ hu
  have hvList_nd : vList.Nodup := Finset.sort_nodup _ _
  have hM2_le_enum : M * M ≤ clEnumScrWords c ell := by
    have : clEnumScrWords c ell = 14 * M + 9 * (M * M) + E := by unfold clEnumScrWords; dsimp only [M, E]; ring
    wr_omega
  have hws_comb : M * M + vList.length * vList.length + 32 < 2 ^ ws := by
    rw [h9MM_eq] at hNN_le hscr_ge; wr_omega
  sep_step from (qy.2, qz.2, HB, M, vList)
  sep_apply (assn_encodeClEntry_split pqz hHz_card).symm
  -- 5. `depth0 := py + pz + kY + kZ`
  have hd_lt : qy.1 + qz.1 + Y.card + Z.card < 2 ^ ws := by wr_omega
  have hd_filt_lt : qy.1 + qz.1 + Y.card +
      ((qz.2.verts.sort (· ≤ ·)).filter (fun x => decide (x ∉ Z_adh.sort (· ≤ ·)))).length < 2 ^ ws := by
    rw [hZ_len]; exact hd_lt
  have hd_filt_eq : qy.1 + qz.1 + Y.card +
      ((qz.2.verts.sort (· ≤ ·)).filter (fun x => decide (x ∉ Z_adh.sort (· ≤ ·)))).length =
      qy.1 + qz.1 + (qy.2.verts \ Y_adh).card + (qz.2.verts \ Z_adh).card := by rw [hZ_len]
  have hpyz_ws : qy.1 + qz.1 < 2 ^ ws := by wr_omega
  have hpyzY_ws : qy.1 + qz.1 + Y.card < 2 ^ ws := by wr_omega
  sep_step -- depth0 := py + pz + kY + kZ
  try subst depth0
  -- 6. `lenOut := enumP(...)`
  have hws_enum : capOut * E + clEnumScrWords c ell + 64 < 2 ^ ws := by
    dsimp only [E] at hws ⊢; wr_omega
  sep_step from (c, ell, HB, X, Y_adh, Z_adh, qy, qz, Ccur, qsCur, capOut)
  sep_apply (list_block_le_block_ca (p := pYZ) (l := (Y ∪ Z).sort (· ≤ ·)) (Finset.length_sort _) hYZ_le)
  sep_apply (list_block_le_block_ca (p := pV) (l := vList) rfl hN_le)
  sep_apply (list_block_le_block_ca (p := pR0)
    (l := encodeBoolMat vList.length (fun i j =>
      decide ((combinedSimpleGraph qy.2 qz.2 HB.verts HB.edges).Adj (vList.getD i 0) (vList.getD j 0))))
    (encodeBoolMat_length _ _) hNN_le)
  have hTdiff_le : (Tdiff (qz.2.verts.sort (· ≤ ·)).length (Z_adh.sort (· ≤ ·)).length : ℤ) ≤ Tdiff M M :=
    Nat.cast_le.mpr (hdiff_mono _ _ _ _ (by rw [Finset.length_sort]; exact hHz_card) (by rw [Finset.length_sort]; exact hZadh_leM))
  have hTu1_le : (Tunion (Y.sort (· ≤ ·)).length (Z.sort (· ≤ ·)).length : ℤ) ≤ Tunion M M :=
    Nat.cast_le.mpr (hunion_mono _ _ _ _ (by rw [Finset.length_sort]; exact hY_le_M) (by rw [Finset.length_sort]; exact hZ_le_M))
  have hTu2_le : (Tunion ((Y ∪ Z).sort (· ≤ ·)).length (HB.verts.sort (· ≤ ·)).length : ℤ) ≤ Tunion (2 * M) M :=
    Nat.cast_le.mpr (hunion_mono _ _ _ _ (by rw [Finset.length_sort]; exact hYZ_le) (by rw [Finset.length_sort]; exact hB_leM))
  have hTcomb_le : (Tcomb M vList.length : ℤ) ≤ Tcomb M (3 * M) :=
    Nat.cast_le.mpr (hcomb_mono _ _ _ hN_le)
  sep_step -- return lenOut

/-- Cost upper bound of a single `clTransZStep` call. -/
def clTransZStepCost (c ell : ℕ) : ℕ :=
  clEnumSubsetsCost c ell + clMaxVerts c ell * clMaxVerts c ell * clMaxVerts c ell + 1

end ClTransZStep

end MinorDecomp.Dyn
