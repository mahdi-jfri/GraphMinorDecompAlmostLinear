module

public import MinorDecomp.Dyn.WramClosureTransZ
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Closure Automaton Evaluator and Module `clAutMod` (`[Dyn2023, Lemma A.4]`)

Implements and verifies `clTrans` and `clEval` with the cost `clEvalCost`, and defines the
deterministic module `clAutMod`, re-exporting `WramClosureAutMath`, `WramClosureEnum`, and
`WramClosureTransZ`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

section ClTransAndEval

wram_def clTrans (diffP transZLoopP : ℕ)
    (c, ell, pvB, kB, padjB, pX, kX, pYadh, kYadh, pZadh, kZadh, pSy, lenY, pSz, lenZ, pOut, pscrTrans) {
  M := c + ell + 1
  E := 2 + M + M * M
  pBsub := pscrTrans
  pY := pBsub + M
  pscrZ := pY + M
  kBsub := diffP(pvB, kB, pX, kX, pBsub)
  lenOut := 0
  iy := 0
  while iy < lenY {
    pqy := pSy + iy * E
    kHy := mem[pqy + 1]
    pvHy := pqy + 2
    kY := diffP(pvHy, kHy, pYadh, kYadh, pY)
    lenOut := transZLoopP(c, ell, M, E, pqy, pY, kY, pSz, lenZ, pZadh, kZadh,
      pvB, kB, padjB, pX, kX, pBsub, kBsub, pOut, lenOut, pscrZ)
    iy := iy + 1
  }
  return lenOut
}

noncomputable def clTransSpec (ws : ℕ) :
    Spec (ℕ × ℕ × FinGraph × Finset ℕ × Finset ℕ × Finset ℕ ×
      List (ℕ × FinGraph) × ClosureState ×
      List (ℕ × FinGraph) × ClosureState × ℕ) where
  pre := fun (c, ell, HB, X, Y_adh, Z_adh, qys, Ry, qzs, Rz, capOut) args =>
    ⨆ (pvB : ℕ) (padjB : ℕ) (pX : ℕ) (pYadh : ℕ) (pZadh : ℕ) (pSy : ℕ) (pSz : ℕ)
      (pOut : ℕ) (pscrTrans : ℕ),
      let M := clMaxVerts c ell
      let E := clEntryWords c ell
      ⌜args = [c, ell, pvB, HB.verts.card, padjB, pX, X.card, pYadh, Y_adh.card, pZadh, Z_adh.card,
          pSy, qys.length, pSz, qzs.length, pOut, pscrTrans] ∧
        X ⊆ HB.verts ∧ Y_adh ⊆ HB.verts ∧ Z_adh ⊆ HB.verts ∧ HB.verts.card ≤ ell + 1 ∧
        ClStateRep c ell Y_adh qys Ry ∧
        ClStateRep c ell Z_adh qzs Rz ∧
        (∀ qy ∈ qys, ∀ qz ∈ qzs, qy.1 + qz.1 + 2 * c < 2 ^ ws) ∧
        CandUniqOnClass X (closureCandidates c HB.verts X Y_adh Z_adh HB.edges Ry Rz) ∧
        clMaxStates c ell ≤ capOut ∧
        capOut * E + clTransScrWords c ell + 64 < 2 ^ ws⌝ *
      Assn.list pvB (HB.verts.sort (· ≤ ·)) *
      Assn.list padjB (encodeClAdj M HB) *
      Assn.list pX (X.sort (· ≤ ·)) *
      Assn.list pYadh (Y_adh.sort (· ≤ ·)) *
      Assn.list pZadh (Z_adh.sort (· ≤ ·)) *
      Assn.list pSy (encodeClState c ell qys) *
      Assn.list pSz (encodeClState c ell qzs) *
      Assn.block pOut (capOut * E) *
      Assn.block pscrTrans (clTransScrWords c ell)
  post := fun (c, ell, HB, X, Y_adh, Z_adh, qys, Ry, qzs, Rz, capOut) args lenOut =>
    ⨆ (pvB : ℕ) (padjB : ℕ) (pX : ℕ) (pYadh : ℕ) (pZadh : ℕ) (pSy : ℕ) (pSz : ℕ)
      (pOut : ℕ) (pscrTrans : ℕ) (qsOut : List (ℕ × FinGraph)),
      let M := clMaxVerts c ell
      let E := clEntryWords c ell
      ⌜args = [c, ell, pvB, HB.verts.card, padjB, pX, X.card, pYadh, Y_adh.card, pZadh, Z_adh.card,
          pSy, qys.length, pSz, qzs.length, pOut, pscrTrans] ∧
        lenOut = qsOut.length ∧
        ClStateRep c ell X qsOut
          (filterCandidates X (closureCandidates c HB.verts X Y_adh Z_adh HB.edges Ry Rz))⌝ *
      Assn.list pvB (HB.verts.sort (· ≤ ·)) *
      Assn.list padjB (encodeClAdj M HB) *
      Assn.list pX (X.sort (· ≤ ·)) *
      Assn.list pYadh (Y_adh.sort (· ≤ ·)) *
      Assn.list pZadh (Z_adh.sort (· ≤ ·)) *
      Assn.list pSy (encodeClState c ell qys) *
      Assn.list pSz (encodeClState c ell qzs) *
      Assn.list pOut (encodeClState c ell qsOut) *
      Assn.block (pOut + qsOut.length * E) ((capOut - qsOut.length) * E) *
      Assn.block pscrTrans (clTransScrWords c ell)

private irreducible_def ClTransInv (c ell : ℕ) (HB : FinGraph)
    (X Y_adh Z_adh : Finset ℕ) (qys qzs : List (ℕ × FinGraph))
    (iy : ℕ) (qsOut : List (ℕ × FinGraph)) : Prop :=
  iy ≤ qys.length ∧
  ClStateRep c ell X qsOut (filterCandidates X (clAllCandsLt c HB X Y_adh Z_adh qys qzs iy))

/-- Total cost upper bound of `clTrans` and `clEval` (`2^{O((c + ell)²)}`). -/
def clEvalCost (c ell : ℕ) : ℕ :=
  let S := clMaxStates c ell
  let M := clMaxVerts c ell
  (S + 1) * (clTransZLoopCost c ell S + M * (M + 1) + 1)

set_option maxHeartbeats 2000000 in
theorem clTrans_meets {ws : ℕ} {prog : Program} {f diffP transZLoopP : ℕ}
    {Tdiff : ℕ → ℕ → ℕ} {Tz : ℕ → ℕ → ℕ → ℕ}
    (hp : prog.procs[f]? = some (clTrans diffP transZLoopP))
    (hdiff : Meets ws prog diffP ((clSortedDiffSpec ws).withCost fun (as, bs, _) _ => Tdiff as.length bs.length))
    (hz : Meets ws prog transZLoopP ((clTransZLoopSpec ws).withCost fun (c, ell, _, _, _, _, _, qzs, _, _, _) _ =>
      Tz c ell qzs.length))
    (hdiff_mono : ∀ a1 a2 b1 b2, a1 ≤ a2 → b1 ≤ b2 → Tdiff a1 b1 ≤ Tdiff a2 b2)
    (hz_mono : ∀ c ell l1 l2, l1 ≤ l2 → Tz c ell l1 ≤ Tz c ell l2) :
    Meets ws prog f ((clTransSpec ws).withCost fun (c, ell, _, _, _, _, _, _, _, _, _) _ =>
      let M := clMaxVerts c ell
      let S := clMaxStates c ell
      Tdiff M M + S * (Tdiff M M + Tz c ell S + 80) + 120) := by
  sep_enter ⟨c, ell, HB, X, Y_adh, Z_adh, qys, Ry, qzs, Rz, capOut⟩ with
    hXsub hYsub hZsub hBcard hrepY hrepZ hdepth_ws huniq hcapOut hws
  sep_apply (show Assn.block pscrTrans (clTransScrWords c ell) =
    ⨆ initS : List ℕ, ⌜initS.length = clTransScrWords c ell⌝ * Assn.list pscrTrans initS from rfl)
  sep_words
  let M := clMaxVerts c ell
  let E := clEntryWords c ell
  have hM_pos : 0 < M := clMaxVerts_pos c ell
  have hE_pos : 0 < E := clEntryWords_pos c ell
  have hXcard : X.card ≤ ell + 1 := le_trans (Finset.card_le_card hXsub) hBcard
  have hYadh_card : Y_adh.card ≤ ell + 1 := le_trans (Finset.card_le_card hYsub) hBcard
  have hZadh_card : Z_adh.card ≤ ell + 1 := le_trans (Finset.card_le_card hZsub) hBcard
  have hXleM : X.card ≤ M := by dsimp only [M, clMaxVerts]; wr_omega
  have hYadh_leM : Y_adh.card ≤ M := by dsimp only [M, clMaxVerts]; wr_omega
  have hB_leM : HB.verts.card ≤ M := by dsimp only [M, clMaxVerts]; wr_omega
  have hBsub_leM : (HB.verts \ X).card ≤ M :=
    le_trans (Finset.card_le_card Finset.sdiff_subset) hB_leM
  have hqys_le : qys.length ≤ clMaxStates c ell := clStateRep_length_le hYadh_card hrepY
  have hqzs_le : qzs.length ≤ clMaxStates c ell := clStateRep_length_le hZadh_card hrepZ
  have hqysE_ws : qys.length * E < 2 ^ ws := by
    have : qys.length * E ≤ capOut * E := Nat.mul_le_mul_right E (le_trans hqys_le hcapOut)
    dsimp only [E] at this ⊢; wr_omega
  have hqzsE_ws : qzs.length * E < 2 ^ ws := by
    have : qzs.length * E ≤ capOut * E := Nat.mul_le_mul_right E (le_trans hqzs_le hcapOut)
    dsimp only [E] at this ⊢; wr_omega
  have hlen_qys : (encodeClState c ell qys).length = qys.length * E :=
    encodeClState_length (fun q hq => clEntryValid_card_le hYadh_card (hrepY.2.2 q hq))
  have hpSy_end : qys.length > 0 → pSy + qys.length * E ≤ 2 ^ ws := fun hpos => by
    have := hwords_6 (List.ne_nil_of_length_pos (by rw [hlen_qys]; exact Nat.mul_pos hpos hE_pos))
    rwa [hlen_qys] at this
  have hinitS_len : initS.length = clTransScrWords c ell := by assumption
  have hscr_eq : clTransScrWords c ell = 2 * M + (6 * M + 9 * (M * M) + (14 * M + 9 * (M * M) + E)) := by
    unfold clTransScrWords clTransZScrWords clEnumScrWords; dsimp only [M, E]; ring
  have hscr_pos : 0 < clTransScrWords c ell := by rw [hscr_eq]; wr_omega
  have hscr_end : pscrTrans + clTransScrWords c ell ≤ 2 ^ ws := by
    have := hwords_8 (List.ne_nil_of_length_pos (by rw [hinitS_len]; exact hscr_pos))
    rwa [hinitS_len] at this
  sep_apply (Assn.list_le_block (a := pscrTrans) hinitS_len)
  have hws' : capOut * E + (2 * M + (6 * M + 9 * (M * M) + (14 * M + 9 * (M * M) + E))) + 64 < 2 ^ ws := by
    rw [← hscr_eq]; exact hws
  have hscr_end' : pscrTrans + (2 * M + (6 * M + 9 * (M * M) + (14 * M + 9 * (M * M) + E))) ≤ 2 ^ ws := by
    rw [← hscr_eq]; exact hscr_end
  have hM_ws : M < 2 ^ ws := by wr_omega
  have hcell_ws : c + ell < 2 ^ ws := by dsimp only [M, clMaxVerts] at hM_ws; wr_omega
  have hM2_ws : M * M < 2 ^ ws := by wr_omega
  have h2M_ws : 2 + M < 2 ^ ws := by wr_omega
  have hE_ws : E < 2 ^ ws := by wr_omega
  have hMu_ws : c + ell + 1 < 2 ^ ws := hM_ws
  have hM2u_ws : (c + ell + 1) * (c + ell + 1) < 2 ^ ws := hM2_ws
  have hEu_ws : 2 + (c + ell + 1) + (c + ell + 1) * (c + ell + 1) < 2 ^ ws := hE_ws
  have hp1_ws : pscrTrans + M < 2 ^ ws := by wr_omega
  have hp2_ws : pscrTrans + M + M < 2 ^ ws := by wr_omega
  have hsplit_scr : Assn.block pscrTrans (clTransScrWords c ell) =
      Assn.block pscrTrans M *
      Assn.block (pscrTrans + M) M *
      Assn.block (pscrTrans + M + M) (clTransZScrWords c ell) := by
    unfold clTransScrWords
    have hsum : 2 * clMaxVerts c ell + clTransZScrWords c ell = M + M + clTransZScrWords c ell := by
      dsimp only [M]; wr_omega
    conv_lhs => rw [hsum, Assn.block_add, Assn.block_add]
    simp only [← Nat.add_assoc]
  sep_apply hsplit_scr
  sep_step -- M := c + ell + 1
  have hM1_eq : M_1 = M := hM_1; subst M_1
  sep_step -- E := 2 + M + M * M
  have hE1_eq : E_1 = E := hE_1; subst E_1
  sep_step -- pBsub := pscrTrans
  sep_step -- pY := pBsub + M
  try subst pY
  sep_step -- pscrZ := pY + M
  try subst pscrZ
  -- `kBsub := diffP(pvB, kB, pX, kX, pBsub)`
  have hB_sort_le : (HB.verts.sort (· ≤ ·)).length ≤ M := by rw [Finset.length_sort]; exact hB_leM
  have hws_diff1 : M + (X.sort (· ≤ ·)).length + 16 < 2 ^ ws := by rw [Finset.length_sort]; wr_omega
  sep_step from (HB.verts.sort (· ≤ ·), X.sort (· ≤ ·), M)
  subst kBsub
  have hBsub_list : (HB.verts.sort (· ≤ ·)).filter (fun x => decide (x ∉ X.sort (· ≤ ·))) =
      (HB.verts \ X).sort (· ≤ ·) := by
    rw [finset_sdiff_sort_eq_filter]
    congr 1; funext x; simp [Finset.mem_sort]
  have hBsub_len : ((HB.verts.sort (· ≤ ·)).filter (fun x => decide (x ∉ X.sort (· ≤ ·)))).length =
      (HB.verts \ X).card := by rw [hBsub_list, Finset.length_sort]
  sep_apply (show Assn.list pscrTrans ((HB.verts.sort (· ≤ ·)).filter (fun x => decide (x ∉ X.sort (· ≤ ·)))) =
    Assn.list pscrTrans ((HB.verts \ X).sort (· ≤ ·)) from congrArg _ hBsub_list)
  sep_apply (show Assn.block (pscrTrans + ((HB.verts.sort (· ≤ ·)).filter (fun x => decide (x ∉ X.sort (· ≤ ·)))).length)
      (M - ((HB.verts.sort (· ≤ ·)).filter (fun x => decide (x ∉ X.sort (· ≤ ·)))).length) =
    Assn.block (pscrTrans + (HB.verts \ X).card) (M - (HB.verts \ X).card) from by rw [hBsub_len])
  sep_apply (show Assn.block pOut (capOut * E) =
    Assn.list pOut (encodeClState c ell []) * Assn.block (pOut + ([] : List (ℕ × FinGraph)).length * E)
      ((capOut - ([] : List (ℕ × FinGraph)).length) * E) from by simp [encodeClState])
  sep_step -- lenOut := 0
  sep_step -- iy := 0
  generalize hsc_def : Tdiff M M + Tz c ell (clMaxStates c ell) + 80 = stepC
  have hTdiff0 : (Tdiff (HB.verts.sort (· ≤ ·)).length (X.sort (· ≤ ·)).length : ℤ) ≤ Tdiff M M :=
    Nat.cast_le.mpr (hdiff_mono _ _ _ _ (by rw [Finset.length_sort]; exact hB_leM)
      (by rw [Finset.length_sort]; exact hXleM))
  have hqys_mul : (qys.length : ℤ) * (stepC : ℤ) ≤ (clMaxStates c ell : ℤ) * (stepC : ℤ) := by
    have : qys.length * stepC ≤ clMaxStates c ell * stepC := Nat.mul_le_mul_right stepC hqys_le
    exact_mod_cast this
  sep_while (fun st : ℕ × List (ℕ × FinGraph) × ℕ × ℕ × ℕ × ℕ =>
    (⟨[c, ell, pvB, HB.verts.card, padjB, pX, X.card, pYadh, Y_adh.card, pZadh, Z_adh.card,
        pSy, qys.length, pSz, qzs.length, pOut, pscrTrans,
        M, E, pscrTrans, pscrTrans + M, pscrTrans + M + M, (HB.verts \ X).card,
        st.2.1.length, st.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2],
      ClTransInv c ell HB X Y_adh Z_adh qys qzs st.1 st.2.1,
      (qys.length - st.1) * stepC + 16,
      [Assn.list pvB (HB.verts.sort (· ≤ ·)), Assn.list padjB (encodeClAdj M HB),
       Assn.list pX (X.sort (· ≤ ·)), Assn.list pYadh (Y_adh.sort (· ≤ ·)),
       Assn.list pZadh (Z_adh.sort (· ≤ ·)),
       Assn.list pSy (encodeClState c ell qys), Assn.list pSz (encodeClState c ell qzs),
       Assn.list pOut (encodeClState c ell st.2.1),
       Assn.block (pOut + st.2.1.length * E) ((capOut - st.2.1.length) * E),
       Assn.list pscrTrans ((HB.verts \ X).sort (· ≤ ·)),
       Assn.block (pscrTrans + (HB.verts \ X).card) (M - (HB.verts \ X).card),
       Assn.block (pscrTrans + M) M,
       Assn.block (pscrTrans + M + M) (clTransZScrWords c ell)]⟩ : SInv))
    (fun st => qys.length - st.1)
    from (0, [], 0, 0, 0, 0)
    with ⟨iy, qsCur, pqy0, kHy0, pvHy0, kY0⟩
  · rw [ClTransInv_def] at hinv
    rcases hinv with ⟨hiy_le, hrepCur⟩
    have hiy_lt : iy < qys.length := by wr_omega
    wr_set qy := qys[iy]'hiy_lt
    have hqy_mem : qy ∈ qys := List.getElem_mem hiy_lt
    have hqy_val : ClEntryValid c ell Y_adh qy := hrepY.2.2 qy hqy_mem
    have hHy_card : qy.2.verts.card ≤ M := clEntryValid_card_le hYadh_card hqy_val
    wr_set Y := qy.2.verts \ Y_adh
    have hY_le_M : Y.card ≤ M := le_trans (Finset.card_le_card Finset.sdiff_subset) hHy_card
    have hiyE_lt : iy * E < qys.length * E := Nat.mul_lt_mul_of_pos_right hiy_lt hE_pos
    have hiyE_ws : iy * E < 2 ^ ws := by wr_omega
    have hpqy_end : pSy + iy * E + E ≤ 2 ^ ws := by
      have h1 := hpSy_end (by wr_omega)
      have h2 : (iy + 1) * E ≤ qys.length * E := Nat.mul_le_mul_right E (by wr_omega)
      have h3 : iy * E + E = (iy + 1) * E := by ring
      wr_omega
    have hpqy_ws : pSy + iy * E < 2 ^ ws := by wr_omega
    have hpqy_1 : pSy + iy * E + 1 < 2 ^ ws := by have : E = 2 + M + M * M := rfl; wr_omega
    have hpqy_2 : pSy + iy * E + 2 < 2 ^ ws := by have : E = 2 + M + M * M := rfl; wr_omega
    have hiy1_ws : iy + 1 < 2 ^ ws := by
      have : iy + 1 ≤ qys.length := by wr_omega
      have : qys.length ≤ qys.length * E := Nat.le_mul_of_pos_right _ hE_pos
      wr_omega
    sep_step -- pqy := pSy + iy * E
    try subst pqy
    sep_apply (assn_encodeClState_split_at pSy hYadh_card hrepY.2.2 hiy_lt)
    sep_apply (assn_encodeClEntry_split (pSy + iy * E) hHy_card)
    sep_step -- kHy := mem[pqy + 1]
    sep_step -- pvHy := pqy + 2
    -- `kY := diffP(pvHy, kHy, pYadh, kYadh, pY)`
    have hHy_sort_le : (qy.2.verts.sort (· ≤ ·)).length ≤ M := by rw [Finset.length_sort]; exact hHy_card
    have hws_diff2 : M + (Y_adh.sort (· ≤ ·)).length + 16 < 2 ^ ws := by rw [Finset.length_sort]; wr_omega
    sep_step from (qy.2.verts.sort (· ≤ ·), Y_adh.sort (· ≤ ·), M)
    subst kY
    have hY_list : (qy.2.verts.sort (· ≤ ·)).filter (fun x => decide (x ∉ Y_adh.sort (· ≤ ·))) =
        Y.sort (· ≤ ·) := by
      rw [finset_sdiff_sort_eq_filter]
      congr 1; funext x; simp [Finset.mem_sort]
    have hY_len : ((qy.2.verts.sort (· ≤ ·)).filter (fun x => decide (x ∉ Y_adh.sort (· ≤ ·)))).length = Y.card := by
      rw [hY_list, Finset.length_sort]
    sep_apply (show Assn.list (pscrTrans + M)
        ((qy.2.verts.sort (· ≤ ·)).filter (fun x => decide (x ∉ Y_adh.sort (· ≤ ·)))) =
      Assn.list (pscrTrans + M) (Y.sort (· ≤ ·)) from congrArg _ hY_list)
    sep_apply (show Assn.block
        (pscrTrans + M + ((qy.2.verts.sort (· ≤ ·)).filter (fun x => decide (x ∉ Y_adh.sort (· ≤ ·)))).length)
        (M - ((qy.2.verts.sort (· ≤ ·)).filter (fun x => decide (x ∉ Y_adh.sort (· ≤ ·)))).length) =
      Assn.block (pscrTrans + M + Y.card) (M - Y.card) from by rw [hY_len])
    -- Re-pack `pqy` into `Assn.list (pSy + iy * E) (encodeClEntry c ell qy)` for `transZLoopP`
    sep_apply (assn_encodeClEntry_split (pSy + iy * E) hHy_card).symm
    -- `lenOut := transZLoopP(...)`
    have hqzs_val : ∀ qz ∈ qzs, ClEntryValid c ell Z_adh qz := hrepZ.2.2
    have hCprev_sub : ∀ q ∈ clAllCandsLt c HB X Y_adh Z_adh qys qzs iy, X ⊆ q.2.verts := by
      intro q hq
      unfold clAllCandsLt clRowCandsLt at hq
      obtain ⟨_, _, hq1⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨_, _, hq2⟩ := Finset.mem_biUnion.mp hq1
      exact clPairCands_verts_sup hq2
    have hCsub_full : clAllCandsLt c HB X Y_adh Z_adh qys qzs iy ∪
        clRowCandsLt c HB X Y_adh Z_adh qy qzs qzs.length ⊆
        closureCandidates c HB.verts X Y_adh Z_adh HB.edges Ry Rz := by
      rw [← clAllCandsLt_succ hiy_lt, ← clAllCandsLt_full hrepY.2.1 hrepZ.2.1]
      exact clAllCandsLt_subset (by wr_omega)
    have huniq_step := candUniqOnClass_mono hCsub_full huniq
    have hws_z : capOut * E + clTransZScrWords c ell + 64 < 2 ^ ws := by
      have : clTransZScrWords c ell ≤ clTransScrWords c ell := by unfold clTransScrWords; wr_omega
      dsimp only [E]; wr_omega
    sep_step from (c, ell, HB, X, Y_adh, Z_adh, qy, qzs,
        clAllCandsLt c HB X Y_adh Z_adh qys qzs iy, qsCur, capOut)
    have hrepNext : ClStateRep c ell X qsOut
        (filterCandidates X (clAllCandsLt c HB X Y_adh Z_adh qys qzs iy ∪
          clRowCandsLt c HB X Y_adh Z_adh qy qzs qzs.length)) := by assumption
    -- Re-pack `pSy` and `pY`
    sep_apply (assn_encodeClState_split_at pSy hYadh_card hrepY.2.2 hiy_lt).symm
    sep_apply (list_block_le_block_ca (p := pscrTrans + M) (l := Y.sort (· ≤ ·)) (Finset.length_sort _) hY_le_M)
    have hinv' : ClTransInv c ell HB X Y_adh Z_adh qys qzs (iy + 1) qsOut := by
      rw [ClTransInv_def]
      refine ⟨by wr_omega, ?_⟩
      rw [clAllCandsLt_succ hiy_lt]
      exact hrepNext
    have hTdiff_le : (Tdiff (qy.2.verts.sort (· ≤ ·)).length (Y_adh.sort (· ≤ ·)).length : ℤ) ≤ Tdiff M M :=
      Nat.cast_le.mpr (hdiff_mono _ _ _ _ (by rw [Finset.length_sort]; exact hHy_card)
        (by rw [Finset.length_sort]; exact hYadh_leM))
    have hTz_le : (Tz c ell qzs.length : ℤ) ≤ Tz c ell (clMaxStates c ell) :=
      Nat.cast_le.mpr (hz_mono _ _ _ _ hqzs_le)
    have hsc_eq : (stepC : ℤ) = Tdiff M M + Tz c ell (clMaxStates c ell) + 80 := by
      rw [← hsc_def]; push_cast; ring
    have hmul_iy : ((qys.length : ℤ) - (iy : ℤ)) * (stepC : ℤ) =
        (stepC : ℤ) + ((qys.length : ℤ) - ((iy : ℤ) + 1)) * (stepC : ℤ) := by ring
    sep_step -- iy := iy + 1
  · -- Loop exit
    rw [ClTransInv_def] at hinv
    rcases hinv with ⟨hiy_le, hrepDone⟩
    have hiy_eq : iy = qys.length := by wr_omega
    subst hiy_eq
    rw [clAllCandsLt_full hrepY.2.1 hrepZ.2.1] at hrepDone
    sep_apply (list_block_le_block_ca (p := pscrTrans) (l := (HB.verts \ X).sort (· ≤ ·)) (Finset.length_sort _) hBsub_leM)
    sep_apply hsplit_scr.symm
    sep_step -- return lenOut
  · -- Initial credits
    rw [← hsc_def] at hqys_mul ⊢
    dsimp only [M] at hTdiff0 hqys_mul ⊢
    push_cast at hqys_mul ⊢; wr_linarith
  · -- Initial invariant
    rw [ClTransInv_def]
    refine ⟨by wr_omega, ?_⟩
    rw [clAllCandsLt_zero]
    exact ⟨by simp, fun q => by simp [filterCandidates], fun _ h => by cases h⟩

/-- Unified deterministic Word-RAM evaluator for `closureAutomaton c ℓ`:
* `arity = 0`: evaluates `(closureAutomaton c ℓ).init`
* `arity = 1`: evaluates 1-child `(closureAutomaton c ℓ).trans … Ry none`
* `arity ≥ 2`: evaluates 2-child `(closureAutomaton c ℓ).trans … Ry (some Rz)` -/
wram_def clEval (fillP transP : ℕ)
    (arity, c, ell, pvB, kB, padjB, pX, kX, pYadh, kYadh, pZadh, kZadh,
      pSy, lenY, pSz, lenZ, pOut, pscrEval) {
  M := c + ell + 1
  E := 2 + M + M * M
  pdummy1 := pscrEval
  pdummy2 := pdummy1 + E
  pscrTrans := pdummy2 + E
  if arity == 0 {
    _r := fillP(pdummy1, E, 0)
    _r := fillP(pdummy2, E, 0)
    lenOut := transP(c, ell, pvB, kB, padjB, pX, kX, pYadh, 0, pZadh, 0,
      pdummy1, 1, pdummy2, 1, pOut, pscrTrans)
    return lenOut
  }
  if arity == 1 {
    _r := fillP(pdummy2, E, 0)
    lenOut := transP(c, ell, pvB, kB, padjB, pX, kX, pYadh, kYadh, pZadh, 0,
      pSy, lenY, pdummy2, 1, pOut, pscrTrans)
    return lenOut
  }
  lenOut := transP(c, ell, pvB, kB, padjB, pX, kX, pYadh, kYadh, pZadh, kZadh,
    pSy, lenY, pSz, lenZ, pOut, pscrTrans)
  return lenOut
}

noncomputable def clEvalSpec (ws : ℕ) :
    Spec (ℕ × ℕ × ℕ × FinGraph × Finset ℕ × Finset ℕ × Finset ℕ ×
      List (ℕ × FinGraph) × ClosureState ×
      List (ℕ × FinGraph) × ClosureState × ℕ) where
  pre := fun (arity, c, ell, HB, X, Y_adh, Z_adh, qys, Ry, qzs, Rz, capOut) args =>
    ⨆ (pvB : ℕ) (padjB : ℕ) (pX : ℕ) (pYadh : ℕ) (pZadh : ℕ) (pSy : ℕ) (pSz : ℕ)
      (pOut : ℕ) (pscrEval : ℕ),
      let M := clMaxVerts c ell
      let E := clEntryWords c ell
      ⌜args = [arity, c, ell, pvB, HB.verts.card, padjB, pX, X.card, pYadh, Y_adh.card, pZadh, Z_adh.card,
          pSy, qys.length, pSz, qzs.length, pOut, pscrEval] ∧
        X ⊆ HB.verts ∧ Y_adh ⊆ HB.verts ∧ Z_adh ⊆ HB.verts ∧ HB.verts.card ≤ ell + 1 ∧
        (arity ≠ 0 → ClStateRep c ell Y_adh qys Ry) ∧
        (arity ≠ 0 → arity ≠ 1 → ClStateRep c ell Z_adh qzs Rz) ∧
        (arity = 0 → 2 * c < 2 ^ ws) ∧
        (arity = 1 → ∀ qy ∈ qys, qy.1 + 2 * c < 2 ^ ws) ∧
        (arity ≠ 0 → arity ≠ 1 → ∀ qy ∈ qys, ∀ qz ∈ qzs, qy.1 + qz.1 + 2 * c < 2 ^ ws) ∧
        CandUniqOnClass X (clTargetCands arity c HB X Y_adh Z_adh Ry Rz) ∧
        clMaxStates c ell ≤ capOut ∧
        capOut * E + clEvalScrWords c ell + 64 < 2 ^ ws⌝ *
      Assn.list pvB (HB.verts.sort (· ≤ ·)) *
      Assn.list padjB (encodeClAdj M HB) *
      Assn.list pX (X.sort (· ≤ ·)) *
      Assn.list pYadh (Y_adh.sort (· ≤ ·)) *
      Assn.list pZadh (Z_adh.sort (· ≤ ·)) *
      Assn.list pSy (encodeClState c ell qys) *
      Assn.list pSz (encodeClState c ell qzs) *
      Assn.block pOut (capOut * E) *
      Assn.block pscrEval (clEvalScrWords c ell)
  post := fun (arity, c, ell, HB, X, Y_adh, Z_adh, qys, Ry, qzs, Rz, capOut) args lenOut =>
    ⨆ (pvB : ℕ) (padjB : ℕ) (pX : ℕ) (pYadh : ℕ) (pZadh : ℕ) (pSy : ℕ) (pSz : ℕ)
      (pOut : ℕ) (pscrEval : ℕ) (qsOut : List (ℕ × FinGraph)),
      let M := clMaxVerts c ell
      let E := clEntryWords c ell
      ⌜args = [arity, c, ell, pvB, HB.verts.card, padjB, pX, X.card, pYadh, Y_adh.card, pZadh, Z_adh.card,
          pSy, qys.length, pSz, qzs.length, pOut, pscrEval] ∧
        lenOut = qsOut.length ∧
        ClStateRep c ell X qsOut
          (filterCandidates X (clTargetCands arity c HB X Y_adh Z_adh Ry Rz))⌝ *
      Assn.list pvB (HB.verts.sort (· ≤ ·)) *
      Assn.list padjB (encodeClAdj M HB) *
      Assn.list pX (X.sort (· ≤ ·)) *
      Assn.list pYadh (Y_adh.sort (· ≤ ·)) *
      Assn.list pZadh (Z_adh.sort (· ≤ ·)) *
      Assn.list pSy (encodeClState c ell qys) *
      Assn.list pSz (encodeClState c ell qzs) *
      Assn.list pOut (encodeClState c ell qsOut) *
      Assn.block (pOut + qsOut.length * E) ((capOut - qsOut.length) * E) *
      Assn.block pscrEval (clEvalScrWords c ell)

set_option maxHeartbeats 1200000 in
theorem clEval_meets {ws : ℕ} {prog : Program} {f fillP transP : ℕ}
    {Tfill : ℕ → ℕ} {Ttr : ℕ → ℕ → ℕ}
    (hp : prog.procs[f]? = some (clEval fillP transP))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun x _ => Tfill x.1.length))
    (htr : Meets ws prog transP ((clTransSpec ws).withCost fun (c, ell, _, _, _, _, _, _, _, _, _) _ => Ttr c ell)) :
    Meets ws prog f ((clEvalSpec ws).withCost fun (_, c, ell, _, _, _, _, _, _, _, _, _) _ =>
      2 * Tfill (clEntryWords c ell) + Ttr c ell + 100) := by
  sep_enter ⟨arity, c, ell, HB, X, Y_adh, Z_adh, qys, Ry, qzs, Rz, capOut⟩ with
    hXsub hYsub hZsub hBcard hrepY hrepZ hd0 hd1 hd2 huniq hcapOut hws
  sep_apply (show Assn.block pscrEval (clEvalScrWords c ell) =
    ⨆ initS : List ℕ, ⌜initS.length = clEvalScrWords c ell⌝ * Assn.list pscrEval initS from rfl)
  sep_words
  let M := clMaxVerts c ell
  let E := clEntryWords c ell
  have hM_pos : 0 < M := clMaxVerts_pos c ell
  have hE_pos : 0 < E := clEntryWords_pos c ell
  have hinitS_len : initS.length = clEvalScrWords c ell := by assumption
  have hscr_eq : clEvalScrWords c ell = 2 * E + (2 * M + (6 * M + 9 * (M * M) + (14 * M + 9 * (M * M) + E))) := by
    unfold clEvalScrWords clTransScrWords clTransZScrWords clEnumScrWords; dsimp only [M, E]; ring
  have hscr_pos : 0 < clEvalScrWords c ell := by rw [hscr_eq]; wr_omega
  have hscr_end : pscrEval + clEvalScrWords c ell ≤ 2 ^ ws := by
    have := hwords_8 (List.ne_nil_of_length_pos (by rw [hinitS_len]; exact hscr_pos))
    rwa [hinitS_len] at this
  sep_apply (Assn.list_le_block (a := pscrEval) hinitS_len)
  have hws' : capOut * E + (2 * E + (2 * M + (6 * M + 9 * (M * M) + (14 * M + 9 * (M * M) + E)))) + 64 < 2 ^ ws := by
    rw [← hscr_eq]; exact hws
  have hscr_end' : pscrEval + (2 * E + (2 * M + (6 * M + 9 * (M * M) + (14 * M + 9 * (M * M) + E)))) ≤ 2 ^ ws := by
    rw [← hscr_eq]; exact hscr_end
  have hM_ws : M < 2 ^ ws := by wr_omega
  have hcell_ws : c + ell < 2 ^ ws := by dsimp only [M, clMaxVerts] at hM_ws; wr_omega
  have hM2_ws : M * M < 2 ^ ws := by wr_omega
  have h2M_ws : 2 + M < 2 ^ ws := by wr_omega
  have hE_ws : E < 2 ^ ws := by wr_omega
  have hMu_ws : c + ell + 1 < 2 ^ ws := hM_ws
  have hM2u_ws : (c + ell + 1) * (c + ell + 1) < 2 ^ ws := hM2_ws
  have hEu_ws : 2 + (c + ell + 1) + (c + ell + 1) * (c + ell + 1) < 2 ^ ws := hE_ws
  have hp1_ws : pscrEval + E < 2 ^ ws := by wr_omega
  have hp2_ws : pscrEval + E + E < 2 ^ ws := by wr_omega
  have hws_tr : capOut * E + clTransScrWords c ell + 64 < 2 ^ ws := by
    have : clTransScrWords c ell ≤ clEvalScrWords c ell := by unfold clEvalScrWords; wr_omega
    dsimp only [E]; wr_omega
  have hsplit_scr : Assn.block pscrEval (clEvalScrWords c ell) =
      Assn.block pscrEval E *
      Assn.block (pscrEval + E) E *
      Assn.block (pscrEval + E + E) (clTransScrWords c ell) := by
    unfold clEvalScrWords
    have hsum : 2 * clEntryWords c ell + clTransScrWords c ell = E + E + clTransScrWords c ell := by
      dsimp only [E]; wr_omega
    conv_lhs => rw [hsum, Assn.block_add, Assn.block_add]
    simp only [← Nat.add_assoc]
  sep_apply hsplit_scr
  sep_step -- M := c + ell + 1
  have hM1_eq : M_1 = M := hM_1; subst M_1
  sep_step -- E := 2 + M + M * M
  have hE1_eq : E_1 = E := hE_1; subst E_1
  sep_step -- pdummy1 := pscrEval
  sep_step -- pdummy2 := pdummy1 + E
  try subst pdummy2
  sep_step -- pscrTrans := pdummy2 + E
  try subst pscrTrans
  sep_step -- if arity == 0
  · subst arity
    sep_apply (show Assn.block pscrEval E =
      ⨆ d1 : List ℕ, ⌜d1.length = E⌝ * Assn.list pscrEval d1 from rfl)
    have hd1_len : d1.length = E := by assumption
    have hd1_len' : E = d1.length := hd1_len.symm
    sep_step -- seq_assoc
    sep_step -- _r := fillP(pdummy1, E, 0)
    sep_apply (show Assn.list pscrEval (List.replicate d1.length 0) =
      Assn.list pscrEval (encodeClState c ell [(0, ⟨∅, ∅⟩)]) from by
      rw [hd1_len, encodeClState_empty_singleton])
    sep_apply (show Assn.block (pscrEval + E) E =
      ⨆ d2 : List ℕ, ⌜d2.length = E⌝ * Assn.list (pscrEval + E) d2 from rfl)
    have hd2_len : d2.length = E := by assumption
    have hd2_len' : E = d2.length := hd2_len.symm
    sep_step -- seq_assoc
    sep_step -- _r := fillP(pdummy2, E, 0)
    sep_apply (show Assn.list (pscrEval + E) (List.replicate d2.length 0) =
      Assn.list (pscrEval + E) (encodeClState c ell [(0, ⟨∅, ∅⟩)]) from by
      rw [hd2_len, encodeClState_empty_singleton])
    have huniq0 : CandUniqOnClass X (closureCandidates c HB.verts X ∅ ∅ HB.edges {(0, ⟨∅, ∅⟩)} {(0, ⟨∅, ∅⟩)}) := by
      simpa [clTargetCands] using huniq
    have hd_all : ∀ qy ∈ [(0, (⟨∅, ∅⟩ : FinGraph))], ∀ qz ∈ [(0, (⟨∅, ∅⟩ : FinGraph))],
        qy.1 + qz.1 + 2 * c < 2 ^ ws := by
      intro qy hqy qz hqz
      rw [List.mem_singleton.mp hqy, List.mem_singleton.mp hqz]
      simpa using hd0 rfl
    have hrepD := clStateRep_empty_singleton c ell
    have hempty_sort : (∅ : Finset ℕ).sort (· ≤ ·) = [] := by simp
    have hempty_sub : (∅ : Finset ℕ) ⊆ HB.verts := Finset.empty_subset _
    have h1_ws : 1 < 2 ^ ws := by wr_omega
    sep_apply (show Assn.list pYadh (Y_adh.sort (· ≤ ·)) =
      Assn.list pYadh (Y_adh.sort (· ≤ ·)) * Assn.list pYadh ((∅ : Finset ℕ).sort (· ≤ ·)) from by
      simp [hempty_sort])
    sep_apply (show Assn.list pZadh (Z_adh.sort (· ≤ ·)) =
      Assn.list pZadh (Z_adh.sort (· ≤ ·)) * Assn.list pZadh ((∅ : Finset ℕ).sort (· ≤ ·)) from by
      simp [hempty_sort])
    sep_step -- seq_assoc
    sep_step from (c, ell, HB, X, ∅, ∅, [(0, ⟨∅, ∅⟩)], {(0, ⟨∅, ∅⟩)}, [(0, ⟨∅, ∅⟩)], {(0, ⟨∅, ∅⟩)}, capOut)
    have hrepOut : ClStateRep c ell X qsOut
        (filterCandidates X (closureCandidates c HB.verts X ∅ ∅ HB.edges {(0, ⟨∅, ∅⟩)} {(0, ⟨∅, ∅⟩)})) := by assumption
    sep_apply (show Assn.list pYadh (Y_adh.sort (· ≤ ·)) * Assn.list pYadh ((∅ : Finset ℕ).sort (· ≤ ·)) =
      Assn.list pYadh (Y_adh.sort (· ≤ ·)) from by simp [hempty_sort])
    sep_apply (show Assn.list pZadh (Z_adh.sort (· ≤ ·)) * Assn.list pZadh ((∅ : Finset ℕ).sort (· ≤ ·)) =
      Assn.list pZadh (Z_adh.sort (· ≤ ·)) from by simp [hempty_sort])
    sep_apply (Assn.list_le_block (a := pscrEval) (by rw [encodeClState_empty_singleton]; exact List.length_replicate))
    sep_apply (Assn.list_le_block (a := pscrEval + E) (by rw [encodeClState_empty_singleton]; exact List.length_replicate))
    sep_apply hsplit_scr.symm
    have hrepOut' : ClStateRep c ell X qsOut (filterCandidates X (clTargetCands 0 c HB X Y_adh Z_adh Ry Rz)) := by
      simpa [clTargetCands] using hrepOut
    rw [hd1_len, hd2_len]
    sep_step -- return lenOut
    dsimp only [E]; push_cast; wr_linarith
  · sep_step -- skip
    sep_step -- if arity == 1
    · subst arity
      sep_apply (show Assn.block (pscrEval + E) E =
        ⨆ d2 : List ℕ, ⌜d2.length = E⌝ * Assn.list (pscrEval + E) d2 from rfl)
      have hd2_len : d2.length = E := by assumption
      have hd2_len' : E = d2.length := hd2_len.symm
      sep_step -- seq_assoc
      sep_step -- _r := fillP(pdummy2, E, 0)
      sep_apply (show Assn.list (pscrEval + E) (List.replicate d2.length 0) =
        Assn.list (pscrEval + E) (encodeClState c ell [(0, ⟨∅, ∅⟩)]) from by
        rw [hd2_len, encodeClState_empty_singleton])
      have huniq1 : CandUniqOnClass X (closureCandidates c HB.verts X Y_adh ∅ HB.edges Ry {(0, ⟨∅, ∅⟩)}) := by
        simpa [clTargetCands] using huniq
      have hd_all : ∀ qy ∈ qys, ∀ qz ∈ [(0, (⟨∅, ∅⟩ : FinGraph))],
          qy.1 + qz.1 + 2 * c < 2 ^ ws := by
        intro qy hqy qz hqz
        rw [List.mem_singleton.mp hqz]; simpa using hd1 rfl qy hqy
      have hrepY' := hrepY (by wr_omega)
      have hrepD := clStateRep_empty_singleton c ell
      have hempty_sort : (∅ : Finset ℕ).sort (· ≤ ·) = [] := by simp
      have hempty_sub : (∅ : Finset ℕ) ⊆ HB.verts := Finset.empty_subset _
      have h1_ws : 1 < 2 ^ ws := by wr_omega
      sep_apply (show Assn.list pZadh (Z_adh.sort (· ≤ ·)) =
        Assn.list pZadh (Z_adh.sort (· ≤ ·)) * Assn.list pZadh ((∅ : Finset ℕ).sort (· ≤ ·)) from by
        simp [hempty_sort])
      sep_step -- seq_assoc
      sep_step from (c, ell, HB, X, Y_adh, ∅, qys, Ry, [(0, ⟨∅, ∅⟩)], {(0, ⟨∅, ∅⟩)}, capOut)
      have hrepOut : ClStateRep c ell X qsOut
          (filterCandidates X (closureCandidates c HB.verts X Y_adh ∅ HB.edges Ry {(0, ⟨∅, ∅⟩)})) := by assumption
      sep_apply (show Assn.list pZadh (Z_adh.sort (· ≤ ·)) * Assn.list pZadh ((∅ : Finset ℕ).sort (· ≤ ·)) =
        Assn.list pZadh (Z_adh.sort (· ≤ ·)) from by simp [hempty_sort])
      sep_apply (Assn.list_le_block (a := pscrEval + E) (by rw [encodeClState_empty_singleton]; exact List.length_replicate))
      sep_apply hsplit_scr.symm
      have hrepOut' : ClStateRep c ell X qsOut (filterCandidates X (clTargetCands 1 c HB X Y_adh Z_adh Ry Rz)) := by
        simpa [clTargetCands] using hrepOut
      have hTf_nn : (0 : ℤ) ≤ Tfill E := Nat.cast_nonneg _
      rw [hd2_len]
      sep_step -- return lenOut
      dsimp only [E]; push_cast; wr_linarith
    · sep_step -- skip
      have huniq2 : CandUniqOnClass X (closureCandidates c HB.verts X Y_adh Z_adh HB.edges Ry Rz) := by
        simpa [clTargetCands, hcond, hcond_1] using huniq
      have hrepY' := hrepY hcond
      have hrepZ' := hrepZ hcond hcond_1
      have hd_all := hd2 hcond hcond_1
      sep_step from (c, ell, HB, X, Y_adh, Z_adh, qys, Ry, qzs, Rz, capOut)
      have hrepOut : ClStateRep c ell X qsOut
          (filterCandidates X (closureCandidates c HB.verts X Y_adh Z_adh HB.edges Ry Rz)) := by assumption
      sep_apply hsplit_scr.symm
      have hrepOut' : ClStateRep c ell X qsOut (filterCandidates X (clTargetCands arity c HB X Y_adh Z_adh Ry Rz)) := by
        simpa [clTargetCands, hcond, hcond_1] using hrepOut
      have hTf_nn : (0 : ℤ) ≤ Tfill E := Nat.cast_nonneg _
      sep_step -- return lenOut

end ClTransAndEval

/-! ## Section 4: The Module `clAutMod` -/

section ClFullModule

/-- Module of closure-automaton subset enumeration, transition, and unified evaluation procedures. -/
def clAutMod : Module String :=
  ⟨[
    ("clFilterSub", fun _ => clFilterSub),
    ("clEnumStep", fun i => clEnumStep (i "clSortedUnion2") (i "copy") (i "clFwAll")
      (i "clExtractTorso") (i "clCandInsert")),
    ("clEnumIter", fun i => clEnumIter (i "clFilterSub") (i "clSortedUnion2") (i "clEnumStep")),
    ("clEnumSubsets", fun i => clEnumSubsets (i "fill") (i "clEnumIter") (i "odoNext")),
    ("clTransZStep", fun i => clTransZStep (i "clSortedDiff") (i "clSortedUnion2")
      (i "clFillCombAdj") (i "clEnumSubsets")),
    ("clTransZLoop", fun i => clTransZLoop (i "clTransZStep")),
    ("clTrans", fun i => clTrans (i "clSortedDiff") (i "clTransZLoop")),
    ("clEval", fun i => clEval (i "fill") (i "clTrans"))
  ]⟩

theorem clAutMod_noRand : clAutMod.NoRand := by
  wram_no_rand

end ClFullModule

end MinorDecomp.Dyn
