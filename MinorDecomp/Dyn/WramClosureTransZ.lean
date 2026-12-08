module

public import MinorDecomp.Dyn.WramClosureTransZStep
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Closure Automaton Inner Loop (`clTransZLoop`)

Implements and verifies `clTransZLoop` (`clTransZLoop_meets`) calling
`clTransZStep` over `iz = 0 .. lenZ - 1` (`[Dyn2023, App. A.2, Lemma A.4]`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

section ClTransZ

/-- Inner loop of `clTrans`: iterates `iz = 0 .. lenZ - 1` for a fixed `qy` and precomputed `Y`
and `B \ X`, delegating each `qz` to `clTransZStep`. -/
wram_def clTransZLoop (stepP : ℕ)
    (c, ell, M, E, pqy, pY, kY, pSz, lenZ, pZadh, kZadh, pvB, kB, padjB, pX, kX, pBsub, kBsub,
      pOut, lenOut, pscrZ) {
  pZ := pscrZ
  pYZ := pZ + M
  pV := pYZ + 2 * M
  pR0 := pV + 3 * M
  pscrEnum := pR0 + 9 * M * M
  py := mem[pqy]
  kHy := mem[pqy + 1]
  pvHy := pqy + 2
  padjHy := pvHy + M
  iz := 0
  while iz < lenZ {
    pqz := pSz + iz * E
    lenOut := stepP(c, ell, M, E, py, pvHy, kHy, padjHy, pY, kY, pqz, pZadh, kZadh,
      pvB, kB, padjB, pX, kX, pBsub, kBsub, pOut, lenOut, pZ, pYZ, pV, pR0, pscrEnum)
    iz := iz + 1
  }
  return lenOut
}

noncomputable def clTransZLoopSpec (ws : ℕ) :
    Spec (ℕ × ℕ × FinGraph × Finset ℕ × Finset ℕ × Finset ℕ ×
      (ℕ × FinGraph) × List (ℕ × FinGraph) ×
      ClosureState × List (ℕ × FinGraph) × ℕ) where
  pre := fun (c, ell, HB, X, Y_adh, Z_adh, qy, qzs, Cprev, qsIn, capOut) args =>
    ⨆ (pqy : ℕ) (pY : ℕ) (pSz : ℕ) (pZadh : ℕ) (pvB : ℕ) (padjB : ℕ) (pX : ℕ) (pBsub : ℕ)
      (pOut : ℕ) (pscrZ : ℕ),
      let M := clMaxVerts c ell
      let E := clEntryWords c ell
      let Y := qy.2.verts \ Y_adh
      ⌜args = [c, ell, M, E, pqy, pY, Y.card, pSz, qzs.length, pZadh, Z_adh.card,
          pvB, HB.verts.card, padjB, pX, X.card, pBsub, (HB.verts \ X).card,
          pOut, qsIn.length, pscrZ] ∧
        X ⊆ HB.verts ∧ Y_adh ⊆ HB.verts ∧ Z_adh ⊆ HB.verts ∧ HB.verts.card ≤ ell + 1 ∧
        ClEntryValid c ell Y_adh qy ∧
        (∀ qz ∈ qzs, ClEntryValid c ell Z_adh qz) ∧
        (∀ qz ∈ qzs, qy.1 + qz.1 + 2 * c < 2 ^ ws) ∧
        (∀ q ∈ Cprev, X ⊆ q.2.verts) ∧
        ClStateRep c ell X qsIn (filterCandidates X Cprev) ∧
        CandUniqOnClass X (Cprev ∪ clRowCandsLt c HB X Y_adh Z_adh qy qzs qzs.length) ∧
        clMaxStates c ell ≤ capOut ∧
        qzs.length * E < 2 ^ ws ∧
        capOut * E + clTransZScrWords c ell + 64 < 2 ^ ws⌝ *
      Assn.list pqy (encodeClEntry c ell qy) *
      Assn.list pY (Y.sort (· ≤ ·)) *
      Assn.list pSz (encodeClState c ell qzs) *
      Assn.list pZadh (Z_adh.sort (· ≤ ·)) *
      Assn.list pvB (HB.verts.sort (· ≤ ·)) *
      Assn.list padjB (encodeClAdj M HB) *
      Assn.list pX (X.sort (· ≤ ·)) *
      Assn.list pBsub ((HB.verts \ X).sort (· ≤ ·)) *
      Assn.list pOut (encodeClState c ell qsIn) *
      Assn.block (pOut + qsIn.length * E) ((capOut - qsIn.length) * E) *
      Assn.block pscrZ (clTransZScrWords c ell)
  post := fun (c, ell, HB, X, Y_adh, Z_adh, qy, qzs, Cprev, qsIn, capOut) args lenOut =>
    ⨆ (pqy : ℕ) (pY : ℕ) (pSz : ℕ) (pZadh : ℕ) (pvB : ℕ) (padjB : ℕ) (pX : ℕ) (pBsub : ℕ)
      (pOut : ℕ) (pscrZ : ℕ) (qsOut : List (ℕ × FinGraph)),
      let M := clMaxVerts c ell
      let E := clEntryWords c ell
      let Y := qy.2.verts \ Y_adh
      ⌜args = [c, ell, M, E, pqy, pY, Y.card, pSz, qzs.length, pZadh, Z_adh.card,
          pvB, HB.verts.card, padjB, pX, X.card, pBsub, (HB.verts \ X).card,
          pOut, qsIn.length, pscrZ] ∧
        lenOut = qsOut.length ∧
        ClStateRep c ell X qsOut
          (filterCandidates X (Cprev ∪ clRowCandsLt c HB X Y_adh Z_adh qy qzs qzs.length))⌝ *
      Assn.list pqy (encodeClEntry c ell qy) *
      Assn.list pY (Y.sort (· ≤ ·)) *
      Assn.list pSz (encodeClState c ell qzs) *
      Assn.list pZadh (Z_adh.sort (· ≤ ·)) *
      Assn.list pvB (HB.verts.sort (· ≤ ·)) *
      Assn.list padjB (encodeClAdj M HB) *
      Assn.list pX (X.sort (· ≤ ·)) *
      Assn.list pBsub ((HB.verts \ X).sort (· ≤ ·)) *
      Assn.list pOut (encodeClState c ell qsOut) *
      Assn.block (pOut + qsOut.length * E) ((capOut - qsOut.length) * E) *
      Assn.block pscrZ (clTransZScrWords c ell)

private irreducible_def ClTransZLoopInv (c ell : ℕ) (HB : FinGraph)
    (X Y_adh Z_adh : Finset ℕ) (qy : ℕ × FinGraph) (qzs : List (ℕ × FinGraph))
    (Cprev : ClosureState) (iz : ℕ) (qsOut : List (ℕ × FinGraph)) : Prop :=
  iz ≤ qzs.length ∧
  ClStateRep c ell X qsOut (filterCandidates X (Cprev ∪ clRowCandsLt c HB X Y_adh Z_adh qy qzs iz))

/-- Cost upper bound of `clTransZLoop`. -/
def clTransZLoopCost (c ell lenZ : ℕ) : ℕ :=
  lenZ * (clEnumSubsetsCost c ell + clMaxVerts c ell * clMaxVerts c ell * clMaxVerts c ell + 1) + 1

set_option maxHeartbeats 800000 in
theorem clTransZLoop_meets {ws : ℕ} {prog : Program} {f stepP : ℕ} {Tstep : ℕ → ℕ → ℕ}
    (hp : prog.procs[f]? = some (clTransZLoop stepP))
    (hstep : Meets ws prog stepP ((clTransZStepSpec ws).withCost fun (c, ell, _, _, _, _, _, _, _, _, _) _ => Tstep c ell)) :
    Meets ws prog f ((clTransZLoopSpec ws).withCost fun (c, ell, _, _, _, _, _, qzs, _, _, _) _ =>
      qzs.length * (Tstep c ell + 80) + 80) := by
  sep_enter ⟨c, ell, HB, X, Y_adh, Z_adh, qy, qzs, Cprev, qsIn, capOut⟩ with
    hXsub hYsub hZsub hBcard hqy_val hqzs_val hdepth_ws hCprev_sub hrepIn huniq hcapOut hqzsE_ws hws
  sep_apply (show Assn.block pscrZ (clTransZScrWords c ell) =
    ⨆ initS : List ℕ, ⌜initS.length = clTransZScrWords c ell⌝ * Assn.list pscrZ initS from rfl)
  sep_words
  let M := clMaxVerts c ell
  let E := clEntryWords c ell
  let Y := qy.2.verts \ Y_adh
  have hM_pos : 0 < M := clMaxVerts_pos c ell
  have hE_pos : 0 < E := clEntryWords_pos c ell
  have hYadh_card : Y_adh.card ≤ ell + 1 := le_trans (Finset.card_le_card hYsub) hBcard
  have hZadh_card : Z_adh.card ≤ ell + 1 := le_trans (Finset.card_le_card hZsub) hBcard
  have hHy_card : qy.2.verts.card ≤ M := clEntryValid_card_le hYadh_card hqy_val
  have hinitS_len : initS.length = clTransZScrWords c ell := by assumption
  have h9MM_eq : 9 * M * M = 9 * (M * M) := by ring
  have hscr_eq : clTransZScrWords c ell = 6 * M + 9 * (M * M) + (14 * M + 9 * (M * M) + E) := by
    unfold clTransZScrWords clEnumScrWords; dsimp only [M, E]; ring
  have hscr_pos : 0 < clTransZScrWords c ell := by rw [hscr_eq]; wr_omega
  have hscr_end : pscrZ + clTransZScrWords c ell ≤ 2 ^ ws := by
    have := hwords_10 (List.ne_nil_of_length_pos (by rw [hinitS_len]; exact hscr_pos))
    rwa [hinitS_len] at this
  sep_apply (Assn.list_le_block (a := pscrZ) hinitS_len)
  have hws' : capOut * E + (6 * M + 9 * (M * M) + (14 * M + 9 * (M * M) + E)) + 64 < 2 ^ ws := by
    rw [← hscr_eq]; exact hws
  have hscr_end' : pscrZ + (6 * M + 9 * (M * M) + (14 * M + 9 * (M * M) + E)) ≤ 2 ^ ws := by
    rw [← hscr_eq]; exact hscr_end
  have hlen_qy : (encodeClEntry c ell qy).length = E := encodeClEntry_length hHy_card
  have hpqy_end : pqy + E ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by rw [hlen_qy]; exact hE_pos))
    rwa [hlen_qy] at this
  have hlen_qzs : (encodeClState c ell qzs).length = qzs.length * E :=
    encodeClState_length (fun q hq => clEntryValid_card_le hZadh_card (hqzs_val q hq))
  have hpSz_end : qzs.length > 0 → pSz + qzs.length * E ≤ 2 ^ ws := fun hpos => by
    have := hwords_3 (List.ne_nil_of_length_pos (by rw [hlen_qzs]; exact Nat.mul_pos hpos hE_pos))
    rwa [hlen_qzs] at this
  have hM_le_M2 : M ≤ M * M := Nat.le_mul_self M
  have h2M_ws : 2 * M < 2 ^ ws := by wr_omega
  have h3M_ws : 3 * M < 2 ^ ws := by wr_omega
  have h9M_ws : 9 * M < 2 ^ ws := by wr_omega
  have h9M2_ws : 9 * M * M < 2 ^ ws := by rw [h9MM_eq]; wr_omega
  have hp1_ws : pscrZ + M < 2 ^ ws := by wr_omega
  have hp2_ws : pscrZ + M + 2 * M < 2 ^ ws := by wr_omega
  have hp3_ws : pscrZ + M + 2 * M + 3 * M < 2 ^ ws := by wr_omega
  have hp4_ws : pscrZ + M + 2 * M + 3 * M + 9 * M * M < 2 ^ ws := by rw [h9MM_eq]; wr_omega
  have hpqy_1 : pqy + 1 < 2 ^ ws := by have : E = 2 + M + M * M := rfl; wr_omega
  have hpqy_2 : pqy + 2 < 2 ^ ws := by have : E = 2 + M + M * M := rfl; wr_omega
  have hpqy_2M : pqy + 2 + M < 2 ^ ws := by
    have : E = 2 + M + M * M := rfl
    have := Nat.mul_pos hM_pos hM_pos; wr_omega
  have hsplit_scr : Assn.block pscrZ (clTransZScrWords c ell) =
      Assn.block pscrZ M *
      Assn.block (pscrZ + M) (2 * M) *
      Assn.block (pscrZ + M + 2 * M) (3 * M) *
      Assn.block (pscrZ + M + 2 * M + 3 * M) (9 * M * M) *
      Assn.block (pscrZ + M + 2 * M + 3 * M + 9 * M * M) (clEnumScrWords c ell) := by
    unfold clTransZScrWords
    have hsum : 6 * clMaxVerts c ell + 9 * clMaxVerts c ell * clMaxVerts c ell + clEnumScrWords c ell =
        M + 2 * M + 3 * M + 9 * M * M + clEnumScrWords c ell := by dsimp only [M]; wr_omega
    conv_lhs => rw [hsum, Assn.block_add, Assn.block_add, Assn.block_add, Assn.block_add]
    simp only [← Nat.add_assoc]
  sep_apply hsplit_scr
  sep_apply (assn_encodeClEntry_split pqy hHy_card)
  sep_step -- pZ := pscrZ
  sep_step -- pYZ := pZ + M
  try subst pYZ
  sep_step -- pV := pYZ + 2 * M
  try subst pV
  sep_step -- pR0 := pV + 3 * M
  try subst pR0
  sep_step -- pscrEnum := pR0 + 9 * M * M
  try subst pscrEnum
  sep_step -- py := mem[pqy]
  sep_step -- kHy := mem[pqy + 1]
  sep_step -- pvHy := pqy + 2
  sep_step -- padjHy := pvHy + M
  try subst padjHy
  sep_step -- iz := 0
  generalize hsc_def : Tstep c ell + 80 = stepC
  sep_while (fun st : ℕ × List (ℕ × FinGraph) × ℕ =>
    (⟨[c, ell, M, E, pqy, pY, Y.card, pSz, qzs.length, pZadh, Z_adh.card,
        pvB, HB.verts.card, padjB, pX, X.card, pBsub, (HB.verts \ X).card,
        pOut, st.2.1.length, pscrZ,
        pscrZ, pscrZ + M, pscrZ + M + 2 * M, pscrZ + M + 2 * M + 3 * M,
        pscrZ + M + 2 * M + 3 * M + 9 * M * M,
        qy.1, qy.2.verts.card, pqy + 2, pqy + 2 + M, st.1, st.2.2],
      ClTransZLoopInv c ell HB X Y_adh Z_adh qy qzs Cprev st.1 st.2.1,
      (qzs.length - st.1) * stepC + 16,
      [Assn.list pqy [qy.1, qy.2.verts.card],
       Assn.list (pqy + 2) (qy.2.verts.sort (· ≤ ·)),
       Assn.list (pqy + 2 + qy.2.verts.card) (List.replicate (M - qy.2.verts.card) 0),
       Assn.list (pqy + 2 + M) (encodeClAdj M qy.2),
       Assn.list pY (Y.sort (· ≤ ·)),
       Assn.list pSz (encodeClState c ell qzs),
       Assn.list pZadh (Z_adh.sort (· ≤ ·)),
       Assn.list pvB (HB.verts.sort (· ≤ ·)),
       Assn.list padjB (encodeClAdj M HB),
       Assn.list pX (X.sort (· ≤ ·)),
       Assn.list pBsub ((HB.verts \ X).sort (· ≤ ·)),
       Assn.list pOut (encodeClState c ell st.2.1),
       Assn.block (pOut + st.2.1.length * E) ((capOut - st.2.1.length) * E),
       Assn.block pscrZ M,
       Assn.block (pscrZ + M) (2 * M),
       Assn.block (pscrZ + M + 2 * M) (3 * M),
       Assn.block (pscrZ + M + 2 * M + 3 * M) (9 * M * M),
       Assn.block (pscrZ + M + 2 * M + 3 * M + 9 * M * M) (clEnumScrWords c ell)]⟩ : SInv))
    (fun st => qzs.length - st.1)
    from (0, qsIn, 0)
    with ⟨iz, qsCur, pqz0⟩
  · rw [ClTransZLoopInv_def] at hinv
    rcases hinv with ⟨hiz_le, hrepCur⟩
    have hiz_lt : iz < qzs.length := by wr_omega
    wr_set qz := qzs[iz]'hiz_lt
    have hqz_mem : qz ∈ qzs := List.getElem_mem hiz_lt
    have hqz_val : ClEntryValid c ell Z_adh qz := hqzs_val qz hqz_mem
    have hizE_lt : iz * E < qzs.length * E := Nat.mul_lt_mul_of_pos_right hiz_lt hE_pos
    have hizE_ws : iz * E < 2 ^ ws := by wr_omega
    have hpqz_ws : pSz + iz * E < 2 ^ ws := by
      have h1 := hpSz_end (by wr_omega); wr_omega
    have hiz1_ws : iz + 1 < 2 ^ ws := by
      have : iz + 1 ≤ qzs.length := by wr_omega
      have : qzs.length ≤ qzs.length * E := Nat.le_mul_of_pos_right _ hE_pos
      wr_omega
    sep_step -- pqz := pSz + iz * E
    try subst pqz
    sep_apply (assn_encodeClState_split_at pSz hZadh_card hqzs_val hiz_lt)
    have hCprev_sub' : ∀ q ∈ Cprev ∪ clRowCandsLt c HB X Y_adh Z_adh qy qzs iz, X ⊆ q.2.verts := by
      intro q hq
      rcases Finset.mem_union.mp hq with h1 | h2
      · exact hCprev_sub q h1
      · unfold clRowCandsLt at h2
        obtain ⟨qz', _, hqp⟩ := Finset.mem_biUnion.mp h2
        exact clPairCands_verts_sup hqp
    have hCsub_full : (Cprev ∪ clRowCandsLt c HB X Y_adh Z_adh qy qzs iz) ∪
        clPairCands c HB X Y_adh Z_adh qy qz ⊆
        Cprev ∪ clRowCandsLt c HB X Y_adh Z_adh qy qzs qzs.length := by
      rw [Finset.union_assoc, ← clRowCandsLt_succ hiz_lt]
      exact Finset.union_subset_union_right (clRowCandsLt_subset (by wr_omega))
    have huniq_step : CandUniqOnClass X ((Cprev ∪ clRowCandsLt c HB X Y_adh Z_adh qy qzs iz) ∪
        clPairCands c HB X Y_adh Z_adh qy qz) :=
      candUniqOnClass_mono hCsub_full huniq
    have hd_ws : qy.1 + qz.1 + 2 * c < 2 ^ ws := hdepth_ws qz hqz_mem
    sep_step from (c, ell, HB, X, Y_adh, Z_adh, qy, qz,
        Cprev ∪ clRowCandsLt c HB X Y_adh Z_adh qy qzs iz, qsCur, capOut)
    have hrepNext : ClStateRep c ell X qsOut
        (filterCandidates X ((Cprev ∪ clRowCandsLt c HB X Y_adh Z_adh qy qzs iz) ∪
          clPairCands c HB X Y_adh Z_adh qy qz)) := by assumption
    sep_apply (assn_encodeClState_split_at pSz hZadh_card hqzs_val hiz_lt).symm
    have hinv' : ClTransZLoopInv c ell HB X Y_adh Z_adh qy qzs Cprev (iz + 1) qsOut := by
      rw [ClTransZLoopInv_def]
      refine ⟨by wr_omega, ?_⟩
      rw [clRowCandsLt_succ hiz_lt, ← Finset.union_assoc]
      exact hrepNext
    have hsc_eq : (stepC : ℤ) = Tstep c ell + 80 := by rw [← hsc_def]; push_cast; ring
    have hmul_iz : ((qzs.length : ℤ) - (iz : ℤ)) * (stepC : ℤ) =
        (stepC : ℤ) + ((qzs.length : ℤ) - ((iz : ℤ) + 1)) * (stepC : ℤ) := by ring
    sep_step -- iz := iz + 1
  · rw [ClTransZLoopInv_def] at hinv
    rcases hinv with ⟨hiz_le, hrepDone⟩
    have hiz_eq : iz = qzs.length := by wr_omega
    subst hiz_eq
    sep_apply (assn_encodeClEntry_split pqy hHy_card).symm
    sep_apply hsplit_scr.symm
    sep_step -- return lenOut
  · rw [ClTransZLoopInv_def]
    refine ⟨by wr_omega, ?_⟩
    rw [clRowCandsLt_zero, Finset.union_empty]
    exact hrepIn

end ClTransZ

end MinorDecomp.Dyn
