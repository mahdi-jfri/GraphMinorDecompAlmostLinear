module

public import MinorDecomp.Dyn.WramClosureEnumIter
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Subset Enumerator (`clEnumSubsets`) for `closureAutomaton`

Implements and verifies `clEnumSubsets` (`clEnumSubsets_meets`) for
`closureAutomaton c ℓ` (`[Dyn2023, App. A.2, Lemma A.4]`), delegating each bitmask iteration to
`clEnumIter`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

section ClEnumSubsets

/-- 1-`while`-loop odometer over all subsets `Xset ⊆ HB.verts \ X` for a fixed `(qy, qz)` pair:
delegates each bitmask to `iterP` (`clEnumIter`) and advances the binary odometer via `odoP`. -/
wram_def clEnumSubsets (fillP iterP odoP : ℕ)
    (c, ell, M, E, depth0, pBsub, kBsub, pX, kX, pYZ, kYZ, pV, N, pR0, pOut, lenOut, pscrEnum) {
  pmask := pscrEnum
  pbounds := pmask + M
  pXset := pbounds + M
  pXYZ := pXset + M
  pA := pXYZ + 3 * M
  pR := pA + 2 * M
  pcand := pR + 9 * M * M
  pscrIns := pcand + E
  _r := fillP(pmask, kBsub, 0)
  _r := fillP(pbounds, kBsub, 2)
  nn := N * N
  more := 1
  while more {
    lenOut := iterP(c, ell, M, E, depth0, pBsub, kBsub, pX, kX, pYZ, kYZ, pV, N, nn, pR0, pOut, lenOut,
      pmask, pXset, pXYZ, pA, pR, pcand, pscrIns)
    more := odoP(pmask, pbounds, kBsub)
    _r := 0
  }
  return lenOut
}

noncomputable def clEnumSubsetsSpec (ws : ℕ) :
    Spec (ℕ × ℕ × FinGraph × Finset ℕ × Finset ℕ × Finset ℕ ×
      (ℕ × FinGraph) × (ℕ × FinGraph) ×
      ClosureState × List (ℕ × FinGraph) × ℕ) where
  pre := fun (c, ell, HB, X, Y_adh, Z_adh, qy, qz, Cprev, qsIn, capOut) args =>
    ⨆ (pBsub : ℕ) (pX : ℕ) (pYZ : ℕ) (pV : ℕ) (pR0 : ℕ) (pOut : ℕ) (pscrEnum : ℕ),
      let M := clMaxVerts c ell
      let E := clEntryWords c ell
      let Y := qy.2.verts \ Y_adh
      let Z := qz.2.verts \ Z_adh
      let depth0 := qy.1 + qz.1 + Y.card + Z.card
      let vList := (Y ∪ Z ∪ HB.verts).sort (· ≤ ·)
      let Gxyz := combinedSimpleGraph qy.2 qz.2 HB.verts HB.edges
      ⌜args = [c, ell, M, E, depth0, pBsub, (HB.verts \ X).card, pX, X.card,
          pYZ, (Y ∪ Z).card, pV, vList.length, pR0, pOut, qsIn.length, pscrEnum] ∧
        X ⊆ HB.verts ∧ HB.verts.card ≤ ell + 1 ∧
        Y.card ≤ c ∧ Z.card ≤ c ∧
        depth0 < 2 ^ ws ∧
        (∀ q ∈ Cprev, X ⊆ q.2.verts) ∧
        ClStateRep c ell X qsIn (filterCandidates X Cprev) ∧
        CandUniqOnClass X (Cprev ∪ clPairCands c HB X Y_adh Z_adh qy qz) ∧
        clMaxStates c ell ≤ capOut ∧
        capOut * E + clEnumScrWords c ell + 64 < 2 ^ ws⌝ *
      Assn.list pBsub ((HB.verts \ X).sort (· ≤ ·)) *
      Assn.list pX (X.sort (· ≤ ·)) *
      Assn.list pYZ ((Y ∪ Z).sort (· ≤ ·)) *
      Assn.list pV vList *
      Assn.list pR0 (encodeBoolMat vList.length (fun i j =>
        decide (Gxyz.Adj (vList.getD i 0) (vList.getD j 0)))) *
      Assn.list pOut (encodeClState c ell qsIn) *
      Assn.block (pOut + qsIn.length * E) ((capOut - qsIn.length) * E) *
      Assn.block pscrEnum (clEnumScrWords c ell)
  post := fun (c, ell, HB, X, Y_adh, Z_adh, qy, qz, Cprev, qsIn, capOut) args lenOut =>
    ⨆ (pBsub : ℕ) (pX : ℕ) (pYZ : ℕ) (pV : ℕ) (pR0 : ℕ) (pOut : ℕ) (pscrEnum : ℕ)
      (qsOut : List (ℕ × FinGraph)),
      let M := clMaxVerts c ell
      let E := clEntryWords c ell
      let Y := qy.2.verts \ Y_adh
      let Z := qz.2.verts \ Z_adh
      let depth0 := qy.1 + qz.1 + Y.card + Z.card
      let vList := (Y ∪ Z ∪ HB.verts).sort (· ≤ ·)
      let Gxyz := combinedSimpleGraph qy.2 qz.2 HB.verts HB.edges
      ⌜args = [c, ell, M, E, depth0, pBsub, (HB.verts \ X).card, pX, X.card,
          pYZ, (Y ∪ Z).card, pV, vList.length, pR0, pOut, qsIn.length, pscrEnum] ∧
        lenOut = qsOut.length ∧
        ClStateRep c ell X qsOut
          (filterCandidates X (Cprev ∪ clPairCands c HB X Y_adh Z_adh qy qz))⌝ *
      Assn.list pBsub ((HB.verts \ X).sort (· ≤ ·)) *
      Assn.list pX (X.sort (· ≤ ·)) *
      Assn.list pYZ ((Y ∪ Z).sort (· ≤ ·)) *
      Assn.list pV vList *
      Assn.list pR0 (encodeBoolMat vList.length (fun i j =>
        decide (Gxyz.Adj (vList.getD i 0) (vList.getD j 0)))) *
      Assn.list pOut (encodeClState c ell qsOut) *
      Assn.block (pOut + qsOut.length * E) ((capOut - qsOut.length) * E) *
      Assn.block pscrEnum (clEnumScrWords c ell)

private irreducible_def ClEnumSubsetsInv (c ell : ℕ) (HB : FinGraph)
    (X Y_adh Z_adh : Finset ℕ) (qy qz : ℕ × FinGraph) (Cprev : ClosureState)
    (more : ℕ) (mask : List ℕ) (qsOut : List (ℕ × FinGraph)) : Prop :=
  let bs := List.replicate (HB.verts \ X).card 2
  more ≤ 1 ∧ OdoValid mask bs ∧
  (more = 1 → ClStateRep c ell X qsOut
    (filterCandidates X (Cprev ∪ clPairCandsLt c HB X Y_adh Z_adh qy qz (odoVal mask bs)))) ∧
  (more = 0 → ClStateRep c ell X qsOut
    (filterCandidates X (Cprev ∪ clPairCands c HB X Y_adh Z_adh qy qz)))

/-- Cost upper bound of `clEnumSubsets` (single-exponential in `c + ell`). -/
def clEnumSubsetsCost (c ell : ℕ) : ℕ :=
  let M := clMaxVerts c ell
  let S := clMaxStates c ell
  2 ^ M * ((S + 1) * clFixBndIsoCost c ell M + M * M * M + 1) + 1

private irreducible_def ClEnumPad (pscrEnum kBsub M N : ℕ) : Assn :=
  Assn.block (pscrEnum + kBsub) (M - kBsub) *
  Assn.block (pscrEnum + M + kBsub) (M - kBsub) *
  Assn.block (pscrEnum + M + M + M + 3 * M + 2 * M + N * N) (9 * M * M - N * N)

private lemma ce_se_hide_Q {ws : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ Qpost : Outcome → Regs → Assn, Qpost = Q → SE ws p names l c Hs s Qpost) :
    SE ws p names l c Hs s Q :=
  h Q rfl

private lemma ce_se_hide_Hs {ws : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ F : Assn, F = Hs.prod → SE ws p names l c [F] s Q) :
    SE ws p names l c Hs s Q :=
  (h Hs.prod rfl).tri.mono_pre fun _ => by simp only [List.prod_cons, List.prod_nil, mul_one]; exact le_rfl

private lemma ce_se_unhide_Hs {ws : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {F : Assn} {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (hF : F = Hs.prod) (h : SE ws p names l c Hs s Q) :
    SE ws p names l c [F] s Q :=
  h.tri.mono_pre fun _ => by simp only [List.prod_cons, List.prod_nil, mul_one, hF]; exact le_rfl

set_option maxHeartbeats 800000 in
theorem clEnumSubsets_meets {ws : ℕ} {prog : Program}
    {f fillP iterP odoP : ℕ}
    {Tfill Todo : ℕ → ℕ} {Titer : ℕ → ℕ → ℕ}
    (hp : prog.procs[f]? = some (clEnumSubsets fillP iterP odoP))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun x _ => Tfill x.1.length))
    (hiter : Meets ws prog iterP ((clEnumIterSpec ws).withCost fun (c, ell, _, _, _, _, _, _, _, _, _, _) _ => Titer c ell))
    (hodo : Meets ws prog odoP ((odoNextSpec ws).withCost fun x _ => Todo x.1.length))
    (hfill_mono : ∀ a b, a ≤ b → Tfill a ≤ Tfill b)
    (hodo_mono : ∀ a b, a ≤ b → Todo a ≤ Todo b) :
    Meets ws prog f ((clEnumSubsetsSpec ws).withCost fun (c, ell, _, _, _, _, _, _, _, _, _) _ =>
      let M := clMaxVerts c ell
      let step := Titer c ell + Todo M + 100
      2 * Tfill M + 2 ^ M * step + 180) := by
  sep_enter ⟨c, ell, HB, X, Y_adh, Z_adh, qy, qz, Cprev, qsIn, capOut⟩ with
    hXsub hBcard hYcard hZcard hdepth_ws hCprev_sub hrepIn huniq hcapOut hws
  refine ce_se_hide_Q fun Qpost hQpost => ?_
  sep_apply (show Assn.block pscrEnum (clEnumScrWords c ell) =
    ⨆ initS : List ℕ, ⌜initS.length = clEnumScrWords c ell⌝ * Assn.list pscrEnum initS from rfl)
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
  have hE_pos : 0 < E := clEntryWords_pos c ell
  have hBsub_le : (HB.verts \ X).card ≤ M := by
    have := Finset.card_le_card (Finset.sdiff_subset (s := HB.verts) (t := X))
    dsimp only [M, clMaxVerts]; wr_omega
  have hB_leM : HB.verts.card ≤ M := by dsimp only [M, clMaxVerts]; wr_omega
  have hYZ_le : (Y ∪ Z).card ≤ 2 * M := by
    have := Finset.card_union_le Y Z; dsimp only [Y, Z, M, clMaxVerts] at *; wr_omega
  have hN_le : vList.length ≤ 3 * M := by
    rw [show vList.length = (Y ∪ Z ∪ HB.verts).card from Finset.length_sort _]
    have := Finset.card_union_le (Y ∪ Z) HB.verts; wr_omega
  have hNN_le : vList.length * vList.length ≤ 9 * M * M := by
    have : vList.length * vList.length ≤ (3 * M) * (3 * M) := Nat.mul_le_mul hN_le hN_le
    wr_linarith
  have hscr_eq : clEnumScrWords c ell = 14 * M + 9 * M * M + E := rfl
  have hscr_pos : 0 < clEnumScrWords c ell := by rw [hscr_eq]; wr_omega
  have hinitS_len : initS.length = clEnumScrWords c ell := by assumption
  have hscr_end : pscrEnum + clEnumScrWords c ell ≤ 2 ^ ws := by
    have := hwords_7 (List.ne_nil_of_length_pos (by rw [hinitS_len]; exact hscr_pos))
    rwa [hinitS_len] at this
  sep_apply (Assn.list_le_block (a := pscrEnum) hinitS_len)
  have h9MM_eq : 9 * M * M = 9 * (M * M) := by ring
  have hws' : capOut * E + (14 * M + 9 * (M * M) + E) + 64 < 2 ^ ws := by
    rw [← h9MM_eq, ← hscr_eq]; exact hws
  have hscr_end' : pscrEnum + (14 * M + 9 * (M * M) + E) ≤ 2 ^ ws := by
    rw [← h9MM_eq, ← hscr_eq]; exact hscr_end
  have h3M_ws : 3 * M < 2 ^ ws := by wr_omega
  have h2M_ws : 2 * M < 2 ^ ws := by wr_omega
  have h9M_ws : 9 * M < 2 ^ ws := by wr_omega
  have h9M2_ws : 9 * M * M < 2 ^ ws := by rw [h9MM_eq]; wr_omega
  have hNN_ws : vList.length * vList.length < 2 ^ ws := by wr_omega
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have h2_ws : 2 < 2 ^ ws := by wr_omega
  have hp1_ws : pscrEnum + M < 2 ^ ws := by wr_omega
  have hp2_ws : pscrEnum + M + M < 2 ^ ws := by wr_omega
  have hp3_ws : pscrEnum + M + M + M < 2 ^ ws := by wr_omega
  have hp4_ws : pscrEnum + M + M + M + 3 * M < 2 ^ ws := by wr_omega
  have hp5_ws : pscrEnum + M + M + M + 3 * M + 2 * M < 2 ^ ws := by wr_omega
  have hp6_ws : pscrEnum + M + M + M + 3 * M + 2 * M + 9 * M * M < 2 ^ ws := by rw [h9MM_eq]; wr_omega
  have hp7_ws : pscrEnum + M + M + M + 3 * M + 2 * M + 9 * M * M + E < 2 ^ ws := by rw [h9MM_eq]; wr_omega
  have hsplit_scr : Assn.block pscrEnum (clEnumScrWords c ell) =
      Assn.block pscrEnum (HB.verts \ X).card *
      Assn.block (pscrEnum + M) (HB.verts \ X).card *
      Assn.block (pscrEnum + M + M) M *
      Assn.block (pscrEnum + M + M + M) (3 * M) *
      Assn.block (pscrEnum + M + M + M + 3 * M) (2 * M) *
      Assn.block (pscrEnum + M + M + M + 3 * M + 2 * M) (vList.length * vList.length) *
      Assn.block (pscrEnum + M + M + M + 3 * M + 2 * M + 9 * M * M) E *
      Assn.block (pscrEnum + M + M + M + 3 * M + 2 * M + 9 * M * M + E) (clFixBndIsoScrWords M) *
      ClEnumPad pscrEnum (HB.verts \ X).card M vList.length := by
    rw [ClEnumPad_def]
    unfold clEnumScrWords clFixBndIsoScrWords
    have hsum : 14 * clMaxVerts c ell + 9 * clMaxVerts c ell * clMaxVerts c ell + clEntryWords c ell =
        M + M + M + 3 * M + 2 * M + 9 * M * M + E + 6 * M := by dsimp only [M, E]; wr_omega
    conv_lhs => rw [hsum, Assn.block_add, Assn.block_add, Assn.block_add, Assn.block_add,
      Assn.block_add, Assn.block_add, Assn.block_add]
    simp only [← Nat.add_assoc]
    rw [block_prefix_split_ca pscrEnum (HB.verts \ X).card M hBsub_le,
      block_prefix_split_ca (pscrEnum + M) (HB.verts \ X).card M hBsub_le,
      block_prefix_split_ca (pscrEnum + M + M + M + 3 * M + 2 * M) (vList.length * vList.length) (9 * M * M) hNN_le]
    ac_rfl
  refine ce_se_hide_Hs fun F0 hF0 => ?_
  sep_step -- pmask := pscrEnum
  sep_step; try subst pbounds
  sep_step; try subst pXset
  sep_step; try subst pXYZ
  sep_step; try subst pA
  sep_step; try subst pR
  sep_step; try subst pcand
  sep_step; try subst pscrIns
  refine ce_se_unhide_Hs hF0 ?_
  sep_apply hsplit_scr
  sep_apply (show Assn.block pscrEnum (HB.verts \ X).card =
    ⨆ initMask : List ℕ, ⌜initMask.length = (HB.verts \ X).card⌝ * Assn.list pscrEnum initMask from rfl)
  have hinitMask_len : initMask.length = (HB.verts \ X).card := by assumption
  have hinitMask_len' : (HB.verts \ X).card = initMask.length := hinitMask_len.symm
  sep_step -- _r := fillP(pmask, kBsub, 0)
  sep_apply (show Assn.list pscrEnum (List.replicate initMask.length 0) =
    Assn.list pscrEnum (List.replicate (HB.verts \ X).card 0) from by rw [hinitMask_len])
  sep_apply (show Assn.block (pscrEnum + M) (HB.verts \ X).card =
    ⨆ initBnd : List ℕ, ⌜initBnd.length = (HB.verts \ X).card⌝ * Assn.list (pscrEnum + M) initBnd from rfl)
  have hinitBnd_len : initBnd.length = (HB.verts \ X).card := by assumption
  have hinitBnd_len' : (HB.verts \ X).card = initBnd.length := hinitBnd_len.symm
  sep_step -- _r := fillP(pbounds, kBsub, 2)
  sep_apply (show Assn.list (pscrEnum + M) (List.replicate initBnd.length 2) =
    Assn.list (pscrEnum + M) bs from by rw [hinitBnd_len])
  sep_step; try subst nn
  sep_step -- more := 1
  have hbs_prod : bs.prod = 2 ^ (HB.verts \ X).card := List.prod_replicate _ _
  have hbs_prod_le : bs.prod ≤ 2 ^ M := by rw [hbs_prod]; exact Nat.pow_le_pow_right (by wr_omega) hBsub_le
  have hinit_odo : OdoValid (List.replicate (HB.verts \ X).card 0) bs :=
    ⟨by simp [bs], fun i hi => by simp [bs]⟩
  have hinit_val : odoVal (List.replicate (HB.verts \ X).card 0) bs = 0 := by
    have : ∀ k, odoVal (List.replicate k 0) (List.replicate k 2) = 0 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => simp [List.replicate_succ, odoVal, ih]
    exact this _
  generalize hsc_def : Titer c ell + Todo M + 100 = stepC
  have hTfill1 : (Tfill initMask.length : ℤ) ≤ Tfill M :=
    Nat.cast_le.mpr (by rw [hinitMask_len]; exact hfill_mono _ _ hBsub_le)
  have hTfill2 : (Tfill initBnd.length : ℤ) ≤ Tfill M :=
    Nat.cast_le.mpr (by rw [hinitBnd_len]; exact hfill_mono _ _ hBsub_le)
  sep_while (fun st : ℕ × List ℕ × List (ℕ × FinGraph) × ℕ =>
    (⟨[c, ell, M, E, depth0, pBsub, (HB.verts \ X).card, pX, X.card,
        pYZ, (Y ∪ Z).card, pV, vList.length, pR0, pOut, st.2.2.1.length, pscrEnum,
        pscrEnum, pscrEnum + M, pscrEnum + M + M, pscrEnum + M + M + M,
        pscrEnum + M + M + M + 3 * M, pscrEnum + M + M + M + 3 * M + 2 * M,
        pscrEnum + M + M + M + 3 * M + 2 * M + 9 * M * M,
        pscrEnum + M + M + M + 3 * M + 2 * M + 9 * M * M + E,
        st.2.2.2, vList.length * vList.length, st.1],
      ClEnumSubsetsInv c ell HB X Y_adh Z_adh qy qz Cprev st.1 st.2.1 st.2.2.1,
      (if st.1 = 1 then (bs.prod - odoVal st.2.1 bs) else 0) * stepC + 16,
      [Assn.list pBsub bSub, Assn.list pX (X.sort (· ≤ ·)), Assn.list pYZ ((Y ∪ Z).sort (· ≤ ·)),
       Assn.list pV vList,
       Assn.list pR0 (encodeBoolMat vList.length (fun i j =>
         decide (Gxyz.Adj (vList.getD i 0) (vList.getD j 0)))),
       Assn.list pOut (encodeClState c ell st.2.2.1),
       Assn.block (pOut + st.2.2.1.length * E) ((capOut - st.2.2.1.length) * E),
       Assn.list pscrEnum st.2.1,
       Assn.list (pscrEnum + M) bs,
       Assn.block (pscrEnum + M + M) M,
       Assn.block (pscrEnum + M + M + M) (3 * M),
       Assn.block (pscrEnum + M + M + M + 3 * M) (2 * M),
       Assn.block (pscrEnum + M + M + M + 3 * M + 2 * M) (vList.length * vList.length),
       Assn.block (pscrEnum + M + M + M + 3 * M + 2 * M + 9 * M * M) E,
       Assn.block (pscrEnum + M + M + M + 3 * M + 2 * M + 9 * M * M + E) (clFixBndIsoScrWords M),
       ClEnumPad pscrEnum (HB.verts \ X).card M vList.length]⟩ : SInv))
    (fun st => if st.1 = 1 then bs.prod - odoVal st.2.1 bs else 0)
    from (1, List.replicate (HB.verts \ X).card 0, qsIn, 0)
    with ⟨more, mask, qsCur, r0⟩
  · rw [ClEnumSubsetsInv_def] at hinv
    rcases hinv with ⟨hmore_le, hmask_val, hrep1, _⟩
    have hmore1 : more = 1 := by wr_omega
    subst hmore1
    have hrepCur := hrep1 rfl
    have hval_lt : odoVal mask bs < bs.prod := odoVal_lt_prod hmask_val
    have hmask_len : mask.length = (HB.verts \ X).card := by simpa [bs] using hmask_val.1
    have hTodo_le : (Todo mask.length : ℤ) ≤ Todo M :=
      Nat.cast_le.mpr (hodo_mono _ _ (by wr_omega))
    have hsc_eq : (stepC : ℤ) = Titer c ell + Todo M + 100 := by rw [← hsc_def]; push_cast; ring
    have hstep_split : ((bs.prod - odoVal mask bs : ℕ) : ℤ) * (stepC : ℤ) =
        (stepC : ℤ) + ((bs.prod - (odoVal mask bs + 1) : ℕ) : ℤ) * (stepC : ℤ) := by
      have : (bs.prod - odoVal mask bs : ℕ) = 1 + (bs.prod - (odoVal mask bs + 1)) := by wr_omega
      rw [this]; push_cast; ring
    have hnext_odo := odoNextModel_spec hmask_val
    sep_step from (c, ell, HB, X, Y_adh, Z_adh, qy, qz, Cprev, qsCur, mask, capOut) with hrepNext -- iterP
    sep_step from (mask, bs) -- more := odoP
    subst more
    have hinv' : ClEnumSubsetsInv c ell HB X Y_adh Z_adh qy qz Cprev
        (if (odoNextModel mask bs).1 = true then 1 else 0) (odoNextModel mask bs).2 qsNext := by
      rw [ClEnumSubsetsInv_def]
      refine ⟨by split_ifs <;> wr_omega, hnext_odo.1, fun h1 => ?_, fun h0 => ?_⟩
      · have ht : (odoNextModel mask bs).1 = true := by
          cases h : (odoNextModel mask bs).1
          · rw [h] at h1; simp at h1
          · rfl
        rw [hnext_odo.2.2.1 ht]; exact hrepNext
      · have hf : (odoNextModel mask bs).1 = false := by
          cases h : (odoNextModel mask bs).1
          · rfl
          · rw [h] at h0; simp at h0
        have hfull := (hnext_odo.2.2.2 hf).2
        unfold clPairCands; rw [← hfull]; exact hrepNext
    sep_step -- _r := 0
    · cases hnt : (odoNextModel mask bs).1
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_ne_one]
        have hfull : odoVal mask bs + 1 = bs.prod := (hnext_odo.2.2.2 hnt).2
        have hrem0 : bs.prod - (odoVal mask bs + 1) = 0 := by wr_omega
        rw [hrem0] at hstep_split
        dsimp only [bs] at hstep_split ⊢; wr_linarith
      · simp only [↓reduceIte]
        have hval1 : odoVal (odoNextModel mask bs).2 bs = odoVal mask bs + 1 := hnext_odo.2.2.1 hnt
        dsimp only [bs] at hval1 hstep_split ⊢
        rw [hval1]; wr_linarith
    · cases hnt : (odoNextModel mask bs).1
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_ne_one]
        dsimp only [bs] at hval_lt ⊢; wr_omega
      · simp only [↓reduceIte]
        have hval1 : odoVal (odoNextModel mask bs).2 bs = odoVal mask bs + 1 := hnext_odo.2.2.1 hnt
        dsimp only [bs] at hval_lt hval1 ⊢
        rw [hval1]; wr_omega
  · rw [ClEnumSubsetsInv_def] at hinv
    rcases hinv with ⟨_, hmask_val, _, hrep0⟩
    have hrepDone := hrep0 rfl
    have hmask_len : mask.length = (HB.verts \ X).card := by simpa [bs] using hmask_val.1
    have hbs_len : bs.length = (HB.verts \ X).card := List.length_replicate
    sep_apply (Assn.list_le_block (a := pscrEnum) hmask_len)
    sep_apply (Assn.list_le_block (a := pscrEnum + M) hbs_len)
    sep_apply hsplit_scr.symm
    subst hQpost
    sep_step -- return lenOut
  · simp only [↓reduceIte, hinit_val, Nat.sub_zero, ← hsc_def]
    have h2pow_mul' : ((bs.prod * stepC : ℕ) : ℤ) ≤ ((2 ^ M * stepC : ℕ) : ℤ) :=
      Nat.cast_le.mpr (Nat.mul_le_mul_right stepC hbs_prod_le)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h2pow_mul'
    rw [← hsc_def] at h2pow_mul'
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h2pow_mul' ⊢
    dsimp only [M, bs] at hTfill1 hTfill2 h2pow_mul' ⊢
    wr_linarith
  · rw [ClEnumSubsetsInv_def]
    refine ⟨by wr_omega, hinit_odo, fun _ => ?_, fun h0 => by wr_omega⟩
    rw [hinit_val, clPairCandsLt_zero, Finset.union_empty]
    exact hrepIn

end ClEnumSubsets

end MinorDecomp.Dyn
