module

public import MinorDecomp.Society.DiskSuppliedPieces
public import MinorDecomp.Society.DiskSuppliedTest
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 8.3 (`Disk`, supplied `B`) — Stage 1 combined preparation

Implements `diskSuppliedPrep`: runs `diskPrepPieces` and `diskPrepTestGraph`, stores `numC` at
`mem[hp]`, and bundles all piece data into one opaque `diskPiecesAllAssn` for `diskSuppliedMain`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Planarity

namespace MinorDecomp

/-- Stage 1 of `diskSuppliedMain`: run `diskPrepPieces` and `diskPrepTestGraph`, writing `numC` to
`mem[hp]` and returning `H_test.m`, bundling all piece data into one opaque `diskPiecesAllAssn`. -/
wram_def diskSuppliedPrep (prepPiecesP prepTestP : ℕ) (a, mbPtr, n, m, omPtr, omLen, hp) {
  buf := hp + 3
  numC := prepPiecesP(a, mbPtr, n, m, buf)
  h2 := buf + n + 1 + 4 * m
  er := h2 + 2 + 3 * m + 2 * n
  h4 := er + n
  no := h4 + n
  nl := no + n + 1
  hTest := buf + 13 * n + 12 * m + 9
  mH := prepTestP(h2, no, nl, numC, er, omPtr, omLen, hTest)
  mem[hp] := numC
  return mH
}

def diskSuppliedPrepSpec (w : ℕ) : Spec (Society × Finset ℕ × List ℕ) where
  pre := fun (S, B, M_B) args => ⨆ (a : ℕ) (mbPtr : ℕ) (omPtr : ℕ) (hp : ℕ),
    let G := S.graph
    ⌜args = [a, mbPtr, G.n, G.m, omPtr, S.sites.length, hp] ∧
      S.IsValid ∧ 4 ≤ S.sites.length ∧ IsLinkedBag G S.sites.toFinset B 4 ∧
      M_B.length = G.n ∧ Wram.markSet M_B = (B : Set ℕ) ∧
      a + 2 + 2 * G.m < 2 ^ w ∧
      hp + 3 + diskPiecesSpace G.n G.m + diskTestPrepSpace (Wram.inducedGraph G M_B).n
        (Wram.inducedGraph G M_B).m G.n S.sites.length + 4 < 2 ^ w ∧
      4 < 2 ^ w⌝ *
    (hp ↦ 0) * Assn.list a G.encode * Assn.list mbPtr M_B * Assn.list omPtr S.sites *
    Assn.free (hp + 3) (diskPiecesSpace G.n G.m +
      diskTestPrepSpace (Wram.inducedGraph G M_B).n (Wram.inducedGraph G M_B).m G.n S.sites.length)
  post := fun (S, B, M_B) args mH =>
    ⨆ (a : ℕ) (mbPtr : ℕ) (omPtr : ℕ) (hp : ℕ) (numC : ℕ) (L : List ℕ) (N : ℕ → List ℕ) (H_test : Graph),
    let G := S.graph
    let C_B := Wram.inducedGraph G M_B
    let origV := Wram.inducedOrigV G M_B
    let origE := Wram.inducedOrigE G M_B
    let embR := embRListStep origV G.n origV.length
    let buf := hp + 3
    let hTest := buf + diskPiecesSpace G.n G.m
    let capE := diskTestCapE C_B.m numC S.sites.length
    let hInc2 := hTest + diskTestInc2Off C_B.n C_B.m numC S.sites.length
    ⌜args = [a, mbPtr, G.n, G.m, omPtr, S.sites.length, hp] ∧
      mH = H_test.m ∧
      Wram.IsCompOff G (B : Set ℕ) numC L N ∧ start N numC ≤ G.m + G.m ∧
      H_test.m ≤ capE ∧
      IsDiskTestGraph S B C_B.n (fun i => origV.getD i 0) (fun v => embR.getD v 0) H_test⌝ *
    (hp ↦ numC) * Assn.list a G.encode * Assn.list mbPtr M_B * Assn.list omPtr S.sites *
    diskPiecesAllAssn buf G C_B numC L N origV origE embR *
    Assn.block hTest (diskTestInc2Off C_B.n C_B.m numC S.sites.length) *
    Wram.incAssn hInc2 (hInc2 + C_B.n + 2) (hInc2 + C_B.n + 2 + (H_test.m + H_test.m)) H_test *
    Assn.block (hInc2 + C_B.n + 2 + 4 * H_test.m) (4 * capE - 4 * H_test.m) *
    Assn.free (hTest + diskTestPrepSpace C_B.n C_B.m numC S.sites.length)
      (diskTestPrepSpace C_B.n C_B.m G.n S.sites.length - diskTestPrepSpace C_B.n C_B.m numC S.sites.length)

theorem diskSuppliedPrep_meets {w : ℕ} {p : Program} {f prepPiecesP prepTestP : ℕ}
    (hproc : p.procs[f]? = some (diskSuppliedPrep prepPiecesP prepTestP))
    (hpieces : Meets w p prepPiecesP ((diskPrepPiecesSpec w).withCost fun x _ => 2500 * (x.1.size + 1)))
    (htest : Meets w p prepTestP ((diskPrepTestGraphSpec w).withCost fun x _ =>
      let C_B := Wram.inducedGraph x.1.graph x.2.2.1
      650 * (C_B.n + diskTestCapE C_B.m x.2.2.2.1 x.1.sites.length + 2))) :
    Meets w p f ((diskSuppliedPrepSpec w).withCost fun x _ => 10000 * (x.1.size + 1)) := by
  sep_enter ⟨S, B, M_B⟩ with hS hΩ4 hB hM_len hM_set haW hhpW hw4
  wr_set G := S.graph
  have hG : G.IsValid := hS.1
  wr_set C_B := Wram.inducedGraph G M_B
  wr_set origV := Wram.inducedOrigV G M_B
  wr_set origE := Wram.inducedOrigE G M_B
  wr_set embR := embRListStep origV G.n origV.length
  have hsz : S.size = G.n + G.m := rfl
  have hom_le : S.sites.length ≤ G.n := by
    have hsub : S.sites.toFinset ⊆ Finset.range G.n := fun v hv =>
      Finset.mem_range.mpr (hS.2.2 v (List.mem_toFinset.mp hv))
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hS.2.1, Finset.card_range] at hcard
    exact hcard
  have hnB_le : C_B.n ≤ G.n := Wram.subOrigV_length_le G.n _
  have hmB_le : C_B.m ≤ G.m := by
    rw [show C_B.m = origE.length from Wram.subGraph_m ..]; exact Wram.subOrigE_length_le ..
  obtain ⟨buf, hbufV⟩ : ∃ x, x = hp + 3 := ⟨_, rfl⟩
  obtain ⟨hTestV, hhTestV⟩ : ∃ x, x = buf + diskPiecesSpace G.n G.m := ⟨_, rfl⟩
  sep_step
  rw [← hbufV]
  sep_apply (show Assn.free buf (diskPiecesSpace G.n G.m +
        diskTestPrepSpace C_B.n C_B.m G.n S.sites.length) =
      Assn.free buf (diskPiecesSpace G.n G.m) *
      Assn.free hTestV (diskTestPrepSpace C_B.n C_B.m G.n S.sites.length) by
    rw [free_split, ← hhTestV])
  have hpc_w : buf + diskPiecesSpace G.n G.m + 4 < 2 ^ w := by wr_linarith only [hhpW, hbufV]
  sep_step from (G, M_B) with hCompM hstartN
  clear hpieces hpc_w
  have hComp : Wram.IsCompOff G (B : Set ℕ) numC L N := hM_set ▸ hCompM
  clear hCompM
  have hnumC_le : numC ≤ G.n := hComp.2.1
  obtain ⟨h2V, hh2V⟩ : ∃ x, x = buf + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) := ⟨_, rfl⟩
  obtain ⟨erV, herV⟩ : ∃ x, x = h2V + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n) := ⟨_, rfl⟩
  obtain ⟨h4V, hh4V⟩ : ∃ x, x = erV + G.n := ⟨_, rfl⟩
  obtain ⟨noV, hnoV⟩ : ∃ x, x = h4V + G.n := ⟨_, rfl⟩
  obtain ⟨nlV, hnlV⟩ : ∃ x, x = noV + G.n + 1 := ⟨_, rfl⟩
  rw [← hh2V, ← herV, ← hh4V, ← hnoV, ← hnlV]
  have hbuf_hi : buf + (13 * G.n + 12 * G.m + 9) + 4 < 2 ^ w := by
    unfold diskPiecesSpace at hhpW; wr_linarith only [hhpW, hbufV]
  sep_step; have hh2_eq : h2 = h2V := by wr_linarith only [hh2, hh2V]
  subst hh2_eq; clear hh2
  sep_step; have her_eq : er = erV := by wr_linarith only [her, herV]
  subst her_eq; clear her
  sep_step; have hh4_eq : h4 = h4V := by wr_linarith only [hh4, hh4V]
  subst hh4_eq; clear hh4
  sep_step; have hno_eq : no = noV := by wr_linarith only [hno, hnoV]
  subst hno_eq; clear hno
  sep_step; have hnl_eq : nl = nlV := by wr_linarith only [hnl, hnlV]
  subst hnl_eq; clear hnl
  sep_step; have hhT_eq : hTest = hTestV := by unfold diskPiecesSpace at hhTestV; wr_linarith only [hhTest, hhTestV]
  subst hhT_eq; clear hhTest
  have htp_mono : diskTestPrepSpace C_B.n C_B.m numC S.sites.length ≤
      diskTestPrepSpace C_B.n C_B.m G.n S.sites.length := diskTestPrepSpace_mono hnumC_le
  sep_apply (show Assn.free hTest (diskTestPrepSpace C_B.n C_B.m G.n S.sites.length) =
      Assn.free hTest (diskTestPrepSpace C_B.n C_B.m numC S.sites.length) *
      Assn.free (hTest + diskTestPrepSpace C_B.n C_B.m numC S.sites.length)
        (diskTestPrepSpace C_B.n C_B.m G.n S.sites.length -
          diskTestPrepSpace C_B.n C_B.m numC S.sites.length) by
    conv_lhs => rw [show diskTestPrepSpace C_B.n C_B.m G.n S.sites.length =
      diskTestPrepSpace C_B.n C_B.m numC S.sites.length +
      (diskTestPrepSpace C_B.n C_B.m G.n S.sites.length -
        diskTestPrepSpace C_B.n C_B.m numC S.sites.length) by wr_omega]
    exact free_split ..)
  have hc2_w : h2 + 2 + 2 * C_B.m < 2 ^ w := by wr_linarith only [hbuf_hi, hh2V, hmB_le]
  have htp_w : hTest + diskTestPrepSpace C_B.n C_B.m numC S.sites.length + 4 < 2 ^ w := by
    wr_linarith only [hhpW, hbufV, hhTestV, htp_mono]
  sep_step from (S, B, M_B, numC, L, N, embR) with hmH_le hDiskTest
  clear htest hc2_w htp_w
  -- Pack `diskPiecesAllAssn` (4 atoms → 1).
  have hall_pack :
      Assn.list h2 C_B.encode *
      Assn.list er embR *
      Assn.adj no nl numC N *
      diskPiecesIdleAssn buf G C_B numC L N origV origE =
      diskPiecesAllAssn buf G C_B numC L N origV origE embR := by
    unfold diskPiecesAllAssn; dsimp only
    rw [← hh2V, ← herV, ← hh4V, ← hnoV, ← hnlV]
  sep_apply hall_pack; clear hall_pack
  sep_step -- mem[hp] := numC
  have hcapE_le : diskTestCapE C_B.m numC S.sites.length ≤ G.m + 5 * G.n := by
    unfold diskTestCapE; wr_linarith only [hmB_le, hnumC_le, hom_le]
  have hGsz : G.size = G.n + G.m := rfl
  have hSsz : S.size = S.graph.size := rfl
  have hcost_prep : 5 + 2500 * (G.size + 1) + 61 +
      650 * (C_B.n + diskTestCapE C_B.m numC S.sites.length + 2) + 16 ≤
      10000 * (S.size + 1) := by wr_linarith only [hsz, hGsz, hnB_le, hcapE_le]
  subst hhTestV; subst hbufV
  sep_step -- return H_test.m
  · dsimp only [G, C_B] at hcost_prep; rw [hSsz] at hcost_prep; wr_omega

end MinorDecomp
