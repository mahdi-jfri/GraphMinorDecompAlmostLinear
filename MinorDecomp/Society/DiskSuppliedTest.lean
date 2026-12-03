module

public import MinorDecomp.Society.DiskSuppliedDefs
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith

/-!
# Lemma 8.3 (`Disk`, supplied `B`) — `diskPrepTestGraph`

Builds the auxiliary raw test graph `H_raw` (`emitDiskTestRaw`), computes its simple shadow
`H_test` (`Wram.simpleShadow`), and builds `Wram.incAssn` for `H_test` (`Wram.incBuild`),
returning `H_test.m` and proving `IsDiskTestGraph S B C_B.n vOld vNew H_test`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Emit `H_raw`, compute its simple shadow `H_test`, and build `Wram.incAssn` for `H_test` at
`buf + diskTestInc2Off nB mB numC omLen`. Returns `H_test.m`. -/
wram_def diskPrepTestGraph (emitRawP incP shadP : ℕ) (cPtr, no, nl, numC, er, omPtr, omLen, buf) {
  nB := mem[cPtr]
  mB := mem[cPtr + 1]
  capE := mB + 3 * numC + omLen + omLen
  hInc1 := buf + 2 + capE + capE
  hSh := hInc1 + nB + 2 + 4 * capE
  hInc2 := hSh + 3 + nB + 3 * capE
  pRaw := emitRawP(cPtr, no, nl, numC, er, omPtr, omLen, buf)
  mRaw := mem[buf + 1]
  p1 := incP(buf, hInc1)
  p2 := shadP(hInc1, hInc1 + nB + 2, hInc1 + nB + 2 + mRaw + mRaw, nB + 1, mRaw, hSh)
  mH := mem[hSh + 1]
  p3 := incP(hSh, hInc2)
  return mH
}

def diskPrepTestGraphSpec (w : ℕ) :
    Spec (Society × Finset ℕ × List ℕ × ℕ × List ℕ × (ℕ → List ℕ) × List ℕ) where
  pre := fun (S, B, M_B, numC, L, N, embR) args =>
    ⨆ (cPtr : ℕ) (no : ℕ) (nl : ℕ) (er : ℕ) (omPtr : ℕ) (buf : ℕ),
    let C_B := Wram.inducedGraph S.graph M_B
    ⌜args = [cPtr, no, nl, numC, er, omPtr, S.sites.length, buf] ∧
      S.IsValid ∧ 4 ≤ S.sites.length ∧
      IsLinkedBag S.graph S.sites.toFinset B 4 ∧
      M_B.length = S.graph.n ∧ Wram.markSet M_B = (B : Set ℕ) ∧
      Wram.IsCompOff S.graph (B : Set ℕ) numC L N ∧
      embR = embRListStep (Wram.inducedOrigV S.graph M_B) S.graph.n C_B.n ∧
      cPtr + 2 + 2 * C_B.m < 2 ^ w ∧
      buf + diskTestPrepSpace C_B.n C_B.m numC S.sites.length + 4 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list cPtr C_B.encode * Assn.adj no nl numC N * Assn.list er embR * Assn.list omPtr S.sites *
    Assn.free buf (diskTestPrepSpace C_B.n C_B.m numC S.sites.length)
  post := fun (S, B, M_B, numC, _L, N, embR) args mH =>
    ⨆ (cPtr : ℕ) (no : ℕ) (nl : ℕ) (er : ℕ) (omPtr : ℕ) (buf : ℕ) (H_test : Graph),
    let C_B := Wram.inducedGraph S.graph M_B
    let capE := diskTestCapE C_B.m numC S.sites.length
    let hInc2 := buf + diskTestInc2Off C_B.n C_B.m numC S.sites.length
    ⌜args = [cPtr, no, nl, numC, er, omPtr, S.sites.length, buf] ∧
      mH = H_test.m ∧ H_test.m ≤ capE ∧
      IsDiskTestGraph S B C_B.n
        (fun i => (Wram.inducedOrigV S.graph M_B).getD i 0)
        (fun v => embR.getD v 0) H_test⌝ *
    Assn.list cPtr C_B.encode * Assn.adj no nl numC N * Assn.list er embR * Assn.list omPtr S.sites *
    Assn.block buf (diskTestInc2Off C_B.n C_B.m numC S.sites.length) *
    Wram.incAssn hInc2 (hInc2 + C_B.n + 2) (hInc2 + C_B.n + 2 + (H_test.m + H_test.m)) H_test *
    Assn.block (hInc2 + C_B.n + 2 + 4 * H_test.m) (4 * capE - 4 * H_test.m)

private lemma diskTestRaw_valid_and_bounds {S : Society} (hS : S.IsValid)
    (hΩ4 : 4 ≤ S.sites.length) {B : Finset ℕ} (hB : IsLinkedBag S.graph S.sites.toFinset B 4)
    {M_B : List ℕ} (hM_len : M_B.length = S.graph.n) (hM_set : Wram.markSet M_B = (B : Set ℕ))
    {numC : ℕ} {L : List ℕ} {N : ℕ → List ℕ}
    (hComp : Wram.IsCompOff S.graph (B : Set ℕ) numC L N) :
    let C_B := Wram.inducedGraph S.graph M_B
    let embR := embRListStep (Wram.inducedOrigV S.graph M_B) S.graph.n C_B.n
    let H_raw := diskTestRawGraph C_B numC N embR S.sites
    (∀ c < numC, (N c).length ≤ 3 ∧ ∀ x ∈ N c, x < embR.length) ∧
    (∀ v ∈ S.sites, v < embR.length) ∧
    H_raw.IsValid ∧ H_raw.m ≤ diskTestCapE C_B.m numC S.sites.length := by
  intro C_B embR H_raw
  have hemb_len : embR.length = S.graph.n := length_embRListStep ..
  have hcomp_len : ∀ c < numC, (N c).length ≤ 3 := by
    intro c hc
    obtain ⟨w0, hw_lt, hwB, hLw⟩ := hComp.2.2.2.2.2.1 c hc
    have hsub : (N c).toFinset ⊆ omittedCompNbrs S.graph B w0 := by
      intro p hp
      obtain ⟨_, hpB, u, hu_lt, huB, hLu, hadj⟩ :=
        ((hComp.2.2.2.2.2.2.2 c hc).2 p).mp (List.mem_toFinset.mp hp)
      rw [mem_omittedCompNbrs_iff ⟨hw_lt, hwB⟩]
      exact ⟨hpB, u, ⟨hu_lt, huB⟩,
        (hComp.2.2.2.2.1 w0 hw_lt hwB u hu_lt huB).mp (hLw.trans hLu.symm), hadj⟩
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup (hComp.2.2.2.2.2.2.2 c hc).1] at hcard
    have := hB.2.2.1 w0 hw_lt hwB; wr_omega
  have hN_ok : ∀ c < numC, (N c).length ≤ 3 ∧ ∀ x ∈ N c, x < embR.length := fun c hc =>
    ⟨hcomp_len c hc, fun x hx => by
      rw [hemb_len]; exact (((hComp.2.2.2.2.2.2.2 c hc).2 x).mp hx).1⟩
  have hΩ_ok : ∀ v ∈ S.sites, v < embR.length := fun v hv => by
    rw [hemb_len]; exact hS.2.2 v hv
  have hvNew_lt : ∀ v ∈ B, embR.getD v 0 < C_B.n := fun v hv => by
    have hv_mem : v < S.graph.n ∧ M_B.getD v 0 ≠ 0 := by
      have h := Set.ext_iff.mp hM_set v
      simpa [Wram.markSet, hM_len] using h.mpr hv
    have hP : Wram.markPred M_B v = true := decide_eq_true hv_mem.2
    have hidx_lt : Wram.subNewId (Wram.markPred M_B) v < C_B.n := Wram.subNewId_lt hv_mem.1 hP
    have horig_eq : (Wram.inducedOrigV S.graph M_B).getD (Wram.subNewId (Wram.markPred M_B) v) 0 = v :=
      Wram.subOrigV_getD_subNewId hv_mem.1 hP
    have hnd : (Wram.inducedOrigV S.graph M_B).Nodup := Wram.subOrigV_nodup S.graph.n (Wram.markPred M_B)
    have hlt : ∀ i < (Wram.inducedOrigV S.graph M_B).length,
        (Wram.inducedOrigV S.graph M_B).getD i 0 < S.graph.n := fun i hi => by
      rw [List.getD_eq_getElem _ _ hi]; exact (Wram.mem_subOrigV_iff.mp (List.getElem_mem hi)).1
    have hget := embRListStep_getD_of_nodup hnd hlt (r := C_B.n) le_rfl hidx_lt
    rw [horig_eq] at hget
    exact hget ▸ hidx_lt
  have hH_raw_val : H_raw.IsValid := by
    intro e he
    simp only [H_raw, diskTestRawGraph, List.mem_append] at he
    rcases he with (he | he) | he
    · have hev := Wram.inducedGraph_isValid hS.1 M_B e he
      exact ⟨Nat.lt_succ_of_lt hev.1, Nat.lt_succ_of_lt hev.2⟩
    · simp only [compPortEdgesPrefix, List.mem_flatMap, List.mem_range] at he
      obtain ⟨c, hc, hce⟩ := he
      have hgetB : ∀ k < (N c).length, embR.getD ((N c).getD k 0) 0 < C_B.n := fun k hk => by
        have hm : (N c).getD k 0 ∈ N c := by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
        exact hvNew_lt _ (((hComp.2.2.2.2.2.2.2 c hc).2 _).mp hm).2.1
      unfold compPortEdgesOne at hce; dsimp only at hce
      split_ifs at hce with h2 h3
      · simp only [List.mem_singleton] at hce; subst hce
        exact ⟨Nat.lt_succ_of_lt (hgetB 0 (by wr_omega)), Nat.lt_succ_of_lt (hgetB 1 (by wr_omega))⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hce
        rcases hce with rfl | rfl | rfl
        · exact ⟨Nat.lt_succ_of_lt (hgetB 0 (by wr_omega)), Nat.lt_succ_of_lt (hgetB 1 (by wr_omega))⟩
        · exact ⟨Nat.lt_succ_of_lt (hgetB 0 (by wr_omega)), Nat.lt_succ_of_lt (hgetB 2 (by wr_omega))⟩
        · exact ⟨Nat.lt_succ_of_lt (hgetB 1 (by wr_omega)), Nat.lt_succ_of_lt (hgetB 2 (by wr_omega))⟩
      · simp at hce
    · simp only [rimAndSpokeEdgesPrefix, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] at he
      obtain ⟨i, hi, rfl | rfl⟩ := he
      · have hu : S.sites.getD i 0 ∈ B :=
          hB.1 (List.mem_toFinset.mpr (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi))
        have hv : S.sites.getD ((i + 1) % S.sites.length) 0 ∈ B :=
          hB.1 (List.mem_toFinset.mpr (by
            rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ (by wr_omega))]; exact List.getElem_mem _))
        exact ⟨Nat.lt_succ_of_lt (hvNew_lt _ hu), Nat.lt_succ_of_lt (hvNew_lt _ hv)⟩
      · have hu : S.sites.getD i 0 ∈ B :=
          hB.1 (List.mem_toFinset.mpr (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi))
        exact ⟨Nat.lt_succ_self C_B.n, Nat.lt_succ_of_lt (hvNew_lt _ hu)⟩
  have hm_le : H_raw.m ≤ diskTestCapE C_B.m numC S.sites.length := by
    have h1 := compPortEdgesPrefix_length_le N embR numC
    have h2 := length_rimAndSpokeEdgesPrefix S.sites embR C_B.n S.sites.length
    simp only [H_raw, diskTestRawGraph, Graph.m, List.length_append, diskTestCapE]
    wr_omega
  exact ⟨hN_ok, hΩ_ok, hH_raw_val, hm_le⟩

private lemma diskTest_free_split {buf nB mB numC omLen hInc1 hSh hInc2 : ℕ}
    (h1 : hInc1 = buf + 2 + diskTestCapE mB numC omLen + diskTestCapE mB numC omLen)
    (h2 : hSh = hInc1 + nB + 2 + 4 * diskTestCapE mB numC omLen)
    (h3 : hInc2 = hSh + 3 + nB + 3 * diskTestCapE mB numC omLen) :
    let capE := diskTestCapE mB numC omLen
    Assn.free buf (diskTestPrepSpace nB mB numC omLen) =
      Assn.free buf (diskTestRawCap mB numC omLen) *
      Assn.free hInc1 (nB + 2 + 4 * capE) *
      Assn.free hSh (3 + nB + 3 * capE) *
      Assn.free hInc2 (nB + 2 + 4 * capE) := by
  intro capE
  have hcap_eq : diskTestRawCap mB numC omLen = 2 + 2 * capE := by
    unfold diskTestRawCap; dsimp only [capE, diskTestCapE]; ring
  have htot : diskTestPrepSpace nB mB numC omLen =
      (2 + 2 * capE) + ((nB + 2 + 4 * capE) + ((3 + nB + 3 * capE) + (nB + 2 + 4 * capE))) := by
    unfold diskTestPrepSpace diskTestInc2Off; dsimp only [capE]; ring
  conv_lhs =>
    rw [htot, free_split buf (2 + 2 * capE),
      free_split (buf + (2 + 2 * capE)) (nB + 2 + 4 * capE),
      free_split (buf + (2 + 2 * capE) + (nB + 2 + 4 * capE)) (3 + nB + 3 * capE)]
  rw [show buf + (2 + 2 * capE) = hInc1 by wr_omega,
      show hInc1 + (nB + 2 + 4 * capE) = hSh by wr_omega,
      show hSh + (3 + nB + 3 * capE) = hInc2 by wr_omega, ← hcap_eq]
  simp only [mul_assoc]

private lemma diskTest_collapse_blocks {buf hInc1 hSh nB mB numC omLen : ℕ}
    {H_raw H_test : Graph} {origE_sh : List ℕ}
    (h1 : hInc1 = buf + 2 + diskTestCapE mB numC omLen + diskTestCapE mB numC omLen)
    (h2 : hSh = hInc1 + nB + 2 + 4 * diskTestCapE mB numC omLen)
    (hraw_val : H_raw.IsValid) (hraw_n : H_raw.n = nB + 1)
    (hraw_m : H_raw.m ≤ diskTestCapE mB numC omLen)
    (hraw_len : H_raw.encode.length ≤ diskTestRawCap mB numC omLen)
    (hm_le : H_test.m ≤ H_raw.m) (hoe_len : origE_sh.length = H_test.m) :
    let capE := diskTestCapE mB numC omLen
    Assn.list buf H_raw.encode *
    Assn.free (buf + H_raw.encode.length) (diskTestRawCap mB numC omLen - H_raw.encode.length) *
    Wram.incAssn hInc1 (hInc1 + nB + 2) (hInc1 + nB + 2 + H_raw.m + H_raw.m) H_raw *
    Assn.free (hInc1 + (H_raw.n + 1 + (H_raw.m + H_raw.m) + (H_raw.m + H_raw.m))) (4 * capE - 4 * H_raw.m) *
    Assn.list hSh H_test.encode *
    Assn.block (hSh + 1 + 1 + (H_test.m + H_test.m)) (H_raw.m + H_raw.m - (H_test.m + H_test.m)) *
    Assn.list (hSh + 1 + 1 + (H_raw.m + H_raw.m)) origE_sh *
    Assn.block (hSh + 1 + 1 + (H_raw.m + H_raw.m) + H_test.m) (H_raw.m - H_test.m) *
    Assn.block (hSh + 1 + 1 + (H_raw.m + H_raw.m) + H_raw.m) H_raw.n *
    Assn.free (hSh + (1 + 1 + (H_raw.m + H_raw.m) + H_raw.m + H_raw.n)) (3 * capE - 3 * H_raw.m) ≤
    Assn.block buf (diskTestInc2Off nB mB numC omLen) := by
  intro capE
  have hraw_enc : H_raw.encode.length = 2 + 2 * H_raw.m := graph_encode_length H_raw
  have hb1 := Assn.list_le_block (a := buf) (l := H_raw.encode) rfl
  have hb2 := Assn.free_le_block (buf + H_raw.encode.length) (diskTestRawCap mB numC omLen - H_raw.encode.length)
  have hb3 : Wram.incAssn hInc1 (hInc1 + nB + 2) (hInc1 + nB + 2 + H_raw.m + H_raw.m) H_raw ≤
      Assn.block hInc1 (H_raw.n + 1 + (H_raw.m + H_raw.m) + (H_raw.m + H_raw.m)) := by
    have h := incAssn_le_block (h := hInc1) hraw_val
    rw [show hInc1 + nB + 2 = hInc1 + H_raw.n + 1 by wr_omega,
        show hInc1 + H_raw.n + 1 + H_raw.m + H_raw.m = hInc1 + H_raw.n + 1 + (H_raw.m + H_raw.m) by wr_omega]
    exact h
  have hb4 := Assn.free_le_block (hInc1 + (H_raw.n + 1 + (H_raw.m + H_raw.m) + (H_raw.m + H_raw.m))) (4 * capE - 4 * H_raw.m)
  have hb5 := Assn.list_le_block (a := hSh) (l := H_test.encode) (n := 2 + 2 * H_test.m) (by rw [graph_encode_length])
  have hb6 := Assn.list_le_block (a := hSh + 1 + 1 + (H_raw.m + H_raw.m)) (l := origE_sh) hoe_len
  have hb7 := Assn.free_le_block (hSh + (1 + 1 + (H_raw.m + H_raw.m) + H_raw.m + H_raw.n)) (3 * capE - 3 * H_raw.m)
  calc _ ≤ Assn.block buf H_raw.encode.length *
           Assn.block (buf + H_raw.encode.length) (diskTestRawCap mB numC omLen - H_raw.encode.length) *
           Assn.block hInc1 (H_raw.n + 1 + (H_raw.m + H_raw.m) + (H_raw.m + H_raw.m)) *
           Assn.block (hInc1 + (H_raw.n + 1 + (H_raw.m + H_raw.m) + (H_raw.m + H_raw.m))) (4 * capE - 4 * H_raw.m) *
           Assn.block hSh (2 + 2 * H_test.m) *
           Assn.block (hSh + 1 + 1 + (H_test.m + H_test.m)) (H_raw.m + H_raw.m - (H_test.m + H_test.m)) *
           Assn.block (hSh + 1 + 1 + (H_raw.m + H_raw.m)) H_test.m *
           Assn.block (hSh + 1 + 1 + (H_raw.m + H_raw.m) + H_test.m) (H_raw.m - H_test.m) *
           Assn.block (hSh + 1 + 1 + (H_raw.m + H_raw.m) + H_raw.m) H_raw.n *
           Assn.block (hSh + (1 + 1 + (H_raw.m + H_raw.m) + H_raw.m + H_raw.n)) (3 * capE - 3 * H_raw.m) := by
        gcongr
    _ = Assn.block buf (diskTestInc2Off nB mB numC omLen) := by
        unfold diskTestInc2Off diskTestRawCap at *
        dsimp only [capE, diskTestCapE] at *
        rw [block_merge_eq rfl, block_merge_eq (by wr_omega), block_merge_eq (by wr_omega),
            block_merge_eq (by wr_omega), block_merge_eq (by wr_omega), block_merge_eq (by wr_omega),
            block_merge_eq (by wr_omega), block_merge_eq (by wr_omega), block_merge_eq (by wr_omega)]
        exact congrArg (Assn.block buf) (by wr_omega)

theorem diskPrepTestGraph_meets {w : ℕ} {p : Program} {f emitRawP incP shadP : ℕ}
    (hw1 : 1 < 2 ^ w)
    (hproc : p.procs[f]? = some (diskPrepTestGraph emitRawP incP shadP))
    (hraw : Meets w p emitRawP ((emitDiskTestRawSpec w).withCost fun x _ =>
      40 * x.1.m + 200 * x.2.1 + 100 * x.2.2.2.2.length + 180))
    (hinc : Meets w p incP ((Wram.incBuildSpec w).withCost fun x _ => Wram.incBuildCost x.1.n x.1.m))
    (hshad : Meets w p shadP ((Wram.simpleShadowSpec w).withCost fun x _ => Wram.simpleShadowCost x.1.n x.1.m)) :
    Meets w p f ((diskPrepTestGraphSpec w).withCost fun x _ =>
      let C_B := Wram.inducedGraph x.1.graph x.2.2.1
      650 * (C_B.n + diskTestCapE C_B.m x.2.2.2.1 x.1.sites.length + 2)) := by
  sep_enter ⟨S, B, M_B, numC, L, N, embR⟩ with
    hS hΩ4 hB hM_len hM_set hComp hembR hcPtr hbuf hw4
  have _ := hw1
  wr_set C_B := Wram.inducedGraph S.graph M_B
  wr_set capE := diskTestCapE C_B.m numC S.sites.length
  wr_set H_raw := diskTestRawGraph C_B numC N embR S.sites
  have hraw_b := diskTestRaw_valid_and_bounds hS hΩ4 hB hM_len hM_set hComp
  dsimp only at hraw_b
  rw [← hembR] at hraw_b
  obtain ⟨hN_ok, hΩ_ok, hH_raw_val, hH_raw_m_le⟩ := hraw_b
  change H_raw.m ≤ capE at hH_raw_m_le
  have hH_raw_n : H_raw.n = C_B.n + 1 := rfl
  obtain ⟨hInc1V, hhInc1V⟩ : ∃ x, x = buf + 2 + capE + capE := ⟨_, rfl⟩
  obtain ⟨hShV, hhShV⟩ : ∃ x, x = hInc1V + C_B.n + 2 + 4 * capE := ⟨_, rfl⟩
  obtain ⟨hInc2V, hhInc2V⟩ : ∃ x, x = hShV + 3 + C_B.n + 3 * capE := ⟨_, rfl⟩
  have hbuf' : buf + ((2 + 2 * capE) + (C_B.n + 2 + 4 * capE) + (3 + C_B.n + 3 * capE) +
      (C_B.n + 2 + 4 * capE)) + 4 < 2 ^ w := hbuf
  sep_apply (diskTest_free_split hhInc1V hhShV hhInc2V)
  sep_apply (Wram.list_encode_eq cPtr C_B)
  sep_step
  sep_step
  sep_apply (Wram.list_encode_eq cPtr C_B).symm
  have hcap_w : C_B.m + 3 * numC + S.sites.length + S.sites.length < 2 ^ w := by
    dsimp only [capE, diskTestCapE] at hbuf'; wr_linarith only [hbuf']
  sep_step -- capE
  have hcap_reg : capE_1 = capE := by dsimp only [capE, diskTestCapE]; wr_linarith only [hcapE_1]
  subst hcap_reg; clear hcapE_1 hcap_w
  have h1w : buf + 2 + capE + capE < 2 ^ w := by wr_linarith only [hbuf']
  sep_step; have hh1 : hInc1 = hInc1V := by wr_linarith only [hhInc1, hhInc1V]
  subst hh1; clear hhInc1 h1w
  have h2w : hInc1 + C_B.n + 2 + 4 * capE < 2 ^ w := by wr_linarith only [hbuf', hhInc1V]
  sep_step; have hh2 : hSh = hShV := by wr_linarith only [hhSh, hhShV]
  subst hh2; clear hhSh h2w
  have h3w : hSh + 3 + C_B.n + 3 * capE < 2 ^ w := by wr_linarith only [hbuf', hhInc1V, hhShV]
  sep_step; have hh3 : hInc2 = hInc2V := by wr_linarith only [hhInc2, hhInc2V]
  subst hh3; clear hhInc2 h3w
  -- 1. `emitDiskTestRaw`
  have hraw_w : buf + diskTestRawCap C_B.m numC S.sites.length < 2 ^ w := by
    unfold diskTestRawCap; dsimp only [capE, diskTestCapE] at hbuf'; wr_linarith only [hbuf']
  sep_step from (C_B, numC, N, embR, S.sites) with hraw_len_le
  clear hraw_w hN_ok hΩ_ok hraw
  sep_apply (Wram.list_encode_eq buf H_raw)
  sep_step
  sep_apply (Wram.list_encode_eq buf H_raw).symm
  -- 2. `incBuild(buf, hInc1)`
  have hinc1_sp : Assn.free hInc1 (C_B.n + 2 + 4 * capE) =
      Assn.free hInc1 (H_raw.n + 1 + (H_raw.m + H_raw.m) + (H_raw.m + H_raw.m)) *
      Assn.free (hInc1 + (H_raw.n + 1 + (H_raw.m + H_raw.m) + (H_raw.m + H_raw.m))) (4 * capE - 4 * H_raw.m) := by
    conv_lhs => rw [show C_B.n + 2 + 4 * capE =
      (H_raw.n + 1 + (H_raw.m + H_raw.m) + (H_raw.m + H_raw.m)) + (4 * capE - 4 * H_raw.m) by
        rw [hH_raw_n]; wr_omega]
    exact free_split ..
  sep_apply hinc1_sp; clear hinc1_sp
  apply SE.pull_free_to_tank (a := hInc1) (n := H_raw.n + 1 + (H_raw.m + H_raw.m) + (H_raw.m + H_raw.m))
  sep_apply (show Assn.tank hInc1 (H_raw.n + 1 + (H_raw.m + H_raw.m) + (H_raw.m + H_raw.m)) =
      Assn.tank hInc1 (H_raw.n + 1 + (H_raw.m + H_raw.m) + (H_raw.m + H_raw.m) + 0) by simp)
  have hinc1_w : hInc1 + H_raw.n + 1 + (H_raw.m + H_raw.m) + (H_raw.m + H_raw.m) < 2 ^ w := by
    rw [hH_raw_n]; wr_linarith only [hbuf', hhInc1V, hH_raw_m_le]
  sep_step from (H_raw, 0) -- p1 := incP
  clear hinc1_w
  sep_apply (show Assn.tank (hInc1 + (H_raw.n + 1 + (H_raw.m + H_raw.m) + (H_raw.m + H_raw.m))) 0 = 1 by
    simp [Assn.tank, Assn.free])
  -- 3. `simpleShadow`
  have hsh_sp : Assn.free hSh (3 + C_B.n + 3 * capE) =
      Assn.free hSh (1 + 1 + (H_raw.m + H_raw.m) + H_raw.m + H_raw.n) *
      Assn.free (hSh + (1 + 1 + (H_raw.m + H_raw.m) + H_raw.m + H_raw.n)) (3 * capE - 3 * H_raw.m) := by
    conv_lhs => rw [show 3 + C_B.n + 3 * capE =
      (1 + 1 + (H_raw.m + H_raw.m) + H_raw.m + H_raw.n) + (3 * capE - 3 * H_raw.m) by
        rw [hH_raw_n]; wr_omega]
    exact free_split ..
  sep_apply hsh_sp; clear hsh_sp
  apply SE.pull_free_to_tank (a := hSh) (n := 1 + 1 + (H_raw.m + H_raw.m) + H_raw.m + H_raw.n)
  sep_apply (show Assn.tank hSh (1 + 1 + (H_raw.m + H_raw.m) + H_raw.m + H_raw.n) =
      Assn.tank hSh (1 + 1 + (H_raw.m + H_raw.m) + H_raw.m + H_raw.n + 0) by simp)
  have hsh_w : hSh + 1 + 1 + (H_raw.m + H_raw.m) + H_raw.m + H_raw.n < 2 ^ w := by
    rw [hH_raw_n]; wr_linarith only [hbuf', hhInc1V, hhShV, hH_raw_m_le]
  unfold Wram.simpleShadowSpec Wram.simpleShadowAssn at hshad
  sep_step from (H_raw, 0) with _ hSh_ok hmH_le_raw
  clear hsh_w hshad
  sep_apply (show Assn.tank (hSh + (1 + 1 + (H_raw.m + H_raw.m) + H_raw.m + H_raw.n)) 0 = 1 by
    simp [Assn.tank, Assn.free])
  wr_set H_test := G'
  wr_set origE_sh := origE
  have hH_test_val : H_test.IsValid := hSh_ok.2.1.1
  have hH_test_n : H_test.n = C_B.n + 1 := hSh_ok.1.trans hH_raw_n
  have hmH_le_cap : H_test.m ≤ capE := le_trans hmH_le_raw hH_raw_m_le
  sep_apply (Wram.list_encode_eq hSh H_test)
  sep_step -- mH := mem[hSh + 1]
  sep_apply (Wram.list_encode_eq hSh H_test).symm
  -- 4. `incBuild(hSh, hInc2)`
  have hinc2_sp : Assn.free hInc2 (C_B.n + 2 + 4 * capE) =
      Assn.free hInc2 (H_test.n + 1 + (H_test.m + H_test.m) + (H_test.m + H_test.m)) *
      Assn.free (hInc2 + (H_test.n + 1 + (H_test.m + H_test.m) + (H_test.m + H_test.m))) (4 * capE - 4 * H_test.m) := by
    conv_lhs => rw [show C_B.n + 2 + 4 * capE =
      (H_test.n + 1 + (H_test.m + H_test.m) + (H_test.m + H_test.m)) + (4 * capE - 4 * H_test.m) by
        rw [hH_test_n]; wr_omega]
    exact free_split ..
  sep_apply hinc2_sp; clear hinc2_sp
  apply SE.pull_free_to_tank (a := hInc2) (n := H_test.n + 1 + (H_test.m + H_test.m) + (H_test.m + H_test.m))
  sep_apply (show Assn.tank hInc2 (H_test.n + 1 + (H_test.m + H_test.m) + (H_test.m + H_test.m)) =
      Assn.tank hInc2 (H_test.n + 1 + (H_test.m + H_test.m) + (H_test.m + H_test.m) + 0) by simp)
  have hinc2_w : hInc2 + H_test.n + 1 + (H_test.m + H_test.m) + (H_test.m + H_test.m) < 2 ^ w := by
    rw [hH_test_n]; wr_linarith only [hbuf', hhInc1V, hhShV, hhInc2V, hmH_le_cap]
  sep_step from (H_test, 0) -- p3 := incP
  clear hinc2_w hinc
  sep_apply (show Assn.tank (hInc2 + (H_test.n + 1 + (H_test.m + H_test.m) + (H_test.m + H_test.m))) 0 = 1 by
    simp [Assn.tank, Assn.free])
  -- Collapse `[buf, hInc2)` into `Assn.block buf (diskTestInc2Off ...)`, and convert tail of `hInc2` to block.
  sep_apply (diskTest_collapse_blocks hhInc1V hhShV hH_raw_val hH_raw_n hH_raw_m_le hraw_len_le
    hmH_le_raw hSh_ok.2.2.2.1)
  sep_apply (Assn.free_le_block (hInc2 + (H_test.n + 1 + (H_test.m + H_test.m) + (H_test.m + H_test.m))) (4 * capE - 4 * H_test.m))
  have hhInc2_off : hInc2 = buf + diskTestInc2Off C_B.n C_B.m numC S.sites.length := by
    unfold diskTestInc2Off; wr_linarith only [hhInc1V, hhShV, hhInc2V]
  sep_apply (show Wram.incAssn hInc2 (hInc2 + H_test.n + 1) (hInc2 + H_test.n + 1 + (H_test.m + H_test.m)) H_test =
      Wram.incAssn (buf + diskTestInc2Off C_B.n C_B.m numC S.sites.length)
        (buf + diskTestInc2Off C_B.n C_B.m numC S.sites.length + C_B.n + 2)
        (buf + diskTestInc2Off C_B.n C_B.m numC S.sites.length + C_B.n + 2 + (H_test.m + H_test.m)) H_test by
    rw [hhInc2_off, hH_test_n]; rfl)
  sep_apply (show Assn.block (hInc2 + (H_test.n + 1 + (H_test.m + H_test.m) + (H_test.m + H_test.m))) (4 * capE - 4 * H_test.m) =
      Assn.block (buf + diskTestInc2Off C_B.n C_B.m numC S.sites.length + C_B.n + 2 + 4 * H_test.m) (4 * capE - 4 * H_test.m) by
    rw [hhInc2_off, hH_test_n]; congr 1; wr_omega)
  have hDiskTest : IsDiskTestGraph S B C_B.n
      (fun i => (Wram.inducedOrigV S.graph M_B).getD i 0)
      (fun v => embR.getD v 0) H_test := by
    have hSh_ok' : Wram.IsSimpleShadow
        (diskTestRawGraph (Wram.inducedGraph S.graph M_B) numC N
          (embRListStep (Wram.inducedOrigV S.graph M_B) S.graph.n (Wram.inducedGraph S.graph M_B).n) S.sites)
        H_test origE_sh := by
      dsimp only [H_raw, C_B] at hSh_ok; rwa [← hembR]
    have h := diskTestRaw_shadow_isDiskTestGraph hS hΩ4 hB hM_len hM_set hComp hSh_ok'
    simpa only [C_B, ← hembR] using h
  have hcost_i1 : Wram.incBuildCost H_raw.n H_raw.m = 181 * H_raw.m + 30 * (C_B.n + 1) + 140 := by
    rw [Wram.incBuildCost, hH_raw_n]
  have hcost_sh : Wram.simpleShadowCost H_raw.n H_raw.m = 95 * (C_B.n + 1) + 180 * H_raw.m + 95 := by
    rw [Wram.simpleShadowCost, hH_raw_n]
  have hcost_i2 : Wram.incBuildCost H_test.n H_test.m = 181 * H_test.m + 30 * (C_B.n + 1) + 140 := by
    rw [Wram.incBuildCost, hH_test_n]
  have hcapE_def : capE = C_B.m + 3 * numC + 2 * S.sites.length := rfl
  sep_step -- return H_test.m

end MinorDecomp
