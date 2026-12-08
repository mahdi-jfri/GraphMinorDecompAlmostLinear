module

public import MinorDecomp.Nest.L107ChildPrepHelpers
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Surviving-Cell Scan for W2 Opening Sets (`L107ChildPrepScan`)

Deterministic linear-time Word-RAM scan of `B.cells` and `B.refs` inside `B.words` against
`outM` and `inTop`, producing `outCellV`, `outCellE`, `survKs`, `isInt`, `bdryIdx`, and
`[nSurv, nBdry]` in `O(∑ |B.cells[k].encode| + 1)` time:

- `l107ScanOneSurv`: processes one cell `k < B.cells.length`.
- `l107ScanSurvCells`: iterates `l107ScanOneSurv` over `0 .. B.cells.length - 1`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## 1. `l107ScanOneSurv` -/

@[expose] public section

/-- Process cell `k` of `B.cells` against `outM` and `inTop`, updating `outCellV`, `outCellE`,
`survKs`, `isInt`, `bdryIdx`, and `[nSurv, nBdry]` at `res2P`. -/
wram_def l107ScanOneSurv (markCellP : ℕ)
    (sphP, nc, k, outMP, inTopP, outCellVP, outCellEP, survKsP, isIntP, bdryIdxP, res2P) {
  rIdx := 4 + nc + k
  rStart := mem[sphP + rIdx]
  fA := mem[sphP + rStart]
  omA := mem[outMP + fA]
  if 0 < omA {
    tmp := markCellP(sphP, k, outCellVP, outCellEP)
    itA := mem[inTopP + fA]
    if 0 < itA {
      nSurv := mem[res2P]
      nBdry := mem[res2P + 1]
      mem[survKsP + nSurv] := k
      fB := mem[sphP + (rStart + 1)]
      omB := mem[outMP + fB]
      itB := mem[inTopP + fB]
      both := omB * itB
      if 0 < both {
        mem[isIntP + nSurv] := 1
        mem[bdryIdxP + nSurv] := 0
      } else {
        mem[isIntP + nSurv] := 0
        mem[bdryIdxP + nSurv] := nBdry
        mem[res2P + 1] := nBdry + 1
      }
      mem[res2P] := nSurv + 1
    }
  }
  return 0
}

def l107ScanOneSurvCost (cEncLen : ℕ) : ℕ := l107MarkCellVECost cEncLen + 200

structure L107ScanOneInput where
  G : Graph
  n : ℕ
  B : BandSphere G n
  m : ℕ
  hm : m ≤ 3 * n
  outM : List ℕ
  inTop : List ℕ
  k : Fin B.cells.length

def l107ScanOneSurvSpec (w : ℕ) : Spec L107ScanOneInput where
  pre := fun s args =>
    let F := s.B.M.F
    let nc := s.B.cells.length
    let k := s.k.1
    let ns := (s.B.l107SurvKsPref s.m k).length
    ⨆ (pSph : ℕ) (pOutM : ℕ) (pInTop : ℕ)
      (pOutV : ℕ) (pOutE : ℕ) (pSurv : ℕ) (pIsInt : ℕ) (pBdry : ℕ) (pRes : ℕ),
      ⌜args = [pSph, nc, k, pOutM, pInTop, pOutV, pOutE, pSurv, pIsInt, pBdry, pRes] ∧
        4 < 2 ^ w ∧
        s.outM.length = F ∧ (∀ z : Fin F, s.outM.getD z.1 0 = 1 ↔ s.B.outM s.m z) ∧
        (∀ z < F, s.outM.getD z 0 = 0 ∨ s.outM.getD z 0 = 1) ∧
        s.inTop.length = F ∧ (∀ z : Fin F, s.inTop.getD z.1 0 = 1 ↔ s.B.inTop z) ∧
        (∀ z < F, s.inTop.getD z 0 = 0 ∨ s.inTop.getD z 0 = 1) ∧
        pSph + s.B.words.length < 2 ^ w ∧ pOutM + F < 2 ^ w ∧ pInTop + F < 2 ^ w ∧
        pOutV + s.G.n < 2 ^ w ∧ pOutE + s.G.m < 2 ^ w ∧
        pSurv + nc < 2 ^ w ∧ pIsInt + nc < 2 ^ w ∧ pBdry + nc < 2 ^ w ∧ pRes + 2 < 2 ^ w⌝ *
      Assn.list pSph s.B.words * Assn.list pOutM s.outM * Assn.list pInTop s.inTop *
      Assn.list pOutV (s.B.l107OutCellVPref s.m k) *
      Assn.list pOutE (s.B.l107OutCellEPref s.m k) *
      Assn.list pSurv ((s.B.l107SurvKsPref s.m k).map Fin.val) *
      Assn.free (pSurv + ns) (nc - ns) *
      Assn.list pIsInt (s.B.l107IsIntPref s.m k) *
      Assn.free (pIsInt + ns) (nc - ns) *
      Assn.list pBdry (s.B.l107BdryIdxPref s.m k) *
      Assn.free (pBdry + ns) (nc - ns) *
      Assn.list pRes [ns, s.B.l107BdryCountPref s.m k]
  post := fun s args ret =>
    let nc := s.B.cells.length
    let k1 := s.k.1 + 1
    let ns1 := (s.B.l107SurvKsPref s.m k1).length
    ⨆ (pSph : ℕ) (pOutM : ℕ) (pInTop : ℕ)
      (pOutV : ℕ) (pOutE : ℕ) (pSurv : ℕ) (pIsInt : ℕ) (pBdry : ℕ) (pRes : ℕ),
      ⌜args = [pSph, nc, s.k.1, pOutM, pInTop, pOutV, pOutE, pSurv, pIsInt, pBdry, pRes] ∧
        ret = 0⌝ *
      Assn.list pSph s.B.words * Assn.list pOutM s.outM * Assn.list pInTop s.inTop *
      Assn.list pOutV (s.B.l107OutCellVPref s.m k1) *
      Assn.list pOutE (s.B.l107OutCellEPref s.m k1) *
      Assn.list pSurv ((s.B.l107SurvKsPref s.m k1).map Fin.val) *
      Assn.free (pSurv + ns1) (nc - ns1) *
      Assn.list pIsInt (s.B.l107IsIntPref s.m k1) *
      Assn.free (pIsInt + ns1) (nc - ns1) *
      Assn.list pBdry (s.B.l107BdryIdxPref s.m k1) *
      Assn.free (pBdry + ns1) (nc - ns1) *
      Assn.list pRes [ns1, s.B.l107BdryCountPref s.m k1]

end

set_option maxHeartbeats 400000 in
public theorem l107ScanOneSurv_meets {w : ℕ} {p : Program} {f markCellP : ℕ}
    (hp : p.procs[f]? = some (l107ScanOneSurv markCellP))
    (hMarkCell : Meets w p markCellP ((l107MarkCellVESpec w).withCost fun s _ =>
      l107MarkCellVECost s.B.cells[s.k].encode.length)) :
    Meets w p f ((l107ScanOneSurvSpec w).withCost fun s _ =>
      l107ScanOneSurvCost s.B.cells[s.k].encode.length) := by
  sep_enter s with hw4 houtL houtIff houtB hinL hinIff hinB hpSph hpOutM hpInTop hpOutV hpOutE
    hpSurv hpIsInt hpBdry hpRes
  rcases s with ⟨G, n, B, m, hm, outM, inTop, ck⟩
  dsimp only [l107ScanOneSurvCost] at *
  let nc := B.cells.length
  let F := B.M.F
  let k := ck.1
  have hk : k < nc := ck.2
  have hplen := B.l107p_parts_length
  have hwlen_ge := l107p_words_len_ge B
  have hsk_le : (B.l107SurvKsPref m k).length ≤ k := B.l107SurvKsPref_length_le m k
  have hbdry_le : B.l107BdryCountPref m k ≤ (B.l107SurvKsPref m k).length := List.length_filter_le _ _
  have hrlt : 3 + nc + k < B.parts.length := by wr_omega
  have hrStart_g : B.words[4 + nc + k]'(by wr_omega) = partStart B.parts (3 + nc + k) := by
    have := l107p_words_get_start B (i := 3 + nc + k) (by wr_omega)
    simpa [show 3 + nc + k + 1 = 4 + nc + k by wr_omega] using this
  have hrAdd : partStart B.parts (3 + nc + k) + 2 ≤ B.words.length := by
    have h := partStart_add_le B.parts hrlt
    rw [B.l107p_parts_getD_ref ck] at h
    simp only [BandSphere.refWords, List.length_append, List.length_cons, List.length_nil] at h
    change partStart B.parts (3 + nc + k) + 2 ≤ (encParts B.parts).length
    wr_omega
  have hfA_g : B.words[partStart B.parts (3 + nc + k)]'(by wr_omega) = (B.refs ck).faceA.1 := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact B.l107p_words_getD_faceA ck
  have hfB_g : B.words[partStart B.parts (3 + nc + k) + 1]'(by wr_omega) = (B.refs ck).faceB.1 := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact B.l107p_words_getD_faceB ck
  have hfA_lt : (B.refs ck).faceA.1 < F := (B.refs ck).faceA.2
  have hfB_lt : (B.refs ck).faceB.1 < F := (B.refs ck).faceB.2
  have homA_b := houtB (B.refs ck).faceA.1 hfA_lt
  have homA_eq : outM[(B.refs ck).faceA.1]'(by wr_omega) = outM.getD (B.refs ck).faceA.1 0 :=
    (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  sep_step; (try subst rIdx)
  sep_step; (try subst rStart); rw [hrStart_g]
  sep_step; (try subst fA); rw [hfA_g]
  sep_step; (try subst omA); rw [homA_eq]
  sep_step
  · have homA1 : outM.getD (B.refs ck).faceA.1 0 = 1 := by wr_omega
    have hOutA : B.outM m (B.refs ck).faceA := (houtIff (B.refs ck).faceA).mp homA1
    have hOutVL : (B.l107OutCellVPref m k).length = G.n := by simp [BandSphere.l107OutCellVPref]
    have hOutEL : (B.l107OutCellEPref m k).length = G.m := by simp [BandSphere.l107OutCellEPref]
    sep_step
    sep_step from (⟨G, n, B, ck, B.l107OutCellVPref m k, B.l107OutCellEPref m k⟩ : L107MarkCellVEInput)
    simp only [Fin.getElem_fin]
    rw [B.l107OutCellVPref_succ_pos hk hOutA, B.l107OutCellEPref_succ_pos hk hOutA]
    have hitA_b := hinB (B.refs ck).faceA.1 hfA_lt
    have hitA_eq : inTop[(B.refs ck).faceA.1]'(by wr_omega) = inTop.getD (B.refs ck).faceA.1 0 :=
      (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    sep_step; sep_step; (try subst itA); rw [hitA_eq]
    sep_step
    · have hitA1 : inTop.getD (B.refs ck).faceA.1 0 = 1 := by wr_omega
      have hInA : B.inTop (B.refs ck).faceA := (hinIff (B.refs ck).faceA).mp hitA1
      have hSurvA : B.outM m (B.refs ck).faceA ∧ B.inTop (B.refs ck).faceA := ⟨hOutA, hInA⟩
      have hsk_next : B.l107SurvKsPref m (k + 1) = B.l107SurvKsPref m k ++ [ck] := by
        rw [B.l107SurvKsPref_succ m hk, ite_eq_left hSurvA]
      have hsk_map_len : ((B.l107SurvKsPref m k).map Fin.val).length = (B.l107SurvKsPref m k).length :=
        List.length_map _
      have hisI_len : (B.l107IsIntPref m k).length = (B.l107SurvKsPref m k).length :=
        List.length_map _
      have hbd_len : (B.l107BdryIdxPref m k).length = (B.l107SurvKsPref m k).length :=
        B.l107BdryIdxPref_length m k
      have hSsplit := l107p_list_append_singleton_free pSurv ((B.l107SurvKsPref m k).map Fin.val) k
        (nc - (B.l107SurvKsPref m k).length) (by wr_omega)
      rw [hsk_map_len] at hSsplit
      sep_step; sep_step; (try subst nSurv); simp only [List.getElem_cons_zero]
      sep_step; sep_step; (try subst nBdry); simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      sep_apply hSsplit
      sep_step; sep_step
      sep_apply (l107p_list_snoc_eq pSurv ((B.l107SurvKsPref m k).map Fin.val) k)
      have homB_b := houtB (B.refs ck).faceB.1 hfB_lt
      have hitB_b := hinB (B.refs ck).faceB.1 hfB_lt
      have homB_eq : outM[(B.refs ck).faceB.1]'(by wr_omega) = outM.getD (B.refs ck).faceB.1 0 :=
        (List.getD_eq_getElem _ 0 (by wr_omega)).symm
      have hitB_eq : inTop[(B.refs ck).faceB.1]'(by wr_omega) = inTop.getD (B.refs ck).faceB.1 0 :=
        (List.getD_eq_getElem _ 0 (by wr_omega)).symm
      have hboth_lt : outM.getD (B.refs ck).faceB.1 0 * inTop.getD (B.refs ck).faceB.1 0 < 2 ^ w := by
        rcases homB_b with h1 | h1 <;> rcases hitB_b with h2 | h2 <;> rw [h1, h2] <;> wr_omega
      sep_step; sep_step; (try subst fB); rw [hfB_g]
      sep_step; sep_step; (try subst omB); rw [homB_eq]
      sep_step; sep_step; (try subst itB); rw [hitB_eq]
      sep_step; sep_step; (try subst both)
      have hIsplit := l107p_list_append_singleton_free pIsInt (B.l107IsIntPref m k) 0
        (nc - (B.l107SurvKsPref m k).length) (by wr_omega)
      rw [hisI_len] at hIsplit
      have hBsplit := l107p_list_append_singleton_free pBdry (B.l107BdryIdxPref m k) 0
        (nc - (B.l107SurvKsPref m k).length) (by wr_omega)
      rw [hbd_len] at hBsplit
      have hns_lt : (B.l107SurvKsPref m ck.1).length + 1 < 2 ^ w := by
        dsimp only [k] at hsk_le; wr_omega
      sep_apply hIsplit; sep_apply hBsplit
      sep_step; sep_step
      · have homB1 : outM.getD (B.refs ck).faceB.1 0 = 1 := by
          rcases homB_b with h | h
          · rw [h] at hcond_2; simp at hcond_2
          · exact h
        have hitB1 : inTop.getD (B.refs ck).faceB.1 0 = 1 := by
          rcases hitB_b with h | h
          · rw [h] at hcond_2; simp at hcond_2
          · exact h
        have hIntB : B.outM m (B.refs ck).faceB ∧ B.inTop (B.refs ck).faceB :=
          ⟨(houtIff (B.refs ck).faceB).mp homB1, (hinIff (B.refs ck).faceB).mp hitB1⟩
        have his_next : B.l107IsIntPref m (k + 1) = B.l107IsIntPref m k ++ [1] := by
          simp [BandSphere.l107IsIntPref, hsk_next, hIntB]
        have hbd_next : B.l107BdryIdxPref m (k + 1) = B.l107BdryIdxPref m k ++ [0] := by
          rw [BandSphere.l107BdryIdxPref, dite_eq_left hk]; dsimp only
          rw [ite_eq_left hSurvA, ite_eq_left hIntB]
        have hbc_next : B.l107BdryCountPref m (k + 1) = B.l107BdryCountPref m k := by
          rw [B.l107BdryCountPref_succ m hk, ite_eq_left hSurvA, ite_eq_left hIntB]
        sep_step; sep_step; sep_step
        sep_apply (l107p_list_snoc_eq pIsInt (B.l107IsIntPref m k) 1)
        sep_apply (l107p_list_snoc_eq pBdry (B.l107BdryIdxPref m k) 0)
        sep_step
        dsimp only [k] at hsk_next his_next hbd_next hbc_next hsk_map_len hisI_len hbd_len
        have hS_eq : (B.l107SurvKsPref m ck.1).map Fin.val ++ [ck.1] =
            (B.l107SurvKsPref m (ck.1 + 1)).map Fin.val := by rw [hsk_next]; simp
        have hlen_eq : (B.l107SurvKsPref m ck.1).length + 1 = (B.l107SurvKsPref m (ck.1 + 1)).length := by
          rw [hsk_next]; simp
        have hres_eq : ([(B.l107SurvKsPref m ck.1).length, B.l107BdryCountPref m ck.1] : List ℕ).set 0
            ((B.l107SurvKsPref m ck.1).length + 1) =
            [(B.l107SurvKsPref m ck.1).length + 1, B.l107BdryCountPref m ck.1] := rfl
        rw [hres_eq]
        dsimp only [k]
        simp only [List.length_append, List.length_singleton, hsk_map_len, hisI_len, hbd_len]
        rw [show (B.cells.length - (B.l107SurvKsPref m ck.1).length - 1) =
            B.cells.length - (B.l107SurvKsPref m (ck.1 + 1)).length by wr_omega]
        rw [hS_eq, hlen_eq, ← his_next, ← hbd_next, ← hbc_next]
        sep_step
      · have hNotIntB : ¬ (B.outM m (B.refs ck).faceB ∧ B.inTop (B.refs ck).faceB) := by
          intro ⟨h1, h2⟩
          have h1' := (houtIff (B.refs ck).faceB).mpr h1
          have h2' := (hinIff (B.refs ck).faceB).mpr h2
          rw [h1', h2'] at hcond_2; wr_omega
        have his_next : B.l107IsIntPref m (k + 1) = B.l107IsIntPref m k ++ [0] := by
          simp [BandSphere.l107IsIntPref, hsk_next, hNotIntB]
        have hbd_next : B.l107BdryIdxPref m (k + 1) =
            B.l107BdryIdxPref m k ++ [B.l107BdryCountPref m k] := by
          rw [BandSphere.l107BdryIdxPref, dite_eq_left hk]; dsimp only
          rw [ite_eq_left hSurvA, ite_eq_right hNotIntB]
        have hbc_next : B.l107BdryCountPref m (k + 1) = B.l107BdryCountPref m k + 1 := by
          rw [B.l107BdryCountPref_succ m hk, ite_eq_left hSurvA, ite_eq_right hNotIntB]
        have hbdry_lt : B.l107BdryCountPref m ck.1 + 1 < 2 ^ w := by
          dsimp only [k] at hbdry_le hsk_le; wr_omega
        sep_step; sep_step; sep_step; sep_step; sep_step
        sep_apply (l107p_list_snoc_eq pIsInt (B.l107IsIntPref m k) 0)
        sep_apply (l107p_list_snoc_eq pBdry (B.l107BdryIdxPref m k) (B.l107BdryCountPref m k))
        sep_step
        dsimp only [k] at hsk_next his_next hbd_next hbc_next hsk_map_len hisI_len hbd_len
        have hS_eq : (B.l107SurvKsPref m ck.1).map Fin.val ++ [ck.1] =
            (B.l107SurvKsPref m (ck.1 + 1)).map Fin.val := by rw [hsk_next]; simp
        have hlen_eq : (B.l107SurvKsPref m ck.1).length + 1 = (B.l107SurvKsPref m (ck.1 + 1)).length := by
          rw [hsk_next]; simp
        have hres_eq : (([(B.l107SurvKsPref m ck.1).length, B.l107BdryCountPref m ck.1] : List ℕ).set 1
            (B.l107BdryCountPref m ck.1 + 1)).set 0 ((B.l107SurvKsPref m ck.1).length + 1) =
            [(B.l107SurvKsPref m ck.1).length + 1, B.l107BdryCountPref m ck.1 + 1] := rfl
        rw [hres_eq]
        dsimp only [k]
        simp only [List.length_append, List.length_singleton, hsk_map_len, hisI_len, hbd_len]
        rw [show (B.cells.length - (B.l107SurvKsPref m ck.1).length - 1) =
            B.cells.length - (B.l107SurvKsPref m (ck.1 + 1)).length by wr_omega]
        rw [hS_eq, hlen_eq, ← his_next, ← hbd_next, ← hbc_next]
        sep_step
    · have hNotInA : ¬ (B.outM m (B.refs ck).faceA ∧ B.inTop (B.refs ck).faceA) := by
        intro ⟨_, h2⟩; have h2' := (hinIff (B.refs ck).faceA).mpr h2; wr_omega
      have hsk_next : B.l107SurvKsPref m (k + 1) = B.l107SurvKsPref m k := by
        rw [B.l107SurvKsPref_succ m hk, ite_eq_right hNotInA]
      have his_next : B.l107IsIntPref m (k + 1) = B.l107IsIntPref m k := by
        simp [BandSphere.l107IsIntPref, hsk_next]
      have hbd_next : B.l107BdryIdxPref m (k + 1) = B.l107BdryIdxPref m k := by
        rw [BandSphere.l107BdryIdxPref, dite_eq_left hk]; dsimp only; rw [ite_eq_right hNotInA]
      have hbc_next : B.l107BdryCountPref m (k + 1) = B.l107BdryCountPref m k := by
        rw [B.l107BdryCountPref_succ m hk, ite_eq_right hNotInA]
      sep_step
      dsimp only [k] at hsk_next his_next hbd_next hbc_next
      rw [← hsk_next, ← his_next, ← hbd_next, ← hbc_next]
      sep_step
  · have hNotOutA : ¬ B.outM m (B.refs ck).faceA := by
      intro h1; have h1' := (houtIff (B.refs ck).faceA).mpr h1; wr_omega
    have hNotSurv : ¬ (B.outM m (B.refs ck).faceA ∧ B.inTop (B.refs ck).faceA) := fun h => hNotOutA h.1
    have hsk_next : B.l107SurvKsPref m (k + 1) = B.l107SurvKsPref m k := by
      rw [B.l107SurvKsPref_succ m hk, ite_eq_right hNotSurv]
    have his_next : B.l107IsIntPref m (k + 1) = B.l107IsIntPref m k := by
      simp [BandSphere.l107IsIntPref, hsk_next]
    have hbd_next : B.l107BdryIdxPref m (k + 1) = B.l107BdryIdxPref m k := by
      rw [BandSphere.l107BdryIdxPref, dite_eq_left hk]; dsimp only; rw [ite_eq_right hNotSurv]
    have hbc_next : B.l107BdryCountPref m (k + 1) = B.l107BdryCountPref m k := by
      rw [B.l107BdryCountPref_succ m hk, ite_eq_right hNotSurv]
    sep_step
    dsimp only [k] at hsk_next his_next hbd_next hbc_next
    have hv_neg := B.l107OutCellVPref_succ_neg hk hNotOutA
    have he_neg := B.l107OutCellEPref_succ_neg hk hNotOutA
    dsimp only [k] at hv_neg he_neg
    rw [← hsk_next, ← his_next, ← hbd_next, ← hbc_next, hv_neg, he_neg]
    sep_step

/-! ## 2. `l107ScanSurvCells` -/

@[expose] public section

/-- Scan all `B.cells` and `B.refs` in `B.words` against `outM` and `inTop` to compute
`outCellV`, `outCellE`, `survKs`, `isInt`, `bdryIdx`, and `[nSurv, nBdry]`. -/
wram_def l107ScanSurvCells (scanOneP : ℕ)
    (sphP, outMP, inTopP, outCellVP, outCellEP, survKsP, isIntP, bdryIdxP, res2P) {
  p1 := mem[sphP + 2]
  nc := mem[sphP + (p1 + 2)]
  mem[res2P] := 0
  mem[res2P + 1] := 0
  for k in 0 .. nc {
    tmp := scanOneP(sphP, nc, k, outMP, inTopP, outCellVP, outCellEP, survKsP, isIntP, bdryIdxP, res2P)
    live := 0
  }
  nSurv := mem[res2P]
  return nSurv
}

def l107ScanSurvCellsCost (encLen : ℕ) : ℕ := 160 * encLen + 100

structure L107ScanSurvInput where
  G : Graph
  n : ℕ
  B : BandSphere G n
  m : ℕ
  hm : m ≤ 3 * n
  outM : List ℕ
  inTop : List ℕ

def l107ScanSurvCellsSpec (w : ℕ) : Spec L107ScanSurvInput where
  pre := fun s args =>
    let F := s.B.M.F
    let nc := s.B.cells.length
    ⨆ (pSph : ℕ) (pOutM : ℕ) (pInTop : ℕ)
      (pOutV : ℕ) (pOutE : ℕ) (pSurv : ℕ) (pIsInt : ℕ) (pBdry : ℕ) (pRes : ℕ),
      ⌜args = [pSph, pOutM, pInTop, pOutV, pOutE, pSurv, pIsInt, pBdry, pRes] ∧
        4 < 2 ^ w ∧
        s.outM.length = F ∧ (∀ z : Fin F, s.outM.getD z.1 0 = 1 ↔ s.B.outM s.m z) ∧
        (∀ z < F, s.outM.getD z 0 = 0 ∨ s.outM.getD z 0 = 1) ∧
        s.inTop.length = F ∧ (∀ z : Fin F, s.inTop.getD z.1 0 = 1 ↔ s.B.inTop z) ∧
        (∀ z < F, s.inTop.getD z 0 = 0 ∨ s.inTop.getD z 0 = 1) ∧
        pSph + s.B.words.length < 2 ^ w ∧ pOutM + F < 2 ^ w ∧ pInTop + F < 2 ^ w ∧
        pOutV + s.G.n < 2 ^ w ∧ pOutE + s.G.m < 2 ^ w ∧
        pSurv + nc < 2 ^ w ∧ pIsInt + nc < 2 ^ w ∧ pBdry + nc < 2 ^ w ∧ pRes + 2 < 2 ^ w⌝ *
      Assn.list pSph s.B.words * Assn.list pOutM s.outM * Assn.list pInTop s.inTop *
      Assn.free pOutV s.G.n * Assn.free pOutE s.G.m *
      Assn.free pSurv nc * Assn.free pIsInt nc * Assn.free pBdry nc * Assn.free pRes 2
  post := fun s args ret =>
    let nc := s.B.cells.length
    let survKs := (s.B.l107PeelSurvKs s.m).map Fin.val
    let isInt := List.ofFn fun j : Fin (s.B.l107PeelOrdCells s.m s.hm).length =>
      (s.B.l107PeelIsInt s.m s.hm j).toNat
    let bdryIdx := s.B.l107BdryIdxPref s.m nc
    let nBdry := (l107ChildBdryKs (s.B.l107PeelOrdCells s.m s.hm).length
      (s.B.l107PeelIsInt s.m s.hm)).length
    ⨆ (pSph : ℕ) (pOutM : ℕ) (pInTop : ℕ)
      (pOutV : ℕ) (pOutE : ℕ) (pSurv : ℕ) (pIsInt : ℕ) (pBdry : ℕ) (pRes : ℕ),
      ⌜args = [pSph, pOutM, pInTop, pOutV, pOutE, pSurv, pIsInt, pBdry, pRes] ∧
        ret = survKs.length⌝ *
      Assn.list pSph s.B.words * Assn.list pOutM s.outM * Assn.list pInTop s.inTop *
      Assn.list pOutV (s.B.l107OutCellVPref s.m nc) *
      Assn.list pOutE (s.B.l107OutCellEPref s.m nc) *
      Assn.list pSurv survKs * Assn.free (pSurv + survKs.length) (nc - survKs.length) *
      Assn.list pIsInt isInt * Assn.free (pIsInt + survKs.length) (nc - survKs.length) *
      Assn.list pBdry bdryIdx * Assn.free (pBdry + survKs.length) (nc - survKs.length) *
      Assn.list pRes [survKs.length, nBdry]

end

public theorem l107ScanSurvCells_meets {w : ℕ} {p : Program} {f scanOneP : ℕ}
    (hp : p.procs[f]? = some (l107ScanSurvCells scanOneP))
    (hOne : Meets w p scanOneP ((l107ScanOneSurvSpec w).withCost fun s _ =>
      l107ScanOneSurvCost s.B.cells[s.k].encode.length)) :
    Meets w p f ((l107ScanSurvCellsSpec w).withCost fun s _ =>
      l107ScanSurvCellsCost (s.B.cells.flatMap Cell.encode).length) := by
  sep_enter s with hw4 houtL houtIff houtB hinL hinIff hinB hpSph hpOutM hpInTop hpOutV hpOutE
    hpSurv hpIsInt hpBdry hpRes
  rcases s with ⟨G, n, B, m, hm, outM, inTop⟩
  dsimp only [l107ScanSurvCellsCost] at *
  let nc := B.cells.length
  have hplen := B.l107p_parts_length
  have hwlen_ge := l107p_words_len_ge B
  have h1add := (l107p_words_meta_bounds B).2
  have hp1_g := l107p_words_get_start B (i := 1) (by wr_omega)
  have hnc_g := l107p_words_get_nc B
  have hnc_le := B.l107p_cells_length_le_encode
  have hres_free : Assn.free pRes 2 = Assn.list pRes [0, 0] := rfl
  sep_apply hres_free
  sep_step; (try subst p1); rw [hp1_g]
  sep_step; (try subst nc_1); rw [hnc_g]
  sep_step; sep_step
  have hinitV : Assn.free pOutV G.n = Assn.list pOutV (B.l107OutCellVPref m 0) := by
    rw [B.l107OutCellVPref_zero]; rfl
  have hinitE : Assn.free pOutE G.m = Assn.list pOutE (B.l107OutCellEPref m 0) := by
    rw [B.l107OutCellEPref_zero]; rfl
  have hinitS : Assn.free pSurv nc =
      Assn.list pSurv ((B.l107SurvKsPref m 0).map Fin.val) *
        Assn.free (pSurv + (B.l107SurvKsPref m 0).length) (nc - (B.l107SurvKsPref m 0).length) := by
    simp [BandSphere.l107SurvKsPref]
  have hinitI : Assn.free pIsInt nc =
      Assn.list pIsInt (B.l107IsIntPref m 0) *
        Assn.free (pIsInt + (B.l107SurvKsPref m 0).length) (nc - (B.l107SurvKsPref m 0).length) := by
    simp [BandSphere.l107IsIntPref, BandSphere.l107SurvKsPref]
  have hinitB : Assn.free pBdry nc =
      Assn.list pBdry (B.l107BdryIdxPref m 0) *
        Assn.free (pBdry + (B.l107SurvKsPref m 0).length) (nc - (B.l107SurvKsPref m 0).length) := by
    simp [BandSphere.l107BdryIdxPref, BandSphere.l107SurvKsPref]
  sep_apply hinitV; sep_apply hinitE; sep_apply hinitS; sep_apply hinitI; sep_apply hinitB
  have hset0 : (([0, 0] : List ℕ).set 0 0).set 1 0 =
      [(B.l107SurvKsPref m 0).length, B.l107BdryCountPref m 0] := rfl
  rw [hset0]
  let remEnc : ℕ → ℕ := fun k => ((B.cells.drop k).flatMap Cell.encode).length
  have hrem0 : remEnc 0 = (B.cells.flatMap Cell.encode).length := rfl
  sep_for (fun k (st : ℕ × ℕ) =>
    ⟨[pSph, pOutM, pInTop, pOutV, pOutE, pSurv, pIsInt, pBdry, pRes,
      partStart B.parts 1, nc, k, st.1, st.2, 0],
     k ≤ nc,
     145 * remEnc k + 30,
     [Assn.list pSph B.words, Assn.list pOutM outM, Assn.list pInTop inTop,
      Assn.list pOutV (B.l107OutCellVPref m k), Assn.list pOutE (B.l107OutCellEPref m k),
      Assn.list pSurv ((B.l107SurvKsPref m k).map Fin.val),
      Assn.free (pSurv + (B.l107SurvKsPref m k).length) (nc - (B.l107SurvKsPref m k).length),
      Assn.list pIsInt (B.l107IsIntPref m k),
      Assn.free (pIsInt + (B.l107SurvKsPref m k).length) (nc - (B.l107SurvKsPref m k).length),
      Assn.list pBdry (B.l107BdryIdxPref m k),
      Assn.free (pBdry + (B.l107SurvKsPref m k).length) (nc - (B.l107SurvKsPref m k).length),
      Assn.list pRes [(B.l107SurvKsPref m k).length, B.l107BdryCountPref m k]]⟩) with st
  · have hk : k < nc := by wr_omega
    let ck : Fin nc := ⟨k, hk⟩
    have hrem_step : remEnc k = B.cells[ck].encode.length + remEnc (k + 1) := by
      dsimp only [remEnc]
      rw [List.drop_eq_getElem_cons hk, List.flatMap_cons, List.length_append]; rfl
    have hclen := cell_encode_length B.cells[ck]
    sep_step from (⟨G, n, B, m, hm, outM, inTop, ck⟩ : L107ScanOneInput)
    dsimp only [l107ScanOneSurvCost, l107MarkCellVECost]
    sep_step
  · rw [B.l107SurvKsPref_full m, B.l107IsIntPref_full m hm, B.l107BdryCountPref_full m hm]
    sep_step; (try subst nSurv)
    have hmap_len : ((B.l107PeelSurvKs m).map Fin.val).length = (B.l107PeelSurvKs m).length :=
      List.length_map _
    rw [← hmap_len]
    sep_step

end MinorDecomp
