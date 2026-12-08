module

public import MinorDecomp.Wall.L131CylMasksSpec
import MinorDecomp.Wall.L131CylMasksStep
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Verification of the Cycle-Mask Driver of Lemma 13.1 (`l131CylMasks_meets`)

Combines the single-cycle iteration theorem `l131CylMasks_ring_step` (`L131CylMasksStep`) with the
buffer layout, `l131RingStarts` call, `TracedMapDesc` header construction, and final header zeroing
to prove `l131CylMasks_meets : Meets w p f (l131CylMasksSpec w)`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

set_option maxHeartbeats 400000 in
/-- `l131CylMasks` meets `l131CylMasksSpec` in time
`1000 * (σ + 1) * (F' + m + |encodeCycles| + 1)`. -/
public theorem l131CylMasks_meets {w : ℕ} {p : Program}
    {f ringStartsP traceP markP scanP rowP : ℕ}
    (hp : p.procs[f]? = some (l131CylMasks ringStartsP traceP markP scanP rowP))
    (hRS : Meets w p ringStartsP
      ((l131RingStartsSpec w).withCost fun Cs _ => l131RingStartsCost (encodeCycles Cs).length))
    (hTrace : Meets w p traceP
      ((traceGndFromDescSpec w).withCost fun s _ => traceGndFromDescCost s.cV.length))
    (hMark : Meets w p markP
      ((markCycleFlagsSpec w).withCost fun x _ => markCycleFlagsCost x.2.length))
    (hScan : Meets w p scanP
      ((traceSideScanSpec w).withCost fun x _ => traceSideScanCost x.1))
    (hRow : Meets w p rowP
      ((l131MaskRowSpec w).withCost fun x _ => l131MaskRowCost x.S.graph.m)) :
    Meets w p f (l131CylMasksSpec w) := by
  sep_enter x with hpTab hpT0 hpT1 hpT2 hpLab hpPO hpFace hpBase hpEC hpIsN hpC hpOut hbuf
  wr_set M' := l131PinMap x.R
  wr_set nC := x.R.cells.length
  wr_set m := x.S.graph.m
  wr_set fP := fun k => (x.R.cells.getD k emptyCell).ports
  wr_set Cs := List.ofFn x.C
  wr_set encLen := (encodeCycles Cs).length
  wr_set t0 := mapT0Table M'.toMap
  wr_set t1 := mapT1Table M'.toMap
  wr_set t2 := mapT2Table M'.toMap
  wr_set labTbl := nodeMapLabTable M'
  wr_set poTbl := offsets nC fP
  wr_set faceTbl := x.R.cells.map Cell.face
  wr_set baseTbl := (List.range nC).map (l131PinBase x.R)
  wr_set ecTbl := edgeToCellPrefix x.R.cells m nC
  wr_set isNTbl := l131IsNodeTable x.R.map x.S.graph.n
  let tabDesc : List ℕ := [x.pT0, x.pT1, x.pT2, x.pLab, x.pLabC, M'.F,
    x.pPO, x.pPD, x.pFace, x.pBase, x.pEC, x.pIsN]
  wr_set sFlag := (x.R.cells[x.R.center]'x.hCyl.1).face
  wr_set space := l131CylMasksSpace x.σ encLen M'.F
  have hCs_len : Cs.length = x.σ := List.length_ofFn
  have hEnc_ge : 2 * x.σ + 1 ≤ encLen := by
    have h := encodeCycles_length_ge Cs; rwa [hCs_len] at h
  have hCenter_lt : x.R.center < nC := x.hCyl.1
  have hs_lt : sFlag < M'.F := l131CenterFace_lt_F x.hR x.hCyl
  have hFace_len : faceTbl.length = nC := by simp [faceTbl, nC]
  have hBase_len : baseTbl.length = nC := by simp [baseTbl, nC]
  have hPO_len : poTbl.length = nC + 1 := by simp [poTbl, offsets]
  have hEC_len : ecTbl.length = m := edgeToCellPrefix_length x.R.cells m nC
  have hIsN_len : isNTbl.length = x.S.graph.n := l131IsNodeTable_length x.R.map x.S.graph.n
  have hT0_len : t0.length = M'.F := mapT0Table_length M'.toMap
  have hT1_len : t1.length = M'.F := mapT1Table_length M'.toMap
  have hT2_len : t2.length = M'.F := mapT2Table_length M'.toMap
  have hs_get : faceTbl[x.R.center]'(by rw [hFace_len]; exact hCenter_lt) = sFlag := by
    simp [faceTbl, sFlag]
  have hSpace_def : space = x.σ + 6 + 2 * encLen + 3 * M'.F := rfl
  sep_apply cm_buf_split x.buf x.σ encLen M'.F x.rem
  sep_step; subst pT0
  sep_step; subst pT1
  sep_step; subst pT2
  sep_step; subst pLab
  sep_step; subst fN
  sep_step; subst pPO
  sep_step; subst pFace
  sep_step; subst pBase
  sep_step; subst pEC
  sep_step; subst pIsN
  sep_step; rw [hs_get] at hs; subst s
  have hRS_pre : x.σ = Cs.length := hCs_len.symm
  sep_step from Cs
  subst encLen_1
  wr_set pTD := x.buf + x.σ
  wr_set pPos := pTD + 6
  wr_set pTrOut := pPos + encLen
  wr_set pOnC := pTrOut + encLen
  wr_set pScan := pOnC + M'.F
  wr_set td := cmTracedDesc x
  have hfree6 : Assn.free pTD 6 =
      (pTD + 0 ↦ 0) * (pTD + 1 ↦ 0) * (pTD + 2 ↦ 0) *
      (pTD + 3 ↦ 0) * (pTD + 4 ↦ 0) * (pTD + 5 ↦ 0) := by
    simp only [Assn.free, List.replicate, Assn.list_cons, Assn.list_nil, mul_one,
      Nat.add_zero, Nat.add_assoc]
    ac_rfl
  sep_step; subst pTD_1
  sep_apply hfree6
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have htd_list :
      (pTD + 0 ↦ x.pIsN) * (pTD + 1 ↦ x.pEC) * (pTD + 2 ↦ x.pPO) *
      (pTD + 3 ↦ x.pFace) * (pTD + 4 ↦ x.pBase) * (pTD + 5 ↦ x.pLab) =
      Assn.list pTD td.words := by
    simp only [td, cmTracedDesc, TracedMapDesc.words, Assn.list_cons, Assn.list_nil, mul_one,
      Nat.add_zero, Nat.add_assoc]
    ac_rfl
  sep_apply htd_list
  sep_step; subst pPos_1
  sep_step; subst pTrOut_1
  sep_step; subst pOnC_1
  sep_step; subst pScan_1
  sep_step; subst nZero
  sep_step; subst nHdr
  wr_set starts := (List.range Cs.length).map (l131RingStart Cs)
  have hstarts_len : starts.length = x.σ := by simp [starts, hCs_len]
  wr_set stepC := cmStepCost x
  have hOut_init : Assn.free x.pOut (x.σ * m) =
      Assn.list x.pOut (List.flatten (([] : List (List ℕ)).map fun sd => l131MaskRow x.R m sd)) *
      Assn.free (x.pOut + 0 * m) ((x.σ - 0) * m) := by
    simp
  sep_apply hOut_init
  sep_for (fun i (g : List (List ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[x.pTab, x.pC, x.σ, m, x.R.center, x.pOut, x.buf,
      x.pT0, x.pT1, x.pT2, x.pLab, M'.F, x.pPO, x.pFace, x.pBase, x.pEC, x.pIsN,
      sFlag, encLen, pTD, pPos, pTrOut, pOnC, pScan, 3 * M'.F, x.σ + 6,
      i, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2.1, g.2.2.2.2.2.1, g.2.2.2.2.2.2.1,
      g.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2],
     cmLoopInvP x i g.1,
     (x.σ - i) * stepC + 15 * (x.σ + 6) + 40,
     [Assn.list x.pTab tabDesc,
      Assn.list x.pT0 t0, Assn.list x.pT1 t1, Assn.list x.pT2 t2,
      Assn.list x.pLab labTbl, Assn.list x.pPO poTbl, Assn.list x.pFace faceTbl,
      Assn.list x.pBase baseTbl, Assn.list x.pEC ecTbl, Assn.list x.pIsN isNTbl,
      Assn.list x.pC (encodeCycles Cs), Assn.list x.buf starts, Assn.list pTD td.words,
      Assn.free pPos encLen, Assn.free pTrOut encLen,
      Assn.free pOnC M'.F, Assn.free pScan (2 * M'.F),
      Assn.list x.pOut (List.flatten (g.1.map fun sd => l131MaskRow x.R m sd)),
      Assn.free (x.pOut + i * m) ((x.σ - i) * m),
      Assn.free (x.buf + space) x.rem]⟩) with ⟨sides, st_t, len_t, pCV_t, pCE_t, trLen_t, tmp_t, rowOut_t, j_t⟩
  · refine ((l131CylMasks_ring_step (names := cmRegNames) x hTrace hMark hScan hRow
      hpTab hpT0 hpT2 hpLab hpPO hpFace hpBase hpEC hpIsN hpC hpOut hbuf
      i hhi sides hinv st_t len_t pCV_t pCE_t trLen_t tmp_t rowOut_t j_t).mono_post fun o ρ => ?_).post_gc
    cases o with
    | normal =>
      simp only [outcomePost, eq_self, Assn.pure_true, one_mul]
      exact Assn.mul_le_mul_of_le (iSup_mono fun b' => le_of_eq rfl) le_rfl
    | returned v =>
      rw [show (Outcome.returned v = Outcome.normal) = False from
        propext ⟨fun h => Outcome.noConfusion h, False.elim⟩, Assn.pure_false_mul]
      intro _ _ ⟨_, _, _, _, _, _, _, hbot, _⟩
      exact hbot.elim
  · obtain ⟨_, hsides_len, hsides_ok⟩ := hinv
    have hzero_tail : Assn.free (x.pOut + x.σ * m) ((x.σ - x.σ) * m) = 1 := by
      simp [Assn.free]
    sep_apply hzero_tail
    have htdw_len : td.words.length = 6 := rfl
    sep_apply cm_hdr_merge x.buf x.σ starts td.words hstarts_len
    wr_set hdr := starts ++ td.words
    have hhdr_len : hdr.length = x.σ + 6 := by simp [hdr, hstarts_len, htdw_len]
    have hpack_end := cmPack_eq (
      Assn.list x.pTab tabDesc *
      Assn.list x.pT0 t0 * Assn.list x.pT1 t1 * Assn.list x.pT2 t2 *
      Assn.list x.pLab labTbl * Assn.list x.pPO poTbl * Assn.list x.pFace faceTbl *
      Assn.list x.pBase baseTbl * Assn.list x.pEC ecTbl * Assn.list x.pIsN isNTbl *
      Assn.list x.pC (encodeCycles Cs) *
      Assn.free pPos encLen * Assn.free pTrOut encLen *
      Assn.free pOnC M'.F * Assn.free pScan (2 * M'.F) *
      Assn.list x.pOut (List.flatten (sides.map fun sd => l131MaskRow x.R m sd)) *
      Assn.free (x.buf + space) x.rem)
    sep_apply hpack_end
    have hhdr_init : Assn.list x.buf hdr = Assn.list x.buf (List.replicate 0 0 ++ hdr.drop 0) := by simp
    sep_apply hhdr_init
    sep_for (fun j =>
      ⟨[x.pTab, x.pC, x.σ, m, x.R.center, x.pOut, x.buf,
        x.pT0, x.pT1, x.pT2, x.pLab, M'.F, x.pPO, x.pFace, x.pBase, x.pEC, x.pIsN,
        sFlag, encLen, pTD, pPos, pTrOut, pOnC, pScan, 3 * M'.F, x.σ + 6,
        x.σ, st_t, len_t, pCV_t, pCE_t, trLen_t, tmp_t, rowOut_t, j],
       j ≤ x.σ + 6,
       6 * (x.σ + 6 - j) + 12,
       [cmPack _, Assn.list x.buf (List.replicate j 0 ++ hdr.drop j)]⟩)
    · have hj : j < x.σ + 6 := by wr_omega
      have h1 := cm_zero_list_step (l := hdr) (j := j) (by wr_omega)
      have hl1 : (List.replicate j 0 ++ hdr.drop j).length = x.σ + 6 := by simp [hhdr_len]; wr_omega
      sep_step
    · have hhdr_done : List.replicate (x.σ + 6) 0 ++ hdr.drop (x.σ + 6) =
          List.replicate (x.σ + 6) 0 := by simp [hhdr_len]
      rw [hhdr_done]
      sep_apply hpack_end.symm
      have hm1 : Assn.list x.buf (List.replicate (x.σ + 6) 0) * Assn.free pPos encLen =
          Assn.free x.buf (x.σ + 6 + encLen) := by
        have hp : pPos = x.buf + (x.σ + 6) := by wr_omega
        change Assn.free x.buf (x.σ + 6) * Assn.free pPos encLen = _
        rw [hp, ← cm_free_split]
      have hm2 : Assn.free x.buf (x.σ + 6 + encLen) * Assn.free pTrOut encLen =
          Assn.free x.buf (x.σ + 6 + encLen + encLen) := by
        have hp : pTrOut = x.buf + (x.σ + 6 + encLen) := by wr_omega
        rw [hp, ← cm_free_split]
      have hm3 : Assn.free x.buf (x.σ + 6 + encLen + encLen) * Assn.free pOnC M'.F =
          Assn.free x.buf (x.σ + 6 + encLen + encLen + M'.F) := by
        have hp : pOnC = x.buf + (x.σ + 6 + encLen + encLen) := by wr_omega
        rw [hp, ← cm_free_split]
      have hm4 : Assn.free x.buf (x.σ + 6 + encLen + encLen + M'.F) * Assn.free pScan (2 * M'.F) =
          Assn.free x.buf space := by
        have hp : pScan = x.buf + (x.σ + 6 + encLen + encLen + M'.F) := by wr_omega
        rw [hp, ← cm_free_split]
        congr 1; wr_omega
      have hm5 : Assn.free x.buf space * Assn.free (x.buf + space) x.rem =
          Assn.free x.buf (space + x.rem) := (cm_free_split x.buf space x.rem).symm
      sep_apply hm1
      sep_apply hm2
      sep_apply hm3
      sep_apply hm4
      sep_apply hm5
      wr_set sideFn : Fin x.σ → List ℕ := fun k => sides[k.1]'(by wr_omega)
      have hofFn : (List.ofFn fun k : Fin x.σ => l131MaskRow x.R m (sideFn k)) =
          sides.map (fun sd => l131MaskRow x.R m sd) := by
        rw [← cm_ofFn_getElem sides hsides_len, List.map_ofFn]; rfl
      have hside_all : ∀ k : Fin x.σ, ∃ Γ : List (Fin M'.F),
          Γ.map Fin.val = l131RingTraceList x.S x.R (x.C k) ∧
          IsFaceSideArray M'.F t0 t1 t2 (cycleMarkArray M'.toMap Γ) sFlag (sideFn k) := by
        intro k
        obtain ⟨_, Γ, hΓ, hs⟩ := hsides_ok k.1 k.2
        refine ⟨Γ, hΓ, ?_⟩
        rwa [List.getD_eq_getElem _ _ (by wr_omega : k.1 < sides.length)] at hs
      rw [← hofFn]
      sep_step
  · have h1 := cm_entry_budget (F' := M'.F) (m := m) hEnc_ge
    have h1z : (((x.σ * (550 * (M'.F + m + encLen + 1)) + 25 * (x.σ + 6) +
        20 * (encLen + 1) + 250 : ℕ) : ℤ)) ≤
        (((1000 * (x.σ + 1) * (M'.F + m + encLen + 1) : ℕ) : ℤ)) := Nat.cast_le.mpr h1
    dsimp only [l131CylMasksCost, l131RingStartsCost, stepC, cmStepCost, M', m, encLen, Cs] at h1z ⊢
    simp only [Nat.sub_zero, Nat.cast_zero, sub_zero]
    push_cast at h1z ⊢
    wr_omega
  · exact ⟨Nat.zero_le _, rfl, fun k hk => (Nat.not_lt_zero k hk).elim⟩

end MinorDecomp.Wall
