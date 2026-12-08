module

public import MinorDecomp.Folio.GenericFolioMatchedHdr
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 2b of `[KPS, Lemma 8.1]`: single-step matched-branch assembly (`gfAssembleMatchedStep`)

This file verifies `gfAssembleMatchedStep` as a 2-call wrapper over `gfAssembleMatchedHdr` and
`gfAssembleMatchedCopy` (`MinorDecomp.Folio.GenericFolioMatchedHdr`).
-/

namespace MinorDecomp

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

/-- Single-iteration helper for `gfAssembleMatched`: calls `gfAssembleMatchedHdr` and
`gfAssembleMatchedCopy` to process matched path `r` at offset `fOff` in `winFlow`. -/
wram_def gfAssembleMatchedStep (hdrP copyP : ℕ)
    (r, fOff, brId, vOff, vBuf, teOff, teBuf, winFlow,
     matched, slotToT, namesA, cVOff, cVBuf, cTOff, cTBuf, outMeta) {
  t := hdrP(r, fOff, brId, winFlow, matched, slotToT, namesA, cVOff, cTOff, outMeta)
  fOff := copyP(fOff, t, vOff, vBuf, teOff, teBuf, winFlow, cVBuf, cTBuf, outMeta)
  return fOff
}

/-- Input bundle for `gfAssembleMatchedStepSpec`. -/
structure AssmStepInput where
  G : Graph
  M : MinorModel
  h : ℕ
  X : Finset ℕ
  W : List ℕ
  ps : List Path
  vL : ℕ → List ℕ
  teL : ℕ → List ℕ
  vTail : List ℕ
  teTail : List ℕ
  names0 : List ℕ
  cVOff0 : List ℕ
  cVBuf0 : List ℕ
  cTOff0 : List ℕ
  cTBuf0 : List ℕ
  r : ℕ
  matchedArr : List ℕ
  slotArr : List ℕ
  namesArr : List ℕ
  cVOffArr : List ℕ
  cVBufArr : List ℕ
  cTOffArr : List ℕ
  cTBufArr : List ℕ
  fOff : ℕ
  cvPos : ℕ
  ctPos : ℕ

/-- Vertex-copy step length for iteration `r` of `gfAssembleMatched`. -/
def assmStepLen (inp : AssmStepInput) : ℕ :=
  let Pr := inp.ps.getD inp.r ⟨[], []⟩
  let tr := (brIdArray inp.M inp.W inp.W.length inp.G.n).getD Pr.last 0
  (Pr.verts.length - 1) + (inp.vL tr).length

/-- Specification of `gfAssembleMatchedStep`. -/
def gfAssembleMatchedStepSpec (w : ℕ) : Spec AssmStepInput where
  pre := fun inp args =>
    let winOut := 0 :: inp.ps.length :: inp.ps.flatMap Path.encode
    ⨆ (brIdA : ℕ) (vOffA : ℕ) (vBufA : ℕ) (teOffA : ℕ) (teBufA : ℕ) (winFlow : ℕ)
      (matchedA : ℕ) (slotA : ℕ) (namesA : ℕ)
      (cVOffA : ℕ) (cVBufA : ℕ) (cTOffA : ℕ) (cTBufA : ℕ) (outMeta : ℕ),
    ⌜args = [inp.r, inp.fOff, brIdA, vOffA, vBufA, teOffA, teBufA, winFlow,
             matchedA, slotA, namesA, cVOffA, cVBufA, cTOffA, cTBufA, outMeta] ∧
      inp.G.IsValid ∧ inp.M.IsModel (completeGraph inp.h) inp.G ∧ inp.W.Nodup ∧
      (∀ bi ∈ inp.W, bi < inp.h) ∧
      (∀ bi ∈ inp.W, Disjoint (inp.M.branch.getD bi []).toFinset inp.X) ∧
      Flow.IsDisjointABPaths (contractOnBranches inp.G inp.M inp.W) (Finset.range inp.G.n : Set ℕ)
        (inp.X : Set ℕ) (branchRepSet inp.M inp.W : Set ℕ) inp.ps ∧
      (∀ t < inp.W.length, (inp.vL t).Nodup ∧
        (inp.vL t).toFinset = (inp.M.branch.getD (inp.W.getD t 0) []).toFinset ∧
        IsBranchTree inp.G (inp.M.branch.getD (inp.W.getD t 0) []).toFinset (inp.teL t)) ∧
      inp.ps.length ≤ inp.W.length ∧ inp.r < inp.ps.length ∧
      inp.names0.length = inp.ps.length ∧
      inp.cVOff0.length = inp.W.length + 1 ∧ inp.cVBuf0.length = inp.G.n ∧
      inp.cTOff0.length = inp.W.length + 1 ∧ inp.cTBuf0.length = inp.G.n ∧
      assmMatchInv inp.G inp.M inp.W inp.ps inp.vL inp.teL
        inp.names0 inp.cVOff0 inp.cVBuf0 inp.cTOff0 inp.cTBuf0 inp.r
        inp.matchedArr inp.slotArr inp.namesArr inp.cVOffArr inp.cVBufArr inp.cTOffArr inp.cTBufArr
        inp.fOff inp.cvPos inp.ctPos ∧
      winOut.length < 2 ^ w ∧ inp.G.n < 2 ^ w ∧ inp.W.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list brIdA (brIdArray inp.M inp.W inp.W.length inp.G.n) *
      Assn.list vOffA (offsets inp.W.length inp.vL) *
      Assn.list vBufA (targets inp.W.length inp.vL ++ inp.vTail) *
      Assn.list teOffA (offsets inp.W.length inp.teL) *
      Assn.list teBufA (targets inp.W.length inp.teL ++ inp.teTail) *
      Assn.list winFlow winOut *
      Assn.list matchedA inp.matchedArr *
      Assn.list slotA inp.slotArr *
      Assn.list namesA inp.namesArr *
      Assn.list cVOffA inp.cVOffArr *
      Assn.list cVBufA inp.cVBufArr *
      Assn.list cTOffA inp.cTOffArr *
      Assn.list cTBufA inp.cTBufArr *
      Assn.list outMeta [inp.cvPos, inp.ctPos]
  post := fun inp args ret =>
    let winOut := 0 :: inp.ps.length :: inp.ps.flatMap Path.encode
    ⨆ (brIdA : ℕ) (vOffA : ℕ) (vBufA : ℕ) (teOffA : ℕ) (teBufA : ℕ) (winFlow : ℕ)
      (matchedA : ℕ) (slotA : ℕ) (namesA : ℕ)
      (cVOffA : ℕ) (cVBufA : ℕ) (cTOffA : ℕ) (cTBufA : ℕ) (outMeta : ℕ)
      (matched' : List ℕ) (slot' : List ℕ) (names' : List ℕ)
      (cVOff' : List ℕ) (cVBuf' : List ℕ) (cTOff' : List ℕ) (cTBuf' : List ℕ)
      (ctPos' : ℕ),
    ⌜args = [inp.r, inp.fOff, brIdA, vOffA, vBufA, teOffA, teBufA, winFlow,
             matchedA, slotA, namesA, cVOffA, cVBufA, cTOffA, cTBufA, outMeta] ∧
      ret = pathEncOff inp.ps (inp.r + 1) ∧
      inp.cvPos + assmStepLen inp ≤ inp.G.n ∧
      assmMatchInv inp.G inp.M inp.W inp.ps inp.vL inp.teL
        inp.names0 inp.cVOff0 inp.cVBuf0 inp.cTOff0 inp.cTBuf0 (inp.r + 1)
        matched' slot' names' cVOff' cVBuf' cTOff' cTBuf'
        ret (inp.cvPos + assmStepLen inp) ctPos'⌝ *
      Assn.list brIdA (brIdArray inp.M inp.W inp.W.length inp.G.n) *
      Assn.list vOffA (offsets inp.W.length inp.vL) *
      Assn.list vBufA (targets inp.W.length inp.vL ++ inp.vTail) *
      Assn.list teOffA (offsets inp.W.length inp.teL) *
      Assn.list teBufA (targets inp.W.length inp.teL ++ inp.teTail) *
      Assn.list winFlow winOut *
      Assn.list matchedA matched' *
      Assn.list slotA slot' *
      Assn.list namesA names' *
      Assn.list cVOffA cVOff' *
      Assn.list cVBufA cVBuf' *
      Assn.list cTOffA cTOff' *
      Assn.list cTBufA cTBuf' *
      Assn.list outMeta [inp.cvPos + assmStepLen inp, ctPos']

private lemma assmStep_bounds {G : Graph} {M : MinorModel} {h : ℕ} {X : Finset ℕ} {W : List ℕ}
    {ps : List Path} {vL teL : ℕ → List ℕ} {slotArr : List ℕ} {cVLs : List (List ℕ)}
    {r tr cvPos ctPos : ℕ}
    (hG : G.IsValid) (hMod : M.IsModel (completeGraph h) G) (hWnd : W.Nodup)
    (hWlt : ∀ bi ∈ W, bi < h)
    (hWdisjX : ∀ bi ∈ W, Disjoint (M.branch.getD bi []).toFinset X)
    (hps : Flow.IsDisjointABPaths (contractOnBranches G M W) (Finset.range G.n : Set ℕ)
      (X : Set ℕ) (branchRepSet M W : Set ℕ) ps)
    (hvL_spec : ∀ t < W.length, (vL t).Nodup ∧
      (vL t).toFinset = (M.branch.getD (W.getD t 0) []).toFinset ∧
      IsBranchTree G (M.branch.getD (W.getD t 0) []).toFinset (teL t))
    (hk_le : ps.length ≤ W.length)
    (hhi : r < ps.length) (htr_lt : tr < W.length)
    (htr_last : (ps[r]'hhi).last = (M.branch.getD (W.getD tr 0) []).headD 0)
    (hslot_len : slotArr.length = W.length) (hcVLs_len : cVLs.length = r)
    (hcvPos_eq : cvPos = cVLs.flatten.length) (hct_le : ctPos ≤ cvPos)
    (hPr_le_eq : (ps[r]'hhi).edges.length + 1 = (ps[r]'hhi).verts.length)
    (hdone : ∀ i < r, slotArr.getD i 0 < W.length ∧
      (ps.getD i ⟨[], []⟩).last = (M.branch.getD (W.getD (slotArr.getD i 0) 0) []).headD 0 ∧
      cVLs.getD i [] = (ps.getD i ⟨[], []⟩).verts.dropLast ++ vL (slotArr.getD i 0)) :
    cvPos + ((ps[r]'hhi).verts.length - 1) + (vL tr).length ≤ G.n ∧
    ctPos + (ps[r]'hhi).edges.length + (teL tr).length ≤
      cvPos + ((ps[r]'hhi).verts.length - 1) + (vL tr).length := by
  have hslot_next_spec : ∀ i < r + 1, (slotArr.set r tr).getD i 0 < W.length ∧
      (ps.getD i ⟨[], []⟩).last = (M.branch.getD (W.getD ((slotArr.set r tr).getD i 0) 0) []).headD 0 := by
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · rw [List.getD_eq_getElem _ _ (by simp [hslot_len]; wr_omega), List.getElem_set_ne (by wr_omega),
        ← List.getD_eq_getElem _ 0 (by wr_omega)]
      exact ⟨(hdone i hlt).1, (hdone i hlt).2.1⟩
    · rw [List.getD_eq_getElem _ _ (by simp [hslot_len]; wr_omega), List.getElem_set_self,
        List.getD_eq_getElem ps _ hhi]
      exact ⟨htr_lt, htr_last⟩
  have htot := matched_total_verts_le hG hMod hWnd hWlt hWdisjX hps
    (fun t ht => ⟨(hvL_spec t ht).1, (hvL_spec t ht).2.1⟩) (show r + 1 ≤ ps.length by wr_omega) hslot_next_spec
  have hsum_eq_cv :
      ((List.range (r + 1)).map fun i => ((ps.getD i ⟨[], []⟩).verts.dropLast ++ vL ((slotArr.set r tr).getD i 0)).length).sum =
        cvPos + ((ps[r]'hhi).verts.length - 1) + (vL tr).length := by
    have hpre : ((List.range r).map fun i =>
        ((ps.getD i ⟨[], []⟩).verts.dropLast ++ vL ((slotArr.set r tr).getD i 0)).length).sum =
        cVLs.flatten.length := by
      have h1 : ∀ m ≤ r, ((List.range m).map fun i =>
          ((ps.getD i ⟨[], []⟩).verts.dropLast ++ vL ((slotArr.set r tr).getD i 0)).length).sum =
          (cVLs.take m).flatten.length := by
        intro m; induction m with
        | zero => intro _; simp
        | succ m ihm =>
          intro hm
          rw [List.range_succ, List.map_append, List.sum_append, ihm (by wr_omega),
            List.take_succ_eq_append_getElem (by wr_omega), List.flatten_append, List.flatten_singleton,
            List.length_append]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          have hset_m : (slotArr.set r tr).getD m 0 = slotArr.getD m 0 := by
            rw [List.getD_eq_getElem _ _ (by simp [hslot_len]; wr_omega), List.getElem_set_ne (by wr_omega),
              ← List.getD_eq_getElem _ 0 (by wr_omega)]
          rw [hset_m, ← List.getD_eq_getElem cVLs [] (by wr_omega), (hdone m (by wr_omega)).2.2]
      have h2 := h1 r (le_refl r)
      rw [List.take_of_length_le (by wr_omega)] at h2; exact h2
    rw [List.range_succ, List.map_append, List.sum_append, hpre]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [List.getD_eq_getElem (slotArr.set r tr) 0 (by simp only [List.length_set, hslot_len]; wr_omega),
      List.getElem_set_self, List.getD_eq_getElem ps _ hhi, List.length_append, List.length_dropLast,
      hcvPos_eq, Nat.add_assoc]
  have hte_len_le : (teL tr).length < (vL tr).length := by
    have htree := (hvL_spec tr htr_lt).2.2
    have hnd := (hvL_spec tr htr_lt).1
    have hcard := htree.2.2.2.1
    rw [← (hvL_spec tr htr_lt).2.1, List.toFinset_card_of_nodup hnd] at hcard; wr_omega
  exact ⟨by have := htot.1; wr_omega, by wr_omega⟩

set_option maxHeartbeats 800000 in
theorem gfAssembleMatchedStep_meets {w : ℕ} {p : Program} {f hdrP copyP : ℕ}
    (hp : p.procs[f]? = some (gfAssembleMatchedStep hdrP copyP))
    (hhdr : Meets w p hdrP ((gfAssembleMatchedHdrSpec w).withCost fun _ _ => 75))
    (hcopy : Meets w p copyP ((gfAssembleMatchedCopySpec w).withCost fun inp _ =>
      21 * ((inp.lv - 1) + (inp.vOffL.getD (inp.tr + 1) 0 - inp.vOffL.getD inp.tr 0)) +
      21 * (inp.le + (inp.teOffL.getD (inp.tr + 1) 0 - inp.teOffL.getD inp.tr 0)) + 240)) :
    Meets w p f ((gfAssembleMatchedStepSpec w).withCost fun inp _ =>
      110 * assmStepLen inp + 350) := by
  sep_enter ⟨G, M, h, X, W, ps, vL, teL, vTail, teTail,
    names0, cVOff0, cVBuf0, cTOff0, cTBuf0, r,
    matchedArr, slotArr, namesArr, cVOffArr, cVBufArr, cTOffArr, cTBufArr, fOff, cvPos, ctPos⟩
    with hG hMod hWnd hWlt hWdisjX hps hvL_spec hk_le hhi
    hnames0 hcVOff0 hcVBuf0 hcTOff0 hcTBuf0 hinv hwin_w hn_w hW_w hw1
  wr_set inp : AssmStepInput := ⟨G, M, h, X, W, ps, vL, teL, vTail, teTail,
    names0, cVOff0, cVBuf0, cTOff0, cTBuf0, r,
    matchedArr, slotArr, namesArr, cVOffArr, cVBufArr, cTOffArr, cTBufArr, fOff, cvPos, ctPos⟩
  wr_set winOut := 0 :: ps.length :: ps.flatMap Path.encode
  sep_words
  have hWdisj_idx : ∀ i < W.length, ∀ j < W.length, i ≠ j →
      Disjoint (M.branch.getD (W.getD i 0) []).toFinset (M.branch.getD (W.getD j 0) []).toFinset := by
    intro i hi j hj hne
    rw [List.getD_eq_getElem W 0 hi, List.getD_eq_getElem W 0 hj, Finset.disjoint_left]
    intro v h1 h2
    have hWne : W[i]'hi ≠ W[j]'hj := fun heq => hne ((List.Nodup.getElem_inj_iff hWnd).mp heq)
    exact Set.disjoint_left.mp (hMod.2.2.2.2.1 _ (hWlt _ (List.getElem_mem hi))
      _ (hWlt _ (List.getElem_mem hj)) hWne) (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)
  have hbrId_len : (brIdArray M W W.length G.n).length = G.n := length_brIdArray M W W.length G.n
  have hbrId_iff : ∀ t < W.length, ∀ v < G.n,
      (brIdArray M W W.length G.n).getD v 0 = t ↔ v ∈ (M.branch.getD (W.getD t 0) []).toFinset :=
    fun t ht v hv => brIdArray_getD_iff rfl hWdisj_idx ht hv
  have hvOff_len := length_offsets W.length vL
  have hteOff_len := length_offsets W.length teL
  have hvBuf_len := length_targets W.length vL
  have hteBuf_len := length_targets W.length teL
  rcases hinv with ⟨cVLs, cTLs, _, hmatched_len, hslot_len, hnames_len, hcVLs_len, hcTLs_len,
    hfOff_eq, hcvPos_eq, hctPos_eq, hnames_eq, hcVOff_eq, hcVBuf_eq, hcTOff_eq, hcTBuf_eq,
    hcv_le, hct_le, hdone, hslot_nd, hmatched_1, hmatched_0⟩
  wr_set Pr := ps[r]'hhi
  have hPr : Flow.IsABPath (contractOnBranches G M W) (Finset.range G.n : Set ℕ)
      (X : Set ℕ) (branchRepSet M W : Set ℕ) Pr := hps.1 Pr (List.getElem_mem hhi)
  have hPr_ne : Pr.verts ≠ [] := hPr.1.1
  have hPr_lv_pos : 1 ≤ Pr.verts.length := List.length_pos_of_ne_nil hPr_ne
  have hPr_le_eq : Pr.edges.length + 1 = Pr.verts.length := hPr.1.2.2.1
  obtain ⟨tr, htr_lt, htr_last, hlast_lt, hlast_inB⟩ := exists_unique_target_idx hMod hWnd hWlt hPr
  have hbrId_last_getD : (brIdArray M W W.length G.n).getD Pr.last 0 = tr :=
    (hbrId_iff tr htr_lt Pr.last hlast_lt).mpr hlast_inB
  have hstepLen_eq : assmStepLen inp = (Pr.verts.length - 1) + (vL tr).length := by
    unfold assmStepLen
    change ((ps.getD r ⟨[], []⟩).verts.length - 1) + (vL ((brIdArray M W W.length G.n).getD (ps.getD r ⟨[], []⟩).last 0)).length = _
    rw [List.getD_eq_getElem ps _ hhi, hbrId_last_getD]
  have hfOff_succ : pathEncOff ps (r + 1) = pathEncOff ps r + Pr.verts.length + 1 + Pr.edges.length + 1 :=
    pathEncOff_succ hhi
  have hfOff_next_le : pathEncOff ps (r + 1) ≤ winOut.length := winOut_off_le (by wr_omega)
  have hlv_idx : fOff < winOut.length := by rw [hfOff_eq]; wr_omega
  have hlv_g : winOut.getD fOff 0 = Pr.verts.length := by
    rw [List.getD_eq_getElem _ 0 hlv_idx]; simp only [hfOff_eq]
    exact winOut_getElem_lv hhi (by rw [← hfOff_eq]; exact hlv_idx)
  have hfirst_idx : fOff + 1 < winOut.length := by rw [hfOff_eq]; wr_omega
  have hle_idx : fOff + 1 + Pr.verts.length < winOut.length := by rw [hfOff_eq]; wr_omega
  have hle_g : winOut.getD (fOff + 1 + Pr.verts.length) 0 = Pr.edges.length := by
    rw [List.getD_eq_getElem _ 0 hle_idx]; simp only [hfOff_eq]
    exact winOut_getElem_le hhi (by rw [← hfOff_eq]; exact hle_idx)
  have hlast_idx : fOff + 1 + Pr.verts.length - 1 < winOut.length := by rw [hfOff_eq]; wr_omega
  have hlast_g : winOut.getD (fOff + 1 + Pr.verts.length - 1) 0 = Pr.last := by
    rw [List.getD_eq_getElem _ 0 hlast_idx]; simp only [hfOff_eq]
    exact winOut_getElem_last hhi hPr_ne (by rw [← hfOff_eq]; exact hlast_idx)
  have hcVOff_len : cVOffArr.length = W.length + 1 := by
    rw [hcVOff_eq, List.length_append, length_listOffsets, List.length_drop, hcVLs_len, hcVOff0]; wr_omega
  have hcTOff_len : cTOffArr.length = W.length + 1 := by
    rw [hcTOff_eq, List.length_append, length_listOffsets, List.length_drop, hcTLs_len, hcTOff0]; wr_omega
  have hcVBuf_len : cVBufArr.length = G.n := by
    rw [hcVBuf_eq, List.length_append, List.length_drop, hcVBuf0]; wr_omega
  have hcTBuf_len : cTBufArr.length = G.n := by
    rw [hcTBuf_eq, List.length_append, List.length_drop, hcTBuf0]; wr_omega
  have ⟨hcv_next_le, hct_next_le⟩ := assmStep_bounds hG hMod hWnd hWlt hWdisjX hps hvL_spec hk_le hhi htr_lt htr_last
    hslot_len hcVLs_len hcvPos_eq (by wr_omega : ctPos ≤ cvPos) hPr_le_eq (fun i hi => ⟨(hdone i hi).1, (hdone i hi).2.1, (hdone i hi).2.2.1⟩)
  have hv_sm := start_mono vL (show tr + 1 ≤ W.length by wr_omega)
  have hv_ss := start_succ vL tr
  have hte_sm := start_mono teL (show tr + 1 ≤ W.length by wr_omega)
  have hte_ss := start_succ teL tr
  have hvOff_g0 : (offsets W.length vL).getD tr 0 = start vL tr := offsets_getD vL (by wr_omega)
  have hvOff_g1 : (offsets W.length vL).getD (tr + 1) 0 = start vL tr + (vL tr).length := by
    rw [offsets_getD vL (by wr_omega), start_succ]
  have hteOff_g0 : (offsets W.length teL).getD tr 0 = start teL tr := offsets_getD teL (by wr_omega)
  have hteOff_g1 : (offsets W.length teL).getD (tr + 1) 0 = start teL tr + (teL tr).length := by
    rw [offsets_getD teL (by wr_omega), start_succ]
  have hvOff_g1_w : (offsets W.length vL).getD (tr + 1) 0 < 2 ^ w := by
    rw [List.getD_eq_getElem _ 0 (by wr_omega)]
    exact (by assumption : ∀ x ∈ offsets W.length vL, x < 2 ^ w) _ (List.getElem_mem (by wr_omega))
  have hteOff_g1_w : (offsets W.length teL).getD (tr + 1) 0 < 2 ^ w := by
    rw [List.getD_eq_getElem _ 0 (by wr_omega)]
    exact (by assumption : ∀ x ∈ offsets W.length teL, x < 2 ^ w) _ (List.getElem_mem (by wr_omega))
  have hlenV_eq : (offsets W.length vL).getD (tr + 1) 0 - (offsets W.length vL).getD tr 0 = (vL tr).length := by
    rw [hvOff_g0, hvOff_g1]; wr_omega
  have hlenT_eq : (offsets W.length teL).getD (tr + 1) 0 - (offsets W.length teL).getD tr 0 = (teL tr).length := by
    rw [hteOff_g0, hteOff_g1]; wr_omega
  have hcv_copy : cvPos + (Pr.verts.length - 1) + ((offsets W.length vL).getD (tr + 1) 0 - (offsets W.length vL).getD tr 0) ≤ cVBufArr.length := by
    rw [hlenV_eq]; dsimp only [Pr] at *; wr_omega
  have hct_copy : ctPos + Pr.edges.length + ((offsets W.length teL).getD (tr + 1) 0 - (offsets W.length teL).getD tr 0) ≤ cTBufArr.length := by
    rw [hlenT_eq]; dsimp only [Pr] at *; wr_omega
  have hte_le_v : (teL tr).length ≤ (vL tr).length := by
    have hcard := (hvL_spec tr htr_lt).2.2.2.2.2.1
    rw [← (hvL_spec tr htr_lt).2.1, List.toFinset_card_of_nodup (hvL_spec tr htr_lt).1] at hcard; wr_omega
  -- Step 1: `gfAssembleMatchedHdr`
  generalize hPost : (fun (o : Outcome) (_ : Regs) =>
      ((gfAssembleMatchedStepSpec w).withCost fun inp _ => 110 * assmStepLen inp + 350).post
        inp [r, fOff, brIdA, vOffA, vBufA, teOffA, teBufA, winFlow,
             matchedA, slotA, namesA, cVOffA, cVBufA, cTOffA, cTBufA, outMeta] o.value) = postFn
  sep_step from (brIdArray M W W.length G.n, winOut, matchedArr, slotArr, namesArr, cVOffArr, cTOffArr,
    r, fOff, cvPos, ctPos, Pr.verts.length, tr)
  -- Step 2: `gfAssembleMatchedCopy`
  sep_step from (AssmCopyInput.mk winOut (offsets W.length vL) (targets W.length vL ++ vTail)
    (offsets W.length teL) (targets W.length teL ++ teTail) cVBufArr cTBufArr
    fOff tr cvPos ctPos Pr.verts.length Pr.edges.length)
  obtain ⟨cVBuf2, hcVBuf2_eq⟩ : ∃ b,
      let loV := (offsets W.length vL).getD tr 0
      let lenV := (offsets W.length vL).getD (tr + 1) 0 - loV
      let dstV1 := cVBufArr.take cvPos ++ ((winOut.drop (fOff + 1)).take (Pr.verts.length - 1) ++ cVBufArr.drop (cvPos + (Pr.verts.length - 1)))
      dstV1.take (cvPos + (Pr.verts.length - 1)) ++ (((targets W.length vL ++ vTail).drop loV).take lenV ++ dstV1.drop (cvPos + (Pr.verts.length - 1) + lenV)) = b := ⟨_, rfl⟩
  obtain ⟨cTBuf2, hcTBuf2_eq⟩ : ∃ b,
      let loT := (offsets W.length teL).getD tr 0
      let lenT := (offsets W.length teL).getD (tr + 1) 0 - loT
      let dstT1 := cTBufArr.take ctPos ++ ((winOut.drop (fOff + 1 + Pr.verts.length + 1)).take Pr.edges.length ++ cTBufArr.drop (ctPos + Pr.edges.length))
      dstT1.take (ctPos + Pr.edges.length) ++ (((targets W.length teL ++ teTail).drop loT).take lenT ++ dstT1.drop (ctPos + Pr.edges.length + lenT)) = b := ⟨_, rfl⟩
  sep_apply (congrArg (Assn.list cVBufA) hcVBuf2_eq)
  sep_apply (congrArg (Assn.list cTBufA) hcTBuf2_eq)
  have hfend_eq : fOff + 1 + Pr.verts.length + 1 + Pr.edges.length = pathEncOff ps (r + 1) := by
    rw [hfOff_eq, hfOff_succ]; wr_omega
  have hom_fin : [cvPos + (Pr.verts.length - 1) + ((offsets W.length vL).getD (tr + 1) 0 - (offsets W.length vL).getD tr 0),
      ctPos + Pr.edges.length + ((offsets W.length teL).getD (tr + 1) 0 - (offsets W.length teL).getD tr 0)] =
      [cvPos + assmStepLen inp, ctPos + Pr.edges.length + (teL tr).length] := by
    rw [hlenV_eq, hlenT_eq, hstepLen_eq, Nat.add_assoc]
  sep_apply (congrArg (Assn.list outMeta) hom_fin)
  sep_apply (congrArg (fun x => Assn.list namesA (namesArr.set r x)) (List.getD_eq_getElem winOut 0 hfirst_idx))
  have hinv_r : assmMatchInv G M W ps vL teL names0 cVOff0 cVBuf0 cTOff0 cTBuf0 r
      matchedArr slotArr namesArr cVOffArr cVBufArr cTOffArr cTBufArr fOff cvPos ctPos :=
    ⟨cVLs, cTLs, by wr_omega, hmatched_len, hslot_len, hnames_len, hcVLs_len, hcTLs_len,
      hfOff_eq, hcvPos_eq, hctPos_eq, hnames_eq, hcVOff_eq, hcVBuf_eq, hcTOff_eq, hcTBuf_eq,
      hcv_le, hct_le, hdone, hslot_nd, hmatched_1, hmatched_0⟩
  have hinv_next := assmMatchInv_step hG hMod hWnd hWlt hWdisjX hps hvL_spec hk_le hnames0 hcVOff0 hcVBuf0 hcTOff0 hcTBuf0
    hhi htr_lt htr_last hinv_r hfirst_idx hcVBuf2_eq hcTBuf2_eq
  have hinv_next' : assmMatchInv G M W ps vL teL names0 cVOff0 cVBuf0 cTOff0 cTBuf0 (r + 1)
      (matchedArr.set tr 1) (slotArr.set r tr) (namesArr.set r (winOut[fOff + 1]'hfirst_idx))
      (cVOffArr.set r cvPos) cVBuf2 (cTOffArr.set r ctPos) cTBuf2
      (pathEncOff ps (r + 1)) (cvPos + assmStepLen inp) (ctPos + Pr.edges.length + (teL tr).length) := by
    rw [hstepLen_eq, ← Nat.add_assoc, ← hfend_eq]; exact hinv_next
  have hfend_eq' : fOff_1 = pathEncOff ps (r + 1) := by rw [hfOff_1, hfend_eq]
  subst hPost
  refine SE.ret (v := pathEncOff ps (r + 1)) (hfend_eq' ▸ EvalsTo.reg 1) (by rfl : (((Expr.reg 1).size + 1 : ℕ) : ℤ) = 2) (c' := _) rfl ?_
  sep_exists brIdA, vOffA, vBufA, teOffA, teBufA, winFlow,
    matchedA, slotA, namesA, cVOffA, cVBufA, cTOffA, cTBufA, outMeta,
    matchedArr.set tr 1, slotArr.set r tr, namesArr.set r (winOut[fOff + 1]'hfirst_idx),
    cVOffArr.set r cvPos, cVBuf2, cTOffArr.set r ctPos, cTBuf2,
    ctPos + Pr.edges.length + (teL tr).length
  · rw [hstepLen_eq]; dsimp only [inp, Pr] at *; wr_omega
  · rw [hlast_g]; exact hbrId_last_getD

end

end MinorDecomp
