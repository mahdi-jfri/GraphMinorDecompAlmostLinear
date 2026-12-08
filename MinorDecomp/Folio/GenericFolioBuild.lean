module

public import MinorDecomp.Folio.GenericFolioCliqueData
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 2d of `[KPS, Lemma 8.1]`: `gfAssembleClique` and `gfBuildMod`

This file completes Phase 2 of `[KPS, Lemma 8.1]` on top of `MinorDecomp.Folio.GenericFolioUnmatched`,
verifying `gfAssembleClique_meets` and assembling the deterministic Phase 2 module `gfBuildMod`.
-/

namespace MinorDecomp

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

/-- Specification of `gfAssembleClique`: produces a complete verified `CliqueData G X k δ`
laid out in `(namesA, cVOffA, cVBufA, cTOffA, cTBufA, joinMatA)`. -/
def gfAssembleCliqueSpec (w : ℕ) :
    Spec (Graph × MinorModel × ℕ × Finset ℕ × ℕ × List ℕ × List ℕ × List Path ×
          (ℕ → List ℕ) × (ℕ → List ℕ) × List ℕ × List ℕ × List ℕ) where
  pre := fun (G, M, h, X, δ, avail, S, ps, vL, teL, vTail, teTail, om0) args =>
    let W := S.map (avail.getD · 0)
    ⨆ (availA : ℕ) (wBuf : ℕ) (clEdges : ℕ) (brIdA : ℕ) (vOffA : ℕ) (vBufA : ℕ)
      (teOffA : ℕ) (teBufA : ℕ) (winFlow : ℕ) (matchedA : ℕ) (slotA : ℕ) (namesA : ℕ)
      (cVOffA : ℕ) (cVBufA : ℕ) (cTOffA : ℕ) (cTBufA : ℕ) (joinMatA : ℕ) (outMeta : ℕ)
      (matched0 : List ℕ) (slot0 : List ℕ) (names0 : List ℕ) (cVOff0 : List ℕ)
      (cVBuf0 : List ℕ) (cTOff0 : List ℕ) (cTBuf0 : List ℕ) (jm0 : List ℕ),
    ⌜args = [availA, wBuf, clEdges, h, ps.length, S.length, brIdA, vOffA, vBufA, teOffA, teBufA, winFlow,
             matchedA, slotA, namesA, cVOffA, cVBufA, cTOffA, cTBufA, joinMatA, outMeta] ∧
      G.IsValid ∧ M.IsModel (completeGraph h) G ∧
      (∀ x ∈ S, x < avail.length) ∧ (∀ bi ∈ avail, bi < h) ∧ W.Nodup ∧
      (∀ bi ∈ W, Disjoint (M.branch.getD bi []).toFinset X) ∧
      ps.length = X.card ∧ S.length = ps.length + δ ∧
      Flow.IsDisjointABPaths (contractOnBranches G M W) (Finset.range G.n : Set ℕ)
        (X : Set ℕ) (branchRepSet M W : Set ℕ) ps ∧
      (∀ t < W.length, (vL t).Nodup ∧ (vL t).toFinset = (M.branch.getD (W.getD t 0) []).toFinset ∧
        IsBranchTree G (M.branch.getD (W.getD t 0) []).toFinset (teL t)) ∧
      matched0.length = S.length ∧ slot0.length = S.length ∧ names0.length = ps.length ∧
      cVOff0.length = S.length + 1 ∧ cVBuf0.length = G.n ∧
      cTOff0.length = S.length + 1 ∧ cTBuf0.length = G.n ∧
      jm0.length = S.length * S.length ∧ om0.length = 2 ∧
      (0 :: ps.length :: ps.flatMap Path.encode).length < 2 ^ w ∧
      G.n < 2 ^ w ∧ M.edge.length < 2 ^ w ∧ joinMatA + S.length * S.length < 2 ^ w ∧
      outMeta + 2 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list availA avail *
      Assn.list wBuf S *
      Assn.list clEdges M.edge *
      Assn.list brIdA (brIdArray M W W.length G.n) *
      Assn.list vOffA (offsets W.length vL) *
      Assn.list vBufA (targets W.length vL ++ vTail) *
      Assn.list teOffA (offsets W.length teL) *
      Assn.list teBufA (targets W.length teL ++ teTail) *
      Assn.list winFlow (0 :: ps.length :: ps.flatMap Path.encode) *
      Assn.list matchedA matched0 *
      Assn.list slotA slot0 *
      Assn.list namesA names0 *
      Assn.list cVOffA cVOff0 *
      Assn.list cVBufA cVBuf0 *
      Assn.list cTOffA cTOff0 *
      Assn.list cTBufA cTBuf0 *
      Assn.list joinMatA jm0 *
      Assn.list outMeta om0
  post := fun (G, M, h, X, δ, avail, S, ps, vL, teL, vTail, teTail, _) args r =>
    let W := S.map (avail.getD · 0)
    ⨆ (availA : ℕ) (wBuf : ℕ) (clEdges : ℕ) (brIdA : ℕ) (vOffA : ℕ) (vBufA : ℕ)
      (teOffA : ℕ) (teBufA : ℕ) (winFlow : ℕ) (matchedA : ℕ) (slotA : ℕ) (namesA : ℕ)
      (cVOffA : ℕ) (cVBufA : ℕ) (cTOffA : ℕ) (cTBufA : ℕ) (joinMatA : ℕ) (outMeta : ℕ)
      (C : CliqueData G X ps.length δ)
      (matched1 : List ℕ) (slot1 : List ℕ) (cVTailOut : List ℕ) (cTTailOut : List ℕ) (om1 : List ℕ),
    ⌜args = [availA, wBuf, clEdges, h, ps.length, S.length, brIdA, vOffA, vBufA, teOffA, teBufA, winFlow,
             matchedA, slotA, namesA, cVOffA, cVBufA, cTOffA, cTBufA, joinMatA, outMeta] ∧ r = 0 ∧
      matched1.length = S.length ∧ slot1.length = S.length ∧ om1.length = 2 ∧
      start C.cV S.length ≤ G.n ∧ start C.cT S.length ≤ G.n ∧
      cVTailOut.length = G.n - start C.cV S.length ∧
      cTTailOut.length = G.n - start C.cT S.length⌝ *
      Assn.list availA avail *
      Assn.list wBuf S *
      Assn.list clEdges M.edge *
      Assn.list brIdA (brIdArray M W W.length G.n) *
      Assn.list vOffA (offsets W.length vL) *
      Assn.list vBufA (targets W.length vL ++ vTail) *
      Assn.list teOffA (offsets W.length teL) *
      Assn.list teBufA (targets W.length teL ++ teTail) *
      Assn.list winFlow (0 :: ps.length :: ps.flatMap Path.encode) *
      Assn.list matchedA matched1 *
      Assn.list slotA slot1 *
      Assn.list namesA C.names *
      Assn.list cVOffA (offsets S.length C.cV) *
      Assn.list cVBufA (targets S.length C.cV ++ cVTailOut) *
      Assn.list cTOffA (offsets S.length C.cT) *
      Assn.list cTBufA (targets S.length C.cT ++ cTTailOut) *
      Assn.list joinMatA C.joinMat *
      Assn.list outMeta om1

/-- Explicit linear step cost of `gfAssembleClique`: `O(G.n + K² · h + K + 1)`. -/
def gfAssembleCliqueCost (n h K : ℕ) : ℕ :=
  gfAssembleMatchedCost n K + gfAssembleUnmatchedCost n K + gfFillJoinMatCost h K + 60

set_option maxHeartbeats 800000 in
theorem gfAssembleClique_meets {w : ℕ} {p : Program} {f assmMatchP assmUnmP fillJmP : ℕ}
    (hp : p.procs[f]? = some (gfAssembleClique assmMatchP assmUnmP fillJmP))
    (hmatch : Meets w p assmMatchP ((gfAssembleMatchedSpec w).withCost fun x _ =>
      gfAssembleMatchedCost x.1.n x.2.2.2.2.1.length))
    (hunm : Meets w p assmUnmP ((gfAssembleUnmatchedSpec w).withCost fun x _ =>
      gfAssembleUnmatchedCost x.1 x.2.2.1))
    (hjm : Meets w p fillJmP ((gfFillJoinMatSpec w).withCost fun x _ =>
      gfFillJoinMatCost x.2.2.1 x.2.2.2.2.1.length)) :
    Meets w p f ((gfAssembleCliqueSpec w).withCost fun x _ =>
      gfAssembleCliqueCost x.1.n x.2.2.1 x.2.2.2.2.2.2.1.length) := by
  sep_enter ⟨G, M, h, X, δ, avail, S, ps, vL, teL, vTail, teTail, om0⟩
    with hG hMod hSlt havail hWnd hWdisjX hps_card hS_len hps hvL_spec
      hmatched0 hslot0 hnames0 hcVOff0 hcVBuf0 hcTOff0 hcTBuf0 hjm0 hom0
      hwin_w hn_w hMe_w hjm_fit hout_fit hw1
  wr_set W := S.map (avail.getD · 0)
  have hWlen : W.length = S.length := List.length_map ..
  have hWlt : ∀ bi ∈ W, bi < h := by
    intro bi hbi
    rcases List.mem_map.mp hbi with ⟨idx, hidx, rfl⟩
    have hlt := hSlt idx hidx
    rw [List.getD_eq_getElem _ _ hlt]; exact havail _ (List.getElem_mem hlt)
  have hW_w : W.length < 2 ^ w := by
    have : S.length ≤ S.length * S.length := Nat.le_mul_self S.length
    wr_omega
  -- Step 1: `gfAssembleMatched`
  have hk_le_W : ps.length ≤ W.length := by wr_omega
  rw [← hWlen] at hmatched0 hslot0 hcVOff0 hcTOff0
  sep_step from (G, M, h, X, W, ps, vL, teL, vTail, teTail, om0)
  have hm_cVLs_len : cVLs.length = ps.length := by assumption
  have hm_cTLs_len : cTLs.length = ps.length := by assumption
  have hm_slot_len : slot1.length = W.length := by assumption
  have hm_done : ∀ i < ps.length, slot1.getD i 0 < W.length ∧
      (ps.getD i ⟨[], []⟩).last = (M.branch.getD (W.getD (slot1.getD i 0) 0) []).headD 0 ∧
      cVLs.getD i [] = (ps.getD i ⟨[], []⟩).verts.dropLast ++ vL (slot1.getD i 0) ∧
      cTLs.getD i [] = (ps.getD i ⟨[], []⟩).edges ++ teL (slot1.getD i 0) := by assumption
  have hm_slot_nd : (slot1.take ps.length).Nodup := by assumption
  have hm_matched_0 : ∀ t < W.length, matched1.getD t 0 = 0 ↔ t ∉ slot1.take ps.length := by assumption
  -- Read `cvPos, ctPos` from `outMeta`
  sep_step; sep_step
  -- Step 2: `gfAssembleUnmatched`
  have hslot1_lt : ∀ x ∈ slot1.take ps.length, x < W.length := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi_k : i < ps.length := by rw [List.length_take_of_le (by wr_omega)] at hi; exact hi
    rw [List.getElem_take, ← List.getD_eq_getElem slot1 0 (by wr_omega)]
    exact (hm_done i hi_k).1
  have hte_le_v : ∀ t < W.length, (teL t).length ≤ (vL t).length := by
    intro t ht
    have htree := (hvL_spec t ht).2.2
    have hcard := htree.2.2.2.1
    rw [← (hvL_spec t ht).2.1, List.toFinset_card_of_nodup (hvL_spec t ht).1] at hcard
    wr_omega
  have hct0_le_cv0 : cTLs.flatten.length ≤ cVLs.flatten.length := by
    have hgo : ∀ m ≤ ps.length, (cTLs.take m).flatten.length ≤ (cVLs.take m).flatten.length := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ihm =>
        intro hm
        rw [List.take_succ_eq_append_getElem (by wr_omega), List.take_succ_eq_append_getElem (by wr_omega),
          List.flatten_append, List.flatten_append, List.flatten_singleton, List.flatten_singleton,
          List.length_append, List.length_append, ← List.getD_eq_getElem cTLs [] (by wr_omega),
          ← List.getD_eq_getElem cVLs [] (by wr_omega)]
        have hstep := hm_done m (by wr_omega)
        rw [hstep.2.2.1, hstep.2.2.2, List.length_append, List.length_append, List.length_dropLast]
        have hPm := hps.1 _ (List.getElem_mem (show m < ps.length by wr_omega))
        rw [List.getD_eq_getElem ps _ (show m < ps.length by wr_omega)]
        have h1 := hPm.1.2.2.1
        have h2 := hte_le_v _ hstep.1
        have h3 := ihm (by wr_omega)
        wr_omega
    have h0 := hgo ps.length (le_refl _); rw [List.take_of_length_le (by wr_omega), List.take_of_length_le (by wr_omega)] at h0
    exact h0
  -- Total vertices across matched + unmatched ≤ G.n!
  wr_set unm := (List.range W.length).filter fun t => matched1.getD t 0 == 0
  have hunm_sub : ∀ t ∈ unm, t < W.length ∧ t ∉ slot1.take ps.length := by
    intro t ht
    rw [List.mem_filter, List.mem_range, beq_iff_eq] at ht
    exact ⟨ht.1, (hm_matched_0 t ht.1).mp ht.2⟩
  have hsum_all_le : cVLs.flatten.length + (unm.map fun t => (vL t).length).sum ≤ G.n :=
    matched_unmatched_total_verts_le hG hMod hWnd hWlt hWdisjX hps
      (fun t ht => ⟨(hvL_spec t ht).1, (hvL_spec t ht).2.1⟩)
      hm_cVLs_len hm_slot_len hk_le_W
      (fun i hi => ⟨(hm_done i hi).1, (hm_done i hi).2.1, (hm_done i hi).2.2.1⟩)
      hm_matched_0
  sep_step from (G.n, ps.length, W.length, vL, teL, vTail, teTail, matched1, slot1, cVLs, cTLs)
  have hu_unm_len : unm.length = W.length - ps.length := by assumption
  have hu_cVFn : ∀ i < W.length, cVFn i = (cVLs ++ unm.map vL).getD i [] := by assumption
  have hu_cTFn : ∀ i < W.length, cTFn i = (cTLs ++ unm.map teL).getD i [] := by assumption
  have hu_startV : start cVFn W.length = (cVLs ++ unm.map vL).flatten.length := by assumption
  have hu_startT : start cTFn W.length = (cTLs ++ unm.map teL).flatten.length := by assumption
  -- Step 3: `gfFillJoinMat`
  wr_set slotFull := slot1.take ps.length ++ unm
  have hslotFull_len : slotFull.length = S.length := by
    simp only [slotFull, List.length_append, List.length_take_of_le (by wr_omega : ps.length ≤ slot1.length), hu_unm_len]
    wr_omega
  have hslotFull_lt : ∀ x ∈ slotFull, x < S.length := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h1
    · have := hslot1_lt x h1; wr_omega
    · have := (hunm_sub x h1).1; wr_omega
  have hslotFull_nd : slotFull.Nodup := by
    rw [List.nodup_append]
    refine ⟨hm_slot_nd, List.nodup_range.filter _, fun a ha b hb heq => (hunm_sub b hb).2 (heq ▸ ha)⟩
  sep_step from (G, M, h, avail, S, slotFull, jm0)
  -- Step 4: Construct `C : CliqueData G X ps.length δ`!
  let C : CliqueData G X ps.length δ :=
    mkAssembledCliqueData hG hMod hWnd hWlt hWdisjX (by wr_omega) hps hvL_spec
      hm_cVLs_len hm_cTLs_len hm_slot_len hm_done hm_slot_nd hm_matched_0
      hu_unm_len hu_cVFn hu_cTFn
  -- Match postcondition with `C`!
  have hS_eq_K : S.length = ps.length + δ := hS_len
  have hjm_eq : expectedJoinMat M h W slotFull S.length = C.joinMat := by
    change expectedJoinMat M h W slotFull S.length = expectedJoinMat M h W slotFull (ps.length + δ)
    rw [hS_eq_K]
  sep_apply (congrArg (Assn.list joinMatA) hjm_eq)
  sep_apply (congrArg (Assn.list cVOffA) (show offsets W.length cVFn = offsets S.length C.cV by rw [hWlen]; rfl))
  sep_apply (congrArg (Assn.list cVBufA) (show targets W.length cVFn ++ cVTailOut = targets S.length C.cV ++ cVTailOut by rw [hWlen]; rfl))
  sep_apply (congrArg (Assn.list cTOffA) (show offsets W.length cTFn = offsets S.length C.cT by rw [hWlen]; rfl))
  sep_apply (congrArg (Assn.list cTBufA) (show targets W.length cTFn ++ cTTailOut = targets S.length C.cT ++ cTTailOut by rw [hWlen]; rfl))
  rw [hWlen] at hu_startV hu_startT
  refine SE.ret (EvalsTo.const (by wr_omega)) (by rfl : (((Expr.const 0).size + 1 : ℕ) : ℤ) = 2) (c' := _) rfl ?_
  dsimp only [gfAssembleCliqueSpec, Spec.withCost]
  sep_exists availA, wBuf, clEdges, brIdA, vOffA, vBufA, teOffA, teBufA, winFlow,
    matchedA, slotA, namesA, cVOffA, cVBufA, cTOffA, cTBufA, joinMatA, outMeta,
    C, matched1, slotFull, cVTailOut, cTTailOut, [cVLs.flatten.length, cTLs.flatten.length]
  · unfold gfAssembleCliqueCost; rw [hWlen]; push_cast; wr_omega
  · change start cVFn S.length ≤ G.n; rw [hu_startV]; wr_omega
  · change start cTFn S.length ≤ G.n; rw [hu_startT]; wr_omega
  · change cVTailOut.length = G.n - start cVFn S.length; rw [hu_startV]; wr_omega
  · change cTTailOut.length = G.n - start cTFn S.length; rw [hu_startT]; wr_omega

/-- Combined module for Phase 2 branch forest and clique assembly. -/
def gfBuildMod : Module String :=
  ⟨[("gfBranchBfsOne", fun _ => gfBranchBfsOne),
    ("gfBuildBrId", fun idx => gfBuildBrId (idx "fill")),
    ("gfBranchForest", fun idx => gfBranchForest (idx "fill") (idx "gfBuildBrId") (idx "gfBranchBfsOne")),
    ("gfFillJoinMat", fun _ => gfFillJoinMat),
    ("gfCopyTwo", fun idx => gfCopyTwo (idx "copySlice")),
    ("gfAssembleMatchedHdr", fun _ => gfAssembleMatchedHdr),
    ("gfAssembleMatchedCopy", fun idx => gfAssembleMatchedCopy (idx "gfCopyTwo")),
    ("gfAssembleMatchedStep", fun idx => gfAssembleMatchedStep (idx "gfAssembleMatchedHdr") (idx "gfAssembleMatchedCopy")),
    ("gfAssembleMatched", fun idx => gfAssembleMatched (idx "fill") (idx "gfAssembleMatchedStep")),
    ("gfAssembleUnmatched", fun idx => gfAssembleUnmatched (idx "copySlice")),
    ("gfAssembleClique", fun idx => gfAssembleClique (idx "gfAssembleMatched") (idx "gfAssembleUnmatched") (idx "gfFillJoinMat"))]⟩

theorem gfBuildMod_noRand : gfBuildMod.NoRand := by
  unfold gfBuildMod; wram_no_rand

end

end MinorDecomp
