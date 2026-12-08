module

public import MinorDecomp.Lean.TubrAlgoPhaseMath
public import MinorDecomp.Lean.TubrAlgoTriv
public import MinorDecomp.Lean.TubrAlgoTrivPop
public import MinorDecomp.Lean.LocalChip
public import MinorDecomp.Lean.SmallAdhesionBfs
public import MinorDecomp.Lean.SBDStore
public import MinorDecomp.Lean.HGraphStore
import MinorDecomp.Wram.FastArithHook

/-!
# Shared Word-RAM helpers for the Main Lemma 4.7 phase sweeps

Provides five small, parameter-free Word-RAM procedures reused across all three refinement
phases of **Korhonen, Main Lemma 4.7** (`the:highlevel:tunbrtounbr`):

* `tubrResetVMark`: clears `S.hg.vMark[l2a[0 .. nV - 1]] := 0` when a torso has `≤ 6 · chipH k`
  vertices and is skipped after `tubrScanTorso`.
* `tubrChipS` and `tubrChipH`: compute `chipS i = i^{2i - 1}` and `chipH i = 2 · i^{2i}` at
  run time via `lcPow`.
* `tubrSwapGMark`: swaps `St`'s `gMarkP` descriptor entry (`stDescP + 22`) to a shared all-zero
  buffer of length `S.hg.capV`, converting `sbdAssn L (liftVertsInPlace St l2a)` into
  `sbdAssn { L with gMarkP := gMarkBufP } (liftedSBDState St l2a capVG') * Assn.gc` in `O(1)`.
* `tubrRunBfs`: reads the `saBfs` pointers and `root` from `sbdDescP` and calls `saBfs`,
  returning the number `n` of active nodes in `qP[0 .. n - 1]`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Finset

namespace MinorDecomp

@[irreducible] private def phFrame (A : Assn) : Assn := A

/-! ## Procedure 1: `tubrResetVMark` -/

/-- Clears `vMark[l2a[0 .. nV - 1]] := 0` to restore `S.hg.vMark` to all-zero after skipping
a small torso (`nV ≤ 6 * chipH k`). -/
wram_def tubrResetVMark (sbdDescP, l2aP, nV) {
  hgDescP := mem[sbdDescP + 1]
  vMarkP := mem[hgDescP + 3]
  i := 0
  while i < nV {
    av := mem[l2aP + i]
    mem[vMarkP + av] := 0
    i := i + 1
  }
  return 0
}

/-- Specification of `tubrResetVMark`. -/
def tubrResetVMarkSpec (w : ℕ) :
    Spec (HGraph ℕ ℕ × SBDLayout × SBDState × ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (G, L, S, t, nV, l2a, vm) args =>
    ⨆ (l2aP : ℕ),
      ⌜args = [L.descP, l2aP, nV] ∧
        S.ValidAdh G ∧
        t < S.capN ∧ S.nActive.getD t 0 = 1 ∧ S.nIsLeaf.getD t 0 = 0 ∧
        S.hg.vMark = List.replicate S.hg.capV 0 ∧
        vm.length = S.hg.capV ∧
        VertCompaction (S.torsoHGraph t) nV l2a vm ∧
        L.AddrsOk S w ∧
        l2aP + l2a.length < 2 ^ w ∧
        nV + 1 < 2 ^ w⌝ *
      sbdAssn L (S.withVMark vm) * Assn.list l2aP l2a
  post := fun (_G, L, S, _t, nV, l2a, _vm) args r =>
    ⨆ (l2aP : ℕ),
      ⌜args = [L.descP, l2aP, nV] ∧ r = 0⌝ *
      sbdAssn L S * Assn.list l2aP l2a

private structure ResetVMInv (H : HGraph ℕ ℕ) (nV capV : ℕ) (l2a vm0 : List ℕ)
    (i : ℕ) (vm : List ℕ) : Prop where
  hi : i ≤ nV
  len : vm.length = capV
  clr : ∀ j < i, vm.getD (l2a.getD j 0) 0 = 0
  oth : ∀ av, (∀ j < i, av ≠ l2a.getD j 0) → vm.getD av 0 = vm0.getD av 0

private lemma sbd_split_desc_ph (L : SBDLayout) (S : SBDState) :
    sbdAssn L S =
      Assn.list L.descP L.descList *
      phFrame (Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
        sbdNodeAssn L S * sbdEdgeAssn L S * sbdAdhAssn L S * sbdArenaAssn L S) := by
  unfold sbdAssn phFrame; ac_rfl

private lemma sbd_split_hg_desc_ph (L : SBDLayout) (S : SBDState) :
    sbdAssn L S =
      Assn.list L.hgL.descP L.hgL.descList *
      phFrame (Assn.list L.descP L.descList *
        Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
        sbdNodeAssn L S * sbdEdgeAssn L S * sbdAdhAssn L S *
        Assn.list L.hgL.hdrP [S.hg.edgeNext, S.hg.incNext, S.hg.numEdges, S.hg.totalInc] *
        Assn.list L.hgL.vDegP S.hg.vDeg * Assn.list L.hgL.vIncHeadP S.hg.vIncHead *
        Assn.list L.hgL.vMarkP S.hg.vMark * Assn.list L.hgL.eActiveP S.hg.eActive *
        Assn.list L.hgL.eSizeP S.hg.eSize * Assn.list L.hgL.eIncHeadP S.hg.eIncHead *
        Assn.list L.hgL.eMarkP S.hg.eMark * Assn.list L.hgL.incVP S.hg.incV *
        Assn.list L.hgL.incEP S.hg.incE * Assn.list L.hgL.viPrevP S.hg.viPrev *
        Assn.list L.hgL.viNextP S.hg.viNext * Assn.list L.hgL.eiNextP S.hg.eiNext *
        Assn.list L.vGlobP S.vGlob * Assn.list L.eToHP S.eToH * Assn.list L.gMarkP S.gMark) := by
  unfold sbdAssn sbdArenaAssn phFrame; rw [tubr_hgAssn_unfold]; ac_rfl

@[irreducible] private def resetVMFrame (L : SBDLayout) (S : SBDState) : Assn :=
  Assn.list L.descP L.descList *
    Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
    sbdNodeAssn L S * sbdEdgeAssn L S * sbdAdhAssn L S *
    Assn.list L.hgL.descP L.hgL.descList *
    Assn.list L.hgL.hdrP [S.hg.edgeNext, S.hg.incNext, S.hg.numEdges, S.hg.totalInc] *
    Assn.list L.hgL.vDegP S.hg.vDeg * Assn.list L.hgL.vIncHeadP S.hg.vIncHead *
    Assn.list L.hgL.eActiveP S.hg.eActive *
    Assn.list L.hgL.eSizeP S.hg.eSize * Assn.list L.hgL.eIncHeadP S.hg.eIncHead *
    Assn.list L.hgL.eMarkP S.hg.eMark * Assn.list L.hgL.incVP S.hg.incV *
    Assn.list L.hgL.incEP S.hg.incE * Assn.list L.hgL.viPrevP S.hg.viPrev *
    Assn.list L.hgL.viNextP S.hg.viNext * Assn.list L.hgL.eiNextP S.hg.eiNext *
    Assn.list L.vGlobP S.vGlob * Assn.list L.eToHP S.eToH * Assn.list L.gMarkP S.gMark

private lemma sbd_split_vMark_ph (L : SBDLayout) (S : SBDState) (vm : List ℕ) :
    sbdAssn L (S.withVMark vm) =
      Assn.list L.hgL.vMarkP vm * resetVMFrame L S := by
  unfold sbdAssn sbdArenaAssn resetVMFrame
  rw [tubr_hgAssn_unfold]
  dsimp only [SBDState.withVMark, sbdNodeAssn, sbdEdgeAssn, sbdAdhAssn]
  ac_rfl

theorem tubrResetVMark_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some tubrResetVMark) :
    Meets w p f ((tubrResetVMarkSpec w).withCost fun x _ => 40 * x.2.2.2.2.1 + 60) := by
  sep_enter ⟨G, L, S, t, nV, l2a, vm⟩ with hVA ht_lt ht_act ht_int hvm0 hvm_len hcomp hAd hl2aP hnVW
  have h1W : 1 < 2 ^ w := by wr_omega
  have hD : L.descP + 23 < 2 ^ w := hAd.descP
  have hHD : L.hgL.descP + 13 < 2 ^ w := hAd.hgDescP
  have hVMP : L.hgL.vMarkP + S.hg.capV < 2 ^ w := hAd.hgVMarkP
  have hH_lt : ∀ av ∈ (S.torsoHGraph t).verts, av < S.hg.capV := fun av hav => by
    have ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_lt, ht_act⟩ :=
      hVA.valid.deg_ge2_of_isLeaf_zero ⟨t, ht_lt, ht_act⟩ ht_int
    obtain ⟨e, he, hve⟩ := HGraph.mem_verts.mp hav
    rw [S.torsoHGraph_inc_of_mem he] at hve
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    exact lt_of_lt_of_le (hVA.valid.arena_verts_lt _ (hVA.valid.arena_edge_of_half ⟨t, ht_lt, ht_act⟩ ht_deg h hh).1 av hve).1
      hVA.valid.vNext_le
  sep_apply (sbd_split_desc_ph L (S.withVMark vm))
  sep_apply (tubr_sbd_desc_eq L)
  sep_step; subst hhgDescP
  sep_apply (tubr_sbd_desc_eq L).symm
  sep_apply (sbd_split_desc_ph L (S.withVMark vm)).symm
  sep_apply (sbd_split_hg_desc_ph L (S.withVMark vm))
  sep_apply (tubr_hg_desc_eq L.hgL)
  sep_step; subst hvMarkP
  sep_apply (tubr_hg_desc_eq L.hgL).symm
  sep_apply (sbd_split_hg_desc_ph L (S.withVMark vm)).symm
  sep_step -- i := 0
  sep_apply (sbd_split_vMark_ph L S vm)
  sep_while (fun (q : ℕ × List ℕ × ℕ) =>
    (⟨[L.descP, l2aP, nV, L.hgL.descP, L.hgL.vMarkP, q.1, q.2.2],
      ResetVMInv (S.torsoHGraph t) nV S.hg.capV l2a vm q.1 q.2.1,
      40 * (nV - q.1) + 20,
      [Assn.list L.hgL.vMarkP q.2.1, Assn.list l2aP l2a, resetVMFrame L S]⟩ : SInv))
    (fun q => nV - q.1)
    from (0, vm, 0)
    with ⟨i, vmC, avO⟩
  · have hi_lt : i < nV := hcond
    have hi_l2a : i < l2a.length := lt_of_lt_of_le hi_lt hcomp.len_l2a
    have hav_g : l2a[i]'hi_l2a = l2a.getD i 0 := (List.getD_eq_getElem _ _ hi_l2a).symm
    have hav_lt : l2a.getD i 0 < vmC.length := by
      rw [hinv.len]; exact hH_lt _ (hcomp.l2a_mem i hi_lt)
    have hav_lt' : l2a[i]'hi_l2a < vmC.length := by rw [hav_g]; exact hav_lt
    have hVMP' : L.hgL.vMarkP + vmC.length < 2 ^ w := by rw [hinv.len]; exact hVMP
    sep_step -- av := mem[l2aP + i]
    rw [hav_g]
    sep_step -- mem[vMarkP + av] := 0
    sep_step -- i := i + 1
    refine ⟨by wr_omega, by rw [List.length_set, hinv.len], ?_, ?_⟩
    · intro j hj
      by_cases hji : j = i
      · subst hji; exact hg_getD_set_self hav_lt
      · by_cases heq : l2a.getD j 0 = l2a.getD i 0
        · rw [heq]; exact hg_getD_set_self hav_lt
        · rw [hg_getD_set_ne (Ne.symm heq)]; exact hinv.clr j (by wr_omega)
    · intro av hav
      rw [hg_getD_set_ne (Ne.symm (hav i (by wr_omega)))]
      exact hinv.oth av fun j hj => hav j (by wr_omega)
  · have hi_eq : i = nV := by have := hinv.hi; wr_omega
    subst hi_eq
    have hvm_zero : vmC = List.replicate S.hg.capV 0 := by
      refine List.ext_getElem (by rw [hinv.len, List.length_replicate]) fun idx h1 h2 => ?_
      rw [List.getElem_replicate, ← List.getD_eq_getElem vmC 0 h1]
      by_cases hmem : idx ∈ (S.torsoHGraph t).verts
      · have hv := hcomp.vMark_mem idx hmem
        rw [← hv.2.2]; exact hinv.clr (vm.getD idx 0 - 1) (by wr_omega)
      · rw [hinv.oth idx (fun j hj h => hmem (h ▸ hcomp.l2a_mem j hj))]
        exact hcomp.vMark_out idx hmem
    sep_apply (congrArg (Assn.list L.hgL.vMarkP) hvm_zero)
    sep_apply (sbd_split_vMark_ph L S (List.replicate S.hg.capV 0)).symm
    have hS_eq : S.withVMark (List.replicate S.hg.capV 0) = S := by
      cases S with | mk capN capTE capA capVG nN teN aN vN rt nA nIL nLE nD nS nPE nEH teA teAH teAL hN hO hE hP hNx hTE aV aNx hg vG e2H gM =>
      cases hg; dsimp only [SBDState.withVMark] at hvm0 ⊢; congr; exact hvm0.symm
    sep_apply (congrArg (sbdAssn L) hS_eq)
    sep_run
  · exact ⟨Nat.zero_le _, hvm_len, fun _ h => by wr_omega, fun _ _ => rfl⟩

/-! ## Procedures 2 & 3: `tubrChipS` and `tubrChipH` -/

/-- Computes `chipS k = k ^ (2 * k - 1)` for `k ≥ 1` using `lcPow`. -/
wram_def tubrChipS (powP : ℕ) (k) {
  e := 2 * k - 1
  s := powP(1, k, e)
  return s
}

/-- Specification of `tubrChipS`. -/
def tubrChipSSpec (w : ℕ) : Spec ℕ where
  pre := fun k args => ⌜args = [k] ∧ 1 ≤ k ∧ chipS k < 2 ^ w ∧ 2 * k < 2 ^ w⌝
  post := fun k args r => ⌜args = [k] ∧ r = chipS k⌝

theorem tubrChipS_meets {w : ℕ} {p : Program} {f powP : ℕ}
    (hp : p.procs[f]? = some (tubrChipS powP))
    (hPow : Meets w p powP ((lcPowSpec w).withCost fun x _ => 20 * x.2.2 + 20)) :
    Meets w p f ((tubrChipSSpec w).withCost fun k _ => 40 * k + 50) := by
  sep_enter k with hk hsw h2kw
  have h1W : 1 < 2 ^ w := by wr_omega
  have h2W : 2 < 2 ^ w := by have := hk; wr_omega
  have hcs : 1 * k ^ (2 * k - 1) = chipS k := by
    unfold chipS; simp only [show k ≠ 0 by wr_omega, ↓reduceIte, Nat.one_mul]
  sep_step -- e := 2 * k - 1
  sep_step from (1, k, 2 * k - 1)
  sep_run

/-- Computes `chipH k = 2 * k ^ (2 * k)` for `k ≥ 1` using `lcPow`. -/
wram_def tubrChipH (powP : ℕ) (k) {
  e := 2 * k
  u := powP(1, k, e)
  h := 2 * u
  return h
}

/-- Specification of `tubrChipH`. -/
def tubrChipHSpec (w : ℕ) : Spec ℕ where
  pre := fun k args => ⌜args = [k] ∧ 1 ≤ k ∧ chipH k < 2 ^ w ∧ 2 * k < 2 ^ w⌝
  post := fun k args r => ⌜args = [k] ∧ r = chipH k⌝

theorem tubrChipH_meets {w : ℕ} {p : Program} {f powP : ℕ}
    (hp : p.procs[f]? = some (tubrChipH powP))
    (hPow : Meets w p powP ((lcPowSpec w).withCost fun x _ => 20 * x.2.2 + 20)) :
    Meets w p f ((tubrChipHSpec w).withCost fun k _ => 40 * k + 60) := by
  sep_enter k with hk hhw h2kw
  have h1W : 1 < 2 ^ w := by wr_omega
  have h2W : 2 < 2 ^ w := by have := hk; wr_omega
  have hcu : 1 * k ^ (2 * k) < 2 ^ w := by
    unfold chipH chipU at hhw; simp only [show k ≠ 0 by wr_omega, ↓reduceIte] at hhw; wr_omega
  have hch : 2 * (1 * k ^ (2 * k)) = chipH k := by
    unfold chipH chipU; simp only [show k ≠ 0 by wr_omega, ↓reduceIte]; ring
  sep_step -- e := 2 * k
  sep_step from (1, k, 2 * k)
  sep_step -- h := 2 * u
  sep_run

/-! ## Procedure 4: `tubrLiftVertsSafe`, `tubrSwapGMark`, and `Assn.gc` discard helpers -/

/-- Lifts `vGlob[0..St.vNext)` and `aVert[1..St.adhNext)` in place through `l2aP`, clamping any
out-of-range dead slot (`≥ nV`) to index `0` (`l2aP[0]`) so no bound on dead slots is required. -/
wram_def tubrLiftVertsSafe (stDescP, l2aP, nV) {
  hdrP := mem[stDescP]
  aVertP := mem[stDescP + 18]
  vGlobP := mem[stDescP + 20]
  adhNext := mem[hdrP + 2]
  vNext := mem[hdrP + 3]
  i := 0
  while i < vNext {
    lv := mem[vGlobP + i]
    if lv < nV {
      lv := lv
    } else {
      lv := 0
    }
    av := mem[l2aP + lv]
    mem[vGlobP + i] := av
    i := i + 1
  }
  s := 1
  while s < adhNext {
    lv := mem[aVertP + s]
    if lv < nV {
      lv := lv
    } else {
      lv := 0
    }
    av := mem[l2aP + lv]
    mem[aVertP + s] := av
    s := s + 1
  }
  return 0
}

/-- Specification of `tubrLiftVertsSafe`. -/
def tubrLiftVertsSafeSpec (w : ℕ) : Spec TubrLiftIn where
  pre := fun I args =>
    ⨆ (l2aP : ℕ),
      ⌜args = [I.L.descP, l2aP, I.nV] ∧
        I.St.StructValid ∧
        1 ≤ I.nV ∧ I.nV ≤ I.l2a.length ∧
        I.L.AddrsOk I.St w ∧
        l2aP + I.l2a.length < 2 ^ w ∧
        I.St.vNext + 1 < 2 ^ w ∧
        I.St.adhNext + 1 < 2 ^ w⌝ *
      sbdAssn I.L I.St * Assn.list l2aP I.l2a
  post := fun I args r =>
    ⨆ (l2aP : ℕ),
      ⌜args = [I.L.descP, l2aP, I.nV] ∧ r = 0⌝ *
      sbdAssn I.L (liftVertsInPlace (clampSBDVerts I.St I.nV) I.l2a) * Assn.list l2aP I.l2a

private structure LiftSafeVGInv (St : SBDState) (l2a : List ℕ) (nV i : ℕ) (vG : List ℕ) : Prop where
  hi : i ≤ St.vNext
  len : vG.length = St.hg.capV
  eq_lt : ∀ j < i, vG.getD j 0 = l2a.getD (if St.vGlob.getD j 0 < nV then St.vGlob.getD j 0 else 0) 0
  eq_ge : ∀ j, i ≤ j → vG.getD j 0 = St.vGlob.getD j 0

private structure LiftSafeAVInv (St : SBDState) (l2a : List ℕ) (nV s : ℕ) (aV : List ℕ) : Prop where
  hs1 : 1 ≤ s
  hs : s ≤ St.adhNext
  len : aV.length = St.capA
  eq_lt : ∀ j, 1 ≤ j → j < s → aV.getD j 0 = l2a.getD (if St.aVert.getD j 0 < nV then St.aVert.getD j 0 else 0) 0
  eq_out : ∀ j, (j = 0 ∨ s ≤ j) → aV.getD j 0 = St.aVert.getD j 0

private lemma sbd_split_hdr_ph (L : SBDLayout) (S : SBDState) :
    sbdAssn L S =
      Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
      phFrame (Assn.list L.descP L.descList *
        sbdNodeAssn L S * sbdEdgeAssn L S * sbdAdhAssn L S * sbdArenaAssn L S) := by
  unfold sbdAssn phFrame; ac_rfl

@[irreducible] private def liftSafeFrame (L : SBDLayout) (St : SBDState) : Assn :=
  Assn.list L.descP L.descList *
    Assn.list L.hdrP [St.nodeNext, St.teNext, St.adhNext, St.vNext, St.root] *
    sbdNodeAssn L St * sbdEdgeAssn L St * Assn.list L.aNextP St.aNext *
    hgAssn L.hgL St.hg * Assn.list L.eToHP St.eToH * Assn.list L.gMarkP St.gMark

private lemma liftSafeFrame_lift (L : SBDLayout) (St : SBDState) (l2a : List ℕ) (nV : ℕ) :
    liftSafeFrame L St = liftSafeFrame L (liftVertsInPlace (clampSBDVerts St nV) l2a) := by
  unfold liftSafeFrame; rfl

private lemma sbd_split_liftSafe_ph (L : SBDLayout) (St : SBDState) :
    sbdAssn L St =
      Assn.list L.vGlobP St.vGlob * Assn.list L.aVertP St.aVert * liftSafeFrame L St := by
  unfold sbdAssn sbdAdhAssn sbdArenaAssn liftSafeFrame; ac_rfl

set_option maxHeartbeats 600000 in
theorem tubrLiftVertsSafe_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some tubrLiftVertsSafe) :
    Meets w p f ((tubrLiftVertsSafeSpec w).withCost fun I _ =>
      60 * I.St.vNext + 60 * I.St.adhNext + 160) := by
  sep_enter I with hSV hnV1 hnVL hAd hl2aP hvNW haNW
  have h1W : 1 < 2 ^ w := by wr_omega
  have hD := hAd.descP; have hH := hAd.hdrP
  have hvGP := hAd.vGlobP; have haVP := hAd.aVertP
  sep_apply (sbd_split_desc_ph I.L I.St)
  sep_apply (tubr_sbd_desc_eq I.L)
  sep_step; sep_step; sep_step
  sep_apply (tubr_sbd_desc_eq I.L).symm
  sep_apply (sbd_split_desc_ph I.L I.St).symm
  sep_apply (sbd_split_hdr_ph I.L I.St)
  sep_apply (tubr_sbd_list_5 I.L.hdrP I.St.nodeNext I.St.teNext I.St.adhNext I.St.vNext I.St.root)
  sep_step; sep_step
  sep_apply (tubr_sbd_list_5 I.L.hdrP I.St.nodeNext I.St.teNext I.St.adhNext I.St.vNext I.St.root).symm
  sep_apply (sbd_split_hdr_ph I.L I.St).symm
  sep_step -- i := 0
  sep_apply (sbd_split_liftSafe_ph I.L I.St)
  sep_while (fun (q : ℕ × List ℕ × ℕ × ℕ) =>
    (⟨[I.L.descP, l2aP, I.nV, I.L.hdrP, I.L.aVertP, I.L.vGlobP, I.St.adhNext, I.St.vNext,
       q.1, q.2.2.1, q.2.2.2, 0],
      LiftSafeVGInv I.St I.l2a I.nV q.1 q.2.1,
      60 * (I.St.vNext - q.1) + 60 * I.St.adhNext + 80,
      [Assn.list I.L.vGlobP q.2.1, Assn.list I.L.aVertP I.St.aVert, Assn.list l2aP I.l2a,
       liftSafeFrame I.L I.St]⟩ : SInv))
    (fun q => I.St.vNext - q.1)
    from (0, I.St.vGlob, 0, 0)
    with ⟨i, vGC, lvO, avO⟩
  · have hi_lt : i < I.St.vNext := hcond
    have hi_vG : i < vGC.length := by rw [hinv.len]; exact lt_of_lt_of_le hi_lt hSV.vNext_le
    have hvGP' : I.L.vGlobP + vGC.length < 2 ^ w := by rw [hinv.len]; exact hvGP
    have hlv_g : vGC[i]'hi_vG = I.St.vGlob.getD i 0 := by
      rw [← List.getD_eq_getElem _ _ hi_vG, hinv.eq_ge i (le_refl _)]
    sep_step -- lv := mem[vGlobP + i]
    rw [hlv_g]
    sep_step -- if lv < nV
    · have hlv_lt : I.St.vGlob.getD i 0 < I.l2a.length := by wr_omega
      have hav_g : I.l2a[I.St.vGlob.getD i 0]'hlv_lt = I.l2a.getD (I.St.vGlob.getD i 0) 0 :=
        (List.getD_eq_getElem _ _ hlv_lt).symm
      sep_step; subst hlv; sep_step; rw [hav_g] at hav; subst hav; sep_step; sep_step
      refine ⟨by wr_omega, by rw [List.length_set, hinv.len], ?_, ?_⟩
      · intro j hj
        by_cases hji : j = i
        · subst hji; rw [hg_getD_set_self hi_vG]; simp only [show I.St.vGlob.getD j 0 < I.nV by wr_omega, ↓reduceIte]
        · rw [hg_getD_set_ne (Ne.symm hji)]; exact hinv.eq_lt j (by wr_omega)
      · intro j hj; rw [hg_getD_set_ne (by wr_omega)]; exact hinv.eq_ge j (by wr_omega)
    · have h0_lt : 0 < I.l2a.length := by wr_omega
      have hav_g : I.l2a[0]'h0_lt = I.l2a.getD 0 0 := (List.getD_eq_getElem _ _ h0_lt).symm
      sep_step; sep_step; rw [hav_g] at hav; subst hav; sep_step; sep_step
      refine ⟨by wr_omega, by rw [List.length_set, hinv.len], ?_, ?_⟩
      · intro j hj
        by_cases hji : j = i
        · subst hji; rw [hg_getD_set_self hi_vG]; simp only [show ¬ I.St.vGlob.getD j 0 < I.nV by wr_omega, ↓reduceIte]
        · rw [hg_getD_set_ne (Ne.symm hji)]; exact hinv.eq_lt j (by wr_omega)
      · intro j hj; rw [hg_getD_set_ne (by wr_omega)]; exact hinv.eq_ge j (by wr_omega)
  · have hi_eq : i = I.St.vNext := by have := hinv.hi; wr_omega
    subst hi_eq
    have hvG_eq : vGC = (liftVertsInPlace (clampSBDVerts I.St I.nV) I.l2a).vGlob := by
      refine List.ext_getElem (by simp [liftVertsInPlace, clampSBDVerts, hinv.len]) fun j h1 h2 => ?_
      rw [← List.getD_eq_getElem vGC 0 h1]
      dsimp only [liftVertsInPlace, clampSBDVerts] at h2 ⊢
      rw [List.getElem_map, List.getElem_range]
      by_cases hj : j < I.St.vNext
      · simp only [hj, ↓reduceIte]; rw [hinv.eq_lt j hj]
        have hj_c : j < I.St.hg.capV := lt_of_lt_of_le hj hSV.vNext_le
        have hin : ((List.range I.St.hg.capV).map fun x =>
            if x < I.St.vNext then (if I.St.vGlob.getD x 0 < I.nV then I.St.vGlob.getD x 0 else 0)
            else I.St.vGlob.getD x 0).getD j 0 =
            if I.St.vGlob.getD j 0 < I.nV then I.St.vGlob.getD j 0 else 0 := by
          rw [List.getD_eq_getElem _ _ (by simp; exact hj_c), List.getElem_map, List.getElem_range]
          simp only [hj, ↓reduceIte]
        rw [hin]
      · rw [hinv.eq_ge j (by wr_omega)]
        have hj_c : j < I.St.hg.capV := by rw [← hinv.len]; exact h1
        have hin : ((List.range I.St.hg.capV).map fun x =>
            if x < I.St.vNext then (if I.St.vGlob.getD x 0 < I.nV then I.St.vGlob.getD x 0 else 0)
            else I.St.vGlob.getD x 0).getD j 0 = I.St.vGlob.getD j 0 := by
          rw [List.getD_eq_getElem _ _ (by simp; exact hj_c), List.getElem_map, List.getElem_range]
          simp [hj]
        rw [hin]; simp [hj]
    sep_step -- s := 1
    sep_while (fun (q : ℕ × List ℕ × ℕ × ℕ) =>
      (⟨[I.L.descP, l2aP, I.nV, I.L.hdrP, I.L.aVertP, I.L.vGlobP, I.St.adhNext, I.St.vNext,
         I.St.vNext, q.2.2.1, q.2.2.2, q.1],
        LiftSafeAVInv I.St I.l2a I.nV q.1 q.2.1,
        60 * (I.St.adhNext - q.1) + 40,
        [Assn.list I.L.aVertP q.2.1, Assn.list I.L.vGlobP vGC, Assn.list l2aP I.l2a,
         liftSafeFrame I.L I.St]⟩ : SInv))
      (fun q => I.St.adhNext - q.1)
      from (1, I.St.aVert, lvO, avO)
      with ⟨s, aVC, lvO2, avO2⟩
    · have hs_lt : s < I.St.adhNext := hcond_1
      have hs_aV : s < aVC.length := by rw [hinv_1.len]; exact lt_of_lt_of_le hs_lt hSV.adhNext_le
      have haVP' : I.L.aVertP + aVC.length < 2 ^ w := by rw [hinv_1.len]; exact haVP
      have hlv_g : aVC[s]'hs_aV = I.St.aVert.getD s 0 := by
        rw [← List.getD_eq_getElem _ _ hs_aV, hinv_1.eq_out s (Or.inr (le_refl _))]
      sep_step -- lv := mem[aVertP + s]
      rw [hlv_g]
      sep_step -- if lv < nV
      · have hlv_lt : I.St.aVert.getD s 0 < I.l2a.length := by wr_omega
        have hav_g : I.l2a[I.St.aVert.getD s 0]'hlv_lt = I.l2a.getD (I.St.aVert.getD s 0) 0 :=
          (List.getD_eq_getElem _ _ hlv_lt).symm
        sep_step; subst hlv; sep_step; rw [hav_g] at hav; subst hav; sep_step; sep_step
        refine ⟨by wr_omega, by wr_omega, by rw [List.length_set, hinv_1.len], ?_, ?_⟩
        · intro j hj1 hj2
          by_cases hjs : j = s
          · subst hjs; rw [hg_getD_set_self hs_aV]; simp only [show I.St.aVert.getD j 0 < I.nV by wr_omega, ↓reduceIte]
          · rw [hg_getD_set_ne (Ne.symm hjs)]; exact hinv_1.eq_lt j hj1 (by wr_omega)
        · intro j hj
          have hne : s ≠ j := by rcases hj with rfl | h <;> have := hinv_1.hs1 <;> wr_omega
          rw [hg_getD_set_ne hne]
          exact hinv_1.eq_out j (hj.elim Or.inl fun h => Or.inr (by wr_omega))
      · have h0_lt : 0 < I.l2a.length := by wr_omega
        have hav_g : I.l2a[0]'h0_lt = I.l2a.getD 0 0 := (List.getD_eq_getElem _ _ h0_lt).symm
        sep_step; sep_step; rw [hav_g] at hav; subst hav; sep_step; sep_step
        refine ⟨by wr_omega, by wr_omega, by rw [List.length_set, hinv_1.len], ?_, ?_⟩
        · intro j hj1 hj2
          by_cases hjs : j = s
          · subst hjs; rw [hg_getD_set_self hs_aV]; simp only [show ¬ I.St.aVert.getD j 0 < I.nV by wr_omega, ↓reduceIte]
          · rw [hg_getD_set_ne (Ne.symm hjs)]; exact hinv_1.eq_lt j hj1 (by wr_omega)
        · intro j hj
          have hne : s ≠ j := by rcases hj with rfl | h <;> have := hinv_1.hs1 <;> wr_omega
          rw [hg_getD_set_ne hne]
          exact hinv_1.eq_out j (hj.elim Or.inl fun h => Or.inr (by wr_omega))
    · have hs_eq : s = I.St.adhNext := by have := hinv_1.hs; wr_omega
      subst hs_eq
      have haV_eq : aVC = (liftVertsInPlace (clampSBDVerts I.St I.nV) I.l2a).aVert := by
        refine List.ext_getElem (by simp [liftVertsInPlace, clampSBDVerts, hinv_1.len]) fun j h1 h2 => ?_
        rw [← List.getD_eq_getElem aVC 0 h1]
        dsimp only [liftVertsInPlace, clampSBDVerts] at h2 ⊢
        rw [List.getElem_map, List.getElem_range]
        have hj_c : j < I.St.capA := by rw [← hinv_1.len]; exact h1
        by_cases hj : 1 ≤ j ∧ j < I.St.adhNext
        · rw [hinv_1.eq_lt j hj.1 hj.2]
          have hin : ((List.range I.St.capA).map fun x =>
              if 1 ≤ x ∧ x < I.St.adhNext then (if I.St.aVert.getD x 0 < I.nV then I.St.aVert.getD x 0 else 0)
              else I.St.aVert.getD x 0).getD j 0 =
              if I.St.aVert.getD j 0 < I.nV then I.St.aVert.getD j 0 else 0 := by
            rw [List.getD_eq_getElem _ _ (by simp; exact hj_c), List.getElem_map, List.getElem_range]
            simp [hj]
          rw [hin]; simp [hj]
        · rw [hinv_1.eq_out j (by wr_omega)]
          have hin : ((List.range I.St.capA).map fun x =>
              if 1 ≤ x ∧ x < I.St.adhNext then (if I.St.aVert.getD x 0 < I.nV then I.St.aVert.getD x 0 else 0)
              else I.St.aVert.getD x 0).getD j 0 = I.St.aVert.getD j 0 := by
            rw [List.getD_eq_getElem _ _ (by simp; exact hj_c), List.getElem_map, List.getElem_range]
            simp [hj]
          rw [hin]; simp [hj]
      sep_apply (congrArg (Assn.list I.L.vGlobP) hvG_eq)
      sep_apply (congrArg (Assn.list I.L.aVertP) haV_eq)
      sep_apply (liftSafeFrame_lift I.L I.St I.l2a I.nV)
      sep_apply (sbd_split_liftSafe_ph I.L (liftVertsInPlace (clampSBDVerts I.St I.nV) I.l2a)).symm
      sep_run
    · exact ⟨le_refl 1, hSV.adhNext_pos, hSV.len_aVert, fun _ _ h => by wr_omega, fun _ _ => rfl⟩
  · exact ⟨Nat.zero_le _, hSV.len_vGlob, fun _ h => by wr_omega, fun _ _ => rfl⟩

/-- Installs a shared all-zero `gMarkBufP` array of length `capVG'` into `stDescP + 22`,
converting `liftVertsInPlace (clampSBDVerts St nV) l2a` into `liftedSBDStateSafe St l2a nV capVG'`
in `O(1)` time. -/
wram_def tubrSwapGMark (stDescP, gMarkBufP) {
  mem[stDescP + 22] := gMarkBufP
  return 0
}

/-- Specification of `tubrSwapGMark`. -/
def tubrSwapGMarkSpec (w : ℕ) :
    Spec (SBDLayout × SBDState × List ℕ × ℕ × ℕ) where
  pre := fun (L, St, l2a, nV, capVG') args =>
    ⨆ (gMarkBufP : ℕ),
      ⌜args = [L.descP, gMarkBufP] ∧ L.descP + 23 < 2 ^ w ∧ gMarkBufP + capVG' < 2 ^ w⌝ *
      sbdAssn L (liftVertsInPlace (clampSBDVerts St nV) l2a) *
      Assn.list gMarkBufP (List.replicate capVG' 0)
  post := fun (L, St, l2a, nV, capVG') args r =>
    ⨆ (gMarkBufP : ℕ),
      ⌜args = [L.descP, gMarkBufP] ∧ r = 0⌝ *
      sbdAssn { L with gMarkP := gMarkBufP } (liftedSBDStateSafe St l2a nV capVG') * Assn.gc

theorem tubrSwapGMark_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some tubrSwapGMark) :
    Meets w p f ((tubrSwapGMarkSpec w).withCost fun _ _ => 30) := by
  sep_enter ⟨L, St, l2a, nV, capVG'⟩ with hD hGM
  wr_set Stc := clampSBDVerts St nV
  have hsplit : sbdAssn L (liftVertsInPlace Stc l2a) =
      Assn.list L.descP L.descList * Assn.list L.gMarkP Stc.gMark *
      phFrame (Assn.list L.hdrP [Stc.nodeNext, Stc.teNext, Stc.adhNext, Stc.vNext, Stc.root] *
        sbdNodeAssn L (liftVertsInPlace Stc l2a) * sbdEdgeAssn L (liftVertsInPlace Stc l2a) *
        Assn.list L.aVertP (liftVertsInPlace Stc l2a).aVert * Assn.list L.aNextP Stc.aNext *
        hgAssn L.hgL Stc.hg * Assn.list L.vGlobP (liftVertsInPlace Stc l2a).vGlob *
        Assn.list L.eToHP Stc.eToH) := by
    unfold sbdAssn sbdAdhAssn sbdArenaAssn liftVertsInPlace phFrame; ac_rfl
  sep_apply hsplit
  sep_apply (tubr_sbd_desc_eq L)
  sep_step -- mem[stDescP + 22] := gMarkBufP
  let L' : SBDLayout := { L with gMarkP := gMarkBufP }
  have hdesc' :
      (L.descP ↦ L.hdrP) * (L.descP + 1 ↦ L.hgL.descP) *
      (L.descP + 2 ↦ L.nActiveP) * (L.descP + 3 ↦ L.nIsLeafP) *
      (L.descP + 4 ↦ L.nLeafEdgeP) * (L.descP + 5 ↦ L.nDegP) *
      (L.descP + 6 ↦ L.nSizeP) * (L.descP + 7 ↦ L.nParEdgeP) *
      (L.descP + 8 ↦ L.nEdgeHeadP) * (L.descP + 9 ↦ L.teActiveP) *
      (L.descP + 10 ↦ L.teAdhHeadP) * (L.descP + 11 ↦ L.teAdhLenP) *
      (L.descP + 12 ↦ L.hNodeP) * (L.descP + 13 ↦ L.hOppP) *
      (L.descP + 14 ↦ L.hEdgeP) * (L.descP + 15 ↦ L.hPrevP) *
      (L.descP + 16 ↦ L.hNextP) * (L.descP + 17 ↦ L.hTorsoEP) *
      (L.descP + 18 ↦ L.aVertP) * (L.descP + 19 ↦ L.aNextP) *
      (L.descP + 20 ↦ L.vGlobP) * (L.descP + 21 ↦ L.eToHP) *
      (L.descP + 22 ↦ gMarkBufP) = Assn.list L'.descP L'.descList :=
    (tubr_sbd_desc_eq L').symm
  sep_apply hdesc'
  have hjoin :
      Assn.list L'.descP L'.descList * Assn.list gMarkBufP (List.replicate capVG' 0) *
      phFrame (Assn.list L.hdrP [Stc.nodeNext, Stc.teNext, Stc.adhNext, Stc.vNext, Stc.root] *
        sbdNodeAssn L (liftVertsInPlace Stc l2a) * sbdEdgeAssn L (liftVertsInPlace Stc l2a) *
        Assn.list L.aVertP (liftVertsInPlace Stc l2a).aVert * Assn.list L.aNextP Stc.aNext *
        hgAssn L.hgL Stc.hg * Assn.list L.vGlobP (liftVertsInPlace Stc l2a).vGlob *
        Assn.list L.eToHP Stc.eToH) =
      sbdAssn L' (liftedSBDStateSafe St l2a nV capVG') := by
    unfold sbdAssn sbdAdhAssn sbdArenaAssn sbdNodeAssn sbdEdgeAssn phFrame
    dsimp only [L', Stc, liftedSBDStateSafe, liftedSBDState, liftVertsInPlace]
    ac_rfl
  sep_apply hjoin
  sep_run

private lemma noDebt_list (p : ℕ) : ∀ xs : List ℕ, Assn.NoDebt (Assn.list p xs)
  | [] => Assn.noDebt_one
  | _ :: xs => (Assn.noDebt_pointsTo _ _).mul (noDebt_list (p + 1) xs)

private lemma noDebt_hgAssn (L : HGLayout) (H : HGState) : Assn.NoDebt (hgAssn L H) := by
  unfold hgAssn
  exact (((((((((((((noDebt_list _ _).mul (noDebt_list _ _)).mul (noDebt_list _ _)).mul
    (noDebt_list _ _)).mul (noDebt_list _ _)).mul (noDebt_list _ _)).mul (noDebt_list _ _)).mul
    (noDebt_list _ _)).mul (noDebt_list _ _)).mul (noDebt_list _ _)).mul (noDebt_list _ _)).mul
    (noDebt_list _ _)).mul (noDebt_list _ _)).mul (noDebt_list _ _)

/-- Discards all arrays of a local `SBDState` except its `gMark` buffer into `Assn.gc`. -/
lemma sbdAssn_extract_gMark (L : SBDLayout) (St : SBDState) :
    sbdAssn L St ≤ Assn.list L.gMarkP St.gMark * Assn.gc := by
  have h1 : sbdAssn L St =
      Assn.list L.gMarkP St.gMark *
      (Assn.list L.descP L.descList *
       Assn.list L.hdrP [St.nodeNext, St.teNext, St.adhNext, St.vNext, St.root] *
       sbdNodeAssn L St * sbdEdgeAssn L St * sbdAdhAssn L St *
       hgAssn L.hgL St.hg * Assn.list L.vGlobP St.vGlob * Assn.list L.eToHP St.eToH) := by
    unfold sbdAssn sbdArenaAssn; ac_rfl
  have hN : Assn.NoDebt (sbdNodeAssn L St) := by
    unfold sbdNodeAssn
    exact ((((((noDebt_list _ _).mul (noDebt_list _ _)).mul (noDebt_list _ _)).mul
      (noDebt_list _ _)).mul (noDebt_list _ _)).mul (noDebt_list _ _)).mul (noDebt_list _ _)
  have hE : Assn.NoDebt (sbdEdgeAssn L St) := by
    unfold sbdEdgeAssn
    exact ((((((((noDebt_list _ _).mul (noDebt_list _ _)).mul (noDebt_list _ _)).mul
      (noDebt_list _ _)).mul (noDebt_list _ _)).mul (noDebt_list _ _)).mul (noDebt_list _ _)).mul
      (noDebt_list _ _)).mul (noDebt_list _ _)
  have hA : Assn.NoDebt (sbdAdhAssn L St) := by
    unfold sbdAdhAssn
    exact (noDebt_list _ _).mul (noDebt_list _ _)
  have hnd : Assn.NoDebt
      (Assn.list L.descP L.descList *
       Assn.list L.hdrP [St.nodeNext, St.teNext, St.adhNext, St.vNext, St.root] *
       sbdNodeAssn L St * sbdEdgeAssn L St * sbdAdhAssn L St *
       hgAssn L.hgL St.hg * Assn.list L.vGlobP St.vGlob * Assn.list L.eToHP St.eToH) :=
    (((((((noDebt_list _ _).mul (noDebt_list _ _)).mul hN).mul hE).mul hA).mul
      (noDebt_hgAssn _ _)).mul (noDebt_list _ _)).mul (noDebt_list _ _)
  rw [h1]
  exact Assn.mul_le_mul_of_le le_rfl hnd.le_gc

/-- Discards a local shadow `HGState` into `Assn.gc`. -/
lemma hgAssn_discard (L : HGLayout) (H : HGState) : hgAssn L H ≤ Assn.gc :=
  (noDebt_hgAssn L H).le_gc

/-! ## Procedure 5: `tubrRunBfs` -/

/-- Reads the `saBfs` pointers and `root` from `sbdDescP` and runs `saBfs`, returning `n`
(the number of active nodes placed in `qP[0 .. n - 1]` in top-down order). -/
wram_def tubrRunBfs (bfsP : ℕ) (sbdDescP, qP) {
  hdrP := mem[sbdDescP]
  nParEdgeP := mem[sbdDescP + 7]
  nEdgeHeadP := mem[sbdDescP + 8]
  hNodeP := mem[sbdDescP + 12]
  hOppP := mem[sbdDescP + 13]
  hEdgeP := mem[sbdDescP + 14]
  hNextP := mem[sbdDescP + 16]
  root := mem[hdrP + 4]
  n := bfsP(nParEdgeP, nEdgeHeadP, hNodeP, hOppP, hEdgeP, hNextP, root, qP)
  return n
}

/-- Specification of `tubrRunBfs`. -/
def tubrRunBfsSpec (w : ℕ) : Spec (HGraph ℕ ℕ × SBDLayout × SBDState × List ℕ) where
  pre := fun (G, L, S, q0) args =>
    ⨆ (qP : ℕ),
      ⌜args = [L.descP, qP] ∧
        S.Valid G ∧ q0.length = S.capN ∧ L.AddrsOk S w ∧ qP + S.capN < 2 ^ w⌝ *
      sbdAssn L S * Assn.list qP q0
  post := fun (_G, L, S, _q0) args n =>
    ⨆ (qP : ℕ) (q : List ℕ),
      ⌜args = [L.descP, qP] ∧ q.length = S.capN ∧ n ≤ S.capN ∧ S.IsTopOrder (q.take n)⌝ *
      sbdAssn L S * Assn.list qP q

private lemma sbd_split_bfs_ph (L : SBDLayout) (S : SBDState) :
    sbdAssn L S =
      SBDState.bfsAssn L S *
      phFrame (Assn.list L.descP L.descList *
        Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
        Assn.list L.nActiveP S.nActive * Assn.list L.nIsLeafP S.nIsLeaf *
        Assn.list L.nLeafEdgeP S.nLeafEdge * Assn.list L.nDegP S.nDeg *
        Assn.list L.nSizeP S.nSize *
        Assn.list L.teActiveP S.teActive * Assn.list L.teAdhHeadP S.teAdhHead *
        Assn.list L.teAdhLenP S.teAdhLen *
        Assn.list L.hPrevP S.hPrev * Assn.list L.hTorsoEP S.hTorsoE *
        sbdAdhAssn L S * sbdArenaAssn L S) := by
  unfold sbdAssn sbdNodeAssn sbdEdgeAssn SBDState.bfsAssn phFrame; ac_rfl

theorem tubrRunBfs_meets {w : ℕ} {p : Program} {f bfsP : ℕ}
    (hp : p.procs[f]? = some (tubrRunBfs bfsP))
    (hBfs : Meets w p bfsP ((SBDState.saBfsSpec w).withCost fun x _ => 100 * x.2.2.1.bfsWork [] + 60)) :
    Meets w p f ((tubrRunBfsSpec w).withCost fun x _ => 100 * x.2.2.1.bfsWork [] + 140) := by
  sep_enter ⟨G, L, S, q0⟩ with hV hqL hAd hqP
  have hD : L.descP + 23 < 2 ^ w := hAd.descP
  have hH : L.hdrP + 5 < 2 ^ w := hAd.hdrP
  sep_apply (sbd_split_desc_ph L S)
  sep_apply (tubr_sbd_desc_eq L)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (tubr_sbd_desc_eq L).symm
  sep_apply (sbd_split_desc_ph L S).symm
  sep_apply (sbd_split_hdr_ph L S)
  sep_apply (tubr_sbd_list_5 L.hdrP S.nodeNext S.teNext S.adhNext S.vNext S.root)
  sep_step
  sep_apply (tubr_sbd_list_5 L.hdrP S.nodeNext S.teNext S.adhNext S.vNext S.root).symm
  sep_apply (sbd_split_hdr_ph L S).symm
  sep_apply (sbd_split_bfs_ph L S)
  sep_step from (G, L, S, q0)
  sep_apply (sbd_split_bfs_ph L S).symm
  sep_run

/-! ## Pure sweep helpers (`torsoRemInc`, `edgeIdsRemInc`, uniform pool-growth bounds) -/

/-- `torsoRemInc S t 0` equals the total incidence sum `∑ e ∈ E(torso t), |inc(e)|`. -/
lemma torsoRemInc_zero_eq {G : HGraph ℕ ℕ} {S : SBDState} (hVA : S.ValidAdh G)
    {t : S.ActiveNode} (ht : 2 ≤ S.activeTree.degree t) :
    torsoRemInc S t.1 0 = ∑ e ∈ (S.torsoHGraph t.1).edges, ((S.torsoHGraph t.1).inc e).card := by
  let hV := hVA.valid
  have hdll := hV.node_dll t.1 t.2.1 t.2.2
  unfold torsoRemInc
  rw [List.drop_zero, ← List.sum_toFinset _ hdll.1.nodup]
  have hinj : Set.InjOn (fun h => S.hTorsoE.getD h 0) ((S.nodeHalfEdges t.1).toFinset : Set ℕ) := by
    intro h₁ h1 h₂ h2 heq
    dsimp only at heq
    have ha1 := (hV.arena_edge_of_half t ht h₁ (List.mem_toFinset.mp h1)).2.1
    have ha2 := (hV.arena_edge_of_half t ht h₂ (List.mem_toFinset.mp h2)).2.1
    rw [← ha1, heq, ha2]
  have himg : (S.torsoHGraph t.1).edges = (S.nodeHalfEdges t.1).toFinset.image (fun h => S.hTorsoE.getD h 0) := by
    ext e; simp [SBDState.torsoHGraph, SBDState.torsoEdgeSet]
  rw [himg, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun h hh => ?_
  have hh' := List.mem_toFinset.mp hh
  have he_mem : S.hTorsoE.getD h 0 ∈ S.torsoEdgeSet t.1 := List.mem_toFinset.mpr (List.mem_map_of_mem hh')
  have he_hg : S.hTorsoE.getD h 0 ∈ S.hg.toHGraph.edges := (hV.arena_edge_of_half t ht h hh').1
  obtain ⟨he_lt, he_act⟩ := hV.hg_valid.mem_edges_iff.mp he_hg
  rw [S.torsoHGraph_inc_of_mem he_mem, ← hV.hg_valid.eSize_eq_card_inc he_hg,
    ← ((hV.hg_valid.eSLL _ (lt_of_lt_of_le he_lt hV.hg_valid.edgeNext_le)).1 he_act).2.1]

/-- `edgeIdsRemInc H edgeIds 0 d` equals `∑ e ∈ H.edges, (H.inc e).card` when `edgeIds.take d`
lists `H.edges` without duplicates. -/
lemma edgeIdsRemInc_zero_eq {H : HGraph ℕ ℕ} {edgeIds : List ℕ} {d : ℕ}
    (hle : d ≤ edgeIds.length) (hnd : (edgeIds.take d).Nodup)
    (hset : (edgeIds.take d).toFinset = H.edges) :
    edgeIdsRemInc H edgeIds 0 d = ∑ e ∈ H.edges, (H.inc e).card := by
  unfold edgeIdsRemInc
  rw [List.drop_zero]
  have hmap : (List.range d).map (fun i => edgeIds.getD i 0) = edgeIds.take d := by
    refine List.ext_getElem (by simp [hle]) fun i h1 h2 => ?_
    rw [List.getElem_map, List.getElem_range, List.getElem_take,
      List.getD_eq_getElem _ _ (by simp at h1; wr_omega)]
  have h1 : (List.range d).map (fun i => (H.inc (edgeIds.getD i 0)).card) =
      (edgeIds.take d).map (fun e => (H.inc e).card) := by
    rw [← hmap, List.map_map]; rfl
  rw [h1, ← List.sum_toFinset _ hnd, hset]

/-- Uniform pool-growth & tank postcondition shared across all three sweep phases
(`tubrPhaseMult`, `tubrPhaseSmall`, `tubrPhaseBig`) of Main Lemma 4.7. -/
structure TubrSweepPoolPost (G : HGraph ℕ ℕ) (k r : ℕ) (S0 S' : SBDState) (hPtr hPtr' : ℕ) : Prop where
  caps : S'.capN = S0.capN ∧ S'.capTE = S0.capTE ∧ S'.capA = S0.capA ∧
    S'.capVG = S0.capVG ∧ S'.hg.capV = S0.hg.capV ∧ S'.hg.capE = S0.hg.capE ∧
    S'.hg.capI = S0.hg.capI
  nodeNext_le : S'.nodeNext ≤ S0.nodeNext + 9 * G.edges.card
  teNext_le : S'.teNext ≤ S0.teNext + 9 * G.edges.card
  adhNext_le : S'.adhNext ≤ S0.adhNext + 9 * k * G.edges.card
  vNext_le : S'.vNext ≤ S0.vNext + 9 * (max r k + 1) * G.edges.card + 6 * k * G.edges.card
  edgeNext_le : S'.hg.edgeNext ≤ S0.hg.edgeNext + 27 * G.edges.card
  incNext_le : S'.hg.incNext ≤ S0.hg.incNext + 18 * k * G.edges.card + 3 * (max r k + 1) * G.edges.card
  numEdges_le : S'.hg.numEdges ≤ S0.hg.numEdges + 18 * G.edges.card
  totalInc_le : S'.hg.totalInc ≤ S0.hg.totalInc + 18 * k * G.edges.card + 3 * (max r k + 1) * G.edges.card
  vDeg_le : ∀ lv < S0.hg.capV, S'.hg.vDeg.getD lv 0 ≤ S0.hg.vDeg.getD lv 0 + 27 * G.edges.card
  hPtr_ge : hPtr ≤ hPtr'
  hPtr_le : hPtr' ≤ hPtr + 450 * (max r k + 1) * G.edges.card + 750 * k * G.edges.card

/-- Uniform pool-headroom & word-bound precondition for one sweep phase of Main Lemma 4.7. -/
structure TubrSweepCaps (G : HGraph ℕ ℕ) (k r w : ℕ) (S : SBDState) (hPtr tankRem : ℕ) : Prop where
  capN : S.nodeNext + 9 * G.edges.card ≤ S.capN
  capTE : S.teNext + 9 * G.edges.card ≤ S.capTE
  capA : S.adhNext + 9 * k * G.edges.card ≤ S.capA
  capV : S.vNext + 9 * (max r k + 1) * G.edges.card + 6 * k * G.edges.card ≤ S.hg.capV
  capE : S.hg.edgeNext + 27 * G.edges.card ≤ S.hg.capE
  capI : S.hg.incNext + 18 * k * G.edges.card + 3 * (max r k + 1) * G.edges.card ≤ S.hg.capI
  tank : 450 * (max r k + 1) * G.edges.card + 750 * k * G.edges.card ≤ tankRem
  wTank : hPtr + tankRem + 100 < 2 ^ w
  wN : S.capN + 2 < 2 ^ w
  wTE : 2 * (S.capTE + 2) < 2 ^ w
  wA : S.capA + 2 < 2 ^ w
  wV : S.hg.capV + 2 < 2 ^ w
  wE : S.hg.capE + 2 < 2 ^ w
  wI : S.hg.capI + 2 < 2 ^ w
  wNum : S.hg.numEdges + 18 * G.edges.card + 10 < 2 ^ w
  wTot : S.hg.totalInc + 18 * k * G.edges.card + 3 * (max r k + 1) * G.edges.card + 10 < 2 ^ w
  wDeg : ∀ lv < S.hg.capV, S.hg.vDeg.getD lv 0 + 27 * G.edges.card + 10 < 2 ^ w
  wH6 : 6 * chipH k + 10 < 2 ^ w
  wTankSz : 450 * (max r k + 1) * G.edges.card + 750 * k * G.edges.card + 100 < 2 ^ w

/-- No multiplicity-`1`-violator of rank `≥ k` implies `classCount Y ≤ 1` for all `|Y| ≥ k`. -/
lemma classCount_le_one_of_no_multViolator_ge_k {H : HGraph ℕ ℕ} {k : ℕ}
    (h : ∀ A : Finset ℕ, H.IsMultViolator 1 A → ∀ e ∈ A, (H.inc e).card < k) :
    ∀ Y : Finset ℕ, k ≤ Y.card → H.classCount Y ≤ 1 := by
  intro Y hY
  by_contra hgt; push Not at hgt
  wr_set A := H.edges.filter fun e => H.inc e = Y
  have hA2 : 2 ≤ A.card := by dsimp only [A]; unfold HGraph.classCount at hgt; wr_omega
  obtain ⟨B, hBA, hBcard⟩ := Finset.exists_subset_card_eq hA2
  have hB : H.IsMultViolator 1 B :=
    ⟨hBA.trans (Finset.filter_subset _ _), hBcard, fun e₁ h1 e₂ h2 =>
      (Finset.mem_filter.mp (hBA h1)).2.trans (Finset.mem_filter.mp (hBA h2)).2.symm⟩
  obtain ⟨e, he⟩ := Finset.card_pos.mp (by wr_omega : 0 < B.card)
  have hlt := h B hB e he
  rw [(Finset.mem_filter.mp (hBA he)).2] at hlt
  wr_omega

lemma tubrSweepRemDeg_end (S0 : SBDState) (q : List ℕ) (n : ℕ) :
    tubrSweepRemDeg S0 q n n = 0 := by
  simp [tubrSweepRemDeg]

lemma tubrSweepRemSize_end (S0 : SBDState) (q : List ℕ) (n : ℕ) :
    tubrSweepRemSize S0 q n n = 0 := by
  simp [tubrSweepRemSize]

lemma tubrSweepRemDeg_mono_left (S0 : SBDState) (q : List ℕ) (a b n : ℕ) (hab : a ≤ b) :
    tubrSweepRemDeg S0 q b n ≤ tubrSweepRemDeg S0 q a n := by
  unfold tubrSweepRemDeg
  exact Finset.sum_le_sum_of_subset fun x hx => by
    simp only [Finset.mem_Ico] at hx ⊢; wr_omega

lemma tubrSweepRemSize_mono_left (S0 : SBDState) (q : List ℕ) (a b n : ℕ) (hab : a ≤ b) :
    tubrSweepRemSize S0 q b n ≤ tubrSweepRemSize S0 q a n := by
  unfold tubrSweepRemSize
  exact Finset.sum_le_sum_of_subset fun x hx => by
    simp only [Finset.mem_Ico] at hx ⊢; wr_omega

lemma tubrSweepRemDeg_le {G : HGraph ℕ ℕ} {S0 : SBDState} {q : List ℕ} {n : ℕ}
    (hVA0 : S0.ValidAdh G) (hT : S0.IsTopOrder (q.take n)) (hn : n ≤ q.length) :
    tubrSweepRemDeg S0 q 0 n ≤ 3 * G.edges.card :=
  tubrSweepRemDeg_zero_le hVA0.valid hT hn

lemma tubrSweepRemSize_le {G : HGraph ℕ ℕ} {S0 : SBDState} {q : List ℕ} {n k r : ℕ}
    (hVA0 : S0.ValidAdh G) (hrk : G.rank ≤ r)
    (hseps : ∀ x y : S0.ActiveNode, S0.activeTree.Adj x y →
      2 ≤ S0.activeTree.degree x → 2 ≤ S0.activeTree.degree y → (hVA0.valid.toSBD.adh x y).card < k)
    (hT : S0.IsTopOrder (q.take n)) (hn : n ≤ q.length) :
    tubrSweepRemSize S0 q 0 n ≤ 3 * (max r k + 1) * G.edges.card := by
  have h1 := tubrSweepRemSize_zero_le hVA0 hT hn
  have hadh : hVA0.valid.toSBD.adhSize ≤ max r k := by
    have h0 := HGraph.adhSize_le_of_internal_lt hVA0.valid.toSBD hrk hseps
    exact le_trans h0 (by rw [max_comm]; exact max_le_max_left r (Nat.sub_le k 1))
  exact h1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (Nat.add_le_add_right hadh 1)))

end MinorDecomp
