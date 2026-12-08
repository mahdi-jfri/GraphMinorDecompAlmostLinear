module

public import MinorDecomp.Lean.TangleUnbrAlgoDecomp
import MinorDecomp.Lean.SBDStore
import MinorDecomp.Wram.FastArithHook

/-!
# `vGlob` clamping, configuration writer, and separation helpers for Korhonen, Lemma 11.4

This file provides:

1. **`connChipClampVGlob`**: given a valid stored superbranch decomposition `(L, S)` of
   `S_src.torsoHGraph t` and `srcVNext = S_src.vNext`, clamps any unused `vGlob[i]` (`i < S.vNext`)
   with `vGlob[i] ≥ srcVNext` to `0` (and sets `vNext := 0` when `srcVNext = 0`). Because every
   vertex appearing in any active arena edge of `S` already lies in `(S_src.torsoHGraph t).verts`
   and hence is strictly `< srcVNext`, no active arena vertex is modified; all validity, adhesion,
   doubly-well-linkedness, and tangle-unbreakability invariants are preserved, while additionally
   guaranteeing `∀ i < S'.vNext, S'.vGlob.getD i 0 < srcVNext` (as required by `sbdReplaceNode`).
2. Reusable separation-logic helpers for the post-star layout, setup, and run stages, including
   `sbdAssn_mkSBDLayoutG_caps_le` (recovering capacity bounds from separation-logic disjointness).
-/

@[expose] public section

open Finset WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open HGraph

/-! ## Pure `vGlob` clamping and invariance -/

/-- Prefix-clamped `vGlob`: for `i < k`, replaces entries `≥ bound` with `0`. -/
def clampVGlobList (vGlob : List ℕ) (bound : ℕ) : ℕ → List ℕ
  | 0 => vGlob
  | k + 1 =>
    let prev := clampVGlobList vGlob bound k
    if bound ≤ prev.getD k 0 then prev.set k 0 else prev

lemma clampVGlobList_length (vGlob : List ℕ) (bound k : ℕ) :
    (clampVGlobList vGlob bound k).length = vGlob.length := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold clampVGlobList; dsimp only
    split_ifs <;> simp [ih]

lemma clampVGlobList_getD (vGlob : List ℕ) (bound k i : ℕ) :
    (clampVGlobList vGlob bound k).getD i 0 =
      if i < k ∧ bound ≤ vGlob.getD i 0 then 0 else vGlob.getD i 0 := by
  induction k with
  | zero => simp [clampVGlobList]
  | succ k ih =>
    unfold clampVGlobList
    dsimp only
    by_cases hik : i = k
    · subst hik
      rw [ih]
      have hnot : ¬ (i < i ∧ bound ≤ vGlob.getD i 0) := fun h => Nat.lt_irrefl i h.1
      rw [ite_eq_right hnot]
      by_cases hb : bound ≤ vGlob.getD i 0
      · rw [ite_eq_left hb, ite_eq_left ⟨Nat.lt_succ_self i, hb⟩]
        by_cases hlen : i < vGlob.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [clampVGlobList_length]; exact hlen),
            Option.getD_some]
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_set, clampVGlobList_length]; wr_omega),
            Option.getD_none]
      · rw [ite_eq_right hb, ite_eq_right (fun h => hb h.2), ih, ite_eq_right hnot]
    · by_cases hb : bound ≤ (clampVGlobList vGlob bound k).getD k 0
      · rw [ite_eq_left hb, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hik),
          ← List.getD_eq_getElem?_getD, ih]
        have hiff : (i < k ∧ bound ≤ vGlob.getD i 0) ↔ (i < k + 1 ∧ bound ≤ vGlob.getD i 0) := by
          constructor <;> intro h <;> exact ⟨by wr_omega, h.2⟩
        simp only [hiff]
      · rw [ite_eq_right hb, ih]
        have hiff : (i < k ∧ bound ≤ vGlob.getD i 0) ↔ (i < k + 1 ∧ bound ≤ vGlob.getD i 0) := by
          constructor <;> intro h <;> exact ⟨by wr_omega, h.2⟩
        simp only [hiff]

/-- Clamped `SBDState` produced by `connChipClampVGlob`. -/
def sbdClampVGlobState (S : SBDState) (srcVNext : ℕ) : SBDState :=
  if srcVNext = 0 then { S with vNext := 0 }
  else { S with vGlob := clampVGlobList S.vGlob srcVNext S.vNext }

/-- Every vertex in an active arena edge of `S` (valid for `G0`) has `vGlob[lv] ∈ G0.verts`. -/
lemma sbdState_arena_vGlob_mem_verts {G0 : HGraph ℕ ℕ} {S : SBDState} (hVA : S.ValidAdh G0)
    {he lv : ℕ} (hhe : he ∈ S.hg.toHGraph.edges) (hlv : lv ∈ S.hg.toHGraph.inc he) :
    S.vGlob.getD lv 0 ∈ G0.verts := by
  have hV := hVA.1
  obtain ⟨x, hx, hm, hEq⟩ := hV.arena_edges_cover he hhe
  have ha := hV.arena_edge_of_half x hx _ hm
  have hmem : S.vGlob.getD lv 0 ∈
      ((S.teAdhSlots (S.hEdge.getD (S.eToH.getD he 0) 0)).map fun a => S.aVert.getD a 0).toFinset := by
    rw [← ha.2.2, hEq]
    exact Finset.mem_image_of_mem _ hlv
  have hte := ((hV.node_dll x.1 x.2.1 x.2.2).2.2.1 _).mp hm |>.1
  have hadh := hVA.2 _ hte.1
  have hbd := hadh ▸ hmem
  exact G0.bd_subset_verts _ hbd

/-- Clamping unused `vGlob` entries preserves `ValidAdh`, `AllIntSepDWL`, `adhSize`,
`IsTangleUnbreakable` on every internal torso, and `L.AddrsOk`, while guaranteeing
`∀ i < S'.vNext, S'.vGlob.getD i 0 < srcVNext`. -/
theorem sbdClampVGlobState_props {G0 : HGraph ℕ ℕ} {L : SBDLayout} {S : SBDState} {w srcVNext : ℕ}
    (hVA : S.ValidAdh G0) (hAddrs : L.AddrsOk S w)
    (hVertsLt : ∀ v ∈ G0.verts, v < srcVNext) :
    let S' := sbdClampVGlobState S srcVNext
    S'.ValidAdh G0 ∧
    L.AddrsOk S' w ∧
    (∀ i < S'.vNext, S'.vGlob.getD i 0 < srcVNext) ∧
    S'.vNext ≤ S.vNext ∧
    (∀ (hVA' : S'.ValidAdh G0),
      (∀ r, S.AllIntSepDWL G0 hVA.1 r → S'.AllIntSepDWL G0 hVA'.1 r) ∧
      hVA'.1.toSBD.adhSize = hVA.1.toSBD.adhSize ∧
      (∀ k, (∀ x : S.ActiveNode, 2 ≤ S.activeTree.degree x → (hVA.1.toSBD.torso x).IsTangleUnbreakable k) →
        ∀ x : S'.ActiveNode, 2 ≤ S'.activeTree.degree x → (hVA'.1.toSBD.torso x).IsTangleUnbreakable k)) := by
  classical
  have hV := hVA.1
  have hAct_lt : ∀ he ∈ S.hg.toHGraph.edges, ∀ lv ∈ S.hg.toHGraph.inc he,
      lv < S.vNext ∧ S.vGlob.getD lv 0 < srcVNext := fun he hhe lv hlv =>
    ⟨(hV.arena_verts_lt he hhe lv hlv).1, hVertsLt _ (sbdState_arena_vGlob_mem_verts hVA hhe hlv)⟩
  by_cases h0 : srcVNext = 0
  · have hEq : sbdClampVGlobState S srcVNext = { S with vNext := 0 } := by
      unfold sbdClampVGlobState; rw [ite_eq_left h0]
    dsimp only; rw [hEq]
    have hEmpty : ∀ he ∈ S.hg.toHGraph.edges, ∀ lv, lv ∉ S.hg.toHGraph.inc he := fun he hhe lv hlv => by
      have := (hAct_lt he hhe lv hlv).2; wr_omega
    have hV' : ({ S with vNext := 0 } : SBDState).Valid G0 :=
      { hV with
        vNext_le := Nat.zero_le _
        arena_verts_lt := fun he hhe lv hlv => (hEmpty he hhe lv hlv).elim }
    refine ⟨⟨hV', fun te hte => hVA.2 te hte⟩, { hAddrs with }, fun i hi => by simp at hi, Nat.zero_le _,
      fun hVA'' => ⟨fun r hDWL => hDWL, rfl, fun k hTU => hTU⟩⟩
  · have hEq : sbdClampVGlobState S srcVNext = { S with vGlob := clampVGlobList S.vGlob srcVNext S.vNext } := by
      unfold sbdClampVGlobState; rw [ite_eq_right h0]
    dsimp only; rw [hEq]
    have hV' : ({ S with vGlob := clampVGlobList S.vGlob srcVNext S.vNext } : SBDState).Valid G0 :=
      { hV with
        len_vGlob := by dsimp only; rw [clampVGlobList_length]; exact hV.len_vGlob
        arena_edge_of_half := fun x hx h hh => by
          have ha := hV.arena_edge_of_half x hx h hh
          refine ⟨ha.1, ha.2.1, ?_⟩
          change (S.hg.toHGraph.inc (S.hTorsoE.getD h 0)).image
              (fun lv => (clampVGlobList S.vGlob srcVNext S.vNext).getD lv 0) =
              ((S.teAdhSlots (S.hEdge.getD h 0)).map fun a => S.aVert.getD a 0).toFinset
          rw [← ha.2.2]
          exact Finset.image_congr fun lv hlv => by
            rw [clampVGlobList_getD, ite_eq_right (fun h => by have := (hAct_lt _ ha.1 lv hlv).2; wr_omega)]
        arena_verts_lt := fun he hhe lv hlv => by
          have h1 := hV.arena_verts_lt he hhe lv hlv
          refine ⟨h1.1, ?_⟩
          dsimp only
          rw [clampVGlobList_getD, ite_eq_right (fun h => by have := (hAct_lt he hhe lv hlv).2; wr_omega)]
          exact h1.2
        arena_vGlob_inj := fun x hx lv₁ h1 lv₂ h2 heq => by
          have h1e : ∃ he ∈ S.hg.toHGraph.edges, lv₁ ∈ S.hg.toHGraph.inc he := by
            obtain ⟨he, hhe, hlv⟩ := Finset.mem_biUnion.mp h1
            obtain ⟨h, hh, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hhe)
            exact ⟨_, (hV.arena_edge_of_half x hx h hh).1, hlv⟩
          have h2e : ∃ he ∈ S.hg.toHGraph.edges, lv₂ ∈ S.hg.toHGraph.inc he := by
            obtain ⟨he, hhe, hlv⟩ := Finset.mem_biUnion.mp h2
            obtain ⟨h, hh, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hhe)
            exact ⟨_, (hV.arena_edge_of_half x hx h hh).1, hlv⟩
          obtain ⟨he₁, hhe₁, hlv₁⟩ := h1e
          obtain ⟨he₂, hhe₂, hlv₂⟩ := h2e
          dsimp only at heq
          rw [clampVGlobList_getD, ite_eq_right (fun h => by have := (hAct_lt he₁ hhe₁ lv₁ hlv₁).2; wr_omega),
              clampVGlobList_getD, ite_eq_right (fun h => by have := (hAct_lt he₂ hhe₂ lv₂ hlv₂).2; wr_omega)] at heq
          exact hV.arena_vGlob_inj x hx lv₁ h1 lv₂ h2 heq }
    refine ⟨⟨hV', fun te hte => hVA.2 te hte⟩, { hAddrs with }, fun i hi => ?_, le_rfl,
      fun hVA'' => ⟨fun r hDWL => hDWL, rfl, fun k hTU => hTU⟩⟩
    dsimp only at hi ⊢
    rw [clampVGlobList_getD]
    split_ifs with hc <;> wr_omega

/-- Word-RAM procedure implementing `sbdClampVGlobState`. -/
wram_def connChipClampVGlob (starDescP, srcVNext) {
  hdrP := mem[starDescP]
  vGlobP := mem[starDescP + 20]
  vNext := mem[hdrP + 3]
  if srcVNext == 0 {
    mem[hdrP + 3] := 0
    return 0
  }
  for i in 0 .. vNext {
    v := mem[vGlobP + i]
    if v < srcVNext {
      z := 0
    } else {
      mem[vGlobP + i] := 0
    }
  }
  return 0
}

def connChipClampVGlobSpec (w : ℕ) : Spec (SBDLayout × SBDState × ℕ) where
  pre := fun (L, S, srcVNext) args =>
    ⌜args = [L.descP, srcVNext] ∧ S.StructValid ∧ L.AddrsOk S w ∧ 1 < 2 ^ w⌝ *
    sbdAssn L S
  post := fun (L, S, srcVNext) args r =>
    ⌜args = [L.descP, srcVNext] ∧ r = 0⌝ *
    sbdAssn L (sbdClampVGlobState S srcVNext)

private lemma sbd_list_23_clamp (L : SBDLayout) :
    Assn.list L.descP L.descList =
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
      (L.descP + 22 ↦ L.gMarkP) := by
  simp only [SBDLayout.descList, Assn.list, mul_one, mul_assoc]

private lemma sbd_list_5_clamp (p a b c d e : ℕ) :
    Assn.list p [a, b, c, d, e] =
      (p ↦ a) * (p + 1 ↦ b) * (p + 2 ↦ c) * (p + 3 ↦ d) * (p + 4 ↦ e) := by
  simp only [Assn.list, mul_one, mul_assoc]

private def clampFrameBox (L : SBDLayout) (S : SBDState) : Assn :=
  Assn.list L.descP L.descList *
  Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
  sbdNodeAssn L S * sbdEdgeAssn L S * sbdAdhAssn L S *
  hgAssn L.hgL S.hg * Assn.list L.eToHP S.eToH * Assn.list L.gMarkP S.gMark

private lemma clampFrameBox_eq (L : SBDLayout) (S : SBDState) :
    Assn.list L.descP L.descList *
    Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
    sbdNodeAssn L S * sbdEdgeAssn L S * sbdAdhAssn L S *
    hgAssn L.hgL S.hg * Assn.list L.eToHP S.eToH * Assn.list L.gMarkP S.gMark =
    clampFrameBox L S := rfl

private lemma clampZero_close (L : SBDLayout) (S : SBDState) :
    Assn.list L.descP L.descList *
    Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, 0, S.root] *
    sbdNodeAssn L S * sbdEdgeAssn L S * sbdAdhAssn L S *
    hgAssn L.hgL S.hg * Assn.list L.vGlobP S.vGlob *
    Assn.list L.eToHP S.eToH * Assn.list L.gMarkP S.gMark =
    sbdAssn L { S with vNext := 0 } := by
  unfold sbdAssn sbdArenaAssn; ac_rfl

private lemma clampFrameBox_close (L : SBDLayout) (S : SBDState) (vg : List ℕ) :
    clampFrameBox L S * Assn.list L.vGlobP vg = sbdAssn L { S with vGlob := vg } := by
  unfold clampFrameBox sbdAssn sbdArenaAssn; ac_rfl

theorem connChipClampVGlob_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some connChipClampVGlob) :
    Meets w prog f ((connChipClampVGlobSpec w).withCost fun x _ => 45 * x.2.1.vNext + 80) := by
  sep_enter ⟨L, S, srcVNext⟩ with hSV hAd hw1
  sep_apply sbdAssn_unfold L S
  sep_apply sbdArenaAssn_unfold L S
  sep_apply sbd_list_23_clamp L
  sep_apply sbd_list_5_clamp L.hdrP S.nodeNext S.teNext S.adhNext S.vNext S.root
  have hD23 := hAd.descP
  have hHdr5 := hAd.hdrP
  sep_step; sep_step; sep_step
  sep_apply (sbd_list_23_clamp L).symm
  sep_step
  · -- `srcVNext = 0`: set `vNext := 0`, return `0`.
    sep_step -- flatten seq
    sep_step -- mem[hdrP + 3] := 0
    sep_apply (sbd_list_5_clamp L.hdrP S.nodeNext S.teNext S.adhNext 0 S.root).symm
    have hEq : sbdClampVGlobState S srcVNext = { S with vNext := 0 } := by
      unfold sbdClampVGlobState; rw [ite_eq_left hcond]
    sep_apply clampZero_close L S
    refine SE.ret_seq (EvalsTo.const (show 0 < 2 ^ w by wr_omega)) rfl rfl ?_
    dsimp only [Spec.withCost, connChipClampVGlobSpec, Expr.size, Outcome.value]
    rw [hEq]
    sep_entail
  · -- `srcVNext ≠ 0`: loop `for i in 0 .. S.vNext` clamping `vGlob[i] ≥ srcVNext` to `0`.
    sep_step
    sep_apply (sbd_list_5_clamp L.hdrP S.nodeNext S.teNext S.adhNext S.vNext S.root).symm
    sep_apply clampFrameBox_eq L S
    have hvLen : S.vGlob.length = S.hg.capV := hSV.len_vGlob
    have hvN_le : S.vNext ≤ S.vGlob.length := by rw [hvLen]; exact hSV.vNext_le
    have hvgAd : L.vGlobP + S.vGlob.length < 2 ^ w := by rw [hvLen]; exact hAd.vGlobP
    sep_for (fun i (temps : ℕ × ℕ) =>
      ⟨[L.descP, srcVNext, L.hdrP, L.vGlobP, S.vNext, i, temps.1, temps.2],
        i ≤ S.vNext, 25 * (S.vNext - i) + 10,
        [Assn.list L.vGlobP (clampVGlobList S.vGlob srcVNext i), clampFrameBox L S]⟩) with ⟨v0, z0⟩
    · have hlen_i : (clampVGlobList S.vGlob srcVNext i).length = S.vGlob.length :=
        clampVGlobList_length S.vGlob srcVNext i
      have hi_lt : i < (clampVGlobList S.vGlob srcVNext i).length := by wr_omega
      have hi_w : L.vGlobP + i < 2 ^ w := by wr_omega
      sep_step
      have hv_getD : (clampVGlobList S.vGlob srcVNext i)[i]'hi_lt =
          (clampVGlobList S.vGlob srcVNext i).getD i 0 :=
        (List.getD_eq_getElem _ 0 hi_lt).symm
      rw [hv_getD] at hv
      sep_step
      · -- `v < srcVNext`: leave unchanged.
        have hstep_eq : clampVGlobList S.vGlob srcVNext (i + 1) =
            clampVGlobList S.vGlob srcVNext i := by
          rw [clampVGlobList, ite_eq_right (by wr_omega)]
        rw [hstep_eq]
        sep_step
      · -- `srcVNext ≤ v`: write `0` at `vGlobP + i`.
        have hstep_eq : clampVGlobList S.vGlob srcVNext (i + 1) =
            (clampVGlobList S.vGlob srcVNext i).set i 0 := by
          rw [clampVGlobList, ite_eq_left (by wr_omega)]
        rw [hstep_eq]
        sep_step
    · have hEq : sbdClampVGlobState S srcVNext =
          { S with vGlob := clampVGlobList S.vGlob srcVNext S.vNext } := by
        unfold sbdClampVGlobState; rw [ite_eq_right hcond]
      sep_apply clampFrameBox_close L S (clampVGlobList S.vGlob srcVNext S.vNext)
      sep_apply (congrArg (sbdAssn L) hEq.symm)
      sep_run

/-! ## Post-star chipping runner `connChipRunFromStar` -/

/-- Exact tank words consumed by `connChipRunFromStar` starting right after `starH + starSpace`. -/
def connChipPostStarSpace (s kB r m capN capE : ℕ) : ℕ :=
  let T := 3 * (s + 1) ^ r
  let qCap := m + (T + 2) * m
  let stride := connChipSeedStride s kB r
  25 + 3 + 2 * (qCap + 2) + 2 +
    capN + capN + capE +
    2 * (m + 1) + 2 * (m + 1) + 2 * (m + 1) + (s + 2) + 2 +
    T + T * r + T * r + T * r + 2 * T * r + T + 6 +
    (T + 4) * m * stride +
    m * (50 * (r + 1) * (T + 1)) +
    m * (2 * (T + 1))

/-! ## Reusable separation-logic helpers -/

/-- Helper: `Assn.tank` splits into a zero-filled `Assn.list` followed by the remaining tank. -/
lemma tank_split_list (p n rem : ℕ) :
    Assn.tank p (n + rem) ≤ Assn.list p (List.replicate n 0) * Assn.tank (p + n) rem * Assn.gc :=
  Assn.tank_take p n rem

/-- Helper: split a tank of length `2 + rem` into two zero cells and the remaining tank. -/
lemma tank_split_2 (p rem : ℕ) :
    Assn.tank p (2 + rem) ≤ (p ↦ 0) * (p + 1 ↦ 0) * Assn.tank (p + 2) rem * Assn.gc := by
  have h := Assn.tank_take p 2 rem
  simpa only [List.replicate_succ, List.replicate_zero, Assn.list, mul_one, mul_assoc] using h

/-- Helper: split a tank of length `6 + rem` into six zero cells and the remaining tank. -/
lemma tank_split_6 (p rem : ℕ) :
    Assn.tank p (6 + rem) ≤
      (p ↦ 0) * (p + 1 ↦ 0) * (p + 2 ↦ 0) * (p + 3 ↦ 0) * (p + 4 ↦ 0) * (p + 5 ↦ 0) *
      Assn.tank (p + 6) rem * Assn.gc := by
  have h := Assn.tank_take p 6 rem
  simpa only [List.replicate_succ, List.replicate_zero, Assn.list, mul_one, mul_assoc] using h

lemma hgAssn_noDebt (L : HGLayout) (S : HGState) : Assn.NoDebt (hgAssn L S) := by
  unfold hgAssn
  refine (((((((((((((Assn.noDebt_list _ _).mul (Assn.noDebt_list _ _)).mul
    (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
    (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
    (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
    (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
    (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
    (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)

/-- Helper: garbage-collect all non-SBD buffers of `C.stateAssn st'`. -/
lemma stateAssn_gc_to_sbd (C : ConnChipCfg) (st' : ConnChipLoopState) :
    C.stateAssn st' ≤ sbdAssn C.L st'.S * Assn.gc := by
  have hreg : ∀ n, Assn.NoDebt (connChipRegistryAssn st'.S st'.locals n) := fun n => by
    induction n with
    | zero => exact Assn.noDebt_one
    | succ n ih =>
      unfold connChipRegistryAssn
      split_ifs
      · exact ih.mul ((hgAssn_noDebt _ _).mul (Assn.noDebt_list _ _))
      · exact ih.mul Assn.noDebt_one
  have hrest_nd : Assn.NoDebt (
      Assn.list C.cfgP C.cfgList *
      Assn.list C.stateP [st'.seedPtr, st'.localPtr, st'.fwdPtr] *
      Assn.queue C.nodeQ C.qCap st'.qHd (st'.Q.map Prod.fst) *
      Assn.queue C.edgeQ C.qCap st'.qHd (st'.Q.map Prod.snd) *
      (C.outPairP ↦ st'.outPair0) * (C.outPairP + 1 ↦ st'.outPair1) *
      Assn.list C.descTableP st'.descTable *
      Assn.list C.fwdTableP st'.fwdTable *
      Assn.list C.reverseP st'.reverse *
      connChipRegistryAssn st'.S st'.locals st'.S.nodeNext *
      Assn.list C.emP (List.replicate (2 * (C.m + 1)) 0) *
      Assn.list C.emAP (List.replicate (2 * (C.m + 1)) 0) *
      Assn.list C.cntP (List.replicate (C.s + 2) 0) *
      (C.seedOutP ↦ st'.seedOut0) * (C.seedOutP + 1 ↦ st'.seedOut1) *
      Assn.tank st'.seedPtr st'.seedRem *
      Assn.tank st'.localPtr st'.localRem *
      Assn.tank st'.fwdPtr st'.fwdRem *
      Assn.list C.cArBufP st'.cArBuf *
      Assn.list C.vOutP st'.vOut *
      Assn.list C.bdOutP st'.bdOut *
      Assn.list C.gBdOutP st'.gBdOut *
      Assn.list C.touchedP st'.touched *
      Assn.list C.mapOutP st'.mapOut *
      (C.scratchHdrP ↦ st'.sh0) * (C.scratchHdrP + 1 ↦ st'.sh1) *
      (C.scratchHdrP + 2 ↦ st'.sh2) * (C.scratchHdrP + 3 ↦ st'.sh3) *
      (C.scratchHdrP + 4 ↦ st'.sh4) * (C.scratchHdrP + 5 ↦ st'.sh5)) := by
    refine (((((((((((((((((((((((((((((Assn.noDebt_list _ _).mul (Assn.noDebt_list _ _)).mul
      (Assn.noDebt_queue _ _ _ _)).mul (Assn.noDebt_queue _ _ _ _)).mul
      (Assn.noDebt_pointsTo _ _)).mul (Assn.noDebt_pointsTo _ _)).mul
      (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
      (Assn.noDebt_list _ _)).mul (hreg _)).mul
      (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
      (Assn.noDebt_list _ _)).mul (Assn.noDebt_pointsTo _ _)).mul
      (Assn.noDebt_pointsTo _ _)).mul (Assn.noDebt_tank _ _)).mul
      (Assn.noDebt_tank _ _)).mul (Assn.noDebt_tank _ _)).mul
      (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
      (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
      (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
      (Assn.noDebt_pointsTo _ _)).mul (Assn.noDebt_pointsTo _ _)).mul
      (Assn.noDebt_pointsTo _ _)).mul (Assn.noDebt_pointsTo _ _)).mul
      (Assn.noDebt_pointsTo _ _)).mul (Assn.noDebt_pointsTo _ _)
  have hsplit : C.stateAssn st' = sbdAssn C.L st'.S * (
      Assn.list C.cfgP C.cfgList *
      Assn.list C.stateP [st'.seedPtr, st'.localPtr, st'.fwdPtr] *
      Assn.queue C.nodeQ C.qCap st'.qHd (st'.Q.map Prod.fst) *
      Assn.queue C.edgeQ C.qCap st'.qHd (st'.Q.map Prod.snd) *
      (C.outPairP ↦ st'.outPair0) * (C.outPairP + 1 ↦ st'.outPair1) *
      Assn.list C.descTableP st'.descTable *
      Assn.list C.fwdTableP st'.fwdTable *
      Assn.list C.reverseP st'.reverse *
      connChipRegistryAssn st'.S st'.locals st'.S.nodeNext *
      Assn.list C.emP (List.replicate (2 * (C.m + 1)) 0) *
      Assn.list C.emAP (List.replicate (2 * (C.m + 1)) 0) *
      Assn.list C.cntP (List.replicate (C.s + 2) 0) *
      (C.seedOutP ↦ st'.seedOut0) * (C.seedOutP + 1 ↦ st'.seedOut1) *
      Assn.tank st'.seedPtr st'.seedRem *
      Assn.tank st'.localPtr st'.localRem *
      Assn.tank st'.fwdPtr st'.fwdRem *
      Assn.list C.cArBufP st'.cArBuf *
      Assn.list C.vOutP st'.vOut *
      Assn.list C.bdOutP st'.bdOut *
      Assn.list C.gBdOutP st'.gBdOut *
      Assn.list C.touchedP st'.touched *
      Assn.list C.mapOutP st'.mapOut *
      (C.scratchHdrP ↦ st'.sh0) * (C.scratchHdrP + 1 ↦ st'.sh1) *
      (C.scratchHdrP + 2 ↦ st'.sh2) * (C.scratchHdrP + 3 ↦ st'.sh3) *
      (C.scratchHdrP + 4 ↦ st'.sh4) * (C.scratchHdrP + 5 ↦ st'.sh5)) := by
    unfold ConnChipCfg.stateAssn
    wr_set a := Assn.list C.cfgP C.cfgList * Assn.list C.stateP [st'.seedPtr, st'.localPtr, st'.fwdPtr]
    wr_set b := Assn.queue C.nodeQ C.qCap st'.qHd (st'.Q.map Prod.fst) *
      Assn.queue C.edgeQ C.qCap st'.qHd (st'.Q.map Prod.snd) *
      (C.outPairP ↦ st'.outPair0) * (C.outPairP + 1 ↦ st'.outPair1) *
      Assn.list C.descTableP st'.descTable * Assn.list C.fwdTableP st'.fwdTable *
      Assn.list C.reverseP st'.reverse * connChipRegistryAssn st'.S st'.locals st'.S.nodeNext *
      Assn.list C.emP (List.replicate (2 * (C.m + 1)) 0) *
      Assn.list C.emAP (List.replicate (2 * (C.m + 1)) 0) *
      Assn.list C.cntP (List.replicate (C.s + 2) 0) *
      (C.seedOutP ↦ st'.seedOut0) * (C.seedOutP + 1 ↦ st'.seedOut1) *
      Assn.tank st'.seedPtr st'.seedRem * Assn.tank st'.localPtr st'.localRem *
      Assn.tank st'.fwdPtr st'.fwdRem * Assn.list C.cArBufP st'.cArBuf *
      Assn.list C.vOutP st'.vOut * Assn.list C.bdOutP st'.bdOut *
      Assn.list C.gBdOutP st'.gBdOut * Assn.list C.touchedP st'.touched *
      Assn.list C.mapOutP st'.mapOut *
      (C.scratchHdrP ↦ st'.sh0) * (C.scratchHdrP + 1 ↦ st'.sh1) *
      (C.scratchHdrP + 2 ↦ st'.sh2) * (C.scratchHdrP + 3 ↦ st'.sh3) *
      (C.scratchHdrP + 4 ↦ st'.sh4) * (C.scratchHdrP + 5 ↦ st'.sh5)
    have hL :
        Assn.list C.cfgP C.cfgList *
        Assn.list C.stateP [st'.seedPtr, st'.localPtr, st'.fwdPtr] *
        sbdAssn C.L st'.S *
        Assn.queue C.nodeQ C.qCap st'.qHd (st'.Q.map Prod.fst) *
        Assn.queue C.edgeQ C.qCap st'.qHd (st'.Q.map Prod.snd) *
        (C.outPairP ↦ st'.outPair0) * (C.outPairP + 1 ↦ st'.outPair1) *
        Assn.list C.descTableP st'.descTable *
        Assn.list C.fwdTableP st'.fwdTable *
        Assn.list C.reverseP st'.reverse *
        connChipRegistryAssn st'.S st'.locals st'.S.nodeNext *
        Assn.list C.emP (List.replicate (2 * (C.m + 1)) 0) *
        Assn.list C.emAP (List.replicate (2 * (C.m + 1)) 0) *
        Assn.list C.cntP (List.replicate (C.s + 2) 0) *
        (C.seedOutP ↦ st'.seedOut0) * (C.seedOutP + 1 ↦ st'.seedOut1) *
        Assn.tank st'.seedPtr st'.seedRem *
        Assn.tank st'.localPtr st'.localRem *
        Assn.tank st'.fwdPtr st'.fwdRem *
        Assn.list C.cArBufP st'.cArBuf *
        Assn.list C.vOutP st'.vOut *
        Assn.list C.bdOutP st'.bdOut *
        Assn.list C.gBdOutP st'.gBdOut *
        Assn.list C.touchedP st'.touched *
        Assn.list C.mapOutP st'.mapOut *
        (C.scratchHdrP ↦ st'.sh0) * (C.scratchHdrP + 1 ↦ st'.sh1) *
        (C.scratchHdrP + 2 ↦ st'.sh2) * (C.scratchHdrP + 3 ↦ st'.sh3) *
        (C.scratchHdrP + 4 ↦ st'.sh4) * (C.scratchHdrP + 5 ↦ st'.sh5) =
        a * sbdAssn C.L st'.S * b := by
      dsimp only [a, b]; simp only [mul_assoc]
    have hR :
        sbdAssn C.L st'.S *
        (Assn.list C.cfgP C.cfgList *
        Assn.list C.stateP [st'.seedPtr, st'.localPtr, st'.fwdPtr] *
        Assn.queue C.nodeQ C.qCap st'.qHd (st'.Q.map Prod.fst) *
        Assn.queue C.edgeQ C.qCap st'.qHd (st'.Q.map Prod.snd) *
        (C.outPairP ↦ st'.outPair0) * (C.outPairP + 1 ↦ st'.outPair1) *
        Assn.list C.descTableP st'.descTable *
        Assn.list C.fwdTableP st'.fwdTable *
        Assn.list C.reverseP st'.reverse *
        connChipRegistryAssn st'.S st'.locals st'.S.nodeNext *
        Assn.list C.emP (List.replicate (2 * (C.m + 1)) 0) *
        Assn.list C.emAP (List.replicate (2 * (C.m + 1)) 0) *
        Assn.list C.cntP (List.replicate (C.s + 2) 0) *
        (C.seedOutP ↦ st'.seedOut0) * (C.seedOutP + 1 ↦ st'.seedOut1) *
        Assn.tank st'.seedPtr st'.seedRem *
        Assn.tank st'.localPtr st'.localRem *
        Assn.tank st'.fwdPtr st'.fwdRem *
        Assn.list C.cArBufP st'.cArBuf *
        Assn.list C.vOutP st'.vOut *
        Assn.list C.bdOutP st'.bdOut *
        Assn.list C.gBdOutP st'.gBdOut *
        Assn.list C.touchedP st'.touched *
        Assn.list C.mapOutP st'.mapOut *
        (C.scratchHdrP ↦ st'.sh0) * (C.scratchHdrP + 1 ↦ st'.sh1) *
        (C.scratchHdrP + 2 ↦ st'.sh2) * (C.scratchHdrP + 3 ↦ st'.sh3) *
        (C.scratchHdrP + 4 ↦ st'.sh4) * (C.scratchHdrP + 5 ↦ st'.sh5)) =
        sbdAssn C.L st'.S * (a * b) := by
      dsimp only [a, b]; simp only [mul_assoc]
    rw [hL, hR]; ac_rfl
  rw [hsplit]
  exact Assn.mul_le_mul_of_le le_rfl hrest_nd.le_gc

/-- Helper: `connChipRegistryAssn` on the initial star (only node `0` is active internal) equals
`hgAssn copyL copy * Assn.list fwd0P F0`. -/
lemma connChipRegistryAssn_initial_star {S0 : SBDState} {E0 : ConnChipLocalEntry}
    (hN : 0 < S0.nodeNext)
    (h0 : S0.nActive.getD 0 0 = 1 ∧ S0.nIsLeaf.getD 0 0 = 0)
    (hRest : ∀ u, 0 < u → u < S0.nodeNext → ¬ (S0.nActive.getD u 0 = 1 ∧ S0.nIsLeaf.getD u 0 = 0)) :
    hgAssn E0.L E0.S * Assn.list E0.fwdP E0.F =
      connChipRegistryAssn S0 (fun _ => E0) S0.nodeNext := by
  have haux : ∀ k, 1 ≤ k → k ≤ S0.nodeNext →
      connChipRegistryAssn S0 (fun _ => E0) k = hgAssn E0.L E0.S * Assn.list E0.fwdP E0.F := by
    intro k hk1 hkle
    induction k with
    | zero => wr_omega
    | succ k ih =>
      unfold connChipRegistryAssn
      by_cases hk0 : k = 0
      · subst hk0
        rw [connChipRegistryAssn, ite_eq_left h0, one_mul]
      · rw [ih (by wr_omega) (by wr_omega), ite_eq_right (hRest k (by wr_omega) (by wr_omega)), mul_one]
  exact (haux S0.nodeNext hN le_rfl).symm

/-- Helper: `affList (List.replicate (2*(m+1)) 0) 1 0 1 0 m` has `take m = List.range m`. -/
lemma affList_identity_take (m len : ℕ) (hle : m ≤ len) :
    (affList (List.replicate len 0) 1 0 1 0 m).take m = List.range m := by
  apply List.ext_getElem
  · rw [List.length_take, length_affList, List.length_replicate, List.length_range, Nat.min_eq_left hle]
  · intro i h1 h2
    rw [List.getElem_take, List.getElem_range]
    have hi : i < m := by rw [List.length_range] at h2; exact h2
    rw [← List.getD_eq_getElem _ 0 (by rw [length_affList, List.length_replicate]; wr_omega)]
    exact connChipInitLabels_getD (by rw [List.length_replicate]; exact hle) hi

lemma list_3_open (p a b c : ℕ) :
    Assn.list p [a, b, c] = (p ↦ a) * (p + 1 ↦ b) * (p + 2 ↦ c) := by
  simp only [Assn.list, mul_one, mul_assoc]

lemma list_rep_3_eq (p : ℕ) : Assn.list p (List.replicate 3 0) = Assn.list p [0, 0, 0] := rfl

/-- Separation-logic disjointness of two adjacent lists of the same length `n` starting at `p` and
`p + cap` forces `n ≤ cap`. -/
private lemma list_mul_list_len_le {p cap : ℕ} {xs ys : List ℕ} (hlen : xs.length = ys.length) :
    Assn.list p xs * Assn.list (p + cap) ys ≤
      ⌜xs.length ≤ cap⌝ * (Assn.list p xs * Assn.list (p + cap) ys) := by
  intro h c ⟨h1, h2, c1, c2, hdisj, hun, hEq, hA, hB⟩
  have hle : xs.length ≤ cap := by
    by_contra hgt
    push Not at hgt
    have hmem_list : ∀ {a : ℕ} {ls : List ℕ} {hm : Heap} {cm : ℤ},
        Assn.list a ls hm cm → ∀ i < ls.length, hm (a + i) ≠ none := by
      intro a ls
      induction ls generalizing a with
      | nil => intro _ _ _ i hi; simp at hi
      | cons x rest ih =>
        intro hm cm hL i hi
        rcases hL with ⟨ha, hb, ca, cb, _, hun', _, hpts, hrest⟩
        cases i with
        | zero =>
          rcases hpts with ⟨rfl, _⟩
          rw [Nat.add_zero, hun']
          simp [Heap.union, Heap.single]
        | succ i =>
          have h1 := ih hrest i (by simpa using hi)
          have hadd : a + (i + 1) = (a + 1) + i := by wr_omega
          rw [hadd, hun']
          simp only [Heap.union]
          cases hha : ha ((a + 1) + i) with
          | none => exact h1
          | some v => simp
    have h1_in : h1 (p + cap) ≠ none := hmem_list hA cap hgt
    have h2_in : h2 (p + cap) ≠ none := by
      simpa only [Nat.add_zero] using hmem_list hB 0 (by wr_omega)
    exact (hdisj (p + cap)).elim h1_in h2_in
  have hun_e : h = Heap.empty.union h := by ext a; simp [Heap.union, Heap.empty]
  exact ⟨Heap.empty, h, 0, c, Heap.disjoint_empty_left h, hun_e, by wr_omega,
    ⟨hle, rfl, rfl⟩, ⟨h1, h2, c1, c2, hdisj, hun, hEq, hA, hB⟩⟩

/-- Capacity bounds recovered from separation-logic disjointness, for a store whose `gMark` array
is shared (`mkSBDLayoutG`). -/
lemma sbdAssn_mkSBDLayoutG_caps_le {h capN capTE capA capV capE capI g : ℕ}
    {S : SBDState} (hSV : S.StructValid) :
    sbdAssn (mkSBDLayoutG h capN capTE capA capV capE capI g) S ≤
      ⌜S.capA ≤ capA ∧ S.hg.capV ≤ capV ∧ S.hg.capE ≤ capE ∧ S.hg.capI ≤ capI⌝ *
      sbdAssn (mkSBDLayoutG h capN capTE capA capV capE capI g) S := by
  let L := mkSBDLayoutG h capN capTE capA capV capE capI g
  have extract : ∀ {P Q R : Assn} {p : Prop}, (Q ≤ ⌜p⌝ * Q) → (P = Q * R) → P ≤ ⌜p⌝ * P := by
    intro P Q R p hQ hP
    rw [hP]
    calc Q * R ≤ (⌜p⌝ * Q) * R := Assn.mul_le_mul_of_le hQ le_rfl
      _ = ⌜p⌝ * (Q * R) := by rw [mul_assoc]
  have hA_le : sbdAssn L S ≤ ⌜S.capA ≤ capA⌝ * sbdAssn L S := by
    have h1 := list_mul_list_len_le (p := L.aVertP) (cap := capA) (xs := S.aVert) (ys := S.aNext)
      (by rw [hSV.len_aVert, hSV.len_aNext])
    rw [hSV.len_aVert] at h1
    have haddr : L.aVertP + capA = L.aNextP := rfl
    rw [haddr] at h1
    wr_set R := Assn.list L.descP L.descList * Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
      sbdNodeAssn L S * sbdEdgeAssn L S * sbdArenaAssn L S
    refine extract (R := R) h1 ?_
    unfold sbdAssn sbdAdhAssn; dsimp only [R]; ac_rfl
  have hV_le : sbdAssn L S ≤ ⌜S.hg.capV ≤ capV⌝ * sbdAssn L S := by
    have h1 := list_mul_list_len_le (p := L.hgL.vDegP) (cap := capV) (xs := S.hg.vDeg) (ys := S.hg.vIncHead)
      (by rw [hSV.hg_valid.len_vDeg, hSV.hg_valid.len_vIncHead])
    rw [hSV.hg_valid.len_vDeg] at h1
    have haddr : L.hgL.vDegP + capV = L.hgL.vIncHeadP := rfl
    rw [haddr] at h1
    have hhg : hgAssn L.hgL S.hg ≤ ⌜S.hg.capV ≤ capV⌝ * hgAssn L.hgL S.hg := by
      wr_set R := Assn.list L.hgL.descP L.hgL.descList *
        Assn.list L.hgL.hdrP [S.hg.edgeNext, S.hg.incNext, S.hg.numEdges, S.hg.totalInc] *
        Assn.list L.hgL.vMarkP S.hg.vMark * Assn.list L.hgL.eActiveP S.hg.eActive *
        Assn.list L.hgL.eSizeP S.hg.eSize * Assn.list L.hgL.eIncHeadP S.hg.eIncHead *
        Assn.list L.hgL.eMarkP S.hg.eMark * Assn.list L.hgL.incVP S.hg.incV *
        Assn.list L.hgL.incEP S.hg.incE * Assn.list L.hgL.viPrevP S.hg.viPrev *
        Assn.list L.hgL.viNextP S.hg.viNext * Assn.list L.hgL.eiNextP S.hg.eiNext
      refine extract (R := R) h1 ?_
      unfold hgAssn; dsimp only [R]; ac_rfl
    wr_set R := Assn.list L.descP L.descList * Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
      sbdNodeAssn L S * sbdEdgeAssn L S * sbdAdhAssn L S *
      Assn.list L.vGlobP S.vGlob * Assn.list L.eToHP S.eToH * Assn.list L.gMarkP S.gMark
    refine extract (R := R) hhg ?_
    unfold sbdAssn sbdArenaAssn; dsimp only [R]; ac_rfl
  have hE_le : sbdAssn L S ≤ ⌜S.hg.capE ≤ capE⌝ * sbdAssn L S := by
    have h1 := list_mul_list_len_le (p := L.hgL.eActiveP) (cap := capE) (xs := S.hg.eActive) (ys := S.hg.eSize)
      (by rw [hSV.hg_valid.len_eActive, hSV.hg_valid.len_eSize])
    rw [hSV.hg_valid.len_eActive] at h1
    have haddr : L.hgL.eActiveP + capE = L.hgL.eSizeP := rfl
    rw [haddr] at h1
    have hhg : hgAssn L.hgL S.hg ≤ ⌜S.hg.capE ≤ capE⌝ * hgAssn L.hgL S.hg := by
      wr_set R := Assn.list L.hgL.descP L.hgL.descList *
        Assn.list L.hgL.hdrP [S.hg.edgeNext, S.hg.incNext, S.hg.numEdges, S.hg.totalInc] *
        Assn.list L.hgL.vDegP S.hg.vDeg * Assn.list L.hgL.vIncHeadP S.hg.vIncHead *
        Assn.list L.hgL.vMarkP S.hg.vMark * Assn.list L.hgL.eIncHeadP S.hg.eIncHead *
        Assn.list L.hgL.eMarkP S.hg.eMark * Assn.list L.hgL.incVP S.hg.incV *
        Assn.list L.hgL.incEP S.hg.incE * Assn.list L.hgL.viPrevP S.hg.viPrev *
        Assn.list L.hgL.viNextP S.hg.viNext * Assn.list L.hgL.eiNextP S.hg.eiNext
      refine extract (R := R) h1 ?_
      unfold hgAssn; dsimp only [R]; ac_rfl
    wr_set R := Assn.list L.descP L.descList * Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
      sbdNodeAssn L S * sbdEdgeAssn L S * sbdAdhAssn L S *
      Assn.list L.vGlobP S.vGlob * Assn.list L.eToHP S.eToH * Assn.list L.gMarkP S.gMark
    refine extract (R := R) hhg ?_
    unfold sbdAssn sbdArenaAssn; dsimp only [R]; ac_rfl
  have hI_le : sbdAssn L S ≤ ⌜S.hg.capI ≤ capI⌝ * sbdAssn L S := by
    have h1 := list_mul_list_len_le (p := L.hgL.incVP) (cap := capI) (xs := S.hg.incV) (ys := S.hg.incE)
      (by rw [hSV.hg_valid.len_incV, hSV.hg_valid.len_incE])
    rw [hSV.hg_valid.len_incV] at h1
    have haddr : L.hgL.incVP + capI = L.hgL.incEP := rfl
    rw [haddr] at h1
    have hhg : hgAssn L.hgL S.hg ≤ ⌜S.hg.capI ≤ capI⌝ * hgAssn L.hgL S.hg := by
      wr_set R := Assn.list L.hgL.descP L.hgL.descList *
        Assn.list L.hgL.hdrP [S.hg.edgeNext, S.hg.incNext, S.hg.numEdges, S.hg.totalInc] *
        Assn.list L.hgL.vDegP S.hg.vDeg * Assn.list L.hgL.vIncHeadP S.hg.vIncHead *
        Assn.list L.hgL.vMarkP S.hg.vMark * Assn.list L.hgL.eActiveP S.hg.eActive *
        Assn.list L.hgL.eSizeP S.hg.eSize * Assn.list L.hgL.eIncHeadP S.hg.eIncHead *
        Assn.list L.hgL.eMarkP S.hg.eMark * Assn.list L.hgL.viPrevP S.hg.viPrev *
        Assn.list L.hgL.viNextP S.hg.viNext * Assn.list L.hgL.eiNextP S.hg.eiNext
      refine extract (R := R) h1 ?_
      unfold hgAssn; dsimp only [R]; ac_rfl
    wr_set R := Assn.list L.descP L.descList * Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
      sbdNodeAssn L S * sbdEdgeAssn L S * sbdAdhAssn L S *
      Assn.list L.vGlobP S.vGlob * Assn.list L.eToHP S.eToH * Assn.list L.gMarkP S.gMark
    refine extract (R := R) hhg ?_
    unfold sbdAssn sbdArenaAssn; dsimp only [R]; ac_rfl
  have comb : ∀ {P : Assn} {p q : Prop}, (P ≤ ⌜p⌝ * P) → (P ≤ ⌜q⌝ * P) → P ≤ ⌜p ∧ q⌝ * P := by
    intro P p q hp hq h c hP
    have hp' := hp h c hP
    have hq' := hq h c hP
    rcases hp' with ⟨h1, h2, c1, c2, _, _, _, ⟨hpv, _, _⟩, _⟩
    rcases hq' with ⟨h3, h4, c3, c4, _, _, _, ⟨hqv, _, _⟩, _⟩
    have hun_e : h = Heap.empty.union h := by ext a; simp [Heap.union, Heap.empty]
    exact ⟨Heap.empty, h, 0, c, Heap.disjoint_empty_left h, hun_e, by wr_omega,
      ⟨⟨hpv, hqv⟩, rfl, rfl⟩, hP⟩
  exact comb hA_le (comb hV_le (comb hE_le hI_le))

end MinorDecomp
