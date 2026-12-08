module

public import MinorDecomp.Lean.SBDTreeMath
import MinorDecomp.Wram.FastArithHook

/-!
# Edge contraction on dynamic superbranch decompositions (Korhonen, Lemma 8.1)

This file implements and verifies **Korhonen, Lemma 8.1 (`lem:superbdcontractalgo`)** from
*Linear-Time Algorithms for `k`-Edge-Connected Components, `k`-Lean Tree Decompositions, and More*,
arXiv:2411.02658v1, Section 8.2:

* `sbdMarkEdgeGlob`: mark the global vertices of an arena hyperedge `he` into `gMark` and record
  them in a scratch buffer `touched`, in `O(|V(he)| + 1)`.
* `sbdClearGlobMarks`: reset all `gMark` entries listed in `touched[0..tLen-1]` back to `0`, in
  `O(tLen + 1)`.
* `sbdCopyEdgeGlob`: copy an arena hyperedge `heSrc` into a fresh empty hyperedge `heDst` in the
  same arena, mapping each vertex through `gMark` and allocating fresh local arena vertices `< vNext`
  for newly encountered global vertices, in `O(|V(heSrc)| + 1)`.
* `IsContractedState`: the relation between the state before and after the contraction of an
  internal edge `te = (u, v)`. The theorem `isContractedState_valid`, in `SBDContractValid.lean`,
  shows that it gives `S'.Valid G`, `S'.ValidAdh G`, and `SuperbranchDecomp.IsContractedOf`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

private lemma hgAssn_unfold (L : HGLayout) (S : HGState) :
    hgAssn L S =
      Assn.list L.descP [L.hdrP, L.vDegP, L.vIncHeadP, L.vMarkP,
        L.eActiveP, L.eSizeP, L.eIncHeadP, L.eMarkP,
        L.incVP, L.incEP, L.viPrevP, L.viNextP, L.eiNextP] *
      Assn.list L.hdrP [S.edgeNext, S.incNext, S.numEdges, S.totalInc] *
      Assn.list L.vDegP S.vDeg * Assn.list L.vIncHeadP S.vIncHead * Assn.list L.vMarkP S.vMark *
      Assn.list L.eActiveP S.eActive * Assn.list L.eSizeP S.eSize *
      Assn.list L.eIncHeadP S.eIncHead * Assn.list L.eMarkP S.eMark *
      Assn.list L.incVP S.incV * Assn.list L.incEP S.incE *
      Assn.list L.viPrevP S.viPrev * Assn.list L.viNextP S.viNext *
      Assn.list L.eiNextP S.eiNext := rfl

/-! ## Helper 1: `sbdMarkEdgeGlob` (`O(|V(he)| + 1)`) -/

/-- Mark every vertex `lv ∈ V(he)` by setting `gMark[vGlob[lv]] := lv + 1` and recording
`vGlob[lv]` into `touched[tLen..]`. Returns the updated `tLen`. -/
wram_def sbdMarkEdgeGlob (hgDescP, vGlobP, gMarkP, touchedP, he, tLen) {
  eIncHeadP := mem[hgDescP + 6]
  incVP := mem[hgDescP + 8]
  eiNextP := mem[hgDescP + 12]
  cur := mem[eIncHeadP + he]
  while 0 < cur {
    lv := mem[incVP + cur]
    gx := mem[vGlobP + lv]
    mem[gMarkP + gx] := lv + 1
    mem[touchedP + tLen] := gx
    tLen := tLen + 1
    cur := mem[eiNextP + cur]
  }
  return tLen
}

def sbdMarkEdgeGlobSpec (w : ℕ) :
    Spec (HGLayout × HGState × List ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (L, S, vGlob, gMark, touched, he, tLen) args =>
    ⨆ (vgP : ℕ) (gmP : ℕ) (tcP : ℕ),
      ⌜args = [L.descP, vgP, gmP, tcP, he, tLen] ∧
        S.Valid ∧ he ∈ S.toHGraph.edges ∧
        vGlob.length = S.capV ∧
        (∀ lv ∈ S.toHGraph.inc he, vGlob.getD lv 0 < gMark.length) ∧
        (∀ lv₁ ∈ S.toHGraph.inc he, ∀ lv₂ ∈ S.toHGraph.inc he,
          vGlob.getD lv₁ 0 = vGlob.getD lv₂ 0 → lv₁ = lv₂) ∧
        (∀ lv ∈ S.toHGraph.inc he, lv + 1 < 2 ^ w) ∧
        tLen + (S.toHGraph.inc he).card ≤ touched.length ∧
        tLen + (S.toHGraph.inc he).card < 2 ^ w ∧
        L.descP + 13 < 2 ^ w ∧ L.eIncHeadP + S.capE < 2 ^ w ∧
        L.incVP + S.capI < 2 ^ w ∧ L.eiNextP + S.capI < 2 ^ w ∧
        vgP + vGlob.length < 2 ^ w ∧ gmP + gMark.length < 2 ^ w ∧
        tcP + touched.length < 2 ^ w⌝ *
      hgAssn L S * Assn.list vgP vGlob * Assn.list gmP gMark * Assn.list tcP touched
  post := fun (L, S, vGlob, gMark, touched, he, tLen) args r =>
    ⨆ (vgP : ℕ) (gmP : ℕ) (tcP : ℕ) (gMark' : List ℕ) (touched' : List ℕ),
      ⌜args = [L.descP, vgP, gmP, tcP, he, tLen] ∧
        r = tLen + (S.toHGraph.inc he).card ∧
        gMark'.length = gMark.length ∧ touched'.length = touched.length ∧
        (∀ lv ∈ S.toHGraph.inc he, gMark'.getD (vGlob.getD lv 0) 0 = lv + 1) ∧
        (∀ gx, (∀ lv ∈ S.toHGraph.inc he, vGlob.getD lv 0 ≠ gx) →
          gMark'.getD gx 0 = gMark.getD gx 0) ∧
        (∀ i < tLen, touched'.getD i 0 = touched.getD i 0) ∧
        (∀ i, tLen ≤ i → i < tLen + (S.toHGraph.inc he).card →
          touched'.getD i 0 < gMark.length ∧
          ∃ lv ∈ S.toHGraph.inc he, vGlob.getD lv 0 = touched'.getD i 0) ∧
        (∀ lv ∈ S.toHGraph.inc he, ∃ i, tLen ≤ i ∧ i < tLen + (S.toHGraph.inc he).card ∧
          touched'.getD i 0 = vGlob.getD lv 0)⌝ *
      hgAssn L S * Assn.list vgP vGlob * Assn.list gmP gMark' * Assn.list tcP touched'

private structure MarkGlobInv (S : HGState) (vGlob gMark touched : List ℕ) (he tLen : ℕ)
    (done rem gM tc : List ℕ) : Prop where
  split : S.eSlots he = done ++ rem
  lenGM : gM.length = gMark.length
  lenTC : tc.length = touched.length
  marked : ∀ s ∈ done, gM.getD (vGlob.getD (S.incV.getD s 0) 0) 0 = S.incV.getD s 0 + 1
  unmarked : ∀ gx, (∀ s ∈ done, vGlob.getD (S.incV.getD s 0) 0 ≠ gx) →
    gM.getD gx 0 = gMark.getD gx 0
  tc_old : ∀ i < tLen, tc.getD i 0 = touched.getD i 0
  tc_new : ∀ i (hi : i < done.length),
    tc.getD (tLen + i) 0 = vGlob.getD (S.incV.getD done[i] 0) 0

theorem sbdMarkEdgeGlob_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some sbdMarkEdgeGlob) :
    Meets w p f ((sbdMarkEdgeGlobSpec w).withCost fun x _ =>
      80 * (x.2.1.toHGraph.inc x.2.2.2.2.2.1).card + 80) := by
  sep_enter ⟨L, S, vGlob, gMark, touched, he, tLen⟩
    with hV hhe hvgLen hvgB hvgInj hlvW htcCap htcW hdesc heH hiV heiN hvgP hgmP htcP
  have ⟨hhe_lt, hhe_act⟩ := hV.mem_edges_iff.mp hhe
  have hhe_cap : he < S.capE := lt_of_lt_of_le hhe_lt hV.edgeNext_le
  have ⟨hsll, hsz, hnd_v, hprops⟩ := (hV.eSLL he hhe_cap).1 hhe_act
  have hcard_eq : (S.toHGraph.inc he).card = (S.eSlots he).length := by
    simp only [HGState.toHGraph]
    rw [List.toFinset_card_of_nodup hnd_v, List.length_map]
  have hmem_inc : ∀ s ∈ S.eSlots he, S.incV.getD s 0 ∈ S.toHGraph.inc he := fun s hs => by
    simp only [HGState.toHGraph, List.mem_toFinset, List.mem_map]; exact ⟨s, hs, rfl⟩
  sep_apply (hgAssn_unfold L S)
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP)
  sep_step; sep_step; sep_step
  have hlen_eH := hV.len_eIncHead
  have hhd_g : S.eIncHead[he]'(by wr_omega) = S.eIncHead.getD he 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega)]; rfl
  sep_step
  rw [hhd_g, hsll.head_eq] at hcur; subst hcur
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP).symm
  -- Registers: [hgDescP, vGlobP, gMarkP, touchedP, he, tLen, eIncHeadP, incVP, eiNextP, cur, lv, gx]
  sep_while (fun (q : List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
    (⟨[L.descP, vgP, gmP, tcP, he, tLen + q.1.length, L.eIncHeadP, L.incVP, L.eiNextP,
       q.2.1.headD 0, q.2.2.2.2.1, q.2.2.2.2.2],
      MarkGlobInv S vGlob gMark touched he tLen q.1 q.2.1 q.2.2.1 q.2.2.2.1,
      80 * q.2.1.length + 30,
      [Assn.list L.descP [L.hdrP, L.vDegP, L.vIncHeadP, L.vMarkP,
        L.eActiveP, L.eSizeP, L.eIncHeadP, L.eMarkP,
        L.incVP, L.incEP, L.viPrevP, L.viNextP, L.eiNextP],
        Assn.list L.hdrP [S.edgeNext, S.incNext, S.numEdges, S.totalInc],
        Assn.list L.vDegP S.vDeg, Assn.list L.vIncHeadP S.vIncHead, Assn.list L.vMarkP S.vMark,
        Assn.list L.eActiveP S.eActive, Assn.list L.eSizeP S.eSize, Assn.list L.eIncHeadP S.eIncHead,
        Assn.list L.eMarkP S.eMark, Assn.list L.incVP S.incV, Assn.list L.incEP S.incE,
        Assn.list L.viPrevP S.viPrev, Assn.list L.viNextP S.viNext, Assn.list L.eiNextP S.eiNext,
        Assn.list vgP vGlob, Assn.list gmP q.2.2.1, Assn.list tcP q.2.2.2.1]⟩ : SInv))
    (fun q => q.2.1.length)
    from ([], S.eSlots he, gMark, touched, 0, 0)
    with ⟨done, rem, gM, tc, lv_r, gx_r⟩
  · cases rem with
    | nil => simp [List.headD] at hcond
    | cons s rest =>
      dsimp only [List.headD] at hcond ⊢
      have hs_mem : s ∈ S.eSlots he := by rw [hinv.split]; simp
      have hs_b := hsll.bounds s hs_mem
      have hs_ltI : s < S.capI := lt_of_lt_of_le hs_b.2 hV.incNext_le
      have hlv_mem : S.incV.getD s 0 ∈ S.toHGraph.inc he := hmem_inc s hs_mem
      have hlv_ltV : S.incV.getD s 0 < S.capV := (hprops s hs_mem).2
      have hgx_lt : vGlob.getD (S.incV.getD s 0) 0 < gM.length := by
        rw [hinv.lenGM]; exact hvgB _ hlv_mem
      have hlen_sum : done.length + (rest.length + 1) = (S.eSlots he).length := by
        have := congrArg List.length hinv.split; simp at this; wr_omega
      have htc_lt : tLen + done.length < tc.length := by rw [hinv.lenTC]; wr_omega
      have hlen_incV := hV.len_incV
      have hlen_eiN := hV.len_eiNext
      have hlv_g : S.incV[s]'(by wr_omega) = S.incV.getD s 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega)]; rfl
      have hnx_g : S.eiNext[s]'(by wr_omega) = S.eiNext.getD s 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega)]; rfl
      have hnx_eq : S.eiNext.getD s 0 = rest.headD 0 := by
        cases rest with
        | nil =>
          have hne : S.eSlots he ≠ [] := by rw [hinv.split]; simp
          have hlast : (S.eSlots he).getLast hne = s := by simp [hinv.split]
          rw [← hlast]; exact hsll.last_zero hne
        | cons s' rest' =>
          have hk : done.length + 1 < (S.eSlots he).length := by rw [hinv.split]; simp
          have hst := hsll.step done.length hk
          have h1 : (S.eSlots he)[done.length]'(by wr_omega) = s := by simp [hinv.split]
          have h2 : (S.eSlots he)[done.length + 1]'hk = s' := by
            simp [hinv.split, List.getElem_append_right]
          rw [h1, h2] at hst; exact hst
      sep_step; rw [hlv_g] at hlv; subst hlv
      wr_set lv := S.incV.getD s 0
      have hgx_g : vGlob[lv]'(by rw [hvgLen]; exact hlv_ltV) = vGlob.getD lv 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hvgLen]; exact hlv_ltV)]; rfl
      sep_step; rw [hgx_g]
      wr_set gx := vGlob.getD lv 0
      sep_step; sep_step; sep_step
      sep_step; rw [hnx_g, hnx_eq]
      wr_set gM' := gM.set gx (lv + 1)
      wr_set tc' := tc.set (tLen + done.length) gx
      sep_exists (done ++ [s], rest, gM', tc', lv, gx)
      · refine ⟨by rw [hinv.split]; simp, by simp [gM', hinv.lenGM], by simp [tc', hinv.lenTC], ?_, ?_, ?_, ?_⟩
        · intro x hx
          rw [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · have hx_mem : x ∈ S.eSlots he := by rw [hinv.split]; simp [hx]
            have hne_xs : x ≠ s := by
              have hnd := hsll.nodup; rw [hinv.split, List.nodup_append] at hnd
              exact fun heq => hnd.2.2 x hx s List.mem_cons_self heq
            have hne_v : S.incV.getD x 0 ≠ lv := by
              have hmap := hnd_v; rw [hinv.split, List.map_append, List.map_cons, List.nodup_append] at hmap
              exact fun heq => hmap.2.2 _ (List.mem_map.mpr ⟨x, hx, rfl⟩) _ List.mem_cons_self heq
            have hne_gx : gx ≠ vGlob.getD (S.incV.getD x 0) 0 := fun heq =>
              hne_v (hvgInj _ (hmem_inc x hx_mem) _ hlv_mem heq.symm)
            dsimp only [gM']; rw [hg_getD_set_ne hne_gx]; exact hinv.marked x hx
          · dsimp only [gM']; exact hg_getD_set_self hgx_lt
        · intro gx' hnot
          have hne : gx ≠ gx' := hnot s (by simp)
          dsimp only [gM']; rw [hg_getD_set_ne hne]
          exact hinv.unmarked gx' fun x hx => hnot x (List.mem_append_left _ hx)
        · intro i hi
          dsimp only [tc']; rw [hg_getD_set_ne (by wr_omega)]; exact hinv.tc_old i hi
        · intro i hi
          simp only [List.length_append, List.length_singleton] at hi
          by_cases hil : i < done.length
          · dsimp only [tc']; rw [hg_getD_set_ne (by wr_omega), List.getElem_append_left hil]
            exact hinv.tc_new i hil
          · have hieq : i = done.length := by wr_omega
            subst i
            dsimp only [tc']; rw [hg_getD_set_self htc_lt, List.getElem_append_right (le_refl _)]
            simp [gx, lv]
  · have hnil : rem = [] := by
      cases rem with
      | nil => rfl
      | cons s _ =>
        have := (hsll.bounds s (by rw [hinv.split]; simp)).1
        simp [List.headD] at hcond; wr_omega
    subst hnil
    have hdone_eq : done = S.eSlots he := by simpa using hinv.split.symm
    have hdone_len : done.length = (S.toHGraph.inc he).card := by rw [hdone_eq, hcard_eq]
    have hlenGM := hinv.lenGM
    have hlenTC := hinv.lenTC
    have htc_old := hinv.tc_old
    have hmarked : ∀ lv ∈ S.toHGraph.inc he, gM.getD (vGlob.getD lv 0) 0 = lv + 1 := fun lv hlv => by
      simp only [HGState.toHGraph, List.mem_toFinset, List.mem_map] at hlv
      obtain ⟨s, hs, rfl⟩ := hlv
      exact hinv.marked s (hdone_eq ▸ hs)
    have hunmarked : ∀ gx, (∀ lv ∈ S.toHGraph.inc he, vGlob.getD lv 0 ≠ gx) →
        gM.getD gx 0 = gMark.getD gx 0 := fun gx hnot =>
      hinv.unmarked gx fun s hs => hnot _ (hmem_inc s (hdone_eq ▸ hs))
    have htc_range : ∀ i, tLen ≤ i → i < tLen + (S.toHGraph.inc he).card →
        tc.getD i 0 < gMark.length ∧
        ∃ lv ∈ S.toHGraph.inc he, vGlob.getD lv 0 = tc.getD i 0 := fun i hi1 hi2 => by
      have hj : i - tLen < done.length := by wr_omega
      have h1 := hinv.tc_new (i - tLen) hj
      have hadd : tLen + (i - tLen) = i := by wr_omega
      rw [hadd] at h1
      have hs_mem : done[i - tLen]'hj ∈ S.eSlots he := hdone_eq ▸ List.getElem_mem hj
      exact ⟨by rw [h1]; exact hvgB _ (hmem_inc _ hs_mem),
             S.incV.getD done[i - tLen] 0, hmem_inc _ hs_mem, h1.symm⟩
    have htc_cov : ∀ lv ∈ S.toHGraph.inc he, ∃ i, tLen ≤ i ∧ i < tLen + (S.toHGraph.inc he).card ∧
        tc.getD i 0 = vGlob.getD lv 0 := fun lv hlv => by
      simp only [HGState.toHGraph, List.mem_toFinset, List.mem_map] at hlv
      obtain ⟨s, hs, rfl⟩ := hlv
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hdone_eq ▸ hs)
      exact ⟨tLen + j, by wr_omega, by wr_omega, hinv.tc_new j hj⟩
    sep_apply (hgAssn_unfold L S).symm
    sep_run
  · refine ⟨by simp, rfl, rfl, fun _ h => (List.not_mem_nil h).elim, fun _ _ => rfl,
      fun _ _ => rfl, fun _ hi => by simp at hi⟩

/-! ## Helper 2: `sbdClearGlobMarks` (`O(tLen + 1)`) -/

/-- Clear `gMark[touched[i]] := 0` for all `i < tLen`, in `O(tLen + 1)`. -/
wram_def sbdClearGlobMarks (gMarkP, touchedP, tLen) {
  i := 0
  while i < tLen {
    gx := mem[touchedP + i]
    mem[gMarkP + gx] := 0
    i := i + 1
  }
  return 0
}

def sbdClearGlobMarksSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun (gMark, touched, tLen) args =>
    ⨆ (gmP : ℕ) (tcP : ℕ),
      ⌜args = [gmP, tcP, tLen] ∧
        tLen ≤ touched.length ∧ tLen + 1 < 2 ^ w ∧
        (∀ i < tLen, touched.getD i 0 < gMark.length) ∧
        (∀ gx < gMark.length, gMark.getD gx 0 ≠ 0 → ∃ i < tLen, touched.getD i 0 = gx) ∧
        gmP + gMark.length < 2 ^ w ∧ tcP + touched.length < 2 ^ w⌝ *
      Assn.list gmP gMark * Assn.list tcP touched
  post := fun (gMark, touched, tLen) args r =>
    ⨆ (gmP : ℕ) (tcP : ℕ),
      ⌜args = [gmP, tcP, tLen] ∧ r = 0⌝ *
      Assn.list gmP (List.replicate gMark.length 0) * Assn.list tcP touched

private structure ClearGlobInv (gMark touched : List ℕ) (tLen i : ℕ) (gM : List ℕ) : Prop where
  hi : i ≤ tLen
  lenGM : gM.length = gMark.length
  cleared : ∀ j < i, gM.getD (touched.getD j 0) 0 = 0
  other : ∀ gx < gMark.length, gM.getD gx 0 ≠ 0 → ∃ j, i ≤ j ∧ j < tLen ∧ touched.getD j 0 = gx

theorem sbdClearGlobMarks_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some sbdClearGlobMarks) :
    Meets w p f ((sbdClearGlobMarksSpec w).withCost fun x _ => 45 * x.2.2 + 30) := by
  sep_enter ⟨gMark, touched, tLen⟩ with htLen htW htcB hnz hgmP htcP
  sep_step
  -- Registers: [gMarkP, touchedP, tLen, i, gx]
  sep_while (fun (q : ℕ × List ℕ × ℕ) =>
    (⟨[gmP, tcP, tLen, q.1, q.2.2],
      ClearGlobInv gMark touched tLen q.1 q.2.1,
      45 * (tLen - q.1) + 15,
      [Assn.list gmP q.2.1, Assn.list tcP touched]⟩ : SInv))
    (fun q => tLen - q.1)
    from (0, gMark, 0)
    with ⟨i, gM, gx_r⟩
  · have hi_tc : i < touched.length := by wr_omega
    have hgx_lt : touched.getD i 0 < gM.length := by rw [hinv.lenGM]; exact htcB i hcond
    have hgx_g : touched.getD i 0 = touched[i]'hi_tc := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_tc]; rfl
    sep_step; rw [← hgx_g]
    sep_step; sep_step
    · refine ⟨by wr_omega, by simp [hinv.lenGM], ?_, ?_⟩
      · intro j hj
        by_cases hji : j = i
        · subst j; exact hg_getD_set_self hgx_lt
        · by_cases heq : touched.getD i 0 = touched.getD j 0
          · rw [← heq]; exact hg_getD_set_self hgx_lt
          · rw [hg_getD_set_ne heq]; exact hinv.cleared j (by wr_omega)
      · intro gx hgx hne
        by_cases heq : touched.getD i 0 = gx
        · rw [← heq, hg_getD_set_self hgx_lt] at hne; exact (hne rfl).elim
        · rw [hg_getD_set_ne heq] at hne
          obtain ⟨j, hj1, hj2, hj3⟩ := hinv.other gx hgx hne
          have hji : j ≠ i := fun h => heq (h ▸ hj3)
          exact ⟨j, by wr_omega, hj2, hj3⟩
  · have hieq : i = tLen := by have := hinv.hi; wr_omega
    subst i
    have hzero : gM = List.replicate gMark.length 0 := by
      apply List.ext_getElem (by rw [hinv.lenGM, List.length_replicate])
      intro gx h1 h2
      rw [List.getElem_replicate]
      by_contra hne
      have hget : gM.getD gx 0 ≠ 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; exact hne
      have hlgm := hinv.lenGM
      obtain ⟨j, hj1, hj2, _⟩ := hinv.other gx (by wr_omega) hget
      wr_omega
    rw [hzero]
    sep_run
  · refine ⟨Nat.zero_le _, rfl, fun _ hj => by wr_omega, fun gx hgx hne => ?_⟩
    obtain ⟨j, hj, hj2⟩ := hnz gx hgx hne
    exact ⟨j, Nat.zero_le _, hj, hj2⟩

/-! ## Helper 3: `sbdCopyEdgeGlob` (`O(|V(heSrc)| + 1)`) -/

/-- Copy every vertex of `heSrc` into empty edge `heDst` (`heDst ≠ heSrc`) in the same arena,
mapping global vertices through `gMark` (and allocating fresh arena vertices `lv := vNext++` with
`vGlob[lv] := gx`, `gMark[gx] := lv + 1`, `touched[tLen++] := gx` when `gMark[gx] = 0`).
Writes `[vNext', tLen']` at `out2P` and returns `0`. -/
wram_def sbdCopyEdgeGlob (addIncP : ℕ)
    (hgDescP, vGlobP, gMarkP, touchedP, heSrc, heDst, vNext, tLen, out2P) {
  eIncHeadP := mem[hgDescP + 6]
  incVP := mem[hgDescP + 8]
  eiNextP := mem[hgDescP + 12]
  cur := mem[eIncHeadP + heSrc]
  while 0 < cur {
    lu := mem[incVP + cur]
    nxt := mem[eiNextP + cur]
    gx := mem[vGlobP + lu]
    m := mem[gMarkP + gx]
    if 0 < m {
      lv := m - 1
    } else {
      lv := vNext
      vNext := vNext + 1
      mem[vGlobP + lv] := gx
      mem[gMarkP + gx] := lv + 1
      mem[touchedP + tLen] := gx
      tLen := tLen + 1
    }
    s := addIncP(hgDescP, heDst, lv)
    cur := nxt
  }
  mem[out2P] := vNext
  mem[out2P + 1] := tLen
  return 0
}

def sbdCopyEdgeGlobSpec (w : ℕ) :
    Spec (HGLayout × HGState × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (L, S, vGlob, gMark, touched, heSrc, heDst, vNext, tLen) args =>
    ⨆ (vgP : ℕ) (gmP : ℕ) (tcP : ℕ) (o2P : ℕ) (a0 : ℕ) (a1 : ℕ),
      let d := (S.toHGraph.inc heSrc).card
      ⌜args = [L.descP, vgP, gmP, tcP, heSrc, heDst, vNext, tLen, o2P] ∧
        S.Valid ∧ heSrc ∈ S.toHGraph.edges ∧ heDst ∈ S.toHGraph.edges ∧ heSrc ≠ heDst ∧
        S.toHGraph.inc heDst = ∅ ∧
        vGlob.length = S.capV ∧
        vNext + d ≤ S.capV ∧
        tLen + d ≤ touched.length ∧
        S.incNext + d ≤ S.capI ∧
        S.totalInc + d < 2 ^ w ∧
        (∀ v < S.capV, S.vDeg.getD v 0 + 1 < 2 ^ w) ∧
        (∀ lu ∈ S.toHGraph.inc heSrc, lu < vNext ∧ vGlob.getD lu 0 < gMark.length) ∧
        (∀ lu₁ ∈ S.toHGraph.inc heSrc, ∀ lu₂ ∈ S.toHGraph.inc heSrc,
          vGlob.getD lu₁ 0 = vGlob.getD lu₂ 0 → lu₁ = lu₂) ∧
        (∀ gx < gMark.length, 0 < gMark.getD gx 0 →
          gMark.getD gx 0 - 1 < vNext ∧ vGlob.getD (gMark.getD gx 0 - 1) 0 = gx) ∧
        (∀ i < tLen, touched.getD i 0 < gMark.length) ∧
        (∀ gx < gMark.length, gMark.getD gx 0 ≠ 0 → ∃ i < tLen, touched.getD i 0 = gx) ∧
        vNext + d + 1 < 2 ^ w ∧ tLen + d < 2 ^ w ∧
        L.descP + 13 < 2 ^ w ∧ L.hdrP + 4 < 2 ^ w ∧
        L.vDegP + S.capV < 2 ^ w ∧ L.vIncHeadP + S.capV < 2 ^ w ∧
        L.eSizeP + S.capE < 2 ^ w ∧ L.eIncHeadP + S.capE < 2 ^ w ∧
        L.incVP + S.capI < 2 ^ w ∧ L.incEP + S.capI < 2 ^ w ∧
        L.viPrevP + S.capI < 2 ^ w ∧ L.viNextP + S.capI < 2 ^ w ∧
        L.eiNextP + S.capI < 2 ^ w ∧
        vgP + vGlob.length < 2 ^ w ∧ gmP + gMark.length < 2 ^ w ∧
        tcP + touched.length < 2 ^ w ∧ o2P + 2 < 2 ^ w⌝ *
      hgAssn L S * Assn.list vgP vGlob * Assn.list gmP gMark * Assn.list tcP touched *
      (o2P ↦ a0) * (o2P + 1 ↦ a1)
  post := fun (L, S, vGlob, gMark, touched, heSrc, heDst, vNext, tLen) args r =>
    ⨆ (vgP : ℕ) (gmP : ℕ) (tcP : ℕ) (o2P : ℕ)
      (S' : HGState) (vGlob' : List ℕ) (gMark' : List ℕ) (touched' : List ℕ)
      (vNext' : ℕ) (tLen' : ℕ),
      let d := (S.toHGraph.inc heSrc).card
      ⌜args = [L.descP, vgP, gmP, tcP, heSrc, heDst, vNext, tLen, o2P] ∧ r = 0 ∧
        S'.Valid ∧ S'.capV = S.capV ∧ S'.capE = S.capE ∧ S'.capI = S.capI ∧
        S'.edgeNext = S.edgeNext ∧ S'.incNext = S.incNext + d ∧ S'.totalInc = S.totalInc + d ∧
        S'.toHGraph.edges = S.toHGraph.edges ∧
        (∀ e' ≠ heDst, S'.toHGraph.inc e' = S.toHGraph.inc e') ∧
        (∀ v < S.capV, S'.vDeg.getD v 0 ≤ S.vDeg.getD v 0 + 1) ∧
        vGlob'.length = vGlob.length ∧ gMark'.length = gMark.length ∧
        touched'.length = touched.length ∧
        vNext ≤ vNext' ∧ vNext' ≤ vNext + d ∧
        tLen ≤ tLen' ∧ tLen' ≤ tLen + d ∧
        (∀ lv < vNext, vGlob'.getD lv 0 = vGlob.getD lv 0) ∧
        (∀ lv ∈ S'.toHGraph.inc heDst, lv < vNext' ∧ vGlob'.getD lv 0 < gMark.length ∧
          gMark'.getD (vGlob'.getD lv 0) 0 = lv + 1) ∧
        (S'.toHGraph.inc heDst).image (fun lv => vGlob'.getD lv 0) =
          (S.toHGraph.inc heSrc).image (fun lu => vGlob.getD lu 0) ∧
        (∀ gx < gMark.length, 0 < gMark.getD gx 0 → gMark'.getD gx 0 = gMark.getD gx 0) ∧
        (∀ gx < gMark.length, 0 < gMark'.getD gx 0 →
          gMark'.getD gx 0 - 1 < vNext' ∧ vGlob'.getD (gMark'.getD gx 0 - 1) 0 = gx) ∧
        (∀ gx < gMark.length, gMark.getD gx 0 = 0 → 0 < gMark'.getD gx 0 →
          vNext ≤ gMark'.getD gx 0 - 1 ∧
          ∃ lu ∈ S.toHGraph.inc heSrc, vGlob.getD lu 0 = gx) ∧
        (∀ i < tLen', touched'.getD i 0 < gMark.length) ∧
        (∀ gx < gMark.length, gMark'.getD gx 0 ≠ 0 → ∃ i < tLen', touched'.getD i 0 = gx)⌝ *
      hgAssn L S' * Assn.list vgP vGlob' * Assn.list gmP gMark' * Assn.list tcP touched' *
      (o2P ↦ vNext') * (o2P + 1 ↦ tLen')

private structure CopyGlobInv (S : HGState) (vGlob gMark touched : List ℕ)
    (heSrc heDst vNext tLen : ℕ)
    (S₁ : HGState) (done rem vG gM tc : List ℕ) (vN tL : ℕ) : Prop where
  split : S.eSlots heSrc = done ++ rem
  valid : S₁.Valid
  capV : S₁.capV = S.capV
  capE : S₁.capE = S.capE
  capI : S₁.capI = S.capI
  edgeNext : S₁.edgeNext = S.edgeNext
  incNext : S₁.incNext = S.incNext + done.length
  totalInc : S₁.totalInc = S.totalInc + done.length
  edges : S₁.toHGraph.edges = S.toHGraph.edges
  inc_other : ∀ e' ≠ heDst, S₁.toHGraph.inc e' = S.toHGraph.inc e'
  vDeg_le : ∀ v < S.capV, S₁.vDeg.getD v 0 ≤
    S.vDeg.getD v 0 + if v ∈ S₁.toHGraph.inc heDst then 1 else 0
  slots_pres : ∀ s ∈ rem, S₁.incV.getD s 0 = S.incV.getD s 0 ∧
    S₁.eiNext.getD s 0 = S.eiNext.getD s 0
  lenVG : vG.length = vGlob.length
  lenGM : gM.length = gMark.length
  lenTC : tc.length = touched.length
  vN_lo : vNext ≤ vN
  vN_hi : vN ≤ vNext + done.length
  tL_lo : tLen ≤ tL
  tL_hi : tL ≤ tLen + done.length
  vG_old : ∀ lv < vNext, vG.getD lv 0 = vGlob.getD lv 0
  dst_props : ∀ lv ∈ S₁.toHGraph.inc heDst, lv < vN ∧ vG.getD lv 0 < gMark.length ∧
    gM.getD (vG.getD lv 0) 0 = lv + 1
  dst_img : (S₁.toHGraph.inc heDst).image (fun lv => vG.getD lv 0) =
    (done.map fun s => vGlob.getD (S.incV.getD s 0) 0).toFinset
  gM_mono : ∀ gx < gMark.length, 0 < gMark.getD gx 0 → gM.getD gx 0 = gMark.getD gx 0
  gM_inv : ∀ gx < gMark.length, 0 < gM.getD gx 0 →
    gM.getD gx 0 - 1 < vN ∧ vG.getD (gM.getD gx 0 - 1) 0 = gx
  gM_new : ∀ gx < gMark.length, gMark.getD gx 0 = 0 → 0 < gM.getD gx 0 →
    vNext ≤ gM.getD gx 0 - 1 ∧ ∃ lu ∈ S.toHGraph.inc heSrc, vGlob.getD lu 0 = gx
  tc_b : ∀ i < tL, tc.getD i 0 < gMark.length
  tc_nz : ∀ gx < gMark.length, gM.getD gx 0 ≠ 0 → ∃ i < tL, tc.getD i 0 = gx

set_option maxHeartbeats 600000 in
theorem sbdCopyEdgeGlob_meets {w : ℕ} {p : Program} {f addIncP : ℕ}
    (hp : p.procs[f]? = some (sbdCopyEdgeGlob addIncP))
    (hadd : Meets w p addIncP ((hgAddIncSpec w).withCost fun _ _ => 200)) :
    Meets w p f ((sbdCopyEdgeGlobSpec w).withCost fun x _ =>
      320 * (x.2.1.toHGraph.inc x.2.2.2.2.2.1).card + 120) := by
  sep_enter ⟨L, S, vGlob, gMark, touched, heSrc, heDst, vNext, tLen⟩
    with hV hSrc hDst hneSD hDstEmp hvgLen hvNcap htcCap hincCap htotW hdegW hSrcB hSrcInj
      hgmInv htcB htcNz hvNW htcW hdesc hhdr hvD hvH heS heH hiV hiE hviP hviN heiN
      hvgP hgmP htcP ho2P
  have ⟨hSrc_lt, hSrc_act⟩ := hV.mem_edges_iff.mp hSrc
  have hSrc_cap : heSrc < S.capE := lt_of_lt_of_le hSrc_lt hV.edgeNext_le
  have ⟨hsll, _, hnd_v, hprops⟩ := (hV.eSLL heSrc hSrc_cap).1 hSrc_act
  have hcard_eq : (S.toHGraph.inc heSrc).card = (S.eSlots heSrc).length := by
    simp only [HGState.toHGraph]; rw [List.toFinset_card_of_nodup hnd_v, List.length_map]
  have hmem_inc : ∀ s ∈ S.eSlots heSrc, S.incV.getD s 0 ∈ S.toHGraph.inc heSrc := fun s hs => by
    simp only [HGState.toHGraph, List.mem_toFinset, List.mem_map]; exact ⟨s, hs, rfl⟩
  sep_apply (hgAssn_unfold L S)
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP)
  sep_step; sep_step; sep_step
  have hlen_eH := hV.len_eIncHead
  have hhd_g : S.eIncHead[heSrc]'(by wr_omega) = S.eIncHead.getD heSrc 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega)]; rfl
  sep_step
  rw [hhd_g, hsll.head_eq] at hcur; subst hcur
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP).symm
  sep_apply (hgAssn_unfold L S).symm
  -- Registers: [hgDescP, vGlobP, gMarkP, touchedP, heSrc, heDst, vNext, tLen, out2P,
  --             eIncHeadP, incVP, eiNextP, cur, lu, nxt, gx, m, lv, s]
  sep_while (fun (q : HGState × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    (⟨[L.descP, vgP, gmP, tcP, heSrc, heDst, q.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.1, o2P,
       L.eIncHeadP, L.incVP, L.eiNextP, q.2.2.1.headD 0,
       q.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2.2.1,
       q.2.2.2.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2.2.2.2.2],
      CopyGlobInv S vGlob gMark touched heSrc heDst vNext tLen
        q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1
        q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.1,
      320 * q.2.2.1.length + 60,
      [hgAssn L q.1, Assn.list vgP q.2.2.2.1, Assn.list gmP q.2.2.2.2.1,
        Assn.list tcP q.2.2.2.2.2.1, (o2P ↦ a0), (o2P + 1 ↦ a1)]⟩ : SInv))
    (fun q => q.2.2.1.length)
    from (S, [], S.eSlots heSrc, vGlob, gMark, touched, vNext, tLen, 0, 0, 0, 0, 0, 0)
    with ⟨S₁, done, rem, vG, gM, tc, vN, tL, lu_r, nxt_r, gx_r, m_r, lv_r, s_r⟩
  · cases rem with
    | nil => simp [List.headD] at hcond
    | cons s rest =>
      dsimp only [List.headD] at hcond ⊢
      have hs_mem : s ∈ S.eSlots heSrc := by rw [hinv.split]; simp
      have hs_b := hsll.bounds s hs_mem
      have hs_ltI : s < S.capI := lt_of_lt_of_le hs_b.2 hV.incNext_le
      have hlen_sum : done.length + (rest.length + 1) = (S.eSlots heSrc).length := by
        have := congrArg List.length hinv.split; simp at this; wr_omega
      have hV1 := hinv.valid
      have hcapV1 := hinv.capV
      have hcapE1 := hinv.capE
      have hcapI1 := hinv.capI
      have hincN1 := hinv.incNext
      have htot1 := hinv.totalInc
      have hpres_s := hinv.slots_pres s List.mem_cons_self
      have hlu_mem : S.incV.getD s 0 ∈ S.toHGraph.inc heSrc := hmem_inc s hs_mem
      have hlu_ltV : S.incV.getD s 0 < vNext := (hSrcB _ hlu_mem).1
      have hgx_lt : vGlob.getD (S.incV.getD s 0) 0 < gMark.length := (hSrcB _ hlu_mem).2
      have hvg_lu : vG.getD (S.incV.getD s 0) 0 = vGlob.getD (S.incV.getD s 0) 0 :=
        hinv.vG_old _ hlu_ltV
      have hnx_eq : S.eiNext.getD s 0 = rest.headD 0 := by
        cases rest with
        | nil =>
          have hne : S.eSlots heSrc ≠ [] := by rw [hinv.split]; simp
          have hlast : (S.eSlots heSrc).getLast hne = s := by simp [hinv.split]
          rw [← hlast]; exact hsll.last_zero hne
        | cons s' rest' =>
          have hk : done.length + 1 < (S.eSlots heSrc).length := by rw [hinv.split]; simp
          have hst := hsll.step done.length hk
          have h1 : (S.eSlots heSrc)[done.length]'(by wr_omega) = s := by simp [hinv.split]
          have h2 : (S.eSlots heSrc)[done.length + 1]'hk = s' := by
            simp [hinv.split, List.getElem_append_right]
          rw [h1, h2] at hst; exact hst
      sep_apply (hgAssn_unfold L S₁)
      have hlen_incV1 := hV1.len_incV
      have hlen_eiN1 := hV1.len_eiNext
      have hlu_g : S₁.incV[s]'(by wr_omega) = S₁.incV.getD s 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega)]; rfl
      have hnx_g : S₁.eiNext[s]'(by wr_omega) = S₁.eiNext.getD s 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega)]; rfl
      sep_step; rw [hlu_g, hpres_s.1] at hlu; subst hlu
      sep_step; rw [hnx_g, hpres_s.2, hnx_eq] at hnxt; subst hnxt
      sep_apply (hgAssn_unfold L S₁).symm
      wr_set lu := S.incV.getD s 0
      have hlen_vG := hinv.lenVG
      have hlen_gM := hinv.lenGM
      have hgx_g : vG[lu]'(by wr_omega) = vG.getD lu 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega)]; rfl
      sep_step; rw [hgx_g, hvg_lu]
      wr_set gx := vGlob.getD lu 0
      have hm_g : gM[gx]'(by wr_omega) = gM.getD gx 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega)]; rfl
      sep_step; rw [hm_g]
      have hgx_not_done : gx ∉ (S₁.toHGraph.inc heDst).image (fun lv => vG.getD lv 0) := by
        rw [hinv.dst_img, List.mem_toFinset, List.mem_map]
        rintro ⟨x, hx, heq⟩
        have hx_mem : x ∈ S.eSlots heSrc := by rw [hinv.split]; simp [hx]
        have hne_v : S.incV.getD x 0 ≠ lu := by
          have hmap := hnd_v; rw [hinv.split, List.map_append, List.map_cons, List.nodup_append] at hmap
          exact fun h => hmap.2.2 _ (List.mem_map.mpr ⟨x, hx, rfl⟩) _ List.mem_cons_self h
        exact hne_v (hSrcInj _ (hmem_inc x hx_mem) _ hlu_mem heq)
      have hDst1 : heDst ∈ S₁.toHGraph.edges := by rw [hinv.edges]; exact hDst
      have hcapI_ok : S₁.incNext < S₁.capI := by wr_omega
      have htot_ok : S₁.totalInc + 1 < 2 ^ w := by wr_omega
      have hLvD : L.vDegP + S₁.capV < 2 ^ w := by wr_omega
      have hLvH : L.vIncHeadP + S₁.capV < 2 ^ w := by wr_omega
      have hLeS : L.eSizeP + S₁.capE < 2 ^ w := by wr_omega
      have hLeH : L.eIncHeadP + S₁.capE < 2 ^ w := by wr_omega
      have hLiV : L.incVP + S₁.capI < 2 ^ w := by wr_omega
      have hLiE : L.incEP + S₁.capI < 2 ^ w := by wr_omega
      have hLviP : L.viPrevP + S₁.capI < 2 ^ w := by wr_omega
      have hLviN : L.viNextP + S₁.capI < 2 ^ w := by wr_omega
      have hLeiN : L.eiNextP + S₁.capI < 2 ^ w := by wr_omega
      have hsz_dst_w : S₁.eSize.getD heDst 0 + 1 < 2 ^ w := by
        have h1 := hV1.eSize_eq_card_inc hDst1
        have h2 : (S₁.toHGraph.inc heDst).card ≤ S₁.totalInc := by
          rw [hV1.totalInc_eq]
          exact Finset.single_le_sum (f := fun e => (S₁.toHGraph.inc e).card) (fun _ _ => Nat.zero_le _) hDst1
        wr_omega
      sep_step
      · -- `0 < gM.getD gx 0`: reuse existing `lv := gM.getD gx 0 - 1`
        wr_set lv := gM.getD gx 0 - 1
        have hlv_inv := hinv.gM_inv gx hgx_lt hcond_1
        have hlv_ltV : lv < S₁.capV := by have := hinv.vN_hi; wr_omega
        have hlv_not_dst : lv ∉ S₁.toHGraph.inc heDst := fun hm =>
          hgx_not_done (Finset.mem_image.mpr ⟨lv, hm, hlv_inv.2⟩)
        have hdeg_lv : S₁.vDeg.getD lv 0 + 1 < 2 ^ w := by
          have hd1 := hinv.vDeg_le lv (by wr_omega); rw [ite_eq_right hlv_not_dst] at hd1
          have := hdegW lv (by wr_omega); wr_omega
        sep_step
        sep_step from (L, S₁, heDst, lv)
        sep_step
        wr_set S₂ := S₁.addInc heDst lv
        sep_exists (S₂, done ++ [s], rest, vG, gM, tc, vN, tL, lu, rest.headD 0, gx, gM.getD gx 0, lv, S₁.incNext)
        · refine ⟨by rw [hinv.split]; simp, by assumption, hcapV1, hcapE1, hcapI1, hinv.edgeNext,
            by dsimp only [S₂, HGState.addInc]; simp; wr_omega,
            by dsimp only [S₂, HGState.addInc]; simp; wr_omega,
            by rw [‹S₂.toHGraph.edges = S₁.toHGraph.edges›, hinv.edges],
            fun e' hne => by rw [‹∀ e' ≠ heDst, S₂.toHGraph.inc e' = S₁.toHGraph.inc e'› e' hne, hinv.inc_other e' hne],
            ?_, ?_, hinv.lenVG, hinv.lenGM, hinv.lenTC, hinv.vN_lo, by have := hinv.vN_hi; simp; wr_omega,
            hinv.tL_lo, by have := hinv.tL_hi; simp; wr_omega, hinv.vG_old, ?_, ?_, hinv.gM_mono, hinv.gM_inv,
            hinv.gM_new, hinv.tc_b, hinv.tc_nz⟩
          · intro u hu
            have hdeg2 : S₂.vDeg.getD u 0 = if u = lv then S₁.vDeg.getD lv 0 + 1 else S₁.vDeg.getD u 0 := by
              dsimp only [S₂, HGState.addInc]
              by_cases huv : u = lv
              · subst u; rw [ite_eq_left rfl, hg_getD_set_self (by rw [hV1.len_vDeg]; wr_omega)]
              · rw [ite_eq_right huv, hg_getD_set_ne (Ne.symm huv)]
            rw [hdeg2, ‹S₂.toHGraph.inc heDst = insert lv (S₁.toHGraph.inc heDst)›]
            by_cases huv : u = lv
            · subst u; rw [ite_eq_left rfl, ite_eq_left (Finset.mem_insert_self _ _)]
              have hd1 := hinv.vDeg_le lv hu; rw [ite_eq_right hlv_not_dst] at hd1; wr_omega
            · rw [ite_eq_right huv]
              have hd1 := hinv.vDeg_le u hu
              have hm : (u ∈ insert lv (S₁.toHGraph.inc heDst)) ↔ (u ∈ S₁.toHGraph.inc heDst) := by simp [huv]
              by_cases hmem : u ∈ S₁.toHGraph.inc heDst
              · rw [ite_eq_left hmem] at hd1; rw [ite_eq_left (hm.mpr hmem)]; exact hd1
              · rw [ite_eq_right hmem] at hd1; rw [ite_eq_right (by tauto)]; exact hd1
          · intro x hx
            have hx_lt : x < S₁.incNext := by
              have := (hsll.bounds x (by rw [hinv.split]; simp [hx])).2; wr_omega
            have hne_x : S₁.incNext ≠ x := by wr_omega
            have hpx := hinv.slots_pres x (List.mem_cons_of_mem s hx)
            exact ⟨by dsimp only [S₂, HGState.addInc]; rw [hg_getD_set_ne hne_x]; exact hpx.1,
                   by dsimp only [S₂, HGState.addInc]; rw [hg_getD_set_ne hne_x]; exact hpx.2⟩
          · intro u hu
            rw [‹S₂.toHGraph.inc heDst = insert lv (S₁.toHGraph.inc heDst)›, Finset.mem_insert] at hu
            rcases hu with rfl | hu
            · exact ⟨hlv_inv.1, by rw [hlv_inv.2]; exact hgx_lt, by rw [hlv_inv.2]; dsimp only [lv]; wr_omega⟩
            · exact hinv.dst_props u hu
          · rw [‹S₂.toHGraph.inc heDst = insert lv (S₁.toHGraph.inc heDst)›, Finset.image_insert,
              hlv_inv.2, hinv.dst_img]
            ext z; simp [gx, lu]
      · -- `gM.getD gx 0 = 0`: allocate fresh `lv := vN`
        have hvN_ltV : vN < S₁.capV := by have := hinv.vN_hi; wr_omega
        have hvN_ltVG : vN < vG.length := by rw [hinv.lenVG, hvgLen]; wr_omega
        have hgm_lt : gx < gM.length := by rw [hinv.lenGM]; exact hgx_lt
        have htL_lt : tL < tc.length := by rw [hinv.lenTC]; have := hinv.tL_hi; wr_omega
        have hvN_not_dst : vN ∉ S₁.toHGraph.inc heDst := fun hm =>
          (Nat.lt_irrefl vN) (hinv.dst_props vN hm).1
        have hdeg_vN : S₁.vDeg.getD vN 0 + 1 < 2 ^ w := by
          have hd1 := hinv.vDeg_le vN (by wr_omega); rw [ite_eq_right hvN_not_dst] at hd1
          have := hdegW vN (by wr_omega); wr_omega
        have hvN_w : vN + 1 < 2 ^ w := by have := hinv.vN_hi; wr_omega
        have htL_w : tL + 1 < 2 ^ w := by have := hinv.tL_hi; wr_omega
        have hlen_tc := hinv.lenTC
        sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
        sep_step; sep_step; sep_step; sep_step; sep_step
        sep_step from (L, S₁, heDst, vN)
        sep_step
        wr_set S₂ := S₁.addInc heDst vN
        wr_set vG' := vG.set vN gx
        wr_set gM' := gM.set gx (vN + 1)
        wr_set tc' := tc.set tL gx
        sep_exists (S₂, done ++ [s], rest, vG', gM', tc', vN + 1, tL + 1, lu, rest.headD 0, gx, gM.getD gx 0, vN, S₁.incNext)
        · refine ⟨by rw [hinv.split]; simp, by assumption, hcapV1, hcapE1, hcapI1, hinv.edgeNext,
            by dsimp only [S₂, HGState.addInc]; simp; wr_omega,
            by dsimp only [S₂, HGState.addInc]; simp; wr_omega,
            by rw [‹S₂.toHGraph.edges = S₁.toHGraph.edges›, hinv.edges],
            fun e' hne => by rw [‹∀ e' ≠ heDst, S₂.toHGraph.inc e' = S₁.toHGraph.inc e'› e' hne, hinv.inc_other e' hne],
            ?_, ?_, by simp [vG', hinv.lenVG], by simp [gM', hinv.lenGM], by simp [tc', hinv.lenTC],
            by have := hinv.vN_lo; wr_omega, by have := hinv.vN_hi; simp; wr_omega,
            by have := hinv.tL_lo; wr_omega, by have := hinv.tL_hi; simp; wr_omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro u hu
            have hdeg2 : S₂.vDeg.getD u 0 = if u = vN then S₁.vDeg.getD vN 0 + 1 else S₁.vDeg.getD u 0 := by
              dsimp only [S₂, HGState.addInc]
              by_cases huv : u = vN
              · subst u; rw [ite_eq_left rfl, hg_getD_set_self (by rw [hV1.len_vDeg]; wr_omega)]
              · rw [ite_eq_right huv, hg_getD_set_ne (Ne.symm huv)]
            rw [hdeg2, ‹S₂.toHGraph.inc heDst = insert vN (S₁.toHGraph.inc heDst)›]
            by_cases huv : u = vN
            · subst u; rw [ite_eq_left rfl, ite_eq_left (Finset.mem_insert_self _ _)]
              have hd1 := hinv.vDeg_le vN hu; rw [ite_eq_right hvN_not_dst] at hd1; wr_omega
            · rw [ite_eq_right huv]
              have hd1 := hinv.vDeg_le u hu
              have hm : (u ∈ insert vN (S₁.toHGraph.inc heDst)) ↔ (u ∈ S₁.toHGraph.inc heDst) := by simp [huv]
              by_cases hmem : u ∈ S₁.toHGraph.inc heDst
              · rw [ite_eq_left hmem] at hd1; rw [ite_eq_left (hm.mpr hmem)]; exact hd1
              · rw [ite_eq_right hmem] at hd1; rw [ite_eq_right (by tauto)]; exact hd1
          · intro x hx
            have hx_lt : x < S₁.incNext := by
              have := (hsll.bounds x (by rw [hinv.split]; simp [hx])).2; wr_omega
            have hne_x : S₁.incNext ≠ x := by wr_omega
            have hpx := hinv.slots_pres x (List.mem_cons_of_mem s hx)
            exact ⟨by dsimp only [S₂, HGState.addInc]; rw [hg_getD_set_ne hne_x]; exact hpx.1,
                   by dsimp only [S₂, HGState.addInc]; rw [hg_getD_set_ne hne_x]; exact hpx.2⟩
          · intro lv hlv
            have hne : vN ≠ lv := by have := hinv.vN_lo; wr_omega
            dsimp only [vG']; rw [hg_getD_set_ne hne]; exact hinv.vG_old lv hlv
          · intro u hu
            rw [‹S₂.toHGraph.inc heDst = insert vN (S₁.toHGraph.inc heDst)›, Finset.mem_insert] at hu
            rcases hu with hu_eq | hu
            · subst u
              have hvG_vN : vG'.getD vN 0 = gx := hg_getD_set_self hvN_ltVG
              exact ⟨by wr_omega, by rw [hvG_vN]; exact hgx_lt, by rw [hvG_vN]; exact hg_getD_set_self hgm_lt⟩
            · have hp := hinv.dst_props u hu
              have hne_u : vN ≠ u := by wr_omega
              have hvG_u : vG'.getD u 0 = vG.getD u 0 := hg_getD_set_ne hne_u
              have hne_gx : gx ≠ vG.getD u 0 := fun heq => by
                have := hp.2.2; rw [← heq] at this; wr_omega
              exact ⟨by wr_omega, by rw [hvG_u]; exact hp.2.1,
                     by rw [hvG_u]; dsimp only [gM']; rw [hg_getD_set_ne hne_gx]; exact hp.2.2⟩
          · rw [‹S₂.toHGraph.inc heDst = insert vN (S₁.toHGraph.inc heDst)›, Finset.image_insert]
            have hvG_vN : vG'.getD vN 0 = gx := hg_getD_set_self hvN_ltVG
            have himg_eq : (S₁.toHGraph.inc heDst).image (fun u => vG'.getD u 0) =
                (S₁.toHGraph.inc heDst).image (fun u => vG.getD u 0) :=
              Finset.image_congr fun u hu => hg_getD_set_ne (by have := (hinv.dst_props u hu).1; wr_omega)
            rw [hvG_vN, himg_eq, hinv.dst_img]
            ext z; simp [gx, lu]
          · intro gx' hgx' hpos
            have hne : gx ≠ gx' := fun heq => by
              have h1 := hinv.gM_mono gx' hgx' hpos; rw [← heq] at h1 hpos; wr_omega
            dsimp only [gM']; rw [hg_getD_set_ne hne]; exact hinv.gM_mono gx' hgx' hpos
          · intro gx' hgx' hpos
            by_cases heq : gx = gx'
            · subst heq
              dsimp only [gM'] at hpos ⊢
              rw [hg_getD_set_self hgm_lt, Nat.add_sub_cancel]
              exact ⟨by wr_omega, hg_getD_set_self hvN_ltVG⟩
            · dsimp only [gM'] at hpos ⊢
              rw [hg_getD_set_ne heq] at hpos ⊢
              have hi := hinv.gM_inv gx' hgx' hpos
              exact ⟨by wr_omega, by dsimp only [vG']; rw [hg_getD_set_ne (by wr_omega)]; exact hi.2⟩
          · intro gx' hgx' h0 hpos
            by_cases heq : gx = gx'
            · subst heq
              dsimp only [gM'] at hpos ⊢
              rw [hg_getD_set_self hgm_lt, Nat.add_sub_cancel]
              exact ⟨hinv.vN_lo, lu, hlu_mem, rfl⟩
            · dsimp only [gM'] at hpos ⊢
              rw [hg_getD_set_ne heq] at hpos ⊢
              exact hinv.gM_new gx' hgx' h0 hpos
          · intro i hi
            by_cases heq : i = tL
            · subst i; dsimp only [tc']; rw [hg_getD_set_self htL_lt]; exact hgx_lt
            · dsimp only [tc']; rw [hg_getD_set_ne (Ne.symm heq)]; exact hinv.tc_b i (by wr_omega)
          · intro gx' hgx' hne
            by_cases heq : gx = gx'
            · subst heq; exact ⟨tL, by wr_omega, hg_getD_set_self htL_lt⟩
            · dsimp only [gM'] at hne; rw [hg_getD_set_ne heq] at hne
              obtain ⟨j, hj1, hj2⟩ := hinv.tc_nz gx' hgx' hne
              exact ⟨j, by wr_omega, by dsimp only [tc']; rw [hg_getD_set_ne (by wr_omega)]; exact hj2⟩
  · have hnil : rem = [] := by
      cases rem with
      | nil => rfl
      | cons s _ =>
        have := (hsll.bounds s (by rw [hinv.split]; simp)).1
        simp [List.headD] at hcond; wr_omega
    subst hnil
    have hdone_eq : done = S.eSlots heSrc := by simpa using hinv.split.symm
    have hdone_len : done.length = (S.toHGraph.inc heSrc).card := by rw [hdone_eq, hcard_eq]
    have hdst_img_fin : (S₁.toHGraph.inc heDst).image (fun lv => vG.getD lv 0) =
        (S.toHGraph.inc heSrc).image (fun lu => vGlob.getD lu 0) := by
      rw [hinv.dst_img, hdone_eq]
      simp only [HGState.toHGraph]
      ext z; simp
    have hvalid1 := hinv.valid
    have hcapV1 := hinv.capV
    have hcapE1 := hinv.capE
    have hcapI1 := hinv.capI
    have hedgeN1 := hinv.edgeNext
    have hincN1 : S₁.incNext = S.incNext + (S.toHGraph.inc heSrc).card := by rw [hinv.incNext, hdone_len]
    have htot1 : S₁.totalInc = S.totalInc + (S.toHGraph.inc heSrc).card := by rw [hinv.totalInc, hdone_len]
    have hedges1 := hinv.edges
    have hincO1 := hinv.inc_other
    have hvDeg1 : ∀ v < S.capV, S₁.vDeg.getD v 0 ≤ S.vDeg.getD v 0 + 1 := fun v hv => by
      have := hinv.vDeg_le v hv; split_ifs at this <;> wr_omega
    have hlenVG1 := hinv.lenVG
    have hlenGM1 := hinv.lenGM
    have hlenTC1 := hinv.lenTC
    have hvN_lo1 := hinv.vN_lo
    have hvN_hi1 : vN ≤ vNext + (S.toHGraph.inc heSrc).card := by have := hinv.vN_hi; wr_omega
    have htL_lo1 := hinv.tL_lo
    have htL_hi1 : tL ≤ tLen + (S.toHGraph.inc heSrc).card := by have := hinv.tL_hi; wr_omega
    have hvG_old1 := hinv.vG_old
    have hdst_p1 := hinv.dst_props
    have hgM_m1 := hinv.gM_mono
    have hgM_i1 := hinv.gM_inv
    have hgM_n1 := hinv.gM_new
    have htc_b1 := hinv.tc_b
    have htc_nz1 := hinv.tc_nz
    sep_run
  · refine ⟨by simp, hV, rfl, rfl, rfl, rfl, by simp, by simp, rfl, fun _ _ => rfl,
      fun v _ => by simp, fun _ _ => ⟨rfl, rfl⟩, rfl, rfl, rfl, le_refl _, by simp,
      le_refl _, by simp, fun _ _ => rfl, fun _ h => by simp [hDstEmp] at h,
      by simp [hDstEmp], fun _ _ _ => rfl, hgmInv, fun _ _ h0 hpos => by wr_omega, htcB, htcNz⟩

/-! ## Pure contraction post-state characterization and `ValidAdh` / `IsContractedOf` theorem -/

/-- Pure post-state relation of contracting internal tree edge `te` between `u` (removed) and
`v` (kept as merged node) in `S` to obtain `S'`. -/
structure IsContractedState (S S' : SBDState) (te u v : ℕ) : Prop where
  struct' : S'.StructValid
  te_act : S.isActiveTE te
  uv_end : (S.hNode.getD (2 * te) 0 = u ∧ S.hNode.getD (2 * te + 1) 0 = v) ∨
           (S.hNode.getD (2 * te) 0 = v ∧ S.hNode.getD (2 * te + 1) 0 = u)
  capN_eq : S'.capN = S.capN
  capTE_eq : S'.capTE = S.capTE
  capA_eq : S'.capA = S.capA
  capVG_eq : S'.capVG = S.capVG
  nodeNext_eq : S'.nodeNext = S.nodeNext
  teNext_eq : S'.teNext = S.teNext
  adhNext_eq : S'.adhNext = S.adhNext
  vNext_ge : S.vNext ≤ S'.vNext
  nActive_u : S'.nActive.getD u 0 = 0
  nActive_other : ∀ t ≠ u, S'.nActive.getD t 0 = S.nActive.getD t 0
  nIsLeaf_eq : ∀ t ≠ u, S'.nIsLeaf.getD t 0 = S.nIsLeaf.getD t 0
  nLeafEdge_eq : ∀ t ≠ u, S'.nLeafEdge.getD t 0 = S.nLeafEdge.getD t 0
  nDeg_v : S'.nDeg.getD v 0 = S.nDeg.getD v 0 + S.nDeg.getD u 0 - 2
  nDeg_other : ∀ t, t ≠ u → t ≠ v → S'.nDeg.getD t 0 = S.nDeg.getD t 0
  nSize_v : S'.nSize.getD v 0 = S.nSize.getD v 0 + S.nSize.getD u 0 - 2 * (1 + S.teAdhLen.getD te 0)
  nSize_other : ∀ t, t ≠ u → t ≠ v → S'.nSize.getD t 0 = S.nSize.getD t 0
  root_eq : S'.root = if S.root = u then v else S.root
  par_v : S'.nParEdge.getD v 0 =
    if S.root = u then 0 else if S.nParEdge.getD v 0 = te then S.nParEdge.getD u 0 else S.nParEdge.getD v 0
  par_other : ∀ t, t ≠ u → t ≠ v → S'.nParEdge.getD t 0 = S.nParEdge.getD t 0
  teActive_te : S'.teActive.getD te 0 = 0
  teActive_other : ∀ te' ≠ te, S'.teActive.getD te' 0 = S.teActive.getD te' 0
  adh_eq : ∀ te' ≠ te, S'.teAdhHead.getD te' 0 = S.teAdhHead.getD te' 0 ∧
    S'.teAdhLen.getD te' 0 = S.teAdhLen.getD te' 0
  aPool_eq : ∀ s < S.adhNext, S'.aVert.getD s 0 = S.aVert.getD s 0 ∧
    S'.aNext.getD s 0 = S.aNext.getD s 0
  hOpp_eq : ∀ h < 2 * S.teNext, S'.hOpp.getD h 0 = S.hOpp.getD h 0
  hEdge_eq : ∀ h < 2 * S.teNext, S'.hEdge.getD h 0 = S.hEdge.getD h 0
  hNode_eq : ∀ te', S'.isActiveTE te' → ∀ h ∈ [2 * te', 2 * te' + 1],
    S'.hNode.getD h 0 = if S.hNode.getD h 0 = u then v else S.hNode.getD h 0
  dll_other : ∀ t < S.capN, S.nActive.getD t 0 = 1 → t ≠ u → t ≠ v →
    S'.nodeHalfEdges t = S.nodeHalfEdges t ∧
    ValidDLL (S'.nEdgeHead.getD t 0) S'.hPrev S'.hNext (2 * S'.teNext) (S'.nodeHalfEdges t)
  dll_v : ValidDLL (S'.nEdgeHead.getD v 0) S'.hPrev S'.hNext (2 * S'.teNext) (S'.nodeHalfEdges v) ∧
    (∀ h, h ∈ S'.nodeHalfEdges v ↔ S'.isActiveH h ∧ S'.hNode.getD h 0 = v)
  arena_other_edges : ∀ t < S.capN, S.nActive.getD t 0 = 1 → S.nIsLeaf.getD t 0 = 0 →
    t ≠ u → t ≠ v → ∀ h ∈ S.nodeHalfEdges t,
      S'.hTorsoE.getD h 0 = S.hTorsoE.getD h 0 ∧
      S'.hTorsoE.getD h 0 ∈ S'.hg.toHGraph.edges ∧
      S'.eToH.getD (S'.hTorsoE.getD h 0) 0 = h ∧
      S'.hg.toHGraph.inc (S'.hTorsoE.getD h 0) = S.hg.toHGraph.inc (S.hTorsoE.getD h 0)
  arena_v_edges : ∀ h ∈ S'.nodeHalfEdges v,
    let he := S'.hTorsoE.getD h 0
    he ∈ S'.hg.toHGraph.edges ∧ S'.eToH.getD he 0 = h ∧
    (S'.hg.toHGraph.inc he).image (fun lv => S'.vGlob.getD lv 0) =
      ((S'.teAdhSlots (S'.hEdge.getD h 0)).map (fun a => S'.aVert.getD a 0)).toFinset
  arena_cover : ∀ he ∈ S'.hg.toHGraph.edges,
    ∃ t < S'.capN, S'.nActive.getD t 0 = 1 ∧ S'.nIsLeaf.getD t 0 = 0 ∧
      S'.eToH.getD he 0 ∈ S'.nodeHalfEdges t ∧ S'.hTorsoE.getD (S'.eToH.getD he 0) 0 = he
  vGlob_old : ∀ lv < S.vNext, S'.vGlob.getD lv 0 = S.vGlob.getD lv 0
  arena_verts_lt : ∀ he ∈ S'.hg.toHGraph.edges, ∀ lv ∈ S'.hg.toHGraph.inc he,
    lv < S'.vNext ∧ S'.vGlob.getD lv 0 < S'.capVG
  arena_v_verts_disj : ∀ lv ∈ S'.torsoVertSet v,
    lv ∈ S.torsoVertSet v ∨ S.vNext ≤ lv
  arena_v_vGlob_inj : ∀ lv₁ ∈ S'.torsoVertSet v, ∀ lv₂ ∈ S'.torsoVertSet v,
    S'.vGlob.getD lv₁ 0 = S'.vGlob.getD lv₂ 0 → lv₁ = lv₂

/-! ## Store helpers for the Word-RAM program of Lemma 8.1 -/

/-- Address-space side conditions for all `SBDStore` arrays to fit below `2 ^ w`.
Defined as a `structure` (not an `And`-chain) so `omega` does not unfold all 37 bounds at once.
Depends only on capacities, so it is invariant under all dynamic SBD operations. -/
structure SBDLayout.AddrsOk (L : SBDLayout) (S : SBDState) (w : ℕ) : Prop where
  descP : L.descP + 23 < 2 ^ w
  hdrP : L.hdrP + 5 < 2 ^ w
  hgDescP : L.hgL.descP + 13 < 2 ^ w
  hgHdrP : L.hgL.hdrP + 4 < 2 ^ w
  hgVDegP : L.hgL.vDegP + S.hg.capV < 2 ^ w
  hgVIncHeadP : L.hgL.vIncHeadP + S.hg.capV < 2 ^ w
  hgVMarkP : L.hgL.vMarkP + S.hg.capV < 2 ^ w
  hgEActiveP : L.hgL.eActiveP + S.hg.capE < 2 ^ w
  hgESizeP : L.hgL.eSizeP + S.hg.capE < 2 ^ w
  hgEIncHeadP : L.hgL.eIncHeadP + S.hg.capE < 2 ^ w
  hgEMarkP : L.hgL.eMarkP + S.hg.capE < 2 ^ w
  hgIncVP : L.hgL.incVP + S.hg.capI < 2 ^ w
  hgIncEP : L.hgL.incEP + S.hg.capI < 2 ^ w
  hgViPrevP : L.hgL.viPrevP + S.hg.capI < 2 ^ w
  hgViNextP : L.hgL.viNextP + S.hg.capI < 2 ^ w
  hgEiNextP : L.hgL.eiNextP + S.hg.capI < 2 ^ w
  nActiveP : L.nActiveP + S.capN < 2 ^ w
  nIsLeafP : L.nIsLeafP + S.capN < 2 ^ w
  nLeafEdgeP : L.nLeafEdgeP + S.capN < 2 ^ w
  nDegP : L.nDegP + S.capN < 2 ^ w
  nSizeP : L.nSizeP + S.capN < 2 ^ w
  nParEdgeP : L.nParEdgeP + S.capN < 2 ^ w
  nEdgeHeadP : L.nEdgeHeadP + S.capN < 2 ^ w
  teActiveP : L.teActiveP + S.capTE < 2 ^ w
  teAdhHeadP : L.teAdhHeadP + S.capTE < 2 ^ w
  teAdhLenP : L.teAdhLenP + S.capTE < 2 ^ w
  hNodeP : L.hNodeP + 2 * S.capTE < 2 ^ w
  hOppP : L.hOppP + 2 * S.capTE < 2 ^ w
  hEdgeP : L.hEdgeP + 2 * S.capTE < 2 ^ w
  hPrevP : L.hPrevP + 2 * S.capTE < 2 ^ w
  hNextP : L.hNextP + 2 * S.capTE < 2 ^ w
  hTorsoEP : L.hTorsoEP + 2 * S.capTE < 2 ^ w
  aVertP : L.aVertP + S.capA < 2 ^ w
  aNextP : L.aNextP + S.capA < 2 ^ w
  vGlobP : L.vGlobP + S.hg.capV < 2 ^ w
  eToHP : L.eToHP + S.hg.capE < 2 ^ w
  gMarkP : L.gMarkP + S.capVG < 2 ^ w

lemma SBDLayout.AddrsOk.of_same_caps {L : SBDLayout} {S S' : SBDState} {w : ℕ}
    (h : L.AddrsOk S w)
    (hN : S'.capN = S.capN) (hTE : S'.capTE = S.capTE) (hA : S'.capA = S.capA)
    (hVG : S'.capVG = S.capVG) (hV : S'.hg.capV = S.hg.capV) (hE : S'.hg.capE = S.hg.capE)
    (hI : S'.hg.capI = S.hg.capI) : L.AddrsOk S' w where
  descP := h.descP; hdrP := h.hdrP; hgDescP := h.hgDescP; hgHdrP := h.hgHdrP
  hgVDegP := hV ▸ h.hgVDegP; hgVIncHeadP := hV ▸ h.hgVIncHeadP; hgVMarkP := hV ▸ h.hgVMarkP
  hgEActiveP := hE ▸ h.hgEActiveP; hgESizeP := hE ▸ h.hgESizeP
  hgEIncHeadP := hE ▸ h.hgEIncHeadP; hgEMarkP := hE ▸ h.hgEMarkP
  hgIncVP := hI ▸ h.hgIncVP; hgIncEP := hI ▸ h.hgIncEP
  hgViPrevP := hI ▸ h.hgViPrevP; hgViNextP := hI ▸ h.hgViNextP; hgEiNextP := hI ▸ h.hgEiNextP
  nActiveP := hN ▸ h.nActiveP; nIsLeafP := hN ▸ h.nIsLeafP; nLeafEdgeP := hN ▸ h.nLeafEdgeP
  nDegP := hN ▸ h.nDegP; nSizeP := hN ▸ h.nSizeP; nParEdgeP := hN ▸ h.nParEdgeP
  nEdgeHeadP := hN ▸ h.nEdgeHeadP
  teActiveP := hTE ▸ h.teActiveP; teAdhHeadP := hTE ▸ h.teAdhHeadP; teAdhLenP := hTE ▸ h.teAdhLenP
  hNodeP := hTE ▸ h.hNodeP; hOppP := hTE ▸ h.hOppP; hEdgeP := hTE ▸ h.hEdgeP
  hPrevP := hTE ▸ h.hPrevP; hNextP := hTE ▸ h.hNextP; hTorsoEP := hTE ▸ h.hTorsoEP
  aVertP := hA ▸ h.aVertP; aNextP := hA ▸ h.aNextP
  vGlobP := hV ▸ h.vGlobP; eToHP := hE ▸ h.eToHP; gMarkP := hVG ▸ h.gMarkP

lemma sbd_list_five_eq (h a0 a1 a2 a3 a4 : ℕ) :
    Assn.list h [a0, a1, a2, a3, a4] =
      (h ↦ a0) * (h + 1 ↦ a1) * (h + 2 ↦ a2) * (h + 3 ↦ a3) * (h + 4 ↦ a4) := by
  simp only [Assn.list, mul_one, mul_assoc, Nat.add_assoc]

lemma sbd_list_23_eq (L : SBDLayout) :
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
  simp only [SBDLayout.descList, Assn.list, mul_one, mul_assoc, Nat.add_assoc]

lemma hg_unlinkSlots_fields (S : HGState) (ls : List ℕ) :
    (S.unlinkSlots ls).capV = S.capV ∧ (S.unlinkSlots ls).capE = S.capE ∧
    (S.unlinkSlots ls).capI = S.capI ∧ (S.unlinkSlots ls).edgeNext = S.edgeNext ∧
    (S.unlinkSlots ls).incNext = S.incNext ∧ (S.unlinkSlots ls).numEdges = S.numEdges ∧
    (S.unlinkSlots ls).totalInc = S.totalInc - ls.length ∧
    ∀ v, (S.unlinkSlots ls).vDeg.getD v 0 ≤ S.vDeg.getD v 0 := by
  induction ls generalizing S with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp [HGState.unlinkSlots], fun _ => le_refl _⟩
  | cons s rest ih =>
    have h1 := ih (S.unlinkSlot s)
    refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, ?_, fun v => ?_⟩
    · dsimp only [HGState.unlinkSlots]
      rw [h1.2.2.2.2.2.2.1]; dsimp only [HGState.unlinkSlot]; simp [Nat.sub_sub]; wr_omega
    · refine le_trans (h1.2.2.2.2.2.2.2 v) ?_
      dsimp only [HGState.unlinkSlot]
      by_cases hlt : S.incV.getD s 0 < S.vDeg.length
      · by_cases heq : S.incV.getD s 0 = v
        · rw [heq, hg_getD_set_self (heq ▸ hlt)]; wr_omega
        · rw [hg_getD_set_ne heq]
      · rw [List.set_eq_of_length_le (by wr_omega)]

lemma hg_delEdge_fields {S : HGState} (hV : S.Valid) {e : ℕ} (he : e ∈ S.toHGraph.edges) :
    (S.delEdge e).capV = S.capV ∧ (S.delEdge e).capE = S.capE ∧ (S.delEdge e).capI = S.capI ∧
    (S.delEdge e).edgeNext = S.edgeNext ∧ (S.delEdge e).incNext = S.incNext ∧
    (S.delEdge e).numEdges = S.numEdges - 1 ∧
    (S.delEdge e).totalInc = S.totalInc - (S.toHGraph.inc e).card ∧
    (S.delEdge e).totalInc ≤ S.totalInc ∧
    ∀ v < S.capV, (S.delEdge e).vDeg.getD v 0 ≤ S.vDeg.getD v 0 := by
  have h1 := hg_unlinkSlots_fields S (S.eSlots e)
  have hlen : (S.eSlots e).length = (S.toHGraph.inc e).card := by
    have ⟨hlt, ha⟩ := hV.mem_edges_iff.mp he
    have ⟨_, hsz, _, _⟩ := (hV.eSLL e (lt_of_lt_of_le hlt hV.edgeNext_le)).1 ha
    rw [hsz, hV.eSize_eq_card_inc he]
  refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1,
    by dsimp only [HGState.delEdge]; rw [h1.2.2.2.2.2.1],
    by dsimp only [HGState.delEdge]; rw [h1.2.2.2.2.2.2.1, hlen],
    by dsimp only [HGState.delEdge]; rw [h1.2.2.2.2.2.2.1]; wr_omega,
    fun v _ => h1.2.2.2.2.2.2.2 v⟩

lemma validDLL_congr {hd : ℕ} {prv prv' nxt nxt' : List ℕ} {cap : ℕ} {slots : List ℕ}
    (hdll : ValidDLL hd prv nxt cap slots)
    (hprv : ∀ x ∈ slots, prv'.getD x 0 = prv.getD x 0)
    (hnxt : ∀ x ∈ slots, nxt'.getD x 0 = nxt.getD x 0) :
    ValidDLL hd prv' nxt' cap slots :=
  ⟨hdll.toValidSLL.congr_nxt hnxt,
   fun hne => by rw [hprv _ (List.head_mem hne)]; exact hdll.first_prv hne,
   fun i hi => by rw [hprv _ (List.getElem_mem hi)]; exact hdll.step_prv i hi⟩

lemma hg_addEdge_fields (S : HGState) :
    S.addEdge.capV = S.capV ∧ S.addEdge.capE = S.capE ∧ S.addEdge.capI = S.capI ∧
    S.addEdge.edgeNext = S.edgeNext + 1 ∧ S.addEdge.incNext = S.incNext ∧
    S.addEdge.numEdges = S.numEdges + 1 ∧ S.addEdge.totalInc = S.totalInc ∧
    S.addEdge.vDeg = S.vDeg :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩


lemma se_loopPost_at {w : ℕ} {p : Program} {names : List String}
    {l : List ℕ} {c : ℤ} {Hs : List Assn} {s : Stmt}
    {α : Type*} {μ : α → ℕ} {I : α → SInv} {a : α} {R : Outcome → Regs → Assn} (b : α)
    (h : SE w p names l c Hs s (outcomePost (fun ρ => ⌜μ b < μ a⌝ * (I b).assn ρ) fun u => R (.returned u))) :
    SE w p names l c Hs s (SE.loopPost μ I a R) :=
  Tri.mono_post h fun o _ => by
    cases o with
    | normal => exact Assn.le_iSup_of b le_rfl
    | returned _ => exact le_rfl

/-- Any `ValidSLL` with `cap ≤ fuel` is recovered identically by `slotWalk nxt fuel hd`. -/
lemma slotWalk_eq_of_validSLL {hd : ℕ} {nxt : List ℕ} {cap fuel : ℕ} {slots : List ℕ}
    (hsll : ValidSLL hd nxt cap slots) (hcap : cap ≤ fuel) :
    slots = slotWalk nxt fuel hd := by
  have hle : slots.length ≤ fuel := by
    have hsub : slots.toFinset ⊆ Finset.range fuel := fun x hx =>
      Finset.mem_range.mpr (lt_of_lt_of_le (hsll.bounds x (List.mem_toFinset.mp hx)).2 hcap)
    have hc := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hsll.nodup, Finset.card_range] at hc
    exact hc
  have hgo : ∀ (k : ℕ) (l : List ℕ) (h0 : ℕ),
      (∀ x ∈ l, 1 ≤ x) → l.headD 0 = h0 →
      (∀ i (hi : i + 1 < l.length), nxt.getD l[i] 0 = l[i + 1]) →
      (∀ hne : l ≠ [], nxt.getD (l.getLast hne) 0 = 0) →
      l.length ≤ k → l = slotWalk nxt k h0 := by
    intro k
    induction k with
    | zero => intro l h0 _ hh _ _ hle; cases l with | nil => rfl | cons _ _ => simp at hle
    | succ k ih =>
      intro l h0 hb hh hst hlst hle
      cases l with
      | nil => rw [← hh]; rfl
      | cons x xs =>
        rw [← hh]; dsimp only [List.headD]
        have hx1 := hb x List.mem_cons_self
        cases hx_eq : x with
        | zero => wr_omega
        | succ x' =>
          simp only [slotWalk]; rw [← hx_eq]
          have hnxt_hd : xs.headD 0 = nxt.getD x 0 := by
            cases xs with
            | nil => exact (hlst (by simp)).symm
            | cons y ys => exact (hst 0 (by simp)).symm
          rw [← ih xs (nxt.getD x 0) (fun z hz => hb z (List.mem_cons_of_mem x hz)) hnxt_hd
            (fun i hi => hst (i + 1) (by simp at hi ⊢; wr_omega))
            (fun hne => by simpa [List.getLast_cons hne] using hlst (by simp))
            (by simp at hle; wr_omega)]
  exact hgo fuel slots hd (fun x hx => (hsll.bounds x hx).1) hsll.head_eq.symm
    hsll.step hsll.last_zero hle


end MinorDecomp
